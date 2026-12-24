import OMAReductions.R_mo_417544_R1

-- Credit: @longvvy

/-!
Proof of `OMA.R_mo_417544_R1.H1`: over an algebraically closed field `k` of characteristic 0,
no pair of nonzero homogeneous polynomials `(f, g)` of degrees `d, e ≥ 3` with `min(d, e) = 3`
cuts out the Macaulay quartic `C = {[s^4 : s^3 t : s t^3 : t^4]}` set-theoretically.
-/

section Helpers

open MvPolynomial OMA.S_mo_417544 OMA.R_mo_417544_R1

variable {k : Type*} [Field k]


noncomputable def Qp (k : Type*) [Field k] : MvPolynomial (Fin 4) k :=
  X 0 * X 3 - X 1 * X 2

noncomputable def Ap (k : Type*) [Field k] : MvPolynomial (Fin 4) k :=
  X 1 ^ 3 - X 0 ^ 2 * X 2

noncomputable def Bp (k : Type*) [Field k] : MvPolynomial (Fin 4) k :=
  X 1 ^ 2 * X 3 - X 0 * X 2 ^ 2

noncomputable def Dp (k : Type*) [Field k] : MvPolynomial (Fin 4) k :=
  X 2 ^ 3 - X 1 * X 3 ^ 2

noncomputable def Lp (c0 c1 c2 c3 : k) : MvPolynomial (Fin 4) k :=
  C c0 * X 0 + C c1 * X 1 + C c2 * X 2 + C c3 * X 3

@[simp] theorem eval_Qp (x : Fin 4 → k) : eval x (Qp k) = x 0 * x 3 - x 1 * x 2 := by
  simp [Qp]

@[simp] theorem eval_Ap (x : Fin 4 → k) : eval x (Ap k) = x 1 ^ 3 - x 0 ^ 2 * x 2 := by
  simp [Ap]

@[simp] theorem eval_Bp (x : Fin 4 → k) : eval x (Bp k) = x 1 ^ 2 * x 3 - x 0 * x 2 ^ 2 := by
  simp [Bp]

@[simp] theorem eval_Dp (x : Fin 4 → k) : eval x (Dp k) = x 2 ^ 3 - x 1 * x 3 ^ 2 := by
  simp [Dp]

@[simp] theorem eval_Lp (c0 c1 c2 c3 : k) (x : Fin 4 → k) :
    eval x (Lp c0 c1 c2 c3) = c0 * x 0 + c1 * x 1 + c2 * x 2 + c3 * x 3 := by
  simp [Lp]

theorem on_param (s t : k) (hst : s ≠ 0 ∨ t ≠ 0) :
    OnMacaulayQuartic ![s ^ 4, s ^ 3 * t, s * t ^ 3, t ^ 4] :=
  ⟨s, t, 1, hst, one_ne_zero, by simp⟩

theorem on_P1 : OnMacaulayQuartic (![1, 0, 0, 0] : Fin 4 → k) :=
  ⟨1, 0, 1, Or.inl one_ne_zero, one_ne_zero, by funext i; fin_cases i <;> simp⟩

theorem on_P0 : OnMacaulayQuartic (![0, 0, 0, 1] : Fin 4 → k) :=
  ⟨0, 1, 1, Or.inr one_ne_zero, one_ne_zero, by funext i; fin_cases i <;> simp⟩

theorem on_1t34 (t : k) : OnMacaulayQuartic ![1, t, t ^ 3, t ^ 4] :=
  ⟨1, t, 1, Or.inl one_ne_zero, one_ne_zero, by funext i; fin_cases i <;> simp⟩

theorem on_1r1r (r : k) (hr : r ^ 3 = 1) : OnMacaulayQuartic ![1, r, 1, r] := by
  have h := on_1t34 r
  have h1 : (![1, r, r ^ 3, r ^ 4] : Fin 4 → k) = ![1, r, 1, r] := by
    funext i; fin_cases i <;> simp [hr, pow_succ]
  rwa [h1] at h

theorem on_x0_eq_zero {x : Fin 4 → k} (h : OnMacaulayQuartic x) (hx0 : x 0 = 0) :
    x 1 = 0 ∧ x 2 = 0 := by
  rw [onC_iff] at h
  rcases h with ⟨_, _, h2, h3⟩
  rw [hx0] at h2
  have h1 : x 1 = 0 := by simpa using h2
  rw [h1] at h3
  have h2' : x 2 = 0 := by simpa using h3
  exact ⟨h1, h2'⟩

theorem on_x3_eq_zero {x : Fin 4 → k} (h : OnMacaulayQuartic x) (hx3 : x 3 = 0) :
    x 1 = 0 ∧ x 2 = 0 := by
  rw [onC_iff] at h
  rcases h with ⟨_, _, h2, h3⟩
  rw [hx3] at h3
  have h2' : x 2 = 0 := by simpa using h3
  rw [h2'] at h2
  have h1 : x 1 = 0 := by simpa using h2
  exact ⟨h1, h2'⟩

theorem not_on_of_x0_zero_x1_ne {x : Fin 4 → k} (hx0 : x 0 = 0) (hx1 : x 1 ≠ 0) :
    ¬ OnMacaulayQuartic x := fun h => hx1 (on_x0_eq_zero h hx0).1

theorem not_on_of_x0_zero_x2_ne {x : Fin 4 → k} (hx0 : x 0 = 0) (hx2 : x 2 ≠ 0) :
    ¬ OnMacaulayQuartic x := fun h => hx2 (on_x0_eq_zero h hx0).2

theorem not_on_of_x3_zero_x1_ne {x : Fin 4 → k} (hx3 : x 3 = 0) (hx1 : x 1 ≠ 0) :
    ¬ OnMacaulayQuartic x := fun h => hx1 (on_x3_eq_zero h hx3).1

theorem not_on_of_x3_zero_x2_ne {x : Fin 4 → k} (hx3 : x 3 = 0) (hx2 : x 2 ≠ 0) :
    ¬ OnMacaulayQuartic x := fun h => hx2 (on_x3_eq_zero h hx3).2

theorem not_on_of_x1_zero_x0_x3_ne {x : Fin 4 → k} (hx1 : x 1 = 0) (hx0 : x 0 ≠ 0)
    (hx3 : x 3 ≠ 0) : ¬ OnMacaulayQuartic x := by
  intro h
  rw [onC_iff] at h
  rcases h with ⟨_, h1, _, _⟩
  rw [hx1] at h1
  simp at h1
  exact h1.elim hx0 hx3

theorem isHomogeneous_Qp : (Qp k).IsHomogeneous 2 :=
  ((isHomogeneous_X k 0).mul (isHomogeneous_X k 3)).sub
    ((isHomogeneous_X k 1).mul (isHomogeneous_X k 2))

theorem isHomogeneous_Ap : (Ap k).IsHomogeneous 3 :=
  ((isHomogeneous_X k 1).pow 3).sub
    (((isHomogeneous_X k 0).pow 2).mul (isHomogeneous_X k 2))

theorem isHomogeneous_Bp : (Bp k).IsHomogeneous 3 :=
  (((isHomogeneous_X k 1).pow 2).mul (isHomogeneous_X k 3)).sub
    ((isHomogeneous_X k 0).mul ((isHomogeneous_X k 2).pow 2))

theorem isHomogeneous_Dp : (Dp k).IsHomogeneous 3 :=
  ((isHomogeneous_X k 2).pow 3).sub
    ((isHomogeneous_X k 1).mul ((isHomogeneous_X k 3).pow 2))

theorem isHomogeneous_Lp (c0 c1 c2 c3 : k) : (Lp c0 c1 c2 c3).IsHomogeneous 1 :=
  (((((isHomogeneous_C _ c0).mul (isHomogeneous_X k 0)).add
    ((isHomogeneous_C _ c1).mul (isHomogeneous_X k 1))).add
    ((isHomogeneous_C _ c2).mul (isHomogeneous_X k 2))).add
    ((isHomogeneous_C _ c3).mul (isHomogeneous_X k 3)))

theorem isHomogeneous_cubicForm (c0 c1 c2 c3 α β γ : k) :
    (Lp c0 c1 c2 c3 * Qp k + C α * Ap k + C β * Bp k + C γ * Dp k).IsHomogeneous 3 :=
  ((((isHomogeneous_Lp c0 c1 c2 c3).mul isHomogeneous_Qp).add
    ((isHomogeneous_C _ α).mul isHomogeneous_Ap)).add
    ((isHomogeneous_C _ β).mul isHomogeneous_Bp)).add
    ((isHomogeneous_C _ γ).mul isHomogeneous_Dp)


theorem no_disjoint_line [IsAlgClosed k] [CharZero k]
    (f g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 0 < e)
    (hg : g.IsHomogeneous e)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x f = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x))
    (p q : Fin 4 → k) (hlin : ∀ u v : k, u • p + v • q = 0 → u = 0 ∧ v = 0)
    (hfon : ∀ u v : k, eval (u • p + v • q) f = 0)
    (hmiss : ∀ u v : k, (u ≠ 0 ∨ v ≠ 0) → ¬ OnMacaulayQuartic (u • p + v • q)) : False := by
  obtain ⟨P, hPd, hPtop, hP⟩ := line_poly_top g e hg p q
  have hq : q ≠ 0 := by
    intro h0; have := hlin 0 1 (by simp [h0]); exact one_ne_zero this.2
  have hgq : eval q g ≠ 0 := by
    intro h0
    have hfq : eval q f = 0 := by simpa using hfon 0 1
    exact hmiss 0 1 (Or.inr one_ne_zero) (by simpa using (hfg q hq).mp ⟨hfq, h0⟩)
  have hdeg : P.natDegree = e :=
    le_antisymm hPd (Polynomial.le_natDegree_of_ne_zero (by rw [hPtop]; exact hgq))
  have hP0 : P ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
  have hnotconst : P.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hP0, hdeg]
    exact_mod_cast (by omega : e ≠ 0)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root P hnotconst
  rw [Polynomial.IsRoot.def, hP] at hμ
  have hx : (fun i => p i + μ * q i) = (1 : k) • p + μ • q := by funext i; simp
  rw [hx] at hμ
  have hne : (1 : k) • p + μ • q ≠ 0 := fun h0 => one_ne_zero (hlin 1 μ h0).1
  exact hmiss 1 μ (Or.inl one_ne_zero) ((hfg _ hne).mp ⟨hfon 1 μ, hμ⟩)

/-- A nonconstant polynomial over an algebraically closed field has a nonzero root
if it is not a scalar multiple of `X ^ m`. -/
theorem exists_ne_zero_root [IsAlgClosed k] (P : Polynomial k)
    (h : ∃ i j : ℕ, i < j ∧ P.coeff i ≠ 0 ∧ P.coeff j ≠ 0) :
    ∃ t : k, t ≠ 0 ∧ P.eval t = 0 := by
  classical
  obtain ⟨i, j, hij, hi, hj⟩ := h
  have hP0 : P ≠ 0 := fun h0 => hi (by rw [h0, Polynomial.coeff_zero])
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  by_contra hall
  push Not at hall
  have hroots : P.roots = Multiset.replicate P.natDegree 0 := by
    rw [← hcard]
    apply Multiset.eq_replicate_card.mpr
    intro x hx
    by_contra hx0
    exact hall x hx0 ((Polynomial.mem_roots hP0).mp hx)
  have hform : P = Polynomial.C P.leadingCoeff * Polynomial.X ^ P.natDegree := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
    rw [hroots, Multiset.map_replicate, Multiset.prod_replicate]
    simp
  have hci := congrArg (fun p : Polynomial k => p.coeff i) hform
  have hdeg_ge : j ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hj
  rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega : i ≠ P.natDegree)] at hci
  exact hi hci

/-- Compare `t`-adic order of two univariate polynomials: if `X^m * A = X^n * B`
with `A.eval 0 ≠ 0` and `B.eval 0 ≠ 0`, then `m = n`. -/
theorem eq_of_X_pow_mul_eq_eval_zero {m n : ℕ} {A B : Polynomial k}
    (h : Polynomial.X ^ m * A = Polynomial.X ^ n * B)
    (hA : A.eval 0 ≠ 0) (hB : B.eval 0 ≠ 0) : m = n := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : A = Polynomial.X ^ (n - m) * B := by
      apply mul_left_cancel₀ (pow_ne_zero m Polynomial.X_ne_zero)
      rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have := congrArg (Polynomial.eval 0) h1
    simp [zero_pow (by omega : n - m ≠ 0)] at this
    exact hA this
  · have h1 : Polynomial.X ^ (m - n) * A = B := by
      apply mul_left_cancel₀ (pow_ne_zero n Polynomial.X_ne_zero)
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt), h]
    have := congrArg (Polynomial.eval 0) h1
    simp [zero_pow (by omega : m - n ≠ 0)] at this
    exact hB this.symm

/-- Compare `(X - C r)`-adic order of two univariate polynomials. -/
theorem eq_of_X_sub_C_pow_mul_eq {r : k} {m n : ℕ} {A B : Polynomial k}
    (h : (Polynomial.X - Polynomial.C r) ^ m * A = (Polynomial.X - Polynomial.C r) ^ n * B)
    (hA : A.eval r ≠ 0) (hB : B.eval r ≠ 0) : m = n := by
  have hneX : (Polynomial.X - Polynomial.C r : Polynomial k) ≠ 0 := Polynomial.X_sub_C_ne_zero r
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : A = (Polynomial.X - Polynomial.C r) ^ (n - m) * B := by
      apply mul_left_cancel₀ (pow_ne_zero m hneX)
      rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have := congrArg (Polynomial.eval r) h1
    simp [zero_pow (by omega : n - m ≠ 0)] at this
    exact hA this
  · have h1 : (Polynomial.X - Polynomial.C r) ^ (m - n) * A = B := by
      apply mul_left_cancel₀ (pow_ne_zero n hneX)
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt), h]
    have := congrArg (Polynomial.eval r) h1
    simp [zero_pow (by omega : m - n ≠ 0)] at this
    exact hB this.symm

/-- Polynomial identity from pointwise equality on an infinite set (here `CharZero` gives
cofinite sets in `k`). -/
theorem poly_eq_of_eval_ne_finset [CharZero k] (P Q : Polynomial k) (S : Finset k)
    (h : ∀ x : k, x ∉ S → P.eval x = Q.eval x) : P = Q :=
  Polynomial.eq_of_infinite_eval_eq P Q
    ((Set.infinite_univ.sdiff S.finite_toSet).mono fun x hx => h x hx.2)


theorem factor_ternary_quad [IsAlgClosed k] [CharZero k]
    (a b c d e f : k)
    (hdet : a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2 = 0)
    (hnonzero : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) :
    ∃ p1 p2 p3 q1 q2 q3 : k,
      (p1 ≠ 0 ∨ p2 ≠ 0 ∨ p3 ≠ 0) ∧ (q1 ≠ 0 ∨ q2 ≠ 0 ∨ q3 ≠ 0) ∧
      ∀ u v w : k,
        a * u ^ 2 + b * v ^ 2 + c * w ^ 2 + 2 * d * u * v + 2 * e * u * w + 2 * f * v * w =
          (p1 * u + p2 * v + p3 * w) * (q1 * u + q2 * v + q3 * w) := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  obtain ⟨im, him⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (by norm_num : 0 < 2)
  have factor_bin : ∀ A B C : k, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) →
      ∃ r1 r2 s1 s2 : k, (r1 ≠ 0 ∨ r2 ≠ 0) ∧ (s1 ≠ 0 ∨ s2 ≠ 0) ∧
        ∀ x y : k, A * x ^ 2 + 2 * B * x * y + C * y ^ 2 =
          (r1 * x + r2 * y) * (s1 * x + s2 * y) := by
    intro A B C hABC
    by_cases hA : A = 0
    · subst hA
      have hBC : B ≠ 0 ∨ C ≠ 0 := by rcases hABC with h | h | h <;> tauto
      refine ⟨0, 1, 2 * B, C, Or.inr one_ne_zero, ?_, fun x y => by ring⟩
      exact hBC.elim (fun hB => Or.inl (mul_ne_zero h2 hB)) Or.inr
    · obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (B ^ 2 - A * C) (by norm_num : 0 < 2)
      refine ⟨A, B - t, 1, (B + t) / A, Or.inl hA, Or.inl one_ne_zero, fun x y => ?_⟩
      field_simp
      linear_combination y ^ 2 * ht
  by_cases ha : a ≠ 0
  · set B1 := a * b - d ^ 2
    set F1 := a * f - d * e
    set C1 := a * c - e ^ 2
    have hdisc : B1 * C1 - F1 ^ 2 = 0 := by
      have : B1 * C1 - F1 ^ 2 =
          a * (a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2) := by ring
      rw [this, hdet, mul_zero]
    by_cases hB1 : B1 ≠ 0
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq B1 (by norm_num : 0 < 2)
      have hs0 : s ≠ 0 := fun h0 => hB1 (by rw [← hs, h0, zero_pow (by norm_num)])
      refine ⟨s * a, s * d + im * B1, s * e + im * F1,
        (s * a) / (a * B1), (s * d - im * B1) / (a * B1), (s * e - im * F1) / (a * B1),
        Or.inl (mul_ne_zero hs0 ha),
        Or.inl (div_ne_zero (mul_ne_zero hs0 ha) (mul_ne_zero ha hB1)),
        fun u v w => ?_⟩
      have hsq : a * B1 * (a * u ^ 2 + b * v ^ 2 + c * w ^ 2 +
          2 * d * u * v + 2 * e * u * w + 2 * f * v * w) =
          B1 * (a * u + d * v + e * w) ^ 2 + (B1 * v + F1 * w) ^ 2 := by
        linear_combination w ^ 2 * hdisc
      have hfac : B1 * (a * u + d * v + e * w) ^ 2 + (B1 * v + F1 * w) ^ 2 =
          (s * (a * u + d * v + e * w) + im * (B1 * v + F1 * w)) *
          (s * (a * u + d * v + e * w) - im * (B1 * v + F1 * w)) := by
        linear_combination (-(a * u + d * v + e * w) ^ 2) * hs + (B1 * v + F1 * w) ^ 2 * him
      have hmul : a * B1 * (
          (s * a * u + (s * d + im * B1) * v + (s * e + im * F1) * w) *
          (s * a / (a * B1) * u + (s * d - im * B1) / (a * B1) * v +
            (s * e - im * F1) / (a * B1) * w)) =
          (s * (a * u + d * v + e * w) + im * (B1 * v + F1 * w)) *
          (s * (a * u + d * v + e * w) - im * (B1 * v + F1 * w)) := by
        field_simp; ring
      exact mul_left_cancel₀ (mul_ne_zero ha hB1) (by rw [hsq, hfac, ← hmul])
    · push Not at hB1
      have hF1 : F1 = 0 :=
        pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp (by linear_combination -hdisc + C1 * hB1)
      by_cases hC1 : C1 ≠ 0
      · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-C1) (by norm_num : 0 < 2)
        refine ⟨a, d, e + r, 1, d / a, (e - r) / a,
          Or.inl ha, Or.inl one_ne_zero, fun u v w => ?_⟩
        field_simp
        linear_combination v ^ 2 * hB1 + 2 * v * w * hF1 + w ^ 2 * hr
      · push Not at hC1
        refine ⟨a, d, e, 1, d / a, e / a, Or.inl ha, Or.inl one_ne_zero, fun u v w => ?_⟩
        field_simp
        linear_combination v ^ 2 * hB1 + 2 * v * w * hF1 + w ^ 2 * hC1
  · push Not at ha; subst ha
    by_cases hb : b ≠ 0
    · set U1 := -d ^ 2
      set E1 := b * e - d * f
      set C1 := b * c - f ^ 2
      have hdisc : U1 * C1 - E1 ^ 2 = 0 := by
        have : U1 * C1 - E1 ^ 2 = b * (2 * d * e * f - b * e ^ 2 - c * d ^ 2) := by ring
        rw [this, (by linear_combination hdet : 2 * d * e * f - b * e ^ 2 - c * d ^ 2 = 0),
          mul_zero]
      by_cases hU1 : U1 ≠ 0
      · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq U1 (by norm_num : 0 < 2)
        have hs0 : s ≠ 0 := fun h0 => hU1 (by rw [← hs, h0, zero_pow (by norm_num)])
        refine ⟨s * d + im * U1, s * b, s * f + im * E1,
          (s * d - im * U1) / (b * U1), (s * b) / (b * U1), (s * f - im * E1) / (b * U1),
          Or.inr (Or.inl (mul_ne_zero hs0 hb)),
          Or.inr (Or.inl (div_ne_zero (mul_ne_zero hs0 hb) (mul_ne_zero hb hU1))),
          fun u v w => ?_⟩
        have hsq : b * U1 * (0 * u ^ 2 + b * v ^ 2 + c * w ^ 2 +
            2 * d * u * v + 2 * e * u * w + 2 * f * v * w) =
            U1 * (d * u + b * v + f * w) ^ 2 + (U1 * u + E1 * w) ^ 2 := by
          linear_combination w ^ 2 * hdisc
        have hfac : U1 * (d * u + b * v + f * w) ^ 2 + (U1 * u + E1 * w) ^ 2 =
            (s * (d * u + b * v + f * w) + im * (U1 * u + E1 * w)) *
            (s * (d * u + b * v + f * w) - im * (U1 * u + E1 * w)) := by
          linear_combination (-(d * u + b * v + f * w) ^ 2) * hs + (U1 * u + E1 * w) ^ 2 * him
        have hmul : b * U1 * (
            ((s * d + im * U1) * u + s * b * v + (s * f + im * E1) * w) *
            ((s * d - im * U1) / (b * U1) * u + s * b / (b * U1) * v +
              (s * f - im * E1) / (b * U1) * w)) =
            (s * (d * u + b * v + f * w) + im * (U1 * u + E1 * w)) *
            (s * (d * u + b * v + f * w) - im * (U1 * u + E1 * w)) := by
          field_simp; ring
        exact mul_left_cancel₀ (mul_ne_zero hb hU1) (by rw [hsq, hfac, ← hmul])
      · push Not at hU1
        have hd : d = 0 :=
          pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp (by linear_combination -hU1)
        subst hd
        have he : e = 0 := by
          have : b * e ^ 2 = 0 := by linear_combination -hdet
          exact pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp ((mul_eq_zero.mp this).resolve_left hb)
        subst he
        obtain ⟨r1, r2, s1, s2, hr, hs, hfac⟩ := factor_bin b f c (Or.inl hb)
        exact ⟨0, r1, r2, 0, s1, s2, Or.inr hr, Or.inr hs, fun u v w => by
          have := hfac v w; linear_combination this⟩
    · push Not at hb; subst hb
      by_cases hc : c ≠ 0
      · set U1 := -e ^ 2
        set D1 := c * d - e * f
        set V1 := -f ^ 2
        have hdisc : U1 * V1 - D1 ^ 2 = 0 := by
          have : U1 * V1 - D1 ^ 2 = c * (2 * d * e * f - c * d ^ 2) := by ring
          rw [this, (by linear_combination hdet : 2 * d * e * f - c * d ^ 2 = 0), mul_zero]
        by_cases hU1 : U1 ≠ 0
        · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq U1 (by norm_num : 0 < 2)
          have hs0 : s ≠ 0 := fun h0 => hU1 (by rw [← hs, h0, zero_pow (by norm_num)])
          refine ⟨s * e + im * U1, s * f + im * D1, s * c,
            (s * e - im * U1) / (c * U1), (s * f - im * D1) / (c * U1), (s * c) / (c * U1),
            Or.inr (Or.inr (mul_ne_zero hs0 hc)),
            Or.inr (Or.inr (div_ne_zero (mul_ne_zero hs0 hc) (mul_ne_zero hc hU1))),
            fun u v w => ?_⟩
          have hsq : c * U1 * (0 * u ^ 2 + 0 * v ^ 2 + c * w ^ 2 +
              2 * d * u * v + 2 * e * u * w + 2 * f * v * w) =
              U1 * (e * u + f * v + c * w) ^ 2 + (U1 * u + D1 * v) ^ 2 := by
            linear_combination v ^ 2 * hdisc
          have hfac : U1 * (e * u + f * v + c * w) ^ 2 + (U1 * u + D1 * v) ^ 2 =
              (s * (e * u + f * v + c * w) + im * (U1 * u + D1 * v)) *
              (s * (e * u + f * v + c * w) - im * (U1 * u + D1 * v)) := by
            linear_combination (-(e * u + f * v + c * w) ^ 2) * hs + (U1 * u + D1 * v) ^ 2 * him
          have hmul : c * U1 * (
              ((s * e + im * U1) * u + (s * f + im * D1) * v + s * c * w) *
              ((s * e - im * U1) / (c * U1) * u + (s * f - im * D1) / (c * U1) * v +
                s * c / (c * U1) * w)) =
              (s * (e * u + f * v + c * w) + im * (U1 * u + D1 * v)) *
              (s * (e * u + f * v + c * w) - im * (U1 * u + D1 * v)) := by
            field_simp; ring
          exact mul_left_cancel₀ (mul_ne_zero hc hU1) (by rw [hsq, hfac, ← hmul])
        · push Not at hU1
          have he : e = 0 :=
            pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp (by linear_combination -hU1)
          subst he
          have hd : d = 0 := by
            have : c * d ^ 2 = 0 := by linear_combination -hdet
            exact pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp
              ((mul_eq_zero.mp this).resolve_left hc)
          subst hd
          obtain ⟨r1, r2, s1, s2, hr, hs, hfac⟩ := factor_bin 0 f c (Or.inr (Or.inr hc))
          exact ⟨0, r1, r2, 0, s1, s2, Or.inr hr, Or.inr hs, fun u v w => by
            have := hfac v w; linear_combination this⟩
      · push Not at hc; subst hc
        have hdef : d * e * f = 0 :=
          (mul_eq_zero.mp (by linear_combination hdet : 2 * (d * e * f) = 0)).resolve_left h2
        rcases mul_eq_zero.mp hdef with hde | hf0
        · rcases mul_eq_zero.mp hde with hd0 | he0
          · subst hd0
            have hef : e ≠ 0 ∨ f ≠ 0 := by rcases hnonzero with h | h | h | h | h | h <;> tauto
            refine ⟨2 * e, 2 * f, 0, 0, 0, 1, ?_, Or.inr (Or.inr one_ne_zero), fun u v w => by ring⟩
            exact hef.elim (fun he => Or.inl (mul_ne_zero h2 he))
              (fun hf => Or.inr (Or.inl (mul_ne_zero h2 hf)))
          · subst he0
            have hdf : d ≠ 0 ∨ f ≠ 0 := by rcases hnonzero with h | h | h | h | h | h <;> tauto
            refine ⟨2 * d, 0, 2 * f, 0, 1, 0, ?_, Or.inr (Or.inl one_ne_zero), fun u v w => by ring⟩
            exact hdf.elim (fun hd => Or.inl (mul_ne_zero h2 hd))
              (fun hf => Or.inr (Or.inr (mul_ne_zero h2 hf)))
        · subst hf0
          have hde : d ≠ 0 ∨ e ≠ 0 := by rcases hnonzero with h | h | h | h | h | h <;> tauto
          refine ⟨0, 2 * d, 2 * e, 1, 0, 0, ?_, Or.inl one_ne_zero, fun u v w => by ring⟩
          exact hde.elim (fun hd => Or.inr (Or.inl (mul_ne_zero h2 hd)))
            (fun he => Or.inr (Or.inr (mul_ne_zero h2 he)))

theorem ker_basis_3 (p1 p2 p3 : k) (hp : p1 ≠ 0 ∨ p2 ≠ 0 ∨ p3 ≠ 0) :
    ∃ (a b : Fin 3 → k),
      (∀ u v : k, u • a + v • b = 0 → u = 0 ∧ v = 0) ∧
      p1 * a 0 + p2 * a 1 + p3 * a 2 = 0 ∧
      p1 * b 0 + p2 * b 1 + p3 * b 2 = 0 := by
  by_cases h1 : p1 ≠ 0
  · refine ⟨![-p2, p1, 0], ![-p3, 0, p1], ?_, by simp; ring, by simp; ring⟩
    intro u v huv
    have e1 := congrFun huv 1; have e2 := congrFun huv 2
    simp at e1 e2
    exact ⟨e1.resolve_right h1, e2.resolve_right h1⟩
  · push Not at h1; subst h1
    by_cases h2 : p2 ≠ 0
    · refine ⟨![1, 0, 0], ![0, -p3, p2], ?_, by simp, by simp; ring⟩
      intro u v huv
      have e0 := congrFun huv 0; have e2 := congrFun huv 2
      simp at e0 e2
      exact ⟨e0, e2.resolve_right h2⟩
    · push Not at h2; subst h2
      have h3 : p3 ≠ 0 := by rcases hp with h | h | h <;> tauto
      refine ⟨![1, 0, 0], ![0, 1, 0], ?_, by simp, by simp⟩
      intro u v huv
      have e0 := congrFun huv 0; have e1 := congrFun huv 1
      simp at e0 e1
      exact ⟨e0, e1⟩

theorem conic_pencil_contra [IsAlgClosed k] [CharZero k]
    (f g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 0 < e)
    (hg : g.IsHomogeneous e)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x f = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x))
    (φ : (Fin 3 → k) → (Fin 4 → k))
    (hφ_add : ∀ x y, φ (x + y) = φ x + φ y)
    (hφ_smul : ∀ (c : k) (x : Fin 3 → k), φ (c • x) = c • φ x)
    (hφ_inj : ∀ x, φ x = 0 → x = 0)
    (a b c d e_q f_q : k)
    (hK_eq : ∀ u v w : k, eval (φ ![u, v, w]) f =
      w * (a * u ^ 2 + b * v ^ 2 + c * w ^ 2 + 2 * d * u * v + 2 * e_q * u * w + 2 * f_q * v * w))
    (hdet : a * b * c + 2 * d * e_q * f_q - a * f_q ^ 2 - b * e_q ^ 2 - c * d ^ 2 = 0)
    (hnotw : ∃ u0 v0 : k, a * u0 ^ 2 + b * v0 ^ 2 + 2 * d * u0 * v0 ≠ 0)
    (P0 : Fin 3 → k)
    (hsmooth : (2 * a * P0 0 + 2 * d * P0 1 + 2 * e_q * P0 2 ≠ 0) ∨
      (2 * d * P0 0 + 2 * b * P0 1 + 2 * f_q * P0 2 ≠ 0) ∨
      (2 * e_q * P0 0 + 2 * f_q * P0 1 + 2 * c * P0 2 ≠ 0))
    (huniq : ∀ u v w : k,
      a * u ^ 2 + b * v ^ 2 + c * w ^ 2 + 2 * d * u * v + 2 * e_q * u * w + 2 * f_q * v * w = 0 →
      OnMacaulayQuartic (φ ![u, v, w]) →
      (![u, v, w] : Fin 3 → k) = 0 ∨ ∃ t : k, (![u, v, w] : Fin 3 → k) = t • P0) : False := by
  have hnz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e_q ≠ 0 ∨ f_q ≠ 0 := by
    obtain ⟨u0, v0, h0⟩ := hnotw
    by_contra hall
    push Not at hall
    rcases hall with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp at h0
  obtain ⟨p1, p2, p3, q1, q2, q3, hp, hq, hfac⟩ :=
    factor_ternary_quad a b c d e_q f_q hdet hnz
  set L1 : (Fin 3 → k) → k := fun x => p1 * x 0 + p2 * x 1 + p3 * x 2
  set L2 : (Fin 3 → k) → k := fun x => q1 * x 0 + q2 * x 1 + q3 * x 2
  have hL_ne : L1 P0 ≠ 0 ∨ L2 P0 ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hL1, hL2⟩
    rcases hsmooth with h | h | h
    · have hpos := hfac (P0 0 + 1) (P0 1) (P0 2)
      have hneg := hfac (P0 0 - 1) (P0 1) (P0 2)
      have hdiff : 2 * (2 * a * P0 0 + 2 * d * P0 1 + 2 * e_q * P0 2) = 0 := by
        dsimp only [L1, L2] at hL1 hL2
        linear_combination hpos - hneg + 2 * p1 * hL2 + 2 * q1 * hL1
      exact h ((mul_eq_zero.mp hdiff).resolve_left two_ne_zero)
    · have hpos := hfac (P0 0) (P0 1 + 1) (P0 2)
      have hneg := hfac (P0 0) (P0 1 - 1) (P0 2)
      have hdiff : 2 * (2 * d * P0 0 + 2 * b * P0 1 + 2 * f_q * P0 2) = 0 := by
        dsimp only [L1, L2] at hL1 hL2
        linear_combination hpos - hneg + 2 * p2 * hL2 + 2 * q2 * hL1
      exact h ((mul_eq_zero.mp hdiff).resolve_left two_ne_zero)
    · have hpos := hfac (P0 0) (P0 1) (P0 2 + 1)
      have hneg := hfac (P0 0) (P0 1) (P0 2 - 1)
      have hdiff : 2 * (2 * e_q * P0 0 + 2 * f_q * P0 1 + 2 * c * P0 2) = 0 := by
        dsimp only [L1, L2] at hL1 hL2
        linear_combination hpos - hneg + 2 * p3 * hL2 + 2 * q3 * hL1
      exact h ((mul_eq_zero.mp hdiff).resolve_left two_ne_zero)
  suffices hgo : ∀ (r1 r2 r3 : k), (r1 ≠ 0 ∨ r2 ≠ 0 ∨ r3 ≠ 0) →
      r1 * P0 0 + r2 * P0 1 + r3 * P0 2 ≠ 0 →
      (∀ u v w : k, r1 * u + r2 * v + r3 * w = 0 →
        a * u ^ 2 + b * v ^ 2 + c * w ^ 2 + 2 * d * u * v + 2 * e_q * u * w + 2 * f_q * v * w = 0) →
      False by
    rcases hL_ne with h1 | h2
    · exact hgo p1 p2 p3 hp h1 fun u v w h => by rw [hfac u v w, h, zero_mul]
    · exact hgo q1 q2 q3 hq h2 fun u v w h => by rw [hfac u v w, h, mul_zero]
  intro r1 r2 r3 hr hP0 hzero
  obtain ⟨v1, v2, hlin, hv1, hv2⟩ := ker_basis_3 r1 r2 r3 hr
  refine no_disjoint_line f g e he hg hfg (φ v1) (φ v2) ?_ ?_ ?_
  · intro u v huv
    rw [← hφ_smul, ← hφ_smul, ← hφ_add] at huv
    exact hlin u v (hφ_inj _ huv)
  · intro u v
    rw [← hφ_smul, ← hφ_smul, ← hφ_add]
    set x := u • v1 + v • v2
    have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
    rw [hx, hK_eq]
    have hr0 : r1 * x 0 + r2 * x 1 + r3 * x 2 = 0 := by
      simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination u * hv1 + v * hv2
    rw [hzero _ _ _ hr0, mul_zero]
  · intro u v huv hon
    rw [← hφ_smul, ← hφ_smul, ← hφ_add] at hon
    set x := u • v1 + v • v2
    have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
    rw [hx] at hon
    have hr0 : r1 * x 0 + r2 * x 1 + r3 * x 2 = 0 := by
      simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination u * hv1 + v * hv2
    rcases huniq (x 0) (x 1) (x 2) (hzero _ _ _ hr0) hon with hx0 | ⟨t, ht⟩
    · have : x = 0 := by rw [hx, hx0]
      exact huv.elim (fun hu => hu (hlin u v this).1) (fun hv => hv (hlin u v this).2)
    · have hx' : x = t • P0 := by rw [hx, ht]
      have : t * (r1 * P0 0 + r2 * P0 1 + r3 * P0 2) = 0 := by
        rw [hx'] at hr0
        simp only [Pi.smul_apply, smul_eq_mul] at hr0
        linear_combination hr0
      rcases mul_eq_zero.mp this with rfl | hbad
      · simp at hx'
        exact huv.elim (fun hu => hu (hlin u v hx').1) (fun hv => hv (hlin u v hx').2)
      · exact hP0 hbad


noncomputable def m4 (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d

theorem eq_m4_of_sum_eq (m : Fin 4 →₀ ℕ) : m = m4 (m 0) (m 1) (m 2) (m 3) := by
  ext i; fin_cases i <;> simp [m4]

theorem coeff_sum_m4 (a b c d a' b' c' d' : ℕ) :
    coeff (m4 a b c d) (X 0 ^ a' * X 1 ^ b' * X 2 ^ c' * X 3 ^ d' : MvPolynomial (Fin 4) k) =
      if a = a' ∧ b = b' ∧ c = c' ∧ d = d' then 1 else 0 := by
  have hx : ∀ (i : Fin 4) (n : ℕ), (X i : MvPolynomial (Fin 4) k) ^ n =
      monomial (Finsupp.single i n) 1 := by
    intro i n; rw [X_pow_eq_monomial]
  rw [hx 0 a', hx 1 b', hx 2 c', hx 3 d', monomial_mul, monomial_mul, monomial_mul]
  simp only [mul_one, coeff_monomial]
  have heq : (Finsupp.single 0 a' + Finsupp.single 1 b' + Finsupp.single 2 c' +
      Finsupp.single 3 d' = m4 a b c d) ↔ (a = a' ∧ b = b' ∧ c = c' ∧ d = d') := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [m4] using (Finsupp.ext_iff.mp h 0).symm
      · simpa [m4] using (Finsupp.ext_iff.mp h 1).symm
      · simpa [m4] using (Finsupp.ext_iff.mp h 2).symm
      · simpa [m4] using (Finsupp.ext_iff.mp h 3).symm
    · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl
  simp [heq]

private theorem deg3_cases (a b c e : ℕ) (hs : a + b + c + e = 3) :
    (a = 3 ∧ b = 0 ∧ c = 0 ∧ e = 0) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ e = 0) ∨
    (a = 1 ∧ b = 2 ∧ c = 0 ∧ e = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1 ∧ e = 0) ∨
    (a = 0 ∧ b = 3 ∧ c = 0 ∧ e = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ e = 1) ∨
    (a = 1 ∧ b = 1 ∧ c = 1 ∧ e = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ e = 1) ∨
    (a = 0 ∧ b = 2 ∧ c = 1 ∧ e = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 2 ∧ e = 0) ∨
    (a = 0 ∧ b = 2 ∧ c = 0 ∧ e = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 1 ∧ e = 1) ∨
    (a = 0 ∧ b = 1 ∧ c = 2 ∧ e = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ e = 2) ∨
    (a = 0 ∧ b = 1 ∧ c = 1 ∧ e = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ e = 2) ∨
    (a = 0 ∧ b = 0 ∧ c = 3 ∧ e = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 2 ∧ e = 1) ∨
    (a = 0 ∧ b = 0 ∧ c = 1 ∧ e = 2) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 3) := by
  by_cases ha3 : a = 3
  · subst ha3; have : b = 0 ∧ c = 0 ∧ e = 0 := by omega
    simp [this]
  by_cases ha2 : a = 2
  · subst ha2
    have : (b = 1 ∧ c = 0 ∧ e = 0) ∨ (b = 0 ∧ c = 1 ∧ e = 0) ∨ (b = 0 ∧ c = 0 ∧ e = 1) := by omega
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  by_cases ha1 : a = 1
  · subst ha1
    have : (b = 2 ∧ c = 0 ∧ e = 0) ∨ (b = 1 ∧ c = 1 ∧ e = 0) ∨ (b = 1 ∧ c = 0 ∧ e = 1) ∨
      (b = 0 ∧ c = 2 ∧ e = 0) ∨ (b = 0 ∧ c = 1 ∧ e = 1) ∨ (b = 0 ∧ c = 0 ∧ e = 2) := by omega
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  have ha0 : a = 0 := by omega
  subst ha0
  by_cases hb3 : b = 3
  · subst hb3
    have : c = 0 ∧ e = 0 := by omega
    simp [this]
  by_cases hb2 : b = 2
  · subst hb2; have : (c = 1 ∧ e = 0) ∨ (c = 0 ∧ e = 1) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  by_cases hb1 : b = 1
  · subst hb1; have : (c = 2 ∧ e = 0) ∨ (c = 1 ∧ e = 1) ∨ (c = 0 ∧ e = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hb0 : b = 0 := by omega
  subst hb0
  have : (c = 3 ∧ e = 0) ∨ (c = 2 ∧ e = 1) ∨ (c = 1 ∧ e = 2) ∨ (c = 0 ∧ e = 3) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem hsum20_eval {k : Type*} [AddCommMonoid k] (F : ℕ → ℕ → ℕ → ℕ → k) (a b c d : ℕ)
    (hs : a + b + c + d = 3) :
    (if a = 3 ∧ b = 0 ∧ c = 0 ∧ d = 0 then F 3 0 0 0 else 0) +
    (if a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 0 then F 2 1 0 0 else 0) +
    (if a = 1 ∧ b = 2 ∧ c = 0 ∧ d = 0 then F 1 2 0 0 else 0) +
    (if a = 2 ∧ b = 0 ∧ c = 1 ∧ d = 0 then F 2 0 1 0 else 0) +
    (if a = 0 ∧ b = 3 ∧ c = 0 ∧ d = 0 then F 0 3 0 0 else 0) +
    (if a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 1 then F 2 0 0 1 else 0) +
    (if a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0 then F 1 1 1 0 else 0) +
    (if a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1 then F 1 1 0 1 else 0) +
    (if a = 0 ∧ b = 2 ∧ c = 1 ∧ d = 0 then F 0 2 1 0 else 0) +
    (if a = 1 ∧ b = 0 ∧ c = 2 ∧ d = 0 then F 1 0 2 0 else 0) +
    (if a = 0 ∧ b = 2 ∧ c = 0 ∧ d = 1 then F 0 2 0 1 else 0) +
    (if a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1 then F 1 0 1 1 else 0) +
    (if a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 0 then F 0 1 2 0 else 0) +
    (if a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 2 then F 1 0 0 2 else 0) +
    (if a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1 then F 0 1 1 1 else 0) +
    (if a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 2 then F 0 1 0 2 else 0) +
    (if a = 0 ∧ b = 0 ∧ c = 3 ∧ d = 0 then F 0 0 3 0 else 0) +
    (if a = 0 ∧ b = 0 ∧ c = 2 ∧ d = 1 then F 0 0 2 1 else 0) +
    (if a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 2 then F 0 0 1 2 else 0) +
    (if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 3 then F 0 0 0 3 else 0) = F a b c d := by
  rcases deg3_cases a b c d hs with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    simp only [and_self, and_false, false_and, ↓reduceIte, add_zero, zero_add, Nat.reduceEqDiff]

theorem cubic_eq_sum_m4 (r : MvPolynomial (Fin 4) k) (hr : r.IsHomogeneous 3) :
    r =
      C (coeff (m4 3 0 0 0) r) * (X 0 ^ 3 * X 1 ^ 0 * X 2 ^ 0 * X 3 ^ 0) +
      C (coeff (m4 2 1 0 0) r) * (X 0 ^ 2 * X 1 ^ 1 * X 2 ^ 0 * X 3 ^ 0) +
      C (coeff (m4 1 2 0 0) r) * (X 0 ^ 1 * X 1 ^ 2 * X 2 ^ 0 * X 3 ^ 0) +
      C (coeff (m4 2 0 1 0) r) * (X 0 ^ 2 * X 1 ^ 0 * X 2 ^ 1 * X 3 ^ 0) +
      C (coeff (m4 0 3 0 0) r) * (X 0 ^ 0 * X 1 ^ 3 * X 2 ^ 0 * X 3 ^ 0) +
      C (coeff (m4 2 0 0 1) r) * (X 0 ^ 2 * X 1 ^ 0 * X 2 ^ 0 * X 3 ^ 1) +
      C (coeff (m4 1 1 1 0) r) * (X 0 ^ 1 * X 1 ^ 1 * X 2 ^ 1 * X 3 ^ 0) +
      C (coeff (m4 1 1 0 1) r) * (X 0 ^ 1 * X 1 ^ 1 * X 2 ^ 0 * X 3 ^ 1) +
      C (coeff (m4 0 2 1 0) r) * (X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 1 * X 3 ^ 0) +
      C (coeff (m4 1 0 2 0) r) * (X 0 ^ 1 * X 1 ^ 0 * X 2 ^ 2 * X 3 ^ 0) +
      C (coeff (m4 0 2 0 1) r) * (X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 0 * X 3 ^ 1) +
      C (coeff (m4 1 0 1 1) r) * (X 0 ^ 1 * X 1 ^ 0 * X 2 ^ 1 * X 3 ^ 1) +
      C (coeff (m4 0 1 2 0) r) * (X 0 ^ 0 * X 1 ^ 1 * X 2 ^ 2 * X 3 ^ 0) +
      C (coeff (m4 1 0 0 2) r) * (X 0 ^ 1 * X 1 ^ 0 * X 2 ^ 0 * X 3 ^ 2) +
      C (coeff (m4 0 1 1 1) r) * (X 0 ^ 0 * X 1 ^ 1 * X 2 ^ 1 * X 3 ^ 1) +
      C (coeff (m4 0 1 0 2) r) * (X 0 ^ 0 * X 1 ^ 1 * X 2 ^ 0 * X 3 ^ 2) +
      C (coeff (m4 0 0 3 0) r) * (X 0 ^ 0 * X 1 ^ 0 * X 2 ^ 3 * X 3 ^ 0) +
      C (coeff (m4 0 0 2 1) r) * (X 0 ^ 0 * X 1 ^ 0 * X 2 ^ 2 * X 3 ^ 1) +
      C (coeff (m4 0 0 1 2) r) * (X 0 ^ 0 * X 1 ^ 0 * X 2 ^ 1 * X 3 ^ 2) +
      C (coeff (m4 0 0 0 3) r) * (X 0 ^ 0 * X 1 ^ 0 * X 2 ^ 0 * X 3 ^ 3) := by
  apply MvPolynomial.ext
  intro m
  have hcm : ∀ a b c d,
      coeff (m4 (m 0) (m 1) (m 2) (m 3))
        (C (coeff (m4 a b c d) r) * (X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d)) =
      if m 0 = a ∧ m 1 = b ∧ m 2 = c ∧ m 3 = d then coeff (m4 a b c d) r else 0 := by
    intro a b c d
    rw [coeff_C_mul, coeff_sum_m4]
    split_ifs <;> simp
  rw [eq_m4_of_sum_eq m]
  simp only [coeff_add, hcm]
  by_cases hsum : m 0 + m 1 + m 2 + m 3 = 3
  · exact (hsum20_eval (fun a b c d => coeff (m4 a b c d) r) (m 0) (m 1) (m 2) (m 3) hsum).symm
  · have hzero : coeff (m4 (m 0) (m 1) (m 2) (m 3)) r = 0 := by
      by_contra hne
      have hd := hr (by rw [← eq_m4_of_sum_eq m] at hne; exact hne)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hd
      simp only [Pi.one_apply, mul_one, smul_eq_mul] at hd
      exact hsum hd
    have hif : ∀ a b c d, a + b + c + d = 3 →
        (if m 0 = a ∧ m 1 = b ∧ m 2 = c ∧ m 3 = d then coeff (m4 a b c d) r else 0) = 0 := by
      intro a b c d hs; rw [if_neg]; rintro ⟨h0, h1, h2, h3⟩; omega
    rw [hzero]
    simp only [hif 3 0 0 0 rfl, hif 2 1 0 0 rfl, hif 1 2 0 0 rfl, hif 2 0 1 0 rfl,
      hif 0 3 0 0 rfl, hif 2 0 0 1 rfl, hif 1 1 1 0 rfl, hif 1 1 0 1 rfl,
      hif 0 2 1 0 rfl, hif 1 0 2 0 rfl, hif 0 2 0 1 rfl, hif 1 0 1 1 rfl,
      hif 0 1 2 0 rfl, hif 1 0 0 2 rfl, hif 0 1 1 1 rfl, hif 0 1 0 2 rfl,
      hif 0 0 3 0 rfl, hif 0 0 2 1 rfl, hif 0 0 1 2 rfl, hif 0 0 0 3 rfl, add_zero]

theorem cubic_basis [CharZero k] (f : MvPolynomial (Fin 4) k) (hf : f.IsHomogeneous 3)
    (hC : ∀ x : Fin 4 → k, OnMacaulayQuartic x → eval x f = 0) :
    ∃ c0 c1 c2 c3 α β γ : k,
      f = Lp c0 c1 c2 c3 * Qp k + C α * Ap k + C β * Bp k + C γ * Dp k := by
  set c0 := coeff (m4 2 0 0 1) f
  set c1 := coeff (m4 1 1 0 1) f
  set c2 := coeff (m4 1 0 1 1) f
  set c3 := coeff (m4 1 0 0 2) f
  set α := coeff (m4 0 3 0 0) f
  set β := coeff (m4 0 2 0 1) f
  set γ := coeff (m4 0 0 3 0) f
  set r := f - (Lp c0 c1 c2 c3 * Qp k + C α * Ap k + C β * Bp k + C γ * Dp k)
  have hr_hom : r.IsHomogeneous 3 := hf.sub (isHomogeneous_cubicForm c0 c1 c2 c3 α β γ)
  have hr_eq := cubic_eq_sum_m4 r hr_hom
  have hrC : ∀ s : k, eval ![s ^ 4, s ^ 3, s, 1] r = 0 := by
    intro s
    have hf' : eval ![s ^ 4, s ^ 3, s, 1] f = 0 :=
      hC _ (by simpa using on_param s 1 (Or.inr one_ne_zero))
    simp only [r, map_sub, map_add, map_mul, eval_C, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hf']
    ring
  have hpoly : ∀ (a b c d : ℕ),
      coeff (m4 a b c d) (Lp c0 c1 c2 c3 * Qp k + C α * Ap k + C β * Bp k + C γ * Dp k) =
        c0 * ((if a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 1 then 1 else 0) -
              (if a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0 then 1 else 0)) +
        c1 * ((if a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1 then 1 else 0) -
              (if a = 0 ∧ b = 2 ∧ c = 1 ∧ d = 0 then 1 else 0)) +
        c2 * ((if a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1 then 1 else 0) -
              (if a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 0 then 1 else 0)) +
        c3 * ((if a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 2 then 1 else 0) -
              (if a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1 then 1 else 0)) +
        α  * ((if a = 0 ∧ b = 3 ∧ c = 0 ∧ d = 0 then 1 else 0) -
              (if a = 2 ∧ b = 0 ∧ c = 1 ∧ d = 0 then 1 else 0)) +
        β  * ((if a = 0 ∧ b = 2 ∧ c = 0 ∧ d = 1 then 1 else 0) -
              (if a = 1 ∧ b = 0 ∧ c = 2 ∧ d = 0 then 1 else 0)) +
        γ  * ((if a = 0 ∧ b = 0 ∧ c = 3 ∧ d = 0 then 1 else 0) -
              (if a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 2 then 1 else 0)) := by
    intro a b c d
    have hexp : Lp c0 c1 c2 c3 * Qp k + C α * Ap k + C β * Bp k + C γ * Dp k =
        C c0 * (X 0 ^ 2 * X 1 ^ 0 * X 2 ^ 0 * X 3 ^ 1 - X 0 ^ 1 * X 1 ^ 1 * X 2 ^ 1 * X 3 ^ 0) +
        C c1 * (X 0 ^ 1 * X 1 ^ 1 * X 2 ^ 0 * X 3 ^ 1 - X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 1 * X 3 ^ 0) +
        C c2 * (X 0 ^ 1 * X 1 ^ 0 * X 2 ^ 1 * X 3 ^ 1 - X 0 ^ 0 * X 1 ^ 1 * X 2 ^ 2 * X 3 ^ 0) +
        C c3 * (X 0 ^ 1 * X 1 ^ 0 * X 2 ^ 0 * X 3 ^ 2 - X 0 ^ 0 * X 1 ^ 1 * X 2 ^ 1 * X 3 ^ 1) +
        C α  * (X 0 ^ 0 * X 1 ^ 3 * X 2 ^ 0 * X 3 ^ 0 - X 0 ^ 2 * X 1 ^ 0 * X 2 ^ 1 * X 3 ^ 0) +
        C β  * (X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 0 * X 3 ^ 1 - X 0 ^ 1 * X 1 ^ 0 * X 2 ^ 2 * X 3 ^ 0) +
        C γ  * (X 0 ^ 0 * X 1 ^ 0 * X 2 ^ 3 * X 3 ^ 0 - X 0 ^ 0 * X 1 ^ 1 * X 2 ^ 0 * X 3 ^ 2) := by
      simp only [Lp, Qp, Ap, Bp, Dp]; ring
    rw [hexp]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_sum_m4]
  have k0 : coeff (m4 2 0 0 1) r = 0 := by
    simp only [r, coeff_sub, hpoly]; simp [c0]
  have k1 : coeff (m4 1 1 0 1) r = 0 := by
    simp only [r, coeff_sub, hpoly]; simp [c1]
  have k2 : coeff (m4 1 0 1 1) r = 0 := by
    simp only [r, coeff_sub, hpoly]; simp [c2]
  have k3 : coeff (m4 1 0 0 2) r = 0 := by
    simp only [r, coeff_sub, hpoly]; simp [c3]
  have k4 : coeff (m4 0 3 0 0) r = 0 := by
    simp only [r, coeff_sub, hpoly]; simp [α]
  have k5 : coeff (m4 0 2 0 1) r = 0 := by
    simp only [r, coeff_sub, hpoly]; simp [β]
  have k6 : coeff (m4 0 0 3 0) r = 0 := by
    simp only [r, coeff_sub, hpoly]; simp [γ]
  set P : Polynomial k :=
    Polynomial.C (coeff (m4 0 0 0 3) r) +
    Polynomial.C (coeff (m4 0 0 1 2) r) * Polynomial.X +
    Polynomial.C (coeff (m4 0 0 2 1) r) * Polynomial.X ^ 2 +
    Polynomial.C (coeff (m4 0 1 0 2) r) * Polynomial.X ^ 3 +
    Polynomial.C (coeff (m4 0 1 1 1) r) * Polynomial.X ^ 4 +
    Polynomial.C (coeff (m4 0 1 2 0) r) * Polynomial.X ^ 5 +
    Polynomial.C (coeff (m4 1 0 2 0) r) * Polynomial.X ^ 6 +
    Polynomial.C (coeff (m4 0 2 1 0) r) * Polynomial.X ^ 7 +
    Polynomial.C (coeff (m4 1 1 1 0) r) * Polynomial.X ^ 8 +
    Polynomial.C (coeff (m4 2 0 1 0) r) * Polynomial.X ^ 9 +
    Polynomial.C (coeff (m4 1 2 0 0) r) * Polynomial.X ^ 10 +
    Polynomial.C (coeff (m4 2 1 0 0) r) * Polynomial.X ^ 11 +
    Polynomial.C (coeff (m4 3 0 0 0) r) * Polynomial.X ^ 12
  have hP_eval : ∀ s : k, P.eval s = 0 := by
    intro s
    have h1 := hrC s
    rw [hr_eq] at h1
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    simp only [map_add, map_mul, map_pow, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
    rw [k0, k1, k2, k3, k4, k5, k6] at h1
    linear_combination h1
  have hP0 : P = 0 := Polynomial.eq_of_infinite_eval_eq P 0 (Set.infinite_univ.mono fun s _ => by
    simp [hP_eval s])
  have hc : ∀ n : ℕ, P.coeff n = 0 := fun n => by rw [hP0, Polynomial.coeff_zero]
  have hr0 : r = 0 := by
    rw [hr_eq]
    have z0 : coeff (m4 0 0 0 3) r = 0 := by simpa [P, Polynomial.coeff_C_mul_X_pow] using hc 0
    have z1 : coeff (m4 0 0 1 2) r = 0 := by simpa [P, Polynomial.coeff_C_mul_X_pow] using hc 1
    have z2 : coeff (m4 0 0 2 1) r = 0 := by simpa [P, Polynomial.coeff_C_mul_X_pow] using hc 2
    have z3 : coeff (m4 0 1 0 2) r = 0 := by simpa [P, Polynomial.coeff_C_mul_X_pow] using hc 3
    have z4 : coeff (m4 0 1 1 1) r = 0 := by simpa [P, Polynomial.coeff_C_mul_X_pow] using hc 4
    have z5 : coeff (m4 0 1 2 0) r = 0 := by simpa [P, Polynomial.coeff_C_mul_X_pow] using hc 5
    have z6 : coeff (m4 1 0 2 0) r = 0 := by simpa [P, Polynomial.coeff_C_mul_X_pow] using hc 6
    have z7 : coeff (m4 0 2 1 0) r = 0 := by simpa [P, Polynomial.coeff_C_mul_X_pow] using hc 7
    have z8 : coeff (m4 1 1 1 0) r = 0 := by simpa [P, Polynomial.coeff_C_mul_X_pow] using hc 8
    have z9 : coeff (m4 2 0 1 0) r = 0 := by simpa [P, Polynomial.coeff_C_mul_X_pow] using hc 9
    have z10 : coeff (m4 1 2 0 0) r = 0 := by simpa [P, Polynomial.coeff_C_mul_X_pow] using hc 10
    have z11 : coeff (m4 2 1 0 0) r = 0 := by simpa [P, Polynomial.coeff_C_mul_X_pow] using hc 11
    have z12 : coeff (m4 3 0 0 0) r = 0 := by simpa [P, Polynomial.coeff_C_mul_X_pow] using hc 12
    simp [k0, k1, k2, k3, k4, k5, k6, z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12]
  exact ⟨c0, c1, c2, c3, α, β, γ, sub_eq_zero.mp hr0⟩

theorem abg_ne_zero [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 0 < e) (hg : g.IsHomogeneous e)
    (c0 c1 c2 c3 : k)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 c3 * Qp k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x)) : False := by
  refine small_degree (Qp k) g 2 e (by norm_num) he isHomogeneous_Qp hg ?_ (Or.inl le_rfl)
  intro x hx
  constructor
  · rintro ⟨hq, hg0⟩
    exact (hfg x hx).mp ⟨by simp [hq], hg0⟩
  · intro hon
    refine ⟨?_, ((hfg x hx).mpr hon).2⟩
    rw [onC_iff] at hon
    simp [hon.2.1]


noncomputable def involVec (x : Fin 4 → k) : Fin 4 → k := ![x 3, x 2, x 1, x 0]

noncomputable def involPoly (p : MvPolynomial (Fin 4) k) : MvPolynomial (Fin 4) k :=
  MvPolynomial.aeval ![X 3, X 2, X 1, X 0] p

theorem eval_involPoly (p : MvPolynomial (Fin 4) k) (x : Fin 4 → k) :
    eval x (involPoly p) = eval (involVec x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [involPoly]
  | add p q hp hq =>
    show eval x (involPoly (p + q)) = eval (involVec x) (p + q)
    rw [show involPoly (p + q) = involPoly p + involPoly q from map_add _ p q,
      map_add, map_add, hp, hq]
  | mul_X p i hp =>
    show eval x (involPoly (p * X i)) = eval (involVec x) (p * X i)
    rw [show involPoly (p * X i) = involPoly p * involPoly (X i) from map_mul _ p (X i),
      map_mul, map_mul, hp]
    congr 1; simp only [involPoly, aeval_X]; fin_cases i <;> simp [involVec]

omit [Field k] in
theorem involVec_invol (x : Fin 4 → k) : involVec (involVec x) = x := by
  funext i; fin_cases i <;> rfl

theorem on_involVec (x : Fin 4 → k) :
    OnMacaulayQuartic (involVec x) ↔ OnMacaulayQuartic x := by
  have hz : involVec x = 0 ↔ x = 0 := by
    constructor
    · intro h; rw [← involVec_invol x, h]; funext i; fin_cases i <;> rfl
    · intro h; subst h; funext i; fin_cases i <;> rfl
  rw [onC_iff, onC_iff]
  simp only [involVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨fun hx => h0 (hz.mpr hx), by linear_combination h1, by linear_combination h3,
      by linear_combination h2⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨fun hx => h0 (hz.mp hx), by linear_combination h1, by linear_combination h3,
      by linear_combination h2⟩

theorem isHomogeneous_involPoly {p : MvPolynomial (Fin 4) k} {d : ℕ} (hp : p.IsHomogeneous d) :
    (involPoly p).IsHomogeneous d := by
  rw [involPoly, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hd := hp (mem_support_iff.mp hm)
  have h1 : (algebraMap k (MvPolynomial (Fin 4) k) (coeff m p)).IsHomogeneous 0 :=
    isHomogeneous_C _ _
  have h2 : ∀ i : Fin 4,
      ((![X 3, X 2, X 1, X 0] : Fin 4 → MvPolynomial (Fin 4) k) i ^ m i).IsHomogeneous (m i) := by
    intro i
    have hi : ((![X 3, X 2, X 1, X 0] : Fin 4 → MvPolynomial (Fin 4) k) i).IsHomogeneous 1 := by
      fin_cases i
      · exact isHomogeneous_X k 3
      · exact isHomogeneous_X k 2
      · exact isHomogeneous_X k 1
      · exact isHomogeneous_X k 0
    simpa using hi.pow (m i)
  have hprod := IsHomogeneous.prod Finset.univ _ _ fun i _ => h2 i
  have hsum : (∑ i : Fin 4, m i) = d := by
    rw [← hd, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]; simp
  rw [hsum] at hprod
  simpa using h1.mul hprod

theorem involPoly_cubic (c0 c1 c2 c3 α β γ : k) :
    involPoly (Lp c0 c1 c2 c3 * Qp k + C α * Ap k + C β * Bp k + C γ * Dp k) =
      Lp c3 c2 c1 c0 * Qp k + C γ * Ap k + C (-β) * Bp k + C α * Dp k := by
  simp only [involPoly, Lp, Qp, Ap, Bp, Dp, map_add, map_sub, map_mul, map_pow, map_neg,
    aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    MvPolynomial.algebraMap_eq]
  ring

noncomputable def torusVec (lam : k) (x : Fin 4 → k) : Fin 4 → k :=
  ![lam ^ 4 * x 0, lam ^ 3 * x 1, lam * x 2, x 3]

noncomputable def torusPoly (lam : k) (p : MvPolynomial (Fin 4) k) : MvPolynomial (Fin 4) k :=
  MvPolynomial.aeval ![C (lam ^ 4) * X 0, C (lam ^ 3) * X 1, C lam * X 2, X 3] p

theorem eval_torusPoly (lam : k) (p : MvPolynomial (Fin 4) k) (x : Fin 4 → k) :
    eval x (torusPoly lam p) = eval (torusVec lam x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [torusPoly]
  | add p q hp hq =>
    show eval x (torusPoly lam (p + q)) = eval (torusVec lam x) (p + q)
    rw [show torusPoly lam (p + q) = torusPoly lam p + torusPoly lam q from map_add _ p q,
      map_add, map_add, hp, hq]
  | mul_X p i hp =>
    show eval x (torusPoly lam (p * X i)) = eval (torusVec lam x) (p * X i)
    rw [show torusPoly lam (p * X i) = torusPoly lam p * torusPoly lam (X i) from
      map_mul _ p (X i), map_mul, map_mul, hp]
    congr 1; simp only [torusPoly, aeval_X]; fin_cases i <;> simp [torusVec]

theorem torusVec_ne_zero {lam : k} (hlam : lam ≠ 0) {x : Fin 4 → k} (hx : x ≠ 0) :
    torusVec lam x ≠ 0 := by
  intro h0; apply hx; funext i
  have hi := congrFun h0 i
  fin_cases i <;> simp [torusVec, hlam] at hi ⊢ <;> exact hi

theorem on_torusVec {lam : k} (hlam : lam ≠ 0) (x : Fin 4 → k) :
    OnMacaulayQuartic (torusVec lam x) ↔ OnMacaulayQuartic x := by
  have hz : torusVec lam x = 0 ↔ x = 0 :=
    ⟨fun h => by_contra fun hx => torusVec_ne_zero hlam hx h,
     fun h => by subst h; funext i; fin_cases i <;> simp [torusVec]⟩
  rw [onC_iff, onC_iff]
  simp only [torusVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨fun hx => h0 (hz.mpr hx), ?_, ?_, ?_⟩
    · have : lam ^ 4 * (x 0 * x 3 - x 1 * x 2) = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 4 hlam))
    · have : lam ^ 9 * (x 1 ^ 3 - x 0 ^ 2 * x 2) = 0 := by linear_combination h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 9 hlam))
    · have : lam ^ 3 * (x 2 ^ 3 - x 1 * x 3 ^ 2) = 0 := by linear_combination h3
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hlam))
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨fun hx => h0 (hz.mp hx), by linear_combination lam ^ 4 * h1,
      by linear_combination lam ^ 9 * h2, by linear_combination lam ^ 3 * h3⟩

theorem isHomogeneous_torusPoly (lam : k) {p : MvPolynomial (Fin 4) k} {d : ℕ}
    (hp : p.IsHomogeneous d) : (torusPoly lam p).IsHomogeneous d := by
  have h1 : ∀ i : Fin 4,
      ((![C (lam ^ 4) * X 0, C (lam ^ 3) * X 1, C lam * X 2, X 3] :
        Fin 4 → MvPolynomial (Fin 4) k) i).IsHomogeneous 1 := by
    intro i; fin_cases i
    · dsimp; exact isHomogeneous_C_mul_X (lam ^ 4) (0 : Fin 4)
    · dsimp; exact isHomogeneous_C_mul_X (lam ^ 3) (1 : Fin 4)
    · dsimp; exact isHomogeneous_C_mul_X lam (2 : Fin 4)
    · dsimp; exact isHomogeneous_X k 3
  rw [torusPoly, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hd := hp (mem_support_iff.mp hm)
  have hprod := IsHomogeneous.prod Finset.univ _ _ fun i _ =>
    (by simpa [mul_one] using (h1 i).pow (m i))
  have hsum : (∑ i : Fin 4, m i) = d := by
    rw [← hd, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]; simp
  rw [hsum] at hprod
  simpa using (isHomogeneous_C _ _).mul hprod

theorem torusPoly_cubic (lam c0 c1 c2 c3 α β γ : k) :
    torusPoly lam (Lp c0 c1 c2 c3 * Qp k + C α * Ap k + C β * Bp k + C γ * Dp k) =
      Lp (c0 * lam ^ 8) (c1 * lam ^ 7) (c2 * lam ^ 5) (c3 * lam ^ 4) * Qp k +
        C (α * lam ^ 9) * Ap k + C (β * lam ^ 6) * Bp k + C (γ * lam ^ 3) * Dp k := by
  simp only [torusPoly, Lp, Qp, Ap, Bp, Dp, map_add, map_sub, map_mul, map_pow,
    aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    MvPolynomial.algebraMap_eq]
  ring


theorem eq_C_of_totalDegree_eq_zero {σ : Type*} (H : MvPolynomial σ k)
    (hdeg : H.totalDegree = 0) : H = C (coeff 0 H) := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · rw [coeff_C, if_neg (Ne.symm hm)]
    by_contra hne
    have hle := le_totalDegree (mem_support_iff.mpr hne)
    rw [hdeg] at hle
    have hsum0 : m.sum (fun _ e => e) = 0 := Nat.eq_zero_of_le_zero hle
    have hm0 : m = 0 := by
      ext i
      by_contra hi
      have hmem : i ∈ m.support := Finsupp.mem_support_iff.mpr hi
      have hpos : m i ≤ m.sum (fun _ e => e) :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      have hmi_pos : 0 < m i := Nat.pos_of_ne_zero hi
      omega
    exact hm hm0

theorem coeff_zero_of_isUnit {σ : Type*} {u : MvPolynomial σ k} (hu : IsUnit u) :
    ∃ c : k, c ≠ 0 ∧ u = C c := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  have hu0 : u ≠ 0 := fun h0 => by rw [h0, zero_mul] at hv; exact one_ne_zero hv.symm
  have hv0 : v ≠ 0 := fun h0 => by rw [h0, mul_zero] at hv; exact one_ne_zero hv.symm
  have hd : u.totalDegree + v.totalDegree = 0 := by
    have := MvPolynomial.totalDegree_mul_of_isDomain hu0 hv0
    rw [hv, totalDegree_one] at this; exact this.symm
  have hu_eq := eq_C_of_totalDegree_eq_zero u (by omega)
  have hc0 : coeff 0 u ≠ 0 := fun h0 => hu0 (by rw [hu_eq, h0, map_zero])
  exact ⟨coeff 0 u, hc0, hu_eq⟩

theorem associated_eq_C_mul {σ : Type*} {p q : MvPolynomial σ k} (h : Associated p q) :
    ∃ c : k, c ≠ 0 ∧ p = C c * q := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨c, hc, huc⟩ := coeff_zero_of_isUnit u.isUnit
  have hc' : c⁻¹ ≠ 0 := inv_ne_zero hc
  refine ⟨c⁻¹, hc', ?_⟩
  have h1 : q = C c * p := by rw [← hu, huc, mul_comm]
  rw [h1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]

theorem factor_of_zero_subset_2 [IsAlgClosed k] {σ : Type*} [Finite σ]
    (G P1 P2 : MvPolynomial σ k) (hG0 : G ≠ 0) (h1 : Irreducible P1) (h2 : Irreducible P2)
    (hsub : ∀ x : σ → k, eval x G = 0 → eval x P1 = 0 ∨ eval x P2 = 0) :
    ∃ (c : k) (a b : ℕ), c ≠ 0 ∧ G = C c * P1 ^ a * P2 ^ b := by
  classical
  have hmem : P1 * P2 ∈ vanishingIdeal k (zeroLocus k (Ideal.span {G})) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    have hxG : eval x G = 0 := by
      simpa [aeval_eq_eval] using
        (mem_zeroLocus_iff.mp hx) G (Ideal.subset_span (Set.mem_singleton G))
    rw [aeval_eq_eval, map_mul]
    rcases hsub x hxG with h | h <;> simp [h]
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨n, hn⟩ := hmem
  have hdvd : G ∣ (P1 * P2) ^ n := Ideal.mem_span_singleton.mp hn
  suffices ∀ (d : ℕ) (H : MvPolynomial σ k), H.totalDegree ≤ d → H ≠ 0 →
      H ∣ (P1 * P2) ^ n → ∃ (c : k) (a b : ℕ), c ≠ 0 ∧ H = C c * P1 ^ a * P2 ^ b from
    this G.totalDegree G le_rfl hG0 hdvd
  intro d
  induction d with
  | zero =>
    intro H hdeg hH0 _
    have hc := eq_C_of_totalDegree_eq_zero H (Nat.eq_zero_of_le_zero hdeg)
    have hc0 : coeff 0 H ≠ 0 := fun h0 => hH0 (by rw [hc, h0, map_zero])
    exact ⟨coeff 0 H, 0, 0, hc0, by simpa using hc⟩
  | succ d ih =>
    intro H hdeg hH0 hdvd
    by_cases hunit : IsUnit H
    · obtain ⟨c, hc, hHc⟩ := coeff_zero_of_isUnit hunit
      exact ⟨c, 0, 0, hc, by simpa using hHc⟩
    · obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hunit hH0
      have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
      have hp_dvd_prod : p ∣ P1 * P2 := hp_prime.dvd_of_dvd_pow (hp_dvd.trans hdvd)
      obtain ⟨H', rfl⟩ := hp_dvd
      have hH'0 : H' ≠ 0 := right_ne_zero_of_mul hH0
      have hp_ne : p ≠ 0 := hp_irr.ne_zero
      have hdeg_p : 1 ≤ p.totalDegree := by
        by_contra hlt
        push Not at hlt
        have hpC := eq_C_of_totalDegree_eq_zero p (by omega)
        have hc0 : coeff 0 p ≠ 0 := fun h0 => hp_ne (by rw [hpC, h0, map_zero])
        exact hp_irr.not_isUnit (by rw [hpC]; exact (isUnit_iff_ne_zero.mpr hc0).map C)
      have hdeg_H' : H'.totalDegree ≤ d := by
        have := MvPolynomial.totalDegree_mul_of_isDomain hp_ne hH'0
        omega
      obtain ⟨c', a', b', hc', hH'_eq⟩ := ih H' hdeg_H' hH'0 ((dvd_mul_left H' p).trans hdvd)
      rcases hp_prime.dvd_or_dvd hp_dvd_prod with hp1 | hp2
      · obtain ⟨u, hu⟩ := hp1
        have hu' : IsUnit u := (h1.isUnit_or_isUnit hu).resolve_left hp_irr.not_isUnit
        obtain ⟨cu, hcu, huc⟩ := coeff_zero_of_isUnit hu'
        have hp_eq : p = C cu⁻¹ * P1 := by
          have h1' : P1 = C cu * p := by rw [hu, huc, mul_comm]
          rw [h1', ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcu, map_one, one_mul]
        refine ⟨cu⁻¹ * c', a' + 1, b', mul_ne_zero (inv_ne_zero hcu) hc', ?_⟩
        rw [hp_eq, hH'_eq]; simp only [map_mul, pow_succ]; ring
      · obtain ⟨u, hu⟩ := hp2
        have hu' : IsUnit u := (h2.isUnit_or_isUnit hu).resolve_left hp_irr.not_isUnit
        obtain ⟨cu, hcu, huc⟩ := coeff_zero_of_isUnit hu'
        have hp_eq : p = C cu⁻¹ * P2 := by
          have h2' : P2 = C cu * p := by rw [hu, huc, mul_comm]
          rw [h2', ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcu, map_one, one_mul]
        refine ⟨cu⁻¹ * c', a', b' + 1, mul_ne_zero (inv_ne_zero hcu) hc', ?_⟩
        rw [hp_eq, hH'_eq]; simp only [map_mul, pow_succ]; ring

theorem factor_of_zero_subset_3 [IsAlgClosed k] {σ : Type*} [Finite σ]
    (G P1 P2 P3 : MvPolynomial σ k) (hG0 : G ≠ 0)
    (h1 : Irreducible P1) (h2 : Irreducible P2) (h3 : Irreducible P3)
    (hsub : ∀ x : σ → k, eval x G = 0 → eval x P1 = 0 ∨ eval x P2 = 0 ∨ eval x P3 = 0) :
    ∃ (c : k) (a b m : ℕ), c ≠ 0 ∧ G = C c * P1 ^ a * P2 ^ b * P3 ^ m := by
  classical
  have hmem : P1 * P2 * P3 ∈ vanishingIdeal k (zeroLocus k (Ideal.span {G})) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    have hxG : eval x G = 0 := by
      simpa [aeval_eq_eval] using
        (mem_zeroLocus_iff.mp hx) G (Ideal.subset_span (Set.mem_singleton G))
    rw [aeval_eq_eval, map_mul, map_mul]
    rcases hsub x hxG with h | h | h <;> simp [h]
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨n, hn⟩ := hmem
  have hdvd : G ∣ (P1 * P2 * P3) ^ n := Ideal.mem_span_singleton.mp hn
  suffices ∀ (d : ℕ) (H : MvPolynomial σ k), H.totalDegree ≤ d → H ≠ 0 →
      H ∣ (P1 * P2 * P3) ^ n → ∃ (c : k) (a b m : ℕ), c ≠ 0 ∧ H = C c * P1 ^ a * P2 ^ b * P3 ^ m from
    this G.totalDegree G le_rfl hG0 hdvd
  intro d
  induction d with
  | zero =>
    intro H hdeg hH0 _
    have hc := eq_C_of_totalDegree_eq_zero H (Nat.eq_zero_of_le_zero hdeg)
    have hc0 : coeff 0 H ≠ 0 := fun h0 => hH0 (by rw [hc, h0, map_zero])
    exact ⟨coeff 0 H, 0, 0, 0, hc0, by simpa using hc⟩
  | succ d ih =>
    intro H hdeg hH0 hdvd
    by_cases hunit : IsUnit H
    · obtain ⟨c, hc, hHc⟩ := coeff_zero_of_isUnit hunit
      exact ⟨c, 0, 0, 0, hc, by simpa using hHc⟩
    · obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hunit hH0
      have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
      have hp_dvd_prod : p ∣ P1 * P2 * P3 := hp_prime.dvd_of_dvd_pow (hp_dvd.trans hdvd)
      obtain ⟨H', rfl⟩ := hp_dvd
      have hH'0 : H' ≠ 0 := right_ne_zero_of_mul hH0
      have hp_ne : p ≠ 0 := hp_irr.ne_zero
      have hdeg_p : 1 ≤ p.totalDegree := by
        by_contra hlt
        push Not at hlt
        have hpC := eq_C_of_totalDegree_eq_zero p (by omega)
        have hc0 : coeff 0 p ≠ 0 := fun h0 => hp_ne (by rw [hpC, h0, map_zero])
        exact hp_irr.not_isUnit (by rw [hpC]; exact (isUnit_iff_ne_zero.mpr hc0).map C)
      have hdeg_H' : H'.totalDegree ≤ d := by
        have := MvPolynomial.totalDegree_mul_of_isDomain hp_ne hH'0
        omega
      obtain ⟨c', a', b', m', hc', hH'_eq⟩ := ih H' hdeg_H' hH'0 ((dvd_mul_left H' p).trans hdvd)
      have hstep : ∀ (Q : MvPolynomial σ k), Irreducible Q → p ∣ Q →
          ∃ cp : k, cp ≠ 0 ∧ p = C cp * Q := by
        intro Q hQ ⟨u, hu⟩
        have hu' : IsUnit u := (hQ.isUnit_or_isUnit hu).resolve_left hp_irr.not_isUnit
        obtain ⟨cu, hcu, huc⟩ := coeff_zero_of_isUnit hu'
        refine ⟨cu⁻¹, inv_ne_zero hcu, ?_⟩
        have h1' : Q = C cu * p := by rw [hu, huc, mul_comm]
        rw [h1', ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcu, map_one, one_mul]
      rcases hp_prime.dvd_or_dvd hp_dvd_prod with hp12 | hp3
      · rcases hp_prime.dvd_or_dvd hp12 with hp1 | hp2
        · obtain ⟨cp, hcp, hp_eq⟩ := hstep P1 h1 hp1
          refine ⟨cp * c', a' + 1, b', m', mul_ne_zero hcp hc', ?_⟩
          rw [hp_eq, hH'_eq]; simp only [map_mul, pow_succ]; ring
        · obtain ⟨cp, hcp, hp_eq⟩ := hstep P2 h2 hp2
          refine ⟨cp * c', a', b' + 1, m', mul_ne_zero hcp hc', ?_⟩
          rw [hp_eq, hH'_eq]; simp only [map_mul, pow_succ]; ring
      · obtain ⟨cp, hcp, hp_eq⟩ := hstep P3 h3 hp3
        refine ⟨cp * c', a', b', m' + 1, mul_ne_zero hcp hc', ?_⟩
        rw [hp_eq, hH'_eq]; simp only [map_mul, pow_succ]; ring


theorem irreducible_linear_3 (a b c : k) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Irreducible (C a * X 0 + C b * X 1 + C c * X 2 : MvPolynomial (Fin 3) k) := by
  set L : MvPolynomial (Fin 3) k := C a * X 0 + C b * X 1 + C c * X 2
  have hhom : L.IsHomogeneous 1 :=
    (((isHomogeneous_C _ a).mul (isHomogeneous_X k 0)).add
      ((isHomogeneous_C _ b).mul (isHomogeneous_X k 1))).add
      ((isHomogeneous_C _ c).mul (isHomogeneous_X k 2))
  have hne : L ≠ 0 := by
    intro h0
    rcases h with ha | hb | hc
    · have := congrArg (eval ![1, 0, 0]) h0; simp [L] at this; exact ha this
    · have := congrArg (eval ![0, 1, 0]) h0; simp [L] at this; exact hb this
    · have := congrArg (eval ![0, 0, 1]) h0; simp [L] at this; exact hc this
  have hdeg : L.totalDegree = 1 := hhom.totalDegree hne
  refine ⟨fun hu => ?_, fun p q hpq => ?_⟩
  · obtain ⟨c', _, hc'⟩ := coeff_zero_of_isUnit hu
    rw [hc', totalDegree_C] at hdeg; omega
  · have hp0 : p ≠ 0 := fun h0 => hne (by rw [hpq, h0, zero_mul])
    have hq0 : q ≠ 0 := fun h0 => hne (by rw [hpq, h0, mul_zero])
    have hd : p.totalDegree + q.totalDegree = 1 := by
      have := MvPolynomial.totalDegree_mul_of_isDomain hp0 hq0
      rw [← hpq, hdeg] at this; exact this.symm
    rcases (by omega : p.totalDegree = 0 ∨ q.totalDegree = 0) with hp | hq
    · left
      have hpC := eq_C_of_totalDegree_eq_zero p hp
      have hc0 : coeff 0 p ≠ 0 := fun h0 => hp0 (by rw [hpC, h0, map_zero])
      rw [hpC]; exact (isUnit_iff_ne_zero.mpr hc0).map C
    · right
      have hqC := eq_C_of_totalDegree_eq_zero q hq
      have hc0 : coeff 0 q ≠ 0 := fun h0 => hq0 (by rw [hqC, h0, map_zero])
      rw [hqC]; exact (isUnit_iff_ne_zero.mpr hc0).map C

theorem totalDegree_eq_of_isHomogeneous_mul {σ : Type*} [Fintype σ] {p q : MvPolynomial σ k}
    {d : ℕ} (h : (p * q).IsHomogeneous d) (hp : p ≠ 0) (hq : q ≠ 0) :
    p.IsHomogeneous p.totalDegree ∧ q.IsHomogeneous q.totalDegree := by
  classical
  have hcomp_ne : ∀ (r : MvPolynomial σ k), r ≠ 0 →
      ((Finset.range (r.totalDegree + 1)).filter (fun i => homogeneousComponent i r ≠ 0)).Nonempty := by
    intro r hr
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hr
    rw [← sum_homogeneousComponent r]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_contra hne
    have : i ∈ (Finset.range (r.totalDegree + 1)).filter (fun i => homogeneousComponent i r ≠ 0) :=
      Finset.mem_filter.mpr ⟨hi, hne⟩
    rw [hemp] at this; exact Finset.notMem_empty i this
  set Sp := (Finset.range (p.totalDegree + 1)).filter (fun i => homogeneousComponent i p ≠ 0)
  set Sq := (Finset.range (q.totalDegree + 1)).filter (fun i => homogeneousComponent i q ≠ 0)
  have hSp := hcomp_ne p hp
  have hSq := hcomp_ne q hq
  set ip := Sp.min' hSp
  set iq := Sq.min' hSq
  have hip_ne : homogeneousComponent ip p ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem Sp hSp)).2
  have hiq_ne : homogeneousComponent iq q ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem Sq hSq)).2
  have hmin_eq : homogeneousComponent (ip + iq) (p * q) =
      homogeneousComponent ip p * homogeneousComponent iq q := by
    ext m
    simp only [coeff_homogeneousComponent, coeff_mul]
    split_ifs with hm
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hxadd : x.1 + x.2 = m := by simpa [Finset.HasAntidiagonal.mem_antidiagonal] using hx
      have hdeg_add : x.1.degree + x.2.degree = ip + iq := by
        rw [← map_add, hxadd, hm]
      by_cases hx1 : x.1.degree = ip
      · have hx2 : x.2.degree = iq := by omega
        simp [hx1, hx2]
      · have hle : x.1.degree < ip ∨ x.2.degree < iq := by omega
        rcases hle with hlt | hlt
        · have hz1 : coeff x.1 p = 0 := by
            by_contra h0
            have hm1 : x.1.degree ∈ Sp := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_totalDegree (mem_support_iff.mpr h0))),
               fun hcomp0 => by
                 have := congrArg (coeff x.1) hcomp0
                 rw [coeff_homogeneousComponent, if_pos rfl, coeff_zero] at this
                 exact h0 this⟩
            exact not_le_of_gt hlt (Finset.min'_le Sp _ hm1)
          simp [hz1]
        · have hz2 : coeff x.2 q = 0 := by
            by_contra h0
            have hm2 : x.2.degree ∈ Sq := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_totalDegree (mem_support_iff.mpr h0))),
               fun hcomp0 => by
                 have := congrArg (coeff x.2) hcomp0
                 rw [coeff_homogeneousComponent, if_pos rfl, coeff_zero] at this
                 exact h0 this⟩
            exact not_le_of_gt hlt (Finset.min'_le Sq _ hm2)
          simp [hz2]
    · symm
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxadd : x.1 + x.2 = m := by simpa [Finset.HasAntidiagonal.mem_antidiagonal] using hx
      split_ifs with h1 h2
      · exfalso; apply hm; rw [← hxadd, map_add, h1, h2]
      · simp
      · simp
      · simp
  have hmin_prod_ne : homogeneousComponent (ip + iq) (p * q) ≠ 0 := by
    rw [hmin_eq]; exact mul_ne_zero hip_ne hiq_ne
  have hmin_d : ip + iq = d := by
    by_contra hne
    apply hmin_prod_ne
    ext m
    rw [coeff_homogeneousComponent, coeff_zero]
    split_ifs with hm
    · by_contra h0
      have hd := h h0
      rw [Finsupp.weight_apply, Finsupp.sum] at hd
      simp only [Pi.one_apply, mul_one, smul_eq_mul] at hd
      exact hne (hm.symm.trans hd)
    · rfl
  have hmax_d : p.totalDegree + q.totalDegree = d := by
    have := MvPolynomial.totalDegree_mul_of_isDomain hp hq
    rw [h.totalDegree (mul_ne_zero hp hq)] at this; exact this.symm
  have hip_le : ip ≤ p.totalDegree := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem Sp hSp)).1; omega
  have hiq_le : iq ≤ q.totalDegree := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem Sq hSq)).1; omega
  have hip_eq : ip = p.totalDegree := by omega
  have hiq_eq : iq = q.totalDegree := by omega
  constructor
  · have : p = homogeneousComponent p.totalDegree p := by
      conv_lhs => rw [← sum_homogeneousComponent p]
      refine Finset.sum_eq_single_of_mem p.totalDegree
        (Finset.mem_range.mpr (Nat.lt_succ_self _)) fun i hi hne => ?_
      by_contra h0
      have hm : i ∈ Sp := Finset.mem_filter.mpr ⟨hi, h0⟩
      have hle1 := Finset.min'_le Sp i hm
      have hle2 := Finset.mem_range.mp hi
      omega
    have hh := homogeneousComponent_isHomogeneous p.totalDegree p
    exact fun m hm => hh (by rwa [← this])
  · have : q = homogeneousComponent q.totalDegree q := by
      conv_lhs => rw [← sum_homogeneousComponent q]
      refine Finset.sum_eq_single_of_mem q.totalDegree
        (Finset.mem_range.mpr (Nat.lt_succ_self _)) fun i hi hne => ?_
      by_contra h0
      have hm : i ∈ Sq := Finset.mem_filter.mpr ⟨hi, h0⟩
      have hle1 := Finset.min'_le Sq i hm
      have hle2 := Finset.mem_range.mp hi
      omega
    have hh := homogeneousComponent_isHomogeneous q.totalDegree q
    exact fun m hm => hh (by rwa [← this])

theorem irreducible_conic_of_det_ne_zero [CharZero k] (a b c d e f : k)
    (hdet : a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2 ≠ 0) :
    Irreducible (C a * X 0 ^ 2 + C b * X 1 ^ 2 + C c * X 2 ^ 2 +
      C (2 * d) * X 0 * X 1 + C (2 * e) * X 0 * X 2 + C (2 * f) * X 1 * X 2 :
      MvPolynomial (Fin 3) k) := by
  set Q : MvPolynomial (Fin 3) k :=
    C a * X 0 ^ 2 + C b * X 1 ^ 2 + C c * X 2 ^ 2 +
      C (2 * d) * X 0 * X 1 + C (2 * e) * X 0 * X 2 + C (2 * f) * X 1 * X 2
  have hhom : Q.IsHomogeneous 2 := by
    refine ((((((isHomogeneous_C _ a).mul ((isHomogeneous_X k 0).pow 2)).add
      ((isHomogeneous_C _ b).mul ((isHomogeneous_X k 1).pow 2))).add
      ((isHomogeneous_C _ c).mul ((isHomogeneous_X k 2).pow 2))).add
      (((isHomogeneous_C _ (2 * d)).mul (isHomogeneous_X k 0)).mul (isHomogeneous_X k 1))).add
      (((isHomogeneous_C _ (2 * e)).mul (isHomogeneous_X k 0)).mul (isHomogeneous_X k 2))).add
      (((isHomogeneous_C _ (2 * f)).mul (isHomogeneous_X k 1)).mul (isHomogeneous_X k 2))
  have hne : Q ≠ 0 := by
    intro h0
    have hval : ∀ x : Fin 3 → k, eval x Q = 0 := fun x => by rw [h0, map_zero]
    have ha : a = 0 := by simpa [Q] using hval ![1, 0, 0]
    have hb : b = 0 := by simpa [Q] using hval ![0, 1, 0]
    have hc : c = 0 := by simpa [Q] using hval ![0, 0, 1]
    have hd : d = 0 := by simpa [Q, ha, hb] using hval ![1, 1, 0]
    have he : e = 0 := by simpa [Q, ha, hc] using hval ![1, 0, 1]
    have hf : f = 0 := by simpa [Q, hb, hc] using hval ![0, 1, 1]
    simp [ha, hb, hc, hd, he, hf] at hdet
  have hdeg : Q.totalDegree = 2 := hhom.totalDegree hne
  refine ⟨fun hu => ?_, fun p q hpq => ?_⟩
  · obtain ⟨c', _, hc'⟩ := coeff_zero_of_isUnit hu
    rw [hc', totalDegree_C] at hdeg; omega
  · have hp0 : p ≠ 0 := fun h0 => hne (by rw [hpq, h0, zero_mul])
    have hq0 : q ≠ 0 := fun h0 => hne (by rw [hpq, h0, mul_zero])
    have hd : p.totalDegree + q.totalDegree = 2 := by
      have := MvPolynomial.totalDegree_mul_of_isDomain hp0 hq0
      rw [← hpq, hdeg] at this; exact this.symm
    rcases (by omega : p.totalDegree = 0 ∨ q.totalDegree = 0 ∨
        (p.totalDegree = 1 ∧ q.totalDegree = 1)) with hp | hq | ⟨hp1, hq1⟩
    · left
      have hpC := eq_C_of_totalDegree_eq_zero p hp
      have hc0 : coeff 0 p ≠ 0 := fun h0 => hp0 (by rw [hpC, h0, map_zero])
      rw [hpC]; exact (isUnit_iff_ne_zero.mpr hc0).map C
    · right
      have hqC := eq_C_of_totalDegree_eq_zero q hq
      have hc0 : coeff 0 q ≠ 0 := fun h0 => hq0 (by rw [hqC, h0, map_zero])
      rw [hqC]; exact (isUnit_iff_ne_zero.mpr hc0).map C
    · exfalso
      obtain ⟨pH, qH⟩ := totalDegree_eq_of_isHomogeneous_mul (hpq ▸ hhom) hp0 hq0
      rw [hp1] at pH; rw [hq1] at qH
      have hlin_form : ∀ (r : MvPolynomial (Fin 3) k), r.IsHomogeneous 1 →
          ∀ u v w : k, eval ![u, v, w] r =
            eval ![1, 0, 0] r * u + eval ![0, 1, 0] r * v + eval ![0, 0, 1] r * w := by
        intro r hr u v w
        have hsum : r = C (eval ![1, 0, 0] r) * X 0 + C (eval ![0, 1, 0] r) * X 1 +
            C (eval ![0, 0, 1] r) * X 2 := by
          ext m
          rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul]
          by_cases hm : m 0 + m 1 + m 2 = 1
          · have hcases : (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 0) ∨ (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 0) ∨
                (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1) := by omega
            have hev : ∀ (i : Fin 3),
                eval (fun l => if l = i then (1 : k) else 0) r = coeff (Finsupp.single i 1) r := by
              intro i; rw [MvPolynomial.eval_eq']
              rw [Finset.sum_eq_single (Finsupp.single i 1)]
              · have hp1 : ∏ l : Fin 3, (if l = i then (1 : k) else 0) ^ (Finsupp.single i 1) l = 1 := by
                  rw [Finset.prod_eq_single i]
                  · simp
                  · intro l _ hli; simp [hli]
                  · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
                rw [hp1, mul_one]
              · intro m' hm' hne'
                have hd' := hr (mem_support_iff.mp hm')
                rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hd'
                have hsum' : m' 0 + m' 1 + m' 2 = 1 := by simpa [Fin.sum_univ_three] using hd'
                have hj : ∃ j : Fin 3, j ≠ i ∧ m' j = 1 := by
                  fin_cases i <;> by_contra h' <;> push Not at h'
                  · have : m' = Finsupp.single 0 1 := by
                      ext l; fin_cases l
                      · have := h' 1 (by decide); have := h' 2 (by decide); simp; omega
                      · have := h' 1 (by decide); simp; omega
                      · have := h' 2 (by decide); simp; omega
                    exact hne' this
                  · have : m' = Finsupp.single 1 1 := by
                      ext l; fin_cases l
                      · have := h' 0 (by decide); simp; omega
                      · have := h' 0 (by decide); have := h' 2 (by decide); simp; omega
                      · have := h' 2 (by decide); simp; omega
                    exact hne' this
                  · have : m' = Finsupp.single 2 1 := by
                      ext l; fin_cases l
                      · have := h' 0 (by decide); simp; omega
                      · have := h' 1 (by decide); simp; omega
                      · have := h' 0 (by decide); have := h' 1 (by decide); simp; omega
                    exact hne' this
                obtain ⟨j, hji, hmj⟩ := hj
                have : ∏ l : Fin 3, (if l = i then (1 : k) else 0) ^ m' l = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji, hmj])
                rw [this, mul_zero]
              · intro hnot; simp [notMem_support_iff.mp hnot]
            have e0 : eval ![1, 0, 0] r = coeff (Finsupp.single 0 1) r := by
              rw [← hev 0]; congr 2; funext l; fin_cases l <;> simp
            have e1 : eval ![0, 1, 0] r = coeff (Finsupp.single 1 1) r := by
              rw [← hev 1]; congr 2; funext l; fin_cases l <;> simp
            have e2 : eval ![0, 0, 1] r = coeff (Finsupp.single 2 1) r := by
              rw [← hev 2]; congr 2; funext l; fin_cases l <;> simp
            rw [e0, e1, e2]
            have n01 : (Finsupp.single (1 : Fin 3) 1) ≠ Finsupp.single 0 1 := by
              intro h; have := Finsupp.ext_iff.mp h 0; simp at this
            have n02 : (Finsupp.single (2 : Fin 3) 1) ≠ Finsupp.single 0 1 := by
              intro h; have := Finsupp.ext_iff.mp h 0; simp at this
            have n12 : (Finsupp.single (2 : Fin 3) 1) ≠ Finsupp.single 1 1 := by
              intro h; have := Finsupp.ext_iff.mp h 1; simp at this
            rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
            · have hm0 : m = Finsupp.single 0 1 := by ext l; fin_cases l <;> simp [h0, h1, h2]
              subst hm0; simp [coeff_X, n01, n02]
            · have hm1 : m = Finsupp.single 1 1 := by ext l; fin_cases l <;> simp [h0, h1, h2]
              subst hm1; simp [coeff_X, n01.symm, n12]
            · have hm2 : m = Finsupp.single 2 1 := by ext l; fin_cases l <;> simp [h0, h1, h2]
              subst hm2; simp [coeff_X, n02.symm, n12.symm]
          · have hz : coeff m r = 0 := by
              by_contra hne'
              have := hr hne'
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
              exact hm (by simpa [Fin.sum_univ_three] using this)
            have n0 : Finsupp.single (0 : Fin 3) 1 ≠ m := fun h => hm (by simp [← h])
            have n1 : Finsupp.single (1 : Fin 3) 1 ≠ m := fun h => hm (by simp [← h])
            have n2 : Finsupp.single (2 : Fin 3) 1 ≠ m := fun h => hm (by simp [← h])
            simp [hz, coeff_X, n0, n1, n2]
        rw [hsum]; simp
      set p0 := eval ![1, 0, 0] p; set p1 := eval ![0, 1, 0] p; set p2 := eval ![0, 0, 1] p
      set q0 := eval ![1, 0, 0] q; set q1 := eval ![0, 1, 0] q; set q2 := eval ![0, 0, 1] q
      have hfac : ∀ u v w : k,
          a * u ^ 2 + b * v ^ 2 + c * w ^ 2 + 2 * d * u * v + 2 * e * u * w + 2 * f * v * w =
          (p0 * u + p1 * v + p2 * w) * (q0 * u + q1 * v + q2 * w) := by
        intro u v w
        have := congrArg (eval ![u, v, w]) hpq
        rw [map_mul, hlin_form p pH, hlin_form q qH] at this
        simpa [Q] using this
      have ha_eq : a = p0 * q0 := by simpa using hfac 1 0 0
      have hb_eq : b = p1 * q1 := by simpa using hfac 0 1 0
      have hc_eq : c = p2 * q2 := by simpa using hfac 0 0 1
      have hd_eq : 2 * d = p0 * q1 + p1 * q0 := by
        have := hfac 1 1 0; linear_combination this - ha_eq - hb_eq
      have he_eq : 2 * e = p0 * q2 + p2 * q0 := by
        have := hfac 1 0 1; linear_combination this - ha_eq - hc_eq
      have hf_eq : 2 * f = p1 * q2 + p2 * q1 := by
        have := hfac 0 1 1; linear_combination this - hb_eq - hc_eq
      apply hdet
      have h8 : 4 * (a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2) = 0 := by
        have : 4 * (a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2) =
            4 * a * b * c + (2 * d) * (2 * e) * (2 * f) - a * (2 * f) ^ 2 -
            b * (2 * e) ^ 2 - c * (2 * d) ^ 2 := by ring
        rw [this, ha_eq, hb_eq, hc_eq, hd_eq, he_eq, hf_eq]
        ring
      exact (mul_eq_zero.mp h8).resolve_left (by norm_num : (4 : k) ≠ 0)



theorem eval_mv_aeval_3 {k : Type*} [Field k] {n : ℕ}
    (p : MvPolynomial (Fin n) k) (φ : Fin n → MvPolynomial (Fin 3) k) (x : Fin 3 → k) :
    eval x (MvPolynomial.aeval φ p) = eval (fun i => eval x (φ i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha, aeval_X, eval_X]

theorem eval_mv_aeval_4 {k : Type*} [Field k] {n : ℕ}
    (p : MvPolynomial (Fin n) k) (φ : Fin n → MvPolynomial (Fin 4) k) (x : Fin 4 → k) :
    eval x (MvPolynomial.aeval φ p) = eval (fun i => eval x (φ i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha, aeval_X, eval_X]

theorem eval_poly_aeval_3 {k : Type*} [Field k]
    (p : MvPolynomial (Fin 3) k) (φ : Fin 3 → Polynomial k) (t : k) :
    (MvPolynomial.aeval φ p).eval t = eval (fun i => (φ i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
  | mul_X a i ha => rw [map_mul, Polynomial.eval_mul, map_mul, ha, aeval_X, eval_X]

theorem eval_poly_aeval_4 {k : Type*} [Field k]
    (p : MvPolynomial (Fin 4) k) (φ : Fin 4 → Polynomial k) (t : k) :
    (MvPolynomial.aeval φ p).eval t = eval (fun i => (φ i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
  | mul_X a i ha => rw [map_mul, Polynomial.eval_mul, map_mul, ha, aeval_X, eval_X]

theorem aeval_smul_hom {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]
    {n : ℕ} (p : MvPolynomial (Fin n) k) (d : ℕ) (hp : p.IsHomogeneous d)
    (s : R) (φ : Fin n → R) :
    MvPolynomial.aeval (fun i => s * φ i) p = s ^ d * MvPolynomial.aeval φ p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := hp (mem_support_iff.mp hm)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hsum : (∑ i : Fin n, m i) = d := by
    rw [← hd, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]; simp
  rw [hsum]; ring

theorem isHomogeneous_mv_aeval {k : Type*} [Field k] {n m : ℕ}
    (p : MvPolynomial (Fin n) k) (d dp : ℕ) (hp : p.IsHomogeneous d)
    (φ : Fin n → MvPolynomial (Fin m) k) (hφ : ∀ i, (φ i).IsHomogeneous dp) :
    (MvPolynomial.aeval φ p).IsHomogeneous (d * dp) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  have hd := hp (mem_support_iff.mp hμ)
  have hprod := IsHomogeneous.prod Finset.univ _ _ fun i _ => (hφ i).pow (μ i)
  have hsum : (∑ i : Fin n, dp * μ i) = d * dp := by
    rw [← Finset.mul_sum, mul_comm]
    congr 1
    rw [← hd, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]; simp
  rw [hsum] at hprod
  simpa using (isHomogeneous_C _ _).mul hprod

theorem poly_natDegree_aeval_le {k : Type*} [Field k] {n : ℕ}
    (p : MvPolynomial (Fin n) k) (d dp : ℕ) (hp : p.IsHomogeneous d)
    (φ : Fin n → Polynomial k) (hφ : ∀ i, (φ i).natDegree ≤ dp) :
    (MvPolynomial.aeval φ p).natDegree ≤ d * dp := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun μ hμ => ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (algebraMap k (Polynomial k) (coeff μ p)).natDegree = 0 := by
    rw [Polynomial.algebraMap_eq]; exact Polynomial.natDegree_C _
  rw [h1, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ =>
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ (hφ i))).trans ?_
  rw [← Finset.sum_mul]
  have hd := hp (mem_support_iff.mp hμ)
  have hsum : (∑ i : Fin n, μ i) = d := by
    rw [← hd, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]; simp
  rw [hsum]

theorem irreducible_of_param_cubic {k : Type*} [Field k]
    (P : MvPolynomial (Fin 3) k) (hP : P.IsHomogeneous 3) (hP0 : P ≠ 0)
    (u v w : Polynomial k)
    (hvan : MvPolynomial.aeval ![u, v, w] P = 0)
    (hlin : ∀ a b c : k, a • u + b • v + c • w = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (hquad : ∀ a b c d e f : k,
      a • u ^ 2 + b • v ^ 2 + c • w ^ 2 + d • (u * v) + e • (u * w) + f • (v * w) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0) :
    Irreducible P := by
  have hdeg : P.totalDegree = 3 := hP.totalDegree hP0
  refine ⟨fun hu => ?_, fun p q hpq => ?_⟩
  · obtain ⟨c', _, hc'⟩ := coeff_zero_of_isUnit hu
    rw [hc', totalDegree_C] at hdeg; omega
  · have hp0 : p ≠ 0 := fun h0 => hP0 (by rw [hpq, h0, zero_mul])
    have hq0 : q ≠ 0 := fun h0 => hP0 (by rw [hpq, h0, mul_zero])
    have hd : p.totalDegree + q.totalDegree = 3 := by
      have := MvPolynomial.totalDegree_mul_of_isDomain hp0 hq0
      rw [← hpq, hdeg] at this; exact this.symm
    obtain ⟨pH, qH⟩ := totalDegree_eq_of_isHomogeneous_mul (hpq ▸ hP) hp0 hq0
    have hno1 : ∀ r : MvPolynomial (Fin 3) k, r.IsHomogeneous 1 → r ≠ 0 →
        MvPolynomial.aeval ![u, v, w] r ≠ 0 := by
      intro r hr hr0 h0
      have hform : r = C (coeff (Finsupp.single 0 1) r) * X 0 +
          C (coeff (Finsupp.single 1 1) r) * X 1 +
          C (coeff (Finsupp.single 2 1) r) * X 2 := by
        ext m
        have hm := hr
        by_cases hsum : m 0 + m 1 + m 2 = 1
        · have hcases : (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 0) ∨ (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 0) ∨
              (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1) := by omega
          rcases hcases with ⟨h0', h1', h2'⟩ | ⟨h0', h1', h2'⟩ | ⟨h0', h1', h2'⟩
          · have hm0 : m = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0', h1', h2']
            subst hm0
            have hne1 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 0 1 := fun h => by
              have := Finsupp.ext_iff.mp h 0; simp at this
            have hne2 : Finsupp.single (2 : Fin 3) 1 ≠ Finsupp.single 0 1 := fun h => by
              have := Finsupp.ext_iff.mp h 0; simp at this
            simp [coeff_X, hne1, hne2]
          · have hm1 : m = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0', h1', h2']
            subst hm1
            have hne0 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 1 1 := fun h => by
              have := Finsupp.ext_iff.mp h 1; simp at this
            have hne2 : Finsupp.single (2 : Fin 3) 1 ≠ Finsupp.single 1 1 := fun h => by
              have := Finsupp.ext_iff.mp h 1; simp at this
            simp [coeff_X, hne0, hne2]
          · have hm2 : m = Finsupp.single 2 1 := by ext i; fin_cases i <;> simp [h0', h1', h2']
            subst hm2
            have hne0 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 2 1 := fun h => by
              have := Finsupp.ext_iff.mp h 2; simp at this
            have hne1 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 2 1 := fun h => by
              have := Finsupp.ext_iff.mp h 2; simp at this
            simp [coeff_X, hne0, hne1]
        · have hz : coeff m r = 0 := by
            by_contra hne
            have := hr hne
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
            exact hsum (by simpa [Fin.sum_univ_three] using this)
          have n0 : Finsupp.single (0 : Fin 3) 1 ≠ m := fun h => hsum (by simp [← h])
          have n1 : Finsupp.single (1 : Fin 3) 1 ≠ m := fun h => hsum (by simp [← h])
          have n2 : Finsupp.single (2 : Fin 3) 1 ≠ m := fun h => hsum (by simp [← h])
          simp [hz, coeff_X, n0, n1, n2]
      rw [hform] at h0
      have h0' : coeff (Finsupp.single 0 1) r • u + coeff (Finsupp.single 1 1) r • v +
          coeff (Finsupp.single 2 1) r • w = 0 := by
        simpa [Polynomial.smul_eq_C_mul] using h0
      obtain ⟨c0, c1, c2⟩ := hlin _ _ _ h0'
      apply hr0; rw [hform, c0, c1, c2]; simp
    have hno2 : ∀ r : MvPolynomial (Fin 3) k, r.IsHomogeneous 2 → r ≠ 0 →
        MvPolynomial.aeval ![u, v, w] r ≠ 0 := by
      intro r hr hr0 h0
      let m3 : ℕ → ℕ → ℕ → (Fin 3 →₀ ℕ) := fun a b c =>
        Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
      have hcm3 : ∀ a b c a' b' c',
          coeff (m3 a b c) (X 0 ^ a' * X 1 ^ b' * X 2 ^ c' : MvPolynomial (Fin 3) k) =
            if a = a' ∧ b = b' ∧ c = c' then 1 else 0 := by
        intro a b c a' b' c'
        simp only [X_pow_eq_monomial, monomial_mul, mul_one, coeff_monomial]
        have heq : (Finsupp.single 0 a' + Finsupp.single 1 b' + Finsupp.single 2 c' = m3 a b c) ↔
            (a = a' ∧ b = b' ∧ c = c') := by
          constructor
          · intro h
            exact ⟨by simpa [m3] using (Finsupp.ext_iff.mp h 0).symm,
                   by simpa [m3] using (Finsupp.ext_iff.mp h 1).symm,
                   by simpa [m3] using (Finsupp.ext_iff.mp h 2).symm⟩
          · rintro ⟨rfl, rfl, rfl⟩; rfl
        simp [heq]
      have hform : r =
          C (coeff (m3 2 0 0) r) * (X 0 ^ 2 * X 1 ^ 0 * X 2 ^ 0) +
          C (coeff (m3 0 2 0) r) * (X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 0) +
          C (coeff (m3 0 0 2) r) * (X 0 ^ 0 * X 1 ^ 0 * X 2 ^ 2) +
          C (coeff (m3 1 1 0) r) * (X 0 ^ 1 * X 1 ^ 1 * X 2 ^ 0) +
          C (coeff (m3 1 0 1) r) * (X 0 ^ 1 * X 1 ^ 0 * X 2 ^ 1) +
          C (coeff (m3 0 1 1) r) * (X 0 ^ 0 * X 1 ^ 1 * X 2 ^ 1) := by
        ext m
        have hm_eq : m = m3 (m 0) (m 1) (m 2) := by ext i; fin_cases i <;> simp [m3]
        rw [hm_eq]
        simp only [coeff_add, coeff_C_mul, hcm3]
        by_cases hsum : m 0 + m 1 + m 2 = 2
        · have hcases : (m 0 = 2 ∧ m 1 = 0 ∧ m 2 = 0) ∨ (m 0 = 0 ∧ m 1 = 2 ∧ m 2 = 0) ∨
              (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 2) ∨ (m 0 = 1 ∧ m 1 = 1 ∧ m 2 = 0) ∨
              (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 1) ∨ (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 1) := by omega
          rcases hcases with ⟨h0', h1', h2'⟩ | ⟨h0', h1', h2'⟩ | ⟨h0', h1', h2'⟩ |
            ⟨h0', h1', h2'⟩ | ⟨h0', h1', h2'⟩ | ⟨h0', h1', h2'⟩
          all_goals rw [h0', h1', h2']; norm_num
        · have hz : coeff (m3 (m 0) (m 1) (m 2)) r = 0 := by
            by_contra hne
            have := hr (by rwa [← hm_eq] at hne)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
            exact hsum (by simpa [Fin.sum_univ_three] using this)
          rw [hz]
          have hneq : ∀ a' b' c', a' + b' + c' = 2 → ¬(m 0 = a' ∧ m 1 = b' ∧ m 2 = c') := by
            intro a' b' c' hs ⟨h0', h1', h2'⟩; omega
          simp only [hneq _ _ _ (by norm_num : 2 + 0 + 0 = 2),
            hneq _ _ _ (by norm_num : 0 + 2 + 0 = 2),
            hneq _ _ _ (by norm_num : 0 + 0 + 2 = 2),
            hneq _ _ _ (by norm_num : 1 + 1 + 0 = 2),
            hneq _ _ _ (by norm_num : 1 + 0 + 1 = 2),
            hneq _ _ _ (by norm_num : 0 + 1 + 1 = 2),
            ↓reduceIte, mul_zero, add_zero]
      rw [hform] at h0
      have h0' : coeff (m3 2 0 0) r • u ^ 2 + coeff (m3 0 2 0) r • v ^ 2 +
          coeff (m3 0 0 2) r • w ^ 2 + coeff (m3 1 1 0) r • (u * v) +
          coeff (m3 1 0 1) r • (u * w) + coeff (m3 0 1 1) r • (v * w) = 0 := by
        simpa [Polynomial.smul_eq_C_mul] using h0
      obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hquad _ _ _ _ _ _ h0'
      apply hr0; rw [hform, c0, c1, c2, c3, c4, c5]; simp
    have hmul0 : MvPolynomial.aeval ![u, v, w] p * MvPolynomial.aeval ![u, v, w] q = 0 := by
      rw [← map_mul, ← hpq, hvan]
    rcases (by omega : p.totalDegree = 0 ∨ q.totalDegree = 0 ∨
        (p.totalDegree = 1 ∧ q.totalDegree = 2) ∨
        (p.totalDegree = 2 ∧ q.totalDegree = 1)) with hp | hq | ⟨hp1, hq2⟩ | ⟨hp2, hq1⟩
    · left; have hpC := eq_C_of_totalDegree_eq_zero p hp
      have hc0 : coeff 0 p ≠ 0 := fun h0 => hp0 (by rw [hpC, h0, map_zero])
      rw [hpC]; exact (isUnit_iff_ne_zero.mpr hc0).map C
    · right; have hqC := eq_C_of_totalDegree_eq_zero q hq
      have hc0 : coeff 0 q ≠ 0 := fun h0 => hq0 (by rw [hqC, h0, map_zero])
      rw [hqC]; exact (isUnit_iff_ne_zero.mpr hc0).map C
    · exfalso; rw [hp1] at pH; rw [hq2] at qH
      exact (mul_eq_zero.mp hmul0).elim (hno1 p pH hp0) (hno2 q qH hq0)
    · exfalso; rw [hp2] at pH; rw [hq1] at qH
      exact (mul_eq_zero.mp hmul0).elim (hno2 p pH hp0) (hno1 q qH hq0)

theorem irreducible_cusp_cubic {k : Type*} [Field k] :
    Irreducible (X 1 ^ 3 - X 0 ^ 2 * X 2 : MvPolynomial (Fin 3) k) := by
  have hhom : (X 1 ^ 3 - X 0 ^ 2 * X 2 : MvPolynomial (Fin 3) k).IsHomogeneous 3 :=
    ((isHomogeneous_X k 1).pow 3).sub (((isHomogeneous_X k 0).pow 2).mul (isHomogeneous_X k 2))
  have hne : (X 1 ^ 3 - X 0 ^ 2 * X 2 : MvPolynomial (Fin 3) k) ≠ 0 := by
    intro h0; have := congrArg (eval ![0, 1, 0]) h0; simp at this
  refine irreducible_of_param_cubic _ hhom hne (Polynomial.X ^ 3) (Polynomial.X ^ 2) 1 ?_ ?_ ?_
  · simp; ring
  · intro a b c h
    have hc : ∀ n : ℕ, (a • Polynomial.X ^ 3 + b • Polynomial.X ^ 2 + c • (1 : Polynomial k)).coeff n = 0 :=
      fun n => by simpa using congrArg (fun p : Polynomial k => p.coeff n) h
    refine ⟨?_, ?_, ?_⟩
    · simpa [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hc 3
    · simpa [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hc 2
    · simpa [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hc 0
  · intro a b c d e f h
    have h' : Polynomial.C a * Polynomial.X ^ 6 + Polynomial.C d * Polynomial.X ^ 5 +
        Polynomial.C b * Polynomial.X ^ 4 + Polynomial.C e * Polynomial.X ^ 3 +
        Polynomial.C f * Polynomial.X ^ 2 + Polynomial.C c = 0 := by
      simp only [Polynomial.smul_eq_C_mul] at h
      linear_combination h
    have hc : ∀ n : ℕ, (Polynomial.C a * Polynomial.X ^ 6 + Polynomial.C d * Polynomial.X ^ 5 +
        Polynomial.C b * Polynomial.X ^ 4 + Polynomial.C e * Polynomial.X ^ 3 +
        Polynomial.C f * Polynomial.X ^ 2 + Polynomial.C c).coeff n = 0 :=
      fun n => by simpa using congrArg (fun p : Polynomial k => p.coeff n) h'
    exact ⟨by simpa [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hc 6,
           by simpa [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hc 4,
           by simpa [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hc 0,
           by simpa [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hc 5,
           by simpa [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hc 3,
           by simpa [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hc 2⟩

theorem irreducible_cusp_cubic' {k : Type*} [Field k] :
    Irreducible (X 1 ^ 3 - X 0 * X 2 ^ 2 : MvPolynomial (Fin 3) k) := by
  have hhom : (X 1 ^ 3 - X 0 * X 2 ^ 2 : MvPolynomial (Fin 3) k).IsHomogeneous 3 :=
    ((isHomogeneous_X k 1).pow 3).sub ((isHomogeneous_X k 0).mul ((isHomogeneous_X k 2).pow 2))
  have hne : (X 1 ^ 3 - X 0 * X 2 ^ 2 : MvPolynomial (Fin 3) k) ≠ 0 := by
    intro h0; have := congrArg (eval ![0, 1, 0]) h0; simp at this
  refine irreducible_of_param_cubic _ hhom hne (Polynomial.X ^ 3) (Polynomial.X ^ 1) 1 ?_ ?_ ?_
  · simp
  · intro a b c h
    have hc : ∀ n : ℕ, (a • Polynomial.X ^ 3 + b • Polynomial.X ^ 1 + c • (1 : Polynomial k)).coeff n = 0 :=
      fun n => by simpa using congrArg (fun p : Polynomial k => p.coeff n) h
    refine ⟨?_, ?_, ?_⟩
    · simpa [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hc 3
    · simpa [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hc 1
    · simpa [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hc 0
  · intro a b c d e f h
    have h' : Polynomial.C a * Polynomial.X ^ 6 + Polynomial.C d * Polynomial.X ^ 4 +
        Polynomial.C e * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
        Polynomial.C f * Polynomial.X ^ 1 + Polynomial.C c = 0 := by
      simp only [Polynomial.smul_eq_C_mul] at h
      linear_combination h
    have hc : ∀ n : ℕ, (Polynomial.C a * Polynomial.X ^ 6 + Polynomial.C d * Polynomial.X ^ 4 +
        Polynomial.C e * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
        Polynomial.C f * Polynomial.X ^ 1 + Polynomial.C c).coeff n = 0 :=
      fun n => by simpa using congrArg (fun p : Polynomial k => p.coeff n) h'
    exact ⟨by simpa [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hc 6,
           by simpa [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hc 2,
           by simpa [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hc 0,
           by simpa [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hc 4,
           by simpa [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hc 3,
           by simpa [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] using hc 1⟩


theorem case1_c0_ne_zero {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 0 < e) (hg : g.IsHomogeneous e)
    (c0 c1 c2 c3 : k) (hc0 : c0 ≠ 0)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 c3 * Qp k + Bp k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x)) :
    False := by
  set f := Lp c0 c1 c2 c3 * Qp k + Bp k
  by_cases h123 : c1 = 0 ∧ c2 = 0 ∧ c3 = 0
  · rcases h123 with ⟨rfl, rfl, rfl⟩
    refine no_disjoint_line f g e he hg hfg ![0, 1, 0, 0] ![0, 0, 1, 0] ?_ ?_ ?_
    · intro u v huv
      have e1 := congrFun huv 1; have e2 := congrFun huv 2
      simp at e1 e2; exact ⟨e1, e2⟩
    · intro u v; simp [f]
    · intro u v huv hon
      rcases huv with hu | hv
      · exact not_on_of_x0_zero_x1_ne (by simp) (by simpa using hu) hon
      · exact not_on_of_x0_zero_x2_ne (by simp) (by simpa using hv) hon
  · set Pdet : Polynomial k :=
      Polynomial.C (c0 * c2 - c1) +
      Polynomial.C (c0 * c3 + c1 * c2 + 1) * Polynomial.X +
      Polynomial.C (c1 * c3 - 2 * c2) * Polynomial.X ^ 2 +
      Polynomial.C (c2 ^ 2 - 2 * c3) * Polynomial.X ^ 3 +
      Polynomial.C (2 * c2 * c3) * Polynomial.X ^ 4 +
      Polynomial.C (c3 ^ 2) * Polynomial.X ^ 5
    have hhas : ∃ i j : ℕ, i < j ∧ Pdet.coeff i ≠ 0 ∧ Pdet.coeff j ≠ 0 := by
      have hc : ∀ n, Pdet.coeff n =
          if n = 0 then c0 * c2 - c1
          else if n = 1 then c0 * c3 + c1 * c2 + 1
          else if n = 2 then c1 * c3 - 2 * c2
          else if n = 3 then c2 ^ 2 - 2 * c3
          else if n = 4 then 2 * c2 * c3
          else if n = 5 then c3 ^ 2 else 0 := by
        intro n
        simp only [Pdet, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
        split_ifs <;> first | omega | ring
      by_cases hc3 : c3 ≠ 0
      · by_cases h1 : c0 * c3 + c1 * c2 + 1 ≠ 0
        · exact ⟨1, 5, by norm_num, by simpa [hc] using h1, by simpa [hc] using pow_ne_zero 2 hc3⟩
        · push Not at h1
          by_cases h2 : c2 ≠ 0
          · refine ⟨4, 5, by norm_num, ?_, by simpa [hc] using pow_ne_zero 2 hc3⟩
            simpa [hc] using mul_ne_zero (mul_ne_zero two_ne_zero h2) hc3
          · push Not at h2; subst h2
            refine ⟨3, 5, by norm_num, ?_, by simpa [hc] using pow_ne_zero 2 hc3⟩
            simpa [hc] using mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hc3
      · push Not at hc3; subst hc3
        by_cases hc2 : c2 ≠ 0
        · refine ⟨2, 3, by norm_num, ?_, ?_⟩
          · simpa [hc] using mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hc2
          · simpa [hc] using pow_ne_zero 2 hc2
        · push Not at hc2; subst hc2
          have hc1 : c1 ≠ 0 := by tauto
          refine ⟨0, 1, by norm_num, ?_, ?_⟩
          · simpa [hc] using neg_ne_zero.mpr hc1
          · simpa [hc] using one_ne_zero
    obtain ⟨t, ht0, hPt⟩ := exists_ne_zero_root Pdet hhas
    set a := c0 * t
    set b := t - c1
    set c := (0 : k)
    set d := (c1 * t - c0) / 2
    set e_q := (c2 * t + c3 * t ^ 2 - 1) / 2
    set f_q := -(c2 + c3 * t) / 2
    have hdet_eq : a * b * c + 2 * d * e_q * f_q - a * f_q ^ 2 - b * e_q ^ 2 - c * d ^ 2 = 0 := by
      have : 4 * (a * b * c + 2 * d * e_q * f_q - a * f_q ^ 2 - b * e_q ^ 2 - c * d ^ 2) =
          -Pdet.eval t := by
        simp only [a, b, c, d, e_q, f_q, Pdet, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
        ring
      rw [hPt, neg_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (by norm_num : (4 : k) ≠ 0)
    refine conic_pencil_contra f g e he hg hfg (fun x => ![x 0, x 1, x 2, t * x 2])
      (fun x y => by funext i; fin_cases i <;> simp <;> ring)
      (fun s x => by funext i; fin_cases i <;> simp <;> ring)
      (fun x hx => by
        have e0 := congrFun hx 0; have e1 := congrFun hx 1; have e2 := congrFun hx 2
        simp at e0 e1 e2
        funext i; fin_cases i <;> simp [e0, e1, e2])
      a b c d e_q f_q ?_ hdet_eq ⟨1, 0, by simp [a, hc0, ht0]; exact ⟨hc0, ht0⟩⟩ ![1, t, t ^ 3] ?_ ?_
    · intro u v w
      simp only [f, map_add, map_mul, eval_Lp, eval_Qp, eval_Bp, a, b, c, d, e_q, f_q,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    ·
      set Lv := c0 + c1 * t + c2 * t ^ 3 + c3 * t ^ 4
      by_contra hall; push Not at hall
      have hdu : 2 * a * 1 + 2 * d * t + 2 * e_q * t ^ 3 = 0 := hall.1
      have hdv : 2 * d * 1 + 2 * b * t + 2 * f_q * t ^ 3 = 0 := hall.2.1
      have h1 : t * Lv - t ^ 3 = 0 := by
        have := hdu; simp only [a, d, e_q, Lv] at this ⊢; linear_combination this
      have h2 : -Lv + 2 * t ^ 2 = 0 := by
        have := hdv; simp only [b, d, f_q, Lv] at this ⊢; linear_combination this
      have : t ^ 3 = 0 := by linear_combination h1 + t * h2
      exact ht0 (pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp this)
    · intro u v w hK hon
      rcases onC_iff _ |>.mp hon with ⟨hne, hQ, hA, hD⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hQ hA hD
      by_cases hw : w = 0
      · subst hw
        have hu0 : u = 0 ∧ v = 0 := by
          simp only [mul_zero] at hQ hA hD
          have hv0 : v = 0 := by simpa using hA
          subst hv0
          have : a * u ^ 2 = 0 := by simpa [a, b, c, d, e_q, f_q] using hK
          exact ⟨pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp
            ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hc0 ht0)), rfl⟩
        left; funext i; fin_cases i <;> simp [hu0.1, hu0.2]
      · right
        have hv : v = t * u := by
          have : w * (t * u - v) = 0 := by linear_combination hQ
          exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw)).symm
        have hu_ne : u ≠ 0 := by
          intro hu0; subst hu0; simp at hv; subst hv
          rw [onC_iff] at hon
          have := hon.2.2.2; simp at this
          exact hw this
        refine ⟨u, ?_⟩
        have hw_eq : w = u * t ^ 3 := by
          have : u ^ 2 * (u * t ^ 3 - w) = 0 := by
            rw [hv] at hA; linear_combination hA
          exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hu_ne))).symm
        funext i; fin_cases i <;> simp [hv, hw_eq] <;> ring

set_option maxHeartbeats 400000 in
theorem case1_c0_c3_zero {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 0 < e) (hg : g.IsHomogeneous e)
    (c1 c2 : k)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp 0 c1 c2 0 * Qp k + Bp k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x)) :
    False := by
  classical
  set f := Lp 0 c1 c2 0 * Qp k + Bp k
  by_cases h12 : c1 = 0 ∧ c2 = 0
  · rcases h12 with ⟨rfl, rfl⟩
    refine no_disjoint_line f g e he hg hfg ![0, 1, 0, 0] ![0, 0, 1, 0] ?_ ?_ ?_
    · intro u v huv
      have e1 := congrFun huv 1; have e2 := congrFun huv 2
      simp at e1 e2; exact ⟨e1, e2⟩
    · intro u v; simp [f]
    · intro u v huv hon
      exact huv.elim (fun hu => not_on_of_x0_zero_x1_ne (by simp) (by simpa using hu) hon)
        (fun hv => not_on_of_x0_zero_x2_ne (by simp) (by simpa using hv) hon)
  ·
    set q2 : MvPolynomial (Fin 3) k := C c1 * X 0 * X 2 + C c2 * X 1 * X 2 - X 1 ^ 2
    set q3 : MvPolynomial (Fin 3) k := X 0 * (X 0 * X 2 - C c1 * X 0 * X 1 - C c2 * X 1 ^ 2)
    set G : MvPolynomial (Fin 3) k := MvPolynomial.aeval ![-q3, X 0 * q2, X 1 * q2, X 2 * q2] g
    set C1 : MvPolynomial (Fin 3) k := X 1 ^ 3 - X 0 * X 2 ^ 2
    have hq2_hom : q2.IsHomogeneous 2 :=
      ((((isHomogeneous_C _ c1).mul (isHomogeneous_X k 0)).mul (isHomogeneous_X k 2)).add
        (((isHomogeneous_C _ c2).mul (isHomogeneous_X k 1)).mul (isHomogeneous_X k 2))).sub
        ((isHomogeneous_X k 1).pow 2)
    have hq3_hom : q3.IsHomogeneous 3 :=
      (isHomogeneous_X k 0).mul
        ((((isHomogeneous_X k 0).mul (isHomogeneous_X k 2)).sub
          (((isHomogeneous_C _ c1).mul (isHomogeneous_X k 0)).mul (isHomogeneous_X k 1))).sub
          ((isHomogeneous_C _ c2).mul ((isHomogeneous_X k 1).pow 2)))
    have hG_hom : G.IsHomogeneous (e * 3) :=
      isHomogeneous_mv_aeval g e 3 hg _ fun i => by
        fin_cases i
        · exact hq3_hom.neg
        · exact (isHomogeneous_X k 0).mul hq2_hom
        · exact (isHomogeneous_X k 1).mul hq2_hom
        · exact (isHomogeneous_X k 2).mul hq2_hom
    have hG_on_f : ∀ x : Fin 3 → k,
        eval ![-eval x q3, x 0 * eval x q2, x 1 * eval x q2, x 2 * eval x q2] f = 0 := by
      intro x; simp [f, q2, q3]; ring
    have hG_zero : ∀ x : Fin 3 → k, eval x G = 0 → eval x C1 = 0 ∨ eval x q2 = 0 := by
      intro x hx
      by_cases hq : eval x q2 = 0
      · exact Or.inr hq
      · left
        rw [eval_mv_aeval_3] at hx
        have hx' : eval ![-eval x q3, x 0 * eval x q2, x 1 * eval x q2, x 2 * eval x q2] g = 0 := by
          exact (congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp)).trans hx
        have hne : (![-eval x q3, x 0 * eval x q2, x 1 * eval x q2, x 2 * eval x q2] : Fin 4 → k) ≠ 0 := by
          intro h0
          have e1 := congrFun h0 1; have e2 := congrFun h0 2; have e3 := congrFun h0 3
          simp [hq] at e1 e2 e3
          exact hq (by simp [q2, e1, e2, e3])
        have hon := (hfg _ hne).mp ⟨hG_on_f x, hx'⟩
        have hD := (onC_iff _ |>.mp hon).2.2.2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hD
        have : eval x q2 ^ 3 * eval x C1 = 0 := by
          simp only [C1, map_sub, map_pow, map_mul, eval_X]
          linear_combination hD
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hq)
    have hG_ne : G ≠ 0 := by
      intro h0
      set Pq : Polynomial k := Polynomial.C (c1 + c2) * Polynomial.X - 1
      set Pc : Polynomial k := 1 - Polynomial.X ^ 2
      have hPc : Pc ≠ 0 := by
        intro hp; have := congrArg (Polynomial.eval 0) hp; simp [Pc] at this
      have hfin : ∃ t : k, t ^ 2 ≠ 1 ∧ (c1 + c2) * t ≠ 1 := by
        have hS : ({1, -1} : Finset k).card = 2 := by
          rw [Finset.card_pair (by norm_num : (1 : k) ≠ -1)]
        have hinf : Set.Infinite (Set.univ \ (({1, -1, (c1 + c2)⁻¹} : Finset k) : Set k)) :=
          Set.infinite_univ.sdiff (Finset.finite_toSet _)
        obtain ⟨t, ht⟩ := hinf.nonempty
        simp only [Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton, not_or] at ht
        refine ⟨t, fun h => ?_, fun h => ?_⟩
        · have : (t - 1) * (t + 1) = 0 := by linear_combination h
          rcases mul_eq_zero.mp this with h1 | h2
          · exact ht.1 (sub_eq_zero.mp h1)
          · exact ht.2.1 (by linear_combination h2)
        · have hne0 : c1 + c2 ≠ 0 := fun hz => by rw [hz, zero_mul] at h; exact zero_ne_one h
          apply ht.2.2; field_simp; linear_combination h
      obtain ⟨t, ht1, ht2⟩ := hfin
      have hv := congrArg (eval ![1, 1, t]) h0
      rw [map_zero] at hv
      have hq : eval ![1, 1, t] q2 ≠ 0 := by
        simp [q2]; intro h; apply ht2; linear_combination h
      have hc : eval ![1, 1, t] C1 ≠ 0 := by
        simp [C1]; intro h; apply ht1; linear_combination -h
      rcases hG_zero ![1, 1, t] hv with h | h
      · exact hc h
      · exact hq h
    by_cases hc1 : c1 = 0
    · subst hc1
      have hc2 : c2 ≠ 0 := by tauto
      have hsub3 : ∀ x : Fin 3 → k, eval x G = 0 →
          eval x C1 = 0 ∨ eval x (X 1 : MvPolynomial (Fin 3) k) = 0 ∨
          eval x (C c2 * X 2 - X 1 : MvPolynomial (Fin 3) k) = 0 := by
        intro x hx
        rcases hG_zero x hx with h | h
        · exact Or.inl h
        · right; simp [q2] at h
          have : x 1 * (c2 * x 2 - x 1) = 0 := by linear_combination h
          rcases mul_eq_zero.mp this with h1 | h2
          · exact Or.inl (by simpa using h1)
          · exact Or.inr (by simpa using h2)
      obtain ⟨c, a, b, m, hc0, hGeq⟩ := factor_of_zero_subset_3 G C1 (X 1) (C c2 * X 2 - X 1)
        hG_ne irreducible_cusp_cubic'
        (by simpa using irreducible_linear_3 (k := k) 0 1 0 (Or.inr (Or.inl one_ne_zero)))
        (by
          have := irreducible_linear_3 (k := k) 0 (-1) c2 (Or.inr (Or.inr hc2))
          have heq : (C (0 : k) * X 0 + C (-1 : k) * X 1 + C c2 * X 2 : MvPolynomial (Fin 3) k) =
              C c2 * X 2 - X 1 := by simp; ring
          rwa [heq] at this)
        hsub3
      have hdeg_eq : 3 * a + b + m = 3 * e := by
        have h1 : (C c * C1 ^ a * X 1 ^ b * (C c2 * X 2 - X 1) ^ m : MvPolynomial (Fin 3) k).IsHomogeneous
            (3 * a + b + m) := by
          have hC1 : C1.IsHomogeneous 3 :=
            ((isHomogeneous_X k 1).pow 3).sub ((isHomogeneous_X k 0).mul ((isHomogeneous_X k 2).pow 2))
          have hL : (C c2 * X 2 - X 1 : MvPolynomial (Fin 3) k).IsHomogeneous 1 :=
            ((isHomogeneous_C _ c2).mul (isHomogeneous_X k 2)).sub (isHomogeneous_X k 1)
          have := ((((isHomogeneous_C _ c).mul (hC1.pow a)).mul ((isHomogeneous_X k 1).pow b)).mul (hL.pow m))
          convert this using 1; ring
        have h1deg := h1.totalDegree (hGeq ▸ hG_ne)
        have h2deg := hG_hom.totalDegree hG_ne
        rw [← hGeq, h2deg] at h1deg; omega
      let φ : Fin 3 → Polynomial k := ![Polynomial.C c2 * Polynomial.X ^ 2, Polynomial.X, 1]
      have hL_eq : MvPolynomial.aeval φ G =
          Polynomial.C c * Polynomial.C ((-1 : k) ^ a) *
          Polynomial.X ^ (2 * a + b) * (Polynomial.C c2 - Polynomial.X) ^ (a + m) := by
        rw [hGeq]
        simp only [φ, C1, map_mul, map_pow, map_sub, aeval_C, aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Polynomial.algebraMap_eq]
        rw [show Polynomial.X ^ 3 - Polynomial.C c2 * Polynomial.X ^ 2 * 1 ^ 2 =
            Polynomial.C (-1 : k) * Polynomial.X ^ 2 * (Polynomial.C c2 - Polynomial.X) by simp; ring]
        rw [mul_pow, mul_pow, show (Polynomial.C (-1 : k) ^ a) = Polynomial.C ((-1 : k) ^ a) by rw [map_pow]]
        ring
      have hR_eq : MvPolynomial.aeval φ G =
          Polynomial.X ^ e * (Polynomial.C c2 - Polynomial.X) ^ e *
          MvPolynomial.aeval ![0, Polynomial.C c2 * Polynomial.X ^ 2, Polynomial.X, 1] g := by
        have := aeval_smul_hom g e hg (Polynomial.X * (Polynomial.C c2 - Polynomial.X))
          ![0, Polynomial.C c2 * Polynomial.X ^ 2, Polynomial.X, 1]
        rw [mul_pow] at this
        rw [← this]
        have hcomp : MvPolynomial.aeval φ G =
            MvPolynomial.aeval (fun i => Polynomial.X * (Polynomial.C c2 - Polynomial.X) *
              (![0, Polynomial.C c2 * Polynomial.X ^ 2, Polynomial.X, 1] : Fin 4 → Polynomial k) i) g := by
          apply Polynomial.eq_of_infinite_eval_eq
          refine Set.infinite_univ.mono fun t _ => ?_
          change _ = _
          rw [eval_poly_aeval_3, eval_mv_aeval_3, eval_poly_aeval_4]
          exact congrArg (fun v => eval v g) (by
        funext i; match i with
        | 0 => simp [φ, q2, q3]
        | 1 => simp [φ, q2, q3]; ring
        | 2 => simp [φ, q2, q3]; ring
        | 3 => simp [φ, q2, q3]; ring)
        exact hcomp
      have hpoly : Polynomial.C c * Polynomial.C ((-1 : k) ^ a) *
          Polynomial.X ^ (2 * a + b) * (Polynomial.C c2 - Polynomial.X) ^ (a + m) =
          Polynomial.X ^ e * (Polynomial.C c2 - Polynomial.X) ^ e *
          MvPolynomial.aeval ![0, Polynomial.C c2 * Polynomial.X ^ 2, Polynomial.X, 1] g :=
        hL_eq.symm.trans hR_eq
      set Pg : Polynomial k :=
        MvPolynomial.aeval ![0, Polynomial.C c2 * Polynomial.X ^ 2, Polynomial.X, 1] g
      have hPg_c2 : Pg.eval c2 ≠ 0 := by
        rw [eval_poly_aeval_4]
        intro h0
        have hx : (![0, c2 * c2 ^ 2, c2, 1] : Fin 4 → k) ≠ 0 := by
          intro hz; have := congrFun hz 3; simp at this
        have hf0 : eval ![0, c2 * c2 ^ 2, c2, 1] f = 0 := by simp [f]; ring
        have hon := (hfg _ hx).mp ⟨hf0, (congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp)).trans h0⟩
        exact not_on_of_x0_zero_x2_ne (by simp) (by simpa using hc2) hon
      have hPg_lc : Pg.coeff (2 * e) ≠ 0 := by
        have hg0100 : eval ![0, c2, 0, 0] g ≠ 0 := by
          intro h0
          have hx : (![0, c2, 0, 0] : Fin 4 → k) ≠ 0 := by
            intro hz; have := congrFun hz 1; simp [hc2] at this
          have hf0 : eval ![0, c2, 0, 0] f = 0 := by simp [f]
          exact not_on_of_x0_zero_x1_ne (by simp) (by simpa using hc2) ((hfg _ hx).mp ⟨hf0, h0⟩)
        have hdeg_le : Pg.natDegree ≤ 2 * e := by
          refine (poly_natDegree_aeval_le g e 2 hg _ fun i => ?_).trans (by ring_nf; rfl)
          fin_cases i
          · simp
          · simp [Polynomial.natDegree_C_mul_X_pow _ _ hc2]
          · simp
          · simp
        have hne_0 : Pg ≠ 0 := fun h0 => hPg_c2 (by rw [h0, Polynomial.eval_zero])
        have hdeg_eq_2e : Pg.natDegree = 2 * e := by
          by_contra hlt
          have hlt' : Pg.natDegree < 2 * e := lt_of_le_of_ne hdeg_le hlt
          have hrev : ∀ t : k, t ≠ 0 →
              t ^ (2 * e) * Pg.eval t⁻¹ = eval ![0, c2, t, t ^ 2] g := by
            intro t ht
            rw [eval_poly_aeval_4, show t ^ (2 * e) = (t ^ 2) ^ e by rw [← pow_mul],
              ← eval_smul_hom g e hg (t ^ 2)]
            exact congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp [ht] <;> field_simp)
          set Qrev : Polynomial k := MvPolynomial.aeval ![0, Polynomial.C c2, Polynomial.X, Polynomial.X ^ 2] g
          have hQ0 : Qrev.eval 0 ≠ 0 := by
            rw [eval_poly_aeval_4]; intro h0
            exact hg0100 ((congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp)).trans h0)
          have hQeq : Qrev = Polynomial.reflect (2 * e) Pg := by
            apply Polynomial.eq_of_infinite_eval_eq
            refine infinite_ne_zero.mono fun t ht => ?_
            change _ = _
            have : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
            have h1 := Polynomial.eval₂_reflect_mul_pow (RingHom.id k) t⁻¹ (2 * e) Pg hdeg_le
            simp only [invOf_eq_inv, inv_inv, RingHom.id_apply, Polynomial.eval₂_id] at h1
            have h3 : (Polynomial.reflect (2 * e) Pg).eval t = t ^ (2 * e) * Pg.eval t⁻¹ := by
              rw [← h1, mul_left_comm, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
            rw [h3, hrev t ht, eval_poly_aeval_4]
            exact congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp)
          have := congrArg (Polynomial.coeff · 0) hQeq
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect,
            Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero] at this
          exact hQ0 (by rw [this, Polynomial.coeff_eq_zero_of_natDegree_lt hlt'])
        exact by rw [← hdeg_eq_2e]; exact Polynomial.leadingCoeff_ne_zero.mpr hne_0
      have ham_eq : a + m = e := by
        have h1 : (Polynomial.X - Polynomial.C c2) ^ (a + m) *
            (Polynomial.C ((-1 : k) ^ (a + m) * c * (-1 : k) ^ a) * Polynomial.X ^ (2 * a + b)) =
            (Polynomial.X - Polynomial.C c2) ^ e *
            (Polynomial.C ((-1 : k) ^ e) * Polynomial.X ^ e * Pg) := by
          have hs1 : (Polynomial.C c2 - Polynomial.X : Polynomial k) =
              Polynomial.C (-1 : k) * (Polynomial.X - Polynomial.C c2) := by
            simp [map_neg]
          rw [hs1, mul_pow, mul_pow, ← map_pow, ← map_pow] at hpoly
          rw [show Polynomial.C ((-1 : k) ^ (a + m) * c * (-1 : k) ^ a) =
            Polynomial.C ((-1 : k) ^ (a + m)) * Polynomial.C c * Polynomial.C ((-1 : k) ^ a) by
              simp [map_mul]]
          linear_combination hpoly
        refine eq_of_X_sub_C_pow_mul_eq h1 ?_ ?_
        · simp [hc0, hc2]
        · simp [hc2, hPg_c2]
      have h2ab_eq : 2 * a + b = 3 * e := by
        have hcancel : Polynomial.C (c * (-1 : k) ^ a) * Polynomial.X ^ (2 * a + b) =
            Polynomial.X ^ e * Pg := by
          apply mul_right_cancel₀ (pow_ne_zero e (by
            intro h0; have := congrArg (Polynomial.eval 0) h0; simp [hc2] at this :
            (Polynomial.C c2 - Polynomial.X : Polynomial k) ≠ 0))
          rw [ham_eq] at hpoly
          rw [show Polynomial.C (c * (-1 : k) ^ a) = Polynomial.C c * Polynomial.C ((-1 : k) ^ a) by
            rw [map_mul]]
          linear_combination hpoly
        have hd1 : (Polynomial.C (c * (-1 : k) ^ a) * Polynomial.X ^ (2 * a + b)).natDegree =
            2 * a + b := Polynomial.natDegree_C_mul_X_pow _ _ (mul_ne_zero hc0 (pow_ne_zero a (by norm_num)))
        have hPg_deg : Pg.natDegree = 2 * e := by
          have hdeg_le : Pg.natDegree ≤ 2 * e := by
            refine (poly_natDegree_aeval_le g e 2 hg _ fun i => ?_).trans (by ring_nf; rfl)
            fin_cases i <;> simp [Polynomial.natDegree_C_mul_X_pow _ _ hc2]
          exact le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hPg_lc)
        have hd2 : (Polynomial.X ^ e * Pg).natDegree = 3 * e := by
          rw [Polynomial.natDegree_mul (pow_ne_zero e Polynomial.X_ne_zero)
            (fun h0 => hPg_c2 (by rw [h0, Polynomial.eval_zero])), Polynomial.natDegree_X_pow, hPg_deg]
          omega
        rw [← hd1, hcancel, hd2]
      omega
    ·
      have hq2_det : (0 : k) * (-1) * 0 + 2 * 0 * (c1 / 2) * (c2 / 2) -
          0 * (c2 / 2) ^ 2 - (-1) * (c1 / 2) ^ 2 - 0 * 0 ^ 2 ≠ 0 := by
        have : (c1 / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hc1 two_ne_zero)
        simpa using this
      have hq2_irr : Irreducible q2 := by
        have := irreducible_conic_of_det_ne_zero (0 : k) (-1) 0 0 (c1 / 2) (c2 / 2) hq2_det
        have heq : q2 = C 0 * X 0 ^ 2 + C (-1) * X 1 ^ 2 + C 0 * X 2 ^ 2 +
            C (2 * 0) * X 0 * X 1 + C (2 * (c1 / 2)) * X 0 * X 2 +
            C (2 * (c2 / 2)) * X 1 * X 2 := by
          apply MvPolynomial.funext; intro y
          simp only [q2, map_add, map_sub, map_mul, map_pow, eval_C, eval_X]
          field_simp; ring
        rwa [heq]
      obtain ⟨c, a, b, hc0, hGeq⟩ := factor_of_zero_subset_2 G C1 q2 hG_ne
        irreducible_cusp_cubic' hq2_irr hG_zero
      have hdeg_eq : 3 * a + 2 * b = 3 * e := by
        have hC1 : C1.IsHomogeneous 3 :=
          ((isHomogeneous_X k 1).pow 3).sub ((isHomogeneous_X k 0).mul ((isHomogeneous_X k 2).pow 2))
        have h1 : (C c * C1 ^ a * q2 ^ b).IsHomogeneous (3 * a + 2 * b) := by
          convert ((isHomogeneous_C _ c).mul (hC1.pow a)).mul (hq2_hom.pow b) using 1; ring
        have h1deg := h1.totalDegree (hGeq ▸ hG_ne)
        have h2deg := hG_hom.totalDegree hG_ne
        rw [← hGeq, h2deg] at h1deg; omega
      have hb_pos : 1 ≤ b := by
        by_contra hb0; push Not at hb0
        have hb' : b = 0 := by omega
        subst hb'
        have hex' : ∃ z : k, z ≠ 0 ∧ (1 - c2 * z) * z ≠ c1 := by
          set P : Polynomial k := -Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.X - Polynomial.C c1
          have hP0 : P ≠ 0 := by
            intro hp; have := congrArg (fun p : Polynomial k => p.coeff 1) hp
            simp [P] at this
          have hinf : Set.Infinite (Set.univ \ ((({0} : Finset k) ∪ P.roots.toFinset : Finset k) : Set k)) :=
            Set.infinite_univ.sdiff (Finset.finite_toSet _)
          obtain ⟨z, hz⟩ := hinf.nonempty
          simp only [Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_union,
            Finset.mem_singleton, Multiset.mem_toFinset, Polynomial.mem_roots hP0, not_or] at hz
          refine ⟨z, hz.1, fun h => hz.2 ?_⟩
          simp [P, Polynomial.IsRoot.def]; linear_combination h
        obtain ⟨z, hz0, hz1⟩ := hex'
        set y := (1 - c2 * z) / (c1 * z)
        have hv := congrArg (eval ![y, 1, z]) hGeq
        have hq0 : eval ![y, 1, z] q2 = 0 := by
          simp only [q2, map_sub, map_add, map_mul, map_pow, eval_C, eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, y]
          field_simp; ring
        have hG0 : eval ![y, 1, z] G = 0 := by
          rw [eval_mv_aeval_3]
          have hvec : (fun i => eval ![y, 1, z] ((![-q3, X 0 * q2, X 1 * q2, X 2 * q2] :
              Fin 4 → MvPolynomial (Fin 3) k) i)) =
              (-eval ![y, 1, z] q3) • (![1, 0, 0, 0] : Fin 4 → k) := by
            funext i; fin_cases i <;> simp [hq0]
          rw [hvec, eval_smul_hom g e hg, ((hfg _ (on_ne_zero on_P1)).mpr on_P1).2, mul_zero]
        have hC1_ne : eval ![y, 1, z] C1 ≠ 0 := by
          simp only [C1, map_sub, map_pow, map_mul, eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, y]
          intro h0; apply hz1
          field_simp at h0; linear_combination -h0
        rw [hG0] at hv
        have hv' : c * eval ![y, 1, z] C1 ^ a = 0 := by simpa [pow_zero] using hv.symm
        exact (mul_eq_zero.mp hv').elim hc0 (pow_ne_zero a hC1_ne)
      by_cases hc2 : c2 = 0
      · subst hc2
        let φ : Fin 3 → Polynomial k := ![Polynomial.X, 1, Polynomial.C c1]
        set S : Polynomial k := Polynomial.C (c1 ^ 2) * Polynomial.X - 1
        have hL_eq : MvPolynomial.aeval φ G =
            Polynomial.C (c * (-1 : k) ^ a) * S ^ (a + b) := by
          rw [hGeq]; simp only [φ, C1, q2, map_mul, map_sub, map_add, map_pow, aeval_C, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, MvPolynomial.algebraMap_eq,
            Polynomial.algebraMap_eq]
          rw [show (1 ^ 3 - Polynomial.X * Polynomial.C c1 ^ 2 : Polynomial k) = -S by simp [S]; ring,
            show (Polynomial.C c1 * Polynomial.X * Polynomial.C c1 + Polynomial.C 0 * 1 * Polynomial.C c1 - 1 ^ 2 : Polynomial k) = S by
              simp [S]; ring,
            neg_eq_neg_one_mul, mul_pow, pow_add]
          simp only [map_mul, map_pow, map_neg, map_one]; ring
        have hR_eq : MvPolynomial.aeval φ G =
            S ^ e * MvPolynomial.aeval ![0, Polynomial.X, 1, Polynomial.C c1] g := by
          have := aeval_smul_hom g e hg S ![0, Polynomial.X, 1, Polynomial.C c1]
          rw [← this]
          apply Polynomial.eq_of_infinite_eval_eq
          refine Set.infinite_univ.mono fun t _ => ?_
          change _ = _
          rw [eval_poly_aeval_3, eval_mv_aeval_3, eval_poly_aeval_4]
          have hq2_t : ∀ t : k, eval ![t, 1, c1] q2 = S.eval t := fun t => by
            simp only [q2, S, map_add, map_sub, map_mul, map_pow, eval_C, eval_X,
              Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
          have hq3_t : ∀ t : k, eval ![t, 1, c1] q3 = 0 := fun t => by
            simp only [q3, map_add, map_sub, map_mul, map_pow, eval_C, eval_X,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
          exact congrArg (fun u => eval u g) (by
            have hφt : (fun i => Polynomial.eval t (φ i)) = ![t, 1, c1] := by
              funext i; fin_cases i <;> simp [φ]
            rw [hφt]
            funext i; match i with
            | 0 => simp only [Matrix.cons_val_zero, map_neg, hq3_t, neg_zero, Polynomial.eval_mul, Polynomial.eval_zero, mul_zero]
            | 1 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, eval_X, hq2_t, Polynomial.eval_mul, Polynomial.eval_X, mul_comm]
            | 2 => simp only [Matrix.cons_val, Matrix.cons_val_one, map_mul, map_one, eval_X, hq2_t, Polynomial.eval_mul, Polynomial.eval_one, one_mul, mul_one]
            | 3 => simp only [Matrix.cons_val, map_mul, eval_C, eval_X, hq2_t, Polynomial.eval_mul, Polynomial.eval_C, mul_comm])
        have hpoly : S ^ (a + b) * Polynomial.C (c * (-1 : k) ^ a) =
            S ^ e * MvPolynomial.aeval ![0, Polynomial.X, 1, Polynomial.C c1] g := by
          linear_combination hL_eq.symm.trans hR_eq
        have hs_eq : S = Polynomial.C (c1 ^ 2) * (Polynomial.X - Polynomial.C (c1 ^ 2)⁻¹) := by
          simp only [S, mul_sub, ← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 hc1), map_one]
        have hab_eq : a + b = e := by
          rw [hs_eq, mul_pow, mul_pow] at hpoly
          have h1 : (Polynomial.X - Polynomial.C (c1 ^ 2)⁻¹) ^ (a + b) *
              (Polynomial.C (c1 ^ 2) ^ (a + b) * Polynomial.C (c * (-1 : k) ^ a)) =
              (Polynomial.X - Polynomial.C (c1 ^ 2)⁻¹) ^ e *
              (Polynomial.C (c1 ^ 2) ^ e * MvPolynomial.aeval ![0, Polynomial.X, 1, Polynomial.C c1] g) := by
            linear_combination hpoly
          refine eq_of_X_sub_C_pow_mul_eq h1 ?_ ?_
          · simp [hc1, hc0]
          · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
              eval_poly_aeval_4]
            refine mul_ne_zero (pow_ne_zero e (pow_ne_zero 2 hc1)) fun h0 => ?_
            have hx : (![0, (c1 ^ 2)⁻¹, 1, c1] : Fin 4 → k) ≠ 0 := by
              intro hz; have := congrFun hz 2; simp at this
            have hf0 : eval ![0, (c1 ^ 2)⁻¹, 1, c1] f = 0 := by
              simp [f]; field_simp; ring
            exact not_on_of_x0_zero_x2_ne (by simp) one_ne_zero
              ((hfg _ hx).mp ⟨hf0, (congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp)).trans h0⟩)
        omega
      ·
        set S : Polynomial k := Polynomial.C c1 * Polynomial.X ^ 2 - Polynomial.X + Polynomial.C c2
        have hS_deg : S.degree ≠ 0 := by
          have hd : S.natDegree = 2 := by
            refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by simp [S, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C, Polynomial.coeff_X, hc1]))
            simp only [S]
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
            exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans le_rfl
          rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hd; omega), hd]
          norm_num
        obtain ⟨t0, ht0⟩ := IsAlgClosed.exists_root S hS_deg
        rw [Polynomial.IsRoot.def] at ht0
        have ht0_eval : c1 * t0 ^ 2 - t0 + c2 = 0 := by simpa [S] using ht0
        have ht0_ne : t0 ≠ 0 := fun h0 => by rw [h0] at ht0_eval; simp [hc2] at ht0_eval
        have h1mt0 : 1 - c1 * t0 ≠ 0 := fun h0 => by
          have : c2 = 0 := by linear_combination ht0_eval + t0 * h0
          exact hc2 this
        let φ : Fin 3 → Polynomial k :=
          ![Polynomial.C c2 * Polynomial.X ^ 2,
            Polynomial.X * (1 - Polynomial.C c1 * Polynomial.X),
            1 - Polynomial.C c1 * Polynomial.X]
        have hL_eq : MvPolynomial.aeval φ G =
            Polynomial.C (c * (-1 : k) ^ a) *
            Polynomial.X ^ (2 * a + b) * (1 - Polynomial.C c1 * Polynomial.X) ^ (2 * a + b) *
            S ^ (a + b) := by
          rw [hGeq]
          simp only [φ, C1, q2, map_mul, map_sub, map_add, map_pow, aeval_C, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, MvPolynomial.algebraMap_eq,
            Polynomial.algebraMap_eq]
          have hC1_eq : (Polynomial.X * (1 - Polynomial.C c1 * Polynomial.X)) ^ 3 -
              Polynomial.C c2 * Polynomial.X ^ 2 * (1 - Polynomial.C c1 * Polynomial.X) ^ 2 =
              Polynomial.C (-1 : k) * Polynomial.X ^ 2 * (1 - Polynomial.C c1 * Polynomial.X) ^ 2 * S := by
            dsimp only [S]; rw [map_neg, map_one]; ring
          have hq2_eq : Polynomial.C c1 * (Polynomial.C c2 * Polynomial.X ^ 2) * (1 - Polynomial.C c1 * Polynomial.X) +
              Polynomial.C c2 * (Polynomial.X * (1 - Polynomial.C c1 * Polynomial.X)) * (1 - Polynomial.C c1 * Polynomial.X) -
              (Polynomial.X * (1 - Polynomial.C c1 * Polynomial.X)) ^ 2 =
              Polynomial.X * (1 - Polynomial.C c1 * Polynomial.X) * S := by
            dsimp only [S]; ring
          rw [hC1_eq, hq2_eq]
          simp only [map_mul, map_pow, map_neg, map_one, mul_pow, ← pow_mul]; ring
        have hR_eq : MvPolynomial.aeval φ G =
            Polynomial.X ^ e * (1 - Polynomial.C c1 * Polynomial.X) ^ e * S ^ e *
            MvPolynomial.aeval ![0, Polynomial.C c2 * Polynomial.X ^ 2,
              Polynomial.X * (1 - Polynomial.C c1 * Polynomial.X),
              1 - Polynomial.C c1 * Polynomial.X] g := by
          have := aeval_smul_hom g e hg (Polynomial.X * (1 - Polynomial.C c1 * Polynomial.X) * S)
            ![0, Polynomial.C c2 * Polynomial.X ^ 2,
              Polynomial.X * (1 - Polynomial.C c1 * Polynomial.X),
              1 - Polynomial.C c1 * Polynomial.X]
          rw [mul_pow, mul_pow] at this
          rw [← this]
          have heq : MvPolynomial.aeval φ G =
              MvPolynomial.aeval (fun i => Polynomial.X * (1 - Polynomial.C c1 * Polynomial.X) * S *
                (![0, Polynomial.C c2 * Polynomial.X ^ 2,
                  Polynomial.X * (1 - Polynomial.C c1 * Polynomial.X),
                  1 - Polynomial.C c1 * Polynomial.X] : Fin 4 → Polynomial k) i) g := by
            apply Polynomial.eq_of_infinite_eval_eq
            refine Set.infinite_univ.mono fun t _ => ?_
            change _ = _
            rw [eval_poly_aeval_3, eval_mv_aeval_3, eval_poly_aeval_4]
            have hq2_t : ∀ t : k, eval ![c2 * t ^ 2, t * (1 - c1 * t), 1 - c1 * t] q2 =
                t * (1 - c1 * t) * S.eval t := fun t => by
              simp only [q2, S, map_add, map_sub, map_mul, map_pow, eval_C, eval_X,
                Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
                Polynomial.eval_C, Polynomial.eval_X,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
            have hq3_t : ∀ t : k, eval ![c2 * t ^ 2, t * (1 - c1 * t), 1 - c1 * t] q3 = 0 := fun t => by
              simp only [q3, map_add, map_sub, map_mul, map_pow, eval_C, eval_X,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
            exact congrArg (fun v => eval v g) (by
              have hφt : (fun i => Polynomial.eval t (φ i)) =
                  ![c2 * t ^ 2, t * (1 - c1 * t), 1 - c1 * t] := by
                funext i; fin_cases i <;> simp [φ]
              rw [hφt]
              funext i; match i with
              | 0 => simp only [Matrix.cons_val_zero, map_neg, hq3_t, neg_zero, Polynomial.eval_mul, Polynomial.eval_zero, mul_zero]
              | 1 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, eval_X, hq2_t,
                  Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
                  Polynomial.eval_C, Polynomial.eval_one]; ring
              | 2 => simp only [Matrix.cons_val, Matrix.cons_val_one, map_mul, map_sub, map_one, eval_X,
                  eval_C, hq2_t, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
                  Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]; ring
              | 3 => simp only [Matrix.cons_val, map_mul, map_sub, map_one, eval_C, eval_X, hq2_t,
                  Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
                  Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]; ring)
          rw [heq]
        have hS_fac : Polynomial.X - Polynomial.C t0 ∣ S :=
          Polynomial.dvd_iff_isRoot.mpr (by simpa [Polynomial.IsRoot.def] using ht0)
        obtain ⟨S', hS'⟩ := hS_fac
        have hmult : ∃ (mS : ℕ) (R : Polynomial k), 1 ≤ mS ∧
            S = (Polynomial.X - Polynomial.C t0) ^ mS * R ∧ R.eval t0 ≠ 0 := by
          have hS0 : S ≠ 0 := fun h0 => by
            have := congrArg (fun p : Polynomial k => p.coeff 2) h0; simp [S, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C, Polynomial.coeff_X, hc1] at this
          by_cases hS'0 : S'.eval t0 = 0
          · obtain ⟨S'', hS''⟩ := Polynomial.dvd_iff_isRoot.mpr hS'0
            refine ⟨2, S'', by decide, by rw [hS', hS'', pow_two, mul_assoc], ?_⟩
            intro h0
            have := congrArg (fun p : Polynomial k => p.coeff 2) (by rw [hS', hS''] : S = (Polynomial.X - Polynomial.C t0) * ((Polynomial.X - Polynomial.C t0) * S''))
            have hS''_deg : S''.natDegree = 0 := by
              have hS_nd : S.natDegree = 2 := by
                refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by simp [S, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C, Polynomial.coeff_X, hc1]))
                simp only [S]
                refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
                refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
                exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans le_rfl
              have hS''_ne : S'' ≠ 0 := fun hz => hS0 (by rw [hS', hS'', hz]; simp)
              have : S.natDegree = 2 + S''.natDegree := by
                rw [hS', hS'', Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _)
                  (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hS''_ne),
                  Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hS''_ne,
                  Polynomial.natDegree_X_sub_C]
                omega
              omega
            have hS''_C := Polynomial.eq_C_of_natDegree_eq_zero hS''_deg
            rw [hS''_C, Polynomial.eval_C] at h0
            rw [hS', hS'', hS''_C, h0] at hS0; simp at hS0
          · exact ⟨1, S', le_rfl, by simpa using hS', hS'0⟩
        obtain ⟨mS, R, hmS, hSR, hR0⟩ := hmult
        have hpoly : (Polynomial.X - Polynomial.C t0) ^ (mS * (a + b)) *
            (Polynomial.C (c * (-1 : k) ^ a) * Polynomial.X ^ (2 * a + b) *
              (1 - Polynomial.C c1 * Polynomial.X) ^ (2 * a + b) * R ^ (a + b)) =
            (Polynomial.X - Polynomial.C t0) ^ (mS * e) *
            (Polynomial.X ^ e * (1 - Polynomial.C c1 * Polynomial.X) ^ e * R ^ e *
              MvPolynomial.aeval ![0, Polynomial.C c2 * Polynomial.X ^ 2,
                Polynomial.X * (1 - Polynomial.C c1 * Polynomial.X),
                1 - Polynomial.C c1 * Polynomial.X] g) := by
          have := hL_eq.symm.trans hR_eq
          rw [hSR, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at this
          linear_combination this
        have hmeq : mS * (a + b) = mS * e := by
          refine eq_of_X_sub_C_pow_mul_eq hpoly ?_ ?_
          · simp [hc0, ht0_ne, h1mt0, hR0]
          · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, eval_poly_aeval_4]
            refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero e ht0_ne)
              (pow_ne_zero e h1mt0)) (pow_ne_zero e hR0)) fun h0 => ?_
            have hx : (![0, c2 * t0 ^ 2, t0 * (1 - c1 * t0), 1 - c1 * t0] : Fin 4 → k) ≠ 0 := by
              intro hz; have := congrFun hz 3
              simp only [Matrix.cons_val_three, Pi.zero_apply] at this; exact h1mt0 this
            have hf0 : eval ![0, c2 * t0 ^ 2, t0 * (1 - c1 * t0), 1 - c1 * t0] f = 0 := by
              simp only [f, map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp, eval_C,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
            exact not_on_of_x0_zero_x2_ne (x := ![0, c2 * t0 ^ 2, t0 * (1 - c1 * t0), 1 - c1 * t0])
              rfl (mul_ne_zero ht0_ne h1mt0)
              ((hfg _ hx).mp ⟨hf0, by
                have hv := congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp :
                  ![0, c2 * t0 ^ 2, t0 * (1 - c1 * t0), 1 - c1 * t0] =
                  fun i => Polynomial.eval t0 ((![0, Polynomial.C c2 * Polynomial.X ^ 2,
                    Polynomial.X * (1 - Polynomial.C c1 * Polynomial.X),
                    1 - Polynomial.C c1 * Polynomial.X] : Fin 4 → Polynomial k) i))
                exact hv.trans h0⟩)
        have hab_eq : a + b = e := Nat.eq_of_mul_eq_mul_left hmS hmeq
        have hb_zero : b = 0 := by
          have h1 : (3 * a + 2 * b) + b = (3 * a + 2 * b) + 0 := by
            calc (3 * a + 2 * b) + b = 3 * (a + b) := by ring
              _ = 3 * e := by rw [hab_eq]
              _ = 3 * a + 2 * b := hdeg_eq.symm
              _ = (3 * a + 2 * b) + 0 := rfl
          exact Nat.add_left_cancel h1
        exact absurd hb_zero (by have := hb_pos; intro h; subst h; cases this)

theorem case1_proof {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 0 < e) (hg : g.IsHomogeneous e)
    (c0 c1 c2 c3 : k)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 c3 * Qp k + Bp k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x)) :
    False := by
  by_cases hc0 : c0 ≠ 0
  · exact case1_c0_ne_zero g e he hg c0 c1 c2 c3 hc0 hfg
  · push Not at hc0; subst hc0
    by_cases hc3 : c3 ≠ 0
    · refine case1_c0_ne_zero (involPoly g) e he (isHomogeneous_involPoly hg)
        (-c3) (-c2) (-c1) 0 (neg_ne_zero.mpr hc3) ?_
      intro x hx
      have hne : involVec x ≠ 0 := fun h0 => hx (by rw [← involVec_invol x, h0]; funext i; fin_cases i <;> rfl)
      have hinv := hfg (involVec x) hne
      rw [on_involVec, ← eval_involPoly g x, ← eval_involPoly _ x] at hinv
      have hsub_inv : involPoly (Lp 0 c1 c2 c3 * Qp k + Bp k) =
          Lp c3 c2 c1 0 * Qp k + C 0 * Ap k + C (-1) * Bp k + C 0 * Dp k := by
        rw [show Lp 0 c1 c2 c3 * Qp k + Bp k =
          Lp 0 c1 c2 c3 * Qp k + C 0 * Ap k + C 1 * Bp k + C 0 * Dp k by simp]
        exact involPoly_cubic 0 c1 c2 c3 0 1 0
      rw [hsub_inv] at hinv
      have hf_eq : eval x (Lp (-c3) (-c2) (-c1) 0 * Qp k + Bp k) =
          -(eval x (Lp c3 c2 c1 0 * Qp k + C 0 * Ap k + C (-1) * Bp k + C 0 * Dp k)) := by
        simp [Lp, Qp, Ap, Bp, Dp]; ring
      rw [hf_eq, neg_eq_zero]
      exact by simpa using hinv
    · push Not at hc3; subst hc3
      exact case1_c0_c3_zero g e he hg c1 c2 hfg


theorem irreducible_X0_3_X2_sub_X1_4 {k : Type*} [Field k] :
    Irreducible (X 0 ^ 3 * X 2 - X 1 ^ 4 : MvPolynomial (Fin 3) k) := by
  set P : MvPolynomial (Fin 3) k := X 0 ^ 3 * X 2 - X 1 ^ 4
  have hhom : P.IsHomogeneous 4 :=
    (((isHomogeneous_X k 0).pow 3).mul (isHomogeneous_X k 2)).sub ((isHomogeneous_X k 1).pow 4)
  have hne : P ≠ 0 := by
    intro h0; have := congrArg (eval ![0, 1, 0]) h0; simp [P] at this
  have hdeg : P.totalDegree = 4 := hhom.totalDegree hne
  refine ⟨fun hu => ?_, fun p q hpq => ?_⟩
  · obtain ⟨c', _, hc'⟩ := coeff_zero_of_isUnit hu
    rw [hc', totalDegree_C] at hdeg; omega
  · have hp0 : p ≠ 0 := fun h0 => hne (by rw [hpq, h0, zero_mul])
    have hq0 : q ≠ 0 := fun h0 => hne (by rw [hpq, h0, mul_zero])
    have hdeg2 : ∀ r : MvPolynomial (Fin 3) k, degreeOf 2 r = 0 →
        r ∣ (X 0 ^ 3 : MvPolynomial (Fin 3) k) →
        r ∣ (X 1 ^ 4 : MvPolynomial (Fin 3) k) → IsUnit r := by
      intro r _ h0 h1
      by_contra hnu
      have hr0 : r ≠ 0 := fun hz => hnu (by rw [hz] at h0; simp at h0)
      obtain ⟨p', hp'_irr, hp'_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hr0
      have hp'_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp'_irr
      have hd0 : p' ∣ (X 0 : MvPolynomial (Fin 3) k) :=
        hp'_prime.dvd_of_dvd_pow (hp'_dvd.trans h0)
      have hd1 : p' ∣ (X 1 : MvPolynomial (Fin 3) k) :=
        hp'_prime.dvd_of_dvd_pow (hp'_dvd.trans h1)
      have hX0_irr : Irreducible (X 0 : MvPolynomial (Fin 3) k) := by
        simpa using irreducible_linear_3 (k := k) 1 0 0 (Or.inl one_ne_zero)
      obtain ⟨u, hu⟩ := hd0
      have hu' := (hX0_irr.isUnit_or_isUnit hu).resolve_left hp'_irr.not_isUnit
      obtain ⟨cu, hcu, huc⟩ := coeff_zero_of_isUnit hu'
      obtain ⟨v, hv⟩ := hd1
      have h10 := congrArg (eval ![0, 1, 0]) hv
      have hp'0 : eval ![0, 1, 0] p' = 0 := by
        have := congrArg (eval ![0, 1, 0]) hu
        simp [huc] at this
        exact this.resolve_right hcu
      simp [hp'0] at h10
    have hd2_add : degreeOf 2 p + degreeOf 2 q = 1 := by
      have hd2P : degreeOf 2 P = 1 := by
        rw [degreeOf_eq_sup]
        refine le_antisymm ?_ ?_
        · refine Finset.sup_le fun m hm => ?_
          have hcm : coeff m P ≠ 0 := mem_support_iff.mp hm
          simp only [P, coeff_sub] at hcm
          by_contra hgt; push Not at hgt
          have h1 : coeff m (X 0 ^ 3 * X 2 : MvPolynomial (Fin 3) k) = 0 := by
            rw [show (X 0 ^ 3 * X 2 : MvPolynomial (Fin 3) k) =
              monomial (Finsupp.single 0 3 + Finsupp.single 2 1) 1 by
                rw [X_pow_eq_monomial, X, monomial_mul, mul_one]]
            rw [coeff_monomial, if_neg]
            intro heq; have := Finsupp.ext_iff.mp heq 2; simp at this; omega
          have h2 : coeff m (X 1 ^ 4 : MvPolynomial (Fin 3) k) = 0 := by
            rw [X_pow_eq_monomial, coeff_monomial, if_neg]
            intro heq; have := Finsupp.ext_iff.mp heq 2; simp at this; omega
          exact hcm (by rw [h1, h2, sub_zero])
        · have hmem : (Finsupp.single 0 3 + Finsupp.single 2 1) ∈ P.support := by
            rw [mem_support_iff]
            simp only [P, coeff_sub]
            rw [show (X 0 ^ 3 * X 2 : MvPolynomial (Fin 3) k) =
              monomial (Finsupp.single 0 3 + Finsupp.single 2 1) 1 by
                rw [X_pow_eq_monomial, X, monomial_mul, mul_one]]
            rw [X_pow_eq_monomial, coeff_monomial, coeff_monomial, if_pos rfl, if_neg]
            · simp
            · intro h; have := Finsupp.ext_iff.mp h 2; simp at this
          refine le_trans ?_ (Finset.le_sup (f := fun m => m 2) hmem)
          simp
      rw [← hd2P, hpq, degreeOf_mul_eq hp0 hq0]
    have hcoeff_div : ∀ (r s : MvPolynomial (Fin 3) k), P = r * s → degreeOf 2 r = 0 →
        IsUnit r := by
      intro r s hrs hr0
      refine hdeg2 r hr0 ?_ ?_
      · let ev : k → MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k := fun t =>
          MvPolynomial.aeval ![X 0, X 1, C t]
        have hr_fix : ∀ t : k, ev t r = r := by
          intro t
          rw [show ev t r = MvPolynomial.aeval ![X 0, X 1, C t] r from rfl,
            MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
          conv_rhs => rw [MvPolynomial.as_sum r]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm2 : m 2 = 0 := by
            have := Finset.le_sup (f := fun m' => m' 2) hm
            rw [← degreeOf_eq_sup, hr0] at this; omega
          simp only [MvPolynomial.algebraMap_eq, monomial_eq]
          rw [Fin.prod_univ_three]
          have hfin : (m.prod fun i e => (X i : MvPolynomial (Fin 3) k) ^ e) =
              X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 := by
            rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
          rw [hfin]; simp [hm2]
        have h1 : ev 1 P - ev 0 P = r * (ev 1 s - ev 0 s) := by
          rw [hrs, map_mul, map_mul, hr_fix 1, hr_fix 0]; ring
        have hPdiff : ev 1 P - ev 0 P = X 0 ^ 3 := by
          dsimp only [ev, P]; simp
        rw [hPdiff] at h1
        exact ⟨ev 1 s - ev 0 s, h1⟩
      · let ev0 : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
          MvPolynomial.aeval ![X 0, X 1, 0]
        have hr_fix : ev0 r = r := by
          rw [show ev0 r = MvPolynomial.aeval ![X 0, X 1, 0] r from rfl,
            MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
          conv_rhs => rw [MvPolynomial.as_sum r]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm2 : m 2 = 0 := by
            have := Finset.le_sup (f := fun m' => m' 2) hm
            rw [← degreeOf_eq_sup, hr0] at this; omega
          simp only [MvPolynomial.algebraMap_eq, monomial_eq]
          rw [Fin.prod_univ_three]
          have hfin : (m.prod fun i e => (X i : MvPolynomial (Fin 3) k) ^ e) =
              X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 := by
            rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
          rw [hfin]; simp [hm2]
        have h0 : ev0 P = r * ev0 s := by rw [hrs, map_mul, hr_fix]
        have hP0 : ev0 P = -(X 1 ^ 4) := by
          dsimp only [ev0, P]; simp
        rw [hP0] at h0
        exact ⟨-ev0 s, by linear_combination -h0⟩
    rcases (by omega : degreeOf 2 p = 0 ∨ degreeOf 2 q = 0) with hp | hq
    · exact Or.inl (hcoeff_div p q hpq hp)
    · exact Or.inr (hcoeff_div q p (by rw [hpq, mul_comm]) hq)

theorem case2_c3_ne_zero {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 0 < e) (hg : g.IsHomogeneous e)
    (c0 c1 c2 c3 : k) (hc3 : c3 ≠ 0)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 c3 * Qp k + Ap k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x)) :
    False := by
  set f := Lp c0 c1 c2 c3 * Qp k + Ap k
  set Pdet : Polynomial k :=
    Polynomial.C (c0 * c2 + c3) +
    Polynomial.C (c0 * c3 + c1 * c2) * Polynomial.X +
    Polynomial.C (c1 * c3) * Polynomial.X ^ 2 +
    Polynomial.C (c2 ^ 2) * Polynomial.X ^ 3 +
    Polynomial.C (2 * c2 * c3) * Polynomial.X ^ 4 +
    Polynomial.C (c3 ^ 2) * Polynomial.X ^ 5
  have hhas : ∃ i j : ℕ, i < j ∧ Pdet.coeff i ≠ 0 ∧ Pdet.coeff j ≠ 0 := by
    have hc : ∀ n, Pdet.coeff n =
        if n = 0 then c0 * c2 + c3
        else if n = 1 then c0 * c3 + c1 * c2
        else if n = 2 then c1 * c3
        else if n = 3 then c2 ^ 2
        else if n = 4 then 2 * c2 * c3
        else if n = 5 then c3 ^ 2 else 0 := by
      intro n
      simp only [Pdet, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      split_ifs <;> first | omega | ring
    by_cases hc2 : c2 ≠ 0
    · refine ⟨4, 5, by norm_num, ?_, by simpa [hc] using pow_ne_zero 2 hc3⟩
      simpa [hc] using mul_ne_zero (mul_ne_zero two_ne_zero hc2) hc3
    · push Not at hc2; subst hc2
      refine ⟨0, 5, by norm_num, ?_, by simpa [hc] using pow_ne_zero 2 hc3⟩
      simpa [hc] using hc3
  obtain ⟨t, ht0, hPt⟩ := exists_ne_zero_root Pdet hhas
  set a := -c2 * t
  set b := c3
  set c := t ^ 3
  set d := (c2 - c3 * t) / 2
  set e_q := (-c0 * t - c1 * t ^ 2 - 1) / 2
  set f_q := (c0 + c1 * t) / 2
  have hdet_eq : a * b * c + 2 * d * e_q * f_q - a * f_q ^ 2 - b * e_q ^ 2 - c * d ^ 2 = 0 := by
    have : 4 * (a * b * c + 2 * d * e_q * f_q - a * f_q ^ 2 - b * e_q ^ 2 - c * d ^ 2) =
        -Pdet.eval t := by
      simp only [a, b, c, d, e_q, f_q, Pdet, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      ring
    rw [hPt, neg_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (by norm_num : (4 : k) ≠ 0)
  refine conic_pencil_contra f g e he hg hfg (fun x => ![x 2, t * x 2, x 0, x 1])
    (fun x y => by funext i; fin_cases i <;> simp <;> ring)
    (fun s x => by funext i; fin_cases i <;> simp <;> ring)
    (fun x hx => by
      have e0 := congrFun hx 0; have e2 := congrFun hx 2; have e3 := congrFun hx 3
      simp at e0 e2 e3
      funext i; fin_cases i <;> simp [e0, e2, e3])
    a b c d e_q f_q ?_ hdet_eq ⟨0, 1, by simp [b, hc3]⟩ ![t ^ 3, t ^ 4, 1] ?_ ?_
  · intro u v w
    simp only [f, map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, a, b, c, d, e_q, f_q,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · set Lv := c0 + c1 * t + c2 * t ^ 3 + c3 * t ^ 4
    by_contra hall; push Not at hall
    have hdu : 2 * a * t ^ 3 + 2 * d * t ^ 4 + 2 * e_q * 1 = 0 := hall.1
    have hdv : 2 * d * t ^ 3 + 2 * b * t ^ 4 + 2 * f_q * 1 = 0 := hall.2.1
    have h1 : -t * Lv - 1 = 0 := by
      simp only [a, d, e_q, Lv] at hdu ⊢; linear_combination hdu
    have h2 : Lv = 0 := by
      simp only [b, d, f_q, Lv] at hdv ⊢; linear_combination hdv
    have : (-1 : k) = 0 := by linear_combination h1 + t * h2
    exact neg_ne_zero.mpr one_ne_zero this
  · intro u v w hK hon
    rcases onC_iff _ |>.mp hon with ⟨hne, hQ, hA, hD⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hQ hA hD
    by_cases hw : w = 0
    · subst hw
      have hu0 : u = 0 := by simpa using hD
      subst hu0
      have hv0 : v = 0 := by
        have : c3 * v ^ 2 = 0 := by simpa [a, b, c, d, e_q, f_q] using hK
        exact pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp ((mul_eq_zero.mp this).resolve_left hc3)
      left; funext i; fin_cases i <;> simp [hv0]
    · right
      refine ⟨w, ?_⟩
      have hu_eq : u = w * t ^ 3 := by
        have : w ^ 2 * (w * t ^ 3 - u) = 0 := by linear_combination hA
        exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hw))).symm
      have hv_eq : v = w * t ^ 4 := by
        have : w * (v - t * u) = 0 := by linear_combination hQ
        have hv1 : v = t * u := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw)
        rw [hv1, hu_eq]; ring
      funext i; fin_cases i <;> simp [hu_eq, hv_eq]

theorem case2_A_only {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 0 < e) (hg : g.IsHomogeneous e)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Ap k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x)) :
    False := by
  set G : MvPolynomial (Fin 3) k := MvPolynomial.aeval ![X 0 ^ 3, X 0 ^ 2 * X 1, X 1 ^ 3, X 0 ^ 2 * X 2] g
  set H : MvPolynomial (Fin 3) k := X 0 ^ 3 * X 2 - X 1 ^ 4
  have hG_hom : G.IsHomogeneous (e * 3) :=
    isHomogeneous_mv_aeval g e 3 hg _ fun i => by
      fin_cases i
      · exact (isHomogeneous_X k 0).pow 3
      · exact ((isHomogeneous_X k 0).pow 2).mul (isHomogeneous_X k 1)
      · exact (isHomogeneous_X k 1).pow 3
      · exact ((isHomogeneous_X k 0).pow 2).mul (isHomogeneous_X k 2)
  have hG_zero : ∀ x : Fin 3 → k, eval x G = 0 → eval x H = 0 ∨ eval x (X 0 : MvPolynomial (Fin 3) k) = 0 := by
    intro x hx
    by_cases hx0 : x 0 = 0
    · exact Or.inr (by simpa using hx0)
    · left
      rw [eval_mv_aeval_3] at hx
      have hx' : eval ![x 0 ^ 3, x 0 ^ 2 * x 1, x 1 ^ 3, x 0 ^ 2 * x 2] g = 0 := by
        exact (congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp)).trans hx
      have hne : (![x 0 ^ 3, x 0 ^ 2 * x 1, x 1 ^ 3, x 0 ^ 2 * x 2] : Fin 4 → k) ≠ 0 := by
        intro hz; have := congrFun hz 0; simp [hx0] at this
      have hf0 : eval ![x 0 ^ 3, x 0 ^ 2 * x 1, x 1 ^ 3, x 0 ^ 2 * x 2] (Ap k) = 0 := by simp; ring
      have hQ := (onC_iff _ |>.mp ((hfg _ hne).mp ⟨hf0, hx'⟩)).2.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hQ
      have : x 0 ^ 2 * eval x H = 0 := by simp only [H, map_sub, map_pow, map_mul, eval_X]; linear_combination hQ
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hx0)
  have hg0010 : eval ![0, 0, 1, 0] g ≠ 0 := by
    intro h0
    have hne : (![0, 0, 1, 0] : Fin 4 → k) ≠ 0 := by
      intro hz; have := congrFun hz 2; simp at this
    exact not_on_of_x0_zero_x2_ne (by simp) one_ne_zero ((hfg _ hne).mp ⟨by simp, h0⟩)
  have hG_ne : G ≠ 0 := by
    intro h0
    have := congrArg (eval ![0, 1, 0]) h0
    rw [map_zero, eval_mv_aeval_3] at this
    have : eval ![0, 0, 1, 0] g = 0 := (congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp)).trans this
    exact hg0010 this
  obtain ⟨c, a, b, hc0, hGeq⟩ := factor_of_zero_subset_2 G H (X 0) hG_ne
    irreducible_X0_3_X2_sub_X1_4
    (by simpa using irreducible_linear_3 (k := k) 1 0 0 (Or.inl one_ne_zero))
    hG_zero
  have hb0 : b = 0 := by
    by_contra hbnz
    have hv := congrArg (eval ![0, 1, 0]) hGeq
    rw [eval_mv_aeval_3] at hv
    have hlhs : eval ![0, 0, 1, 0] g = 0 := by
      have hvec : eval ![0, 0, 1, 0] g = eval (fun i => eval ![0, 1, 0]
        ((![X 0 ^ 3, X 0 ^ 2 * X 1, X 1 ^ 3, X 0 ^ 2 * X 2] : Fin 4 → MvPolynomial (Fin 3) k) i)) g :=
          congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp)
      rw [hvec, hv]; simp [zero_pow hbnz]
    exact hg0010 hlhs
  subst hb0
  have hdeg_eq : 4 * a = 3 * e := by
    have hH_hom : H.IsHomogeneous 4 :=
      (((isHomogeneous_X k 0).pow 3).mul (isHomogeneous_X k 2)).sub ((isHomogeneous_X k 1).pow 4)
    have h1 : (C c * H ^ a * X 0 ^ 0).IsHomogeneous (4 * a) := by
      simp only [pow_zero, mul_one]
      convert (isHomogeneous_C _ c).mul (hH_hom.pow a) using 1; ring
    have h1deg := h1.totalDegree (hGeq ▸ hG_ne)
    have h2deg := hG_hom.totalDegree hG_ne
    rw [← hGeq, h2deg] at h1deg; omega
  have ha_pos : 1 ≤ a := by omega
  set target : Fin 3 →₀ ℕ := Finsupp.single 0 3 + Finsupp.single 1 (4 * a - 4) + Finsupp.single 2 1
  have hrhs_ne : coeff target (C c * H ^ a * X 0 ^ 0) ≠ 0 := by
    simp only [pow_zero, mul_one, coeff_C_mul]
    refine mul_ne_zero hc0 ?_
    have hbin : H ^ a = ∑ j ∈ Finset.range (a + 1),
        C ((a.choose j : k) * (-1 : k) ^ (a - j)) *
        (X 0 ^ (3 * j) * X 1 ^ (4 * (a - j)) * X 2 ^ j) := by
      rw [show H = X 0 ^ 3 * X 2 + (-X 1 ^ 4) by simp [H]; ring, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (-X 1 ^ 4 : MvPolynomial (Fin 3) k) = C (-1 : k) * X 1 ^ 4 by simp]
      simp only [mul_pow, ← pow_mul, map_mul, map_pow, map_natCast]
      ring
    rw [hbin, coeff_sum, Finset.sum_eq_single 1]
    · simp only [coeff_C_mul]
      rw [show (X 0 ^ (3 * 1) * X 1 ^ (4 * (a - 1)) * X 2 ^ 1 : MvPolynomial (Fin 3) k) =
        monomial target 1 by
          rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, monomial_mul,
            mul_one, mul_one]
          congr 2; apply Finsupp.ext; intro i; fin_cases i
          · simp [target]
          · simp [target]; omega
          · simp [target]
          · exact mul_one 1]
      rw [coeff_monomial, if_pos rfl, mul_one, Nat.choose_one_right]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ (by norm_num))
    · intro j _ hj1
      simp only [coeff_C_mul]
      rw [show (X 0 ^ (3 * j) * X 1 ^ (4 * (a - j)) * X 2 ^ j : MvPolynomial (Fin 3) k) =
        monomial (Finsupp.single 0 (3 * j) + Finsupp.single 1 (4 * (a - j)) + Finsupp.single 2 j) 1 by
          simp only [X_pow_eq_monomial, monomial_mul, mul_one]]
      rw [coeff_monomial, if_neg, mul_zero]
      intro heq; have := Finsupp.ext_iff.mp heq 2; simp [target] at this; exact hj1 this
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  have hlhs_zero : coeff target G = 0 := by
    rw [show G = MvPolynomial.aeval ![X 0 ^ 3, X 0 ^ 2 * X 1, X 1 ^ 3, X 0 ^ 2 * X 2] g from rfl,
      MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', coeff_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp only [MvPolynomial.algebraMap_eq, coeff_C_mul]
    have hprod : ∏ i : Fin 4,
        (![X 0 ^ 3, X 0 ^ 2 * X 1, X 1 ^ 3, X 0 ^ 2 * X 2] : Fin 4 → MvPolynomial (Fin 3) k) i ^ m i =
        monomial (Finsupp.single 0 (3 * m 0 + 2 * m 1 + 2 * m 3) +
          Finsupp.single 1 (m 1 + 3 * m 2) + Finsupp.single 2 (m 3)) 1 := by
      rw [Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_pow, ← pow_mul]
      rw [show (X 0 ^ (3 * m 0) : MvPolynomial (Fin 3) k) = monomial (Finsupp.single 0 (3 * m 0)) 1 from X_pow_eq_monomial,
        show (X 0 ^ (2 * m 1) : MvPolynomial (Fin 3) k) = monomial (Finsupp.single 0 (2 * m 1)) 1 from X_pow_eq_monomial,
        show (X 1 ^ m 1 : MvPolynomial (Fin 3) k) = monomial (Finsupp.single 1 (m 1)) 1 from X_pow_eq_monomial,
        show (X 1 ^ (3 * m 2) : MvPolynomial (Fin 3) k) = monomial (Finsupp.single 1 (3 * m 2)) 1 from X_pow_eq_monomial,
        show (X 0 ^ (2 * m 3) : MvPolynomial (Fin 3) k) = monomial (Finsupp.single 0 (2 * m 3)) 1 from X_pow_eq_monomial,
        show (X 2 ^ m 3 : MvPolynomial (Fin 3) k) = monomial (Finsupp.single 2 (m 3)) 1 from X_pow_eq_monomial]
      simp only [monomial_mul, mul_one]
      exact congrArg (fun m' => monomial m' (1 : k)) (Finsupp.ext fun i => by fin_cases i <;> simp <;> ring)
    rw [hprod, coeff_monomial, if_neg, mul_zero]
    intro heq
    have e0 := Finsupp.ext_iff.mp heq 0
    have e2 := Finsupp.ext_iff.mp heq 2
    simp [target] at e0 e2
    omega
  rw [hGeq] at hlhs_zero
  exact hrhs_ne hlhs_zero

theorem case2_c3_zero_c0_only {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 0 < e) (hg : g.IsHomogeneous e)
    (c0 : k) (hc0 : c0 ≠ 0)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 0 0 0 * Qp k + Ap k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x)) :
    False := by
  set f := Lp c0 0 0 0 * Qp k + Ap k
  set Am : MvPolynomial (Fin 3) k := X 1 ^ 3 - X 0 ^ 2 * X 2
  set num3 : MvPolynomial (Fin 3) k := C c0 * X 0 * X 1 * X 2 - Am
  set G : MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![C c0 * X 0 ^ 3, C c0 * X 0 ^ 2 * X 1, C c0 * X 0 ^ 2 * X 2, num3] g
  have hAm_hom : Am.IsHomogeneous 3 :=
    ((isHomogeneous_X k 1).pow 3).sub (((isHomogeneous_X k 0).pow 2).mul (isHomogeneous_X k 2))
  have hnum_hom : num3.IsHomogeneous 3 :=
    ((((isHomogeneous_C _ c0).mul (isHomogeneous_X k 0)).mul (isHomogeneous_X k 1)).mul
      (isHomogeneous_X k 2)).sub hAm_hom
  have hG_hom : G.IsHomogeneous (e * 3) :=
    isHomogeneous_mv_aeval g e 3 hg _ fun i => by
      fin_cases i
      · exact (isHomogeneous_C _ c0).mul ((isHomogeneous_X k 0).pow 3)
      · exact ((isHomogeneous_C _ c0).mul ((isHomogeneous_X k 0).pow 2)).mul (isHomogeneous_X k 1)
      · exact ((isHomogeneous_C _ c0).mul ((isHomogeneous_X k 0).pow 2)).mul (isHomogeneous_X k 2)
      · exact hnum_hom
  have hG_on_f : ∀ x : Fin 3 → k,
      eval ![c0 * x 0 ^ 3, c0 * x 0 ^ 2 * x 1, c0 * x 0 ^ 2 * x 2, eval x num3] f = 0 := by
    intro x; simp [f, num3, Am]; ring
  have hG_zero : ∀ x : Fin 3 → k, eval x G = 0 → eval x Am = 0 ∨ eval x (X 0 : MvPolynomial (Fin 3) k) = 0 := by
    intro x hx
    by_cases hx0 : x 0 = 0
    · exact Or.inr (by simpa using hx0)
    · left
      rw [eval_mv_aeval_3] at hx
      have hx' : eval ![c0 * x 0 ^ 3, c0 * x 0 ^ 2 * x 1, c0 * x 0 ^ 2 * x 2, eval x num3] g = 0 := by
        exact (congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp)).trans hx
      have hne : (![c0 * x 0 ^ 3, c0 * x 0 ^ 2 * x 1, c0 * x 0 ^ 2 * x 2, eval x num3] : Fin 4 → k) ≠ 0 := by
        intro hz; have := congrFun hz 0; simp [hc0, hx0] at this
      have hA := (onC_iff _ |>.mp ((hfg _ hne).mp ⟨hG_on_f x, hx'⟩)).2.2.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hA
      have : c0 ^ 3 * x 0 ^ 6 * eval x Am = 0 := by simp only [Am, map_sub, map_pow, map_mul, eval_X]; linear_combination hA
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (pow_ne_zero 3 hc0) (pow_ne_zero 6 hx0))
  have hg00c01 : eval ![0, 0, c0, 1] g ≠ 0 := by
    intro h0
    have hne : (![0, 0, c0, 1] : Fin 4 → k) ≠ 0 := by
      intro hz; have := congrFun hz 3; simp at this
    exact not_on_of_x0_zero_x2_ne (by simp) hc0 ((hfg _ hne).mp ⟨by simp [f], h0⟩)
  have hG_ne : G ≠ 0 := by
    intro h0
    have hv := congrArg (eval ![1, 0, 1]) h0
    rw [map_zero, eval_mv_aeval_3] at hv
    have hx' : eval ![c0, 0, c0, 1] g = 0 := by
      exact (congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp [num3, Am])).trans hv
    have hne : (![c0, 0, c0, 1] : Fin 4 → k) ≠ 0 := by
      intro hz; have := congrFun hz 3; simp at this
    have hf0 : eval ![c0, 0, c0, 1] f = 0 := by simp [f]; ring
    exact not_on_of_x1_zero_x0_x3_ne (by simp) hc0 one_ne_zero ((hfg _ hne).mp ⟨hf0, hx'⟩)
  obtain ⟨c, a, b, hc_ne, hGeq⟩ := factor_of_zero_subset_2 G Am (X 0) hG_ne
    irreducible_cusp_cubic
    (by simpa using irreducible_linear_3 (k := k) 1 0 0 (Or.inl one_ne_zero))
    hG_zero
  have hdeg_eq : 3 * a + b = 3 * e := by
    have h1 : (C c * Am ^ a * X 0 ^ b).IsHomogeneous (3 * a + b) := by
      convert ((isHomogeneous_C _ c).mul (hAm_hom.pow a)).mul ((isHomogeneous_X k 0).pow b) using 1
      ring
    have h1deg := h1.totalDegree (hGeq ▸ hG_ne)
    have h2deg := hG_hom.totalDegree hG_ne
    rw [← hGeq, h2deg] at h1deg; omega
  let φ : Fin 3 → Polynomial k := ![Polynomial.X, 0, 1]
  have hL : MvPolynomial.aeval φ G = Polynomial.C (c * (-1 : k) ^ a) * Polynomial.X ^ (2 * a + b) := by
    rw [hGeq]; simp [φ, Am]; ring
  have hR : MvPolynomial.aeval φ G =
      Polynomial.X ^ (2 * e) * MvPolynomial.aeval ![Polynomial.C c0 * Polynomial.X, 0, Polynomial.C c0, 1] g := by
    have := aeval_smul_hom g e hg (Polynomial.X ^ 2) ![Polynomial.C c0 * Polynomial.X, 0, Polynomial.C c0, 1]
    rw [← pow_mul] at this
    rw [← this]
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_univ.mono fun t _ => ?_
    change _ = _
    rw [eval_poly_aeval_3, eval_mv_aeval_3, eval_poly_aeval_4]
    exact congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp [φ, num3, Am] <;> ring)
  have hpoly : Polynomial.X ^ (2 * a + b) * Polynomial.C (c * (-1 : k) ^ a) =
      Polynomial.X ^ (2 * e) * MvPolynomial.aeval ![Polynomial.C c0 * Polynomial.X, 0, Polynomial.C c0, 1] g := by
    linear_combination hL.symm.trans hR
  have h2ab : 2 * a + b = 2 * e := by
    refine eq_of_X_pow_mul_eq_eval_zero hpoly ?_ ?_
    · simp [hc_ne]
    · rw [eval_poly_aeval_4]
      intro h0
      exact hg00c01 ((congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp)).trans h0)
  have ha_eq : a = e := by omega
  have hb_eq : b = 0 := by omega
  subst ha_eq; subst hb_eq
  have hv := congrArg (eval ![0, 1, 0]) hGeq
  rw [eval_mv_aeval_3] at hv
  have hlhs : eval ![0, 0, 0, (-1 : k)] g = 0 := by
    have := eval_smul_hom g a hg (-1 : k) ![0, 0, 0, 1]
    rw [show (-1 : k) • (![0, 0, 0, 1] : Fin 4 → k) = ![0, 0, 0, -1] by
      funext i; fin_cases i <;> simp] at this
    rw [this, ((hfg _ (on_ne_zero on_P0)).mpr on_P0).2, mul_zero]
  have hlhs' : eval (fun i => eval ![0, 1, 0]
      ((![C c0 * X 0 ^ 3, C c0 * X 0 ^ 2 * X 1, C c0 * X 0 ^ 2 * X 2, num3] :
        Fin 4 → MvPolynomial (Fin 3) k) i)) g = 0 := by
    exact (congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp [num3, Am])).trans hlhs
  rw [hlhs'] at hv
  simp [Am] at hv
  exact hc_ne hv.symm

set_option maxHeartbeats 400000 in
theorem case2_c3_zero_c12_ne {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 0 < e) (hg : g.IsHomogeneous e)
    (c0 c1 c2 : k) (h12 : c1 ≠ 0 ∨ c2 ≠ 0)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 0 * Qp k + Ap k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x)) :
    False := by
  classical
  set f := Lp c0 c1 c2 0 * Qp k + Ap k
  set Am : MvPolynomial (Fin 3) k := X 1 ^ 3 - X 0 ^ 2 * X 2
  set lm : MvPolynomial (Fin 3) k := C c0 * X 0 + C c1 * X 1 + C c2 * X 2
  set num3 : MvPolynomial (Fin 3) k := X 1 * X 2 * lm - Am
  set G : MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![X 0 ^ 2 * lm, X 0 * X 1 * lm, X 0 * X 2 * lm, num3] g
  have hAm_hom : Am.IsHomogeneous 3 :=
    ((isHomogeneous_X k 1).pow 3).sub (((isHomogeneous_X k 0).pow 2).mul (isHomogeneous_X k 2))
  have hlm_hom : lm.IsHomogeneous 1 :=
    (((isHomogeneous_C _ c0).mul (isHomogeneous_X k 0)).add
      ((isHomogeneous_C _ c1).mul (isHomogeneous_X k 1))).add
      ((isHomogeneous_C _ c2).mul (isHomogeneous_X k 2))
  have hnum_hom : num3.IsHomogeneous 3 :=
    (((isHomogeneous_X k 1).mul (isHomogeneous_X k 2)).mul hlm_hom).sub hAm_hom
  have hG_hom : G.IsHomogeneous (e * 3) :=
    isHomogeneous_mv_aeval g e 3 hg _ fun i => by
      fin_cases i
      · exact ((isHomogeneous_X k 0).pow 2).mul hlm_hom
      · exact ((isHomogeneous_X k 0).mul (isHomogeneous_X k 1)).mul hlm_hom
      · exact ((isHomogeneous_X k 0).mul (isHomogeneous_X k 2)).mul hlm_hom
      · exact hnum_hom
  have hG_on_f : ∀ x : Fin 3 → k,
      eval ![x 0 ^ 2 * eval x lm, x 0 * x 1 * eval x lm, x 0 * x 2 * eval x lm, eval x num3] f = 0 := by
    intro x; simp [f, lm, num3, Am]; ring
  have hG_zero : ∀ x : Fin 3 → k, eval x G = 0 →
      eval x Am = 0 ∨ eval x (X 0 : MvPolynomial (Fin 3) k) = 0 ∨ eval x lm = 0 := by
    intro x hx
    by_cases hx0 : x 0 = 0
    · exact Or.inr (Or.inl (by simpa using hx0))
    · by_cases hl0 : eval x lm = 0
      · exact Or.inr (Or.inr hl0)
      · left
        rw [eval_mv_aeval_3] at hx
        have hx' : eval ![x 0 ^ 2 * eval x lm, x 0 * x 1 * eval x lm, x 0 * x 2 * eval x lm,
            eval x num3] g = 0 := by
          exact (congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp)).trans hx
        have hne : (![x 0 ^ 2 * eval x lm, x 0 * x 1 * eval x lm, x 0 * x 2 * eval x lm,
            eval x num3] : Fin 4 → k) ≠ 0 := by
          intro hz; have := congrFun hz 0; simp [hx0, hl0] at this
        have hA := (onC_iff _ |>.mp ((hfg _ hne).mp ⟨hG_on_f x, hx'⟩)).2.2.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hA
        have : x 0 ^ 3 * eval x lm ^ 3 * eval x Am = 0 := by
          simp only [Am, map_sub, map_pow, map_mul, eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination hA
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (pow_ne_zero 3 hx0) (pow_ne_zero 3 hl0))
  have hex_r : ∃ r : k, r ≠ 0 ∧ r ^ 2 = c1 * r + c2 := by
    by_cases hc2 : c2 ≠ 0
    · set Pr : Polynomial k := Polynomial.X ^ 2 - Polynomial.C c1 * Polynomial.X - Polynomial.C c2
      have hdeg : Pr.degree ≠ 0 := by
        have hd : Pr.natDegree = 2 := by
          refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by simp [Pr]))
          simp only [Pr]
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
          exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
            (Polynomial.natDegree_mul_le.trans (by simp)))
        rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hd; omega), hd]
        norm_num
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Pr hdeg
      rw [Polynomial.IsRoot.def] at hr
      have hreq : r ^ 2 = c1 * r + c2 := by simp [Pr] at hr; linear_combination hr
      have hr0 : r ≠ 0 := fun hz => hc2 (by rw [hz] at hreq; simp at hreq; exact hreq.symm)
      exact ⟨r, hr0, hreq⟩
    · push Not at hc2; subst hc2
      have hc1 : c1 ≠ 0 := h12.resolve_right (not_not.mpr rfl)
      exact ⟨c1, hc1, by ring⟩
  obtain ⟨r, hr_ne, hr_eq⟩ := hex_r
  have hg_r : eval ![0, r ^ 3, r ^ 2, c0 * r] g ≠ 0 := by
    intro h0
    have hne : (![0, r ^ 3, r ^ 2, c0 * r] : Fin 4 → k) ≠ 0 := by
      intro hz; have := congrFun hz 2; simp [hr_ne] at this
    have hf0 : eval ![0, r ^ 3, r ^ 2, c0 * r] f = 0 := by
      simp only [f, map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination r ^ 7 * hr_eq
    exact not_on_of_x0_zero_x2_ne (by simp) (pow_ne_zero 2 hr_ne) ((hfg _ hne).mp ⟨hf0, h0⟩)
  have hG_ne : G ≠ 0 := by
    intro h0
    set Pg : Polynomial k :=
      MvPolynomial.aeval ![Polynomial.X * (Polynomial.C c0 * Polynomial.X + Polynomial.C (r ^ 2)),
        Polynomial.C r * (Polynomial.C c0 * Polynomial.X + Polynomial.C (r ^ 2)),
        Polynomial.C c0 * Polynomial.X + Polynomial.C (r ^ 2),
        Polynomial.C (c0 * r) + Polynomial.X] g
    have hPg0 : Pg.eval 0 ≠ 0 := by
      dsimp only [Pg]; rw [eval_poly_aeval_4]; intro h0
      exact hg_r ((congrArg (fun v => eval v g) (by funext i; fin_cases i <;> (simp [hr_eq]; try linear_combination r * hr_eq))).trans h0)
    have hPg_ne : Pg ≠ 0 := fun hz => hPg0 (by rw [hz, Polynomial.eval_zero])
    have hinf : Set.Infinite (Set.univ \ ((({0} : Finset k) ∪ Pg.roots.toFinset : Finset k) : Set k)) :=
      Set.infinite_univ.sdiff (Finset.finite_toSet _)
    obtain ⟨t, ht⟩ := hinf.nonempty
    simp only [Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_union,
      Finset.mem_singleton, Multiset.mem_toFinset, Polynomial.mem_roots hPg_ne, not_or] at ht
    have hGt := congrArg (eval ![t, r, 1]) h0
    rw [map_zero, eval_mv_aeval_3] at hGt
    have hvec : (fun i => eval ![t, r, 1]
        ((![X 0 ^ 2 * lm, X 0 * X 1 * lm, X 0 * X 2 * lm, num3] :
          Fin 4 → MvPolynomial (Fin 3) k) i)) =
        t • ![t * (c0 * t + r ^ 2), r * (c0 * t + r ^ 2), c0 * t + r ^ 2, c0 * r + t] := by
      funext i; match i with
      | 0 =>
        dsimp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
        simp only [lm, map_mul, map_add, map_pow, eval_C, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -t ^ 2 * hr_eq
      | 1 =>
        dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
        simp only [lm, map_mul, map_add, map_pow, eval_C, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -t * r * hr_eq
      | 2 =>
        dsimp only [Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
        simp only [lm, map_mul, map_add, map_pow, eval_C, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -t * hr_eq
      | 3 =>
        dsimp only [Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
        simp only [num3, Am, lm, map_mul, map_add, map_sub, map_pow, eval_C, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -r * hr_eq
    rw [hvec, eval_smul_hom g e hg] at hGt
    have hPgt : Pg.eval t = 0 := by
      rw [eval_poly_aeval_4]
      have := (mul_eq_zero.mp hGt).resolve_left (pow_ne_zero e ht.1)
      exact (congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp)).trans this
    exact ht.2 (by simpa [Polynomial.IsRoot.def] using hPgt)
  obtain ⟨c, a, b, d, hc_ne, hGeq⟩ := factor_of_zero_subset_3 G Am (X 0) lm hG_ne
    irreducible_cusp_cubic
    (by simpa using irreducible_linear_3 (k := k) 1 0 0 (Or.inl one_ne_zero))
    (by
      have hne12 : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0 := Or.inr h12
      simpa [lm] using irreducible_linear_3 (k := k) c0 c1 c2 hne12)
    hG_zero
  have hdeg_eq : 3 * a + b + d = 3 * e := by
    have h1 : (C c * Am ^ a * X 0 ^ b * lm ^ d).IsHomogeneous (3 * a + b + d) := by
      convert (((isHomogeneous_C _ c).mul (hAm_hom.pow a)).mul ((isHomogeneous_X k 0).pow b)).mul
        (hlm_hom.pow d) using 1
      ring
    have h1deg := h1.totalDegree (hGeq ▸ hG_ne)
    have h2deg := hG_hom.totalDegree hG_ne
    rw [← hGeq, h2deg] at h1deg; omega
  let φ : Fin 3 → Polynomial k := ![Polynomial.X, Polynomial.C r, 1]
  set Pg : Polynomial k :=
    MvPolynomial.aeval ![Polynomial.X * (Polynomial.C c0 * Polynomial.X + Polynomial.C (r ^ 2)),
      Polynomial.C r * (Polynomial.C c0 * Polynomial.X + Polynomial.C (r ^ 2)),
      Polynomial.C c0 * Polynomial.X + Polynomial.C (r ^ 2),
      Polynomial.C (c0 * r) + Polynomial.X] g
  have hL : MvPolynomial.aeval φ G =
      Polynomial.X ^ b * (Polynomial.C c *
        (Polynomial.C (r ^ 3) - Polynomial.X ^ 2) ^ a *
        (Polynomial.C c0 * Polynomial.X + Polynomial.C (r ^ 2)) ^ d) := by
    rw [hGeq]
    have hlm_φ : MvPolynomial.aeval φ lm = Polynomial.C c0 * Polynomial.X + Polynomial.C (r ^ 2) := by
      simp [φ, lm]; have := congrArg Polynomial.C hr_eq; simp [map_add, map_mul, map_pow] at this
      linear_combination -this
    simp [φ, Am, hlm_φ]; ring
  have hR : MvPolynomial.aeval φ G = Polynomial.X ^ e * Pg := by
    have := aeval_smul_hom g e hg Polynomial.X
      ![Polynomial.X * (Polynomial.C c0 * Polynomial.X + Polynomial.C (r ^ 2)),
        Polynomial.C r * (Polynomial.C c0 * Polynomial.X + Polynomial.C (r ^ 2)),
        Polynomial.C c0 * Polynomial.X + Polynomial.C (r ^ 2),
        Polynomial.C (c0 * r) + Polynomial.X]
    rw [← this]
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_univ.mono fun t _ => ?_
    change _ = _
    rw [eval_poly_aeval_3, eval_mv_aeval_3, eval_poly_aeval_4]
    exact congrArg (fun v => eval v g) (by
      funext i; match i with
      | 0 =>
        dsimp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
        simp only [φ, lm, map_mul, map_add, map_pow, eval_C, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
        linear_combination -t ^ 2 * hr_eq
      | 1 =>
        dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
        simp only [φ, lm, map_mul, map_add, map_pow, eval_C, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
        linear_combination -t * r * hr_eq
      | 2 =>
        dsimp only [Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
        simp only [φ, lm, map_mul, map_add, map_pow, eval_C, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
        linear_combination -t * hr_eq
      | 3 =>
        dsimp only [Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
        simp only [φ, num3, Am, lm, map_mul, map_add, map_sub, map_pow, eval_C, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
        linear_combination -r * hr_eq)
  have hb_eq : b = e := by
    refine eq_of_X_pow_mul_eq_eval_zero (hL.symm.trans hR) ?_ ?_
    · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, zero_pow two_ne_zero,
        sub_zero, mul_zero, zero_add]
      exact mul_ne_zero (mul_ne_zero hc_ne (pow_ne_zero a (pow_ne_zero 3 hr_ne)))
        (pow_ne_zero d (pow_ne_zero 2 hr_ne))
    · dsimp only [Pg]; rw [eval_poly_aeval_4]; intro h0
      exact hg_r ((congrArg (fun v => eval v g) (by funext i; fin_cases i <;> (simp [hr_eq]; try linear_combination r * hr_eq))).trans h0)
  have had_eq : 3 * a + d = 2 * e := by omega
  have hrel_nz : ∀ x : Fin 4 → k, eval x f = 0 → x 0 ≠ 0 →
      c0 * x 0 + c1 * x 1 + c2 * x 2 ≠ 0 →
      (c0 * x 0 + c1 * x 1 + c2 * x 2) ^ e * eval x g =
        c * (-(eval x (Qp k))) ^ a * (c0 * x 0 + c1 * x 1 + c2 * x 2) ^ (a + d) := by
    intro x hf hx0 hl0
    set lx := c0 * x 0 + c1 * x 1 + c2 * x 2
    have hnum_eq : eval ![x 0, x 1, x 2] num3 = x 0 * lx * x 3 := by
      simp only [num3, Am, lm, map_sub, map_add, map_mul, map_pow, eval_C, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [f, map_add, map_mul, eval_Lp, eval_Qp, eval_Ap] at hf
      linear_combination -hf
    have hGval := congrArg (eval ![x 0, x 1, x 2]) hGeq
    rw [eval_mv_aeval_3] at hGval
    have hvec : (fun i => eval ![x 0, x 1, x 2]
        ((![X 0 ^ 2 * lm, X 0 * X 1 * lm, X 0 * X 2 * lm, num3] :
          Fin 4 → MvPolynomial (Fin 3) k) i)) = (x 0 * lx) • x := by
      funext i; fin_cases i <;> simp [lm, lx, hnum_eq] <;> ring
    rw [hvec, eval_smul_hom g e hg, mul_pow] at hGval
    have hA_eq : eval ![x 0, x 1, x 2] Am = -(lx * eval x (Qp k)) := by
      simp only [Am, map_sub, map_pow, map_mul, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [f, map_add, map_mul, eval_Lp, eval_Qp, eval_Ap] at hf
      simp only [Qp, map_sub, map_mul, eval_X]
      linear_combination hf
    simp only [map_mul, map_pow, eval_C, eval_X, hA_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show eval ![x 0, x 1, x 2] lm = lx by simp [lm, lx], hb_eq] at hGval
    have hcancel : x 0 ^ e * (lx ^ e * eval x g) =
        x 0 ^ e * (c * (-(eval x (Qp k))) ^ a * lx ^ (a + d)) := by
      have : (-(lx * eval x (Qp k))) ^ a = lx ^ a * (-(eval x (Qp k))) ^ a := by
        rw [show -(lx * eval x (Qp k)) = lx * (-(eval x (Qp k))) by ring, mul_pow]
      rw [this] at hGval
      rw [pow_add]; linear_combination hGval
    exact mul_left_cancel₀ (pow_ne_zero e hx0) hcancel
  by_cases hcase : e ≤ a + d
  ·
    have hge : ∀ x : Fin 4 → k, eval x f = 0 → x 0 ≠ 0 →
        c0 * x 0 + c1 * x 1 + c2 * x 2 ≠ 0 →
        eval x g = c * (-(eval x (Qp k))) ^ a * (c0 * x 0 + c1 * x 1 + c2 * x 2) ^ (a + d - e) := by
      intro x hf hx0 hl0
      have h := hrel_nz x hf hx0 hl0
      rw [show a + d = e + (a + d - e) by omega, pow_add] at h
      exact mul_left_cancel₀ (pow_ne_zero e hl0) (by linear_combination h)
    have ha_pos : 1 ≤ a := by
      by_contra ha0; push Not at ha0
      have ha' : a = 0 := by omega
      subst ha'
      have hd_eq : d = 2 * e := by omega
      subst hd_eq
      by_cases hc2 : c2 ≠ 0
      ·
        set Pp : Polynomial k :=
          Polynomial.C c2 * Polynomial.X ^ 3 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0
        have hdeg : Pp.degree ≠ 0 := by
          have hd : Pp.natDegree = 3 := by
            refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by simp [Pp, hc2]))
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp [Polynomial.natDegree_C]))
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
            · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans le_rfl
            · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp [Polynomial.natDegree_X])
          rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hd; omega), hd]
          norm_num
        obtain ⟨p1, hp1⟩ := IsAlgClosed.exists_root Pp hdeg
        rw [Polynomial.IsRoot.def] at hp1
        have hp1_eq : c2 * p1 ^ 3 + c1 * p1 + c0 = 0 := by simpa [Pp] using hp1
        set Pg0 : Polynomial k :=
          MvPolynomial.aeval ![1, Polynomial.C p1, Polynomial.C (p1 ^ 3) + Polynomial.X,
            Polynomial.C p1 * (Polynomial.C (p1 ^ 3) + Polynomial.X) + Polynomial.C c2⁻¹] g
        have hPg0_eq : Pg0 = Polynomial.C (c * c2 ^ e) * Polynomial.X ^ e := by
          apply Polynomial.eq_of_infinite_eval_eq
          refine infinite_ne_zero.mono fun t ht => ?_
          change Polynomial.eval t Pg0 = Polynomial.eval t (Polynomial.C (c * c2 ^ e) * Polynomial.X ^ e)
          dsimp only [Pg0]; rw [eval_poly_aeval_4]
          have hf0 : eval ![1, p1, p1 ^ 3 + t, p1 * (p1 ^ 3 + t) + c2⁻¹] f = 0 := by
            simp [f]; field_simp; linear_combination hp1_eq
          have hl0 : c0 * 1 + c1 * p1 + c2 * (p1 ^ 3 + t) ≠ 0 := by
            have : c0 * 1 + c1 * p1 + c2 * (p1 ^ 3 + t) = c2 * t := by linear_combination hp1_eq
            rw [this]; exact mul_ne_zero hc2 ht
          have hv := hge ![1, p1, p1 ^ 3 + t, p1 * (p1 ^ 3 + t) + c2⁻¹] hf0 one_ne_zero hl0
          have hl_eq : c0 * 1 + c1 * p1 + c2 * (p1 ^ 3 + t) = c2 * t := by linear_combination hp1_eq
          have hsub : 0 + 2 * e - e = e := by omega
          simp only [hsub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            hl_eq, pow_zero, mul_one] at hv
          rw [show (fun i => Polynomial.eval t
            ((![1, Polynomial.C p1, Polynomial.C (p1 ^ 3) + Polynomial.X,
              Polynomial.C p1 * (Polynomial.C (p1 ^ 3) + Polynomial.X) + Polynomial.C c2⁻¹] :
              Fin 4 → Polynomial k) i)) =
            ![1, p1, p1 ^ 3 + t, p1 * (p1 ^ 3 + t) + c2⁻¹] by funext i; fin_cases i <;> simp]
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
          rw [hv]; rw [show c0 + c1 * p1 + c2 * (p1 ^ 3 + t) = c2 * t by linear_combination hp1_eq]; ring
        have hg0 := congrArg (Polynomial.eval 0) hPg0_eq
        dsimp only [Pg0] at hg0; rw [eval_poly_aeval_4] at hg0
        simp [zero_pow he.ne'] at hg0
        have hx : (![1, p1, p1 ^ 3, p1 ^ 4 + c2⁻¹] : Fin 4 → k) ≠ 0 := by
          intro hz; have := congrFun hz 0; simp at this
        have hf0 : eval ![1, p1, p1 ^ 3, p1 ^ 4 + c2⁻¹] f = 0 := by
          simp only [f, map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp, eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp; linear_combination c2 * hp1_eq
        have hg0' : eval ![1, p1, p1 ^ 3, p1 ^ 4 + c2⁻¹] g = 0 := by
          exact (congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp <;> ring)).trans hg0
        have hQ0 := (onC_iff _ |>.mp ((hfg _ hx).mp ⟨hf0, hg0'⟩)).2.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hQ0
        have : c2⁻¹ = 0 := by linear_combination hQ0
        exact inv_ne_zero hc2 this
      · push Not at hc2; subst hc2
        have hc1 : c1 ≠ 0 := h12.resolve_right (not_not.mpr rfl)
        set p1 := -c0 / c1
        set Pg0 : Polynomial k :=
          MvPolynomial.aeval ![1, Polynomial.C p1 + Polynomial.X,
            (Polynomial.C p1 + Polynomial.X) ^ 3 - Polynomial.C c1 * Polynomial.X,
            (Polynomial.C p1 + Polynomial.X) *
              ((Polynomial.C p1 + Polynomial.X) ^ 3 - Polynomial.C c1 * Polynomial.X) - 1] g
        have hPg0_eq : Pg0 = Polynomial.C (c * c1 ^ e) * Polynomial.X ^ e := by
          apply Polynomial.eq_of_infinite_eval_eq
          refine infinite_ne_zero.mono fun t ht => ?_
          change Polynomial.eval t Pg0 = Polynomial.eval t (Polynomial.C (c * c1 ^ e) * Polynomial.X ^ e)
          dsimp only [Pg0]; rw [eval_poly_aeval_4]
          have hp1_eq : c0 + c1 * p1 = 0 := by simp [p1]; field_simp; ring
          have hl_eq : c0 * 1 + c1 * (p1 + t) + 0 * ((p1 + t) ^ 3 - c1 * t) = c1 * t := by
            linear_combination hp1_eq
          have hf0 : eval ![1, p1 + t, (p1 + t) ^ 3 - c1 * t,
              (p1 + t) * ((p1 + t) ^ 3 - c1 * t) - 1] f = 0 := by
            simp only [f, map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp, eval_C,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            have h0 : c0 = -c1 * p1 := by linear_combination hp1_eq
            rw [h0]; ring
          have hl0 : c0 * 1 + c1 * (p1 + t) + 0 * ((p1 + t) ^ 3 - c1 * t) ≠ 0 := by
            rw [hl_eq]; exact mul_ne_zero hc1 ht
          have hv := hge _ hf0 one_ne_zero hl0
          have hsub : 0 + 2 * e - e = e := by omega
          simp only [hsub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            hl_eq, pow_zero, mul_one] at hv
          rw [show (fun i => Polynomial.eval t
            ((![1, Polynomial.C p1 + Polynomial.X,
              (Polynomial.C p1 + Polynomial.X) ^ 3 - Polynomial.C c1 * Polynomial.X,
              (Polynomial.C p1 + Polynomial.X) *
                ((Polynomial.C p1 + Polynomial.X) ^ 3 - Polynomial.C c1 * Polynomial.X) - 1] :
              Fin 4 → Polynomial k) i)) =
            ![1, p1 + t, (p1 + t) ^ 3 - c1 * t,
              (p1 + t) * ((p1 + t) ^ 3 - c1 * t) - 1] by funext i; fin_cases i <;> simp]
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
          rw [hv]; rw [show c0 + c1 * (p1 + t) + 0 * ((p1 + t) ^ 3 - c1 * t) = c1 * t by linear_combination hp1_eq]; ring
        have hg0 := congrArg (Polynomial.eval 0) hPg0_eq
        dsimp only [Pg0] at hg0; rw [eval_poly_aeval_4] at hg0
        simp [zero_pow he.ne'] at hg0
        have hp1_eq : c0 + c1 * p1 = 0 := by simp [p1]; field_simp; ring
        have hx : (![1, p1, p1 ^ 3, p1 ^ 4 - 1] : Fin 4 → k) ≠ 0 := by
          intro hz; have := congrFun hz 0; simp at this
        have hf0 : eval ![1, p1, p1 ^ 3, p1 ^ 4 - 1] f = 0 := by
          simp only [f, map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp, eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination -hp1_eq
        have hg0' : eval ![1, p1, p1 ^ 3, p1 ^ 4 - 1] g = 0 := by
          exact (congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp <;> ring)).trans hg0
        have hQ0 := (onC_iff _ |>.mp ((hfg _ hx).mp ⟨hf0, hg0'⟩)).2.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hQ0
        have : (-1 : k) = 0 := by linear_combination hQ0
        exact neg_ne_zero.mpr one_ne_zero this
    by_cases hc2 : c2 ≠ 0
    ·
      set den : Polynomial k := Polynomial.C c0 * Polynomial.X + Polynomial.C c2
      set Pg0 : Polynomial k :=
        MvPolynomial.aeval ![Polynomial.X * den, 0, den, Polynomial.X] g
      have hPg0_0 : Pg0.eval 0 = 0 := by
        have hpoly : Pg0 = Polynomial.C c * (-(Polynomial.X ^ 2 * den)) ^ a *
            (den ^ 2) ^ (a + d - e) := by
          apply Polynomial.eq_of_infinite_eval_eq
          have hinf : Set.Infinite (Set.univ \ (((({0} : Finset k) ∪ den.roots.toFinset) : Finset k) : Set k)) :=
            Set.infinite_univ.sdiff (Finset.finite_toSet _)
          refine hinf.mono fun t ht => ?_
          simp only [Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_union,
            Finset.mem_singleton, Multiset.mem_toFinset, not_or] at ht
          have hden_ne : den ≠ 0 := by
            intro hz; have := congrArg (Polynomial.eval 0) hz; simp [den, hc2] at this
          have hdt : den.eval t ≠ 0 := by
            intro hz; exact ht.2 ((Polynomial.mem_roots hden_ne).mpr hz)
          have hdt' : c0 * t + c2 ≠ 0 := by simpa [den] using hdt
          have hf0 : eval ![t * (c0 * t + c2), 0, c0 * t + c2, t] f = 0 := by
            simp [f]; ring
          have hl_eq : c0 * (t * (c0 * t + c2)) + c1 * 0 + c2 * (c0 * t + c2) =
              (c0 * t + c2) ^ 2 := by ring
          have hv := hge ![t * (c0 * t + c2), 0, c0 * t + c2, t] hf0
            (mul_ne_zero ht.1 hdt') (by change c0 * (t * (c0 * t + c2)) + c1 * 0 + c2 * (c0 * t + c2) ≠ 0; rw [hl_eq]; exact pow_ne_zero 2 hdt')
          change Polynomial.eval t Pg0 = _
          dsimp only [Pg0]; rw [eval_poly_aeval_4]
          rw [show (fun i => Polynomial.eval t
            ((![Polynomial.X * den, 0, den, Polynomial.X] : Fin 4 → Polynomial k) i)) =
            ![t * (c0 * t + c2), 0, c0 * t + c2, t] by funext i; fin_cases i <;> simp [den]]
          rw [hv]; simp [den, hl_eq]; ring
        rw [hpoly]; simp [zero_pow (by omega : a ≠ 0)]
      have hx : (![0, 0, c2, 0] : Fin 4 → k) ≠ 0 := by
        intro hz; have := congrFun hz 2; simp [hc2] at this
      have hPg0_eq : eval ![0, 0, c2, 0] g = 0 := by
        dsimp only [Pg0] at hPg0_0; rw [eval_poly_aeval_4] at hPg0_0
        exact (congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp [den])).trans hPg0_0
      exact not_on_of_x0_zero_x2_ne (by simp) hc2 ((hfg _ hx).mp ⟨by simp [f], hPg0_eq⟩)
    · push Not at hc2; subst hc2
      by_cases hc0 : c0 ≠ 0
      ·
        set Pg0 : Polynomial k := MvPolynomial.aeval ![Polynomial.X, 0, 1, Polynomial.C c0⁻¹] g
        have hPg0_eq : Pg0 = Polynomial.C (c * (-c0⁻¹) ^ a * c0 ^ (a + d - e)) * Polynomial.X ^ (a + (a + d - e)) := by
          apply Polynomial.eq_of_infinite_eval_eq
          refine infinite_ne_zero.mono fun t ht => ?_
          change Polynomial.eval t Pg0 = _
          dsimp only [Pg0]; rw [eval_poly_aeval_4]
          have hf0 : eval ![t, 0, 1, c0⁻¹] f = 0 := by simp [f]; field_simp; ring
          have hl0 : c0 * t + c1 * 0 + 0 * 1 ≠ 0 := by simpa using mul_ne_zero hc0 ht
          have hv := hge ![t, 0, 1, c0⁻¹] hf0 ht hl0
          rw [show (fun i => Polynomial.eval t
            ((![Polynomial.X, 0, 1, Polynomial.C c0⁻¹] : Fin 4 → Polynomial k) i)) =
            ![t, 0, 1, c0⁻¹] by funext i; fin_cases i <;> simp]
          rw [hv]; simp [mul_pow, pow_add]; ring
        have hg0 := congrArg (Polynomial.eval 0) hPg0_eq
        dsimp only [Pg0] at hg0; rw [eval_poly_aeval_4] at hg0
        simp [zero_pow (by omega : a + (a + d - e) ≠ 0)] at hg0
        have hx : (![0, 0, 1, c0⁻¹] : Fin 4 → k) ≠ 0 := by
          intro hz; have := congrFun hz 2; simp at this
        have hg0' : eval ![0, 0, 1, c0⁻¹] g = 0 := by
          exact (congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp)).trans hg0
        have hf0' : eval ![0, 0, 1, c0⁻¹] f = 0 := by
          simp only [f, map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp, eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        exact not_on_of_x0_zero_x2_ne (x := ![0, 0, 1, c0⁻¹]) rfl one_ne_zero ((hfg _ hx).mp ⟨hf0', hg0'⟩)
      · push Not at hc0; subst hc0
        have hc1 : c1 ≠ 0 := h12.resolve_right (not_not.mpr rfl)
        set Pg0 : Polynomial k := MvPolynomial.aeval ![Polynomial.X, Polynomial.X, 1,
          Polynomial.C c1⁻¹ * (Polynomial.C (c1 + 1) - Polynomial.X)] g
        have hPg0_eq : Pg0 =
            Polynomial.C (c * c1 ^ (a + d - e)) *
            (Polynomial.X * (Polynomial.X - 1) * Polynomial.C c1⁻¹) ^ a *
            Polynomial.X ^ (a + d - e) := by
          apply Polynomial.eq_of_infinite_eval_eq
          refine infinite_ne_zero.mono fun t ht => ?_
          change Polynomial.eval t Pg0 = _
          dsimp only [Pg0]; rw [eval_poly_aeval_4]
          have hf0 : eval ![t, t, 1, c1⁻¹ * (c1 + 1 - t)] f = 0 := by
            simp [f]; field_simp; ring
          have hl0 : 0 * t + c1 * t + 0 * 1 ≠ 0 := by simpa using mul_ne_zero hc1 ht
          have hv := hge ![t, t, 1, c1⁻¹ * (c1 + 1 - t)] hf0 ht hl0
          rw [show (fun i => Polynomial.eval t
            ((![Polynomial.X, Polynomial.X, 1,
              Polynomial.C c1⁻¹ * (Polynomial.C (c1 + 1) - Polynomial.X)] : Fin 4 → Polynomial k) i)) =
            ![t, t, 1, c1⁻¹ * (c1 + 1 - t)] by funext i; fin_cases i <;> simp]
          rw [hv]; simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            eval_Qp, map_mul, map_sub, map_pow, eval_X]
          have hQv : -(t * (c1⁻¹ * (c1 + 1 - t)) - t * 1) = t * (t - 1) * c1⁻¹ := by
            calc -(t * (c1⁻¹ * (c1 + 1 - t)) - t * 1)
                = t * (1 - c1⁻¹ * c1 - c1⁻¹ + c1⁻¹ * t) := by ring
              _ = t * (1 - 1 - c1⁻¹ + c1⁻¹ * t) := by rw [inv_mul_cancel₀ hc1]
              _ = t * (t - 1) * c1⁻¹ := by ring
          rw [hQv, show 0 * t + c1 * t + 0 * 1 = c1 * t by ring, mul_pow, mul_pow, mul_pow]
          ring
        have hg0 := congrArg (Polynomial.eval 0) hPg0_eq
        dsimp only [Pg0] at hg0; rw [eval_poly_aeval_4] at hg0
        simp [zero_pow (by omega : a ≠ 0)] at hg0
        have hx : (![0, 0, 1, c1⁻¹ * (c1 + 1)] : Fin 4 → k) ≠ 0 := by
          intro hz; have := congrFun hz 2; simp at this
        have hg0' : eval ![0, 0, 1, c1⁻¹ * (c1 + 1)] g = 0 := by
          exact (congrArg (fun v => eval v g) (by
            funext i; match i with | 0 => simp | 1 => simp | 2 => simp | 3 => simp)).trans hg0
        have hf0' : eval ![0, 0, 1, c1⁻¹ * (c1 + 1)] f = 0 := by
          simp only [f, map_add, map_mul, eval_Lp, eval_Qp, eval_Ap]
          change (0 * 0 + c1 * 0 + 0 * 1 + 0 * (c1⁻¹ * (c1 + 1))) * (0 * (c1⁻¹ * (c1 + 1)) - 0 * 1) +
            (0 ^ 3 - 0 ^ 2 * 1) = 0
          ring
        exact not_on_of_x0_zero_x2_ne (x := ![0, 0, 1, c1⁻¹ * (c1 + 1)]) rfl one_ne_zero ((hfg _ hx).mp ⟨hf0', hg0'⟩)
  ·
    push Not at hcase
    have hlt : ∀ x : Fin 4 → k, eval x f = 0 → x 0 ≠ 0 →
        c0 * x 0 + c1 * x 1 + c2 * x 2 ≠ 0 →
        (c0 * x 0 + c1 * x 1 + c2 * x 2) ^ (e - (a + d)) * eval x g = c * (-(eval x (Qp k))) ^ a := by
      intro x hf hx0 hl0
      have h := hrel_nz x hf hx0 hl0
      rw [show e = (a + d) + (e - (a + d)) by omega, pow_add] at h
      exact mul_left_cancel₀ (pow_ne_zero (a + d) hl0) (by
        calc (c0 * x 0 + c1 * x 1 + c2 * x 2) ^ (a + d) *
              ((c0 * x 0 + c1 * x 1 + c2 * x 2) ^ (e - (a + d)) * eval x g)
            = (c0 * x 0 + c1 * x 1 + c2 * x 2) ^ (a + d) *
              (c0 * x 0 + c1 * x 1 + c2 * x 2) ^ (e - (a + d)) * eval x g := by ring
          _ = c * (-(eval x (Qp k))) ^ a * (c0 * x 0 + c1 * x 1 + c2 * x 2) ^ (a + d) := h
          _ = (c0 * x 0 + c1 * x 1 + c2 * x 2) ^ (a + d) * (c * (-(eval x (Qp k))) ^ a) := by ring)
    by_cases hc2 : c2 ≠ 0
    · set Pp : Polynomial k :=
        Polynomial.C c2 * Polynomial.X ^ 3 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0
      have hdeg : Pp.degree ≠ 0 := by
        have hnd : Pp.natDegree = 3 := by
          refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by
            simp only [Pp, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
              Polynomial.coeff_C_mul_X, Polynomial.coeff_C, if_true, if_false, add_zero, zero_add,
              Nat.reduceEqDiff, OfNat.ofNat_ne_zero]; exact hc2))
          dsimp only [Pp]; compute_degree!
        rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hnd; omega), hnd]
        norm_num
      obtain ⟨p1, hp1⟩ := IsAlgClosed.exists_root Pp hdeg
      rw [Polynomial.IsRoot.def] at hp1
      have hp1_eq : c2 * p1 ^ 3 + c1 * p1 + c0 = 0 := by simpa [Pp] using hp1
      set Pg0 : Polynomial k :=
        MvPolynomial.aeval ![1, Polynomial.C p1, Polynomial.C (p1 ^ 3) + Polynomial.X,
          Polynomial.C p1 * (Polynomial.C (p1 ^ 3) + Polynomial.X) + Polynomial.C c2⁻¹] g
      have hpoly : (Polynomial.C c2 * Polynomial.X) ^ (e - (a + d)) * Pg0 =
          Polynomial.C (c * (-c2⁻¹) ^ a) := by
        apply Polynomial.eq_of_infinite_eval_eq
        refine infinite_ne_zero.mono fun t ht => ?_
        simp only [Set.mem_setOf_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
          Polynomial.eval_X, eval_poly_aeval_4]
        have hl_eq : c0 * 1 + c1 * p1 + c2 * (p1 ^ 3 + t) = c2 * t := by linear_combination hp1_eq
        have hf0 : eval ![1, p1, p1 ^ 3 + t, p1 * (p1 ^ 3 + t) + c2⁻¹] f = 0 := by
          simp [f]; field_simp; linear_combination hp1_eq
        have hl0 : c0 * 1 + c1 * p1 + c2 * (p1 ^ 3 + t) ≠ 0 := by
          rw [hl_eq]; exact mul_ne_zero hc2 ht
        have hv := hlt ![1, p1, p1 ^ 3 + t, p1 * (p1 ^ 3 + t) + c2⁻¹] hf0 one_ne_zero hl0
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hv
        rw [hl_eq] at hv
        have hQ : -(eval ![1, p1, p1 ^ 3 + t, p1 * (p1 ^ 3 + t) + c2⁻¹] (Qp k)) = -c2⁻¹ := by
          simp only [eval_Qp, map_sub, map_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
        rw [hQ] at hv
        dsimp only [Pg0]; rw [eval_poly_aeval_4]
        rw [show (fun i => Polynomial.eval t
          ((![1, Polynomial.C p1, Polynomial.C (p1 ^ 3) + Polynomial.X,
            Polynomial.C p1 * (Polynomial.C (p1 ^ 3) + Polynomial.X) + Polynomial.C c2⁻¹] :
            Fin 4 → Polynomial k) i)) = ![1, p1, p1 ^ 3 + t, p1 * (p1 ^ 3 + t) + c2⁻¹] by
            funext i; match i with
            | 0 => change (1 : Polynomial k).eval t = _; simp
            | 1 => change (Polynomial.C p1).eval t = _; simp
            | 2 => change (Polynomial.C (p1 ^ 3) + Polynomial.X).eval t = _; simp
            | 3 => change (Polynomial.C p1 * (Polynomial.C (p1 ^ 3) + Polynomial.X) + Polynomial.C c2⁻¹).eval t = _; simp]
        exact hv
      have hev0 := congrArg (Polynomial.eval 0) hpoly
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        zero_pow (by omega : e - (a + d) ≠ 0), mul_zero, zero_mul] at hev0
      exact (mul_eq_zero.mp hev0.symm).elim hc_ne (pow_ne_zero a (neg_ne_zero.mpr (inv_ne_zero hc2)))
    · push Not at hc2; subst hc2
      have hc1 : c1 ≠ 0 := h12.resolve_right (not_not.mpr rfl)
      set p1 := -c0 / c1
      set Pg0 : Polynomial k :=
        MvPolynomial.aeval ![1, Polynomial.C p1 + Polynomial.X,
          (Polynomial.C p1 + Polynomial.X) ^ 3 - Polynomial.C c1 * Polynomial.X,
          (Polynomial.C p1 + Polynomial.X) *
            ((Polynomial.C p1 + Polynomial.X) ^ 3 - Polynomial.C c1 * Polynomial.X) - 1] g
      have hpoly : (Polynomial.C c1 * Polynomial.X) ^ (e - (a + d)) * Pg0 =
          Polynomial.C c := by
        apply Polynomial.eq_of_infinite_eval_eq
        refine infinite_ne_zero.mono fun t ht => ?_
        simp only [Set.mem_setOf_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
          Polynomial.eval_X, eval_poly_aeval_4]
        have hp1_eq : c0 + c1 * p1 = 0 := by simp [p1]; field_simp; ring
        have hl_eq : c0 * 1 + c1 * (p1 + t) + 0 * ((p1 + t) ^ 3 - c1 * t) = c1 * t := by
          linear_combination hp1_eq
        have hf0 : eval ![1, p1 + t, (p1 + t) ^ 3 - c1 * t,
            (p1 + t) * ((p1 + t) ^ 3 - c1 * t) - 1] f = 0 := by
          have h0 : c0 = -c1 * p1 := by linear_combination hp1_eq
          simp [f, h0]; ring
        have hl0 : c0 * 1 + c1 * (p1 + t) + 0 * ((p1 + t) ^ 3 - c1 * t) ≠ 0 := by
          rw [hl_eq]; exact mul_ne_zero hc1 ht
        have hv := hlt _ hf0 one_ne_zero hl0
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hv
        rw [hl_eq] at hv
        have hQ : -(eval ![1, p1 + t, (p1 + t) ^ 3 - c1 * t,
            (p1 + t) * ((p1 + t) ^ 3 - c1 * t) - 1] (Qp k)) = 1 := by
          simp only [eval_Qp, map_sub, map_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
        rw [hQ, one_pow, mul_one] at hv
        dsimp only [Pg0]; rw [eval_poly_aeval_4]
        rw [show (fun i => Polynomial.eval t
          ((![1, Polynomial.C p1 + Polynomial.X,
            (Polynomial.C p1 + Polynomial.X) ^ 3 - Polynomial.C c1 * Polynomial.X,
            (Polynomial.C p1 + Polynomial.X) *
              ((Polynomial.C p1 + Polynomial.X) ^ 3 - Polynomial.C c1 * Polynomial.X) - 1] :
            Fin 4 → Polynomial k) i)) =
          ![1, p1 + t, (p1 + t) ^ 3 - c1 * t, (p1 + t) * ((p1 + t) ^ 3 - c1 * t) - 1] by
            funext i; match i with
            | 0 => change (1 : Polynomial k).eval t = _; simp
            | 1 => change (Polynomial.C p1 + Polynomial.X).eval t = _; simp
            | 2 => change ((Polynomial.C p1 + Polynomial.X) ^ 3 - Polynomial.C c1 * Polynomial.X).eval t = _; simp
            | 3 => change ((Polynomial.C p1 + Polynomial.X) * ((Polynomial.C p1 + Polynomial.X) ^ 3 - Polynomial.C c1 * Polynomial.X) - 1).eval t = _; simp]
        exact hv
      have hev0 := congrArg (Polynomial.eval 0) hpoly
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        zero_pow (by omega : e - (a + d) ≠ 0), mul_zero, zero_mul] at hev0
      exact hc_ne hev0.symm

theorem case2_proof {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 0 < e) (hg : g.IsHomogeneous e)
    (c0 c1 c2 c3 : k)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 c3 * Qp k + Ap k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x)) :
    False := by
  by_cases hc3 : c3 ≠ 0
  · exact case2_c3_ne_zero g e he hg c0 c1 c2 c3 hc3 hfg
  · push Not at hc3; subst hc3
    by_cases h12 : c1 ≠ 0 ∨ c2 ≠ 0
    · exact case2_c3_zero_c12_ne g e he hg c0 c1 c2 h12 hfg
    · push Not at h12; rcases h12 with ⟨rfl, rfl⟩
      by_cases hc0 : c0 ≠ 0
      · exact case2_c3_zero_c0_only g e he hg c0 hc0 hfg
      · push Not at hc0; subst hc0
        exact case2_A_only g e he hg (by simpa using hfg)


theorem cubic_smooth_at_P0_iff {k : Type*} [Field k] (c0 c1 c2 c3 b : k) :
    let f := Lp c0 c1 c2 c3 * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k
    (MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 0 f) = 0 ∧
     MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 1 f) = 0 ∧
     MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 f) = 0 ∧
     MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 3 f) = 0) ↔
    (c3 = 0 ∧ b = -1) := by
  intro f
  have h0 : eval ![0, 0, 0, 1] (pderiv 0 f) = c3 := by
    simp [f, Lp, Qp, Ap, Bp, Dp, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X]
  have h1 : eval ![0, 0, 0, 1] (pderiv 1 f) = -(1 + b) := by
    simp [f, Lp, Qp, Ap, Bp, Dp, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X]
  have h2 : eval ![0, 0, 0, 1] (pderiv 2 f) = 0 := by
    simp [f, Lp, Qp, Ap, Bp, Dp, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X]
  have h3 : eval ![0, 0, 0, 1] (pderiv 3 f) = 0 := by
    simp [f, Lp, Qp, Ap, Bp, Dp, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X]
  rw [h0, h1, h2, h3]
  constructor
  · rintro ⟨hc3, hb, _, _⟩; exact ⟨hc3, by linear_combination -hb⟩
  · rintro ⟨hc3, hb⟩; exact ⟨hc3, by linear_combination -hb, rfl, rfl⟩

theorem case3_smooth {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 0 < e) (hg : g.IsHomogeneous e)
    (c0 c1 c2 c3 b : k)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 c3 * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k) = 0 ∧
        eval x g = 0) ↔ OnMacaulayQuartic x))
    (hsmooth0 : ¬ (c3 = 0 ∧ b = -1))
    (hsmoothL1 : ∀ r : k, r ^ 3 = 1 →
      (b + 2) * r ^ 2 - (c1 + c3) * r - (c0 + c2) ≠ 0)
    (hsmoothPt : ∀ t : k, t ≠ 0 → t ^ 3 ≠ 1 →
      ¬ ((b + 1) * t ^ 3 + 1 = 0 ∧
         c0 + c1 * t + c2 * t ^ 3 + c3 * t ^ 4 + (b + 2) * t ^ 2 = 0)) :
    False := by
  set f := Lp c0 c1 c2 c3 * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k
  set d5 : k := b ^ 2 * c0 + b ^ 2 * c2 + 2 * b * c0 + b * c1 * c3 + 2 * b * c2 +
    c0 + c1 * c3 + c2 - c3 ^ 2
  by_cases hd5 : d5 = 0
  ·
    set a_q : k := -(c0 + c2)
    set b_q : k := b + 2
    set c_q : k := 1
    set d_q : k := -(c1 + c3) / 2
    set e_q : k := -c1 / 2
    set f_q : k := (b + 3) / 2
    have hdet_eq : a_q * b_q * c_q + 2 * d_q * e_q * f_q -
        a_q * f_q ^ 2 - b_q * e_q ^ 2 - c_q * d_q ^ 2 = 0 := by
      have : 4 * (a_q * b_q * c_q + 2 * d_q * e_q * f_q -
          a_q * f_q ^ 2 - b_q * e_q ^ 2 - c_q * d_q ^ 2) = d5 := by
        simp only [a_q, b_q, c_q, d_q, e_q, f_q, d5]; ring
      rw [hd5] at this
      exact (mul_eq_zero.mp this).resolve_left (by norm_num : (4 : k) ≠ 0)
    refine conic_pencil_contra f g e he hg hfg (fun x => ![x 0, x 1 + x 2, x 0, x 1])
      (fun x y => by funext i; fin_cases i <;> simp <;> ring)
      (fun s x => by funext i; fin_cases i <;> simp <;> ring)
      (fun x hx => by
        have e0 := congrFun hx 0; have e1 := congrFun hx 1; have e2 := congrFun hx 2
        simp at e0 e1 e2
        have e1' : x 1 = 0 := by
          have e3 := congrFun hx 3; simp at e3; exact e3
        have e2' : x 2 = 0 := by linear_combination e1 - e1'
        funext i; fin_cases i <;> simp [e0, e1', e2'])
      a_q b_q c_q d_q e_q f_q ?_ hdet_eq (by
        by_cases hb0 : b_q ≠ 0
        · exact ⟨0, 1, by simpa using hb0⟩
        · push Not at hb0
          by_cases ha0 : a_q ≠ 0
          · exact ⟨1, 0, by simpa using ha0⟩
          · push Not at ha0
            by_cases hd0 : d_q ≠ 0
            · exact ⟨1, 1, by simp [ha0, hb0, hd0]⟩
            · push Not at hd0
              exfalso
              have hbv : b = -2 := by linear_combination hb0
              have hc13 : c1 + c3 = 0 := by simp [d_q] at hd0; linear_combination -hd0
              have hc02 : c0 + c2 = 0 := by simp [a_q] at ha0; linear_combination -ha0
              exact hsmoothL1 1 (one_pow 3) (by simp; linear_combination hbv - hc13 - hc02))
      ![0, 1, -1] ?_ ?_
    · intro u v w
      simp only [f, map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp,
        eval_C, a_q, b_q, c_q, d_q, e_q, f_q,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    ·
      by_contra hall; push Not at hall
      have hdu : 2 * a_q * 0 + 2 * d_q * 1 + 2 * e_q * (-1) = 0 := hall.1
      have hdv : 2 * d_q * 0 + 2 * b_q * 1 + 2 * f_q * (-1) = 0 := hall.2.1
      have hc3 : c3 = 0 := by simp only [d_q, e_q] at hdu; linear_combination -hdu
      have hb1 : b = -1 := by simp only [b_q, f_q] at hdv; linear_combination hdv
      exact hsmooth0 ⟨hc3, hb1⟩
    · intro u v w hK hon
      rcases onC_iff _ |>.mp hon with ⟨hne, hQ, hA, hD⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hQ hA hD
      by_cases hw : w = 0
      · subst hw
        have hu0 : u = 0 := by
          by_contra hu
          have hvu : (v / u) ^ 3 = 1 := by
            have hA' : v ^ 3 - u ^ 3 = 0 := by linear_combination hA
            have : (v / u) ^ 3 - 1 = 0 := by field_simp; linear_combination hA'
            linear_combination this
          have hΛ := hsmoothL1 (v / u) hvu
          have hK' : a_q * u ^ 2 + b_q * v ^ 2 + 2 * d_q * u * v = 0 := by
            simpa [c_q, e_q, f_q] using hK
          apply hΛ
          have : u ^ 2 * ((b + 2) * (v / u) ^ 2 - (c1 + c3) * (v / u) - (c0 + c2)) = 0 := by
            simp only [a_q, b_q, d_q] at hK'; field_simp; linear_combination hK'
          exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hu)
        subst hu0
        by_cases hv : v = 0
        · subst hv; left; funext i; fin_cases i <;> simp
        · exact False.elim (not_on_of_x0_zero_x1_ne (by simp) (by simpa using hv) hon)
      · right
        have hu0 : u = 0 := by
          have : -(u * w) = 0 := by linear_combination hQ
          exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_right hw
        subst hu0
        have hv_eq : v = -w := by
          have hv0 : v + w = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (by simpa using hA)
          linear_combination hv0
        refine ⟨-w, ?_⟩
        funext i; fin_cases i <;> simp [hv_eq]
  ·
    set d4 : k := b ^ 3 + 4 * b ^ 2 + b * c0 * c3 + b * c1 * c2 + 5 * b +
      c0 * c3 + c1 * c2 - 2 * c2 * c3 + 2
    set d3 : k := 2 * b ^ 2 * c1 + b * c0 * c2 + 5 * b * c1 - 3 * b * c3 +
      c0 * c2 + 3 * c1 - c2 ^ 2 - 5 * c3
    set d2 : k := 2 * b ^ 2 * c0 + 7 * b * c0 + b * c1 ^ 2 - b * c2 +
      5 * c0 + c1 ^ 2 - c1 * c3 - 3 * c2
    set d1 : k := 2 * b * c0 * c1 - b + 2 * c0 * c1 - c0 * c3 - c1 * c2 - 2
    set d0 : k := b * c0 ^ 2 + c0 ^ 2 - c0 * c2 - c1 - c3
    set Pdet : Polynomial k :=
      Polynomial.C d0 + Polynomial.C d1 * Polynomial.X + Polynomial.C d2 * Polynomial.X ^ 2 +
      Polynomial.C d3 * Polynomial.X ^ 3 + Polynomial.C d4 * Polynomial.X ^ 4 +
      Polynomial.C d5 * Polynomial.X ^ 5
    have hdeg : Pdet.degree ≠ 0 := by
      have hnd : Pdet.natDegree = 5 := by
        refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by simp [Pdet, hd5]))
        dsimp only [Pdet]; compute_degree!
      rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hnd; omega), hnd]
      norm_num
    have hex_t : ∃ t : k, Pdet.eval t = 0 ∧
        ((-b - c0 * t - c2 * t - 2) ≠ 0 ∨
         (b * t + c1 + c3 + 2 * t) ≠ 0 ∨
         (c0 - c1 * t + c2 - c3 * t) / 2 ≠ 0) := by
      classical
      by_contra hnone; push Not at hnone
      obtain ⟨t0, ht0_root⟩ := IsAlgClosed.exists_root Pdet hdeg
      rw [Polynomial.IsRoot.def] at ht0_root
      obtain ⟨hA0, hB0, hD0⟩ := hnone t0 ht0_root
      have hD0' : c0 - c1 * t0 + c2 - c3 * t0 = 0 := by linear_combination 2 * hD0
      have hS_ne : c0 + c2 ≠ 0 := fun hS => by
        have hb2 : b + 2 = 0 := by linear_combination -hA0 - t0 * hS
        have hc13 : c1 + c3 = 0 := by linear_combination hB0 - t0 * hb2
        exact hsmoothL1 1 (one_pow 3) (by simp; linear_combination hb2 - hc13 - hS)
      have huniq_t : ∀ t : k, Pdet.eval t = 0 → t = t0 := by
        intro t ht_r
        obtain ⟨hAt, _, _⟩ := hnone t ht_r
        exact (mul_eq_zero.mp (by linear_combination hA0 - hAt : (c0 + c2) * (t - t0) = 0)
          |>.resolve_left hS_ne |> sub_eq_zero.mp)
      have ht03 : t0 ^ 3 = 1 := by
        have h : (c0 + c2) * (1 - t0 ^ 3) = 0 := by
          linear_combination hD0' + t0 * hB0 + t0 ^ 2 * hA0
        have := (mul_eq_zero.mp h).resolve_left hS_ne
        linear_combination -this
      have ht0_ne : t0 ≠ 0 := fun hz => by rw [hz] at ht03; norm_num at ht03
      have hP_ne : Pdet ≠ 0 := fun hz => hd5 (by
        have := congrArg (fun p : Polynomial k => p.coeff 5) hz
        simp [Pdet, Polynomial.coeff_C_mul_X_pow] at this; exact this)
      have hnd : Pdet.natDegree = 5 := by
        refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by simp [Pdet, hd5]))
        dsimp only [Pdet]; compute_degree!
      have hcard := IsAlgClosed.card_roots_eq_natDegree (p := Pdet)
      rw [hnd] at hcard
      have hroots : Pdet.roots = Multiset.replicate 5 t0 :=
        Multiset.eq_replicate.mpr ⟨hcard, fun r hr => huniq_t r ((Polynomial.mem_roots hP_ne).mp hr)⟩
      have hP_fac : Pdet = Polynomial.C d5 * (Polynomial.X - Polynomial.C t0) ^ 5 := by
        have hl : Pdet.leadingCoeff = d5 := by
          rw [Polynomial.leadingCoeff, hnd]
          simp only [Pdet, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; norm_num
        have hsp := (IsAlgClosed.splits Pdet).eq_prod_roots
        rw [hroots, hl] at hsp
        simp only [Multiset.map_replicate, Multiset.prod_replicate] at hsp
        exact hsp
      set S : k := (c0 + c2) * t0
      set c0p : k := c0 * t0
      set c1p : k := c1 * t0 ^ 2
      set U : k := c0p + c1p + 1
      have hS0 : S ≠ 0 := mul_ne_zero hS_ne ht0_ne
      have hc0_eq : c0 = c0p * t0 ^ 2 := by simp only [c0p]; linear_combination -c0 * ht03
      have hc1_eq : c1 = c1p * t0 := by simp only [c1p]; linear_combination -c1 * ht03
      have hb_eq : b = -S - 2 := by simp only [S]; linear_combination -hA0
      have hc2_eq : c2 = (S - c0p) * t0 ^ 2 := by
        simp only [S, c0p]; linear_combination -c2 * ht03
      have hc3_eq : c3 = (S - c1p) * t0 := by
        have hc13 : c1 + c3 = S * t0 := by
          simp only [S, c0p]; linear_combination hB0 + t0 * hA0
        simp only [c1p]; linear_combination hc13 + c1 * ht03
      set Q : Polynomial k := Pdet.comp (Polynomial.C t0 * (Polynomial.X + 1))
      have hQ_rhs : Q = Polynomial.C (d5 * t0 ^ 5) * Polynomial.X ^ 5 := by
        dsimp only [Q]; rw [hP_fac]
        simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
          Polynomial.C_comp, Polynomial.X_comp, map_mul, map_pow]
        ring
      have hQ_coeff : ∀ j : ℕ, j < 5 → Q.coeff j = 0 := by
        intro j hj; rw [hQ_rhs, Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      have hQ_ev : ∀ y : k, Q.eval y = Pdet.eval (t0 * (y + 1)) := by
        intro y; simp [Q, Polynomial.eval_comp]
      have hd_scaled :
          let e1 := S ^ 2 - 3 * S * U + 3 * U ^ 2
          let e2 := 4 * S ^ 2 - 7 * S * U - 3 * S * c1p + 3 * U ^ 2 + 6 * U * c1p + 3 * U
          let e3 := 6 * S ^ 2 - 5 * S * U - 7 * S * c1p + S + U ^ 2 + 6 * U * c1p + 3 * U + 3 * c1p ^ 2 + 3 * c1p + 3
          let e4 := 4 * S ^ 2 - S * U - 5 * S * c1p + 2 * S + 2 * U * c1p + U + 3 * c1p ^ 2 + 3 * c1p + 3
          Q.coeff 1 = t0 * S * e1 ∧ Q.coeff 2 = t0 * S * e2 ∧
          Q.coeff 3 = t0 * S * e3 ∧ Q.coeff 4 = t0 * S * e4 := by
        have hQ_poly : Q =
            Polynomial.C (t0 * S * (S ^ 2 - 3 * S * U + 3 * U ^ 2)) * Polynomial.X +
            Polynomial.C (t0 * S * (4 * S ^ 2 - 7 * S * U - 3 * S * c1p + 3 * U ^ 2 + 6 * U * c1p + 3 * U)) * Polynomial.X ^ 2 +
            Polynomial.C (t0 * S * (6 * S ^ 2 - 5 * S * U - 7 * S * c1p + S + U ^ 2 + 6 * U * c1p + 3 * U + 3 * c1p ^ 2 + 3 * c1p + 3)) * Polynomial.X ^ 3 +
            Polynomial.C (t0 * S * (4 * S ^ 2 - S * U - 5 * S * c1p + 2 * S + 2 * U * c1p + U + 3 * c1p ^ 2 + 3 * c1p + 3)) * Polynomial.X ^ 4 +
            Polynomial.C (t0 * S * (S ^ 2 - S * c1p + S + c1p ^ 2 + c1p + 1)) * Polynomial.X ^ 5 := by
          have ht4 : t0 ^ 4 = t0 := by linear_combination t0 * ht03
          have ht5 : t0 ^ 5 = t0 ^ 2 := by linear_combination t0 ^ 2 * ht03
          have ht6 : t0 ^ 6 = 1 := by linear_combination (t0 ^ 3 + 1) * ht03
          have hd0s : d0 = -S * t0 * (c0p ^ 2 + c0p + 1) := by
            simp only [d0, hc0_eq, hc1_eq, hb_eq, hc2_eq, hc3_eq]
            ring_nf; rw [ht4]
          have hd1s : d1 = -S * (2 * c0p * c1p + c0p + c1p - 1) := by
            simp only [d1, hc0_eq, hc1_eq, hb_eq, hc2_eq, hc3_eq]
            ring_nf; simp only [ht03]; ring
          have hd2s : d2 = S * t0 ^ 2 * (2 * S * c0p + S - c1p ^ 2 - c1p - 1) := by
            simp only [d2, hc0_eq, hc1_eq, hb_eq, hc2_eq, hc3_eq]
            ring_nf
          have hd3s : d3 = -S * t0 * (S * c0p - 2 * S * c1p - 2 * S - c0p ^ 2 - c0p - 1) := by
            simp only [d3, hc0_eq, hc1_eq, hb_eq, hc2_eq, hc3_eq]
            ring_nf; simp only [ht6, ht5, ht4, ht03]; ring
          have hd4s : d4 = -S * (S ^ 2 + S * c0p + S * c1p + 4 * S - 2 * c0p * c1p - c0p - c1p + 1) := by
            simp only [d4, hc0_eq, hc1_eq, hb_eq, hc2_eq, hc3_eq]
            ring_nf; simp only [ht6, ht5, ht4, ht03]; try ring
          have hd5s : d5 = S * t0 ^ 2 * (S ^ 2 - S * c1p + S + c1p ^ 2 + c1p + 1) := by
            simp only [d5, hc0_eq, hc1_eq, hb_eq, hc2_eq, hc3_eq]
            ring_nf
          apply Polynomial.eq_of_infinite_eval_eq
          refine Set.infinite_univ.mono fun y _ => ?_
          change Q.eval y = _
          rw [hQ_ev]
          simp only [Pdet, hd0s, hd1s, hd2s, hd3s, hd4s, hd5s, U,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X]
          have hpow2 : (t0 * (y + 1)) ^ 2 = t0 ^ 2 * (y + 1) ^ 2 := by ring
          have hpow3 : (t0 * (y + 1)) ^ 3 = (y + 1) ^ 3 := by rw [mul_pow, ht03, one_mul]
          have hpow4 : (t0 * (y + 1)) ^ 4 = t0 * (y + 1) ^ 4 := by rw [mul_pow, ht4]
          have hpow5 : (t0 * (y + 1)) ^ 5 = t0 ^ 2 * (y + 1) ^ 5 := by rw [mul_pow, ht5]
          rw [hpow2, hpow3, hpow4, hpow5]
          ring_nf
          simp only [ht4, ht03]
          ring
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [hQ_poly]; simp only [Polynomial.coeff_add,
          Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; norm_num)
      obtain ⟨hq1, hq2, hq3, hq4⟩ := hd_scaled
      have he1 : S ^ 2 - 3 * S * U + 3 * U ^ 2 = 0 :=
        (mul_eq_zero.mp (hq1.symm.trans (hQ_coeff 1 (by norm_num)))).resolve_left (mul_ne_zero ht0_ne hS0)
      have he2 : 4 * S ^ 2 - 7 * S * U - 3 * S * c1p + 3 * U ^ 2 + 6 * U * c1p + 3 * U = 0 :=
        (mul_eq_zero.mp (hq2.symm.trans (hQ_coeff 2 (by norm_num)))).resolve_left (mul_ne_zero ht0_ne hS0)
      have he3 : 6 * S ^ 2 - 5 * S * U - 7 * S * c1p + S + U ^ 2 + 6 * U * c1p + 3 * U + 3 * c1p ^ 2 + 3 * c1p + 3 = 0 :=
        (mul_eq_zero.mp (hq3.symm.trans (hQ_coeff 3 (by norm_num)))).resolve_left (mul_ne_zero ht0_ne hS0)
      have he4 : 4 * S ^ 2 - S * U - 5 * S * c1p + 2 * S + 2 * U * c1p + U + 3 * c1p ^ 2 + 3 * c1p + 3 = 0 :=
        (mul_eq_zero.mp (hq4.symm.trans (hQ_coeff 4 (by norm_num)))).resolve_left (mul_ne_zero ht0_ne hS0)
      have hSU : U = -S - 3 := by
        have h : S * (S + U + 3) = 0 := by linear_combination 2 * (he2 - he1) - 3 * (he3 - he4) + he1
        have := (mul_eq_zero.mp h).resolve_left hS0
        linear_combination this
      have hp1 : 7 * S ^ 2 + 27 * S + 27 = 0 := by
        linear_combination he1 - (3 * U - 3 * S + (-3 * S - 9)) * hSU
      have hc1p_eq : c1p = -2 := by
        have h : -9 * (S + 2) * (c1p + 2) = 0 := by
          linear_combination he2 - he1 - hp1 - (-4 * S + 6 * c1p + 3) * hSU
        have hS2 : S + 2 ≠ 0 := fun hz => by
          have : (1 : k) = 0 := by linear_combination hp1 - (7 * S + 13) * hz
          exact one_ne_zero this
        have := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hS2)
        linear_combination this
      have hp2 : 5 * S ^ 2 + 18 * S + 18 = 0 := by
        linear_combination he4 - (-S + 2 * c1p + 1) * hSU - (-7 * S + 3 * c1p - 9) * hc1p_eq
      have h9 : (9 : k) = 0 := by
        linear_combination (-5 * S - 13) * hp1 + (7 * S + 20) * hp2
      exact (by norm_num : (9 : k) ≠ 0) h9
    obtain ⟨t, ht, hnotw_t⟩ := hex_t
    set a_q : k := -b - c0 * t - c2 * t - 2
    set b_q : k := b * t + c1 + c3 + 2 * t
    set c_q : k := t ^ 3
    set d_q : k := (c0 - c1 * t + c2 - c3 * t) / 2
    set e_q : k := (-c0 * t - c1 * t ^ 2 - 1) / 2
    set f_q : k := (b * t ^ 2 + c0 + c1 * t + 3 * t ^ 2) / 2
    have hdet_eq : a_q * b_q * c_q + 2 * d_q * e_q * f_q -
        a_q * f_q ^ 2 - b_q * e_q ^ 2 - c_q * d_q ^ 2 = 0 := by
      have : 4 * (a_q * b_q * c_q + 2 * d_q * e_q * f_q -
          a_q * f_q ^ 2 - b_q * e_q ^ 2 - c_q * d_q ^ 2) = Pdet.eval t := by
        simp only [a_q, b_q, c_q, d_q, e_q, f_q, Pdet, d0, d1, d2, d3, d4, d5,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        ring
      rw [ht] at this
      exact (mul_eq_zero.mp this).resolve_left (by norm_num : (4 : k) ≠ 0)
    have hnotw_q : ∃ u0 v0 : k, a_q * u0 ^ 2 + b_q * v0 ^ 2 + 2 * d_q * u0 * v0 ≠ 0 := by
      rcases hnotw_t with ha | hb | hd
      · exact ⟨1, 0, by simpa [a_q] using ha⟩
      · exact ⟨0, 1, by simpa [b_q] using hb⟩
      · by_cases ha : a_q ≠ 0
        · exact ⟨1, 0, by simpa using ha⟩
        · push Not at ha
          by_cases hb : b_q ≠ 0
          · exact ⟨0, 1, by simpa using hb⟩
          · push Not at hb
            exact ⟨1, 1, by simpa [ha, hb, d_q] using mul_ne_zero (by norm_num : (2 : k) ≠ 0) hd⟩
    refine conic_pencil_contra f g e he hg hfg (fun x => ![x 0 + x 2, x 1 + t * x 2, x 0, x 1])
      (fun x y => by funext i; fin_cases i <;> simp <;> ring)
      (fun s x => by funext i; fin_cases i <;> simp <;> ring)
      (fun x hx => by
        have e0 := congrFun hx 0; have e1 := congrFun hx 1; have e2 := congrFun hx 2
        have e3 := congrFun hx 3; simp at e0 e1 e2 e3
        funext i; fin_cases i <;> simp [e2, e3] <;> linear_combination e0 - e2)
      a_q b_q c_q d_q e_q f_q ?_ hdet_eq hnotw_q
      ![t ^ 3, t ^ 4, 1 - t ^ 3] ?_ ?_
    · intro u v w
      simp only [f, map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp,
        eval_C, a_q, b_q, c_q, d_q, e_q, f_q,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    ·
      by_contra hall; push Not at hall
      have hdu : 2 * a_q * t ^ 3 + 2 * d_q * t ^ 4 + 2 * e_q * (1 - t ^ 3) = 0 := hall.1
      have hdv : 2 * d_q * t ^ 3 + 2 * b_q * t ^ 4 + 2 * f_q * (1 - t ^ 3) = 0 := hall.2.1
      have hdw : 2 * e_q * t ^ 3 + 2 * f_q * t ^ 4 + 2 * c_q * (1 - t ^ 3) = 0 := hall.2.2
      by_cases ht0 : t = 0
      · subst ht0; simp [e_q] at hdu
      · by_cases ht3 : t ^ 3 = 1
        ·
          have hw0 : 1 - t ^ 3 = 0 := by linear_combination -ht3
          rw [hw0, ht3] at hdu hdv hdw
          have hb2 : b + 2 = 0 := by
            have ht4 : t ^ 4 = t := by linear_combination t * ht3
            have ht5 : t ^ 5 = t ^ 2 := by linear_combination t ^ 2 * ht3
            have ht6 : t ^ 6 = 1 := by linear_combination (t ^ 3 + 1) * ht3
            simp only [c_q, e_q, f_q] at hdw
            ring_nf at hdw
            simp only [ht6, ht5, ht4, ht3] at hdw
            linear_combination hdw
          have hΛ : (b + 2) * t ^ 2 - (c1 + c3) * t - (c0 + c2) = 0 := by
            have ht4 : t ^ 4 = t := by linear_combination t * ht3
            have ht5 : t ^ 5 = t ^ 2 := by linear_combination t ^ 2 * ht3
            simp only [b_q, d_q, f_q] at hdv
            ring_nf at hdv
            simp only [ht5, ht4, ht3] at hdv
            linear_combination -hdv + 3 * t ^ 2 * hb2
          exact hsmoothL1 t ht3 hΛ
        ·
          have hbt : (b + 1) * t ^ 3 + 1 = 0 := by
            have : t ^ 3 * ((b + 1) * t ^ 3 + 1) = 0 := by
              simp only [c_q, e_q, f_q] at hdw; linear_combination hdw
            exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 ht0)
          have hLt : c0 + c1 * t + c2 * t ^ 3 + c3 * t ^ 4 + (b + 2) * t ^ 2 = 0 := by
            simp only [b_q, d_q, f_q] at hdv
            linear_combination hdv - t ^ 2 * hbt
          exact hsmoothPt t ht0 ht3 ⟨hbt, hLt⟩
    · intro u v w hK hon
      rcases onC_iff _ |>.mp hon with ⟨hne, hQ, hA, hD⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hQ hA hD
      by_cases hw : w = 0
      · subst hw
        by_cases hu : u = 0
        · subst hu
          by_cases hv : v = 0
          · subst hv; left; funext i; fin_cases i <;> simp
          · exact False.elim (not_on_of_x0_zero_x1_ne (by simp) (by simpa using hv) hon)
        · have hv3 : v ^ 3 - u ^ 3 = 0 := by linear_combination hA
          have hvu : (v / u) ^ 3 = 1 := by
            have : (v / u) ^ 3 - 1 = 0 := by field_simp; linear_combination hv3
            linear_combination this
          by_cases htu : t = v / u
          · right
            have hvt : v = t * u := by rw [htu]; field_simp
            have ht3 : t ^ 3 = 1 := by rw [htu]; exact hvu
            refine ⟨u, ?_⟩
            funext i; fin_cases i <;> simp [hvt, ht3] <;> rw [show u * t ^ 4 = u * t ^ 3 * t by ring, ht3] <;> ring
          · exfalso
            have hΛ := hsmoothL1 (v / u) hvu
            have hK' : a_q * u ^ 2 + b_q * v ^ 2 + 2 * d_q * u * v = 0 := by
              simpa [c_q, e_q, f_q] using hK
            have hfact : (t - v / u) * ((b + 2) * (v / u) ^ 2 - (c1 + c3) * (v / u) - (c0 + c2)) = 0 := by
              have huK : u ^ 3 * ((t - v / u) *
                  ((b + 2) * (v / u) ^ 2 - (c1 + c3) * (v / u) - (c0 + c2))) = 0 := by
                simp only [a_q, b_q, d_q] at hK'
                field_simp
                linear_combination u * hK' - (b + 2) * hv3
              exact (mul_eq_zero.mp huK).resolve_left (pow_ne_zero 3 hu)
            exact hΛ ((mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr htu))
      · right
        have hvu : v = t * u := by
          have : w * (v - t * u) = 0 := by linear_combination hQ
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw)
        have hrel : (u + w) * t ^ 3 - u = 0 := by
          rw [hvu] at hA hD
          by_cases huw : u + w = 0
          · have hA0 : -(u ^ 2) * ((u + w) * t ^ 3 - u) = 0 := by linear_combination hD
            have hu0 : u ≠ 0 := fun hz => hw (by linear_combination huw - hz)
            exact (mul_eq_zero.mp hA0).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hu0))
          · have hA0 : (u + w) ^ 2 * ((u + w) * t ^ 3 - u) = 0 := by linear_combination hA
            exact (mul_eq_zero.mp hA0).resolve_left (pow_ne_zero 2 huw)
        refine ⟨u + w, ?_⟩
        have hu_eq : u = (u + w) * t ^ 3 := by linear_combination -hrel
        have hw_eq : w = (u + w) * (1 - t ^ 3) := by linear_combination hrel
        have hv_eq : v = (u + w) * t ^ 4 := by rw [hvu, hu_eq]; linear_combination -t ^ 4 * hrel
        funext i; fin_cases i
        · show u = (u + w) * t ^ 3; exact hu_eq
        · show v = (u + w) * t ^ 4; exact hv_eq
        · show w = (u + w) * (1 - t ^ 3); exact hw_eq

theorem case3_S1 {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 0 < e) (hg : g.IsHomogeneous e)
    (c0 c1 c2 : k)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 0 * Qp k + Ap k + C (-1) * Bp k + C (1 + (-1)) * Dp k) = 0 ∧
        eval x g = 0) ↔ OnMacaulayQuartic x)) :
    False := by
  set f := Lp c0 c1 c2 0 * Qp k + Ap k + C (-1) * Bp k + C (1 + (-1)) * Dp k
  by_cases hc2 : c2 = 0
  · subst hc2
    refine no_disjoint_line f g e he hg hfg ![0, 1, 0, 1] ![0, 0, 1, -c1] ?_ ?_ ?_
    · intro u v huv
      have e1 := congrFun huv 1; have e2 := congrFun huv 2
      simp at e1 e2; exact ⟨e1, e2⟩
    · intro u v; simp [f]; ring
    · intro u v huv hon
      exact huv.elim (fun hu => not_on_of_x0_zero_x1_ne (by simp) (by simpa using hu) hon)
        (fun hv => not_on_of_x0_zero_x2_ne (by simp) (by simpa using hv) hon)
  · set Am : MvPolynomial (Fin 3) k := X 1 ^ 3 - X 0 ^ 2 * X 2
    set q2 : MvPolynomial (Fin 3) k := C c0 * X 0 ^ 2 + C c1 * X 0 * X 1 + C c2 * X 0 * X 2 - X 1 ^ 2
    set q3 : MvPolynomial (Fin 3) k :=
      -C c0 * X 0 * X 1 * X 2 - C c1 * X 1 ^ 2 * X 2 - C c2 * X 1 * X 2 ^ 2 -
        X 0 ^ 2 * X 2 + X 0 * X 2 ^ 2 + X 1 ^ 3
    set G : MvPolynomial (Fin 3) k :=
      MvPolynomial.aeval ![X 0 * q2, X 1 * q2, X 2 * q2, -q3] g
    have hAm_hom : Am.IsHomogeneous 3 :=
      ((isHomogeneous_X k 1).pow 3).sub (((isHomogeneous_X k 0).pow 2).mul (isHomogeneous_X k 2))
    have hq2_hom : q2.IsHomogeneous 2 :=
      ((((isHomogeneous_C _ c0).mul ((isHomogeneous_X k 0).pow 2)).add
        (((isHomogeneous_C _ c1).mul (isHomogeneous_X k 0)).mul (isHomogeneous_X k 1))).add
        (((isHomogeneous_C _ c2).mul (isHomogeneous_X k 0)).mul (isHomogeneous_X k 2))).sub
        ((isHomogeneous_X k 1).pow 2)
    have hq3_hom : q3.IsHomogeneous 3 := by
      have h1 : (-C c0 * X 0 * X 1 * X 2 : MvPolynomial (Fin 3) k).IsHomogeneous 3 := by
        simpa using ((((isHomogeneous_C _ (-c0)).mul (isHomogeneous_X k 0)).mul
          (isHomogeneous_X k 1)).mul (isHomogeneous_X k 2))
      have h2 : (C c1 * X 1 ^ 2 * X 2 : MvPolynomial (Fin 3) k).IsHomogeneous 3 :=
        ((isHomogeneous_C _ c1).mul ((isHomogeneous_X k 1).pow 2)).mul (isHomogeneous_X k 2)
      have h3 : (C c2 * X 1 * X 2 ^ 2 : MvPolynomial (Fin 3) k).IsHomogeneous 3 :=
        ((isHomogeneous_C _ c2).mul (isHomogeneous_X k 1)).mul ((isHomogeneous_X k 2).pow 2)
      have h4 : (X 0 ^ 2 * X 2 : MvPolynomial (Fin 3) k).IsHomogeneous 3 :=
        ((isHomogeneous_X k 0).pow 2).mul (isHomogeneous_X k 2)
      have h5 : (X 0 * X 2 ^ 2 : MvPolynomial (Fin 3) k).IsHomogeneous 3 :=
        (isHomogeneous_X k 0).mul ((isHomogeneous_X k 2).pow 2)
      have h6 : (X 1 ^ 3 : MvPolynomial (Fin 3) k).IsHomogeneous 3 :=
        (isHomogeneous_X k 1).pow 3
      simpa [q3] using ((((h1.sub h2).sub h3).sub h4).add h5).add h6
    have hG_hom : G.IsHomogeneous (e * 3) :=
      isHomogeneous_mv_aeval g e 3 hg _ fun i => by
        fin_cases i
        · exact (isHomogeneous_X k 0).mul hq2_hom
        · exact (isHomogeneous_X k 1).mul hq2_hom
        · exact (isHomogeneous_X k 2).mul hq2_hom
        · exact hq3_hom.neg
    have hG_on_f : ∀ x : Fin 3 → k,
        eval ![x 0 * eval x q2, x 1 * eval x q2, x 2 * eval x q2, -eval x q3] f = 0 := by
      intro x; simp only [f, q2, q3, map_add, map_mul, map_sub, map_pow, map_neg,
        eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp, eval_C, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hG_zero : ∀ x : Fin 3 → k, eval x G = 0 → eval x Am = 0 ∨ eval x q2 = 0 := by
      intro x hx
      by_cases hq : eval x q2 = 0
      · exact Or.inr hq
      · left
        rw [eval_mv_aeval_3] at hx
        have hx' : eval ![x 0 * eval x q2, x 1 * eval x q2, x 2 * eval x q2, -eval x q3] g = 0 := by
          exact (congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp)).trans hx
        have hne : (![x 0 * eval x q2, x 1 * eval x q2, x 2 * eval x q2, -eval x q3] : Fin 4 → k) ≠ 0 := by
          intro hz
          have e0 := congrFun hz 0; have e1 := congrFun hz 1; have e2 := congrFun hz 2
          simp [hq] at e0 e1 e2
          exact hq (by simp [q2, e0, e1, e2])
        have hA := (onC_iff _ |>.mp ((hfg _ hne).mp ⟨hG_on_f x, hx'⟩)).2.2.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hA
        have : eval x q2 ^ 3 * eval x Am = 0 := by
          simp only [Am, map_sub, map_pow, map_mul, eval_X]; linear_combination hA
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hq)
    have hg00c21 : eval ![0, 0, c2, -1] g ≠ 0 := by
      intro h0
      have hne : (![0, 0, c2, -1] : Fin 4 → k) ≠ 0 := by
        intro hz; have := congrFun hz 3; simp at this
      exact not_on_of_x0_zero_x2_ne (by simp) hc2 ((hfg _ hne).mp ⟨by simp [f], h0⟩)
    set Pg : Polynomial k :=
      MvPolynomial.aeval ![Polynomial.X * (Polynomial.C c0 * Polynomial.X + Polynomial.C c2),
        0, Polynomial.C c0 * Polynomial.X + Polynomial.C c2, Polynomial.X - 1] g
    have hPg0 : Pg.eval 0 ≠ 0 := by
      dsimp only [Pg]; rw [eval_poly_aeval_4]
      exact fun hz => hg00c21 ((congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp)).trans hz)
    have hG_ne : G ≠ 0 := by
      classical
      intro h0
      have hPg_ne : Pg ≠ 0 := fun hz => hPg0 (by rw [hz, Polynomial.eval_zero])
      have hinf : Set.Infinite (Set.univ \ (((({0} : Finset k) ∪ Pg.roots.toFinset) : Finset k) : Set k)) :=
        Set.infinite_univ.sdiff (Finset.finite_toSet _)
      obtain ⟨t, ht⟩ := hinf.nonempty
      simp only [Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_union,
        Finset.mem_singleton, Multiset.mem_toFinset, Polynomial.mem_roots hPg_ne, not_or] at ht
      have hGt := congrArg (eval ![t, 0, 1]) h0
      rw [map_zero, eval_mv_aeval_3] at hGt
      have hvec : (fun i => eval ![t, 0, 1]
          ((![X 0 * q2, X 1 * q2, X 2 * q2, -q3] : Fin 4 → MvPolynomial (Fin 3) k) i)) =
          t • ![t * (c0 * t + c2), 0, c0 * t + c2, t - 1] := by
        funext i; match i with
        | 0 => dsimp only [q2, q3]; simp only [map_mul, map_add, map_sub, map_pow, map_neg, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]; ring
        | 1 => dsimp only [q2, q3]; simp only [map_mul, map_add, map_sub, map_pow, map_neg, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]; ring
        | 2 => dsimp only [q2, q3]; simp only [map_mul, map_add, map_sub, map_pow, map_neg, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]; ring
        | 3 => dsimp only [q2, q3]; simp only [map_mul, map_add, map_sub, map_pow, map_neg, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]; ring
      rw [hvec, eval_smul_hom g e hg] at hGt
      have hPgt : Pg.eval t = 0 := by
        dsimp only [Pg]; rw [eval_poly_aeval_4]
        have := (mul_eq_zero.mp hGt).resolve_left (pow_ne_zero e ht.1)
        exact (congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp)).trans this
      exact ht.2 (by simpa [Polynomial.IsRoot.def] using hPgt)
    have hq2_det : c0 * (-1) * 0 + 2 * (c1 / 2) * (c2 / 2) * 0 -
        c0 * 0 ^ 2 - (-1) * (c2 / 2) ^ 2 - 0 * (c1 / 2) ^ 2 ≠ 0 := by
      have : (c2 / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hc2 two_ne_zero)
      simpa using this
    have hq2_irr : Irreducible q2 := by
      have := irreducible_conic_of_det_ne_zero c0 (-1) 0 (c1 / 2) (c2 / 2) 0 hq2_det
      have heq : q2 = C c0 * X 0 ^ 2 + C (-1) * X 1 ^ 2 + C 0 * X 2 ^ 2 +
          C (2 * (c1 / 2)) * X 0 * X 1 + C (2 * (c2 / 2)) * X 0 * X 2 +
          C (2 * 0) * X 1 * X 2 := by
        apply MvPolynomial.funext; intro y
        simp only [q2, map_add, map_sub, map_mul, map_pow, eval_C, eval_X]
        field_simp; ring
      rwa [heq]
    obtain ⟨c, a, m, hc_ne, hGeq⟩ := factor_of_zero_subset_2 G Am q2 hG_ne
      irreducible_cusp_cubic hq2_irr hG_zero
    have hdeg_eq : 3 * a + 2 * m = 3 * e := by
      have h1 : (C c * Am ^ a * q2 ^ m).IsHomogeneous (3 * a + 2 * m) := by
        convert ((isHomogeneous_C _ c).mul (hAm_hom.pow a)).mul (hq2_hom.pow m) using 1; ring
      have h1deg := h1.totalDegree (hGeq ▸ hG_ne)
      have h2deg := hG_hom.totalDegree hG_ne
      rw [← hGeq, h2deg] at h1deg; omega
    let φ : Fin 3 → Polynomial k := ![Polynomial.X, 0, 1]
    have hL : MvPolynomial.aeval φ G =
        Polynomial.X ^ (2 * a + m) *
        (Polynomial.C (c * (-1 : k) ^ a) *
          (Polynomial.C c0 * Polynomial.X + Polynomial.C c2) ^ m) := by
      apply Polynomial.eq_of_infinite_eval_eq; refine Set.infinite_univ.mono fun t _ => ?_
      change (MvPolynomial.aeval φ G).eval t = _
      rw [hGeq, eval_poly_aeval_3]; simp [φ, Am, q2]
      rw [show (-t ^ 2 : k) = (-1 : k) * t ^ 2 by ring, mul_pow, ← pow_mul,
        show c0 * t ^ 2 + c2 * t = t * (c0 * t + c2) by ring, mul_pow,
        show 2 * a + m = a * 2 + m by ring, pow_add]; ring
    have hR : MvPolynomial.aeval φ G = Polynomial.X ^ e * Pg := by
      have := aeval_smul_hom g e hg Polynomial.X
        ![Polynomial.X * (Polynomial.C c0 * Polynomial.X + Polynomial.C c2),
          0, Polynomial.C c0 * Polynomial.X + Polynomial.C c2, Polynomial.X - 1]
      rw [← this]
      apply Polynomial.eq_of_infinite_eval_eq
      refine Set.infinite_univ.mono fun t _ => ?_
      change _ = _
      rw [eval_poly_aeval_3, eval_mv_aeval_3, eval_poly_aeval_4]
      exact congrArg (fun v => eval v g) (by
        funext i; fin_cases i
        · simp [φ, q2, q3]; exact Or.inl (by ring)
        · simp [φ, q2, q3]
        · simp [φ, q2, q3]; ring
        · simp [φ, q2, q3]; ring)
    have h2am : 2 * a + m = e := by
      refine eq_of_X_pow_mul_eq_eval_zero (hL.symm.trans hR) ?_ hPg0
      simp [hc_ne, hc2]
    omega


theorem S2_params_of_sing_P1 {k : Type*} [Field k] (c0 c1 c2 c3 b : k) :
    let f := Lp c0 c1 c2 c3 * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k
    (eval ![1, 1, 1, 1] (pderiv 0 f) = 0 ∧
     eval ![1, 1, 1, 1] (pderiv 1 f) = 0 ∧
     eval ![1, 1, 1, 1] (pderiv 2 f) = 0 ∧
     eval ![1, 1, 1, 1] (pderiv 3 f) = 0) ↔
    (c3 = b + 2 - c0 - c1 - c2 ∧ b = b) := by
  intro f
  have h0 : eval ![1, 1, 1, 1] (pderiv 0 f) = c0 + c1 + c2 + c3 - (b + 2) := by
    simp [f, Lp, Qp, Ap, Bp, Dp, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X]; ring
  have h1 : eval ![1, 1, 1, 1] (pderiv 1 f) = -(c0 + c1 + c2 + c3 - (b + 2)) := by
    simp [f, Lp, Qp, Ap, Bp, Dp, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X]; ring
  have h2 : eval ![1, 1, 1, 1] (pderiv 2 f) = -(c0 + c1 + c2 + c3 - (b + 2)) := by
    simp [f, Lp, Qp, Ap, Bp, Dp, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X]; ring
  have h3 : eval ![1, 1, 1, 1] (pderiv 3 f) = c0 + c1 + c2 + c3 - (b + 2) := by
    simp [f, Lp, Qp, Ap, Bp, Dp, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X]; ring
  rw [h0, h1, h2, h3]
  constructor
  · rintro ⟨h, _, _, _⟩; exact ⟨by linear_combination h, rfl⟩
  · rintro ⟨h, _⟩
    have hz : c0 + c1 + c2 + c3 - (b + 2) = 0 := by linear_combination h
    exact ⟨hz, by linear_combination -hz, by linear_combination -hz, hz⟩

theorem irreducible_C0_S2 {k : Type*} [Field k] [CharZero k] :
    Irreducible (X 1 ^ 3 - X 2 * ((X 0 - X 2) ^ 2 + (X 0 - X 2) * X 1 + X 1 ^ 2) :
      MvPolynomial (Fin 3) k) := by
  set C0 : MvPolynomial (Fin 3) k :=
    X 1 ^ 3 - X 2 * ((X 0 - X 2) ^ 2 + (X 0 - X 2) * X 1 + X 1 ^ 2)
  have hhom : C0.IsHomogeneous 3 := by
    have hz : (X 0 - X 2 : MvPolynomial (Fin 3) k).IsHomogeneous 1 :=
      (isHomogeneous_X k 0).sub (isHomogeneous_X k 2)
    have hq : ((X 0 - X 2) ^ 2 + (X 0 - X 2) * X 1 + X 1 ^ 2 : MvPolynomial (Fin 3) k).IsHomogeneous 2 :=
      ((hz.pow 2).add (hz.mul (isHomogeneous_X k 1))).add ((isHomogeneous_X k 1).pow 2)
    exact ((isHomogeneous_X k 1).pow 3).sub ((isHomogeneous_X k 2).mul hq)
  have hne : C0 ≠ 0 := by
    intro h0; have := congrArg (eval ![0, 1, 0]) h0; simp [C0] at this
  set u : Polynomial k := Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
  set v : Polynomial k := Polynomial.X ^ 2 + Polynomial.X + 1
  set w : Polynomial k := 1
  refine irreducible_of_param_cubic C0 hhom hne u v w ?_ ?_ ?_
  · simp [C0, u, v, w]; ring
  · intro a b c h
    have hc := fun n => congrArg (fun p : Polynomial k => p.coeff n) h
    have h3 : a = 0 := by
      have := hc 3; simp [u, v, w, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul_X_pow] at this; exact this
    have h2 : a + b = 0 := by
      have := hc 2; simp [u, v, w, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul_X_pow] at this; exact this
    have h0 : a + b + c = 0 := by
      have := hc 0; simp [u, v, w, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul_X_pow] at this; exact this
    exact ⟨h3, by linear_combination h2 - h3, by linear_combination h0 - h2⟩
  · intro a b c d e f h
    have h' : Polynomial.C a * Polynomial.X ^ 6 +
        Polynomial.C (2 * a + d) * Polynomial.X ^ 5 +
        Polynomial.C (3 * a + b + 2 * d) * Polynomial.X ^ 4 +
        Polynomial.C (4 * a + 2 * b + 3 * d + e) * Polynomial.X ^ 3 +
        Polynomial.C (3 * a + 3 * b + 3 * d + e + f) * Polynomial.X ^ 2 +
        Polynomial.C (2 * a + 2 * b + 2 * d + e + f) * Polynomial.X +
        Polynomial.C (a + b + c + d + e + f) = 0 := by
      simp only [u, v, w, Polynomial.smul_eq_C_mul, map_add, map_mul, map_ofNat] at h ⊢
      linear_combination h
    have hc := fun n => congrArg (fun p : Polynomial k => p.coeff n) h'
    have h6 : a = 0 := by
      have := hc 6
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
      norm_num at this; exact this
    have h5 : d = 0 := by
      have := hc 5
      simp only [h6, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
      norm_num at this; exact this
    have h4 : b = 0 := by
      have := hc 4
      simp only [h6, h5, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
      norm_num at this; exact this
    have h3 : e = 0 := by
      have := hc 3
      simp only [h6, h5, h4, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
      norm_num at this; exact this
    have h2 : f = 0 := by
      have := hc 2
      simp only [h6, h5, h4, h3, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
      norm_num at this; exact this
    have h0 : c = 0 := by
      have := hc 0
      simp only [h6, h5, h4, h3, h2, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
      norm_num at this; exact this
    exact ⟨h6, h4, h0, h5, h3, h2⟩

/-- `S2.b1`: double line `L1` (`b = -2`, `c2 = -c0`, `c3 = -c1`). -/
theorem case3_S2_b1_cone {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 0 < e) (hg : g.IsHomogeneous e)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp 1 1 (-1) (-1) * Qp k + Ap k + C (-2) * Bp k + C (1 + (-2)) * Dp k) = 0 ∧
        eval x g = 0) ↔ OnMacaulayQuartic x)) :
    False := by
  classical
  set f := Lp 1 1 (-1) (-1) * Qp k + Ap k + C (-2) * Bp k + C (1 + (-2)) * Dp k
  set u : Polynomial k := Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
  set v : Polynomial k := Polynomial.X ^ 2 + Polynomial.X + 1
  set Gty : Polynomial (Polynomial k) :=
    MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C)
      ![Polynomial.C u + Polynomial.X, Polynomial.C v + Polynomial.X,
        1 + Polynomial.X, Polynomial.X] g
  have hGty_eval : ∀ t y : k,
      (Gty.eval (Polynomial.C y)).eval t =
        eval ![t ^ 3 + t ^ 2 + t + 1 + y, t ^ 2 + t + 1 + y, 1 + y, y] g := by
    intro t y
    have hcomp : ∀ p : MvPolynomial (Fin 4) k,
        ((MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C)
          ![Polynomial.C u + Polynomial.X, Polynomial.C v + Polynomial.X,
            1 + Polynomial.X, Polynomial.X] p).eval (Polynomial.C y)).eval t =
        eval ![t ^ 3 + t ^ 2 + t + 1 + y, t ^ 2 + t + 1 + y, 1 + y, y] p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => simp [ha, hb]
      | mul_X a i ha =>
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, Polynomial.eval_mul,
          map_mul, eval_X, ha]
        congr 1; match i with
        | 0 => simp only [Matrix.cons_val_zero, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one, u]
        | 1 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one, v]
        | 2 => simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
        | 3 => simp only [Matrix.cons_val_three, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_X, Polynomial.eval_C]
    exact hcomp g
  have hGty_ne : Gty ≠ 0 := by
    intro h0
    have h1 := hGty_eval 0 0
    rw [h0, Polynomial.eval_zero, Polynomial.eval_zero] at h1
    have hne : (![1, 1, 1, 0] : Fin 4 → k) ≠ 0 := by
      intro hz; have := congrFun hz 0; simp at this
    have hf0 : eval ![1, 1, 1, 0] f = 0 := by simp [f]; ring
    have hQ0 := (onC_iff _ |>.mp ((hfg _ hne).mp ⟨hf0, by simpa using h1.symm⟩)).2.1
    simp at hQ0
  set d := Gty.natDegree
  set lc : Polynomial k := Gty.leadingCoeff
  have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hGty_ne
  have hpoly_y : ∀ y : k,
      (Polynomial.X - 1) ^ d * Gty.eval (Polynomial.C y) =
      lc * ((Polynomial.X - 1) * Polynomial.C y - 1) ^ d := by
    intro y
    apply Polynomial.eq_of_infinite_eval_eq
    let hbad : Finset k :=
      ({0} : Finset k) ∪ (Polynomial.X ^ 3 - 1 : Polynomial k).roots.toFinset ∪ lc.roots.toFinset
    have hX3_ne : (Polynomial.X ^ 3 - 1 : Polynomial k) ≠ 0 := by
      intro hz; have := congrArg (Polynomial.eval 0) hz; simp at this
    refine (Set.infinite_univ.sdiff (Finset.finite_toSet hbad)).mono fun t ht => ?_
    simp only [Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe, hbad, Finset.mem_union,
      Finset.mem_singleton, Multiset.mem_toFinset, not_or] at ht
    have ht3 : t ^ 3 ≠ 1 := fun heq => ht.1.2 ((Polynomial.mem_roots hX3_ne).mpr (by simp [heq]))
    have ht1 : t ≠ 1 := fun heq => ht3 (by simp [heq])
    have hlct : lc.eval t ≠ 0 := fun heq => ht.2 ((Polynomial.mem_roots hlc_ne).mpr heq)
    set Pt : Polynomial k := MvPolynomial.aeval
      ![Polynomial.C (t ^ 3 + t ^ 2 + t + 1) + Polynomial.X,
        Polynomial.C (t ^ 2 + t + 1) + Polynomial.X,
        1 + Polynomial.X, Polynomial.X] g
    have hPt_ev : ∀ z : k, Pt.eval z = (Gty.eval (Polynomial.C z)).eval t := by
      intro z; rw [hGty_eval]; dsimp only [Pt]; rw [eval_poly_aeval_4]
      exact congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp)
    have hPt_eq : Pt = Gty.map (Polynomial.evalRingHom t) := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine Set.infinite_univ.mono fun z _ => ?_
      change Pt.eval z = (Gty.map (Polynomial.evalRingHom t)).eval z
      rw [hPt_ev, Polynomial.eval_map]
      have : ∀ (p : Polynomial (Polynomial k)),
          (p.eval (Polynomial.C z)).eval t = Polynomial.eval₂ (Polynomial.evalRingHom t) z p := by
        intro p
        induction p using Polynomial.induction_on with
        | C c => simp
        | add a b ha hb => simp [ha, hb]
        | monomial n c hc => simp [pow_succ, mul_assoc, hc]
      exact this Gty
    have hPt_deg : Pt.natDegree = d :=
      le_antisymm (hPt_eq ▸ Polynomial.natDegree_map_le)
        (Polynomial.le_natDegree_of_ne_zero (by
          rw [hPt_eq, Polynomial.coeff_map]; exact hlct))
    have hPt_lc : Pt.leadingCoeff = lc.eval t := by
      rw [Polynomial.leadingCoeff, hPt_deg, hPt_eq, Polynomial.coeff_map]; rfl
    have hPt_ne : Pt ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mp (by rw [hPt_lc]; exact hlct)
    have hPt_roots : ∀ z ∈ Pt.roots, z = (t - 1)⁻¹ := by
      intro z hz
      have h0 := (Polynomial.mem_roots hPt_ne).mp hz
      rw [Polynomial.IsRoot.def] at h0
      dsimp only [Pt] at h0; rw [eval_poly_aeval_4] at h0
      have hvec : (fun i =>
          (![Polynomial.C (t ^ 3 + t ^ 2 + t + 1) + Polynomial.X,
             Polynomial.C (t ^ 2 + t + 1) + Polynomial.X,
             1 + Polynomial.X, Polynomial.X] : Fin 4 → Polynomial k) i |>.eval z) =
          ![t ^ 3 + t ^ 2 + t + 1 + z, t ^ 2 + t + 1 + z, 1 + z, z] := by
        funext i; match i with
        | 0 => simp only [Matrix.cons_val_zero, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        | 1 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        | 2 => simp only [Matrix.cons_val, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
        | 3 => simp only [Matrix.cons_val, Polynomial.eval_X]
      rw [hvec] at h0
      have hne : (![t ^ 3 + t ^ 2 + t + 1 + z, t ^ 2 + t + 1 + z, 1 + z, z] : Fin 4 → k) ≠ 0 := by
        intro hzz
        have e2 := congrFun hzz 2; have e3 := congrFun hzz 3
        simp at e2 e3; exact one_ne_zero (by linear_combination e2 - e3)
      have hf0 : eval ![t ^ 3 + t ^ 2 + t + 1 + z, t ^ 2 + t + 1 + z, 1 + z, z] f = 0 := by
        simp [f]; ring
      have hQ0 := (onC_iff _ |>.mp ((hfg _ hne).mp ⟨hf0, h0⟩)).2.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hQ0
      have hfac : (t ^ 2 + t + 1) * ((t - 1) * z - 1) = 0 := by linear_combination hQ0
      have ht2 : t ^ 2 + t + 1 ≠ 0 := fun hz =>
        ht3 (by linear_combination (t - 1) * hz)
      have hlin : (t - 1) * z = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left ht2)
      have hs : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
      field_simp; linear_combination hlin
    have hcard := IsAlgClosed.card_roots_eq_natDegree (p := Pt)
    rw [hPt_deg] at hcard
    have hroots : Pt.roots = Multiset.replicate d (t - 1)⁻¹ :=
      Multiset.eq_replicate.mpr ⟨hcard, hPt_roots⟩
    have hPt_fac : Pt = Polynomial.C (lc.eval t) * (Polynomial.X - Polynomial.C (t - 1)⁻¹) ^ d := by
      have hsp := (IsAlgClosed.splits Pt).eq_prod_roots
      rw [hroots, hPt_lc] at hsp
      simpa using hsp
    simp only [Set.mem_setOf_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
    have hev := congrArg (Polynomial.eval y) hPt_fac
    rw [hPt_ev y] at hev
    rw [hev]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]
    have hs : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
    rw [mul_left_comm, ← mul_pow]
    congr 2; field_simp
  have hex_om : ∃ ω : k, ω ^ 2 + ω + 1 = 0 := by
    set Pom : Polynomial k := Polynomial.X ^ 2 + Polynomial.X + 1
    have hdeg : Pom.degree ≠ 0 := by
      have hd : Pom.natDegree = 2 := by
        refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by
          simp [Pom, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]))
        exact (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))) (by simp))
      rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hd; omega), hd]
      norm_num
    obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root Pom hdeg
    exact ⟨ω, by simpa [Pom, Polynomial.IsRoot.def] using hω⟩
  obtain ⟨ω, hω⟩ := hex_om
  have hω_ne1 : ω ≠ 1 := fun h => by rw [h] at hω; norm_num at hω
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hω2_ne1 : ω ^ 2 - 1 ≠ 0 := by
    intro h
    have : ω * (ω ^ 2 - 1) = 0 := by rw [h, mul_zero]
    have : 1 - ω = 0 := by linear_combination this - hω3
    exact hω_ne1 (by linear_combination -this)
  have hlc_ω : lc.eval ω = 0 := by
    have hev := congrArg (Polynomial.eval ω) (hpoly_y (ω ^ 2 - 1)⁻¹)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] at hev
    rw [hGty_eval] at hev
    have hPω2 : OnMacaulayQuartic
        ![ω ^ 3 + ω ^ 2 + ω + 1 + (ω ^ 2 - 1)⁻¹, ω ^ 2 + ω + 1 + (ω ^ 2 - 1)⁻¹,
          1 + (ω ^ 2 - 1)⁻¹, (ω ^ 2 - 1)⁻¹] := by
      have hvec : (![ω ^ 3 + ω ^ 2 + ω + 1 + (ω ^ 2 - 1)⁻¹, ω ^ 2 + ω + 1 + (ω ^ 2 - 1)⁻¹,
          1 + (ω ^ 2 - 1)⁻¹, (ω ^ 2 - 1)⁻¹] : Fin 4 → k) =
          (ω ^ 2 - 1)⁻¹ • ![ω ^ 8, ω ^ 6, ω ^ 2, 1] := by
        have hω6 : ω ^ 6 = 1 := by linear_combination (ω ^ 3 + 1) * hω3
        have hω8 : ω ^ 8 = ω ^ 2 := by linear_combination ω ^ 2 * hω6
        funext i; match i with
        | 0 => show ω ^ 3 + ω ^ 2 + ω + 1 + (ω ^ 2 - 1)⁻¹ = (ω ^ 2 - 1)⁻¹ * ω ^ 8
               rw [hω3, hω8]; field_simp; linear_combination (ω ^ 2 - 1) * hω
        | 1 => show ω ^ 2 + ω + 1 + (ω ^ 2 - 1)⁻¹ = (ω ^ 2 - 1)⁻¹ * ω ^ 6
               rw [hω6]; field_simp; linear_combination (ω ^ 2 - 1) * hω
        | 2 => show 1 + (ω ^ 2 - 1)⁻¹ = (ω ^ 2 - 1)⁻¹ * ω ^ 2
               field_simp; ring
        | 3 => show (ω ^ 2 - 1)⁻¹ = (ω ^ 2 - 1)⁻¹ * 1
               ring
      rw [hvec]
      refine ⟨ω ^ 2, 1, (ω ^ 2 - 1)⁻¹, Or.inr one_ne_zero, inv_ne_zero hω2_ne1, ?_⟩
      funext i; match i with
      | 0 => simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]; ring
      | 1 => simp only [Matrix.cons_val_one, Matrix.head_cons, Pi.smul_apply, smul_eq_mul]; ring
      | 2 => simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]; ring
      | 3 => simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]; ring
    have hg0 := ((hfg _ (on_ne_zero hPω2)).mpr hPω2).2
    rw [hg0, mul_zero] at hev
    have hnz : (ω - 1) * (ω ^ 2 - 1)⁻¹ - 1 ≠ 0 := by
      intro h0
      have h1 : (ω - 1) - (ω ^ 2 - 1) = 0 := by field_simp at h0; linear_combination h0
      have : ω - ω ^ 2 = 0 := by linear_combination h1
      have : ω * (1 - ω) = 0 := by linear_combination this
      have hω0 : ω ≠ 0 := fun hz => by rw [hz] at hω; norm_num at hω
      exact hω_ne1 (by linear_combination -((mul_eq_zero.mp this).resolve_left hω0))
    exact (mul_eq_zero.mp hev.symm).resolve_right (pow_ne_zero d hnz)
  have hev0 := congrArg (Polynomial.eval ω) (hpoly_y 0)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, hlc_ω, zero_mul] at hev0
  rw [hGty_eval] at hev0
  have hg1010 : eval ![1, 0, 1, 0] g = 0 := by
    have h1 := (mul_eq_zero.mp hev0).resolve_left (pow_ne_zero d (sub_ne_zero.mpr hω_ne1))
    have hvec : (![1, 0, 1, 0] : Fin 4 → k) =
        ![ω ^ 3 + ω ^ 2 + ω + 1 + 0, ω ^ 2 + ω + 1 + 0, 1 + 0, 0] := by
      funext i; fin_cases i
      · show (1 : k) = ω ^ 3 + ω ^ 2 + ω + 1 + 0; linear_combination -hω3 - hω
      · show (0 : k) = ω ^ 2 + ω + 1 + 0; linear_combination -hω
      · show (1 : k) = 1 + 0; ring
      · show (0 : k) = 0; rfl
    rw [hvec]; exact h1
  have hne : (![1, 0, 1, 0] : Fin 4 → k) ≠ 0 := by
    intro hz; have := congrFun hz 0; simp at this
  have hf0 : eval ![1, 0, 1, 0] f = 0 := by
    simp only [f, map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hA := (onC_iff _ |>.mp ((hfg _ hne).mp ⟨hf0, hg1010⟩)).2.2.1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hA
  norm_num at hA

/-- `S2.b1`: double line `L1` (`b = -2`, `c2 = -c0`, `c3 = -c1`). -/
theorem case3_S2_b1 {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 0 < e) (hg : g.IsHomogeneous e)
    (c0 c1 : k)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 (-c0) (-c1) * Qp k + Ap k + C (-2) * Bp k + C (1 + (-2)) * Dp k) = 0 ∧
        eval x g = 0) ↔ OnMacaulayQuartic x)) :
    False := by
  set f := Lp c0 c1 (-c0) (-c1) * Qp k + Ap k + C (-2) * Bp k + C (1 + (-2)) * Dp k
  set α : Polynomial k :=
    Polynomial.C c1 * Polynomial.X ^ 2 + Polynomial.C c0 * Polynomial.X + 1
  set β : Polynomial k :=
    Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0
  by_cases hαβ_eq : α ^ 3 = β ^ 3
  · have hex_om : ∃ ω : k, ω ^ 2 + ω + 1 = 0 := by
      set Pom : Polynomial k := Polynomial.X ^ 2 + Polynomial.X + 1
      have hdeg : Pom.degree ≠ 0 := by
        have hd : Pom.natDegree = 2 := by
          refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by
            simp only [Pom, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; norm_num))
          dsimp only [Pom]; compute_degree!
        rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hd; omega), hd]
        norm_num
      obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root Pom hdeg
      exact ⟨ω, by simpa [Pom, Polynomial.IsRoot.def] using hω⟩
    obtain ⟨ω, hω⟩ := hex_om
    have hfac : (α - β) * (α - Polynomial.C ω * β) * (α - Polynomial.C (ω ^ 2) * β) = 0 := by
      have hω2_inv : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
      have hω6 : ω ^ 6 = 1 := by linear_combination (ω ^ 3 + 1) * hω2_inv
      have hω8 : ω ^ 8 = ω ^ 2 := by linear_combination ω ^ 2 * hω6
      have heq0 : (α - β) * (α - Polynomial.C ω * β) * (α - Polynomial.C (ω ^ 2) * β) =
          α ^ 3 - β ^ 3 - (α ^ 2 * β - α * β ^ 2 * Polynomial.C ω) * Polynomial.C (ω ^ 2 + ω + 1) := by
        simp only [map_add, map_pow, map_one]
        ring_nf
        rw [show (Polynomial.C ω : Polynomial k) ^ 3 = 1 by rw [← map_pow, hω2_inv, map_one]]
        ring
      rw [heq0, hω, map_zero, mul_zero, sub_zero, hαβ_eq, sub_self]
    have hex_r : ∃ r : k, r ^ 3 = 1 ∧ α = Polynomial.C r * β := by
      rcases mul_eq_zero.mp hfac with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact ⟨1, one_pow 3, by simpa using sub_eq_zero.mp h1⟩
        · exact ⟨ω, by linear_combination (ω - 1) * hω, sub_eq_zero.mp h2⟩
      · exact ⟨ω ^ 2, by
            have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
            linear_combination (ω ^ 3 + 1) * hω3, sub_eq_zero.mp h3⟩
    obtain ⟨r, hr3, hα_eq⟩ := hex_r
    have hr_ne : r ≠ 0 := fun h => by rw [h] at hr3; norm_num at hr3
    have hQeq_f : ∀ r : k, r ^ 3 = 1 → α = Polynomial.C r * β →
        c1 = r ∧ c0 = r ^ 2 := by
      intro r _ hα_eq
      have h2 := congrArg (fun p : Polynomial k => p.coeff 2) hα_eq
      have h1 := congrArg (fun p : Polynomial k => p.coeff 1) hα_eq
      have hc1' : c1 = r := by
        simp only [α, β, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_one, Polynomial.coeff_C,
          Polynomial.coeff_X] at h2
        norm_num at h2; exact h2
      have hc0' : c0 = r ^ 2 := by
        simp only [α, β, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_one, Polynomial.coeff_C,
          Polynomial.coeff_X, hc1'] at h1
        norm_num at h1; rw [sq]; exact h1
      exact ⟨hc1', hc0'⟩
    obtain ⟨hc1_r, hc0_r⟩ := hQeq_f r hr3 hα_eq
    refine case3_S2_b1_cone (torusPoly r⁻¹ g) e he (isHomogeneous_torusPoly _ hg) ?_
    intro x hx
    have hne : torusVec r⁻¹ x ≠ 0 := fun h0 => hx (by
      have := congrArg (torusVec r) h0
      have h1 : ∀ y : Fin 4 → k, torusVec r (torusVec r⁻¹ y) = y := by
        intro y; funext i; fin_cases i <;> simp [torusVec, hr_ne]
      rw [h1] at this
      funext i; have hi := congrFun this i; fin_cases i <;> simp [torusVec] at hi ⊢ <;> exact hi)
    have ht := hfg (torusVec r⁻¹ x) hne
    rw [on_torusVec (inv_ne_zero hr_ne), ← eval_torusPoly r⁻¹ g, ← eval_torusPoly r⁻¹ _] at ht
    have hf_eq : eval x (torusPoly r⁻¹ f) =
        eval x (Lp 1 1 (-1) (-1) * Qp k + Ap k + C (-2) * Bp k + C (1 + (-2)) * Dp k) := by
      rw [eval_torusPoly]
      simp only [f, map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp, eval_C,
        torusVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hc0_r, hc1_r]
      have hri1 : r⁻¹ = r ^ 2 := by field_simp; linear_combination -hr3
      have hri2 : (r⁻¹) ^ 2 = r := by rw [hri1]; linear_combination r * hr3
      simp only [hri1, hri2,
        show r⁻¹ ^ 9 = 1 by rw [show (9 : ℕ) = 3 * 3 by norm_num, pow_mul, inv_pow, hr3, inv_one, one_pow],
        show r⁻¹ ^ 6 = 1 by rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, inv_pow, hr3, inv_one, one_pow],
        show r⁻¹ ^ 3 = 1 by rw [inv_pow, hr3, inv_one],
        show r⁻¹ ^ 8 = r by rw [show (8 : ℕ) = 3 * 2 + 2 by norm_num, pow_add, pow_mul, inv_pow, hr3, inv_one, one_pow, one_mul, hri2],
        show r⁻¹ ^ 7 = r ^ 2 by rw [show (7 : ℕ) = 3 * 2 + 1 by norm_num, pow_add, pow_mul, inv_pow, hr3, inv_one, one_pow, one_mul, pow_one, hri1],
        show r⁻¹ ^ 5 = r by rw [show (5 : ℕ) = 3 + 2 by norm_num, pow_add, inv_pow, hr3, inv_one, one_mul, hri2],
        show r⁻¹ ^ 4 = r ^ 2 by rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_add, inv_pow, hr3, inv_one, one_mul, pow_one, hri1]]
      ring_nf
      rw [show r ^ 6 = 1 by linear_combination (r ^ 3 + 1) * hr3,
        show r ^ 9 = 1 by linear_combination (r ^ 6 + r ^ 3 + 1) * hr3,
        show r ^ 12 = 1 by linear_combination (r ^ 9 + r ^ 6 + r ^ 3 + 1) * hr3,
        show r ^ 15 = 1 by linear_combination (r ^ 12 + r ^ 9 + r ^ 6 + r ^ 3 + 1) * hr3,
        show r ^ 18 = 1 by linear_combination (r ^ 15 + r ^ 12 + r ^ 9 + r ^ 6 + r ^ 3 + 1) * hr3]
      ring
    rw [hf_eq] at ht; exact ht
  have hline : ∀ t μ : k,
      eval ![1 + μ * (t ^ 2 + c1 * t + c0), t + μ * (c1 * t ^ 2 + c0 * t + 1),
        t ^ 3 + μ * (t ^ 2 + c1 * t + c0), t ^ 4 + μ * (c1 * t ^ 2 + c0 * t + 1)] f = 0 := by
    intro t μ; simp [f]; ring
  set Lpoly : Polynomial k :=
    MvPolynomial.aeval ![0, 1, β, Polynomial.X * β + 1] g
  have hg_line : ∀ t : k, t ^ 3 ≠ 1 → t ^ 2 + c1 * t + c0 ≠ 0 →
      (c1 * t ^ 2 + c0 * t + 1) ^ 3 ≠ (t ^ 2 + c1 * t + c0) ^ 3 →
      (t ^ 3 - 1) ^ e * eval ![0, 1, t ^ 2 + c1 * t + c0, t * (t ^ 2 + c1 * t + c0) + 1] g =
      (-1 : k) ^ e * eval ![t ^ 2 + c1 * t + c0, c1 * t ^ 2 + c0 * t + 1,
        t ^ 2 + c1 * t + c0, c1 * t ^ 2 + c0 * t + 1] g := by
    intro t ht3 hβ hαβ
    set αt := c1 * t ^ 2 + c0 * t + 1
    set βt := t ^ 2 + c1 * t + c0
    have htab : t * βt - αt = t ^ 3 - 1 := by simp [αt, βt]; ring
    set Pt : Fin 4 → k := ![1, t, t ^ 3, t ^ 4]
    set Qt : Fin 4 → k := ![βt, αt, βt, αt]
    have hlin_ind : ∀ u v : k, u • Pt + v • Qt = 0 → u = 0 ∧ v = 0 := by
      intro u v huv
      have e0 := congrFun huv 0; have e2 := congrFun huv 2
      simp [Pt, Qt] at e0 e2
      have hu : u * (t ^ 3 - 1) = 0 := by linear_combination e2 - e0
      have hu0 : u = 0 := (mul_eq_zero.mp hu).resolve_right (sub_ne_zero.mpr ht3)
      subst hu0; simp at e0
      exact ⟨rfl, e0.resolve_right hβ⟩
    set Pg_line : Polynomial k :=
      MvPolynomial.aeval (fun i => Polynomial.C (Pt i) + Polynomial.X * Polynomial.C (Qt i)) g
    have hPg_eq : Pg_line = Polynomial.C (eval Qt g) * Polynomial.X ^ e := by
      have hdeg_le : Pg_line.natDegree ≤ e :=
        (poly_natDegree_aeval_le g e 1 hg _ fun i => by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
          exact (Polynomial.natDegree_mul_le).trans (by simp)).trans (by simp)
      have honly : ∀ μ : k, μ ≠ 0 → Pg_line.eval μ = 0 → False := by
        intro μ hμ h0
        have hvec : (fun i => (Polynomial.C (Pt i) + Polynomial.X * Polynomial.C (Qt i)).eval μ) =
            Pt + μ • Qt := by funext i; simp; ring
        rw [eval_poly_aeval_4, hvec] at h0
        have hne : Pt + μ • Qt ≠ 0 := by
          intro hz; have := hlin_ind 1 μ (by simpa using hz); exact one_ne_zero this.1
        have hf0 : eval (Pt + μ • Qt) f = 0 := by
          exact (congrArg (fun v => eval v f) (by funext i; fin_cases i <;> simp [Pt, Qt, αt, βt] <;> ring)).trans (hline t μ)
        have hon := (hfg _ hne).mp ⟨hf0, h0⟩
        rcases onC_iff _ |>.mp hon with ⟨_, hQ, hA, _⟩
        have hQ' : (Pt 0 + μ * Qt 0) * (Pt 3 + μ * Qt 3) -
            (Pt 1 + μ * Qt 1) * (Pt 2 + μ * Qt 2) = 0 := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hQ
          linear_combination hQ
        have hlinQ : μ * (t ^ 3 - 1) ^ 2 = 0 := by
          simp [Pt, Qt, αt, βt] at hQ'
          linear_combination hQ'
        have := (mul_eq_zero.mp hlinQ).resolve_left hμ
        exact sub_ne_zero.mpr ht3 (pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp this)
      have hlc : Pg_line.coeff e = eval Qt g := by
        have hP_rev : ∀ s : k, s ≠ 0 →
            s ^ e * Pg_line.eval s⁻¹ = eval (s • Pt + Qt) g := by
          intro s hs
          rw [eval_poly_aeval_4, ← eval_smul_hom g e hg s]
          exact congrArg (fun v => eval v g) (by funext i; simp; field_simp)
        set Qrev : Polynomial k :=
          MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (Pt i) + Polynomial.C (Qt i)) g
        have hQeq : Qrev = Polynomial.reflect e Pg_line := by
          apply Polynomial.eq_of_infinite_eval_eq
          refine infinite_ne_zero.mono fun s hs => ?_
          have : Invertible s⁻¹ := invertibleOfNonzero (inv_ne_zero hs)
          have h1 := Polynomial.eval₂_reflect_mul_pow (RingHom.id k) s⁻¹ e Pg_line hdeg_le
          rw [invOf_eq_inv, inv_inv] at h1
          have h3 : (Polynomial.reflect e Pg_line).eval s = s ^ e * Pg_line.eval s⁻¹ := by
            have h2 := Polynomial.eval₂_reflect_mul_pow (RingHom.id k) s⁻¹ e Pg_line hdeg_le
            simp only [invOf_eq_inv, inv_inv, RingHom.id_apply, Polynomial.eval₂_id] at h2
            rw [← h2, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hs, one_pow, mul_one]
          change Qrev.eval s = (Polynomial.reflect e Pg_line).eval s
          rw [h3, hP_rev s hs, eval_poly_aeval_4]
          exact congrArg (fun v => eval v g) (by funext i; fin_cases i <;> (simp; ring))
        have := congrArg (Polynomial.coeff · 0) hQeq
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect,
          Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero, eval_poly_aeval_4] at this
        simpa using this.symm
      have hgQ_ne : eval Qt g ≠ 0 := by
        intro h0
        have hne : Qt ≠ 0 := by intro hz; have := hlin_ind 0 1 (by simpa using hz); exact one_ne_zero this.2
        have hf0 : eval Qt f = 0 := by simp [f, Qt]; ring
        have hon := (hfg _ hne).mp ⟨hf0, h0⟩
        have hA := (onC_iff _ |>.mp hon).2.2.1
        simp [Qt] at hA
        have h3 : αt ^ 3 - βt ^ 3 = 0 := by linear_combination hA
        exact hαβ (sub_eq_zero.mp h3)
      have hroot0 : ∀ μ ∈ Pg_line.roots, μ = 0 := by
        intro μ hμ
        by_contra hnz
        have hP0 : Pg_line ≠ 0 := fun hz => by
          have := congrArg (Polynomial.coeff · e) hz; rw [hlc] at this; exact hgQ_ne this
        exact honly μ hnz ((Polynomial.mem_roots hP0).mp hμ)
      have hP0 : Pg_line ≠ 0 := fun hz => by
        have := congrArg (Polynomial.coeff · e) hz; rw [hlc] at this; exact hgQ_ne this
      have hcard := IsAlgClosed.card_roots_eq_natDegree (p := Pg_line)
      have hdeg_e : Pg_line.natDegree = e :=
        le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (hlc ▸ hgQ_ne))
      rw [hdeg_e] at hcard
      have hroots : Pg_line.roots = Multiset.replicate e 0 :=
        Multiset.eq_replicate.mpr ⟨hcard, hroot0⟩
      have hsp := (IsAlgClosed.splits Pg_line).eq_prod_roots
      rw [hroots] at hsp
      have hlc' : Pg_line.leadingCoeff = eval Qt g := by
        rw [Polynomial.leadingCoeff, hdeg_e, hlc]
      rw [hlc'] at hsp
      simpa using hsp
    have hev := congrArg (Polynomial.eval (-βt⁻¹)) hPg_eq
    rw [eval_poly_aeval_4] at hev
    have hvec : (fun i => (Polynomial.C (Pt i) + Polynomial.X * Polynomial.C (Qt i)).eval (-βt⁻¹)) =
        ((t ^ 3 - 1) / βt) • ![0, 1, βt, t * βt + 1] := by
      funext i; match i with
      | 0 => change (Polynomial.C 1 + Polynomial.X * Polynomial.C βt).eval (-βt⁻¹) = (t ^ 3 - 1) / βt * 0
             simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
             rw [neg_mul, inv_mul_cancel₀ hβ, add_neg_cancel, mul_zero]
      | 1 => change (Polynomial.C t + Polynomial.X * Polynomial.C αt).eval (-βt⁻¹) = (t ^ 3 - 1) / βt * 1
             simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
             rw [mul_one, div_eq_mul_inv]
             calc t + -βt⁻¹ * αt = (t * βt - αt) * βt⁻¹ := by rw [sub_mul, mul_inv_cancel_right₀ hβ]; ring
               _ = (t ^ 3 - 1) * βt⁻¹ := by rw [htab]
      | 2 => change (Polynomial.C (t ^ 3) + Polynomial.X * Polynomial.C βt).eval (-βt⁻¹) = (t ^ 3 - 1) / βt * βt
             simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
             rw [neg_mul, inv_mul_cancel₀ hβ, div_mul_cancel₀ _ hβ]; ring
      | 3 => change (Polynomial.C (t ^ 4) + Polynomial.X * Polynomial.C αt).eval (-βt⁻¹) = (t ^ 3 - 1) / βt * (t * βt + 1)
             simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
             rw [div_eq_mul_inv]
             have : t ^ 4 * βt - αt = (t ^ 3 - 1) * (t * βt + 1) := by linear_combination htab
             calc t ^ 4 + -βt⁻¹ * αt = (t ^ 4 * βt - αt) * βt⁻¹ := by rw [sub_mul, mul_inv_cancel_right₀ hβ]; ring
               _ = (t ^ 3 - 1) * (t * βt + 1) * βt⁻¹ := by rw [this]
               _ = (t ^ 3 - 1) * βt⁻¹ * (t * βt + 1) := by ring
    rw [hvec, eval_smul_hom g e hg] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      neg_div, div_pow] at hev
    have hneg : (-(βt⁻¹)) ^ e = (-1 : k) ^ e * (βt⁻¹) ^ e := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hneg] at hev
    have hmul := congrArg (· * βt ^ e) hev
    rw [mul_right_comm _ _ (βt ^ e), div_mul_cancel₀ _ (pow_ne_zero e hβ)] at hmul
    rw [show eval Qt g * ((-1 : k) ^ e * βt⁻¹ ^ e) * βt ^ e =
      (-1 : k) ^ e * eval Qt g * (βt⁻¹ ^ e * βt ^ e) by ring,
      ← mul_pow, inv_mul_cancel₀ hβ, one_pow, mul_one] at hmul
    exact hmul
  set Plhs : Polynomial k := (Polynomial.X ^ 3 - 1) ^ e *
    MvPolynomial.aeval ![0, 1, β, Polynomial.X * β + 1] g
  set Prhs : Polynomial k := Polynomial.C ((-1 : k) ^ e) *
    MvPolynomial.aeval ![β, α, β, α] g
  have hpoly : Plhs = Prhs := by
    classical
    apply Polynomial.eq_of_infinite_eval_eq
    let hbad : Finset k :=
      (Polynomial.X ^ 3 - 1 : Polynomial k).roots.toFinset ∪ β.roots.toFinset ∪
      (α ^ 3 - β ^ 3).roots.toFinset
    refine (Set.infinite_univ.sdiff (Finset.finite_toSet hbad)).mono fun t ht => ?_
    simp only [Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe, hbad, Finset.mem_union,
      Multiset.mem_toFinset, not_or] at ht
    have h1 : (Polynomial.X ^ 3 - 1 : Polynomial k) ≠ 0 := by
      intro hz; have := congrArg (Polynomial.eval 0) hz; simp at this
    have h2 : β ≠ 0 := by
      intro hz; have := congrArg (fun p : Polynomial k => p.coeff 2) hz; simp [β] at this
    have h3 : α ^ 3 - β ^ 3 ≠ 0 := sub_ne_zero.mpr hαβ_eq
    have ht3 : t ^ 3 ≠ 1 := fun heq => ht.1.1 ((Polynomial.mem_roots h1).mpr (by simp [heq]))
    have hβt : t ^ 2 + c1 * t + c0 ≠ 0 := fun heq =>
      ht.1.2 ((Polynomial.mem_roots h2).mpr (by simpa [β] using heq))
    have hαβt : (c1 * t ^ 2 + c0 * t + 1) ^ 3 ≠ (t ^ 2 + c1 * t + c0) ^ 3 := fun heq =>
      ht.2 ((Polynomial.mem_roots h3).mpr (by simpa [α, β] using sub_eq_zero.mpr heq))
    change Plhs.eval t = Prhs.eval t
    dsimp only [Plhs, Prhs]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, eval_poly_aeval_4]
    have hv1 : (fun i => Polynomial.eval t (![0, 1, β, Polynomial.X * β + 1] i)) =
        ![0, 1, t ^ 2 + c1 * t + c0, t * (t ^ 2 + c1 * t + c0) + 1] := by
      funext i; fin_cases i <;> simp [β]
    have hv2 : (fun i => Polynomial.eval t (![β, α, β, α] i)) =
        ![t ^ 2 + c1 * t + c0, c1 * t ^ 2 + c0 * t + 1,
          t ^ 2 + c1 * t + c0, c1 * t ^ 2 + c0 * t + 1] := by
      funext i; fin_cases i <;> simp [α, β]
    rw [hv1, hv2]
    exact hg_line t ht3 hβt hαβt
  have hdeg_rhs : Prhs.natDegree ≤ 2 * e := by
    have hα_le : α.natDegree ≤ 2 := by
      dsimp only [α]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans le_rfl
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp [Polynomial.natDegree_X])
    have hβ_le : β.natDegree ≤ 2 := by
      dsimp only [β]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_X_pow_le 2
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp [Polynomial.natDegree_X])
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (poly_natDegree_aeval_le g e 2 hg _ fun i => ?_).trans (by rw [mul_comm])
    match i with
    | 0 => exact hβ_le
    | 1 => exact hα_le
    | 2 => exact hβ_le
    | 3 => exact hα_le
  have hL0 : MvPolynomial.aeval ![0, 1, β, Polynomial.X * β + 1] g ≠ 0 := by
    intro h0
    let t : k := 0
    have hev := congrArg (Polynomial.eval t) h0
    rw [eval_poly_aeval_4, Polynomial.eval_zero] at hev
    have hne : (![0, 1, t ^ 2 + c1 * t + c0, t * (t ^ 2 + c1 * t + c0) + 1] : Fin 4 → k) ≠ 0 := by
      intro hz; have := congrFun hz 1; simp at this
    have hf0 : eval ![0, 1, t ^ 2 + c1 * t + c0, t * (t ^ 2 + c1 * t + c0) + 1] f = 0 := by
      simp [f]; ring
    have hg' : eval ![0, 1, t ^ 2 + c1 * t + c0, t * (t ^ 2 + c1 * t + c0) + 1] g = 0 := by
      rw [show (![0, 1, t ^ 2 + c1 * t + c0, t * (t ^ 2 + c1 * t + c0) + 1] : Fin 4 → k) =
        fun i => Polynomial.eval t (![0, 1, β, Polynomial.X * β + 1] i) by
          funext i; fin_cases i <;> simp [β]]
      exact hev
    exact not_on_of_x0_zero_x1_ne (by simp) one_ne_zero ((hfg _ hne).mp ⟨hf0, hg'⟩)
  have hdeg_lhs : 3 * e ≤ Plhs.natDegree := by
    have hX3_ne : (Polynomial.X ^ 3 - 1 : Polynomial k) ≠ 0 := by
      intro hz; have := congrArg (Polynomial.eval 0) hz; simp at this
    rw [Polynomial.natDegree_mul (pow_ne_zero e hX3_ne) hL0, Polynomial.natDegree_pow]
    have hX3_deg : (Polynomial.X ^ 3 - 1 : Polynomial k).natDegree = 3 := by
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]; norm_num))
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    rw [hX3_deg]; omega
  rw [← hpoly] at hdeg_rhs
  omega

theorem eval_smul_hom_3 {k : Type*} [Field k] (p : MvPolynomial (Fin 3) k) (d : ℕ)
    (hp : p.IsHomogeneous d) (s : k) (y : Fin 3 → k) :
    eval (s • y) p = s ^ d * eval y p := by
  have h1 : ∀ q : MvPolynomial (Fin 3) k, eval (s • y) q = eval y (MvPolynomial.aeval (fun i => C s * X i) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | mul_X u i hu => rw [map_mul, map_mul, map_mul, aeval_X, eval_X, eval_mul, eval_C, eval_X, hu]; rfl
  specialize h1 p
  have h2 : MvPolynomial.aeval (fun i => C s * X i) p = C (s ^ d) * p := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    conv_rhs => rw [MvPolynomial.as_sum p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hd := hp (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hd
    simp only [MvPolynomial.algebraMap_eq, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_mul]
    rw [monomial_eq]
    have hsum : ∑ x : Fin 3, m x = d := by
      simpa only [Pi.one_apply, mul_one, smul_eq_mul] using hd
    have hprod_C : (∏ x : Fin 3, C (s ^ m x) : MvPolynomial (Fin 3) k) = C (s ^ d) := by
      rw [← map_prod, Finset.prod_pow_eq_pow_sum, hsum]
    have hprod_X : (m.prod fun i e => (X i : MvPolynomial (Fin 3) k) ^ e) = ∏ i : Fin 3, X i ^ m i :=
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
    rw [hprod_C, hprod_X]; ring
  rw [h1, h2, map_mul, eval_C]

/-- Universal `S2` pullback setup: for `c3 = b + 2 - c0 - c1 - c2`, shift `x_i = y_i + y3`,
    giving `f = y3 * q2 + q3` and `G(y0, y1, y2) = g(y0*q2 - q3, y1*q2 - q3, y2*q2 - q3, -q3)`. -/
noncomputable def q2S2 {k : Type*} [Field k] (c0 c1 c2 b : k) : MvPolynomial (Fin 3) k :=
  C (c0 - 1) * X 0 ^ 2 + C (b + 3 - c1) * X 1 ^ 2 + C (2 * b + 3 - c2) * X 2 ^ 2 +
  C (c1 - c0) * X 0 * X 1 + C (c2 - 2 * b - 2 - c0) * X 0 * X 2 +
  C (-b - 2 - c1 - c2) * X 1 * X 2

noncomputable def q3S2 {k : Type*} [Field k] (c0 c1 c2 b : k) : MvPolynomial (Fin 3) k :=
  X 1 ^ 3 + C (b + 1) * X 2 ^ 3 - C b * X 0 * X 2 ^ 2 -
  C c0 * X 0 * X 1 * X 2 - C c1 * X 1 ^ 2 * X 2 - C c2 * X 1 * X 2 ^ 2 -
  X 0 ^ 2 * X 2

noncomputable def C0S2 (k : Type*) [Field k] : MvPolynomial (Fin 3) k :=
  X 1 ^ 3 - X 2 * ((X 0 - X 2) ^ 2 + (X 0 - X 2) * X 1 + X 1 ^ 2)

theorem q2S2_hom {k : Type*} [Field k] (c0 c1 c2 b : k) :
    (q2S2 c0 c1 c2 b).IsHomogeneous 2 := by
  have h0 : (X 0 : MvPolynomial (Fin 3) k).IsHomogeneous 1 := isHomogeneous_X k 0
  have h1 : (X 1 : MvPolynomial (Fin 3) k).IsHomogeneous 1 := isHomogeneous_X k 1
  have h2 : (X 2 : MvPolynomial (Fin 3) k).IsHomogeneous 1 := isHomogeneous_X k 2
  unfold q2S2
  exact (((((isHomogeneous_C _ _).mul (h0.pow 2)).add
    ((isHomogeneous_C _ _).mul (h1.pow 2))).add
    ((isHomogeneous_C _ _).mul (h2.pow 2))).add
    (((isHomogeneous_C _ _).mul h0).mul h1)).add
    (((isHomogeneous_C _ _).mul h0).mul h2) |>.add
    (((isHomogeneous_C _ _).mul h1).mul h2)

theorem q3S2_hom {k : Type*} [Field k] (c0 c1 c2 b : k) :
    (q3S2 c0 c1 c2 b).IsHomogeneous 3 := by
  have h0 : (X 0 : MvPolynomial (Fin 3) k).IsHomogeneous 1 := isHomogeneous_X k 0
  have h1 : (X 1 : MvPolynomial (Fin 3) k).IsHomogeneous 1 := isHomogeneous_X k 1
  have h2 : (X 2 : MvPolynomial (Fin 3) k).IsHomogeneous 1 := isHomogeneous_X k 2
  unfold q3S2
  exact ((((((h1.pow 3).add ((isHomogeneous_C _ _).mul (h2.pow 3))).sub
    (((isHomogeneous_C _ _).mul h0).mul (h2.pow 2))).sub
    ((((isHomogeneous_C _ _).mul h0).mul h1).mul h2)).sub
    (((isHomogeneous_C _ _).mul (h1.pow 2)).mul h2)).sub
    (((isHomogeneous_C _ _).mul h1).mul (h2.pow 2))).sub
    ((h0.pow 2).mul h2)

theorem C0S2_hom (k : Type*) [Field k] : (C0S2 k).IsHomogeneous 3 := by
  have hz : (X 0 - X 2 : MvPolynomial (Fin 3) k).IsHomogeneous 1 :=
    (isHomogeneous_X k 0).sub (isHomogeneous_X k 2)
  have hq : ((X 0 - X 2) ^ 2 + (X 0 - X 2) * X 1 + X 1 ^ 2 : MvPolynomial (Fin 3) k).IsHomogeneous 2 :=
    ((hz.pow 2).add (hz.mul (isHomogeneous_X k 1))).add ((isHomogeneous_X k 1).pow 2)
  exact ((isHomogeneous_X k 1).pow 3).sub ((isHomogeneous_X k 2).mul hq)

theorem S2_f_shift {k : Type*} [Field k] (c0 c1 c2 b y0 y1 y2 y3 : k) :
    eval ![y0 + y3, y1 + y3, y2 + y3, y3]
      (Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k) =
    y3 * eval ![y0, y1, y2] (q2S2 c0 c1 c2 b) + eval ![y0, y1, y2] (q3S2 c0 c1 c2 b) := by
  simp only [map_add, map_mul, map_sub, map_pow, map_neg, eval_Lp, eval_Qp, eval_Ap, eval_Bp,
    eval_Dp, eval_C, eval_X, q2S2, q3S2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem S2_onC_implies_C0 {k : Type*} [Field k] (y0 y1 y2 y3 : k)
    (hon : OnMacaulayQuartic ![y0 + y3, y1 + y3, y2 + y3, y3]) :
    eval ![y0, y1, y2] (C0S2 k) = 0 := by
  obtain ⟨s, t, c, _, _, hx⟩ := hon
  have e0 : y0 + y3 = c * s ^ 4 := by simpa using congrFun hx 0
  have e1 : y1 + y3 = c * (s ^ 3 * t) := by simpa using congrFun hx 1
  have e2 : y2 + y3 = c * (s * t ^ 3) := by simpa using congrFun hx 2
  have e3 : y3 = c * t ^ 4 := by simpa using congrFun hx 3
  have hy0 : y0 = c * (s ^ 4 - t ^ 4) := by linear_combination e0 - e3
  have hy1 : y1 = c * (s ^ 3 * t - t ^ 4) := by linear_combination e1 - e3
  have hy2 : y2 = c * (s * t ^ 3 - t ^ 4) := by linear_combination e2 - e3
  simp only [C0S2, map_sub, map_add, map_mul, map_pow, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hy0, hy1, hy2]
  ring

theorem S2_G_zero_subset {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (hg : g.IsHomogeneous e)
    (c0 c1 c2 b : k)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k +
        C (1 + b) * Dp k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x)) :
    let q2 := q2S2 c0 c1 c2 b
    let q3 := q3S2 c0 c1 c2 b
    let G : MvPolynomial (Fin 3) k :=
      MvPolynomial.aeval ![X 0 * q2 - q3, X 1 * q2 - q3, X 2 * q2 - q3, -q3] g
    ∀ y : Fin 3 → k, eval y G = 0 → eval y (C0S2 k) = 0 ∨ eval y q2 = 0 := by
  intro q2 q3 G y hy
  by_cases hq : eval y q2 = 0
  · exact Or.inr hq
  · left
    rw [eval_mv_aeval_3] at hy
    set q2v := eval y q2
    set q3v := eval y q3
    have hvec : (fun i => eval y
        ((![X 0 * q2 - q3, X 1 * q2 - q3, X 2 * q2 - q3, -q3] :
          Fin 4 → MvPolynomial (Fin 3) k) i)) =
        ![y 0 * q2v - q3v, y 1 * q2v - q3v, y 2 * q2v - q3v, -q3v] := by
      funext i; fin_cases i <;> simp [q2v, q3v]
    rw [hvec] at hy
    have hne : (![y 0 * q2v - q3v, y 1 * q2v - q3v, y 2 * q2v - q3v, -q3v] : Fin 4 → k) ≠ 0 := by
      intro hz
      have e0 := congrFun hz 0; have e1 := congrFun hz 1
      have e2 := congrFun hz 2; have e3 := congrFun hz 3
      simp at e0 e1 e2 e3
      have hy0 : y 0 = 0 := by rw [e3] at e0; simp [hq] at e0; exact e0
      have hy1 : y 1 = 0 := by rw [e3] at e1; simp [hq] at e1; exact e1
      have hy2 : y 2 = 0 := by rw [e3] at e2; simp [hq] at e2; exact e2
      exact hq (by dsimp only [q2v, q2, q2S2]; simp [hy0, hy1, hy2])
    have hf0 : eval ![y 0 * q2v - q3v, y 1 * q2v - q3v, y 2 * q2v - q3v, -q3v]
        (Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k) = 0 := by
      have hsh := S2_f_shift c0 c1 c2 b (y 0 * q2v) (y 1 * q2v) (y 2 * q2v) (-q3v)
      simp only [← sub_eq_add_neg] at hsh
      rw [hsh]
      have hq2s : eval ![y 0 * q2v, y 1 * q2v, y 2 * q2v] q2 = q2v ^ 2 * q2v := by
        have := eval_smul_hom_3 q2 2 (q2S2_hom c0 c1 c2 b) q2v y
        have hsy : q2v • y = ![y 0 * q2v, y 1 * q2v, y 2 * q2v] := by
          funext i; fin_cases i <;> simp <;> ring
        rwa [hsy] at this
      have hq3s : eval ![y 0 * q2v, y 1 * q2v, y 2 * q2v] q3 = q2v ^ 3 * q3v := by
        have := eval_smul_hom_3 q3 3 (q3S2_hom c0 c1 c2 b) q2v y
        have hsy : q2v • y = ![y 0 * q2v, y 1 * q2v, y 2 * q2v] := by
          funext i; fin_cases i <;> simp <;> ring
        rwa [hsy] at this
      rw [hq2s, hq3s]; ring
    have hon := (hfg _ hne).mp ⟨hf0, hy⟩
    have hC0s := S2_onC_implies_C0 (y 0 * q2v) (y 1 * q2v) (y 2 * q2v) (-q3v) (by
      simpa only [sub_eq_add_neg] using hon)
    have hC0h : eval ![y 0 * q2v, y 1 * q2v, y 2 * q2v] (C0S2 k) = q2v ^ 3 * eval y (C0S2 k) := by
      have := eval_smul_hom_3 (C0S2 k) 3 (C0S2_hom k) q2v y
      have hsy : q2v • y = ![y 0 * q2v, y 1 * q2v, y 2 * q2v] := by
        funext i; fin_cases i <;> simp <;> ring
      rwa [hsy] at this
    rw [hC0h] at hC0s
    exact (mul_eq_zero.mp hC0s).resolve_left (pow_ne_zero 3 hq)

theorem S2_G_ne_zero {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (hg : g.IsHomogeneous e)
    (c0 c1 c2 b : k)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k +
        C (1 + b) * Dp k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x))
    (hq2_ne : q2S2 c0 c1 c2 b ≠ 0) :
    let q2 := q2S2 c0 c1 c2 b
    let q3 := q3S2 c0 c1 c2 b
    MvPolynomial.aeval ![X 0 * q2 - q3, X 1 * q2 - q3, X 2 * q2 - q3, -q3] g ≠ 0 := by
  classical
  intro q2 q3 h0
  set Pq : Polynomial k := MvPolynomial.aeval ![1, 0, Polynomial.X] q2
  have hinf : Set.Infinite (Set.univ \ (((({0, 1} : Finset k) ∪ Pq.roots.toFinset) : Finset k) : Set k)) :=
    Set.infinite_univ.sdiff (Finset.finite_toSet _)
  by_cases hPq0 : Pq = 0
  ·
    have hC0_ne : C0S2 k ≠ 0 := by
      intro hz; have := congrArg (eval ![0, 1, 0]) hz; simp [C0S2] at this
    have hprod_ne : C0S2 k * q2 ≠ 0 := mul_ne_zero hC0_ne hq2_ne
    have hzero : ∀ y : Fin 3 → k, eval y (C0S2 k * q2) = 0 := by
      intro y
      have hv := congrArg (eval y) h0
      rw [map_zero] at hv
      rw [map_mul]
      exact mul_eq_zero.mpr (S2_G_zero_subset g e hg c0 c1 c2 b hfg y hv)
    have hzero_all : C0S2 k * q2 = 0 := MvPolynomial.funext fun y => by
      simpa using hzero y
    exact hprod_ne hzero_all
  · obtain ⟨t, ht⟩ := hinf.nonempty
    simp only [Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Multiset.mem_toFinset,
      Polynomial.mem_roots hPq0, not_or] at ht
    have hv := congrArg (eval ![1, 0, t]) h0
    rw [map_zero] at hv
    rcases S2_G_zero_subset g e hg c0 c1 c2 b hfg ![1, 0, t] hv with hC | hq
    · simp [C0S2] at hC
      rcases hC with ht0 | ht1
      · exact ht.1.1 ht0
      · exact ht.1.2 (by linear_combination -ht1)
    · apply ht.2
      rw [Polynomial.IsRoot.def, eval_poly_aeval_3]
      exact (congrArg (fun v => eval v q2) (by funext i; fin_cases i <;> simp)).trans hq

/-- `S2.a`: `q2` irreducible and `wronskian = -(B^2 - B*S + S^2) ≠ 0`. -/
theorem case3_S2_a {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 0 < e) (hg : g.IsHomogeneous e)
    (c0 c1 c2 b : k)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k +
        C (1 + b) * Dp k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x))
    (hq2_irr : Irreducible (q2S2 c0 c1 c2 b))
    (hwr : (b + 2) ^ 2 - (b + 2) * (c0 + c2) + (c0 + c2) ^ 2 ≠ 0) :
    False := by
  classical
  set q2 := q2S2 c0 c1 c2 b
  set q3 := q3S2 c0 c1 c2 b
  set C0 := C0S2 k
  set G : MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![X 0 * q2 - q3, X 1 * q2 - q3, X 2 * q2 - q3, -q3] g
  have hG_ne : G ≠ 0 := S2_G_ne_zero g e hg c0 c1 c2 b hfg hq2_irr.ne_zero
  have hG_hom : G.IsHomogeneous (e * 3) :=
    isHomogeneous_mv_aeval g e 3 hg _ fun i => by
      fin_cases i
      · exact ((isHomogeneous_X k 0).mul (q2S2_hom c0 c1 c2 b)).sub (q3S2_hom c0 c1 c2 b)
      · exact ((isHomogeneous_X k 1).mul (q2S2_hom c0 c1 c2 b)).sub (q3S2_hom c0 c1 c2 b)
      · exact ((isHomogeneous_X k 2).mul (q2S2_hom c0 c1 c2 b)).sub (q3S2_hom c0 c1 c2 b)
      · exact (q3S2_hom c0 c1 c2 b).neg
  obtain ⟨c, a, m, hc_ne, hGeq⟩ := factor_of_zero_subset_2 G C0 q2 hG_ne
    irreducible_C0_S2 hq2_irr (S2_G_zero_subset g e hg c0 c1 c2 b hfg)
  have hdeg_eq : 3 * a + 2 * m = 3 * e := by
    have h1 : (C c * C0 ^ a * q2 ^ m).IsHomogeneous (3 * a + 2 * m) := by
      convert ((isHomogeneous_C _ c).mul ((C0S2_hom k).pow a)).mul ((q2S2_hom c0 c1 c2 b).pow m) using 1
      ring
    have h1deg := h1.totalDegree (hGeq ▸ hG_ne)
    have h2deg := hG_hom.totalDegree hG_ne
    rw [← hGeq, h2deg] at h1deg; omega
  set B := b + 2
  set S := c0 + c2
  set P1 : Polynomial k := Polynomial.X ^ 2 + Polynomial.X + 1
  set P2 : Polynomial k := Polynomial.C (S - 2 * B) * Polynomial.X - Polynomial.C (S + B)
  set P3 : Polynomial k := Polynomial.C (-B) * Polynomial.X - Polynomial.C S
  set P4 : Polynomial k := (P2 - P3) ^ 3 - (-P3) ^ 3
  have hBS : B ≠ 0 ∨ S ≠ 0 := by
    by_contra hall; push Not at hall; exact hwr (by simp [hall.1, hall.2])
  have hP1_ne : P1 ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval 0) h0; simp [P1] at this
  have hP2_ne : P2 ≠ 0 := by
    intro h0
    have c1' := congrArg (fun p : Polynomial k => p.coeff 1) h0
    have c0' := congrArg (fun p : Polynomial k => p.coeff 0) h0
    simp [P2] at c1' c0'
    have hB0 : B = 0 := by
      have : 3 * B = 0 := by linear_combination -(c0' + c1')
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hS0 : S = 0 := by linear_combination c1' + 2 * hB0
    exact hBS.elim (· hB0) (· hS0)
  have hP3_ne : P3 ≠ 0 := by
    intro h0
    have c1' := congrArg (fun p : Polynomial k => p.coeff 1) h0
    have c0' := congrArg (fun p : Polynomial k => p.coeff 0) h0
    simp [P3] at c1' c0'
    exact hBS.elim (· c1') (· c0')
  have hP4_ne : P4 ≠ 0 := by
    intro h0
    have hex_om : ∃ ω : k, ω ^ 2 + ω + 1 = 0 := by
      have hd : P1.natDegree = 2 := by
        refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by
          simp only [P1, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; norm_num))
        dsimp only [P1]; compute_degree!
      obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root P1 (by
        rw [Polynomial.degree_eq_natDegree (fun hz => by rw [hz, Polynomial.natDegree_zero] at hd; omega), hd]
        norm_num)
      exact ⟨ω, by simpa [P1, Polynomial.IsRoot.def] using hω⟩
    obtain ⟨ω, hω⟩ := hex_om
    have hfac : (P2 - P3 - (-P3)) * (P2 - P3 - Polynomial.C ω * (-P3)) *
        (P2 - P3 - Polynomial.C (ω ^ 2) * (-P3)) = 0 := by
      have heq0 : (P2 - P3 - (-P3)) * (P2 - P3 - Polynomial.C ω * (-P3)) *
          (P2 - P3 - Polynomial.C (ω ^ 2) * (-P3)) =
          P4 - ((P2 - P3) ^ 2 * (-P3) - (P2 - P3) * (-P3) ^ 2 * Polynomial.C ω) *
            Polynomial.C (ω ^ 2 + ω + 1) := by
        simp only [P4, map_add, map_pow, map_one]
        ring_nf
        rw [show (Polynomial.C ω : Polynomial k) ^ 3 = 1 by
          rw [← map_pow, show ω ^ 3 = 1 by linear_combination (ω - 1) * hω, map_one]]
        ring
      rw [heq0, hω, map_zero, mul_zero, sub_zero, h0]
    have hno : ∀ r : k, r ^ 3 = 1 → P2 - P3 - Polynomial.C r * (-P3) ≠ 0 := by
      intro r hr3 hr0
      have e1 := congrArg (fun p : Polynomial k => p.coeff 1) hr0
      have e0 := congrArg (fun p : Polynomial k => p.coeff 0) hr0
      simp [P2, P3] at e1 e0
      have hB_eq : B ≠ 0 := fun hB0 => by
        rw [hB0] at e1; simp at e1; exact hwr (by simp [hB0, e1])
      have h1rr2 : r ^ 2 + r + 1 = 0 := by
        have : B * (r ^ 2 + r + 1) = 0 := by linear_combination -(e0 + r * e1)
        exact (mul_eq_zero.mp this).resolve_left hB_eq
      have hS_eq : S = (1 + r) * B := by linear_combination e1
      apply hwr
      rw [hS_eq]; linear_combination B ^ 2 * h1rr2
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact hno 1 (one_pow 3) (by simpa using h1)
      · exact hno ω (by linear_combination (ω - 1) * hω) h2
    · exact hno (ω ^ 2) (by
        have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
        linear_combination (ω ^ 3 + 1) * hω3) h3
  let hbad : Finset k := P1.roots.toFinset ∪ P2.roots.toFinset ∪ P3.roots.toFinset ∪ P4.roots.toFinset
  obtain ⟨lam, hlam⟩ := (Set.infinite_univ.sdiff (Finset.finite_toSet hbad)).nonempty
  simp only [Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe, hbad, Finset.mem_union,
    Multiset.mem_toFinset, not_or] at hlam
  have hl1 : lam ^ 2 + lam + 1 ≠ 0 := fun h => hlam.1.1.1 ((Polynomial.mem_roots hP1_ne).mpr (by simpa [P1] using h))
  have hl2 : (S - 2 * B) * lam - (S + B) ≠ 0 := fun h => hlam.1.1.2 ((Polynomial.mem_roots hP2_ne).mpr (by rw [Polynomial.IsRoot.def]; simpa [P2] using h))
  have hl3 : -B * lam - S ≠ 0 := fun h => hlam.1.2 ((Polynomial.mem_roots hP3_ne).mpr (by rw [Polynomial.IsRoot.def]; simpa [P3] using h))
  have hl4 : ((S - 2 * B) * lam - (S + B) - (-B * lam - S)) ^ 3 ≠ (-(-B * lam - S)) ^ 3 := fun h =>
    hlam.2 ((Polynomial.mem_roots hP4_ne).mpr (by rw [Polynomial.IsRoot.def]; simpa [P4, P2, P3] using sub_eq_zero.mpr h))
  set q2v := (S - 2 * B) * lam - (S + B)
  set q3v := -B * lam - S
  let φ : Fin 3 → Polynomial k := ![1 + Polynomial.C lam * Polynomial.X, Polynomial.X, 1]
  have hC0_φ : MvPolynomial.aeval φ C0 =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (lam ^ 2 + lam + 1)) := by
    simp [φ, C0, C0S2]; ring
  set q2_lin : Polynomial k :=
    Polynomial.C (B + 1 - c1 + (c0 - 1) * lam ^ 2 + (c1 - c0) * lam) * Polynomial.X + Polynomial.C q2v
  have hq2_φ : MvPolynomial.aeval φ q2 = Polynomial.X * q2_lin := by
    apply Polynomial.eq_of_infinite_eval_eq; refine Set.infinite_univ.mono fun t _ => ?_
    change (MvPolynomial.aeval φ q2).eval t = (Polynomial.X * q2_lin).eval t
    rw [eval_poly_aeval_3]; simp [φ, q2, q2S2, q2_lin, q2v, B, S]; ring
  set q3_quad : Polynomial k :=
    Polynomial.X ^ 2 - Polynomial.C (lam ^ 2 + c0 * lam + c1) * Polynomial.X + Polynomial.C q3v
  have hq3_φ : MvPolynomial.aeval φ q3 = Polynomial.X * q3_quad := by
    apply Polynomial.eq_of_infinite_eval_eq; refine Set.infinite_univ.mono fun t _ => ?_
    change (MvPolynomial.aeval φ q3).eval t = (Polynomial.X * q3_quad).eval t
    rw [eval_poly_aeval_3]; simp [φ, q3, q3S2, q3_quad, q3v, B, S]; ring
  have hL : MvPolynomial.aeval φ G =
      Polynomial.X ^ (2 * a + m) *
      (Polynomial.C c * (Polynomial.X - Polynomial.C (lam ^ 2 + lam + 1)) ^ a * q2_lin ^ m) := by
    rw [hGeq]; simp only [map_mul, map_pow, aeval_C, MvPolynomial.algebraMap_eq,
      Polynomial.algebraMap_eq, hC0_φ, hq2_φ]
    rw [mul_pow, ← pow_mul]; ring
  set Pg : Polynomial k :=
    MvPolynomial.aeval
      ![(1 + Polynomial.C lam * Polynomial.X) * q2_lin - q3_quad,
        Polynomial.X * q2_lin - q3_quad,
        q2_lin - q3_quad,
        -q3_quad] g
  have hR : MvPolynomial.aeval φ G = Polynomial.X ^ e * Pg := by
    have := aeval_smul_hom g e hg Polynomial.X
      ![(1 + Polynomial.C lam * Polynomial.X) * q2_lin - q3_quad,
        Polynomial.X * q2_lin - q3_quad,
        q2_lin - q3_quad,
        -q3_quad]
    rw [← this]
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_univ.mono fun t _ => ?_
    change _ = _
    rw [eval_poly_aeval_3, eval_mv_aeval_3, eval_poly_aeval_4]
    refine congrArg (fun v => eval v g) (by
      funext i; fin_cases i
      · simp [φ, q2, q3, q2S2, q3S2, q2_lin, q3_quad, q2v, q3v, B, S]; ring
      · simp [φ, q2, q3, q2S2, q3S2, q2_lin, q3_quad, q2v, q3v, B, S]; ring
      · simp [φ, q2, q3, q2S2, q3S2, q2_lin, q3_quad, q2v, q3v, B, S]; ring
      · simp [φ, q2, q3, q2S2, q3S2, q2_lin, q3_quad, q2v, q3v, B, S]; ring)
  have hPg0 : Pg.eval 0 ≠ 0 := by
    rw [eval_poly_aeval_4]
    intro h0
    have hvec : (fun i =>
        (![(1 + Polynomial.C lam * Polynomial.X) * q2_lin - q3_quad,
           Polynomial.X * q2_lin - q3_quad,
           q2_lin - q3_quad,
           -q3_quad] : Fin 4 → Polynomial k) i |>.eval 0) =
        ![q2v - q3v, -q3v, q2v - q3v, -q3v] := by
      funext i; match i with
      | 0 =>
        simp only [q2_lin, q3_quad, Matrix.cons_val_zero, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
          Polynomial.eval_C, Polynomial.eval_X]; ring
      | 1 =>
        simp only [q2_lin, q3_quad, Matrix.cons_val_one, Matrix.cons_val_zero, Polynomial.eval_add,
          Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
          Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]; ring
      | 2 =>
        simp only [q2_lin, q3_quad, Matrix.cons_val, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
          Polynomial.eval_C, Polynomial.eval_X]; ring
      | 3 =>
        simp only [q2_lin, q3_quad, Matrix.cons_val, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
          Polynomial.eval_C, Polynomial.eval_X]; ring
    rw [hvec] at h0
    have hne : (![q2v - q3v, -q3v, q2v - q3v, -q3v] : Fin 4 → k) ≠ 0 := by
      intro hz; have := congrFun hz 1; simp [hl3] at this
    have hf0 : eval ![q2v - q3v, -q3v, q2v - q3v, -q3v]
        (Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k) = 0 := by
      have hgen : ∀ u v : k, eval ![u, v, u, v]
          (Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k) = 0 := by
        intro u v; simp only [map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp, eval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      exact hgen _ _
    have hA := (onC_iff _ |>.mp ((hfg _ hne).mp ⟨hf0, h0⟩)).2.2.1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hA
    have : (-q3v) ^ 3 - (q2v - q3v) ^ 3 = 0 := by linear_combination hA
    exact hl4 (sub_eq_zero.mp this).symm
  have h2am : 2 * a + m = e := by
    refine eq_of_X_pow_mul_eq_eval_zero (hL.symm.trans hR) ?_ hPg0
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, zero_sub, mul_zero, zero_add, q2_lin]
    exact mul_ne_zero (mul_ne_zero hc_ne (pow_ne_zero a (neg_ne_zero.mpr hl1))) (pow_ne_zero m hl2)
  omega


theorem vanish_on_all_of_vanish_on_compl {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ}
    (f q P : MvPolynomial (Fin n) k) (hf : Irreducible f) (hndvd : ¬ f ∣ q)
    (hvan : ∀ x : Fin n → k, eval x f = 0 → eval x q ≠ 0 → eval x P = 0) :
    ∀ x : Fin n → k, eval x f = 0 → eval x P = 0 := by
  have hprod : ∀ x : Fin n → k, eval x f = 0 → eval x (q * P) = 0 := by
    intro x hx; rw [map_mul]
    by_cases hq : eval x q = 0
    · simp [hq]
    · simp [hvan x hx hq]
  have hrad : q * P ∈ (Ideal.span ({f} : Set (MvPolynomial (Fin n) k))).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro x hx; exact hprod x (hx f (Ideal.subset_span rfl))
  obtain ⟨m, hm⟩ := hrad
  have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
  have hfd : f ∣ (q * P) ^ m := Ideal.mem_span_singleton.mp hm
  have hfd1 : f ∣ q * P := hprime.dvd_of_dvd_pow hfd
  have hfdP : f ∣ P := (hprime.dvd_or_dvd hfd1).resolve_left hndvd
  intro x hx
  obtain ⟨Q, hQ⟩ := hfdP
  rw [hQ, map_mul, hx, zero_mul]

theorem not_dvd_of_totalDegree_lt {k : Type*} [Field k] {n : ℕ}
    (f q : MvPolynomial (Fin n) k) (hq : q ≠ 0) (h : q.totalDegree < f.totalDegree) :
    ¬ f ∣ q := by
  rintro ⟨r, hr⟩
  have hf0 : f ≠ 0 := fun hz => hq (by rw [hr, hz, zero_mul])
  have hr0 : r ≠ 0 := fun hz => hq (by rw [hr, hz, mul_zero])
  have hd := MvPolynomial.totalDegree_mul_of_isDomain hf0 hr0
  rw [← hr] at hd; omega

theorem cubic_irreducible_of_small_degree {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (f g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 3 ≤ e)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hf : f.IsHomogeneous 3) (hg : g.IsHomogeneous e)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x f = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x)) :
    Irreducible f := by
  have hdeg : f.totalDegree = 3 := hf.totalDegree hf0
  refine ⟨fun hu => ?_, fun p q hpq => ?_⟩
  · obtain ⟨c', _, hc'⟩ := coeff_zero_of_isUnit hu
    rw [hc', totalDegree_C] at hdeg; omega
  · have hp0 : p ≠ 0 := fun hz => hf0 (by rw [hpq, hz, zero_mul])
    have hq0 : q ≠ 0 := fun hz => hf0 (by rw [hpq, hz, mul_zero])
    have hd : p.totalDegree + q.totalDegree = 3 := by
      have := MvPolynomial.totalDegree_mul_of_isDomain hp0 hq0
      rw [← hpq, hdeg] at this; exact this.symm
    obtain ⟨pH, qH⟩ := totalDegree_eq_of_isHomogeneous_mul (hpq ▸ hf) hp0 hq0
    by_cases hp_u : p.totalDegree = 0
    · left; have hpC := eq_C_of_totalDegree_eq_zero p hp_u
      have hc0 : coeff 0 p ≠ 0 := fun h0 => hp0 (by rw [hpC, h0, map_zero])
      rw [hpC]; exact (isUnit_iff_ne_zero.mpr hc0).map C
    · by_cases hq_u : q.totalDegree = 0
      · right; have hqC := eq_C_of_totalDegree_eq_zero q hq_u
        have hc0 : coeff 0 q ≠ 0 := fun h0 => hq0 (by rw [hqC, h0, map_zero])
        rw [hqC]; exact (isUnit_iff_ne_zero.mpr hc0).map C
      · exfalso
        set Pp : Polynomial k := MvPolynomial.aeval ![Polynomial.X ^ 4, Polynomial.X ^ 3, Polynomial.X, 1] p
        set Pq : Polynomial k := MvPolynomial.aeval ![Polynomial.X ^ 4, Polynomial.X ^ 3, Polynomial.X, 1] q
        have hmul0 : Pp * Pq = 0 := by
          apply Polynomial.eq_of_infinite_eval_eq
          refine Set.infinite_univ.mono fun t _ => ?_
          change _ = _
          rw [Polynomial.eval_mul, Polynomial.eval_zero, eval_poly_aeval_4, eval_poly_aeval_4]
          have hon : OnMacaulayQuartic ![t ^ 4, t ^ 3, t, 1] :=
            ⟨t, 1, 1, Or.inr one_ne_zero, one_ne_zero, by funext i; fin_cases i <;> simp⟩
          have hf_t := ((hfg _ (on_ne_zero hon)).mpr hon).1
          rw [hpq, map_mul] at hf_t
          have hp_eq := congrArg (fun v => eval v p) (by funext i; fin_cases i <;> simp :
            (fun i => Polynomial.eval t ((![Polynomial.X ^ 4, Polynomial.X ^ 3, Polynomial.X, 1] : Fin 4 → Polynomial k) i)) =
            ![t ^ 4, t ^ 3, t, 1])
          have hq_eq := congrArg (fun v => eval v q) (by funext i; fin_cases i <;> simp :
            (fun i => Polynomial.eval t ((![Polynomial.X ^ 4, Polynomial.X ^ 3, Polynomial.X, 1] : Fin 4 → Polynomial k) i)) =
            ![t ^ 4, t ^ 3, t, 1])
          rw [hp_eq, hq_eq]; exact hf_t
        have hvan_one : (∀ x : Fin 4 → k, OnMacaulayQuartic x → eval x p = 0) ∨
            (∀ x : Fin 4 → k, OnMacaulayQuartic x → eval x q = 0) := by
          rcases mul_eq_zero.mp hmul0 with hPp | hPq
          · left; intro x ⟨s, t, c, hst, hc, hx⟩; subst hx
            rw [eval_smul_hom p _ pH, mul_eq_zero]; right
            by_cases ht : t = 0
            · subst ht; have hs : s ≠ 0 := hst.resolve_right (not_not.mpr rfl)
              have hsc' := eval_smul_hom p _ pH (s ^ 4) ![1, 0, 0, 0]
              have hvec' : s ^ 4 • (![1, 0, 0, 0] : Fin 4 → k) = ![s ^ 4, 0, 0, 0] := by
                funext i; fin_cases i <;> simp
              simp only [mul_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 4 ≠ 0)]
              rw [← hvec', hsc']
              have hrev : ∀ u : k, u ≠ 0 → u ^ (4 * p.totalDegree) * Pp.eval u⁻¹ =
                  eval ![1, u, u ^ 3, u ^ 4] p := by
                intro u hu; dsimp only [Pp]; rw [eval_poly_aeval_4, show u ^ (4 * p.totalDegree) = (u ^ 4) ^ p.totalDegree by rw [← pow_mul], ← eval_smul_hom p _ pH (u ^ 4)]
                exact congrArg (fun v => eval v p) (by funext i; fin_cases i <;> simp [hu] <;> field_simp)
              set Qr : Polynomial k := MvPolynomial.aeval ![1, Polynomial.X, Polynomial.X ^ 3, Polynomial.X ^ 4] p
              have hQr0 : Qr = 0 := Polynomial.eq_of_infinite_eval_eq Qr 0 (infinite_ne_zero.mono fun u hu => by
                change Qr.eval u = (0 : Polynomial k).eval u
                have hvec : (fun i => Polynomial.eval u (![1, Polynomial.X, Polynomial.X ^ 3, Polynomial.X ^ 4] i)) =
                    ![1, u, u ^ 3, u ^ 4] := by
                  funext i; match i with | 0 => simp | 1 => simp | 2 => simp | 3 => simp
                rw [show Qr = _ from rfl, eval_poly_aeval_4, hvec, Polynomial.eval_zero, ← hrev u hu, hPp, Polynomial.eval_zero, mul_zero])
              have := congrArg (Polynomial.eval 0) hQr0
              rw [eval_poly_aeval_4, Polynomial.eval_zero] at this
              have hp1000 : eval ![1, 0, 0, 0] p = 0 :=
                (congrArg (fun v => eval v p) (by funext i; fin_cases i <;> simp)).trans this
              rw [hp1000, mul_zero]
            · have hsc := eval_smul_hom p _ pH (t ^ 4) ![(s / t) ^ 4, (s / t) ^ 3, s / t, 1]
              have hvec : t ^ 4 • (![(s / t) ^ 4, (s / t) ^ 3, s / t, 1] : Fin 4 → k) =
                  ![s ^ 4, s ^ 3 * t, s * t ^ 3, t ^ 4] := by
                funext i; fin_cases i <;> simp <;> field_simp <;> ring
              rw [← hvec, hsc]
              have hev := congrArg (Polynomial.eval (s / t)) hPp
              rw [eval_poly_aeval_4, Polynomial.eval_zero] at hev
              have hp_st : eval ![(s / t) ^ 4, (s / t) ^ 3, s / t, 1] p = 0 :=
                (congrArg (fun v => eval v p) (by funext i; fin_cases i <;> simp)).trans hev
              rw [hp_st, mul_zero]
          · right; intro x ⟨s, t, c, hst, hc, hx⟩; subst hx
            rw [eval_smul_hom q _ qH, mul_eq_zero]; right
            by_cases ht : t = 0
            · subst ht
              have hsc' := eval_smul_hom q _ qH (s ^ 4) ![1, 0, 0, 0]
              have hvec' : s ^ 4 • (![1, 0, 0, 0] : Fin 4 → k) = ![s ^ 4, 0, 0, 0] := by
                funext i; fin_cases i <;> simp
              simp only [mul_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 4 ≠ 0)]
              rw [← hvec', hsc']
              have hrev : ∀ u : k, u ≠ 0 → u ^ (4 * q.totalDegree) * Pq.eval u⁻¹ =
                  eval ![1, u, u ^ 3, u ^ 4] q := by
                intro u hu; dsimp only [Pq]; rw [eval_poly_aeval_4, show u ^ (4 * q.totalDegree) = (u ^ 4) ^ q.totalDegree by rw [← pow_mul], ← eval_smul_hom q _ qH (u ^ 4)]
                exact congrArg (fun v => eval v q) (by funext i; fin_cases i <;> simp [hu] <;> field_simp)
              set Qr : Polynomial k := MvPolynomial.aeval ![1, Polynomial.X, Polynomial.X ^ 3, Polynomial.X ^ 4] q
              have hQr0 : Qr = 0 := Polynomial.eq_of_infinite_eval_eq Qr 0 (infinite_ne_zero.mono fun u hu => by
                change Qr.eval u = (0 : Polynomial k).eval u
                have hvec : (fun i => Polynomial.eval u (![1, Polynomial.X, Polynomial.X ^ 3, Polynomial.X ^ 4] i)) =
                    ![1, u, u ^ 3, u ^ 4] := by
                  funext i; match i with | 0 => simp | 1 => simp | 2 => simp | 3 => simp
                rw [show Qr = _ from rfl, eval_poly_aeval_4, hvec, Polynomial.eval_zero, ← hrev u hu, hPq, Polynomial.eval_zero, mul_zero])
              have := congrArg (Polynomial.eval 0) hQr0
              rw [eval_poly_aeval_4, Polynomial.eval_zero] at this
              have hq1000 : eval ![1, 0, 0, 0] q = 0 :=
                (congrArg (fun v => eval v q) (by funext i; fin_cases i <;> simp)).trans this
              rw [hq1000, mul_zero]
            · have hsc := eval_smul_hom q _ qH (t ^ 4) ![(s / t) ^ 4, (s / t) ^ 3, s / t, 1]
              have hvec : t ^ 4 • (![(s / t) ^ 4, (s / t) ^ 3, s / t, 1] : Fin 4 → k) =
                  ![s ^ 4, s ^ 3 * t, s * t ^ 3, t ^ 4] := by
                funext i; fin_cases i <;> simp <;> field_simp <;> ring
              rw [← hvec, hsc]
              have hev := congrArg (Polynomial.eval (s / t)) hPq
              rw [eval_poly_aeval_4, Polynomial.eval_zero] at hev
              have hq_st : eval ![(s / t) ^ 4, (s / t) ^ 3, s / t, 1] q = 0 :=
                (congrArg (fun v => eval v q) (by funext i; fin_cases i <;> simp)).trans hev
              rw [hq_st, mul_zero]
        rcases hvan_one with hpC | hqC
        · exact OMA.R_mo_417544_R1.small_degree p g p.totalDegree e (by omega) (by omega) pH hg
            (fun x hx =>
              ⟨fun ⟨hp', hg'⟩ => (hfg x hx).mp ⟨by rw [hpq, map_mul, hp', zero_mul], hg'⟩,
               fun hon => ⟨hpC x hon, ((hfg x hx).mpr hon).2⟩⟩) (by omega)
        · exact OMA.R_mo_417544_R1.small_degree q g q.totalDegree e (by omega) (by omega) qH hg
            (fun x hx =>
              ⟨fun ⟨hq', hg'⟩ => (hfg x hx).mp ⟨by rw [hpq, map_mul, hq', mul_zero], hg'⟩,
               fun hon => ⟨hqC x hon, ((hfg x hx).mpr hon).2⟩⟩) (by omega)

set_option maxHeartbeats 400000 in
/-- Helper: in `S2.c2`, from `G = c * C0^a * l1^m1 * l2^m2`, `3a+m1+m2 = 3e`, `2a+m1 = e`,
    on `{f = 0, q2 ≠ 0}` we have `l1^(2a) * g = c * C0^a * l2^(e - a)`. -/
theorem S2_c_rel_of_factor {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (hg : g.IsHomogeneous e)
    (c0 c1 c2 b c : k) (a m1 m2 : ℕ)
    (l1 l2 : MvPolynomial (Fin 3) k)
    (hl1_hom : l1.IsHomogeneous 1) (hl2_hom : l2.IsHomogeneous 1)
    (hq2_eq : q2S2 c0 c1 c2 b = l1 * l2)
    (hGeq : MvPolynomial.aeval
      ![X 0 * q2S2 c0 c1 c2 b - q3S2 c0 c1 c2 b,
        X 1 * q2S2 c0 c1 c2 b - q3S2 c0 c1 c2 b,
        X 2 * q2S2 c0 c1 c2 b - q3S2 c0 c1 c2 b,
        -q3S2 c0 c1 c2 b] g = C c * C0S2 k ^ a * l1 ^ m1 * l2 ^ m2)
    (hdeg : 3 * a + m1 + m2 = 3 * e)
    (h2am : 2 * a + m1 = e) :
    ∀ y0 y1 y2 y3 : k,
      y3 * eval ![y0, y1, y2] (q2S2 c0 c1 c2 b) + eval ![y0, y1, y2] (q3S2 c0 c1 c2 b) = 0 →
      eval ![y0, y1, y2] l1 ≠ 0 → eval ![y0, y1, y2] l2 ≠ 0 →
      eval ![y0, y1, y2] l1 ^ (2 * a) * eval ![y0 + y3, y1 + y3, y2 + y3, y3] g =
        c * eval ![y0, y1, y2] (C0S2 k) ^ a * eval ![y0, y1, y2] l2 ^ (e - a) := by
  intro y0 y1 y2 y3 hf hl1 hl2
  set q2v := eval ![y0, y1, y2] (q2S2 c0 c1 c2 b)
  have hq2_ne : q2v ≠ 0 := by
    have : q2v = eval ![y0, y1, y2] l1 * eval ![y0, y1, y2] l2 := by
      simp only [q2v, hq2_eq, map_mul]
    rw [this]; exact mul_ne_zero hl1 hl2
  have hq3_eq : eval ![y0, y1, y2] (q3S2 c0 c1 c2 b) = -y3 * q2v := by linear_combination hf
  have hGval := congrArg (eval ![y0, y1, y2]) hGeq
  rw [eval_mv_aeval_3] at hGval
  have hvec : (fun i => eval ![y0, y1, y2]
      ((![X 0 * q2S2 c0 c1 c2 b - q3S2 c0 c1 c2 b,
          X 1 * q2S2 c0 c1 c2 b - q3S2 c0 c1 c2 b,
          X 2 * q2S2 c0 c1 c2 b - q3S2 c0 c1 c2 b,
          -q3S2 c0 c1 c2 b] : Fin 4 → MvPolynomial (Fin 3) k) i)) =
      q2v • ![y0 + y3, y1 + y3, y2 + y3, y3] := by
    funext i; fin_cases i <;> simp [q2v, hq3_eq] <;> ring
  rw [hvec, eval_smul_hom g e hg] at hGval
  have hq2v_eq : q2v = eval ![y0, y1, y2] l1 * eval ![y0, y1, y2] l2 := by
    simp [q2v, hq2_eq]
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, eval_C] at hGval
  rw [hq2v_eq, mul_pow] at hGval
  have hm1_e : e = m1 + 2 * a := by omega
  have hm2_e : m2 = e + (e - a) := by omega
  have hfac : eval ![y0, y1, y2] l1 ^ m1 * eval ![y0, y1, y2] l2 ^ e *
      (eval ![y0, y1, y2] l1 ^ (2 * a) * eval ![y0 + y3, y1 + y3, y2 + y3, y3] g) =
      eval ![y0, y1, y2] l1 ^ m1 * eval ![y0, y1, y2] l2 ^ e *
      (c * eval ![y0, y1, y2] (C0S2 k) ^ a * eval ![y0, y1, y2] l2 ^ (e - a)) := by
    rw [show eval ![y0, y1, y2] l1 ^ m1 * eval ![y0, y1, y2] l2 ^ e *
        (eval ![y0, y1, y2] l1 ^ (2 * a) * eval ![y0 + y3, y1 + y3, y2 + y3, y3] g) =
        (eval ![y0, y1, y2] l1 ^ m1 * eval ![y0, y1, y2] l1 ^ (2 * a)) *
        (eval ![y0, y1, y2] l2 ^ e * eval ![y0 + y3, y1 + y3, y2 + y3, y3] g) by ring,
      ← pow_add, ← hm1_e,
      show eval ![y0, y1, y2] l1 ^ m1 * eval ![y0, y1, y2] l2 ^ e *
        (c * eval ![y0, y1, y2] (C0S2 k) ^ a * eval ![y0, y1, y2] l2 ^ (e - a)) =
        c * eval ![y0, y1, y2] (C0S2 k) ^ a * eval ![y0, y1, y2] l1 ^ m1 *
        (eval ![y0, y1, y2] l2 ^ e * eval ![y0, y1, y2] l2 ^ (e - a)) by ring,
      ← pow_add, ← hm2_e, ← mul_assoc]
    exact hGval
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero m1 hl1) (pow_ne_zero e hl2)) hfac

theorem exists_y3_not_onC {k : Type*} [Field k] [CharZero k] (y0 y1 y2 : k)
    (hy : y0 ≠ 0 ∨ y1 ≠ 0 ∨ y2 ≠ 0) :
    ∃ y3 : k, ![y0 + y3, y1 + y3, y2 + y3, y3] ≠ 0 ∧
      ¬ OnMacaulayQuartic ![y0 + y3, y1 + y3, y2 + y3, y3] := by
  have hne : ∀ y3 : k, (![y0 + y3, y1 + y3, y2 + y3, y3] : Fin 4 → k) ≠ 0 := by
    intro y3 hz
    have e3 := congrFun hz 3; simp at e3; subst e3
    have e0 := congrFun hz 0; have e1 := congrFun hz 1; have e2 := congrFun hz 2
    simp at e0 e1 e2
    rcases hy with h | h | h
    · exact h e0
    · exact h e1
    · exact h e2
  by_contra hall; push Not at hall
  have h0 := onC_iff _ |>.mp (hall 0 (hne 0))
  have h1 := onC_iff _ |>.mp (hall 1 (hne 1))
  have hQ0 : -(y1 * y2) = 0 := by simpa using h0.2.1
  have hQ1 : y0 - y1 - y2 - y1 * y2 = 0 := by
    have := h1.2.1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    linear_combination this
  have hA0 : y1 ^ 3 - y0 ^ 2 * y2 = 0 := by
    have := h0.2.2.1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero] at this
    linear_combination this
  have hy0 : y0 = y1 + y2 := by linear_combination hQ1 - hQ0
  rcases mul_eq_zero.mp (neg_eq_zero.mp hQ0) with hy1 | hy2
  · subst hy1; simp [hy0] at hA0
    have hy2 : y2 = 0 := hA0
    subst hy2; simp at hy0; exact hy.elim (· hy0) (fun h => h.elim (· rfl) (· rfl))
  · subst hy2; simp at hA0
    have hy1 : y1 = 0 := hA0
    subst hy1; simp at hy0; exact hy.elim (· hy0) (fun h => h.elim (· rfl) (· rfl))

theorem not_isUnit_linear3 {k : Type*} [Field k] (a b c : k) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ¬ IsUnit (C a * X 0 + C b * X 1 + C c * X 2 : MvPolynomial (Fin 3) k) := by
  intro hu
  obtain ⟨cu, _, hcu⟩ := coeff_zero_of_isUnit hu
  have h00 := congrArg (eval ![0, 0, 0]) hcu; simp at h00; subst h00
  have h0 := congrArg (eval ![1, 0, 0]) hcu; simp at h0
  have h1 := congrArg (eval ![0, 1, 0]) hcu; simp at h1
  have h2 := congrArg (eval ![0, 0, 1]) hcu; simp at h2
  exact h.elim (· h0) (fun h' => h'.elim (· h1) (· h2))

theorem linear3_hom {k : Type*} [Field k] (a b c : k) :
    (C a * X 0 + C b * X 1 + C c * X 2 : MvPolynomial (Fin 3) k).IsHomogeneous 1 :=
  (((isHomogeneous_C _ a).mul (isHomogeneous_X k 0)).add
    ((isHomogeneous_C _ b).mul (isHomogeneous_X k 1))).add
    ((isHomogeneous_C _ c).mul (isHomogeneous_X k 2))

theorem linear3_irr {k : Type*} [Field k] (a b c : k) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Irreducible (C a * X 0 + C b * X 1 + C c * X 2 : MvPolynomial (Fin 3) k) :=
  irreducible_linear_3 a b c h

set_option maxHeartbeats 400000 in
/-- Shared factorization & Nullstellensatz extension for `S2.c` (`q2 = l1 * l2`, `wronskian ≠ 0`):
    produces `a ≥ 1`, `2a ≤ e`, `c ≠ 0` such that on ALL of `V(f)`,
    `l1^(2a) * g = c * C0^a * l2^(e - a)`. -/
theorem S2_c_setup {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 3 ≤ e) (hg : g.IsHomogeneous e) (hg0 : g ≠ 0)
    (c0 c1 c2 b : k)
    (a1 a2 a3 b1 b2 b3 : k)
    (ha_ne : a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0)
    (hb_ne : b1 ≠ 0 ∨ b2 ≠ 0 ∨ b3 ≠ 0)
    (hl1_101 : a1 * 1 + a2 * 0 + a3 * 1 = 0)
    (hl2_101 : b1 * 1 + b2 * 0 + b3 * 1 ≠ 0)
    (hq2_eq : q2S2 c0 c1 c2 b =
      (C a1 * X 0 + C a2 * X 1 + C a3 * X 2) * (C b1 * X 0 + C b2 * X 1 + C b3 * X 2))
    (hwr : (b + 2) ^ 2 - (b + 2) * (c0 + c2) + (c0 + c2) ^ 2 ≠ 0)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k +
        C (1 + b) * Dp k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x)) :
    ∃ (c : k) (a : ℕ), c ≠ 0 ∧ 1 ≤ a ∧ 2 * a ≤ e ∧
      ∀ y0 y1 y2 y3 : k,
        y3 * eval ![y0, y1, y2] (q2S2 c0 c1 c2 b) + eval ![y0, y1, y2] (q3S2 c0 c1 c2 b) = 0 →
        (a1 * y0 + a2 * y1 + a3 * y2) ^ (2 * a) * eval ![y0 + y3, y1 + y3, y2 + y3, y3] g =
          c * eval ![y0, y1, y2] (C0S2 k) ^ a * (b1 * y0 + b2 * y1 + b3 * y2) ^ (e - a) := by
  classical
  set f := Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k
  set q2 := q2S2 c0 c1 c2 b
  set q3 := q3S2 c0 c1 c2 b
  set C0 := C0S2 k
  set l1 : MvPolynomial (Fin 3) k := C a1 * X 0 + C a2 * X 1 + C a3 * X 2
  set l2 : MvPolynomial (Fin 3) k := C b1 * X 0 + C b2 * X 1 + C b3 * X 2
  set G : MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![X 0 * q2 - q3, X 1 * q2 - q3, X 2 * q2 - q3, -q3] g
  have hf_hom : f.IsHomogeneous 3 :=
    ((((isHomogeneous_Lp c0 c1 c2 _).mul (isHomogeneous_Qp)).add (isHomogeneous_Ap)).add
      ((isHomogeneous_C _ b).mul (isHomogeneous_Bp))).add
      ((isHomogeneous_C _ (1 + b)).mul (isHomogeneous_Dp))
  have hf0 : f ≠ 0 := by
    intro h0; have := congrArg (eval ![0, 1, 0, 0]) h0; simp [f] at this
  have hf_irr : Irreducible f :=
    cubic_irreducible_of_small_degree f g e he hf0 hg0 hf_hom hg hfg
  have hq2_ne : q2 ≠ 0 := by
    rw [hq2_eq]; exact mul_ne_zero (linear3_irr a1 a2 a3 ha_ne).ne_zero
      (linear3_irr b1 b2 b3 hb_ne).ne_zero
  have hG_ne : G ≠ 0 := S2_G_ne_zero g e hg c0 c1 c2 b hfg hq2_ne
  have hG_hom : G.IsHomogeneous (e * 3) :=
    isHomogeneous_mv_aeval g e 3 hg _ fun i => by
      fin_cases i
      · exact ((isHomogeneous_X k 0).mul (q2S2_hom c0 c1 c2 b)).sub (q3S2_hom c0 c1 c2 b)
      · exact ((isHomogeneous_X k 1).mul (q2S2_hom c0 c1 c2 b)).sub (q3S2_hom c0 c1 c2 b)
      · exact ((isHomogeneous_X k 2).mul (q2S2_hom c0 c1 c2 b)).sub (q3S2_hom c0 c1 c2 b)
      · exact (q3S2_hom c0 c1 c2 b).neg
  have hG_zero : ∀ y : Fin 3 → k, eval y G = 0 →
      eval y C0 = 0 ∨ eval y l1 = 0 ∨ eval y l2 = 0 := by
    intro y hy
    rcases S2_G_zero_subset g e hg c0 c1 c2 b hfg y hy with hC | hq
    · exact Or.inl hC
    · right
      have hq' : eval y q2 = 0 := hq
      rw [hq2_eq, map_mul] at hq'; exact mul_eq_zero.mp hq'
  obtain ⟨c, a, m1, m2, hc_ne, hGeq⟩ := factor_of_zero_subset_3 G C0 l1 l2 hG_ne
    irreducible_C0_S2 (linear3_irr a1 a2 a3 ha_ne) (linear3_irr b1 b2 b3 hb_ne) hG_zero
  have hdeg_eq : 3 * a + m1 + m2 = 3 * e := by
    have h1 : (C c * C0 ^ a * l1 ^ m1 * l2 ^ m2).IsHomogeneous (3 * a + m1 + m2) := by
      convert (((isHomogeneous_C _ c).mul ((C0S2_hom k).pow a)).mul
        ((linear3_hom a1 a2 a3).pow m1)).mul ((linear3_hom b1 b2 b3).pow m2) using 1
      ring
    have h1deg := h1.totalDegree (hGeq ▸ hG_ne)
    have h2deg := hG_hom.totalDegree hG_ne
    rw [← hGeq, h2deg] at h1deg; omega
  set B := b + 2
  set S := c0 + c2
  set P1 : Polynomial k := Polynomial.X ^ 2 + Polynomial.X + 1
  set P2 : Polynomial k := Polynomial.C (S - 2 * B) * Polynomial.X - Polynomial.C (S + B)
  set P3 : Polynomial k := Polynomial.C (-B) * Polynomial.X - Polynomial.C S
  set P4 : Polynomial k := (P2 - P3) ^ 3 - (-P3) ^ 3
  have hBS : B ≠ 0 ∨ S ≠ 0 := by
    by_contra hall; push Not at hall; exact hwr (by simp [hall.1, hall.2])
  have hP1_ne : P1 ≠ 0 := fun h0 => by have := congrArg (Polynomial.eval 0) h0; simp [P1] at this
  have hP2_ne : P2 ≠ 0 := by
    intro h0
    have c1' := congrArg (fun p : Polynomial k => p.coeff 1) h0
    have c0' := congrArg (fun p : Polynomial k => p.coeff 0) h0
    simp [P2] at c1' c0'
    have hB0 : B = 0 := (mul_eq_zero.mp (by linear_combination -(c0' + c1') : 3 * B = 0)).resolve_left (by norm_num)
    exact hBS.elim (· hB0) (· (by linear_combination c1' + 2 * hB0))
  have hP3_ne : P3 ≠ 0 := fun h0 => by
    have c1' := congrArg (fun p : Polynomial k => p.coeff 1) h0
    have c0' := congrArg (fun p : Polynomial k => p.coeff 0) h0
    simp [P3] at c1' c0'; exact hBS.elim (· c1') (· c0')
  have hP4_ne : P4 ≠ 0 := by
    intro h0
    have hd : P1.natDegree = 2 := by
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by
        simp only [P1, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; norm_num))
      dsimp only [P1]; compute_degree!
    obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root P1 (by
      rw [Polynomial.degree_eq_natDegree (fun hz => by rw [hz, Polynomial.natDegree_zero] at hd; omega), hd]
      norm_num)
    rw [Polynomial.IsRoot.def] at hω; simp [P1] at hω
    have hfac : (P2 - P3 - (-P3)) * (P2 - P3 - Polynomial.C ω * (-P3)) *
        (P2 - P3 - Polynomial.C (ω ^ 2) * (-P3)) = 0 := by
      have heq0 : (P2 - P3 - (-P3)) * (P2 - P3 - Polynomial.C ω * (-P3)) *
          (P2 - P3 - Polynomial.C (ω ^ 2) * (-P3)) =
          P4 - ((P2 - P3) ^ 2 * (-P3) - (P2 - P3) * (-P3) ^ 2 * Polynomial.C ω) *
            Polynomial.C (ω ^ 2 + ω + 1) := by
        simp only [P4, map_add, map_pow, map_one]
        ring_nf
        rw [show (Polynomial.C ω : Polynomial k) ^ 3 = 1 by
          rw [← map_pow, show ω ^ 3 = 1 by linear_combination (ω - 1) * hω, map_one]]
        ring
      rw [heq0, hω, map_zero, mul_zero, sub_zero, h0]
    have hno : ∀ r : k, r ^ 3 = 1 → P2 - P3 - Polynomial.C r * (-P3) ≠ 0 := by
      intro r _ hr0
      have e1 := congrArg (fun p : Polynomial k => p.coeff 1) hr0
      have e0 := congrArg (fun p : Polynomial k => p.coeff 0) hr0
      simp [P2, P3] at e1 e0
      have hB_ne : B ≠ 0 := fun hB0 => by
        rw [hB0] at e1; simp at e1; exact hwr (by simp [hB0, e1])
      have h1rr2 : r ^ 2 + r + 1 = 0 :=
        (mul_eq_zero.mp (by linear_combination -(e0 + r * e1) : B * (r ^ 2 + r + 1) = 0)).resolve_left hB_ne
      apply hwr; rw [show S = (1 + r) * B by linear_combination e1]
      linear_combination B ^ 2 * h1rr2
    have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact hno 1 (one_pow 3) (by simpa using h1)
      · exact hno ω hω3 h2
    · exact hno (ω ^ 2) (by linear_combination (ω ^ 3 + 1) * hω3) h3
  let hbad : Finset k := P1.roots.toFinset ∪ P2.roots.toFinset ∪ P3.roots.toFinset ∪ P4.roots.toFinset
  obtain ⟨lam, hlam⟩ := (Set.infinite_univ.sdiff (Finset.finite_toSet hbad)).nonempty
  simp only [Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe, hbad, Finset.mem_union,
    Multiset.mem_toFinset, not_or] at hlam
  have hl1 : lam ^ 2 + lam + 1 ≠ 0 := fun h => hlam.1.1.1 ((Polynomial.mem_roots hP1_ne).mpr (by simpa [P1] using h))
  have hl2 : (S - 2 * B) * lam - (S + B) ≠ 0 := fun h => hlam.1.1.2 ((Polynomial.mem_roots hP2_ne).mpr (by rw [Polynomial.IsRoot.def]; simpa [P2] using h))
  have hl3 : -B * lam - S ≠ 0 := fun h => hlam.1.2 ((Polynomial.mem_roots hP3_ne).mpr (by rw [Polynomial.IsRoot.def]; simpa [P3] using h))
  have hl4 : ((S - 2 * B) * lam - (S + B) - (-B * lam - S)) ^ 3 ≠ (-(-B * lam - S)) ^ 3 := fun h =>
    hlam.2 ((Polynomial.mem_roots hP4_ne).mpr (by rw [Polynomial.IsRoot.def]; simpa [P4, P2, P3] using sub_eq_zero.mpr h))
  set q2v := (S - 2 * B) * lam - (S + B)
  set q3v := -B * lam - S
  let φ : Fin 3 → Polynomial k := ![1 + Polynomial.C lam * Polynomial.X, Polynomial.X, 1]
  have hC0_φ : MvPolynomial.aeval φ C0 =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (lam ^ 2 + lam + 1)) := by
    simp [φ, C0, C0S2]; ring
  have hl1_φ : MvPolynomial.aeval φ l1 = Polynomial.X * Polynomial.C (a1 * lam + a2) := by
    simp [φ, l1]; have := congrArg Polynomial.C hl1_101; simp at this
    linear_combination this
  have hl2_φ : MvPolynomial.aeval φ l2 =
      Polynomial.C (b1 * lam + b2) * Polynomial.X + Polynomial.C (b1 + b3) := by
    simp [φ, l2]; ring
  have ha12_ne : a1 * lam + a2 ≠ 0 := by
    intro hz
    have hmul : (a1 * lam + a2) * (b1 + b3) = q2v := by
      have hq2_φ : MvPolynomial.aeval φ q2 =
          Polynomial.X * (Polynomial.C (B + 1 - c1 + (c0 - 1) * lam ^ 2 + (c1 - c0) * lam) *
            Polynomial.X + Polynomial.C q2v) := by
        apply Polynomial.eq_of_infinite_eval_eq; refine Set.infinite_univ.mono fun t _ => ?_
        change (MvPolynomial.aeval φ q2).eval t = _
        rw [eval_poly_aeval_3]; simp [φ, q2, q2S2, q2v, B, S]; ring
      rw [show q2 = l1 * l2 from hq2_eq, map_mul, hl1_φ, hl2_φ] at hq2_φ
      have h0 := congrArg (fun p : Polynomial k => p.coeff 1) hq2_φ
      have hL1 : (Polynomial.X * (Polynomial.C (a1 * lam + a2) *
          (Polynomial.C (b1 * lam + b2) * Polynomial.X + Polynomial.C (b1 + b3)))).coeff 1 =
          (a1 * lam + a2) * (b1 + b3) := by
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_add,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
      have hR1 : (Polynomial.X * (Polynomial.C (B + 1 - c1 + (c0 - 1) * lam ^ 2 + (c1 - c0) * lam) *
          Polynomial.X + Polynomial.C q2v)).coeff 1 = q2v := by
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C]; simp
      rwa [show Polynomial.X * Polynomial.C (a1 * lam + a2) *
        (Polynomial.C (b1 * lam + b2) * Polynomial.X + Polynomial.C (b1 + b3)) =
        Polynomial.X * (Polynomial.C (a1 * lam + a2) *
          (Polynomial.C (b1 * lam + b2) * Polynomial.X + Polynomial.C (b1 + b3))) by ring, hL1, hR1] at h0
    rw [hz, zero_mul] at hmul; exact hl2 hmul.symm
  set q2_lin : Polynomial k :=
    Polynomial.C (B + 1 - c1 + (c0 - 1) * lam ^ 2 + (c1 - c0) * lam) * Polynomial.X + Polynomial.C q2v
  set q3_quad : Polynomial k :=
    Polynomial.X ^ 2 - Polynomial.C (lam ^ 2 + c0 * lam + c1) * Polynomial.X + Polynomial.C q3v
  have hL : MvPolynomial.aeval φ G =
      Polynomial.X ^ (2 * a + m1) *
      (Polynomial.C c * (Polynomial.X - Polynomial.C (lam ^ 2 + lam + 1)) ^ a *
        Polynomial.C ((a1 * lam + a2) ^ m1) *
        (Polynomial.C (b1 * lam + b2) * Polynomial.X + Polynomial.C (b1 + b3)) ^ m2) := by
    rw [hGeq]; simp only [map_mul, map_pow, aeval_C, MvPolynomial.algebraMap_eq,
      Polynomial.algebraMap_eq, Polynomial.C_pow, hC0_φ, hl1_φ, hl2_φ]
    rw [mul_pow, ← pow_mul]; ring
  set Pg : Polynomial k :=
    MvPolynomial.aeval
      ![(1 + Polynomial.C lam * Polynomial.X) * q2_lin - q3_quad,
        Polynomial.X * q2_lin - q3_quad, q2_lin - q3_quad, -q3_quad] g
  have hR : MvPolynomial.aeval φ G = Polynomial.X ^ e * Pg := by
    have := aeval_smul_hom g e hg Polynomial.X
      ![(1 + Polynomial.C lam * Polynomial.X) * q2_lin - q3_quad,
        Polynomial.X * q2_lin - q3_quad, q2_lin - q3_quad, -q3_quad]
    rw [← this]
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_univ.mono fun t _ => ?_
    change _ = _
    rw [eval_poly_aeval_3, eval_mv_aeval_3, eval_poly_aeval_4]
    exact congrArg (fun v => eval v g) (by
      funext i; fin_cases i
      · simp [φ, q2, q3, q2S2, q3S2, q2_lin, q3_quad, q2v, q3v, B, S]; ring
      · simp [φ, q2, q3, q2S2, q3S2, q2_lin, q3_quad, q2v, q3v, B, S]; ring
      · simp [φ, q2, q3, q2S2, q3S2, q2_lin, q3_quad, q2v, q3v, B, S]; ring
      · simp [φ, q2, q3, q2S2, q3S2, q2_lin, q3_quad, q2v, q3v, B, S]; ring)
  have hPg0 : Pg.eval 0 ≠ 0 := by
    dsimp only [Pg]; rw [eval_poly_aeval_4]; intro h0
    have hvec : (fun i =>
        (![(1 + Polynomial.C lam * Polynomial.X) * q2_lin - q3_quad,
           Polynomial.X * q2_lin - q3_quad, q2_lin - q3_quad, -q3_quad] :
          Fin 4 → Polynomial k) i |>.eval 0) = ![q2v - q3v, -q3v, q2v - q3v, -q3v] := by
      funext i; match i with
      | 0 =>
        simp only [q2_lin, q3_quad, Matrix.cons_val_zero, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
          Polynomial.eval_C, Polynomial.eval_X]; ring
      | 1 =>
        simp only [q2_lin, q3_quad, Matrix.cons_val_one, Matrix.cons_val_zero, Polynomial.eval_add,
          Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
          Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]; ring
      | 2 =>
        simp only [q2_lin, q3_quad, Matrix.cons_val, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
          Polynomial.eval_C, Polynomial.eval_X]; ring
      | 3 =>
        simp only [q2_lin, q3_quad, Matrix.cons_val, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
          Polynomial.eval_C, Polynomial.eval_X]; ring
    rw [hvec] at h0
    have hne : (![q2v - q3v, -q3v, q2v - q3v, -q3v] : Fin 4 → k) ≠ 0 := by
      intro hz; have := congrFun hz 1; simp [hl3] at this
    have hf0 : eval ![q2v - q3v, -q3v, q2v - q3v, -q3v] f = 0 := by
      have hgen : ∀ u v : k, eval ![u, v, u, v] f = 0 := by
        intro u v; simp only [f, map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp, eval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      exact hgen _ _
    have hA := (onC_iff _ |>.mp ((hfg _ hne).mp ⟨hf0, h0⟩)).2.2.1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hA
    change (q2v - q3v) ^ 3 ≠ (-q3v) ^ 3 at hl4
    rw [show (q2v - q3v) ^ 2 * (q2v - q3v) = (q2v - q3v) ^ 3 by ring] at hA
    exact hl4 hA.symm
  have h2am : 2 * a + m1 = e := by
    refine eq_of_X_pow_mul_eq_eval_zero (hL.symm.trans hR) ?_ hPg0
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, zero_sub, mul_zero, zero_add]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne (pow_ne_zero a (neg_ne_zero.mpr hl1)))
      (pow_ne_zero m1 ha12_ne)) (pow_ne_zero m2 (by simpa only [mul_zero, zero_add, add_zero, mul_one] using hl2_101))
  have h2a_le : 2 * a ≤ e := by omega
  set l1_4 : MvPolynomial (Fin 4) k := MvPolynomial.aeval ![X 0 - X 3, X 1 - X 3, X 2 - X 3] l1
  set l2_4 : MvPolynomial (Fin 4) k := MvPolynomial.aeval ![X 0 - X 3, X 1 - X 3, X 2 - X 3] l2
  set C0_4 : MvPolynomial (Fin 4) k := MvPolynomial.aeval ![X 0 - X 3, X 1 - X 3, X 2 - X 3] C0
  set relP : MvPolynomial (Fin 4) k := l1_4 ^ (2 * a) * g - C c * C0_4 ^ a * l2_4 ^ (e - a)
  have hrel_all : ∀ x : Fin 4 → k, eval x f = 0 → eval x relP = 0 := by
    refine vanish_on_all_of_vanish_on_compl f (l1_4 * l2_4) relP hf_irr ?_ ?_
    · refine not_dvd_of_totalDegree_lt f (l1_4 * l2_4) ?_ ?_
      · intro hz
        have hq0 : q2 = 0 := by
          apply MvPolynomial.funext; intro y
          have hv := congrArg (eval ![y 0, y 1, y 2, 0]) hz
          dsimp only [l1_4, l2_4] at hv
          rw [map_mul, eval_mv_aeval_4, eval_mv_aeval_4] at hv
          have hv0 : eval ![y 0, y 1, y 2, 0] (0 : MvPolynomial (Fin 4) k) = 0 := map_zero _
          rw [hv0] at hv
          have h1 : eval (fun i => eval ![y 0, y 1, y 2, 0] ((![X 0 - X 3, X 1 - X 3, X 2 - X 3] : Fin 3 → MvPolynomial (Fin 4) k) i)) l1 = eval y l1 :=
            congrArg (fun v => eval v l1) (by funext i; match i with | 0 => simp | 1 => simp | 2 => simp)
          have h2 : eval (fun i => eval ![y 0, y 1, y 2, 0] ((![X 0 - X 3, X 1 - X 3, X 2 - X 3] : Fin 3 → MvPolynomial (Fin 4) k) i)) l2 = eval y l2 :=
            congrArg (fun v => eval v l2) (by funext i; match i with | 0 => simp | 1 => simp | 2 => simp)
          rw [h1, h2] at hv
          rw [hq2_eq, map_mul, map_zero]
          exact hv
        exact hq2_ne hq0
      · rw [hf_hom.totalDegree hf0]
        have hle : (l1_4 * l2_4).totalDegree ≤ 2 :=
          (MvPolynomial.totalDegree_mul _ _).trans (by
            have h1 : l1_4.totalDegree ≤ 1 := (isHomogeneous_mv_aeval l1 1 1 (linear3_hom a1 a2 a3) _
              fun i => by fin_cases i <;> exact (isHomogeneous_X k _).sub (isHomogeneous_X k 3)).totalDegree_le
            have h2 : l2_4.totalDegree ≤ 1 := (isHomogeneous_mv_aeval l2 1 1 (linear3_hom b1 b2 b3) _
              fun i => by fin_cases i <;> exact (isHomogeneous_X k _).sub (isHomogeneous_X k 3)).totalDegree_le
            omega)
        omega
    · intro x hx hne
      have hev1 : eval x l1_4 = eval ![x 0 - x 3, x 1 - x 3, x 2 - x 3] l1 := by
        dsimp only [l1_4]; rw [eval_mv_aeval_4]
        exact congrArg (fun v => eval v l1) (by funext i; match i with | 0 => simp | 1 => simp | 2 => simp)
      have hev2 : eval x l2_4 = eval ![x 0 - x 3, x 1 - x 3, x 2 - x 3] l2 := by
        dsimp only [l2_4]; rw [eval_mv_aeval_4]
        exact congrArg (fun v => eval v l2) (by funext i; match i with | 0 => simp | 1 => simp | 2 => simp)
      have hevC : eval x C0_4 = eval ![x 0 - x 3, x 1 - x 3, x 2 - x 3] C0 := by
        dsimp only [C0_4]; rw [eval_mv_aeval_4]
        exact congrArg (fun v => eval v C0) (by funext i; match i with | 0 => simp | 1 => simp | 2 => simp)
      rw [map_mul] at hne
      have h1ne : eval ![x 0 - x 3, x 1 - x 3, x 2 - x 3] l1 ≠ 0 := fun hz =>
        hne (by rw [hev1, hz, zero_mul])
      have h2ne : eval ![x 0 - x 3, x 1 - x 3, x 2 - x 3] l2 ≠ 0 := fun hz =>
        hne (by rw [hev2, hz, mul_zero])
      have hf_y : x 3 * eval ![x 0 - x 3, x 1 - x 3, x 2 - x 3] q2 +
          eval ![x 0 - x 3, x 1 - x 3, x 2 - x 3] q3 = 0 := by
        rw [← S2_f_shift c0 c1 c2 b (x 0 - x 3) (x 1 - x 3) (x 2 - x 3) (x 3)]
        exact (congrArg (fun v => eval v f) (by funext i; fin_cases i <;> simp)).trans hx
      have hrel := S2_c_rel_of_factor g e hg c0 c1 c2 b c a m1 m2 l1 l2
        (linear3_hom a1 a2 a3) (linear3_hom b1 b2 b3) hq2_eq hGeq hdeg_eq h2am
        (x 0 - x 3) (x 1 - x 3) (x 2 - x 3) (x 3) hf_y h1ne h2ne
      simp only [relP, map_sub, map_mul, map_pow, eval_C, hev1, hev2, hevC]
      have hvec : ![x 0 - x 3 + x 3, x 1 - x 3 + x 3, x 2 - x 3 + x 3, x 3] = x := by
        funext i; fin_cases i <;> simp
      rw [hvec] at hrel
      exact sub_eq_zero.mpr hrel
  have ha_pos : 1 ≤ a := by
    by_contra ha0; push Not at ha0
    have ha' : a = 0 := by omega
    subst ha'
    have hex_P : ∃ y0 y1 y2 : k, (y0 ≠ 0 ∨ y1 ≠ 0 ∨ y2 ≠ 0) ∧
        b1 * y0 + b2 * y1 + b3 * y2 = 0 ∧ eval ![y0, y1, y2] q3 = 0 := by
      obtain ⟨va, vb, hli_v, hvl_v, hwl_v⟩ := ker_basis_3 b1 b2 b3 hb_ne
      set v0 := va 0; set v1 := va 1; set v2 := va 2
      set w0 := vb 0; set w1 := vb 1; set w2 := vb 2
      have hvl : b1 * v0 + b2 * v1 + b3 * v2 = 0 := hvl_v
      have hwl : b1 * w0 + b2 * w1 + b3 * w2 = 0 := hwl_v
      have hli : ∀ u v : k, u * v0 + v * w0 = 0 ∧ u * v1 + v * w1 = 0 ∧ u * v2 + v * w2 = 0 →
          u = 0 ∧ v = 0 := fun u v ⟨h0, h1, h2⟩ => hli_v u v (by
        funext i; match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2)
      set Pq3 : Polynomial k := MvPolynomial.aeval
        ![Polynomial.C v0 * Polynomial.X + Polynomial.C w0,
          Polynomial.C v1 * Polynomial.X + Polynomial.C w1,
          Polynomial.C v2 * Polynomial.X + Polynomial.C w2] q3
      by_cases h0 : eval ![v0, v1, v2] q3 = 0
      · exact ⟨v0, v1, v2, by
          by_contra hz; push Not at hz; exact one_ne_zero (hli 1 0 ⟨by simp [hz.1], by simp [hz.2.1], by simp [hz.2.2]⟩).1,
          hvl, h0⟩
      · have hdeg : Pq3.degree ≠ 0 := by
          have hnd : Pq3.natDegree = 3 := by
            refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
            · refine (poly_natDegree_aeval_le q3 3 1 (q3S2_hom c0 c1 c2 b) _ fun i => ?_).trans (by simp)
              fin_cases i <;> exact (Polynomial.natDegree_add_le _ _).trans (max_le
                (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
            · have hlc : Pq3.coeff 3 = eval ![v0, v1, v2] q3 := by
                have hdl : Pq3.natDegree ≤ 3 :=
                  (poly_natDegree_aeval_le q3 3 1 (q3S2_hom c0 c1 c2 b) _ fun i => by
                    fin_cases i <;> exact (Polynomial.natDegree_add_le _ _).trans (max_le
                      (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))).trans (by simp)
                set Qrev : Polynomial k := MvPolynomial.aeval
                  ![Polynomial.C v0 + Polynomial.C w0 * Polynomial.X,
                    Polynomial.C v1 + Polynomial.C w1 * Polynomial.X,
                    Polynomial.C v2 + Polynomial.C w2 * Polynomial.X] q3
                have hQeq : Qrev = Polynomial.reflect 3 Pq3 := by
                  apply Polynomial.eq_of_infinite_eval_eq
                  refine infinite_ne_zero.mono fun t ht => ?_
                  change _ = _
                  have : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
                  have h1 := Polynomial.eval₂_reflect_mul_pow (RingHom.id k) t⁻¹ 3 Pq3 hdl
                  simp only [invOf_eq_inv, inv_inv, RingHom.id_apply, Polynomial.eval₂_id] at h1
                  have h3 : (Polynomial.reflect 3 Pq3).eval t = t ^ 3 * Pq3.eval t⁻¹ := by
                    rw [← h1, mul_left_comm, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
                  rw [h3, eval_poly_aeval_3, eval_poly_aeval_3,
                    ← eval_smul_hom_3 q3 3 (q3S2_hom c0 c1 c2 b) t]
                  exact congrArg (fun u => eval u q3) (by
                  funext i; match i with
                  | 0 => simp only [Matrix.cons_val_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]; rw [mul_add, mul_left_comm t _ t⁻¹, mul_inv_cancel₀ ht, mul_one]; ring
                  | 1 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]; (first | rw [mul_add, mul_left_comm t _ t⁻¹, mul_inv_cancel₀ ht, mul_one]; ring | rw [mul_left_comm t _ t⁻¹, mul_inv_cancel₀ ht, mul_one] | ring)
                  | 2 => simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]; (first | rw [mul_add, mul_left_comm t _ t⁻¹, mul_inv_cancel₀ ht, mul_one]; ring | rw [mul_left_comm t _ t⁻¹, mul_inv_cancel₀ ht, mul_one] | ring))
                have := congrArg (Polynomial.coeff · 0) hQeq
                rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect,
                  Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero, eval_poly_aeval_3] at this
                rw [← this]; exact congrArg (fun u => eval u q3) (by funext i; fin_cases i <;> simp)
              rwa [hlc]
          rw [Polynomial.degree_eq_natDegree (fun hz => by rw [hz, Polynomial.natDegree_zero] at hnd; omega), hnd]
          norm_num
        obtain ⟨u, hu⟩ := IsAlgClosed.exists_root Pq3 hdeg
        rw [Polynomial.IsRoot.def, eval_poly_aeval_3] at hu
        exact ⟨v0 * u + w0, v1 * u + w1, v2 * u + w2, by
          by_contra hz; push Not at hz; exact one_ne_zero (hli u 1 ⟨by linear_combination hz.1, by linear_combination hz.2.1, by linear_combination hz.2.2⟩).2,
          by linear_combination u * hvl + hwl,
          (congrArg (fun u' => eval u' q3) (by funext i; fin_cases i <;> simp)).trans hu⟩
    obtain ⟨y0, y1, y2, hy_ne, hl2_0, hq3_0⟩ := hex_P
    obtain ⟨y3, hx_ne, hx_notC⟩ := exists_y3_not_onC y0 y1 y2 hy_ne
    have hf_x : eval ![y0 + y3, y1 + y3, y2 + y3, y3] f = 0 := by
      rw [S2_f_shift c0 c1 c2 b y0 y1 y2 y3, show q2S2 c0 c1 c2 b = _ from hq2_eq]
      simp only [l2, map_mul, map_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [hl2_0, hq3_0]; ring
    have hrel0 := hrel_all ![y0 + y3, y1 + y3, y2 + y3, y3] hf_x
    have hl2_x : eval ![y0 + y3, y1 + y3, y2 + y3, y3] l2_4 = 0 := by simp [l2_4, l2, hl2_0]
    simp [relP, hl2_x, zero_pow (by omega : e - 0 ≠ 0), zero_pow (by omega : e ≠ 0)] at hrel0
    exact hx_notC ((hfg _ hx_ne).mp ⟨hf_x, hrel0⟩)
  refine ⟨c, a, hc_ne, ha_pos, h2a_le, fun y0 y1 y2 y3 hf_y => ?_⟩
  have hf_x : eval ![y0 + y3, y1 + y3, y2 + y3, y3] f = 0 := by
    rw [S2_f_shift]; exact hf_y
  have hrel0 := hrel_all ![y0 + y3, y1 + y3, y2 + y3, y3] hf_x
  simp only [relP, map_sub, map_mul, map_pow, eval_C] at hrel0
  have hev1 : eval ![y0 + y3, y1 + y3, y2 + y3, y3] l1_4 = a1 * y0 + a2 * y1 + a3 * y2 := by
    simp [l1_4, l1]
  have hev2 : eval ![y0 + y3, y1 + y3, y2 + y3, y3] l2_4 = b1 * y0 + b2 * y1 + b3 * y2 := by
    simp [l2_4, l2]
  have hevC : eval ![y0 + y3, y1 + y3, y2 + y3, y3] C0_4 = eval ![y0, y1, y2] C0 := by
    simp [C0_4, C0, C0S2]
  rw [hev1, hev2, hevC] at hrel0
  exact sub_eq_zero.mp hrel0


set_option maxHeartbeats 400000 in
/-- The unique sporadic cubic (`B = 27 + 15s, d = 18 + 9s, s^2 = 3`),
    transformed to `v*(u*Y + v*W) - u^3` and killed in 3 steps! -/
theorem case3_S2_c2_sporadic {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 3 ≤ e) (hg : g.IsHomogeneous e) (hg0 : g ≠ 0)
    (s : k) (hs2 : s ^ 2 = 3)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp (1 + s) (10 + 5 * s) (35 + 20 * s) (-19 - 11 * s) * Qp k +
        Ap k + C (25 + 15 * s) * Bp k + C (1 + (25 + 15 * s)) * Dp k) = 0 ∧
        eval x g = 0) ↔ OnMacaulayQuartic x))
    (a : ℕ) (ha_pos : 1 ≤ a) (h2a_le : 2 * a ≤ e) (c : k) (hc_ne : c ≠ 0)
    (hrel : ∀ y0 y1 y2 y3 : k,
      y3 * eval ![y0, y1, y2] (q2S2 (1 + s) (10 + 5 * s) (35 + 20 * s) (25 + 15 * s)) +
        eval ![y0, y1, y2] (q3S2 (1 + s) (10 + 5 * s) (35 + 20 * s) (25 + 15 * s)) = 0 →
      (y0 + (2 + s) * y1 - y2) ^ (2 * a) * eval ![y0 + y3, y1 + y3, y2 + y3, y3] g =
        c * eval ![y0, y1, y2] (C0S2 k) ^ a *
          (y0 + (2 + 2 * s) * y1 - (10 + 6 * s) * y2) ^ (e - a)) :
    False := by
  let toY : k → k → k → k → (Fin 4 → k) := fun u v W Y =>
    ![((6 * s + 18) * u + (3 - 2 * s) * v + (-4 * s - 12) * W) / 9,
      (-3 * s * u + 3 * s * W) / 9,
      ((3 - 2 * s) * v + (2 * s - 3) * W) / 9,
      (-3 * u + s * v + (3 - s) * W + Y) / 9]
  let toX : k → k → k → k → (Fin 4 → k) := fun u v W Y =>
    let y := toY u v W Y
    ![y 0 + y 3, y 1 + y 3, y 2 + y 3, y 3]
  have hs_ne : s ≠ 0 := fun hz => by rw [hz] at hs2; norm_num at hs2
  have hl1_eq : ∀ u v W Y : k,
      (toY u v W Y 0) + (2 + s) * (toY u v W Y 1) - (toY u v W Y 2) = u := by
    intro u v W Y; simp [toY]; field_simp
    linear_combination (3 * W - 3 * u) * hs2
  have hl2_eq : ∀ u v W Y : k,
      (toY u v W Y 0) + (2 + 2 * s) * (toY u v W Y 1) - (10 + 6 * s) * (toY u v W Y 2) = v := by
    intro u v W Y; simp [toY]; field_simp
    linear_combination (-6 * W - 6 * u + 12 * v) * hs2
  have hf_eq : ∀ u v W Y : k,
      v * (u * Y + v * W) - u ^ 3 = 0 →
      (toY u v W Y 3) * eval ![toY u v W Y 0, toY u v W Y 1, toY u v W Y 2]
        (q2S2 (1 + s) (10 + 5 * s) (35 + 20 * s) (25 + 15 * s)) +
        eval ![toY u v W Y 0, toY u v W Y 1, toY u v W Y 2]
        (q3S2 (1 + s) (10 + 5 * s) (35 + 20 * s) (25 + 15 * s)) = 0 := by
    intro u v W Y hfv
    have hmul : 3 * s * ((toY u v W Y 3) *
        eval ![toY u v W Y 0, toY u v W Y 1, toY u v W Y 2]
          (q2S2 (1 + s) (10 + 5 * s) (35 + 20 * s) (25 + 15 * s)) +
        eval ![toY u v W Y 0, toY u v W Y 1, toY u v W Y 2]
          (q3S2 (1 + s) (10 + 5 * s) (35 + 20 * s) (25 + 15 * s))) =
        v * (u * Y + v * W) - u ^ 3 := by
      simp only [toY, q2S2, q3S2, map_add, map_sub, map_mul, map_pow, eval_C, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      have hs3 : s ^ 3 = 3 * s := by linear_combination s * hs2
      have hs4 : s ^ 4 = 9 := by linear_combination (s ^ 2 + 3) * hs2
      have hs5 : s ^ 5 = 9 * s := by linear_combination s * hs4
      ring_nf; simp only [hs5, hs4, hs3, hs2]; ring
    rw [hfv] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hs_ne)
  have hC0_eq : ∀ u v W Y : k,
      9 * eval ![toY u v W Y 0, toY u v W Y 1, toY u v W Y 2] (C0S2 k) =
        s * v * W ^ 2 - 3 * s * u * v * W - s * u ^ 3 +
          (4 * s - 3) * u ^ 2 * v + (3 - s) * u ^ 2 * W := by
    intro u v W Y
    simp only [toY, C0S2, map_sub, map_add, map_mul, map_pow, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    have hs3 : s ^ 3 = 3 * s := by linear_combination s * hs2
    ring_nf; simp only [hs3, hs2]; ring
  have hg_M : eval (toX 0 0 1 (-1)) g ≠ 0 := by
    intro h0
    have hne : toX 0 0 1 (-1) ≠ 0 := by
      intro hz
      have e3 := congrFun hz 3; simp [toX, toY] at e3
      have : s = 2 := by linear_combination -e3
      rw [this] at hs2; norm_num at hs2
    have hf0 : eval (toX 0 0 1 (-1))
        (Lp (1 + s) (10 + 5 * s) (35 + 20 * s) (-19 - 11 * s) * Qp k +
          Ap k + C (25 + 15 * s) * Bp k + C (1 + (25 + 15 * s)) * Dp k) = 0 := by
      have := hf_eq 0 0 1 (-1) (by ring)
      have hsh := S2_f_shift (1 + s) (10 + 5 * s) (35 + 20 * s) (25 + 15 * s)
        (toY 0 0 1 (-1) 0) (toY 0 0 1 (-1) 1) (toY 0 0 1 (-1) 2) (toY 0 0 1 (-1) 3)
      have hc3 : (-19 - 11 * s : k) = (25 + 15 * s) + 2 - (1 + s) - (10 + 5 * s) - (35 + 20 * s) := by ring
      rw [hc3]
      exact hsh.trans this
    have hon := (hfg _ hne).mp ⟨hf0, h0⟩
    have hQ := (onC_iff _ |>.mp hon).2.1
    simp only [toX, toY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hQ
    have hQv : ((-4 * s - 12 + (2 - s)) / 9) * ((2 - s) / 9) -
        ((3 * s + (2 - s)) / 9) * ((2 * s - 3 + (2 - s)) / 9) = -1 / 9 := by
      field_simp; linear_combination 3 * hs2
    have hQv0 : ((-4 * s - 12 + (2 - s)) / 9) * ((2 - s) / 9) -
        ((3 * s + (2 - s)) / 9) * ((2 * s - 3 + (2 - s)) / 9) = 0 := by
      have h00 : ((-4 * s - 12 + (2 - s)) / 9) * ((2 - s) / 9) -
          ((3 * s + (2 - s)) / 9) * ((2 * s - 3 + (2 - s)) / 9) = 0 := by
        linear_combination hQ
      exact h00
    rw [hQv] at hQv0; norm_num at hQv0
  let φ1 : Fin 4 → Polynomial k :=
    ![Polynomial.C ((5 * s + 19) / 9) * Polynomial.X ^ 2 + Polynomial.C ((-5 * s - 10) / 9),
      Polynomial.C ((-2 * s - 2) / 9) * Polynomial.X ^ 2 + Polynomial.C ((2 * s + 2) / 9),
      Polynomial.C ((-s + 1) / 9) * Polynomial.X ^ 2 + Polynomial.C ((s - 1) / 9),
      Polynomial.C ((s - 2) / 9) * Polynomial.X ^ 2 + Polynomial.C ((2 - s) / 9)]
  have hφ1_ev : ∀ t : k, (fun i => (φ1 i).eval t) = toX (t ^ 2) (t ^ 2) 1 (t ^ 2 - 1) := by
    intro t; funext i; match i with
    | 0 => change (Polynomial.C ((5 * s + 19) / 9) * Polynomial.X ^ 2 + Polynomial.C ((-5 * s - 10) / 9)).eval t = _; dsimp only [toX, toY]; simp; ring
    | 1 => change (Polynomial.C ((-2 * s - 2) / 9) * Polynomial.X ^ 2 + Polynomial.C ((2 * s + 2) / 9)).eval t = _; dsimp only [toX, toY]; simp; ring
    | 2 => change (Polynomial.C ((-s + 1) / 9) * Polynomial.X ^ 2 + Polynomial.C ((s - 1) / 9)).eval t = _; dsimp only [toX, toY]; simp; ring
    | 3 => change (Polynomial.C ((s - 2) / 9) * Polynomial.X ^ 2 + Polynomial.C ((2 - s) / 9)).eval t = _; dsimp only [toX, toY]; simp; ring
  set P1 : Polynomial k := MvPolynomial.aeval φ1 g
  set Q1 : Polynomial k := Polynomial.C s + Polynomial.C (3 - 4 * s) * Polynomial.X ^ 2 +
    Polynomial.C (3 * s - 3) * Polynomial.X ^ 4
  have hpoly1 : Polynomial.X ^ (4 * a) * P1 =
      Polynomial.X ^ (2 * e) * (Polynomial.C (c * (9⁻¹ : k) ^ a) * Q1 ^ a) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine infinite_ne_zero.mono fun t ht => ?_
    simp only [Set.mem_setOf_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    dsimp only [P1]
    simp only [eval_poly_aeval_4, hφ1_ev]
    have hr := hrel (toY (t ^ 2) (t ^ 2) 1 (t ^ 2 - 1) 0) (toY (t ^ 2) (t ^ 2) 1 (t ^ 2 - 1) 1)
      (toY (t ^ 2) (t ^ 2) 1 (t ^ 2 - 1) 2) (toY (t ^ 2) (t ^ 2) 1 (t ^ 2 - 1) 3)
      (hf_eq _ _ _ _ (by ring))
    rw [hl1_eq, hl2_eq] at hr
    have hC0v : eval ![toY (t ^ 2) (t ^ 2) 1 (t ^ 2 - 1) 0,
        toY (t ^ 2) (t ^ 2) 1 (t ^ 2 - 1) 1,
        toY (t ^ 2) (t ^ 2) 1 (t ^ 2 - 1) 2] (C0S2 k) = 9⁻¹ * t ^ 2 * Q1.eval t := by
      have h0 := hC0_eq (t ^ 2) (t ^ 2) 1 (t ^ 2 - 1)
      have hQ1t : s * t ^ 2 * 1 ^ 2 - 3 * s * t ^ 2 * t ^ 2 * 1 - s * (t ^ 2) ^ 3 +
          (4 * s - 3) * (t ^ 2) ^ 2 * t ^ 2 + (3 - s) * (t ^ 2) ^ 2 * 1 = t ^ 2 * Q1.eval t := by
        simp [Q1]; ring
      rw [hQ1t] at h0
      exact mul_left_cancel₀ (by norm_num : (9 : k) ≠ 0) (by rw [h0]; ring)
    rw [hC0v] at hr
    have hLHS : (t ^ 2) ^ (2 * a) * eval (toX (t ^ 2) (t ^ 2) 1 (t ^ 2 - 1)) g =
        t ^ (4 * a) * eval (toX (t ^ 2) (t ^ 2) 1 (t ^ 2 - 1)) g := by ring
    change t ^ (4 * a) * eval (toX (t ^ 2) (t ^ 2) 1 (t ^ 2 - 1)) g = _
    rw [← hLHS, hr]
    simp only [mul_pow, ← pow_mul]
    rw [show c * (9⁻¹ ^ a * t ^ (2 * a) * Q1.eval t ^ a) * t ^ (2 * (e - a)) =
      c * 9⁻¹ ^ a * Q1.eval t ^ a * (t ^ (2 * a) * t ^ (2 * (e - a))) by ring,
      ← pow_add, show 2 * a + 2 * (e - a) = 2 * e by omega]; ring
  have h4a_eq : 4 * a = 2 * e := by
    refine eq_of_X_pow_mul_eq_eval_zero hpoly1 ?_ ?_
    · rw [eval_poly_aeval_4, hφ1_ev]; simpa using hg_M
    · simp [Q1, hc_ne, hs_ne]
  have he_eq : e = 2 * a := by omega
  have hg_lam : ∀ lam : k, eval (toX 0 1 0 lam) g =
      c * (9⁻¹ : k) ^ a * (s * lam ^ 2 + 3 * s * lam + 4 * s - 3) ^ a := by
    intro lam
    let φ2 : Fin 4 → Polynomial k :=
      ![Polynomial.C ((-5 * s - 9) / 9) * Polynomial.X ^ 3 +
          Polynomial.C ((5 * lam * s + 9 * lam + 6 * s + 15) / 9) * Polynomial.X +
          Polynomial.C ((lam - s + 3) / 9),
        Polynomial.C ((2 * s + 3) / 9) * Polynomial.X ^ 3 +
          Polynomial.C ((-2 * lam * s - 3 * lam - 3 * s - 3) / 9) * Polynomial.X +
          Polynomial.C ((lam + s) / 9),
        Polynomial.C (s / 9) * Polynomial.X ^ 3 +
          Polynomial.C ((-lam * s - 3) / 9) * Polynomial.X +
          Polynomial.C ((lam - s + 3) / 9),
        Polynomial.C ((3 - s) / 9) * Polynomial.X ^ 3 +
          Polynomial.C ((lam * s - 3 * lam - 3) / 9) * Polynomial.X +
          Polynomial.C ((lam + s) / 9)]
    have hφ2_ev : ∀ t : k, (fun i => (φ2 i).eval t) = toX t 1 (t ^ 3 - t * lam) lam := by
      intro t; funext i; match i with
      | 0 => change (Polynomial.C ((-5 * s - 9) / 9) * Polynomial.X ^ 3 + Polynomial.C ((5 * lam * s + 9 * lam + 6 * s + 15) / 9) * Polynomial.X + Polynomial.C ((lam - s + 3) / 9)).eval t = _; dsimp only [toX, toY]; simp; ring
      | 1 => change (Polynomial.C ((2 * s + 3) / 9) * Polynomial.X ^ 3 + Polynomial.C ((-2 * lam * s - 3 * lam - 3 * s - 3) / 9) * Polynomial.X + Polynomial.C ((lam + s) / 9)).eval t = _; dsimp only [toX, toY]; simp; ring
      | 2 => change (Polynomial.C (s / 9) * Polynomial.X ^ 3 + Polynomial.C ((-lam * s - 3) / 9) * Polynomial.X + Polynomial.C ((lam - s + 3) / 9)).eval t = _; dsimp only [toX, toY]; simp; ring
      | 3 => change (Polynomial.C ((3 - s) / 9) * Polynomial.X ^ 3 + Polynomial.C ((lam * s - 3 * lam - 3) / 9) * Polynomial.X + Polynomial.C ((lam + s) / 9)).eval t = _; dsimp only [toX, toY]; simp; ring
    set Q2 : Polynomial k :=
      Polynomial.C (s * lam ^ 2 + 3 * s * lam + 4 * s - 3) +
      Polynomial.C (lam * s - 3 * lam - s) * Polynomial.X +
      Polynomial.C (-2 * lam * s - 3 * s) * Polynomial.X ^ 2 +
      Polynomial.C (3 - s) * Polynomial.X ^ 3 +
      Polynomial.C s * Polynomial.X ^ 4
    have hpoly2 : Polynomial.X ^ (2 * a) * MvPolynomial.aeval φ2 g =
        Polynomial.X ^ (2 * a) * (Polynomial.C (c * (9⁻¹ : k) ^ a) * Q2 ^ a) := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine Set.infinite_univ.mono fun t _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        eval_poly_aeval_4, hφ2_ev]
      have hr := hrel (toY t 1 (t ^ 3 - t * lam) lam 0) (toY t 1 (t ^ 3 - t * lam) lam 1)
        (toY t 1 (t ^ 3 - t * lam) lam 2) (toY t 1 (t ^ 3 - t * lam) lam 3)
        (hf_eq _ _ _ _ (by ring))
      rw [hl1_eq, hl2_eq, he_eq, show 2 * a - a = a by omega] at hr
      have hC0v : eval ![toY t 1 (t ^ 3 - t * lam) lam 0,
          toY t 1 (t ^ 3 - t * lam) lam 1,
          toY t 1 (t ^ 3 - t * lam) lam 2] (C0S2 k) = 9⁻¹ * t ^ 2 * Q2.eval t := by
        have h0 := hC0_eq t 1 (t ^ 3 - t * lam) lam
        have hQ2t : s * 1 * (t ^ 3 - t * lam) ^ 2 -
            3 * s * t * 1 * (t ^ 3 - t * lam) - s * t ^ 3 +
            (4 * s - 3) * t ^ 2 * 1 + (3 - s) * t ^ 2 * (t ^ 3 - t * lam) = t ^ 2 * Q2.eval t := by
          simp [Q2]; ring
        rw [hQ2t] at h0
        exact mul_left_cancel₀ (by norm_num : (9 : k) ≠ 0) (by rw [h0]; ring)
      rw [hC0v] at hr
      change t ^ (2 * a) * eval (toX t 1 (t ^ 3 - t * lam) lam) g = _
      have hr' : t ^ (2 * a) * eval (toX t 1 (t ^ 3 - t * lam) lam) g =
          c * (9⁻¹ * t ^ 2 * Q2.eval t) ^ a * 1 ^ a := hr
      rw [hr']
      simp only [mul_pow, ← pow_mul]; ring
    have hcancel := mul_left_cancel₀ (pow_ne_zero (2 * a) Polynomial.X_ne_zero) hpoly2
    have hev0 := congrArg (Polynomial.eval 0) hcancel
    rw [eval_poly_aeval_4, hφ2_ev] at hev0
    simpa [Q2] using hev0
  set Pg_lam : Polynomial k :=
    MvPolynomial.aeval
      ![Polynomial.C ((3 - 2 * s + s) / 9) + Polynomial.C (9⁻¹ : k) * Polynomial.X,
        Polynomial.C (s / 9) + Polynomial.C (9⁻¹ : k) * Polynomial.X,
        Polynomial.C ((3 - 2 * s + s) / 9) + Polynomial.C (9⁻¹ : k) * Polynomial.X,
        Polynomial.C (s / 9) + Polynomial.C (9⁻¹ : k) * Polynomial.X] g
  set Qlam : Polynomial k :=
    Polynomial.C s * Polynomial.X ^ 2 + Polynomial.C (3 * s) * Polynomial.X + Polynomial.C (4 * s - 3)
  have hlam_eq : Pg_lam = Polynomial.C (c * (9⁻¹ : k) ^ a) * Qlam ^ a := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_univ.mono fun lam _ => ?_
    change Pg_lam.eval lam = (Polynomial.C (c * (9⁻¹ : k) ^ a) * Qlam ^ a).eval lam
    dsimp only [Pg_lam]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, eval_poly_aeval_4]
    have hvec : (fun i =>
        (![Polynomial.C ((3 - 2 * s + s) / 9) + Polynomial.C (9⁻¹ : k) * Polynomial.X,
           Polynomial.C (s / 9) + Polynomial.C (9⁻¹ : k) * Polynomial.X,
           Polynomial.C ((3 - 2 * s + s) / 9) + Polynomial.C (9⁻¹ : k) * Polynomial.X,
           Polynomial.C (s / 9) + Polynomial.C (9⁻¹ : k) * Polynomial.X] :
          Fin 4 → Polynomial k) i |>.eval lam) = toX 0 1 0 lam := by
      funext i; fin_cases i <;> simp [toX, toY] <;> ring
    rw [hvec, hg_lam lam]
    simp only [Qlam, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    congr 2; ring
  have hdeg_le : Pg_lam.natDegree ≤ e :=
    (poly_natDegree_aeval_le g e 1 hg _ fun i => by
      fin_cases i <;> exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        (Polynomial.natDegree_mul_le.trans (by simp)))).trans (by simp)
  have hrev_eq : MvPolynomial.aeval
      ![Polynomial.C ((3 - 2 * s + s) / 9) * Polynomial.X + Polynomial.C (9⁻¹ : k),
        Polynomial.C (s / 9) * Polynomial.X + Polynomial.C (9⁻¹ : k),
        Polynomial.C ((3 - 2 * s + s) / 9) * Polynomial.X + Polynomial.C (9⁻¹ : k),
        Polynomial.C (s / 9) * Polynomial.X + Polynomial.C (9⁻¹ : k)] g =
      Polynomial.reflect e Pg_lam := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine infinite_ne_zero.mono fun t ht => ?_
    change _ = _
    have : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
    have h1 := Polynomial.eval₂_reflect_mul_pow (RingHom.id k) t⁻¹ e Pg_lam hdeg_le
    simp only [invOf_eq_inv, inv_inv, RingHom.id_apply, Polynomial.eval₂_id] at h1
    have h3 : (Polynomial.reflect e Pg_lam).eval t = t ^ e * Pg_lam.eval t⁻¹ := by
      rw [← h1, mul_left_comm, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
    rw [h3, eval_poly_aeval_4, eval_poly_aeval_4, ← eval_smul_hom g e hg t]
    exact congrArg (fun v => eval v g) (by
      funext i; match i with
      | 0 => change (Polynomial.C ((3 - 2 * s + s) / 9) * Polynomial.X + Polynomial.C (9⁻¹ : k)).eval t = _; simp [toX, toY]; rw [mul_add, mul_left_comm t (9⁻¹ : k) t⁻¹, mul_inv_cancel₀ ht, mul_one]; ring
      | 1 => change (Polynomial.C (s / 9) * Polynomial.X + Polynomial.C (9⁻¹ : k)).eval t = _; simp [toX, toY]; rw [mul_add, mul_left_comm t (9⁻¹ : k) t⁻¹, mul_inv_cancel₀ ht, mul_one]; ring
      | 2 => change (Polynomial.C ((3 - 2 * s + s) / 9) * Polynomial.X + Polynomial.C (9⁻¹ : k)).eval t = _; simp [toX, toY]; rw [mul_add, mul_left_comm t (9⁻¹ : k) t⁻¹, mul_inv_cancel₀ ht, mul_one]; ring
      | 3 => change (Polynomial.C (s / 9) * Polynomial.X + Polynomial.C (9⁻¹ : k)).eval t = _; simp [toX, toY]; rw [mul_add, mul_left_comm t (9⁻¹ : k) t⁻¹, mul_inv_cancel₀ ht, mul_one]; ring)
  have hcoeff_e : Pg_lam.coeff e = 0 := by
    have := congrArg (Polynomial.coeff · 0) hrev_eq
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect,
      Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero, eval_poly_aeval_4] at this
    rw [← this]
    have hP1 : OnMacaulayQuartic (fun i =>
        (![Polynomial.C ((3 - 2 * s + s) / 9) * Polynomial.X + Polynomial.C (9⁻¹ : k),
           Polynomial.C (s / 9) * Polynomial.X + Polynomial.C (9⁻¹ : k),
           Polynomial.C ((3 - 2 * s + s) / 9) * Polynomial.X + Polynomial.C (9⁻¹ : k),
           Polynomial.C (s / 9) * Polynomial.X + Polynomial.C (9⁻¹ : k)] :
          Fin 4 → Polynomial k) i |>.eval 0) :=
      ⟨1, 1, 9⁻¹, Or.inl one_ne_zero, by norm_num, by funext i; fin_cases i <;> simp⟩
    exact ((hfg _ (on_ne_zero hP1)).mpr hP1).2
  have hQlam_lc : (Polynomial.C (c * (9⁻¹ : k) ^ a) * Qlam ^ a).coeff (2 * a) =
      c * (9⁻¹ : k) ^ a * s ^ a := by
    have hQ_nd : Qlam.natDegree = 2 := by
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by
        simp [Qlam, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C, hs_ne]))
      dsimp only [Qlam]; compute_degree!
    have hQ_lc : Qlam.leadingCoeff = s := by
      rw [Polynomial.leadingCoeff, hQ_nd]
      simp only [Qlam, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C, if_true, if_false, add_zero, zero_add, Nat.reduceEqDiff,
        OfNat.ofNat_ne_zero]
    have hpow_nd : (Qlam ^ a).natDegree = 2 * a := by
      rw [Polynomial.natDegree_pow, hQ_nd]; ring
    have hpow_lc : (Qlam ^ a).leadingCoeff = s ^ a := by
      rw [Polynomial.leadingCoeff_pow, hQ_lc]
    rw [Polynomial.coeff_C_mul, ← hpow_nd, ← Polynomial.leadingCoeff, hpow_lc]
  rw [hlam_eq, he_eq, hQlam_lc] at hcoeff_e
  exact mul_ne_zero (mul_ne_zero hc_ne (pow_ne_zero a (by norm_num))) (pow_ne_zero a hs_ne) hcoeff_e

/-- `S2.c1`: `b = -2`, `S = c0 + c2 ≠ 0`, `c3 = -c0 - c1 - c2`. -/
theorem case3_S2_c1 {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 3 ≤ e) (hg : g.IsHomogeneous e) (hg0 : g ≠ 0)
    (c0 c1 c2 : k) (hS : c0 + c2 ≠ 0)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 (-c0 - c1 - c2) * Qp k + Ap k + C (-2) * Bp k +
        C (1 + (-2)) * Dp k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x)) :
    False := by
  have hfg' : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 ((-2 : k) + 2 - c0 - c1 - c2) * Qp k + Ap k + C (-2) * Bp k +
        C (1 + (-2)) * Dp k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x) := by
    convert hfg using 4; ring_nf
  have hq2_eq : q2S2 c0 c1 c2 (-2) =
      (C (1 : k) * X 0 + C (-1 : k) * X 1 + C (-1 : k) * X 2) *
      (C (c0 - 1) * X 0 + C (c1 - 1) * X 1 + C (c2 + 1) * X 2) := by
    apply MvPolynomial.funext; intro y
    simp only [q2S2, map_add, map_sub, map_mul, map_pow, map_neg, map_one, eval_C, eval_X]
    ring
  have hwr : ((-2 : k) + 2) ^ 2 - ((-2 : k) + 2) * (c0 + c2) + (c0 + c2) ^ 2 ≠ 0 := by
    simpa using pow_ne_zero 2 hS
  obtain ⟨c, a, hc_ne, ha_pos, h2a_le, hrel⟩ := S2_c_setup g e he hg hg0 c0 c1 c2 (-2)
    1 (-1) (-1) (c0 - 1) (c1 - 1) (c2 + 1)
    (Or.inl one_ne_zero)
    (by
      by_contra hz; push Not at hz
      apply hS; linear_combination hz.1 + hz.2.2)
    (by ring)
    (by simpa using hS)
    hq2_eq hwr hfg'
  set p := c0 + c1
  set q := c0 + c2
  by_cases hsp : p = 5 ∧ q = -9
  ·
    have hc1_eq : c1 = 5 - c0 := by linear_combination hsp.1
    have hc2_eq : c2 = -9 - c0 := by linear_combination hsp.2
    set Qf : Polynomial k :=
      Polynomial.C (9 * (c0 + 2)) * Polynomial.X ^ 2 +
      Polynomial.C (3 * (2 * c0 ^ 2 - c0 - 4)) * Polynomial.X +
      Polynomial.C ((c0 - 1) ^ 3)
    have hdeg : Qf.degree ≠ 0 := by
      by_cases hc0 : c0 = -2
      · subst hc0
        have hnd : Qf.natDegree = 1 := by
          refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by
            simp only [Qf, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
            norm_num))
          dsimp only [Qf]; norm_num; compute_degree!
        rw [Polynomial.degree_eq_natDegree (fun hz => by rw [hz, Polynomial.natDegree_zero] at hnd; omega), hnd]
        norm_num
      · have hnd : Qf.natDegree = 2 := by
          refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by
            simp only [Qf, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
            norm_num; exact fun h => hc0 (by linear_combination h)))
          dsimp only [Qf]; compute_degree!
        rw [Polynomial.degree_eq_natDegree (fun hz => by rw [hz, Polynomial.natDegree_zero] at hnd; omega), hnd]
        norm_num
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_root Qf hdeg
    rw [Polynomial.IsRoot.def] at hu
    set y0 := 4 * u + c0 - 4
    set y1 := 3 * u + c0 - 1
    set y2 := u
    have hl1_ne : 1 * y0 + (-1) * y1 + (-1) * y2 ≠ 0 := by
      have : 1 * y0 + (-1) * y1 + (-1) * y2 = -3 := by simp [y0, y1, y2]; ring
      rw [this]; norm_num
    have hl2_0 : (c0 - 1) * y0 + (c1 - 1) * y1 + (c2 + 1) * y2 = 0 := by
      simp [y0, y1, y2, hc1_eq, hc2_eq]; ring
    have hq3_0 : eval ![y0, y1, y2] (q3S2 c0 c1 c2 (-2)) = 0 := by
      have : eval ![y0, y1, y2] (q3S2 c0 c1 c2 (-2)) = Qf.eval u := by
        simp only [q3S2, Qf, y0, y1, y2, hc1_eq, hc2_eq, map_add, map_sub, map_mul, map_pow,
          eval_C, eval_X, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [this, hu]
    have hy_ne : y0 ≠ 0 ∨ y1 ≠ 0 ∨ y2 ≠ 0 := by
      by_contra hz; push Not at hz
      apply hl1_ne; simp [hz.1, hz.2.1, hz.2.2]
    obtain ⟨y3, hx_ne, hx_notC⟩ := exists_y3_not_onC y0 y1 y2 hy_ne
    have hf_y : y3 * eval ![y0, y1, y2] (q2S2 c0 c1 c2 (-2)) +
        eval ![y0, y1, y2] (q3S2 c0 c1 c2 (-2)) = 0 := by
      rw [show q2S2 c0 c1 c2 (-2) = _ from hq2_eq]
      simp only [map_mul, map_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hl2_0, mul_zero, zero_mul, add_zero, hq3_0]
    have hr := hrel y0 y1 y2 y3 hf_y
    simp only [hl2_0, zero_pow (by omega : e - a ≠ 0), mul_zero] at hr
    have hg0_x : eval ![y0 + y3, y1 + y3, y2 + y3, y3] g = 0 :=
      (mul_eq_zero.mp hr).resolve_left (pow_ne_zero (2 * a) hl1_ne)
    have hf_x : eval ![y0 + y3, y1 + y3, y2 + y3, y3]
        (Lp c0 c1 c2 ((-2 : k) + 2 - c0 - c1 - c2) * Qp k + Ap k + C (-2) * Bp k +
          C (1 + (-2)) * Dp k) = 0 := by
      rw [S2_f_shift]; exact hf_y
    exact hx_notC ((hfg' _ hx_ne).mp ⟨hf_x, hg0_x⟩)
  ·
    set Ql : Polynomial k :=
      Polynomial.X ^ 2 - Polynomial.C (p + 1) * Polynomial.X - Polynomial.C q
    have hQl_deg : Ql.natDegree = 2 := by
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by
        simp only [Ql, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; norm_num))
      dsimp only [Ql]; compute_degree!
    have hex_u : ∃ u : k, Ql.eval u = 0 ∧ u ≠ 3 ∧ (p - 2) * u + q ≠ 0 := by
      by_contra hall; push Not at hall
      have hbad : ∀ u : k, Ql.eval u = 0 → u = 3 ∨ (p - 2) * u + q = 0 := by
        intro u hu; by_contra hn; push Not at hn; exact hn.2 (hall u hu hn.1)
      have hQl_ne : Ql ≠ 0 := fun hz => by rw [hz, Polynomial.natDegree_zero] at hQl_deg; omega
      have hcard := IsAlgClosed.card_roots_eq_natDegree (p := Ql)
      rw [hQl_deg] at hcard
      obtain ⟨r1, r2, hroots⟩ := Multiset.card_eq_two.mp hcard
      have hfac : Ql = (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) := by
        have hsp := (IsAlgClosed.splits Ql).eq_prod_roots
        rw [hroots] at hsp
        have hlc : Ql.leadingCoeff = 1 := by
          rw [Polynomial.leadingCoeff, hQl_deg]
          simp only [Ql, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; norm_num
        simpa [hlc] using hsp
      have hq_eq : r1 * r2 = -q := by
        have := congrArg (Polynomial.eval 0) hfac
        simp [Ql] at this; linear_combination -this
      have hp_eq : r1 + r2 = p + 1 := by
        have := congrArg (Polynomial.eval 1) hfac
        simp [Ql] at this; linear_combination this + hq_eq
      have hr1 := hbad r1 (by rw [hfac]; simp)
      have hr2 := hbad r2 (by rw [hfac]; simp)
      have hp2_ne : p - 2 ≠ 0 := by
        intro hp2
        have h1 : r1 = 3 := hr1.resolve_right (by simpa [hp2] using hS)
        have h2 : r2 = 3 := hr2.resolve_right (by simpa [hp2] using hS)
        subst h1; subst h2; rw [show p = 2 by linear_combination hp2] at hp_eq; norm_num at hp_eq
      have hlin_kill : ∀ r : k, (p - 2) * r + q = 0 → r = -q / (p - 2) := by
        intro r hr; field_simp; linear_combination hr
      rcases hr1 with rfl | h1
      · rcases hr2 with rfl | h2
        · exact hsp ⟨by linear_combination -hp_eq, by linear_combination hq_eq⟩
        · have hr2_eq := hlin_kill r2 h2
          have h1' : (p - 2) * r2 = -q := by linear_combination h2
          have : 3 * r2 = -q := by linear_combination hq_eq
          have hq0 : q ≠ 0 := hS
          have hp5 : p = 5 := by
            have : (p - 5) * r2 = 0 := by linear_combination h1' - this
            have hr2_ne : r2 ≠ 0 := fun hz => hq0 (by rw [hz] at h2; simpa using h2)
            linear_combination (mul_eq_zero.mp this).resolve_right hr2_ne
          have hq9 : q = -9 := by rw [hp5] at hp_eq; linear_combination -hp_eq * 3 + hq_eq
          exact hsp ⟨hp5, hq9⟩
      · rcases hr2 with rfl | h2
        · have h1' : (p - 2) * r1 = -q := by linear_combination h1
          have : 3 * r1 = -q := by linear_combination hq_eq
          have hr1_ne : r1 ≠ 0 := fun hz => hS (by rw [hz] at h1; simpa using h1)
          have hp5 : p = 5 := by
            have : (p - 5) * r1 = 0 := by linear_combination h1' - this
            linear_combination (mul_eq_zero.mp this).resolve_right hr1_ne
          have hq9 : q = -9 := by rw [hp5] at hp_eq; linear_combination -hp_eq * 3 + hq_eq
          exact hsp ⟨hp5, hq9⟩
        · have hr1_eq := hlin_kill r1 h1
          have hr2_eq := hlin_kill r2 h2
          have h1' : r1 = r2 := hr1_eq.trans hr2_eq.symm
          subst h1'
          have hsq : r1 ^ 2 = -q := by linear_combination hq_eq
          have hmul : (p - 2) * r1 = -q := by linear_combination h1
          have hr1_ne : r1 ≠ 0 := fun hz => hS (by rw [hz] at h1; simpa using h1)
          have hp2_r1 : r1 = p - 2 :=
            mul_left_cancel₀ hr1_ne (by linear_combination hsq - hmul)
          have hp5 : p = 5 := by linear_combination hp_eq - 2 * hp2_r1
          have hq9 : q = -9 := by rw [hp5] at hp2_r1; rw [hp2_r1] at hsq; linear_combination hsq
          exact hsp ⟨hp5, hq9⟩
    obtain ⟨u, hu_Ql, hu_ne3, hu_l2⟩ := hex_u
    have hu_ne0 : u ≠ 0 := fun hz => hS (by rw [hz] at hu_Ql; simp [Ql, q] at hu_Ql; linear_combination -hu_Ql)
    set y0 := u + 1; set y1 := u; set y2 := (1 : k)
    have hl1_0 : 1 * y0 + (-1) * y1 + (-1) * y2 = 0 := by simp [y0, y1, y2]
    have hq3_0 : eval ![y0, y1, y2] (q3S2 c0 c1 c2 (-2)) = 0 := by
      have : eval ![y0, y1, y2] (q3S2 c0 c1 c2 (-2)) = u * Ql.eval u := by
        simp only [q3S2, Ql, y0, y1, y2, p, q, map_add, map_sub, map_mul, map_pow, eval_C, eval_X,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      rw [this, hu_Ql, mul_zero]
    have hC0_ne : eval ![y0, y1, y2] (C0S2 k) ≠ 0 := by
      have : eval ![y0, y1, y2] (C0S2 k) = u ^ 2 * (u - 3) := by
        simp only [C0S2, y0, y1, y2, map_sub, map_add, map_mul, map_pow, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [this]; exact mul_ne_zero (pow_ne_zero 2 hu_ne0) (sub_ne_zero.mpr hu_ne3)
    have hl2_ne : (c0 - 1) * y0 + (c1 - 1) * y1 + (c2 + 1) * y2 ≠ 0 := by
      have : (c0 - 1) * y0 + (c1 - 1) * y1 + (c2 + 1) * y2 = (p - 2) * u + q := by
        simp [y0, y1, y2, p, q]; ring
      rwa [this]
    have hf_y : (0 : k) * eval ![y0, y1, y2] (q2S2 c0 c1 c2 (-2)) +
        eval ![y0, y1, y2] (q3S2 c0 c1 c2 (-2)) = 0 := by simp [hq3_0]
    have hr := hrel y0 y1 y2 0 hf_y
    rw [show (1 : k) * y0 + (-1) * y1 + (-1) * y2 = 0 from hl1_0,
      zero_pow (by omega : 2 * a ≠ 0), zero_mul] at hr
    exact mul_ne_zero (mul_ne_zero hc_ne (pow_ne_zero a hC0_ne))
      (pow_ne_zero (e - a) hl2_ne) hr.symm

/-- Zero-division polynomial identity for `case3_S2_c2`. -/
theorem case3_S2_c2_Pw_id (B c0 d w : k) :
    let S := 2 * B - d
    let c1n := 9 * B * c0 - 9 * B - 3 * c0 * d + d ^ 2 + 6 * d
    let U0z := -3 * d * (w + 3 * B - d)
    let U2 := 3 * (c0 - 1) * (-(w + 3 * B - d) - d) + d ^ 2
    let U0 := U0z + U2
    let U1 := 3 * d ^ 2
    let c3p := 9 * (c0 - 1) * (B * c0 - B + d)
    let c2p := -3 * (-27 * B ^ 2 * c0 ^ 2 + 54 * B ^ 2 * c0 - 27 * B ^ 2 +
      9 * B * c0 ^ 2 * d + 2 * B * c0 * d ^ 2 - 45 * B * c0 * d - 2 * B * d ^ 2 +
      36 * B * d + 9 * c0 * d ^ 2 + d ^ 3 - 9 * d ^ 2)
    let c1p := 243 * B ^ 3 * c0 ^ 2 - 486 * B ^ 3 * c0 + 243 * B ^ 3 -
      162 * B ^ 2 * c0 ^ 2 * d - 36 * B ^ 2 * c0 * d ^ 2 + 567 * B ^ 2 * c0 * d +
      36 * B ^ 2 * d ^ 2 - 405 * B ^ 2 * d + 27 * B * c0 ^ 2 * d ^ 2 +
      18 * B * c0 * d ^ 3 - 216 * B * c0 * d ^ 2 + B * d ^ 4 - 36 * B * d ^ 3 +
      189 * B * d ^ 2 + 27 * c0 * d ^ 3 + 9 * d ^ 4 - 27 * d ^ 3
    let c0p := 3 * B * (9 * B * c0 - 9 * B - d ^ 2 + 9 * d) *
      (9 * B ^ 2 * c0 - 9 * B ^ 2 - 9 * B * c0 * d - B * d ^ 2 + 9 * B * d +
        3 * c0 * d ^ 2 + d ^ 3 - 3 * d ^ 2)
    9 * d ^ 2 * (c0p + c1p * w + c2p * w ^ 2 + c3p * w ^ 3) =
      3 * d * (U1 ^ 3 + (B - 1) * U2 ^ 3 - (B - 2) * U0 * U2 ^ 2 -
        c0 * U0 * U1 * U2 - (S - c0) * U1 * U2 ^ 2 - U0 ^ 2 * U2) -
      c1n * U1 ^ 2 * U2 := by
  dsimp only; ring

/-- Pure-field algebraic core of `case3_S2_c2` (`hQ0, hw1, hw2 ⇒ s² = 3` family). -/
theorem case3_S2_c2_alg {k : Type*} [Field k] [CharZero k]
    (B c0 d : k) (hB : B ≠ 0) (hd_ne : d ≠ 0)
    (h3B_ne : 3 * B ^ 2 - 3 * B * d + d ^ 2 ≠ 0)
    (hQ0 : 3 * B * d ^ 3 * (9 * B * c0 - 9 * B - d ^ 2 + 9 * d) *
      (9 * B ^ 2 * c0 - 9 * B ^ 2 - 9 * B * c0 * d - B * d ^ 2 + 9 * B * d +
        3 * c0 * d ^ 2 + d ^ 3 - 3 * d ^ 2) = 0)
    (hw1 : -d ^ 2 * (243 * B ^ 3 * c0 ^ 2 - 486 * B ^ 3 * c0 + 243 * B ^ 3 -
      162 * B ^ 2 * c0 ^ 2 * d - 36 * B ^ 2 * c0 * d ^ 2 + 567 * B ^ 2 * c0 * d +
      36 * B ^ 2 * d ^ 2 - 405 * B ^ 2 * d + 27 * B * c0 ^ 2 * d ^ 2 +
      18 * B * c0 * d ^ 3 - 216 * B * c0 * d ^ 2 + B * d ^ 4 - 36 * B * d ^ 3 +
      189 * B * d ^ 2 + 27 * c0 * d ^ 3 + 9 * d ^ 4 - 27 * d ^ 3) = 0)
    (hw2 : -3 * d * (-27 * B ^ 2 * c0 ^ 2 + 54 * B ^ 2 * c0 - 27 * B ^ 2 +
      9 * B * c0 ^ 2 * d + 2 * B * c0 * d ^ 2 - 45 * B * c0 * d - 2 * B * d ^ 2 +
      36 * B * d + 9 * c0 * d ^ 2 + d ^ 3 - 9 * d ^ 2) = 0) :
    ∃ s : k, s ^ 2 = 3 ∧ d = 18 + 9 * s ∧ B = 27 + 15 * s ∧ c0 = 1 + s := by
  have hF12 : (9 * B * c0 - 9 * B - d ^ 2 + 9 * d = 0) ∨
      (9 * B ^ 2 * c0 - 9 * B ^ 2 - 9 * B * c0 * d - B * d ^ 2 + 9 * B * d +
        3 * c0 * d ^ 2 + d ^ 3 - 3 * d ^ 2 = 0) := by
    have : 3 * B * d ^ 3 * ((9 * B * c0 - 9 * B - d ^ 2 + 9 * d) *
        (9 * B ^ 2 * c0 - 9 * B ^ 2 - 9 * B * c0 * d - B * d ^ 2 + 9 * B * d +
          3 * c0 * d ^ 2 + d ^ 3 - 3 * d ^ 2)) = 0 := by linear_combination hQ0
    exact mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) hB) (pow_ne_zero 3 hd_ne)))
  rcases hF12 with hF1 | hF2
  · have hc0_1 : 9 * B * c0 = 9 * B + d ^ 2 - 9 * d := by linear_combination hF1
    have hp2 : -B * d + 18 * B + d ^ 2 - 9 * d = 0 := by
      have hmul : -9 * B * d ^ 4 * (-B * d + 18 * B + d ^ 2 - 9 * d) = 0 := by
        linear_combination 27 * B ^ 2 * hw2 -
          (-243 * B ^ 3 * d + 9 * B ^ 2 * d ^ 3 + 81 * B ^ 2 * d ^ 2 - 9 * B * d ^ 4 +
            c0 * (243 * B ^ 3 * d - 81 * B ^ 2 * d ^ 2)) * hc0_1
      exact (mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) hB) (pow_ne_zero 4 hd_ne))
    have hp1 : -27 * B ^ 2 + 27 * B * d + d ^ 3 - 9 * d ^ 2 = 0 := by
      have hmul : -9 * B * d ^ 5 * (-27 * B ^ 2 + 27 * B * d + d ^ 3 - 9 * d ^ 2) = 0 := by
        linear_combination 27 * B ^ 2 * hw1 -
          (729 * B ^ 4 * d ^ 2 + 27 * B ^ 3 * d ^ 4 - 486 * B ^ 3 * d ^ 3 +
            81 * B ^ 2 * d ^ 4 - 9 * B * d ^ 6 +
            c0 * (-729 * B ^ 4 * d ^ 2 + 486 * B ^ 3 * d ^ 3 - 81 * B ^ 2 * d ^ 4)) * hc0_1
      exact (mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) hB) (pow_ne_zero 5 hd_ne))
    have hd_quad : d ^ 2 - 36 * d + 81 = 0 := by
      have hmul : d ^ 2 * (d - 9) * (d ^ 2 - 36 * d + 81) = 0 := by
        linear_combination (18 - d) ^ 2 * hp1 - (27 * B * d - 486 * B + 243 * d) * hp2
      have hd9 : d - 9 ≠ 0 := fun hz => by
        rw [sub_eq_zero.mp hz] at hp2; norm_num at hp2
        exact hB ((mul_eq_zero.mp (by linear_combination hp2 : (9 : k) * B = 0)).resolve_left (by norm_num))
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 2 hd_ne) hd9)
    set s := (d - 18) / 9
    have hs2 : s ^ 2 = 3 := by dsimp only [s]; field_simp; linear_combination hd_quad
    have hd_s : d = 18 + 9 * s := by dsimp only [s]; ring
    have hB_s : B = 27 + 15 * s := by
      have hs_ne : s ≠ 0 := fun hz => by rw [hz] at hs2; norm_num at hs2
      have : -9 * s * (B - (27 + 15 * s)) = 0 := by
        rw [hd_s] at hp2; linear_combination hp2 + 54 * hs2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hs_ne))
    have hc0_s : c0 = 1 + s := by
      have : 9 * B * (c0 - (1 + s)) = 0 := by
        rw [hd_s, hB_s] at hc0_1; rw [hB_s]; linear_combination hc0_1 - 54 * hs2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hB))
    exact ⟨s, hs2, hd_s, hB_s, hc0_s⟩
  · have hc0_2 : 3 * (3 * B ^ 2 - 3 * B * d + d ^ 2) * (c0 - 1) = d ^ 2 * (B - d) := by
      linear_combination hF2
    have hq2_0 : -3 * B ^ 4 * d - 54 * B ^ 4 + 9 * B ^ 3 * d ^ 2 + 135 * B ^ 3 * d -
        7 * B ^ 2 * d ^ 3 - 117 * B ^ 2 * d ^ 2 + B * d ^ 4 + 45 * B * d ^ 3 - 6 * d ^ 4 = 0 := by
      have hmul : -3 * d ^ 4 * (-3 * B ^ 4 * d - 54 * B ^ 4 + 9 * B ^ 3 * d ^ 2 + 135 * B ^ 3 * d -
          7 * B ^ 2 * d ^ 3 - 117 * B ^ 2 * d ^ 2 + B * d ^ 4 + 45 * B * d ^ 3 - 6 * d ^ 4) = 0 := by
        linear_combination 3 * (3 * B ^ 2 - 3 * B * d + d ^ 2) ^ 2 * hw2 -
          (-243 * B ^ 4 * d + 9 * B ^ 3 * d ^ 3 + 567 * B ^ 3 * d ^ 2 -
            18 * B ^ 2 * d ^ 4 - 486 * B ^ 2 * d ^ 3 + 3 * B * d ^ 5 + 189 * B * d ^ 4 +
            c0 * (243 * B ^ 4 * d - 324 * B ^ 3 * d ^ 2 + 162 * B ^ 2 * d ^ 3 - 27 * B * d ^ 4) -
            27 * d ^ 5) * hc0_2
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 4 hd_ne))
    have hq1_0 : (3 * B ^ 2 - 6 * B * d + 2 * d ^ 2) *
        (-27 * B ^ 2 + 27 * B * d + d ^ 3 - 9 * d ^ 2) = 0 := by
      have hmul : 3 * B * d ^ 5 * ((3 * B ^ 2 - 6 * B * d + 2 * d ^ 2) *
          (-27 * B ^ 2 + 27 * B * d + d ^ 3 - 9 * d ^ 2)) = 0 := by
        linear_combination 3 * (3 * B ^ 2 - 3 * B * d + d ^ 2) ^ 2 * hw1 -
          (729 * B ^ 5 * d ^ 2 + 27 * B ^ 4 * d ^ 4 - 1944 * B ^ 4 * d ^ 3 -
            27 * B ^ 3 * d ^ 5 + 2025 * B ^ 3 * d ^ 4 + 27 * B ^ 2 * d ^ 6 -
            1053 * B ^ 2 * d ^ 5 - 9 * B * d ^ 7 + 270 * B * d ^ 6 +
            c0 * (-729 * B ^ 5 * d ^ 2 + 1215 * B ^ 4 * d ^ 3 - 810 * B ^ 3 * d ^ 4 +
              243 * B ^ 2 * d ^ 5 - 27 * B * d ^ 6) - 27 * d ^ 7) * hc0_2
      exact (mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) hB) (pow_ne_zero 5 hd_ne))
    rcases mul_eq_zero.mp hq1_0 with hq1a | hq1b
    · set s := (3 * B - 3 * d) / d
      have hs2 : s ^ 2 = 3 := by
        dsimp only [s]; rw [div_pow, div_eq_iff (pow_ne_zero 2 hd_ne)]; linear_combination 3 * hq1a
      have hB_eq : 3 * B = (3 + s) * d := by dsimp only [s]; field_simp; ring
      have hd_s : d = 18 + 9 * s := by
        have h27 : 27 * (-3 * B ^ 4 * d - 54 * B ^ 4 + 9 * B ^ 3 * d ^ 2 + 135 * B ^ 3 * d -
            7 * B ^ 2 * d ^ 3 - 117 * B ^ 2 * d ^ 2 + B * d ^ 4 + 45 * B * d ^ 3 - 6 * d ^ 4) =
            d ^ 4 * (9 * (d * (s + 1) - (27 * s + 45)) +
              (3 * d - 162 + s ^ 2 * (-d - 18) + s * (-3 * d - 81)) * (s ^ 2 - 3)) := by
          rw [show B = (3 + s) * d / 3 by rw [eq_div_iff (by norm_num : (3 : k) ≠ 0)]; linear_combination hB_eq]
          ring
        rw [hq2_0, mul_zero, show s ^ 2 - 3 = 0 by linear_combination hs2, mul_zero, add_zero] at h27
        have hfac : d * (s + 1) - (27 * s + 45) = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp h27.symm).resolve_left (pow_ne_zero 4 hd_ne))).resolve_left (by norm_num)
        have hs1 : s + 1 ≠ 0 := fun hz => by
          rw [show s = -1 by linear_combination hz] at hs2; norm_num at hs2
        have : (s + 1) * (d - (18 + 9 * s)) = 0 := by linear_combination hfac - 9 * hs2
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hs1)
      have hB_s : B = 27 + 15 * s := by
        rw [hd_s] at hB_eq
        have : 3 * (B - (27 + 15 * s)) = 0 := by linear_combination hB_eq + 9 * hs2
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))
      have hc0_s : c0 = 1 + s := by
        rw [hd_s, hB_s] at hc0_2
        have : 3 * (3 * (27 + 15 * s) ^ 2 - 3 * (27 + 15 * s) * (18 + 9 * s) + (18 + 9 * s) ^ 2) *
            (c0 - (1 + s)) = 0 := by linear_combination hc0_2 - (567 * s + 972) * hs2
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left
          (mul_ne_zero (by norm_num) (by rwa [← hB_s, ← hd_s])))
      exact ⟨s, hs2, hd_s, hB_s, hc0_s⟩
    · have h27B : 27 * B = d * (d + 9) := by
        have hmul : 3 * d ^ 5 * (27 * B - d * (d + 9)) = 0 := by
          linear_combination 27 ^ 2 * hq2_0 -
            (81 * B ^ 2 * d + 1458 * B ^ 2 - 162 * B * d ^ 2 - 2187 * B * d +
              3 * d ^ 4 + 54 * d ^ 3 + 486 * d ^ 2) * hq1b
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
          (mul_ne_zero (by norm_num) (pow_ne_zero 5 hd_ne)))
      have hd_quad : d ^ 2 - 36 * d + 81 = 0 := by
        have hmul : -d ^ 2 * (d ^ 2 - 36 * d + 81) = 0 := by
          linear_combination 27 * hq1b + (27 * B + d * (d + 9) - 27 * d) * h27B
        exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hd_ne))
      set s := (d - 18) / 9
      have hs2 : s ^ 2 = 3 := by dsimp only [s]; field_simp; linear_combination hd_quad
      have hd_s : d = 18 + 9 * s := by dsimp only [s]; ring
      have hB_s : B = 27 + 15 * s := by
        rw [hd_s] at h27B
        have : 27 * (B - (27 + 15 * s)) = 0 := by linear_combination h27B + 81 * hs2
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))
      have hc0_s : c0 = 1 + s := by
        rw [hd_s, hB_s] at hc0_2
        have : 3 * (3 * (27 + 15 * s) ^ 2 - 3 * (27 + 15 * s) * (18 + 9 * s) + (18 + 9 * s) ^ 2) *
            (c0 - (1 + s)) = 0 := by linear_combination hc0_2 - (567 * s + 972) * hs2
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left
          (mul_ne_zero (by norm_num) (by rwa [← hB_s, ← hd_s])))
      exact ⟨s, hs2, hd_s, hB_s, hc0_s⟩

set_option maxHeartbeats 400000 in
/-- `S2.c2`: `B = b + 2 ≠ 0`, `det(M_q2) = 0`, `wronskian = -(B^2 - BS + S^2) ≠ 0`. -/
theorem case3_S2_c2 {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 3 ≤ e) (hg : g.IsHomogeneous e) (hg0 : g ≠ 0)
    (c0 c1 c2 b : k) (hB : b + 2 ≠ 0)
    (hdet0 : 4 * (b + 2) ^ 2 - (b + 2) * c0 - 6 * (b + 2) * c1 - 4 * (b + 2) * c2 +
      3 * (b + 2) + 4 * c0 ^ 2 + 3 * c0 * c1 + 5 * c0 * c2 - 6 * c0 +
      3 * c1 * c2 + c2 ^ 2 - 6 * c2 = 0)
    (hwr : (b + 2) ^ 2 - (b + 2) * (c0 + c2) + (c0 + c2) ^ 2 ≠ 0)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k +
        C (1 + b) * Dp k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x)) :
    False := by
  set B := b + 2
  set S := c0 + c2
  have hc2_eq : c2 = S - c0 := by simp [S]
  have hrem_eq : 4 * B ^ 2 - 4 * B * S + 3 * B * c0 - 6 * B * c1 + 3 * B +
      S ^ 2 + 3 * S * c0 + 3 * S * c1 - 6 * S = 0 := by
    have : 4 * (b + 2) ^ 2 - (b + 2) * c0 - 6 * (b + 2) * c1 - 4 * (b + 2) * c2 +
        3 * (b + 2) + 4 * c0 ^ 2 + 3 * c0 * c1 + 5 * c0 * c2 - 6 * c0 +
        3 * c1 * c2 + c2 ^ 2 - 6 * c2 =
        4 * B ^ 2 - 4 * B * S + 3 * B * c0 - 6 * B * c1 + 3 * B +
        S ^ 2 + 3 * S * c0 + 3 * S * c1 - 6 * S := by simp [B, S]; ring
    rwa [← this]
  by_cases hS2B : S = 2 * B
  ·
    have hc0_eq : c0 = 1 := by
      have h9 : 9 * B * (c0 - 1) = 0 := by
        rw [hS2B] at hrem_eq; linear_combination hrem_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp h9).resolve_left (mul_ne_zero (by norm_num) hB))
    have hc2_2B : c2 = 2 * B - 1 := by rw [hc2_eq, hS2B, hc0_eq]
    have hq2_eq : q2S2 c0 c1 c2 b =
        (C (0 : k) * X 0 + C (-3 * B) * X 1 + C (0 : k) * X 2) *
        (C ((1 - c1) / (3 * B)) * X 0 + C ((c1 - 1 - B) / (3 * B)) * X 1 +
          C (1 - (1 - c1) / (3 * B)) * X 2) := by
      unfold q2S2
      have hb_eq : b = B - 2 := by simp [B]
      rw [hc0_eq, hc2_2B, hb_eq]
      apply MvPolynomial.funext; intro y
      simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_X]
      field_simp; ring
    obtain ⟨c, a, hc_ne, ha_pos, h2a_le, hrel⟩ := S2_c_setup g e he hg hg0 c0 c1 c2 b
      0 (-3 * B) 0 ((1 - c1) / (3 * B)) ((c1 - 1 - B) / (3 * B)) (1 - (1 - c1) / (3 * B))
      (Or.inr (Or.inl (mul_ne_zero (by norm_num) hB)))
      (by
        by_contra hz; push Not at hz
        exact one_ne_zero (by linear_combination hz.1 + hz.2.2))
      (by ring)
      (by simp)
      hq2_eq hwr hfg
    set Pq3 : Polynomial k :=
      Polynomial.C (-B * (c1 - 1) * (c1 + 2)) * Polynomial.X ^ 3 +
      Polynomial.C (-B ^ 2 * (2 * c1 + 1)) * Polynomial.X ^ 2 +
      Polynomial.C (-B ^ 2 * (B + 2 * c1 + 1)) * Polynomial.X +
      Polynomial.C (-2 * B ^ 3 + B ^ 2 * c1 + 5 * B ^ 2 + B * c1 ^ 2 + B * c1 - 2 * B)
    have hdeg : Pq3.degree ≠ 0 := by
      by_cases hc3_0 : -B * (c1 - 1) * (c1 + 2) ≠ 0
      · have hnd : Pq3.natDegree = 3 := by
          refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by
            simp only [Pq3, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
            simpa using hc3_0))
          dsimp only [Pq3]; compute_degree!
        rw [Polynomial.degree_eq_natDegree (fun hz => by rw [hz, Polynomial.natDegree_zero] at hnd; omega), hnd]
        norm_num
      · push Not at hc3_0
        rcases mul_eq_zero.mp hc3_0 with h1 | h2
        · have hc1_1 : c1 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hB))
          have hc2_ne : -B ^ 2 * (2 * c1 + 1) ≠ 0 := by
            rw [hc1_1]; norm_num; exact hB
          have hnd : Pq3.natDegree = 2 := by
            refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by
              simp only [Pq3, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
              simpa using hc2_ne))
            dsimp only [Pq3]; rw [hc3_0, map_zero, zero_mul, zero_add]; compute_degree!
          rw [Polynomial.degree_eq_natDegree (fun hz => by rw [hz, Polynomial.natDegree_zero] at hnd; omega), hnd]
          norm_num
        · have hc1_m2 : c1 = -2 := by linear_combination h2
          have hc2_ne : -B ^ 2 * (2 * c1 + 1) ≠ 0 := by
            rw [hc1_m2]; norm_num; exact hB
          have hnd : Pq3.natDegree = 2 := by
            refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by
              simp only [Pq3, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
              simpa using hc2_ne))
            dsimp only [Pq3]; rw [hc3_0, map_zero, zero_mul, zero_add]; compute_degree!
          rw [Polynomial.degree_eq_natDegree (fun hz => by rw [hz, Polynomial.natDegree_zero] at hnd; omega), hnd]
          norm_num
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_root Pq3 hdeg
    rw [Polynomial.IsRoot.def] at hu
    set z2 := ((c1 - 1) * u + (B - c1 + 1)) / (3 * B)
    set y0 := u + z2; set y1 := (1 : k); set y2 := z2
    have hl1_ne : 0 * y0 + (-3 * B) * y1 + 0 * y2 ≠ 0 := by
      simp only [y1, zero_mul, mul_zero, add_zero, zero_add, mul_one]
      exact mul_ne_zero (by norm_num) hB
    have hl2_0 : (1 - c1) / (3 * B) * y0 + (c1 - 1 - B) / (3 * B) * y1 +
        (1 - (1 - c1) / (3 * B)) * y2 = 0 := by
      simp only [y0, y1, y2, z2]; field_simp; ring
    have hq3_0 : eval ![y0, y1, y2] (q3S2 c0 c1 c2 b) = 0 := by
      have hmul : (3 * B) ^ 2 * eval ![y0, y1, y2] (q3S2 c0 c1 c2 b) = Pq3.eval u := by
        simp only [q3S2, Pq3, y0, y1, y2, z2, hc0_eq, hc2_2B, show b = B - 2 by simp [B],
          map_add, map_sub, map_mul, map_pow, eval_C, eval_X,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        field_simp; ring
      rw [hu] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (mul_ne_zero (by norm_num) hB))
    obtain ⟨y3, hx_ne, hx_notC⟩ := exists_y3_not_onC y0 y1 y2 (Or.inr (Or.inl one_ne_zero))
    have hf_y : y3 * eval ![y0, y1, y2] (q2S2 c0 c1 c2 b) +
        eval ![y0, y1, y2] (q3S2 c0 c1 c2 b) = 0 := by
      rw [show q2S2 c0 c1 c2 b = _ from hq2_eq]
      simp only [map_mul, map_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [hl2_0, hq3_0]; ring
    have hr := hrel y0 y1 y2 y3 hf_y
    rw [show (1 - c1) / (3 * B) * y0 + (c1 - 1 - B) / (3 * B) * y1 +
      (1 - (1 - c1) / (3 * B)) * y2 = 0 from hl2_0,
      zero_pow (by omega : e - a ≠ 0), mul_zero] at hr
    have hg0_x : eval ![y0 + y3, y1 + y3, y2 + y3, y3] g = 0 :=
      (mul_eq_zero.mp hr).resolve_left (pow_ne_zero (2 * a) hl1_ne)
    have hf_x : eval ![y0 + y3, y1 + y3, y2 + y3, y3]
        (Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k) = 0 := by
      rw [S2_f_shift]; exact hf_y
    exact hx_notC ((hfg _ hx_ne).mp ⟨hf_x, hg0_x⟩)
  ·
    set d := 2 * B - S
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hS2B)
    have hS_eq : S = 2 * B - d := by simp [d]
    have hc1_eq : 3 * d * c1 = 9 * B * c0 - 9 * B - 3 * c0 * d + d ^ 2 + 6 * d := by
      rw [hS_eq] at hrem_eq; linear_combination -hrem_eq
    have hc1_div : c1 = (9 * B * c0 - 9 * B - 3 * c0 * d + d ^ 2 + 6 * d) / (3 * d) := by
      field_simp; linear_combination hc1_eq
    have hq2_eq : q2S2 c0 c1 c2 b =
        (C (-d) * X 0 + C (-(3 * B - d)) * X 1 + C d * X 2) *
        (C (-(c0 - 1) / d) * X 0 + C ((3 * (c0 - 1) - d) / (3 * d)) * X 1 +
          C ((3 * (c0 - 1) + 3 * d) / (3 * d)) * X 2) := by
      apply MvPolynomial.funext; intro y
      simp only [q2S2, map_add, map_sub, map_mul, map_pow, eval_C, eval_X,
        hc2_eq, hS_eq, hc1_div, show b = B - 2 by simp [B]]
      field_simp; ring
    have hl1_101 : (-d) * 1 + (-(3 * B - d)) * 0 + d * 1 = 0 := by ring
    have hl2_101 : (-(c0 - 1) / d) * 1 + ((3 * (c0 - 1) - d) / (3 * d)) * 0 +
        ((3 * (c0 - 1) + 3 * d) / (3 * d)) * 1 ≠ 0 := by
      have : (-(c0 - 1) / d) * 1 + ((3 * (c0 - 1) - d) / (3 * d)) * 0 +
          ((3 * (c0 - 1) + 3 * d) / (3 * d)) * 1 = 1 := by field_simp; ring
      rw [this]; exact one_ne_zero
    obtain ⟨c, a, hc_ne, ha_pos, h2a_le, hrel⟩ := S2_c_setup g e he hg hg0 c0 c1 c2 b
      (-d) (-(3 * B - d)) d
      (-(c0 - 1) / d) ((3 * (c0 - 1) - d) / (3 * d)) ((3 * (c0 - 1) + 3 * d) / (3 * d))
      (Or.inl (neg_ne_zero.mpr hd_ne))
      (by
        by_contra hz; push Not at hz
        apply hl2_101; rw [hz.1, hz.2.2]; simp)
      hl1_101 hl2_101 hq2_eq hwr hfg
    have hkill_of_not_cube :
        ∀ (q3_Q0 q3_w1 q3_w2 : k),
        q3_Q0 = 3 * B * d ^ 3 * (9 * B * c0 - 9 * B - d ^ 2 + 9 * d) *
          (9 * B ^ 2 * c0 - 9 * B ^ 2 - 9 * B * c0 * d - B * d ^ 2 + 9 * B * d +
            3 * c0 * d ^ 2 + d ^ 3 - 3 * d ^ 2) →
        q3_w1 = -d ^ 2 * (243 * B ^ 3 * c0 ^ 2 - 486 * B ^ 3 * c0 + 243 * B ^ 3 -
            162 * B ^ 2 * c0 ^ 2 * d - 36 * B ^ 2 * c0 * d ^ 2 + 567 * B ^ 2 * c0 * d +
            36 * B ^ 2 * d ^ 2 - 405 * B ^ 2 * d + 27 * B * c0 ^ 2 * d ^ 2 +
            18 * B * c0 * d ^ 3 - 216 * B * c0 * d ^ 2 + B * d ^ 4 - 36 * B * d ^ 3 +
            189 * B * d ^ 2 + 27 * c0 * d ^ 3 + 9 * d ^ 4 - 27 * d ^ 3) →
        q3_w2 = -3 * d * (-27 * B ^ 2 * c0 ^ 2 + 54 * B ^ 2 * c0 - 27 * B ^ 2 +
            9 * B * c0 ^ 2 * d + 2 * B * c0 * d ^ 2 - 45 * B * c0 * d - 2 * B * d ^ 2 +
            36 * B * d + 9 * c0 * d ^ 2 + d ^ 3 - 9 * d ^ 2) →
        q3_Q0 = 0 ∧ q3_w1 = 0 ∧ q3_w2 = 0 := by
      intro q3_Q0 q3_w1 q3_w2 hQ0 hw1 hw2
      have hroot_kill : ∀ w : k, w ≠ 0 →
          eval ![(-(w + (3 * B - d)) / d) + ((3 * (c0 - 1) * (-(w + (3 * B - d)) / d - 1) + d) / (3 * d)),
            1, (3 * (c0 - 1) * (-(w + (3 * B - d)) / d - 1) + d) / (3 * d)] (q3S2 c0 c1 c2 b) = 0 →
          False := by
        intro w hw hq3_0
        set z0 := -(w + (3 * B - d)) / d
        set z2 := (3 * (c0 - 1) * (z0 - 1) + d) / (3 * d)
        set y0 := z0 + z2; set y1 := (1 : k); set y2 := z2
        have hl1_ne : (-d) * y0 + (-(3 * B - d)) * y1 + d * y2 ≠ 0 := by
          have : (-d) * y0 + (-(3 * B - d)) * y1 + d * y2 = w := by
            simp only [y0, y1, y2, z0]; field_simp; ring
          rwa [this]
        have hl2_0 : (-(c0 - 1) / d) * y0 + ((3 * (c0 - 1) - d) / (3 * d)) * y1 +
            ((3 * (c0 - 1) + 3 * d) / (3 * d)) * y2 = 0 := by
          have hd0 : d ≠ 0 := hd_ne
          simp only [y0, y1, y2, z2]; field_simp [hd0]; ring
        obtain ⟨y3, hx_ne, hx_notC⟩ := exists_y3_not_onC y0 y1 y2 (Or.inr (Or.inl one_ne_zero))
        have hf_y : y3 * eval ![y0, y1, y2] (q2S2 c0 c1 c2 b) +
            eval ![y0, y1, y2] (q3S2 c0 c1 c2 b) = 0 := by
          rw [show q2S2 c0 c1 c2 b = _ from hq2_eq]
          simp only [map_mul, map_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          rw [hl2_0, hq3_0]; ring
        have hr := hrel y0 y1 y2 y3 hf_y
        have hl2_r : (-(c0 - 1) / d) * y0 + ((3 * (c0 - 1) - d) / (3 * d)) * y1 +
            ((3 * (c0 - 1) + 3 * d) / (3 * d)) * y2 = 0 := hl2_0
        have hr' : ((-d) * y0 + (-(3 * B - d)) * y1 + d * y2) ^ (2 * a) *
            eval ![y0 + y3, y1 + y3, y2 + y3, y3] g = 0 := by
          rw [hr, hl2_r, zero_pow (by omega : e - a ≠ 0), mul_zero]
        have hg0_x : eval ![y0 + y3, y1 + y3, y2 + y3, y3] g = 0 :=
          (mul_eq_zero.mp hr').resolve_left (pow_ne_zero (2 * a) hl1_ne)
        have hf_x : eval ![y0 + y3, y1 + y3, y2 + y3, y3]
            (Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k) = 0 := by
          rw [S2_f_shift]; exact hf_y
        exact hx_notC ((hfg _ hx_ne).mp ⟨hf_x, hg0_x⟩)
      set c3_p : k := 9 * (c0 - 1) * (B * c0 - B + d)
      set c2_p : k := -3 * (-27 * B ^ 2 * c0 ^ 2 + 54 * B ^ 2 * c0 - 27 * B ^ 2 +
          9 * B * c0 ^ 2 * d + 2 * B * c0 * d ^ 2 - 45 * B * c0 * d - 2 * B * d ^ 2 +
          36 * B * d + 9 * c0 * d ^ 2 + d ^ 3 - 9 * d ^ 2)
      set c1_p : k := 243 * B ^ 3 * c0 ^ 2 - 486 * B ^ 3 * c0 + 243 * B ^ 3 -
          162 * B ^ 2 * c0 ^ 2 * d - 36 * B ^ 2 * c0 * d ^ 2 + 567 * B ^ 2 * c0 * d +
          36 * B ^ 2 * d ^ 2 - 405 * B ^ 2 * d + 27 * B * c0 ^ 2 * d ^ 2 +
          18 * B * c0 * d ^ 3 - 216 * B * c0 * d ^ 2 + B * d ^ 4 - 36 * B * d ^ 3 +
          189 * B * d ^ 2 + 27 * c0 * d ^ 3 + 9 * d ^ 4 - 27 * d ^ 3
      set c0_p : k := 3 * B * (9 * B * c0 - 9 * B - d ^ 2 + 9 * d) *
          (9 * B ^ 2 * c0 - 9 * B ^ 2 - 9 * B * c0 * d - B * d ^ 2 + 9 * B * d +
            3 * c0 * d ^ 2 + d ^ 3 - 3 * d ^ 2)
      have hc3_ne : c3_p ≠ 0 := by
        intro hc3_0
        set z2 := (c0 - 1) / d
        set y0 := 1 + z2; set y1 := (0 : k); set y2 := z2
        have hl1_ne : (-d) * y0 + (-(3 * B - d)) * y1 + d * y2 ≠ 0 := by
          have : (-d) * y0 + (-(3 * B - d)) * y1 + d * y2 = -d := by simp [y0, y1, y2]; ring
          rw [this]; exact neg_ne_zero.mpr hd_ne
        have hl2_0 : (-(c0 - 1) / d) * y0 + ((3 * (c0 - 1) - d) / (3 * d)) * y1 +
            ((3 * (c0 - 1) + 3 * d) / (3 * d)) * y2 = 0 := by
          have hd0 : d ≠ 0 := hd_ne
          simp only [y0, y1, y2, z2]; field_simp [hd0]; ring
        have hq3_0 : eval ![y0, y1, y2] (q3S2 c0 c1 c2 b) = 0 := by
          have hq3_ev : eval ![y0, y1, y2] (q3S2 c0 c1 c2 b) =
              y1 ^ 3 + (b + 1) * y2 ^ 3 - b * y0 * y2 ^ 2 -
              c0 * y0 * y1 * y2 - c1 * y1 ^ 2 * y2 - c2 * y1 * y2 ^ 2 - y0 ^ 2 * y2 := by
            dsimp only [q3S2]
            simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_X,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons]
          have : d ^ 2 * eval ![y0, y1, y2] (q3S2 c0 c1 c2 b) =
              -(c0 - 1) * (B * c0 - B + d) := by
            rw [hq3_ev, show b = B - 2 by simp [B]]
            have hy1z : y1 = 0 := rfl
            rw [hy1z]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
              zero_mul, sub_zero, zero_add]
            have hz : d * z2 = c0 - 1 := mul_div_cancel₀ _ hd_ne
            have hstep : d ^ 2 * ((B - 2 + 1) * z2 ^ 3 - (B - 2) * (1 + z2) * z2 ^ 2 - (1 + z2) ^ 2 * z2) =
                -(d * z2) * (B * (d * z2) + d) := by ring
            dsimp only [y0, y2]; rw [hstep, hz]; ring
          have : 9 * d ^ 2 * eval ![y0, y1, y2] (q3S2 c0 c1 c2 b) = -c3_p := by
            simp only [c3_p]; linear_combination 9 * this
          rw [hc3_0, neg_zero] at this
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd_ne))
        have hy_ne : y0 ≠ 0 ∨ y1 ≠ 0 ∨ y2 ≠ 0 := by
          by_contra hz; push Not at hz; exact hl1_ne (by simp [hz.1, hz.2.1, hz.2.2])
        obtain ⟨y3, hx_ne, hx_notC⟩ := exists_y3_not_onC y0 y1 y2 hy_ne
        have hf_y : y3 * eval ![y0, y1, y2] (q2S2 c0 c1 c2 b) +
            eval ![y0, y1, y2] (q3S2 c0 c1 c2 b) = 0 := by
          rw [show q2S2 c0 c1 c2 b = _ from hq2_eq]
          simp only [map_mul, map_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          rw [hl2_0, hq3_0]; ring
        have hr := hrel y0 y1 y2 y3 hf_y
        have hl2_r : (-(c0 - 1) / d) * y0 + ((3 * (c0 - 1) - d) / (3 * d)) * y1 +
            ((3 * (c0 - 1) + 3 * d) / (3 * d)) * y2 = 0 := hl2_0
        have hr' : ((-d) * y0 + (-(3 * B - d)) * y1 + d * y2) ^ (2 * a) *
            eval ![y0 + y3, y1 + y3, y2 + y3, y3] g = 0 := by
          rw [hr, hl2_r, zero_pow (by omega : e - a ≠ 0), mul_zero]
        have hg0_x : eval ![y0 + y3, y1 + y3, y2 + y3, y3] g = 0 :=
          (mul_eq_zero.mp hr').resolve_left (pow_ne_zero (2 * a) hl1_ne)
        have hf_x : eval ![y0 + y3, y1 + y3, y2 + y3, y3]
            (Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k) = 0 := by
          rw [S2_f_shift]; exact hf_y
        exact hx_notC ((hfg _ hx_ne).mp ⟨hf_x, hg0_x⟩)
      set Pw : Polynomial k :=
        Polynomial.C c0_p + Polynomial.C c1_p * Polynomial.X +
        Polynomial.C c2_p * Polynomial.X ^ 2 + Polynomial.C c3_p * Polynomial.X ^ 3
      have hPw_coeff : ∀ n : ℕ, Pw.coeff n =
          if n = 0 then c0_p else if n = 1 then c1_p
          else if n = 2 then c2_p else if n = 3 then c3_p else 0 := by
        intro n
        simp only [Pw, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
        split_ifs <;> first | omega | ring
      have hPw_eq : ∀ w : k, Pw.eval w = 9 * d ^ 5 *
          eval ![(-(w + (3 * B - d)) / d) + ((3 * (c0 - 1) * (-(w + (3 * B - d)) / d - 1) + d) / (3 * d)),
            1, (3 * (c0 - 1) * (-(w + (3 * B - d)) / d - 1) + d) / (3 * d)] (q3S2 c0 c1 c2 b) := by
        intro w
        have hq3_ev : ∀ u0 u1 u2 : k, eval ![u0, u1, u2] (q3S2 c0 c1 c2 b) =
            u1 ^ 3 + (b + 1) * u2 ^ 3 - b * u0 * u2 ^ 2 -
            c0 * u0 * u1 * u2 - c1 * u1 ^ 2 * u2 - c2 * u1 * u2 ^ 2 - u0 ^ 2 * u2 := by
          intro u0 u1 u2; dsimp only [q3S2]
          simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
        have hP_ev : Pw.eval w = c0_p + c1_p * w + c2_p * w ^ 2 + c3_p * w ^ 3 := by
          dsimp only [Pw]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X]
        rw [hP_ev]
        have hU : eval ![(-(w + (3 * B - d)) / d) + ((3 * (c0 - 1) * (-(w + (3 * B - d)) / d - 1) + d) / (3 * d)),
              1, (3 * (c0 - 1) * (-(w + (3 * B - d)) / d - 1) + d) / (3 * d)] (q3S2 c0 c1 c2 b) =
            (3 * d * ((3 * d ^ 2) ^ 3 + (B - 1) * (3 * (c0 - 1) * (-(w + 3 * B - d) - d) + d ^ 2) ^ 3 -
              (B - 2) * (-3 * d * (w + 3 * B - d) + (3 * (c0 - 1) * (-(w + 3 * B - d) - d) + d ^ 2)) *
                (3 * (c0 - 1) * (-(w + 3 * B - d) - d) + d ^ 2) ^ 2 -
              c0 * (-3 * d * (w + 3 * B - d) + (3 * (c0 - 1) * (-(w + 3 * B - d) - d) + d ^ 2)) *
                (3 * d ^ 2) * (3 * (c0 - 1) * (-(w + 3 * B - d) - d) + d ^ 2) -
              (S - c0) * (3 * d ^ 2) * (3 * (c0 - 1) * (-(w + 3 * B - d) - d) + d ^ 2) ^ 2 -
              (-3 * d * (w + 3 * B - d) + (3 * (c0 - 1) * (-(w + 3 * B - d) - d) + d ^ 2)) ^ 2 *
                (3 * (c0 - 1) * (-(w + 3 * B - d) - d) + d ^ 2)) -
              (9 * B * c0 - 9 * B - 3 * c0 * d + d ^ 2 + 6 * d) * (3 * d ^ 2) ^ 2 *
                (3 * (c0 - 1) * (-(w + 3 * B - d) - d) + d ^ 2)) / (81 * d ^ 7) := by
          have h1 : (3 * d ^ 2) * ((-(w + (3 * B - d)) / d) +
              ((3 * (c0 - 1) * (-(w + (3 * B - d)) / d - 1) + d) / (3 * d))) =
              -3 * d * (w + 3 * B - d) + (3 * (c0 - 1) * (-(w + 3 * B - d) - d) + d ^ 2) := by
            field_simp [hd_ne]; ring
          have h2 : (3 * d ^ 2) * ((3 * (c0 - 1) * (-(w + (3 * B - d)) / d - 1) + d) / (3 * d)) =
              3 * (c0 - 1) * (-(w + 3 * B - d) - d) + d ^ 2 := by
            field_simp [hd_ne]; ring
          have hsc : ∀ (B_ c0_ c1_ c2_ d_ y0 y1 y2 U0 U1 U2 : k),
              U1 = 3 * d_ ^ 2 → U0 = U1 * y0 → U2 = U1 * y2 → y1 = 1 →
              c2_ = 2 * B_ - d_ - c0_ →
              3 * d_ * c1_ = 9 * B_ * c0_ - 9 * B_ - 3 * c0_ * d_ + d_ ^ 2 + 6 * d_ →
              81 * d_ ^ 7 * (y1 ^ 3 + (B_ - 1) * y2 ^ 3 - (B_ - 2) * y0 * y2 ^ 2 -
                c0_ * y0 * y1 * y2 - c1_ * y1 ^ 2 * y2 - c2_ * y1 * y2 ^ 2 - y0 ^ 2 * y2) =
              3 * d_ * (U1 ^ 3 + (B_ - 1) * U2 ^ 3 - (B_ - 2) * U0 * U2 ^ 2 -
                c0_ * U0 * U1 * U2 - (2 * B_ - d_ - c0_) * U1 * U2 ^ 2 - U0 ^ 2 * U2) -
              (9 * B_ * c0_ - 9 * B_ - 3 * c0_ * d_ + d_ ^ 2 + 6 * d_) * U1 ^ 2 * U2 := by
            intro B_ c0_ c1_ c2_ d_ y0 y1 y2 U0 U1 U2 hU1 hU0 hU2 hy1 hc2_ hc1_
            subst hy1; rw [hU0, hU2, hU1, hc2_]; linear_combination -hc1_ * (3 * d_ ^ 2) ^ 2 * (3 * d_ ^ 2 * y2)
          rw [hq3_ev, show b = B - 2 by simp [B], show B - 2 + 1 = B - 1 by ring,
            eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 7 hd_ne)), mul_comm,
            show S = 2 * B - d from hS_eq]
          exact hsc B c0 c1 c2 d
            ((-(w + (3 * B - d)) / d) + ((3 * (c0 - 1) * (-(w + (3 * B - d)) / d - 1) + d) / (3 * d)))
            1 ((3 * (c0 - 1) * (-(w + (3 * B - d)) / d - 1) + d) / (3 * d))
            (-3 * d * (w + 3 * B - d) + (3 * (c0 - 1) * (-(w + 3 * B - d) - d) + d ^ 2))
            (3 * d ^ 2) (3 * (c0 - 1) * (-(w + 3 * B - d) - d) + d ^ 2)
            rfl h1.symm h2.symm rfl (by rw [hc2_eq, hS_eq]) hc1_eq
        rw [hU]
        have hid := case3_S2_c2_Pw_id B c0 d w
        dsimp only at hid
        rw [← hS_eq] at hid
        have h9d2 : (9 * d ^ 2 : k) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hd_ne)
        apply mul_left_cancel₀ h9d2
        have hsimp : 9 * d ^ 2 * (9 * d ^ 5) = 81 * d ^ 7 := by ring
        rw [← mul_assoc, hsimp, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero 7 hd_ne))]
        exact hid
      have hnot_nz : ∀ i : ℕ, i < 3 → Pw.coeff i = 0 := by
        intro i hi; by_contra hne
        obtain ⟨w, hw0, hw⟩ := exists_ne_zero_root Pw ⟨i, 3, hi, hne, by rw [hPw_coeff]; simpa using hc3_ne⟩
        rw [hPw_eq] at hw
        exact hroot_kill w hw0 ((mul_eq_zero.mp hw).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 5 hd_ne)))
      have h0p : c0_p = 0 := by simpa [hPw_coeff] using hnot_nz 0 (by norm_num)
      have h1p : c1_p = 0 := by simpa [hPw_coeff] using hnot_nz 1 (by norm_num)
      have h2p : c2_p = 0 := by simpa [hPw_coeff] using hnot_nz 2 (by norm_num)
      refine ⟨?_, ?_, ?_⟩
      · rw [hQ0]; linear_combination d ^ 3 * h0p
      · rw [hw1]; linear_combination -d ^ 2 * h1p
      · rw [hw2]; linear_combination d * h2p
    obtain ⟨hQ0, hw1, hw2⟩ := hkill_of_not_cube _ _ _ rfl rfl rfl
    have h3B_ne : 3 * B ^ 2 - 3 * B * d + d ^ 2 ≠ 0 := by
      intro hz; apply hwr
      have : B ^ 2 - B * S + S ^ 2 = 3 * B ^ 2 - 3 * B * d + d ^ 2 := by rw [hS_eq]; ring
      rwa [← this] at hz
    have hsp : ∃ s : k, s ^ 2 = 3 ∧ d = 18 + 9 * s ∧ B = 27 + 15 * s ∧ c0 = 1 + s :=
      case3_S2_c2_alg B c0 d hB hd_ne h3B_ne hQ0 hw1 hw2
    obtain ⟨s, hs2, hd_s, hB_s, hc0_s⟩ := hsp
    have hb_s : b = 25 + 15 * s := by linear_combination hB_s
    have hc1_s : c1 = 10 + 5 * s := by
      have : 3 * d * (c1 - (10 + 5 * s)) = 0 := by
        rw [hd_s, hB_s, hc0_s] at hc1_eq; rw [hd_s]; linear_combination hc1_eq + 54 * hs2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hd_ne))
    have hc2_s : c2 = 35 + 20 * s := by rw [hc2_eq, hS_eq, hB_s, hd_s, hc0_s]; ring
    have hc3_s : b + 2 - c0 - c1 - c2 = -19 - 11 * s := by
      rw [hb_s, hc0_s, hc1_s, hc2_s]; ring
    have hs_ne : s ≠ 0 := fun hz => by rw [hz] at hs2; norm_num at hs2
    have hcoeff_l1 : (-d) = -9 * (s + 2) := by rw [hd_s]; ring
    have hcoeff_l2 : -(c0 - 1) / d = (-s) / (9 * (s + 2)) := by
      rw [hc0_s, hd_s]; ring
    refine case3_S2_c2_sporadic g e he hg hg0 s hs2
      (by
        convert hfg using 4
        rw [← hc3_s, ← hb_s, ← hc0_s, ← hc1_s, ← hc2_s])
      a ha_pos h2a_le
      (c * (-(s) / (9 * (s + 2))) ^ (e - a) / (-9 * (s + 2)) ^ (2 * a))
      (by
        have h9s : (s + 2 : k) ≠ 0 := fun hz => by
          rw [show s = -2 by linear_combination hz] at hs2; norm_num at hs2
        exact div_ne_zero (mul_ne_zero hc_ne (pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr hs_ne)
          (mul_ne_zero (by norm_num) h9s)))) (pow_ne_zero _ (mul_ne_zero (by norm_num) h9s)))
      (fun y0 y1 y2 y3 hfv => by
        have hr := hrel y0 y1 y2 y3 (by rw [hb_s, hc0_s, hc1_s, hc2_s]; exact hfv)
        have hl1_m : (-d) * y0 + (-(3 * B - d)) * y1 + d * y2 =
            (-9 * (s + 2)) * (y0 + (2 + s) * y1 - y2) := by
          rw [hd_s, hB_s]; linear_combination 9 * y1 * hs2
        have hl2_m : (-(c0 - 1) / d) * y0 + ((3 * (c0 - 1) - d) / (3 * d)) * y1 +
            ((3 * (c0 - 1) + 3 * d) / (3 * d)) * y2 =
            (-s / (9 * (s + 2))) * (y0 + (2 + 2 * s) * y1 - (10 + 6 * s) * y2) := by
          have h9s : (s + 2 : k) ≠ 0 := fun hz => by
            rw [show s = -2 by linear_combination hz] at hs2; norm_num at hs2
          rw [hc0_s, hd_s, show 18 + 9 * s = 9 * (s + 2) by ring]; field_simp [h9s]
          linear_combination (6 * y1 - 18 * y2) * hs2
        rw [hl1_m, hl2_m, mul_pow (-9 * (s + 2)), mul_pow (-s / (9 * (s + 2)))] at hr
        have h9s : (s + 2 : k) ≠ 0 := fun hz => by
          rw [show s = -2 by linear_combination hz] at hs2; norm_num at hs2
        have hden : (-9 * (s + 2)) ^ (2 * a) ≠ 0 :=
          pow_ne_zero _ (mul_ne_zero (by norm_num) h9s)
        apply mul_left_cancel₀ hden
        rw [← mul_assoc, hr]
        have hcd : (-9 * (s + 2)) ^ (2 * a) *
            (c * (-s / (9 * (s + 2))) ^ (e - a) / (-9 * (s + 2)) ^ (2 * a)) =
            c * (-s / (9 * (s + 2))) ^ (e - a) := by
          rw [mul_div_cancel₀ _ hden]
        linear_combination -hcd * eval ![y0, y1, y2] (C0S2 k) ^ a *
          (y0 + (2 + 2 * s) * y1 - (10 + 6 * s) * y2) ^ (e - a))

set_option maxHeartbeats 800000 in
/-- `S2.b2` with `M_P1 = 0` (`S = -ω*B`, `Dq = 0`): `q2 = l1 * l2` with `l1 = y0 - ω*y1 - y2`
    and `l2(1, 0, 1) = -3*B*(ω + 2) ≠ 0`. -/
theorem case3_S2_b2_MP1 {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 3 ≤ e) (hg : g.IsHomogeneous e) (hg0 : g ≠ 0)
    (c0 c1 c2 b ω : k) (hB : b + 2 ≠ 0) (hω : ω ^ 2 + ω + 1 = 0)
    (hc2_eq : c2 = -ω * (b + 2) - c0)
    (hDq0 : 4 * (b + 2) ^ 2 - (b + 2) * c0 - 6 * (b + 2) * c1 - 4 * (b + 2) * c2 +
      3 * (b + 2) + 4 * c0 ^ 2 + 3 * c0 * c1 + 5 * c0 * c2 - 6 * c0 +
      3 * c1 * c2 + c2 ^ 2 - 6 * c2 = 0)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k +
        C (1 + b) * Dp k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x)) :
    False := by
  classical
  set B := b + 2
  set f := Lp c0 c1 c2 (B - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k
  set q2 := q2S2 c0 c1 c2 b
  set q3 := q3S2 c0 c1 c2 b
  set C0 := C0S2 k
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hω_sq : ω ^ 2 = -ω - 1 := by linear_combination hω
  have hω0 : ω ≠ 0 := fun hz => by rw [hz] at hω; norm_num at hω
  have h2ω1 : 2 * ω + 1 ≠ 0 := fun hz => by
    have : (2 * ω + 1) ^ 2 = -3 := by linear_combination 4 * hω
    rw [hz, zero_pow two_ne_zero] at this; norm_num at this
  have hω2 : ω + 2 ≠ 0 := fun hz => by
    rw [show ω = -2 by linear_combination hz] at hω; norm_num at hω
  have hc0_eq : 3 * c0 = -B + 3 * c1 + ω * (-2 * B + 3 * c1 - 3) := by
    set M_P1 : k := b * ω + c0 * ω + 2 * c0 - 2 * c1 * ω - c1 + 3 * ω - 1
    have hDq_eq : 4 * B ^ 2 - B * c0 - 6 * B * c1 - 4 * B * c2 + 3 * B +
        4 * c0 ^ 2 + 3 * c0 * c1 + 5 * c0 * c2 - 6 * c0 + 3 * c1 * c2 + c2 ^ 2 - 6 * c2 =
        -3 * B * ω * M_P1 := by
      simp only [hc2_eq, M_P1, B]
      linear_combination (4 * (b + 2) ^ 2 + 3 * (b + 2) * c0 - 6 * (b + 2) * c1 + 3 * (b + 2)) * hω
    rw [hDq_eq] at hDq0
    have hMP1 : M_P1 = 0 := (mul_eq_zero.mp hDq0).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) hB) hω0)
    have h2 : 3 * c0 - (-(b + 2) + 3 * c1 + ω * (-2 * (b + 2) + 3 * c1 - 3)) = 0 := by
      simp only [M_P1] at hMP1
      have hsub : 3 * c0 - (-(b + 2) + 3 * c1 + ω * (-2 * (b + 2) + 3 * c1 - 3)) =
          (1 - ω) * (b * ω + c0 * ω + 2 * c0 - 2 * c1 * ω - c1 + 3 * ω - 1) +
            (b + c0 - 2 * c1 + 3) * (ω ^ 2 + ω + 1) := by ring
      rw [hsub, hMP1, hω]; ring
    simp only [B]; linear_combination h2
  have hc0_div : c0 = (-B + 3 * c1 + ω * (-2 * B + 3 * c1 - 3)) / 3 := by
    field_simp; linear_combination hc0_eq
  set a0 : k := -2 * B * ω - B + 3 * c1 * ω + 3 * c1 - 3 * ω - 3
  set a1 : k := 3 * B * ω + 3 * B - 3 * c1 * ω - 3 * c1 + 3 * ω + 3
  set a2 : k := -B * ω - 5 * B - 3 * c1 * ω - 3 * c1 + 3 * ω + 3
  set l1 : MvPolynomial (Fin 3) k := C (1 : k) * X 0 + C (-ω) * X 1 + C (-1 : k) * X 2
  set l2 : MvPolynomial (Fin 3) k := C (a0 / 3) * X 0 + C (a1 / 3) * X 1 + C (a2 / 3) * X 2
  have hq2_eq : q2 = l1 * l2 := by
    apply MvPolynomial.funext; intro y
    simp only [q2, q2S2, l1, l2, a0, a1, a2, hc2_eq, hc0_div, show b = B - 2 by simp [B],
      map_add, map_sub, map_mul, map_pow, eval_C, eval_X]
    field_simp
    ring_nf
    linear_combination (-2 * B * y 0 * y 1 + 3 * B * y 1 ^ 2 - B * y 1 * y 2 +
      3 * c1 * y 0 * y 1 - 3 * c1 * y 1 ^ 2 - 3 * c1 * y 1 * y 2 -
      3 * y 0 * y 1 + 3 * y 1 ^ 2 + 3 * y 1 * y 2) * hω
  have hl2_101 : a0 / 3 * 1 + a1 / 3 * 0 + a2 / 3 * 1 = -B * (ω + 2) := by
    simp only [a0, a2]; field_simp; ring
  have hl2_101_ne : a0 / 3 * 1 + a1 / 3 * 0 + a2 / 3 * 1 ≠ 0 := by
    rw [hl2_101]; exact mul_ne_zero (neg_ne_zero.mpr hB) hω2
  have hl2_ne : a0 / 3 ≠ 0 ∨ a1 / 3 ≠ 0 ∨ a2 / 3 ≠ 0 := by
    by_contra hz; push Not at hz; exact hl2_101_ne (by simp [hz.1, hz.2.2])
  have hf_hom : f.IsHomogeneous 3 :=
    ((((isHomogeneous_Lp c0 c1 c2 _).mul (isHomogeneous_Qp)).add (isHomogeneous_Ap)).add
      ((isHomogeneous_C _ b).mul (isHomogeneous_Bp))).add
      ((isHomogeneous_C _ (1 + b)).mul (isHomogeneous_Dp))
  have hf0 : f ≠ 0 := fun h0 => by have := congrArg (eval ![0, 1, 0, 0]) h0; simp [f] at this
  have hf_irr : Irreducible f := cubic_irreducible_of_small_degree f g e he hf0 hg0 hf_hom hg hfg
  have hq2_ne : q2 ≠ 0 := by
    rw [hq2_eq]; exact mul_ne_zero (linear3_irr 1 (-ω) (-1) (Or.inl one_ne_zero)).ne_zero
      (linear3_irr (a0 / 3) (a1 / 3) (a2 / 3) hl2_ne).ne_zero
  set G : MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![X 0 * q2 - q3, X 1 * q2 - q3, X 2 * q2 - q3, -q3] g
  have hG_ne : G ≠ 0 := S2_G_ne_zero g e hg c0 c1 c2 b hfg hq2_ne
  have hG_hom : G.IsHomogeneous (e * 3) :=
    isHomogeneous_mv_aeval g e 3 hg _ fun i => by
      fin_cases i
      · exact ((isHomogeneous_X k 0).mul (q2S2_hom c0 c1 c2 b)).sub (q3S2_hom c0 c1 c2 b)
      · exact ((isHomogeneous_X k 1).mul (q2S2_hom c0 c1 c2 b)).sub (q3S2_hom c0 c1 c2 b)
      · exact ((isHomogeneous_X k 2).mul (q2S2_hom c0 c1 c2 b)).sub (q3S2_hom c0 c1 c2 b)
      · exact (q3S2_hom c0 c1 c2 b).neg
  have hG_zero : ∀ y : Fin 3 → k, eval y G = 0 →
      eval y C0 = 0 ∨ eval y l1 = 0 ∨ eval y l2 = 0 := by
    intro y hy
    rcases S2_G_zero_subset g e hg c0 c1 c2 b hfg y hy with hC | hq
    · exact Or.inl hC
    · right
      have hq' : eval y q2 = 0 := hq
      rw [hq2_eq, map_mul] at hq'; exact mul_eq_zero.mp hq'
  obtain ⟨c, a, m1, m2, hc_ne, hGeq⟩ := factor_of_zero_subset_3 G C0 l1 l2 hG_ne
    irreducible_C0_S2 (linear3_irr 1 (-ω) (-1) (Or.inl one_ne_zero))
    (linear3_irr (a0 / 3) (a1 / 3) (a2 / 3) hl2_ne) hG_zero
  have hdeg_eq : 3 * a + m1 + m2 = 3 * e := by
    have h1 : (C c * C0 ^ a * l1 ^ m1 * l2 ^ m2).IsHomogeneous (3 * a + m1 + m2) := by
      convert (((isHomogeneous_C _ c).mul ((C0S2_hom k).pow a)).mul
        ((linear3_hom 1 (-ω) (-1)).pow m1)).mul ((linear3_hom (a0 / 3) (a1 / 3) (a2 / 3)).pow m2) using 1
      ring
    have h1deg := h1.totalDegree (hGeq ▸ hG_ne)
    have h2deg := hG_hom.totalDegree hG_ne
    rw [← hGeq, h2deg] at h1deg; omega
  set l1_4 : MvPolynomial (Fin 4) k := MvPolynomial.aeval ![X 0 - X 3, X 1 - X 3, X 2 - X 3] l1
  set l2_4 : MvPolynomial (Fin 4) k := MvPolynomial.aeval ![X 0 - X 3, X 1 - X 3, X 2 - X 3] l2
  set C0_4 : MvPolynomial (Fin 4) k := MvPolynomial.aeval ![X 0 - X 3, X 1 - X 3, X 2 - X 3] C0
  set relP : MvPolynomial (Fin 4) k :=
    l1_4 ^ (e - m1) * l2_4 ^ (e - m2) * g - C c * C0_4 ^ a * l1_4 ^ (m1 - e) * l2_4 ^ (m2 - e)
  have hrel_all : ∀ x : Fin 4 → k, eval x f = 0 → eval x relP = 0 := by
    refine vanish_on_all_of_vanish_on_compl f (l1_4 * l2_4) relP hf_irr ?_ ?_
    · refine not_dvd_of_totalDegree_lt f (l1_4 * l2_4) ?_ ?_
      · intro hz
        have hq0 : q2 = 0 := MvPolynomial.funext fun y => by
          have hv := congrArg (eval ![y 0, y 1, y 2, 0]) hz
          dsimp only [l1_4, l2_4] at hv
          rw [map_mul, eval_mv_aeval_4, eval_mv_aeval_4] at hv
          have hv0 : eval ![y 0, y 1, y 2, 0] (0 : MvPolynomial (Fin 4) k) = 0 := map_zero _
          rw [hv0] at hv
          have h1 : eval (fun i => eval ![y 0, y 1, y 2, 0] ((![X 0 - X 3, X 1 - X 3, X 2 - X 3] : Fin 3 → MvPolynomial (Fin 4) k) i)) l1 = eval y l1 :=
            congrArg (fun v => eval v l1) (by funext i; match i with | 0 => simp | 1 => simp | 2 => simp)
          have h2 : eval (fun i => eval ![y 0, y 1, y 2, 0] ((![X 0 - X 3, X 1 - X 3, X 2 - X 3] : Fin 3 → MvPolynomial (Fin 4) k) i)) l2 = eval y l2 :=
            congrArg (fun v => eval v l2) (by funext i; match i with | 0 => simp | 1 => simp | 2 => simp)
          rw [h1, h2] at hv
          rw [hq2_eq, map_mul, map_zero]
          exact hv
        exact hq2_ne hq0
      · rw [hf_hom.totalDegree hf0]
        have hle : (l1_4 * l2_4).totalDegree ≤ 2 :=
          (MvPolynomial.totalDegree_mul _ _).trans (by
            have h1 : l1_4.totalDegree ≤ 1 := (isHomogeneous_mv_aeval l1 1 1 (linear3_hom _ _ _) _
              fun i => by fin_cases i <;> exact (isHomogeneous_X k _).sub (isHomogeneous_X k 3)).totalDegree_le
            have h2 : l2_4.totalDegree ≤ 1 := (isHomogeneous_mv_aeval l2 1 1 (linear3_hom _ _ _) _
              fun i => by fin_cases i <;> exact (isHomogeneous_X k _).sub (isHomogeneous_X k 3)).totalDegree_le
            omega)
        omega
    · intro x hx hne
      set y : Fin 3 → k := ![x 0 - x 3, x 1 - x 3, x 2 - x 3]
      have hev1 : eval x l1_4 = eval y l1 := by simp [l1_4, l1, y]
      have hev2 : eval x l2_4 = eval y l2 := by simp [l2_4, l2, y]
      have hevC : eval x C0_4 = eval y C0 := by simp [C0_4, C0, C0S2, y]
      rw [map_mul] at hne
      have h1ne : eval y l1 ≠ 0 := fun hz => hne (by rw [hev1, hz, zero_mul])
      have h2ne : eval y l2 ≠ 0 := fun hz => hne (by rw [hev2, hz, mul_zero])
      have hq2ne : eval y q2 ≠ 0 := by rw [hq2_eq, map_mul]; exact mul_ne_zero h1ne h2ne
      have hf_y : x 3 * eval y q2 + eval y q3 = 0 := by
        rw [← S2_f_shift c0 c1 c2 b (x 0 - x 3) (x 1 - x 3) (x 2 - x 3) (x 3)]
        exact (congrArg (fun v => eval v f) (by funext i; fin_cases i <;> simp)).trans hx
      have hq3y : eval y q3 = -x 3 * eval y q2 := by linear_combination hf_y
      have hGval := congrArg (eval y) hGeq
      rw [eval_mv_aeval_3] at hGval
      have hvec : (fun i => eval y
          ((![X 0 * q2 - q3, X 1 * q2 - q3, X 2 * q2 - q3, -q3] :
            Fin 4 → MvPolynomial (Fin 3) k) i)) = eval y q2 • x := by
        funext i; fin_cases i <;> simp [y, hq3y] <;> ring
      rw [hvec, eval_smul_hom g e hg, hq2_eq, map_mul, mul_pow] at hGval
      simp only [map_mul, map_pow, eval_C] at hGval
      have hGval' : eval y l1 ^ e * (eval y l2 ^ e * eval x g) =
          c * eval y C0 ^ a * eval y l1 ^ m1 * eval y l2 ^ m2 := by linear_combination hGval
      have h1 : eval y l1 ^ (e - m1) * eval y l2 ^ (e - m2) * eval x g =
          c * eval y C0 ^ a * eval y l1 ^ (m1 - e) * eval y l2 ^ (m2 - e) := by
        have hmin1 : eval y l1 ^ min e m1 ≠ 0 := pow_ne_zero _ h1ne
        have hmin2 : eval y l2 ^ min e m2 ≠ 0 := pow_ne_zero _ h2ne
        apply mul_left_cancel₀ (mul_ne_zero hmin1 hmin2)
        have ha1 : min e m1 + (e - m1) = e := by omega
        have ha2 : min e m1 + (m1 - e) = m1 := by omega
        have hb1 : min e m2 + (e - m2) = e := by omega
        have hb2 : min e m2 + (m2 - e) = m2 := by omega
        calc (eval y l1 ^ min e m1 * eval y l2 ^ min e m2) *
              (eval y l1 ^ (e - m1) * eval y l2 ^ (e - m2) * eval x g)
            = eval y l1 ^ (min e m1 + (e - m1)) * eval y l2 ^ (min e m2 + (e - m2)) * eval x g := by
                rw [pow_add, pow_add]; ring
          _ = eval y l1 ^ e * (eval y l2 ^ e * eval x g) := by rw [ha1, hb1]; ring
          _ = c * eval y C0 ^ a * eval y l1 ^ m1 * eval y l2 ^ m2 := hGval'
          _ = c * eval y C0 ^ a * eval y l1 ^ (min e m1 + (m1 - e)) *
              eval y l2 ^ (min e m2 + (m2 - e)) := by rw [ha2, hb2]
          _ = (eval y l1 ^ min e m1 * eval y l2 ^ min e m2) *
              (c * eval y C0 ^ a * eval y l1 ^ (m1 - e) * eval y l2 ^ (m2 - e)) := by
                rw [pow_add, pow_add]; ring
      simp only [relP, map_sub, map_mul, map_pow, eval_C, hev1, hev2, hevC]
      exact sub_eq_zero.mpr h1
  have h1010_ne : (![1, 0, 1, 0] : Fin 4 → k) ≠ 0 := fun hz => by
    have := congrFun hz 0; simp at this
  have h1010_f : eval ![1, 0, 1, 0] f = 0 := by
    simp only [f, map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have h1010_g : eval ![1, 0, 1, 0] g ≠ 0 := fun hz => by
    have hA := (onC_iff _ |>.mp ((hfg _ h1010_ne).mp ⟨h1010_f, hz⟩)).2.2.1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hA
    norm_num at hA
  have h1010_rel := hrel_all ![1, 0, 1, 0] h1010_f
  have h1010_l1 : eval ![1, 0, 1, 0] l1_4 = 0 := by simp [l1_4, l1]
  have h1010_l2 : eval ![1, 0, 1, 0] l2_4 ≠ 0 := by
    have : eval ![1, 0, 1, 0] l2_4 = a0 / 3 * 1 + a1 / 3 * 0 + a2 / 3 * 1 := by
      simp [l2_4, l2]
    rwa [this]
  have h1010_C0 : eval ![1, 0, 1, 0] C0_4 = 0 := by simp [C0_4, C0, C0S2]
  simp only [relP, map_sub, map_mul, map_pow, eval_C, h1010_l1, h1010_C0] at h1010_rel
  have hlift_l2 : ∀ y0 y1 y2 : k, (y0 ≠ 0 ∨ y1 ≠ 0 ∨ y2 ≠ 0) →
      eval ![y0, y1, y2] l2 = 0 → eval ![y0, y1, y2] q3 = 0 →
      ∃ y3 : k, eval ![y0 + y3, y1 + y3, y2 + y3, y3] f = 0 ∧
        eval ![y0 + y3, y1 + y3, y2 + y3, y3] g ≠ 0 := by
    intro y0 y1 y2 hy hl2_0 hq3_0
    obtain ⟨y3, hx_ne, hx_notC⟩ := exists_y3_not_onC y0 y1 y2 hy
    have hfx : eval ![y0 + y3, y1 + y3, y2 + y3, y3] f = 0 := by
      rw [S2_f_shift]; change y3 * eval ![y0, y1, y2] q2 + eval ![y0, y1, y2] q3 = 0
      rw [hq2_eq, map_mul, hl2_0, hq3_0]; ring
    exact ⟨y3, hfx, fun hgx => hx_notC ((hfg _ hx_ne).mp ⟨hfx, hgx⟩)⟩
  by_cases hm1 : e ≤ m1
  · by_cases hm2 : e ≤ m2
    ·
      have hr : eval ![1, 0, 1, 0] g =
          c * (0 : k) ^ a * (0 : k) ^ (m1 - e) * eval ![1, 0, 1, 0] l2_4 ^ (m2 - e) := by
        have := sub_eq_zero.mp h1010_rel
        simpa [Nat.sub_eq_zero_of_le hm1, Nat.sub_eq_zero_of_le hm2] using this
      by_cases ha0 : a = 0 ∧ m1 = e
      · rcases ha0 with ⟨ha0_eq, hm1_eq⟩
        have hm2_gt : 0 < m2 - e := by omega
        obtain ⟨va, vb, hli_v, hvl_v, hwl_v⟩ := ker_basis_3 (a0 / 3) (a1 / 3) (a2 / 3) hl2_ne
        set v0 := va 0; set v1 := va 1; set v2 := va 2
        set w0 := vb 0; set w1 := vb 1; set w2 := vb 2
        have hvl : a0 / 3 * v0 + a1 / 3 * v1 + a2 / 3 * v2 = 0 := hvl_v
        have hwl : a0 / 3 * w0 + a1 / 3 * w1 + a2 / 3 * w2 = 0 := hwl_v
        have hli : ∀ u v : k, u * v0 + v * w0 = 0 ∧ u * v1 + v * w1 = 0 ∧ u * v2 + v * w2 = 0 →
            u = 0 ∧ v = 0 := fun u v ⟨h0, h1, h2⟩ => hli_v u v (by
          funext i; match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2)
        have hex_P : ∃ y0 y1 y2 : k, (y0 ≠ 0 ∨ y1 ≠ 0 ∨ y2 ≠ 0) ∧
            eval ![y0, y1, y2] l2 = 0 ∧ eval ![y0, y1, y2] q3 = 0 := by
          by_cases h0 : eval ![v0, v1, v2] q3 = 0
          · exact ⟨v0, v1, v2, by
              by_contra hz; push Not at hz; exact one_ne_zero (hli 1 0 ⟨by simp [hz.1], by simp [hz.2.1], by simp [hz.2.2]⟩).1,
              by simpa [l2] using hvl, h0⟩
          · set Pq3 : Polynomial k := MvPolynomial.aeval
              ![Polynomial.C v0 * Polynomial.X + Polynomial.C w0,
                Polynomial.C v1 * Polynomial.X + Polynomial.C w1,
                Polynomial.C v2 * Polynomial.X + Polynomial.C w2] q3
            have hdl : Pq3.natDegree ≤ 3 :=
              (poly_natDegree_aeval_le q3 3 1 (q3S2_hom c0 c1 c2 b) _ fun i => by
                fin_cases i <;> exact (Polynomial.natDegree_add_le _ _).trans (max_le
                  (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))).trans (by simp)
            have hlc : Pq3.coeff 3 = eval ![v0, v1, v2] q3 := by
              set Qrev : Polynomial k := MvPolynomial.aeval
                ![Polynomial.C v0 + Polynomial.C w0 * Polynomial.X,
                  Polynomial.C v1 + Polynomial.C w1 * Polynomial.X,
                  Polynomial.C v2 + Polynomial.C w2 * Polynomial.X] q3
              have hQeq : Qrev = Polynomial.reflect 3 Pq3 := by
                apply Polynomial.eq_of_infinite_eval_eq
                refine infinite_ne_zero.mono fun t ht => ?_
                have : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
                have h1 := Polynomial.eval₂_reflect_mul_pow (RingHom.id k) t⁻¹ 3 Pq3 hdl
                simp only [invOf_eq_inv, inv_inv, RingHom.id_apply, Polynomial.eval₂_id] at h1
                have h3 : (Polynomial.reflect 3 Pq3).eval t = t ^ 3 * Pq3.eval t⁻¹ := by
                  rw [← h1, mul_left_comm, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
                change Qrev.eval t = (Polynomial.reflect 3 Pq3).eval t
                rw [h3, eval_poly_aeval_3, eval_poly_aeval_3, ← eval_smul_hom_3 q3 3 (q3S2_hom c0 c1 c2 b) t]
                exact congrArg (fun u => eval u q3) (by
                  funext i; match i with
                  | 0 => simp only [Matrix.cons_val_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]; rw [mul_add, mul_left_comm t _ t⁻¹, mul_inv_cancel₀ ht, mul_one]; ring
                  | 1 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]; (first | rw [mul_add, mul_left_comm t _ t⁻¹, mul_inv_cancel₀ ht, mul_one]; ring | rw [mul_left_comm t _ t⁻¹, mul_inv_cancel₀ ht, mul_one] | ring)
                  | 2 => simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]; (first | rw [mul_add, mul_left_comm t _ t⁻¹, mul_inv_cancel₀ ht, mul_one]; ring | rw [mul_left_comm t _ t⁻¹, mul_inv_cancel₀ ht, mul_one] | ring))
              have := congrArg (Polynomial.coeff · 0) hQeq
              rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect,
                Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero, eval_poly_aeval_3] at this
              rw [← this]; exact congrArg (fun u => eval u q3) (by funext i; fin_cases i <;> simp)
            have hnd : Pq3.natDegree = 3 := le_antisymm hdl (Polynomial.le_natDegree_of_ne_zero (by rwa [hlc]))
            obtain ⟨u, hu⟩ := IsAlgClosed.exists_root Pq3 (by
              rw [Polynomial.degree_eq_natDegree (fun hz => by rw [hz, Polynomial.natDegree_zero] at hnd; omega), hnd]
              norm_num)
            rw [Polynomial.IsRoot.def, eval_poly_aeval_3] at hu
            exact ⟨v0 * u + w0, v1 * u + w1, v2 * u + w2, by
              by_contra hz; push Not at hz
              exact one_ne_zero (hli u 1 ⟨by linear_combination hz.1, by linear_combination hz.2.1, by linear_combination hz.2.2⟩).2,
              by simp [l2]; linear_combination u * hvl + hwl,
              (congrArg (fun u' => eval u' q3) (by funext i; fin_cases i <;> simp)).trans hu⟩
        obtain ⟨y0, y1, y2, hy, hl2_0, hq3_0⟩ := hex_P
        obtain ⟨y3, hfx, hgx⟩ := hlift_l2 y0 y1 y2 hy hl2_0 hq3_0
        have hrP := hrel_all ![y0 + y3, y1 + y3, y2 + y3, y3] hfx
        have hl2x : eval ![y0 + y3, y1 + y3, y2 + y3, y3] l2_4 = 0 := by simpa [l2_4, l2] using hl2_0
        simp [relP, hl2x, zero_pow hm2_gt.ne', ha0_eq, hm1_eq, Nat.sub_eq_zero_of_le hm2] at hrP
        exact hgx hrP
      · have hrhs0 : c * (0 : k) ^ a * (0 : k) ^ (m1 - e) * eval ![1, 0, 1, 0] l2_4 ^ (m2 - e) = 0 := by
          by_cases ha : a = 0
          · have hm1_gt : 0 < m1 - e := by omega
            simp [zero_pow hm1_gt.ne']
          · simp [zero_pow ha]
        exact h1010_g (hr.trans hrhs0)
    ·
      have hr : eval ![1, 0, 1, 0] l2_4 ^ (e - m2) * eval ![1, 0, 1, 0] g =
          c * (0 : k) ^ a * (0 : k) ^ (m1 - e) := by
        have := sub_eq_zero.mp h1010_rel
        simpa [Nat.sub_eq_zero_of_le hm1, Nat.sub_eq_zero_of_le (le_of_not_ge hm2)] using this
      have hrhs0 : c * (0 : k) ^ a * (0 : k) ^ (m1 - e) = 0 := by
        by_cases ha : a = 0
        · have hm1_gt : 0 < m1 - e := by omega
          simp [zero_pow hm1_gt.ne']
        · simp [zero_pow ha]
      exact mul_ne_zero (pow_ne_zero _ h1010_l2) h1010_g (hr.trans hrhs0)
  ·
    set P1 : Fin 3 → k := ![3 + ω * B * (ω + 2), B * (ω + 2), 3]
    have hP1_l1 : eval P1 l1 = 0 := by
      dsimp only [l1, P1]; simp only [map_add, map_sub, map_mul, eval_C, eval_X]
      change 1 * (3 + ω * B * (ω + 2)) + -ω * (B * (ω + 2)) + -1 * 3 = 0; ring
    have hP1_q3 : eval P1 q3 = 0 := by
      simp only [P1, q3, q3S2, hc2_eq, hc0_div, show b = B - 2 by simp [B],
        map_add, map_sub, map_mul, map_pow, eval_C, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      linear_combination (b + 2) ^ 2 * (ω + 2) ^ 2 * (2 * b - 3 * c1 + 4) * hω
    have hP1_C0 : eval P1 C0 ≠ 0 := by
      have : eval P1 C0 = 3 * B ^ 3 * (2 * ω + 1) := by
        simp only [P1, C0, C0S2, map_sub, map_add, map_mul, map_pow, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination (B ^ 3 * (ω + 5) - 3 * B ^ 2 * (ω + 2) ^ 2) * hω
      rw [this]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hB)) h2ω1
    obtain ⟨y3, hx_ne, hx_notC⟩ := exists_y3_not_onC (P1 0) (P1 1) (P1 2)
      (Or.inr (Or.inr (show P1 2 ≠ 0 by simp [P1])))
    have hfx : eval ![P1 0 + y3, P1 1 + y3, P1 2 + y3, y3] f = 0 := by
      have hP1eq : (![P1 0, P1 1, P1 2] : Fin 3 → k) = P1 := by funext i; fin_cases i <;> rfl
      have hsh := S2_f_shift c0 c1 c2 b (P1 0) (P1 1) (P1 2) y3
      rw [hP1eq] at hsh
      rw [show f = Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k from rfl, hsh]
      change y3 * eval P1 q2 + eval P1 q3 = 0
      rw [hq2_eq, map_mul, hP1_l1, hP1_q3]; ring
    have hP1_rel := hrel_all ![P1 0 + y3, P1 1 + y3, P1 2 + y3, y3] hfx
    have hl1x : eval ![P1 0 + y3, P1 1 + y3, P1 2 + y3, y3] l1_4 = 0 := by simpa [l1_4, l1] using hP1_l1
    have hC0x : eval ![P1 0 + y3, P1 1 + y3, P1 2 + y3, y3] C0_4 = eval P1 C0 := by simp [C0_4, C0, C0S2, P1]
    simp only [relP, map_sub, map_mul, map_pow, eval_C, hl1x, hC0x, zero_pow (by omega : e - m1 ≠ 0),
      zero_mul] at hP1_rel
    by_cases hm2 : e ≤ m2
    ·
      by_cases hP1_l2 : eval P1 l2 = 0
      ·
        have hl1_P2_ex : ∃ y0 y1 y2 : k, (y0 ≠ 0 ∨ y1 ≠ 0 ∨ y2 ≠ 0) ∧
            eval ![y0, y1, y2] l2 = 0 ∧ eval ![y0, y1, y2] q3 = 0 ∧ eval ![y0, y1, y2] l1 ≠ 0 := by
          have hc1_sp : c1 = B + ω * (B / 3 + 1) := by
            have hlin : -3 * B * (-3 * B * ω - 2 * B + 3 * c1 * ω + 3 * c1 + 3) = 0 := by
              have : eval P1 l2 = -B * (-3 * B * ω - 2 * B + 3 * c1 * ω + 3 * c1 + 3) := by
                simp only [P1, l2, a0, a1, a2, map_add, map_mul, eval_C, eval_X,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                have hω4 : ω ^ 4 = ω := by linear_combination ω * hω3
                field_simp; ring_nf; simp only [hω4, hω3, hω_sq]; ring
              linear_combination 3 * (hP1_l2.symm.trans this).symm
            have h0 : -3 * B * ω - 2 * B + 3 * c1 * ω + 3 * c1 + 3 = 0 :=
              (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero (by norm_num) hB)
            have hmul : 3 * (c1 - (B + ω * (B / 3 + 1))) = 0 := by
              linear_combination -ω * h0 + (3 * c1 - 3 * B) * hω
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by norm_num))
          by_cases ha0_0 : a0 = 0
          · exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [l2, ha0_0], by simp [q3, q3S2], by simp [l1]⟩
          ·
            set Pt : Polynomial k := MvPolynomial.aeval
              ![Polynomial.C (-a1) * Polynomial.X + Polynomial.C (-a2),
                Polynomial.C a0 * Polynomial.X,
                Polynomial.C a0] q3
            have hP_l1 : ∀ t : k, eval ![-(a1 * t + a2), a0 * t, a0] l1 =
                -(a1 + ω * a0) * t - (a2 + a0) := by
              intro t; simp [l1]; ring
            have ha0_sp : a0 = B + ω * (B - 3) - 6 := by
              simp only [a0, hc1_sp]; ring_nf; linear_combination (B + 3) * hω
            have h1_P : eval ![-(a1 * (B * (ω + 2) / 3) + a2), a0 * (B * (ω + 2) / 3), a0] l1 = 0 := by
              simp only [l1, a1, a2, hc1_sp, ha0_sp, map_add, map_mul, eval_C, eval_X,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              field_simp
              ring_nf
              have hω4 : ω ^ 4 = ω := by linear_combination ω * hω3
              simp only [hω4, hω3, hω_sq]; ring
            set r0 : k := B * (ω + 2) / 3
            have hdl : Pt.natDegree ≤ 3 :=
              (poly_natDegree_aeval_le q3 3 1 (q3S2_hom c0 c1 c2 b) _ fun i => by
                fin_cases i
                · exact (Polynomial.natDegree_add_le _ _).trans (max_le
                    (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
                · exact Polynomial.natDegree_mul_le.trans (by simp)
                · simp).trans (by simp)
            have hlc_eq : Pt.coeff 3 = a0 ^ 3 := by
              set Qrev : Polynomial k := MvPolynomial.aeval
                ![Polynomial.C (-a1) + Polynomial.C (-a2) * Polynomial.X,
                  Polynomial.C a0,
                  Polynomial.C a0 * Polynomial.X] q3
              have hQeq : Qrev = Polynomial.reflect 3 Pt := by
                apply Polynomial.eq_of_infinite_eval_eq
                refine infinite_ne_zero.mono fun t ht => ?_
                have : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
                have h1 := Polynomial.eval₂_reflect_mul_pow (RingHom.id k) t⁻¹ 3 Pt hdl
                simp only [invOf_eq_inv, inv_inv, RingHom.id_apply, Polynomial.eval₂_id] at h1
                have h3 : (Polynomial.reflect 3 Pt).eval t = t ^ 3 * Pt.eval t⁻¹ := by
                  rw [← h1, mul_left_comm, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
                change Qrev.eval t = (Polynomial.reflect 3 Pt).eval t
                rw [h3, eval_poly_aeval_3, eval_poly_aeval_3, ← eval_smul_hom_3 q3 3 (q3S2_hom c0 c1 c2 b) t]
                exact congrArg (fun u => eval u q3) (by
                  funext i; match i with
                  | 0 => simp only [Matrix.cons_val_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]; rw [mul_add, mul_left_comm t _ t⁻¹, mul_inv_cancel₀ ht, mul_one]; ring
                  | 1 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]; (first | rw [mul_add, mul_left_comm t _ t⁻¹, mul_inv_cancel₀ ht, mul_one]; ring | rw [mul_left_comm t _ t⁻¹, mul_inv_cancel₀ ht, mul_one] | ring)
                  | 2 => simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]; (first | rw [mul_add, mul_left_comm t _ t⁻¹, mul_inv_cancel₀ ht, mul_one]; ring | rw [mul_left_comm t _ t⁻¹, mul_inv_cancel₀ ht, mul_one] | ring))
              have := congrArg (Polynomial.coeff · 0) hQeq
              rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect,
                Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero, eval_poly_aeval_3] at this
              rw [← this]; simp [q3, q3S2]
            have hnot_cube : Pt ≠ Polynomial.C (a0 ^ 3) * (Polynomial.X - Polynomial.C r0) ^ 3 := by
              intro heq
              have h_p1 : Pt.eval (r0 + 1) - a0 ^ 3 = 0 := by
                have := congrArg (Polynomial.eval (r0 + 1)) heq
                simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                  Polynomial.eval_C, Polynomial.eval_X, add_sub_cancel_left, one_pow, mul_one] at this
                exact sub_eq_zero.mpr this
              have h_m1 : Pt.eval (r0 - 1) + a0 ^ 3 = 0 := by
                have := congrArg (Polynomial.eval (r0 - 1)) heq
                simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                  Polynomial.eval_C, Polynomial.eval_X] at this
                have h1 : (r0 - 1 - r0 : k) ^ 3 = -1 := by ring
                rw [h1] at this; linear_combination this
              set s := B / 3
              have hs_ne : s ≠ 0 := div_ne_zero hB (by norm_num)
              have hBs : B = 3 * s := by dsimp only [s]; field_simp
              have hc0_sp : c0 = s + ω * (s - 1) - 1 := by
                rw [hc0_div, hc1_sp, hBs]; field_simp; ring_nf; rw [hω_sq]; ring
              have hc1_s : c1 = 3 * s + ω * (s + 1) := by rw [hc1_sp, hBs]
              have hc2_sp : c2 = -s + ω * (1 - 4 * s) + 1 := by
                rw [hc2_eq, hc0_sp]; ring
              have ha0_s : a0 = 3 * s + ω * (3 * s - 3) - 6 := by rw [ha0_sp, hBs]
              have ha1_sp : a1 = 3 * s + 3 * ω + 6 := by
                dsimp only [a1]; rw [hc1_sp, hBs]; ring_nf; rw [hω_sq]; ring
              have ha2_sp : a2 = -21 * s + ω * (3 - 12 * s) + 6 := by
                dsimp only [a2]; rw [hc1_sp, hBs]; ring_nf; rw [hω_sq]; ring
              have hr0_s : r0 = s * (ω + 2) := by dsimp only [r0]; rw [hBs]; ring
              have hω4 : ω ^ 4 = ω := by linear_combination ω * hω3
              have hω5 : ω ^ 5 = -ω - 1 := by linear_combination ω ^ 2 * hω3 + hω
              have hPt_ev : ∀ u : k, Pt.eval u =
                  (a0 * u) ^ 3 + (b + 1) * a0 ^ 3 - b * (-(a1 * u + a2)) * a0 ^ 2 -
                  c0 * (-(a1 * u + a2)) * (a0 * u) * a0 - c1 * (a0 * u) ^ 2 * a0 -
                  c2 * (a0 * u) * a0 ^ 2 - (-(a1 * u + a2)) ^ 2 * a0 := by
                intro u; dsimp only [Pt]; rw [eval_poly_aeval_3]
                have hx : (fun i => ((![Polynomial.C (-a1) * Polynomial.X + Polynomial.C (-a2),
                    Polynomial.C a0 * Polynomial.X, Polynomial.C a0] : Fin 3 → Polynomial k) i).eval u) =
                    ![-(a1 * u + a2), a0 * u, a0] := by
                  funext i; match i with | 0 => simp; ring | 1 => simp | 2 => simp
                rw [hx]; dsimp only [q3, q3S2]
                simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_X,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Matrix.head_cons, Matrix.tail_cons]
              have hep1 : Pt.eval (r0 + 1) - a0 ^ 3 =
                  -27 * s * (3 * s ^ 4 * ω + 3 * s ^ 4 - 4 * s ^ 3 * ω - 8 * s ^ 3 -
                    6 * s ^ 2 - 6 * s * ω + 15 * s - 9) := by
                rw [hPt_ev, show b = 3 * s - 2 by dsimp only [B] at hBs; linear_combination -hBs,
                  hc0_sp, hc1_s, hc2_sp, ha0_s, ha1_sp, ha2_sp, hr0_s]
                linear_combination (243 * s ^ 5 - 891 * s ^ 4 + 108 * s ^ 3 + 1377 * s ^ 2 - 459 * s +
                  ω ^ 3 * (81 * s ^ 5 - 216 * s ^ 4 + 162 * s ^ 3 - 27 * s ^ 2) +
                  ω ^ 2 * (351 * s ^ 5 - 972 * s ^ 4 + 621 * s ^ 3 + 81 * s ^ 2 - 54 * s) +
                  ω * (513 * s ^ 5 - 1566 * s ^ 4 + 675 * s ^ 3 + 837 * s ^ 2 - 297 * s)) * hω
              have hem1 : Pt.eval (r0 - 1) + a0 ^ 3 =
                  27 * s * (3 * s ^ 4 * ω + 3 * s ^ 4 - 8 * s ^ 3 * ω - 16 * s ^ 3 +
                    24 * s ^ 2 + 6 * s * ω - 15 * s + 9) := by
                rw [hPt_ev, show b = 3 * s - 2 by dsimp only [B] at hBs; linear_combination -hBs,
                  hc0_sp, hc1_s, hc2_sp, ha0_s, ha1_sp, ha2_sp, hr0_s]
                linear_combination (-135 * s ^ 5 + 783 * s ^ 4 - 1458 * s ^ 3 + 1161 * s ^ 2 - 459 * s +
                  ω ^ 3 * (27 * s ^ 5 - 54 * s ^ 4 + 27 * s ^ 2) +
                  ω ^ 2 * (27 * s ^ 5 - 54 * s ^ 4 - 135 * s ^ 3 + 243 * s ^ 2 - 54 * s) +
                  ω * (-135 * s ^ 5 + 540 * s ^ 4 - 891 * s ^ 3 + 837 * s ^ 2 - 297 * s)) * hω
              have hcd2 : 2 * s ^ 3 * ω + 4 * s ^ 3 - 15 * s ^ 2 - 6 * s * ω + 15 * s - 9 = 0 := by
                have : -54 * s * (2 * s ^ 3 * ω + 4 * s ^ 3 - 15 * s ^ 2 - 6 * s * ω + 15 * s - 9) = 0 := by
                  linear_combination -hep1 - hem1 + h_p1 + h_m1
                exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hs_ne)
              have hcd1 : s ^ 2 * ω + s ^ 2 - 2 * s * ω - 4 * s + 3 = 0 := by
                have : -162 * s ^ 3 * (s ^ 2 * ω + s ^ 2 - 2 * s * ω - 4 * s + 3) = 0 := by
                  linear_combination -hep1 + hem1 + h_p1 - h_m1
                exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hs_ne))
              have hr1 : s ^ 2 - 3 * s + 3 = 0 := by
                have : -3 * (s ^ 2 - 3 * s + 3) = 0 := by
                  linear_combination hcd2 + (2 * ω + 4) * s * ω * hcd1 -
                    (4 * s ^ 3 - 12 * s ^ 2 + 6 * s + ω * (2 * s ^ 3 - 4 * s ^ 2)) * hω
                exact (mul_eq_zero.mp this).resolve_left (by norm_num)
              have hr2 : (2 * ω + 1) * s - 3 * (ω + 1) = 0 := by
                linear_combination -ω * hcd1 - hr1 + (s ^ 2 - 2 * s) * hω
              have hs_val : s = 1 - ω := by
                have : 3 * (s - (1 - ω)) = 0 := by
                  linear_combination -(2 * ω + 1) * hr2 + (4 * s - 6) * hω
                exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))
              exact ha0_0 (by rw [ha0_s, hs_val]; linear_combination -3 * hω)
            have hnd : Pt.natDegree = 3 :=
              le_antisymm hdl (Polynomial.le_natDegree_of_ne_zero (by rw [hlc_eq]; exact pow_ne_zero 3 ha0_0))
            by_contra hall; push Not at hall
            apply hnot_cube
            have hcard := IsAlgClosed.card_roots_eq_natDegree (p := Pt)
            rw [hnd] at hcard
            obtain ⟨r1, r2, r3, hroots⟩ := Multiset.card_eq_three.mp hcard
            have hfac : Pt = Polynomial.C (a0 ^ 3) *
                ((Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
                  (Polynomial.X - Polynomial.C r3)) := by
              have hsp := (IsAlgClosed.splits Pt).eq_prod_roots
              rw [hroots] at hsp
              have hlc : Pt.leadingCoeff = a0 ^ 3 := by rw [Polynomial.leadingCoeff, hnd, hlc_eq]
              rw [hlc] at hsp; simpa [mul_assoc] using hsp
            have hrr : ∀ r : k, Pt.eval r = 0 → r = r0 := by
              intro r hr
              rw [eval_poly_aeval_3] at hr
              have hl2_r : eval ![-(a1 * r + a2), a0 * r, a0] l2 = 0 := by simp [l2]; ring
              have hl1_r := hall (-(a1 * r + a2)) (a0 * r) a0 (Or.inr (Or.inr ha0_0)) hl2_r
                ((congrArg (fun u => eval u q3) (by funext i; fin_cases i <;> simp <;> ring)).trans hr)
              have : eval ![-(a1 * r + a2), a0 * r, a0] l1 = -9 * (r - r0) := by
                simp only [l1, r0, a1, a2, hc1_sp, ha0_sp, map_add, map_mul, eval_C, eval_X,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                field_simp
                ring_nf
                have hω4 : ω ^ 4 = ω := by linear_combination ω * hω3
                have hω5 : ω ^ 5 = -ω - 1 := by linear_combination ω ^ 2 * hω3 + hω
                simp only [hω5, hω4, hω3, hω_sq]; ring
              rw [this] at hl1_r
              exact sub_eq_zero.mp ((mul_eq_zero.mp hl1_r).resolve_left (by norm_num))
            rw [hfac, hrr r1 (by rw [hfac]; simp), hrr r2 (by rw [hfac]; simp), hrr r3 (by rw [hfac]; simp)]
            ring
        by_cases hm2_eq : m2 = e
        · simp only [Nat.sub_eq_zero_of_le (by omega : m1 ≤ e), hm2_eq, Nat.sub_self,
            pow_zero, mul_one, zero_mul] at hP1_rel
          exact mul_ne_zero hc_ne (pow_ne_zero a hP1_C0) (by linear_combination -hP1_rel)
        · have hm2_gt : 0 < m2 - e := by omega
          obtain ⟨y0, y1, y2, hy, hl2_0, hq3_0, hl1_ne⟩ := hl1_P2_ex
          obtain ⟨y3, hfx, hgx⟩ := hlift_l2 y0 y1 y2 hy hl2_0 hq3_0
          have hrP := hrel_all ![y0 + y3, y1 + y3, y2 + y3, y3] hfx
          have hl1x : eval ![y0 + y3, y1 + y3, y2 + y3, y3] l1_4 ≠ 0 := by simpa [l1_4, l1] using hl1_ne
          have hl2x : eval ![y0 + y3, y1 + y3, y2 + y3, y3] l2_4 = 0 := by simpa [l2_4, l2] using hl2_0
          simp only [relP, map_sub, map_mul, map_pow, eval_C, hl2x,
            Nat.sub_eq_zero_of_le hm2, Nat.sub_eq_zero_of_le (by omega : m1 ≤ e),
            pow_zero, mul_one] at hrP
          have hrhs0 : c * eval ![y0 + y3, y1 + y3, y2 + y3, y3] C0_4 ^ a * (0 : k) ^ (m2 - e) = 0 := by
            simp [zero_pow hm2_gt.ne']
          exact mul_ne_zero (pow_ne_zero _ hl1x) hgx ((sub_eq_zero.mp hrP).trans hrhs0)
      · have hrhs_ne : c * eval P1 C0 ^ a * eval ![P1 0 + y3, P1 1 + y3, P1 2 + y3, y3] l2_4 ^ (m2 - e) ≠ 0 := by
          have : eval ![P1 0 + y3, P1 1 + y3, P1 2 + y3, y3] l2_4 = eval P1 l2 := by simp [l2_4, l2, P1]
          rw [this]; exact mul_ne_zero (mul_ne_zero hc_ne (pow_ne_zero a hP1_C0)) (pow_ne_zero _ hP1_l2)
        simp only [Nat.sub_eq_zero_of_le (by omega : m1 ≤ e), pow_zero, mul_one, zero_mul] at hP1_rel
        exact hrhs_ne (by linear_combination -hP1_rel)
    ·
      simp only [Nat.sub_eq_zero_of_le (by omega : m1 ≤ e),
        Nat.sub_eq_zero_of_le (le_of_not_ge hm2), pow_zero, mul_one, zero_mul] at hP1_rel
      exact mul_ne_zero hc_ne (pow_ne_zero a hP1_C0) (by linear_combination -hP1_rel)

/-- Sporadic double-root branch of `case3_S2_b2`, routed into `case3_S2_c2`. -/
theorem case3_S2_b2_double {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 3 ≤ e) (hg : g.IsHomogeneous e) (hg0 : g ≠ 0)
    (c0 c1 c2 c3 b ω s' : k) (hB : b + 2 ≠ 0) (hω : ω ^ 2 + ω + 1 = 0) (hs'2 : s' ^ 2 = 3)
    (hB_sp : b + 2 = 27 + 15 * s')
    (hc0_sp : c0 = -2 * ω + s' * (-ω - 2) - 3)
    (hc1_sp : c1 = 20 * ω + s' * (11 * ω + 4) + 8)
    (hc2_sp : c2 = -25 * ω + s' * (2 - 14 * ω) + 3)
    (hc3_sp : c3 = 7 * ω + s' * (4 * ω + 11) + 19)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 c3 * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k) = 0 ∧
        eval x g = 0) ↔ OnMacaulayQuartic x)) : False := by
  have hω_sq : ω ^ 2 = -ω - 1 := by linear_combination hω
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  set tC : k := ω * (s' - 2)
  have htC_ne : tC ≠ 0 := mul_ne_zero (fun hz => by rw [hz] at hω; norm_num at hω)
    (fun hz => by rw [show s' = 2 by linear_combination hz] at hs'2; norm_num at hs'2)
  have hbtC : (1 + b) * tC ^ 3 = -1 := by
    have htC3 : tC ^ 3 = 15 * s' - 26 := by
      have hs3 : s' ^ 3 = 3 * s' := by linear_combination s' * hs'2
      simp only [tC]; ring_nf; rw [hω3, hs3, hs'2]; ring
    rw [show 1 + b = 26 + 15 * s' by linear_combination hB_sp, htC3]
    linear_combination 225 * hs'2
  have hLtC : c0 + c1 * tC + c2 * tC ^ 3 + c3 * tC ^ 4 + (b + 2) * tC ^ 2 = 0 := by
    have htC2 : tC ^ 2 = (4 * s' - 7) * (ω + 1) := by
      simp only [tC]; ring_nf; rw [hω_sq, hs'2]; ring
    have htC3 : tC ^ 3 = 15 * s' - 26 := by
      have hs3 : s' ^ 3 = 3 * s' := by linear_combination s' * hs'2
      simp only [tC]; ring_nf; rw [hω3, hs3, hs'2]; ring
    have htC4 : tC ^ 4 = (-56 * s' + 97) * ω := by
      rw [show tC ^ 4 = tC ^ 3 * tC by ring, htC3]; simp only [tC]
      ring_nf; rw [hs'2]; ring
    rw [hB_sp, hc0_sp, hc1_sp, hc2_sp, hc3_sp, htC4, htC3, htC2]
    simp only [tC]; ring_nf; rw [hω_sq, hs'2]; ring
  set c0n := c3 * tC ^ 8 / ((1 + b) * tC ^ 9)
  set c1n := c2 * tC ^ 7 / ((1 + b) * tC ^ 9)
  set c2n := c1 * tC ^ 5 / ((1 + b) * tC ^ 9)
  set c3n := c0 * tC ^ 4 / ((1 + b) * tC ^ 9)
  have hb1_ne : 1 + b ≠ 0 := fun hz => by rw [hz, zero_mul] at hbtC; norm_num at hbtC
  have hfg_n : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0n c1n c2n (b + 2 - c0n - c1n - c2n) * Qp k + Ap k + C b * Bp k +
        C (1 + b) * Dp k) = 0 ∧ eval x (torusPoly tC (involPoly g)) = 0) ↔
        OnMacaulayQuartic x) := by
    have hc3n_eq : c3n = b + 2 - c0n - c1n - c2n := by
      have hbtC' : (b + 1) * tC ^ 3 + 1 = 0 := by linear_combination hbtC
      have hne_d : (1 + b) * tC ^ 9 ≠ 0 := mul_ne_zero hb1_ne (pow_ne_zero 9 htC_ne)
      apply mul_left_cancel₀ hne_d
      simp only [mul_sub, c0n, c1n, c2n, c3n, mul_div_cancel₀ _ hne_d]
      have hgen : ∀ (X Y Z W b_ T_ : k),
          X + Y * T_ + Z * T_ ^ 3 + W * T_ ^ 4 + (b_ + 2) * T_ ^ 2 = 0 →
          (b_ + 1) * T_ ^ 3 + 1 = 0 →
          X * T_ ^ 4 = (1 + b_) * T_ ^ 9 * (b_ + 2) - W * T_ ^ 8 - Z * T_ ^ 7 - Y * T_ ^ 5 := by
        intro X Y Z W b_ T_ h1 h2; linear_combination T_ ^ 4 * h1 - (b_ + 2) * T_ ^ 6 * h2
      exact hgen c0 c1 c2 c3 b tC hLtC hbtC'
    rw [← hc3n_eq]
    intro x hx
    have hne1 : torusVec tC x ≠ 0 := fun hz => hx (by
      funext i; have hi := congrFun hz i; fin_cases i <;> simp [torusVec, htC_ne] at hi ⊢ <;> exact hi)
    have hne2 : involVec (torusVec tC x) ≠ 0 := fun hz => hne1 (by
      rw [← involVec_invol (torusVec tC x), hz]; funext i; fin_cases i <;> rfl)
    have hinv := hfg (involVec (torusVec tC x)) hne2
    rw [on_involVec, on_torusVec htC_ne, ← eval_involPoly g, ← eval_torusPoly tC (involPoly g),
      ← eval_involPoly _, ← eval_torusPoly tC _] at hinv
    have hsc : eval x (torusPoly tC (involPoly (Lp c0 c1 c2 c3 * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k))) =
        ((1 + b) * tC ^ 9) * eval x (Lp c0n c1n c2n c3n * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k) := by
      have hbtC' : (b + 1) * tC ^ 3 + 1 = 0 := by linear_combination hbtC
      have hne_d : (1 + b) * tC ^ 9 ≠ 0 := mul_ne_zero hb1_ne (pow_ne_zero 9 htC_ne)
      have hc0m : (1 + b) * tC ^ 9 * c0n = c3 * tC ^ 8 := mul_div_cancel₀ _ hne_d
      have hc1m : (1 + b) * tC ^ 9 * c1n = c2 * tC ^ 7 := mul_div_cancel₀ _ hne_d
      have hc2m : (1 + b) * tC ^ 9 * c2n = c1 * tC ^ 5 := mul_div_cancel₀ _ hne_d
      have hc3m : (1 + b) * tC ^ 9 * c3n = c0 * tC ^ 4 := mul_div_cancel₀ _ hne_d
      have hgenB : ∀ (b_ T_ : k), (b_ + 1) * T_ ^ 3 + 1 = 0 → (1 + b_) * T_ ^ 9 * b_ = (-b_) * T_ ^ 6 := by
        intro b_ T_ h; linear_combination b_ * T_ ^ 6 * h
      have hgenD : ∀ (b_ T_ : k), (b_ + 1) * T_ ^ 3 + 1 = 0 → (1 + b_) * T_ ^ 9 * (1 + b_) = T_ ^ 3 := by
        intro b_ T_ h; linear_combination T_ ^ 3 * ((1 + b_) * T_ ^ 3 - 1) * h
      have hBm : (1 + b) * tC ^ 9 * b = (-b) * tC ^ 6 := hgenB b tC hbtC'
      have hDm : (1 + b) * tC ^ 9 * (1 + b) = tC ^ 3 := hgenD b tC hbtC'
      have hlin : ∀ (S_ c0_ c1_ c2_ c3_ c0n_ c1n_ c2n_ c3n_ b_ T_ x0 x1 x2 x3 : k),
          S_ * c0n_ = c3_ * T_ ^ 8 → S_ * c1n_ = c2_ * T_ ^ 7 →
          S_ * c2n_ = c1_ * T_ ^ 5 → S_ * c3n_ = c0_ * T_ ^ 4 →
          S_ * b_ = -b_ * T_ ^ 6 → S_ * (1 + b_) = T_ ^ 3 →
          (c3_ * T_ ^ 8 * x0 + c2_ * T_ ^ 7 * x1 + c1_ * T_ ^ 5 * x2 + c0_ * T_ ^ 4 * x3) *
              (x0 * x3 - x1 * x2) +
            S_ * (x1 ^ 3 - x0 ^ 2 * x2) + (-b_) * T_ ^ 6 * (x1 ^ 2 * x3 - x0 * x2 ^ 2) +
            T_ ^ 3 * (x2 ^ 3 - x1 * x3 ^ 2) =
          S_ * ((c0n_ * x0 + c1n_ * x1 + c2n_ * x2 + c3n_ * x3) * (x0 * x3 - x1 * x2) +
            (x1 ^ 3 - x0 ^ 2 * x2) + b_ * (x1 ^ 2 * x3 - x0 * x2 ^ 2) +
            (1 + b_) * (x2 ^ 3 - x1 * x3 ^ 2)) := by
        intro S_ c0_ c1_ c2_ c3_ c0n_ c1n_ c2n_ c3n_ b_ T_ x0 x1 x2 x3 h0 h1 h2 h3 hB_ hD_
        linear_combination -(h0 * x0 + h1 * x1 + h2 * x2 + h3 * x3) * (x0 * x3 - x1 * x2) -
          hB_ * (x1 ^ 2 * x3 - x0 * x2 ^ 2) - hD_ * (x2 ^ 3 - x1 * x3 ^ 2)
      rw [show Lp c0 c1 c2 c3 * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k =
        Lp c0 c1 c2 c3 * Qp k + C 1 * Ap k + C b * Bp k + C (1 + b) * Dp k by simp only [map_one, one_mul],
        involPoly_cubic, torusPoly_cubic]
      simp only [map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp, eval_C, one_mul]
      exact hlin ((1 + b) * tC ^ 9) c0 c1 c2 c3 c0n c1n c2n c3n b tC (x 0) (x 1) (x 2) (x 3)
        hc0m hc1m hc2m hc3m hBm hDm
    rw [hsc, mul_eq_zero, or_iff_right (mul_ne_zero hb1_ne (pow_ne_zero 9 htC_ne))] at hinv
    exact hinv
  have hgn_ne : torusPoly tC (involPoly g) ≠ 0 := fun hz => hg0 (by
    apply MvPolynomial.funext; intro x
    have := congrArg (eval (torusVec tC⁻¹ (involVec x))) hz
    rw [eval_torusPoly, eval_involPoly, map_zero] at this
    have hvec : involVec (torusVec tC (torusVec tC⁻¹ (involVec x))) = x := by
      funext i; fin_cases i <;> simp [involVec, torusVec, htC_ne]
    exact (congrArg (fun v => eval v g) hvec.symm).trans this)
  have htC2 : tC ^ 2 = (4 * s' - 7) * (ω + 1) := by
    simp only [tC]; ring_nf; rw [hω_sq, hs'2]; ring
  have hden9 : (1 + b) * tC ^ 9 = -tC ^ 6 := by
    rw [show (9 : ℕ) = 6 + 3 by rfl, pow_add, ← mul_assoc, mul_comm (1 + b) (tC ^ 6), mul_assoc, hbtC]
    ring
  have hc0n_v : c0n = ω + s' * (ω + 1) := by
    have : c0n = -c3 * tC ^ 2 := by
      dsimp only [c0n]; rw [hden9, div_eq_iff (neg_ne_zero.mpr (pow_ne_zero 6 htC_ne))]; ring
    rw [this, hc3_sp, htC2]
    linear_combination (49 - 16 * s' ^ 2) * hω + (-44 * ω - 28) * hs'2
  have hc1n_v : c1n = 8 * ω + s' * (4 * ω + 3) + 8 := by
    have : c1n = -c2 * tC := by
      dsimp only [c1n]; rw [hden9, div_eq_iff (neg_ne_zero.mpr (pow_ne_zero 6 htC_ne))]; ring
    rw [this, hc2_sp]; simp only [tC]
    linear_combination (14 * s' ^ 2 - 3 * s' - 50) * hω + (-16 * ω - 14) * hs'2
  have hc2n_v : c2n = -28 * ω + s' * (26 - 16 * ω) + 45 := by
    have hmul : c2n * tC = -c1 := by
      dsimp only [c2n]; rw [hden9, div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr (pow_ne_zero 6 htC_ne))]; ring
    apply mul_right_cancel₀ htC_ne; rw [hmul, hc1_sp]; simp only [tC]
    linear_combination (16 * s' ^ 2 - 4 * s' - 56) * hω + (-42 * ω - 16) * hs'2
  have hDqn0 : 4 * (b + 2) ^ 2 - (b + 2) * c0n - 6 * (b + 2) * c1n - 4 * (b + 2) * c2n +
      3 * (b + 2) + 4 * c0n ^ 2 + 3 * c0n * c1n + 5 * c0n * c2n - 6 * c0n +
      3 * c1n * c2n + c2n ^ 2 - 6 * c2n = 0 := by
    rw [hB_sp, hc0n_v, hc1n_v, hc2n_v]; linear_combination 108 * hs'2
  have hwrn : (b + 2) ^ 2 - (b + 2) * (c0n + c2n) + (c0n + c2n) ^ 2 ≠ 0 := by
    intro hz
    have hv : (b + 2) ^ 2 - (b + 2) * (c0n + c2n) + (c0n + c2n) ^ 2 =
        54 * ((33 + 19 * s') + (-90 - 52 * s') * ω) := by
      rw [hB_sp, hc0n_v, hc2n_v]
      linear_combination (225 * s' ^ 2 + 810 * s' + 729) * hω + (324 - 810 * ω) * hs'2
    rw [hv] at hz
    have h1 := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    have hnorm : 1351 + 780 * s' = 0 := by
      have : 18 * (1351 + 780 * s') = 0 := by
        linear_combination ((33 + 19 * s') - (-90 - 52 * s') - (-90 - 52 * s') * ω) * h1 +
          (-90 - 52 * s') ^ 2 * hω - 4053 * hs'2
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    exact one_ne_zero (by linear_combination (1351 - 780 * s') * hnorm + 780 ^ 2 * hs'2 : (1 : k) = 0)
  exact case3_S2_c2 (torusPoly tC (involPoly g)) e he
    (isHomogeneous_torusPoly _ (isHomogeneous_involPoly hg)) hgn_ne
    c0n c1n c2n b hB hDqn0 hwrn hfg_n

set_option maxHeartbeats 600000 in
/-- Helper: `S2.b2` when `B = b + 2 ≠ 0` and `S = -ω * B` (`ω^2 + ω + 1 = 0`). -/
theorem case3_S2_b2 {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 3 ≤ e) (hg : g.IsHomogeneous e) (hg0 : g ≠ 0)
    (c0 c1 b ω : k) (hB : b + 2 ≠ 0) (hω : ω ^ 2 + ω + 1 = 0)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 (-ω * (b + 2) - c0) ((ω + 1) * (b + 2) - c1) * Qp k +
        Ap k + C b * Bp k + C (1 + b) * Dp k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x))
    (hq2_irr : Irreducible (q2S2 c0 c1 (-ω * (b + 2) - c0) b)) :
    False := by
  classical
  set c2 := -ω * (b + 2) - c0
  set c3 := (ω + 1) * (b + 2) - c1
  set f := Lp c0 c1 c2 c3 * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k
  have hc3_eq : c3 = b + 2 - c0 - c1 - c2 := by simp [c2, c3]; ring
  have hf_hom : f.IsHomogeneous 3 :=
    ((((isHomogeneous_Lp c0 c1 c2 c3).mul (isHomogeneous_Qp)).add (isHomogeneous_Ap)).add
      ((isHomogeneous_C _ b).mul (isHomogeneous_Bp))).add
      ((isHomogeneous_C _ (1 + b)).mul (isHomogeneous_Dp))
  have hf0 : f ≠ 0 := by
    intro h0; have := congrArg (eval ![0, 1, 0, 0]) h0; simp [f] at this
  have hf_irr : Irreducible f :=
    cubic_irreducible_of_small_degree f g e he hf0 hg0 hf_hom hg hfg
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hω_sq : ω ^ 2 = -ω - 1 := by linear_combination hω
  have hω_ne1 : ω ≠ 1 := fun h => by rw [h] at hω; norm_num at hω
  have hω2_ne1 : ω ^ 2 ≠ 1 := by
    intro h; have : ω * (ω ^ 2 - 1) = 0 := by rw [h, sub_self, mul_zero]
    exact hω_ne1 (by linear_combination -(this - hω3))
  set M_P1 : k := b * ω + c0 * ω + 2 * c0 - 2 * c1 * ω - c1 + 3 * ω - 1
  set M_Pom : k := -b * ω - b + 2 * c0 * ω + c0 - c1 * ω + c1 - 3 * ω - 4
  by_cases hM_both : M_P1 ≠ 0 ∧ M_Pom ≠ 0
  ·
    set B := b + 2
    set a_v : k := -c1 + ω * (1 - c0) + 1
    set a_w : k := B - c0 - c1 + ω * (-2 * c0 + c1 + 1) + 2
    set e1 : Fin 4 → k := ![1 - ω * a_v, -a_v, 1, 0]
    set e2 : Fin 4 → k := ![1 - ω * a_w, 1 - a_w, 1, 1]
    refine no_disjoint_line f g e (by omega) hg hfg e1 e2 ?_ ?_ ?_
    · intro u v huv
      have h3 := congrFun huv 3; simp [e1, e2] at h3
      have h2 := congrFun huv 2; simp [e1, e2, h3] at h2
      exact ⟨h2, h3⟩
    · intro u v
      have hf_l : eval (u • e1 + v • e2) f = 0 := by
        set suv := u * a_v + v * a_w
        have hx0 : (u • e1 + v • e2) 0 = u + v - ω * suv := by dsimp [e1, e2, suv]; ring
        have hx1 : (u • e1 + v • e2) 1 = v - suv := by dsimp [e1, e2, suv]; ring
        have hx2 : (u • e1 + v • e2) 2 = u + v := by dsimp [e1, e2]; ring
        have hx3 : (u • e1 + v • e2) 3 = v := by dsimp [e1, e2]; ring
        simp only [f, map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp, eval_C,
          hx0, hx1, hx2, hx3]
        have hbB : b = B - 2 := by dsimp [B]; ring
        have hL_s : c0 * (u + v - ω * suv) + c1 * (v - suv) + c2 * (u + v) + c3 * v =
            B * v - c1 * suv + ω * (-B * u - c0 * suv) := by
          dsimp only [c2, c3, B]; ring
        have hQ_s : (u + v - ω * suv) * v - (v - suv) * (u + v) = suv * (u - ω * v + v) := by ring
        rw [hL_s, hQ_s]
        have hLQ_s : (B * v - c1 * suv + ω * (-B * u - c0 * suv)) * (suv * (u - ω * v + v)) +
            ((v - suv) ^ 3 - (u + v - ω * suv) ^ 2 * (u + v)) +
            b * ((v - suv) ^ 2 * v - (u + v - ω * suv) * (u + v) ^ 2) +
            (1 + b) * ((u + v) ^ 3 - (v - suv) * v ^ 2) =
            suv ^ 2 * (u * a_v + v * a_w - suv) := by
          rw [hbB]; dsimp only [a_v, a_w, B]; ring_nf; simp only [hω_sq]; ring
        rw [hLQ_s]; simp [suv]
      exact hf_l
    · intro u v huv hon
      rcases onC_iff _ |>.mp hon with ⟨_, hQ, hA, hD⟩
      simp only [e1, e2, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hQ hA hD
      set s_uv := u * a_v + v * a_w
      have hQ' : s_uv * (u - (ω - 1) * v) = 0 := by linear_combination hQ
      have hω0 : ω ≠ 0 := fun hz => by rw [hz] at hω; norm_num at hω
      have hsu : s_uv = 0 := by
        rcases mul_eq_zero.mp hQ' with h1 | hu_om
        · exact h1
        · have hu_eq : u = (ω - 1) * v := sub_eq_zero.mp hu_om
          have hD' : s_uv * v ^ 2 = 0 := by
            dsimp only [s_uv]; rw [hu_eq] at hD ⊢; linear_combination hD - v ^ 3 * hω3
          by_contra hs_ne
          have hv0 : v = 0 := pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp
            ((mul_eq_zero.mp hD').resolve_left hs_ne)
          subst hv0; simp at hu_eq
          exact huv.elim (· hu_eq) (· rfl)
      have hA' : v ^ 3 - (u + v) ^ 3 = 0 := by
        have h1 : u * a_v + v * a_w = 0 := hsu
        have : (v - s_uv) ^ 3 - (u + v - ω * s_uv) ^ 2 * (u + v) = v ^ 3 - (u + v) ^ 3 := by
          rw [hsu]; ring
        linear_combination hA - this
      have hfac : u * (u ^ 2 + 3 * u * v + 3 * v ^ 2) = 0 := by linear_combination -hA'
      have h3fac : u * (u - (ω - 1) * v) * (u - (ω ^ 2 - 1) * v) = 0 := by
        have hid : u * (u - (ω - 1) * v) * (u - (ω ^ 2 - 1) * v) =
            u * (u ^ 2 + 3 * u * v + 3 * v ^ 2) +
              (u * v ^ 2 * (ω - 2) - u ^ 2 * v) * (ω ^ 2 + ω + 1) := by ring
        rw [hid, hfac, hω]; ring
      rcases mul_eq_zero.mp h3fac with h12 | h3
      · rcases mul_eq_zero.mp h12 with hu0 | hu_om
        · subst hu0
          have hv0 : v ≠ 0 := huv.resolve_left (not_not.mpr rfl)
          have haw0 : a_w = 0 := (mul_eq_zero.mp (by simpa [s_uv] using hsu)).resolve_left hv0
          have : a_w = (-ω - 1) * M_P1 := by
            simp only [a_w, M_P1, B]; linear_combination (b + c0 - 2 * c1 + 3) * hω
          rw [this] at haw0
          exact hM_both.1 ((mul_eq_zero.mp haw0).resolve_left (by
            intro hz; have : ω = -1 := by linear_combination -hz
            rw [this] at hω; norm_num at hω))
        · have hu_eq : u = (ω - 1) * v := sub_eq_zero.mp hu_om
          have hv0 : v ≠ 0 := fun hz => by subst hz; simp at hu_eq; exact huv.elim (· hu_eq) (· rfl)
          have hB0 : B = 0 := by
            have h1 : v * ((ω - 1) * a_v + a_w) = 0 := by
              dsimp only [s_uv] at hsu; rw [hu_eq] at hsu; linear_combination hsu
            have h2 : (ω - 1) * a_v + a_w = B := by
              simp only [a_v, a_w]; linear_combination (1 - c0) * hω
            rw [h2] at h1
            exact (mul_eq_zero.mp h1).resolve_left hv0
          exact hB hB0
      · have hu_eq : u = (ω ^ 2 - 1) * v := sub_eq_zero.mp h3
        have hv0 : v ≠ 0 := fun hz => by subst hz; simp at hu_eq; exact huv.elim (· hu_eq) (· rfl)
        have hM0 : M_Pom = 0 := by
          have h1 : v * ((ω ^ 2 - 1) * a_v + a_w) = 0 := by
            dsimp only [s_uv] at hsu; rw [hu_eq] at hsu; linear_combination hsu
          have h2 : (ω ^ 2 - 1) * a_v + a_w = ω * M_Pom := by
            simp only [a_v, a_w, M_Pom, B]; ring_nf
            have hω4 : ω ^ 4 = ω := by linear_combination ω * hω3
            try simp only [hω4, hω3, hω_sq]
            ring
          rw [h2] at h1
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hv0)).resolve_left hω0
        exact hM_both.2 hM0
  · push Not at hM_both
    have hM_P1_ne : M_P1 ≠ 0 := by
      intro hMP1
      have hc0_eq : c0 = (-2 * b * ω - b + 3 * c1 * ω + 3 * c1 - 7 * ω - 2) / 3 := by
        have : (1 - ω) * M_P1 = 3 * c0 - (-2 * b * ω - b + 3 * c1 * ω + 3 * c1 - 7 * ω - 2) := by
          simp only [M_P1]; linear_combination (-b - c0 + 2 * c1 - 3) * hω
        rw [hMP1, mul_zero] at this
        field_simp; linear_combination -this
      have hdet0 : (c0 - 1) * (b + 3 - c1) * (2 * b + 3 - c2) +
          2 * ((c1 - c0) / 2) * ((c2 - 2 * b - 2 - c0) / 2) * ((-b - 2 - c1 - c2) / 2) -
          (c0 - 1) * ((-b - 2 - c1 - c2) / 2) ^ 2 -
          (b + 3 - c1) * ((c2 - 2 * b - 2 - c0) / 2) ^ 2 -
          (2 * b + 3 - c2) * ((c1 - c0) / 2) ^ 2 = 0 := by
        have h4 : 4 * ((c0 - 1) * (b + 3 - c1) * (2 * b + 3 - c2) +
            2 * ((c1 - c0) / 2) * ((c2 - 2 * b - 2 - c0) / 2) * ((-b - 2 - c1 - c2) / 2) -
            (c0 - 1) * ((-b - 2 - c1 - c2) / 2) ^ 2 -
            (b + 3 - c1) * ((c2 - 2 * b - 2 - c0) / 2) ^ 2 -
            (2 * b + 3 - c2) * ((c1 - c0) / 2) ^ 2) = 3 * (b + 2) ^ 2 * ω * M_P1 := by
          simp only [c2, M_P1, hc0_eq]; field_simp
          ring_nf; simp only [hω3, hω_sq]; ring
        rw [hMP1, mul_zero] at h4
        exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
      have hfac_ex := factor_ternary_quad
        (c0 - 1) (b + 3 - c1) (2 * b + 3 - c2)
        ((c1 - c0) / 2) ((c2 - 2 * b - 2 - c0) / 2) ((-b - 2 - c1 - c2) / 2) hdet0
      have hq2_nz : c0 - 1 ≠ 0 ∨ b + 3 - c1 ≠ 0 ∨ 2 * b + 3 - c2 ≠ 0 ∨
          (c1 - c0) / 2 ≠ 0 ∨ (c2 - 2 * b - 2 - c0) / 2 ≠ 0 ∨ (-b - 2 - c1 - c2) / 2 ≠ 0 := by
        by_contra hz; push Not at hz
        apply hq2_irr.ne_zero
        apply MvPolynomial.funext; intro y
        simp only [q2S2, map_add, map_mul, map_pow, map_zero, eval_C, eval_X, hz.1, hz.2.1, hz.2.2.1]
        have h3 : c1 - c0 = 0 := by linear_combination 2 * hz.2.2.2.1
        have h4 : c2 - 2 * b - 2 - c0 = 0 := by linear_combination 2 * hz.2.2.2.2.1
        have h5 : -b - 2 - c1 - c2 = 0 := by linear_combination 2 * hz.2.2.2.2.2
        rw [h3, h4, h5]; ring
      obtain ⟨p0, p1, p2, q0, q1, q2_, hp_ne, hq_ne, hfac⟩ := hfac_ex hq2_nz
      have hq2_eq : q2S2 c0 c1 c2 b =
          (C p0 * X 0 + C p1 * X 1 + C p2 * X 2) * (C q0 * X 0 + C q1 * X 1 + C q2_ * X 2) := by
        apply MvPolynomial.funext; intro y
        have := hfac (y 0) (y 1) (y 2)
        simp only [q2S2, map_add, map_mul, map_pow, eval_C, eval_X]
        linear_combination this
      exact (hq2_irr.isUnit_or_isUnit hq2_eq).elim
        (not_isUnit_linear3 p0 p1 p2 hp_ne) (not_isUnit_linear3 q0 q1 q2_ hq_ne)
    have hM_Pom : M_Pom = 0 := hM_both hM_P1_ne
    set q2 := q2S2 c0 c1 c2 b
    set q3 := q3S2 c0 c1 c2 b
    set C0 := C0S2 k
    set G : MvPolynomial (Fin 3) k :=
      MvPolynomial.aeval ![X 0 * q2 - q3, X 1 * q2 - q3, X 2 * q2 - q3, -q3] g
    have hfg' : ∀ x : Fin 4 → k, x ≠ 0 →
        ((eval x (Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k +
          C (1 + b) * Dp k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x) := by
      rwa [← hc3_eq]
    have hG_ne : G ≠ 0 := S2_G_ne_zero g e hg c0 c1 c2 b hfg' hq2_irr.ne_zero
    have hG_hom : G.IsHomogeneous (e * 3) :=
      isHomogeneous_mv_aeval g e 3 hg _ fun i => by
        fin_cases i
        · exact ((isHomogeneous_X k 0).mul (q2S2_hom c0 c1 c2 b)).sub (q3S2_hom c0 c1 c2 b)
        · exact ((isHomogeneous_X k 1).mul (q2S2_hom c0 c1 c2 b)).sub (q3S2_hom c0 c1 c2 b)
        · exact ((isHomogeneous_X k 2).mul (q2S2_hom c0 c1 c2 b)).sub (q3S2_hom c0 c1 c2 b)
        · exact (q3S2_hom c0 c1 c2 b).neg
    obtain ⟨c, a, m, hc_ne, hGeq⟩ := factor_of_zero_subset_2 G C0 q2 hG_ne
      irreducible_C0_S2 hq2_irr (S2_G_zero_subset g e hg c0 c1 c2 b hfg')
    have hdeg_eq : 3 * a + 2 * m = 3 * e := by
      have h1 : (C c * C0 ^ a * q2 ^ m).IsHomogeneous (3 * a + 2 * m) := by
        convert ((isHomogeneous_C _ c).mul ((C0S2_hom k).pow a)).mul ((q2S2_hom c0 c1 c2 b).pow m) using 1
        ring
      have h1deg := h1.totalDegree (hGeq ▸ hG_ne)
      have h2deg := hG_hom.totalDegree hG_ne
      rw [← hGeq, h2deg] at h1deg; omega
    have hc0_w : c0 = (-(b) * ω + b + 3 * c1 * ω + 3 * c1 - 5 * ω + 2) / 3 := by
      have hlin : (2 * ω + 1) * M_Pom =
          -3 * c0 + (-(b) * ω + b + 3 * c1 * ω + 3 * c1 - 5 * ω + 2) := by
        simp only [M_Pom]; linear_combination (-2 * b + 4 * c0 - 2 * c1 - 6) * hω
      rw [hM_Pom, mul_zero] at hlin
      field_simp; linear_combination hlin
    set QN : Polynomial k :=
      Polynomial.X ^ 2 - Polynomial.C (c0 + c1 + 1) * Polynomial.X +
      Polynomial.C (b * c0 + b + c0 - c2 + 2)
    set C0P : Polynomial k :=
      Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + Polynomial.C (3 * (b + 2)) * Polynomial.X -
      Polynomial.C ((b + 2) ^ 2)
    have hex_r1 : ∃ r1 : k, QN.eval r1 = 0 ∧ C0P.eval r1 ≠ 0 := by
      set p := c0 + c1 + 1
      set q := b * c0 + b + c0 - c2 + 2
      set t_ := b + 2
      have hrel_pq : 3 * q - (ω + 2) * t_ * p = -ω * t_ ^ 2 := by
        simp only [p, q, t_, c2, hc0_w]
        field_simp
        linear_combination (b + 2) * (b - 3 * c1 + 5) * hω
      by_contra hall; push Not at hall
      have hQN_deg : QN.natDegree = 2 := by
        refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by
          simp only [QN, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; norm_num))
        dsimp only [QN]; compute_degree!
      have hrem : (3 * q - 3 * (p ^ 2 - 3 * p + 3 * t_) = 0 ∧ (3 - p) * (3 * q) - 3 * t_ ^ 2 = 0) ∨
          (p ^ 2 = 4 * q ∧ (p / 2) ^ 3 - 3 * (p / 2) ^ 2 + 3 * t_ * (p / 2) - t_ ^ 2 = 0) := by
        have hQN_ne : QN ≠ 0 := fun hz => by rw [hz, Polynomial.natDegree_zero] at hQN_deg; omega
        have hcard := IsAlgClosed.card_roots_eq_natDegree (p := QN)
        rw [hQN_deg] at hcard
        obtain ⟨r1, r2, hroots⟩ := Multiset.card_eq_two.mp hcard
        have hfac : QN = (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) := by
          have hsp := (IsAlgClosed.splits QN).eq_prod_roots
          rw [hroots] at hsp
          have hlc : QN.leadingCoeff = 1 := by
            rw [Polynomial.leadingCoeff, hQN_deg]
            simp only [QN, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
              Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; norm_num
          simpa [hlc] using hsp
        have hq_r : r1 * r2 = q := by
          have := congrArg (Polynomial.eval 0) hfac
          simp [QN] at this; linear_combination -this
        have hp_r : r1 + r2 = p := by
          have := congrArg (Polynomial.eval 1) hfac
          simp [QN] at this; linear_combination this + hq_r
        have hC1 : C0P.eval r1 = 0 := hall r1 (by rw [hfac]; simp)
        have hC2 : C0P.eval r2 = 0 := hall r2 (by rw [hfac]; simp)
        by_cases hrr : r1 = r2
        · right; subst hrr
          refine ⟨by rw [← hp_r, ← hq_r]; ring, ?_⟩
          have hr1 : p / 2 = r1 := by linear_combination -hp_r / 2
          rw [hr1]; simpa [C0P, t_] using hC1
        · left
          have hdiv1 : C0P.eval r1 = (p ^ 2 - 3 * p + 3 * t_ - q) * r1 + ((3 - p) * q - t_ ^ 2) := by
            simp only [C0P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
            have hq1 : r1 ^ 2 - p * r1 + q = 0 := by
              have : QN.eval r1 = 0 := by rw [hfac]; simp
              simpa [QN, p, q] using this
            linear_combination (r1 + p - 3) * hq1
          have hdiv2 : C0P.eval r2 = (p ^ 2 - 3 * p + 3 * t_ - q) * r2 + ((3 - p) * q - t_ ^ 2) := by
            simp only [C0P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
            have hq2 : r2 ^ 2 - p * r2 + q = 0 := by
              have : QN.eval r2 = 0 := by rw [hfac]; simp
              simpa [QN, p, q] using this
            linear_combination (r2 + p - 3) * hq2
          rw [hC1] at hdiv1; rw [hC2] at hdiv2
          have hA0 : p ^ 2 - 3 * p + 3 * t_ - q = 0 :=
            (mul_eq_zero.mp (by linear_combination hdiv2 - hdiv1 :
              (p ^ 2 - 3 * p + 3 * t_ - q) * (r1 - r2) = 0)).resolve_right (sub_ne_zero.mpr hrr)
          have hB0 : (3 - p) * q - t_ ^ 2 = 0 := by
            rw [hA0, zero_mul, zero_add] at hdiv1; exact hdiv1.symm
          exact ⟨by linear_combination -3 * hA0, by linear_combination 3 * hB0⟩
      rcases hrem with ⟨he1, he2⟩ | ⟨hd, hc0_d⟩
      · have h1 : -ω * p * t_ + ω * t_ ^ 2 + 3 * p ^ 2 - 2 * p * t_ - 9 * p + 9 * t_ = 0 := by
          linear_combination -he1 + hrel_pq
        have h2 : -ω * p ^ 2 + ω * p * t_ + 3 * ω * p - 3 * ω * t_ - 2 * p ^ 2 + 6 * p - 3 * t_ = 0 := by
          have : t_ * (-ω * p ^ 2 + ω * p * t_ + 3 * ω * p - 3 * ω * t_ - 2 * p ^ 2 + 6 * p - 3 * t_) = 0 := by
            linear_combination he2 - (3 - p) * hrel_pq
          exact (mul_eq_zero.mp this).resolve_left hB
        have hres : -3 * p * (ω + 1) * (p - 3) ^ 3 = 0 := by
          set alpha_ := ω * p - 3 * ω - 3
          set beta_ := -ω * p ^ 2 + 3 * ω * p - 2 * p ^ 2 + 6 * p
          set a_ := ω
          set b_ := -(ω + 2) * p + 9
          have hdiff : alpha_ ^ 2 * (-ω * p * t_ + ω * t_ ^ 2 + 3 * p ^ 2 - 2 * p * t_ - 9 * p + 9 * t_) -
              (a_ * alpha_ * t_ + b_ * alpha_ - a_ * beta_) *
                (-ω * p ^ 2 + ω * p * t_ + 3 * ω * p - 3 * ω * t_ - 2 * p ^ 2 + 6 * p - 3 * t_) =
              -3 * p * (ω + 1) * (p - 3) ^ 3 := by
            simp only [alpha_, beta_, a_, b_]
            linear_combination 3 * p ^ 2 * (p - 3) * (p - 2) * hω
          exact hdiff.symm.trans (by rw [h1, h2]; ring)
        rcases mul_eq_zero.mp hres with hres1 | hp3
        · rcases mul_eq_zero.mp hres1 with hres2 | hω1
          · have hp0 : p = 0 := (mul_eq_zero.mp hres2).resolve_left (by norm_num)
            rw [hp0] at h2
            have h2' : (-3 * ω - 3) * t_ = 0 := by linear_combination h2
            exact hB ((mul_eq_zero.mp h2').resolve_left (by
              intro hz; rw [show ω = -1 by linear_combination -hz / 3] at hω; norm_num at hω))
          · rw [show ω = -1 by linear_combination hω1] at hω; norm_num at hω
        · have hp3' : p = 3 := sub_eq_zero.mp (pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp hp3)
          rw [hp3'] at h2
          exact hB ((mul_eq_zero.mp (by linear_combination h2 : (-3 : k) * t_ = 0)).resolve_left (by norm_num))
      ·
        set s := (3 * p - 2 * (ω + 2) * t_) / (2 * t_)
        have hs2 : s ^ 2 = 3 := by
          have hd1 : 3 * p ^ 2 - 4 * (ω + 2) * t_ * p + 4 * ω * t_ ^ 2 = 0 := by
            linear_combination 3 * hd + 4 * hrel_pq
          have : 4 * t_ ^ 2 * (s ^ 2 - 3) = 0 := by
            have h2t_ne : 2 * t_ ≠ 0 := mul_ne_zero two_ne_zero hB
            have h2ts : 2 * t_ * s = 3 * p - 2 * (ω + 2) * t_ := by
              simp only [s]; exact mul_div_cancel₀ _ h2t_ne
            rw [show 4 * t_ ^ 2 * (s ^ 2 - 3) = (2 * t_ * s) ^ 2 - 12 * t_ ^ 2 by ring, h2ts]
            linear_combination 3 * hd1 + 4 * t_ ^ 2 * hω
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hB)))
        have hp_s : 3 * p = (2 * (ω + 2) + 2 * s) * t_ := by
          simp only [s]; field_simp; ring
        have hd2_s : t_ * (3 * ω * s + 5 * ω + 4 * s + 7) - (6 * ω * s + 3 * s + 9) = 0 := by
          have : 24 * t_ ^ 2 * (t_ * (3 * ω * s + 5 * ω + 4 * s + 7) - (6 * ω * s + 3 * s + 9)) = 0 := by
            have hhalf : 3 * (p / 2) = (ω + 2 + s) * t_ := by linear_combination hp_s / 2
            set u_ := (ω + 2 + s) * t_
            have h8 : 8 * (u_ ^ 3 - 9 * u_ ^ 2 + 27 * t_ * u_ - 27 * t_ ^ 2) = 0 := by
              have h27 : 27 * ((p / 2) ^ 3 - 3 * (p / 2) ^ 2 + 3 * t_ * (p / 2) - t_ ^ 2) =
                  (3 * (p / 2)) ^ 3 - 9 * (3 * (p / 2)) ^ 2 + 27 * t_ * (3 * (p / 2)) - 27 * t_ ^ 2 := by ring
              rw [hhalf] at h27; linear_combination 8 * h27.symm + 8 * 27 * hc0_d
            have hs3 : s ^ 3 = 3 * s := by linear_combination s * hs2
            have hu_exp : u_ ^ 3 - 9 * u_ ^ 2 + 27 * t_ * u_ - 27 * t_ ^ 2 =
                3 * t_ ^ 2 * (t_ * (3 * ω * s + 5 * ω + 4 * s + 7) - (6 * ω * s + 3 * s + 9)) := by
              simp only [u_]
              ring_nf
              simp only [hω3, hω_sq, hs3, hs2]
              ring
            rw [hu_exp] at h8; linear_combination h8
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hB))
        set s' := -s
        have hs'2 : s' ^ 2 = 3 := by simp [s', hs2]
        have hB_sp : t_ = 27 + 15 * s' := by
          have hcoef_ne : 3 * ω * s + 5 * ω + 4 * s + 7 ≠ 0 := by
            intro hz
            have h0 : 6 * ω * s + 3 * s + 9 = 0 := by rw [hz, mul_zero, zero_sub, neg_eq_zero] at hd2_s; exact hd2_s
            have : 3 * (2 * ω + 1) * s = -9 := by linear_combination h0
            have h1 : (2 * ω + 1) ^ 2 * s ^ 2 = 9 := by
              have := congrArg (· ^ 2) this; linear_combination this / 9
            have : (-3 : k) * 3 = 9 := by
              rw [show (2 * ω + 1) ^ 2 = -3 by linear_combination 4 * hω, hs2] at h1; exact h1
            norm_num at this
          have hprod : (t_ - (27 - 15 * s)) * (3 * ω * s + 5 * ω + 4 * s + 7) = 0 := by
            have := hd2_s
            ring_nf at this ⊢
            simp only [hω3, hω_sq, hs2] at this ⊢
            linear_combination this
          have := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hcoef_ne)
          simp only [s']; linear_combination this
        have hc1_sp : c1 = 20 * ω + s' * (11 * ω + 4) + 8 := by
          have hlin : 3 * (ω + 2) * c1 = 3 * p - (-t_ * ω + t_ - 3 * ω + 3) := by
            simp only [p, t_, hc0_w]; field_simp; ring
          have h3 : 9 * c1 = (1 - ω) * (3 * p - (-t_ * ω + t_ - 3 * ω + 3)) := by
            rw [← hlin]; linear_combination 3 * c1 * hω
          have h9 : 9 * (c1 - (20 * ω + s' * (11 * ω + 4) + 8)) = 0 := by
            rw [hp_s, show s = -s' by simp [s'], hB_sp] at h3
            ring_nf at h3 ⊢; simp only [hω3, hω_sq, hs'2] at h3 ⊢
            linear_combination h3
          exact sub_eq_zero.mp ((mul_eq_zero.mp h9).resolve_left (by norm_num))
        have hc0_sp : c0 = -2 * ω + s' * (-ω - 2) - 3 := by
          rw [hc0_w, show b = 25 + 15 * s' by linear_combination hB_sp, hc1_sp]
          field_simp; ring_nf; simp only [hω3, hω_sq, hs'2]; ring
        have hc2_sp : c2 = -25 * ω + s' * (2 - 14 * ω) + 3 := by
          rw [show c2 = -ω * t_ - c0 from rfl, hB_sp, hc0_sp]; ring
        have hc3_sp : c3 = 7 * ω + s' * (4 * ω + 11) + 19 := by
          rw [show c3 = (ω + 1) * t_ - c1 from rfl, hB_sp, hc1_sp]; ring
        exact case3_S2_b2_double g e he hg hg0 c0 c1 c2 c3 b ω s' hB hω hs'2
          hB_sp hc0_sp hc1_sp hc2_sp hc3_sp hfg
    obtain ⟨r1, hr1_QN, hr1_C0⟩ := hex_r1
    set P : Fin 3 → k := ![r1 - (b + 1), r1, 1]
    have hq2_P : eval P q2 = 0 := by
      have : eval P q2 = (b + 2) * QN.eval r1 := by
        simp only [P, q2, q2S2, QN, map_add, map_mul, map_sub, map_pow, eval_C, eval_X,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [this, hr1_QN, mul_zero]
    have hq3_P : eval P q3 = 0 := by
      have : eval P q3 = r1 * QN.eval r1 := by
        simp only [P, q3, q3S2, QN, map_add, map_mul, map_sub, map_pow, eval_C, eval_X,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [this, hr1_QN, mul_zero]
    have hC0_P : eval P C0 ≠ 0 := by
      have : eval P C0 = C0P.eval r1 := by
        simp only [P, C0, C0S2, C0P, map_sub, map_add, map_mul, map_pow, eval_X,
          Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rwa [this]
    have hgrad_q2 : ∃ v : Fin 3 → k, eval P (pderiv 0 q2) * v 0 +
        eval P (pderiv 1 q2) * v 1 + eval P (pderiv 2 q2) * v 2 ≠ 0 := by
      by_contra hall; push Not at hall
      have d0 : eval P (pderiv 0 q2) = 0 := by simpa using hall ![1, 0, 0]
      have d1 : eval P (pderiv 1 q2) = 0 := by simpa using hall ![0, 1, 0]
      have d2 : eval P (pderiv 2 q2) = 0 := by simpa using hall ![0, 0, 1]
      set a00 := c0 - 1; set a11 := b + 3 - c1; set a22 := 2 * b + 3 - c2
      set a01 := (c1 - c0) / 2; set a02 := (c2 - 2 * b - 2 - c0) / 2; set a12 := (-b - 2 - c1 - c2) / 2
      have hpd0 : eval P (pderiv 0 q2) = 2 * (a00 * P 0 + a01 * P 1 + a02 * P 2) := by
        simp [q2, q2S2, a00, a01, a02, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X]; ring
      have hpd1 : eval P (pderiv 1 q2) = 2 * (a01 * P 0 + a11 * P 1 + a12 * P 2) := by
        simp [q2, q2S2, a01, a11, a12, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X]; ring
      have hpd2 : eval P (pderiv 2 q2) = 2 * (a02 * P 0 + a12 * P 1 + a22 * P 2) := by
        simp [q2, q2S2, a02, a12, a22, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X]; ring
      have e0 : a00 * P 0 + a01 * P 1 + a02 * P 2 = 0 := by rw [hpd0] at d0; linear_combination d0 / 2
      have e1 : a01 * P 0 + a11 * P 1 + a12 * P 2 = 0 := by rw [hpd1] at d1; linear_combination d1 / 2
      have e2 : a02 * P 0 + a12 * P 1 + a22 * P 2 = 0 := by rw [hpd2] at d2; linear_combination d2 / 2
      have hdet0 : a00 * a11 * a22 + 2 * a01 * a02 * a12 - a00 * a12 ^ 2 -
          a11 * a02 ^ 2 - a22 * a01 ^ 2 = 0 := by
        have hmul : P 2 * (a00 * a11 * a22 + 2 * a01 * a02 * a12 - a00 * a12 ^ 2 -
            a11 * a02 ^ 2 - a22 * a01 ^ 2) = 0 := by
          linear_combination (a01 * a12 - a02 * a11) * e0 + (a01 * a02 - a00 * a12) * e1 +
            (a00 * a11 - a01 ^ 2) * e2
        exact (mul_eq_zero.mp hmul).resolve_left (by simp [P])
      have hnz_q : a00 ≠ 0 ∨ a11 ≠ 0 ∨ a22 ≠ 0 ∨ a01 ≠ 0 ∨ a02 ≠ 0 ∨ a12 ≠ 0 := by
        by_contra hz; push Not at hz
        rcases hz with ⟨h00, h11, h22, h01, h02, h12⟩
        apply hq2_irr.ne_zero; apply MvPolynomial.funext; intro y
        have : eval y q2 = a00 * y 0 ^ 2 + a11 * y 1 ^ 2 + a22 * y 2 ^ 2 +
            2 * a01 * y 0 * y 1 + 2 * a02 * y 0 * y 2 + 2 * a12 * y 1 * y 2 := by
          simp [q2, q2S2, a00, a11, a22, a01, a02, a12]; ring
        rw [this, h00, h11, h22, h01, h02, h12]; simp
      obtain ⟨p0, p1, p2, q0, q1, q2_, hp_ne, hq_ne, hfac⟩ :=
        factor_ternary_quad a00 a11 a22 a01 a02 a12 hdet0 hnz_q
      have hq2_eq : q2 = (C p0 * X 0 + C p1 * X 1 + C p2 * X 2) *
          (C q0 * X 0 + C q1 * X 1 + C q2_ * X 2) := by
        apply MvPolynomial.funext; intro y
        have := hfac (y 0) (y 1) (y 2)
        simp only [q2, q2S2, a00, a11, a22, a01, a02, a12, map_add, map_mul, map_pow, eval_C, eval_X]
        linear_combination this
      exact (hq2_irr.isUnit_or_isUnit hq2_eq).elim
        (not_isUnit_linear3 p0 p1 p2 hp_ne)
        (not_isUnit_linear3 q0 q1 q2_ hq_ne)
    obtain ⟨v, hv⟩ := hgrad_q2
    have hm_eq : m = e := by
      let φ : Fin 3 → Polynomial k :=
        ![Polynomial.C (P 0) + Polynomial.C (v 0) * Polynomial.X,
          Polynomial.C (P 1) + Polynomial.C (v 1) * Polynomial.X,
          Polynomial.C (P 2) + Polynomial.C (v 2) * Polynomial.X]
      have hφ0 : (fun i => (φ i).eval 0) = P := by funext i; fin_cases i <;> simp [φ]
      have hq2_0 : (MvPolynomial.aeval φ q2).eval 0 = 0 := by rw [eval_poly_aeval_3, hφ0]; exact hq2_P
      have hq3_0 : (MvPolynomial.aeval φ q3).eval 0 = 0 := by rw [eval_poly_aeval_3, hφ0]; exact hq3_P
      obtain ⟨q2', hq2'⟩ := Polynomial.dvd_iff_isRoot.mpr hq2_0
      obtain ⟨q3', hq3'⟩ := Polynomial.dvd_iff_isRoot.mpr hq3_0
      simp only [map_zero, sub_zero] at hq2' hq3'
      have hq2'_0 : q2'.eval 0 ≠ 0 := by
        intro hz
        have hc1 : (MvPolynomial.aeval φ q2).coeff 1 = 0 := by
          rw [hq2', Polynomial.coeff_X_mul]; simpa [Polynomial.coeff_zero_eq_eval_zero] using hz
        have hpoly_q2 : MvPolynomial.aeval φ q2 =
            Polynomial.C (eval P q2) +
            Polynomial.C (eval P (pderiv 0 q2) * v 0 + eval P (pderiv 1 q2) * v 1 +
              eval P (pderiv 2 q2) * v 2) * Polynomial.X +
            Polynomial.C (eval v q2) * Polynomial.X ^ 2 := by
          apply Polynomial.eq_of_infinite_eval_eq; refine Set.infinite_univ.mono fun t _ => ?_
          change (MvPolynomial.aeval φ q2).eval t = _
          rw [eval_poly_aeval_3]
          simp [q2, q2S2, φ, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X]; ring
        have hderiv : (MvPolynomial.aeval φ q2).coeff 1 =
            eval P (pderiv 0 q2) * v 0 + eval P (pderiv 1 q2) * v 1 + eval P (pderiv 2 q2) * v 2 := by
          rw [hpoly_q2]
          simp [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
        exact hv (hderiv.symm.trans hc1)
      have hL : MvPolynomial.aeval φ G = Polynomial.X ^ m *
          (Polynomial.C c * (MvPolynomial.aeval φ C0) ^ a * q2' ^ m) := by
        rw [hGeq]; simp only [map_mul, map_pow, aeval_C, Polynomial.algebraMap_eq, hq2']; ring
      set Pg : Polynomial k := MvPolynomial.aeval
        ![φ 0 * q2' - q3', φ 1 * q2' - q3', φ 2 * q2' - q3', -q3'] g
      have hR : MvPolynomial.aeval φ G = Polynomial.X ^ e * Pg := by
        have := aeval_smul_hom g e hg Polynomial.X
          ![φ 0 * q2' - q3', φ 1 * q2' - q3', φ 2 * q2' - q3', -q3']
        rw [← this]
        apply Polynomial.eq_of_infinite_eval_eq
        refine Set.infinite_univ.mono fun t _ => ?_
        change (MvPolynomial.aeval φ G).eval t = _
        rw [eval_poly_aeval_3, eval_mv_aeval_3, eval_poly_aeval_4]
        have hq2t : eval (fun i => (φ i).eval t) q2 = t * q2'.eval t := by
          rw [← eval_poly_aeval_3, hq2', Polynomial.eval_mul, Polynomial.eval_X]
        have hq3t : eval (fun i => (φ i).eval t) q3 = t * q3'.eval t := by
          rw [← eval_poly_aeval_3, hq3', Polynomial.eval_mul, Polynomial.eval_X]
        refine congrArg (fun u => eval u g) (by
          funext i; fin_cases i
          · change _ = _; simp [φ, hq2t, hq3t]; ring
          · change _ = _; simp [φ, hq2t, hq3t]; ring
          · change _ = _; simp [φ, hq2t, hq3t]; ring
          · change _ = _; simp [φ, hq3t])
      have hPg0 : Pg.eval 0 ≠ 0 := by
        dsimp only [Pg]; rw [eval_poly_aeval_4]; intro hz
        set w0 := P 0 * q2'.eval 0 - q3'.eval 0
        set w1 := P 1 * q2'.eval 0 - q3'.eval 0
        set w2 := P 2 * q2'.eval 0 - q3'.eval 0
        set w3 := -q3'.eval 0
        have hw_eq : (fun i =>
            (![φ 0 * q2' - q3', φ 1 * q2' - q3', φ 2 * q2' - q3', -q3'] : Fin 4 → Polynomial k) i |>.eval 0) =
            ![w0, w1, w2, w3] := by
          funext i; fin_cases i <;> simp [φ, w0, w1, w2, w3]
        rw [hw_eq] at hz
        have hw_ne : (![w0, w1, w2, w3] : Fin 4 → k) ≠ 0 := fun h0 => by
          have e2 := congrFun h0 2; have e3 := congrFun h0 3
          simp [w2, w3, P] at e2 e3; exact hq2'_0 (by linear_combination e2 + e3)
        have hfw : eval ![w0, w1, w2, w3] f = 0 := by
          have : eval ![w0, w1, w2, w3] f =
              w3 * eval ![P 0 * q2'.eval 0, P 1 * q2'.eval 0, P 2 * q2'.eval 0] q2 +
              eval ![P 0 * q2'.eval 0, P 1 * q2'.eval 0, P 2 * q2'.eval 0] q3 := by
            rw [show f = Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k by
              simp only [f, hc3_eq], ← S2_f_shift]
            exact congrArg (fun u => eval u _) (by funext i; fin_cases i <;> simp [w0, w1, w2, w3] <;> ring)
          rw [this]
          have hq2s : eval ![P 0 * q2'.eval 0, P 1 * q2'.eval 0, P 2 * q2'.eval 0] q2 =
              q2'.eval 0 ^ 2 * eval P q2 := by
            have := eval_smul_hom_3 q2 2 (q2S2_hom c0 c1 c2 b) (q2'.eval 0) P
            have hsy : q2'.eval 0 • P = ![P 0 * q2'.eval 0, P 1 * q2'.eval 0, P 2 * q2'.eval 0] := by
              funext i; fin_cases i <;> simp <;> ring
            rwa [hsy] at this
          have hq3s : eval ![P 0 * q2'.eval 0, P 1 * q2'.eval 0, P 2 * q2'.eval 0] q3 =
              q2'.eval 0 ^ 3 * eval P q3 := by
            have := eval_smul_hom_3 q3 3 (q3S2_hom c0 c1 c2 b) (q2'.eval 0) P
            have hsy : q2'.eval 0 • P = ![P 0 * q2'.eval 0, P 1 * q2'.eval 0, P 2 * q2'.eval 0] := by
              funext i; fin_cases i <;> simp <;> ring
            rwa [hsy] at this
          rw [hq2s, hq3s, hq2_P, hq3_P]; ring
        have hon := (hfg _ hw_ne).mp ⟨hfw, hz⟩
        have hC0s := S2_onC_implies_C0 (P 0 * q2'.eval 0) (P 1 * q2'.eval 0) (P 2 * q2'.eval 0) w3
          (by
            have heq : (![P 0 * q2'.eval 0 + w3, P 1 * q2'.eval 0 + w3,
                P 2 * q2'.eval 0 + w3, w3] : Fin 4 → k) = ![w0, w1, w2, w3] := by
              funext i; fin_cases i <;> simp [w0, w1, w2, w3] <;> ring
            rwa [heq])
        have hC0h : eval ![P 0 * q2'.eval 0, P 1 * q2'.eval 0, P 2 * q2'.eval 0] C0 =
            q2'.eval 0 ^ 3 * eval P C0 := by
          have := eval_smul_hom_3 C0 3 (C0S2_hom k) (q2'.eval 0) P
          have hsy : q2'.eval 0 • P = ![P 0 * q2'.eval 0, P 1 * q2'.eval 0, P 2 * q2'.eval 0] := by
            funext i; fin_cases i <;> simp <;> ring
          rwa [hsy] at this
        rw [hC0h] at hC0s
        exact mul_ne_zero (pow_ne_zero 3 hq2'_0) hC0_P hC0s
      refine eq_of_X_pow_mul_eq_eval_zero (hL.symm.trans hR) ?_ hPg0
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, eval_poly_aeval_3]
      have hP0 : (fun i => (φ i).eval 0) = P := by funext i; fin_cases i <;> simp [φ]
      rw [hP0]
      exact mul_ne_zero (mul_ne_zero hc_ne (pow_ne_zero a hC0_P)) (pow_ne_zero m hq2'_0)
    have hsh_ev : ∀ (p : MvPolynomial (Fin 3) k) (x : Fin 4 → k),
        eval x (MvPolynomial.aeval (![X 0 - X 3, X 1 - X 3, X 2 - X 3] :
          Fin 3 → MvPolynomial (Fin 4) k) p) = eval ![x 0 - x 3, x 1 - x 3, x 2 - x 3] p := by
      intro p x
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
      | mul_X u i hu => rw [map_mul, map_mul, map_mul, hu]; congr 1; fin_cases i <;> simp
    have hP_van : ∀ x : Fin 4 → k, eval x f = 0 →
        eval x (g - C c * (MvPolynomial.aeval (![X 0 - X 3, X 1 - X 3, X 2 - X 3] :
          Fin 3 → MvPolynomial (Fin 4) k) C0) ^ a) = 0 := by
      set sh : Fin 3 → MvPolynomial (Fin 4) k := ![X 0 - X 3, X 1 - X 3, X 2 - X 3]
      refine vanish_on_all_of_vanish_on_compl f (MvPolynomial.aeval sh q2) _ hf_irr ?_ ?_
      · refine not_dvd_of_totalDegree_lt f _ ?_ ?_
        · intro hz
          have hq0 : q2 = 0 := MvPolynomial.funext fun y => by
            have := congrArg (eval ![y 0, y 1, y 2, 0]) hz
            rw [hsh_ev, map_zero] at this
            exact (congrArg (fun u => eval u q2) (by funext i; fin_cases i <;> simp)).trans this
          exact hq2_irr.ne_zero hq0
        · rw [hf_hom.totalDegree hf0]
          have hle : (MvPolynomial.aeval sh q2).totalDegree ≤ 2 :=
            (MvPolynomial.IsHomogeneous.totalDegree_le (isHomogeneous_mv_aeval q2 2 1
              (q2S2_hom c0 c1 c2 b) sh fun i => by
                fin_cases i
                · exact (isHomogeneous_X k 0).sub (isHomogeneous_X k 3)
                · exact (isHomogeneous_X k 1).sub (isHomogeneous_X k 3)
                · exact (isHomogeneous_X k 2).sub (isHomogeneous_X k 3)))
          omega
      · intro x hx hq_ne
        have hq2x : eval ![x 0 - x 3, x 1 - x 3, x 2 - x 3] q2 ≠ 0 := by
          intro hz; apply hq_ne; rwa [hsh_ev]
        have hGval := congrArg (eval ![x 0 - x 3, x 1 - x 3, x 2 - x 3]) hGeq
        rw [hm_eq, eval_mv_aeval_3] at hGval
        have hf_y : x 3 * eval ![x 0 - x 3, x 1 - x 3, x 2 - x 3] q2 +
            eval ![x 0 - x 3, x 1 - x 3, x 2 - x 3] q3 = 0 := by
          rw [show f = Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k by
            simp only [f, hc3_eq]] at hx
          rw [← S2_f_shift c0 c1 c2 b (x 0 - x 3) (x 1 - x 3) (x 2 - x 3) (x 3)]
          exact (congrArg (fun u => eval u _) (by funext i; fin_cases i <;> simp)).trans hx
        have hq3x : eval ![x 0 - x 3, x 1 - x 3, x 2 - x 3] q3 =
            -x 3 * eval ![x 0 - x 3, x 1 - x 3, x 2 - x 3] q2 := by linear_combination hf_y
        have hvec : (fun i => eval ![x 0 - x 3, x 1 - x 3, x 2 - x 3]
            ((![X 0 * q2 - q3, X 1 * q2 - q3, X 2 * q2 - q3, -q3] :
              Fin 4 → MvPolynomial (Fin 3) k) i)) =
            eval ![x 0 - x 3, x 1 - x 3, x 2 - x 3] q2 • x := by
          funext i; fin_cases i <;> simp [hq3x] <;> ring
        rw [hvec, eval_smul_hom g e hg] at hGval
        simp only [map_mul, map_pow, eval_C] at hGval
        have hg_eq : eval x g = c * eval ![x 0 - x 3, x 1 - x 3, x 2 - x 3] C0 ^ a :=
          mul_left_cancel₀ (pow_ne_zero e hq2x) (by linear_combination hGval)
        simp only [map_sub, map_mul, map_pow, eval_C, hg_eq, hsh_ev, sub_self]
    have h1010 := hP_van ![1, 0, 1, 0] (by simp [f]; ring)
    have ha_pos : 1 ≤ a := by omega
    have hC0_101 : eval ![1, 0, 1, 0] (MvPolynomial.aeval (![X 0 - X 3, X 1 - X 3, X 2 - X 3] :
        Fin 3 → MvPolynomial (Fin 4) k) C0) = 0 := by
      rw [hsh_ev]; simp [C0, C0S2]
    simp only [map_sub, map_mul, map_pow, eval_C] at h1010
    rw [hC0_101, zero_pow (by omega : a ≠ 0), mul_zero, sub_zero] at h1010
    have hne : (![1, 0, 1, 0] : Fin 4 → k) ≠ 0 := by
      intro hz; have := congrFun hz 0; simp at this
    have hA := (onC_iff _ |>.mp ((hfg _ hne).mp ⟨by simp [f]; ring, h1010⟩)).2.2.1
    simp at hA


/-- Dispatcher for `S2` (`c3 = b + 2 - c0 - c1 - c2`). -/
theorem case3_S2 {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 3 ≤ e) (hg : g.IsHomogeneous e) (hg0 : g ≠ 0)
    (c0 c1 c2 b : k)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 (b + 2 - c0 - c1 - c2) * Qp k + Ap k + C b * Bp k +
        C (1 + b) * Dp k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x)) :
    False := by
  set B := b + 2
  set S := c0 + c2
  by_cases hB0 : B = 0
  · have hb2 : b = -2 := by linear_combination hB0
    subst hb2
    by_cases hS0 : S = 0
    · have hc2 : c2 = -c0 := by linear_combination hS0
      have hfg' : ∀ x : Fin 4 → k, x ≠ 0 →
          ((eval x (Lp c0 c1 (-c0) (-c1) * Qp k + Ap k + C (-2) * Bp k +
            C (1 + (-2)) * Dp k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x) := by
        intro x hx
        have hfe : Lp c0 c1 (-c0) (-c1) * Qp k + Ap k + C (-2) * Bp k + C (1 + (-2)) * Dp k =
            Lp c0 c1 c2 ((-2 : k) + 2 - c0 - c1 - c2) * Qp k + Ap k + C (-2) * Bp k + C (1 + (-2)) * Dp k := by
          simp only [hc2, Lp, Qp, Ap, Bp, Dp]; congr 3; ring
        rw [hfe]; exact hfg x hx
      exact case3_S2_b1 g e (by omega) hg c0 c1 hfg'
    · have hfg' : ∀ x : Fin 4 → k, x ≠ 0 →
          ((eval x (Lp c0 c1 c2 (-c0 - c1 - c2) * Qp k + Ap k + C (-2) * Bp k +
            C (1 + (-2)) * Dp k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x) := by
        intro x hx
        have hfe : Lp c0 c1 c2 (-c0 - c1 - c2) * Qp k + Ap k + C (-2) * Bp k + C (1 + (-2)) * Dp k =
            Lp c0 c1 c2 ((-2 : k) + 2 - c0 - c1 - c2) * Qp k + Ap k + C (-2) * Bp k + C (1 + (-2)) * Dp k := by
          congr 3; ring
        rw [hfe]; exact hfg x hx
      exact case3_S2_c1 g e he hg hg0 c0 c1 c2 hS0 hfg'
  set Dq := 4 * B ^ 2 - B * c0 - 6 * B * c1 - 4 * B * c2 + 3 * B +
    4 * c0 ^ 2 + 3 * c0 * c1 + 5 * c0 * c2 - 6 * c0 +
    3 * c1 * c2 + c2 ^ 2 - 6 * c2
  by_cases hwr : B ^ 2 - B * S + S ^ 2 = 0
  ·
    set ω := -S / B
    have hω : ω ^ 2 + ω + 1 = 0 := by
      simp only [ω]; field_simp; linear_combination hwr
    have hc2_ω : c2 = -ω * (b + 2) - c0 := by
      simp only [ω, S]; have hB1 : b + 2 ≠ 0 := hB0; field_simp [hB1]; ring
    have hc3_ω : b + 2 - c0 - c1 - c2 = (ω + 1) * (b + 2) - c1 := by rw [hc2_ω]; ring
    have hfg' : ∀ x : Fin 4 → k, x ≠ 0 →
        ((eval x (Lp c0 c1 (-ω * (b + 2) - c0) ((ω + 1) * (b + 2) - c1) * Qp k +
          Ap k + C b * Bp k + C (1 + b) * Dp k) = 0 ∧ eval x g = 0) ↔ OnMacaulayQuartic x) := by
      intro x hx; rw [← hc2_ω, ← hc3_ω]; exact hfg x hx
    by_cases hDq0 : Dq = 0
    · exact case3_S2_b2_MP1 g e he hg hg0 c0 c1 c2 b ω hB0 hω hc2_ω hDq0 hfg
    · have hq2_det : (c0 - 1) * (b + 3 - c1) * (2 * b + 3 - c2) +
          2 * ((c1 - c0) / 2) * ((c2 - 2 * b - 2 - c0) / 2) * ((-b - 2 - c1 - c2) / 2) -
          (c0 - 1) * ((-b - 2 - c1 - c2) / 2) ^ 2 -
          (b + 3 - c1) * ((c2 - 2 * b - 2 - c0) / 2) ^ 2 -
          (2 * b + 3 - c2) * ((c1 - c0) / 2) ^ 2 ≠ 0 := by
        intro hz
        have h4 : 4 * ((c0 - 1) * (b + 3 - c1) * (2 * b + 3 - c2) +
            2 * ((c1 - c0) / 2) * ((c2 - 2 * b - 2 - c0) / 2) * ((-b - 2 - c1 - c2) / 2) -
            (c0 - 1) * ((-b - 2 - c1 - c2) / 2) ^ 2 -
            (b + 3 - c1) * ((c2 - 2 * b - 2 - c0) / 2) ^ 2 -
            (2 * b + 3 - c2) * ((c1 - c0) / 2) ^ 2) = -B * Dq := by
          simp only [B, Dq]; ring
        rw [hz, mul_zero] at h4
        exact mul_ne_zero (neg_ne_zero.mpr hB0) hDq0 h4.symm
      have hq2_irr : Irreducible (q2S2 c0 c1 (-ω * (b + 2) - c0) b) := by
        have := irreducible_conic_of_det_ne_zero (c0 - 1) (b + 3 - c1) (2 * b + 3 - c2)
          ((c1 - c0) / 2) ((c2 - 2 * b - 2 - c0) / 2) ((-b - 2 - c1 - c2) / 2) hq2_det
        rw [← hc2_ω]; convert this using 1; unfold q2S2; ring
      exact case3_S2_b2 g e he hg hg0 c0 c1 b ω hB0 hω hfg' hq2_irr
  ·
    by_cases hDq0 : Dq = 0
    · exact case3_S2_c2 g e he hg hg0 c0 c1 c2 b hB0 hDq0 hwr hfg
    · have hq2_det : (c0 - 1) * (b + 3 - c1) * (2 * b + 3 - c2) +
          2 * ((c1 - c0) / 2) * ((c2 - 2 * b - 2 - c0) / 2) * ((-b - 2 - c1 - c2) / 2) -
          (c0 - 1) * ((-b - 2 - c1 - c2) / 2) ^ 2 -
          (b + 3 - c1) * ((c2 - 2 * b - 2 - c0) / 2) ^ 2 -
          (2 * b + 3 - c2) * ((c1 - c0) / 2) ^ 2 ≠ 0 := by
        intro hz
        have h4 : 4 * ((c0 - 1) * (b + 3 - c1) * (2 * b + 3 - c2) +
            2 * ((c1 - c0) / 2) * ((c2 - 2 * b - 2 - c0) / 2) * ((-b - 2 - c1 - c2) / 2) -
            (c0 - 1) * ((-b - 2 - c1 - c2) / 2) ^ 2 -
            (b + 3 - c1) * ((c2 - 2 * b - 2 - c0) / 2) ^ 2 -
            (2 * b + 3 - c2) * ((c1 - c0) / 2) ^ 2) = -B * Dq := by
          simp only [B, Dq]; ring
        rw [hz, mul_zero] at h4
        exact mul_ne_zero (neg_ne_zero.mpr hB0) hDq0 h4.symm
      have hq2_irr : Irreducible (q2S2 c0 c1 c2 b) := by
        have := irreducible_conic_of_det_ne_zero (c0 - 1) (b + 3 - c1) (2 * b + 3 - c2)
          ((c1 - c0) / 2) ((c2 - 2 * b - 2 - c0) / 2) ((-b - 2 - c1 - c2) / 2) hq2_det
        convert this using 1; unfold q2S2; ring
      exact case3_S2_a g e (by omega) hg c0 c1 c2 b hfg hq2_irr hwr

theorem case3_proof {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 3 ≤ e) (hg : g.IsHomogeneous e) (hg0 : g ≠ 0)
    (c0 c1 c2 c3 b : k)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 c3 * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k) = 0 ∧
        eval x g = 0) ↔ OnMacaulayQuartic x)) :
    False := by
  by_cases hs0 : c3 = 0 ∧ b = -1
  · rcases hs0 with ⟨rfl, rfl⟩
    exact case3_S1 g e (by omega) hg c0 c1 c2 hfg
  by_cases hsL1 : ∃ r : k, r ^ 3 = 1 ∧ (b + 2) * r ^ 2 - (c1 + c3) * r - (c0 + c2) = 0
  · obtain ⟨r, hr3, hΛ⟩ := hsL1
    have hr_ne : r ≠ 0 := fun hz => by rw [hz] at hr3; norm_num at hr3
    set rr := r ^ 2
    have hrr3 : rr ^ 3 = 1 := by simp only [rr]; linear_combination (r ^ 3 + 1) * hr3
    have hrr_ne : rr ≠ 0 := pow_ne_zero 2 hr_ne
    set c0' := c0 * rr ^ 8 / rr ^ 9
    set c1' := c1 * rr ^ 7 / rr ^ 9
    set c2' := c2 * rr ^ 5 / rr ^ 9
    set c3' := c3 * rr ^ 4 / rr ^ 9
    have hfg' : ∀ x : Fin 4 → k, x ≠ 0 →
        ((eval x (Lp c0' c1' c2' c3' * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k) = 0 ∧
          eval x (torusPoly rr g) = 0) ↔ OnMacaulayQuartic x) := by
      intro x hx
      have hne : torusVec rr x ≠ 0 := fun hz => hx (by
        funext i; have hi := congrFun hz i; fin_cases i <;> simp [torusVec, hrr_ne] at hi ⊢ <;> exact hi)
      have ht := hfg (torusVec rr x) hne
      rw [on_torusVec hrr_ne, ← eval_torusPoly rr g, ← eval_torusPoly rr _] at ht
      have hscale : eval x (torusPoly rr (Lp c0 c1 c2 c3 * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k)) =
          rr ^ 9 * eval x (Lp c0' c1' c2' c3' * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k) := by
        rw [show Lp c0 c1 c2 c3 * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k =
          Lp c0 c1 c2 c3 * Qp k + C 1 * Ap k + C b * Bp k + C (1 + b) * Dp k by
            simp only [map_one, one_mul],
          torusPoly_cubic]
        have hne_r : rr ^ 9 ≠ 0 := pow_ne_zero 9 hrr_ne
        have hr6 : rr ^ 6 = 1 := by linear_combination (rr ^ 3 + 1) * hrr3
        have hr9 : rr ^ 9 = 1 := by linear_combination (rr ^ 6 + rr ^ 3 + 1) * hrr3
        have hc0m : rr ^ 9 * c0' = c0 * rr ^ 8 := mul_div_cancel₀ _ hne_r
        have hc1m : rr ^ 9 * c1' = c1 * rr ^ 7 := mul_div_cancel₀ _ hne_r
        have hc2m : rr ^ 9 * c2' = c2 * rr ^ 5 := mul_div_cancel₀ _ hne_r
        have hc3m : rr ^ 9 * c3' = c3 * rr ^ 4 := mul_div_cancel₀ _ hne_r
        simp only [map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp, eval_C]
        linear_combination -(hc0m * x 0 + hc1m * x 1 + hc2m * x 2 + hc3m * x 3) * (x 0 * x 3 - x 1 * x 2) +
          (hr6 - hr9) * b * (x 1 ^ 2 * x 3 - x 0 * x 2 ^ 2) +
          (hrr3 - hr9) * (1 + b) * (x 2 ^ 3 - x 1 * x 3 ^ 2)
      rw [hscale, mul_eq_zero, or_iff_right (pow_ne_zero 9 hrr_ne)] at ht
      exact ht
    have hc3'_eq : c3' = b + 2 - c0' - c1' - c2' := by
      have hne_r : rr ^ 9 ≠ 0 := pow_ne_zero 9 hrr_ne
      have hr6 : rr ^ 6 = 1 := by linear_combination (rr ^ 3 + 1) * hrr3
      have hr9 : rr ^ 9 = 1 := by linear_combination (rr ^ 6 + rr ^ 3 + 1) * hrr3
      have hrr4 : rr ^ 4 = r ^ 2 := by simp only [rr]; linear_combination (r ^ 5 + r ^ 2) * hr3
      have hrr5 : rr ^ 5 = r := by simp only [rr]; linear_combination (r ^ 7 + r ^ 4 + r) * hr3
      have hrr7 : rr ^ 7 = r ^ 2 := by simp only [rr]; linear_combination (r ^ 11 + r ^ 8 + r ^ 5 + r ^ 2) * hr3
      have hrr8 : rr ^ 8 = r := by simp only [rr]; linear_combination (r ^ 13 + r ^ 10 + r ^ 7 + r ^ 4 + r) * hr3
      apply mul_left_cancel₀ hne_r
      simp only [mul_sub, c0', c1', c2', c3', mul_div_cancel₀ _ hne_r, hr9, hrr4, hrr5, hrr7, hrr8]
      linear_combination -r * hΛ + (b + 2) * hr3
    have hfgS2 : ∀ x : Fin 4 → k, x ≠ 0 →
        ((eval x (Lp c0' c1' c2' (b + 2 - c0' - c1' - c2') * Qp k + Ap k + C b * Bp k +
          C (1 + b) * Dp k) = 0 ∧ eval x (torusPoly rr g) = 0) ↔ OnMacaulayQuartic x) := by
      rwa [← hc3'_eq]
    have hg'_ne : torusPoly rr g ≠ 0 := fun hz => hg0 (by
      apply MvPolynomial.funext; intro x
      have := congrArg (eval (torusVec rr⁻¹ x)) hz
      rw [eval_torusPoly, map_zero] at this
      exact (congrArg (fun v => eval v g) (by funext i; fin_cases i <;> simp [torusVec, hrr_ne] :
        x = torusVec rr (torusVec rr⁻¹ x))).trans this)
    exact case3_S2 (torusPoly rr g) e he (isHomogeneous_torusPoly _ hg) hg'_ne c0' c1' c2' b hfgS2
  by_cases hsPt : ∃ t : k, t ≠ 0 ∧ t ^ 3 ≠ 1 ∧
      (b + 1) * t ^ 3 + 1 = 0 ∧ c0 + c1 * t + c2 * t ^ 3 + c3 * t ^ 4 + (b + 2) * t ^ 2 = 0
  · obtain ⟨t, ht0, _, hbt, hLt⟩ := hsPt
    have hb1_ne : b + 1 ≠ 0 := fun hz => by rw [hz] at hbt; norm_num at hbt
    set c0' := c3 * t ^ 8 / ((1 + b) * t ^ 9)
    set c1' := c2 * t ^ 7 / ((1 + b) * t ^ 9)
    set c2' := c1 * t ^ 5 / ((1 + b) * t ^ 9)
    set c3' := c0 * t ^ 4 / ((1 + b) * t ^ 9)
    have hfg' : ∀ x : Fin 4 → k, x ≠ 0 →
        ((eval x (Lp c0' c1' c2' c3' * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k) = 0 ∧
          eval x (torusPoly t (involPoly g)) = 0) ↔ OnMacaulayQuartic x) := by
      intro x hx
      have hne1 : torusVec t x ≠ 0 := fun hz => hx (by
        funext i; have hi := congrFun hz i; fin_cases i <;> simp [torusVec, ht0] at hi ⊢ <;> exact hi)
      have hne2 : involVec (torusVec t x) ≠ 0 := fun hz => hne1 (by
        rw [← involVec_invol (torusVec t x), hz]; funext i; fin_cases i <;> rfl)
      have hinv := hfg (involVec (torusVec t x)) hne2
      rw [on_involVec, on_torusVec ht0, ← eval_involPoly g, ← eval_torusPoly t (involPoly g),
        ← eval_involPoly _, ← eval_torusPoly t _] at hinv
      have hscale : eval x (torusPoly t (involPoly (Lp c0 c1 c2 c3 * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k))) =
          ((1 + b) * t ^ 9) * eval x (Lp c0' c1' c2' c3' * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k) := by
        have h1b : 1 + b ≠ 0 := fun hz => hb1_ne (by linear_combination hz)
        have hne_d : (1 + b) * t ^ 9 ≠ 0 := mul_ne_zero h1b (pow_ne_zero 9 ht0)
        have hc0m : (1 + b) * t ^ 9 * c0' = c3 * t ^ 8 := mul_div_cancel₀ _ hne_d
        have hc1m : (1 + b) * t ^ 9 * c1' = c2 * t ^ 7 := mul_div_cancel₀ _ hne_d
        have hc2m : (1 + b) * t ^ 9 * c2' = c1 * t ^ 5 := mul_div_cancel₀ _ hne_d
        have hc3m : (1 + b) * t ^ 9 * c3' = c0 * t ^ 4 := mul_div_cancel₀ _ hne_d
        have hBm : (1 + b) * t ^ 9 * b = (-b) * t ^ 6 := by linear_combination b * t ^ 6 * hbt
        have hDm : (1 + b) * t ^ 9 * (1 + b) = t ^ 3 := by linear_combination t ^ 3 * ((1 + b) * t ^ 3 - 1) * hbt
        rw [show Lp c0 c1 c2 c3 * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k =
          Lp c0 c1 c2 c3 * Qp k + C 1 * Ap k + C b * Bp k + C (1 + b) * Dp k by
            simp only [map_one, one_mul],
          involPoly_cubic, torusPoly_cubic]
        simp only [map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp, eval_C]
        linear_combination -(hc0m * x 0 + hc1m * x 1 + hc2m * x 2 + hc3m * x 3) * (x 0 * x 3 - x 1 * x 2) -
          hBm * (x 1 ^ 2 * x 3 - x 0 * x 2 ^ 2) - hDm * (x 2 ^ 3 - x 1 * x 3 ^ 2)
      rw [hscale, mul_eq_zero, or_iff_right (mul_ne_zero (by intro hz; exact hb1_ne (by linear_combination hz)) (pow_ne_zero 9 ht0))] at hinv
      exact hinv
    have hc3'_eq : c3' = b + 2 - c0' - c1' - c2' := by
      have h1b : 1 + b ≠ 0 := fun hz => hb1_ne (by linear_combination hz)
      have hne_d : (1 + b) * t ^ 9 ≠ 0 := mul_ne_zero h1b (pow_ne_zero 9 ht0)
      apply mul_left_cancel₀ hne_d
      simp only [mul_sub, c0', c1', c2', c3', mul_div_cancel₀ _ hne_d]
      linear_combination t ^ 4 * hLt - (b + 2) * t ^ 6 * hbt
    have hfgS2 : ∀ x : Fin 4 → k, x ≠ 0 →
        ((eval x (Lp c0' c1' c2' (b + 2 - c0' - c1' - c2') * Qp k + Ap k + C b * Bp k +
          C (1 + b) * Dp k) = 0 ∧ eval x (torusPoly t (involPoly g)) = 0) ↔ OnMacaulayQuartic x) := by
      rwa [← hc3'_eq]
    have hg'_ne : torusPoly t (involPoly g) ≠ 0 := fun hz => hg0 (by
      apply MvPolynomial.funext; intro x
      have := congrArg (eval (torusVec t⁻¹ (involVec x))) hz
      rw [eval_torusPoly, eval_involPoly, map_zero] at this
      have hvec : involVec (torusVec t (torusVec t⁻¹ (involVec x))) = x := by
        funext i; fin_cases i <;> simp [involVec, torusVec, ht0]
      exact (congrArg (fun v => eval v g) hvec.symm).trans this)
    exact case3_S2 (torusPoly t (involPoly g)) e he (isHomogeneous_torusPoly _ (isHomogeneous_involPoly hg))
      hg'_ne c0' c1' c2' b hfgS2
  push Not at hsL1 hsPt
  exact case3_smooth g e (by omega) hg c0 c1 c2 c3 b hfg hs0 hsL1 (fun t ht0 ht3 ⟨h1, h2⟩ => hsPt t ht0 ht3 h1 h2)

/-- Normal-form reduction: reduce any `(α, β, γ) ≠ (0, 0, 0)` to Case 1, Case 2, or Case 3. -/
theorem normal_form_contra {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (g : MvPolynomial (Fin 4) k) (e : ℕ) (he : 3 ≤ e) (hg : g.IsHomogeneous e) (hg0 : g ≠ 0)
    (c0 c1 c2 c3 α β γ : k) (habg : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0)
    (hfg : ∀ x : Fin 4 → k, x ≠ 0 →
      ((eval x (Lp c0 c1 c2 c3 * Qp k + C α * Ap k + C β * Bp k + C γ * Dp k) = 0 ∧
        eval x g = 0) ↔ OnMacaulayQuartic x)) :
    False := by
  by_cases hα0 : α = 0
  · subst hα0
    by_cases hγ0 : γ = 0
    · subst hγ0
      have hβ : β ≠ 0 := by tauto
      refine case1_proof g e (by omega) hg (c0 / β) (c1 / β) (c2 / β) (c3 / β) ?_
      intro x hx
      have hsc : eval x (Lp (c0 / β) (c1 / β) (c2 / β) (c3 / β) * Qp k + Bp k) =
          β⁻¹ * eval x (Lp c0 c1 c2 c3 * Qp k + C 0 * Ap k + C β * Bp k + C 0 * Dp k) := by
        simp [Lp, Qp, Ap, Bp, Dp]; field_simp
      rw [hsc, mul_eq_zero, or_iff_right (inv_ne_zero hβ)]
      exact hfg x hx
    ·
      have hfg_inv : ∀ x : Fin 4 → k, x ≠ 0 →
          ((eval x (Lp c3 c2 c1 c0 * Qp k + C γ * Ap k + C (-β) * Bp k + C 0 * Dp k) = 0 ∧
            eval x (involPoly g) = 0) ↔ OnMacaulayQuartic x) := by
        intro x hx
        have hne : involVec x ≠ 0 := fun hz => hx (by
          rw [← involVec_invol x, hz]; funext i; fin_cases i <;> rfl)
        have hinv := hfg (involVec x) hne
        rw [on_involVec, ← eval_involPoly g, ← eval_involPoly _, involPoly_cubic] at hinv
        exact hinv
      by_cases hβ0 : β = 0
      · subst hβ0
        refine case2_proof (involPoly g) e (by omega) (isHomogeneous_involPoly hg)
          (c3 / γ) (c2 / γ) (c1 / γ) (c0 / γ) ?_
        intro x hx
        have hsc : eval x (Lp (c3 / γ) (c2 / γ) (c1 / γ) (c0 / γ) * Qp k + Ap k) =
            γ⁻¹ * eval x (Lp c3 c2 c1 c0 * Qp k + C γ * Ap k + C (-0) * Bp k + C 0 * Dp k) := by
          simp [Lp, Qp, Ap, Bp, Dp]; field_simp
        rw [hsc, mul_eq_zero, or_iff_right (inv_ne_zero hγ0)]
        exact hfg_inv x hx
      ·
        set P3 : Polynomial k := Polynomial.X ^ 3 - Polynomial.C (β / γ)
        have hdeg3 : P3.degree ≠ 0 := by
          have hnd : P3.natDegree = 3 := by
            refine le_antisymm ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
              (Polynomial.le_natDegree_of_ne_zero (by simp [P3, Polynomial.coeff_C]))
          rw [Polynomial.degree_eq_natDegree (fun hz => by rw [hz, Polynomial.natDegree_zero] at hnd; omega), hnd]
          norm_num
        obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root P3 hdeg3
        have hlam3 : lam ^ 3 = β / γ := by
          rw [Polynomial.IsRoot.def] at hlam; simp [P3] at hlam; linear_combination hlam
        have hlam_ne : lam ≠ 0 := fun hz => by
          rw [hz] at hlam3; norm_num at hlam3
          exact div_ne_zero hβ0 hγ0 hlam3.symm
        set c0' := c3 * lam ^ 8 / (γ * lam ^ 9)
        set c1' := c2 * lam ^ 7 / (γ * lam ^ 9)
        set c2' := c1 * lam ^ 5 / (γ * lam ^ 9)
        set c3' := c0 * lam ^ 4 / (γ * lam ^ 9)
        have hg'_ne : torusPoly lam (involPoly g) ≠ 0 := fun hz => hg0 (by
          apply MvPolynomial.funext; intro x
          have := congrArg (eval (torusVec lam⁻¹ (involVec x))) hz
          rw [eval_torusPoly, eval_involPoly, map_zero] at this
          have hv : involVec (torusVec lam (torusVec lam⁻¹ (involVec x))) = x := by
            funext i; fin_cases i <;> simp [involVec, torusVec, hlam_ne]
          exact (congrArg (fun v => eval v g) hv.symm).trans this)
        refine case3_proof (torusPoly lam (involPoly g)) e he
          (isHomogeneous_torusPoly _ (isHomogeneous_involPoly hg)) hg'_ne c0' c1' c2' c3' (-1) ?_
        intro x hx
        have hne : torusVec lam x ≠ 0 := fun hz => hx (by
          funext i; have hi := congrFun hz i; fin_cases i <;> simp [torusVec, hlam_ne] at hi ⊢ <;> exact hi)
        have ht := hfg_inv (torusVec lam x) hne
        rw [on_torusVec hlam_ne, ← eval_torusPoly lam (involPoly g), ← eval_torusPoly lam _] at ht
        have hsc : eval x (torusPoly lam (Lp c3 c2 c1 c0 * Qp k + C γ * Ap k + C (-β) * Bp k + C 0 * Dp k)) =
            (γ * lam ^ 9) * eval x (Lp c0' c1' c2' c3' * Qp k + Ap k + C (-1) * Bp k + C (1 + (-1)) * Dp k) := by
          rw [torusPoly_cubic]
          simp only [c0', c1', c2', c3', map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp, eval_C]
          have hB_c : (-β) = γ * lam ^ 3 * (-1) := by
            have := congrArg (· * γ) hlam3; field_simp at this
            linear_combination this
          field_simp; linear_combination lam ^ 3 * hB_c * (x 1 ^ 2 * x 3 - x 0 * x 2 ^ 2)
        rw [hsc, mul_eq_zero, or_iff_right (mul_ne_zero hγ0 (pow_ne_zero 9 hlam_ne))] at ht
        exact ht
  ·
    by_cases hbg0 : β = 0 ∧ γ = 0
    · rcases hbg0 with ⟨rfl, rfl⟩
      refine case2_proof g e (by omega) hg (c0 / α) (c1 / α) (c2 / α) (c3 / α) ?_
      intro x hx
      have hsc : eval x (Lp (c0 / α) (c1 / α) (c2 / α) (c3 / α) * Qp k + Ap k) =
          α⁻¹ * eval x (Lp c0 c1 c2 c3 * Qp k + C α * Ap k + C 0 * Bp k + C 0 * Dp k) := by
        simp [Lp, Qp, Ap, Bp, Dp]; field_simp
      rw [hsc, mul_eq_zero, or_iff_right (inv_ne_zero hα0)]
      exact hfg x hx
    ·
      have hex_r : ∃ r : k, r ≠ 0 ∧ α * r ^ 2 + β * r - γ = 0 := by
        by_cases hγ0 : γ = 0
        · subst hγ0
          have hβ0 : β ≠ 0 := fun hz => hbg0 ⟨hz, rfl⟩
          exact ⟨-β / α, div_ne_zero (neg_ne_zero.mpr hβ0) hα0, by field_simp; ring⟩
        · set Pr : Polynomial k :=
            Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X - Polynomial.C γ
          have hnd : Pr.natDegree = 2 := by
            refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by
              simp [Pr, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C, hα0]))
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
            exact (Polynomial.natDegree_add_le _ _).trans (max_le
              (Polynomial.natDegree_C_mul_X_pow_le _ _)
              (Polynomial.natDegree_mul_le.trans (by simp)))
          obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Pr (by
            rw [Polynomial.degree_eq_natDegree (fun hz => by rw [hz, Polynomial.natDegree_zero] at hnd; omega), hnd]
            norm_num)
          rw [Polynomial.IsRoot.def] at hr
          have hreq : α * r ^ 2 + β * r - γ = 0 := by simpa [Pr] using hr
          have hr0 : r ≠ 0 := fun hz => hγ0 (by rw [hz] at hreq; simpa using hreq.symm)
          exact ⟨r, hr0, hreq⟩
      obtain ⟨r, hr_ne, hreq⟩ := hex_r
      set P3 : Polynomial k := Polynomial.X ^ 3 - Polynomial.C r
      have hnd3 : P3.natDegree = 3 := by
        refine le_antisymm ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
          (Polynomial.le_natDegree_of_ne_zero (by simp [P3, Polynomial.coeff_C]))
      obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root P3 (by
        rw [Polynomial.degree_eq_natDegree (fun hz => by rw [hz, Polynomial.natDegree_zero] at hnd3; omega), hnd3]
        norm_num)
      have hlam3 : lam ^ 3 = r := by
        rw [Polynomial.IsRoot.def] at hlam; simp [P3] at hlam; linear_combination hlam
      have hlam_ne : lam ≠ 0 := fun hz => hr_ne (by rw [hz] at hlam3; simpa using hlam3.symm)
      set b := β * lam ^ 6 / (α * lam ^ 9)
      set c0' := c0 * lam ^ 8 / (α * lam ^ 9)
      set c1' := c1 * lam ^ 7 / (α * lam ^ 9)
      set c2' := c2 * lam ^ 5 / (α * lam ^ 9)
      set c3' := c3 * lam ^ 4 / (α * lam ^ 9)
      have hD_c : γ * lam ^ 3 = α * lam ^ 9 * (1 + b) := by
        simp only [b]; field_simp
        have hlam6 : lam ^ 6 = r ^ 2 := by rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, hlam3]
        have hlam9 : lam ^ 9 = r ^ 3 := by rw [show (9 : ℕ) = 3 * 3 by norm_num, pow_mul, hlam3]
        simp only [hlam9, hlam6, hlam3]
        linear_combination -hreq
      have hg'_ne : torusPoly lam g ≠ 0 := fun hz => hg0 (by
        apply MvPolynomial.funext; intro x
        have := congrArg (eval (torusVec lam⁻¹ x)) hz
        rw [eval_torusPoly, map_zero] at this
        have hv : torusVec lam (torusVec lam⁻¹ x) = x := by
          funext i; fin_cases i <;> simp [torusVec, hlam_ne]
        exact (congrArg (fun v => eval v g) hv.symm).trans this)
      refine case3_proof (torusPoly lam g) e he (isHomogeneous_torusPoly _ hg) hg'_ne
        c0' c1' c2' c3' b ?_
      intro x hx
      have hne : torusVec lam x ≠ 0 := fun hz => hx (by
        funext i; have hi := congrFun hz i; fin_cases i <;> simp [torusVec, hlam_ne] at hi ⊢ <;> exact hi)
      have ht := hfg (torusVec lam x) hne
      rw [on_torusVec hlam_ne, ← eval_torusPoly lam g, ← eval_torusPoly lam _] at ht
      have hsc : eval x (torusPoly lam (Lp c0 c1 c2 c3 * Qp k + C α * Ap k + C β * Bp k + C γ * Dp k)) =
          (α * lam ^ 9) * eval x (Lp c0' c1' c2' c3' * Qp k + Ap k + C b * Bp k + C (1 + b) * Dp k) := by
        have hne_a : α * lam ^ 9 ≠ 0 := mul_ne_zero hα0 (pow_ne_zero 9 hlam_ne)
        have hc0m : α * lam ^ 9 * c0' = c0 * lam ^ 8 := mul_div_cancel₀ _ hne_a
        have hc1m : α * lam ^ 9 * c1' = c1 * lam ^ 7 := mul_div_cancel₀ _ hne_a
        have hc2m : α * lam ^ 9 * c2' = c2 * lam ^ 5 := mul_div_cancel₀ _ hne_a
        have hc3m : α * lam ^ 9 * c3' = c3 * lam ^ 4 := mul_div_cancel₀ _ hne_a
        have hbm : α * lam ^ 9 * b = β * lam ^ 6 := mul_div_cancel₀ _ hne_a
        rw [torusPoly_cubic]
        simp only [map_add, map_mul, eval_Lp, eval_Qp, eval_Ap, eval_Bp, eval_Dp, eval_C]
        linear_combination -(hc0m * x 0 + hc1m * x 1 + hc2m * x 2 + hc3m * x 3) * (x 0 * x 3 - x 1 * x 2) -
          hbm * (x 1 ^ 2 * x 3 - x 0 * x 2 ^ 2) + hD_c * (x 2 ^ 3 - x 1 * x 3 ^ 2)
      rw [hsc, mul_eq_zero, or_iff_right (mul_ne_zero hα0 (pow_ne_zero 9 hlam_ne))] at ht
      exact ht

end Helpers

theorem OMA.solution : OMA.R_mo_417544_R1.H1 := by
  intro k _ _ _ ⟨f, g, d, e, hf0, hg0, hd3, he3, hde, hf, hg, hfg⟩
  have hsym : ∃ (f' g' : MvPolynomial (Fin 4) k) (e' : ℕ),
      f' ≠ 0 ∧ g' ≠ 0 ∧ 3 ≤ e' ∧ f'.IsHomogeneous 3 ∧ g'.IsHomogeneous e' ∧
      ∀ x : Fin 4 → k, x ≠ 0 →
        ((MvPolynomial.eval x f' = 0 ∧ MvPolynomial.eval x g' = 0) ↔
          OMA.S_mo_417544.OnMacaulayQuartic x) := by
    rcases hde with rfl | rfl
    · exact ⟨f, g, e, hf0, hg0, he3, hf, hg, hfg⟩
    · exact ⟨g, f, d, hg0, hf0, hd3, hg, hf, fun x hx => by
        simpa [and_comm] using hfg x hx⟩
  obtain ⟨f', g', e', hf'0, hg'0, he'3, hf', hg', hfg'⟩ := hsym
  obtain ⟨c0, c1, c2, c3, α, β, γ, hfeq⟩ := cubic_basis f' hf' (fun x hon =>
    ((hfg' x (OMA.R_mo_417544_R1.on_ne_zero hon)).mpr hon).1)
  have habg : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 := by
    by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl, rfl⟩
    exact abg_ne_zero g' e' (by omega) hg' c0 c1 c2 c3 (fun x hx => by
      simpa [hfeq] using hfg' x hx)
  exact normal_form_contra g' e' he'3 hg' hg'0 c0 c1 c2 c3 α β γ habg (hfeq ▸ hfg')
