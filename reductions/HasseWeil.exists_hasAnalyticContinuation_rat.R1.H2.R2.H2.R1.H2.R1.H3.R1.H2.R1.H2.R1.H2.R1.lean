import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# A large fibre of multiplication by ℓ

Choose x₀ outside a finite bad set, so that Φ_ℓ − x₀·ΨSq_ℓ is separable of degree ℓ²
with no root on the two-torsion. Its ℓ² roots give 2ℓ² points P with ℓ•P = ±Q₀, so one
of the two (equal-sized) fibres has at least ℓ² points. Separability comes from the
Wronskian Φ'·ΨSq − Φ·ΨSq', which has leading coefficient ℓ² and so is nonzero.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

open scoped Classical
open WeierstrassCurve Polynomial

/-- Multiplication by n in terms of x-coordinates: the kernel is cut out by ΨSq n, and
off it the image has x-coordinate Φ n / ΨSq n. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K), W.IsElliptic →
    ∀ n : ℕ, 0 < n → ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
      ((W.ΨSq n).eval x = 0 → (n : ℤ) • Affine.Point.some x y h = 0) ∧
      ((W.ΨSq n).eval x ≠ 0 → ∃ (y' : K) (h' : W.toAffine.Nonsingular
          ((W.Φ n).eval x / (W.ΨSq n).eval x) y'),
        (n : ℤ) • Affine.Point.some x y h = Affine.Point.some _ y' h')

/-- Φ n and ΨSq n have no common root when n is invertible. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K), W.IsElliptic →
    ∀ n : ℕ, (n : K) ≠ 0 → ∀ x : K, (W.ΨSq n).eval x = 0 → (W.Φ n).eval x ≠ 0

theorem wronskian_ne_zero {K : Type} [Field K] (W : WeierstrassCurve K) (n : ℕ) (hn : 2 ≤ n)
    (hK : (n : K) ≠ 0) :
    derivative (W.Φ n) * W.ΨSq n - W.Φ n * derivative (W.ΨSq n) ≠ 0 := by
  obtain ⟨M, hM⟩ : ∃ M, n ^ 2 = M + 2 := ⟨n ^ 2 - 2, by have h4 : 4 ≤ n ^ 2 := (by nlinarith); omega⟩
  have hΦd : (W.Φ n).natDegree = M + 2 := by rw [natDegree_Φ]; simpa using hM
  have hΦc : (W.Φ n).coeff (M + 2) = 1 := by have := W.coeff_Φ n; simpa [hM] using this
  have hSd : (W.ΨSq n).natDegree = M + 1 := by
    rw [W.natDegree_ΨSq (n := (n : ℤ)) (by exact_mod_cast hK)]; simp [hM]
  have hSc : (W.ΨSq n).coeff (M + 1) = (n : K) ^ 2 := by
    have := W.coeff_ΨSq (n : ℤ)
    rw [Int.natAbs_natCast, hM, show M + 2 - 1 = M + 1 by omega] at this
    rw [this, Int.cast_natCast]
  have hc : (n : K) ^ 2 = (M : K) + 2 := by
    have := congrArg (Nat.cast : ℕ → K) hM; push_cast at this; exact this
  have d1 : (derivative (W.Φ n)).natDegree ≤ M + 1 :=
    (natDegree_derivative_le _).trans (by rw [hΦd]; omega)
  have d2 : (derivative (W.ΨSq n)).natDegree ≤ M :=
    (natDegree_derivative_le _).trans (by rw [hSd]; omega)
  have e1 : (derivative (W.Φ n) * W.ΨSq n).coeff ((M + 1) + (M + 1)) = ((M : K) + 2) ^ 2 := by
    rw [coeff_mul_add_eq_of_natDegree_le d1 hSd.le, coeff_derivative, hSc, hΦc, hc]; push_cast
    ring
  have e2 : (W.Φ n * derivative (W.ΨSq n)).coeff ((M + 2) + M) = ((M : K) + 2) * (M + 1) := by
    rw [coeff_mul_add_eq_of_natDegree_le hΦd.le d2, coeff_derivative, hSc, hΦc, hc]; ring
  intro h0
  have := congrArg (fun p => p.coeff ((M + 1) + (M + 1))) h0
  simp only [coeff_sub, coeff_zero] at this
  rw [e1, show (M + 1) + (M + 1) = (M + 2) + M by ring, e2] at this
  apply hK
  have h2 : (n : K) ^ 2 = 0 := by rw [hc]; linear_combination this
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2

theorem fiber_card' (K : Type) [Field K] [IsAlgClosed K] (W : WeierstrassCurve K) (x : K) :
    Nat.card {y : K // W.toAffine.Equation x y} = if W.Ψ₂Sq.eval x = 0 then 1 else 2 := by
  set c := W.a₁ * x + W.a₃ with hc
  set f := x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ with hf
  have hD : W.Ψ₂Sq.eval x = c ^ 2 + 4 * f := by
    simp only [Ψ₂Sq, b₂, b₄, b₆, hc, hf, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  obtain ⟨r, hr⟩ : ∃ r : K, r ^ 2 + c * r - f = 0 := by
    have hdeg : (C 1 * X ^ 2 + C c * X + C (-f) : K[X]).degree ≠ 0 := by
      rw [degree_quadratic one_ne_zero]; decide
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
    refine ⟨r, ?_⟩
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hr
    linear_combination hr
  have key : ∀ y, W.toAffine.Equation x y ↔ y ∈ ({r, -c - r} : Finset K) := by
    intro y
    rw [Affine.equation_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have : (y - r) * (y - (-c - r)) = 0 := by
        simp only [hc] at hr ⊢; simp only [hf] at hr; linear_combination h - hr
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (sub_eq_zero.1 h)
    · rintro (rfl | rfl)
      · simp only [hc, hf] at hr; linear_combination hr
      · simp only [hc, hf] at hr ⊢; linear_combination hr
  have e : {y : K // W.toAffine.Equation x y} ≃ ({r, -c - r} : Finset K) :=
    Equiv.subtypeEquivRight key
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hD]
  have hsq : (2 * r + c) ^ 2 = c ^ 2 + 4 * f := by linear_combination 4 * hr
  by_cases h : r = -c - r
  · have h0 : c ^ 2 + 4 * f = 0 := by
      rw [← hsq]; have : 2 * r + c = 0 := by linear_combination h
      rw [this]; ring
    rw [if_pos h0, ← h]; simp
  · have h0 : c ^ 2 + 4 * f ≠ 0 := by
      rw [← hsq]; intro h'; apply h
      have := (pow_eq_zero_iff (n := 2) (by norm_num)).1 h'
      linear_combination this
    rw [if_neg h0, Finset.card_pair h]

theorem Ψ₂Sq_ne_zero {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] :
    W.Ψ₂Sq ≠ 0 := by
  intro h
  have h0 := congrArg (fun p => p.coeff 0) h
  have h1 := congrArg (fun p => p.coeff 1) h
  have h2 := congrArg (fun p => p.coeff 2) h
  simp [Ψ₂Sq, coeff_X, coeff_C, coeff_X_pow] at h0 h1 h2
  have h1' : 2 * W.b₄ = 0 := by rcases h1 with h | h <;> simp [h]
  apply W.isUnit_Δ.ne_zero
  rw [Δ]
  linear_combination (-b₂ W * W.b₈) * h2 - 4 * W.b₄ ^ 2 * h1' - 27 * W.b₆ * h0 +
    9 * W.b₄ * W.b₆ * h2

theorem main : H1 → H2 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  unfold H1 H2
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2
  intro H1 H2 K _ _ W hW ℓ hℓ _ hℓK
  have hℓpos : 0 < ℓ := hℓ.pos
  set Φ : K[X] := W.Φ (ℓ : ℤ) with hΦ
  set S : K[X] := W.ΨSq (ℓ : ℤ) with hS
  have hΦd : Φ.natDegree = ℓ ^ 2 := by rw [hΦ, natDegree_Φ]; simp
  have hSd : S.natDegree = ℓ ^ 2 - 1 := by
    rw [hS, W.natDegree_ΨSq (n := (ℓ : ℤ)) (by exact_mod_cast hℓK)]; simp
  have hℓ2 : 0 < ℓ ^ 2 := by positivity
  set Wr := derivative Φ * S - Φ * derivative S with hWr
  have hWr0 : Wr ≠ 0 := wronskian_ne_zero W ℓ hℓ.two_le hℓK
  have hP0 : W.Ψ₂Sq ≠ 0 := Ψ₂Sq_ne_zero W
  set Bad : Finset K :=
    (Wr.roots.toFinset ∪ W.Ψ₂Sq.roots.toFinset).image (fun r => Φ.eval r / S.eval r) with hBad
  obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset Bad
  set F : K[X] := Φ - C x₀ * S with hF
  have hFd : F.natDegree = ℓ ^ 2 := by
    rw [hF, natDegree_sub_eq_left_of_natDegree_lt]; · exact hΦd
    rw [hΦd]; exact (natDegree_C_mul_le _ _).trans_lt (by rw [hSd]; omega)
  have hF0 : F ≠ 0 := by intro h; rw [h, natDegree_zero] at hFd; omega
  have evF : ∀ r, F.eval r = 0 → Φ.eval r = x₀ * S.eval r := by
    intro r h; simp only [hF, eval_sub, eval_mul, eval_C] at h; linear_combination h
  have hSr : ∀ r, F.eval r = 0 → S.eval r ≠ 0 := by
    intro r h h'
    exact H2 K W hW ℓ hℓK r h' (by rw [← hΦ, evF r h, h', mul_zero])
  have hx₀r : ∀ r, F.eval r = 0 → Φ.eval r / S.eval r = x₀ := by
    intro r h; rw [evF r h, mul_div_cancel_right₀ _ (hSr r h)]
  have hP2r : ∀ r, F.eval r = 0 → W.Ψ₂Sq.eval r ≠ 0 := by
    intro r h h'
    exact hx₀ (Finset.mem_image.2 ⟨r, Finset.mem_union.2 (Or.inr
      (Multiset.mem_toFinset.2 ((mem_roots hP0).2 h'))), hx₀r r h⟩)
  have hdr : ∀ r, F.eval r = 0 → (derivative F).eval r ≠ 0 := by
    intro r h h'
    have hw : Wr.eval r = 0 := by
      simp only [hF, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
        eval_sub, eval_mul, eval_C] at h'
      simp only [hWr, eval_sub, eval_mul]
      rw [evF r h]; linear_combination (S.eval r) * h'
    exact hx₀ (Finset.mem_image.2 ⟨r, Finset.mem_union.2 (Or.inl
      (Multiset.mem_toFinset.2 ((mem_roots hWr0).2 hw))), hx₀r r h⟩)
  have hnd : F.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro r
    rw [count_roots]
    by_contra hc
    have := (one_lt_rootMultiplicity_iff_isRoot (t := r) hF0).1 (by omega)
    exact hdr r this.1 this.2
  set Rt := F.roots.toFinset with hRt
  have hRtc : Rt.card = ℓ ^ 2 := by
    rw [hRt, Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hFd]
  have memRt : ∀ r, r ∈ Rt ↔ F.eval r = 0 := by
    intro r; rw [hRt, Multiset.mem_toFinset, mem_roots hF0, IsRoot]
  have nonsing : ∀ {x y : K}, W.toAffine.Equation x y → W.toAffine.Nonsingular x y :=
    fun h => Affine.equation_iff_nonsingular.1 h
  have hfin : ∀ x : K, Finite {y : K // W.toAffine.Equation x y} := by
    intro x; apply Nat.finite_of_card_ne_zero; rw [fiber_card' K W x]; split_ifs <;> norm_num
  obtain ⟨⟨y₀, hy₀⟩⟩ : Nonempty {y : K // W.toAffine.Equation x₀ y} := by
    apply Nat.card_pos_iff.1 _ |>.1
    rw [fiber_card' K W x₀]; split_ifs <;> norm_num
  set Q₀ : W.toAffine.Point := Affine.Point.some x₀ y₀ (nonsing hy₀) with hQ₀
  let E := {p : K × K // p.1 ∈ Rt ∧ W.toAffine.Equation p.1 p.2}
  let e : E ≃ Σ r : Rt, {y : K // W.toAffine.Equation r y} :=
    { toFun := fun p => ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩
      invFun := fun s => ⟨(s.1.1, s.2.1), s.1.2, s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hE : Nat.card E = 2 * ℓ ^ 2 := by
    rw [Nat.card_congr e, Nat.card_sigma]
    calc _ = ∑ _a : Rt, 2 := Finset.sum_congr rfl (fun a _ => by
            rw [fiber_card' K W a, if_neg (hP2r a.1 ((memRt _).1 a.2))])
      _ = 2 * ℓ ^ 2 := by simp [hRtc, mul_comm]
  have hEfin : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; omega)
  let Pt : E → W.toAffine.Point := fun p => Affine.Point.some p.1.1 p.1.2 (nonsing p.2.2)
  have xdich : ∀ (a y' : K) (ha : a = x₀) (h' : W.toAffine.Nonsingular a y'),
      Affine.Point.some a y' h' = Q₀ ∨ Affine.Point.some a y' h' = -Q₀ := by
    intro a y' ha h'
    subst ha
    have q1 := h'.1
    rw [Affine.equation_iff] at q1 hy₀
    have : (y' - y₀) * (y' - W.toAffine.negY a y₀) = 0 := by
      simp only [Affine.negY]; linear_combination q1 - hy₀
    rcases mul_eq_zero.1 this with h | h
    · left; obtain rfl := sub_eq_zero.1 h; rfl
    · right; obtain rfl := sub_eq_zero.1 h; rw [hQ₀, Affine.Point.neg_some]
  have key : ∀ p : E, (ℓ : ℤ) • Pt p = Q₀ ∨ (ℓ : ℤ) • Pt p = -Q₀ := by
    intro p
    have hr := (memRt _).1 p.2.1
    obtain ⟨y', h', he⟩ := (H1 K W hW ℓ hℓpos p.1.1 p.1.2 (nonsing p.2.2)).2 (hSr _ hr)
    simp only [Pt]; rw [he]
    exact xdich _ y' (hx₀r _ hr) h'
  let fib := {P : W.toAffine.Point // (ℓ : ℤ) • P = Q₀}
  have hsub : {P : W.toAffine.Point | (ℓ : ℤ) • P = Q₀} ⊆ Set.range Pt := by
    intro P hP
    simp only [Set.mem_ofPred_eq] at hP
    cases P with
    | zero =>
      change (ℓ : ℤ) • (0 : W.toAffine.Point) = Q₀ at hP
      rw [zsmul_zero] at hP; exact absurd hP.symm (Affine.Point.some_ne_zero _)
    | some x y h =>
      have H := H1 K W hW ℓ hℓpos x y h
      by_cases hSx : S.eval x = 0
      · rw [H.1 hSx] at hP; exact absurd hP.symm (Affine.Point.some_ne_zero _)
      · obtain ⟨y', h', he⟩ := H.2 hSx
        rw [he, hQ₀, Affine.Point.some.injEq] at hP
        have hFx : F.eval x = 0 := by
          simp only [hF, eval_sub, eval_mul, eval_C]
          rw [← hP.1, div_mul_cancel₀ _ hSx]; exact sub_self _
        exact ⟨⟨(x, y), (memRt x).2 hFx, h.1⟩, rfl⟩
  have hfibfin : Finite fib := ((Set.finite_range Pt).subset hsub).to_subtype
  let g : E → fib ⊕ fib := fun p =>
    if h : (ℓ : ℤ) • Pt p = Q₀ then .inl ⟨Pt p, h⟩
    else .inr ⟨-Pt p, by rw [smul_neg, (key p).resolve_left h, neg_neg]⟩
  have hPt : Function.Injective Pt := by
    intro a b hab
    simp only [Pt, Affine.Point.some.injEq] at hab
    exact Subtype.ext (Prod.ext hab.1 hab.2)
  have hg : Function.Injective g := by
    intro a b hab
    simp only [g] at hab
    split_ifs at hab
    all_goals first
      | exact hPt (congrArg Subtype.val (Sum.inl_injective hab))
      | exact (Sum.inl_ne_inr hab).elim
      | exact (Sum.inr_ne_inl hab).elim
      | exact hPt (neg_injective (congrArg Subtype.val (Sum.inr_injective hab)))
  refine ⟨Q₀, ?_⟩
  have := Nat.card_le_card_of_injective g hg
  rw [Nat.card_sum, hE] at this
  change ℓ ^ 2 ≤ Nat.card fib
  omega

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
