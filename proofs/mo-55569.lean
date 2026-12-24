import OMAStatements.S_mo_55569

/-!
# Disproof of MathOverflow 55569: The scheme-theoretic flow-in locus

We construct a counterexample over `ℂ` in which `X = Proj R` is the smooth projective cubic scroll
`Bl_p(ℙ²_ℂ) ⊆ ℙ⁴_ℂ` with homogeneous coordinates `x₀, x₁, x₂, x₃, x₄` (defined by the `2 × 2`
minors `x₁² = x₀ x₂`, `x₀ x₄ = x₁ x₃`, `x₁ x₄ = x₂ x₃`) and `𝔾ₘ`-weights `(1, -1, -3, 2, 0)`, and
`S = R / (x₀, x₁, x₂, x₃) ≅ ℂ[x₄]`, so that every element of nonzero `ℤ`-degree vanishes in `S`,
`Y = Proj S ≅ Spec ℂ` is smooth and a connected component of the four-point scheme-theoretic fixed
locus `X^T ≅ Spec (ℂ⁴)`, and `R ⊗_{R⁺} S ≅ R / (x₀, x₃) ≅ ℂ[x₁, x₂, x₄] / (x₁², x₁ x₄)`. The
resulting scheme-theoretic flow-in locus `V = Proj (R ⊗_{R⁺} S)` is irreducible (with underlying
reduced scheme `ℙ¹_ℂ = V₊(x₁)`) and generically reduced (its dense affine open `D₊(x₄) ≅ 𝔸¹_ℂ` is
reduced), but not reduced because `[x₁ / x₂] ∈ (R ⊗_{R⁺} S)_{(x₂)}` is a nonzero nilpotent element
(an embedded point supported at `[0 : 1 : 0]`).
-/

namespace OMA.P_mo_55569

open AlgebraicGeometry CategoryTheory OMA.S_mo_55569
open scoped TensorProduct

/-! ### Section 1: The cubic scroll ring `R` (`X = Bl_p(ℙ²_ℂ) ⊆ ℙ⁴_ℂ`) and quotient `S = ℂ[T]` -/

private abbrev P3 : Type := MvPolynomial (Fin 3) ℂ

private def Valid (e : Fin 3 →₀ ℕ) : Prop :=
  e 2 ≤ e 0 ∧ e 1 + e 2 ≤ 2 * e 0

private lemma valid_zero : Valid 0 := ⟨le_rfl, le_rfl⟩

private lemma valid_add {e₁ e₂ : Fin 3 →₀ ℕ} (h₁ : Valid e₁) (h₂ : Valid e₂) :
    Valid (e₁ + e₂) := by
  simp only [Valid, Finsupp.add_apply] at *
  omega

private noncomputable def exp3 (n a b : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![n, a, b]

private lemma exp3_apply_0 (n a b : ℕ) : exp3 n a b 0 = n := rfl
private lemma exp3_apply_1 (n a b : ℕ) : exp3 n a b 1 = a := rfl
private lemma exp3_apply_2 (n a b : ℕ) : exp3 n a b 2 = b := rfl

private lemma exp3_self (e : Fin 3 →₀ ℕ) : exp3 (e 0) (e 1) (e 2) = e := by
  ext i
  fin_cases i <;> rfl

private lemma exp3_zero : exp3 0 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

private lemma exp3_add (n₁ a₁ b₁ n₂ a₂ b₂ : ℕ) :
    exp3 n₁ a₁ b₁ + exp3 n₂ a₂ b₂ = exp3 (n₁ + n₂) (a₁ + a₂) (b₁ + b₂) := by
  ext i
  fin_cases i <;> rfl

private lemma exp3_inj {n₁ a₁ b₁ n₂ a₂ b₂ : ℕ}
    (h : exp3 n₁ a₁ b₁ = exp3 n₂ a₂ b₂) : n₁ = n₂ ∧ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨congrArg (fun e => e 0) h, congrArg (fun e => e 1) h, congrArg (fun e => e 2) h⟩

private lemma valid_exp3 {n a b : ℕ} : Valid (exp3 n a b) ↔ b ≤ n ∧ a + b ≤ 2 * n :=
  Iff.rfl

private noncomputable def RSub : Subalgebra ℂ P3 where
  carrier := {p : P3 | ∀ e ∈ p.support, Valid e}
  mul_mem' {p₁ p₂} h₁ h₂ e he := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at he
    obtain ⟨⟨e₁, e₂⟩, he₁₂, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [Finset.mem_antidiagonal] at he₁₂
    rw [← he₁₂]
    exact valid_add
      (h₁ e₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)))
      (h₂ e₂ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)))
  one_mem' e he := by
    have h0 : e = 0 := by
      by_contra hne
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one, if_neg (Ne.symm hne)] at he
      exact he rfl
    simpa [h0] using valid_zero
  add_mem' {p₁ p₂} h₁ h₂ e he := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact h₁ e h
    · exact h₂ e h
  zero_mem' e he := by simp at he
  algebraMap_mem' c e he := by
    have h0 : e = 0 := by
      by_contra hne
      rw [MvPolynomial.mem_support_iff, MvPolynomial.algebraMap_eq,
        MvPolynomial.coeff_C, if_neg (Ne.symm hne)] at he
      exact he rfl
    simpa [h0] using valid_zero

private abbrev R : Type := RSub

private noncomputable def monC (n a b : ℕ) (c : ℂ) (h : b ≤ n ∧ a + b ≤ 2 * n) : R :=
  ⟨MvPolynomial.monomial (exp3 n a b) c, fun e he => by
    have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
    rwa [heq]⟩

private noncomputable def mon (n a b : ℕ) (h : b ≤ n ∧ a + b ≤ 2 * n) : R :=
  monC n a b 1 h

private lemma smul_mon (c : ℂ) (n a b : ℕ) (h : b ≤ n ∧ a + b ≤ 2 * n) :
    c • mon n a b h = monC n a b c h := by
  apply Subtype.ext
  change c • MvPolynomial.monomial (exp3 n a b) (1 : ℂ) = MvPolynomial.monomial (exp3 n a b) c
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

private lemma mon_zero : mon 0 0 0 ⟨le_rfl, le_rfl⟩ = 1 := by
  apply Subtype.ext
  change MvPolynomial.monomial (exp3 0 0 0) (1 : ℂ) = 1
  rw [exp3_zero, MvPolynomial.monomial_zero']
  exact map_one MvPolynomial.C

private lemma mon_mul {n₁ a₁ b₁ n₂ a₂ b₂ : ℕ}
    (h₁ : b₁ ≤ n₁ ∧ a₁ + b₁ ≤ 2 * n₁) (h₂ : b₂ ≤ n₂ ∧ a₂ + b₂ ≤ 2 * n₂) :
    mon n₁ a₁ b₁ h₁ * mon n₂ a₂ b₂ h₂ =
      mon (n₁ + n₂) (a₁ + a₂) (b₁ + b₂) (by omega) := by
  apply Subtype.ext
  change MvPolynomial.monomial (exp3 n₁ a₁ b₁) (1 : ℂ) *
      MvPolynomial.monomial (exp3 n₂ a₂ b₂) (1 : ℂ) =
    MvPolynomial.monomial (exp3 (n₁ + n₂) (a₁ + a₂) (b₁ + b₂)) (1 : ℂ)
  rw [MvPolynomial.monomial_mul, exp3_add, one_mul]

private lemma mon_pow {n a b : ℕ} (h : b ≤ n ∧ a + b ≤ 2 * n) (k : ℕ) :
    mon n a b h ^ k = mon (k * n) (k * a) (k * b) (by
      refine ⟨Nat.mul_le_mul_left k h.1, ?_⟩
      calc k * a + k * b = k * (a + b) := (Nat.mul_add k a b).symm
        _ ≤ k * (2 * n) := Nat.mul_le_mul_left k h.2
        _ = 2 * (k * n) := by ring) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact mon_zero.symm
  | succ k ih =>
    rw [pow_succ, ih, mon_mul]
    have hn : k * n + n = (k + 1) * n := by ring
    have ha : k * a + a = (k + 1) * a := by ring
    have hb : k * b + b = (k + 1) * b := by ring
    congr 1

private lemma r_eq_sum (r : R) :
    r = ∑ e ∈ r.1.support.attach,
      (r.1.coeff e.1) • mon (e.1 0) (e.1 1) (e.1 2) (r.2 e.1 e.2) := by
  apply Subtype.ext
  conv_lhs => rw [r.1.as_sum]
  rw [AddSubmonoidClass.coe_finsetSum, ← Finset.sum_attach (s := r.1.support)]
  refine Finset.sum_congr rfl fun e _ => ?_
  change MvPolynomial.monomial e.1 (r.1.coeff e.1) =
    (r.1.coeff e.1) • MvPolynomial.monomial (exp3 (e.1 0) (e.1 1) (e.1 2)) (1 : ℂ)
  rw [exp3_self, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

private noncomputable def x0 : R := mon 1 0 0 (by omega)
private noncomputable def x1 : R := mon 1 1 0 (by omega)
private noncomputable def x2 : R := mon 1 2 0 (by omega)
private noncomputable def x3 : R := mon 1 0 1 (by omega)
private noncomputable def x4 : R := mon 1 1 1 (by omega)

private lemma x1_sq : x1 ^ 2 = x0 * x2 := by
  dsimp [x0, x1, x2]
  rw [mon_pow, mon_mul]

private lemma mon_ext {n₁ a₁ b₁ n₂ a₂ b₂ : ℕ}
    {h₁ : b₁ ≤ n₁ ∧ a₁ + b₁ ≤ 2 * n₁} {h₂ : b₂ ≤ n₂ ∧ a₂ + b₂ ≤ 2 * n₂}
    (hn : n₁ = n₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    mon n₁ a₁ b₁ h₁ = mon n₂ a₂ b₂ h₂ := by
  subst hn; subst ha; subst hb; rfl

private lemma x1_mul_x4 : x1 * x4 = x2 * x3 := by
  dsimp [x1, x2, x3, x4]
  rw [mon_mul, mon_mul]

private def zdeg (e : Fin 3 →₀ ℕ) : ℤ :=
  -2 * (e 1 : ℤ) + (e 2 : ℤ) + (e 0 : ℤ)

private def bideg (e : Fin 3 →₀ ℕ) : ℕ × ℤ :=
  (e 0, zdeg e)

private lemma bideg_zero : bideg 0 = 0 := by
  simp [bideg, zdeg, Prod.ext_iff]

private lemma bideg_add (e₁ e₂ : Fin 3 →₀ ℕ) : bideg (e₁ + e₂) = bideg e₁ + bideg e₂ := by
  refine Prod.ext rfl ?_
  change -2 * ((e₁ 1 + e₂ 1 : ℕ) : ℤ) + ((e₁ 2 + e₂ 2 : ℕ) : ℤ) + ((e₁ 0 + e₂ 0 : ℕ) : ℤ) =
    (-2 * (e₁ 1 : ℤ) + (e₁ 2 : ℤ) + (e₁ 0 : ℤ)) + (-2 * (e₂ 1 : ℤ) + (e₂ 2 : ℤ) + (e₂ 0 : ℤ))
  push_cast
  ring

/-- General grading builder on `R` from any additive degree map `δ : (Fin 3 →₀ ℕ) → ι`. -/
private noncomputable def rPiece {ι : Type} (δ : (Fin 3 →₀ ℕ) → ι) (d : ι) : Submodule ℂ R where
  carrier := {r : R | ∀ e ∈ r.1.support, δ e = d}
  add_mem' {r₁ r₂} h₁ h₂ e he := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact h₁ e h
    · exact h₂ e h
  zero_mem' e he := by simp at he
  smul_mem' c r hr e he :=
    hr e (MvPolynomial.support_smul he)

private noncomputable def rFilter {ι : Type} [DecidableEq ι] (δ : (Fin 3 →₀ ℕ) → ι)
    (d : ι) (r : R) : rPiece δ d :=
  ⟨⟨∑ e ∈ r.1.support with δ e = d, MvPolynomial.monomial e (r.1.coeff e), fun e he => by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
      obtain ⟨e', he', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      rw [MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with heq
      · exact heq ▸ r.2 e' (Finset.mem_of_mem_filter e' he')
      · exact absurd rfl hne⟩,
    fun e he => by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
      obtain ⟨e', he', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      rw [MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with heq
      · exact heq ▸ (Finset.mem_filter.mp he').2
      · exact absurd rfl hne⟩

private lemma rFilter_coeff {ι : Type} [DecidableEq ι] (δ : (Fin 3 →₀ ℕ) → ι)
    (d : ι) (r : R) (e : Fin 3 →₀ ℕ) :
    (rFilter δ d r).1.1.coeff e = if δ e = d then r.1.coeff e else 0 := by
  change (∑ e' ∈ r.1.support with δ e' = d, MvPolynomial.monomial e' (r.1.coeff e')).coeff e = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hmem : e ∈ r.1.support.filter (fun e' => δ e' = d)
  · rw [Finset.sum_eq_single e (fun b _ hb => if_neg hb) (fun h => absurd hmem h),
      if_pos rfl, if_pos (Finset.mem_filter.mp hmem).2]
  · rw [Finset.sum_eq_zero fun b hb => if_neg fun (hbe : b = e) => hmem (hbe ▸ hb)]
    rw [Finset.mem_filter, MvPolynomial.mem_support_iff] at hmem
    by_cases hd : δ e = d
    · rw [if_pos hd]
      by_contra hne
      exact hmem ⟨Ne.symm hne, hd⟩
    · rw [if_neg hd]

private noncomputable def rDecompFun {ι : Type} [DecidableEq ι] (δ : (Fin 3 →₀ ℕ) → ι)
    (r : R) : DirectSum ι (fun d => rPiece δ d) :=
  DFinsupp.mk (r.1.support.image δ) fun d => rFilter δ d.1 r

private lemma rDecompFun_apply {ι : Type} [DecidableEq ι] (δ : (Fin 3 →₀ ℕ) → ι)
    (r : R) (d : ι) : rDecompFun δ r d = rFilter δ d r := by
  change (if d ∈ r.1.support.image δ then rFilter δ d r else 0) = rFilter δ d r
  split_ifs with h
  · rfl
  · apply Subtype.ext
    apply Subtype.ext
    ext e
    rw [rFilter_coeff]
    change (0 : P3).coeff e = if δ e = d then r.1.coeff e else 0
    rw [MvPolynomial.coeff_zero]
    symm
    split_ifs with hd
    · by_contra hne
      exact h (Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr hne, hd⟩)
    · rfl

private lemma rPiece_one_mem {ι : Type} [Zero ι] (δ : (Fin 3 →₀ ℕ) → ι) (h0 : δ 0 = 0) :
    (1 : R) ∈ rPiece δ 0 := by
  intro e he
  have he0 : e = 0 := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, OneMemClass.coe_one,
      MvPolynomial.coeff_one, if_neg (Ne.symm hne)] at he
    exact he rfl
  rw [he0, h0]

private lemma rPiece_mul_mem {ι : Type} [Add ι] (δ : (Fin 3 →₀ ℕ) → ι)
    (hadd : ∀ e₁ e₂, δ (e₁ + e₂) = δ e₁ + δ e₂) (i j : ι) {r₁ r₂ : R}
    (h₁ : r₁ ∈ rPiece δ i) (h₂ : r₂ ∈ rPiece δ j) : r₁ * r₂ ∈ rPiece δ (i + j) := by
  intro e he
  rw [MvPolynomial.mem_support_iff, MulMemClass.coe_mul, MvPolynomial.coeff_mul] at he
  obtain ⟨⟨e₁, e₂⟩, he₁₂, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [Finset.mem_antidiagonal] at he₁₂
  rw [← he₁₂, hadd,
    h₁ e₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)),
    h₂ e₂ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))]

private lemma rPiece_left_inv {ι : Type} [DecidableEq ι] (δ : (Fin 3 →₀ ℕ) → ι) :
    Function.LeftInverse (DirectSum.coeAddMonoidHom (rPiece δ)) (rDecompFun δ) := by
  intro r
  apply Subtype.ext
  ext e
  rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, AddSubmonoidClass.coe_finsetSum,
    MvPolynomial.coeff_sum]
  simp_rw [rDecompFun_apply, rFilter_coeff]
  by_cases hmem : δ e ∈ (rDecompFun δ r).support
  · rw [Finset.sum_eq_single (δ e) (fun d _ hd => if_neg (Ne.symm hd))
      (fun h => absurd hmem h), if_pos rfl]
  · rw [Finset.sum_eq_zero fun d hd => if_neg fun (hed : δ e = d) => hmem (hed ▸ hd)]
    rw [DFinsupp.mem_support_toFun, rDecompFun_apply, not_not] at hmem
    have hc := congrArg (fun x : rPiece δ (δ e) => x.1.1.coeff e) hmem
    rw [rFilter_coeff, if_pos rfl] at hc
    exact hc.symm

private lemma rPiece_right_inv {ι : Type} [DecidableEq ι] (δ : (Fin 3 →₀ ℕ) → ι) :
    Function.RightInverse (DirectSum.coeAddMonoidHom (rPiece δ)) (rDecompFun δ) := by
  intro x
  ext d e
  rw [rDecompFun_apply, rFilter_coeff, DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum,
    AddSubmonoidClass.coe_finsetSum, MvPolynomial.coeff_sum]
  split_ifs with hd
  · subst hd
    by_cases hmem : δ e ∈ x.support
    · refine Finset.sum_eq_single (δ e) (fun i _ hi => ?_) (fun h => absurd hmem h)
      by_contra hne
      exact hi ((x i).2 e (MvPolynomial.mem_support_iff.mpr hne)).symm
    · rw [Finset.sum_eq_zero]
      · have hx0 : x (δ e) = 0 := by
          by_contra hne
          exact hmem ((DFinsupp.mem_support_toFun x (δ e)).mpr hne)
        rw [hx0]
        rfl
      · intro i hi
        by_contra hne
        exact hmem (((x i).2 e (MvPolynomial.mem_support_iff.mpr hne)) ▸ hi)
  · symm
    by_contra hne
    exact hd ((x d).2 e (MvPolynomial.mem_support_iff.mpr hne))

private noncomputable def 𝒜 : ℕ × ℤ → Submodule ℂ R := rPiece bideg
private noncomputable instance instGraded𝒜 : GradedAlgebra 𝒜 where
  one_mem := rPiece_one_mem bideg bideg_zero
  mul_mem i j _ _ := rPiece_mul_mem bideg bideg_add i j
  decompose' := rDecompFun bideg
  left_inv := rPiece_left_inv bideg
  right_inv := rPiece_right_inv bideg

private noncomputable def 𝒜nat : ℕ → Submodule ℂ R := rPiece (fun e => e 0)
private noncomputable instance instGraded𝒜nat : GradedAlgebra 𝒜nat where
  one_mem := rPiece_one_mem (fun e => e 0) rfl
  mul_mem i j _ _ := rPiece_mul_mem (fun e => e 0) (fun _ _ => rfl) i j
  decompose' := rDecompFun (fun e => e 0)
  left_inv := rPiece_left_inv (fun e => e 0)
  right_inv := rPiece_right_inv (fun e => e 0)

private lemma mon_mem_𝒜 (n a b : ℕ) (h : b ≤ n ∧ a + b ≤ 2 * n) :
    mon n a b h ∈ 𝒜 (n, -2 * (a : ℤ) + (b : ℤ) + (n : ℤ)) := by
  intro e he
  have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
  subst heq
  rfl

private lemma mon_mem_𝒜nat (n a b : ℕ) (h : b ≤ n ∧ a + b ≤ 2 * n) :
    mon n a b h ∈ 𝒜nat n := by
  intro e he
  have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
  subst heq
  rfl

private lemma 𝒜_le_𝒜nat (n : ℕ) (m : ℤ) : 𝒜 (n, m) ≤ 𝒜nat n :=
  fun _ hr e he => (Prod.mk.inj (hr e he)).1

private lemma 𝒜nat_eq_iSup (n : ℕ) : 𝒜nat n = ⨆ m : ℤ, 𝒜 (n, m) := by
  refine le_antisymm ?_ (iSup_le (𝒜_le_𝒜nat n))
  intro r hr
  rw [r_eq_sum r]
  refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
  have hn : e.1 0 = n := hr e.1 e.2
  refine Submodule.mem_iSup_of_mem (-2 * (e.1 1 : ℤ) + (e.1 2 : ℤ) + (e.1 0 : ℤ)) ?_
  simpa [hn] using mon_mem_𝒜 (e.1 0) (e.1 1) (e.1 2) (r.2 e.1 e.2)

private lemma algebraMap_𝒜nat_zero_bijective :
    Function.Bijective (algebraMap ℂ (𝒜nat 0)) := by
  refine ⟨fun c₁ c₂ h => ?_, fun r => ?_⟩
  · have hc := congrArg (fun x : 𝒜nat 0 => x.1.1.coeff 0) h
    simpa [Algebra.algebraMap_eq_smul_one] using hc
  · refine ⟨r.1.1.coeff 0, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    ext e
    change (algebraMap ℂ P3 (r.1.1.coeff 0)).coeff e = r.1.1.coeff e
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
    split_ifs with he
    · rw [he]
    · symm
      by_contra hne
      have hmem : e ∈ r.1.1.support := MvPolynomial.mem_support_iff.mpr hne
      have h0 : e 0 = 0 := r.2 e hmem
      have hv : Valid e := r.1.2 e hmem
      dsimp [Valid] at hv
      have he0 : e = 0 := by
        rw [← exp3_self e, ← exp3_zero]
        congr 1 <;> omega
      exact he he0.symm

/-- The quotient ring `S = ℂ[T]` and its `ℕ × ℤ`- and `ℕ`-gradings. -/
private abbrev S : Type := Polynomial ℂ

private noncomputable def sPiece {ι : Type} (δ : ℕ → ι) (d : ι) : Submodule ℂ S where
  carrier := {s : S | ∀ n ∈ s.support, δ n = d}
  add_mem' {s₁ s₂} h₁ h₂ n hn := by
    rcases Finset.mem_union.mp (Polynomial.support_add hn) with h | h
    · exact h₁ n h
    · exact h₂ n h
  zero_mem' n hn := by simp at hn
  smul_mem' c s hs n hn := hs n (Polynomial.support_smul c s hn)

private noncomputable def sFilter {ι : Type} [DecidableEq ι] (δ : ℕ → ι)
    (d : ι) (s : S) : sPiece δ d :=
  ⟨∑ n ∈ s.support with δ n = d, Polynomial.monomial n (s.coeff n), fun n hn => by
    rw [Polynomial.mem_support_iff, Polynomial.finsetSum_coeff] at hn
    obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [Polynomial.coeff_monomial] at hne
    split_ifs at hne with heq
    · exact heq ▸ (Finset.mem_filter.mp hk).2
    · exact absurd rfl hne⟩

private lemma sFilter_coeff {ι : Type} [DecidableEq ι] (δ : ℕ → ι)
    (d : ι) (s : S) (n : ℕ) :
    (sFilter δ d s).1.coeff n = if δ n = d then s.coeff n else 0 := by
  change (∑ k ∈ s.support with δ k = d, Polynomial.monomial k (s.coeff k)).coeff n = _
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hmem : n ∈ s.support.filter (fun k => δ k = d)
  · rw [Finset.sum_eq_single n (fun k _ hk => if_neg hk) (fun h => absurd hmem h),
      if_pos rfl, if_pos (Finset.mem_filter.mp hmem).2]
  · rw [Finset.sum_eq_zero fun k hk => if_neg fun (hkn : k = n) => hmem (hkn ▸ hk)]
    rw [Finset.mem_filter, Polynomial.mem_support_iff] at hmem
    by_cases hd : δ n = d
    · rw [if_pos hd]
      by_contra hne
      exact hmem ⟨Ne.symm hne, hd⟩
    · rw [if_neg hd]

private noncomputable def sDecompFun {ι : Type} [DecidableEq ι] (δ : ℕ → ι)
    (s : S) : DirectSum ι (fun d => sPiece δ d) :=
  DFinsupp.mk (s.support.image δ) fun d => sFilter δ d.1 s

private lemma sDecompFun_apply {ι : Type} [DecidableEq ι] (δ : ℕ → ι)
    (s : S) (d : ι) : sDecompFun δ s d = sFilter δ d s := by
  change (if d ∈ s.support.image δ then sFilter δ d s else 0) = sFilter δ d s
  split_ifs with h
  · rfl
  · apply Subtype.ext
    ext n
    rw [sFilter_coeff]
    change (0 : S).coeff n = if δ n = d then s.coeff n else 0
    rw [Polynomial.coeff_zero]
    symm
    split_ifs with hd
    · by_contra hne
      exact h (Finset.mem_image.mpr ⟨n, Polynomial.mem_support_iff.mpr hne, hd⟩)
    · rfl

private lemma sPiece_one_mem {ι : Type} [Zero ι] (δ : ℕ → ι) (h0 : δ 0 = 0) :
    (1 : S) ∈ sPiece δ 0 := by
  intro n hn
  have hn0 : n = 0 := by
    by_contra hne
    rw [Polynomial.mem_support_iff, Polynomial.coeff_one] at hn
    exact hn (if_neg hne)
  rw [hn0, h0]

private lemma sPiece_mul_mem {ι : Type} [Add ι] (δ : ℕ → ι)
    (hadd : ∀ n₁ n₂, δ (n₁ + n₂) = δ n₁ + δ n₂) (i j : ι) {s₁ s₂ : S}
    (h₁ : s₁ ∈ sPiece δ i) (h₂ : s₂ ∈ sPiece δ j) : s₁ * s₂ ∈ sPiece δ (i + j) := by
  intro n hn
  rw [Polynomial.mem_support_iff, Polynomial.coeff_mul] at hn
  obtain ⟨⟨n₁, n₂⟩, hn₁₂, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [Finset.mem_antidiagonal] at hn₁₂
  rw [← hn₁₂, hadd,
    h₁ n₁ (Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)),
    h₂ n₂ (Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))]

private lemma sPiece_left_inv {ι : Type} [DecidableEq ι] (δ : ℕ → ι) :
    Function.LeftInverse (DirectSum.coeAddMonoidHom (sPiece δ)) (sDecompFun δ) := by
  intro s
  ext n
  rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, Polynomial.finsetSum_coeff]
  simp_rw [sDecompFun_apply, sFilter_coeff]
  by_cases hmem : δ n ∈ (sDecompFun δ s).support
  · rw [Finset.sum_eq_single (δ n) (fun d _ hd => if_neg (Ne.symm hd))
      (fun h => absurd hmem h), if_pos rfl]
  · rw [Finset.sum_eq_zero fun d hd => if_neg fun (hnd : δ n = d) => hmem (hnd ▸ hd)]
    rw [DFinsupp.mem_support_toFun, sDecompFun_apply, not_not] at hmem
    have hc := congrArg (fun x : sPiece δ (δ n) => x.1.coeff n) hmem
    rw [sFilter_coeff, if_pos rfl] at hc
    exact hc.symm

private lemma sPiece_right_inv {ι : Type} [DecidableEq ι] (δ : ℕ → ι) :
    Function.RightInverse (DirectSum.coeAddMonoidHom (sPiece δ)) (sDecompFun δ) := by
  intro x
  ext d n
  rw [sDecompFun_apply, sFilter_coeff,
    DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, Polynomial.finsetSum_coeff]
  split_ifs with hd
  · subst hd
    by_cases hmem : δ n ∈ x.support
    · refine Finset.sum_eq_single (δ n) (fun i _ hi => ?_) (fun h => absurd hmem h)
      by_contra hne
      exact hi ((x i).2 n (Polynomial.mem_support_iff.mpr hne)).symm
    · rw [Finset.sum_eq_zero]
      · have hx0 : x (δ n) = 0 := by
          by_contra hne
          exact hmem ((DFinsupp.mem_support_toFun x (δ n)).mpr hne)
        rw [hx0]
        rfl
      · intro i hi
        by_contra hne
        exact hmem (((x i).2 n (Polynomial.mem_support_iff.mpr hne)) ▸ hi)
  · symm
    by_contra hne
    exact hd ((x d).2 n (Polynomial.mem_support_iff.mpr hne))

private noncomputable def 𝒮 : ℕ × ℤ → Submodule ℂ S := sPiece fun n => (n, 0)
private noncomputable instance instGraded𝒮 : GradedAlgebra 𝒮 where
  one_mem := sPiece_one_mem (fun n => (n, 0)) rfl
  mul_mem i j _ _ := sPiece_mul_mem (fun n => (n, 0)) (fun _ _ => by simp) i j
  decompose' := sDecompFun fun n => (n, 0)
  left_inv := sPiece_left_inv fun n => (n, 0)
  right_inv := sPiece_right_inv fun n => (n, 0)

private noncomputable def 𝒮nat : ℕ → Submodule ℂ S := sPiece id
private noncomputable instance instGraded𝒮nat : GradedAlgebra 𝒮nat where
  one_mem := sPiece_one_mem id rfl
  mul_mem i j _ _ := sPiece_mul_mem id (fun _ _ => rfl) i j
  decompose' := sDecompFun id
  left_inv := sPiece_left_inv id
  right_inv := sPiece_right_inv id

private lemma 𝒮nat_eq_iSup (n : ℕ) : 𝒮nat n = ⨆ m : ℤ, 𝒮 (n, m) := by
  refine le_antisymm ?_ (iSup_le fun m s hs k hk => (Prod.mk.inj (hs k hk)).1)
  intro s hs
  refine Submodule.mem_iSup_of_mem (0 : ℤ) fun k hk => ?_
  exact Prod.ext (hs k hk) rfl

private lemma algebraMap_𝒮nat_zero_bijective :
    Function.Bijective (algebraMap ℂ (𝒮nat 0)) := by
  refine ⟨fun c₁ c₂ h => ?_, fun s => ?_⟩
  · have hc := congrArg (fun x : 𝒮nat 0 => x.1.coeff 0) h
    simpa [Algebra.algebraMap_eq_smul_one] using hc
  · refine ⟨s.1.coeff 0, ?_⟩
    apply Subtype.ext
    ext n
    change (Polynomial.C (s.1.coeff 0)).coeff n = s.1.coeff n
    rw [Polynomial.coeff_C]
    split_ifs with hn
    · rw [hn]
    · symm
      by_contra hne
      exact hn (s.2 n (Polynomial.mem_support_iff.mpr hne))

private noncomputable def qFun (r : R) : S :=
  ∑ n ∈ r.1.support.image (fun e => e 0), Polynomial.monomial n (r.1.coeff (exp3 n n n))

private lemma qFun_coeff (r : R) (n : ℕ) : (qFun r).coeff n = r.1.coeff (exp3 n n n) := by
  dsimp [qFun]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hmem : n ∈ r.1.support.image (fun e => e 0)
  · rw [Finset.sum_eq_single n (fun k _ hk => if_neg hk)
      (fun h => absurd hmem h), if_pos rfl]
  · rw [Finset.sum_eq_zero fun k hk => if_neg fun (hkn : k = n) => hmem (hkn ▸ hk)]
    symm
    by_contra hne
    exact hmem (Finset.mem_image.mpr ⟨exp3 n n n, MvPolynomial.mem_support_iff.mpr hne, rfl⟩)

private noncomputable def qAlg : R →ₐ[ℂ] S where
  toFun := qFun
  map_one' := by
    ext n
    rw [qFun_coeff, Polynomial.coeff_one]
    change (1 : P3).coeff (exp3 n n n) = _
    rw [MvPolynomial.coeff_one]
    by_cases hn : n = 0
    · subst hn
      rw [exp3_zero, if_pos rfl, if_pos rfl]
    · rw [if_neg hn, if_neg]
      intro h
      exact hn (congrArg (fun e => e 0) h).symm
  map_mul' r₁ r₂ := by
    ext n
    rw [qFun_coeff, Polynomial.coeff_mul]
    change (r₁.1 * r₂.1).coeff (exp3 n n n) = _
    rw [MvPolynomial.coeff_mul]
    symm
    let emb : ℕ × ℕ → (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) :=
      fun p => (exp3 p.1 p.1 p.1, exp3 p.2 p.2 p.2)
    have hinj : Set.InjOn emb (Finset.antidiagonal n) := fun p₁ _ p₂ _ h =>
      Prod.ext (congrArg (fun e => e 0) (Prod.mk.inj h).1)
        (congrArg (fun e => e 0) (Prod.mk.inj h).2)
    simp_rw [qFun_coeff]
    rw [← Finset.sum_image (f := fun q : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) =>
      r₁.1.coeff q.1 * r₂.1.coeff q.2) hinj]
    refine Finset.sum_subset (fun q hq => ?_) (fun q hq hnot => ?_)
    · rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rw [Finset.mem_antidiagonal] at hp ⊢
      rw [exp3_add, hp]
    · by_contra hne
      have hv₁ : Valid q.1 :=
        r₁.2 q.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
      have hv₂ : Valid q.2 :=
        r₂.2 q.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
      rw [Finset.mem_antidiagonal] at hq
      have h0 : q.1 0 + q.2 0 = n := by
        simpa only [Finsupp.add_apply, exp3_apply_0] using congrArg (fun e => e 0) hq
      have h1 : q.1 1 + q.2 1 = n := by
        simpa only [Finsupp.add_apply, exp3_apply_1] using congrArg (fun e => e 1) hq
      have h2 : q.1 2 + q.2 2 = n := by
        simpa only [Finsupp.add_apply, exp3_apply_2] using congrArg (fun e => e 2) hq
      dsimp [Valid] at hv₁ hv₂
      refine hnot (Finset.mem_image.mpr ⟨(q.1 0, q.2 0), Finset.mem_antidiagonal.mpr h0, ?_⟩)
      have hq12 : q.1 2 = q.1 0 := by omega
      have hq22 : q.2 2 = q.2 0 := by omega
      have hq11 : q.1 1 = q.1 0 := by omega
      have hq21 : q.2 1 = q.2 0 := by omega
      refine Prod.ext ?_ ?_
      · dsimp [emb]; conv_rhs => rw [← exp3_self q.1, hq11, hq12]
      · dsimp [emb]; conv_rhs => rw [← exp3_self q.2, hq21, hq22]
  map_zero' := by ext n; simp [qFun_coeff]
  map_add' r₁ r₂ := by ext n; simp [qFun_coeff]
  commutes' c := by
    ext n
    rw [qFun_coeff]
    change (MvPolynomial.C c).coeff (exp3 n n n) = (Polynomial.C c).coeff n
    rw [MvPolynomial.coeff_C, Polynomial.coeff_C]
    by_cases hn : n = 0
    · subst hn; rw [exp3_zero, if_pos rfl, if_pos rfl]
    · rw [if_neg fun h => hn (congrArg (fun e => e 0) h).symm, if_neg hn]

private lemma qAlg_mon (n a b : ℕ) (h : b ≤ n ∧ a + b ≤ 2 * n) :
    qAlg (mon n a b h) = if a = n ∧ b = n then Polynomial.X ^ n else 0 := by
  ext k
  change (qFun (mon n a b h)).coeff k = _
  rw [qFun_coeff]
  change (MvPolynomial.monomial (exp3 n a b) (1 : ℂ)).coeff (exp3 k k k) = _
  rw [MvPolynomial.coeff_monomial]
  split_ifs with h1 h2 h2
  · obtain ⟨rfl, _, _⟩ := exp3_inj h1
    rw [Polynomial.coeff_X_pow, if_pos rfl]
  · obtain ⟨rfl, ha, hb⟩ := exp3_inj h1
    exact absurd ⟨ha, hb⟩ h2
  · rw [Polynomial.coeff_X_pow, if_neg]
    intro hkn
    exact h1 (by rw [hkn, h2.1, h2.2])
  · exact (Polynomial.coeff_zero k).symm

private lemma qAlg_x0 : qAlg x0 = 0 := by dsimp [x0]; rw [qAlg_mon, if_neg (by omega)]
private lemma qAlg_x1 : qAlg x1 = 0 := by dsimp [x1]; rw [qAlg_mon, if_neg (by omega)]
private lemma qAlg_x2 : qAlg x2 = 0 := by dsimp [x2]; rw [qAlg_mon, if_neg (by omega)]
private lemma qAlg_x3 : qAlg x3 = 0 := by dsimp [x3]; rw [qAlg_mon, if_neg (by omega)]
private lemma qAlg_x4 : qAlg x4 = Polynomial.X := by
  dsimp [x4]; rw [qAlg_mon, if_pos ⟨rfl, rfl⟩, pow_one]

private lemma qAlg_surjective : Function.Surjective qAlg := by
  intro s
  refine ⟨∑ n ∈ s.support, (s.coeff n) • x4 ^ n, ?_⟩
  rw [map_sum]
  conv_rhs => rw [s.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, map_pow, qAlg_x4, Algebra.smul_def, Polynomial.algebraMap_eq]

private lemma qAlg_graded (p : ℕ × ℤ) (r : R) (hr : r ∈ 𝒜 p) : qAlg r ∈ 𝒮 p := by
  intro n hn
  rw [Polynomial.mem_support_iff] at hn
  change (qFun r).coeff n ≠ 0 at hn
  rw [qFun_coeff] at hn
  have hp := hr (exp3 n n n) (MvPolynomial.mem_support_iff.mpr hn)
  rw [← hp]
  refine Prod.ext rfl ?_
  change (0 : ℤ) = -2 * (n : ℤ) + (n : ℤ) + (n : ℤ)
  ring

private lemma qAlg_kill_nonzero (n : ℕ) (m : ℤ) (hm : m ≠ 0) (r : R) (hr : r ∈ 𝒜 (n, m)) :
    qAlg r = 0 := by
  ext k
  change (qFun r).coeff k = 0
  rw [qFun_coeff]
  by_contra hne
  have hp := hr (exp3 k k k) (MvPolynomial.mem_support_iff.mpr hne)
  have hm0 : -2 * (k : ℤ) + (k : ℤ) + (k : ℤ) = m := (Prod.mk.inj hp).2
  exact hm (by omega)

private noncomputable def qNat : 𝒜nat →+*ᵍ 𝒮nat :=
  { qAlg.toRingHom with
    map_mem := fun {d r} hr n hn => by
      rw [Polynomial.mem_support_iff] at hn
      change (qFun r).coeff n ≠ 0 at hn
      rw [qFun_coeff] at hn
      exact hr (exp3 n n n) (MvPolynomial.mem_support_iff.mpr hn) }

private lemma qNat_irrelevant :
    HomogeneousIdeal.irrelevant 𝒮nat ≤
      HomogeneousIdeal.map qNat (HomogeneousIdeal.irrelevant 𝒜nat) := by
  intro s hs
  change s ∈ Ideal.map qNat.toRingHom (HomogeneousIdeal.irrelevant 𝒜nat).toIdeal
  have hs0 : s.coeff 0 = 0 := by
    have h0 : (sDecompFun id s 0 : S) = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff 𝒮nat s).mp hs
    have hc := congrArg (fun p : S => p.coeff 0) h0
    simpa [sDecompFun_apply, sFilter_coeff] using hc
  rw [s.as_sum_support_C_mul_X_pow]
  refine Ideal.sum_mem _ fun n hn => ?_
  have hn_pos : 0 < n := by
    refine Nat.pos_of_ne_zero fun hn0 => ?_
    subst hn0
    exact (Polynomial.mem_support_iff.mp hn) hs0
  have hmem : (s.coeff n) • x4 ^ n ∈ (HomogeneousIdeal.irrelevant 𝒜nat).toIdeal := by
    refine HomogeneousIdeal.mem_irrelevant_of_mem 𝒜nat hn_pos ?_
    refine Submodule.smul_mem _ _ ?_
    simpa [x4, mon_pow] using mon_mem_𝒜nat n n n (by omega)
  have himg : qNat.toRingHom ((s.coeff n) • x4 ^ n) =
      Polynomial.C (s.coeff n) * Polynomial.X ^ n := by
    change qAlg ((s.coeff n) • x4 ^ n) = _
    rw [map_smul, map_pow, qAlg_x4, Algebra.smul_def, Polynomial.algebraMap_eq]
  rw [← himg]
  exact Ideal.mem_map_of_mem qNat.toRingHom hmem

/-! ### Section 2: Smoothness of `X = Proj 𝒜nat` (4 affine `𝔸²_ℂ` charts) and `Y = Proj 𝒮nat` -/

private noncomputable def gen : Fin 4 → R := ![x0, x2, x3, x4]
private def genWt : Fin 4 → ℤ := ![1, -3, 2, 0]
private noncomputable def coord1 : Fin 4 → R := ![x1, x1, x0, x2]
private noncomputable def coord2 : Fin 4 → R := ![x3, x4, x4, x3]
private def wt1 : Fin 4 → ℤ := ![-2, 2, -1, -3]
private def wt2 : Fin 4 → ℤ := ![1, 3, -2, 2]

private lemma gen_mem_𝒜 (i : Fin 4) : gen i ∈ 𝒜 (1, genWt i) := by
  fin_cases i
  · simpa [gen, genWt, x0, x2, x3, x4] using mon_mem_𝒜 1 0 0 (by omega)
  · simpa [gen, genWt, x0, x2, x3, x4] using mon_mem_𝒜 1 2 0 (by omega)
  · simpa [gen, genWt, x0, x2, x3, x4] using mon_mem_𝒜 1 0 1 (by omega)
  · simpa [gen, genWt, x0, x2, x3, x4] using mon_mem_𝒜 1 1 1 (by omega)

private lemma gen_mem_𝒜nat (i : Fin 4) : gen i ∈ 𝒜nat 1 :=
  𝒜_le_𝒜nat 1 (genWt i) (gen_mem_𝒜 i)

private lemma coord1_mem_𝒜 (i : Fin 4) : coord1 i ∈ 𝒜 (1, genWt i + wt1 i) := by
  fin_cases i
  · simpa [coord1, genWt, wt1, x0, x1, x2] using mon_mem_𝒜 1 1 0 (by omega)
  · simpa [coord1, genWt, wt1, x0, x1, x2] using mon_mem_𝒜 1 1 0 (by omega)
  · simpa [coord1, genWt, wt1, x0, x1, x2] using mon_mem_𝒜 1 0 0 (by omega)
  · simpa [coord1, genWt, wt1, x0, x1, x2] using mon_mem_𝒜 1 2 0 (by omega)

private lemma coord2_mem_𝒜 (i : Fin 4) : coord2 i ∈ 𝒜 (1, genWt i + wt2 i) := by
  fin_cases i
  · simpa [coord2, genWt, wt2, x3, x4] using mon_mem_𝒜 1 0 1 (by omega)
  · simpa [coord2, genWt, wt2, x3, x4] using mon_mem_𝒜 1 1 1 (by omega)
  · simpa [coord2, genWt, wt2, x3, x4] using mon_mem_𝒜 1 1 1 (by omega)
  · simpa [coord2, genWt, wt2, x3, x4] using mon_mem_𝒜 1 0 1 (by omega)

private lemma coord1_mem_𝒜nat (i : Fin 4) : coord1 i ∈ 𝒜nat 1 :=
  𝒜_le_𝒜nat 1 _ (coord1_mem_𝒜 i)

private lemma coord2_mem_𝒜nat (i : Fin 4) : coord2 i ∈ 𝒜nat 1 :=
  𝒜_le_𝒜nat 1 _ (coord2_mem_𝒜 i)

private lemma wt1_ne_zero (i : Fin 4) : wt1 i ≠ 0 := by fin_cases i <;> norm_num [wt1]
private lemma wt2_ne_zero (i : Fin 4) : wt2 i ≠ 0 := by fin_cases i <;> norm_num [wt2]

private def chartExp (i : Fin 4) (n a b : ℕ) : ℕ × ℕ :=
  match i with
  | ⟨0, _⟩ => (a, b)
  | ⟨1, _⟩ => (2 * n - a - b, b)
  | ⟨2, _⟩ => (n - b, a)
  | ⟨3, _⟩ => (n - b, 2 * n - a - b)

private lemma chart_mon_identity (i : Fin 4) {n a b : ℕ} (h : b ≤ n ∧ a + b ≤ 2 * n) :
    gen i ^ ((chartExp i n a b).1 + (chartExp i n a b).2) * mon n a b h =
      gen i ^ n * (coord1 i ^ (chartExp i n a b).1 * coord2 i ^ (chartExp i n a b).2) := by
  fin_cases i <;>
  · dsimp [gen, coord1, coord2, chartExp, x0, x1, x2, x3, x4]
    simp only [mon_pow, mon_mul]
    exact mon_ext (by omega) (by omega) (by omega)

private lemma chart_wt_identity (i : Fin 4) {n a b : ℕ} (h : b ≤ n ∧ a + b ≤ 2 * n) :
    ((chartExp i n a b).1 : ℤ) * wt1 i + ((chartExp i n a b).2 : ℤ) * wt2 i =
      (-2 * (a : ℤ) + (b : ℤ) + (n : ℤ)) - (n : ℤ) * genWt i := by
  fin_cases i <;> dsimp [chartExp, wt1, wt2, genWt] <;> omega

private lemma mon_inj {n₁ a₁ b₁ n₂ a₂ b₂ : ℕ}
    {h₁ : b₁ ≤ n₁ ∧ a₁ + b₁ ≤ 2 * n₁} {h₂ : b₂ ≤ n₂ ∧ a₂ + b₂ ≤ 2 * n₂}
    (h : mon n₁ a₁ b₁ h₁ = mon n₂ a₂ b₂ h₂) : n₁ = n₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  apply exp3_inj
  by_contra hne
  have hc := congrArg (fun r : R => r.1.coeff (exp3 n₁ a₁ b₁)) h
  change (MvPolynomial.monomial (exp3 n₁ a₁ b₁) (1 : ℂ)).coeff (exp3 n₁ a₁ b₁) =
    (MvPolynomial.monomial (exp3 n₂ a₂ b₂) (1 : ℂ)).coeff (exp3 n₁ a₁ b₁) at hc
  rw [MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial,
    if_neg (Ne.symm hne)] at hc
  exact one_ne_zero hc

private lemma chart_pow_inj (i : Fin 4) {p₁ q₁ p₂ q₂ D : ℕ}
    (_ : p₁ + q₁ ≤ D) (_ : p₂ + q₂ ≤ D)
    (heq : gen i ^ (D - (p₁ + q₁)) * (coord1 i ^ p₁ * coord2 i ^ q₁) =
           gen i ^ (D - (p₂ + q₂)) * (coord1 i ^ p₂ * coord2 i ^ q₂)) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  fin_cases i <;>
  · dsimp [gen, coord1, coord2, x0, x1, x2, x3, x4] at heq
    simp only [mon_pow, mon_mul] at heq
    obtain ⟨_, ha, hb⟩ := mon_inj heq
    omega

private noncomputable instance instAlgebraℂHLoc (x : Submonoid R) :
    Algebra ℂ (HomogeneousLocalization 𝒜nat x) :=
  { smul := (· • ·)
    algebraMap :=
      (HomogeneousLocalization.fromZeroRingHom 𝒜nat x).comp (algebraMap ℂ (𝒜nat 0))
    commutes' := fun _ z => mul_comm _ z
    smul_def' := fun c z => by
      obtain ⟨a, rfl⟩ := (⟨z.out, Quotient.out_eq' z⟩ : ∃ a, HomogeneousLocalization.mk a = z)
      apply HomogeneousLocalization.val_injective
      refine (HomogeneousLocalization.val_smul x c (HomogeneousLocalization.mk a)).trans ?_
      symm
      refine (HomogeneousLocalization.val_mul _ _).trans ?_
      change Localization.mk (algebraMap ℂ R c) (1 : x) *
          Localization.mk a.num.1 (⟨a.den.1, a.den_mem⟩ : x) =
        c • Localization.mk a.num.1 (⟨a.den.1, a.den_mem⟩ : x)
      rw [Localization.mk_mul, Localization.smul_mk, one_mul, Algebra.smul_def] }

private noncomputable def awayC (f : R) : ℂ →+* HomogeneousLocalization.Away 𝒜nat f :=
  (HomogeneousLocalization.fromZeroRingHom 𝒜nat (Submonoid.powers f)).comp
    (algebraMap ℂ (𝒜nat 0))

private lemma away_mk_eq_of_mul {f : R} (hf : f ∈ 𝒜nat 1) {k₁ k₂ : ℕ} {g₁ g₂ : R}
    (hg₁ : g₁ ∈ 𝒜nat (k₁ • 1)) (hg₂ : g₂ ∈ 𝒜nat (k₂ • 1)) (heq : f ^ k₂ * g₁ = f ^ k₁ * g₂) :
    HomogeneousLocalization.Away.mk 𝒜nat hf k₁ g₁ hg₁ =
      HomogeneousLocalization.Away.mk 𝒜nat hf k₂ g₂ hg₂ := by
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simpa only [OneMemClass.coe_one, one_mul] using heq⟩

private noncomputable def s1 (i : Fin 4) : HomogeneousLocalization.Away 𝒜nat (gen i) :=
  HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) 1 (coord1 i)
    (by simpa using coord1_mem_𝒜nat i)

private noncomputable def s2 (i : Fin 4) : HomogeneousLocalization.Away 𝒜nat (gen i) :=
  HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) 1 (coord2 i)
    (by simpa using coord2_mem_𝒜nat i)

private lemma away_mk_mon (i : Fin 4) (n a b : ℕ) (h : b ≤ n ∧ a + b ≤ 2 * n) :
    HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) n (mon n a b h)
      (by simpa using mon_mem_𝒜nat n a b h) =
    s1 i ^ (chartExp i n a b).1 * s2 i ^ (chartExp i n a b).2 := by
  set p := (chartExp i n a b).1
  set q := (chartExp i n a b).2
  have hpow : s1 i ^ p * s2 i ^ q =
      HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) (p + q)
        (coord1 i ^ p * coord2 i ^ q) (by
          have h1 : coord1 i ^ p ∈ 𝒜nat p := by
            simpa using SetLike.pow_mem_graded p (coord1_mem_𝒜nat i)
          have h2 : coord2 i ^ q ∈ 𝒜nat q := by
            simpa using SetLike.pow_mem_graded q (coord2_mem_𝒜nat i)
          simpa using SetLike.mul_mem_graded h1 h2) := by
    apply HomogeneousLocalization.val_injective
    simp [s1, s2, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_mul, pow_add]
  rw [hpow]
  exact away_mk_eq_of_mul (gen_mem_𝒜nat i) _ _ (chart_mon_identity i h)

private lemma away_smul_mk {f : R} (hf : f ∈ 𝒜nat 1) (c : ℂ) (k : ℕ) (g : R)
    (hg : g ∈ 𝒜nat (k • 1)) :
    (c • HomogeneousLocalization.Away.mk 𝒜nat hf k g hg :
        HomogeneousLocalization.Away 𝒜nat f) =
      HomogeneousLocalization.Away.mk 𝒜nat hf k (c • g) (Submodule.smul_mem _ c hg) := by
  apply HomogeneousLocalization.val_injective
  rfl

private lemma hloc_val_sum {ι : Type} (s : Finset ι) {f : R}
    (g : ι → HomogeneousLocalization.Away 𝒜nat f) :
    (∑ a ∈ s, g a).val = ∑ a ∈ s, (g a).val := by
  classical
  induction s using Finset.induction_on with
  | empty => exact HomogeneousLocalization.val_zero
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, HomogeneousLocalization.val_add, ih]

private noncomputable def polyToAway (i : Fin 4) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] HomogeneousLocalization.Away 𝒜nat (gen i) :=
  MvPolynomial.aeval ![s1 i, s2 i]

private lemma polyToAway_bijective (i : Fin 4) : Function.Bijective (polyToAway i) := by
  refine ⟨?_, ?_⟩
  · rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro P hP
    let D : ℕ := P.support.sup fun e => e 0 + e 1
    have hle : ∀ e ∈ P.support, e 0 + e 1 ≤ D :=
      fun e he => Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + e 1) he
    let num : R := ∑ e ∈ P.support.attach, (P.coeff e.1) •
      (gen i ^ (D - (e.1 0 + e.1 1)) * (coord1 i ^ e.1 0 * coord2 i ^ e.1 1))
    have hnum_mem : num ∈ 𝒜nat (D • 1) := by
      refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
      have hg : gen i ^ (D - (e.1 0 + e.1 1)) ∈ 𝒜nat (D - (e.1 0 + e.1 1)) := by
        simpa using SetLike.pow_mem_graded _ (gen_mem_𝒜nat i)
      have h1 : coord1 i ^ e.1 0 ∈ 𝒜nat (e.1 0) := by
        simpa using SetLike.pow_mem_graded _ (coord1_mem_𝒜nat i)
      have h2 : coord2 i ^ e.1 1 ∈ 𝒜nat (e.1 1) := by
        simpa using SetLike.pow_mem_graded _ (coord2_mem_𝒜nat i)
      have htot := SetLike.mul_mem_graded hg (SetLike.mul_mem_graded h1 h2)
      have hsum : D - (e.1 0 + e.1 1) + (e.1 0 + e.1 1) = D • 1 := by
        have := hle e.1 e.2; simp; omega
      rwa [hsum] at htot
    have heval : polyToAway i P =
        HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) D num hnum_mem := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum, ← Finset.sum_attach (s := P.support)]
      dsimp [num]
      apply HomogeneousLocalization.val_injective
      rw [hloc_val_sum, HomogeneousLocalization.Away.val_mk]
      have hsum_val :
          (∑ x ∈ P.support.attach,
            (polyToAway i (MvPolynomial.monomial x.1 (P.coeff x.1))).val) =
          ∑ x ∈ P.support.attach,
            Localization.mk ((P.coeff x.1) •
              (gen i ^ (D - (x.1 0 + x.1 1)) * (coord1 i ^ x.1 0 * coord2 i ^ x.1 1)))
              (⟨gen i ^ D, ⟨D, rfl⟩⟩ : Submonoid.powers (gen i)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hmon : polyToAway i (MvPolynomial.monomial x.1 (P.coeff x.1)) =
            (P.coeff x.1) • (s1 i ^ x.1 0 * s2 i ^ x.1 1) := by
          dsimp [polyToAway]
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, ← Algebra.smul_def,
            Finsupp.prod_of_support_subset x.1 (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_two, map_mul, map_pow, map_pow, MvPolynomial.aeval_X,
            MvPolynomial.aeval_X]
          rfl
        rw [hmon, HomogeneousLocalization.val_smul, HomogeneousLocalization.val_mul,
          HomogeneousLocalization.val_pow, HomogeneousLocalization.val_pow,
          s1, s2, HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
          Localization.mk_pow, Localization.mk_pow, Localization.mk_mul, Localization.smul_mk,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow,
          Algebra.smul_def]
        have hD : D - (x.1 0 + x.1 1) + (x.1 0 + x.1 1) = D := Nat.sub_add_cancel (hle x.1 x.2)
        have hpowD : gen i ^ D = gen i ^ x.1 0 * gen i ^ x.1 1 * gen i ^ (D - (x.1 0 + x.1 1)) := by
          rw [← pow_add, ← pow_add, add_comm (x.1 0 + x.1 1), hD]
        rw [hpowD]; ring
      rw [hsum_val]
      clear hsum_val
      induction P.support.attach using Finset.induction_on with
      | empty => simp [Localization.mk_zero]
      | insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat, ih, Localization.add_mk_self]
    rw [heval] at hP
    have hval0 : Localization.mk num (⟨gen i ^ D, ⟨D, rfl⟩⟩ : Submonoid.powers (gen i)) =
        Localization.mk 0 1 := by
      change (HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) D num hnum_mem).val = _
      rw [hP]; rfl
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval0
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := hval0
    simp only [OneMemClass.coe_one, one_mul, mul_zero] at hm
    have hgen_ne : gen i ≠ 0 := by
      fin_cases i <;>
      · intro h0
        exact one_ne_zero (MvPolynomial.monomial_eq_zero.mp (congrArg Subtype.val h0))
    have hnum0 : num = 0 :=
      (mul_eq_zero.mp hm).resolve_left (pow_ne_zero m hgen_ne)
    ext e
    rw [MvPolynomial.coeff_zero]
    by_contra hne
    have he : e ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
    let term : R := gen i ^ (D - (e 0 + e 1)) * (coord1 i ^ e 0 * coord2 i ^ e 1)
    have hterm_mon : ∀ p q : ℕ, p + q ≤ D → ∃ e₃ : Fin 3 →₀ ℕ,
        (gen i ^ (D - (p + q)) * (coord1 i ^ p * coord2 i ^ q)).1 =
          MvPolynomial.monomial e₃ 1 := by
      intro p q _
      have hmp : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ)
          (h₁ : b₁ ≤ 1 ∧ a₁ + b₁ ≤ 2 * 1)
          (h₂ : b₂ ≤ 1 ∧ a₂ + b₂ ≤ 2 * 1)
          (h₃ : b₃ ≤ 1 ∧ a₃ + b₃ ≤ 2 * 1),
          ∃ e₃ : Fin 3 →₀ ℕ,
            (mon 1 a₁ b₁ h₁ ^ (D - (p + q)) * (mon 1 a₂ b₂ h₂ ^ p * mon 1 a₃ b₃ h₃ ^ q)).1 =
              MvPolynomial.monomial e₃ 1 := fun _ _ _ _ _ _ _ _ _ => by
        rw [mon_pow, mon_pow, mon_pow, mon_mul, mon_mul]; exact ⟨_, rfl⟩
      fin_cases i
      · exact hmp 0 0 1 0 0 1 (by omega) (by omega) (by omega)
      · exact hmp 2 0 1 0 1 1 (by omega) (by omega) (by omega)
      · exact hmp 0 1 0 0 1 1 (by omega) (by omega) (by omega)
      · exact hmp 1 1 2 0 0 1 (by omega) (by omega) (by omega)
    obtain ⟨e₃, he₃⟩ := hterm_mon (e 0) (e 1) (hle e he)
    have hcoeff0 : num.1.coeff e₃ = 0 := by rw [hnum0]; rfl
    dsimp only [num] at hcoeff0
    rw [AddSubmonoidClass.coe_finsetSum] at hcoeff0
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single ⟨e, he⟩] at hcoeff0
    · change ((P.coeff e) • term.1).coeff e₃ = 0 at hcoeff0
      rw [he₃, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
        MvPolynomial.coeff_monomial, if_pos rfl] at hcoeff0
      exact hne hcoeff0
    · intro x _ hxe
      obtain ⟨e₃', he₃'⟩ := hterm_mon (x.1 0) (x.1 1) (hle x.1 x.2)
      change ((P.coeff x.1) •
        (gen i ^ (D - (x.1 0 + x.1 1)) * (coord1 i ^ x.1 0 * coord2 i ^ x.1 1)).1).coeff e₃ = 0
      rw [he₃', MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
        MvPolynomial.coeff_monomial, if_neg]
      intro heq
      have hreq : gen i ^ (D - (x.1 0 + x.1 1)) * (coord1 i ^ x.1 0 * coord2 i ^ x.1 1) =
          term := Subtype.ext (by rw [he₃', he₃, heq])
      obtain ⟨h0, h1⟩ := chart_pow_inj i (hle x.1 x.2) (hle e he) hreq
      apply hxe
      apply Subtype.ext
      ext j
      fin_cases j
      · exact h0
      · exact h1
    · intro h; exact absurd (Finset.mem_attach _ ⟨e, he⟩) h
  · intro z
    obtain ⟨k, g, hg, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜nat (gen_mem_𝒜nat i) z
    refine ⟨∑ e ∈ g.1.support.attach, (g.1.coeff e.1) •
      (MvPolynomial.X 0 ^ (chartExp i k (e.1 1) (e.1 2)).1 *
       MvPolynomial.X 1 ^ (chartExp i k (e.1 1) (e.1 2)).2), ?_⟩
    rw [map_sum]
    have hg_eq : g = ∑ e ∈ g.1.support.attach,
        (g.1.coeff e.1) • mon k (e.1 1) (e.1 2) (by
          have hk : e.1 0 = k := by simpa using hg e.1 e.2
          have hv := g.2 e.1 e.2
          dsimp [Valid] at hv; omega) := by
      conv_lhs => rw [r_eq_sum g]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hk : e.1 0 = k := by simpa using hg e.1 e.2
      congr 1
      apply Subtype.ext
      change MvPolynomial.monomial (exp3 (e.1 0) _ _) 1 = MvPolynomial.monomial (exp3 k _ _) 1
      rw [hk]
    apply HomogeneousLocalization.val_injective
    rw [hloc_val_sum, HomogeneousLocalization.Away.val_mk]
    conv_rhs => rw [hg_eq]
    have hsum_mk : ∀ (t : Finset {e // e ∈ g.1.support}) (f : {e // e ∈ g.1.support} → R),
        Localization.mk (∑ x ∈ t, f x) (⟨gen i ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (gen i)) =
          ∑ x ∈ t, Localization.mk (f x) (⟨gen i ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (gen i)) := by
      intro t f
      induction t using Finset.induction_on with
      | empty => simp [Localization.mk_zero]
      | insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih, Localization.add_mk_self]
    rw [hsum_mk]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hterm : polyToAway i ((g.1.coeff e.1) •
        (MvPolynomial.X 0 ^ (chartExp i k (e.1 1) (e.1 2)).1 *
         MvPolynomial.X 1 ^ (chartExp i k (e.1 1) (e.1 2)).2)) =
        (g.1.coeff e.1) • (s1 i ^ (chartExp i k (e.1 1) (e.1 2)).1 *
          s2 i ^ (chartExp i k (e.1 1) (e.1 2)).2) := by
      dsimp [polyToAway]
      rw [map_smul, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      rfl
    rw [hterm, ← away_mk_mon i k (e.1 1) (e.1 2), away_smul_mk,
      HomogeneousLocalization.Away.val_mk]

private noncomputable def chartAlgEquiv (i : Fin 4) :
    HomogeneousLocalization.Away 𝒜nat (gen i) ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  (AlgEquiv.ofBijective (polyToAway i) (polyToAway_bijective i)).symm

private lemma iSup_chartOpen : (⨆ i : Fin 4, Proj.basicOpen 𝒜nat (gen i)) = ⊤ := by
  rw [eq_top_iff]
  intro P _
  rw [TopologicalSpace.Opens.mem_iSup]
  by_contra hall
  push Not at hall
  have hmem : ∀ i : Fin 4, gen i ∈ P.asHomogeneousIdeal := fun i => by
    exact not_not.mp ((ProjectiveSpectrum.mem_basicOpen 𝒜nat (gen i) P).not.mp (hall i))
  have hx0P : x0 ∈ P.asHomogeneousIdeal := hmem 0
  have hx2P : x2 ∈ P.asHomogeneousIdeal := hmem 1
  have hx3P : x3 ∈ P.asHomogeneousIdeal := hmem 2
  have hx4P : x4 ∈ P.asHomogeneousIdeal := hmem 3
  have hx1P : x1 ∈ P.asHomogeneousIdeal := by
    refine P.isPrime.mem_of_pow_mem 2 ?_
    rw [x1_sq]
    exact P.asHomogeneousIdeal.toIdeal.mul_mem_right x2 hx0P
  refine P.not_irrelevant_le fun r hr => ?_
  have hr0 : (rDecompFun (fun e => e 0) r 0).1 = 0 :=
    (HomogeneousIdeal.mem_irrelevant_iff 𝒜nat r).mp hr
  rw [r_eq_sum r]
  refine Ideal.sum_mem _ fun e _ => ?_
  rw [Algebra.smul_def]
  refine P.asHomogeneousIdeal.toIdeal.mul_mem_left _ ?_
  have hn : 1 ≤ e.1 0 := by
    by_contra hlt
    have hn0 : e.1 0 = 0 := by omega
    have hc := congrArg (fun x : R => x.1.coeff e.1) hr0
    rw [rDecompFun_apply, rFilter_coeff, if_pos hn0] at hc
    exact (MvPolynomial.mem_support_iff.mp e.2) hc
  have hv := r.2 e.1 e.2
  dsimp [Valid] at hv
  set n := e.1 0
  set a := e.1 1
  set b := e.1 2
  by_cases hb : 1 ≤ b
  · by_cases ha : 1 ≤ a
    · have heq : mon n a b hv = x4 * mon (n - 1) (a - 1) (b - 1) (by omega) := by
        dsimp [x4]; rw [mon_mul]; exact mon_ext (by omega) (by omega) (by omega)
      rw [heq]; exact P.asHomogeneousIdeal.toIdeal.mul_mem_right _ hx4P
    · have heq : mon n a b hv = x3 * mon (n - 1) 0 (b - 1) (by omega) := by
        dsimp [x3]; rw [mon_mul]; exact mon_ext (by omega) (by omega) (by omega)
      rw [heq]; exact P.asHomogeneousIdeal.toIdeal.mul_mem_right _ hx3P
  · by_cases ha2 : 2 ≤ a
    · have heq : mon n a b hv = x2 * mon (n - 1) (a - 2) 0 (by omega) := by
        dsimp [x2]; rw [mon_mul]; exact mon_ext (by omega) (by omega) (by omega)
      rw [heq]; exact P.asHomogeneousIdeal.toIdeal.mul_mem_right _ hx2P
    · by_cases ha1 : a = 1
      · have heq : mon n a b hv = x1 * mon (n - 1) 0 0 (by omega) := by
          dsimp [x1]; rw [mon_mul]; exact mon_ext (by omega) (by omega) (by omega)
        rw [heq]; exact P.asHomogeneousIdeal.toIdeal.mul_mem_right _ hx1P
      · have heq : mon n a b hv = x0 * mon (n - 1) 0 0 (by omega) := by
          dsimp [x0]; rw [mon_mul]; exact mon_ext (by omega) (by omega) (by omega)
        rw [heq]; exact P.asHomogeneousIdeal.toIdeal.mul_mem_right _ hx0P

private lemma awayι_projToBase {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒢 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒢] {f : A} {d : ℕ} (hf : f ∈ 𝒢 d) (hd : 0 < d) :
    Proj.awayι 𝒢 f hf hd ≫ projToBase 𝒢 =
      Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom 𝒢 _).comp (algebraMap ℂ (𝒢 0)))) := by
  change Proj.awayι 𝒢 f hf hd ≫
      (Proj.toSpecZero 𝒢 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (𝒢 0)))) = _
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

private lemma smooth_proj_X : Smooth (projToBase 𝒜nat) := by
  have : IsAffine baseSpec := inferInstanceAs (IsAffine (Spec (CommRingCat.of ℂ)))
  let covX : (Proj 𝒜nat).OpenCover :=
    { I₀ := Fin 4
      X := fun i => Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜nat (gen i)))
      f := fun i => Proj.awayι 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, fun i => inferInstance⟩
        have hx : x ∈ ⨆ i : Fin 4, Proj.basicOpen 𝒜nat (gen i) := by
          rw [iSup_chartOpen]; trivial
        obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
        rw [← Proj.opensRange_awayι 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one] at hi
        exact ⟨i, hi⟩ }
  refine (HasRingHomProperty.iff_of_source_openCover (P := @Smooth) covX).mpr fun (i : Fin 4) => ?_
  have hspec : Smooth (covX.f i ≫ projToBase 𝒜nat) := by
    have hsmooth_poly : Algebra.Smooth ℂ (MvPolynomial (Fin 2) ℂ) :=
      { formallySmooth := inferInstance, finitePresentation := inferInstance }
    have hsmooth_away : Algebra.Smooth ℂ (HomogeneousLocalization.Away 𝒜nat (gen i)) :=
      Algebra.Smooth.of_equiv (chartAlgEquiv i).symm
    have hring : RingHom.Smooth (algebraMap ℂ (HomogeneousLocalization.Away 𝒜nat (gen i))) := by
      rw [RingHom.Smooth]
      convert hsmooth_away
      exact Algebra.algebra_ext _ _ fun _ => rfl
    change Smooth (Proj.awayι 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one ≫ projToBase 𝒜nat)
    rw [awayι_projToBase]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr hring
  exact (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp hspec

/-- `Y = Proj 𝒮nat ≅ Spec ℂ` is smooth and connected. -/
private lemma xS_mem_𝒮nat : (Polynomial.X : S) ∈ 𝒮nat 1 := by
  intro n hn
  rw [Polynomial.mem_support_iff, Polynomial.coeff_X] at hn
  split_ifs at hn with h
  · exact h.symm
  · exact absurd rfl hn

private lemma yBasicOpen_eq_top : Proj.basicOpen 𝒮nat (Polynomial.X : S) = ⊤ := by
  rw [eq_top_iff]
  intro P _
  change (Polynomial.X : S) ∉ P.asHomogeneousIdeal
  intro hX
  refine P.not_irrelevant_le fun s hs => ?_
  have hs0 : s.coeff 0 = 0 := by
    have h0 : (sDecompFun id s 0 : S) = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff 𝒮nat s).mp hs
    have hc := congrArg (fun p : S => p.coeff 0) h0
    simpa [sDecompFun_apply, sFilter_coeff] using hc
  rw [s.as_sum_support_C_mul_X_pow]
  refine P.asHomogeneousIdeal.toIdeal.sum_mem fun n hn => ?_
  have hn1 : 1 ≤ n := by
    refine Nat.one_le_iff_ne_zero.mpr fun hn0 => ?_
    subst hn0; exact (Polynomial.mem_support_iff.mp hn) hs0
  have hpow : (Polynomial.X : S) ^ n = Polynomial.X * Polynomial.X ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn1]
  rw [hpow, ← mul_assoc, mul_comm (Polynomial.C _), mul_assoc]
  exact P.asHomogeneousIdeal.toIdeal.mul_mem_right _ hX

private lemma yFromZero_bijective :
    Function.Bijective ((HomogeneousLocalization.fromZeroRingHom 𝒮nat
      (Submonoid.powers (Polynomial.X : S))).comp (algebraMap ℂ (𝒮nat 0))) := by
  refine ⟨fun c₁ c₂ h => ?_, fun z => ?_⟩
  · have hv : Localization.mk (Polynomial.C c₁) (1 : Submonoid.powers (Polynomial.X : S)) =
        Localization.mk (Polynomial.C c₂) 1 := congrArg HomogeneousLocalization.val h
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hv
    have h := hv
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := h
    simp only [OneMemClass.coe_one] at hm
    have hc := congrArg (fun p : S => p.coeff m) hm
    simpa [Polynomial.algebraMap_eq, mul_comm (Polynomial.X ^ m)] using hc
  · obtain ⟨k, g, hg, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒮nat xS_mem_𝒮nat z
    refine ⟨g.coeff k, ?_⟩
    apply HomogeneousLocalization.val_injective
    change Localization.mk (Polynomial.C (g.coeff k))
        (1 : Submonoid.powers (Polynomial.X : S)) =
      Localization.mk g (⟨Polynomial.X ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (Polynomial.X : S))
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    ext n
    rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hnk
    · rw [hnk]
    · symm
      by_contra hne
      have hnk' : n = k := by simpa using hg n (Polynomial.mem_support_iff.mpr hne)
      exact hnk hnk'

private lemma isIso_projToBase_Y : IsIso (projToBase 𝒮nat) := by
  have hι : IsIso (Proj.basicOpen 𝒮nat (Polynomial.X : S)).ι := by
    have hfac : (Proj.basicOpen 𝒮nat (Polynomial.X : S)).ι =
        (Proj 𝒮nat).homOfLE (le_of_eq yBasicOpen_eq_top) ≫ (Proj 𝒮nat).topIso.hom := by simp
    have : IsIso ((Proj 𝒮nat).homOfLE (le_of_eq yBasicOpen_eq_top)) := by
      have : (Proj 𝒮nat).homOfLE (le_of_eq yBasicOpen_eq_top) =
          ((Proj 𝒮nat).isoOfEq yBasicOpen_eq_top).hom := rfl
      rw [this]; infer_instance
    rw [hfac]
    exact IsIso.comp_isIso
  have haway : IsIso (Proj.awayι 𝒮nat (Polynomial.X : S) xS_mem_𝒮nat zero_lt_one) :=
    IsIso.comp_isIso
  have hring : IsIso (CommRingCat.ofHom
      ((HomogeneousLocalization.fromZeroRingHom 𝒮nat
        (Submonoid.powers (Polynomial.X : S))).comp (algebraMap ℂ (𝒮nat 0)))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr yFromZero_bijective
  have hcomp : IsIso (Proj.awayι 𝒮nat (Polynomial.X : S) xS_mem_𝒮nat zero_lt_one ≫
      projToBase 𝒮nat) := by
    rw [awayι_projToBase]
    exact inferInstanceAs (IsIso (Scheme.Spec.map (CommRingCat.ofHom _).op))
  exact IsIso.of_isIso_comp_left (Proj.awayι 𝒮nat (Polynomial.X : S) xS_mem_𝒮nat zero_lt_one)
    (projToBase 𝒮nat)

private lemma smooth_proj_Y : Smooth (projToBase 𝒮nat) := by
  have : IsIso (projToBase 𝒮nat) := isIso_projToBase_Y
  infer_instance

private lemma connectedSpace_Y : ConnectedSpace (Proj 𝒮nat) := by
  have : IsIso (projToBase 𝒮nat) := isIso_projToBase_Y
  have : Subsingleton baseSpec := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have : Nonempty baseSpec := inferInstanceAs (Nonempty (PrimeSpectrum ℂ))
  have : ConnectedSpace baseSpec :=
    { isPreconnected_univ := Set.Subsingleton.isPreconnected Set.subsingleton_of_subsingleton
      toNonempty := inferInstance }
  have hsurj : Function.Surjective (asIso (projToBase 𝒮nat)).inv :=
    fun y => ⟨(asIso (projToBase 𝒮nat)).hom y, by
      change ((asIso (projToBase 𝒮nat)).hom ≫ (asIso (projToBase 𝒮nat)).inv) y = y
      simp⟩
  exact { isPreconnected_univ := by
            rw [← Set.image_univ_of_surjective hsurj]
            exact isPreconnected_univ.image _ (asIso (projToBase 𝒮nat)).inv.continuous.continuousOn
          toNonempty := ⟨(asIso (projToBase 𝒮nat)).inv (Classical.arbitrary baseSpec)⟩ }

/-! ### Section 3: The `𝔾ₘ`-action `act` on `X = Proj 𝒜nat` induced by `𝒜` -/

private noncomputable def laurUnit (w : ℤ) : (LaurentPolynomial ℂ)ˣ where
  val := LaurentPolynomial.T w
  inv := LaurentPolynomial.T (-w)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

private noncomputable def unitAlgHom {B : Type} [CommRing B] [Algebra ℂ B] (u : Bˣ) :
    LaurentPolynomial ℂ →ₐ[ℂ] B :=
  AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId ℂ B)
    ((Units.coeHom B).comp (zpowersHom Bˣ u)) (fun _ _ => Commute.all _ _)

private lemma unitAlgHom_T {B : Type} [CommRing B] [Algebra ℂ B] (u : Bˣ) (w : ℤ) :
    unitAlgHom u (LaurentPolynomial.T w) = ((u ^ w : Bˣ) : B) := by
  change AddMonoidAlgebra.liftNC (algebraMap ℂ B).toAddMonoidHom
    ((Units.coeHom B).comp (zpowersHom Bˣ u)) (AddMonoidAlgebra.single w 1) = _
  have h1 : (algebraMap ℂ B).toAddMonoidHom 1 = 1 := (algebraMap ℂ B).map_one
  rw [AddMonoidAlgebra.liftNC_single, h1, one_mul]
  rfl

private lemma laurUnit_one_zpow (w : ℤ) : (laurUnit 1 ^ w).val = LaurentPolynomial.T w := by
  cases w with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    induction n with
    | zero => exact (LaurentPolynomial.T_zero).symm
    | succ n ih =>
      rw [pow_succ, Units.val_mul, ih]
      change LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T 1 = _
      rw [← LaurentPolynomial.T_add, Nat.cast_succ]
  | negSucc n =>
    simp only [zpow_negSucc, ← inv_pow]
    have hinv : ((laurUnit 1)⁻¹ : (LaurentPolynomial ℂ)ˣ).val = LaurentPolynomial.T (-1) := rfl
    induction n with
    | zero => rw [zero_add, pow_one]; exact hinv
    | succ n ih =>
      rw [pow_succ, Units.val_mul, ih, hinv, ← LaurentPolynomial.T_add]
      exact congrArg LaurentPolynomial.T (by omega)

private lemma unitToGm_eq {B : Type} [CommRing B] [Algebra ℂ B] (u : Bˣ) :
    unitToGm u = Spec.map (CommRingCat.ofHom (unitAlgHom u).toRingHom) := rfl

private lemma unitToGm_comp_gmToBase {B : Type} [CommRing B] [Algebra ℂ B] (u : Bˣ) :
    unitToGm u ≫ gmToBase =
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) : Spec (CommRingCat.of B) ⟶ baseSpec) := by
  change Spec.map (CommRingCat.ofHom (unitAlgHom u).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (LaurentPolynomial ℂ))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  ext c
  exact (unitAlgHom u).commutes c

private lemma chartToProj_eq_awayι {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B]
    (𝒢 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒢] {f : A} {d : ℕ} (hf : f ∈ 𝒢 d) (hd : 0 < d)
    (φ : HomogeneousLocalization.Away 𝒢 f →+* B) :
    chartToProj 𝒢 hf hd φ = Spec.map (CommRingCat.ofHom φ) ≫ Proj.awayι 𝒢 f hf hd := rfl

private lemma chartToProj_algMap {B : Type} [CommRing B] [Algebra ℂ B] {f : R} {d : ℕ}
    (hf : f ∈ 𝒜nat d) (hd : 0 < d) (u : Bˣ)
    (φ : HomogeneousLocalization.Away 𝒜nat f →+* B)
    (h : unitToGm u ≫ gmToBase = chartToProj 𝒜nat hf hd φ ≫ projToBase 𝒜nat) (c : ℂ) :
    φ (awayC f c) = algebraMap ℂ B c := by
  have h1 : (Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) : _ ⟶ baseSpec) =
      Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (awayC f)) :=
    (unitToGm_comp_gmToBase u).symm.trans
      (h.trans ((Category.assoc _ _ _).trans (congrArg _ (awayι_projToBase 𝒜nat hf hd))))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at h1
  have hhom := Spec.map_injective h1
  have hc := congrArg (fun α : CommRingCat.of ℂ ⟶ CommRingCat.of B => α.hom c) hhom
  exact hc.symm

private noncomputable def coactAway (i : Fin 4) :
    HomogeneousLocalization.Away 𝒜nat (gen i) →ₐ[ℂ]
      LaurentPolynomial ℂ ⊗[ℂ] HomogeneousLocalization.Away 𝒜nat (gen i) :=
  (MvPolynomial.aeval
    ![(LaurentPolynomial.T (wt1 i) : LaurentPolynomial ℂ) ⊗ₜ[ℂ] s1 i,
      (LaurentPolynomial.T (wt2 i) : LaurentPolynomial ℂ) ⊗ₜ[ℂ] s2 i]).comp
    (chartAlgEquiv i).toAlgHom

private lemma chartAlgEquiv_s1 (i : Fin 4) : chartAlgEquiv i (s1 i) = MvPolynomial.X 0 := by
  apply (chartAlgEquiv i).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  symm; change polyToAway i (MvPolynomial.X 0) = s1 i
  simp [polyToAway]

private lemma chartAlgEquiv_s2 (i : Fin 4) : chartAlgEquiv i (s2 i) = MvPolynomial.X 1 := by
  apply (chartAlgEquiv i).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  symm; change polyToAway i (MvPolynomial.X 1) = s2 i
  simp [polyToAway]

private lemma coactAway_s1 (i : Fin 4) :
    coactAway i (s1 i) = LaurentPolynomial.T (wt1 i) ⊗ₜ[ℂ] s1 i := by
  simp [coactAway, chartAlgEquiv_s1]

private lemma coactAway_s2 (i : Fin 4) :
    coactAway i (s2 i) = LaurentPolynomial.T (wt2 i) ⊗ₜ[ℂ] s2 i := by
  simp [coactAway, chartAlgEquiv_s2]

private lemma tp_mul {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (a₁ a₂ : A) (b₁ b₂ : B) :
    (a₁ ⊗ₜ[ℂ] b₁ : A ⊗[ℂ] B) * (a₂ ⊗ₜ[ℂ] b₂) = (a₁ * a₂) ⊗ₜ[ℂ] (b₁ * b₂) :=
  Algebra.TensorProduct.tmul_mul_tmul a₁ a₂ b₁ b₂

private lemma coactAway_mk (i : Fin 4) (k : ℕ) (m : ℤ) (g : R)
    (hgm : g ∈ 𝒜 (k, m)) (hg : g ∈ 𝒜nat (k • 1)) :
    coactAway i (HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) k g hg) =
      LaurentPolynomial.T (m - (k : ℤ) * genWt i) ⊗ₜ[ℂ]
        HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) k g hg := by
  have hg_sum : HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) k g hg =
      ∑ e ∈ g.1.support.attach, (g.1.coeff e.1) •
        (s1 i ^ (chartExp i k (e.1 1) (e.1 2)).1 *
         s2 i ^ (chartExp i k (e.1 1) (e.1 2)).2) := by
    apply HomogeneousLocalization.val_injective
    rw [hloc_val_sum, HomogeneousLocalization.Away.val_mk]
    have hg_eq : g = ∑ e ∈ g.1.support.attach,
        (g.1.coeff e.1) • mon k (e.1 1) (e.1 2) (by
          have hk : e.1 0 = k := (Prod.mk.inj (hgm e.1 e.2)).1
          have hv := g.2 e.1 e.2; dsimp [Valid] at hv; omega) := by
      conv_lhs => rw [r_eq_sum g]
      refine Finset.sum_congr rfl fun e _ => ?_
      congr 1
      exact mon_ext (Prod.mk.inj (hgm e.1 e.2)).1 rfl rfl
    conv_lhs => rw [hg_eq]
    have hsum_mk : ∀ (t : Finset {e // e ∈ g.1.support}) (f : {e // e ∈ g.1.support} → R),
        Localization.mk (∑ x ∈ t, f x) (⟨gen i ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (gen i)) =
          ∑ x ∈ t, Localization.mk (f x) (⟨gen i ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (gen i)) := by
      intro t f
      induction t using Finset.induction_on with
      | empty => simp [Localization.mk_zero]
      | insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih, Localization.add_mk_self]
    rw [hsum_mk]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← away_mk_mon i k (e.1 1) (e.1 2), away_smul_mk, HomogeneousLocalization.Away.val_mk]
  rw [hg_sum, map_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hTpow : ∀ (w : ℤ) (n : ℕ),
      (LaurentPolynomial.T w : LaurentPolynomial ℂ) ^ n = LaurentPolynomial.T ((n : ℤ) * w) := by
    intro w n; induction n with
    | zero => simp [LaurentPolynomial.T_zero]
    | succ n ih => rw [pow_succ, ih, ← LaurentPolynomial.T_add]; congr 1; push_cast; ring
  have htmul_smul : ∀ (c : ℂ) (a : LaurentPolynomial ℂ)
      (b : HomogeneousLocalization.Away 𝒜nat (gen i)),
      c • (a ⊗ₜ[ℂ] b) = a ⊗ₜ[ℂ] (c • b) := fun c a b =>
    (TensorProduct.smul_tmul' c a b).trans (TensorProduct.smul_tmul c a b)
  rw [map_smul, map_mul, map_pow (coactAway i), map_pow (coactAway i), coactAway_s1, coactAway_s2,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    tp_mul, hTpow, hTpow, ← LaurentPolynomial.T_add, htmul_smul]
  congr 2
  have hbp := Prod.mk.inj (hgm e.1 e.2)
  have hk : e.1 0 = k := hbp.1
  have hm : -2 * (e.1 1 : ℤ) + (e.1 2 : ℤ) + (k : ℤ) = m := by
    have := hbp.2; dsimp [zdeg] at this; omega
  have hv : e.1 2 ≤ k ∧ e.1 1 + e.1 2 ≤ 2 * k := by
    have := g.2 e.1 e.2; dsimp [Valid] at this; omega
  exact (chart_wt_identity i hv).trans (by rw [hm])

private lemma away_hom_ext {B : Type} [CommRing B] (i : Fin 4)
    (φ₁ φ₂ : HomogeneousLocalization.Away 𝒜nat (gen i) →+* B)
    (hc : ∀ c : ℂ, φ₁ (awayC (gen i) c) = φ₂ (awayC (gen i) c))
    (h1 : φ₁ (s1 i) = φ₂ (s1 i)) (h2 : φ₁ (s2 i) = φ₂ (s2 i)) : φ₁ = φ₂ := by
  ext z
  obtain ⟨P, rfl⟩ := (polyToAway_bijective i).2 z
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [polyToAway, MvPolynomial.aeval_C]
    exact hc c
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp]
    fin_cases j
    · simp [polyToAway, h1]
    · simp [polyToAway, h2]

private noncomputable def xOpenCover : (Proj 𝒜nat).OpenCover :=
  (Proj 𝒜nat).openCoverOfIsOpenCover (fun i : Fin 4 => Proj.basicOpen 𝒜nat (gen i)) iSup_chartOpen

private noncomputable abbrev GX : Scheme :=
  Limits.pullback gmToBase (projToBase 𝒜nat)

private noncomputable def gxOpenCover : GX.OpenCover :=
  Scheme.Pullback.openCoverOfRight xOpenCover gmToBase (projToBase 𝒜nat)

private lemma gxOpenCover_f_fst (i : Fin 4) :
    gxOpenCover.f i ≫ Limits.pullback.fst gmToBase (projToBase 𝒜nat) =
      Limits.pullback.fst gmToBase (xOpenCover.f i ≫ projToBase 𝒜nat) := by
  dsimp [gxOpenCover, Scheme.Pullback.openCoverOfRight, Scheme.Cover.copy]
  exact (Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)

private lemma gxOpenCover_f_snd (i : Fin 4) :
    gxOpenCover.f i ≫ Limits.pullback.snd gmToBase (projToBase 𝒜nat) =
      Limits.pullback.snd gmToBase (xOpenCover.f i ≫ projToBase 𝒜nat) ≫ xOpenCover.f i := by
  dsimp [gxOpenCover, Scheme.Pullback.openCoverOfRight, Scheme.Cover.copy]
  exact Limits.pullback.lift_snd _ _ _

private noncomputable def gxChartToSpec (i : Fin 4) :
    gxOpenCover.X i ⟶
      Spec (CommRingCat.of
        (LaurentPolynomial ℂ ⊗[ℂ] HomogeneousLocalization.Away 𝒜nat (gen i))) :=
  Limits.pullback.lift
    (Limits.pullback.fst gmToBase ((xOpenCover.f i) ≫ projToBase 𝒜nat))
    (Limits.pullback.snd gmToBase ((xOpenCover.f i) ≫ projToBase 𝒜nat) ≫
      (Proj.basicOpenIsoSpec 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one).hom)
    (by
      have ha := awayι_projToBase 𝒜nat (gen_mem_𝒜nat i) zero_lt_one
      have h1 : (Proj.basicOpenIsoSpec 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one).inv ≫
          (xOpenCover.f i ≫ projToBase 𝒜nat) =
          (Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (HomogeneousLocalization.Away 𝒜nat (gen i)))) : _ ⟶ baseSpec) :=
        (Category.assoc _ _ _).symm.trans ha
      have h2 : xOpenCover.f i ≫ projToBase 𝒜nat =
          (Proj.basicOpenIsoSpec 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one).hom ≫
            (Spec.map (CommRingCat.ofHom (awayC (gen i))) : _ ⟶ baseSpec) :=
        ((Category.id_comp _).symm.trans
          (congrArg (· ≫ _) (Proj.basicOpenIsoSpec 𝒜nat (gen i)
            (gen_mem_𝒜nat i) zero_lt_one).hom_inv_id.symm)).trans
          ((Category.assoc _ _ _).trans (congrArg _ h1))
      exact (Limits.pullback.condition (f := gmToBase)
        (g := xOpenCover.f i ≫ projToBase 𝒜nat)).trans
        ((congrArg _ h2).trans (Category.assoc _ _ _).symm)) ≫
  (pullbackSpecIso ℂ (LaurentPolynomial ℂ) (HomogeneousLocalization.Away 𝒜nat (gen i))).hom

private noncomputable def actChart (i : Fin 4) : gxOpenCover.X i ⟶ Proj 𝒜nat :=
  gxChartToSpec i ≫ Spec.map (CommRingCat.ofHom (coactAway i).toRingHom) ≫
    Proj.awayι 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one

private lemma lift_comp_actChart (i : Fin 4) {B : Type} [CommRing B] [Algebra ℂ B] (u : Bˣ)
    (φ ψ : HomogeneousLocalization.Away 𝒜nat (gen i) →+* B)
    (h : unitToGm u ≫ gmToBase =
      chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one φ ≫ projToBase 𝒜nat)
    (hψ : ∀ (k : ℕ) (m : ℤ) (g : R), g ∈ 𝒜 (k, m) → ∀ (hg : g ∈ 𝒜nat (k • 1)),
      ψ (HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) k g hg) =
        ((u ^ (m - (k : ℤ) * genWt i) : Bˣ) : B) *
          φ (HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) k g hg)) :
    ∃ l : Spec (CommRingCat.of B) ⟶ gxOpenCover.X i,
      l ≫ gxOpenCover.f i =
        Limits.pullback.lift (unitToGm u)
          (chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one φ) h ∧
      l ≫ actChart i = chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one ψ := by
  let s₂ : Spec (CommRingCat.of B) ⟶ xOpenCover.X i :=
    Spec.map (CommRingCat.ofHom φ) ≫
      (Proj.basicOpenIsoSpec 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one).inv
  have hs₂ : s₂ ≫ xOpenCover.f i = chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one φ :=
    Category.assoc _ _ _
  let l : Spec (CommRingCat.of B) ⟶ gxOpenCover.X i :=
    Limits.pullback.lift (unitToGm u) s₂ (by rw [← Category.assoc, hs₂, h])
  refine ⟨l, ?_, ?_⟩
  · apply Limits.pullback.hom_ext
    · rw [Category.assoc l, gxOpenCover_f_fst i]
      exact (Limits.pullback.lift_fst _ _ _).trans (Limits.pullback.lift_fst _ _ _).symm
    · have h1 : l ≫ (gxOpenCover.f i ≫ Limits.pullback.snd gmToBase (projToBase 𝒜nat)) =
          chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one φ :=
        (congrArg (l ≫ ·) (gxOpenCover_f_snd i)).trans
          ((Limits.pullback.lift_snd_assoc _ _ _ _).trans hs₂)
      rw [Category.assoc, h1, Limits.pullback.lift_snd]
  · have hφ_alg : ∀ c : ℂ, φ (awayC (gen i) c) = algebraMap ℂ B c :=
      chartToProj_algMap (gen_mem_𝒜nat i) zero_lt_one u φ h
    let φAlg : HomogeneousLocalization.Away 𝒜nat (gen i) →ₐ[ℂ] B :=
      { φ with commutes' := hφ_alg }
    let liftAlg : LaurentPolynomial ℂ ⊗[ℂ] HomogeneousLocalization.Away 𝒜nat (gen i) →ₐ[ℂ] B :=
      Algebra.TensorProduct.lift (unitAlgHom u) φAlg (fun _ _ => Commute.all _ _)
    have hl_spec : l ≫ gxChartToSpec i =
        Spec.map (CommRingCat.ofHom liftAlg.toRingHom) := by
      let pIso := pullbackSpecIso ℂ (LaurentPolynomial ℂ)
        (HomogeneousLocalization.Away 𝒜nat (gen i))
      refine (Category.assoc l _ pIso.hom).symm.trans ?_
      rw [← Iso.eq_comp_inv pIso]
      apply Limits.pullback.hom_ext
      · refine ((Category.assoc l _ _).trans
          ((congrArg (l ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
            (Limits.pullback.lift_fst _ _ _))).trans (Eq.symm ?_)
        rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          unitToGm_eq]
        apply congrArg Spec.map; apply CommRingCat.hom_ext; refine RingHom.ext fun x => ?_
        change liftAlg (x ⊗ₜ[ℂ] 1) = unitAlgHom u x
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      · refine ((Category.assoc l _ _).trans
          ((congrArg (l ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans
            (Limits.pullback.lift_snd_assoc _ _ _ _))).trans (Eq.symm ?_)
        have hs₂_hom : s₂ ≫
            (Proj.basicOpenIsoSpec 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one).hom =
            Spec.map (CommRingCat.ofHom φ) :=
          (Category.assoc _ _ _).trans
            ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _))
        rw [hs₂_hom, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp]
        apply congrArg Spec.map; apply CommRingCat.hom_ext; refine RingHom.ext fun x => ?_
        change liftAlg (1 ⊗ₜ[ℂ] x) = φ x
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
    dsimp [actChart]
    rw [← Category.assoc, hl_spec, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      chartToProj_eq_awayι]
    congr 1; apply congrArg Spec.map; apply CommRingCat.hom_ext
    refine away_hom_ext i (liftAlg.toRingHom.comp (coactAway i).toRingHom) ψ ?_ ?_ ?_
    · intro c
      have hψc : ψ (awayC (gen i) c) = algebraMap ℂ B c := by
        have hmemA : algebraMap ℂ R c ∈ 𝒜 (0, 0) := by
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c (SetLike.one_mem_graded 𝒜)
        have hmemN : algebraMap ℂ R c ∈ 𝒜nat (0 • 1) := by
          simpa using 𝒜_le_𝒜nat 0 0 hmemA
        have hmk : awayC (gen i) c =
            HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) 0 (algebraMap ℂ R c) hmemN := by
          apply HomogeneousLocalization.val_injective; rfl
        rw [hmk, hψ 0 0 (algebraMap ℂ R c) hmemA hmemN, ← hmk, hφ_alg]
        simp
      rw [hψc]
      exact (liftAlg.comp (coactAway i)).commutes c
    · change liftAlg (coactAway i (s1 i)) = ψ (s1 i)
      rw [coactAway_s1, Algebra.TensorProduct.lift_tmul, unitAlgHom_T]
      dsimp [s1]
      rw [hψ 1 (genWt i + wt1 i) (coord1 i) (coord1_mem_𝒜 i)]
      have hexp : genWt i + wt1 i - ((1 : ℕ) : ℤ) * genWt i = wt1 i := by push_cast; ring
      rw [hexp]; rfl
    · change liftAlg (coactAway i (s2 i)) = ψ (s2 i)
      rw [coactAway_s2, Algebra.TensorProduct.lift_tmul, unitAlgHom_T]
      dsimp [s2]
      rw [hψ 1 (genWt i + wt2 i) (coord2 i) (coord2_mem_𝒜 i)]
      have hexp : genWt i + wt2 i - ((1 : ℕ) : ℤ) * genWt i = wt2 i := by push_cast; ring
      rw [hexp]; rfl

private lemma awayMap_comp_awayι {d₁ d₂ d₃ : ℕ} {f₁ f₂ f₃ : R}
    (hf₁ : f₁ ∈ 𝒜nat d₁) (hd₁ : 0 < d₁) (hf₂ : f₂ ∈ 𝒜nat d₂)
    (hx : f₃ = f₁ * f₂) (hd : d₁ + d₂ = d₃) (hf₃ : f₃ ∈ 𝒜nat d₃) (hd₃ : 0 < d₃) :
    Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜nat hf₂ hx)) ≫
      Proj.awayι 𝒜nat f₁ hf₁ hd₁ = Proj.awayι 𝒜nat f₃ hf₃ hd₃ := by
  subst hd
  convert Proj.SpecMap_awayMap_awayι 𝒜nat (f_deg := hf₁) (hm := hd₁) (g_deg := hf₂) (hx := hx)

private lemma away_mul_lift {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) {f₁ f₂ : R}
    (hf₁ : f₁ ∈ 𝒜nat d₁) (hf₂ : f₂ ∈ 𝒜nat d₂) {B : Type} [CommRing B]
    (φ : HomogeneousLocalization.Away 𝒜nat f₁ →+* B)
    (hb : IsUnit (φ (HomogeneousLocalization.Away.isLocalizationElem hf₁ hf₂))) :
    ∃ Φ : HomogeneousLocalization.Away 𝒜nat (f₁ * f₂) →+* B,
      Φ.comp (HomogeneousLocalization.awayMap 𝒜nat hf₂ rfl) = φ := by
  let : Algebra (HomogeneousLocalization.Away 𝒜nat f₁)
      (HomogeneousLocalization.Away 𝒜nat (f₁ * f₂)) :=
    (HomogeneousLocalization.awayMap 𝒜nat hf₂ rfl).toAlgebra
  have : IsLocalization.Away (HomogeneousLocalization.Away.isLocalizationElem hf₁ hf₂)
      (HomogeneousLocalization.Away 𝒜nat (f₁ * f₂)) :=
    HomogeneousLocalization.Away.isLocalization_mul hf₁ hf₂ rfl (Nat.ne_of_gt hd₁)
  exact ⟨IsLocalization.Away.lift _ hb,
    RingHom.ext fun x => IsLocalization.Away.lift_eq _ hb x⟩

private lemma away_mul_isUnit_elem {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) {f₁ f₂ : R}
    (hf₁ : f₁ ∈ 𝒜nat d₁) (hf₂ : f₂ ∈ 𝒜nat d₂) :
    IsUnit (HomogeneousLocalization.awayMap 𝒜nat hf₂ rfl
      (HomogeneousLocalization.Away.isLocalizationElem hf₁ hf₂)) := by
  let : Algebra (HomogeneousLocalization.Away 𝒜nat f₁)
      (HomogeneousLocalization.Away 𝒜nat (f₁ * f₂)) :=
    (HomogeneousLocalization.awayMap 𝒜nat hf₂ rfl).toAlgebra
  have : IsLocalization.Away (HomogeneousLocalization.Away.isLocalizationElem hf₁ hf₂)
      (HomogeneousLocalization.Away 𝒜nat (f₁ * f₂)) :=
    HomogeneousLocalization.Away.isLocalization_mul hf₁ hf₂ rfl (Nat.ne_of_gt hd₁)
  exact IsLocalization.Away.algebraMap_isUnit _

private lemma chart_action_on_mul (i : Fin 4) {d : ℕ} (hd : 0 < d) {m₀ : ℤ} {f : R}
    (_hfA : f ∈ 𝒜 (d, m₀)) (hf : f ∈ 𝒜nat d)
    {B : Type} [CommRing B] [Algebra ℂ B] (u : Bˣ)
    (φ₀ ψ₀ : HomogeneousLocalization.Away 𝒜nat f →+* B)
    (h₀ : unitToGm u ≫ gmToBase = chartToProj 𝒜nat hf hd φ₀ ≫ projToBase 𝒜nat)
    (hψ₀ : ∀ (k : ℕ) (m : ℤ) (g : R), g ∈ 𝒜 (k • d, m) → ∀ (hg : g ∈ 𝒜nat (k • d)),
      ψ₀ (HomogeneousLocalization.Away.mk 𝒜nat hf k g hg) =
        ((u ^ (m - (k : ℤ) * m₀) : Bˣ) : B) *
          φ₀ (HomogeneousLocalization.Away.mk 𝒜nat hf k g hg))
    (hb : IsUnit (φ₀ (HomogeneousLocalization.Away.isLocalizationElem hf (gen_mem_𝒜nat i)))) :
    ∃ l : Spec (CommRingCat.of B) ⟶ gxOpenCover.X i,
      l ≫ gxOpenCover.f i =
        Limits.pullback.lift (unitToGm u) (chartToProj 𝒜nat hf hd φ₀) h₀ ∧
      l ≫ actChart i = chartToProj 𝒜nat hf hd ψ₀ := by
  let e : HomogeneousLocalization.Away 𝒜nat f :=
    HomogeneousLocalization.Away.isLocalizationElem hf (gen_mem_𝒜nat i)
  have he_eq : e = HomogeneousLocalization.Away.mk 𝒜nat hf 1 (gen i ^ d)
      (by simpa using SetLike.pow_mem_graded d (gen_mem_𝒜nat i)) := by
    apply HomogeneousLocalization.val_injective
    simp [e, HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk]
  have hgen_pow_A : gen i ^ d ∈ 𝒜 (1 • d, (d : ℤ) * genWt i) := by
    have hp := SetLike.pow_mem_graded d (gen_mem_𝒜 i)
    have hidx : d • ((1 : ℕ), genWt i) = (1 • d, (d : ℤ) * genWt i) := by
      ext <;> simp
    rwa [hidx] at hp
  have hψe : ψ₀ e = ((u ^ ((d : ℤ) * genWt i - m₀) : Bˣ) : B) * φ₀ e := by
    rw [he_eq, hψ₀ 1 ((d : ℤ) * genWt i) (gen i ^ d) hgen_pow_A]
    simp
  have hbψ : IsUnit (ψ₀ e) := by
    rw [hψe]
    exact (u ^ ((d : ℤ) * genWt i - m₀)).isUnit.mul hb
  obtain ⟨φ_fg, hφ_comp⟩ := away_mul_lift hd hf (gen_mem_𝒜nat i) φ₀ hb
  obtain ⟨ψ_fg, hψ_comp⟩ := away_mul_lift hd hf (gen_mem_𝒜nat i) ψ₀ hbψ
  let res_i : HomogeneousLocalization.Away 𝒜nat (gen i) →+*
      HomogeneousLocalization.Away 𝒜nat (f * gen i) :=
    HomogeneousLocalization.awayMap 𝒜nat (f := gen i) (x := f * gen i) hf (mul_comm f (gen i))
  let φ_i : HomogeneousLocalization.Away 𝒜nat (gen i) →+* B := φ_fg.comp res_i
  let ψ_i : HomogeneousLocalization.Away 𝒜nat (gen i) →+* B := ψ_fg.comp res_i
  have hfg_mem : f * gen i ∈ 𝒜nat (d + 1) := SetLike.mul_mem_graded hf (gen_mem_𝒜nat i)
  have hchart_φ : chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one φ_i =
      chartToProj 𝒜nat hf hd φ₀ := by
    rw [chartToProj_eq_awayι, chartToProj_eq_awayι, show φ_i = φ_fg.comp res_i from rfl,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
      awayMap_comp_awayι (gen_mem_𝒜nat i) zero_lt_one hf (mul_comm f (gen i)) (add_comm 1 d)
        hfg_mem (by omega),
      ← awayMap_comp_awayι hf hd (gen_mem_𝒜nat i) rfl rfl hfg_mem (by omega),
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ_comp]
  have hchart_ψ : chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one ψ_i =
      chartToProj 𝒜nat hf hd ψ₀ := by
    rw [chartToProj_eq_awayι, chartToProj_eq_awayι, show ψ_i = ψ_fg.comp res_i from rfl,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
      awayMap_comp_awayι (gen_mem_𝒜nat i) zero_lt_one hf (mul_comm f (gen i)) (add_comm 1 d)
        hfg_mem (by omega),
      ← awayMap_comp_awayι hf hd (gen_mem_𝒜nat i) rfl rfl hfg_mem (by omega),
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ_comp]
  have h_i : unitToGm u ≫ gmToBase =
      chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one φ_i ≫ projToBase 𝒜nat := by
    rw [hchart_φ, h₀]
  have hψ_i : ∀ (k : ℕ) (m : ℤ) (g : R), g ∈ 𝒜 (k, m) → ∀ (hg : g ∈ 𝒜nat (k • 1)),
      ψ_i (HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) k g hg) =
        ((u ^ (m - (k : ℤ) * genWt i) : Bˣ) : B) *
          φ_i (HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) k g hg) := by
    intro k m g hgm hg
    let z : HomogeneousLocalization.Away 𝒜nat (gen i) :=
      HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) k g hg
    let w : HomogeneousLocalization.Away 𝒜nat f :=
      HomogeneousLocalization.Away.mk 𝒜nat hf k (g * gen i ^ (k * d - k)) (by
        have h1 : g ∈ 𝒜nat k := by simpa using hg
        have h2 : gen i ^ (k * d - k) ∈ 𝒜nat (k * d - k) := by
          simpa using SetLike.pow_mem_graded _ (gen_mem_𝒜nat i)
        have h3 := SetLike.mul_mem_graded h1 h2
        have hkd : k + (k * d - k) = k • d := by
          have : k ≤ k * d := Nat.le_mul_of_pos_right k hd
          simp; omega
        rwa [hkd] at h3)
    let res_f : HomogeneousLocalization.Away 𝒜nat f →+*
        HomogeneousLocalization.Away 𝒜nat (f * gen i) :=
      HomogeneousLocalization.awayMap 𝒜nat (gen_mem_𝒜nat i) rfl
    have hrel : res_f (e ^ k) * res_i z = res_f w := by
      apply HomogeneousLocalization.val_injective
      have hre : (res_f e).val =
          Localization.mk (gen i ^ d * gen i ^ 1)
            (⟨(f * gen i) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (f * gen i)) := by
        dsimp only [res_f]
        rw [he_eq, HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk]
      have hrz : (res_i z).val =
          Localization.mk (g * f ^ k)
            (⟨(f * gen i) ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (f * gen i)) := by
        dsimp only [res_i, z]
        rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk]
      have hrw : (res_f w).val =
          Localization.mk (g * gen i ^ (k * d - k) * gen i ^ k)
            (⟨(f * gen i) ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (f * gen i)) := by
        dsimp only [res_f, w]
        rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk]
      rw [map_pow _ e k, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
        hre, hrz, hrw, Localization.mk_pow, Localization.mk_mul,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      have hkd : k + (k * d - k) = k * d :=
        Nat.add_sub_of_le (Nat.le_mul_of_pos_right k hd)
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow, pow_one]
      calc (f * gen i) ^ k * ((gen i ^ d * gen i) ^ k * (g * f ^ k))
          = ((f * gen i) ^ k * f ^ k * gen i ^ k) * (g * gen i ^ (k + (k * d - k))) := by
            rw [hkd, mul_pow (gen i ^ d) (gen i) k, ← pow_mul, mul_comm d k]; ring
        _ = ((f * gen i) ^ k * f ^ k * gen i ^ k) * (g * (gen i ^ k * gen i ^ (k * d - k))) := by
            rw [pow_add]
        _ = ((f * gen i) ^ k * (f * gen i) ^ k) * (g * gen i ^ (k * d - k) * gen i ^ k) := by
            rw [mul_pow]; ring
    have hφ_rel : φ₀ e ^ k * φ_i z = φ₀ w := by
      have h0 := congrArg φ_fg hrel
      rw [map_mul, map_pow res_f, map_pow φ_fg] at h0
      have h1 : φ_fg (res_f e) = φ₀ e := RingHom.congr_fun hφ_comp e
      have h2 : φ_fg (res_f w) = φ₀ w := RingHom.congr_fun hφ_comp w
      have h3 : φ_fg (res_i z) = φ_i z := rfl
      rwa [h1, h2, h3] at h0
    have hψ_rel : ψ₀ e ^ k * ψ_i z = ψ₀ w := by
      have h0 := congrArg ψ_fg hrel
      rw [map_mul, map_pow res_f, map_pow ψ_fg] at h0
      have h1 : ψ_fg (res_f e) = ψ₀ e := RingHom.congr_fun hψ_comp e
      have h2 : ψ_fg (res_f w) = ψ₀ w := RingHom.congr_fun hψ_comp w
      have h3 : ψ_fg (res_i z) = ψ_i z := rfl
      rwa [h1, h2, h3] at h0
    have hw_A : g * gen i ^ (k * d - k) ∈
        𝒜 (k • d, m + ((k * d - k : ℕ) : ℤ) * genWt i) := by
      have h2 := SetLike.pow_mem_graded (k * d - k) (gen_mem_𝒜 i)
      have h3 := SetLike.mul_mem_graded hgm h2
      have hle : k ≤ k * d := Nat.le_mul_of_pos_right k hd
      have hidx : (k, m) + (k * d - k) • ((1 : ℕ), genWt i) =
          (k • d, m + ((k * d - k : ℕ) : ℤ) * genWt i) :=
        Prod.ext (by dsimp; omega) (by dsimp)
      rwa [hidx] at h3
    have hψw : ψ₀ w =
        ((u ^ (m + ((k * d - k : ℕ) : ℤ) * genWt i - (k : ℤ) * m₀) : Bˣ) : B) * φ₀ w :=
      hψ₀ k _ _ hw_A _
    refine (hbψ.pow k).mul_left_cancel ?_
    rw [hψ_rel, hψw, ← hφ_rel, hψe, mul_pow]
    have hkle : k ≤ k * d := Nat.le_mul_of_pos_right k hd
    have hexp : m + ((k * d - k : ℕ) : ℤ) * genWt i - (k : ℤ) * m₀ =
        (k : ℤ) * ((d : ℤ) * genWt i - m₀) + (m - (k : ℤ) * genWt i) := by
      rw [Nat.cast_sub hkle, Nat.cast_mul]; ring
    have hupow : (((u ^ ((d : ℤ) * genWt i - m₀) : Bˣ) : B)) ^ k *
        ((u ^ (m - (k : ℤ) * genWt i) : Bˣ) : B) =
        ((u ^ (m + ((k * d - k : ℕ) : ℤ) * genWt i - (k : ℤ) * m₀) : Bˣ) : B) := by
      rw [hexp, zpow_add, Units.val_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
        ← zpow_mul, mul_comm ((d : ℤ) * genWt i - m₀) (k : ℤ)]
    symm
    calc ((u ^ ((d : ℤ) * genWt i - m₀) : Bˣ) : B) ^ k * φ₀ e ^ k *
            (((u ^ (m - (k : ℤ) * genWt i) : Bˣ) : B) * φ_i z)
        = (((u ^ ((d : ℤ) * genWt i - m₀) : Bˣ) : B) ^ k *
            ((u ^ (m - (k : ℤ) * genWt i) : Bˣ) : B)) * (φ₀ e ^ k * φ_i z) := by ring
      _ = ((u ^ (m + ((k * d - k : ℕ) : ℤ) * genWt i - (k : ℤ) * m₀) : Bˣ) : B) *
            (φ₀ e ^ k * φ_i z) := by rw [hupow]
  obtain ⟨l, hl₁, hl₂⟩ := lift_comp_actChart i u φ_i ψ_i h_i hψ_i
  refine ⟨l, ?_, ?_⟩
  · rw [hl₁]; apply Limits.pullback.hom_ext <;> simp [hchart_φ]
  · rw [hl₂, hchart_ψ]

private lemma gxOverlap_sec (i j : Fin 4)
    (hfg_deg : gen i * gen j ∈ 𝒜nat 2)
    (li : Spec (CommRingCat.of
      (LaurentPolynomial ℂ ⊗[ℂ] HomogeneousLocalization.Away 𝒜nat (gen i * gen j))) ⟶
      gxOpenCover.X i)
    (lj : Spec (CommRingCat.of
      (LaurentPolynomial ℂ ⊗[ℂ] HomogeneousLocalization.Away 𝒜nat (gen i * gen j))) ⟶
      gxOpenCover.X j)
    (hli_lj : li ≫ gxOpenCover.f i = lj ≫ gxOpenCover.f j)
    (hli_fst : (li ≫ gxOpenCover.f i) ≫ Limits.pullback.fst gmToBase (projToBase 𝒜nat) =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
    (hli_snd : (li ≫ gxOpenCover.f i) ≫ Limits.pullback.snd gmToBase (projToBase 𝒜nat) =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) ≫
        Proj.awayι 𝒜nat (gen i * gen j) hfg_deg (by omega)) :
    Epi (Limits.pullback.lift li lj hli_lj) := by
  let P := Limits.pullback (gxOpenCover.f i) (gxOpenCover.f j)
  let Aij := HomogeneousLocalization.Away 𝒜nat (gen i * gen j)
  let Bij := LaurentPolynomial ℂ ⊗[ℂ] Aij
  let pToGX : P ⟶ GX :=
    Limits.pullback.fst (gxOpenCover.f i) (gxOpenCover.f j) ≫ gxOpenCover.f i
  have hrangeP : Set.range (pToGX ≫ Limits.pullback.snd gmToBase (projToBase 𝒜nat)) ⊆
      Set.range (Proj.awayι 𝒜nat (gen i * gen j) hfg_deg (by omega)) := by
    have hopen : Set.range (Proj.awayι 𝒜nat (gen i * gen j) hfg_deg (by omega)) =
        (Proj.basicOpen 𝒜nat (gen i * gen j) : Set (Proj 𝒜nat)) :=
      congrArg (fun V : (Proj 𝒜nat).Opens => (V : Set (Proj 𝒜nat)))
        (Proj.opensRange_awayι 𝒜nat (gen i * gen j) hfg_deg (by omega))
    rw [hopen, Proj.basicOpen_mul]
    rintro _ ⟨p, rfl⟩
    refine ⟨?_, ?_⟩
    · have h2 : (pToGX ≫ Limits.pullback.snd gmToBase (projToBase 𝒜nat)) p =
          xOpenCover.f i ((Limits.pullback.snd gmToBase (xOpenCover.f i ≫ projToBase 𝒜nat))
            (Limits.pullback.fst (gxOpenCover.f i) (gxOpenCover.f j) p)) := by
        change (Limits.pullback.fst _ _ ≫ gxOpenCover.f i ≫ Limits.pullback.snd _ _) p = _
        rw [gxOpenCover_f_snd]; rfl
      rw [h2]; exact (Limits.pullback.snd gmToBase (xOpenCover.f i ≫ projToBase 𝒜nat)
        (Limits.pullback.fst (gxOpenCover.f i) (gxOpenCover.f j) p)).2
    · have h2 : (pToGX ≫ Limits.pullback.snd gmToBase (projToBase 𝒜nat)) p =
          xOpenCover.f j ((Limits.pullback.snd gmToBase (xOpenCover.f j ≫ projToBase 𝒜nat))
            (Limits.pullback.snd (gxOpenCover.f i) (gxOpenCover.f j) p)) := by
        have hcomm : pToGX = Limits.pullback.snd (gxOpenCover.f i) (gxOpenCover.f j) ≫
            gxOpenCover.f j := Limits.pullback.condition
        change (pToGX ≫ Limits.pullback.snd _ _) p = _
        rw [hcomm, Category.assoc, gxOpenCover_f_snd]; rfl
      rw [h2]; exact (Limits.pullback.snd gmToBase (xOpenCover.f j ≫ projToBase 𝒜nat)
        (Limits.pullback.snd (gxOpenCover.f i) (gxOpenCover.f j) p)).2
  let pSnd : P ⟶ Spec (CommRingCat.of Aij) :=
    IsOpenImmersion.lift (Proj.awayι 𝒜nat (gen i * gen j) hfg_deg (by omega))
      (pToGX ≫ Limits.pullback.snd gmToBase (projToBase 𝒜nat)) hrangeP
  let pFst : P ⟶ Spec (CommRingCat.of (LaurentPolynomial ℂ)) :=
    pToGX ≫ Limits.pullback.fst gmToBase (projToBase 𝒜nat)
  have hpComm : pFst ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (LaurentPolynomial ℂ))) =
      pSnd ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ Aij)) := by
    have h1 : pFst ≫ gmToBase =
        (pToGX ≫ Limits.pullback.snd gmToBase (projToBase 𝒜nat)) ≫ projToBase 𝒜nat :=
      (Category.assoc _ _ _).trans
        ((congrArg (pToGX ≫ ·) Limits.pullback.condition).trans (Category.assoc _ _ _).symm)
    have h2 : (pToGX ≫ Limits.pullback.snd gmToBase (projToBase 𝒜nat)) ≫ projToBase 𝒜nat =
        pSnd ≫ (Proj.awayι 𝒜nat (gen i * gen j) hfg_deg (by omega) ≫ projToBase 𝒜nat) :=
      (congrArg (· ≫ projToBase 𝒜nat) (IsOpenImmersion.lift_fac _ _ _).symm).trans
        (Category.assoc _ _ _)
    exact h1.trans (h2.trans (congrArg (pSnd ≫ ·) (awayι_projToBase 𝒜nat hfg_deg (by omega))))
  let pToSpec : P ⟶ Spec (CommRingCat.of Bij) :=
    Limits.pullback.lift pFst pSnd hpComm ≫ (pullbackSpecIso ℂ (LaurentPolynomial ℂ) Aij).hom
  have hsec : pToSpec ≫ Limits.pullback.lift li lj hli_lj = 𝟙 P := by
    have : IsOpenImmersion (gxOpenCover.f i) := gxOpenCover.map_prop i
    have : IsOpenImmersion (gxOpenCover.f j) := gxOpenCover.map_prop j
    have : Mono pToGX := mono_comp _ _
    rw [← cancel_mono pToGX, Category.id_comp, Category.assoc]
    have hlf : Limits.pullback.lift li lj hli_lj ≫ pToGX = li ≫ gxOpenCover.f i :=
      Limits.pullback.lift_fst_assoc _ _ _ _
    rw [hlf]
    apply Limits.pullback.hom_ext
    · have hrhs : (li ≫ gxOpenCover.f i) ≫ Limits.pullback.fst gmToBase (projToBase 𝒜nat) =
          Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := hli_fst
      rw [Category.assoc pToSpec, hrhs]
      exact (Category.assoc _ _ _).trans
        ((congrArg _ (pullbackSpecIso_hom_fst ℂ (LaurentPolynomial ℂ) Aij)).trans
          (Limits.pullback.lift_fst pFst pSnd hpComm))
    · have hrhs : (li ≫ gxOpenCover.f i) ≫ Limits.pullback.snd gmToBase (projToBase 𝒜nat) =
          Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) ≫
            Proj.awayι 𝒜nat (gen i * gen j) hfg_deg (by omega) := hli_snd
      rw [Category.assoc pToSpec, hrhs]
      calc (Limits.pullback.lift pFst pSnd hpComm ≫
              (pullbackSpecIso ℂ (LaurentPolynomial ℂ) Aij).hom) ≫
            (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) ≫
              Proj.awayι 𝒜nat (gen i * gen j) hfg_deg (by omega))
          = Limits.pullback.lift pFst pSnd hpComm ≫
              ((pullbackSpecIso ℂ (LaurentPolynomial ℂ) Aij).hom ≫
                Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)) ≫
              Proj.awayι 𝒜nat (gen i * gen j) hfg_deg (by omega) := by simp only [Category.assoc]
        _ = (Limits.pullback.lift pFst pSnd hpComm ≫ Limits.pullback.snd _ _) ≫
              Proj.awayι 𝒜nat (gen i * gen j) hfg_deg (by omega) := by
              have hsnd : (pullbackSpecIso ℂ (LaurentPolynomial ℂ) Aij).hom ≫
                  Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) =
                  Limits.pullback.snd _ _ :=
                pullbackSpecIso_hom_snd ℂ (LaurentPolynomial ℂ) Aij
              rw [hsnd, ← Category.assoc]
        _ = pToGX ≫ Limits.pullback.snd gmToBase (projToBase 𝒜nat) := by
              rw [Limits.pullback.lift_snd, IsOpenImmersion.lift_fac]
  exact ⟨fun g₁ g₂ hg => by
    have := congrArg (pToSpec ≫ ·) hg
    simpa only [← Category.assoc, hsec, Category.id_comp] using this⟩

private lemma actChart_glue (i j : Fin 4) :
    Limits.pullback.fst (gxOpenCover.f i) (gxOpenCover.f j) ≫ actChart i =
      Limits.pullback.snd (gxOpenCover.f i) (gxOpenCover.f j) ≫ actChart j := by
  let P := Limits.pullback (gxOpenCover.f i) (gxOpenCover.f j)
  let Aij := HomogeneousLocalization.Away 𝒜nat (gen i * gen j)
  let Bij := LaurentPolynomial ℂ ⊗[ℂ] Aij
  let uij : Bijˣ := Units.map Algebra.TensorProduct.includeLeftRingHom.toMonoidHom (laurUnit 1)
  let res_i : HomogeneousLocalization.Away 𝒜nat (gen i) →+* Aij :=
    HomogeneousLocalization.awayMap 𝒜nat (gen_mem_𝒜nat j) rfl
  let res_j : HomogeneousLocalization.Away 𝒜nat (gen j) →+* Aij :=
    HomogeneousLocalization.awayMap 𝒜nat (f := gen j) (x := gen i * gen j) (gen_mem_𝒜nat i)
      (mul_comm (gen i) (gen j))
  let incR : Aij →+* Bij := Algebra.TensorProduct.includeRight.toRingHom
  let φ_i : HomogeneousLocalization.Away 𝒜nat (gen i) →+* Bij := incR.comp res_i
  let φ_j : HomogeneousLocalization.Away 𝒜nat (gen j) →+* Bij := incR.comp res_j
  have hres_i_alg : ∀ c : ℂ, res_i (awayC (gen i) c) = awayC (gen i * gen j) c := fun c =>
    HomogeneousLocalization.awayMap_fromZeroRingHom 𝒜nat (gen_mem_𝒜nat j) rfl
      (algebraMap ℂ (𝒜nat 0) c)
  let res_iAlg : HomogeneousLocalization.Away 𝒜nat (gen i) →ₐ[ℂ] Aij :=
    { toRingHom := res_i, commutes' := hres_i_alg }
  let coact_i : HomogeneousLocalization.Away 𝒜nat (gen i) →ₐ[ℂ] Bij :=
    (Algebra.TensorProduct.map (AlgHom.id ℂ (LaurentPolynomial ℂ)) res_iAlg).comp (coactAway i)
  let e_i : HomogeneousLocalization.Away 𝒜nat (gen i) :=
    HomogeneousLocalization.Away.isLocalizationElem (gen_mem_𝒜nat i) (gen_mem_𝒜nat j)
  have he_i_eq : e_i = HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) 1 (gen j)
      (by simpa using gen_mem_𝒜nat j) := by
    apply HomogeneousLocalization.val_injective
    simp [e_i, HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk]
  have hcoact_i_mk : ∀ (k : ℕ) (m : ℤ) (g : R), g ∈ 𝒜 (k, m) → ∀ (hg : g ∈ 𝒜nat (k • 1)),
      coact_i (HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) k g hg) =
        ((uij ^ (m - (k : ℤ) * genWt i) : Bijˣ) : Bij) *
          φ_i (HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) k g hg) := by
    intro k m g hgm hg
    have hu : ((uij ^ (m - (k : ℤ) * genWt i) : Bijˣ) : Bij) =
        LaurentPolynomial.T (m - (k : ℤ) * genWt i) ⊗ₜ[ℂ] (1 : Aij) := by
      rw [← map_zpow]
      change (laurUnit 1 ^ (m - (k : ℤ) * genWt i)).val ⊗ₜ[ℂ] (1 : Aij) = _
      rw [laurUnit_one_zpow]
    dsimp [coact_i, φ_i, incR]
    rw [coactAway_mk i k m g hgm hg, hu, Algebra.TensorProduct.map_tmul, tp_mul, mul_one]
    exact congrArg (LaurentPolynomial.T (m - (k : ℤ) * genWt i) ⊗ₜ[ℂ] ·)
      (one_mul (res_i (HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) k g hg))).symm
  have hunit_res_i : IsUnit (res_i e_i) :=
    away_mul_isUnit_elem zero_lt_one (gen_mem_𝒜nat i) (gen_mem_𝒜nat j)
  have hunit_coact_i : IsUnit (coact_i e_i) := by
    rw [he_i_eq, hcoact_i_mk 1 (genWt j) (gen j) (gen_mem_𝒜 j), ← he_i_eq]
    exact (uij ^ _).isUnit.mul (hunit_res_i.map incR)
  have h_i : unitToGm uij ≫ gmToBase =
      chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one φ_i ≫ projToBase 𝒜nat := by
    have hrhs : chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one φ_i ≫ projToBase 𝒜nat =
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Bij)) : _ ⟶ baseSpec) := by
      refine ((Category.assoc _ _ _).trans
        (congrArg _ (awayι_projToBase 𝒜nat (gen_mem_𝒜nat i) zero_lt_one))).trans ?_
      change Spec.map (CommRingCat.ofHom φ_i) ≫ Spec.map (CommRingCat.ofHom _) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ Bij))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      apply congrArg Spec.map; apply CommRingCat.hom_ext; ext c
      exact (congrArg incR (hres_i_alg c)).trans (Algebra.TensorProduct.includeRight.commutes c)
    exact (unitToGm_comp_gmToBase uij).trans hrhs.symm
  obtain ⟨li, hli₁, hli₂⟩ :=
    lift_comp_actChart i uij φ_i coact_i.toRingHom h_i hcoact_i_mk
  obtain ⟨ψ_ij, hψ_ij_comp⟩ :=
    away_mul_lift zero_lt_one (gen_mem_𝒜nat i) (gen_mem_𝒜nat j) coact_i.toRingHom hunit_coact_i
  have hψ_ij_mk : ∀ (k : ℕ) (m : ℤ) (g : R), g ∈ 𝒜 (k • 2, m) → ∀ (hg : g ∈ 𝒜nat (k • 2)),
      ψ_ij (HomogeneousLocalization.Away.mk 𝒜nat
        (SetLike.mul_mem_graded (gen_mem_𝒜nat i) (gen_mem_𝒜nat j)) k g hg) =
      ((uij ^ (m - (k : ℤ) * (genWt i + genWt j)) : Bijˣ) : Bij) *
        incR (HomogeneousLocalization.Away.mk 𝒜nat
          (SetLike.mul_mem_graded (gen_mem_𝒜nat i) (gen_mem_𝒜nat j)) k g hg) := by
    intro k m g hgm hg
    let z : Aij := HomogeneousLocalization.Away.mk 𝒜nat
      (SetLike.mul_mem_graded (gen_mem_𝒜nat i) (gen_mem_𝒜nat j)) k g hg
    let w : HomogeneousLocalization.Away 𝒜nat (gen i) :=
      HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) (2 * k) g (by
        have : k • 2 = (2 * k) • 1 := by simp [mul_comm]
        rwa [← this])
    have hrel : res_i (e_i ^ k) * z = res_i w := by
      apply HomogeneousLocalization.val_injective
      have hre : (res_i e_i).val =
          Localization.mk (gen j * gen j ^ 1)
            (⟨(gen i * gen j) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (gen i * gen j)) := by
        dsimp only [res_i]
        rw [he_i_eq, HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk]
      have hrw : (res_i w).val =
          Localization.mk (g * gen j ^ (2 * k))
            (⟨(gen i * gen j) ^ (2 * k), ⟨2 * k, rfl⟩⟩ : Submonoid.powers (gen i * gen j)) := by
        dsimp only [res_i, w]
        rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk]
      rw [map_pow _ e_i k, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
        hre, hrw, HomogeneousLocalization.Away.val_mk,
        Localization.mk_pow, Localization.mk_mul,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow, pow_one]
      rw [mul_comm 2 k, pow_mul, pow_mul]; ring
    have h1 : coact_i e_i ^ k * ψ_ij z = coact_i w := by
      have h0 := congrArg ψ_ij hrel
      rw [map_mul, map_pow res_i, map_pow ψ_ij] at h0
      have heq1 : ψ_ij (res_i e_i) = coact_i e_i :=
        RingHom.congr_fun hψ_ij_comp e_i
      have heq2 : ψ_ij (res_i w) = coact_i w :=
        RingHom.congr_fun hψ_ij_comp w
      rwa [heq1, heq2] at h0
    have h2 : φ_i e_i ^ k * incR z = φ_i w := by
      have h0 := congrArg incR hrel
      rw [map_mul, map_pow res_i, map_pow incR] at h0
      exact h0
    refine (hunit_coact_i.pow k).mul_left_cancel ?_
    rw [h1]
    have hwA : g ∈ 𝒜 (2 * k, m) := by
      have : k • 2 = 2 * k := by simp [mul_comm]
      rwa [← this]
    rw [hcoact_i_mk (2 * k) m g hwA, he_i_eq, hcoact_i_mk 1 (genWt j) (gen j) (gen_mem_𝒜 j),
      ← he_i_eq, mul_pow, ← h2]
    have hupow : ((uij ^ (genWt j - (1 : ℤ) * genWt i) : Bijˣ) : Bij) ^ k *
        ((uij ^ (m - (k : ℤ) * (genWt i + genWt j)) : Bijˣ) : Bij) =
        ((uij ^ (m - ((2 * k : ℕ) : ℤ) * genWt i) : Bijˣ) : Bij) := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← Units.val_mul, ← zpow_add]
      congr 2; push_cast; ring
    symm
    calc ((uij ^ (genWt j - (1 : ℤ) * genWt i) : Bijˣ) : Bij) ^ k * φ_i e_i ^ k *
          (((uij ^ (m - (k : ℤ) * (genWt i + genWt j)) : Bijˣ) : Bij) * incR z)
        = (((uij ^ (genWt j - (1 : ℤ) * genWt i) : Bijˣ) : Bij) ^ k *
            ((uij ^ (m - (k : ℤ) * (genWt i + genWt j)) : Bijˣ) : Bij)) *
            (φ_i e_i ^ k * incR z) := by ring
      _ = ((uij ^ (m - ((2 * k : ℕ) : ℤ) * genWt i) : Bijˣ) : Bij) *
            (φ_i e_i ^ k * incR z) := by rw [hupow]
  have hfg_deg : gen i * gen j ∈ 𝒜nat 2 :=
    SetLike.mul_mem_graded (gen_mem_𝒜nat i) (gen_mem_𝒜nat j)
  have hfg_A : gen i * gen j ∈ 𝒜 (2, genWt i + genWt j) :=
    SetLike.mul_mem_graded (gen_mem_𝒜 i) (gen_mem_𝒜 j)
  have hchart_inc : chartToProj 𝒜nat hfg_deg (by omega) incR =
      chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one φ_i := by
    simp only [chartToProj_eq_awayι, φ_i, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    congr 1
    exact (awayMap_comp_awayι (gen_mem_𝒜nat i) zero_lt_one (gen_mem_𝒜nat j)
      rfl rfl hfg_deg (by omega)).symm
  have h_ij : unitToGm uij ≫ gmToBase =
      chartToProj 𝒜nat hfg_deg (by omega) incR ≫ projToBase 𝒜nat := by
    rw [hchart_inc, h_i]
  have hunit_j : IsUnit (incR (HomogeneousLocalization.Away.isLocalizationElem
      hfg_deg (gen_mem_𝒜nat j))) := by
    let ej : Aij := HomogeneousLocalization.Away.isLocalizationElem hfg_deg (gen_mem_𝒜nat j)
    let ej_inv : Aij := HomogeneousLocalization.Away.mk 𝒜nat hfg_deg 1 (gen i ^ 2)
      (by simpa using SetLike.pow_mem_graded 2 (gen_mem_𝒜nat i))
    refine IsUnit.map incR ⟨⟨ej, ej_inv, ?_, ?_⟩, rfl⟩
    · have hprod : ej * ej_inv = 1 := by
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mul]
        change Localization.mk (gen j ^ 2)
            (⟨(gen i * gen j) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (gen i * gen j)) *
          Localization.mk (gen i ^ 2)
            (⟨(gen i * gen j) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (gen i * gen j)) =
          Localization.mk 1 1
        rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul]; ring⟩
      exact hprod
    · have hprod : ej_inv * ej = 1 := by
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mul]
        change Localization.mk (gen i ^ 2)
            (⟨(gen i * gen j) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (gen i * gen j)) *
          Localization.mk (gen j ^ 2)
            (⟨(gen i * gen j) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (gen i * gen j)) =
          Localization.mk 1 1
        rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul]; ring⟩
      exact hprod
  obtain ⟨lj, hlj₁, hlj₂⟩ :=
    chart_action_on_mul j (by omega) hfg_A hfg_deg uij incR ψ_ij h_ij hψ_ij_mk hunit_j
  have hli₂' : li ≫ actChart i = chartToProj 𝒜nat hfg_deg (by omega) ψ_ij := by
    rw [hli₂]
    simp only [chartToProj_eq_awayι]
    rw [← awayMap_comp_awayι (gen_mem_𝒜nat i) zero_lt_one (gen_mem_𝒜nat j)
      rfl rfl hfg_deg (by omega),
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [hψ_ij_comp]
  have hli_lj : li ≫ gxOpenCover.f i = lj ≫ gxOpenCover.f j := by
    rw [hli₁, hlj₁]; apply Limits.pullback.hom_ext <;> simp [hchart_inc]
  let pMap : Spec (CommRingCat.of Bij) ⟶ P := Limits.pullback.lift li lj hli_lj
  have hp_eq : pMap ≫ Limits.pullback.fst (gxOpenCover.f i) (gxOpenCover.f j) ≫ actChart i =
      pMap ≫ Limits.pullback.snd (gxOpenCover.f i) (gxOpenCover.f j) ≫ actChart j := by
    simp only [pMap, Limits.pullback.lift_fst_assoc, Limits.pullback.lift_snd_assoc, hli₂', hlj₂]
  have hepi : Epi pMap := by
    refine gxOverlap_sec i j hfg_deg li lj hli_lj ?_ ?_
    · rw [hli₁, Limits.pullback.lift_fst, unitToGm_eq]
      congr 1; apply CommRingCat.hom_ext; refine RingHom.ext fun x => ?_
      have halg : unitAlgHom uij = Algebra.TensorProduct.includeLeft :=
        AddMonoidAlgebra.algHom_ext (fun w => by
          change unitAlgHom uij (LaurentPolynomial.T w) = LaurentPolynomial.T w ⊗ₜ[ℂ] (1 : Aij)
          rw [unitAlgHom_T, ← map_zpow]
          change (laurUnit 1 ^ w).val ⊗ₜ[ℂ] (1 : Aij) = _
          rw [laurUnit_one_zpow]) (AlgHom.ext fun c =>
          ((unitAlgHom uij).commutes c).trans (Algebra.TensorProduct.includeLeft.commutes c).symm)
      exact AlgHom.congr_fun halg x
    · rw [hli₁, Limits.pullback.lift_snd, ← hchart_inc]; rfl
  exact (cancel_epi pMap).mp hp_eq

private noncomputable def act : GX ⟶ Proj 𝒜nat :=
  gxOpenCover.glueMorphisms actChart actChart_glue

private lemma gx_lift_comp {W₁ W₂ : Scheme} (g : W₁ ⟶ W₂)
    {a₁ : W₂ ⟶ gmScheme} {b₁ : W₂ ⟶ Proj 𝒜nat} (h₁ : a₁ ≫ gmToBase = b₁ ≫ projToBase 𝒜nat)
    {a₂ : W₁ ⟶ gmScheme} {b₂ : W₁ ⟶ Proj 𝒜nat} (h₂ : a₂ ≫ gmToBase = b₂ ≫ projToBase 𝒜nat)
    (ha : g ≫ a₁ = a₂) (hb : g ≫ b₁ = b₂) :
    g ≫ Limits.pullback.lift a₁ b₁ h₁ = Limits.pullback.lift a₂ b₂ h₂ := by
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst, ha]
  · rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd, hb]

private lemma act_induced_loc (i : Fin 4) {d : ℕ} (hd : 0 < d) {m₀ : ℤ} {f : R}
    (hfA : f ∈ 𝒜 (d, m₀)) (hf : f ∈ 𝒜nat d)
    {B : Type} [CommRing B] [Algebra ℂ B] (u : Bˣ)
    (φ ψ : HomogeneousLocalization.Away 𝒜nat f →+* B)
    (h : unitToGm u ≫ gmToBase = chartToProj 𝒜nat hf hd φ ≫ projToBase 𝒜nat)
    (hψ : ∀ (k : ℕ) (m : ℤ) (g : R), g ∈ 𝒜 (k • d, m) → ∀ (hg : g ∈ 𝒜nat (k • d)),
      ψ (HomogeneousLocalization.Away.mk 𝒜nat hf k g hg) =
        ((u ^ (m - (k : ℤ) * m₀) : Bˣ) : B) *
          φ (HomogeneousLocalization.Away.mk 𝒜nat hf k g hg))
    (Bi : Type) [CommRing Bi] [Algebra ℂ Bi] [Algebra B Bi] [IsScalarTower ℂ B Bi]
    [IsLocalization.Away (φ (HomogeneousLocalization.Away.isLocalizationElem
      hf (gen_mem_𝒜nat i))) Bi] :
    Spec.map (CommRingCat.ofHom (algebraMap B Bi)) ≫
        (Limits.pullback.lift (unitToGm u) (chartToProj 𝒜nat hf hd φ) h ≫ act) =
      Spec.map (CommRingCat.ofHom (algebraMap B Bi)) ≫ chartToProj 𝒜nat hf hd ψ := by
  let locM : Spec (CommRingCat.of Bi) ⟶ Spec (CommRingCat.of B) :=
    Spec.map (CommRingCat.ofHom (algebraMap B Bi))
  let ui : Biˣ := Units.map (algebraMap B Bi).toMonoidHom u
  let φi : HomogeneousLocalization.Away 𝒜nat f →+* Bi := (algebraMap B Bi).comp φ
  let ψi : HomogeneousLocalization.Away 𝒜nat f →+* Bi := (algebraMap B Bi).comp ψ
  have hloc_u : locM ≫ unitToGm u = unitToGm ui := by
    change Spec.map (CommRingCat.ofHom (algebraMap B Bi)) ≫
        Spec.map (CommRingCat.ofHom (unitAlgHom u).toRingHom) =
      Spec.map (CommRingCat.ofHom (unitAlgHom ui).toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg Spec.map; apply CommRingCat.hom_ext; refine RingHom.ext fun x => ?_
    let locAlg : B →ₐ[ℂ] Bi := IsScalarTower.toAlgHom ℂ B Bi
    have halg : locAlg.comp (unitAlgHom u) = unitAlgHom ui :=
      AddMonoidAlgebra.algHom_ext (fun w => by
        change algebraMap B Bi (unitAlgHom u (LaurentPolynomial.T w)) =
          unitAlgHom ui (LaurentPolynomial.T w)
        rw [unitAlgHom_T, unitAlgHom_T, ← map_zpow]; rfl)
      (AlgHom.ext fun c => ((locAlg.comp (unitAlgHom u)).commutes c).trans
        ((unitAlgHom ui).commutes c).symm)
    exact AlgHom.congr_fun halg x
  have hloc_φ : locM ≫ chartToProj 𝒜nat hf hd φ = chartToProj 𝒜nat hf hd φi := by
    dsimp only [locM, φi, chartToProj_eq_awayι]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hloc_ψ : locM ≫ chartToProj 𝒜nat hf hd ψ = chartToProj 𝒜nat hf hd ψi := by
    dsimp only [locM, ψi, chartToProj_eq_awayι]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hi_comm : unitToGm ui ≫ gmToBase = chartToProj 𝒜nat hf hd φi ≫ projToBase 𝒜nat := by
    rw [← hloc_u, ← hloc_φ, Category.assoc, h, Category.assoc]
  have hψi : ∀ (k : ℕ) (m : ℤ) (g : R), g ∈ 𝒜 (k • d, m) → ∀ (hg : g ∈ 𝒜nat (k • d)),
      ψi (HomogeneousLocalization.Away.mk 𝒜nat hf k g hg) =
        ((ui ^ (m - (k : ℤ) * m₀) : Biˣ) : Bi) *
          φi (HomogeneousLocalization.Away.mk 𝒜nat hf k g hg) := by
    intro k m g hgm hg
    simp only [ψi, φi, RingHom.comp_apply, hψ k m g hgm hg, map_mul]
    congr 1
    change algebraMap B Bi (u ^ (m - (k : ℤ) * m₀)).val =
      (Units.map (algebraMap B Bi).toMonoidHom u ^ (m - (k : ℤ) * m₀)).val
    rw [← map_zpow]; rfl
  have hbi_unit : IsUnit (φi (HomogeneousLocalization.Away.isLocalizationElem
      hf (gen_mem_𝒜nat i))) :=
    IsLocalization.Away.algebraMap_isUnit
      (φ (HomogeneousLocalization.Away.isLocalizationElem hf (gen_mem_𝒜nat i)))
  obtain ⟨l, hl₁, hl₂⟩ := chart_action_on_mul i hd hfA hf ui φi ψi hi_comm hψi hbi_unit
  have hlift_eq := gx_lift_comp locM h hi_comm hloc_u hloc_φ
  have hgl : gxOpenCover.f i ≫ act = actChart i :=
    gxOpenCover.ι_glueMorphisms actChart actChart_glue i
  calc locM ≫ (Limits.pullback.lift (unitToGm u) (chartToProj 𝒜nat hf hd φ) h ≫ act)
      = (locM ≫ Limits.pullback.lift (unitToGm u) (chartToProj 𝒜nat hf hd φ) h) ≫ act :=
          (Category.assoc _ _ _).symm
    _ = (l ≫ gxOpenCover.f i) ≫ act := by rw [hlift_eq, hl₁]
    _ = l ≫ actChart i := by rw [Category.assoc, hgl]
    _ = locM ≫ chartToProj 𝒜nat hf hd ψ := by rw [hl₂, hloc_ψ]

private lemma act_induced : IsInducedGmAction 𝒜 𝒜nat act := by
  refine ⟨?_, ?_⟩
  · refine gxOpenCover.hom_ext _ _ fun (i : Fin 4) => ?_
    rw [← Category.assoc, show gxOpenCover.f i ≫ act = actChart i from
      gxOpenCover.ι_glueMorphisms actChart actChart_glue i]
    have hsp : Spec.map (CommRingCat.ofHom (coactAway i).toRingHom) ≫
        (Proj.awayι 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one ≫ projToBase 𝒜nat) =
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ
          (LaurentPolynomial ℂ ⊗[ℂ]
            HomogeneousLocalization.Away 𝒜nat (gen i)))) : _ ⟶ baseSpec) := by
      refine (congrArg _ (awayι_projToBase 𝒜nat (gen_mem_𝒜nat i) zero_lt_one)).trans ?_
      change Spec.map (CommRingCat.ofHom (coactAway i).toRingHom) ≫ Spec.map (CommRingCat.ofHom _) =
        Spec.map (CommRingCat.ofHom _)
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      apply congrArg Spec.map; apply CommRingCat.hom_ext; ext c
      exact (coactAway i).commutes c
    have hlhs : actChart i ≫ projToBase 𝒜nat =
        Limits.pullback.fst gmToBase (xOpenCover.f i ≫ projToBase 𝒜nat) ≫ gmToBase :=
      ((Category.assoc _ _ _).trans
        (congrArg (gxChartToSpec i ≫ ·) ((Category.assoc _ _ _).trans hsp))).trans
        ((Category.assoc _ _ _).trans
          ((congrArg _ (pullbackSpecIso_hom_base ℂ (LaurentPolynomial ℂ)
            (HomogeneousLocalization.Away 𝒜nat (gen i)))).trans
            (Limits.pullback.lift_fst_assoc _ _ _ _)))
    rw [hlhs]
    exact (Limits.pullback.condition (f := gmToBase)
      (g := xOpenCover.f i ≫ projToBase 𝒜nat)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ projToBase 𝒜nat) (gxOpenCover_f_snd i).symm).trans
          (Category.assoc _ _ _)))
  · intro d hd m₀ f hfA hf B _ _ u φ ψ h hψ
    let bi : Fin 4 → B := fun i =>
      φ (HomogeneousLocalization.Away.isLocalizationElem hf (gen_mem_𝒜nat i))
    let Ui : Fin 4 → (Spec (CommRingCat.of B)).Opens := fun i =>
      PrimeSpectrum.basicOpen (bi i)
    have hUi_top : (⨆ i : Fin 4, Ui i) = ⊤ := by
      rw [eq_top_iff]
      intro p _
      rw [TopologicalSpace.Opens.mem_iSup]
      have hpt : (chartToProj 𝒜nat hf hd φ) p ∈ ⨆ i : Fin 4, Proj.basicOpen 𝒜nat (gen i) := by
        rw [iSup_chartOpen]; trivial
      rw [TopologicalSpace.Opens.mem_iSup] at hpt
      obtain ⟨i, hi⟩ := hpt
      refine ⟨i, ?_⟩
      change bi i ∉ p.asIdeal
      intro hmem
      have hfg : (chartToProj 𝒜nat hf hd φ) p ∈ Proj.basicOpen 𝒜nat (f * gen i) := by
        rw [Proj.basicOpen_mul]
        refine ⟨?_, hi⟩
        have hr : (Proj.awayι 𝒜nat f hf hd).opensRange = Proj.basicOpen 𝒜nat f :=
          Proj.opensRange_awayι 𝒜nat f hf hd
        rw [← hr]; exact ⟨Spec.map (CommRingCat.ofHom φ) p, rfl⟩
      let e : HomogeneousLocalization.Away 𝒜nat f :=
        HomogeneousLocalization.Away.isLocalizationElem hf (gen_mem_𝒜nat i)
      obtain ⟨q, hq⟩ : (chartToProj 𝒜nat hf hd φ) p ∈
          ((Proj.awayι 𝒜nat (f * gen i)
            (SetLike.mul_mem_graded hf (gen_mem_𝒜nat i)) (by omega)).opensRange :
            Set (Proj 𝒜nat)) := by
        rwa [Proj.opensRange_awayι]
      have hqp : Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.awayMap 𝒜nat (gen_mem_𝒜nat i) rfl)) q =
          Spec.map (CommRingCat.ofHom φ) p := by
        apply (Proj.awayι 𝒜nat f hf hd).isOpenEmbedding.injective
        change (Spec.map _ ≫ Proj.awayι 𝒜nat f hf hd) q = (chartToProj 𝒜nat hf hd φ) p
        rw [awayMap_comp_awayι hf hd (gen_mem_𝒜nat i) rfl rfl
          (SetLike.mul_mem_graded hf (gen_mem_𝒜nat i)) (by omega), hq]
      have he_mem : e ∈ (Spec.map (CommRingCat.ofHom φ) p).asIdeal := hmem
      rw [← hqp] at he_mem
      have hunit : IsUnit (HomogeneousLocalization.awayMap 𝒜nat (gen_mem_𝒜nat i) rfl e) :=
        away_mul_isUnit_elem hd hf (gen_mem_𝒜nat i)
      have he_mem' :
          HomogeneousLocalization.awayMap 𝒜nat (gen_mem_𝒜nat i) rfl e ∈ q.asIdeal := he_mem
      exact q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem he_mem' hunit)
    let covB := (Spec (CommRingCat.of B)).openCoverOfIsOpenCover Ui hUi_top
    refine covB.hom_ext _ _ fun (i : Fin 4) => ?_
    let Bi := Localization.Away (bi i)
    let locMap : Spec (CommRingCat.of Bi) ⟶ Spec (CommRingCat.of B) :=
      Spec.map (CommRingCat.ofHom (algebraMap B Bi))
    have hrange : Set.range locMap = (Ui i : Set (Spec (CommRingCat.of B))) :=
      PrimeSpectrum.localization_away_comap_range Bi (bi i)
    have : IsOpenImmersion locMap := IsOpenImmersion.of_isLocalization (bi i)
    have hcov_range : Set.range (Ui i).ι = (Ui i : Set (Spec (CommRingCat.of B))) := by simp
    let iso_i : Spec (CommRingCat.of Bi) ⟶ (Ui i).toScheme :=
      IsOpenImmersion.lift (Ui i).ι locMap (by rw [hrange, hcov_range])
    let inv_i : (Ui i).toScheme ⟶ Spec (CommRingCat.of Bi) :=
      IsOpenImmersion.lift locMap (Ui i).ι (by rw [hrange, hcov_range])
    have hinv_iso : inv_i ≫ iso_i = 𝟙 (Ui i).toScheme := by
      apply (cancel_mono (Ui i).ι).mp
      rw [Category.assoc, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac, Category.id_comp]
    have hfac : iso_i ≫ (Ui i).ι = locMap := IsOpenImmersion.lift_fac _ _ _
    suffices hloc : locMap ≫ (Limits.pullback.lift (unitToGm u) (chartToProj 𝒜nat hf hd φ) h ≫
        act) = locMap ≫ chartToProj 𝒜nat hf hd ψ by
      change (Ui i).ι ≫ _ = (Ui i).ι ≫ _
      have := congrArg (inv_i ≫ ·) hloc
      rwa [← hfac, Category.assoc iso_i, ← Category.assoc inv_i, hinv_iso, Category.id_comp,
        Category.assoc iso_i, ← Category.assoc inv_i, hinv_iso, Category.id_comp] at this
    exact act_induced_loc i hd hfA hf u φ ψ h hψ Bi

/-! ### Section 4: The universal fixed locus `F = X^T` and connected component `Y ↪ F` -/

private abbrev FRing : Type := Fin 4 → ℂ
private noncomputable abbrev FScheme : Scheme := Spec (CommRingCat.of FRing)

private noncomputable def evF (i : Fin 4) : FRing →ₐ[ℂ] ℂ :=
  Pi.evalAlgHom ℂ (fun _ => ℂ) i

private noncomputable def idemF (i : Fin 4) : FRing :=
  Pi.single i 1

private lemma isLocalization_evF (i : Fin 4) :
    @IsLocalization.Away FRing _ (idemF i) ℂ _ (evF i).toRingHom.toAlgebra := by
  let : Algebra FRing ℂ := (evF i).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit ((idemF i ^ n) i)
    rw [Pi.pow_apply, idemF, Pi.single_eq_same, one_pow]
    exact isUnit_one
  · intro c
    refine ⟨⟨fun _ => c, ⟨1, ⟨0, pow_zero _⟩⟩⟩, ?_⟩
    change c * 1 = c; exact mul_one c
  · intro f₁ f₂ h
    refine ⟨⟨idemF i, ⟨1, pow_one _⟩⟩, ?_⟩
    ext j
    change idemF i j * f₁ j = idemF i j * f₂ j
    by_cases hji : j = i
    · subst hji; simp only [idemF, Pi.single_eq_same, one_mul]; exact h
    · simp only [idemF, Pi.single_eq_of_ne hji, zero_mul]

private noncomputable def origAway (i : Fin 4) :
    HomogeneousLocalization.Away 𝒜nat (gen i) →ₐ[ℂ] ℂ :=
  (MvPolynomial.aeval (0 : Fin 2 → ℂ)).comp (chartAlgEquiv i).toAlgHom

private lemma origAway_s1 (i : Fin 4) : origAway i (s1 i) = 0 := by
  simp [origAway, chartAlgEquiv_s1]

private lemma origAway_s2 (i : Fin 4) : origAway i (s2 i) = 0 := by
  simp [origAway, chartAlgEquiv_s2]

private lemma origAway_surjective (i : Fin 4) : Function.Surjective (origAway i) :=
  fun c => ⟨algebraMap ℂ _ c, (origAway i).commutes c⟩

private lemma origAway_gen_other {i j : Fin 4} (hij : i ≠ j) :
    origAway i (HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) 1 (gen j)
      (by simpa using gen_mem_𝒜nat j)) = 0 := by
  have hmon : ∀ (a b : ℕ) (h : b ≤ 1 ∧ a + b ≤ 2 * 1),
      (chartExp i 1 a b).1 ≠ 0 ∨ (chartExp i 1 a b).2 ≠ 0 →
      origAway i (HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) 1 (mon 1 a b h)
        (by simpa using mon_mem_𝒜nat 1 a b h)) = 0 := by
    intro a b h hpq
    rw [away_mk_mon, map_mul, map_pow (origAway i), map_pow (origAway i), origAway_s1, origAway_s2]
    rcases hpq with h1 | h2
    · rw [zero_pow h1, zero_mul]
    · rw [zero_pow h2, mul_zero]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (dsimp [gen, x0, x2, x3, x4]; refine hmon _ _ _ ?_; simp [chartExp])

private noncomputable def fOpen (i : Fin 4) : FScheme.Opens :=
  PrimeSpectrum.basicOpen (idemF i)

private noncomputable def ptF (i : Fin 4) : baseSpec ⟶ FScheme :=
  Spec.map (CommRingCat.ofHom (evF i).toRingHom)

private lemma isOpenImmersion_ptF (i : Fin 4) : IsOpenImmersion (ptF i) := by
  let : Algebra FRing ℂ := (evF i).toRingHom.toAlgebra
  have : IsLocalization.Away (idemF i) ℂ := isLocalization_evF i
  exact IsOpenImmersion.of_isLocalization (R := FRing) (S := ℂ) (idemF i)

private lemma isClosedImmersion_ptF (i : Fin 4) : IsClosedImmersion (ptF i) :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (evF i).toRingHom)
    (fun c => ⟨fun _ => c, rfl⟩)

private lemma ptF_range (i : Fin 4) :
    Set.range (ptF i) = (fOpen i : Set FScheme) := by
  let : Algebra FRing ℂ := (evF i).toRingHom.toAlgebra
  have : IsLocalization.Away (idemF i) ℂ := isLocalization_evF i
  exact PrimeSpectrum.localization_away_comap_range ℂ (idemF i)

private lemma fOpen_disjoint {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (fOpen i : Set FScheme)
      (fOpen j : Set FScheme) := by
  rw [Set.disjoint_left]
  intro p hpi hpj
  have hmul : idemF i * idemF j = 0 := by
    ext k; by_cases hk : k = i <;> simp [idemF, hk, hij]
  have hmem : idemF i * idemF j ∈ p.asIdeal := by rw [hmul]; exact p.asIdeal.zero_mem
  rcases p.isPrime.mem_or_mem hmem with h | h
  · exact hpi h
  · exact hpj h

private lemma iSup_fOpen : (⨆ i : Fin 4, fOpen i) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  rw [TopologicalSpace.Opens.mem_iSup]
  by_contra hall
  push Not at hall
  have hsum : (∑ i : Fin 4, idemF i) = 1 := by
    ext k; simp [idemF, Finset.sum_apply, Pi.single_apply]
  have h1 : (1 : FRing) ∈ p.asIdeal := by
    rw [← hsum]
    exact p.asIdeal.sum_mem fun i _ => not_not.mp (hall i)
  exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem h1 isUnit_one)

private noncomputable def fCover : FScheme.OpenCover :=
  FScheme.openCoverOfIsOpenCover (fun i : Fin 4 => fOpen i) iSup_fOpen

private noncomputable def fChartIso (i : Fin 4) : fCover.X i ≅ baseSpec := by
  haveI : IsOpenImmersion (ptF i) := isOpenImmersion_ptF i
  haveI : IsOpenImmersion (fCover.f i) := inferInstanceAs (IsOpenImmersion (fOpen i).ι)
  have hr : Set.range (fCover.f i) = (fOpen i : Set FScheme) := by
    change Set.range (fOpen i).ι = _; simp
  refine
    { hom := IsOpenImmersion.lift (ptF i) (fCover.f i) (by rw [hr, ptF_range])
      inv := IsOpenImmersion.lift (fCover.f i) (ptF i) (by rw [hr, ptF_range])
      hom_inv_id := by
        rw [← cancel_mono (fCover.f i), Category.assoc, IsOpenImmersion.lift_fac,
          IsOpenImmersion.lift_fac, Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono (ptF i), Category.assoc, IsOpenImmersion.lift_fac,
          IsOpenImmersion.lift_fac, Category.id_comp] }

private noncomputable def ptX (i : Fin 4) : baseSpec ⟶ Proj 𝒜nat :=
  chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one (origAway i).toRingHom

private noncomputable def ιF : FScheme ⟶ Proj 𝒜nat :=
  fCover.glueMorphisms (fun i => (fChartIso i).hom ≫ ptX i) (fun i j => by
    by_cases hij : i = j
    · subst hij
      have h1 : Limits.pullback.fst (fCover.f i) (fCover.f i) =
          Limits.pullback.snd (fCover.f i) (fCover.f i) := by
        rw [← cancel_mono (fCover.f i), Limits.pullback.condition]
      rw [h1]
    · have hemp : IsEmpty (Limits.pullback (fCover.f i) (fCover.f j) : Scheme) :=
        ⟨fun p => by
          have hpi : (fCover.f i) (Limits.pullback.fst (fCover.f i) (fCover.f j) p) ∈
              (fOpen i : Set FScheme) :=
            (Limits.pullback.fst (fCover.f i) (fCover.f j) p).2
          have hpj : (fCover.f i) (Limits.pullback.fst (fCover.f i) (fCover.f j) p) ∈
              (fOpen j : Set FScheme) := by
            have hc : (Limits.pullback.fst (fCover.f i) (fCover.f j) ≫ fCover.f i) p =
                (Limits.pullback.snd (fCover.f i) (fCover.f j) ≫ fCover.f j) p := by
              rw [Limits.pullback.condition]
            change (Limits.pullback.fst (fCover.f i) (fCover.f j) ≫ fCover.f i) p ∈ _
            rw [hc]
            exact (Limits.pullback.snd (fCover.f i) (fCover.f j) p).2
          exact Set.disjoint_left.mp (fOpen_disjoint hij) hpi hpj⟩
      have : IsEmpty ↥(Limits.pullback (fCover.f i) (fCover.f j)) := hemp
      exact (isInitialOfIsEmpty (X := Limits.pullback (fCover.f i) (fCover.f j))).hom_ext _ _)

private lemma ptF_comp_ιF (i : Fin 4) : ptF i ≫ ιF = ptX i := by
  have : IsOpenImmersion (fCover.f i) := inferInstanceAs (IsOpenImmersion (fOpen i).ι)
  have hfac : ptF i = (fChartIso i).inv ≫ fCover.f i := (IsOpenImmersion.lift_fac _ _ _).symm
  rw [hfac, Category.assoc, ιF, fCover.ι_glueMorphisms _ _ i, Iso.inv_hom_id_assoc]

private lemma ptX_mem_chart_iff (i j : Fin 4) (x : baseSpec) :
    ptX i x ∈ Proj.basicOpen 𝒜nat (gen j) ↔ i = j := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hij
    have hfg : ptX i x ∈ Proj.basicOpen 𝒜nat (gen i * gen j) := by
      rw [Proj.basicOpen_mul]
      refine ⟨?_, h⟩
      rw [← Proj.opensRange_awayι 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one]
      exact ⟨Spec.map (CommRingCat.ofHom (origAway i).toRingHom) x, rfl⟩
    obtain ⟨q, hq⟩ : ptX i x ∈ ((Proj.awayι 𝒜nat (gen i * gen j)
        (SetLike.mul_mem_graded (gen_mem_𝒜nat i) (gen_mem_𝒜nat j)) (by omega)).opensRange :
        Set (Proj 𝒜nat)) := by
      rwa [Proj.opensRange_awayι]
    let e : HomogeneousLocalization.Away 𝒜nat (gen i) :=
      HomogeneousLocalization.Away.isLocalizationElem (gen_mem_𝒜nat i) (gen_mem_𝒜nat j)
    have he0 : origAway i e = 0 := by
      have he_eq : e = HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) 1 (gen j)
          (by simpa using gen_mem_𝒜nat j) := by
        apply HomogeneousLocalization.val_injective
        simp [e, HomogeneousLocalization.Away.isLocalizationElem,
          HomogeneousLocalization.Away.val_mk]
      rw [he_eq]; exact origAway_gen_other hij
    have hqp : Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.awayMap 𝒜nat (gen_mem_𝒜nat j) rfl)) q =
        Spec.map (CommRingCat.ofHom (origAway i).toRingHom) x := by
      apply (Proj.awayι 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one).isOpenEmbedding.injective
      change (Spec.map _ ≫ Proj.awayι 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one) q = ptX i x
      rw [awayMap_comp_awayι (gen_mem_𝒜nat i) zero_lt_one (gen_mem_𝒜nat j) rfl rfl
        (SetLike.mul_mem_graded (gen_mem_𝒜nat i) (gen_mem_𝒜nat j)) (by omega), hq]
    have hmem : e ∈ (Spec.map (CommRingCat.ofHom (origAway i).toRingHom) x).asIdeal := by
      change origAway i e ∈ x.asIdeal
      rw [he0]; exact x.asIdeal.zero_mem
    rw [← hqp] at hmem
    exact q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem hmem
      (away_mul_isUnit_elem zero_lt_one (gen_mem_𝒜nat i) (gen_mem_𝒜nat j)))
  · subst h
    rw [← Proj.opensRange_awayι 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one]
    exact ⟨Spec.map (CommRingCat.ofHom (origAway i).toRingHom) x, rfl⟩

private lemma ιF_preimage_chart (j : Fin 4) :
    ιF ⁻¹ᵁ Proj.basicOpen 𝒜nat (gen j) = fOpen j := by
  ext p
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, p ∈ fOpen i := by
    have : p ∈ ⨆ i : Fin 4, fOpen i := by rw [iSup_fOpen]; trivial
    rwa [TopologicalSpace.Opens.mem_iSup] at this
  have hpt : ∃ x : baseSpec, ptF i x = p := by
    rw [← Set.mem_range, ptF_range]; exact hi
  obtain ⟨x, rfl⟩ := hpt
  change (ptF i ≫ ιF) x ∈ Proj.basicOpen 𝒜nat (gen j) ↔ _
  rw [ptF_comp_ιF, ptX_mem_chart_iff]
  refine ⟨fun h => h ▸ hi, fun hj => ?_⟩
  by_contra hij
  exact Set.disjoint_left.mp (fOpen_disjoint hij) hi hj

private lemma isClosedImmersion_ιF : IsClosedImmersion ιF := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun i : Fin 4 => Proj.basicOpen 𝒜nat (gen i)) iSup_chartOpen fun i => ?_
  have hpre := ιF_preimage_chart i
  let eSrc : (ιF ⁻¹ᵁ Proj.basicOpen 𝒜nat (gen i)).toScheme ≅ baseSpec :=
    FScheme.isoOfEq hpre ≪≫ fChartIso i
  let eTgt : (Proj.basicOpen 𝒜nat (gen i)).toScheme ≅
      Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜nat (gen i))) :=
    Proj.basicOpenIsoSpec 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one
  have : IsOpenImmersion (ptF i) := isOpenImmersion_ptF i
  have heSrc : eSrc.hom ≫ ptF i = (ιF ⁻¹ᵁ Proj.basicOpen 𝒜nat (gen i)).ι := by
    have h1 : (fChartIso i).hom ≫ ptF i = (fOpen i).ι := IsOpenImmersion.lift_fac _ _ _
    calc eSrc.hom ≫ ptF i
        = FScheme.homOfLE (le_of_eq hpre) ≫ ((fChartIso i).hom ≫ ptF i) := Category.assoc _ _ _
      _ = FScheme.homOfLE (le_of_eq hpre) ≫ (fOpen i).ι := congrArg _ h1
      _ = (ιF ⁻¹ᵁ Proj.basicOpen 𝒜nat (gen i)).ι := FScheme.homOfLE_ι (le_of_eq hpre)
  let gMid : baseSpec ⟶ (Proj.basicOpen 𝒜nat (gen i)).toScheme :=
    Spec.map (CommRingCat.ofHom (origAway i).toRingHom) ≫ eTgt.inv
  have hgMid : gMid ≫ (Proj.basicOpen 𝒜nat (gen i)).ι = ptX i := Category.assoc _ _ _
  have hres : ιF ∣_ Proj.basicOpen 𝒜nat (gen i) = eSrc.hom ≫ gMid := by
    apply (cancel_mono (Proj.basicOpen 𝒜nat (gen i)).ι).mp
    rw [morphismRestrict_ι, Category.assoc, hgMid, ← ptF_comp_ιF i, ← Category.assoc, heSrc]
  rw [hres]
  have hc : IsClosedImmersion (Spec.map (CommRingCat.ofHom (origAway i).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ (origAway_surjective i)
  have hm : IsClosedImmersion gMid := @IsClosedImmersion.comp _ _ _ _ eTgt.inv hc inferInstance
  exact @IsClosedImmersion.comp _ _ _ eSrc.hom gMid inferInstance hm

private lemma origAway_mk_invariant (i : Fin 4) {B : Type} [CommRing B] [Algebra ℂ B] (u : Bˣ)
    (k : ℕ) (m : ℤ) (g : R) (hgm : g ∈ 𝒜 (k, m)) (hg : g ∈ 𝒜nat (k • 1)) :
    ((algebraMap ℂ B).comp (origAway i).toRingHom)
        (HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) k g hg) =
      ((u ^ (m - (k : ℤ) * genWt i) : Bˣ) : B) *
        ((algebraMap ℂ B).comp (origAway i).toRingHom)
          (HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) k g hg) := by
  have hg_sum : HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) k g hg =
      ∑ e ∈ g.1.support.attach, (g.1.coeff e.1) •
        (s1 i ^ (chartExp i k (e.1 1) (e.1 2)).1 *
         s2 i ^ (chartExp i k (e.1 1) (e.1 2)).2) := by
    apply HomogeneousLocalization.val_injective
    rw [hloc_val_sum, HomogeneousLocalization.Away.val_mk]
    have hg_eq : g = ∑ e ∈ g.1.support.attach,
        (g.1.coeff e.1) • mon k (e.1 1) (e.1 2) (by
          have hk : e.1 0 = k := (Prod.mk.inj (hgm e.1 e.2)).1
          have hv := g.2 e.1 e.2; dsimp [Valid] at hv; omega) := by
      conv_lhs => rw [r_eq_sum g]
      refine Finset.sum_congr rfl fun e _ => ?_
      congr 1; exact mon_ext (Prod.mk.inj (hgm e.1 e.2)).1 rfl rfl
    conv_lhs => rw [hg_eq]
    have hsum_mk : ∀ (t : Finset {e // e ∈ g.1.support}) (f : {e // e ∈ g.1.support} → R),
        Localization.mk (∑ x ∈ t, f x) (⟨gen i ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (gen i)) =
          ∑ x ∈ t, Localization.mk (f x) (⟨gen i ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (gen i)) := by
      intro t f
      induction t using Finset.induction_on with
      | empty => simp [Localization.mk_zero]
      | insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih, Localization.add_mk_self]
    rw [hsum_mk]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← away_mk_mon i k (e.1 1) (e.1 2), away_smul_mk, HomogeneousLocalization.Away.val_mk]
  rw [hg_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  set p := (chartExp i k (e.1 1) (e.1 2)).1
  set q := (chartExp i k (e.1 1) (e.1 2)).2
  by_cases hpq : p = 0 ∧ q = 0
  · have hbp := Prod.mk.inj (hgm e.1 e.2)
    have hm : -2 * (e.1 1 : ℤ) + (e.1 2 : ℤ) + (k : ℤ) = m := by
      have := hbp.2; dsimp [zdeg] at this; omega
    have hv : e.1 2 ≤ k ∧ e.1 1 + e.1 2 ≤ 2 * k := by
      have := g.2 e.1 e.2; dsimp [Valid] at this; omega
    have hwt := chart_wt_identity i hv
    have hexp : m - (k : ℤ) * genWt i = 0 := by
      change (p : ℤ) * wt1 i + (q : ℤ) * wt2 i = _ at hwt
      rw [hpq.1, hpq.2] at hwt; simp only [Nat.cast_zero, zero_mul, add_zero] at hwt; omega
    rw [hexp, zpow_zero, Units.val_one, one_mul]
  · have hzero : origAway i (s1 i ^ p * s2 i ^ q) = 0 := by
      rw [map_mul, map_pow (origAway i), map_pow (origAway i), origAway_s1, origAway_s2]
      by_cases hp : p = 0
      · have hq : q ≠ 0 := fun hq => hpq ⟨hp, hq⟩
        rw [zero_pow hq, mul_zero]
      · rw [zero_pow hp, zero_mul]
    change algebraMap ℂ B (origAway i (_ • _)) = _ * algebraMap ℂ B (origAway i (_ • _))
    rw [map_smul, hzero, smul_zero, map_zero, mul_zero]

private lemma fixed_inv_affine {Z W : Scheme} (u : Z ⟶ FScheme)
    (p₁ : W ⟶ gmScheme) (p₂ : W ⟶ Z)
    (h : p₁ ≫ gmToBase = ((p₂ ≫ u) ≫ ιF) ≫ projToBase 𝒜nat)
    (i : Fin 4) (B : Type) [CommRing B] (gW : Spec (CommRingCat.of B) ⟶ W)
    (toBase : Spec (CommRingCat.of B) ⟶ baseSpec)
    (hfacB : toBase ≫ ptF i = gW ≫ p₂ ≫ u) :
    gW ≫ Limits.pullback.lift p₁ ((p₂ ≫ u) ≫ ιF) h ≫ act = gW ≫ (p₂ ≫ u) ≫ ιF := by
  obtain ⟨α, hα⟩ := Spec.map_surjective (gW ≫ p₁)
  let : Algebra ℂ B := (α.hom.comp (algebraMap ℂ (LaurentPolynomial ℂ))).toAlgebra
  let uB : Bˣ := Units.map α.hom.toMonoidHom (laurUnit 1)
  have hgWp₁ : gW ≫ p₁ = unitToGm uB := by
    refine hα.symm.trans ?_
    change Spec.map α = Spec.map (CommRingCat.ofHom (unitAlgHom uB).toRingHom)
    apply congrArg Spec.map; apply CommRingCat.hom_ext; refine RingHom.ext fun x => ?_
    let αAlg : LaurentPolynomial ℂ →ₐ[ℂ] B := { α.hom with commutes' := fun _ => rfl }
    have halg : αAlg = unitAlgHom uB :=
      AddMonoidAlgebra.algHom_ext (fun w => by
        change α.hom (LaurentPolynomial.T w) = unitAlgHom uB (LaurentPolynomial.T w)
        rw [unitAlgHom_T, ← map_zpow]
        change α.hom (LaurentPolynomial.T w) = α.hom (laurUnit 1 ^ w).val
        exact congrArg α.hom (laurUnit_one_zpow w).symm)
      (AlgHom.ext fun c => (αAlg.commutes c).trans ((unitAlgHom uB).commutes c).symm)
    exact AlgHom.congr_fun halg x
  obtain ⟨β, hβ⟩ := Spec.map_surjective toBase
  let φB : HomogeneousLocalization.Away 𝒜nat (gen i) →+* B := β.hom.comp (origAway i).toRingHom
  have hβ_eq : gW ≫ p₂ ≫ u ≫ ιF =
      chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one φB := by
    calc gW ≫ p₂ ≫ u ≫ ιF = (gW ≫ p₂ ≫ u) ≫ ιF := by simp only [Category.assoc]
      _ = (toBase ≫ ptF i) ≫ ιF := by rw [hfacB]
      _ = toBase ≫ ptX i := by rw [Category.assoc, ptF_comp_ιF]
      _ = Spec.map β ≫ Spec.map (CommRingCat.ofHom (origAway i).toRingHom) ≫
            Proj.awayι 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one := by rw [hβ]; rfl
      _ = _ := by rw [← Category.assoc, ← Spec.map_comp]; rfl
  have hcommB : unitToGm uB ≫ gmToBase =
      chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one φB ≫ projToBase 𝒜nat := by
    rw [← hgWp₁, ← hβ_eq]; simp only [Category.assoc] at h ⊢; rw [h]
  have hβ_alg : β.hom = algebraMap ℂ B := by
    ext c
    have hc := chartToProj_algMap (gen_mem_𝒜nat i) zero_lt_one uB φB hcommB c
    have ho : (origAway i).toRingHom (awayC (gen i) c) = c := (origAway i).commutes c
    rwa [RingHom.comp_apply, ho] at hc
  have hψB : ∀ (k : ℕ) (m : ℤ) (g : R), g ∈ 𝒜 (k • 1, m) → ∀ (hg : g ∈ 𝒜nat (k • 1)),
      φB (HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) k g hg) =
        ((uB ^ (m - (k : ℤ) * genWt i) : Bˣ) : B) *
          φB (HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) k g hg) := by
    intro k m g hgm hg
    dsimp only [φB]; rw [hβ_alg]
    exact origAway_mk_invariant i uB k m g (by simpa using hgm) hg
  have hactB := act_induced.2 1 zero_lt_one (genWt i) (gen i) (gen_mem_𝒜 i) (gen_mem_𝒜nat i)
    B uB φB φB hcommB hψB
  have hlift_eq := gx_lift_comp gW h hcommB hgWp₁
    ((congrArg (gW ≫ ·) (Category.assoc p₂ u ιF)).trans hβ_eq)
  have h1 : (gW ≫ Limits.pullback.lift p₁ ((p₂ ≫ u) ≫ ιF) h) ≫ act = gW ≫ p₂ ≫ u ≫ ιF :=
    (congrArg (· ≫ act) hlift_eq).trans (hactB.trans hβ_eq.symm)
  exact (Category.assoc _ _ _).symm.trans (h1.trans (by simp only [Category.assoc]))

private lemma isFixedLocus_ιF_mpr {Z : Scheme} (u : Z ⟶ FScheme) :
    IsGmInvariant 𝒜nat act (u ≫ ιF) := by
  intro W p₁ p₂ h
  let Wi : Fin 4 → W.Opens := fun i => (p₂ ≫ u) ⁻¹ᵁ fOpen i
  have hWi_top : (⨆ i : Fin 4, Wi i) = ⊤ := by
    rw [eq_top_iff]; intro w _; rw [TopologicalSpace.Opens.mem_iSup]
    have : (p₂ ≫ u) w ∈ ⨆ i : Fin 4, fOpen i := by rw [iSup_fOpen]; trivial
    rwa [TopologicalSpace.Opens.mem_iSup] at this
  let covW := W.openCoverOfIsOpenCover Wi hWi_top
  refine covW.hom_ext _ _ fun (i : Fin 4) => ?_
  let ac := (covW.X i).affineCover
  refine ac.hom_ext _ _ fun a => ?_
  have : IsAffine (ac.X a) := inferInstanceAs (IsAffine (Spec _))
  let B : Type := Γ(ac.X a, ⊤)
  let eW : Spec (CommRingCat.of B) ≅ ac.X a := (ac.X a).isoSpec.symm
  rw [← cancel_epi eW.hom]
  have : IsOpenImmersion (ptF i) := isOpenImmersion_ptF i
  have h' : p₁ ≫ gmToBase = ((p₂ ≫ u) ≫ ιF) ≫ projToBase 𝒜nat := by
    simpa only [Category.assoc] using h
  let toBase : Spec (CommRingCat.of B) ⟶ baseSpec :=
    IsOpenImmersion.lift (ptF i) ((eW.hom ≫ ac.f a ≫ covW.f i) ≫ p₂ ≫ u) (by
      rw [ptF_range]; rintro _ ⟨y, rfl⟩; exact (ac.f a (eW.hom y)).2)
  have hdone := fixed_inv_affine u p₁ p₂ h' i B (eW.hom ≫ ac.f a ≫ covW.f i) toBase
    (IsOpenImmersion.lift_fac _ _ _)
  have hlift : Limits.pullback.lift p₁ (p₂ ≫ u ≫ ιF) h =
      Limits.pullback.lift p₁ ((p₂ ≫ u) ≫ ιF) h' :=
    Limits.pullback.hom_ext (by simp) (by simp only [Limits.pullback.lift_snd, Category.assoc])
  rw [← Category.assoc, hlift]
  simpa only [Category.assoc] using hdone

private lemma isFixedLocus_ιF : IsFixedLocus 𝒜nat act ιF := by
  have hclosed : IsClosedImmersion ιF := isClosedImmersion_ιF
  refine ⟨hclosed, fun Z z => ⟨fun hinv => ?_, fun ⟨u, hu, _⟩ => ?_⟩⟩
  · have huniq : ∀ u₁ u₂ : Z ⟶ FScheme, u₁ ≫ ιF = z → u₂ ≫ ιF = z → u₁ = u₂ :=
      fun u₁ u₂ h₁ h₂ => (cancel_mono ιF).mp (h₁.trans h₂.symm)
    have hlocal : ∀ (i : Fin 4) (B : Type) [CommRing B]
        (v : Spec (CommRingCat.of B) ⟶ Z)
        (φ : HomogeneousLocalization.Away 𝒜nat (gen i) →+* B),
        v ≫ z = chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one φ →
        ∃ uB : Spec (CommRingCat.of B) ⟶ FScheme, uB ≫ ιF = v ≫ z := by
      intro i B _ v φ hv
      let : Algebra ℂ B :=
        (φ.comp (algebraMap ℂ (HomogeneousLocalization.Away 𝒜nat (gen i)))).toAlgebra
      let LB := LaurentPolynomial ℂ ⊗[ℂ] B
      let u : LBˣ := Units.map Algebra.TensorProduct.includeLeftRingHom.toMonoidHom (laurUnit 1)
      let incB : B →+* LB := Algebra.TensorProduct.includeRight.toRingHom
      let φL : HomogeneousLocalization.Away 𝒜nat (gen i) →+* LB := incB.comp φ
      let φAlg : HomogeneousLocalization.Away 𝒜nat (gen i) →ₐ[ℂ] B :=
        { φ with commutes' := fun _ => rfl }
      let ψAlg : HomogeneousLocalization.Away 𝒜nat (gen i) →ₐ[ℂ] LB :=
        (Algebra.TensorProduct.map (AlgHom.id ℂ (LaurentPolynomial ℂ)) φAlg).comp (coactAway i)
      let p₂ : Spec (CommRingCat.of LB) ⟶ Z := Spec.map (CommRingCat.ofHom incB) ≫ v
      have hp₂z : p₂ ≫ z = chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one φL := by
        dsimp [p₂, φL]
        rw [Category.assoc, hv, chartToProj_eq_awayι, chartToProj_eq_awayι,
          ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hcomm : unitToGm u ≫ gmToBase = (p₂ ≫ z) ≫ projToBase 𝒜nat := by
        rw [hp₂z, unitToGm_comp_gmToBase, chartToProj_eq_awayι, Category.assoc, awayι_projToBase]
        change Spec.map (CommRingCat.ofHom (algebraMap ℂ LB)) =
          Spec.map (CommRingCat.ofHom φL) ≫ Spec.map (CommRingCat.ofHom _)
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        apply congrArg Spec.map; ext c
        exact (Algebra.TensorProduct.includeRight.commutes c).symm
      have hcomm' : unitToGm u ≫ gmToBase =
          chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one φL ≫ projToBase 𝒜nat := by
        rw [← hp₂z, hcomm]
      have hψL : ∀ (k : ℕ) (m : ℤ) (g : R), g ∈ 𝒜 (k • 1, m) → ∀ (hg : g ∈ 𝒜nat (k • 1)),
          ψAlg.toRingHom (HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) k g hg) =
            ((u ^ (m - (k : ℤ) * genWt i) : LBˣ) : LB) *
              φL (HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat i) k g hg) := by
        intro k m g hgm hg
        have hgm' : g ∈ 𝒜 (k, m) := by simpa using hgm
        have hu : ((u ^ (m - (k : ℤ) * genWt i) : LBˣ) : LB) =
            LaurentPolynomial.T (m - (k : ℤ) * genWt i) ⊗ₜ[ℂ] (1 : B) := by
          rw [← map_zpow]
          change (laurUnit 1 ^ (m - (k : ℤ) * genWt i)).val ⊗ₜ[ℂ] (1 : B) = _
          congr 1
          exact laurUnit_one_zpow _
        dsimp [ψAlg, φL, incB, φAlg]
        rw [coactAway_mk i k m g hgm' hg, hu, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rfl
      have hact1 := act_induced.2 1 zero_lt_one (genWt i) (gen i) (gen_mem_𝒜 i) (gen_mem_𝒜nat i)
        LB u φL ψAlg.toRingHom hcomm' hψL
      have hact2 := hinv (Spec (CommRingCat.of LB)) (unitToGm u) p₂ hcomm
      have hlift_eq : Limits.pullback.lift (unitToGm u) (p₂ ≫ z) hcomm =
          Limits.pullback.lift (unitToGm u)
            (chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one φL) hcomm' := by
        apply Limits.pullback.hom_ext <;> simp [hp₂z]
      rw [hlift_eq, hact1, hp₂z] at hact2
      have hspec : Spec.map (CommRingCat.ofHom ψAlg.toRingHom) =
          Spec.map (CommRingCat.ofHom φL) :=
        (cancel_mono (Proj.awayι 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one)).mp hact2
      have hring : ψAlg.toRingHom = φL := by
        have h0 := Spec.map_injective hspec
        ext x
        exact congrArg
          (fun α : CommRingCat.of (HomogeneousLocalization.Away 𝒜nat (gen i)) ⟶
            CommRingCat.of LB => α.hom x) h0
      have hkill : ∀ (w : ℤ) (b : B), w ≠ 0 →
          LaurentPolynomial.T w ⊗ₜ[ℂ] b = (1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ] b → b = 0 := by
        intro w b hw htb
        let lcoeff : LaurentPolynomial ℂ →ₗ[ℂ] ℂ :=
          { toFun := fun p => p.coeff w
            map_add' := fun p q => Finsupp.add_apply p.coeff q.coeff w
            map_smul' := fun c p => Finsupp.smul_apply c p.coeff w }
        have hl :=
          congrArg ((TensorProduct.lid ℂ B).toLinearMap ∘ₗ LinearMap.rTensor B lcoeff) htb
        have h1 : lcoeff (LaurentPolynomial.T w) = 1 := by
          change (LaurentPolynomial.T w : LaurentPolynomial ℂ).coeff w = 1
          rw [LaurentPolynomial.T_apply, if_pos rfl]
        have h0 : lcoeff 1 = 0 := by
          change (LaurentPolynomial.C (1 : ℂ)).coeff w = 0
          rw [LaurentPolynomial.C_apply, if_neg hw]
        simpa [h1, h0] using hl
      have hs1_0 : φ (s1 i) = 0 := by
        have hs := congrArg (fun α : _ →+* LB => α (s1 i)) hring
        change ψAlg (s1 i) = (1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ] φ (s1 i) at hs
        dsimp [ψAlg] at hs
        rw [coactAway_s1, Algebra.TensorProduct.map_tmul] at hs
        exact hkill (wt1 i) (φ (s1 i)) (wt1_ne_zero i) hs
      have hs2_0 : φ (s2 i) = 0 := by
        have hs := congrArg (fun α : _ →+* LB => α (s2 i)) hring
        change ψAlg (s2 i) = (1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ] φ (s2 i) at hs
        dsimp [ψAlg] at hs
        rw [coactAway_s2, Algebra.TensorProduct.map_tmul] at hs
        exact hkill (wt2 i) (φ (s2 i)) (wt2_ne_zero i) hs
      have hφ_eq : φ = (algebraMap ℂ B).comp (origAway i).toRingHom := by
        refine away_hom_ext i _ _ (fun c => ?_) ?_ ?_
        · change φ (awayC (gen i) c) = algebraMap ℂ B (origAway i (algebraMap ℂ _ c))
          rw [(origAway i).commutes c]; rfl
        · change φ (s1 i) = algebraMap ℂ B (origAway i (s1 i))
          rw [hs1_0, origAway_s1, map_zero]
        · change φ (s2 i) = algebraMap ℂ B (origAway i (s2 i))
          rw [hs2_0, origAway_s2, map_zero]
      let toB : Spec (CommRingCat.of B) ⟶ baseSpec :=
        Spec.map (CommRingCat.ofHom (algebraMap ℂ B))
      refine ⟨toB ≫ ptF i, (Category.assoc toB (ptF i) ιF).trans ?_⟩
      rw [ptF_comp_ιF, hv, hφ_eq]
      refine (Category.assoc toB _ _).symm.trans ?_
      change (Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) ≫
          Spec.map (CommRingCat.ofHom (origAway i).toRingHom)) ≫ _ = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    let Zi : Fin 4 → Z.Opens := fun i => z ⁻¹ᵁ Proj.basicOpen 𝒜nat (gen i)
    have hZi_top : (⨆ i : Fin 4, Zi i) = ⊤ := by
      rw [eq_top_iff]; intro x _; rw [TopologicalSpace.Opens.mem_iSup]
      have : z x ∈ ⨆ i : Fin 4, Proj.basicOpen 𝒜nat (gen i) := by rw [iSup_chartOpen]; trivial
      rwa [TopologicalSpace.Opens.mem_iSup] at this
    let covZ := Z.openCoverOfIsOpenCover Zi hZi_top
    have hu_i : ∀ i : Fin 4, ∃ ui : covZ.X i ⟶ FScheme, ui ≫ ιF = covZ.f i ≫ z := by
      intro i
      let ac := (covZ.X i).affineCover
      have hu_a : ∀ a : ac.I₀, ∃ ua : ac.X a ⟶ FScheme, ua ≫ ιF = ac.f a ≫ covZ.f i ≫ z := by
        intro a
        have : IsAffine (ac.X a) := inferInstanceAs (IsAffine (Spec _))
        let Ba : Type := Γ(ac.X a, ⊤)
        let eA : Spec (CommRingCat.of Ba) ≅ ac.X a := (ac.X a).isoSpec.symm
        let toSpec : Spec (CommRingCat.of Ba) ⟶
            Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜nat (gen i))) :=
          IsOpenImmersion.lift (Proj.awayι 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one)
            (eA.hom ≫ ac.f a ≫ covZ.f i ≫ z) (by
              have hopen : Set.range (Proj.awayι 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one) =
                  (Proj.basicOpen 𝒜nat (gen i) : Set (Proj 𝒜nat)) :=
                congrArg (fun V : (Proj 𝒜nat).Opens => (V : Set (Proj 𝒜nat)))
                  (Proj.opensRange_awayι 𝒜nat (gen i) (gen_mem_𝒜nat i) zero_lt_one)
              rw [hopen]
              rintro _ ⟨y, rfl⟩
              exact (ac.f a (eA.hom y)).2)
        obtain ⟨φ, hφ⟩ := Spec.map_surjective toSpec
        have hv_eq : (eA.hom ≫ ac.f a ≫ covZ.f i) ≫ z =
            chartToProj 𝒜nat (gen_mem_𝒜nat i) zero_lt_one φ.hom := by
          rw [chartToProj_eq_awayι]
          have hφ' : Spec.map (CommRingCat.ofHom φ.hom) = toSpec := hφ
          rw [hφ', IsOpenImmersion.lift_fac, Category.assoc, Category.assoc]
        obtain ⟨uB, huB⟩ := hlocal i Ba (eA.hom ≫ ac.f a ≫ covZ.f i) φ.hom hv_eq
        refine ⟨eA.inv ≫ uB, ?_⟩
        rw [Category.assoc, huB, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
      have hgl_a : ∀ a₁ a₂ : ac.I₀,
          Limits.pullback.fst (ac.f a₁) (ac.f a₂) ≫ (hu_a a₁).choose =
            Limits.pullback.snd (ac.f a₁) (ac.f a₂) ≫ (hu_a a₂).choose := fun a₁ a₂ => by
        rw [← cancel_mono ιF, Category.assoc, Category.assoc,
          (hu_a a₁).choose_spec, (hu_a a₂).choose_spec,
          Limits.pullback.condition_assoc]
      refine ⟨ac.glueMorphisms (fun a => (hu_a a).choose) hgl_a, ac.hom_ext _ _ fun a => ?_⟩
      rw [← Category.assoc, ac.ι_glueMorphisms (fun a => (hu_a a).choose) hgl_a a,
        (hu_a a).choose_spec]
    let u : Z ⟶ FScheme := covZ.glueMorphisms (fun i => (hu_i i).choose) (fun i j => by
      rw [← cancel_mono ιF, Category.assoc, Category.assoc,
        (hu_i i).choose_spec, (hu_i j).choose_spec, ← Category.assoc, ← Category.assoc,
        Limits.pullback.condition])
    have hu : u ≫ ιF = z := by
      refine covZ.hom_ext _ _ fun (i : Fin 4) => ?_
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ιF) (covZ.ι_glueMorphisms _ _ i)).trans (hu_i i).choose_spec)
    exact ⟨u, hu, fun u' hu' => huniq u' u hu' hu⟩
  · subst hu; exact isFixedLocus_ιF_mpr u

private lemma y_connected_component :
    IsConnectedComponentSubscheme (Proj.map qNat qNat_irrelevant) ιF := by
  refine ⟨connectedSpace_Y, projToBase 𝒮nat ≫ ptF 3, ?_, ?_, ?_⟩
  · have hX_eq : qNat (gen 3) = Polynomial.X := qAlg_x4
    have hι : IsIso (Proj.basicOpen 𝒮nat (qNat (gen 3))).ι := by
      have htop : Proj.basicOpen 𝒮nat (qNat (gen 3)) = ⊤ := hX_eq ▸ yBasicOpen_eq_top
      have hfac : (Proj.basicOpen 𝒮nat (qNat (gen 3))).ι =
          (Proj 𝒮nat).homOfLE (le_of_eq htop) ≫ (Proj 𝒮nat).topIso.hom := by simp
      have : IsIso ((Proj 𝒮nat).homOfLE (le_of_eq htop)) := by
        have : (Proj 𝒮nat).homOfLE (le_of_eq htop) = ((Proj 𝒮nat).isoOfEq htop).hom := rfl
        rw [this]; infer_instance
      rw [hfac]; exact IsIso.comp_isIso
    have haway : IsIso (Proj.awayι 𝒮nat (qNat (gen 3))
        (qNat.map_mem (gen_mem_𝒜nat 3)) zero_lt_one) := IsIso.comp_isIso
    rw [← cancel_epi (Proj.awayι 𝒮nat (qNat (gen 3))
      (qNat.map_mem (gen_mem_𝒜nat 3)) zero_lt_one)]
    rw [Proj.awayι_comp_map qNat qNat_irrelevant zero_lt_one (gen 3) (gen_mem_𝒜nat 3)]
    have hlhs : Proj.awayι 𝒮nat (qNat (gen 3)) (qNat.map_mem (gen_mem_𝒜nat 3)) zero_lt_one ≫
        (projToBase 𝒮nat ≫ ptF 3) ≫ ιF =
        (Proj.awayι 𝒮nat (qNat (gen 3)) (qNat.map_mem (gen_mem_𝒜nat 3)) zero_lt_one ≫
          projToBase 𝒮nat) ≫ (ptF 3 ≫ ιF) := by simp only [Category.assoc]
    rw [hlhs, awayι_projToBase, ptF_comp_ιF, ptX, chartToProj_eq_awayι]
    let αS := (HomogeneousLocalization.fromZeroRingHom 𝒮nat
      (Submonoid.powers (qNat (gen 3)))).comp (algebraMap ℂ (𝒮nat 0))
    change Spec.map (CommRingCat.ofHom αS) ≫
        (Spec.map (CommRingCat.ofHom (origAway 3).toRingHom) ≫ _) = _
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    congr 2
    refine away_hom_ext 3 _ _ ?_ ?_ ?_
    · intro c
      change αS (origAway 3 (algebraMap ℂ _ c)) = _
      rw [(origAway 3).commutes]
      apply HomogeneousLocalization.val_injective
      have hmk : awayC (gen 3) c =
          HomogeneousLocalization.Away.mk 𝒜nat (gen_mem_𝒜nat 3) 0 (algebraMap ℂ R c) (by
            rw [Algebra.algebraMap_eq_smul_one]
            simpa using Submodule.smul_mem _ c (SetLike.one_mem_graded 𝒜nat)) := by
        apply HomogeneousLocalization.val_injective; rfl
      rw [hmk, HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]
      change Localization.mk (Polynomial.C c) (1 : Submonoid.powers (qNat (gen 3))) =
        Localization.mk (qAlg (algebraMap ℂ R c))
          (⟨qNat (gen 3) ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers (qNat (gen 3)))
      rw [qAlg.commutes]; rfl
    · change αS (origAway 3 (s1 3)) = _
      rw [origAway_s1, map_zero]
      apply HomogeneousLocalization.val_injective
      dsimp [s1]
      rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]
      change Localization.mk 0 (1 : Submonoid.powers (qNat (gen 3))) =
        Localization.mk (qAlg x2)
          (⟨qNat (gen 3) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (qNat (gen 3)))
      rw [qAlg_x2, Localization.mk_zero, Localization.mk_zero]
    · change αS (origAway 3 (s2 3)) = _
      rw [origAway_s2, map_zero]
      apply HomogeneousLocalization.val_injective
      dsimp [s2]
      rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]
      change Localization.mk 0 (1 : Submonoid.powers (qNat (gen 3))) =
        Localization.mk (qAlg x3)
          (⟨qNat (gen 3) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (qNat (gen 3)))
      rw [qAlg_x3, Localization.mk_zero, Localization.mk_zero]
  · have : IsIso (projToBase 𝒮nat) := isIso_projToBase_Y
    have : IsOpenImmersion (ptF 3) := isOpenImmersion_ptF 3
    infer_instance
  · have : IsIso (projToBase 𝒮nat) := isIso_projToBase_Y
    have : IsClosedImmersion (ptF 3) := isClosedImmersion_ptF 3
    infer_instance

/-! ### Section 5: The flow-in ring `R ⊗_{R⁺} S ≃+* R ⧸ (x₀, x₃)` and its `ℕ`-grading `𝒱` -/

private def Surv (e : Fin 3 →₀ ℕ) : Prop :=
  e 1 + e 2 = 2 * e 0 ∨ (1 ≤ e 0 ∧ e 1 = 2 * e 0 - 1 ∧ e 2 = 0)

private lemma not_surv_mon_mem_span {n a b : ℕ} (hv : b ≤ n ∧ a + b ≤ 2 * n)
    (hns : ¬ Surv (exp3 n a b)) : mon n a b hv ∈ Ideal.span ({x0, x3} : Set R) := by
  dsimp [Surv, exp3] at hns
  have hx0 : x0 ∈ Ideal.span ({x0, x3} : Set R) := Ideal.subset_span (by simp)
  have hx3 : x3 ∈ Ideal.span ({x0, x3} : Set R) := Ideal.subset_span (by simp)
  by_cases hb : 1 ≤ b
  · have heq : mon n a b hv = x3 * mon (n - 1) a (b - 1) (by omega) := by
      dsimp [x3]; rw [mon_mul]; exact mon_ext (by omega) (by omega) (by omega)
    rw [heq]; exact Ideal.mul_mem_right _ _ hx3
  · have heq : mon n a b hv = x0 * mon (n - 1) a 0 (by omega) := by
      dsimp [x0]; rw [mon_mul]; exact mon_ext (by omega) (by omega) (by omega)
    rw [heq]; exact Ideal.mul_mem_right _ _ hx0

private noncomputable def flowIdeal : Ideal R := Ideal.span ({x0, x3} : Set R)

private lemma mem_flowIdeal_iff (r : R) :
    r ∈ flowIdeal ↔ ∀ e ∈ r.1.support, ¬ Surv e := by
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
    · intro g hg e he hs
      have hmul_not : ∀ (u : R) (e' : Fin 3 →₀ ℕ), u = x0 ∨ u = x3 →
          e' ∈ u.1.support → ¬ Surv e' := by
        intro u e' hu he' hs'
        rcases hu with rfl | rfl
        · have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he')
          subst heq; dsimp [Surv, exp3] at hs'; omega
        · have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he')
          subst heq; dsimp [Surv, exp3] at hs'; omega
      rcases Set.mem_insert_iff.mp hg with rfl | h3
      · exact hmul_not x0 e (Or.inl rfl) he hs
      · rw [Set.mem_singleton_iff.mp h3] at he
        exact hmul_not x3 e (Or.inr rfl) he hs
    · intro e he; simp at he
    · intro r₁ r₂ _ _ h₁ h₂ e he
      rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
      · exact h₁ e h
      · exact h₂ e h
    · intro a r₁ _ h₁ e he hs
      rw [MvPolynomial.mem_support_iff] at he
      change (a.1 * r₁.1).coeff e ≠ 0 at he
      rw [MvPolynomial.coeff_mul] at he
      obtain ⟨⟨e₁, e₂⟩, he₁₂, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      rw [Finset.mem_antidiagonal] at he₁₂
      have hv₁ := a.2 e₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
      have hv₂ := r₁.2 e₂ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
      have hns₂ := h₁ e₂ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
      have he0 : e 0 = e₁ 0 + e₂ 0 := by rw [← he₁₂]; rfl
      have he1 : e 1 = e₁ 1 + e₂ 1 := by rw [← he₁₂]; rfl
      have he2 : e 2 = e₁ 2 + e₂ 2 := by rw [← he₁₂]; rfl
      dsimp [Valid, Surv] at hv₁ hv₂ hns₂ hs
      omega
  · rw [r_eq_sum r]
    refine Ideal.sum_mem _ fun e _ => ?_
    rw [Algebra.smul_def]
    refine Ideal.mul_mem_left _ _ (not_surv_mon_mem_span (r.2 e.1 e.2) ?_)
    rw [exp3_self]; exact hr e.1 e.2

private abbrev W : Type := R ⧸ flowIdeal

private noncomputable def πW : R →ₐ[ℂ] W := Ideal.Quotient.mkₐ ℂ flowIdeal

private lemma πW_eq_mk (r : R) : πW r = Ideal.Quotient.mk flowIdeal r := rfl

private noncomputable instance instNonnegAlgS : Algebra (nonnegSubring 𝒜) S :=
  (qAlg.toRingHom.comp (nonnegSubring 𝒜).subtype).toAlgebra

private lemma nonnegAlgS_spec (r : nonnegSubring 𝒜) :
    algebraMap (nonnegSubring 𝒜) S r = qAlg r := rfl

private noncomputable def sToW : S →ₐ[ℂ] W := Polynomial.aeval (πW x4)

private lemma πW_eq_sToW_on_nonneg (c : nonnegSubring 𝒜) :
    πW c.1 = sToW (qAlg c.1) := by
  refine Subring.closure_induction (p := fun r _ => πW r = sToW (qAlg r))
    ?_ ?_ ?_ (fun _ _ _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
    (fun _ _ h => by simp [map_neg, h])
    (fun _ _ _ _ h₁ h₂ => by simp [map_mul, h₁, h₂]) c.2
  · rintro r ⟨n, m, hm, hr⟩
    rw [r_eq_sum r, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, map_smul, map_smul]
    congr 1
    have hbp := Prod.mk.inj (hr e.1 e.2)
    have hn : e.1 0 = n := hbp.1
    have hmz : 0 ≤ -2 * (e.1 1 : ℤ) + (e.1 2 : ℤ) + (e.1 0 : ℤ) := by
      have := hbp.2; dsimp [zdeg] at this; omega
    have hv : e.1 2 ≤ e.1 0 ∧ e.1 1 + e.1 2 ≤ 2 * e.1 0 := r.2 e.1 e.2
    by_cases hdiag : e.1 1 = e.1 0 ∧ e.1 2 = e.1 0
    · have hq := qAlg_mon (e.1 0) (e.1 1) (e.1 2) hv
      rw [if_pos hdiag] at hq
      have hpow : mon (e.1 0) (e.1 1) (e.1 2) hv = x4 ^ (e.1 0) := by
        dsimp [x4]; rw [mon_pow]; exact mon_ext (by omega) (by omega) (by omega)
      change πW (mon (e.1 0) (e.1 1) (e.1 2) hv) = sToW (qAlg (mon (e.1 0) (e.1 1) (e.1 2) hv))
      rw [hq, hpow, _root_.map_pow πW, _root_.map_pow sToW]
      simp [sToW]
    · have hq := qAlg_mon (e.1 0) (e.1 1) (e.1 2) hv
      rw [if_neg hdiag] at hq
      change πW (mon (e.1 0) (e.1 1) (e.1 2) hv) = sToW (qAlg (mon (e.1 0) (e.1 1) (e.1 2) hv))
      rw [hq, map_zero sToW]
      have hmem : mon (e.1 0) (e.1 1) (e.1 2) hv ∈ flowIdeal :=
        not_surv_mon_mem_span hv (by dsimp [Surv, exp3]; omega)
      rw [πW_eq_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  · simp
  · simp

private noncomputable def rToWNonneg : R →ₐ[nonnegSubring 𝒜] W :=
  Ideal.Quotient.mkₐ (nonnegSubring 𝒜) flowIdeal

private noncomputable def sToWNonneg : S →ₐ[nonnegSubring 𝒜] W :=
  { sToW.toRingHom with commutes' := fun c => (πW_eq_sToW_on_nonneg c).symm }

private noncomputable def flowToW : (R ⊗[nonnegSubring 𝒜] S) →+* W :=
  (Algebra.TensorProduct.lift rToWNonneg sToWNonneg
    (fun r s => mul_comm (rToWNonneg r) (sToWNonneg s))).toRingHom

private lemma flowToW_tmul (r : R) (s : S) :
    flowToW (r ⊗ₜ[nonnegSubring 𝒜] s) = πW r * sToW s :=
  Algebra.TensorProduct.lift_tmul rToWNonneg sToWNonneg
    (fun r s => mul_comm (rToWNonneg r) (sToWNonneg s)) r s

private lemma x0_mem_nonneg : x0 ∈ nonnegSubring 𝒜 :=
  Subring.subset_closure ⟨1, 1, by omega, gen_mem_𝒜 0⟩

private lemma x3_mem_nonneg : x3 ∈ nonnegSubring 𝒜 :=
  Subring.subset_closure ⟨1, 2, by omega, gen_mem_𝒜 2⟩

private lemma x4_mem_nonneg : x4 ∈ nonnegSubring 𝒜 :=
  Subring.subset_closure ⟨1, 0, by omega, gen_mem_𝒜 3⟩

private noncomputable def wToFlow : W →+* (R ⊗[nonnegSubring 𝒜] S) :=
  Ideal.Quotient.lift flowIdeal Algebra.TensorProduct.includeLeftRingHom fun r hr => by
    change r ⊗ₜ[nonnegSubring 𝒜] (1 : S) = 0
    have hkill : ∀ c : nonnegSubring 𝒜, qAlg c.1 = 0 →
        (c.1 : R) ⊗ₜ[nonnegSubring 𝒜] (1 : S) = 0 := by
      intro c hc
      have h1 : (c.1 : R) ⊗ₜ[nonnegSubring 𝒜] (1 : S) =
          (c • (1 : R)) ⊗ₜ[nonnegSubring 𝒜] (1 : S) := by
        change c.1 ⊗ₜ 1 = (c.1 * 1) ⊗ₜ 1; rw [mul_one]
      rw [h1, TensorProduct.smul_tmul, Algebra.smul_def, mul_one, nonnegAlgS_spec, hc,
        TensorProduct.tmul_zero]
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [TensorProduct.add_tmul, ha, hb, add_zero])
      (fun a b _ hb => by
        have hmul : (a • b) ⊗ₜ[nonnegSubring 𝒜] (1 : S) =
            (a ⊗ₜ[nonnegSubring 𝒜] (1 : S)) * (b ⊗ₜ[nonnegSubring 𝒜] (1 : S)) := by
          change (a * b) ⊗ₜ[nonnegSubring 𝒜] (1 : S) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [hmul, hb, mul_zero]) hr
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | h3
    · exact hkill ⟨x0, x0_mem_nonneg⟩ qAlg_x0
    · rw [Set.mem_singleton_iff.mp h3]
      exact hkill ⟨x3, x3_mem_nonneg⟩ qAlg_x3

private lemma flowEquiv_symm_comp_flowToW (z : R ⊗[nonnegSubring 𝒜] S) :
    wToFlow (flowToW z) = z := by
  refine TensorProduct.induction_on z (by simp) (fun r s => ?_)
    (fun a b ha hb => by simp [map_add, ha, hb])
  induction s using Polynomial.induction_on' with
  | add p q hp hq => rw [TensorProduct.tmul_add, map_add, map_add, hp, hq]
  | monomial n c =>
    have hmon : Polynomial.monomial n c = qAlg (c • x4 ^ n) := by
      rw [map_smul, map_pow, qAlg_x4, ← Polynomial.C_mul_X_pow_eq_monomial,
        Algebra.smul_def, Polynomial.algebraMap_eq]
    have hmem : c • x4 ^ n ∈ nonnegSubring 𝒜 := by
      rw [Algebra.smul_def]
      refine (nonnegSubring 𝒜).mul_mem ?_ ((nonnegSubring 𝒜).pow_mem x4_mem_nonneg n)
      refine Subring.subset_closure ⟨0, 0, le_rfl, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (SetLike.one_mem_graded 𝒜)
    let cn : nonnegSubring 𝒜 := ⟨c • x4 ^ n, hmem⟩
    have hs : sToW (Polynomial.monomial n c) = πW cn.1 := by
      rw [hmon, ← πW_eq_sToW_on_nonneg cn]
    rw [flowToW_tmul]
    rw [hs, ← map_mul]
    change (r * cn.1) ⊗ₜ[nonnegSubring 𝒜] (1 : S) = _
    have hsm : (r * cn.1) ⊗ₜ[nonnegSubring 𝒜] (1 : S) =
        (cn • r) ⊗ₜ[nonnegSubring 𝒜] (1 : S) := by
      change (r * cn.1) ⊗ₜ 1 = (cn.1 * r) ⊗ₜ 1; rw [mul_comm]
    rw [hsm, TensorProduct.smul_tmul, Algebra.smul_def, mul_one, nonnegAlgS_spec, ← hmon]

private lemma flowToW_comp_wToFlow (w : W) : flowToW (wToFlow w) = w := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective w
  change flowToW (r ⊗ₜ[nonnegSubring 𝒜] (1 : S)) = πW r
  rw [flowToW_tmul]
  rw [map_one, mul_one]

private noncomputable def 𝒲 (n : ℕ) : AddSubgroup W :=
  (𝒜nat n).toAddSubgroup.map πW.toRingHom.toAddMonoidHom

private lemma rFilter_mem_flowIdeal (n : ℕ) {r : R} (hr : r ∈ flowIdeal) :
    (rFilter (fun e => e 0) n r).1 ∈ flowIdeal := by
  rw [mem_flowIdeal_iff] at hr ⊢
  intro e he
  rw [MvPolynomial.mem_support_iff, rFilter_coeff] at he
  split_ifs at he with hn
  · exact hr e (MvPolynomial.mem_support_iff.mpr he)
  · exact absurd rfl he

private noncomputable def wProj (n : ℕ) : W →+ 𝒲 n :=
  QuotientAddGroup.lift flowIdeal.toAddSubgroup
    { toFun := fun r => ⟨πW (rFilter (fun e => e 0) n r).1,
        ⟨(rFilter (fun e => e 0) n r).1, (rFilter (fun e => e 0) n r).2, rfl⟩⟩
      map_zero' := by
        apply Subtype.ext
        change πW (rFilter (fun e => e 0) n 0).1 = 0
        have h0 : (rFilter (fun e => e 0) n 0).1 = 0 := by
          apply Subtype.ext; ext e; simp [rFilter_coeff]
        rw [h0, map_zero]
      map_add' := fun r₁ r₂ => by
        apply Subtype.ext
        change πW (rFilter (fun e => e 0) n (r₁ + r₂)).1 =
          πW (rFilter (fun e => e 0) n r₁).1 + πW (rFilter (fun e => e 0) n r₂).1
        rw [← map_add]
        congr 1; apply Subtype.ext; ext e
        simp [rFilter_coeff, ite_add_zero] }
    (fun r hr => by
      apply Subtype.ext
      change Ideal.Quotient.mk flowIdeal _ = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (rFilter_mem_flowIdeal n hr))

open Classical in
private noncomputable def wDecomp (w : W) : DirectSum ℕ (fun n => 𝒲 n) :=
  Quotient.liftOn' w
    (fun r => DFinsupp.mk (r.1.support.image (fun e => e 0)) fun d => wProj d.1 (πW r))
    (fun r₁ r₂ h => by
      have hπ : πW r₁ = πW r₂ := Quotient.sound' h
      refine DFinsupp.ext fun d => ?_
      change (if d ∈ r₁.1.support.image (fun e => e 0) then wProj d (πW r₁) else 0) =
        (if d ∈ r₂.1.support.image (fun e => e 0) then wProj d (πW r₂) else 0)
      have hsupp : ∀ r : R, d ∉ r.1.support.image (fun e => e 0) → wProj d (πW r) = 0 := by
        intro r hnot
        apply Subtype.ext
        change πW (rFilter (fun e => e 0) d r).1 = 0
        have h0 : (rFilter (fun e => e 0) d r).1 = 0 := by
          apply Subtype.ext; ext e
          rw [rFilter_coeff]
          change (if e 0 = d then r.1.coeff e else 0) = 0
          split_ifs with hd
          · by_contra hne
            exact hnot (Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr hne, hd⟩)
          · rfl
        rw [h0, map_zero]
      split_ifs with h1 h2 h2
      · rw [hπ]
      · rw [hπ, hsupp r₂ h2]
      · rw [← hπ, hsupp r₁ h1]
      · rfl)

open Classical in
private lemma wDecomp_apply (w : W) (n : ℕ) : wDecomp w n = wProj n w := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective w
  change (if n ∈ r.1.support.image (fun e => e 0) then wProj n (πW r) else 0) = wProj n (πW r)
  split_ifs with h
  · rfl
  · symm; apply Subtype.ext
    change πW (rFilter (fun e => e 0) n r).1 = 0
    have h0 : (rFilter (fun e => e 0) n r).1 = 0 := by
      apply Subtype.ext; ext e
      rw [rFilter_coeff]
      change (if e 0 = n then r.1.coeff e else 0) = 0
      split_ifs with hn
      · by_contra hne
        exact h (Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr hne, hn⟩)
      · rfl
    rw [h0, map_zero]

open Classical in
private noncomputable def mkVDecomp {T : Type} [CommRing T] (toW : T →+* W) (fromW : W →+* T)
    (h1 : ∀ w, toW (fromW w) = w) (z : T) :
    DirectSum ℕ (fun n => (𝒲 n).comap toW.toAddMonoidHom) :=
  ∑ n ∈ (wDecomp (toW z)).support,
    DirectSum.of (fun k => (𝒲 k).comap toW.toAddMonoidHom) n ⟨fromW (wProj n (toW z)).1, by
      change toW (fromW _) ∈ 𝒲 n
      rw [h1]; exact (wProj n (toW z)).2⟩

open Classical in
private lemma mkVDecomp_apply {T : Type} [CommRing T] (toW : T →+* W) (fromW : W →+* T)
    (h1 : ∀ w, toW (fromW w) = w) (z : T) (n : ℕ) :
    (mkVDecomp toW fromW h1 z n).1 = fromW (wProj n (toW z)).1 := by
  dsimp only [mkVDecomp]
  rw [DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  by_cases h : n ∈ (wDecomp (toW z)).support
  · rw [Finset.sum_eq_single n ?_ (fun hn => absurd h hn), DirectSum.of_eq_same]
    intro k _ hkn
    rw [DirectSum.of_eq_of_ne k n _ hkn.symm]; rfl
  · rw [Finset.sum_eq_zero]
    · have h0 : wDecomp (toW z) n = 0 := not_not.mp fun hne =>
        h ((DFinsupp.mem_support_toFun _ n).mpr hne)
      rw [wDecomp_apply] at h0
      rw [h0]; exact (map_zero fromW).symm
    · intro k hk
      have hkn : k ≠ n := fun heq => h (heq ▸ hk)
      rw [DirectSum.of_eq_of_ne k n _ hkn.symm]; rfl

open Classical in
private lemma exists_mkVGraded {T : Type} [CommRing T] (toW : T →+* W) (fromW : W →+* T)
    (h1 : ∀ w, toW (fromW w) = w) (h2 : ∀ z, fromW (toW z) = z) :
    Nonempty (GradedRing (fun n => (𝒲 n).comap toW.toAddMonoidHom)) :=
  ⟨{ one_mem := ⟨1, SetLike.one_mem_graded 𝒜nat, map_one toW ▸ map_one πW⟩
     mul_mem := fun i j z₁ z₂ h₁ h₂ => by
       rcases h₁ with ⟨r₁, hr₁, heq₁⟩
       rcases h₂ with ⟨r₂, hr₂, heq₂⟩
       exact ⟨r₁ * r₂, rPiece_mul_mem (fun e => e 0) (fun _ _ => rfl) i j hr₁ hr₂, by
         change πW (r₁ * r₂) = toW (z₁ * z₂)
         have h1' : πW r₁ = toW z₁ := heq₁
         have h2' : πW r₂ = toW z₂ := heq₂
         rw [map_mul, map_mul, h1', h2']⟩
     decompose' := mkVDecomp toW fromW h1
     left_inv := fun z => by
       apply (show Function.LeftInverse fromW toW from h2).injective
       dsimp only [mkVDecomp]
       rw [map_sum, map_sum]
       simp_rw [DirectSum.coeAddMonoidHom_of, h1, ← wDecomp_apply]
       obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (toW z)
       rw [← hr]
       have hrl : ∑ n ∈ (rDecompFun (fun e => e 0) r).support,
           (rDecompFun (fun e => e 0) r n).1 = r := by
         apply Subtype.ext; ext e
         rw [AddSubmonoidClass.coe_finsetSum, MvPolynomial.coeff_sum]
         simp_rw [rDecompFun_apply, rFilter_coeff]
         by_cases hmem : e 0 ∈ (rDecompFun (fun e => e 0) r).support
         · rw [Finset.sum_eq_single (e 0) (fun d _ hd => if_neg (Ne.symm hd))
             (fun h => absurd hmem h), if_pos rfl]
         · rw [Finset.sum_eq_zero fun d hd => if_neg fun (hed : e 0 = d) => hmem (hed ▸ hd)]
           rw [DFinsupp.mem_support_toFun, rDecompFun_apply, not_not] at hmem
           have hc := congrArg (fun x : rPiece (fun e => e 0) (e 0) => x.1.1.coeff e) hmem
           rw [rFilter_coeff, if_pos rfl] at hc
           exact hc.symm
       conv_rhs => rw [← hrl]
       rw [map_sum]
       have hterm : ∀ n, (wDecomp (πW r) n).1 = πW (rDecompFun (fun e => e 0) r n).1 := fun n => by
         rw [wDecomp_apply, rDecompFun_apply]; rfl
       refine (Finset.sum_congr rfl fun n _ => hterm n).trans
         (Finset.sum_subset (fun n hn => ?_) (fun n _ hnot => ?_))
       · rw [DFinsupp.mem_support_toFun] at hn ⊢
         intro hr0
         apply hn; rw [wDecomp_apply]; apply Subtype.ext
         change πW (rFilter (fun e => e 0) n r).1 = 0
         rw [rDecompFun_apply] at hr0
         have : (rFilter (fun e => e 0) n r).1 = 0 := congrArg Subtype.val hr0
         rw [this, map_zero]
       · have hw0 : wDecomp (πW r) n = 0 := not_not.mp fun hne =>
           hnot ((DFinsupp.mem_support_toFun _ n).mpr hne)
         rw [← hterm n, hw0]; rfl
     right_inv := fun x => by
       refine DFinsupp.ext fun n => Subtype.ext ?_
       rw [mkVDecomp_apply, DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, map_sum,
         map_sum, AddSubmonoidClass.coe_finsetSum]
       have hproj_self : ∀ (i : ℕ) (z : (𝒲 i).comap toW.toAddMonoidHom),
           (wProj n (toW z.1)).1 = if i = n then toW z.1 else 0 := by
         intro i z
         rcases z.2 with ⟨r, hr, heq⟩
         have heq' : πW r = toW z.1 := heq
         rw [← heq']
         change πW (rFilter (fun e => e 0) n r).1 = if i = n then πW r else 0
         split_ifs with hin
         · subst hin
           congr 1; apply Subtype.ext; ext e
           rw [rFilter_coeff]
           split_ifs with he
           · rfl
           · symm; by_contra hne
             exact he (hr e (MvPolynomial.mem_support_iff.mpr hne))
         · have h0 : (rFilter (fun e => e 0) n r).1 = 0 := by
             apply Subtype.ext; ext e
             rw [rFilter_coeff]
             change (if e 0 = n then r.1.coeff e else 0) = 0
             split_ifs with he
             · by_contra hne
               exact hin ((hr e (MvPolynomial.mem_support_iff.mpr hne)).symm.trans he)
             · rfl
           rw [h0, map_zero]
       simp_rw [hproj_self]
       by_cases hmem : n ∈ x.support
       · rw [Finset.sum_eq_single n (fun i _ hi => if_neg hi) (fun h => absurd hmem h),
           if_pos rfl, h2]
       · rw [Finset.sum_eq_zero fun i hi => if_neg fun (hin : i = n) => hmem (hin ▸ hi), map_zero]
         have hx0 : x n = 0 :=
           not_not.mp fun hne => hmem ((DFinsupp.mem_support_toFun x n).mpr hne)
         rw [hx0]; rfl }⟩

private noncomputable def 𝒱 (n : ℕ) : AddSubgroup (R ⊗[nonnegSubring 𝒜] S) :=
  (𝒲 n).comap flowToW.toAddMonoidHom

private lemma flow_grading_spec : IsFlowInGrading 𝒜 𝒜nat 𝒮nat 𝒱 := by
  intro n
  refine le_antisymm ?_ ?_
  · intro z hz
    rcases hz with ⟨r, hr, heq⟩
    have heq' : πW r = flowToW z := heq
    have hz_eq : z = r ⊗ₜ[nonnegSubring 𝒜] (1 : S) := by
      rw [← flowEquiv_symm_comp_flowToW z, ← heq']; rfl
    exact AddSubgroup.subset_closure
      ⟨n, 0, add_zero n, r, hr, 1, SetLike.one_mem_graded 𝒮nat, hz_eq⟩
  · rw [AddSubgroup.closure_le]
    rintro z ⟨a, b, rfl, r, hr, s, hs, rfl⟩
    have hs_eq : s = Polynomial.monomial b (s.coeff b) := by
      ext k
      rw [Polynomial.coeff_monomial]
      split_ifs with hbk
      · rw [hbk]
      · by_contra hne
        exact hbk (hs k (Polynomial.mem_support_iff.mpr hne)).symm
    refine ⟨r * ((s.coeff b) • x4 ^ b), SetLike.mul_mem_graded hr ?_, ?_⟩
    · refine Submodule.smul_mem _ _ ?_
      simpa using SetLike.pow_mem_graded b (show x4 ∈ 𝒜nat 1 from gen_mem_𝒜nat 3)
    · set cb : ℂ := s.coeff b
      change πW (r * (cb • x4 ^ b)) = flowToW (r ⊗ₜ[nonnegSubring 𝒜] s)
      rw [flowToW_tmul, hs_eq, map_mul]
      congr 1
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_smul, _root_.map_pow πW, map_mul,
        _root_.map_pow sToW]
      simp only [sToW, Polynomial.aeval_C, Polynomial.aeval_X]
      exact Algebra.smul_def cb (πW x4 ^ b)

/-! ### Section 6: `V = Proj 𝒱` is irreducible and generically reduced, yet NOT reduced -/

private noncomputable def v1 : (R ⊗[nonnegSubring 𝒜] S) := x1 ⊗ₜ[nonnegSubring 𝒜] 1
private noncomputable def v2 : (R ⊗[nonnegSubring 𝒜] S) := x2 ⊗ₜ[nonnegSubring 𝒜] 1
private noncomputable def v4 : (R ⊗[nonnegSubring 𝒜] S) := x4 ⊗ₜ[nonnegSubring 𝒜] 1

private lemma v1_mem : v1 ∈ 𝒱 1 :=
  ⟨x1, coord1_mem_𝒜nat 0, by dsimp [v1]; rw [flowToW_tmul, map_one, mul_one]⟩

private lemma v2_mem : v2 ∈ 𝒱 1 :=
  ⟨x2, gen_mem_𝒜nat 1, by dsimp [v2]; rw [flowToW_tmul, map_one, mul_one]⟩

private lemma v4_mem : v4 ∈ 𝒱 1 :=
  ⟨x4, gen_mem_𝒜nat 3, by dsimp [v4]; rw [flowToW_tmul, map_one, mul_one]⟩

private lemma v1_sq : v1 ^ 2 = 0 := by
  apply (Function.LeftInverse.injective flowEquiv_symm_comp_flowToW)
  rw [map_pow, map_zero]
  have : flowToW v1 = πW x1 := by dsimp [v1]; rw [flowToW_tmul, map_one, mul_one]
  rw [this, ← map_pow, x1_sq, πW_eq_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mul_mem_right x2 flowIdeal (Ideal.subset_span (by simp)))

private lemma v1_mul_v4 : v1 * v4 = 0 := by
  apply (Function.LeftInverse.injective flowEquiv_symm_comp_flowToW)
  rw [map_mul, map_zero]
  have h1 : flowToW v1 = πW x1 := by dsimp [v1]; rw [flowToW_tmul, map_one, mul_one]
  have h4 : flowToW v4 = πW x4 := by dsimp [v4]; rw [flowToW_tmul, map_one, mul_one]
  rw [h1, h4, ← map_mul, x1_mul_x4, mul_comm, πW_eq_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mul_mem_right x2 flowIdeal (Ideal.subset_span (by simp)))

private lemma v1_mul_v2_pow_ne_zero (m : ℕ) : v1 * v2 ^ m ≠ 0 := by
  intro h0
  have hw : flowToW (v1 * v2 ^ m) = 0 := by rw [h0, map_zero]
  have hπ : πW (x1 * x2 ^ m) = 0 := by
    have : flowToW (v1 * v2 ^ m) = πW (x1 * x2 ^ m) := by
      simp only [map_mul, map_pow]
      dsimp [v1, v2]; rw [flowToW_tmul, flowToW_tmul, map_one, mul_one, mul_one,
        ← map_pow, ← map_mul]
    rwa [← this]
  have hmem : x1 * x2 ^ m ∈ flowIdeal := Ideal.Quotient.eq_zero_iff_mem.mp (πW_eq_mk _ ▸ hπ)
  have hmon : x1 * x2 ^ m = mon (m + 1) (2 * m + 1) 0 (by omega) := by
    dsimp [x1, x2]; rw [mon_pow, mon_mul]; exact mon_ext (by omega) (by omega) (by omega)
  rw [hmon, mem_flowIdeal_iff] at hmem
  have hsupp : exp3 (m + 1) (2 * m + 1) 0 ∈ (mon (m + 1) (2 * m + 1) 0 (by omega)).1.support := by
    rw [MvPolynomial.mem_support_iff]
    change (MvPolynomial.monomial _ (1 : ℂ)).coeff _ ≠ 0
    rw [MvPolynomial.coeff_monomial, if_pos rfl]
    exact one_ne_zero
  exact hmem _ hsupp (Or.inr ⟨by dsimp [exp3]; omega, by dsimp [exp3]; omega, rfl⟩)

/-- Ring homomorphism `evalP1 : (R ⊗[nonnegSubring 𝒜] S) →+* ℂ[Y₀, Y₁]` with kernel
`Ideal.span {v1}`, modeling the
underlying reduced projective line `V_red ≅ ℙ¹_ℂ`. -/
private noncomputable def rToP1Fun (r : R) : MvPolynomial (Fin 2) ℂ :=
  ∑ e ∈ r.1.support with e 1 + e 2 = 2 * e 0,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![e 0 - e 2, e 2]) (r.1.coeff e)

private lemma rToP1Fun_coeff (r : R) (p : Fin 2 →₀ ℕ) :
    (rToP1Fun r).coeff p = r.1.coeff (exp3 (p 0 + p 1) (2 * p 0 + p 1) (p 1)) := by
  dsimp [rToP1Fun]
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  let e : Fin 3 →₀ ℕ := exp3 (p 0 + p 1) (2 * p 0 + p 1) (p 1)
  have hep : Finsupp.equivFunOnFinite.symm ![e 0 - e 2, e 2] = p := by
    ext j; fin_cases j
    · change (p 0 + p 1) - p 1 = p 0; omega
    · rfl
  by_cases hmem : e ∈ r.1.support.filter (fun e' => e' 1 + e' 2 = 2 * e' 0)
  · rw [Finset.sum_eq_single e ?_ (fun h => absurd hmem h), if_pos hep]
    intro e' he' hne
    refine if_neg fun hpe => hne ?_
    have heq := (Finset.mem_filter.mp he').2
    have hv := r.2 e' (Finset.mem_of_mem_filter e' he')
    have h0 : e' 0 - e' 2 = p 0 := congrArg (fun q => q 0) hpe
    have h1 : e' 2 = p 1 := congrArg (fun q => q 1) hpe
    dsimp [Valid] at hv
    rw [← exp3_self e']
    dsimp [e]; congr 1 <;> omega
  · rw [Finset.sum_eq_zero]
    · symm; by_contra hne
      refine hmem (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hne, ?_⟩)
      dsimp [e, exp3]; omega
    · intro e' he'
      refine if_neg fun hpe => hmem ?_
      have heq : e' = e := by
        have hsum := (Finset.mem_filter.mp he').2
        have hv := r.2 e' (Finset.mem_of_mem_filter e' he')
        have h0 : e' 0 - e' 2 = p 0 := congrArg (fun q => q 0) hpe
        have h1 : e' 2 = p 1 := congrArg (fun q => q 1) hpe
        dsimp [Valid] at hv
        rw [← exp3_self e']; dsimp [e]; congr 1 <;> omega
      rwa [← heq]

private noncomputable def rToP1 : R →+* MvPolynomial (Fin 2) ℂ where
  toFun := rToP1Fun
  map_one' := by
    ext p
    rw [rToP1Fun_coeff, OneMemClass.coe_one, MvPolynomial.coeff_one, MvPolynomial.coeff_one]
    by_cases hp : p = 0
    · subst hp; simp [exp3_zero]
    · rw [if_neg (Ne.symm hp), if_neg]
      intro h
      apply hp; ext j
      have h0 : p 0 + p 1 = 0 := (congrArg (fun e => e 0) h).symm
      fin_cases j <;> simp <;> omega
  map_mul' r₁ r₂ := by
    ext p
    rw [rToP1Fun_coeff, MulMemClass.coe_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    symm
    let emb : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) → (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) :=
      fun q => (exp3 (q.1 0 + q.1 1) (2 * q.1 0 + q.1 1) (q.1 1),
                exp3 (q.2 0 + q.2 1) (2 * q.2 0 + q.2 1) (q.2 1))
    have hinj : Set.InjOn emb (Finset.antidiagonal p) := by
      intro q₁ _ q₂ _ h
      obtain ⟨h1a, _, h1c⟩ := exp3_inj (Prod.mk.inj h).1
      obtain ⟨h2a, _, h2c⟩ := exp3_inj (Prod.mk.inj h).2
      refine Prod.ext ?_ ?_
      · ext j; fin_cases j
        · exact (by omega : q₁.1 0 = q₂.1 0)
        · exact (by omega : q₁.1 1 = q₂.1 1)
      · ext j; fin_cases j
        · exact (by omega : q₁.2 0 = q₂.2 0)
        · exact (by omega : q₁.2 1 = q₂.2 1)
    simp_rw [rToP1Fun_coeff]
    rw [← Finset.sum_image (f := fun q : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) =>
      r₁.1.coeff q.1 * r₂.1.coeff q.2) hinj]
    refine Finset.sum_subset (fun q hq => ?_) (fun q hq hnot => ?_)
    · rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
      rw [Finset.mem_antidiagonal] at hu ⊢
      dsimp [emb]; rw [exp3_add]
      have hu0 : u.1 0 + u.2 0 = p 0 := by simpa using congrArg (fun f => f 0) hu
      have hu1 : u.1 1 + u.2 1 = p 1 := by simpa using congrArg (fun f => f 1) hu
      congr 1 <;> omega
    · by_contra hne
      have hv₁ := r₁.2 q.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
      have hv₂ := r₂.2 q.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
      rw [Finset.mem_antidiagonal] at hq
      have h0 : q.1 0 + q.2 0 = p 0 + p 1 := by
        simpa only [Finsupp.add_apply, exp3_apply_0] using congrArg (fun e => e 0) hq
      have h1 : q.1 1 + q.2 1 = 2 * p 0 + p 1 := by
        simpa only [Finsupp.add_apply, exp3_apply_1] using congrArg (fun e => e 1) hq
      have h2 : q.1 2 + q.2 2 = p 1 := by
        simpa only [Finsupp.add_apply, exp3_apply_2] using congrArg (fun e => e 2) hq
      dsimp [Valid] at hv₁ hv₂
      let u₁ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![q.1 0 - q.1 2, q.1 2]
      let u₂ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![q.2 0 - q.2 2, q.2 2]
      refine hnot (Finset.mem_image.mpr ⟨(u₁, u₂), ?_, ?_⟩)
      · rw [Finset.mem_antidiagonal]; ext j; fin_cases j <;> dsimp [u₁, u₂] <;> omega
      · have hq1 : q.1 1 + q.1 2 = 2 * q.1 0 := by omega
        have hq2 : q.2 1 + q.2 2 = 2 * q.2 0 := by omega
        refine Prod.ext ?_ ?_
        · change exp3 (q.1 0 - q.1 2 + q.1 2) (2 * (q.1 0 - q.1 2) + q.1 2) (q.1 2) = q.1
          conv_rhs => rw [← exp3_self q.1]
          congr 1 <;> omega
        · change exp3 (q.2 0 - q.2 2 + q.2 2) (2 * (q.2 0 - q.2 2) + q.2 2) (q.2 2) = q.2
          conv_rhs => rw [← exp3_self q.2]
          congr 1 <;> omega
  map_zero' := by ext p; simp [rToP1Fun_coeff]
  map_add' r₁ r₂ := by ext p; simp [rToP1Fun_coeff]

private noncomputable def wToP1 : W →+* MvPolynomial (Fin 2) ℂ :=
  Ideal.Quotient.lift flowIdeal rToP1 fun r hr => by
    rw [mem_flowIdeal_iff] at hr
    ext p
    change (rToP1Fun r).coeff p = 0
    rw [rToP1Fun_coeff]
    by_contra hne
    exact hr _ (MvPolynomial.mem_support_iff.mpr hne) (Or.inl (by dsimp [exp3]; omega))

private noncomputable def evalP1 : (R ⊗[nonnegSubring 𝒜] S) →+* MvPolynomial (Fin 2) ℂ :=
  wToP1.comp flowToW

private lemma evalP1_v4 : evalP1 v4 = MvPolynomial.X 1 := by
  ext p
  have hv4w : flowToW v4 = Ideal.Quotient.mk flowIdeal x4 := by
    dsimp [v4]; rw [flowToW_tmul, map_one, mul_one, πW_eq_mk]
  change (wToP1 (flowToW v4)).coeff p = _
  rw [hv4w]
  change (rToP1Fun x4).coeff p = _
  rw [rToP1Fun_coeff, MvPolynomial.coeff_X]
  change (MvPolynomial.monomial (exp3 1 1 1) (1 : ℂ)).coeff _ = _
  rw [MvPolynomial.coeff_monomial]
  by_cases hp : Finsupp.single (1 : Fin 2) 1 = p
  · rw [if_pos hp, if_pos]
    rw [← hp]
    have h0 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = 0 := by simp
    have h1 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = 1 := by simp
    rw [h0, h1]
  · rw [if_neg hp, if_neg]
    intro h
    obtain ⟨h0, _, h2⟩ := exp3_inj h
    apply hp; ext j; fin_cases j <;> simp <;> omega

private lemma ker_evalP1 :
    RingHom.ker evalP1 = Ideal.span ({v1} : Set (R ⊗[nonnegSubring 𝒜] S)) := by
  refine le_antisymm ?_ ?_
  · intro z hz
    rw [RingHom.mem_ker] at hz
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (flowToW z)
    have hr0 : rToP1 r = 0 := by rwa [evalP1, RingHom.comp_apply, ← hr] at hz
    have hz_eq : z = wToFlow (πW r) := by rw [πW_eq_mk, hr, flowEquiv_symm_comp_flowToW]
    rw [hz_eq, r_eq_sum r, map_sum, map_sum]
    refine Ideal.sum_mem _ fun e _ => ?_
    have hterm : wToFlow (πW ((r.1.coeff e.1) • mon (e.1 0) (e.1 1) (e.1 2) (r.2 e.1 e.2))) =
        (algebraMap ℂ R (r.1.coeff e.1) ⊗ₜ[nonnegSubring 𝒜] 1) *
          wToFlow (πW (mon (e.1 0) (e.1 1) (e.1 2) (r.2 e.1 e.2))) := by
      rw [Algebra.smul_def, map_mul, map_mul]; rfl
    rw [hterm]
    refine Ideal.mul_mem_left _ _ ?_
    by_cases hs : Surv e.1
    · rcases hs with hedge | hray
      · exfalso
        have hv := r.2 e.1 e.2; dsimp [Valid] at hv
        let p : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e.1 0 - e.1 2, e.1 2]
        have hc := congrArg (MvPolynomial.coeff p) hr0
        change (rToP1Fun r).coeff p = 0 at hc
        rw [rToP1Fun_coeff] at hc
        have heq : exp3 (p 0 + p 1) (2 * p 0 + p 1) (p 1) = e.1 := by
          rw [← exp3_self e.1]; dsimp [p]; congr 1 <;> omega
        rw [heq] at hc
        exact (MvPolynomial.mem_support_iff.mp e.2) hc
      · rcases hray with ⟨hn1, ha, hb⟩
        have hmon : mon (e.1 0) (e.1 1) (e.1 2) (r.2 e.1 e.2) = x1 * x2 ^ (e.1 0 - 1) := by
          dsimp [x1, x2]; rw [mon_pow, mon_mul]; exact mon_ext (by omega) (by omega) (by omega)
        rw [hmon, map_mul, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · have hmem : mon (e.1 0) (e.1 1) (e.1 2) (r.2 e.1 e.2) ∈ flowIdeal :=
        not_surv_mon_mem_span (r.2 e.1 e.2) (by rwa [exp3_self])
      rw [πW_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
      exact Ideal.zero_mem _
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    change evalP1 v1 = 0
    have hsq : evalP1 v1 ^ 2 = 0 := by rw [← map_pow, v1_sq, map_zero]
    exact (pow_eq_zero_iff two_ne_zero).mp hsq

private lemma proj_V_counterexample {T : Type} [CommRing T] (𝒢 : ℕ → AddSubgroup T) [GradedRing 𝒢]
    (a1 a2 a4 : T) (ha1 : a1 ∈ 𝒢 1) (ha2 : a2 ∈ 𝒢 1) (ha4 : a4 ∈ 𝒢 1)
    (h1sq : a1 ^ 2 = 0) (h14 : a1 * a4 = 0) (h12 : ∀ m : ℕ, a1 * a2 ^ m ≠ 0)
    (ev : T →+* MvPolynomial (Fin 2) ℂ) (hev4 : ev a4 = MvPolynomial.X 1)
    (hker : RingHom.ker ev = Ideal.span {a1}) :
    IrreducibleSpace (Proj 𝒢) ∧ IsGenericallyReduced (Proj 𝒢) ∧
      ¬ AlgebraicGeometry.IsReduced (Proj 𝒢) := by
  have ha4_ne : ev a4 ≠ 0 := by
    rw [hev4]; intro h0
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 1)) h0
    rw [MvPolynomial.coeff_X, if_pos rfl, MvPolynomial.coeff_zero] at hc
    exact one_ne_zero hc
  have hkhom : (RingHom.ker ev).IsHomogeneous 𝒢 := by
    rw [hker]
    exact Ideal.homogeneous_span 𝒢 {a1} (fun x hx => by rw [hx]; exact ⟨1, ha1⟩)
  let eta : Proj 𝒢 :=
    { asHomogeneousIdeal := ⟨RingHom.ker ev, hkhom⟩
      isPrime := RingHom.ker_isPrime ev
      not_irrelevant_le := fun hle =>
        ha4_ne (hle (HomogeneousIdeal.mem_irrelevant_of_mem 𝒢 zero_lt_one ha4)) }
  have hirr : IrreducibleSpace (Proj 𝒢) := by
    have hcl : closure ({eta} : Set (Proj 𝒢)) = Set.univ := by
      rw [Set.eq_univ_iff_forall]; intro Q
      change Q ∈ closure ({eta} : Set (ProjectiveSpectrum 𝒢))
      rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure]
      intro f hf
      have hf_eta : f ∈ RingHom.ker ev :=
        (ProjectiveSpectrum.mem_vanishingIdeal {eta} f).mp hf eta rfl
      rw [hker] at hf_eta
      have ha1Q : a1 ∈ Q.asHomogeneousIdeal.toIdeal :=
        Q.isPrime.mem_of_pow_mem 2 (h1sq.symm ▸ Q.asHomogeneousIdeal.toIdeal.zero_mem)
      exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha1Q)) hf_eta
    have huniv : IsIrreducible (Set.univ : Set (Proj 𝒢)) := by
      rw [← hcl]; exact (isIrreducible_singleton (x := eta)).closure
    exact { isPreirreducible_univ := huniv.isPreirreducible, toNonempty := ⟨eta⟩ }
  have hred4 : _root_.IsReduced (HomogeneousLocalization.Away 𝒢 a4) := by
    refine ⟨fun z hz => ?_⟩
    obtain ⟨k, g, hg, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒢 ha4 z
    obtain ⟨n, hn⟩ := hz
    have hval : Localization.mk (g ^ n) (⟨a4 ^ (n * k), ⟨n * k, rfl⟩⟩ : Submonoid.powers a4) =
        Localization.mk 0 1 := by
      have hpow : (HomogeneousLocalization.Away.mk 𝒢 ha4 k g hg ^ n).val =
          Localization.mk (g ^ n) (⟨a4 ^ (n * k), ⟨n * k, rfl⟩⟩ : Submonoid.powers a4) := by
        rw [HomogeneousLocalization.val_pow, HomogeneousLocalization.Away.val_mk,
          Localization.mk_pow]
        congr 1; apply Subtype.ext; change (a4 ^ k) ^ n = a4 ^ (n * k); rw [← pow_mul, mul_comm]
      rw [← hpow, hn]; rfl
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := hval
    simp only [OneMemClass.coe_one, one_mul, mul_zero] at hm
    have hev : ev a4 ^ m * ev g ^ n = 0 := by
      rw [← map_pow, ← map_pow, ← map_mul, hm, map_zero]
    have hg_ker : g ∈ RingHom.ker ev :=
      IsNilpotent.eq_zero ⟨n, (mul_eq_zero.mp hev).resolve_left (pow_ne_zero m ha4_ne)⟩
    rw [hker, Ideal.mem_span_singleton] at hg_ker
    obtain ⟨t, rfl⟩ := hg_ker
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.val_mk]
    change Localization.mk (a1 * t) (⟨a4 ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers a4) =
      Localization.mk 0 1
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨⟨a4, ⟨1, pow_one a4⟩⟩, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, mul_zero]
    calc a4 * (a1 * t) = (a1 * a4) * t := by ring
      _ = 0 := by rw [h14, zero_mul]
  have hgen : IsGenericallyReduced (Proj 𝒢) := by
    let U : (Proj 𝒢).Opens := Proj.basicOpen 𝒢 a4
    have hne : (U : Set (Proj 𝒢)).Nonempty := ⟨eta, ha4_ne⟩
    have hdense : Dense (U : Set (Proj 𝒢)) :=
      dense_iff_inter_open.mpr fun V hV hVne =>
        (hirr.isPreirreducible_univ V (U : Set (Proj 𝒢)) hV U.isOpen
          (by simpa using hVne) (by simpa using hne)).mono Set.inter_subset_right
    have : AlgebraicGeometry.IsReduced
        (Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒢 a4))) := inferInstance
    exact ⟨U, hdense, isReduced_of_isOpenImmersion (Proj.basicOpenIsoSpec 𝒢 a4 ha4 zero_lt_one).hom⟩
  have hnotred : ¬ AlgebraicGeometry.IsReduced (Proj 𝒢) := by
    intro hred
    have : AlgebraicGeometry.IsReduced
        (Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒢 a2))) :=
      isReduced_of_isOpenImmersion (Proj.awayι 𝒢 a2 ha2 zero_lt_one)
    have : _root_.IsReduced (HomogeneousLocalization.Away 𝒢 a2) :=
      isReduced_of_injective
        (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒢 a2))).inv.hom
        (fun a b h => by
          have h0 := congrArg (Scheme.ΓSpecIso (CommRingCat.of
            (HomogeneousLocalization.Away 𝒢 a2))).hom.hom h
          simpa using h0)
    let eps : HomogeneousLocalization.Away 𝒢 a2 :=
      HomogeneousLocalization.Away.mk 𝒢 ha2 1 a1 (by simpa using ha1)
    have heps_sq : eps ^ 2 = 0 := by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_pow, HomogeneousLocalization.Away.val_mk,
        Localization.mk_pow, h1sq, Localization.mk_zero, HomogeneousLocalization.val_zero]
    have heps_0 : eps = 0 := IsNilpotent.eq_zero ⟨2, heps_sq⟩
    have hval : Localization.mk a1 (⟨a2 ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers a2) =
        Localization.mk 0 1 := by
      change eps.val = _
      rw [heps_0, HomogeneousLocalization.val_zero, Localization.mk_zero]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := hval
    simp only [OneMemClass.coe_one, one_mul, mul_zero] at hm
    exact h12 m (mul_comm a1 (a2 ^ m) ▸ hm)
  exact ⟨hirr, hgen, hnotred⟩

private lemma exists_flow_counterexample {T : Type} [CommRing T]
    (toW : T →+* W) (fromW : W →+* T)
    (h1 : ∀ w, toW (fromW w) = w) (h2 : ∀ z, fromW (toW z) = z)
    (a1 a2 a4 : T)
    (ha1 : toW a1 ∈ 𝒲 1) (ha2 : toW a2 ∈ 𝒲 1) (ha4 : toW a4 ∈ 𝒲 1)
    (h1sq : a1 ^ 2 = 0) (h14 : a1 * a4 = 0) (h12 : ∀ m : ℕ, a1 * a2 ^ m ≠ 0)
    (ev : T →+* MvPolynomial (Fin 2) ℂ) (hev4 : ev a4 = MvPolynomial.X 1)
    (hker : RingHom.ker ev = Ideal.span {a1}) :
    let 𝒢 : ℕ → AddSubgroup T := fun n => (𝒲 n).comap toW.toAddMonoidHom
    ∃ (_ : GradedRing 𝒢),
      IrreducibleSpace (Proj 𝒢) ∧ IsGenericallyReduced (Proj 𝒢) ∧
        ¬ AlgebraicGeometry.IsReduced (Proj 𝒢) := by
  classical
  let 𝒢 : ℕ → AddSubgroup T := fun n => (𝒲 n).comap toW.toAddMonoidHom
  obtain ⟨hgr⟩ := exists_mkVGraded toW fromW h1 h2
  exact ⟨hgr, proj_V_counterexample 𝒢 a1 a2 a4 ha1 ha2 ha4 h1sq h14 h12 ev hev4 hker⟩

protected lemma refute
    (hclaim :
      ∀ (R₀ : Type) [CommRing R₀] [Algebra ℂ R₀]
        (𝒜₀ : ℕ × ℤ → Submodule ℂ R₀) [GradedAlgebra 𝒜₀]
        (𝒜n : ℕ → Submodule ℂ R₀) [GradedAlgebra 𝒜n],
        (∀ n : ℕ, 𝒜n n = ⨆ m : ℤ, 𝒜₀ (n, m)) →
        ∀ (S₀ : Type) [CommRing S₀] [Algebra ℂ S₀]
          (𝒮₀ : ℕ × ℤ → Submodule ℂ S₀) [GradedAlgebra 𝒮₀]
          (𝒮n : ℕ → Submodule ℂ S₀) [GradedAlgebra 𝒮n],
          (∀ n : ℕ, 𝒮n n = ⨆ m : ℤ, 𝒮₀ (n, m)) →
          ∀ (q : R₀ →ₐ[ℂ] S₀),
            Function.Surjective q →
            (∀ p : ℕ × ℤ, ∀ r ∈ 𝒜₀ p, q r ∈ 𝒮₀ p) →
            (∀ (n : ℕ) (m : ℤ), m ≠ 0 → ∀ r ∈ 𝒜₀ (n, m), q r = 0) →
            ∀ (qN : 𝒜n →+*ᵍ 𝒮n)
              (hqIrr : HomogeneousIdeal.irrelevant 𝒮n ≤
                HomogeneousIdeal.map qN (HomogeneousIdeal.irrelevant 𝒜n)),
              qN.toRingHom = q.toRingHom →
              ∀ (a : Limits.pullback gmToBase (projToBase 𝒜n) ⟶ Proj 𝒜n),
                IsInducedGmAction 𝒜₀ 𝒜n a →
                ∀ (F : Scheme) (ι : F ⟶ Proj 𝒜n),
                  IsFixedLocus 𝒜n a ι →
                  Smooth (projToBase 𝒜n) →
                  Smooth (projToBase 𝒮n) →
                  IsConnectedComponentSubscheme (Proj.map qN hqIrr) ι →
                  ∀ [Algebra (nonnegSubring 𝒜₀) S₀],
                    (∀ r : nonnegSubring 𝒜₀, algebraMap (nonnegSubring 𝒜₀) S₀ r = q r) →
                    ∀ (𝒱₀ : ℕ → AddSubgroup (R₀ ⊗[nonnegSubring 𝒜₀] S₀)) [GradedRing 𝒱₀],
                      IsFlowInGrading 𝒜₀ 𝒜n 𝒮n 𝒱₀ →
                      IrreducibleSpace (Proj 𝒱₀) →
                      IsGenericallyReduced (Proj 𝒱₀) →
                      AlgebraicGeometry.IsReduced (Proj 𝒱₀)) :
    False := by
  obtain ⟨hgr, hirr, hgen, hnotred⟩ := exists_flow_counterexample
    flowToW wToFlow flowToW_comp_wToFlow flowEquiv_symm_comp_flowToW
    v1 v2 v4 v1_mem v2_mem v4_mem v1_sq v1_mul_v4 v1_mul_v2_pow_ne_zero
    evalP1 evalP1_v4 ker_evalP1
  exact hnotred
    (@hclaim R _ _ 𝒜 _ 𝒜nat _ 𝒜nat_eq_iSup S _ _ 𝒮 _ 𝒮nat _ 𝒮nat_eq_iSup
      qAlg qAlg_surjective qAlg_graded qAlg_kill_nonzero qNat qNat_irrelevant rfl
      act act_induced FScheme ιF isFixedLocus_ιF
      smooth_proj_X smooth_proj_Y y_connected_component _ nonnegAlgS_spec
      𝒱 hgr flow_grading_spec hirr hgen)

end OMA.P_mo_55569

/-- Disproof of MO 55569: the scheme-theoretic flow-in locus `V = Proj (R ⊗_{R⁺} S)` for the
cubic scroll `X = Bl_p(ℙ²_ℂ) ⊆ ℙ⁴_ℂ` and its weight-zero fixed point `Y = Spec ℂ ↪ X^T` is
irreducible and generically reduced, yet non-reduced (it has an embedded point). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_55569.main) :=
  OMA.P_mo_55569.refute
