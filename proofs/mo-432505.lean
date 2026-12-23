import OMAStatements.S_mo_432505

namespace OMA.S_mo_432505

open Polynomial

open scoped QuadraticAlgebra

/-- The coordinate change `x ↦ 1 - x`. -/
noncomputable def sig : ℂ[X] := 1 - X

lemma sig_sig (p : ℂ[X]) : (p.comp sig).comp sig = p := by
  rw [Polynomial.comp_assoc]
  have : sig.comp sig = X := by simp [sig, Polynomial.sub_comp]
  rw [this, Polynomial.comp_X]

/-- The twisted map between the coordinate rings, when the branch polynomials correspond. -/
noncomputable def twist {n m : ℕ} (r : Fin n → ℂ) (s : Fin m → ℂ)
    (h : (branchPolynomial s).comp sig = branchPolynomial r) : CurveRing s →+* CurveRing r where
  toFun z := ⟨z.re.comp sig, z.im.comp sig⟩
  map_one' := by ext <;> simp
  map_mul' z w := by
    ext
    · simp [Polynomial.mul_comp, Polynomial.add_comp, h]
    · simp [Polynomial.mul_comp, Polynomial.add_comp]
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp [Polynomial.add_comp]

noncomputable def twistEquiv {n m : ℕ} (r : Fin n → ℂ) (s : Fin m → ℂ)
    (h : (branchPolynomial s).comp sig = branchPolynomial r)
    (h' : (branchPolynomial r).comp sig = branchPolynomial s) : CurveRing s ≃+* CurveRing r :=
  { twist r s h with
    invFun := twist s r h'
    left_inv := fun z => by ext <;> simp [twist, sig_sig]
    right_inv := fun z => by ext <;> simp [twist, sig_sig] }

lemma twist_C {n m : ℕ} (r : Fin n → ℂ) (s : Fin m → ℂ)
    (h : (branchPolynomial s).comp sig = branchPolynomial r)
    (h' : (branchPolynomial r).comp sig = branchPolynomial s) (c : ℂ) :
    twistEquiv r s h h' (algebraMap ℂ (CurveRing s) c) = algebraMap ℂ (CurveRing r) c := by
  apply QuadraticAlgebra.ext <;>
    simp [twistEquiv, twist, Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul]

noncomputable def fieldEquiv {n m : ℕ} (r : Fin n → ℂ) (s : Fin m → ℂ)
    (h : (branchPolynomial s).comp sig = branchPolynomial r)
    (h' : (branchPolynomial r).comp sig = branchPolynomial s) :
    CurveField s ≃ₐ[ℂ] CurveField r :=
  AlgEquiv.ofRingEquiv (f := IsFractionRing.ringEquivOfRingEquiv (twistEquiv r s h h'))
    (fun c => by
      change IsFractionRing.ringEquivOfRingEquiv (twistEquiv r s h h')
          (algebraMap (CurveRing s) (CurveField s) (algebraMap ℂ (CurveRing s) c)) =
        algebraMap (CurveRing r) (CurveField r) (algebraMap ℂ (CurveRing r) c)
      rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, twist_C])

def r0 : Fin 6 → ℂ := fun i => (i.val : ℂ) + 2
def s0 : Fin 6 → ℂ := fun i => 1 - ((i.val : ℂ) + 2)

lemma bp_comp {n : ℕ} (r s : Fin n → ℂ) (hs : ∀ i, s i = 1 - r i) (hn : Even n) :
    (branchPolynomial s).comp sig = branchPolynomial r := by
  unfold branchPolynomial
  rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.prod_comp]
  simp only [Polynomial.X_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.C_comp, sig, hs,
    Polynomial.C_sub, Polynomial.C_1]
  have : ∀ i, (1 - X - (1 - C (r i)) : ℂ[X]) = -(X - C (r i)) := fun i => by ring
  simp only [this, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hn.neg_one_pow, one_mul]
  ring

lemma main_false_aux :
    ¬ (Set.range r0 = Set.range s0) := by
  intro h
  have : r0 0 ∈ Set.range s0 := h ▸ Set.mem_range_self 0
  obtain ⟨j, hj⟩ := this
  have := congrArg Complex.re hj
  simp [r0, s0] at this
  have : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  linarith

theorem main_false :
    ¬ ∀ {n m : ℕ}, 5 ≤ n → 5 ≤ m → ∀ (r : Fin n → ℂ) (s : Fin m → ℂ),
      Function.Injective r → Function.Injective s →
      (∀ i, r i ≠ 0) → (∀ i, r i ≠ 1) → (∀ i, s i ≠ 0) → (∀ i, s i ≠ 1) →
      Nonempty (CurveField r ≃ₐ[ℂ] CurveField s) → Set.range r = Set.range s := by
  intro H
  have h1 : (branchPolynomial s0).comp sig = branchPolynomial r0 :=
    bp_comp r0 s0 (fun i => rfl) (by decide)
  have h2 : (branchPolynomial r0).comp sig = branchPolynomial s0 :=
    bp_comp s0 r0 (fun i => by simp [r0, s0]) (by decide)
  refine main_false_aux (H (by norm_num) (by norm_num) r0 s0 ?_ ?_ ?_ ?_ ?_ ?_
    ⟨(fieldEquiv r0 s0 h1 h2).symm⟩)
  · intro i j hij; simp [r0] at hij; exact Fin.ext (by exact_mod_cast hij)
  · intro i j hij; simp [s0] at hij; exact Fin.ext (by exact_mod_cast hij)
  · intro i h; have := congrArg Complex.re h; simp [r0] at this; linarith [(Nat.cast_nonneg i.val : (0:ℝ) ≤ i.val)]
  · intro i h; have := congrArg Complex.re h; simp [r0] at this; linarith [(Nat.cast_nonneg i.val : (0:ℝ) ≤ i.val)]
  · intro i h; have := congrArg Complex.re h; simp [s0] at this; linarith [(Nat.cast_nonneg i.val : (0:ℝ) ≤ i.val)]
  · intro i h; have := congrArg Complex.re h; simp [s0] at this; linarith [(Nat.cast_nonneg i.val : (0:ℝ) ≤ i.val)]


end OMA.S_mo_432505

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432505.main) := OMA.S_mo_432505.main_false
