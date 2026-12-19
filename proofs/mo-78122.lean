import OMAStatements.S_mo_78122

/-!
Proof of `OMA.S_mo_78122.main`:
For any prime `p` and `F = AlgebraicClosure (ZMod p)`, by Dirichlet's theorem we choose
an unbounded sequence of primes `r_i > 5` with `r_i ≡ -1 (mod p)`, and set
`G_i = GL₂(ZMod r_i)` acting on the `(r_i + 1)`-point projective line `ℙ¹(ZMod r_i)`.
Because `p ∣ r_i + 1`, the trivial submodule `1` sits inside the augmentation submodule `I`
of `F[ℙ¹(ZMod r_i)]`. Using finite Fourier inversion on the affine translations together
with diagonal scaling, `V_i := I / 1` is a simple `F[G_i]`-module of dimension `r_i - 1`.
Since `|G_i| ≤ r_i^4 ≤ (r_i - 1)^100`, we have `|G_i|^0.01 ≤ dim V_i`.
Finally, the natural 1-cocycle `g ↦ (g • δ_∞ - δ_∞) mod 1` does not split because every
elementary transvection in `SL₂(ZMod r_i)` is a commutator for `r_i > 5`, forcing any
splitting to be constant on `ℙ¹(ZMod r_i)`. Hence `H¹(G_i, V_i) ≠ 0`.
-/

namespace OMA.P_mo_78122

open scoped MonoidAlgebra
open Matrix

section ProjLine

/-- Nonzero vectors in `(ZMod r)²`. -/
abbrev NzVec (r : ℕ) := {v : Fin 2 → ZMod r // v ≠ 0}

instance instMulActionUnitsNzVec (r : ℕ) : MulAction (ZMod r)ˣ (NzVec r) where
  smul c v := ⟨(c : ZMod r) • v.1, fun h => v.2 (by
    have h1 := congrArg (fun w => (c⁻¹ : ZMod r) • w) h
    simpa [smul_smul, Units.inv_mul] using h1)⟩
  one_smul v := by
    apply Subtype.ext; ext i
    change ((1 : (ZMod r)ˣ) : ZMod r) * v.1 i = v.1 i
    simp
  mul_smul c d v := by
    apply Subtype.ext; ext i
    change ((c * d : (ZMod r)ˣ) : ZMod r) * v.1 i = (c : ZMod r) * ((d : ZMod r) * v.1 i)
    simp [mul_assoc]

/-- The projective line `ℙ¹(ZMod r)` as orbits of `(ZMod r)ˣ` on nonzero vectors. -/
abbrev P1 (r : ℕ) := Quotient (MulAction.orbitRel (ZMod r)ˣ (NzVec r))

/-- Explicit linear action of `GL₂(ZMod r)` on `ℙ¹(ZMod r)`. -/
noncomputable instance instMulActionGLP1 (r : ℕ) :
    MulAction (Matrix.GeneralLinearGroup (Fin 2) (ZMod r)) (P1 r) where
  smul g := Quotient.lift (fun v : NzVec r =>
    Quotient.mk (MulAction.orbitRel (ZMod r)ˣ (NzVec r)) ⟨g.1 *ᵥ v.1, fun h => v.2 (by
      have h1 := congrArg (fun w => (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod r)).1 *ᵥ w) h
      have hmul : (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod r)).1 * g.1 = 1 := by
        change (g⁻¹ * g).1 = 1
        simp
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1)⟩) (by
    rintro _ w ⟨c, rfl⟩
    refine Quotient.sound (s := MulAction.orbitRel (ZMod r)ˣ (NzVec r)) ⟨c, ?_⟩
    apply Subtype.ext
    change (c : ZMod r) • (g.1 *ᵥ w.1) = g.1 *ᵥ ((c : ZMod r) • w.1)
    rw [Matrix.mulVec_smul])
  one_smul x := by
    induction x using Quotient.inductionOn with
    | h v =>
      refine congrArg (Quotient.mk (MulAction.orbitRel (ZMod r)ˣ (NzVec r))) (Subtype.ext ?_)
      exact Matrix.one_mulVec v.1
  mul_smul g h x := by
    induction x using Quotient.inductionOn with
    | h v =>
      refine congrArg (Quotient.mk (MulAction.orbitRel (ZMod r)ˣ (NzVec r))) (Subtype.ext ?_)
      change (g.1 * h.1) *ᵥ v.1 = g.1 *ᵥ (h.1 *ᵥ v.1)
      rw [Matrix.mulVec_mulVec]

lemma p1_smul_mk (r : ℕ) (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod r)) (v : NzVec r) :
    g • (Quotient.mk (MulAction.orbitRel (ZMod r)ˣ (NzVec r)) v : P1 r) =
      Quotient.mk (MulAction.orbitRel (ZMod r)ˣ (NzVec r)) ⟨g.1 *ᵥ v.1, fun h => v.2 (by
        have h1 := congrArg (fun w => (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod r)).1 *ᵥ w) h
        have hmul : (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod r)).1 * g.1 = 1 := by
          change (g⁻¹ * g).1 = 1
          simp
        rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact h1)⟩ := rfl

/-- Equivalence `ℙ¹(ZMod r) ≃ Option (ZMod r)` when `r` is prime. -/
noncomputable def p1Equiv (r : ℕ) [Fact r.Prime] : P1 r ≃ Option (ZMod r) where
  toFun := Quotient.lift
    (fun v : NzVec r => if v.1 1 = 0 then none else some (v.1 0 / v.1 1))
    (by
      rintro _ w ⟨c, rfl⟩
      have hc : (c : ZMod r) ≠ 0 := c.ne_zero
      change (if (c : ZMod r) * w.1 1 = 0 then none else some ((c : ZMod r) * w.1 0 / ((c : ZMod r) * w.1 1))) =
        (if w.1 1 = 0 then none else some (w.1 0 / w.1 1))
      by_cases hw : w.1 1 = 0
      · simp [hw]
      · have hcw : (c : ZMod r) * w.1 1 ≠ 0 := mul_ne_zero hc hw
        simp only [hw, hcw, ↓reduceIte]
        congr 1
        rw [mul_div_mul_left _ _ hc])
  invFun
    | none => Quotient.mk (MulAction.orbitRel (ZMod r)ˣ (NzVec r)) ⟨![1, 0], fun h => by
        have := congrFun h 0
        simp at this⟩
    | some x => Quotient.mk (MulAction.orbitRel (ZMod r)ˣ (NzVec r)) ⟨![x, 1], fun h => by
        have := congrFun h 1
        simp at this⟩
  left_inv x := by
    induction x using Quotient.inductionOn with
    | h v =>
      dsimp
      by_cases hv1 : v.1 1 = 0
      · simp only [hv1, ↓reduceIte]
        have hv0 : v.1 0 ≠ 0 := by
          intro h0
          apply v.2
          ext i
          fin_cases i <;> simp [h0, hv1]
        refine Eq.symm (Quotient.sound (s := MulAction.orbitRel (ZMod r)ˣ (NzVec r))
          ⟨Units.mk0 (v.1 0) hv0, ?_⟩)
        apply Subtype.ext
        ext i
        change (v.1 0) * (![1, 0] : Fin 2 → ZMod r) i = v.1 i
        fin_cases i <;> simp [hv1]
      · simp only [hv1, ↓reduceIte]
        refine Eq.symm (Quotient.sound (s := MulAction.orbitRel (ZMod r)ˣ (NzVec r))
          ⟨Units.mk0 (v.1 1) hv1, ?_⟩)
        apply Subtype.ext
        ext i
        change (v.1 1) * (![v.1 0 / v.1 1, 1] : Fin 2 → ZMod r) i = v.1 i
        fin_cases i
        · simp [mul_div_cancel₀ _ hv1]
        · simp
  right_inv y := by
    cases y with
    | none => simp
    | some x => simp

noncomputable instance instFintypeP1 (r : ℕ) [Fact r.Prime] : Fintype (P1 r) :=
  Fintype.ofEquiv (Option (ZMod r)) (p1Equiv r).symm

lemma p1_card (r : ℕ) [Fact r.Prime] : Fintype.card (P1 r) = r + 1 := by
  rw [Fintype.card_congr (p1Equiv r), Fintype.card_option, ZMod.card]

noncomputable def infPt (r : ℕ) [Fact r.Prime] : P1 r := (p1Equiv r).symm none
noncomputable def affPt (r : ℕ) [Fact r.Prime] (x : ZMod r) : P1 r := (p1Equiv r).symm (some x)

lemma infPt_ne_affPt (r : ℕ) [Fact r.Prime] (x : ZMod r) : infPt r ≠ affPt r x := by
  intro h
  have := congrArg (p1Equiv r) h
  simp [infPt, affPt] at this

lemma affPt_injective (r : ℕ) [Fact r.Prime] : Function.Injective (affPt r) := by
  intro x y h
  have := congrArg (p1Equiv r) h
  simpa [affPt] using this

lemma p1_cases (r : ℕ) [Fact r.Prime] (q : P1 r) :
    q = infPt r ∨ ∃ x : ZMod r, q = affPt r x := by
  rcases h : p1Equiv r q with _ | x
  · left; simpa [infPt] using congrArg (p1Equiv r).symm h
  · right; exact ⟨x, by simpa [affPt] using congrArg (p1Equiv r).symm h⟩

lemma p1_sum_split {r : ℕ} [Fact r.Prime] {M : Type*} [AddCommMonoid M] (f : P1 r → M) :
    (∑ q : P1 r, f q) = f (infPt r) + ∑ x : ZMod r, f (affPt r x) := by
  rw [← Equiv.sum_comp (p1Equiv r).symm f, Fintype.sum_option]
  rfl

/-- Elementary upper triangular matrix `u(a) = !![1, a; 0, 1]` in `GL₂(ZMod r)`. -/
def uMat (r : ℕ) [Fact r.Prime] (a : ZMod r) : Matrix.GeneralLinearGroup (Fin 2) (ZMod r) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, a; 0, 1] (by simp)

/-- Elementary lower triangular matrix `l(b) = !![1, 0; b, 1]` in `GL₂(ZMod r)`. -/
def lMat (r : ℕ) [Fact r.Prime] (b : ZMod r) : Matrix.GeneralLinearGroup (Fin 2) (ZMod r) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; b, 1] (by simp)

/-- Diagonal torus element `t(c) = !![c, 0; 0, 1]` in `GL₂(ZMod r)`. -/
def tMat (r : ℕ) [Fact r.Prime] (c : (ZMod r)ˣ) : Matrix.GeneralLinearGroup (Fin 2) (ZMod r) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(c : ZMod r), 0; 0, 1] (by simp [c.ne_zero])

/-- Semisimple diagonal element `t₂(c) = !![c, 0; 0, c⁻¹]` in `GL₂(ZMod r)`. -/
def dMat (r : ℕ) [Fact r.Prime] (c : (ZMod r)ˣ) : Matrix.GeneralLinearGroup (Fin 2) (ZMod r) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(c : ZMod r), 0; 0, (c⁻¹ : ZMod r)]
    (by simp [Matrix.det_fin_two, -ZMod.inv_coe_unit])

lemma uMat_inj (r : ℕ) [Fact r.Prime] : Function.Injective (uMat r) := by
  intro a b h
  have := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (ZMod r) => g.1 0 1) h
  simpa [uMat] using this

lemma uMat_mul (r : ℕ) [Fact r.Prime] (a b : ZMod r) : uMat r a * uMat r b = uMat r (a + b) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uMat, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma uMat_inv (r : ℕ) [Fact r.Prime] (a : ZMod r) : (uMat r a)⁻¹ = uMat r (-a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [uMat_mul, add_neg_cancel]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uMat]

lemma uMat_smul_inf (r : ℕ) [Fact r.Prime] (a : ZMod r) : uMat r a • infPt r = infPt r := by
  apply (p1Equiv r).injective
  simp only [infPt, Equiv.apply_symm_apply]
  change (p1Equiv r) (uMat r a • Quotient.mk (MulAction.orbitRel (ZMod r)ˣ (NzVec r)) ⟨![1, 0], _⟩) = none
  rw [p1_smul_mk]
  simp [p1Equiv, uMat]

lemma uMat_smul_aff (r : ℕ) [Fact r.Prime] (a x : ZMod r) :
    uMat r a • affPt r x = affPt r (x + a) := by
  apply (p1Equiv r).injective
  simp only [affPt, Equiv.apply_symm_apply]
  change (p1Equiv r) (uMat r a • Quotient.mk (MulAction.orbitRel (ZMod r)ˣ (NzVec r)) ⟨![x, 1], _⟩) = some (x + a)
  rw [p1_smul_mk]
  simp [p1Equiv, uMat, add_comm]

lemma uMat_inv_smul_inf (r : ℕ) [Fact r.Prime] (a : ZMod r) : (uMat r a)⁻¹ • infPt r = infPt r := by
  have h := congrArg (fun q => (uMat r a)⁻¹ • q) (uMat_smul_inf r a)
  rw [inv_smul_smul] at h
  exact h.symm

lemma uMat_inv_smul_aff (r : ℕ) [Fact r.Prime] (a x : ZMod r) :
    (uMat r a)⁻¹ • affPt r x = affPt r (x - a) := by
  have h := congrArg (fun q => (uMat r a)⁻¹ • q) (uMat_smul_aff r a (x - a))
  rw [inv_smul_smul, sub_add_cancel] at h
  exact h.symm

lemma tMat_smul_inf (r : ℕ) [Fact r.Prime] (c : (ZMod r)ˣ) : tMat r c • infPt r = infPt r := by
  apply (p1Equiv r).injective
  simp only [infPt, Equiv.apply_symm_apply]
  change (p1Equiv r) (tMat r c • Quotient.mk (MulAction.orbitRel (ZMod r)ˣ (NzVec r)) ⟨![1, 0], _⟩) = none
  rw [p1_smul_mk]
  simp [p1Equiv, tMat]

lemma tMat_smul_aff (r : ℕ) [Fact r.Prime] (c : (ZMod r)ˣ) (x : ZMod r) :
    tMat r c • affPt r x = affPt r ((c : ZMod r) * x) := by
  apply (p1Equiv r).injective
  simp only [affPt, Equiv.apply_symm_apply]
  change (p1Equiv r) (tMat r c • Quotient.mk (MulAction.orbitRel (ZMod r)ˣ (NzVec r)) ⟨![x, 1], _⟩) =
    some ((c : ZMod r) * x)
  rw [p1_smul_mk]
  simp [p1Equiv, tMat, mul_comm]

lemma tMat_inv_smul_inf (r : ℕ) [Fact r.Prime] (c : (ZMod r)ˣ) :
    (tMat r c)⁻¹ • infPt r = infPt r := by
  have h := congrArg (fun q => (tMat r c)⁻¹ • q) (tMat_smul_inf r c)
  rw [inv_smul_smul] at h
  exact h.symm

lemma tMat_inv_smul_aff (r : ℕ) [Fact r.Prime] (c : (ZMod r)ˣ) (x : ZMod r) :
    (tMat r c)⁻¹ • affPt r x = affPt r ((c⁻¹ : ZMod r) * x) := by
  have h := congrArg (fun q => (tMat r c)⁻¹ • q) (tMat_smul_aff r c ((c⁻¹ : ZMod r) * x))
  have hcancel : (c : ZMod r) * ((c⁻¹ : ZMod r) * x) = x := by
    rw [← mul_assoc, mul_inv_cancel₀ c.ne_zero, one_mul]
  rw [inv_smul_smul, hcancel] at h
  exact h.symm

lemma uMat_commutator (r : ℕ) [Fact r.Prime] (c : (ZMod r)ˣ) (a : ZMod r) :
    dMat r c * uMat r a * (dMat r c)⁻¹ * (uMat r a)⁻¹ =
      uMat r (((c : ZMod r) ^ 2 - 1) * a) := by
  have hinv_d : (dMat r c)⁻¹ = dMat r c⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dMat, Matrix.mul_apply, Fin.sum_univ_two, -ZMod.inv_coe_unit]
  rw [hinv_d, uMat_inv]
  apply Units.ext
  ext i j
  (fin_cases i <;> fin_cases j <;>
    simp [dMat, uMat, Matrix.mul_apply, Fin.sum_univ_two, -ZMod.inv_coe_unit])
  ring

lemma lMat_commutator (r : ℕ) [Fact r.Prime] (c : (ZMod r)ˣ) (b : ZMod r) :
    (dMat r c)⁻¹ * lMat r b * dMat r c * (lMat r b)⁻¹ =
      lMat r (((c : ZMod r) ^ 2 - 1) * b) := by
  have hinv_d : (dMat r c)⁻¹ = dMat r c⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dMat, Matrix.mul_apply, Fin.sum_univ_two, -ZMod.inv_coe_unit]
  have hinv_l : (lMat r b)⁻¹ = lMat r (-b) := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lMat, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv_d, hinv_l]
  apply Units.ext
  ext i j
  (fin_cases i <;> fin_cases j <;>
    simp [dMat, lMat, Matrix.mul_apply, Fin.sum_univ_two, -ZMod.inv_coe_unit])
  ring

/-- Weyl element `w = !![0, -1; 1, 0]` as a product `l(1) * u(-1) * l(1)`. -/
def wSL (r : ℕ) [Fact r.Prime] : Matrix.GeneralLinearGroup (Fin 2) (ZMod r) :=
  lMat r 1 * uMat r (-1) * lMat r 1

lemma wSL_smul_inf (r : ℕ) [Fact r.Prime] : wSL r • infPt r = affPt r 0 := by
  apply (p1Equiv r).injective
  simp only [affPt, Equiv.apply_symm_apply]
  change (p1Equiv r) (wSL r • Quotient.mk (MulAction.orbitRel (ZMod r)ˣ (NzVec r)) ⟨![1, 0], _⟩) = some 0
  rw [p1_smul_mk]
  have hw : (wSL r).1 = !![0, -1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [wSL, lMat, uMat, Matrix.mul_apply, Fin.sum_univ_two]
  simp [p1Equiv, hw]

lemma ux_wSL_inv_smul_aff (r : ℕ) [Fact r.Prime] (x : ZMod r) :
    (uMat r x * wSL r)⁻¹ • affPt r x = infPt r := by
  have h : (uMat r x * wSL r) • infPt r = affPt r x := by
    rw [mul_smul, wSL_smul_inf, uMat_smul_aff, zero_add]
  have h2 := congrArg (fun q => (uMat r x * wSL r)⁻¹ • q) h
  rw [inv_smul_smul] at h2
  exact h2.symm

end ProjLine

section RepAndCohomology

variable {p r : ℕ} [Fact p.Prime] [Fact r.Prime]

/-- Permutation module `F[ℙ¹(ZMod r)]` as functions `P1 r → F`. -/
abbrev PermFun (F : Type) (r : ℕ) := P1 r → F

noncomputable instance instDistribMulActionPermFun (F : Type) [Field F] (r : ℕ) [Fact r.Prime] :
    DistribMulAction (Matrix.GeneralLinearGroup (Fin 2) (ZMod r)) (PermFun F r) where
  smul g f q := f (g⁻¹ • q)
  one_smul f := by
    ext q
    change f ((1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod r))⁻¹ • q) = f q
    simp
  mul_smul g h f := by
    ext q
    change f ((g * h)⁻¹ • q) = f (h⁻¹ • g⁻¹ • q)
    rw [_root_.mul_inv_rev, mul_smul]
  smul_zero g := by ext q; rfl
  smul_add g f₁ f₂ := by ext q; rfl

instance instSMulCommClassPermFun (F : Type) [Field F] (r : ℕ) [Fact r.Prime] :
    SMulCommClass (Matrix.GeneralLinearGroup (Fin 2) (ZMod r)) F (PermFun F r) where
  smul_comm g a f := by ext q; rfl

/-- Augmentation functional `Σ f = ∑_{q ∈ ℙ¹} f q`. -/
noncomputable def augMap (F : Type) [Field F] (r : ℕ) [Fact r.Prime] : PermFun F r →ₗ[F] F where
  toFun f := ∑ q : P1 r, f q
  map_add' f₁ f₂ := Finset.sum_add_distrib
  map_smul' a f := by simp [Finset.mul_sum]

lemma augMap_smul (F : Type) [Field F] (r : ℕ) [Fact r.Prime]
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod r)) (f : PermFun F r) :
    augMap F r (g • f) = augMap F r f := by
  let e : P1 r ≃ P1 r := MulAction.toPerm g⁻¹
  change ∑ q : P1 r, f (e q) = ∑ q : P1 r, f q
  exact Fintype.sum_equiv e (fun q => f (e q)) f (fun _ => rfl)

lemma augMap_surjective (F : Type) [Field F] (r : ℕ) [Fact r.Prime] :
    Function.Surjective (augMap F r) := by
  classical
  intro c
  refine ⟨c • Pi.single (infPt r) 1, ?_⟩
  simp [augMap]

/-- Augmentation kernel `I = ker(augMap)`. -/
noncomputable def augKer (F : Type) [Field F] (r : ℕ) [Fact r.Prime] : Submodule F (PermFun F r) :=
  LinearMap.ker (augMap F r)

noncomputable instance instDistribMulActionAugKer (F : Type) [Field F] (r : ℕ) [Fact r.Prime] :
    DistribMulAction (Matrix.GeneralLinearGroup (Fin 2) (ZMod r)) (augKer F r) where
  smul g f := ⟨g • f.1, by
    change augMap F r (g • f.1) = 0
    rw [augMap_smul]
    exact f.2⟩
  one_smul f := Subtype.ext (one_smul _ f.1)
  mul_smul g h f := Subtype.ext (mul_smul g h f.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g f₁ f₂ := Subtype.ext (smul_add g f₁.1 f₂.1)

instance instSMulCommClassAugKer (F : Type) [Field F] (r : ℕ) [Fact r.Prime] :
    SMulCommClass (Matrix.GeneralLinearGroup (Fin 2) (ZMod r)) F (augKer F r) where
  smul_comm g a f := Subtype.ext (smul_comm g a f.1)

/-- Constant function `1` on `ℙ¹(ZMod r)`. -/
def constFun (F : Type) [Field F] (r : ℕ) : PermFun F r := fun _ => 1

omit [Fact p.Prime] in
lemma constFun_mem_augKer (F : Type) [Field F] [CharP F p] (hdvd : p ∣ r + 1) :
    constFun F r ∈ augKer F r := by
  rw [augKer, LinearMap.mem_ker, augMap]
  dsimp [constFun]
  rw [Finset.sum_const, Finset.card_univ, p1_card, nsmul_eq_mul, mul_one]
  exact (CharP.cast_eq_zero_iff F p (r + 1)).mpr hdvd

/-- The `1`-dimensional trivial submodule `F · 1 ⊆ augKer`. -/
noncomputable def constSub (F : Type) [Field F] [CharP F p] (hdvd : p ∣ r + 1) :
    Submodule F (augKer F r) :=
  Submodule.span F {⟨constFun F r, constFun_mem_augKer (p := p) F hdvd⟩}

omit [Fact p.Prime] in
lemma constSub_smul (F : Type) [Field F] [CharP F p] (hdvd : p ∣ r + 1)
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod r))
    {x : augKer F r} (hx : x ∈ constSub (p := p) F hdvd) :
    g • x ∈ constSub (p := p) F hdvd := by
  rw [constSub, Submodule.mem_span_singleton] at hx ⊢
  rcases hx with ⟨a, rfl⟩
  refine ⟨a, ?_⟩
  rw [smul_comm]
  congr 1

/-- Quotient module `V = augKer / (F · 1)`. -/
abbrev SimpleQuot (p r : ℕ) [Fact p.Prime] [Fact r.Prime] (F : Type) [Field F] [CharP F p]
    (hdvd : p ∣ r + 1) :=
  augKer F r ⧸ constSub (p := p) F hdvd

noncomputable instance instDistribMulActionSimpleQuot (F : Type) [Field F] [CharP F p]
    (hdvd : p ∣ r + 1) :
    DistribMulAction (Matrix.GeneralLinearGroup (Fin 2) (ZMod r)) (SimpleQuot p r F hdvd) where
  smul g := Submodule.mapQ (constSub (p := p) F hdvd) (constSub (p := p) F hdvd)
    (DistribSMul.toLinearMap F (augKer F r) g)
    (fun x hx => constSub_smul (p := p) F hdvd g hx)
  one_smul x := by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      change Submodule.Quotient.mk ((1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod r)) • x) =
        Submodule.Quotient.mk x
      rw [one_smul]
  mul_smul g h x := by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      change Submodule.Quotient.mk ((g * h) • x) =
        Submodule.Quotient.mk (g • (h • x))
      rw [mul_smul]
  smul_zero g := map_zero _
  smul_add g x y := map_add _ x y

instance instSMulCommClassSimpleQuot (F : Type) [Field F] [CharP F p] (hdvd : p ∣ r + 1) :
    SMulCommClass (Matrix.GeneralLinearGroup (Fin 2) (ZMod r)) F (SimpleQuot p r F hdvd) where
  smul_comm g a x := by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      change Submodule.Quotient.mk (g • (a • x)) = a • Submodule.Quotient.mk (g • x)
      rw [smul_comm]
      rfl

/-- `finrank F (SimpleQuot p r F hdvd) = r - 1`. -/
lemma simpleQuot_finrank (F : Type) [Field F] [CharP F p] (hdvd : p ∣ r + 1) :
    Module.finrank F (SimpleQuot p r F hdvd) = r - 1 := by
  have hE : Module.finrank F (PermFun F r) = r + 1 := by
    rw [Module.finrank_fintype_fun_eq_card, p1_card]
  have hker_add := LinearMap.finrank_range_add_finrank_ker (augMap F r)
  have hrng : Module.finrank F (LinearMap.range (augMap F r)) = 1 := by
    rw [LinearMap.range_eq_top.mpr (augMap_surjective F r), finrank_top, Module.finrank_self]
  have hI : Module.finrank F (augKer F r) = r := by
    rw [hrng, hE] at hker_add
    change 1 + Module.finrank F (augKer F r) = r + 1 at hker_add
    omega
  have hC : Module.finrank F (constSub (p := p) F hdvd) = 1 := by
    rw [constSub, finrank_span_singleton]
    intro h0
    have := congrFun (congrArg Subtype.val h0) (infPt r)
    simp [constFun] at this
  have hquot : Module.finrank F (SimpleQuot p r F hdvd) +
      Module.finrank F (constSub (p := p) F hdvd) = Module.finrank F (augKer F r) :=
    Submodule.finrank_quotient_add_finrank (constSub (p := p) F hdvd)
  rw [hC, hI] at hquot
  have hr1 : 1 ≤ r := (Fact.out : r.Prime).one_lt.le
  omega

/-- Existence of a primitive `r`-th root of unity in an algebraically closed field `F`
when `p ∣ r + 1` (so `(r : F) ≠ 0`). -/
lemma exists_primitive_root_of_dvd (F : Type) [Field F] [IsAlgClosed F] [CharP F p]
    (hdvd : p ∣ r + 1) : ∃ ζ : F, IsPrimitiveRoot ζ r := by
  have hr_prime : r.Prime := Fact.out
  have hp_prime : p.Prime := Fact.out
  have hndvd : ¬ p ∣ r := by
    intro hpr
    have hd1 : p ∣ 1 := (Nat.dvd_add_right hpr).mp hdvd
    exact hp_prime.not_dvd_one hd1
  have hrF : (r : F) ≠ 0 := by
    rwa [Ne, CharP.cast_eq_zero_iff F p r]
  let P : Polynomial F := ∑ i ∈ Finset.range r, Polynomial.X ^ i
  have hP_deg : 0 < P.natDegree := by
    have hr2 : 2 ≤ r := hr_prime.two_le
    have hcoeff : P.coeff (r - 1) = 1 := by
      simp [P, Finset.mem_range, show r - 1 < r by omega]
    have hge : r - 1 ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
    omega
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root P (Polynomial.natDegree_pos_iff_degree_pos.mp hP_deg).ne'
  have hζ_sum : ∑ i ∈ Finset.range r, ζ ^ i = 0 := by
    simpa [P, Polynomial.eval_finsetSum] using hζ
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [h1] at hζ_sum
    simp at hζ_sum
    exact hrF hζ_sum
  have hζ_pow : ζ ^ r = 1 := by
    have hmul : (ζ - 1) * (∑ i ∈ Finset.range r, ζ ^ i) = ζ ^ r - 1 := by
      simpa using mul_geom_sum ζ r
    rw [hζ_sum, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  refine ⟨ζ, ⟨hζ_pow, fun l hl => ?_⟩⟩
  by_contra hnd
  have heq1 : ζ = 1 := by
    have ho : orderOf ζ ∣ r := orderOf_dvd_of_pow_eq_one hζ_pow
    rcases hr_prime.eq_one_or_self_of_dvd _ ho with h1 | hr_o
    · simpa [orderOf_eq_one_iff] using h1
    · have hl_o : orderOf ζ ∣ l := orderOf_dvd_of_pow_eq_one hl
      rw [hr_o] at hl_o
      exact absurd hl_o hnd
  exact hζ_ne1 heq1

/-- Orthogonality of geometric sums for a primitive `r`-th root of unity. -/
lemma root_sum_eq_zero {F : Type} [Field F] {ζ : F} (hζ : IsPrimitiveRoot ζ r)
    {a : ZMod r} (ha : a ≠ 0) :
    (∑ x : ZMod r, ζ ^ (a * x).val) = 0 := by
  have hr_prime : r.Prime := Fact.out
  let e : ZMod r ≃ ZMod r := Equiv.mulLeft₀ a ha
  have hsum_eq : (∑ x : ZMod r, ζ ^ (a * x).val) = ∑ y : ZMod r, ζ ^ y.val :=
    Fintype.sum_equiv e (fun x => ζ ^ (a * x).val) (fun y => ζ ^ y.val) (fun x => rfl)
  let eFin : ZMod r ≃ Fin r :=
    { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      invFun := fun i => (i : ZMod r)
      left_inv := fun x => ZMod.natCast_zmod_val x
      right_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
  have hsum_range : (∑ y : ZMod r, ζ ^ y.val) = ∑ i ∈ Finset.range r, ζ ^ i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv eFin (fun y : ZMod r => ζ ^ y.val) (fun i : Fin r => ζ ^ (i : ℕ))
      (fun _ => rfl)
  rw [hsum_eq, hsum_range]
  have hζ1 : ζ ≠ 1 := hζ.ne_one hr_prime.one_lt
  have h0 : (ζ - 1) * ∑ i ∈ Finset.range r, ζ ^ i = 0 := by
    rw [mul_geom_sum, hζ.pow_eq_one, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hζ1)

/-- `SimpleQuot p r F hdvd` is a simple `F[GL₂(ZMod r)]`-module when `F` is algebraically
closed of characteristic `p` and `p ∣ r + 1`. -/
lemma simpleQuot_isSimple (F : Type) [Field F] [IsAlgClosed F] [CharP F p]
    (hdvd : p ∣ r + 1) :
    IsSimpleModule F[Matrix.GeneralLinearGroup (Fin 2) (ZMod r)]
      (Rep.ofDistribMulAction F (Matrix.GeneralLinearGroup (Fin 2) (ZMod r))
        (SimpleQuot p r F hdvd)).ρ.asModule := by
  have hr_prime : r.Prime := Fact.out
  have hp_prime : p.Prime := Fact.out
  let Vrep := Rep.ofDistribMulAction F (Matrix.GeneralLinearGroup (Fin 2) (ZMod r))
    (SimpleQuot p r F hdvd)
  have hndvd : ¬ p ∣ r := by
    intro hpr
    exact hp_prime.not_dvd_one ((Nat.dvd_add_right hpr).mp hdvd)
  have hrF : (r : F) ≠ 0 := by
    rwa [Ne, CharP.cast_eq_zero_iff F p r]
  have hV_nontriv : Nontrivial (SimpleQuot p r F hdvd) := by
    have hfin : 0 < Module.finrank F (SimpleQuot p r F hdvd) := by
      rw [simpleQuot_finrank (p := p) F hdvd]
      have := hr_prime.two_le
      omega
    exact Module.nontrivial_of_finrank_pos (R := F) hfin
  have hMod_nontriv : Nontrivial Vrep.ρ.asModule := hV_nontriv
  rw [isSimpleModule_iff]
  refine ⟨fun N => ?_⟩
  -- Pull back the `F[G]`-submodule `N` to a `G`-invariant `F`-submodule `M` of `augKer`
  let S : Submodule F (SimpleQuot p r F hdvd) :=
    { carrier := {x | Vrep.ρ.asModuleEquiv.symm x ∈ N}
      zero_mem' := by
        change Vrep.ρ.asModuleEquiv.symm 0 ∈ N
        erw [map_zero]
        exact N.zero_mem
      add_mem' := fun hx hy => N.add_mem hx hy
      smul_mem' := fun c x hx => by
        change Vrep.ρ.asModuleEquiv.symm (c • x) ∈ N
        erw [Representation.asModuleEquiv_symm_map_smul]
        exact N.smul_mem _ hx }
  have hS_G : ∀ (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod r))
      {x : SimpleQuot p r F hdvd}, x ∈ S → g • x ∈ S := by
    intro g x hx
    change Vrep.ρ.asModuleEquiv.symm (Vrep.ρ g x) ∈ N
    erw [Representation.asModuleEquiv_symm_map_rho]
    exact N.smul_mem _ hx
  let M : Submodule F (augKer F r) := S.comap (constSub (p := p) F hdvd).mkQ
  have hC_le_M : constSub (p := p) F hdvd ≤ M := by
    intro x hx
    change (constSub (p := p) F hdvd).mkQ x ∈ S
    change Submodule.Quotient.mk x ∈ S
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hx]
    exact S.zero_mem
  have hM_G : ∀ (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod r)) {x : augKer F r},
      x ∈ M → g • x ∈ M := by
    intro g x hx
    change (constSub (p := p) F hdvd).mkQ (g • x) ∈ S
    have hmk : (constSub (p := p) F hdvd).mkQ (g • x) =
        g • (constSub (p := p) F hdvd).mkQ x := rfl
    rw [hmk]
    exact hS_G g hx
  by_cases hMC : M = constSub (p := p) F hdvd
  · left
    ext y
    simp only [Submodule.mem_bot]
    constructor
    · intro hy
      have hxS : Vrep.ρ.asModuleEquiv y ∈ S := by
        change Vrep.ρ.asModuleEquiv.symm (Vrep.ρ.asModuleEquiv y) ∈ N
        simpa using hy
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (Vrep.ρ.asModuleEquiv y)
      have hxM : x ∈ M := by
        change Submodule.Quotient.mk x ∈ S
        rwa [hx]
      rw [hMC] at hxM
      have hz : Submodule.Quotient.mk x = (0 : SimpleQuot p r F hdvd) :=
        (Submodule.Quotient.mk_eq_zero _).mpr hxM
      exact Vrep.ρ.asModuleEquiv.injective (by rw [← hx, hz, map_zero]; rfl)
    · rintro rfl
      exact N.zero_mem
  · right
    -- `constSub < M ≤ ⊤`: use Fourier inversion on `ℙ¹ \ {∞}` to prove `M = ⊤`
    have h_exists_g : ∃ g : augKer F r, g ∈ M ∧ g.1 (infPt r) = 0 ∧ g.1 ≠ 0 := by
      have hnot : ¬ M ≤ constSub (p := p) F hdvd := fun h => hMC (le_antisymm h hC_le_M)
      obtain ⟨f, hfM, hfC⟩ := SetLike.not_le_iff_exists.mp hnot
      let c_inf : augKer F r := ⟨constFun F r, constFun_mem_augKer (p := p) F hdvd⟩
      have hc_mem : f.1 (infPt r) • c_inf ∈ M :=
        hC_le_M (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      refine ⟨f - f.1 (infPt r) • c_inf, M.sub_mem hfM hc_mem, ?_, ?_⟩
      · simp [c_inf, constFun]
      · intro h0
        apply hfC
        have hsub : f = f.1 (infPt r) • c_inf := sub_eq_zero.mp (Subtype.ext h0)
        rw [hsub]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    obtain ⟨g, hgM, hg_inf, hg_ne⟩ := h_exists_g
    obtain ⟨ζ, hζ⟩ := exists_primitive_root_of_dvd (p := p) F hdvd
    -- Note `ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val` since `ζ ^ r = 1`
    have hζ_zmod_add : ∀ a b : ZMod r, ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
      intro a b
      have hdiv : r * ((a.val + b.val) / r) + (a.val + b.val) % r = a.val + b.val :=
        Nat.div_add_mod (a.val + b.val) r
      calc ζ ^ (a + b).val = ζ ^ ((a.val + b.val) % r) := by rw [ZMod.val_add]
        _ = (ζ ^ r) ^ ((a.val + b.val) / r) * ζ ^ ((a.val + b.val) % r) := by
            rw [hζ.pow_eq_one, one_pow, one_mul]
        _ = ζ ^ (r * ((a.val + b.val) / r) + (a.val + b.val) % r) := by
            rw [pow_add, pow_mul]
        _ = ζ ^ (a.val + b.val) := by rw [hdiv]
        _ = ζ ^ a.val * ζ ^ b.val := pow_add _ _ _
    have hζ_zmod_neg : ∀ a : ZMod r, ζ ^ (-a).val = (ζ ^ a.val)⁻¹ := by
      intro a
      apply eq_inv_of_mul_eq_one_left
      rw [← hζ_zmod_add, neg_add_cancel, ZMod.val_zero, pow_zero]
    -- Define the Fourier mode `e_a` in `augKer F r` for `a ≠ 0`
    let eMode : ∀ a : ZMod r, a ≠ 0 → augKer F r := fun a ha =>
      ⟨fun q => match p1Equiv r q with | none => 0 | some x => ζ ^ (a * x).val, by
        change augMap F r _ = 0
        dsimp [augMap]
        rw [p1_sum_split]
        simp only [infPt, affPt, Equiv.apply_symm_apply, zero_add]
        exact root_sum_eq_zero hζ ha⟩
    -- Project `g` onto some nonzero Fourier mode `eMode a ha`
    have h_mode_exists : ∃ (a : ZMod r) (ha : a ≠ 0), eMode a ha ∈ M := by
      let coeff : ZMod r → F := fun a => ∑ y : ZMod r, ζ ^ ((-a * y).val) * g.1 (affPt r y)
      have hc0 : coeff 0 = 0 := by
        have hsum := g.2
        change augMap F r g.1 = 0 at hsum
        dsimp [augMap] at hsum
        rw [p1_sum_split, hg_inf, zero_add] at hsum
        simpa [coeff] using hsum
      have h_fourier_g : ∀ x : ZMod r,
          ∑ a : ZMod r, coeff a * ζ ^ (a * x).val = (r : F) * g.1 (affPt r x) := by
        intro x
        simp only [coeff, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hterm : ∀ y : ZMod r,
            (∑ a : ZMod r, ζ ^ (-a * y).val * g.1 (affPt r y) * ζ ^ (a * x).val) =
              if y = x then (r : F) * g.1 (affPt r x) else 0 := by
          intro y
          have h1 : ∀ a : ZMod r,
              ζ ^ (-a * y).val * g.1 (affPt r y) * ζ ^ (a * x).val =
                g.1 (affPt r y) * ζ ^ (a * (x - y)).val := by
            intro a
            rw [mul_right_comm, mul_comm (ζ ^ (-a * y).val * ζ ^ (a * x).val), ← hζ_zmod_add]
            congr 2
            ring
          simp_rw [h1, ← Finset.mul_sum]
          by_cases hyx : y = x
          · subst hyx
            simp [sub_self, ZMod.card, mul_comm]
          · have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
            have hsum0 : (∑ a : ZMod r, ζ ^ (a * (x - y)).val) = 0 := by
              have := root_sum_eq_zero hζ hxy0
              simpa [mul_comm] using this
            simp [hyx, hsum0]
        simp_rw [hterm]
        simp
      have hcoeff_ne : ∃ a : ZMod r, a ≠ 0 ∧ coeff a ≠ 0 := by
        by_contra h_all0
        push Not at h_all0
        apply hg_ne
        ext q
        rcases p1_cases r q with rfl | ⟨x, rfl⟩
        · exact hg_inf
        · have hsum0 : ∑ a : ZMod r, coeff a * ζ ^ (a * x).val = 0 := by
            refine Finset.sum_eq_zero fun a _ => ?_
            by_cases ha : a = 0
            · subst ha; simp [hc0]
            · simp [h_all0 a ha]
          rw [h_fourier_g x] at hsum0
          exact (mul_eq_zero.mp hsum0).resolve_left hrF
      obtain ⟨a, ha0, hca_ne⟩ := hcoeff_ne
      let Pa_g : augKer F r := ∑ b : ZMod r, ζ ^ (a * b).val • (uMat r b • g)
      have hPa_mem : Pa_g ∈ M := M.sum_mem fun b _ => M.smul_mem _ (hM_G (uMat r b) hgM)
      have hPa_eq : Pa_g = coeff a • eMode a ha0 := by
        ext q
        simp only [Pa_g, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        rcases p1_cases r q with rfl | ⟨x, rfl⟩
        · have hq0 : ∀ b : ZMod r, (uMat r b • g).1 (infPt r) = 0 := fun b => by
            change g.1 ((uMat r b)⁻¹ • infPt r) = 0
            rw [uMat_inv_smul_inf]
            exact hg_inf
          simp_rw [hq0, mul_zero, Finset.sum_const_zero]
          simp [eMode, infPt]
        · have hterm : ∀ b : ZMod r,
              ζ ^ (a * b).val * (uMat r b • g).1 (affPt r x) =
                ζ ^ (a * b).val * g.1 (affPt r (x - b)) := fun b => by
            congr 1
            change g.1 ((uMat r b)⁻¹ • affPt r x) = _
            rw [uMat_inv_smul_aff]
          simp_rw [hterm]
          let sub_x : ZMod r ≃ ZMod r := Equiv.subLeft x
          have hsum_x : (∑ b : ZMod r, ζ ^ (a * b).val * g.1 (affPt r (x - b))) =
              ∑ y : ZMod r, ζ ^ (a * (x - y)).val * g.1 (affPt r y) :=
            Fintype.sum_equiv sub_x _ _ (fun b => by simp [sub_x])
          rw [hsum_x]
          simp only [eMode, affPt, Equiv.apply_symm_apply, coeff, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_assoc, mul_comm (g.1 _), ← mul_assoc]
          congr 1
          rw [← hζ_zmod_add]
          congr 2
          ring
      refine ⟨a, ha0, ?_⟩
      rw [hPa_eq] at hPa_mem
      have := M.smul_mem (coeff a)⁻¹ hPa_mem
      simpa [hca_ne] using this
    -- All nonzero Fourier modes lie in `M` by `tMat` transitivity
    obtain ⟨a₀, ha₀, he₀⟩ := h_mode_exists
    have h_all_modes : ∀ (b : ZMod r) (hb : b ≠ 0), eMode b hb ∈ M := by
      intro b hb
      let c : (ZMod r)ˣ := Units.mk0 (a₀ * b⁻¹) (mul_ne_zero ha₀ (inv_ne_zero hb))
      have htc := hM_G (tMat r c) he₀
      have h_eq : tMat r c • eMode a₀ ha₀ = eMode b hb := by
        ext q
        rcases p1_cases r q with rfl | ⟨x, rfl⟩
        · change (eMode a₀ ha₀).1 ((tMat r c)⁻¹ • infPt r) = (eMode b hb).1 (infPt r)
          rw [tMat_inv_smul_inf]
          simp [eMode, infPt]
        · change (eMode a₀ ha₀).1 ((tMat r c)⁻¹ • affPt r x) = (eMode b hb).1 (affPt r x)
          rw [tMat_inv_smul_aff]
          simp only [eMode, affPt, Equiv.apply_symm_apply]
          congr 2
          have hcb : (c⁻¹ : ZMod r) = a₀⁻¹ * b := by
            have hc_val : (c : ZMod r) = a₀ * b⁻¹ := rfl
            rw [hc_val]
            field_simp [ha₀, hb]
          rw [← mul_assoc, mul_comm a₀ (c⁻¹ : ZMod r), hcb]
          field_simp [ha₀]
      rwa [h_eq] at htc
    -- Every `h ∈ augKer F r` is in `M` by subtracting `(h infPt) • constFun` and Fourier inversion
    have hM_top : M = ⊤ := by
      rw [eq_top_iff]
      intro h _
      let c_inf : augKer F r := ⟨constFun F r, constFun_mem_augKer (p := p) F hdvd⟩
      have hc_mem : h.1 (infPt r) • c_inf ∈ M :=
        hC_le_M (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      let h' : augKer F r := h - h.1 (infPt r) • c_inf
      have hh'_inf : h'.1 (infPt r) = 0 := by simp [h', c_inf, constFun]
      let coeff_h : ZMod r → F := fun b => ∑ y : ZMod r, ζ ^ ((-b * y).val) * h'.1 (affPt r y)
      have hc0_h : coeff_h 0 = 0 := by
        have hsum := h'.2
        change augMap F r h'.1 = 0 at hsum
        dsimp [augMap] at hsum
        rw [p1_sum_split, hh'_inf, zero_add] at hsum
        simpa [coeff_h] using hsum
      have hh'_eq : h' = (r : F)⁻¹ •
          ∑ b ∈ Finset.univ.erase (0 : ZMod r),
            coeff_h b • (if hb : b = 0 then 0 else eMode b hb) := by
        ext q
        simp only [SetLike.val_smul, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        rcases p1_cases r q with rfl | ⟨x, rfl⟩
        · rw [hh'_inf]
          have h0 : ∀ b ∈ Finset.univ.erase (0 : ZMod r),
              coeff_h b * (if hb : b = 0 then (0 : augKer F r) else eMode b hb).1 (infPt r) = 0 := by
            intro b hb
            have hbne : b ≠ 0 := (Finset.mem_erase.mp hb).1
            simp [hbne, eMode, infPt]
          simp [Finset.sum_eq_zero h0]
        · have hsum_erase : (∑ b ∈ Finset.univ.erase (0 : ZMod r),
              coeff_h b * (if hb : b = 0 then (0 : augKer F r) else eMode b hb).1 (affPt r x)) =
              ∑ b : ZMod r, coeff_h b * ζ ^ (b * x).val := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod r))]
            rw [hc0_h, zero_mul, zero_add]
            refine Finset.sum_congr rfl fun b hb => ?_
            have hbne : b ≠ 0 := (Finset.mem_erase.mp hb).1
            simp [hbne, eMode, affPt]
          rw [hsum_erase]
          have h_fourier_h : ∑ b : ZMod r, coeff_h b * ζ ^ (b * x).val = (r : F) * h'.1 (affPt r x) := by
            simp only [coeff_h, Finset.sum_mul]
            rw [Finset.sum_comm]
            have hterm : ∀ y : ZMod r,
                (∑ b : ZMod r, ζ ^ (-b * y).val * h'.1 (affPt r y) * ζ ^ (b * x).val) =
                  if y = x then (r : F) * h'.1 (affPt r x) else 0 := by
              intro y
              have h1 : ∀ b : ZMod r,
                  ζ ^ (-b * y).val * h'.1 (affPt r y) * ζ ^ (b * x).val =
                    h'.1 (affPt r y) * ζ ^ (b * (x - y)).val := by
                intro b
                rw [mul_right_comm, mul_comm (ζ ^ (-b * y).val * ζ ^ (b * x).val), ← hζ_zmod_add]
                congr 2
                ring
              simp_rw [h1, ← Finset.mul_sum]
              by_cases hyx : y = x
              · subst hyx; simp [sub_self, ZMod.card, mul_comm]
              · have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
                have hsum0 : (∑ b : ZMod r, ζ ^ (b * (x - y)).val) = 0 := by
                  simpa [mul_comm] using root_sum_eq_zero hζ hxy0
                simp [hyx, hsum0]
            simp_rw [hterm]
            simp
          rw [h_fourier_h, inv_mul_cancel_left₀ hrF]
      have hh'_mem : h' ∈ M := by
        rw [hh'_eq]
        refine M.smul_mem _ (M.sum_mem fun b hb => M.smul_mem _ ?_)
        have hbne : b ≠ 0 := (Finset.mem_erase.mp hb).1
        simp [hbne, h_all_modes b hbne]
      have h_eq : h = h' + h.1 (infPt r) • c_inf := by simp [h']
      rw [h_eq]
      exact M.add_mem hh'_mem hc_mem
    -- Finally, `M = ⊤` implies `S = ⊤` implies `N = ⊤`
    ext y
    simp only [Submodule.mem_top, iff_true]
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (Vrep.ρ.asModuleEquiv y)
    have hxM : x ∈ M := hM_top ▸ Submodule.mem_top
    have hxS : Vrep.ρ.asModuleEquiv y ∈ S := by
      change Submodule.Quotient.mk x ∈ S at hxM
      rwa [hx] at hxM
    change Vrep.ρ.asModuleEquiv.symm (Vrep.ρ.asModuleEquiv y) ∈ N at hxS
    simpa using hxS

/-- `H¹(GL₂(ZMod r), SimpleQuot p r F hdvd)` is nontrivial for `r > 5` with `p ∣ r + 1`. -/
lemma simpleQuot_H1_nontrivial (F : Type) [Field F] [CharP F p] (hr5 : 5 < r)
    (hdvd : p ∣ r + 1) :
    Nontrivial (groupCohomology.H1
      (Rep.ofDistribMulAction F (Matrix.GeneralLinearGroup (Fin 2) (ZMod r))
        (SimpleQuot p r F hdvd))) := by
  classical
  have hr_prime : r.Prime := Fact.out
  have hp_prime : p.Prime := Fact.out
  have hndvd : ¬ p ∣ r := by
    intro hpr
    exact hp_prime.not_dvd_one ((Nat.dvd_add_right hpr).mp hdvd)
  let Vrep := Rep.ofDistribMulAction F (Matrix.GeneralLinearGroup (Fin 2) (ZMod r))
    (SimpleQuot p r F hdvd)
  let f₀ : PermFun F r := Pi.single (infPt r) 1
  let c₀ : Matrix.GeneralLinearGroup (Fin 2) (ZMod r) → augKer F r := fun g =>
    ⟨g • f₀ - f₀, by
      change augMap F r (g • f₀ - f₀) = 0
      rw [map_sub, augMap_smul, sub_self]⟩
  let c : Matrix.GeneralLinearGroup (Fin 2) (ZMod r) → SimpleQuot p r F hdvd :=
    fun g => (constSub (p := p) F hdvd).mkQ (c₀ g)
  have hc_coc : groupCohomology.IsCocycle₁ c := by
    intro g h
    change (constSub (p := p) F hdvd).mkQ (c₀ (g * h)) =
      (constSub (p := p) F hdvd).mkQ (g • c₀ h) + (constSub (p := p) F hdvd).mkQ (c₀ g)
    rw [← map_add]
    congr 1
    ext q
    change ((g * h) • f₀) q - f₀ q = (g • (h • f₀ - f₀)) q + ((g • f₀) q - f₀ q)
    rw [mul_smul, smul_sub]
    dsimp
    ring
  let c_coc := groupCohomology.cocyclesOfIsCocycle₁ (k := F) hc_coc
  have hnot_cob : ¬ groupCohomology.IsCoboundary₁ c := by
    rintro ⟨vq, hvq⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ vq
    let f : PermFun F r := f₀ - w.1
    have haug_f : augMap F r f = 1 := by
      have hw : augMap F r w.1 = 0 := w.2
      have hf0 : augMap F r f₀ = 1 := by
        dsimp [augMap, f₀]
        simp
      rw [map_sub, hf0, hw, sub_zero]
    have h_const_diff : ∀ g : Matrix.GeneralLinearGroup (Fin 2) (ZMod r),
        ∃ lam : F, g • f - f = lam • constFun F r := by
      intro g
      have hc_eq := hvq g
      -- `g • w - w - c₀ g ∈ constSub`
      have hmemC : g • w - w - c₀ g ∈ constSub (p := p) F hdvd := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change g • Submodule.Quotient.mk w - Submodule.Quotient.mk w - c g = 0
        rw [hc_eq, sub_self]
      rw [constSub, Submodule.mem_span_singleton] at hmemC
      rcases hmemC with ⟨lam, hlam⟩
      refine ⟨-lam, ?_⟩
      have hval := congrArg Subtype.val hlam
      ext q
      have hq := congrFun hval q
      simp only [SetLike.val_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        c₀] at hq
      change (g • f₀ - g • w.1) q - (f₀ - w.1) q = -lam * constFun F r q
      have hgw : (g • w).1 q = (g • w.1) q := rfl
      have hlin : (g • f₀ - g • w.1) q - (f₀ - w.1) q =
          -((g • w).1 q - w.1 q - ((g • f₀) q - f₀ q)) := by
        simp only [Pi.sub_apply, hgw]
        ring
      rw [hlin, ← hq]
      ring
    -- Extract unique scalar `λ(g)` from `g • f - f = λ(g) • constFun`
    let lam : Matrix.GeneralLinearGroup (Fin 2) (ZMod r) → F := fun g =>
      (g • f - f) (infPt r)
    have hlam_spec : ∀ g, g • f - f = lam g • constFun F r := by
      intro g
      obtain ⟨l, hl⟩ := h_const_diff g
      have hinf := congrFun hl (infPt r)
      simp only [Pi.smul_apply, smul_eq_mul, constFun, mul_one] at hinf
      change lam g = l at hinf
      rw [hinf]
      exact hl
    have hlam_mul : ∀ g h, lam (g * h) = lam g + lam h := by
      intro g h
      have h1 : (g * h) • f - f = (lam h + lam g) • constFun F r := by
        calc (g * h) • f - f = g • (h • f) - f := by rw [mul_smul]
          _ = (g • (h • f) - g • f) + (g • f - f) := (sub_add_sub_cancel _ _ _).symm
          _ = g • (h • f - f) + (g • f - f) := by rw [← smul_sub]
          _ = g • (lam h • constFun F r) + lam g • constFun F r := by
              rw [hlam_spec h, hlam_spec g]
          _ = lam h • constFun F r + lam g • constFun F r := by
              rw [smul_comm]
              congr 1
          _ = (lam h + lam g) • constFun F r := by
              rw [add_smul]
      have hinf := congrFun h1 (infPt r)
      simp only [Pi.smul_apply, smul_eq_mul, constFun, mul_one] at hinf
      change lam (g * h) = lam h + lam g at hinf
      rw [hinf, add_comm]
    have hlam_inv : ∀ g, lam g⁻¹ = -lam g := by
      intro g
      have h0 : lam (g * g⁻¹) = 0 := by
        have h1 := congrFun (hlam_spec 1) (infPt r)
        simp only [one_smul, sub_self, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
          constFun, mul_one] at h1
        rw [mul_inv_cancel]
        exact h1.symm
      rw [hlam_mul] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hlam_comm : ∀ g h, lam (g * h * g⁻¹ * h⁻¹) = 0 := by
      intro g h
      rw [hlam_mul, hlam_mul, hlam_mul, hlam_inv, hlam_inv]
      ring
    -- `2` and `3` are nonzero units in `ZMod r` since `5 < r` is prime
    have h2_ne : (2 : ZMod r) ≠ 0 := by
      intro h0
      have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h0
      have hle : r ≤ 2 := Nat.le_of_dvd (by norm_num) hd
      omega
    have h3_ne : (3 : ZMod r) ≠ 0 := by
      intro h0
      have hd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp h0
      have hle : r ≤ 3 := Nat.le_of_dvd (by norm_num) hd
      omega
    let c2 : (ZMod r)ˣ := Units.mk0 2 h2_ne
    have h3_eq : (c2 : ZMod r) ^ 2 - 1 = 3 := by
      change (2 : ZMod r) ^ 2 - 1 = 3
      norm_num
    have hlam_u : ∀ a : ZMod r, lam (uMat r a) = 0 := by
      intro a
      have hcomm := uMat_commutator r c2 (3⁻¹ * a)
      rw [h3_eq, ← mul_assoc, mul_inv_cancel₀ h3_ne, one_mul] at hcomm
      rw [← hcomm]
      exact hlam_comm _ _
    have hlam_l : ∀ b : ZMod r, lam (lMat r b) = 0 := by
      intro b
      have hcomm := lMat_commutator r c2 (3⁻¹ * b)
      rw [h3_eq, ← mul_assoc, mul_inv_cancel₀ h3_ne, one_mul] at hcomm
      rw [← hcomm]
      exact hlam_comm _ _
    have hlam_w : lam (wSL r) = 0 := by
      simp [wSL, hlam_mul, hlam_l, hlam_u]
    have hf_const : ∀ x : ZMod r, f (affPt r x) = f (infPt r) := by
      intro x
      let gx := uMat r x * wSL r
      have hgx_lam : lam gx = 0 := by simp [gx, hlam_mul, hlam_u, hlam_w]
      have hgx_eq := hlam_spec gx
      rw [hgx_lam, zero_smul, sub_eq_zero] at hgx_eq
      have hx := congrFun hgx_eq (affPt r x)
      change f (gx⁻¹ • affPt r x) = f (affPt r x) at hx
      rw [ux_wSL_inv_smul_aff] at hx
      exact hx.symm
    have haug0 : augMap F r f = 0 := by
      have heq : f = f (infPt r) • constFun F r := by
        ext q
        rcases p1_cases r q with rfl | ⟨x, rfl⟩
        · simp [constFun]
        · simp [constFun, hf_const x]
      rw [heq, map_smul, show augMap F r (constFun F r) = 0 from constFun_mem_augKer (p := p) F hdvd,
        smul_zero]
    rw [haug_f] at haug0
    exact one_ne_zero haug0
  have hc_not_mem : (c_coc : Matrix.GeneralLinearGroup (Fin 2) (ZMod r) → Vrep) ∉
      groupCohomology.coboundaries₁ Vrep := by
    intro hmem
    exact hnot_cob (groupCohomology.isCoboundary₁_of_mem_coboundaries₁ _ hmem)
  have hpi_ne : groupCohomology.H1π Vrep c_coc ≠ 0 := by
    rwa [Ne, groupCohomology.H1π_eq_zero_iff]
  exact ⟨⟨groupCohomology.H1π Vrep c_coc, 0, hpi_ne⟩⟩

end RepAndCohomology

theorem main_proof :
    ∀ {p : ℕ} [Fact p.Prime],
      let F := AlgebraicClosure (ZMod p)
      ∃ (G : ℕ → Type) (_ : ∀ i, Group (G i)) (_ : ∀ i, Fintype (G i))
        (V : ∀ i, Rep F (G i)),
        StrictMono (fun i => Fintype.card (G i)) ∧
        ∀ i,
          IsSimpleModule F[G i] (V i).ρ.asModule ∧
          ((Fintype.card (G i) : ℝ) ^ (0.01 : ℝ) ≤ (Module.finrank F (V i) : ℝ)) ∧
          Nontrivial (groupCohomology.H1 (V i)) := by
  intro p hp F
  classical
  have hp_prime : p.Prime := Fact.out
  -- For any bound `m`, Dirichlet's theorem gives a prime `r > max 5 m` with `p ∣ r + 1`
  have h_dir : ∀ m : ℕ, ∃ r : ℕ, 5 < r ∧ m < r ∧ r.Prime ∧ p ∣ r + 1 := by
    intro m
    have hq : p ≠ 0 := hp_prime.ne_zero
    have hcop : Nat.Coprime (p - 1) p := by
      rw [Nat.coprime_comm, hp_prime.coprime_iff_not_dvd]
      intro hdvd1
      have hle : p ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp_prime.one_lt) hdvd1
      omega
    obtain ⟨r, hr_gt, hr_pr, hr_mod⟩ := Nat.forall_exists_prime_gt_and_modEq (max 5 m) hq hcop
    have hr5 : 5 < r := lt_of_le_of_lt (le_max_left 5 m) hr_gt
    have hrm : m < r := lt_of_le_of_lt (le_max_right 5 m) hr_gt
    have hdvd : p ∣ r + 1 := by
      have h1 : (r + 1) ≡ (p - 1 + 1) [MOD p] := hr_mod.add_right 1
      rw [Nat.sub_add_cancel hp_prime.pos] at h1
      exact (Nat.modEq_zero_iff_dvd).mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    exact ⟨r, hr5, hrm, hr_pr, hdvd⟩
  -- Build a strictly increasing sequence of such primes with `card (GL₂(ZMod r_i)) < r_{i+1}`
  let SeqElem := {r : ℕ // 5 < r ∧ r.Prime ∧ p ∣ r + 1}
  let glCard : SeqElem → ℕ := fun s =>
    haveI : Fact s.1.Prime := ⟨s.2.2.1⟩
    Fintype.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod s.1))
  have h_step : ∀ (m : ℕ), ∃ s : SeqElem, m < s.1 := fun m => by
    obtain ⟨r, hr5, hrm, hr_pr, hdvd⟩ := h_dir m
    exact ⟨⟨r, hr5, hr_pr, hdvd⟩, hrm⟩
  let seq : ℕ → SeqElem := Nat.rec (Classical.choose (h_step 5)) fun _ s =>
    Classical.choose (h_step (glCard s))
  let r : ℕ → ℕ := fun i => (seq i).1
  have hr_props : ∀ i : ℕ, 5 < r i ∧ (r i).Prime ∧ p ∣ r i + 1 := fun i => (seq i).2
  have hr_fact : ∀ i : ℕ, Fact (r i).Prime := fun i => ⟨(hr_props i).2.1⟩
  let G : ℕ → Type := fun i => Matrix.GeneralLinearGroup (Fin 2) (ZMod (r i))
  let instFintypeG : ∀ i, Fintype (G i) := fun i =>
    have : Fact (r i).Prime := hr_fact i
    inferInstance
  let V : ∀ i, Rep F (G i) := fun i =>
    have : Fact (r i).Prime := hr_fact i
    Rep.ofDistribMulAction F (G i) (SimpleQuot p (r i) F (hr_props i).2.2)
  refine ⟨G, (fun i => inferInstance), instFintypeG, V, ?_, fun i => ?_⟩
  · -- `StrictMono (fun i => Fintype.card (G i))`
    refine strictMono_nat_of_lt_succ fun i => ?_
    have h_gt : glCard (seq i) < r (i + 1) :=
      Classical.choose_spec (h_step (glCard (seq i)))
    have hr_next : Fact (r (i + 1)).Prime := hr_fact (i + 1)
    have hr_curr : Fact (r i).Prime := hr_fact i
    have h_le : r (i + 1) ≤ Fintype.card (G (i + 1)) := by
      have hinj : Function.Injective (uMat (r (i + 1))) := uMat_inj (r (i + 1))
      calc r (i + 1) = Fintype.card (ZMod (r (i + 1))) := (ZMod.card _).symm
        _ ≤ Fintype.card (G (i + 1)) := Fintype.card_le_of_injective _ hinj
    exact lt_of_lt_of_le h_gt h_le
  · have hr_curr : Fact (r i).Prime := hr_fact i
    refine ⟨simpleQuot_isSimple (p := p) (r := r i) F (hr_props i).2.2, ?_,
        simpleQuot_H1_nontrivial (p := p) (r := r i) F (hr_props i).1 (hr_props i).2.2⟩
    -- Dimension bound: `|G i| ^ 0.01 ≤ r i - 1 = finrank F (V i)`
    have h_card_le : Fintype.card (G i) ≤ (r i) ^ 4 := by
      have hinj : Function.Injective
          (fun g : Matrix.GeneralLinearGroup (Fin 2) (ZMod (r i)) => g.1) :=
        fun _ _ h => Units.ext h
      calc Fintype.card (G i)
          ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod (r i))) :=
            Fintype.card_le_of_injective _ hinj
        _ = (r i) ^ 4 := by
            rw [show Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod (r i))) =
              Fintype.card (Fin 2 → Fin 2 → ZMod (r i)) from rfl,
              Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card]
            ring
    have hr5 : 5 < r i := (hr_props i).1
    have h_pow : (r i) ^ 4 ≤ (r i - 1) ^ 100 := by
      have h1 : r i ≤ (r i - 1) ^ 2 := by
        nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ r i)]
      calc (r i) ^ 4 ≤ ((r i - 1) ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
        _ = (r i - 1) ^ 8 := by ring
        _ ≤ (r i - 1) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h_nat : Fintype.card (G i) ≤ (r i - 1) ^ 100 := h_card_le.trans h_pow
    have h_real : (Fintype.card (G i) : ℝ) ≤ ((r i - 1 : ℕ) : ℝ) ^ (100 : ℝ) := by
      exact_mod_cast h_nat
    have h_fin : Module.finrank F (V i) = r i - 1 :=
      simpleQuot_finrank (p := p) (r := r i) F (hr_props i).2.2
    rw [h_fin]
    have h_pos : (0 : ℝ) ≤ ((r i - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (Fintype.card (G i) : ℝ) ^ (0.01 : ℝ)
        ≤ (((r i - 1 : ℕ) : ℝ) ^ (100 : ℝ)) ^ (0.01 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h_real (by norm_num)
      _ = ((r i - 1 : ℕ) : ℝ) ^ ((100 : ℝ) * 0.01) :=
          (Real.rpow_mul h_pos 100 0.01).symm
      _ = ((r i - 1 : ℕ) : ℝ) := by norm_num

end OMA.P_mo_78122

theorem OMA.solution : type_of% @OMA.S_mo_78122.main :=
  OMA.P_mo_78122.main_proof
