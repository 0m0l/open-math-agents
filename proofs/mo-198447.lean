import OMAStatements.S_mo_198447
import Mathlib.NumberTheory.Padics.RingHoms

namespace OMAMo198447

open OMA.S_mo_198447
open scoped Padic

private instance instFactPrime3 : Fact (Nat.Prime 3) :=
  ⟨Nat.prime_three⟩

/-! ### Section 1: Symmetric-power action and general Shimura double-coset operators -/

private lemma symAction_isHomogeneous {p : ℕ} [Fact p.Prime] {k : ℕ}
    (g : Matrix (Fin 2) (Fin 2) ℤ) {f : MvPolynomial (Fin 2) ℤ_[p]}
    (hf : f.IsHomogeneous k) : (symAction p g f).IsHomogeneous k :=
by
  have hlin : ∀ j : Fin 2,
      (MvPolynomial.C (g 0 j : ℤ_[p]) * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (g 1 j : ℤ_[p]) * MvPolynomial.X (1 : Fin 2)).IsHomogeneous 1 :=
    fun j => by
      have h0 := (MvPolynomial.isHomogeneous_C (Fin 2) (g 0 j : ℤ_[p])).mul
        (MvPolynomial.isHomogeneous_X ℤ_[p] (0 : Fin 2))
      have h1 := (MvPolynomial.isHomogeneous_C (Fin 2) (g 1 j : ℤ_[p])).mul
        (MvPolynomial.isHomogeneous_X ℤ_[p] (1 : Fin 2))
      rw [zero_add] at h0 h1
      exact h0.add h1
  have hres := MvPolynomial.IsHomogeneous.aeval hf _ hlin
  rwa [one_mul] at hres

private lemma symAction_one_alg (p : ℕ) [Fact p.Prime] :
    symAction p (1 : Matrix (Fin 2) (Fin 2) ℤ) = AlgHom.id ℤ_[p] _ := by
  apply MvPolynomial.algHom_ext
  intro j
  fin_cases j <;> simp [symAction]

private lemma symAction_one {p : ℕ} [Fact p.Prime] (f : MvPolynomial (Fin 2) ℤ_[p]) :
    symAction p 1 f = f :=
  AlgHom.congr_fun (symAction_one_alg p) f

private lemma symAction_mul_alg (p : ℕ) [Fact p.Prime]
    (g h : Matrix (Fin 2) (Fin 2) ℤ) :
    symAction p (g * h) = (symAction p g).comp (symAction p h) := by
  apply MvPolynomial.algHom_ext
  intro j
  fin_cases j <;>
  · simp only [symAction, AlgHom.comp_apply, MvPolynomial.aeval_X, Matrix.mul_apply,
      Fin.sum_univ_two, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      Int.cast_add, Int.cast_mul]
    ring

private lemma symAction_mul {p : ℕ} [Fact p.Prime] (g h : Matrix (Fin 2) (Fin 2) ℤ)
    (f : MvPolynomial (Fin 2) ℤ_[p]) :
    symAction p (g * h) f = symAction p g (symAction p h f) :=
  AlgHom.congr_fun (symAction_mul_alg p g h) f

private lemma symAction_neg_one_four {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) ℤ_[p]} (hf : f.IsHomogeneous 4) :
    symAction p (-1) f = f := by
  conv_lhs => rw [MvPolynomial.as_sum f]
  conv_rhs => rw [MvPolynomial.as_sum f]
  simp only [map_sum]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have hdeg : s 0 + s 1 = 4 := by
    have hw := hf (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hw
  have hC : ∀ r : ℤ_[p], symAction p (-1) (MvPolynomial.C r) = MvPolynomial.C r :=
    fun r => by simp [symAction, MvPolynomial.algebraMap_eq]
  rw [MvPolynomial.monomial_eq, map_mul, hC,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    map_mul, map_pow, map_pow]
  have h0 : symAction p (-1) (MvPolynomial.X 0) = -MvPolynomial.X 0 := by
    simp [symAction]
  have h1 : symAction p (-1) (MvPolynomial.X 1) = -MvPolynomial.X 1 := by
    simp [symAction]
  rw [h0, h1, neg_pow, neg_pow]
  have hsign : (-1 : MvPolynomial (Fin 2) ℤ_[p]) ^ s 0 * (-1) ^ s 1 = 1 := by
    rw [← pow_add, hdeg]
    norm_num
  linear_combination MvPolynomial.C (MvPolynomial.coeff s f) *
    MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1 * hsign

private lemma cocycle_one {Γ : Subgroup SL2Z} {p : ℕ} [Fact p.Prime] {k : ℕ}
    (c : Cocycles Γ p k) : c.1 1 = 0 := by
  have h := c.2.2 1 1
  simp only [mul_one, Subgroup.coe_one, Matrix.SpecialLinearGroup.coe_one,
    symAction_one] at h
  exact left_eq_add.mp h

private lemma cocycle_inv {Γ : Subgroup SL2Z} {p : ℕ} [Fact p.Prime] {k : ℕ}
    (c : Cocycles Γ p k) (g : Γ) :
    c.1 g⁻¹ = -symAction p (g⁻¹ : SL2Z).1 (c.1 g) := by
  have h := c.2.2 g⁻¹ g
  rw [inv_mul_cancel, cocycle_one, add_comm] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma adjugate_intertwine {β β' : Matrix (Fin 2) (Fin 2) ℤ} {g γ : SL2Z}
    (h : β * g.1 = γ.1 * β') :
    Matrix.adjugate β * γ.1 = g.1 * Matrix.adjugate β' := by
  have h1' : g.1.adjugate * β.adjugate = β'.adjugate * γ.1.adjugate :=
    (Matrix.adjugate_mul_distrib β g.1).symm.trans
      ((congrArg Matrix.adjugate h).trans (Matrix.adjugate_mul_distrib γ.1 β'))
  have hg : g.1 * g.1.adjugate = 1 := by
    simpa [g.2] using Matrix.mul_adjugate g.1
  have hγ : γ.1.adjugate * γ.1 = 1 := by
    simpa [γ.2] using Matrix.adjugate_mul γ.1
  calc
    Matrix.adjugate β * γ.1 = g.1 * (Matrix.adjugate g.1 * Matrix.adjugate β) * γ.1 := by
      rw [← Matrix.mul_assoc, hg, Matrix.one_mul]
    _ = g.1 * (Matrix.adjugate β' * (Matrix.adjugate γ.1 * γ.1)) := by
      rw [show g.1 * (Matrix.adjugate g.1 * Matrix.adjugate β) * γ.1 =
        g.1 * ((Matrix.adjugate g.1 * Matrix.adjugate β) * γ.1) by simp [Matrix.mul_assoc],
        h1', Matrix.mul_assoc]
    _ = g.1 * Matrix.adjugate β' := by rw [hγ, Matrix.mul_one]

private lemma det_of_mem_doubleCoset {Γ₁ Γ₂ : Subgroup SL2Z}
    {α M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M ∈ doubleCoset Γ₁ Γ₂ α) :
    M.det = α.det := by
  rcases hM with ⟨g₁, g₂, rfl⟩
  rw [Matrix.det_mul, Matrix.det_mul, g₁.1.2, g₂.1.2, one_mul, mul_one]

private lemma cancel_right_of_det_ne_zero {A B β : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : β.det ≠ 0) (h : A * β = B * β) : A = B := by
  have h1 : A * (β * Matrix.adjugate β) = B * (β * Matrix.adjugate β) := by
    simp only [← Matrix.mul_assoc, h]
  rw [Matrix.mul_adjugate, Algebra.mul_smul_comm, Matrix.mul_one,
    Algebra.mul_smul_comm, Matrix.mul_one] at h1
  ext i j
  exact mul_left_cancel₀ hdet (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M i j) h1)

private lemma mul_right_mem_doubleCoset {Γ₁ Γ₂ : Subgroup SL2Z}
    {α M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M ∈ doubleCoset Γ₁ Γ₂ α) (g : Γ₂) :
    M * (g : SL2Z).1 ∈ doubleCoset Γ₁ Γ₂ α := by
  rcases hM with ⟨g₁, g₂, rfl⟩
  exact ⟨g₁, g₂ * g, by simp [Matrix.mul_assoc]⟩

private lemma mul_left_mem_doubleCoset {Γ₁ Γ₂ : Subgroup SL2Z}
    {α M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M ∈ doubleCoset Γ₁ Γ₂ α) (g : Γ₁) :
    (g : SL2Z).1 * M ∈ doubleCoset Γ₁ Γ₂ α := by
  rcases hM with ⟨g₁, g₂, rfl⟩
  exact ⟨g * g₁, g₂, by simp [Matrix.mul_assoc]⟩

private lemma transversal_step {Γ₁ Γ₂ : Subgroup SL2Z} {α : Matrix (Fin 2) (Fin 2) ℤ}
    {m : ℕ} {β : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (hβ : IsLeftTransversal Γ₁ Γ₂ α β) (g : Γ₂) :
    ∃ (σ : Fin m → Fin m) (γ : Fin m → Γ₁),
      Function.Bijective σ ∧
        ∀ i, β i * (g : SL2Z).1 = (γ i : SL2Z).1 * β (σ i) := by
  have hex : ∀ i : Fin m, ∃ j : Fin m, ∃ g₁ : Γ₁,
      β i * (g : SL2Z).1 = (g₁ : SL2Z).1 * β j :=
    fun i => let ⟨j, hj, _⟩ := hβ.2 _ (mul_right_mem_doubleCoset (hβ.1 i) g); ⟨j, hj⟩
  choose σ γ hσγ using hex
  have hinj : Function.Injective σ := by
    intro i₁ i₂ heq
    have h1 := hσγ i₁
    have h2 := hσγ i₂
    rw [← heq] at h2
    have hmul_inv : ∀ x : SL2Z, x⁻¹.1 * x.1 = 1 := fun x => by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hinv_mul : ∀ x : SL2Z, x.1 * x⁻¹.1 = 1 := fun x => by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h4 : β i₁ = ((γ i₁ * (γ i₂)⁻¹ : Γ₁) : SL2Z).1 * β i₂ := by
      calc β i₁ = (β i₁ * (g : SL2Z).1) * (g : SL2Z)⁻¹.1 := by
            rw [Matrix.mul_assoc, hinv_mul, Matrix.mul_one]
        _ = (γ i₁ : SL2Z).1 * ((γ i₂ : SL2Z)⁻¹.1 * ((γ i₂ : SL2Z).1 * β (σ i₁))) *
              (g : SL2Z)⁻¹.1 := by
            rw [h1, ← Matrix.mul_assoc (γ i₂ : SL2Z)⁻¹.1, hmul_inv, Matrix.one_mul]
        _ = ((γ i₁ * (γ i₂)⁻¹ : Γ₁) : SL2Z).1 * β i₂ := by
            rw [← h2]
            change (γ i₁ : SL2Z).1 * ((γ i₂ : SL2Z)⁻¹.1 * (β i₂ * (g : SL2Z).1)) *
              (g : SL2Z)⁻¹.1 = ((γ i₁ : SL2Z).1 * (γ i₂ : SL2Z)⁻¹.1) * β i₂
            simp only [Matrix.mul_assoc, hinv_mul, Matrix.mul_one]
    obtain ⟨j, _, hjuniq⟩ := hβ.2 _ (hβ.1 i₁)
    have hi₁ : i₁ = j := hjuniq i₁ ⟨1, by simp⟩
    have hi₂ : i₂ = j := hjuniq i₂ ⟨γ i₁ * (γ i₂)⁻¹, h4⟩
    exact hi₁.trans hi₂.symm
  exact ⟨σ, γ, Finite.injective_iff_bijective.mp hinj, hσγ⟩

private lemma transversal_step_unique {Γ₁ Γ₂ : Subgroup SL2Z}
    {α : Matrix (Fin 2) (Fin 2) ℤ} (hdet : α.det ≠ 0)
    {m : ℕ} {β : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (hβ : IsLeftTransversal Γ₁ Γ₂ α β) (g : Γ₂)
    {σ₁ σ₂ : Fin m → Fin m} {γ₁ γ₂ : Fin m → Γ₁}
    (h₁ : ∀ i, β i * (g : SL2Z).1 = (γ₁ i : SL2Z).1 * β (σ₁ i))
    (h₂ : ∀ i, β i * (g : SL2Z).1 = (γ₂ i : SL2Z).1 * β (σ₂ i)) :
    σ₁ = σ₂ ∧ γ₁ = γ₂ := by
  have hσ : σ₁ = σ₂ := by
    funext i
    obtain ⟨j, _, hj⟩ := hβ.2 _ (mul_right_mem_doubleCoset (hβ.1 i) g)
    exact (hj (σ₁ i) ⟨γ₁ i, h₁ i⟩).trans (hj (σ₂ i) ⟨γ₂ i, h₂ i⟩).symm
  subst hσ
  refine ⟨rfl, funext (fun i => ?_)⟩
  have hbeq : (γ₁ i : SL2Z).1 * β (σ₁ i) = (γ₂ i : SL2Z).1 * β (σ₁ i) :=
    (h₁ i).symm.trans (h₂ i)
  have hd : (β (σ₁ i)).det ≠ 0 := by
    rw [det_of_mem_doubleCoset (hβ.1 (σ₁ i))]; exact hdet
  exact Subtype.ext (Subtype.ext (cancel_right_of_det_ne_zero hd hbeq))

private lemma isHomogeneous_sum_fin {p : ℕ} [Fact p.Prime] {k m : ℕ}
    (F : Fin m → MvPolynomial (Fin 2) ℤ_[p]) (hF : ∀ i, (F i).IsHomogeneous k) :
    (∑ i : Fin m, F i).IsHomogeneous k := by
  have hall : ∀ s : Finset (Fin m), (∑ i ∈ s, F i).IsHomogeneous k := fun s =>
    by induction s using Finset.induction_on with
       | empty => exact MvPolynomial.isHomogeneous_zero (Fin 2) ℤ_[p] k
       | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hF a).add ih
  exact hall Finset.univ

private noncomputable def rawDCFun {Γ₁ Γ₂ : Subgroup SL2Z}
    (p : ℕ) [Fact p.Prime] (k : ℕ) {m : ℕ} (β : Fin m → Matrix (Fin 2) (Fin 2) ℤ)
    (γf : Γ₂ → Fin m → Γ₁) (c : Cocycles Γ₁ p k) (g : Γ₂) :
    MvPolynomial (Fin 2) ℤ_[p] :=
  ∑ i : Fin m, symAction p (Matrix.adjugate (β i)) (c.1 (γf g i))

private lemma rawDCFun_mem {Γ₁ Γ₂ : Subgroup SL2Z}
    (p : ℕ) [Fact p.Prime] (k : ℕ) {α : Matrix (Fin 2) (Fin 2) ℤ} (hdet : α.det ≠ 0)
    {m : ℕ} {β : Fin m → Matrix (Fin 2) (Fin 2) ℤ} (hβ : IsLeftTransversal Γ₁ Γ₂ α β)
    {σf : Γ₂ → Fin m → Fin m} {γf : Γ₂ → Fin m → Γ₁}
    (hbij : ∀ g, Function.Bijective (σf g))
    (hstep : ∀ (g : Γ₂) i, β i * (g : SL2Z).1 = (γf g i : SL2Z).1 * β (σf g i))
    (c : Cocycles Γ₁ p k) :
    rawDCFun p k β γf c ∈ Cocycles Γ₂ p k := by
  refine ⟨fun g => isHomogeneous_sum_fin _ (fun i => symAction_isHomogeneous _ (c.2.1 _)),
    fun g h => ?_⟩
  have hcomp : ∀ i, β i * ((g * h : Γ₂) : SL2Z).1 =
      ((γf g i * γf h (σf g i) : Γ₁) : SL2Z).1 * β (σf h (σf g i)) := fun i => by
    change β i * ((g : SL2Z).1 * (h : SL2Z).1) =
      ((γf g i : SL2Z).1 * (γf h (σf g i) : SL2Z).1) * β (σf h (σf g i))
    rw [← Matrix.mul_assoc, hstep g i, Matrix.mul_assoc, hstep h (σf g i), ← Matrix.mul_assoc]
  obtain ⟨_, hγeq⟩ := transversal_step_unique hdet hβ (g * h) (hstep (g * h)) hcomp
  have hval : ∀ i, γf (g * h) i = γf g i * γf h (σf g i) := fun i => congrFun hγeq i
  simp only [rawDCFun, hval, c.2.2, map_add, Finset.sum_add_distrib]
  congr 1
  have hterm : ∀ i : Fin m,
      symAction p (Matrix.adjugate (β i))
        (symAction p (γf g i : SL2Z).1 (c.1 (γf h (σf g i)))) =
      symAction p (g : SL2Z).1
        (symAction p (Matrix.adjugate (β (σf g i))) (c.1 (γf h (σf g i)))) := fun i => by
    rw [← symAction_mul, adjugate_intertwine (hstep g i), symAction_mul]
  simp_rw [hterm, ← map_sum]
  exact congrArg _ ((hbij g).sum_comp
    (fun j => symAction p (Matrix.adjugate (β j)) (c.1 (γf h j))))

private noncomputable def buildDoubleCosetMap {Γ₁ Γ₂ : Subgroup SL2Z}
    (p : ℕ) [Fact p.Prime] (k : ℕ) {α : Matrix (Fin 2) (Fin 2) ℤ} (hdet : α.det ≠ 0)
    {m : ℕ} {β : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (hβ : IsLeftTransversal Γ₁ Γ₂ α β) :
    { T : H1 Γ₁ p k →ₗ[ℤ_[p]] H1 Γ₂ p k //
      ∀ c : Cocycles Γ₁ p k, ∃ c' : Cocycles Γ₂ p k,
        T (Submodule.Quotient.mk c) = Submodule.Quotient.mk c' ∧
          ∀ (g : Γ₂) (σ : Fin m → Fin m) (γ : Fin m → Γ₁),
            (∀ i, β i * (g : SL2Z).1 = (γ i : SL2Z).1 * β (σ i)) →
            c'.1 g = ∑ i : Fin m, symAction p (Matrix.adjugate (β i)) (c.1 (γ i)) } := by
  choose σf γf hbij hstep using fun g : Γ₂ => transversal_step hβ g
  have hadd : ∀ c₁ c₂ : Cocycles Γ₁ p k,
      rawDCFun p k β γf (c₁ + c₂) = rawDCFun p k β γf c₁ + rawDCFun p k β γf c₂ :=
    fun c₁ c₂ => funext (fun g => by
      dsimp only [rawDCFun, Pi.add_apply]
      change ∑ i : Fin m, symAction p (Matrix.adjugate (β i)) (c₁.1 (γf g i) + c₂.1 (γf g i)) = _
      simp only [map_add, Finset.sum_add_distrib])
  have hsmul : ∀ (r : ℤ_[p]) (c : Cocycles Γ₁ p k),
      rawDCFun p k β γf (r • c) = r • rawDCFun p k β γf c :=
    fun r c => funext (fun g => by
      dsimp only [rawDCFun, Pi.smul_apply]
      change ∑ i : Fin m, symAction p (Matrix.adjugate (β i)) (r • c.1 (γf g i)) = _
      simp only [map_smul, Finset.smul_sum])
  let rawLin : Cocycles Γ₁ p k →ₗ[ℤ_[p]] Cocycles Γ₂ p k :=
    ⟨⟨fun c => ⟨rawDCFun p k β γf c, rawDCFun_mem p k hdet hβ hbij hstep c⟩,
      fun c₁ c₂ => Subtype.ext (hadd c₁ c₂)⟩,
      fun r c => Subtype.ext (hsmul r c)⟩
  have hcob : Coboundaries Γ₁ p k ≤ (Coboundaries Γ₂ p k).comap rawLin := by
    rintro c ⟨v, hvk, hv⟩
    refine ⟨∑ i : Fin m, symAction p (Matrix.adjugate (β i)) v,
      isHomogeneous_sum_fin _ (fun _ => symAction_isHomogeneous _ hvk), fun g => ?_⟩
    dsimp only [rawLin, rawDCFun, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [hv, map_sub]
    rw [Finset.sum_sub_distrib, map_sum]
    refine congrArg (· - ∑ i : Fin m, symAction p (Matrix.adjugate (β i)) v) ?_
    have hterm : ∀ i : Fin m,
        symAction p (Matrix.adjugate (β i)) (symAction p (γf g i : SL2Z).1 v) =
        symAction p (g : SL2Z).1 (symAction p (Matrix.adjugate (β (σf g i))) v) := fun i => by
      rw [← symAction_mul, adjugate_intertwine (hstep g i), symAction_mul]
    simp_rw [hterm]
    exact (hbij g).sum_comp
      (fun j => symAction p (g : SL2Z).1 (symAction p (Matrix.adjugate (β j)) v))
  refine ⟨Submodule.mapQ (Coboundaries Γ₁ p k) (Coboundaries Γ₂ p k) rawLin hcob,
    fun c => ⟨rawLin c, rfl, fun g σ γ h => ?_⟩⟩
  obtain ⟨_, hγ⟩ := transversal_step_unique hdet hβ g (hstep g) h
  subst hγ; rfl

private lemma isDoubleCosetOp_unique {Γ₁ Γ₂ : Subgroup SL2Z}
    {p : ℕ} [Fact p.Prime] {k : ℕ} {α : Matrix (Fin 2) (Fin 2) ℤ} (_ : α.det ≠ 0)
    {T₁ T₂ : H1 Γ₁ p k →ₗ[ℤ_[p]] H1 Γ₂ p k}
    (hT₁ : IsDoubleCosetOp Γ₁ Γ₂ p k α T₁) (hT₂ : IsDoubleCosetOp Γ₁ Γ₂ p k α T₂) :
    T₁ = T₂ := by
  rcases hT₁ with ⟨m₁, β₁, hβ₁, hc₁⟩
  rcases hT₂ with ⟨m₂, β₂, hβ₂, hc₂⟩
  have h12 : ∀ i : Fin m₁, ∃ j : Fin m₂, ∃ δ : Γ₁, β₁ i = (δ : SL2Z).1 * β₂ j :=
    fun i => let ⟨j, hj, _⟩ := hβ₂.2 _ (hβ₁.1 i); ⟨j, hj⟩
  have h21 : ∀ j : Fin m₂, ∃ i : Fin m₁, ∃ δ : Γ₁, β₂ j = (δ : SL2Z).1 * β₁ i :=
    fun j => let ⟨i, hi, _⟩ := hβ₁.2 _ (hβ₂.1 j); ⟨i, hi⟩
  choose e δ he using h12
  choose e' δ' he' using h21
  have hleft : Function.LeftInverse e' e := by
    intro i
    obtain ⟨k₀, _, hk⟩ := hβ₁.2 _ (hβ₁.1 i)
    have h1 : i = k₀ := hk i ⟨1, by simp⟩
    have h2 : e' (e i) = k₀ := hk (e' (e i)) ⟨δ i * δ' (e i), by
      rw [he i, he' (e i), ← Matrix.mul_assoc]; rfl⟩
    exact h2.trans h1.symm
  have hright : Function.RightInverse e' e := by
    intro j
    obtain ⟨k₀, _, hk⟩ := hβ₂.2 _ (hβ₂.1 j)
    have h1 : j = k₀ := hk j ⟨1, by simp⟩
    have h2 : e (e' j) = k₀ := hk (e (e' j)) ⟨δ' j * δ (e' j), by
      rw [he' j, he (e' j), ← Matrix.mul_assoc]; rfl⟩
    exact h2.trans h1.symm
  have heBij : Function.Bijective e := ⟨hleft.injective, hright.surjective⟩
  refine LinearMap.ext (fun x => ?_)
  refine Quotient.inductionOn' x (fun c => ?_)

  obtain ⟨c₁, hq₁, hf₁⟩ := hc₁ c
  obtain ⟨c₂, hq₂, hf₂⟩ := hc₂ c
  change T₁ (Submodule.Quotient.mk c) = T₂ (Submodule.Quotient.mk c)
  rw [hq₁, hq₂, Submodule.Quotient.eq]
  refine ⟨-∑ i : Fin m₁, symAction p (Matrix.adjugate (β₁ i)) (c.1 (δ i)),
    (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ_[p] k).neg_mem
      ((MvPolynomial.homogeneousSubmodule (Fin 2) ℤ_[p] k).sum_mem
        (fun i _ => symAction_isHomogeneous _ (c.2.1 _))), fun g => ?_⟩
  obtain ⟨σ₂, γ₂, hσ₂bij, hstep₂⟩ := transversal_step hβ₂ g
  let σ₁ : Fin m₁ → Fin m₁ := fun i => e' (σ₂ (e i))
  have hσ₁bij : Function.Bijective σ₁ :=
    Function.Bijective.comp ⟨hright.injective, hleft.surjective⟩ (hσ₂bij.comp heBij)
  let γ₁ : Fin m₁ → Γ₁ := fun i => δ i * γ₂ (e i) * (δ (σ₁ i))⁻¹
  have hstep₁ : ∀ i, β₁ i * (g : SL2Z).1 = (γ₁ i : SL2Z).1 * β₁ (σ₁ i) := by
    intro i
    have hβσ : β₂ (σ₂ (e i)) = (δ (σ₁ i) : SL2Z)⁻¹.1 * β₁ (σ₁ i) := by
      have h0 := he (σ₁ i)
      rw [hright (σ₂ (e i))] at h0
      rw [h0, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
        inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    rw [he i, Matrix.mul_assoc, hstep₂ (e i), hβσ]
    change (δ i : SL2Z).1 * ((γ₂ (e i) : SL2Z).1 * ((δ (σ₁ i) : SL2Z)⁻¹.1 * β₁ (σ₁ i))) =
      ((δ i : SL2Z).1 * (γ₂ (e i) : SL2Z).1 * (δ (σ₁ i) : SL2Z)⁻¹.1) * β₁ (σ₁ i)
    simp only [Matrix.mul_assoc]
  have hv1 := hf₁ g σ₁ γ₁ hstep₁
  have hv2 := hf₂ g σ₂ γ₂ hstep₂
  have hadjδ : ∀ i : Fin m₁,
      Matrix.adjugate (β₁ i) * (δ i : SL2Z).1 = Matrix.adjugate (β₂ (e i)) := by
    intro i
    rw [he i, Matrix.adjugate_mul_distrib, Matrix.mul_assoc, Matrix.adjugate_mul,
      (δ i : SL2Z).2, one_smul, Matrix.mul_one]
  have hterm : ∀ i : Fin m₁,
      symAction p (Matrix.adjugate (β₁ i)) (c.1 (γ₁ i)) =
      symAction p (Matrix.adjugate (β₁ i)) (c.1 (δ i)) +
        symAction p (Matrix.adjugate (β₂ (e i))) (c.1 (γ₂ (e i))) -
        symAction p (g : SL2Z).1
          (symAction p (Matrix.adjugate (β₁ (σ₁ i))) (c.1 (δ (σ₁ i)))) := by
    intro i
    simp only [γ₁]
    rw [c.2.2, c.2.2, cocycle_inv, map_add, map_add, map_neg, map_neg,
      ← symAction_mul, hadjδ i, ← symAction_mul, ← symAction_mul]
    have h3s : symAction p (Matrix.adjugate (β₁ i) *
          ((δ i * γ₂ (e i) : Γ₁) : SL2Z).1 * ((δ (σ₁ i) : SL2Z)⁻¹).1)
          (c.1 (δ (σ₁ i))) =
        symAction p (g : SL2Z).1
          (symAction p (Matrix.adjugate (β₁ (σ₁ i))) (c.1 (δ (σ₁ i)))) := by
      rw [← symAction_mul, ← adjugate_intertwine (hstep₁ i)]
      exact congrArg (fun M => symAction p M (c.1 (δ (σ₁ i)))) (Matrix.mul_assoc _ _ _)
    rw [h3s]
    abel
  change c₁.1 g - c₂.1 g = _
  rw [hv1, hv2]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [heBij.sum_comp (fun j => symAction p (Matrix.adjugate (β₂ j)) (c.1 (γ₂ j))),
    hσ₁bij.sum_comp (fun j => symAction p (g : SL2Z).1
      (symAction p (Matrix.adjugate (β₁ j)) (c.1 (δ j)))),
    map_neg, map_sum]
  abel

private lemma doubleCosetOp_spec {Γ₁ Γ₂ : Subgroup SL2Z}
    (p : ℕ) [Fact p.Prime] (k : ℕ) {α : Matrix (Fin 2) (Fin 2) ℤ} (hdet : α.det ≠ 0)
    {m : ℕ} {β : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (hβ : IsLeftTransversal Γ₁ Γ₂ α β) (c : Cocycles Γ₁ p k) :
    ∃ c' : Cocycles Γ₂ p k,
      doubleCosetOp Γ₁ Γ₂ p k α (Submodule.Quotient.mk c) = Submodule.Quotient.mk c' ∧
        ∀ (g : Γ₂) (σ : Fin m → Fin m) (γ : Fin m → Γ₁),
          (∀ i, β i * (g : SL2Z).1 = (γ i : SL2Z).1 * β (σ i)) →
          c'.1 g = ∑ i : Fin m, symAction p (Matrix.adjugate (β i)) (c.1 (γ i)) := by
  let built := buildDoubleCosetMap p k hdet hβ
  have hT : IsDoubleCosetOp Γ₁ Γ₂ p k α built.1 := ⟨m, β, hβ, built.2⟩
  have hex : ∃ T', IsDoubleCosetOp Γ₁ Γ₂ p k α T' := ⟨built.1, hT⟩
  have heq : doubleCosetOp Γ₁ Γ₂ p k α = built.1 := by
    rw [doubleCosetOp, dif_pos hex]
    exact isDoubleCosetOp_unique hdet (Classical.choose_spec hex) hT
  rw [heq]
  exact built.2 c

private lemma doubleCosetOp_congr {Γ₁ Γ₂ : Subgroup SL2Z}
    (p : ℕ) [Fact p.Prime] (k : ℕ) {α₁ α₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (h : doubleCoset Γ₁ Γ₂ α₁ = doubleCoset Γ₁ Γ₂ α₂) :
    doubleCosetOp Γ₁ Γ₂ p k α₁ = doubleCosetOp Γ₁ Γ₂ p k α₂ := by
  have heq : IsDoubleCosetOp Γ₁ Γ₂ p k α₁ = IsDoubleCosetOp Γ₁ Γ₂ p k α₂ := by
    funext T; exact propext (by simp only [IsDoubleCosetOp, IsLeftTransversal, h])
  rw [doubleCosetOp, doubleCosetOp, heq]

private lemma doubleCosetOp_comp {Γ₁ Γ₂ Γ₃ : Subgroup SL2Z}
    (p : ℕ) [Fact p.Prime] (k : ℕ)
    {α₁ α₂ α₃ : Matrix (Fin 2) (Fin 2) ℤ}
    (hd₁ : α₁.det ≠ 0) (hd₂ : α₂.det ≠ 0) (hd₃ : α₃.det ≠ 0)
    {m₁ m₂ : ℕ} {β₁ : Fin m₁ → Matrix (Fin 2) (Fin 2) ℤ}
    {β₂ : Fin m₂ → Matrix (Fin 2) (Fin 2) ℤ}
    (hβ₁ : IsLeftTransversal Γ₁ Γ₂ α₁ β₁)
    (hβ₂ : IsLeftTransversal Γ₂ Γ₃ α₂ β₂)
    (hβ₃ : IsLeftTransversal Γ₁ Γ₃ α₃
      (fun r : Fin (m₁ * m₂) =>
        β₁ (finProdFinEquiv.symm r).1 * β₂ (finProdFinEquiv.symm r).2)) :
    (doubleCosetOp Γ₂ Γ₃ p k α₂).comp (doubleCosetOp Γ₁ Γ₂ p k α₁) =
      doubleCosetOp Γ₁ Γ₃ p k α₃ := by
  refine LinearMap.ext (fun x => ?_)
  refine Quotient.inductionOn' x (fun c => ?_)

  obtain ⟨c₁, hq₁, hf₁⟩ := doubleCosetOp_spec p k hd₁ hβ₁ c
  obtain ⟨c₂, hq₂, hf₂⟩ := doubleCosetOp_spec p k hd₂ hβ₂ c₁
  obtain ⟨c₃, hq₃, hf₃⟩ := doubleCosetOp_spec p k hd₃ hβ₃ c
  change doubleCosetOp Γ₂ Γ₃ p k α₂ (doubleCosetOp Γ₁ Γ₂ p k α₁ (Submodule.Quotient.mk c)) =
      doubleCosetOp Γ₁ Γ₃ p k α₃ (Submodule.Quotient.mk c)
  rw [hq₁, hq₂, hq₃]
  congr 1
  apply Subtype.ext
  funext g
  obtain ⟨σ₂, γ₂, _, hstep₂⟩ := transversal_step hβ₂ g
  choose σ₁ γ₁ _ hstep₁ using fun h : Γ₂ => transversal_step hβ₁ h
  let σ₃ : Fin (m₁ * m₂) → Fin (m₁ * m₂) := fun r =>
    let ij := finProdFinEquiv.symm r
    finProdFinEquiv (σ₁ (γ₂ ij.2) ij.1, σ₂ ij.2)
  let γ₃ : Fin (m₁ * m₂) → Γ₁ := fun r =>
    let ij := finProdFinEquiv.symm r
    γ₁ (γ₂ ij.2) ij.1
  have hstep₃ : ∀ r : Fin (m₁ * m₂),
      (β₁ (finProdFinEquiv.symm r).1 * β₂ (finProdFinEquiv.symm r).2) * (g : SL2Z).1 =
      (γ₃ r : SL2Z).1 *
        (β₁ (finProdFinEquiv.symm (σ₃ r)).1 * β₂ (finProdFinEquiv.symm (σ₃ r)).2) := by
    intro r
    simp only [σ₃, γ₃, Equiv.symm_apply_apply]
    rw [Matrix.mul_assoc, hstep₂, ← Matrix.mul_assoc, hstep₁, Matrix.mul_assoc]
  rw [hf₂ g σ₂ γ₂ hstep₂, hf₃ g σ₃ γ₃ hstep₃]
  have hinner : ∀ j : Fin m₂, c₁.1 (γ₂ j) =
      ∑ i : Fin m₁, symAction p (Matrix.adjugate (β₁ i)) (c.1 (γ₁ (γ₂ j) i)) :=
    fun j => hf₁ (γ₂ j) (σ₁ (γ₂ j)) (γ₁ (γ₂ j)) (hstep₁ (γ₂ j))
  simp_rw [hinner, map_sum, ← symAction_mul, ← Matrix.adjugate_mul_distrib]
  rw [← finProdFinEquiv.sum_comp
    (fun r : Fin (m₁ * m₂) =>
      symAction p (Matrix.adjugate
        (β₁ (finProdFinEquiv.symm r).1 * β₂ (finProdFinEquiv.symm r).2)) (c.1 (γ₃ r)))]
  simp only [γ₃, Equiv.symm_apply_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-! ### Section 2: Mod-3 projection `qMap` on `Sym⁴(ℤ₃²)` -/

private noncomputable def mon22 : Fin 2 →₀ ℕ :=
  Finsupp.single 0 2 + Finsupp.single 1 2

private noncomputable def qMap (f : MvPolynomial (Fin 2) ℤ_[3]) : ZMod 3 :=
  PadicInt.toZMod (MvPolynomial.coeff mon22 f)

private lemma qMap_zero : qMap 0 = 0 := by
  simp [qMap]

private lemma qMap_add (f g : MvPolynomial (Fin 2) ℤ_[3]) :
    qMap (f + g) = qMap f + qMap g := by
  simp [qMap]

private lemma qMap_sub (f g : MvPolynomial (Fin 2) ℤ_[3]) :
    qMap (f - g) = qMap f - qMap g := by
  simp [qMap]

private lemma qMap_neg (f : MvPolynomial (Fin 2) ℤ_[3]) :
    qMap (-f) = -qMap f := by
  simp [qMap]

private lemma qMap_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ_[3]) :
    qMap (∑ i ∈ s, f i) = ∑ i ∈ s, qMap (f i) := by
  simp [qMap, MvPolynomial.coeff_sum]

private lemma qMap_smul (r : ℤ_[3]) (f : MvPolynomial (Fin 2) ℤ_[3]) :
    qMap (r • f) = PadicInt.toZMod r * qMap f := by
  simp [qMap, MvPolynomial.coeff_smul, smul_eq_mul]

private lemma toZMod_intCast (n : ℤ) :
    PadicInt.toZMod (n : ℤ_[3]) = (n : ZMod 3) := by
  simp

private lemma coeff_mon22_X_pow (a b : ℕ) :
    MvPolynomial.coeff mon22
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 3)) ^ a * MvPolynomial.X 1 ^ b) =
    if a = 2 ∧ b = 2 then 1 else 0 := by
  have hmon : (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 3)) ^ a *
      MvPolynomial.X 1 ^ b =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul]
  rw [hmon, MvPolynomial.coeff_monomial]
  have heq : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = mon22 ↔
      a = 2 ∧ b = 2 := by
    constructor
    · intro h
      have h0 := Finsupp.ext_iff.mp h 0
      have h1 := Finsupp.ext_iff.mp h 1
      simp only [mon22, Finsupp.add_apply, Finsupp.single_eq_same] at h0 h1
      have h10 : (Finsupp.single (1 : Fin 2) b) 0 = 0 :=
        Finsupp.single_eq_of_ne (by norm_num)
      have h10' : (Finsupp.single (1 : Fin 2) 2) 0 = 0 :=
        Finsupp.single_eq_of_ne (by norm_num)
      have h01 : (Finsupp.single (0 : Fin 2) a) 1 = 0 :=
        Finsupp.single_eq_of_ne (by norm_num)
      have h01' : (Finsupp.single (0 : Fin 2) 2) 1 = 0 :=
        Finsupp.single_eq_of_ne (by norm_num)
      exact ⟨by omega, by omega⟩
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases hab : a = 2 ∧ b = 2
  · rw [if_pos hab, if_pos (heq.mpr hab)]
  · rw [if_neg hab, if_neg (mt heq.mp hab)]

private lemma mod3_poly_key (a b c d : ZMod 3) (j : Fin 5) :
    MvPolynomial.coeff mon22
      ((MvPolynomial.C a * (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 3)) +
          MvPolynomial.C c * MvPolynomial.X 1) ^ (4 - j.1) *
        (MvPolynomial.C b * MvPolynomial.X 0 +
          MvPolynomial.C d * MvPolynomial.X 1) ^ j.1) =
    if j.1 = 2 then (a * d - b * c) ^ 2 else 0 := by
  have h3 : (3 : ZMod 3) = 0 := rfl
  have h6 : (6 : ZMod 3) = 0 := by linear_combination 2 * h3
  let X0 : MvPolynomial (Fin 2) (ZMod 3) := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) (ZMod 3) := MvPolynomial.X 1
  have hc : ∀ (r : ZMod 3) (u v : ℕ),
      MvPolynomial.coeff mon22 (MvPolynomial.C r * (X0 ^ u * X1 ^ v)) =
      if u = 2 ∧ v = 2 then r else 0 := by
    intro r u v
    rw [MvPolynomial.coeff_C_mul, coeff_mon22_X_pow]
    by_cases h : u = 2 ∧ v = 2 <;> simp [h]
  fin_cases j
  · change MvPolynomial.coeff mon22
      ((MvPolynomial.C a * X0 + MvPolynomial.C c * X1) ^ 4 * 1) =
      if (0 : ℕ) = 2 then (a * d - b * c) ^ 2 else 0
    have hexp : (MvPolynomial.C a * X0 + MvPolynomial.C c * X1) ^ 4 * 1 =
        MvPolynomial.C (a ^ 4) * (X0 ^ 4 * X1 ^ 0) +
        MvPolynomial.C (4 * a ^ 3 * c) * (X0 ^ 3 * X1 ^ 1) +
        MvPolynomial.C (6 * a ^ 2 * c ^ 2) * (X0 ^ 2 * X1 ^ 2) +
        MvPolynomial.C (4 * a * c ^ 3) * (X0 ^ 1 * X1 ^ 3) +
        MvPolynomial.C (c ^ 4) * (X0 ^ 0 * X1 ^ 4) := by
      simp only [map_mul, map_pow, map_ofNat]; ring
    rw [hexp, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        MvPolynomial.coeff_add, hc, hc, hc, hc, hc]; simp [h6]
  · change MvPolynomial.coeff mon22
      ((MvPolynomial.C a * X0 + MvPolynomial.C c * X1) ^ 3 *
        (MvPolynomial.C b * X0 + MvPolynomial.C d * X1) ^ 1) =
      if (1 : ℕ) = 2 then (a * d - b * c) ^ 2 else 0
    have hexp : (MvPolynomial.C a * X0 + MvPolynomial.C c * X1) ^ 3 *
        (MvPolynomial.C b * X0 + MvPolynomial.C d * X1) ^ 1 =
        MvPolynomial.C (a ^ 3 * b) * (X0 ^ 4 * X1 ^ 0) +
        MvPolynomial.C (a ^ 3 * d + 3 * a ^ 2 * b * c) * (X0 ^ 3 * X1 ^ 1) +
        MvPolynomial.C (3 * a ^ 2 * c * d + 3 * a * b * c ^ 2) * (X0 ^ 2 * X1 ^ 2) +
        MvPolynomial.C (3 * a * c ^ 2 * d + b * c ^ 3) * (X0 ^ 1 * X1 ^ 3) +
        MvPolynomial.C (c ^ 3 * d) * (X0 ^ 0 * X1 ^ 4) := by
      simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    rw [hexp, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        MvPolynomial.coeff_add, hc, hc, hc, hc, hc]; simp [h3]
  · change MvPolynomial.coeff mon22
      ((MvPolynomial.C a * X0 + MvPolynomial.C c * X1) ^ 2 *
        (MvPolynomial.C b * X0 + MvPolynomial.C d * X1) ^ 2) =
      if (2 : ℕ) = 2 then (a * d - b * c) ^ 2 else 0
    have hexp : (MvPolynomial.C a * X0 + MvPolynomial.C c * X1) ^ 2 *
        (MvPolynomial.C b * X0 + MvPolynomial.C d * X1) ^ 2 =
        MvPolynomial.C (a ^ 2 * b ^ 2) * (X0 ^ 4 * X1 ^ 0) +
        MvPolynomial.C (2 * a ^ 2 * b * d + 2 * a * b ^ 2 * c) * (X0 ^ 3 * X1 ^ 1) +
        MvPolynomial.C (a ^ 2 * d ^ 2 + 4 * a * b * c * d + b ^ 2 * c ^ 2) *
          (X0 ^ 2 * X1 ^ 2) +
        MvPolynomial.C (2 * a * c * d ^ 2 + 2 * b * c ^ 2 * d) * (X0 ^ 1 * X1 ^ 3) +
        MvPolynomial.C (c ^ 2 * d ^ 2) * (X0 ^ 0 * X1 ^ 4) := by
      simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    rw [hexp, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        MvPolynomial.coeff_add, hc, hc, hc, hc, hc]
    simp only [and_self, ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add]
    linear_combination 2 * a * b * c * d * h3
  · change MvPolynomial.coeff mon22
      ((MvPolynomial.C a * X0 + MvPolynomial.C c * X1) ^ 1 *
        (MvPolynomial.C b * X0 + MvPolynomial.C d * X1) ^ 3) =
      if (3 : ℕ) = 2 then (a * d - b * c) ^ 2 else 0
    have hexp : (MvPolynomial.C a * X0 + MvPolynomial.C c * X1) ^ 1 *
        (MvPolynomial.C b * X0 + MvPolynomial.C d * X1) ^ 3 =
        MvPolynomial.C (a * b ^ 3) * (X0 ^ 4 * X1 ^ 0) +
        MvPolynomial.C (3 * a * b ^ 2 * d + b ^ 3 * c) * (X0 ^ 3 * X1 ^ 1) +
        MvPolynomial.C (3 * a * b * d ^ 2 + 3 * b ^ 2 * c * d) * (X0 ^ 2 * X1 ^ 2) +
        MvPolynomial.C (a * d ^ 3 + 3 * b * c * d ^ 2) * (X0 ^ 1 * X1 ^ 3) +
        MvPolynomial.C (c * d ^ 3) * (X0 ^ 0 * X1 ^ 4) := by
      simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    rw [hexp, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        MvPolynomial.coeff_add, hc, hc, hc, hc, hc]; simp [h3]
  · change MvPolynomial.coeff mon22
      (1 * (MvPolynomial.C b * X0 + MvPolynomial.C d * X1) ^ 4) =
      if (4 : ℕ) = 2 then (a * d - b * c) ^ 2 else 0
    have hexp : 1 * (MvPolynomial.C b * X0 + MvPolynomial.C d * X1) ^ 4 =
        MvPolynomial.C (b ^ 4) * (X0 ^ 4 * X1 ^ 0) +
        MvPolynomial.C (4 * b ^ 3 * d) * (X0 ^ 3 * X1 ^ 1) +
        MvPolynomial.C (6 * b ^ 2 * d ^ 2) * (X0 ^ 2 * X1 ^ 2) +
        MvPolynomial.C (4 * b * d ^ 3) * (X0 ^ 1 * X1 ^ 3) +
        MvPolynomial.C (d ^ 4) * (X0 ^ 0 * X1 ^ 4) := by
      simp only [map_mul, map_pow, map_ofNat]; ring
    rw [hexp, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        MvPolynomial.coeff_add, hc, hc, hc, hc, hc]; simp [h6]

private lemma qMap_symAction (g : Matrix (Fin 2) (Fin 2) ℤ)
    {f : MvPolynomial (Fin 2) ℤ_[3]} (hf : f.IsHomogeneous 4) :
    qMap (symAction 3 g f) = (g.det : ZMod 3) ^ 2 * qMap f := by
  have hmap : ∀ P : MvPolynomial (Fin 2) ℤ_[3],
      qMap P = MvPolynomial.coeff mon22 (MvPolynomial.map PadicInt.toZMod P) := by
    intro P; simp [qMap, MvPolynomial.coeff_map]
  conv_lhs => rw [MvPolynomial.as_sum f]
  rw [map_sum, qMap_sum]
  have hterm : ∀ s ∈ f.support,
      qMap (symAction 3 g (MvPolynomial.monomial s (MvPolynomial.coeff s f))) =
      if s = mon22 then (g.det : ZMod 3) ^ 2 * PadicInt.toZMod (MvPolynomial.coeff s f)
      else 0 := by
    intro s hs
    have hdeg : s 0 + s 1 = 4 := by
      have hw := hf (MvPolynomial.mem_support_iff.mp hs)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hw
    have hs1lt : s 1 < 5 := by omega
    have hs0 : s 0 = 4 - s 1 := by omega
    have hC : symAction 3 g (MvPolynomial.C (MvPolynomial.coeff s f)) =
        MvPolynomial.C (MvPolynomial.coeff s f) := by
      simp [symAction, MvPolynomial.algebraMap_eq]
    rw [hmap, MvPolynomial.monomial_eq, map_mul, hC, map_mul, MvPolynomial.map_C,
      MvPolynomial.coeff_C_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow]
    have hx0 : MvPolynomial.map PadicInt.toZMod (symAction 3 g (MvPolynomial.X 0)) =
        MvPolynomial.C (g 0 0 : ZMod 3) * MvPolynomial.X 0 +
          MvPolynomial.C (g 1 0 : ZMod 3) * MvPolynomial.X 1 := by
      simp [symAction]
    have hx1 : MvPolynomial.map PadicInt.toZMod (symAction 3 g (MvPolynomial.X 1)) =
        MvPolynomial.C (g 0 1 : ZMod 3) * MvPolynomial.X 0 +
          MvPolynomial.C (g 1 1 : ZMod 3) * MvPolynomial.X 1 := by
      simp [symAction]
    rw [hx0, hx1, hs0]
    have hkey := mod3_poly_key (g 0 0 : ZMod 3) (g 0 1 : ZMod 3)
      (g 1 0 : ZMod 3) (g 1 1 : ZMod 3) ⟨s 1, hs1lt⟩
    simp only at hkey
    rw [hkey]
    have hseq : s = mon22 ↔ s 1 = 2 := by
      constructor
      · rintro rfl
        have : (Finsupp.single (0 : Fin 2) 2) 1 = 0 :=
          Finsupp.single_eq_of_ne (by norm_num)
        simp [mon22, this]
      · intro h2
        ext i
        fin_cases i
        · have : (Finsupp.single (1 : Fin 2) 2) 0 = 0 :=
            Finsupp.single_eq_of_ne (by norm_num)
          simp [mon22, this]; omega
        · have : (Finsupp.single (0 : Fin 2) 2) 1 = 0 :=
            Finsupp.single_eq_of_ne (by norm_num)
          simp [mon22, this, h2]
    have hdet : (g.det : ZMod 3) =
        (g 0 0 : ZMod 3) * (g 1 1 : ZMod 3) - (g 0 1 : ZMod 3) * (g 1 0 : ZMod 3) := by
      rw [Matrix.det_fin_two]; push_cast; ring
    by_cases h2 : s 1 = 2
    · rw [if_pos h2, if_pos (hseq.mpr h2), hdet, mul_comm]
    · rw [if_neg h2, if_neg (mt hseq.mp h2), mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : mon22 ∈ f.support
  · rw [Finset.sum_eq_single mon22 (fun b _ hb => if_neg hb) (fun h => (h hmem).elim),
      if_pos rfl]
    rfl
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun he : b = mon22 => hmem (he ▸ hb)))]
    have hzero : MvPolynomial.coeff mon22 f = 0 :=
      MvPolynomial.notMem_support_iff.mp hmem
    simp [qMap, hzero]

private noncomputable def v22 : MvPolynomial (Fin 2) ℤ_[3] :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2

private lemma v22_isHomogeneous : v22.IsHomogeneous 4 :=
  ((MvPolynomial.isHomogeneous_X ℤ_[3] (0 : Fin 2)).pow 2).mul
    ((MvPolynomial.isHomogeneous_X ℤ_[3] (1 : Fin 2)).pow 2)

private lemma qMap_v22 : qMap v22 = 1 := by
  have hmon : v22 = MvPolynomial.monomial mon22 1 := by
    rw [v22, mon22, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul]
  simp [qMap, hmon]

/-! ### Section 3: Mod-3 homomorphisms `Hom3 Γ` and induced map `qH1` -/

private structure Hom3 (Γ : Subgroup SL2Z) where
  toFun : Γ → ZMod 3
  map_mul' : ∀ g h : Γ, toFun (g * h) = toFun g + toFun h

private lemma hom3_ext {Γ : Subgroup SL2Z} {φ₁ φ₂ : Hom3 Γ}
    (h : ∀ g, φ₁.toFun g = φ₂.toFun g) : φ₁ = φ₂ := by
  cases φ₁; cases φ₂; simp only [Hom3.mk.injEq]; exact funext h

private instance instAddCommGroupHom3 (Γ : Subgroup SL2Z) : AddCommGroup (Hom3 Γ) where
  zero := ⟨fun _ => 0, fun _ _ => (add_zero 0).symm⟩
  add φ ψ := ⟨fun g => φ.toFun g + ψ.toFun g, fun g h => by
    rw [φ.map_mul', ψ.map_mul']; ring⟩
  neg φ := ⟨fun g => -φ.toFun g, fun g h => by rw [φ.map_mul']; ring⟩
  sub φ ψ := ⟨fun g => φ.toFun g - ψ.toFun g, fun g h => by
    rw [φ.map_mul', ψ.map_mul']; ring⟩
  nsmul n φ := ⟨fun g => n • φ.toFun g, fun g h => by rw [φ.map_mul', smul_add]⟩
  zsmul n φ := ⟨fun g => n • φ.toFun g, fun g h => by rw [φ.map_mul', smul_add]⟩
  add_assoc _ _ _ := hom3_ext (fun _ => add_assoc _ _ _)
  zero_add _ := hom3_ext (fun _ => zero_add _)
  add_zero _ := hom3_ext (fun _ => add_zero _)
  add_comm _ _ := hom3_ext (fun _ => add_comm _ _)
  neg_add_cancel _ := hom3_ext (fun _ => neg_add_cancel _)
  sub_eq_add_neg _ _ := hom3_ext (fun _ => sub_eq_add_neg _ _)
  nsmul_zero _ := hom3_ext (fun _ => zero_nsmul _)
  nsmul_succ _ _ := hom3_ext (fun _ => succ_nsmul _ _)
  zsmul_zero' _ := hom3_ext (fun _ => zero_zsmul _)
  zsmul_succ' _ _ := hom3_ext (fun _ => SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := hom3_ext (fun _ => SubNegMonoid.zsmul_neg' _ _)

private lemma hom3_one {Γ : Subgroup SL2Z} (φ : Hom3 Γ) : φ.toFun 1 = 0 := by
  have h := φ.map_mul' 1 1
  rw [mul_one] at h
  exact left_eq_add.mp h

private lemma hom3_inv {Γ : Subgroup SL2Z} (φ : Hom3 Γ) (g : Γ) :
    φ.toFun g⁻¹ = -φ.toFun g := by
  have h := φ.map_mul' g⁻¹ g
  rw [inv_mul_cancel, hom3_one, add_comm] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private def hom3Smul {Γ : Subgroup SL2Z} (a : ZMod 3) (φ : Hom3 Γ) : Hom3 Γ :=
  ⟨fun g => a * φ.toFun g, fun g h => by rw [φ.map_mul', mul_add]⟩

private noncomputable def qCocycle (Γ : Subgroup SL2Z) :
    Cocycles Γ 3 4 →+ Hom3 Γ where
  toFun c := ⟨fun g => qMap (c.1 g), fun g h => by
    rw [c.2.2 g h, qMap_add, qMap_symAction _ (c.2.1 h), (g : SL2Z).2]
    simp⟩
  map_zero' := hom3_ext (fun _ => qMap_zero)
  map_add' c₁ c₂ := hom3_ext (fun _ => qMap_add _ _)

private noncomputable def qH1 (Γ : Subgroup SL2Z) : H1 Γ 3 4 →+ Hom3 Γ :=
  QuotientAddGroup.lift (Coboundaries Γ 3 4).toAddSubgroup (qCocycle Γ) (by
    rintro c ⟨v, hvk, hv⟩
    refine hom3_ext (fun g => ?_)
    change qMap (c.1 g) = 0
    rw [hv g, qMap_sub, qMap_symAction _ hvk, (g : SL2Z).2]
    simp)

private lemma qH1_smul {Γ : Subgroup SL2Z} (r : ℤ_[3]) (y : H1 Γ 3 4) :
    qH1 Γ (r • y) = hom3Smul (PadicInt.toZMod r) (qH1 Γ y) := by
  refine Quotient.inductionOn' y (fun c => ?_)
  exact hom3_ext (fun g => qMap_smul r (c.1 g))

private lemma zmod3_sq_eq_one {n : ℤ} (h : ¬ ((3 : ℤ) ∣ n)) :
    (n : ZMod 3) ^ 2 = 1 := by
  have h0 : (n : ZMod 3) ≠ 0 := by
    intro hz
    exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp hz)
  have hlt : (n : ZMod 3).val < 3 := ZMod.val_lt _
  have hcast : (((n : ZMod 3).val : ℕ) : ZMod 3) = (n : ZMod 3) := ZMod.natCast_zmod_val _
  set v := (n : ZMod 3).val
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with hv | hv | hv
  · rw [hv, Nat.cast_zero] at hcast; exact absurd hcast.symm h0
  · rw [← hcast, hv]; rfl
  · rw [← hcast, hv]; rfl

private lemma qH1_doubleCoset_zero {Γ₁ Γ₂ : Subgroup SL2Z}
    {α : Matrix (Fin 2) (Fin 2) ℤ} (hdet : α.det ≠ 0) (hdvd : (3 : ℤ) ∣ α.det)
    {m : ℕ} {β : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (hβ : IsLeftTransversal Γ₁ Γ₂ α β) (x : H1 Γ₁ 3 4) :
    qH1 Γ₂ (doubleCosetOp Γ₁ Γ₂ 3 4 α x) = 0 := by
  refine Quotient.inductionOn' x (fun c => ?_)
  obtain ⟨c', hq, hf⟩ := doubleCosetOp_spec 3 4 hdet hβ c
  change qH1 Γ₂ (doubleCosetOp Γ₁ Γ₂ 3 4 α (Submodule.Quotient.mk c)) = 0
  rw [hq]
  refine hom3_ext (fun g => ?_)
  obtain ⟨σ, γ, _, hstep⟩ := transversal_step hβ g
  change qMap (c'.1 g) = 0
  rw [hf g σ γ hstep, qMap_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [qMap_symAction _ (c.2.1 (γ i))]
  have hadj : (Matrix.adjugate (β i)).det = α.det := by
    rw [Matrix.det_adjugate, Fintype.card_fin, pow_one, det_of_mem_doubleCoset (hβ.1 i)]
  have hz : ((Matrix.adjugate (β i)).det : ZMod 3) = 0 := by
    rw [hadj]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd α.det 3).mpr hdvd
  simp [hz]

private lemma qH1_doubleCoset_coprime {Γ₁ Γ₂ : Subgroup SL2Z}
    {α : Matrix (Fin 2) (Fin 2) ℤ} (hdet : α.det ≠ 0) (hndvd : ¬ ((3 : ℤ) ∣ α.det))
    {m : ℕ} {β : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (hβ : IsLeftTransversal Γ₁ Γ₂ α β) (x : H1 Γ₁ 3 4) (g : Γ₂)
    {σ : Fin m → Fin m} {γ : Fin m → Γ₁}
    (hstep : ∀ i, β i * (g : SL2Z).1 = (γ i : SL2Z).1 * β (σ i)) :
    (qH1 Γ₂ (doubleCosetOp Γ₁ Γ₂ 3 4 α x)).toFun g =
      ∑ i : Fin m, (qH1 Γ₁ x).toFun (γ i) := by
  obtain ⟨c, rfl⟩ : ∃ c, Submodule.Quotient.mk c = x := Quotient.exists_rep x
  obtain ⟨c', hq, hf⟩ := doubleCosetOp_spec 3 4 hdet hβ c
  have h1 : (qH1 Γ₂ (doubleCosetOp Γ₁ Γ₂ 3 4 α (Submodule.Quotient.mk c))).toFun g =
      qMap (c'.1 g) := by rw [hq]; rfl
  refine h1.trans ?_
  rw [hf g σ γ hstep, qMap_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [qMap_symAction _ (c.2.1 (γ i))]
  have hadj : (Matrix.adjugate (β i)).det = α.det := by
    rw [Matrix.det_adjugate, Fintype.card_fin, pow_one, det_of_mem_doubleCoset (hβ.1 i)]
  rw [hadj, zmod3_sq_eq_one hndvd, one_mul]; rfl

private lemma prime_eleven : Nat.Prime 11 :=
  Nat.prime_def.mpr ⟨by omega, fun m hm => by
    have hle : m ≤ 11 := Nat.le_of_dvd (by omega) hm
    rcases (by omega :
        m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
        m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩

private instance instFactPrime11 : Fact (Nat.Prime 11) :=
  ⟨prime_eleven⟩

private def mat2 (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (Matrix.of ![![a, b], ![c, d]])

private lemma mat2_det (a b c d : ℤ) : (mat2 a b c d).det = a * d - b * c := by
  simp [mat2, Matrix.det_fin_two_of]

private def mkSL2 (a b c d : ℤ) (h : a * d - b * c = 1) : SL2Z :=
  ⟨mat2 a b c d, (mat2_det a b c d).trans h⟩

private lemma sl2_inv_apply (g : SL2Z) :
    g⁻¹.1 0 0 = g.1 1 1 ∧ g⁻¹.1 0 1 = -g.1 0 1 ∧
      g⁻¹.1 1 0 = -g.1 1 0 ∧ g⁻¹.1 1 1 = g.1 0 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  exact ⟨rfl, rfl, rfl, rfl⟩

private lemma zmod11_zero : ((11 : ℤ) : ZMod 11) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd 11 11).mpr (dvd_refl 11)

/-! ### Section 4: Explicit coset transversals and Hecke algebra commutativity -/

private lemma mem_gamma0_iff {M : ℕ} {g : SL2Z} :
    g ∈ CongruenceSubgroup.Gamma0 M ↔ ((M : ℤ) ∣ g.1 1 0) := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma mem_gamma1_iff {N : ℕ} {g : SL2Z} :
    g ∈ CongruenceSubgroup.Gamma1 N ↔
      (g.1 0 0 : ZMod N) = 1 ∧ (g.1 1 1 : ZMod N) = 1 ∧ ((N : ℤ) ∣ g.1 1 0) := by
  rw [CongruenceSubgroup.Gamma1_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma mem_gamma1_of_first_col {N : ℕ} {g : SL2Z}
    (h00 : (g.1 0 0 : ZMod N) = 1) (h10 : (N : ℤ) ∣ g.1 1 0) :
    g ∈ CongruenceSubgroup.Gamma1 N := by
  rw [mem_gamma1_iff]
  refine ⟨h00, ?_, h10⟩
  have hdet : (g.1.det : ZMod N) = (1 : ZMod N) := by rw [g.2, Int.cast_one]
  rw [Matrix.det_fin_two] at hdet
  push_cast at hdet
  have hc : (g.1 1 0 : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr h10
  rw [h00, hc, one_mul, mul_zero, sub_zero] at hdet
  exact hdet

private lemma gamma10_one_eq (N : ℕ) :
    Gamma10 N 1 = CongruenceSubgroup.Gamma1 N := by
  ext g
  simp only [Gamma10, Subgroup.mem_inf, CongruenceSubgroup.Gamma0_mem, and_iff_left_iff_imp]
  intro _; exact Subsingleton.elim _ _

private lemma mkSL2_inv (a b c d : ℤ) (h : a * d - b * c = 1) :
    (mkSL2 a b c d h)⁻¹ = mkSL2 d (-b) (-c) a (by linarith) := by
  apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext r s; fin_cases r <;> fin_cases s <;> simp [mkSL2, mat2]
private lemma mkSL2_neg (a b c d : ℤ) (h : a * d - b * c = 1) :
    -(mkSL2 a b c d h) = mkSL2 (-a) (-b) (-c) (-d) (by linarith) := by
  apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_neg]
  ext r s; fin_cases r <;> fin_cases s <;> simp [mkSL2, mat2]
private lemma mkSL2_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ)
    (h₁ : a₁ * d₁ - b₁ * c₁ = 1) (h₂ : a₂ * d₂ - b₂ * c₂ = 1) :
    mkSL2 a₁ b₁ c₁ d₁ h₁ * mkSL2 a₂ b₂ c₂ d₂ h₂ =
      mkSL2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂)
        (by linear_combination (a₁ * d₁ - b₁ * c₁) * h₂ + h₁) := by
  apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_mul]
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two]
private lemma sl2_neg_neg (a : SL2Z) : -(-a) = a := Subtype.ext (neg_neg a.1)
private lemma sl2_neg_mul (a b : SL2Z) : (-a) * b = -(a * b) := Subtype.ext (neg_mul a.1 b.1)
private lemma sl2_mul_neg (a b : SL2Z) : a * (-b) = -(a * b) := Subtype.ext (mul_neg a.1 b.1)
private lemma sl2_neg_eq_iff {a b : SL2Z} : -a = b ↔ a = -b :=
  ⟨fun h => by rw [← h, sl2_neg_neg], fun h => by rw [h, sl2_neg_neg]⟩
private lemma sl2_adj_det (g : SL2Z) : g.1.adjugate.det = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_inv]; exact g⁻¹.2
private lemma zmod3_11 : (11 : ZMod 3) = 2 := by
  rw [show (11 : ZMod 3) = ((2 + 3 * 3 : ℕ) : ZMod 3) by norm_num,
    Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]; rfl
private lemma zmod3_12 : (12 : ZMod 3) = 0 := by
  rw [show (12 : ZMod 3) = ((4 * 3 : ℕ) : ZMod 3) by norm_num,
    Nat.cast_mul, ZMod.natCast_self, mul_zero]
private lemma zmod11_12 : (12 : ZMod 11) = 1 := by
  rw [show (12 : ZMod 11) = ((1 + 11 : ℕ) : ZMod 11) by norm_num,
    Nat.cast_add, ZMod.natCast_self, add_zero]; rfl
private lemma gamma1_le_gamma0 {g : SL2Z} (hg : g ∈ CongruenceSubgroup.Gamma1 11) :
    g ∈ CongruenceSubgroup.Gamma0 11 :=
  mem_gamma0_iff.mpr (mem_gamma1_iff.mp hg).2.2

private lemma mem_gamma10_iff {l : ℕ} (hl : l = 1 ∨ l = 3) {g : SL2Z} :
    g ∈ Gamma10 11 l ↔ (g.1 0 0 : ZMod 11) = 1 ∧ ((11 * l : ℤ) ∣ g.1 1 0) := by
  constructor
  · rintro ⟨hg1, hg0⟩
    obtain ⟨h0, _, hc⟩ := mem_gamma1_iff.mp hg1
    have hc0 := mem_gamma0_iff.mp hg0
    refine ⟨h0, ?_⟩
    rcases hl with rfl | rfl
    · simpa using hc
    · exact (show IsCoprime (11 : ℤ) 3 from ⟨-1, 4, by norm_num⟩).mul_dvd hc hc0
  · rintro ⟨h00, h10⟩
    refine ⟨mem_gamma1_of_first_col h00 (dvd_trans ⟨l, rfl⟩ h10), ?_⟩
    exact mem_gamma0_iff.mpr (dvd_trans ⟨11, mul_comm _ _⟩ h10)

private def dSet (L n : ℕ) (u : (ZMod 11)ˣ) : Set (Matrix (Fin 2) (Fin 2) ℤ) :=
  {M | M.det = (n : ℤ) ∧ ((L : ℤ) ∣ M 1 0) ∧ (M 0 0 : ZMod 11) = ((u⁻¹ : (ZMod 11)ˣ) : ZMod 11)}

private def IsSetTransversal (Γ : Subgroup SL2Z) (S : Set (Matrix (Fin 2) (Fin 2) ℤ))
    {m : ℕ} (β : Fin m → Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (∀ i, β i ∈ S) ∧ ∀ M ∈ S, ∃! i, ∃ g : Γ, M = (g : SL2Z).1 * β i

private lemma leftTransversal_of_set {Γ₁ Γ₂ : Subgroup SL2Z}
    {α : Matrix (Fin 2) (Fin 2) ℤ} {S : Set (Matrix (Fin 2) (Fin 2) ℤ)}
    {m : ℕ} {β : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (hsub : doubleCoset Γ₁ Γ₂ α ⊆ S)
    (hmem : ∀ i, β i ∈ doubleCoset Γ₁ Γ₂ α)
    (htr : IsSetTransversal Γ₁ S β) :
    doubleCoset Γ₁ Γ₂ α = S ∧ IsLeftTransversal Γ₁ Γ₂ α β := by
  have heq : doubleCoset Γ₁ Γ₂ α = S := by
    refine Set.Subset.antisymm hsub (fun M hM => ?_)
    obtain ⟨i, ⟨g, rfl⟩, _⟩ := htr.2 M hM
    exact mul_left_mem_doubleCoset (hmem i) g
  exact ⟨heq, hmem, fun M hM => htr.2 M (heq ▸ hM)⟩

private lemma bezout_sl2 (L e : ℕ) (hcop : e.Coprime L) :
    ∃ σ : SL2Z, σ.1 1 0 = (L : ℤ) ∧ σ.1 1 1 = (e : ℤ) := by
  have hg : (e.gcd L : ℤ) = (e : ℤ) * Nat.gcdA e L + (L : ℤ) * Nat.gcdB e L :=
    Nat.gcd_eq_gcd_ab e L
  rw [hcop, Nat.cast_one] at hg
  exact ⟨mkSL2 (Nat.gcdA e L) (-Nat.gcdB e L) (L : ℤ) (e : ℤ) (by linarith), rfl, rfl⟩

private lemma sigma_diamond_lift (d : (ZMod 11)ˣ) :
    ∃ σ₁ σ₂ : SL2Z,
      σ₁ ∈ CongruenceSubgroup.Gamma0 33 ∧
      σ₂ ∈ CongruenceSubgroup.Gamma0 33 ∧
      (σ₁.1 1 1 : ZMod 11) = (d : ZMod 11) ∧
      (σ₂.1 1 1 : ZMod 11) = (d : ZMod 11) ∧
      (Matrix.of ![![1, 0], ![0, 3]]) * σ₁.1 = σ₂.1 * (Matrix.of ![![1, 0], ![0, 3]]) := by
  let v : ℕ := (d : ZMod 11).val
  have hv_pos : 0 < v := Nat.pos_of_ne_zero (fun h => d.ne_zero (by
    have hv := ZMod.natCast_zmod_val (d : ZMod 11)
    change (v : ZMod 11) = (d : ZMod 11) at hv
    rw [h, Nat.cast_zero] at hv; exact hv.symm))
  have hv_lt : v < 11 := ZMod.val_lt _
  let e : ℕ := if 3 ∣ v then v + 11 else v
  have he_mod : (e : ZMod 11) = (d : ZMod 11) := by
    by_cases h3 : 3 ∣ v
    · simp only [e, if_pos h3, Nat.cast_add]
      rw [ZMod.natCast_zmod_val]
      have h11 : ((11 : ℕ) : ZMod 11) = 0 := ZMod.natCast_self 11
      rw [h11, add_zero]
    · simp only [e, if_neg h3]; exact ZMod.natCast_zmod_val _
  have he_cop11 : e.Coprime 11 := by
    rw [Nat.coprime_comm, instFactPrime11.out.coprime_iff_not_dvd]
    intro hdvd
    have : (e : ZMod 11) = 0 := (ZMod.natCast_eq_zero_iff e 11).mpr hdvd
    exact d.ne_zero (he_mod ▸ this)
  have he_cop3 : e.Coprime 3 := by
    rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
    by_cases h3 : 3 ∣ v
    · simp only [e, if_pos h3]; omega
    · simp only [e, if_neg h3]; exact h3
  have he_cop99 : e.Coprime 99 := by
    rw [show (99 : ℕ) = 11 * 3 ^ 2 by norm_num]
    exact he_cop11.mul_right (he_cop3.pow_right 2)
  have hg : (e.gcd 99 : ℤ) = (e : ℤ) * Nat.gcdA e 99 + 99 * Nat.gcdB e 99 :=
    Nat.gcd_eq_gcd_ab e 99
  rw [he_cop99, Nat.cast_one] at hg
  let a : ℤ := Nat.gcdA e 99
  let b : ℤ := -Nat.gcdB e 99
  let σ₁ : SL2Z := mkSL2 a (3 * b) 33 (e : ℤ) (by linarith)
  let σ₂ : SL2Z := mkSL2 a b 99 (e : ℤ) (by linarith)
  refine ⟨σ₁, σ₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_gamma0_iff]; exact ⟨1, by simp [σ₁, mkSL2, mat2]⟩
  · rw [mem_gamma0_iff]; exact ⟨3, by simp [σ₂, mkSL2, mat2]⟩
  · simp [σ₁, mkSL2, mat2, he_mod]
  · simp [σ₂, mkSL2, mat2, he_mod]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [σ₁, σ₂, mkSL2, mat2] <;> ring

private lemma doubleCoset_sigma {l : ℕ} (hl : l = 1 ∨ l = 3)
    {σ : SL2Z} (hσ0 : ((11 * l : ℤ) ∣ σ.1 1 0)) {d : (ZMod 11)ˣ}
    (hσd : (σ.1 1 1 : ZMod 11) = (d : ZMod 11)) :
    doubleCoset (Gamma10 11 l) (Gamma10 11 l) σ.1 = dSet (11 * l) 1 d ∧
      IsLeftTransversal (Gamma10 11 l) (Gamma10 11 l) σ.1 (fun _ : Fin 1 => σ.1) := by
  have hσ00 : (σ.1 0 0 : ZMod 11) = ((d⁻¹ : (ZMod 11)ˣ) : ZMod 11) := by
    have hdet : (σ.1.det : ZMod 11) = 1 := by rw [σ.2, Int.cast_one]
    rw [Matrix.det_fin_two] at hdet; push_cast at hdet
    have hc : (σ.1 1 0 : ZMod 11) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (dvd_trans ⟨l, rfl⟩ hσ0)
    rw [hc, hσd, mul_zero, sub_zero] at hdet
    rw [Units.val_inv_eq_inv_val]; exact eq_inv_of_mul_eq_one_left hdet
  apply leftTransversal_of_set
  · rintro M ⟨g₁, g₂, rfl⟩
    obtain ⟨hg₁0, hg₁c⟩ := (mem_gamma10_iff hl).mp g₁.2
    obtain ⟨hg₂0, hg₂c⟩ := (mem_gamma10_iff hl).mp g₂.2
    refine ⟨by rw [Matrix.det_mul, Matrix.det_mul, g₁.1.2, σ.2, g₂.1.2]; simp, ?_, ?_⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left hg₁c _)
          (dvd_mul_of_dvd_right hσ0 _)) _)
        (dvd_mul_of_dvd_right hg₂c _)
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]; push_cast
      have hc1 : ((g₁ : SL2Z).1 1 0 : ZMod 11) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (dvd_trans ⟨l, rfl⟩ hg₁c)
      have hc2 : ((g₂ : SL2Z).1 1 0 : ZMod 11) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (dvd_trans ⟨l, rfl⟩ hg₂c)
      have hcs : (σ.1 1 0 : ZMod 11) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (dvd_trans ⟨l, rfl⟩ hσ0)
      simp only [hg₁0, hg₂0, hc2, hcs, hσ00, Units.val_inv_eq_inv_val]; ring
  · intro _; exact ⟨1, 1, by simp⟩
  · refine ⟨fun _ => ⟨by rw [σ.2]; simp, hσ0, hσ00⟩, fun M ⟨hdet, hc, h00⟩ => ?_⟩
    refine ⟨0, ?_, fun i _ => Subsingleton.elim i 0⟩
    let g : SL2Z := ⟨M, by simpa using hdet⟩ * σ⁻¹
    have hgmem : g ∈ Gamma10 11 l := by
      rw [mem_gamma10_iff hl]
      obtain ⟨hi00, _, hi10, _⟩ := sl2_inv_apply σ
      have hgc : g.1 1 0 = M 1 0 * σ.1 1 1 - M 1 1 * σ.1 1 0 := by
        change (M * σ⁻¹.1) 1 0 = _
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hi00, hi10]; ring
      have hg0 : g.1 0 0 = M 0 0 * σ.1 1 1 - M 0 1 * σ.1 1 0 := by
        change (M * σ⁻¹.1) 0 0 = _
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hi00, hi10]; ring
      refine ⟨?_, ?_⟩
      · rw [hg0]; push_cast
        have hcs : (σ.1 1 0 : ZMod 11) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (dvd_trans ⟨l, rfl⟩ hσ0)
        rw [h00, hσd, hcs, mul_zero, sub_zero, Units.inv_mul]
      · rw [hgc]
        exact dvd_sub (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_right hσ0 _)
    exact ⟨⟨g, hgmem⟩, by
      let Msl : SL2Z := ⟨M, by simpa using hdet⟩
      have hMs : g * σ = Msl := inv_mul_cancel_right Msl σ
      exact (congrArg Subtype.val hMs).symm⟩

private lemma diamondEnd_eq {l : ℕ} (hl : l = 1 ∨ l = 3) (d : (ZMod 11)ˣ)
    {σ : SL2Z} (hσ0 : ((11 * l : ℤ) ∣ σ.1 1 0))
    (hσd : (σ.1 1 1 : ZMod 11) = (d : ZMod 11)) :
    diamondEnd 11 (11 * l) (Gamma10 11 l) 3 4 d =
      doubleCosetOp (Gamma10 11 l) (Gamma10 11 l) 3 4 σ.1 := by
  have hex : ∃ τ : SL2Z,
      τ ∈ CongruenceSubgroup.Gamma0 (11 * l) ∧ (τ.1 1 1 : ZMod 11) = (d : ZMod 11) :=
    ⟨σ, (mem_gamma0_iff).mpr (by exact_mod_cast hσ0), hσd⟩
  rw [diamondEnd, dif_pos hex]
  obtain ⟨hτ0, hτd⟩ := Classical.choose_spec hex
  rw [mem_gamma0_iff] at hτ0
  apply doubleCosetOp_congr
  rw [(doubleCoset_sigma hl (by exact_mod_cast hτ0) hτd).1,
    (doubleCoset_sigma hl hσ0 hσd).1]

private noncomputable def betaPrime (l q : ℕ) (hcop : q.Coprime (11 * l)) :
    Fin (q + 1) → Matrix (Fin 2) (Fin 2) ℤ := fun i =>
  if i.1 < q then (Matrix.of ![![(1 : ℤ), (i.1 : ℤ)], ![0, (q : ℤ)]])
  else (Classical.choose (bezout_sl2 (11 * l) q hcop)).1 * (Matrix.of ![![(q : ℤ), 0], ![0, 1]])

private lemma prime_right_factor {l q n : ℕ} (_ : l = 1 ∨ l = 3)
    (hq : q.Prime) (hcop : q.Coprime (11 * l)) (u : (ZMod 11)ˣ)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M ∈ dSet (11 * l) (n * q) u) :
    ∃ (j : Fin (q + 1)) (M' : Matrix (Fin 2) (Fin 2) ℤ),
      M' ∈ dSet (11 * l) n u ∧ M = M' * betaPrime l q hcop j := by
  have hq_pos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq.pos
  have hq_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  rcases hM with ⟨hdet, hc, h00⟩
  have hqdvd_det : (q : ℤ) ∣ M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    rw [← Matrix.det_fin_two, hdet]; exact ⟨n, by push_cast; ring⟩
  let σq := Classical.choose (bezout_sl2 (11 * l) q hcop)
  obtain ⟨hσc, hσd⟩ := Classical.choose_spec (bezout_sl2 (11 * l) q hcop)
  have hσ00 : (σq.1 0 0 : ZMod 11) * (q : ZMod 11) = 1 := by
    have hd : (σq.1.det : ZMod 11) = 1 := by rw [σq.2, Int.cast_one]
    rw [Matrix.det_fin_two, hσc, hσd] at hd; push_cast at hd
    rw [show (11 : ZMod 11) = 0 from ZMod.natCast_self 11] at hd; simpa using hd
  have hL_cop : IsCoprime (q : ℤ) (11 * l : ℤ) := by
    exact_mod_cast hcop.isCoprime
  by_cases hcol0 : ((q : ℤ) ∣ M 0 0) ∧ ((q : ℤ) ∣ M 1 0)
  · rcases hcol0 with ⟨⟨a0, ha0⟩, ⟨c0, hc0⟩⟩
    let N0 : Matrix (Fin 2) (Fin 2) ℤ := mat2 a0 (M 0 1) c0 (M 1 1)
    have hMN0 : M = N0 * (Matrix.of ![![(q : ℤ), 0], ![0, 1]]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [N0, mat2, ha0, hc0] <;> ring
    let M' : Matrix (Fin 2) (Fin 2) ℤ := N0 * σq⁻¹.1
    refine ⟨⟨q, Nat.lt_succ_self q⟩, M', ?_, ?_⟩
    · have hN0det : N0.det = (n : ℤ) := by
        have : M.det = N0.det * (q : ℤ) := by rw [hMN0, Matrix.det_mul]; simp
        rw [hdet] at this; push_cast at this
        exact mul_right_cancel₀ hq_pos.ne' (by linarith)
      have hc0L : ((11 * l : ℤ) ∣ c0) := by
        exact hL_cop.symm.dvd_of_dvd_mul_left (by
            rw [mul_comm,
            ← hc0]; push_cast at hc ⊢; rw [mul_comm (11 : ℤ)] at hc; exact hc)
      refine ⟨by rw [Matrix.det_mul, hN0det, σq⁻¹.2, mul_one], ?_, ?_⟩
      · obtain ⟨hi00, _, hi10, _⟩ := sl2_inv_apply σq
        have : M' 1 0 = c0 * (q : ℤ) - M 1 1 * (11 * l : ℤ) := by
          change (N0 * σq⁻¹.1) _ _ = _; simp only [N0, mat2, Matrix.mul_apply, Fin.sum_univ_two,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              hi00, hi10, σq, hσc, hσd]; push_cast; ring
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_left hc0L _) (dvd_mul_left _ _)
      · obtain ⟨hi00, _, hi10, _⟩ := sl2_inv_apply σq
        have : M' 0 0 = a0 * (q : ℤ) - M 0 1 * (11 * l : ℤ) := by
          change (N0 * σq⁻¹.1) _ _ = _; simp only [N0, mat2, Matrix.mul_apply, Fin.sum_univ_two,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              hi00, hi10, σq, hσc, hσd]; push_cast; ring
        rw [this, show a0 * (q : ℤ) = M 0 0 by linarith [ha0]]; push_cast
        rw [show (11 : ZMod 11) = 0 from ZMod.natCast_self 11, h00,
            Units.val_inv_eq_inv_val]; ring
    · simp only [betaPrime, lt_self_iff_false, ↓reduceIte, M']
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc σq⁻¹.1,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, hMN0]
  · -- Find r with 0 ≤ r < q such that q ∣ M 0 1 - r * M 0 0 and q ∣ M 1 1 - r * M 1 0
    have hexr : ∃ r : ℕ, r < q ∧
        ((q : ℤ) ∣ M 0 1 - (r : ℤ) * M 0 0) ∧ ((q : ℤ) ∣ M 1 1 - (r : ℤ) * M 1 0) := by
      let _ : Fact q.Prime := ⟨hq⟩
      let _ : NeZero q := ⟨hq.ne_zero⟩
      by_cases h0 : (q : ℤ) ∣ M 0 0
      · have h1 : ¬ ((q : ℤ) ∣ M 1 0) := fun h => hcol0 ⟨h0, h⟩
        have h1z : (M 1 0 : ZMod q) ≠ 0 :=
          fun hz => h1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz)
        let rz : ZMod q := (M 1 1 : ZMod q) * (M 1 0 : ZMod q)⁻¹
        refine ⟨rz.val, ZMod.val_lt rz, ?_, ?_⟩
        · have hd2 : (q : ℤ) ∣ M 1 1 - (rz.val : ℤ) * M 1 0 := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            simp [rz, mul_assoc, inv_mul_cancel₀ h1z]
          have hd01 : (q : ℤ) ∣ M 0 1 * M 1 0 := by
            have := dvd_sub (dvd_mul_of_dvd_left h0 (M 1 1)) hqdvd_det
            simpa using this
          have hq01 : (q : ℤ) ∣ M 0 1 :=
            (hq_prime.dvd_or_dvd hd01).resolve_right h1
          exact dvd_sub hq01 (dvd_mul_of_dvd_right h0 _)
        · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          simp [rz, mul_assoc, inv_mul_cancel₀ h1z]
      · have h0z : (M 0 0 : ZMod q) ≠ 0 :=
          fun hz => h0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz)
        let rz : ZMod q := (M 0 1 : ZMod q) * (M 0 0 : ZMod q)⁻¹
        have hd1 : (q : ℤ) ∣ M 0 1 - (rz.val : ℤ) * M 0 0 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          simp [rz, mul_assoc, inv_mul_cancel₀ h0z]
        have hd2 : (q : ℤ) ∣ M 1 1 - (rz.val : ℤ) * M 1 0 := by
          have hmul : (q : ℤ) ∣ M 0 0 * (M 1 1 - (rz.val : ℤ) * M 1 0) := by
            have heq : M 0 0 * (M 1 1 - (rz.val : ℤ) * M 1 0) =
                (M 0 0 * M 1 1 - M 0 1 * M 1 0) + M 1 0 * (M 0 1 - (rz.val : ℤ) * M 0 0) := by
              ring
            rw [heq]; exact dvd_add hqdvd_det (dvd_mul_of_dvd_right hd1 _)
          exact (hq_prime.dvd_or_dvd hmul).resolve_left h0
        exact ⟨rz.val, ZMod.val_lt rz, hd1, hd2⟩
    obtain ⟨r, hrlt, ⟨b0, hb0⟩, ⟨d0, hd0⟩⟩ := hexr
    let M' : Matrix (Fin 2) (Fin 2) ℤ := mat2 (M 0 0) b0 (M 1 0) d0
    have hMM' : M = M' * (Matrix.of ![![(1 : ℤ), (r : ℤ)], ![0, (q : ℤ)]]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M', mat2] <;> linarith
    refine ⟨⟨r, Nat.lt_succ_of_lt hrlt⟩, M', ?_, ?_⟩
    · have hM'det : M'.det = (n : ℤ) := by
        have : M.det = M'.det * (q : ℤ) := by rw [hMM', Matrix.det_mul]; simp
        rw [hdet] at this; push_cast at this
        exact mul_right_cancel₀ hq_pos.ne' (by linarith)
      exact ⟨hM'det, hc, h00⟩
    · simp only [betaPrime, hrlt, ↓reduceIte]; exact hMM'

private lemma prime_right_unique {l q : ℕ} (hq : q.Prime) (hcop : q.Coprime (11 * l))
    {A B : Matrix (Fin 2) (Fin 2) ℤ} (hAdet : ¬ ((q : ℤ) ∣ A.det))
    {j₁ j₂ : Fin (q + 1)}
    (heq : A * betaPrime l q hcop j₁ = B * betaPrime l q hcop j₂) :
    j₁ = j₂ ∧ A = B := by
  have hq_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq_ne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hcol0_iff : ∀ (X : Matrix (Fin 2) (Fin 2) ℤ) (j : Fin (q + 1)),
      ¬ ((q : ℤ) ∣ X.det) →
      (((q : ℤ) ∣ (X * betaPrime l q hcop j) 0 0) ∧
        ((q : ℤ) ∣ (X * betaPrime l q hcop j) 1 0) ↔ j.1 = q) := by
    intro X j hX
    by_cases hj : j.1 < q
    · simp only [betaPrime, hj, ↓reduceIte, Nat.ne_of_lt hj, iff_false]
      rintro ⟨h0, h1⟩
      have hX0 : (q : ℤ) ∣ X 0 0 := by simpa [mat2, Matrix.mul_apply, Fin.sum_univ_two] using h0
      have hX1 : (q : ℤ) ∣ X 1 0 := by simpa [mat2, Matrix.mul_apply, Fin.sum_univ_two] using h1
      apply hX
      rw [Matrix.det_fin_two]
      exact dvd_sub (dvd_mul_of_dvd_left hX0 _) (dvd_mul_of_dvd_right hX1 _)
    · have hjq : j.1 = q := by omega
      simp only [betaPrime, ↓reduceIte, hjq, lt_self_iff_false, iff_true]
      rw [← Matrix.mul_assoc]
      exact ⟨⟨(X * (Classical.choose (bezout_sl2 (11 * l) q hcop)).1) 0 0,
          by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring⟩,
        ⟨(X * (Classical.choose (bezout_sl2 (11 * l) q hcop)).1) 1 0,
          by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring⟩⟩
  have hBdet : ¬ ((q : ℤ) ∣ B.det) := by
    have hd : A.det * (betaPrime l q hcop j₁).det = B.det * (betaPrime l q hcop j₂).det := by
      rw [← Matrix.det_mul, ← Matrix.det_mul, heq]
    have hbd : ∀ j : Fin (q + 1), (betaPrime l q hcop j).det = (q : ℤ) := by
      intro j
      by_cases hj : j.1 < q
      · simp [betaPrime, hj]
      · simp [betaPrime, hj, (Classical.choose (bezout_sl2 (11 * l) q hcop)).2]
    rw [hbd, hbd] at hd
    rw [← mul_right_cancel₀ hq_ne hd]; exact hAdet
  have hj : j₁ = j₂ := by
    by_cases h1 : j₁.1 = q
    · have h2 : j₂.1 = q := by
        rw [← hcol0_iff B j₂ hBdet, ← heq, hcol0_iff A j₁ hAdet]; exact h1
      exact Fin.ext (h1.trans h2.symm)
    · have h2 : j₂.1 ≠ q := fun h2 => h1 (by
        rw [← hcol0_iff A j₁ hAdet, heq, hcol0_iff B j₂ hBdet]; exact h2)
      have h1lt : j₁.1 < q := by omega
      have h2lt : j₂.1 < q := by omega
      simp only [betaPrime, h1lt, h2lt, ↓reduceIte] at heq
      have ha0 : A 0 0 = B 0 0 := by
        simpa [mat2, Matrix.mul_apply, Fin.sum_univ_two] using
          congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) heq
      have ha1 : A 1 0 = B 1 0 := by
        simpa [mat2, Matrix.mul_apply, Fin.sum_univ_two] using
          congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) heq
      have hb0 : A 0 0 * (j₁.1 : ℤ) + A 0 1 * (q : ℤ) =
          A 0 0 * (j₂.1 : ℤ) + B 0 1 * (q : ℤ) := by
        have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) heq
        simpa [mat2, Matrix.mul_apply, Fin.sum_univ_two, ha0] using this
      have hb1 : A 1 0 * (j₁.1 : ℤ) + A 1 1 * (q : ℤ) =
          A 1 0 * (j₂.1 : ℤ) + B 1 1 * (q : ℤ) := by
        have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) heq
        simpa [mat2, Matrix.mul_apply, Fin.sum_univ_two, ha1] using this
      have hd0 : (q : ℤ) ∣ A 0 0 * ((j₁.1 : ℤ) - (j₂.1 : ℤ)) :=
        ⟨B 0 1 - A 0 1, by linarith⟩
      have hd1 : (q : ℤ) ∣ A 1 0 * ((j₁.1 : ℤ) - (j₂.1 : ℤ)) :=
        ⟨B 1 1 - A 1 1, by linarith⟩
      have hnotboth : ¬ (((q : ℤ) ∣ A 0 0) ∧ ((q : ℤ) ∣ A 1 0)) := by
        rintro ⟨x0, x1⟩; apply hAdet; rw [Matrix.det_fin_two]
        exact dvd_sub (dvd_mul_of_dvd_left x0 _) (dvd_mul_of_dvd_right x1 _)
      have hdj : (q : ℤ) ∣ ((j₁.1 : ℤ) - (j₂.1 : ℤ)) := by
        by_cases hx0 : (q : ℤ) ∣ A 0 0
        · have hx1 : ¬ ((q : ℤ) ∣ A 1 0) := fun h => hnotboth ⟨hx0, h⟩
          exact (hq_prime.dvd_or_dvd hd1).resolve_left hx1
        · exact (hq_prime.dvd_or_dvd hd0).resolve_left hx0
      rcases hdj with ⟨t, ht⟩
      have hlt1 : (j₁.1 : ℤ) < (q : ℤ) := Nat.cast_lt.mpr h1lt
      have hlt2 : (j₂.1 : ℤ) < (q : ℤ) := Nat.cast_lt.mpr h2lt
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht
      exact Fin.ext (by omega)
  subst hj
  have hbd : (betaPrime l q hcop j₁).det ≠ 0 := by
    by_cases hj : j₁.1 < q
    · simp [betaPrime, hj, hq.ne_zero, Matrix.det_fin_two_of]
    · simp [betaPrime, hj, (Classical.choose (bezout_sl2 (11 * l) q hcop)).2, hq.ne_zero,
        Matrix.det_fin_two_of]
  exact ⟨rfl, cancel_right_of_det_ne_zero hbd heq⟩

private lemma setTransversal_mul_prime {l n q : ℕ} (hl : l = 1 ∨ l = 3)
    (hq : q.Prime) (hcop : q.Coprime (11 * l)) (hqn : ¬ (q ∣ n))
    (u : (ZMod 11)ˣ) {m : ℕ} {β : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (hβ : IsSetTransversal (Gamma10 11 l) (dSet (11 * l) n u) β) :
    IsSetTransversal (Gamma10 11 l) (dSet (11 * l) (n * q) u)
      (fun r : Fin (m * (q + 1)) =>
        β (finProdFinEquiv.symm r).1 * betaPrime l q hcop (finProdFinEquiv.symm r).2) := by
  let σq := Classical.choose (bezout_sl2 (11 * l) q hcop)
  obtain ⟨hσc, hσd⟩ := Classical.choose_spec (bezout_sl2 (11 * l) q hcop)
  have hσ00 : (σq.1 0 0 : ZMod 11) * (q : ZMod 11) = 1 := by
    have hd : (σq.1.det : ZMod 11) = 1 := by rw [σq.2, Int.cast_one]
    rw [Matrix.det_fin_two, hσc, hσd] at hd; push_cast at hd
    rw [show (11 : ZMod 11) = 0 from ZMod.natCast_self 11] at hd; simpa using hd
  have hbp : ∀ j : Fin (q + 1), betaPrime l q hcop j ∈ dSet (11 * l) q 1 := by
    intro j
    by_cases hj : j.1 < q
    · exact ⟨by simp [betaPrime, hj], by simp [betaPrime, hj], by simp [betaPrime, hj]⟩
    · refine ⟨by simp [betaPrime, hj], ?_, ?_⟩
      · simp only [betaPrime, hj, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two, hσc]
        simp
      · simp only [betaPrime, hj, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two]
        simpa using hσ00
  refine ⟨fun r => ?_, fun M hM => ?_⟩
  · obtain ⟨hd1, hc1, h01⟩ := hβ.1 (finProdFinEquiv.symm r).1
    obtain ⟨hd2, hc2, h02⟩ := hbp (finProdFinEquiv.symm r).2
    refine ⟨by rw [Matrix.det_mul, hd1, hd2]; push_cast; rfl, ?_, ?_⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact dvd_add (dvd_mul_of_dvd_left hc1 _) (dvd_mul_of_dvd_right hc2 _)
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]; push_cast
      have hcz : ((betaPrime l q hcop (finProdFinEquiv.symm r).2) 1 0 : ZMod 11) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (dvd_trans ⟨l, rfl⟩ hc2)
      simp only [hcz, mul_zero, add_zero, h01, h02, Units.val_inv_eq_inv_val, inv_one,
          Units.val_one, mul_one]
  · obtain ⟨j, M', hM', rfl⟩ := prime_right_factor hl hq hcop u hM
    obtain ⟨i, ⟨g, rfl⟩, hiuniq⟩ := hβ.2 M' hM'
    refine ⟨finProdFinEquiv (i, j), ⟨g, by
      simp only [Equiv.symm_apply_apply, Matrix.mul_assoc]⟩, ?_⟩
    rintro r ⟨g', hg'⟩
    have hAdet : ¬ ((q : ℤ) ∣ ((g' : SL2Z).1 * β (finProdFinEquiv.symm r).1).det) := by
      rw [Matrix.det_mul, g'.1.2, one_mul, (hβ.1 _).1]
      exact_mod_cast hqn
    rw [← Matrix.mul_assoc] at hg'
    obtain ⟨hj, hA⟩ := prime_right_unique hq hcop hAdet hg'.symm
    have hi : (finProdFinEquiv.symm r).1 = i := hiuniq _ ⟨g', hA.symm⟩
    rw [← finProdFinEquiv.apply_symm_apply r]
    exact congrArg finProdFinEquiv (Prod.ext hi hj)

private lemma betaPrime_transversal {l q : ℕ} (hl : l = 1 ∨ l = 3)
    (hq : q.Prime) (hcop : q.Coprime (11 * l)) :
    doubleCoset (Gamma10 11 l) (Gamma10 11 l) (Matrix.of ![![(1 : ℤ), 0], ![0, (q : ℤ)]]) =
      dSet (11 * l) q 1 ∧
    IsLeftTransversal (Gamma10 11 l) (Gamma10 11 l)
      (Matrix.of ![![(1 : ℤ), 0], ![0, (q : ℤ)]]) (betaPrime l q hcop) := by
  have h1 : IsSetTransversal (Gamma10 11 l) (dSet (11 * l) 1 1)
      (fun _ : Fin 1 => (1 : Matrix (Fin 2) (Fin 2) ℤ)) :=
    ⟨(doubleCoset_sigma hl (σ := 1) (d := 1) (by simp) (by simp)).1 ▸
        (doubleCoset_sigma hl (σ := 1) (d := 1) (by simp) (by simp)).2.1,
      fun M hM => (doubleCoset_sigma hl (σ := 1) (d := 1) (by simp) (by simp)).2.2 M
        ((doubleCoset_sigma hl (σ := 1) (d := 1) (by simp) (by simp)).1.symm ▸ hM)⟩
  have hmul := setTransversal_mul_prime hl hq hcop
    (fun hd => hq.not_dvd_one hd) 1 h1
  apply leftTransversal_of_set
  · rintro M ⟨g₁, g₂, rfl⟩
    obtain ⟨hg₁0, hg₁c⟩ := (mem_gamma10_iff hl).mp g₁.2
    obtain ⟨hg₂0, hg₂c⟩ := (mem_gamma10_iff hl).mp g₂.2
    refine ⟨by simp [g₁.1.2, g₂.1.2], ?_, ?_⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact dvd_add
        (dvd_mul_of_dvd_left (by simpa using hg₁c) _)
        (dvd_mul_of_dvd_right hg₂c _)
    · have hc2 : ((g₂ : SL2Z).1 1 0 : ZMod 11) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (dvd_trans ⟨l, rfl⟩ hg₂c)
      simp [Matrix.mul_apply, Fin.sum_univ_two, hg₁0, hg₂0, hc2]
  · intro j
    by_cases hj : j.1 < q
    · simp only [betaPrime, hj, ↓reduceIte]
      let g₂ : SL2Z := mkSL2 1 (j.1 : ℤ) 0 1 (by ring)
      have hg₂ : g₂ ∈ Gamma10 11 l := (mem_gamma10_iff hl).mpr ⟨by simp [g₂, mkSL2, mat2],
          by simp [g₂, mkSL2, mat2]⟩
      refine ⟨1, ⟨g₂, hg₂⟩, ?_⟩
      ext r s; fin_cases r <;> fin_cases s <;> simp [g₂, mkSL2, mat2]
    · simp only [betaPrime, hj, ↓reduceIte]
      let σq := Classical.choose (bezout_sl2 (11 * l) q hcop)
      obtain ⟨hσc, hσd⟩ := Classical.choose_spec (bezout_sl2 (11 * l) q hcop)
      have hdet : σq.1 0 0 * (q : ℤ) - σq.1 0 1 * (11 * l : ℤ) = 1 := by
        have := σq.2; rw [Matrix.det_fin_two, hσc, hσd] at this; push_cast at this; linarith
      let g₂ : SL2Z := mkSL2 (σq.1 0 0 * (q : ℤ)) (σq.1 0 1) (11 * l : ℤ) 1 (by linarith)
      have hg₂ : g₂ ∈ Gamma10 11 l := by
        rw [mem_gamma10_iff hl]
        refine ⟨?_, ⟨1, by simp [g₂, mkSL2, mat2]⟩⟩
        have : σq.1 0 0 * (q : ℤ) = 1 + σq.1 0 1 * (11 * l : ℤ) := by linarith
        simp only [g₂, mkSL2, mat2, Matrix.of_apply, Matrix.cons_val_zero, this]; push_cast
        rw [show (11 : ZMod 11) = 0 from ZMod.natCast_self 11]; ring
      refine ⟨1, ⟨g₂, hg₂⟩, ?_⟩
      ext r s; fin_cases r <;> fin_cases s <;> simp [g₂, mkSL2, mat2, Matrix.mul_apply,
          Fin.sum_univ_two, σq, hσc, hσd]; ring
  · let e : Fin (q + 1) ≃ Fin (1 * (q + 1)) :=
      (Equiv.prodPUnit _).symm.trans
        ((Equiv.prodComm _ _).trans
          ((Equiv.prodCongr finOneEquiv.symm (Equiv.refl _)).trans finProdFinEquiv))
    have hbe : ∀ j : Fin (q + 1),
        (1 : Matrix (Fin 2) (Fin 2) ℤ) *
          betaPrime l q hcop (finProdFinEquiv.symm (e j)).2 =
        betaPrime l q hcop j := by
      intro j; simp [e]
    have h1q : 1 * q = q := one_mul q
    refine ⟨fun j => by have h := hmul.1 (e j); dsimp only at h; rwa [hbe j, h1q] at h,
        fun M hM => ?_⟩
    obtain ⟨r, hr, hruniq⟩ := hmul.2 M (by simpa [h1q] using hM)
    refine ⟨e.symm r, ?_, fun j hj => ?_⟩
    · rcases hr with ⟨g, hg⟩
      refine ⟨g, ?_⟩
      have := hbe (e.symm r); simp only [Equiv.apply_symm_apply] at this
      rwa [← this]
    · have her : e j = r := hruniq (e j) (by dsimp only; rwa [hbe j])
      exact ((congrArg e.symm her).symm.trans (e.symm_apply_apply j)).symm

private lemma heckeT_comm {l q₁ q₂ : ℕ} (hl : l = 1 ∨ l = 3)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hc₁ : q₁.Coprime (11 * l)) (hc₂ : q₂.Coprime (11 * l)) :
    (doubleCosetOp (Gamma10 11 l) (Gamma10 11 l) 3 4 ![![(1 : ℤ), 0], ![0, (q₂ : ℤ)]]).comp
      (doubleCosetOp (Gamma10 11 l) (Gamma10 11 l) 3 4 ![![(1 : ℤ), 0], ![0, (q₁ : ℤ)]]) =
    (doubleCosetOp (Gamma10 11 l) (Gamma10 11 l) 3 4 ![![(1 : ℤ), 0], ![0, (q₁ : ℤ)]]).comp
      (doubleCosetOp (Gamma10 11 l) (Gamma10 11 l) 3 4 ![![(1 : ℤ), 0], ![0, (q₂ : ℤ)]]) := by
  by_cases heq : q₁ = q₂
  · subst heq; rfl
  · have hnd12 : ¬ (q₂ ∣ q₁) := fun h =>
      heq ((hq₁.eq_one_or_self_of_dvd q₂ h).resolve_left hq₂.ne_one).symm
    have hnd21 : ¬ (q₁ ∣ q₂) := fun h =>
      heq ((hq₂.eq_one_or_self_of_dvd q₁ h).resolve_left hq₁.ne_one)
    have htr : ∀ {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
        (hca : a.Coprime (11 * l)) (hcb : b.Coprime (11 * l)) (hnd : ¬ (b ∣ a)),
        doubleCoset (Gamma10 11 l) (Gamma10 11 l) (Matrix.of ![![(1 : ℤ), 0], ![0,
            (a * b : ℤ)]]) =
          dSet (11 * l) (a * b) 1 ∧
        (doubleCosetOp (Gamma10 11 l) (Gamma10 11 l) 3 4 (Matrix.of ![![(1 : ℤ), 0], ![0,
            (b : ℤ)]])).comp
          (doubleCosetOp (Gamma10 11 l) (Gamma10 11 l) 3 4 (Matrix.of ![![(1 : ℤ), 0], ![0,
              (a : ℤ)]])) =
        doubleCosetOp (Gamma10 11 l) (Gamma10 11 l) 3 4
          (Matrix.of ![![(1 : ℤ), 0], ![0, (a * b : ℤ)]]) := by
      intro a b ha hb hca hcb hnd
      obtain ⟨hsa, hta⟩ := betaPrime_transversal hl ha hca
      obtain ⟨_, htb⟩ := betaPrime_transversal hl hb hcb
      have hsta : IsSetTransversal (Gamma10 11 l) (dSet (11 * l) a 1) (betaPrime l a hca) :=
        ⟨hsa ▸ hta.1, fun M hM => hta.2 M (hsa.symm ▸ hM)⟩
      have hstab := setTransversal_mul_prime hl hb hcb hnd 1 hsta
      have hsub : doubleCoset (Gamma10 11 l) (Gamma10 11 l)
          (Matrix.of ![![(1 : ℤ), 0], ![0, (a * b : ℤ)]]) ⊆ dSet (11 * l) (a * b) 1 := by
        rintro M ⟨g₁, g₂, rfl⟩
        obtain ⟨hg₁0, hg₁c⟩ := (mem_gamma10_iff hl).mp g₁.2
        obtain ⟨hg₂0, hg₂c⟩ := (mem_gamma10_iff hl).mp g₂.2
        refine ⟨by simp [g₁.1.2, g₂.1.2], ?_, ?_⟩
        · simp only [Matrix.mul_apply, Fin.sum_univ_two]
          exact dvd_add (dvd_mul_of_dvd_left (by simpa using hg₁c) _)
            (dvd_mul_of_dvd_right hg₂c _)
        · have hc2 : ((g₂ : SL2Z).1 1 0 : ZMod 11) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (dvd_trans ⟨l, rfl⟩ hg₂c)
          simp [Matrix.mul_apply, Fin.sum_univ_two, hg₁0, hg₂0, hc2]
      have hmem : ∀ r : Fin ((a + 1) * (b + 1)),
          betaPrime l a hca (finProdFinEquiv.symm r).1 *
            betaPrime l b hcb (finProdFinEquiv.symm r).2 ∈
          doubleCoset (Gamma10 11 l) (Gamma10 11 l) (Matrix.of ![![(1 : ℤ), 0], ![0,
              (a * b : ℤ)]]) := by
        intro r
        set i := (finProdFinEquiv.symm r).1
        set j := (finProdFinEquiv.symm r).2
        obtain ⟨hd, hc, h0⟩ := hstab.1 r
        have hcopab : (a * b).Coprime (11 * l) := hca.mul_left hcb
        obtain ⟨σab, hσabc, hσabd⟩ := bezout_sl2 (11 * l) (a * b) hcopab
        have hdetab : σab.1 0 0 * (a * b : ℤ) - σab.1 0 1 * (11 * l : ℤ) = 1 := by
          have := σab.2; rw [Matrix.det_fin_two, hσabc,
              hσabd] at this; push_cast at this; linarith
        by_cases hi : i.1 < a <;> by_cases hj : j.1 < b
        · let g : SL2Z := mkSL2 1 ((j.1 : ℤ) + (b : ℤ) * (i.1 : ℤ)) 0 1 (by ring)
          refine ⟨1, ⟨g, (mem_gamma10_iff hl).mpr ⟨by simp [g, mkSL2, mat2, mkSL2, mat2],
              by simp [g, mkSL2, mat2, mkSL2, mat2]⟩⟩, ?_⟩
          simp only [betaPrime, hi, hj, ↓reduceIte]
          ext u v; fin_cases u <;> fin_cases v <;> simp [g, mkSL2, mat2, mkSL2, mat2] ; ring
        · let σb := Classical.choose (bezout_sl2 (11 * l) b hcb)
          obtain ⟨hσbc, hσbd⟩ := Classical.choose_spec (bezout_sl2 (11 * l) b hcb)
          -- [[1, i], [0, a]] * σb * [[b, 0], [0, 1]]: det = a*b, entry (1,0) = a*b*(11*l)
          let M0 := betaPrime l a hca i * betaPrime l b hcb j
          have hM0_10 : M0 1 0 = (a : ℤ) * (b : ℤ) * (11 * l : ℤ) := by
            simp only [M0, betaPrime, hi, hj, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two,
                Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one, hσbc]; push_cast; ring
          have hM0_11 : M0 1 1 = (a : ℤ) * (b : ℤ) := by
            simp only [M0, betaPrime, hi, hj, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two,
                Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one, hσbd]; push_cast; ring
          let g : SL2Z := mkSL2 (M0 0 0) (M0 0 1) (11 * l : ℤ) 1 (by
            have hd' : M0.det = (a : ℤ) * (b : ℤ) := by
              change (betaPrime l a hca i * betaPrime l b hcb j).det = _
              push_cast at hd; exact hd
            rw [Matrix.det_fin_two, hM0_10, hM0_11] at hd'
            have hab_ne : (a : ℤ) * (b : ℤ) ≠ 0 :=
              mul_ne_zero (Nat.cast_ne_zero.mpr ha.ne_zero) (Nat.cast_ne_zero.mpr hb.ne_zero)
            apply mul_right_cancel₀ hab_ne; linarith)
          refine ⟨1, ⟨g, (mem_gamma10_iff hl).mpr ⟨by simpa [g, mkSL2, mat2, M0, i, j] using h0,
            ⟨1, by simp [g, mkSL2, mat2, mkSL2, mat2]⟩⟩⟩, ?_⟩
          change M0 = _
          ext u v; fin_cases u <;> fin_cases v <;> simp [g, mkSL2, mat2, hM0_10, hM0_11]
        · -- i = a, j < b: σa * [[a, a*j], [0, b]]
          let σa := Classical.choose (bezout_sl2 (11 * l) a hca)
          obtain ⟨hσac, hσad⟩ := Classical.choose_spec (bezout_sl2 (11 * l) a hca)
          -- Pick k with a ∣ (1 + j * (11 * l) * k) or factor directly:
          -- Note b ∤ a and gcd(a, b) = 1: find u, v with a*u + b*v = j, etc.
          have hab : IsCoprime (a : ℤ) (b : ℤ) :=
            by exact_mod_cast (ha.coprime_iff_not_dvd.mpr
              (fun h => hnd ((hb.eq_one_or_self_of_dvd a h).resolve_left ha.ne_one ▸ dvd_rfl)))
          have hLa : IsCoprime ((11 * l : ℤ) * (b : ℤ)) (a : ℤ) :=
            IsCoprime.mul_left (by exact_mod_cast hca.symm.isCoprime) hab.symm
          rcases hLa with ⟨x, y, hxy⟩
          -- Multiply on left by g₁⁻¹ ∈ Gamma10 11 l to make b ∣ entry (1,0) and a*b ∣ entry
          -- (1,0):
          -- Simpler: σa * [[a, a*j], [0, b]] = [[1,0],[0,a]] * g_a * [[1,j],[0,b]]
          -- and g_a * [[1, j], [0, b]]: g_a = [[σa00*a, σa01], [11*l, 1]]!
          -- [[1,0],[0,a]] * [[σa00*a, σa01*b + σa00*a*j], [11*l, 11*l*j + b]]
          -- Find r with b ∣ (11*l*j + b) = 11*l*j: if j = 0, already divisible by b!
          -- In general, left-multiply by [[1, 0], [11*l*k, 1]] ∈ Gamma10 11 l!
          have hLb : IsCoprime (11 * l : ℤ) (b : ℤ) := by exact_mod_cast hcb.symm.isCoprime
          clear x y hxy
          let u0 : ℤ := σa.1 0 0 * (a : ℤ)
          let v0 : ℤ := σa.1 0 0 * (a : ℤ) * (j.1 : ℤ) + σa.1 0 1 * (b : ℤ)
          let u1 : ℤ := (11 * l : ℤ)
          let v1 : ℤ := (11 * l : ℤ) * (j.1 : ℤ) + (b : ℤ)
          have hM_eq : betaPrime l a hca i * betaPrime l b hcb j =
              mat2 u0 v0 ((a : ℤ) * u1) ((a : ℤ) * v1) := by
            simp only [betaPrime, hi, hj, ↓reduceIte, u0, v0, u1, v1]
            ext r0 s0; fin_cases r0 <;> fin_cases s0 <;>
              simp [mat2, Matrix.mul_apply, Fin.sum_univ_two, σa, hσac, hσad] <;> ring
          have huv_det : u0 * v1 - v0 * u1 = (b : ℤ) := by
            have hd' : σa.1 0 0 * (a : ℤ) - σa.1 0 1 * (11 * l : ℤ) = 1 := by
              have := σa.2; rw [Matrix.det_fin_two, hσac,
                  hσad] at this; push_cast at this; linarith
            simp only [u0, v0, u1, v1]; linear_combination (b : ℤ) * hd'
          by_cases hbu0 : (b : ℤ) ∣ u0
          · -- Replace u0 by u0 + m*a*u1 (left-mult by [[1, m], [0, 1]] ∈ Gamma10 11 l)
            let u0' : ℤ := u0 + (a : ℤ) * u1
            let v0' : ℤ := v0 + (a : ℤ) * v1
            have hnb : ¬ ((b : ℤ) ∣ u0') := by
              intro hd'
              have hbau : (b : ℤ) ∣ (a : ℤ) * u1 := by
                simpa [u0'] using dvd_sub hd' hbu0
              have : IsCoprime (b : ℤ) ((a : ℤ) * u1) :=
                hab.symm.mul_right hLb.symm
              exact (Nat.prime_iff_prime_int.mp hb).not_isUnit (this.isUnit_of_dvd' (dvd_refl _)
                  hbau)
            have hcop_bu : IsCoprime (b : ℤ) ((11 * l : ℤ) * u0') :=
              hLb.symm.mul_right
                ((Nat.prime_iff_prime_int.mp hb).coprime_iff_not_dvd.mpr hnb)
            rcases hcop_bu with ⟨s1, k1, hsk⟩
            -- s1 * b + k1 * (11*l*u0') = 1, set k = k1 * a * u1: b ∣ (a*u1 - 11*l*k*u0')
            let k : ℤ := k1 * u1
            have hbd1 : (b : ℤ) ∣ (u1 - (11 * l : ℤ) * k * u0') :=
              ⟨s1 * u1, by simp only [k]; linear_combination -u1 * hsk⟩
            rcases hbd1 with ⟨w1, hw1⟩
            have hbd2 : (b : ℤ) ∣ (v1 - (11 * l : ℤ) * k * v0') := by
              have hmul : (b : ℤ) ∣ u0' * (v1 - (11 * l : ℤ) * k * v0') := by
                have hid : u0' * (v1 - (11 * l : ℤ) * k * v0') =
                    (b : ℤ) + v0' * (u1 - (11 * l : ℤ) * k * u0') := by
                  simp only [u0', v0']; linear_combination huv_det
                rw [hid, hw1]; exact ⟨1 + v0' * w1, by ring⟩
              exact ((Nat.prime_iff_prime_int.mp hb).dvd_or_dvd hmul).resolve_left hnb
            rcases hbd2 with ⟨w2, hw2⟩
            let g₁ : SL2Z := mkSL2 1 (-1) 0 1 (by norm_num) *
              mkSL2 1 0 ((11 * l : ℤ) * (a : ℤ) * k) 1 (by ring)
            have hg₁ : g₁ ∈ Gamma10 11 l :=
              mul_mem ((mem_gamma10_iff hl).mpr ⟨by simp [mkSL2, mat2], by simp [mkSL2, mat2]⟩)
                ((mem_gamma10_iff hl).mpr ⟨by simp [mkSL2, mat2], ⟨(a : ℤ) * k, by
                  simp [mkSL2, mat2]; ring⟩⟩)
            let g₂ : SL2Z := mkSL2 u0' v0' w1 w2 (by
              apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hb.ne_zero : (b : ℤ) ≠ 0)
              calc (b : ℤ) * (u0' * w2 - v0' * w1)
                  = u0' * ((b : ℤ) * w2) - v0' * ((b : ℤ) * w1) := by ring
                _ = u0' * (v1 - (11 * l : ℤ) * k * v0') -
                      v0' * (u1 - (11 * l : ℤ) * k * u0') := by rw [← hw1, ← hw2]
                _ = (b : ℤ) * 1 := by simp only [u0', v0']; linear_combination huv_det)
            have hg₂ : g₂ ∈ Gamma10 11 l := by
              rw [mem_gamma10_iff hl]
              refine ⟨?_, ?_⟩
              · have hd' : σa.1 0 0 * (a : ℤ) = 1 + σa.1 0 1 * (11 * l : ℤ) := by
                  have := σa.2; rw [Matrix.det_fin_two, hσac,
                      hσad] at this; push_cast at this; linarith
                simp only [g₂, u0', u0, u1, hd']
                simp only [mkSL2, mat2, Matrix.of_apply, Matrix.cons_val_zero]; push_cast
                rw [show (11 : ZMod 11) = 0 from ZMod.natCast_self 11]; ring
              · have hbw : (11 * l : ℤ) ∣ (b : ℤ) * w1 := by
                  rw [← hw1];
                      exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
                exact hLb.dvd_of_dvd_mul_left hbw
            refine ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩, ?_⟩
            rw [hM_eq]
            simp only [g₁, g₂, Matrix.SpecialLinearGroup.coe_mul]
            ext r0 s0; fin_cases r0 <;> fin_cases s0
            · simp [mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two,
                u0']; linear_combination -(a : ℤ) * hw1
            · simp [mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two,
                v0']; linear_combination -(a : ℤ) * hw2
            · simp [mkSL2, mat2, Matrix.mul_apply,
                Fin.sum_univ_two]; linear_combination (a : ℤ) * hw1
            · simp [mkSL2, mat2, Matrix.mul_apply,
                Fin.sum_univ_two]; linear_combination (a : ℤ) * hw2
          · have hcop_bu : IsCoprime (b : ℤ) ((11 * l : ℤ) * u0) :=
              hLb.symm.mul_right
                ((Nat.prime_iff_prime_int.mp hb).coprime_iff_not_dvd.mpr hbu0)
            rcases hcop_bu with ⟨s1, k1, hsk⟩
            let k : ℤ := k1 * u1
            obtain ⟨w1, hw1⟩ : (b : ℤ) ∣ (u1 - (11 * l : ℤ) * k * u0) :=
              ⟨s1 * u1, by simp only [k]; linear_combination -u1 * hsk⟩
            obtain ⟨w2, hw2⟩ : (b : ℤ) ∣ (v1 - (11 * l : ℤ) * k * v0) := by
              have hmul : (b : ℤ) ∣ u0 * (v1 - (11 * l : ℤ) * k * v0) := by
                have hid : u0 * (v1 - (11 * l : ℤ) * k * v0) =
                    (b : ℤ) + v0 * (u1 - (11 * l : ℤ) * k * u0) := by
                  linear_combination huv_det
                rw [hid, hw1]; exact ⟨1 + v0 * w1, by ring⟩
              exact ((Nat.prime_iff_prime_int.mp hb).dvd_or_dvd hmul).resolve_left hbu0
            let g₁ : SL2Z := mkSL2 1 0 ((11 * l : ℤ) * (a : ℤ) * k) 1 (by ring)
            have hg₁ : g₁ ∈ Gamma10 11 l :=
              (mem_gamma10_iff hl).mpr ⟨by simp [g₁, mkSL2, mat2], ⟨(a : ℤ) * k, by
                simp [g₁, mkSL2, mat2]; ring⟩⟩
            let g₂ : SL2Z := mkSL2 u0 v0 w1 w2 (by
              apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hb.ne_zero : (b : ℤ) ≠ 0)
              calc (b : ℤ) * (u0 * w2 - v0 * w1)
                  = u0 * ((b : ℤ) * w2) - v0 * ((b : ℤ) * w1) := by ring
                _ = u0 * (v1 - (11 * l : ℤ) * k * v0) -
                      v0 * (u1 - (11 * l : ℤ) * k * u0) := by rw [← hw1, ← hw2]
                _ = (b : ℤ) * 1 := by linear_combination huv_det)
            have hg₂ : g₂ ∈ Gamma10 11 l := by
              rw [mem_gamma10_iff hl]
              refine ⟨?_, ?_⟩
              · have hd' : σa.1 0 0 * (a : ℤ) = 1 + σa.1 0 1 * (11 * l : ℤ) := by
                  have := σa.2; rw [Matrix.det_fin_two, hσac,
                      hσad] at this; push_cast at this; linarith
                simp only [g₂, u0, hd']
                simp only [mkSL2, mat2, Matrix.of_apply, Matrix.cons_val_zero]; push_cast
                rw [show (11 : ZMod 11) = 0 from ZMod.natCast_self 11]; ring
              · have hbw : (11 * l : ℤ) ∣ (b : ℤ) * w1 := by
                  rw [← hw1];
                      exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
                exact hLb.dvd_of_dvd_mul_left hbw
            refine ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩, ?_⟩
            rw [hM_eq]
            ext r0 s0
            · fin_cases r0 <;> fin_cases s0
              · simp [g₁, g₂, mkSL2, mat2]
              · simp [g₁, g₂, mkSL2, mat2]
              · simp [g₁, g₂, mkSL2, mat2, Matrix.mul_apply,
                  Fin.sum_univ_two]; linear_combination (a : ℤ) * hw1
              · simp [g₁, g₂, mkSL2, mat2, Matrix.mul_apply,
                  Fin.sum_univ_two]; linear_combination (a : ℤ) * hw2
        · -- i = a, j = b: M0 has first column divisible by b and second row divisible by a!
          -- Simpler: every M ∈ dSet (11*l) (a*b) 1 is in doubleCoset!
          let σa := Classical.choose (bezout_sl2 (11 * l) a hca)
          let σb := Classical.choose (bezout_sl2 (11 * l) b hcb)
          obtain ⟨hσac, hσad⟩ := Classical.choose_spec (bezout_sl2 (11 * l) a hca)
          obtain ⟨hσbc, hσbd⟩ := Classical.choose_spec (bezout_sl2 (11 * l) b hcb)
          let M0 := betaPrime l a hca i * betaPrime l b hcb j
          have hM0 : M0 = σa.1 * mat2 (a : ℤ) 0 0 1 * σb.1 * mat2 (b : ℤ) 0 0 1 := by
            simp only [M0, betaPrime, hi, hj, ↓reduceIte, σa, σb, mat2, Matrix.mul_assoc]
          have h10 : M0 1 0 = (a : ℤ) * (b : ℤ) *
              ((11 * l : ℤ) * σb.1 0 0 + (11 * l : ℤ)) := by
            rw [hM0]; simp only [mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, σa, σb, hσac,
                hσad, hσbc]; push_cast; ring
          have h11 : M0 1 1 = (a : ℤ) * ((11 * l : ℤ) * σb.1 0 1 + (b : ℤ)) := by
            rw [hM0]; simp only [mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, σa, σb, hσac,
                hσad, hσbd]; push_cast; ring
          have h00b : M0 0 0 = (b : ℤ) *
              (σa.1 0 0 * (a : ℤ) * σb.1 0 0 + σa.1 0 1 * (11 * l : ℤ)) := by
            rw [hM0]; simp only [mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, σa, σb,
                hσbc]; push_cast; ring
          let x1 : ℤ := (11 * l : ℤ) * (σb.1 0 0 + 1)
          let y1 : ℤ := (11 * l : ℤ) * σb.1 0 1 + (b : ℤ)
          -- Note M0 = [[M0 0 0, M0 0 1], [a*b*x1, a*y1]] with M0 0 0 = b*x0, det = a*b
          -- so x0*y1 - M0 0 1 * x1 = 1! And b ∣ M0 0 0, b ∣ (a*b*x1), while y1 ≡ 11*l*σb01 (mod
          -- b).
          -- Wait: M0 = [[1,0],[0,a]] * [[b*x0, M0 0 1], [b*x1, y1]]!
          -- Left-multiply by [[1, 0], [11*l*a*k, 1]] sets row 1 to a*[b*x1 - 11*l*k*b*x0, y1 -
          -- 11*l*k*M0 0 1]!
          -- Since b ∣ (b*x1 - 11*l*k*b*x0) ALWAYS, we just need b ∣ (y1 - 11*l*k*M0 0 1)!
          -- If b ∣ M0 0 1, then b ∣ y1 (already done with k=0!); if b ∤ M0 0 1, solve 11*l*M0 0 1
          -- * k ≡ y1 (mod b)!
          let x0 : ℤ := σa.1 0 0 * (a : ℤ) * σb.1 0 0 + σa.1 0 1 * (11 * l : ℤ)
          have hdet0 : x0 * y1 - M0 0 1 * x1 = 1 := by
            have hd' : M0.det = (a : ℤ) * (b : ℤ) := by
              change (betaPrime l a hca i * betaPrime l b hcb j).det = _
              push_cast at hd; exact hd
            rw [Matrix.det_fin_two, h00b, h10, h11] at hd'
            apply mul_left_cancel₀ (mul_ne_zero
              (Nat.cast_ne_zero.mpr ha.ne_zero : (a : ℤ) ≠ 0)
              (Nat.cast_ne_zero.mpr hb.ne_zero : (b : ℤ) ≠ 0))
            simp only [x0, x1, y1] at *; linarith
          have hm_ex : ∃ m : ℤ, ¬ ((b : ℤ) ∣ (M0 0 1 + m * ((a : ℤ) * y1))) := by
            by_cases hbm : (b : ℤ) ∣ M0 0 1
            · refine ⟨1, fun hd1 => ?_⟩
              have hay : (b : ℤ) ∣ (a : ℤ) * y1 := by simpa using dvd_sub hd1 hbm
              have hab_n : a.Coprime b :=
                (Nat.coprime_primes ha hb).mpr (fun he => hnd (he ▸ dvd_refl a))
              have hab_c : IsCoprime (a : ℤ) (b : ℤ) := by exact_mod_cast hab_n.isCoprime
              have hby : (b : ℤ) ∣ y1 := hab_c.symm.dvd_of_dvd_mul_left hay
              have hb1 : (b : ℤ) ∣ 1 := by
                rw [← hdet0]
                exact dvd_sub (dvd_mul_of_dvd_right hby _) (dvd_mul_of_dvd_left hbm _)
              exact (Nat.prime_iff_prime_int.mp hb).not_isUnit (isUnit_of_dvd_one hb1)
            · exact ⟨0, by simpa using hbm⟩
          obtain ⟨m, hnbm⟩ := hm_ex
          let x0' : ℤ := x0 + m * (a : ℤ) * x1
          let v0' : ℤ := M0 0 1 + m * ((a : ℤ) * y1)
          have hLb : IsCoprime (b : ℤ) (11 * l : ℤ) := by exact_mod_cast hcb.isCoprime
          obtain ⟨s1, k1, hsk⟩ : IsCoprime (b : ℤ) ((11 * l : ℤ) * v0') :=
            hLb.mul_right ((Nat.prime_iff_prime_int.mp hb).coprime_iff_not_dvd.mpr hnbm)
          let k : ℤ := k1 * y1
          let w2 : ℤ := s1 * y1
          have hw2 : y1 - (11 * l : ℤ) * k * v0' = (b : ℤ) * w2 := by
            simp only [k, w2]; linear_combination -y1 * hsk
          let w1 : ℤ := x1 - (11 * l : ℤ) * k * x0'
          let g₁ : SL2Z := mkSL2 1 (-m) 0 1 (by ring) *
            mkSL2 1 0 ((11 * l : ℤ) * (a : ℤ) * k) 1 (by ring)
          have hg₁ : g₁ ∈ Gamma10 11 l :=
            mul_mem ((mem_gamma10_iff hl).mpr ⟨by simp [mkSL2, mat2], by simp [mkSL2, mat2]⟩)
              ((mem_gamma10_iff hl).mpr
                ⟨by simp [mkSL2, mat2], ⟨(a : ℤ) * k, by simp [mkSL2, mat2]; ring⟩⟩)
          let g₂ : SL2Z := mkSL2 ((b : ℤ) * x0') v0' w1 w2 (by
            calc (b : ℤ) * x0' * w2 - v0' * w1
                = x0' * ((b : ℤ) * w2) - v0' * (x1 - (11 * l : ℤ) * k * x0') := by
                  simp only [w1]; ring
              _ = x0' * (y1 - (11 * l : ℤ) * k * v0') -
                    v0' * (x1 - (11 * l : ℤ) * k * x0') := by rw [← hw2]
              _ = 1 := by simp only [x0', v0']; linear_combination hdet0)
          have hg₂ : g₂ ∈ Gamma10 11 l := by
            rw [mem_gamma10_iff hl]
            refine ⟨?_, ?_⟩
            · have h0' : (M0 0 0 : ZMod 11) = 1 := by simpa [M0, i, j] using h0
              have h0eq : (b : ℤ) * x0' = M0 0 0 + m * (a : ℤ) * (b : ℤ) * x1 := by
                simp only [x0', h00b]; ring
              have hx1z : (x1 : ZMod 11) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr
                  ⟨l * (σb.1 0 0 + 1), by simp only [x1]; ring⟩
              simp only [g₂, mkSL2, mat2, Matrix.of_apply, Matrix.cons_val_zero, h0eq]
              push_cast; rw [h0', hx1z]; ring
            · simp only [g₂, mkSL2, mat2, Matrix.of_apply, Matrix.cons_val_one,
                Matrix.cons_val_zero, w1, x1]
              exact dvd_sub ⟨σb.1 0 0 + 1, by ring⟩ ⟨k * x0', by ring⟩
          refine ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩, ?_⟩
          change M0 = _
          simp only [g₁, g₂, Matrix.SpecialLinearGroup.coe_mul]
          ext r0 s0; fin_cases r0 <;> fin_cases s0
          · simp [mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two, h00b, x0', w1]; ring
          · simp [mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two, v0']
            linear_combination -m * (a : ℤ) * hw2
          · simp [mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two, h10, x0', w1, x1]; ring
          · simp [mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two, h11]
            linear_combination (a : ℤ) * hw2
      obtain ⟨hsab, htab⟩ := leftTransversal_of_set hsub hmem hstab
      refine ⟨hsab, doubleCosetOp_comp 3 4
        (by simp [ha.ne_zero]) (by simp [hb.ne_zero])
        (by simp [ha.ne_zero, hb.ne_zero]) hta htb htab⟩
    obtain ⟨hs12, hc12⟩ := htr hq₁ hq₂ hc₁ hc₂ hnd12
    obtain ⟨hs21, hc21⟩ := htr hq₂ hq₁ hc₂ hc₁ hnd21
    change (doubleCosetOp (Gamma10 11 l) (Gamma10 11 l) 3 4 (Matrix.of ![![1, 0], ![0,
        (q₂ : ℤ)]])).comp
      (doubleCosetOp (Gamma10 11 l) (Gamma10 11 l) 3 4 (Matrix.of ![![1, 0], ![0, (q₁ : ℤ)]])) =
      (doubleCosetOp (Gamma10 11 l) (Gamma10 11 l) 3 4 (Matrix.of ![![1, 0], ![0,
          (q₁ : ℤ)]])).comp
      (doubleCosetOp (Gamma10 11 l) (Gamma10 11 l) 3 4 (Matrix.of ![![1, 0], ![0, (q₂ : ℤ)]]))
    rw [hc12, hc21]
    apply doubleCosetOp_congr
    rw [hs12, hs21, mul_comm q₁ q₂]

private lemma heckeT_diamond_comm {l q : ℕ} (hl : l = 1 ∨ l = 3)
    (hq : q.Prime) (hcq : q.Coprime (11 * l)) (d : (ZMod 11)ˣ) :
    (diamondEnd 11 (11 * l) (Gamma10 11 l) 3 4 d).comp
      (doubleCosetOp (Gamma10 11 l) (Gamma10 11 l) 3 4 (Matrix.of ![![(1 : ℤ), 0], ![0,
          (q : ℤ)]] : Matrix (Fin 2) (Fin 2) ℤ)) =
    (doubleCosetOp (Gamma10 11 l) (Gamma10 11 l) 3 4 (Matrix.of ![![(1 : ℤ), 0], ![0,
        (q : ℤ)]] : Matrix (Fin 2) (Fin 2) ℤ)).comp
      (diamondEnd 11 (11 * l) (Gamma10 11 l) 3 4 d) := by
  obtain ⟨σ, _, hσ33, _, hσd, _, _⟩ := sigma_diamond_lift d
  have hσ0 : ((11 * l : ℤ) ∣ σ.1 1 0) := by
    rw [mem_gamma0_iff] at hσ33
    rcases hl with rfl | rfl
    · exact dvd_trans (by norm_num) hσ33
    · simpa using hσ33
  rw [diamondEnd_eq hl d hσ0 hσd]
  obtain ⟨hss, hts⟩ := doubleCoset_sigma hl hσ0 hσd
  obtain ⟨hsq, htq⟩ := betaPrime_transversal hl hq hcq
  have hσ00 : (σ.1 0 0 : ZMod 11) = ((d⁻¹ : (ZMod 11)ˣ) : ZMod 11) :=
    (hss ▸ hts.1 0).2.2
  have hcs : (σ.1 1 0 : ZMod 11) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (dvd_trans ⟨l, rfl⟩ hσ0)
  have hnorm_inv : ∀ g : SL2Z, g ∈ Gamma10 11 l → σ⁻¹ * g * σ ∈ Gamma10 11 l := by
    intro g hg
    obtain ⟨hg0, hgc⟩ := (mem_gamma10_iff hl).mp hg
    rw [mem_gamma10_iff hl]
    have hinv : σ⁻¹.1 = (Matrix.of ![![σ.1 1 1, -σ.1 0 1], ![-σ.1 1 0,
        σ.1 0 0]] : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    have hcg : (g.1 1 0 : ZMod 11) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (dvd_trans ⟨l, rfl⟩ hgc)
    refine ⟨?_, ?_⟩
    · change ((σ⁻¹.1 * g.1 * σ.1) 0 0 : ZMod 11) = 1
      simp only [hinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; push_cast
      simp only [hcs, hcg, hg0, hσd, hσ00, Units.val_inv_eq_inv_val, mul_zero, add_zero, mul_one,
          mul_inv_cancel₀ (Units.ne_zero d)]
    · change (11 * l : ℤ) ∣ (σ⁻¹.1 * g.1 * σ.1) 1 0
      simp only [hinv, Matrix.mul_apply, Fin.sum_univ_two]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr hσ0) _)
          (dvd_mul_of_dvd_right hgc _)) _)
        (dvd_mul_of_dvd_right hσ0 _)
  have hnorm : ∀ g : SL2Z, g ∈ Gamma10 11 l → σ * g * σ⁻¹ ∈ Gamma10 11 l := by
    intro g hg
    obtain ⟨_, ⟨g', hg'⟩, _⟩ := hts.2 (σ.1 * g.1) ⟨1, ⟨g, hg⟩, by simp⟩
    have heq : σ * g * σ⁻¹ = g'.1 := Subtype.ext (by
      change σ.1 * g.1 * σ⁻¹.1 = g'.1.1
      rw [hg', Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
        mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one])
    rw [heq]; exact g'.2
  have hsts : IsSetTransversal (Gamma10 11 l) (dSet (11 * l) 1 d)
      (fun _ : Fin 1 => σ.1) :=
    ⟨hss ▸ hts.1, fun M hM => hts.2 M (hss.symm ▸ hM)⟩
  have hprod1 := setTransversal_mul_prime hl hq hcq hq.not_dvd_one d hsts
  have hsub : doubleCoset (Gamma10 11 l) (Gamma10 11 l)
      (σ.1 * (Matrix.of ![![(1 : ℤ), 0], ![0,
          (q : ℤ)]] : Matrix (Fin 2) (Fin 2) ℤ)) ⊆ dSet (11 * l) q d := by
    rintro M ⟨g₁, g₂, rfl⟩
    let N0 := σ⁻¹.1 * (g₁.1.1 * (σ.1 * (Matrix.of ![![(1 : ℤ), 0], ![0,
        (q : ℤ)]] : Matrix (Fin 2) (Fin 2) ℤ)) * g₂.1.1)
    have hN0 : N0 ∈ dSet (11 * l) q 1 := by
      rw [← hsq]
      refine ⟨⟨σ⁻¹ * g₁.1 * σ, hnorm_inv g₁.1 g₁.2⟩, g₂, ?_⟩
      change N0 = (σ⁻¹.1 * g₁.1.1 * σ.1) * (Matrix.of ![![(1 : ℤ), 0], ![0,
          (q : ℤ)]] : Matrix (Fin 2) (Fin 2) ℤ) * g₂.1.1
      simp only [N0, Matrix.mul_assoc]
    rcases hN0 with ⟨hd', hc', h0'⟩
    have hMeq : g₁.1.1 * (σ.1 * (Matrix.of ![![(1 : ℤ), 0], ![0,
        (q : ℤ)]] : Matrix (Fin 2) (Fin 2) ℤ)) * g₂.1.1 = σ.1 * N0 := by
      simp only [N0, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
    rw [hMeq]
    refine ⟨by rw [Matrix.det_mul, σ.2, one_mul, hd'], ?_, ?_⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact dvd_add (dvd_mul_of_dvd_left hσ0 _) (dvd_mul_of_dvd_right hc' _)
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]; push_cast
      have hcz : (N0 1 0 : ZMod 11) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (dvd_trans ⟨l, rfl⟩ hc')
      simp only [hcz, h0', hσ00, Units.val_inv_eq_inv_val, mul_zero, add_zero, Units.val_one,
          inv_one, mul_one]
  have hmem1 : ∀ r : Fin (1 * (q + 1)),
      σ.1 * betaPrime l q hcq (finProdFinEquiv.symm r).2 ∈
        doubleCoset (Gamma10 11 l) (Gamma10 11 l)
          (σ.1 * (Matrix.of ![![(1 : ℤ), 0], ![0, (q : ℤ)]] : Matrix (Fin 2) (Fin 2) ℤ)) := by
    intro r
    obtain ⟨g₁, g₂, hg⟩ := htq.1 (finProdFinEquiv.symm r).2
    rw [hg]
    refine ⟨⟨σ * g₁.1 * σ⁻¹, hnorm g₁.1 g₁.2⟩, g₂, ?_⟩
    change σ.1 * (g₁.1.1 * _ * g₂.1.1) = (σ.1 * g₁.1.1 * σ⁻¹.1) * (σ.1 * _) * g₂.1.1
    simp only [Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_assoc σ⁻¹.1, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  obtain ⟨hsd, htd1⟩ := leftTransversal_of_set hsub hmem1 (by simpa only [one_mul] using hprod1)
  have hrhs := doubleCosetOp_comp 3 4 (by simp [σ.2]) (by simp [hq.ne_zero])
    (by simp [σ.2, hq.ne_zero]) hts htq htd1
  have htd2 : IsLeftTransversal (Gamma10 11 l) (Gamma10 11 l)
      (σ.1 * (Matrix.of ![![(1 : ℤ), 0], ![0, (q : ℤ)]] : Matrix (Fin 2) (Fin 2) ℤ))
      (fun r : Fin ((q + 1) * 1) =>
        betaPrime l q hcq (finProdFinEquiv.symm r).1 * σ.1) := by
    rw [IsLeftTransversal, hsd]
    refine ⟨fun r => ?_, fun M ⟨hdet, hc, h00⟩ => ?_⟩
    · obtain ⟨hd1, hc1, h01⟩ := hsq ▸ htq.1 (finProdFinEquiv.symm r).1
      refine ⟨by rw [Matrix.det_mul, hd1, σ.2, mul_one], ?_, ?_⟩
      · simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact dvd_add (dvd_mul_of_dvd_left hc1 _) (dvd_mul_of_dvd_right hσ0 _)
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hcs, h01, hσ00,
          Units.val_inv_eq_inv_val, mul_zero, add_zero, Units.val_one, inv_one, one_mul]
    · have hMinv : M * σ⁻¹.1 ∈ dSet (11 * l) q 1 := by
        have hinv : σ⁻¹.1 = (Matrix.of ![![σ.1 1 1, -σ.1 0 1], ![-σ.1 1 0,
            σ.1 0 0]] : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        refine ⟨by simp [hdet, sl2_adj_det], ?_, ?_⟩
        · simp only [hinv, Matrix.mul_apply, Fin.sum_univ_two]
          exact dvd_add (dvd_mul_of_dvd_left hc _)
            (dvd_mul_of_dvd_right (dvd_neg.mpr hσ0) _)
        · simp only [hinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_add,
            Int.cast_mul, Int.cast_neg, hcs, h00, hσd, Units.val_inv_eq_inv_val, neg_zero,
            mul_zero, add_zero, inv_mul_cancel₀ (Units.ne_zero d), Units.val_one, inv_one]
      obtain ⟨j, ⟨g, hg⟩, hjuniq⟩ := htq.2 (M * σ⁻¹.1) (hsq.symm ▸ hMinv)
      refine ⟨finProdFinEquiv (j, 0), ⟨g, by
        simp only [Equiv.symm_apply_apply]
        calc M = (M * σ⁻¹.1) * σ.1 := by
              rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
                inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
          _ = g.1.1 * (betaPrime l q hcq j * σ.1) := by rw [hg, Matrix.mul_assoc]⟩, ?_⟩
      rintro r ⟨g', hg'⟩
      have hj : (finProdFinEquiv.symm r).1 = j := hjuniq _ ⟨g', by
        calc M * σ⁻¹.1 = g'.1.1 * (betaPrime l q hcq (finProdFinEquiv.symm r).1 *
                (σ.1 * σ⁻¹.1)) := by rw [hg']; simp only [Matrix.mul_assoc]
          _ = g'.1.1 * betaPrime l q hcq (finProdFinEquiv.symm r).1 := by
              rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
                Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]⟩
      rw [← finProdFinEquiv.apply_symm_apply r]
      exact congrArg finProdFinEquiv (Prod.ext hj (Subsingleton.elim _ _))
  have hlhs := doubleCosetOp_comp 3 4 (by simp [hq.ne_zero]) (by simp [σ.2])
    (by simp [σ.2, hq.ne_zero]) htq hts htd2
  exact hlhs.trans hrhs.symm

private lemma diamond_comm {l : ℕ} (hl : l = 1 ∨ l = 3) (d₁ d₂ : (ZMod 11)ˣ) :
    (diamondEnd 11 (11 * l) (Gamma10 11 l) 3 4 d₂).comp
      (diamondEnd 11 (11 * l) (Gamma10 11 l) 3 4 d₁) =
    (diamondEnd 11 (11 * l) (Gamma10 11 l) 3 4 d₁).comp
      (diamondEnd 11 (11 * l) (Gamma10 11 l) 3 4 d₂) := by
  have hcomp : ∀ a b : (ZMod 11)ˣ,
      (diamondEnd 11 (11 * l) (Gamma10 11 l) 3 4 b).comp
        (diamondEnd 11 (11 * l) (Gamma10 11 l) 3 4 a) =
      diamondEnd 11 (11 * l) (Gamma10 11 l) 3 4 (a * b) := by
    intro a b
    obtain ⟨σa, _, hσa33, _, hσad, _, _⟩ := sigma_diamond_lift a
    obtain ⟨σb, _, hσb33, _, hσbd, _, _⟩ := sigma_diamond_lift b
    have ha0 : ((11 * l : ℤ) ∣ σa.1 1 0) := by
      rw [mem_gamma0_iff] at hσa33
      rcases hl with rfl | rfl
      · exact dvd_trans (by norm_num) hσa33
      · simpa using hσa33
    have hb0 : ((11 * l : ℤ) ∣ σb.1 1 0) := by
      rw [mem_gamma0_iff] at hσb33
      rcases hl with rfl | rfl
      · exact dvd_trans (by norm_num) hσb33
      · simpa using hσb33
    have hab0 : ((11 * l : ℤ) ∣ (σa * σb).1 1 0) := by
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      exact dvd_add (dvd_mul_of_dvd_left ha0 _) (dvd_mul_of_dvd_right hb0 _)
    have habd : ((σa * σb).1 1 1 : ZMod 11) = ((a * b : (ZMod 11)ˣ) : ZMod 11) := by
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      push_cast
      have hca : (σa.1 1 0 : ZMod 11) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (dvd_trans ⟨l, rfl⟩ ha0)
      simp only [hca, zero_mul, zero_add, hσad, hσbd]
    rw [diamondEnd_eq hl a ha0 hσad, diamondEnd_eq hl b hb0 hσbd,
      diamondEnd_eq hl (a * b) hab0 habd]
    let ht12 : IsLeftTransversal (Gamma10 11 l) (Gamma10 11 l) (σa * σb).1
        (fun _ : Fin (1 * 1) => σa.1 * σb.1) :=
      (doubleCoset_sigma hl hab0 habd).2
    exact doubleCosetOp_comp 3 4 (by simp [σa.2]) (by simp [σb.2])
      (by simp) (doubleCoset_sigma hl ha0 hσad).2
      (doubleCoset_sigma hl hb0 hσbd).2 ht12
  rw [hcomp d₁ d₂, hcomp d₂ d₁, mul_comm d₁ d₂]

/-! #### Explicit 4-element transversals for `Pr₁` and `Pr₂` and Hecke intertwining -/

private def tau4 : Fin 4 → SL2Z
  | 0 => mkSL2 1 0 0 1 (by norm_num)
  | 1 => mkSL2 1 0 11 1 (by norm_num)
  | 2 => mkSL2 1 0 (-11) 1 (by norm_num)
  | 3 => mkSL2 1 (-1) (-11) 12 (by norm_num)

private def tau4Up : Fin 4 → SL2Z
  | 0 => mkSL2 1 0 0 1 (by norm_num)
  | 1 => mkSL2 1 11 0 1 (by norm_num)
  | 2 => mkSL2 1 (-11) 0 1 (by norm_num)
  | 3 => mkSL2 12 (-1) (-11) 1 (by norm_num)

private lemma tau4_mem_gamma1 (i : Fin 4) : tau4 i ∈ CongruenceSubgroup.Gamma1 11 := by
  apply mem_gamma1_of_first_col
  · fin_cases i <;> simp [mkSL2, mat2, tau4]
  · fin_cases i
    · simp [mkSL2, mat2, tau4]
    · exact ⟨1, by simp [mkSL2, mat2, tau4]⟩
    · exact ⟨-1, by simp [mkSL2, mat2, tau4]⟩
    · exact ⟨-1, by simp [mkSL2, mat2, tau4]⟩

private lemma tau4Up_mem_gamma1 (i : Fin 4) : tau4Up i ∈ CongruenceSubgroup.Gamma1 11 := by
  rw [mem_gamma1_iff]
  fin_cases i
  · exact ⟨by simp [mkSL2, mat2, tau4Up], by simp [mkSL2, mat2, tau4Up], by simp [mkSL2, mat2,
      tau4Up]⟩
  · exact ⟨by simp [mkSL2, mat2, tau4Up], by simp [mkSL2, mat2, tau4Up], by simp [mkSL2, mat2,
      tau4Up]⟩
  · exact ⟨by simp [mkSL2, mat2, tau4Up], by simp [mkSL2, mat2, tau4Up], by simp [mkSL2, mat2,
      tau4Up]⟩
  · refine ⟨by
      simp only [tau4Up, mkSL2, mat2, Matrix.of_apply, Matrix.cons_val_zero]
      exact zmod11_12,
      by simp [tau4Up, mkSL2, mat2],
      ⟨-1, by simp [tau4Up, mkSL2, mat2]⟩⟩

private lemma zmod3_trichotomy (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have hlt : x.val < 3 := ZMod.val_lt x
  have hc : ((x.val : ℕ) : ZMod 3) = x := ZMod.natCast_zmod_val x
  set v := x.val
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with hv | hv | hv
  · rw [hv, Nat.cast_zero] at hc; exact Or.inl hc.symm
  · rw [hv, Nat.cast_one] at hc; exact Or.inr (Or.inl hc.symm)
  · rw [hv, Nat.cast_ofNat] at hc; exact Or.inr (Or.inr hc.symm)

private lemma zmod3_ne : (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (1 : ZMod 3) ≠ 2 := by
  refine ⟨one_ne_zero, ?_, ?_⟩
  · intro h
    have hv : (2 : ZMod 3).val = (0 : ZMod 3).val := congrArg ZMod.val h
    norm_num [ZMod.val_two_eq_two_mod] at hv
  · intro h
    have hv : (1 : ZMod 3).val = (2 : ZMod 3).val := congrArg ZMod.val h
    norm_num [ZMod.val_one, ZMod.val_two_eq_two_mod] at hv

private lemma tau4_index_unique (g : SL2Z) :
    ∃! i : Fin 4, ((3 : ℤ) ∣ (g * (tau4 i)⁻¹).1 1 0) := by
  have hiff : ∀ i : Fin 4, ((3 : ℤ) ∣ (g * (tau4 i)⁻¹).1 1 0) ↔
      (g.1 1 0 : ZMod 3) * ((tau4 i).1 1 1 : ZMod 3) -
        (g.1 1 1 : ZMod 3) * ((tau4 i).1 1 0 : ZMod 3) = 0 := by
    intro i
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hinv : (tau4 i)⁻¹.1 = Matrix.of ![![(tau4 i).1 1 1, -(tau4 i).1 0 1],
        ![-(tau4 i).1 1 0, (tau4 i).1 0 0]] := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    change ((g.1 * (tau4 i)⁻¹.1) 1 0 : ZMod 3) = 0 ↔ _
    simp only [hinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; push_cast; ring
  have hnot0 : ¬ ((g.1 1 0 : ZMod 3) = 0 ∧ (g.1 1 1 : ZMod 3) = 0) := by
    rintro ⟨h0, h1⟩
    have hd : (g.1.det : ZMod 3) = 1 := by rw [g.2, Int.cast_one]
    rw [Matrix.det_fin_two] at hd; push_cast at hd
    rw [h0, h1] at hd; norm_num at hd
  have h11m : (11 : ZMod 3) = 2 := zmod3_11
  have h12m : (12 : ZMod 3) = 0 := zmod3_12
  obtain ⟨h10ne, h20ne, h12ne⟩ := zmod3_ne
  rcases zmod3_trichotomy (g.1 1 0 : ZMod 3) with hc | hc <;>
    rcases zmod3_trichotomy (g.1 1 1 : ZMod 3) with hd | hd
  · exact absurd ⟨hc, hd⟩ hnot0
  · rcases hd with hd | hd
    · refine ⟨0, (hiff 0).mpr (by simp [mkSL2, mat2, tau4, hc, hd]), fun i hi => ?_⟩
      have := (hiff i).mp hi
      fin_cases i <;> simp [mkSL2, mat2, tau4, hc, hd, zmod3_11, zmod3_12, h20ne] at this ⊢
    · refine ⟨0, (hiff 0).mpr (by simp [mkSL2, mat2, tau4, hc, hd]), fun i hi => ?_⟩
      have := (hiff i).mp hi
      fin_cases i <;> simp [mkSL2, mat2, tau4, hc, hd, zmod3_11, zmod3_12, h20ne] at this ⊢
  · rcases hc with hc | hc
    · refine ⟨3, (hiff 3).mpr (by simp [mkSL2, mat2, tau4, hc, hd, zmod3_12]), fun i hi => ?_⟩
      have := (hiff i).mp hi
      fin_cases i <;> simp [mkSL2, mat2, tau4, hc, hd, zmod3_11, zmod3_12, h10ne] at this ⊢
    · refine ⟨3, (hiff 3).mpr (by simp [mkSL2, mat2, tau4, hc, hd, zmod3_12]), fun i hi => ?_⟩
      have := (hiff i).mp hi
      fin_cases i <;> simp [mkSL2, mat2, tau4, hc, hd, zmod3_11, zmod3_12, h20ne] at this ⊢
  · rcases hc with hc | hc <;> rcases hd with hd | hd
    · refine ⟨2, (hiff 2).mpr (by
        simp [mkSL2, mat2, tau4, hc, hd,
        zmod3_11]; rw [show (1 : ZMod 3) + 2 = ((3 : ℕ) : ZMod 3) by norm_num,
        ZMod.natCast_self]), fun i hi => ?_⟩
      have := (hiff i).mp hi
      fin_cases i <;> simp [mkSL2, mat2, tau4, hc, hd, zmod3_11, zmod3_12, h10ne, h20ne] at this ⊢
      exact absurd (eq_of_sub_eq_zero this) h12ne
    · refine ⟨1, (hiff 1).mpr (by
        simp [mkSL2, mat2, tau4, hc, hd, zmod3_11]
        rw [show (1 : ZMod 3) - 2 * 2 = -((3 : ℕ) : ZMod 3) by ring,
          ZMod.natCast_self, neg_zero]), fun i hi => ?_⟩
      have := (hiff i).mp hi
      fin_cases i <;> simp [mkSL2, mat2, tau4, hc, hd, zmod3_11, zmod3_12, h10ne, h20ne] at this ⊢
      exact absurd (by
        rw [show (1 : ZMod 3) + 2 * 2 = 2 + ((3 : ℕ) : ZMod 3) by ring,
          ZMod.natCast_self, add_zero] at this
        exact this) h20ne
    · refine ⟨1, (hiff 1).mpr (by simp [mkSL2, mat2, tau4, hc, hd, zmod3_11]), fun i hi => ?_⟩
      have := (hiff i).mp hi
      fin_cases i <;> simp [mkSL2, mat2, tau4, hc, hd, zmod3_11, zmod3_12, h20ne] at this ⊢
      exact absurd (by
        rw [show (2 : ZMod 3) + 2 = 1 + ((3 : ℕ) : ZMod 3) by ring,
          ZMod.natCast_self, add_zero] at this
        exact this) h10ne
    · refine ⟨2, (hiff 2).mpr (by
        simp [mkSL2, mat2, tau4, hc, hd, zmod3_11]
        rw [show (2 : ZMod 3) + 2 * 2 = 2 * ((3 : ℕ) : ZMod 3) by ring,
          ZMod.natCast_self, mul_zero]), fun i hi => ?_⟩
      have := (hiff i).mp hi
      fin_cases i <;> simp [mkSL2, mat2, tau4, hc, hd, zmod3_11, zmod3_12, h20ne] at this ⊢
      exact absurd (by
        rw [show (2 : ZMod 3) - 2 * 2 = 1 - ((3 : ℕ) : ZMod 3) by ring,
          ZMod.natCast_self, sub_zero] at this
        exact this) h10ne

private lemma tau4Up_index_unique (g : SL2Z) :
    ∃! i : Fin 4, ((3 : ℤ) ∣ (g * (tau4Up i)⁻¹).1 0 1) := by
  have hiff : ∀ i : Fin 4, ((3 : ℤ) ∣ (g * (tau4Up i)⁻¹).1 0 1) ↔
      (g.1 0 1 : ZMod 3) * ((tau4Up i).1 0 0 : ZMod 3) -
        (g.1 0 0 : ZMod 3) * ((tau4Up i).1 0 1 : ZMod 3) = 0 := by
    intro i
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ((g.1 * (tau4Up i)⁻¹.1) 0 1 : ZMod 3) = 0 ↔ _
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; push_cast; ring
  let gt : SL2Z := mkSL2 (g.1 1 1) (g.1 1 0) (g.1 0 1) (g.1 0 0) (by
    have := g.2; rw [Matrix.det_fin_two] at this; linarith)
  have hiff2 : ∀ i : Fin 4, ((3 : ℤ) ∣ (gt * (tau4 i)⁻¹).1 1 0) ↔
      (g.1 0 1 : ZMod 3) * ((tau4 i).1 1 1 : ZMod 3) -
        (g.1 0 0 : ZMod 3) * ((tau4 i).1 1 0 : ZMod 3) = 0 := by
    intro i
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ((gt.1 * (tau4 i)⁻¹.1) 1 0 : ZMod 3) = 0 ↔ _
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp only [gt, mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; push_cast; ring
  have heq : ∀ i : Fin 4,
      ((3 : ℤ) ∣ (g * (tau4Up i)⁻¹).1 0 1) ↔ ((3 : ℤ) ∣ (gt * (tau4 i)⁻¹).1 1 0) := by
    intro i; rw [hiff i, hiff2 i]
    fin_cases i <;> simp [tau4, tau4Up, mkSL2, mat2, zmod3_11, zmod3_12, (zmod3_ne).2.1]
  simp_rw [heq]
  exact tau4_index_unique gt

private lemma pr1_setTransversal :
    IsSetTransversal (Gamma10 11 3) (dSet 11 1 1) (fun i : Fin 4 => (tau4 i).1) := by
  refine ⟨fun i => ?_, fun M ⟨hdet, hc, h00⟩ => ?_⟩
  · obtain ⟨h0, _, h10⟩ := mem_gamma1_iff.mp (tau4_mem_gamma1 i)
    exact ⟨by simp [(tau4 i).2], h10, by simpa using h0⟩
  · let g : SL2Z := ⟨M, by simpa using hdet⟩
    have hg1 : g ∈ CongruenceSubgroup.Gamma1 11 :=
      mem_gamma1_of_first_col (by simpa using h00) hc
    obtain ⟨i, hi, hiuniq⟩ := tau4_index_unique g
    refine ⟨i, ⟨⟨g * (tau4 i)⁻¹,
      ⟨Subgroup.mul_mem _ hg1 (Subgroup.inv_mem _ (tau4_mem_gamma1 i)), mem_gamma0_iff.mpr hi⟩⟩,
          ?_⟩, ?_⟩
    · change g.1 = (g.1 * (tau4 i)⁻¹.1) * (tau4 i).1
      rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
        inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
    · rintro j ⟨γ, hγ⟩
      refine hiuniq j ?_
      have heq : g * (tau4 j)⁻¹ = γ.1 := Subtype.ext (by
        change M * (tau4 j)⁻¹.1 = γ.1.1
        rw [hγ, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
          mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one])
      dsimp only; rw [heq]; exact mem_gamma0_iff.mp γ.2.2

private lemma pr1_transversal :
    doubleCoset (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) 1 = dSet 11 1 1 ∧
      IsLeftTransversal (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) 1
        (fun i : Fin 4 => (tau4 i).1) := by
  apply leftTransversal_of_set
  · rintro M ⟨g₁, g₂, rfl⟩
    obtain ⟨h10, _, h1c⟩ := mem_gamma1_iff.mp g₁.2.1
    obtain ⟨h20, _, h2c⟩ := mem_gamma1_iff.mp g₂.2
    rw [Matrix.mul_one]
    have hc2 : (g₂.1.1 1 0 : ZMod 11) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr h2c
    exact ⟨by simp [g₁.1.2, g₂.1.2],
      by simp only [Matrix.mul_apply, Fin.sum_univ_two]
         exact dvd_add (dvd_mul_of_dvd_left h1c _) (dvd_mul_of_dvd_right h2c _),
      by simp [Matrix.mul_apply, Fin.sum_univ_two, hc2, h10, h20]⟩
  · intro i; exact ⟨1, ⟨tau4 i, tau4_mem_gamma1 i⟩, by simp⟩
  · exact pr1_setTransversal

private def gamma1Up3 : Subgroup SL2Z where
  carrier := {g | g ∈ CongruenceSubgroup.Gamma1 11 ∧ ((3 : ℤ) ∣ g.1 0 1)}
  one_mem' := ⟨Subgroup.one_mem _, by simp⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right hb.2 _) (dvd_mul_of_dvd_left ha.2 _)⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, by
    change (3 : ℤ) ∣ a⁻¹.1 0 1
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    exact dvd_neg.mpr ha.2⟩

private def alpha3 : Matrix (Fin 2) (Fin 2) ℤ := (Matrix.of ![![(1 : ℤ), 0], ![0,
    3]] : Matrix (Fin 2) (Fin 2) ℤ)

private def dSetPr2 (n : ℕ) (u : (ZMod 11)ˣ) : Set (Matrix (Fin 2) (Fin 2) ℤ) :=
  {M | ∃ M₀ ∈ dSet 11 n u, M = alpha3 * M₀}

private lemma alpha3_left_cancel {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (h : alpha3 * A = alpha3 * B) : A = B := by
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M i j) h
  fin_cases i
  · simpa [alpha3, Matrix.mul_apply, Fin.sum_univ_two] using hij
  · simp only [alpha3, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, zero_add] at hij
    exact mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) hij

private lemma alpha3_intertwine_gamma :
    (∀ g : Gamma10 11 3, ∃ h : gamma1Up3, (g : SL2Z).1 * alpha3 = alpha3 * (h : SL2Z).1) ∧
    (∀ h : gamma1Up3, ∃ g : Gamma10 11 3, (g : SL2Z).1 * alpha3 = alpha3 * (h : SL2Z).1) := by
  have h3_11 : IsCoprime (3 : ℤ) 11 := ⟨4, -1, by norm_num⟩
  refine ⟨fun g => ?_, fun h => ?_⟩
  · obtain ⟨c0, hc0⟩ := mem_gamma0_iff.mp g.2.2
    obtain ⟨hg0, hg1, hgc⟩ := mem_gamma1_iff.mp g.2.1
    let h0 : SL2Z := mkSL2 (g.1.1 0 0) (3 * g.1.1 0 1) c0 (g.1.1 1 1) (by
      have hdet := g.1.2; rw [Matrix.det_fin_two] at hdet
      have hc0' : g.1.1 1 0 = 3 * c0 := hc0; rw [hc0'] at hdet; linarith)
    have hc0_11 : (11 : ℤ) ∣ c0 := h3_11.symm.dvd_of_dvd_mul_left (hc0 ▸ hgc)
    refine ⟨⟨h0, mem_gamma1_iff.mpr ⟨hg0, hg1, hc0_11⟩, dvd_mul_right 3 _⟩, ?_⟩
    ext r s; fin_cases r <;> fin_cases s <;> simp [h0, mkSL2, mat2, alpha3, Matrix.mul_apply,
        Fin.sum_univ_two, hc0] <;> ring
  · obtain ⟨b0, hb0⟩ := h.2.2
    obtain ⟨hh0, hh1, hhc⟩ := mem_gamma1_iff.mp h.2.1
    let g0 : SL2Z := mkSL2 (h.1.1 0 0) b0 (3 * h.1.1 1 0) (h.1.1 1 1) (by
      have hdet := h.1.2; rw [Matrix.det_fin_two] at hdet;
          change h.1.1 0 0 * h.1.1 1 1 - h.1.1 0 1 * h.1.1 1 0 = 1 at hdet; rw [hb0] at hdet;
          linarith)
    refine ⟨⟨g0, mem_gamma1_iff.mpr ⟨hh0, hh1, dvd_mul_of_dvd_right hhc 3⟩,
      mem_gamma0_iff.mpr (dvd_mul_right 3 _)⟩, ?_⟩
    ext r s; fin_cases r <;> fin_cases s <;> simp [g0, mkSL2, mat2, alpha3, Matrix.mul_apply,
        Fin.sum_univ_two, hb0] <;> ring

private lemma setTransversal_alpha3 {n : ℕ} {u : (ZMod 11)ˣ} {m : ℕ}
    {β : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (hβ : IsSetTransversal gamma1Up3 (dSet 11 n u) β) :
    IsSetTransversal (Gamma10 11 3) (dSetPr2 n u) (fun i => alpha3 * β i) := by
  refine ⟨fun i => ⟨β i, hβ.1 i, rfl⟩, ?_⟩
  rintro _ ⟨M₀, hM₀, rfl⟩
  obtain ⟨i, ⟨h, rfl⟩, hiuniq⟩ := hβ.2 M₀ hM₀
  obtain ⟨g, hgh⟩ := alpha3_intertwine_gamma.2 h
  refine ⟨i, ⟨g, by simp only [← Matrix.mul_assoc, hgh]⟩, ?_⟩
  rintro j ⟨g', hg'⟩
  obtain ⟨h', hgh'⟩ := alpha3_intertwine_gamma.1 g'
  simp only [← Matrix.mul_assoc, hgh'] at hg'; simp only [Matrix.mul_assoc] at hg'
  exact hiuniq j ⟨h', alpha3_left_cancel hg'⟩

private lemma tau4Up_setTransversal :
    IsSetTransversal gamma1Up3 (dSet 11 1 1) (fun i : Fin 4 => (tau4Up i).1) := by
  refine ⟨fun i => ?_, fun M ⟨hdet, hc, h00⟩ => ?_⟩
  · obtain ⟨h0, _, h10⟩ := mem_gamma1_iff.mp (tau4Up_mem_gamma1 i)
    exact ⟨by simp [(tau4Up i).2], h10, by simpa using h0⟩
  · let g : SL2Z := ⟨M, by simpa using hdet⟩
    have hg1 : g ∈ CongruenceSubgroup.Gamma1 11 :=
      mem_gamma1_of_first_col (by simpa using h00) hc
    obtain ⟨i, hi, hiuniq⟩ := tau4Up_index_unique g
    refine ⟨i, ⟨⟨g * (tau4Up i)⁻¹,
      mul_mem hg1 (inv_mem (tau4Up_mem_gamma1 i)), hi⟩, ?_⟩, ?_⟩
    · change g.1 = (g.1 * (tau4Up i)⁻¹.1) * (tau4Up i).1
      rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
        inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
    · rintro j ⟨γ, hγ⟩
      refine hiuniq j ?_
      have heq : g * (tau4Up j)⁻¹ = γ.1 := Subtype.ext (by
        change M * (tau4Up j)⁻¹.1 = γ.1.1
        rw [hγ, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
          mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one])
      dsimp only; rw [heq]; exact γ.2.2

private lemma pr2_transversal :
    doubleCoset (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) alpha3 = dSetPr2 1 1 ∧
      IsLeftTransversal (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) alpha3
        (fun i : Fin 4 => alpha3 * (tau4Up i).1) := by
  apply leftTransversal_of_set
  · rintro M ⟨g₁, g₂, rfl⟩
    obtain ⟨h₁, hh₁⟩ := alpha3_intertwine_gamma.1 g₁
    rw [hh₁, Matrix.mul_assoc]
    refine ⟨h₁.1.1 * g₂.1.1, ?_, rfl⟩
    have hg : h₁.1 * g₂.1 ∈ CongruenceSubgroup.Gamma1 11 := mul_mem h₁.2.1 g₂.2
    obtain ⟨h0, _, hc⟩ := mem_gamma1_iff.mp hg
    exact ⟨by simp, hc, by simpa using h0⟩
  · intro i; exact ⟨1, ⟨tau4Up i, tau4Up_mem_gamma1 i⟩, by simp⟩
  · exact setTransversal_alpha3 tau4Up_setTransversal

private lemma pr12_intertwine_heckeT {q : ℕ} (hq : q.Prime) (hcq : q.Coprime 33) :
    heckeTPair 11 3 4 q ∈ intertwiningSubalgebra 11 3 4 := by
  have hcq1 : q.Coprime (11 * 1) :=
    Nat.Coprime.coprime_dvd_right (by norm_num) hcq
  have hcq3 : q.Coprime (11 * 3) := hcq
  have hq3 : q ≠ 3 := fun h => by subst h; norm_num at hcq
  have hnd3 : ¬ (q ∣ 3) := fun h =>
    hq3 ((Nat.prime_three.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one)
  obtain ⟨hsp1, htp1⟩ := pr1_transversal
  obtain ⟨hsp2, htp2⟩ := pr2_transversal
  obtain ⟨hsq1, htq1⟩ := betaPrime_transversal (Or.inl rfl) hq hcq1
  obtain ⟨hsq3, htq3⟩ := betaPrime_transversal (Or.inr rfl) hq hcq3
  have hg1eq : Gamma10 11 1 = CongruenceSubgroup.Gamma1 11 := gamma10_one_eq 11
  constructor
  · -- Pr₁ ∘ T_q^{(33)} = T_q^{(11)} ∘ Pr₁
    let S1 : Set (Matrix (Fin 2) (Fin 2) ℤ) := dSet 11 q 1
    let α0 : Matrix (Fin 2) (Fin 2) ℤ := (Matrix.of ![![(1 : ℤ), 0], ![0,
        (q : ℤ)]] : Matrix (Fin 2) (Fin 2) ℤ)
    have hsub : doubleCoset (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) α0 ⊆ S1 := by
      rintro M ⟨g₁, g₂, rfl⟩
      rw [show S1 = doubleCoset (Gamma10 11 1) (Gamma10 11 1) α0 from hsq1.symm]
      exact ⟨⟨g₁.1, hg1eq.symm ▸ g₁.2.1⟩, ⟨g₂.1, hg1eq.symm ▸ g₂.2⟩, rfl⟩
    -- RHS transversal: tau4 i * betaPrime 1 q j
    have htr_rhs : IsLeftTransversal (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) α0
        (fun r : Fin (4 * (q + 1)) =>
          (tau4 (finProdFinEquiv.symm r).1).1 *
            betaPrime 1 q hcq1 (finProdFinEquiv.symm r).2) := by
      have hst : IsSetTransversal (Gamma10 11 3) S1
          (fun r : Fin (4 * (q + 1)) =>
            (tau4 (finProdFinEquiv.symm r).1).1 *
              betaPrime 1 q hcq1 (finProdFinEquiv.symm r).2) := by
        refine ⟨fun r => ?_, fun M hM => ?_⟩
        · obtain ⟨hd1, hc1, h01⟩ := pr1_setTransversal.1 (finProdFinEquiv.symm r).1
          obtain ⟨hd2, hc2, h02⟩ := hsq1 ▸ htq1.1 (finProdFinEquiv.symm r).2
          have hc2z : ((betaPrime 1 q hcq1 (finProdFinEquiv.symm r).2) 1 0 : ZMod 11) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (by simpa using hc2)
          exact ⟨by rw [Matrix.det_mul, hd1, hd2]; simp,
            by simp only [Matrix.mul_apply, Fin.sum_univ_two]
               exact dvd_add (dvd_mul_of_dvd_left hc1 _)
                 (dvd_mul_of_dvd_right (by simpa using hc2) _),
            by simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hc2z,
                h01, h02, Units.val_one, inv_one, mul_zero, add_zero, mul_one]⟩
        · obtain ⟨j, M', hM', rfl⟩ :=
            prime_right_factor (Or.inl rfl) hq hcq1 1 (n := 1) (by simpa using hM)
          obtain ⟨i, ⟨g, rfl⟩, hiuniq⟩ := pr1_setTransversal.2 M' (by simpa using hM')
          refine ⟨finProdFinEquiv (i, j),
            ⟨g, by simp [Equiv.symm_apply_apply, Matrix.mul_assoc]⟩, ?_⟩
          rintro r ⟨g', hg'⟩
          rw [← Matrix.mul_assoc] at hg'
          have hAd : ¬ ((q : ℤ) ∣ (g'.1.1 * (tau4 (finProdFinEquiv.symm r).1).1).det) := by
            simp [g'.1.2, (tau4 _).2]; exact_mod_cast hq.not_dvd_one
          obtain ⟨hj, hA⟩ := prime_right_unique hq hcq1 hAd hg'.symm
          have hi := hiuniq _ ⟨g', hA.symm⟩
          rw [← finProdFinEquiv.apply_symm_apply r]
          exact congrArg finProdFinEquiv (Prod.ext hi hj)
      refine (leftTransversal_of_set hsub (fun r => ?_) hst).2
      obtain ⟨g₁, g₂, hg⟩ := htq1.1 (finProdFinEquiv.symm r).2
      have h1 : (tau4 (finProdFinEquiv.symm r).1) * g₁.1 ∈ CongruenceSubgroup.Gamma1 11 :=
        mul_mem (tau4_mem_gamma1 _) (hg1eq ▸ g₁.2)
      obtain ⟨i, ⟨γ, hγ⟩, _⟩ := pr1_setTransversal.2
        ((tau4 (finProdFinEquiv.symm r).1) * g₁.1).1
        (by obtain ⟨h0, _, hc⟩ := mem_gamma1_iff.mp h1
            exact ⟨by simp, hc, by simpa using h0⟩)
      -- Wait: only need betaPrime 3 q * tau4 to lie in doubleCoset for LHS, and show doubleCoset
      -- = S1 from LHS!
            -- Show betaPrime 3 q j * tau4 i ∈ doubleCoset:
      have hS1_eq : doubleCoset (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) α0 = S1 := by
        refine Set.Subset.antisymm hsub (fun M hM => ?_)
        -- Factor M on left: find i : Fin 4 with M * (tau4 i)⁻¹ ∈ dSet 33 q 1!
        have h3q : (q : ZMod 3) ≠ 0 := fun hz =>
          hnd3 (by
            have : q ∣ 3 ∨ _ := Or.inr trivial
            have h3d : 3 ∣ q := (ZMod.natCast_eq_zero_iff q 3).mp hz
            exact absurd ((hq.eq_one_or_self_of_dvd 3 h3d).resolve_left (by norm_num)) hq3.symm)
        have hnot0 : ¬ ((M 1 0 : ZMod 3) = 0 ∧ (M 1 1 : ZMod 3) = 0) := by
          rintro ⟨h0, h1⟩
          have hd : (M.det : ZMod 3) = (q : ZMod 3) := by rw [hM.1]; simp
          rw [Matrix.det_fin_two] at hd; push_cast at hd
          rw [h0, h1, mul_zero, mul_zero, sub_self] at hd
          exact h3q hd.symm
        have hex_i : ∃ i : Fin 4, (3 : ℤ) ∣ (M * (tau4 i)⁻¹.1) 1 0 := by
          have h11m : ((11 : ℤ) : ZMod 3) = 2 := by
            rw [show (11 : ℤ) = 2 + 3 * (3 : ℕ) by norm_num]; push_cast
            exact zmod3_11
          have h12m : ((12 : ℤ) : ZMod 3) = 0 := by
            rw [show (12 : ℤ) = 4 * (3 : ℕ) by norm_num]; push_cast
            exact zmod3_12
          have hneg11m : ((-11 : ℤ) : ZMod 3) = 1 := by rw [Int.cast_neg, h11m]; rfl
          have hiff : ∀ i : Fin 4, ((3 : ℤ) ∣ (M * (tau4 i)⁻¹.1) 1 0) ↔
              (M 1 0 : ZMod 3) * ((tau4 i).1 1 1 : ZMod 3) -
                (M 1 1 : ZMod 3) * ((tau4 i).1 1 0 : ZMod 3) = 0 := by
            intro i; rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
                ← ZMod.intCast_zmod_eq_zero_iff_dvd]
            rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_fin_one]; push_cast; ring
          by_cases hd : (M 1 1 : ZMod 3) = 0
          · exact ⟨3, (hiff 3).mpr (by simp [mkSL2, mat2, tau4, hd, zmod3_12])⟩
          · rcases zmod3_trichotomy ((M 1 0 : ZMod 3) * (M 1 1 : ZMod 3)⁻¹) with hr | hr | hr
            · have hc : (M 1 0 : ZMod 3) = 0 := by
                calc (M 1 0 : ZMod 3) = (M 1 0 : ZMod 3) * (M 1 1 : ZMod 3)⁻¹ *
                      (M 1 1 : ZMod 3) := by rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
                  _ = 0 := by rw [hr, zero_mul]
              exact ⟨0, (hiff 0).mpr (by simp [mkSL2, mat2, tau4, hc])⟩
            · have hc : (M 1 0 : ZMod 3) = (M 1 1 : ZMod 3) := by
                calc (M 1 0 : ZMod 3) = (M 1 0 : ZMod 3) * (M 1 1 : ZMod 3)⁻¹ *
                      (M 1 1 : ZMod 3) := by rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
                  _ = _ := by rw [hr, one_mul]
              exact ⟨2, (hiff 2).mpr (by
                  simp [mkSL2, mat2, tau4, hc,
                  zmod3_11];
                  rw [show (M 1 1 : ZMod 3) + M 1 1 * 2 = M 1 1 * ((3 : ℕ) : ZMod 3) by ring,
                  ZMod.natCast_self, mul_zero])⟩
            · have hc : (M 1 0 : ZMod 3) = 2 * (M 1 1 : ZMod 3) := by
                calc (M 1 0 : ZMod 3) = (M 1 0 : ZMod 3) * (M 1 1 : ZMod 3)⁻¹ *
                      (M 1 1 : ZMod 3) := by rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
                  _ = _ := by rw [hr]
              exact ⟨1, (hiff 1).mpr (by simp [mkSL2, mat2, tau4, hc, zmod3_11]; ring)⟩
        obtain ⟨i, hi3⟩ := hex_i
        have hMi : M * (tau4 i)⁻¹.1 ∈ dSet 33 q 1 := by
          obtain ⟨ht0, ht1, htc⟩ := mem_gamma1_iff.mp (tau4_mem_gamma1 i)
          have hinv : (tau4 i)⁻¹.1 = Matrix.of ![![(tau4 i).1 1 1, -(tau4 i).1 0 1],
              ![-(tau4 i).1 1 0, (tau4 i).1 0 0]] := by
            rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
          have h11d : (11 : ℤ) ∣ (M * (tau4 i)⁻¹.1) 1 0 := by
            simp only [hinv, Matrix.mul_apply, Fin.sum_univ_two]
            exact dvd_add (dvd_mul_of_dvd_left hM.2.1 _)
              (dvd_mul_of_dvd_right (dvd_neg.mpr htc) _)
          have h33d : (33 : ℤ) ∣ (M * (tau4 i)⁻¹.1) 1 0 :=
            IsCoprime.mul_dvd (⟨-1, 4, by norm_num⟩ : IsCoprime (11 : ℤ) 3) h11d hi3
          have hctz : ((tau4 i).1 1 0 : ZMod 11) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr htc
          exact ⟨by simp [hM.1, sl2_adj_det], h33d,
            by simp [hinv, Matrix.mul_apply, Fin.sum_univ_two, hctz, ht1, hM.2.2]⟩
        rw [show (33 : ℕ) = 11 * 3 from rfl, ← hsq3] at hMi
        rcases hMi with ⟨g₁, g₂, hg⟩
        refine ⟨g₁, ⟨g₂.1 * tau4 i, mul_mem g₂.2.1 (tau4_mem_gamma1 i)⟩, ?_⟩
        calc M = (M * (tau4 i)⁻¹.1) * (tau4 i).1 := by
              rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
                inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
          _ = g₁.1.1 * α0 * (g₂.1 * tau4 i).1 := by
              rw [hg]; change g₁.1.1 * α0 * g₂.1.1 * (tau4 i).1 =
                  g₁.1.1 * α0 * (g₂.1.1 * (tau4 i).1); simp only [Matrix.mul_assoc]
      rw [hS1_eq]; exact hst.1 r
    have htr_lhs : IsLeftTransversal (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) α0
        (fun r : Fin ((q + 1) * 4) =>
          betaPrime 3 q hcq3 (finProdFinEquiv.symm r).1 *
            (tau4 (finProdFinEquiv.symm r).2).1) := by
      have hmem : ∀ r : Fin ((q + 1) * 4),
          betaPrime 3 q hcq3 (finProdFinEquiv.symm r).1 *
            (tau4 (finProdFinEquiv.symm r).2).1 ∈
          doubleCoset (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) α0 := by
        intro r
        obtain ⟨g₁, g₂, hg⟩ := htq3.1 (finProdFinEquiv.symm r).1
        rw [hg]
        exact ⟨g₁, ⟨g₂.1 * tau4 (finProdFinEquiv.symm r).2,
          mul_mem g₂.2.1 (tau4_mem_gamma1 _)⟩, by
            change g₁.1.1 * α0 * g₂.1.1 * _ = g₁.1.1 * α0 * (g₂.1.1 * _)
            simp only [Matrix.mul_assoc]⟩
      refine ⟨hmem, fun M hM => ?_⟩
      -- Show unique i : Fin 4 with 3 ∣ (M * (tau4 i)⁻¹) 1 0
      have hMd : M ∈ S1 := hsub hM
      have h3q : (q : ZMod 3) ≠ 0 := fun hz => by
        have h3d : 3 ∣ q := (ZMod.natCast_eq_zero_iff q 3).mp hz
        exact hq3 ((hq.eq_one_or_self_of_dvd 3 h3d).resolve_left (by norm_num)).symm
      have h11m : ((11 : ℤ) : ZMod 3) = 2 := by
        rw [show (11 : ℤ) = 2 + 3 * (3 : ℕ) by norm_num]; push_cast
        exact zmod3_11
      have h12m : ((12 : ℤ) : ZMod 3) = 0 := by
        rw [show (12 : ℤ) = 4 * (3 : ℕ) by norm_num]; push_cast
        exact zmod3_12
      have hneg11m : ((-11 : ℤ) : ZMod 3) = 1 := by rw [Int.cast_neg, h11m]; rfl
      have hiff : ∀ i : Fin 4, ((3 : ℤ) ∣ (M * (tau4 i)⁻¹.1) 1 0) ↔
          (M 1 0 : ZMod 3) * ((tau4 i).1 1 1 : ZMod 3) -
            (M 1 1 : ZMod 3) * ((tau4 i).1 1 0 : ZMod 3) = 0 := by
        intro i; rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
          Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]; push_cast; ring
      have hnot0 : ¬ ((M 1 0 : ZMod 3) = 0 ∧ (M 1 1 : ZMod 3) = 0) := by
        rintro ⟨h0, h1⟩
        have hd : (M.det : ZMod 3) = (q : ZMod 3) := by rw [hMd.1]; simp
        rw [Matrix.det_fin_two] at hd; push_cast at hd
        rw [h0, h1, mul_zero, mul_zero, sub_self] at hd; exact h3q hd.symm
      have huniq_i : ∃! i : Fin 4, (3 : ℤ) ∣ (M * (tau4 i)⁻¹.1) 1 0 := by
        obtain ⟨h10ne, h20ne, h12ne⟩ := zmod3_ne
        by_cases hd : (M 1 1 : ZMod 3) = 0
        · have hcne : (M 1 0 : ZMod 3) ≠ 0 := fun h => hnot0 ⟨h, hd⟩
          refine ⟨3, (hiff 3).mpr (by simp [mkSL2, mat2, tau4, hd, zmod3_12]), fun i hi => ?_⟩
          have := (hiff i).mp hi
          fin_cases i <;> simp [mkSL2, mat2, tau4, hd, hcne, zmod3_12] at this ⊢
        · rcases zmod3_trichotomy ((M 1 0 : ZMod 3) * (M 1 1 : ZMod 3)⁻¹) with hr | hr | hr
          · have hc : (M 1 0 : ZMod 3) = 0 := by
              rw [← mul_one (M 1 0 : ZMod 3), ← inv_mul_cancel₀ hd, ← mul_assoc, hr, zero_mul]
            refine ⟨0, (hiff 0).mpr (by simp [mkSL2, mat2, tau4, hc]), fun i hi => ?_⟩
            have := (hiff i).mp hi
            fin_cases i <;> simp [mkSL2, mat2, tau4, hc, hd, zmod3_11, zmod3_12, h20ne] at this ⊢
          · have hc : (M 1 0 : ZMod 3) = (M 1 1 : ZMod 3) := by
              rw [← mul_one (M 1 0 : ZMod 3), ← inv_mul_cancel₀ hd, ← mul_assoc, hr, one_mul]
            refine ⟨2, (hiff 2).mpr (by
                simp [mkSL2, mat2, tau4, hc, zmod3_11]
                rw [show (M 1 1 : ZMod 3) + M 1 1 * 2 = M 1 1 * ((3 : ℕ) : ZMod 3) by ring,
                ZMod.natCast_self, mul_zero]), fun i hi => ?_⟩
            have := (hiff i).mp hi
            fin_cases i <;> simp [mkSL2, mat2, tau4, hc, hd, zmod3_11, zmod3_12, h20ne] at this ⊢
            have h12 : ((1 : ZMod 3) - 2) * (M 1 1 : ZMod 3) = 0 := by linear_combination this
            exact absurd (sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_right hd)) h12ne
          · have hc : (M 1 0 : ZMod 3) = 2 * (M 1 1 : ZMod 3) := by
              rw [← mul_one (M 1 0 : ZMod 3), ← inv_mul_cancel₀ hd, ← mul_assoc, hr]
            refine ⟨1, (hiff 1).mpr (by simp [mkSL2, mat2, tau4, hc, zmod3_11]; ring),
                fun i hi => ?_⟩
            have := (hiff i).mp hi
            fin_cases i <;> simp [mkSL2, mat2, tau4, hc, hd, zmod3_11, zmod3_12, h20ne] at this ⊢
            have h4 : (M 1 1 : ZMod 3) = 0 := by
              rw [show 2 * (M 1 1 : ZMod 3) + M 1 1 * 2 =
                  (1 + ((3 : ℕ) : ZMod 3)) * M 1 1 by ring, ZMod.natCast_self, add_zero,
                  one_mul] at this
              exact this
            exact hd h4
      obtain ⟨i, hi3, hiuniq⟩ := huniq_i
      have hMi : M * (tau4 i)⁻¹.1 ∈ doubleCoset (Gamma10 11 3) (Gamma10 11 3) α0 := by
        rw [hsq3]
        obtain ⟨_, ht1, htc⟩ := mem_gamma1_iff.mp (tau4_mem_gamma1 i)
        have hinv : (tau4 i)⁻¹.1 = Matrix.of ![![(tau4 i).1 1 1, -(tau4 i).1 0 1],
            ![-(tau4 i).1 1 0, (tau4 i).1 0 0]] := by
          rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        have h11d : (11 : ℤ) ∣ (M * (tau4 i)⁻¹.1) 1 0 := by
          simp only [hinv, Matrix.mul_apply, Fin.sum_univ_two]
          exact dvd_add (dvd_mul_of_dvd_left hMd.2.1 _)
            (dvd_mul_of_dvd_right (dvd_neg.mpr htc) _)
        have hctz : ((tau4 i).1 1 0 : ZMod 11) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr htc
        exact ⟨by simp [hMd.1, sl2_adj_det], IsCoprime.mul_dvd (⟨-1, 4,
            by norm_num⟩ : IsCoprime (11 : ℤ) 3) h11d hi3,
          by simp [hinv, Matrix.mul_apply, Fin.sum_univ_two, hctz, ht1, hMd.2.2]⟩
      obtain ⟨j, ⟨g, hg⟩, hjuniq⟩ := htq3.2 _ hMi
      refine ⟨finProdFinEquiv (j, i), ⟨g, by
        simp only [Equiv.symm_apply_apply]
        calc M = (M * (tau4 i)⁻¹.1) * (tau4 i).1 := by
              rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
                inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
          _ = g.1.1 * (betaPrime 3 q hcq3 j * (tau4 i).1) := by
              rw [hg, Matrix.mul_assoc]⟩, ?_⟩
      rintro r ⟨g', hg'⟩
      have h3r : (3 : ℤ) ∣ (M * (tau4 (finProdFinEquiv.symm r).2)⁻¹.1) 1 0 := by
        have heq : M * (tau4 (finProdFinEquiv.symm r).2)⁻¹.1 =
            g'.1.1 * betaPrime 3 q hcq3 (finProdFinEquiv.symm r).1 := by
          rw [hg']; simp only [Matrix.mul_assoc]
          rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
        rw [heq]
        have hgc := mem_gamma0_iff.mp g'.2.2
        have hbc : (3 : ℤ) ∣ (betaPrime 3 q hcq3 (finProdFinEquiv.symm r).1) 1 0 :=
          dvd_trans (by norm_num) (hsq3 ▸ htq3.1 (finProdFinEquiv.symm r).1).2.1
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact dvd_add (dvd_mul_of_dvd_left hgc _) (dvd_mul_of_dvd_right hbc _)
      have hi : (finProdFinEquiv.symm r).2 = i := hiuniq _ h3r
      have hj : (finProdFinEquiv.symm r).1 = j := hjuniq _ ⟨g', by
        calc M * (tau4 i)⁻¹.1 = (g'.1.1 * (betaPrime 3 q hcq3 (finProdFinEquiv.symm r).1 *
                (tau4 (finProdFinEquiv.symm r).2).1)) * (tau4 i)⁻¹.1 := by rw [hg']
          _ = g'.1.1 * (betaPrime 3 q hcq3 (finProdFinEquiv.symm r).1 *
                ((tau4 i).1 * (tau4 i)⁻¹.1)) := by rw [hi]; simp only [Matrix.mul_assoc]
          _ = g'.1.1 * betaPrime 3 q hcq3 (finProdFinEquiv.symm r).1 := by
              rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
                Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]⟩
      rw [← finProdFinEquiv.apply_symm_apply r]
      exact congrArg finProdFinEquiv (Prod.ext hj hi)
    have htq1' : IsLeftTransversal (CongruenceSubgroup.Gamma1 11)
        (CongruenceSubgroup.Gamma1 11) α0 (betaPrime 1 q hcq1) := hg1eq ▸ htq1
    have hα0det : α0.det ≠ 0 := by simp [α0, Matrix.det_fin_two_of, hq.ne_zero]
    have hlhs := doubleCosetOp_comp 3 4 hα0det (by simp) (by simpa using hα0det) htq3 htp1 htr_lhs
    have hrhs :=
        doubleCosetOp_comp 3 4 (by simp) hα0det (by simpa using hα0det) htp1 htq1' htr_rhs
    exact hlhs.trans hrhs.symm
  · -- Pr₂ ∘ T_q^{(33)} = T_q^{(11)} ∘ Pr₂
    let α2 : Matrix (Fin 2) (Fin 2) ℤ := (Matrix.of ![![(1 : ℤ), 0], ![0,
        3 * (q : ℤ)]] : Matrix (Fin 2) (Fin 2) ℤ)
    have hα2 : α2 = alpha3 * (Matrix.of ![![(1 : ℤ), 0], ![0,
        (q : ℤ)]] : Matrix (Fin 2) (Fin 2) ℤ) := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [α2, alpha3]
    have hsub2 : doubleCoset (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) α2 ⊆
        dSetPr2 q 1 := by
      rintro M ⟨g₁, g₂, rfl⟩
      obtain ⟨h₁, hh₁⟩ := alpha3_intertwine_gamma.1 g₁
      rw [hα2, ← Matrix.mul_assoc, hh₁, Matrix.mul_assoc, Matrix.mul_assoc]
      refine ⟨h₁.1.1 * ((Matrix.of ![![(1 : ℤ), 0], ![0,
          (q : ℤ)]] : Matrix (Fin 2) (Fin 2) ℤ) * g₂.1.1), ?_, rfl⟩
      rw [← Matrix.mul_assoc, ← hsq1]
      exact ⟨⟨h₁.1, hg1eq.symm ▸ h₁.2.1⟩, ⟨g₂.1, hg1eq.symm ▸ g₂.2⟩, rfl⟩
    -- Intertwine betaPrime 3 q with alpha3: for each j, ∃ B_j with betaPrime 3 q j * alpha3 =
    -- alpha3 * B_j
    have hbp_inter : ∀ j : Fin (q + 1), ∃ B : Matrix (Fin 2) (Fin 2) ℤ,
        betaPrime 3 q hcq3 j * alpha3 = alpha3 * B ∧ B ∈ dSet 11 q 1 ∧ ((3 : ℤ) ∣ B 0 1) := by
      intro j
      by_cases hj : j.1 < q
      · refine ⟨mat2 1 (3 * (j.1 : ℤ)) 0 (q : ℤ), ?_,
          ⟨by simp [mat2], by simp [mat2], by simp [mat2]⟩, dvd_mul_right 3 _⟩
        simp only [betaPrime, hj, ↓reduceIte, alpha3]
        ext r s; fin_cases r <;> fin_cases s <;> simp [mat2, Matrix.mul_apply,
            Fin.sum_univ_two] <;> ring
      · let σq := Classical.choose (bezout_sl2 (11 * 3) q hcq3)
        obtain ⟨hσc, hσd⟩ := Classical.choose_spec (bezout_sl2 (11 * 3) q hcq3)
        refine ⟨mat2 (σq.1 0 0 * (q : ℤ)) (3 * σq.1 0 1) (11 * (q : ℤ)) (q : ℤ), ?_,
          ?_, dvd_mul_right 3 _⟩
        · simp only [betaPrime, hj, ↓reduceIte, alpha3]
          ext r s; fin_cases r <;> fin_cases s <;>
            simp [mat2, Matrix.mul_apply, Fin.sum_univ_two, σq, hσc, hσd] <;> ring
        · have hd : σq.1 0 0 * (q : ℤ) - σq.1 0 1 * 33 = 1 := by
            have := σq.2; rw [Matrix.det_fin_two, hσc, hσd] at this; push_cast at this; linarith
          refine ⟨by simp only [mat2, Matrix.det_fin_two_of]; linear_combination (q : ℤ) * hd,
            ⟨(q : ℤ), by simp [mat2]⟩, ?_⟩
          have h0 : σq.1 0 0 * (q : ℤ) = 1 + 3 * σq.1 0 1 * (11 : ℤ) := by linarith
          simp only [mat2, Matrix.of_apply, Matrix.cons_val_zero, h0]; push_cast
          rw [show (11 : ZMod 11) = 0 from ZMod.natCast_self 11]; simp
    have htr2_lhs : IsLeftTransversal (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) α2
        (fun r : Fin ((q + 1) * 4) =>
          betaPrime 3 q hcq3 (finProdFinEquiv.symm r).1 *
            (alpha3 * (tau4Up (finProdFinEquiv.symm r).2).1)) := by
      have hmem : ∀ r : Fin ((q + 1) * 4),
          betaPrime 3 q hcq3 (finProdFinEquiv.symm r).1 *
            (alpha3 * (tau4Up (finProdFinEquiv.symm r).2).1) ∈
          doubleCoset (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) α2 := by
        intro r
        obtain ⟨g₁, g₂, hg⟩ := htq3.1 (finProdFinEquiv.symm r).1
        obtain ⟨h₂, hh₂⟩ := alpha3_intertwine_gamma.1 g₂
        rw [hg, ← Matrix.mul_assoc, Matrix.mul_assoc _ g₂.1.1, hh₂]
        have hcomm : (Matrix.of ![![(1 : ℤ), 0], ![0,
            (q : ℤ)]] : Matrix (Fin 2) (Fin 2) ℤ) * alpha3 = α2 := by
          ext u v; fin_cases u <;> fin_cases v <;> simp [alpha3, α2, mul_comm]
        refine ⟨g₁, ⟨h₂.1 * tau4Up (finProdFinEquiv.symm r).2,
          mul_mem h₂.2.1 (tau4Up_mem_gamma1 _)⟩, ?_⟩
        rw [← hcomm]; simp [Matrix.mul_assoc]
      have hst : IsSetTransversal (Gamma10 11 3) (dSetPr2 q 1)
          (fun r : Fin ((q + 1) * 4) =>
            betaPrime 3 q hcq3 (finProdFinEquiv.symm r).1 *
              (alpha3 * (tau4Up (finProdFinEquiv.symm r).2).1)) := by
        refine ⟨fun r => hsub2 (hmem r), ?_⟩
        rintro _ ⟨M₀, hM₀, rfl⟩
        -- Find unique i : Fin 4 with 3 ∣ (M₀ * (tau4Up i)⁻¹) 0 1
        have h3q : (q : ZMod 3) ≠ 0 := fun hz => by
          have h3d : 3 ∣ q := (ZMod.natCast_eq_zero_iff q 3).mp hz
          exact hq3 ((hq.eq_one_or_self_of_dvd 3 h3d).resolve_left (by norm_num)).symm
        have h11m : ((11 : ℤ) : ZMod 3) = 2 := by
          rw [show (11 : ℤ) = 2 + 3 * (3 : ℕ) by norm_num]; push_cast
          exact zmod3_11
        have h12m : ((12 : ℤ) : ZMod 3) = 0 := by
          rw [show (12 : ℤ) = 4 * (3 : ℕ) by norm_num]; push_cast
          exact zmod3_12
        have hneg11m : ((-11 : ℤ) : ZMod 3) = 1 := by rw [Int.cast_neg, h11m]; rfl
        have hiff : ∀ i : Fin 4, ((3 : ℤ) ∣ (M₀ * (tau4Up i)⁻¹.1) 0 1) ↔
            -(M₀ 0 0 : ZMod 3) * ((tau4Up i).1 0 1 : ZMod 3) +
              (M₀ 0 1 : ZMod 3) * ((tau4Up i).1 0 0 : ZMod 3) = 0 := by
          intro i; rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
            Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one]; push_cast; ring
        have hnot0 : ¬ ((M₀ 0 0 : ZMod 3) = 0 ∧ (M₀ 0 1 : ZMod 3) = 0) := by
          rintro ⟨h0, h1⟩
          have hd : (M₀.det : ZMod 3) = (q : ZMod 3) := by rw [hM₀.1]; simp
          rw [Matrix.det_fin_two] at hd; push_cast at hd
          rw [h0, h1, zero_mul, zero_mul, sub_self] at hd; exact h3q hd.symm
        have huniq_i : ∃! i : Fin 4, (3 : ℤ) ∣ (M₀ * (tau4Up i)⁻¹.1) 0 1 := by
          obtain ⟨h10ne, h20ne, h12ne⟩ := zmod3_ne
          by_cases ha : (M₀ 0 0 : ZMod 3) = 0
          · have hbne : (M₀ 0 1 : ZMod 3) ≠ 0 := fun h => hnot0 ⟨ha, h⟩
            refine ⟨3, (hiff 3).mpr (by simp [mkSL2, mat2, tau4Up, ha, zmod3_12]), fun i hi => ?_⟩
            have := (hiff i).mp hi
            fin_cases i <;> simp [mkSL2, mat2, tau4Up, ha, hbne, zmod3_12] at this ⊢
          · rcases zmod3_trichotomy ((M₀ 0 1 : ZMod 3) * (M₀ 0 0 : ZMod 3)⁻¹) with hr | hr | hr
            · have hb : (M₀ 0 1 : ZMod 3) = 0 := by
                rw [← mul_one (M₀ 0 1 : ZMod 3), ← inv_mul_cancel₀ ha, ← mul_assoc, hr, zero_mul]
              refine ⟨0, (hiff 0).mpr (by simp [mkSL2, mat2, tau4Up, hb]), fun i hi => ?_⟩
              have := (hiff i).mp hi
              fin_cases i <;> simp [mkSL2, mat2, tau4Up, ha, hb, zmod3_11, zmod3_12,
                  h20ne] at this ⊢
            · have hb : (M₀ 0 1 : ZMod 3) = (M₀ 0 0 : ZMod 3) := by
                rw [← mul_one (M₀ 0 1 : ZMod 3), ← inv_mul_cancel₀ ha, ← mul_assoc, hr, one_mul]
              refine ⟨2, (hiff 2).mpr (by
                  simp [mkSL2, mat2, tau4Up, hb, zmod3_11]; ring_nf
                  simp [show (3 : ZMod 3) = 0 from ZMod.natCast_self 3]),
                  fun i hi => ?_⟩
              have := (hiff i).mp hi
              fin_cases i <;> simp [mkSL2, mat2, tau4Up, ha, hb, zmod3_11, zmod3_12] at this ⊢
              have h12 : ((1 : ZMod 3) - 2) * (M₀ 0 0 : ZMod 3) = 0 := by linear_combination this
              exact absurd (sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_right ha)) h12ne
            · have hb : (M₀ 0 1 : ZMod 3) = 2 * (M₀ 0 0 : ZMod 3) := by
                rw [← mul_one (M₀ 0 1 : ZMod 3), ← inv_mul_cancel₀ ha, ← mul_assoc, hr]
              refine ⟨1, (hiff 1).mpr (by simp [mkSL2, mat2, tau4Up, hb, zmod3_11]; ring),
                  fun i hi => ?_⟩
              have := (hiff i).mp hi
              fin_cases i <;> simp [mkSL2, mat2, tau4Up, ha, hb, zmod3_11, zmod3_12,
                  h20ne] at this ⊢
              have h4 : (M₀ 0 0 : ZMod 3) = 0 := by
                rw [show (M₀ 0 0 : ZMod 3) * 2 + 2 * M₀ 0 0 =
                    (1 + ((3 : ℕ) : ZMod 3)) * M₀ 0 0 by ring, ZMod.natCast_self, add_zero,
                    one_mul] at this
                exact this
              exact ha h4
        obtain ⟨i, hi3, hiuniq⟩ := huniq_i
        rcases hi3 with ⟨b1, hb1⟩
        let N1 := M₀ * (tau4Up i)⁻¹.1
        let P1 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![N1 0 0, b1], ![3 * N1 1 0, N1 1 1]]
        have hP1 : P1 * alpha3 = alpha3 * N1 := by
          ext u v; fin_cases u <;> fin_cases v <;> simp [P1, alpha3, Matrix.mul_apply,
              Fin.sum_univ_two] <;> linarith [hb1]
        have hP1_mem : P1 ∈ dSet (11 * 3) q 1 := by
          obtain ⟨_, ht1, htc⟩ := mem_gamma1_iff.mp (tau4Up_mem_gamma1 i)
          have hinv : (tau4Up i)⁻¹.1 = Matrix.of ![![(tau4Up i).1 1 1, -(tau4Up i).1 0 1],
              ![-(tau4Up i).1 1 0, (tau4Up i).1 0 0]] := by
            rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
          have hN1c : (11 : ℤ) ∣ N1 1 0 := by
            simp only [N1, hinv, Matrix.mul_apply, Fin.sum_univ_two]
            exact dvd_add (dvd_mul_of_dvd_left hM₀.2.1 _)
              (dvd_mul_of_dvd_right (dvd_neg.mpr htc) _)
          have hctz : ((tau4Up i).1 1 0 : ZMod 11) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr htc
          refine ⟨?_, ?_, ?_⟩
          · have hd : P1.det * 3 = 3 * N1.det := by
              calc P1.det * 3 = (P1 * alpha3).det := by rw [Matrix.det_mul]; simp [alpha3,
                  Matrix.det_fin_two_of]
                _ = (alpha3 * N1).det := by rw [hP1]
                _ = 3 * N1.det := by rw [Matrix.det_mul]; simp [alpha3, Matrix.det_fin_two_of]
            have hNd : N1.det = (q : ℤ) := by simp [N1, hM₀.1, sl2_adj_det]
            linarith
          · rcases hN1c with ⟨t, ht⟩
            exact ⟨t, by simp [P1, ht]; ring⟩
          · simp [P1, N1, hinv, Matrix.mul_apply, Fin.sum_univ_two, hctz, ht1, hM₀.2.2]
        obtain ⟨j, ⟨g, hg⟩, hjuniq⟩ := htq3.2 P1 (hsq3.symm ▸ hP1_mem)
        refine ⟨finProdFinEquiv (j, i), ⟨g, by
          simp only [Equiv.symm_apply_apply]
          calc alpha3 * M₀ = (alpha3 * N1) * (tau4Up i).1 := by
                simp only [N1, Matrix.mul_assoc]
                rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
                  Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
            _ = (P1 * alpha3) * (tau4Up i).1 := by rw [hP1]
            _ = g.1.1 * (betaPrime 3 q hcq3 j * (alpha3 * (tau4Up i).1)) := by
                rw [hg]; simp [Matrix.mul_assoc]⟩, ?_⟩
        rintro r ⟨g', hg'⟩
        set jr := (finProdFinEquiv.symm r).1
        set ir := (finProdFinEquiv.symm r).2
        obtain ⟨h', hh'⟩ := alpha3_intertwine_gamma.1 g'
        obtain ⟨Br, hBr, _, hBr3⟩ := hbp_inter jr
        have hM0_eq : M₀ = h'.1.1 * Br * (tau4Up ir).1 := by
          apply alpha3_left_cancel
          calc alpha3 * M₀ = g'.1.1 * (betaPrime 3 q hcq3 jr * alpha3) * (tau4Up ir).1 := by
                rw [hg']; simp only [jr, ir, Matrix.mul_assoc]
            _ = (g'.1.1 * alpha3) * Br * (tau4Up ir).1 := by
                rw [hBr]; simp [Matrix.mul_assoc]
            _ = alpha3 * (h'.1.1 * Br * (tau4Up ir).1) := by
                rw [hh']; simp [Matrix.mul_assoc]
        have h3ir : (3 : ℤ) ∣ (M₀ * (tau4Up ir)⁻¹.1) 0 1 := by
          have : M₀ * (tau4Up ir)⁻¹.1 = h'.1.1 * Br := by
            rw [hM0_eq, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
              mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
          rw [this]; simp only [Matrix.mul_apply, Fin.sum_univ_two]
          exact dvd_add (dvd_mul_of_dvd_right hBr3 _) (dvd_mul_of_dvd_left h'.2.2 _)
        have hir : ir = i := hiuniq ir h3ir
        have hP1_eq : P1 = g'.1.1 * betaPrime 3 q hcq3 jr := by
          apply cancel_right_of_det_ne_zero (show alpha3.det ≠ 0 by simp [alpha3])
          calc P1 * alpha3 = alpha3 * (M₀ * (tau4Up ir)⁻¹.1) := by rw [hP1, hir]
            _ = (alpha3 * M₀) * (tau4Up ir)⁻¹.1 := by rw [Matrix.mul_assoc]
            _ = g'.1.1 * betaPrime 3 q hcq3 jr * alpha3 := by
                rw [hg']; simp only [Matrix.mul_assoc]
                rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
                  Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
        have hjr : jr = j := hjuniq jr ⟨g', hP1_eq⟩
        rw [← finProdFinEquiv.apply_symm_apply r]
        exact congrArg finProdFinEquiv (Prod.ext hjr hir)
      exact (leftTransversal_of_set hsub2 hmem hst).2
    have hS2_eq : doubleCoset (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) α2 =
        dSetPr2 q 1 := by
      refine Set.Subset.antisymm hsub2 (fun M hM => ?_)
      rcases hM with ⟨M', hM', rfl⟩
      -- Same 4-case existence of ir with 3 ∣ (M' * (tau4Up ir)⁻¹) 0 1:
      have h3q : (q : ZMod 3) ≠ 0 := fun hz => by
        have h3d : 3 ∣ q := (ZMod.natCast_eq_zero_iff q 3).mp hz
        exact hq3 ((hq.eq_one_or_self_of_dvd 3 h3d).resolve_left (by norm_num)).symm
      have h11m : ((11 : ℤ) : ZMod 3) = 2 := by
        rw [show (11 : ℤ) = 2 + 3 * (3 : ℕ) by norm_num]; push_cast
        exact zmod3_11
      have h12m : ((12 : ℤ) : ZMod 3) = 0 := by
        rw [show (12 : ℤ) = 4 * (3 : ℕ) by norm_num]; push_cast
        exact zmod3_12
      have hneg11m : ((-11 : ℤ) : ZMod 3) = 1 := by rw [Int.cast_neg, h11m]; rfl
      have hiff : ∀ i : Fin 4, ((3 : ℤ) ∣ (M' * (tau4Up i)⁻¹.1) 0 1) ↔
          -(M' 0 0 : ZMod 3) * ((tau4Up i).1 0 1 : ZMod 3) +
            (M' 0 1 : ZMod 3) * ((tau4Up i).1 0 0 : ZMod 3) = 0 := by
        intro i; rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
          Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]; push_cast; ring
      have hexi : ∃ i : Fin 4, (3 : ℤ) ∣ (M' * (tau4Up i)⁻¹.1) 0 1 := by
        by_cases ha : (M' 0 0 : ZMod 3) = 0
        · exact ⟨3, (hiff 3).mpr (by simp [mkSL2, mat2, tau4Up, ha, zmod3_12])⟩
        · rcases zmod3_trichotomy ((M' 0 1 : ZMod 3) * (M' 0 0 : ZMod 3)⁻¹) with hr | hr | hr
          · have hb : (M' 0 1 : ZMod 3) = 0 := by
              rw [← mul_one (M' 0 1 : ZMod 3), ← inv_mul_cancel₀ ha, ← mul_assoc, hr, zero_mul]
            exact ⟨0, (hiff 0).mpr (by simp [mkSL2, mat2, tau4Up, hb])⟩
          · have hb : (M' 0 1 : ZMod 3) = (M' 0 0 : ZMod 3) := by
              rw [← mul_one (M' 0 1 : ZMod 3), ← inv_mul_cancel₀ ha, ← mul_assoc, hr, one_mul]
            exact ⟨2, (hiff 2).mpr (by
                simp [mkSL2, mat2, tau4Up, hb, zmod3_11]; ring_nf
                simp [show (3 : ZMod 3) = 0 from ZMod.natCast_self 3])⟩
          · have hb : (M' 0 1 : ZMod 3) = 2 * (M' 0 0 : ZMod 3) := by
              rw [← mul_one (M' 0 1 : ZMod 3), ← inv_mul_cancel₀ ha, ← mul_assoc, hr]
            exact ⟨1, (hiff 1).mpr (by simp [mkSL2, mat2, tau4Up, hb, zmod3_11]; ring)⟩
      obtain ⟨i, b1, hb1⟩ := hexi
      let N1 := M' * (tau4Up i)⁻¹.1
      let P1 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![N1 0 0, b1], ![3 * N1 1 0, N1 1 1]]
      have hP1 : P1 * alpha3 = alpha3 * N1 := by
        ext u v; fin_cases u <;> fin_cases v <;> simp [P1, alpha3, Matrix.mul_apply,
            Fin.sum_univ_two] <;> linarith [hb1]
      have hP1_mem : P1 ∈ dSet (11 * 3) q 1 := by
        obtain ⟨_, ht1, htc⟩ := mem_gamma1_iff.mp (tau4Up_mem_gamma1 i)
        have hinv : (tau4Up i)⁻¹.1 = Matrix.of ![![(tau4Up i).1 1 1, -(tau4Up i).1 0 1],
            ![-(tau4Up i).1 1 0, (tau4Up i).1 0 0]] := by
          rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        have hN1c : (11 : ℤ) ∣ N1 1 0 := by
          simp only [N1, hinv, Matrix.mul_apply, Fin.sum_univ_two]
          exact dvd_add (dvd_mul_of_dvd_left hM'.2.1 _)
            (dvd_mul_of_dvd_right (dvd_neg.mpr htc) _)
        have hctz : ((tau4Up i).1 1 0 : ZMod 11) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr htc
        refine ⟨?_, ?_, ?_⟩
        · have hd : P1.det * 3 = 3 * N1.det := by
            calc P1.det * 3 = (P1 * alpha3).det := by rw [Matrix.det_mul]; simp [alpha3,
                Matrix.det_fin_two_of]
              _ = (alpha3 * N1).det := by rw [hP1]
              _ = 3 * N1.det := by rw [Matrix.det_mul]; simp [alpha3, Matrix.det_fin_two_of]
          have hNd : N1.det = (q : ℤ) := by simp [N1, hM'.1, sl2_adj_det]
          linarith
        · rcases hN1c with ⟨t, ht⟩; exact ⟨t, by simp [P1, ht]; ring⟩
        · simp [P1, N1, hinv, Matrix.mul_apply, Fin.sum_univ_two, hctz, ht1, hM'.2.2]
      obtain ⟨j, ⟨g, hg⟩, _⟩ := htq3.2 P1 (hsq3.symm ▸ hP1_mem)
      have hMeq : alpha3 * M' = g.1.1 *
          (betaPrime 3 q hcq3 (finProdFinEquiv.symm (finProdFinEquiv (j, i))).1 *
            (alpha3 * (tau4Up (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2).1)) := by
        simp only [Equiv.symm_apply_apply]
        calc alpha3 * M' = (alpha3 * N1) * (tau4Up i).1 := by
              simp only [N1, Matrix.mul_assoc]
              rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
                Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
          _ = (P1 * alpha3) * (tau4Up i).1 := by rw [hP1]
          _ = _ := by rw [hg]; simp [Matrix.mul_assoc]
      rw [hMeq]; exact mul_left_mem_doubleCoset (htr2_lhs.1 _) g
    have hst_up : IsSetTransversal gamma1Up3 (dSet 11 q 1)
        (fun r : Fin (4 * (q + 1)) =>
          (tau4Up (finProdFinEquiv.symm r).1).1 *
            betaPrime 1 q hcq1 (finProdFinEquiv.symm r).2) := by
      refine ⟨fun r => ?_, fun M hM => ?_⟩
      · obtain ⟨hd1, hc1, h01⟩ := tau4Up_setTransversal.1 (finProdFinEquiv.symm r).1
        obtain ⟨hd2, hc2, h02⟩ := hsq1 ▸ htq1.1 (finProdFinEquiv.symm r).2
        have hc2z : ((betaPrime 1 q hcq1 (finProdFinEquiv.symm r).2) 1 0 : ZMod 11) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (by simpa using hc2)
        exact ⟨by rw [Matrix.det_mul, hd1, hd2]; simp,
          by simp only [Matrix.mul_apply, Fin.sum_univ_two]
             exact dvd_add (dvd_mul_of_dvd_left hc1 _)
               (dvd_mul_of_dvd_right (by simpa using hc2) _),
          by simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hc2z, h01,
              h02, Units.val_one, inv_one, mul_zero, add_zero, mul_one]⟩
      · obtain ⟨j, M', hM', rfl⟩ :=
          prime_right_factor (Or.inl rfl) hq hcq1 1 (n := 1) (by simpa using hM)
        obtain ⟨i, ⟨h, rfl⟩, hiuniq⟩ := tau4Up_setTransversal.2 M' (by simpa using hM')
        refine ⟨finProdFinEquiv (i, j),
          ⟨h, by simp [Equiv.symm_apply_apply, Matrix.mul_assoc]⟩, ?_⟩
        rintro r ⟨h', hh'⟩
        rw [← Matrix.mul_assoc] at hh'
        have hAd : ¬ ((q : ℤ) ∣ (h'.1.1 * (tau4Up (finProdFinEquiv.symm r).1).1).det) := by
          simp [h'.1.2, (tau4Up _).2]; exact_mod_cast hq.not_dvd_one
        obtain ⟨hj, hA⟩ := prime_right_unique hq hcq1 hAd hh'.symm
        have hi := hiuniq _ ⟨h', hA.symm⟩
        rw [← finProdFinEquiv.apply_symm_apply r]
        exact congrArg finProdFinEquiv (Prod.ext hi hj)
    have hst2_rhs := setTransversal_alpha3 hst_up
    have htr2_rhs : IsLeftTransversal (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) α2
        (fun r : Fin (4 * (q + 1)) =>
          (alpha3 * (tau4Up (finProdFinEquiv.symm r).1).1) *
            betaPrime 1 q hcq1 (finProdFinEquiv.symm r).2) := by
      simp_rw [Matrix.mul_assoc]
      exact ⟨fun r => hS2_eq.symm ▸ hst2_rhs.1 r, fun M hM => hst2_rhs.2 M (hS2_eq ▸ hM)⟩
    have htq1' : IsLeftTransversal (CongruenceSubgroup.Gamma1 11)
        (CongruenceSubgroup.Gamma1 11) (Matrix.of ![![(1 : ℤ), 0], ![0,
            (q : ℤ)]] : Matrix (Fin 2) (Fin 2) ℤ)
        (betaPrime 1 q hcq1) := hg1eq ▸ htq1
    have hlhs := doubleCosetOp_comp 3 4 (by simp [hq.ne_zero]) (by simp [alpha3])
      (by simp [α2, hq.ne_zero]) htq3 htp2 htr2_lhs
    have hrhs := doubleCosetOp_comp 3 4 (by simp [alpha3]) (by simp [hq.ne_zero])
      (by simp [α2, hq.ne_zero]) htp2 htq1' htr2_rhs
    exact hlhs.trans hrhs.symm

private lemma pr12_intertwine_diamond (d : (ZMod 11)ˣ) :
    diamondPair 11 3 4 d ∈ intertwiningSubalgebra 11 3 4 := by
  obtain ⟨σ₁, σ₂, hσ₁0, hσ₂0, hσ₁d, hσ₂d, hinter⟩ := sigma_diamond_lift d
  have h1c : (11 * 1 : ℤ) ∣ σ₁.1 1 0 :=
    dvd_trans (by norm_num) (mem_gamma0_iff.mp hσ₁0)
  have h1c33 : (11 * 3 : ℤ) ∣ σ₁.1 1 0 := by simpa using mem_gamma0_iff.mp hσ₁0
  have h2c33 : (11 * 3 : ℤ) ∣ σ₂.1 1 0 := by simpa using mem_gamma0_iff.mp hσ₂0
  have hg1eq : Gamma10 11 1 = CongruenceSubgroup.Gamma1 11 := gamma10_one_eq 11
  obtain ⟨_, htp1⟩ := pr1_transversal
  obtain ⟨_, htp2⟩ := pr2_transversal
  have hd11 : diamondEnd 11 11 (CongruenceSubgroup.Gamma1 11) 3 4 d =
      doubleCosetOp (CongruenceSubgroup.Gamma1 11)
        (CongruenceSubgroup.Gamma1 11) 3 4 σ₁.1 := by
    have := diamondEnd_eq (Or.inl rfl) d h1c hσ₁d
    rwa [hg1eq] at this
  have hts1 : IsLeftTransversal (CongruenceSubgroup.Gamma1 11)
      (CongruenceSubgroup.Gamma1 11) σ₁.1 (fun _ : Fin 1 => σ₁.1) :=
    hg1eq ▸ (doubleCoset_sigma (Or.inl rfl) h1c hσ₁d).2
  have hσ₁00 : (σ₁.1 0 0 : ZMod 11) = ((d⁻¹ : (ZMod 11)ˣ) : ZMod 11) :=
    ((doubleCoset_sigma (Or.inl rfl) h1c hσ₁d).1 ▸
      (doubleCoset_sigma (Or.inl rfl) h1c hσ₁d).2.1 0).2.2
  have hcs1 : (σ₁.1 1 0 : ZMod 11) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (by simpa using h1c)
  have hinv1 : σ₁⁻¹.1 = (Matrix.of ![![σ₁.1 1 1, -σ₁.1 0 1], ![-σ₁.1 1 0,
      σ₁.1 0 0]] : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have hnorm3 : ∀ g : Gamma10 11 3, σ₁ * g.1 * σ₁⁻¹ ∈ Gamma10 11 3 := by
    intro g
    obtain ⟨_, ⟨g', hg'⟩, _⟩ := (doubleCoset_sigma (Or.inr rfl) h1c33 hσ₁d).2.2
      (σ₁.1 * g.1.1) ⟨1, g, by simp⟩
    have heq : σ₁ * g.1 * σ₁⁻¹ = g'.1 := Subtype.ext (by
      change σ₁.1 * g.1.1 * σ₁⁻¹.1 = g'.1.1
      rw [hg', Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
        mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one])
    rw [heq]; exact g'.2
  have hnorm1 : ∀ g : SL2Z, g ∈ CongruenceSubgroup.Gamma1 11 →
      σ₁⁻¹ * g * σ₁ ∈ CongruenceSubgroup.Gamma1 11 := by
    intro g hg
    rw [← hg1eq] at hg ⊢
    obtain ⟨_, ⟨g', hg'⟩, _⟩ := (doubleCoset_sigma (Or.inl rfl) h1c hσ₁d).2.2
      (g.1 * σ₁.1) ⟨⟨g, hg⟩, 1, by simp⟩
    -- Wait: g * σ₁ = g' * σ₁ gives g = g'; use σ₁⁻¹ * g * σ₁ directly:
    obtain ⟨hg0, _, hgc⟩ := mem_gamma1_iff.mp (hg1eq ▸ hg)
    rw [hg1eq]; apply mem_gamma1_of_first_col
    · change ((σ₁⁻¹.1 * g.1 * σ₁.1) 0 0 : ZMod 11) = 1
      have hcg : (g.1 1 0 : ZMod 11) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr hgc
      simp only [hinv1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_add, Int.cast_mul, Int.cast_neg,
          hcs1, hcg, hg0, hσ₁d, hσ₁00, Units.val_inv_eq_inv_val, mul_zero, add_zero, mul_one,
          mul_inv_cancel₀ (Units.ne_zero d)]
    · change (11 : ℤ) ∣ (σ₁⁻¹.1 * g.1 * σ₁.1) 1 0
      have hc11 : (11 : ℤ) ∣ σ₁.1 1 0 := by simpa using h1c
      simp only [hinv1, Matrix.mul_apply, Fin.sum_univ_two]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr hc11) _)
          (dvd_mul_of_dvd_right hgc _)) _)
        (dvd_mul_of_dvd_right hc11 _)
  constructor
  · -- Pr₁ ∘ ⟨d⟩ = ⟨d⟩ ∘ Pr₁
    change (pr1 11 3 3 4).comp (diamondEnd 11 (11 * 3) (Gamma10 11 3) 3 4 d) =
      (diamondEnd 11 11 (CongruenceSubgroup.Gamma1 11) 3 4 d).comp (pr1 11 3 3 4)
    rw [diamondEnd_eq (Or.inr rfl) d h1c33 hσ₁d, hd11]
    have hts3 := (doubleCoset_sigma (Or.inr rfl) h1c33 hσ₁d).2
    have hset : doubleCoset (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) σ₁.1 =
        dSet 11 1 d := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro M ⟨g₁, g₂, rfl⟩
        rw [show dSet 11 1 d = dSet (11 * 1) 1 d from rfl,
            ← (doubleCoset_sigma (Or.inl rfl) h1c hσ₁d).1]
        exact ⟨⟨g₁.1, hg1eq.symm ▸ g₁.2.1⟩, ⟨g₂.1, hg1eq.symm ▸ g₂.2⟩, rfl⟩
      · intro M ⟨hdet, hc, h00⟩
        have hM' : M * σ₁⁻¹.1 ∈ dSet 11 1 1 :=
          ⟨by simp [hdet, sl2_adj_det],
            by simp only [hinv1, Matrix.mul_apply, Fin.sum_univ_two]
               exact dvd_add (dvd_mul_of_dvd_left hc _)
                 (dvd_mul_of_dvd_right (dvd_neg.mpr (by simpa using h1c)) _),
            by simp only [hinv1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_add,
                Int.cast_mul, Int.cast_neg, hcs1, h00, hσ₁d, Units.val_inv_eq_inv_val, neg_zero,
                mul_zero, add_zero, inv_mul_cancel₀ (Units.ne_zero d), Units.val_one, inv_one]⟩
        obtain ⟨i, ⟨g, hg⟩, _⟩ := pr1_setTransversal.2 _ hM'
        refine ⟨g, ⟨σ₁⁻¹ * tau4 i * σ₁, hnorm1 _ (tau4_mem_gamma1 i)⟩, ?_⟩
        calc M = (M * σ₁⁻¹.1) * σ₁.1 := by
              rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
                inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
          _ = g.1.1 * (tau4 i).1 * σ₁.1 := by rw [hg, Matrix.mul_assoc]
          _ = g.1.1 * σ₁.1 * (σ₁⁻¹ * tau4 i * σ₁).1 := by
              have hgrp : g.1 * tau4 i * σ₁ = g.1 * σ₁ * (σ₁⁻¹ * tau4 i * σ₁) := by group
              exact congrArg Subtype.val hgrp
    have htl : IsLeftTransversal (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) σ₁.1
        (fun r : Fin (1 * 4) => σ₁.1 * (tau4 (finProdFinEquiv.symm r).2).1) := by
      refine ⟨fun r => ⟨1, ⟨tau4 (finProdFinEquiv.symm r).2, tau4_mem_gamma1 _⟩, by simp⟩,
          fun M hM => ?_⟩
      rw [hset] at hM
      have hM' : σ₁⁻¹.1 * M ∈ dSet 11 1 1 :=
        ⟨by simp [hM.1, sl2_adj_det],
          by simp only [hinv1, Matrix.mul_apply, Fin.sum_univ_two]
             exact dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr (by simpa using h1c)) _)
               (dvd_mul_of_dvd_right hM.2.1 _),
          by have hcm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr hM.2.1
             simp only [hinv1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                 Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_add,
                 Int.cast_mul, Int.cast_neg, hcm, hM.2.2, hσ₁d, Units.val_inv_eq_inv_val,
                 mul_zero, add_zero, mul_inv_cancel₀ (Units.ne_zero d), Units.val_one, inv_one]⟩
      obtain ⟨i, ⟨g, hg⟩, hiuniq⟩ := pr1_setTransversal.2 _ hM'
      refine ⟨finProdFinEquiv (0, i), ⟨⟨σ₁ * g.1 * σ₁⁻¹, hnorm3 g⟩, by
        simp only [Equiv.symm_apply_apply]
        calc M = σ₁.1 * (σ₁⁻¹.1 * M) := by
              rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
                Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
          _ = σ₁.1 * (g.1.1 * (tau4 i).1) := by rw [hg]
          _ = (σ₁.1 * g.1.1 * σ₁⁻¹.1) * (σ₁.1 * (tau4 i).1) := by
              have hgrp : σ₁ * (g.1 * tau4 i) = σ₁ * g.1 * σ₁⁻¹ * (σ₁ * tau4 i) := by group
              exact congrArg Subtype.val hgrp⟩, ?_⟩
      rintro r ⟨g', hg'⟩
      have hnorm3' : σ₁⁻¹ * g'.1 * σ₁ ∈ Gamma10 11 3 :=
        ⟨hnorm1 g'.1 g'.2.1, mem_gamma0_iff.mpr (by
          have hc3 : (3 : ℤ) ∣ σ₁.1 1 0 := dvd_trans (by norm_num) h1c33
          have hg3 := mem_gamma0_iff.mp g'.2.2
          change (3 : ℤ) ∣ (σ₁⁻¹.1 * g'.1.1 * σ₁.1) 1 0
          simp only [hinv1, Matrix.mul_apply, Fin.sum_univ_two]
          exact dvd_add
            (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr hc3) _)
              (dvd_mul_of_dvd_right hg3 _)) _)
            (dvd_mul_of_dvd_right hc3 _))⟩
      have hi : (finProdFinEquiv.symm r).2 = i := hiuniq _ ⟨⟨_, hnorm3'⟩, by
        change σ₁⁻¹.1 * M = (σ₁⁻¹.1 * g'.1.1 * σ₁.1) * (tau4 _).1
        rw [hg']; simp [Matrix.mul_assoc]⟩
      rw [← finProdFinEquiv.apply_symm_apply r]
      exact congrArg finProdFinEquiv (Prod.ext (Subsingleton.elim _ _) hi)
    have htr : IsLeftTransversal (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) σ₁.1
        (fun r : Fin (4 * 1) => (tau4 (finProdFinEquiv.symm r).1).1 * σ₁.1) := by
      refine ⟨fun r => ?_, fun M hM => ?_⟩
      · rw [hset]
        obtain ⟨h0, _, hc⟩ := mem_gamma1_iff.mp (tau4_mem_gamma1 (finProdFinEquiv.symm r).1)
        exact ⟨by simp [(tau4 _).2, σ₁.2],
          by simp only [Matrix.mul_apply, Fin.sum_univ_two]
             exact dvd_add (dvd_mul_of_dvd_left hc _)
               (dvd_mul_of_dvd_right (by simpa using h1c) _),
          by simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hcs1, h0,
              hσ₁00, Units.val_inv_eq_inv_val, mul_zero, add_zero, one_mul]⟩
      · rw [hset] at hM
        have hM' : M * σ₁⁻¹.1 ∈ dSet 11 1 1 :=
          ⟨by simp [hM.1, sl2_adj_det],
            by simp only [hinv1, Matrix.mul_apply, Fin.sum_univ_two]
               exact dvd_add (dvd_mul_of_dvd_left hM.2.1 _)
                 (dvd_mul_of_dvd_right (dvd_neg.mpr (by simpa using h1c)) _),
            by simp only [hinv1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_add,
                Int.cast_mul, Int.cast_neg, hcs1, hM.2.2, hσ₁d, Units.val_inv_eq_inv_val,
                neg_zero, mul_zero, add_zero, inv_mul_cancel₀ (Units.ne_zero d), Units.val_one,
                inv_one]⟩
        obtain ⟨i, ⟨g, hg⟩, hiuniq⟩ := pr1_setTransversal.2 _ hM'
        refine ⟨finProdFinEquiv (i, 0), ⟨g, by
          simp only [Equiv.symm_apply_apply]
          calc M = (M * σ₁⁻¹.1) * σ₁.1 := by
                rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
                  inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
            _ = g.1.1 * ((tau4 i).1 * σ₁.1) := by rw [hg, Matrix.mul_assoc]⟩, ?_⟩
        rintro r ⟨g', hg'⟩
        have hi : (finProdFinEquiv.symm r).1 = i := hiuniq _ ⟨g', by
          calc M * σ₁⁻¹.1 = g'.1.1 * ((tau4 (finProdFinEquiv.symm r).1).1 * (σ₁.1 * σ₁⁻¹.1)) := by
                rw [hg']; simp only [Matrix.mul_assoc]
            _ = g'.1.1 * (tau4 (finProdFinEquiv.symm r).1).1 := by
                rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
                  Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]⟩
        rw [← finProdFinEquiv.apply_symm_apply r]
        exact congrArg finProdFinEquiv (Prod.ext hi (Subsingleton.elim _ _))
    exact (doubleCosetOp_comp 3 4 (by simp [σ₁.2]) (by simp) (by simp [σ₁.2])
      hts3 htp1 htl).trans
      (doubleCosetOp_comp 3 4 (by simp) (by simp [σ₁.2]) (by simp [σ₁.2])
        htp1 hts1 htr).symm
  · -- Pr₂ ∘ ⟨d⟩ = ⟨d⟩ ∘ Pr₂ using alpha3 * σ₁ = σ₂ * alpha3!
    change (pr2 11 3 3 4).comp (diamondEnd 11 (11 * 3) (Gamma10 11 3) 3 4 d) =
      (diamondEnd 11 11 (CongruenceSubgroup.Gamma1 11) 3 4 d).comp (pr2 11 3 3 4)
    rw [diamondEnd_eq (Or.inr rfl) d h2c33 hσ₂d, hd11]
    have hts3 := (doubleCoset_sigma (Or.inr rfl) h2c33 hσ₂d).2
    have hσ₁_3b : (3 : ℤ) ∣ σ₁.1 0 1 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hinter
      simp [Matrix.mul_apply, Fin.sum_univ_two] at this
      exact ⟨σ₂.1 0 1, by linarith⟩
    have hσ₁_3c : (3 : ℤ) ∣ σ₁.1 1 0 := dvd_trans (by norm_num) h1c33
    have hnormUp : ∀ h : SL2Z, h ∈ gamma1Up3 →
        σ₁ * h * σ₁⁻¹ ∈ gamma1Up3 ∧ σ₁⁻¹ * h * σ₁ ∈ gamma1Up3 := by
      intro h ⟨hh1, hh3⟩
      have h1a : σ₁ * h * σ₁⁻¹ ∈ CongruenceSubgroup.Gamma1 11 := by
        rw [← hg1eq] at hh1 ⊢
        obtain ⟨_, ⟨g', hg'⟩, _⟩ := (doubleCoset_sigma (Or.inl rfl) h1c hσ₁d).2.2
          (σ₁.1 * h.1) ⟨1, ⟨h, hh1⟩, by simp⟩
        have heq : σ₁ * h * σ₁⁻¹ = g'.1 := Subtype.ext (by
          change σ₁.1 * h.1 * σ₁⁻¹.1 = g'.1.1
          rw [hg', Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
            mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one])
        rw [heq]; exact g'.2
      refine ⟨⟨h1a, ?_⟩, ⟨hnorm1 h hh1, ?_⟩⟩
      · change (3 : ℤ) ∣ (σ₁.1 * h.1 * σ₁⁻¹.1) 0 1
        simp only [hinv1, Matrix.mul_apply, Fin.sum_univ_two]
        exact dvd_add
          (dvd_mul_of_dvd_right (dvd_neg.mpr hσ₁_3b) _)
          (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_right hh3 _)
            (dvd_mul_of_dvd_left hσ₁_3b _)) _)
      · change (3 : ℤ) ∣ (σ₁⁻¹.1 * h.1 * σ₁.1) 0 1
        simp only [hinv1, Matrix.mul_apply, Fin.sum_univ_two]
        exact dvd_add
          (dvd_mul_of_dvd_right hσ₁_3b _)
          (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_right hh3 _)
            (dvd_mul_of_dvd_left (dvd_neg.mpr hσ₁_3b) _)) _)
    have hst_l : IsSetTransversal gamma1Up3 (dSet 11 1 d)
        (fun r : Fin (1 * 4) => σ₁.1 * (tau4Up (finProdFinEquiv.symm r).2).1) := by
      refine ⟨fun r => ?_, fun M hM => ?_⟩
      · obtain ⟨h0, _, hc⟩ := mem_gamma1_iff.mp (tau4Up_mem_gamma1 (finProdFinEquiv.symm r).2)
        have hct := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr hc
        exact ⟨by simp [σ₁.2, (tau4Up _).2],
          by simp only [Matrix.mul_apply, Fin.sum_univ_two]
             exact dvd_add (dvd_mul_of_dvd_left (by simpa using h1c) _)
               (dvd_mul_of_dvd_right hc _),
          by simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hct, h0,
              hσ₁00, Units.val_inv_eq_inv_val, mul_zero, add_zero, mul_one]⟩
      · have hM' : σ₁⁻¹.1 * M ∈ dSet 11 1 1 :=
          ⟨by simp [hM.1, sl2_adj_det],
            by simp only [hinv1, Matrix.mul_apply, Fin.sum_univ_two]
               exact dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr (by simpa using h1c)) _)
                 (dvd_mul_of_dvd_right hM.2.1 _),
            by have hcm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr hM.2.1
               simp only [hinv1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                   Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                   Int.cast_add, Int.cast_mul, Int.cast_neg, hcm, hM.2.2, hσ₁d,
                   Units.val_inv_eq_inv_val, mul_zero, add_zero,
                   mul_inv_cancel₀ (Units.ne_zero d), Units.val_one, inv_one]⟩
        obtain ⟨i, ⟨h, hh⟩, hiuniq⟩ := tau4Up_setTransversal.2 _ hM'
        refine ⟨finProdFinEquiv (0, i), ⟨⟨σ₁ * h.1 * σ₁⁻¹, (hnormUp h.1 h.2).1⟩, by
          simp only [Equiv.symm_apply_apply]
          calc M = σ₁.1 * (σ₁⁻¹.1 * M) := by
                rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
                  Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
            _ = σ₁.1 * (h.1.1 * (tau4Up i).1) := by rw [hh]
            _ = (σ₁.1 * h.1.1 * σ₁⁻¹.1) * (σ₁.1 * (tau4Up i).1) := by
                have hgrp : σ₁ * (h.1 * tau4Up i) = σ₁ * h.1 * σ₁⁻¹ * (σ₁ * tau4Up i) := by group
                exact congrArg Subtype.val hgrp⟩, ?_⟩
        rintro r ⟨h', hh'⟩
        have hi : (finProdFinEquiv.symm r).2 = i := hiuniq _
          ⟨⟨σ₁⁻¹ * h'.1 * σ₁, (hnormUp h'.1 h'.2).2⟩, by
            change σ₁⁻¹.1 * M = (σ₁⁻¹.1 * h'.1.1 * σ₁.1) * (tau4Up _).1
            rw [hh']; simp [Matrix.mul_assoc]⟩
        rw [← finProdFinEquiv.apply_symm_apply r]
        exact congrArg finProdFinEquiv (Prod.ext (Subsingleton.elim _ _) hi)
    have hst_r : IsSetTransversal gamma1Up3 (dSet 11 1 d)
        (fun r : Fin (4 * 1) => (tau4Up (finProdFinEquiv.symm r).1).1 * σ₁.1) := by
      refine ⟨fun r => ?_, fun M hM => ?_⟩
      · obtain ⟨h0, _, hc⟩ := mem_gamma1_iff.mp (tau4Up_mem_gamma1 (finProdFinEquiv.symm r).1)
        exact ⟨by simp [(tau4Up _).2, σ₁.2],
          by simp only [Matrix.mul_apply, Fin.sum_univ_two]
             exact dvd_add (dvd_mul_of_dvd_left hc _)
               (dvd_mul_of_dvd_right (by simpa using h1c) _),
          by simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hcs1, h0,
              hσ₁00, Units.val_inv_eq_inv_val, mul_zero, add_zero, one_mul]⟩
      · have hM' : M * σ₁⁻¹.1 ∈ dSet 11 1 1 :=
          ⟨by simp [hM.1, sl2_adj_det],
            by simp only [hinv1, Matrix.mul_apply, Fin.sum_univ_two]
               exact dvd_add (dvd_mul_of_dvd_left hM.2.1 _)
                 (dvd_mul_of_dvd_right (dvd_neg.mpr (by simpa using h1c)) _),
            by simp only [hinv1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_add,
                Int.cast_mul, Int.cast_neg, hcs1, hM.2.2, hσ₁d, Units.val_inv_eq_inv_val,
                neg_zero, mul_zero, add_zero, inv_mul_cancel₀ (Units.ne_zero d), Units.val_one,
                inv_one]⟩
        obtain ⟨i, ⟨h, hh⟩, hiuniq⟩ := tau4Up_setTransversal.2 _ hM'
        refine ⟨finProdFinEquiv (i, 0), ⟨h, by
          simp only [Equiv.symm_apply_apply]
          calc M = (M * σ₁⁻¹.1) * σ₁.1 := by
                rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
                  inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
            _ = h.1.1 * ((tau4Up i).1 * σ₁.1) := by rw [hh, Matrix.mul_assoc]⟩, ?_⟩
        rintro r ⟨h', hh'⟩
        have hi : (finProdFinEquiv.symm r).1 = i := hiuniq _ ⟨h', by
          calc M * σ₁⁻¹.1 = h'.1.1 * ((tau4Up (finProdFinEquiv.symm r).1).1 * (σ₁.1 * σ₁⁻¹.1)) :=
              by
                rw [hh']; simp only [Matrix.mul_assoc]
            _ = h'.1.1 * (tau4Up (finProdFinEquiv.symm r).1).1 := by
                rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
                  Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]⟩
        rw [← finProdFinEquiv.apply_symm_apply r]
        exact congrArg finProdFinEquiv (Prod.ext hi (Subsingleton.elim _ _))
    let αd : Matrix (Fin 2) (Fin 2) ℤ := alpha3 * σ₁.1
    have hsubd : doubleCoset (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) αd ⊆
        dSetPr2 1 d := by
      rintro M ⟨g₁, g₂, rfl⟩
      obtain ⟨h₁, hh₁⟩ := alpha3_intertwine_gamma.1 g₁
      refine ⟨h₁.1.1 * (σ₁.1 * g₂.1.1), ?_, by
        calc g₁.1.1 * αd * g₂.1.1 = (g₁.1.1 * alpha3) * (σ₁.1 * g₂.1.1) := by
              simp only [αd, Matrix.mul_assoc]
          _ = alpha3 * (h₁.1.1 * (σ₁.1 * g₂.1.1)) := by rw [hh₁, Matrix.mul_assoc]⟩
      rw [← Matrix.mul_assoc, ← (doubleCoset_sigma (Or.inl rfl) h1c hσ₁d).1]
      exact ⟨⟨h₁.1, hg1eq.symm ▸ h₁.2.1⟩, ⟨g₂.1, hg1eq.symm ▸ g₂.2⟩, rfl⟩
    have hmeml : ∀ r : Fin (1 * 4),
        alpha3 * (σ₁.1 * (tau4Up (finProdFinEquiv.symm r).2).1) ∈
        doubleCoset (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) αd := fun r =>
      ⟨1, ⟨tau4Up (finProdFinEquiv.symm r).2, tau4Up_mem_gamma1 _⟩, by simp [αd,
          Matrix.mul_assoc]⟩
    obtain ⟨hsd, htl0⟩ := leftTransversal_of_set hsubd hmeml (setTransversal_alpha3 hst_l)
    have htl : IsLeftTransversal (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) αd
        (fun r : Fin (1 * 4) => σ₂.1 * (alpha3 * (tau4Up (finProdFinEquiv.symm r).2).1)) := by
      have heq : (fun r : Fin (1 * 4) =>
          σ₂.1 * (alpha3 * (tau4Up (finProdFinEquiv.symm r).2).1)) =
          (fun r : Fin (1 * 4) =>
            alpha3 * (σ₁.1 * (tau4Up (finProdFinEquiv.symm r).2).1)) := by
        funext r
        dsimp only [alpha3]; rw [← Matrix.mul_assoc, hinter.symm, Matrix.mul_assoc]
      rwa [heq]
    have hstr := setTransversal_alpha3 hst_r
    have htr : IsLeftTransversal (Gamma10 11 3) (CongruenceSubgroup.Gamma1 11) αd
        (fun r : Fin (4 * 1) => (alpha3 * (tau4Up (finProdFinEquiv.symm r).1).1) * σ₁.1) := by
      simp_rw [Matrix.mul_assoc]
      exact ⟨fun r => hsd.symm ▸ hstr.1 r, fun M hM => hstr.2 M (hsd ▸ hM)⟩
    have hα3d : alpha3.det ≠ 0 := by simp [alpha3, Matrix.det_fin_two_of]
    have hαdd : αd.det ≠ 0 := by dsimp only [αd]; rw [Matrix.det_mul, σ₁.2]; simp [alpha3,
        Matrix.det_fin_two_of]
    exact (doubleCosetOp_comp 3 4 (by simp [σ₂.2]) hα3d hαdd hts3 htp2 htl).trans
      (doubleCosetOp_comp 3 4 hα3d (by simp [σ₁.2]) hαdd htp2 hts1 htr).symm

private lemma generators_comm {e₁ e₂ : EndPair 11 3 4}
    (h₁ : e₁ ∈ heckeGenerators 11 3 4) (h₂ : e₂ ∈ heckeGenerators 11 3 4) :
    e₁ * e₂ = e₂ * e₁ := by
  have hg1 : Gamma10 11 1 = CongruenceSubgroup.Gamma1 11 := gamma10_one_eq 11
  have hcop_of : ∀ {q : ℕ}, q.Prime → ¬ (q ∣ 11 * 3) →
      q.Coprime (11 * 3) ∧ q.Coprime (11 * 1) := fun hq hnd =>
    let hc := hq.coprime_iff_not_dvd.mpr hnd
    ⟨hc, Nat.Coprime.coprime_dvd_right (by norm_num) hc⟩
  rcases h₁ with ⟨q₁, hq₁, hnd₁, rfl⟩ | ⟨d₁, rfl⟩ <;>
    rcases h₂ with ⟨q₂, hq₂, hnd₂, rfl⟩ | ⟨d₂, rfl⟩
  · obtain ⟨hc13, hc11⟩ := hcop_of hq₁ hnd₁
    obtain ⟨hc23, hc21⟩ := hcop_of hq₂ hnd₂
    refine Prod.ext (heckeT_comm (Or.inr rfl) hq₂ hq₁ hc23 hc13) ?_
    have := heckeT_comm (Or.inl rfl) hq₂ hq₁ hc21 hc11
    rwa [hg1] at this
  · obtain ⟨hc13, hc11⟩ := hcop_of hq₁ hnd₁
    refine Prod.ext (heckeT_diamond_comm (Or.inr rfl) hq₁ hc13 d₂).symm ?_
    have := (heckeT_diamond_comm (Or.inl rfl) hq₁ hc11 d₂).symm
    rwa [hg1] at this
  · obtain ⟨hc23, hc21⟩ := hcop_of hq₂ hnd₂
    refine Prod.ext (heckeT_diamond_comm (Or.inr rfl) hq₂ hc23 d₁) ?_
    have := heckeT_diamond_comm (Or.inl rfl) hq₂ hc21 d₁
    rwa [hg1] at this
  · refine Prod.ext (diamond_comm (Or.inr rfl) d₂ d₁) ?_
    have := diamond_comm (Or.inl rfl) d₂ d₁
    rwa [hg1] at this

private lemma generator_mem_heckeAlgebra {e : EndPair 11 3 4}
    (he : e ∈ heckeGenerators 11 3 4) :
    ∃ t : HeckeAlgebra 11 3 4, t.1 = e := by
  have hint : e ∈ intertwiningSubalgebra 11 3 4 := by
    rcases he with ⟨q, hq, hnd, rfl⟩ | ⟨d, rfl⟩
    · exact pr12_intertwine_heckeT hq (hq.coprime_iff_not_dvd.mpr hnd)
    · exact pr12_intertwine_diamond d
  have hadj : e ∈ Algebra.adjoin ℤ_[3] (heckeGenerators 11 3 4) := Algebra.subset_adjoin he
  have hcomm_all : ∀ x ∈ Algebra.adjoin ℤ_[3] (heckeGenerators 11 3 4), x * e = e * x := by
    intro x hx
    refine Algebra.adjoin_induction (fun g hg => generators_comm hg he)
      (fun r => Algebra.commutes r e)
      (fun a b _ _ ha hb => by rw [add_mul, mul_add, ha, hb])
      (fun a b _ _ ha hb => by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]) hx
  exact ⟨⟨e, hadj, hint, fun y hya _ => hcomm_all y hya⟩, rfl⟩

private lemma qH1_pr2_zero (x : H1 (Gamma10 11 3) 3 4) :
    qH1 (CongruenceSubgroup.Gamma1 11) (pr2 11 3 3 4 x) = 0 :=
  qH1_doubleCoset_zero (by simp [alpha3, Matrix.det_fin_two_of]) (by simp [alpha3,
      Matrix.det_fin_two_of]) pr2_transversal.2 x

/-! ### Section 5: Corestriction `Γ₁(11) → Γ₀(11)`, `Γ₀(11)`-Hecke operators, and `J`-symmetry -/

private def rho10 : Fin 10 → SL2Z
  | 0 => mkSL2 1 0 11 1 (by norm_num)
  | 1 => mkSL2 (-5) (-1) 11 2 (by norm_num)
  | 2 => mkSL2 4 1 11 3 (by norm_num)
  | 3 => mkSL2 3 1 11 4 (by norm_num)
  | 4 => mkSL2 (-2) (-1) 11 5 (by norm_num)
  | 5 => mkSL2 2 1 11 6 (by norm_num)
  | 6 => mkSL2 (-3) (-2) 11 7 (by norm_num)
  | 7 => mkSL2 (-4) (-3) 11 8 (by norm_num)
  | 8 => mkSL2 5 4 11 9 (by norm_num)
  | 9 => mkSL2 (-1) (-1) 11 10 (by norm_num)

private lemma rho10_mem_gamma0 (i : Fin 10) : rho10 i ∈ CongruenceSubgroup.Gamma0 11 := by
  rw [mem_gamma0_iff]
  fin_cases i <;> exact ⟨1, by simp [rho10, mkSL2, mat2]⟩

private lemma rho10_entry11 (i : Fin 10) :
    ((rho10 i).1 1 1 : ZMod 11) = ((i.1 + 1 : ℕ) : ZMod 11) := by
  fin_cases i <;> simp [rho10, mkSL2, mat2]

private lemma gamma1_normal_in_gamma0 {g σ : SL2Z}
    (hg : g ∈ CongruenceSubgroup.Gamma1 11) (hσ : σ ∈ CongruenceSubgroup.Gamma0 11) :
    σ * g * σ⁻¹ ∈ CongruenceSubgroup.Gamma1 11 := by
  obtain ⟨hg0, hg1, hgc⟩ := mem_gamma1_iff.mp hg
  have hσc : (11 : ℤ) ∣ σ.1 1 0 := mem_gamma0_iff.mp hσ
  have hinv : σ⁻¹.1 = Matrix.of ![![σ.1 1 1, -σ.1 0 1], ![-σ.1 1 0, σ.1 0 0]] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  apply mem_gamma1_of_first_col
  · have hcs := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr hσc
    have hcg := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr hgc
    have hdet : (σ.1 0 0 : ZMod 11) * (σ.1 1 1 : ZMod 11) = 1 := by
      have hd : (σ.1.det : ZMod 11) = 1 := by rw [σ.2, Int.cast_one]
      rw [Matrix.det_fin_two] at hd; push_cast at hd; simpa [hcs] using hd
    change ((σ.1 * g.1 * σ⁻¹.1) 0 0 : ZMod 11) = 1
    simp [hinv, Matrix.mul_apply, Fin.sum_univ_two, hcs, hcg, hg0, hdet]
  · change (11 : ℤ) ∣ (σ.1 * g.1 * σ⁻¹.1) 1 0
    simp only [hinv, Matrix.mul_apply, Fin.sum_univ_two]

    exact dvd_add
      (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left hσc _)
        (dvd_mul_of_dvd_right hgc _)) _)
      (dvd_mul_of_dvd_right (dvd_neg.mpr hσc) _)

private lemma rho10_coset_unique (g : CongruenceSubgroup.Gamma0 11) :
    ∃! i : Fin 10, g.1 * (rho10 i)⁻¹ ∈ CongruenceSubgroup.Gamma1 11 := by
  have hgc : (11 : ℤ) ∣ g.1.1 1 0 := mem_gamma0_iff.mp g.2
  have hgcz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr hgc
  have hd_ne : (g.1.1 1 1 : ZMod 11) ≠ 0 := fun h0 => by
    have hd : (g.1.1.det : ZMod 11) = 1 := by rw [g.1.2, Int.cast_one]
    rw [Matrix.det_fin_two] at hd; push_cast at hd
    rw [hgcz, h0] at hd; norm_num at hd
  have hiff : ∀ i : Fin 10, g.1 * (rho10 i)⁻¹ ∈ CongruenceSubgroup.Gamma1 11 ↔
      ((rho10 i).1 1 1 : ZMod 11) = (g.1.1 1 1 : ZMod 11) := by
    intro i
    have hrc := mem_gamma0_iff.mp (rho10_mem_gamma0 i)
    have hrcz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr hrc
    have hinv : (rho10 i)⁻¹.1 = Matrix.of ![![(rho10 i).1 1 1, -(rho10 i).1 0 1],
        ![-(rho10 i).1 1 0, (rho10 i).1 0 0]] := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    have hgd : (g.1.1 0 0 : ZMod 11) * (g.1.1 1 1 : ZMod 11) = 1 := by
      have hd : (g.1.1.det : ZMod 11) = 1 := by rw [g.1.2, Int.cast_one]
      rw [Matrix.det_fin_two] at hd; push_cast at hd; simpa [hgcz] using hd
    constructor
    · intro hm
      obtain ⟨h0, _, _⟩ := mem_gamma1_iff.mp hm
      change ((g.1.1 * (rho10 i)⁻¹.1) 0 0 : ZMod 11) = 1 at h0
      simp only [hinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Int.cast_add, Int.cast_mul, Int.cast_neg, hrcz, neg_zero, mul_zero, add_zero] at h0
      calc ((rho10 i).1 1 1 : ZMod 11)
          = ((g.1.1 1 1 : ZMod 11) * (g.1.1 0 0 : ZMod 11)) * ((rho10 i).1 1 1 : ZMod 11) := by
            rw [mul_comm (g.1.1 1 1 : ZMod 11), hgd, one_mul]
        _ = (g.1.1 1 1 : ZMod 11) := by
            rw [mul_assoc]
            rw [show (g.1.1 0 0 : ZMod 11) * ((rho10 i).1 1 1 : ZMod 11) = 1 from h0, mul_one]
    · intro heq
      apply mem_gamma1_of_first_col
      · change ((g.1.1 * (rho10 i)⁻¹.1) 0 0 : ZMod 11) = 1
        simp [hinv, Matrix.mul_apply, Fin.sum_univ_two, hrcz, heq, hgd]
      · change (11 : ℤ) ∣ (g.1.1 * (rho10 i)⁻¹.1) 1 0
        simp only [hinv, Matrix.mul_apply, Fin.sum_univ_two]

        exact dvd_add (dvd_mul_of_dvd_left hgc _) (dvd_mul_of_dvd_right (dvd_neg.mpr hrc) _)
  let v := (g.1.1 1 1 : ZMod 11).val
  have hv_pos : 0 < v := Nat.pos_of_ne_zero (fun h => hd_ne (by
    rw [← ZMod.natCast_zmod_val (g.1.1 1 1 : ZMod 11), show (g.1.1 1 1 : ZMod 11).val = 0 from h,
        Nat.cast_zero]))
  have hv_lt : v < 11 := ZMod.val_lt _
  let i0 : Fin 10 := ⟨v - 1, by omega⟩
  refine ⟨i0, (hiff i0).mpr ?_, fun j hj => ?_⟩
  · rw [rho10_entry11]; simp only [i0, show v - 1 + 1 = v by omega]; exact ZMod.natCast_zmod_val _
  · have h1 := (hiff j).mp hj
    rw [rho10_entry11] at h1
    have hv1 : (((j.1 + 1 : ℕ) : ZMod 11)).val = v := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (by omega)] at hv1
    exact Fin.ext (by simp only [i0]; omega)

private lemma rho10_step (g : CongruenceSubgroup.Gamma0 11) :
    ∃ (σ : Fin 10 → Fin 10) (γ : Fin 10 → CongruenceSubgroup.Gamma1 11),
      Function.Bijective σ ∧ ∀ i, rho10 i * g.1 = (γ i).1 * rho10 (σ i) := by
  have hex : ∀ i : Fin 10, ∃ j : Fin 10, ∃ γ : CongruenceSubgroup.Gamma1 11,
      rho10 i * g.1 = γ.1 * rho10 j := fun i => by
    obtain ⟨j, hj, _⟩ := rho10_coset_unique ⟨rho10 i * g.1, mul_mem (rho10_mem_gamma0 i) g.2⟩
    exact ⟨j, ⟨rho10 i * g.1 * (rho10 j)⁻¹, hj⟩, by simp [mul_assoc]⟩
  choose σ γ hstep using hex
  refine ⟨σ, γ, Finite.injective_iff_bijective.mp (fun i₁ i₂ heq => ?_), hstep⟩
  have hrel : rho10 i₁ * (rho10 i₂)⁻¹ = (γ i₁).1 * (γ i₂).1⁻¹ := by
    calc rho10 i₁ * (rho10 i₂)⁻¹
        = (rho10 i₁ * g.1) * (rho10 i₂ * g.1)⁻¹ := by simp [mul_assoc]
      _ = (γ i₁).1 * (γ i₂).1⁻¹ := by rw [hstep i₁, hstep i₂, heq]; simp [mul_assoc]
  obtain ⟨k, _, hk⟩ := rho10_coset_unique ⟨rho10 i₁, rho10_mem_gamma0 i₁⟩
  exact (hk i₁ (by simp)).trans
    (hk i₂ (by dsimp only; rw [hrel]; exact mul_mem (γ i₁).2 (inv_mem (γ i₂).2))).symm

private lemma rho10_step_unique (g : CongruenceSubgroup.Gamma0 11)
    {σ₁ σ₂ : Fin 10 → Fin 10} {γ₁ γ₂ : Fin 10 → CongruenceSubgroup.Gamma1 11}
    (h₁ : ∀ i, rho10 i * g.1 = (γ₁ i).1 * rho10 (σ₁ i))
    (h₂ : ∀ i, rho10 i * g.1 = (γ₂ i).1 * rho10 (σ₂ i)) :
    σ₁ = σ₂ ∧ γ₁ = γ₂ := by
  have hσ : σ₁ = σ₂ := funext (fun i => by
    obtain ⟨k, _, hk⟩ := rho10_coset_unique ⟨rho10 i * g.1, mul_mem (rho10_mem_gamma0 i) g.2⟩
    exact (hk (σ₁ i) (by dsimp only; rw [h₁ i, mul_inv_cancel_right]; exact (γ₁ i).2)).trans
      (hk (σ₂ i) (by dsimp only; rw [h₂ i, mul_inv_cancel_right]; exact (γ₂ i).2)).symm)
  subst hσ
  exact ⟨rfl, funext (fun i => Subtype.ext (mul_right_cancel ((h₁ i).symm.trans (h₂ i))))⟩

private noncomputable def cor10 (φ : Hom3 (CongruenceSubgroup.Gamma1 11)) :
    Hom3 (CongruenceSubgroup.Gamma0 11) where
  toFun g := ∑ i : Fin 10, φ.toFun (Classical.choose (Classical.choose_spec (rho10_step g)) i)
  map_mul' g h := by
    let σg := Classical.choose (rho10_step g)
    let hg := Classical.choose_spec (rho10_step g)
    let γg := Classical.choose hg
    obtain ⟨hbijg, hstepg⟩ := Classical.choose_spec hg
    let σh := Classical.choose (rho10_step h)
    let hh := Classical.choose_spec (rho10_step h)
    let γh := Classical.choose hh
    obtain ⟨_, hsteph⟩ := Classical.choose_spec hh
    let hgh := Classical.choose_spec (rho10_step (g * h))
    let γgh := Classical.choose hgh
    obtain ⟨_, hstepgh⟩ := Classical.choose_spec hgh
    have hcomp : ∀ i, rho10 i * (g * h).1 =
        (γg i * γh (σg i)).1 * rho10 (σh (σg i)) := fun i => by
      change rho10 i * (g.1 * h.1) = ((γg i).1 * (γh (σg i)).1) * rho10 (σh (σg i))
      rw [← mul_assoc, hstepg i, mul_assoc, hsteph (σg i), ← mul_assoc]
    obtain ⟨_, hγeq⟩ := rho10_step_unique (g * h) hstepgh hcomp
    change ∑ i, φ.toFun (γgh i) = (∑ i, φ.toFun (γg i)) + ∑ i, φ.toFun (γh i)
    have hγi : ∀ i, γgh i = γg i * γh (σg i) := congrFun hγeq
    simp only [hγi, φ.map_mul', Finset.sum_add_distrib]
    exact congrArg _ (hbijg.sum_comp (fun j => φ.toFun (γh j)))

private lemma cor10_apply (φ : Hom3 (CongruenceSubgroup.Gamma1 11))
    (g : CongruenceSubgroup.Gamma0 11) {σ : Fin 10 → Fin 10}
    {γ : Fin 10 → CongruenceSubgroup.Gamma1 11}
    (h : ∀ i, rho10 i * g.1 = (γ i).1 * rho10 (σ i)) :
    (cor10 φ).toFun g = ∑ i : Fin 10, φ.toFun (γ i) := by
  let hg := Classical.choose_spec (rho10_step g)
  obtain ⟨_, hγ⟩ := rho10_step_unique g (Classical.choose_spec hg).2 h
  change ∑ i, φ.toFun (Classical.choose hg i) = _
  rw [hγ]

private lemma cor10_zero : cor10 0 = 0 :=
  hom3_ext (fun _ => by change ∑ _ : Fin 10, (0 : ZMod 3) = 0; simp)

private lemma cor10_add (φ₁ φ₂ : Hom3 (CongruenceSubgroup.Gamma1 11)) :
    cor10 (φ₁ + φ₂) = cor10 φ₁ + cor10 φ₂ :=
  hom3_ext (fun g => by
    obtain ⟨σ, γ, _, h⟩ := rho10_step g
    rw [cor10_apply (φ₁ + φ₂) g h]
    change ∑ i, (φ₁.toFun (γ i) + φ₂.toFun (γ i)) =
      (cor10 φ₁).toFun g + (cor10 φ₂).toFun g
    rw [Finset.sum_add_distrib, cor10_apply φ₁ g h, cor10_apply φ₂ g h])

private lemma cor10_smul (a : ZMod 3) (φ : Hom3 (CongruenceSubgroup.Gamma1 11)) :
    cor10 (hom3Smul a φ) = hom3Smul a (cor10 φ) :=
  hom3_ext (fun g => by
    obtain ⟨σ, γ, _, h⟩ := rho10_step g
    rw [cor10_apply _ g h]
    change ∑ i, a * φ.toFun (γ i) = a * (cor10 φ).toFun g
    rw [← Finset.mul_sum, cor10_apply φ g h])

private def res10 (ψ : Hom3 (CongruenceSubgroup.Gamma0 11)) :
    Hom3 (CongruenceSubgroup.Gamma1 11) where
  toFun g := ψ.toFun ⟨g.1, mem_gamma0_iff.mpr (mem_gamma1_iff.mp g.2).2.2⟩
  map_mul' g h := ψ.map_mul' ⟨g.1, gamma1_le_gamma0 g.2⟩ ⟨h.1, gamma1_le_gamma0 h.2⟩

private lemma cor10_res10 (ψ : Hom3 (CongruenceSubgroup.Gamma0 11)) :
    cor10 (res10 ψ) = ψ := by
  refine hom3_ext (fun g => ?_)
  obtain ⟨σ, γ, hbij, hstep⟩ := rho10_step g
  rw [cor10_apply _ g hstep]
  let ρg : Fin 10 → CongruenceSubgroup.Gamma0 11 := fun i => ⟨rho10 i, rho10_mem_gamma0 i⟩
  have hterm : ∀ i : Fin 10, (res10 ψ).toFun (γ i) =
      ψ.toFun (ρg i) + ψ.toFun g - ψ.toFun (ρg (σ i)) := fun i => by
    have heq : (⟨(γ i).1, mem_gamma0_iff.mpr (mem_gamma1_iff.mp (γ i).2).2.2⟩ :
        CongruenceSubgroup.Gamma0 11) * ρg (σ i) = ρg i * g :=
      Subtype.ext (hstep i).symm
    have hm := congrArg ψ.toFun heq
    rw [ψ.map_mul', ψ.map_mul'] at hm
    change ψ.toFun ⟨(γ i).1, _⟩ = _
    linear_combination hm
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hbij.sum_comp (fun j => ψ.toFun (ρg j)), Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  have h10 : ((10 : ℕ) : ZMod 3) = 1 := by
    rw [show (10 : ℕ) = 1 + 3 * 3 by norm_num]; push_cast
    rw [show (10 : ZMod 3) = ((1 + 3 * 3 : ℕ) : ZMod 3) by norm_num, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_self, mul_zero, add_zero]; rfl
  rw [h10, one_mul]; abel

private lemma cor10_diamond (d : (ZMod 11)ˣ) (y : H1 (CongruenceSubgroup.Gamma1 11) 3 4) :
    cor10 (qH1 (CongruenceSubgroup.Gamma1 11)
      (diamondEnd 11 11 (CongruenceSubgroup.Gamma1 11) 3 4 d y)) =
    cor10 (qH1 (CongruenceSubgroup.Gamma1 11) y) := by
  obtain ⟨σ, _, hσ33, _, hσd, _, _⟩ := sigma_diamond_lift d
  have hσc : (11 * 1 : ℤ) ∣ σ.1 1 0 := dvd_trans (by norm_num) (mem_gamma0_iff.mp hσ33)
  have hσ0 : σ ∈ CongruenceSubgroup.Gamma0 11 := mem_gamma0_iff.mpr (by simpa using hσc)
  have hg1 : Gamma10 11 1 = CongruenceSubgroup.Gamma1 11 := gamma10_one_eq 11
  have hdeq : diamondEnd 11 11 (CongruenceSubgroup.Gamma1 11) 3 4 d =
      doubleCosetOp (CongruenceSubgroup.Gamma1 11)
        (CongruenceSubgroup.Gamma1 11) 3 4 σ.1 := by
    have := diamondEnd_eq (Or.inl rfl) d hσc hσd; rwa [hg1] at this
  have hts : IsLeftTransversal (CongruenceSubgroup.Gamma1 11)
      (CongruenceSubgroup.Gamma1 11) σ.1 (fun _ : Fin 1 => σ.1) :=
    hg1 ▸ (doubleCoset_sigma (Or.inl rfl) hσc hσd).2
  rw [hdeq]
  set φ := qH1 (CongruenceSubgroup.Gamma1 11) y
  have hφd : ∀ h : CongruenceSubgroup.Gamma1 11,
      (qH1 (CongruenceSubgroup.Gamma1 11)
        (doubleCosetOp (CongruenceSubgroup.Gamma1 11)
          (CongruenceSubgroup.Gamma1 11) 3 4 σ.1 y)).toFun h =
      φ.toFun ⟨σ * h.1 * σ⁻¹, gamma1_normal_in_gamma0 h.2 hσ0⟩ := fun h => by
    have hstep : ∀ _ : Fin 1, σ.1 * h.1.1 =
        (⟨σ * h.1 * σ⁻¹, gamma1_normal_in_gamma0 h.2 hσ0⟩ :
          CongruenceSubgroup.Gamma1 11).1.1 * σ.1 := fun _ => by
      change (σ * h.1).1 = ((σ * h.1) * σ⁻¹ * σ).1
      rw [inv_mul_cancel_right]
    rw [qH1_doubleCoset_coprime (by simp [σ.2]) (by rw [σ.2]; norm_num)
      hts y h (σ := fun _ => 0) hstep]
    simp [φ]
  have hex : ∀ i : Fin 10, ∃ j : Fin 10, ∃ δ : CongruenceSubgroup.Gamma1 11,
      σ * rho10 i = δ.1 * rho10 j := fun i => by
    obtain ⟨j, hj, _⟩ := rho10_coset_unique ⟨σ * rho10 i, mul_mem hσ0 (rho10_mem_gamma0 i)⟩
    exact ⟨j, ⟨σ * rho10 i * (rho10 j)⁻¹, hj⟩, by simp [mul_assoc]⟩
  choose τ δ hτ using hex
  have hτbij : Function.Bijective τ := Finite.injective_iff_bijective.mp (fun i₁ i₂ he => by
    have hrel : rho10 i₁ * (rho10 i₂)⁻¹ = σ⁻¹ * ((δ i₁).1 * (δ i₂).1⁻¹) * σ := by
      calc rho10 i₁ * (rho10 i₂)⁻¹
          = σ⁻¹ * (σ * rho10 i₁) * ((σ * rho10 i₂)⁻¹ * σ) := by simp [mul_assoc]
        _ = σ⁻¹ * ((δ i₁).1 * (δ i₂).1⁻¹) * σ := by
            rw [hτ i₁, hτ i₂, he]; simp [mul_assoc]
    obtain ⟨k, _, hk⟩ := rho10_coset_unique ⟨rho10 i₁, rho10_mem_gamma0 i₁⟩
    exact (hk i₁ (by simp)).trans (hk i₂ (by
      dsimp only; rw [hrel]
      simpa only [inv_inv] using gamma1_normal_in_gamma0
        (mul_mem (δ i₁).2 (inv_mem (δ i₂).2)) (inv_mem hσ0))).symm)
  refine hom3_ext (fun g => ?_)
  obtain ⟨σg, γg, hσgbij, hstepg⟩ := rho10_step g
  rw [cor10_apply _ g hstepg, cor10_apply φ g hstepg]
  simp_rw [hφd]
  have hrel : ∀ i : Fin 10,
      (⟨σ * (γg i).1 * σ⁻¹, gamma1_normal_in_gamma0 (γg i).2 hσ0⟩ :
        CongruenceSubgroup.Gamma1 11) =
      δ i * γg (τ i) * (δ (σg i))⁻¹ := fun i => Subtype.ext (by
    change σ * (γg i).1 * σ⁻¹ = (δ i).1 * (γg (τ i)).1 * (δ (σg i)).1⁻¹
    have h1 : (σ * rho10 i) * g.1 = ((δ i).1 * (γg (τ i)).1) * rho10 (σg (τ i)) := by
      rw [hτ i, mul_assoc, hstepg (τ i), ← mul_assoc]
    have h2 : (σ * rho10 i) * g.1 =
        ((σ * (γg i).1 * σ⁻¹) * (δ (σg i)).1) * rho10 (τ (σg i)) := by
      calc (σ * rho10 i) * g.1 = σ * (rho10 i * g.1) := by rw [mul_assoc]
        _ = (σ * (γg i).1 * σ⁻¹) * (σ * rho10 (σg i)) := by rw [hstepg i]; simp [mul_assoc]
        _ = _ := by rw [hτ (σg i), ← mul_assoc]
    obtain ⟨k, _, hk⟩ := rho10_coset_unique
      ⟨(σ * rho10 i) * g.1, mul_mem (mul_mem hσ0 (rho10_mem_gamma0 i)) g.2⟩
    have heq_idx : σg (τ i) = τ (σg i) :=
      (hk _ (by
          dsimp only; rw [h1, mul_inv_cancel_right]
          exact mul_mem (δ i).2 (γg (τ i)).2)).trans
      (hk _ (by dsimp only; rw [h2, mul_inv_cancel_right]
                exact mul_mem (gamma1_normal_in_gamma0 (γg i).2 hσ0) (δ (σg i)).2)).symm
    have h12 := h1.symm.trans h2
    rw [heq_idx] at h12
    have h12' := mul_right_cancel h12
    calc σ * (γg i).1 * σ⁻¹ = (σ * (γg i).1 * σ⁻¹) * (δ (σg i)).1 * (δ (σg i)).1⁻¹ :=
        (mul_inv_cancel_right _ _).symm
      _ = (δ i).1 * (γg (τ i)).1 * (δ (σg i)).1⁻¹ := by rw [← h12'])
  simp_rw [hrel, φ.map_mul', hom3_inv]
  have hsp : ∀ i : Fin 10,
      φ.toFun (δ i) + φ.toFun (γg (τ i)) + -φ.toFun (δ (σg i)) =
      φ.toFun (γg (τ i)) + (φ.toFun (δ i) - φ.toFun (δ (σg i))) := fun _ => by ring
  simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hτbij.sum_comp (fun j => φ.toFun (γg j)),
    hσgbij.sum_comp (fun j => φ.toFun (δ j)), sub_self, add_zero]

private def beta0 (q : ℕ) (j : Fin (q + 1)) : Matrix (Fin 2) (Fin 2) ℤ :=
  if j.1 < q then Matrix.of ![![(1 : ℤ), (j.1 : ℤ)], ![0, (q : ℤ)]]
  else Matrix.of ![![(q : ℤ), 0], ![0, 1]]

private lemma beta0_step {q : ℕ} (hq : q.Prime) (hcq : q.Coprime 11)
    (g : CongruenceSubgroup.Gamma0 11) :
    ∃ (σ : Fin (q + 1) → Fin (q + 1)) (γ : Fin (q + 1) → CongruenceSubgroup.Gamma0 11),
      Function.Bijective σ ∧ ∀ j, beta0 q j * g.1.1 = (γ j).1.1 * beta0 q (σ j) := by
  have hcq1 : q.Coprime (11 * 1) := by simpa using hcq
  let σq := Classical.choose (bezout_sl2 (11 * 1) q hcq1)
  obtain ⟨hσc, _⟩ := Classical.choose_spec (bezout_sl2 (11 * 1) q hcq1)
  have hσ0 : σq ∈ CongruenceSubgroup.Gamma0 11 :=
    mem_gamma0_iff.mpr ⟨1, by simpa using hσc⟩
  have hrel : ∀ j : Fin (q + 1),
      beta0 q j = (if j.1 < q then (1 : SL2Z) else σq⁻¹).1 * betaPrime 1 q hcq1 j := fun j => by
    by_cases hj : j.1 < q
    · simp [beta0, betaPrime, hj]
    · simp only [beta0, betaPrime, hj, ↓reduceIte]
      change _ = σq⁻¹.1 * (σq.1 * _)
      rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  have hex : ∀ j : Fin (q + 1), ∃ j' : Fin (q + 1),
      ∃ γ : CongruenceSubgroup.Gamma0 11, beta0 q j * g.1.1 = γ.1.1 * beta0 q j' := fun j => by
    let M := beta0 q j * g.1.1
    have hMdet : M.det = (q : ℤ) := by
      by_cases hj : j.1 < q <;> simp only [M, beta0, hj, ↓reduceIte, Matrix.det_mul,
          Matrix.det_fin_two_of, g.1.2, mul_one, one_mul, mul_zero, sub_zero]
    have hMc11 : (11 : ℤ) ∣ M 1 0 := by
      have hgc := mem_gamma0_iff.mp g.2
      by_cases hj : j.1 < q <;>
        simp only [M, beta0, hj, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, one_mul,
            zero_add]
      · exact dvd_mul_of_dvd_right hgc _
      · exact hgc
    have hMc : (11 * 1 : ℤ) ∣ M 1 0 := by simpa using hMc11
    have h0ne : (M 0 0 : ZMod 11) ≠ 0 := fun h0 => by
      have hd : (M.det : ZMod 11) = (q : ZMod 11) := by rw [hMdet]; simp
      rw [Matrix.det_fin_two] at hd; push_cast at hd
      rw [h0, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr hMc11, zero_mul, mul_zero,
          sub_zero] at hd
      have h11q : 11 ∣ q := (ZMod.natCast_eq_zero_iff q 11).mp hd.symm
      exact (by norm_num : ¬ (11 ∣ 1)) (hcq ▸ Nat.dvd_gcd h11q (dvd_refl 11))
    let u : (ZMod 11)ˣ := (Units.mk0 (M 0 0 : ZMod 11) h0ne)⁻¹
    obtain ⟨j', M', hM', hMM'⟩ := prime_right_factor (Or.inl rfl) hq hcq1 u
      (n := 1) ⟨by simpa using hMdet, hMc, by simp [u]⟩
    let M's : SL2Z := ⟨M', by simpa using hM'.1⟩
    let γ0 : SL2Z := M's * (if j'.1 < q then 1 else σq)
    have hγ0 : γ0 ∈ CongruenceSubgroup.Gamma0 11 :=
      mul_mem (mem_gamma0_iff.mpr (by simpa using hM'.2.1))
        (by by_cases hj' : j'.1 < q <;> simp [hj', hσ0])
    refine ⟨j', ⟨γ0, hγ0⟩, ?_⟩
    change M = γ0.1 * beta0 q j'
    rw [hMM', hrel j']
    by_cases hj' : j'.1 < q
    · have hγ1 : γ0 = M's := by dsimp only [γ0]; rw [if_pos hj', mul_one]
      have hif : (if j'.1 < q then (1 : SL2Z) else σq⁻¹).1 = 1 := by rw [if_pos hj']; rfl
      rw [hγ1, hif, Matrix.one_mul]
    · simp only [γ0, hj', ↓reduceIte]
      change M' * _ = M' * σq.1 * (σq⁻¹.1 * _)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc σq.1, ← Matrix.SpecialLinearGroup.coe_mul,
        mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  choose σ γ hstep using hex
  refine ⟨σ, γ, Finite.injective_iff_bijective.mp (fun j₁ j₂ he => ?_), hstep⟩
  have hb : ∀ j, (γ j).1⁻¹.1 * beta0 q j = beta0 q (σ j) * g.1⁻¹.1 := fun j => by
    calc (γ j).1⁻¹.1 * beta0 q j
        = (γ j).1⁻¹.1 * (beta0 q j * g.1.1) * g.1⁻¹.1 := by
          simp only [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
            mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
      _ = beta0 q (σ j) * g.1⁻¹.1 := by
          rw [hstep j, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
            inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  have h12 := (hb j₁).trans (he ▸ (hb j₂).symm)
  rw [hrel j₁, hrel j₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h12
  have hAd : ¬ ((q : ℤ) ∣
      ((γ j₁).1⁻¹.1 * (if j₁.1 < q then (1 : SL2Z) else σq⁻¹).1).det) := by
    have hd1 : ((γ j₁).1⁻¹.1 * (if j₁.1 < q then (1 : SL2Z) else σq⁻¹).1).det = 1 := by
      by_cases hj : j₁.1 < q <;> simp [hj, sl2_adj_det]
    rw [hd1]; exact_mod_cast hq.not_dvd_one
  exact (prime_right_unique hq hcq1 hAd h12).1

private lemma beta0_step_unique {q : ℕ} (hq : q.Prime) (hcq : q.Coprime 11)
    (g : CongruenceSubgroup.Gamma0 11)
    {σ₁ σ₂ : Fin (q + 1) → Fin (q + 1)}
    {γ₁ γ₂ : Fin (q + 1) → CongruenceSubgroup.Gamma0 11}
    (h₁ : ∀ j, beta0 q j * g.1.1 = (γ₁ j).1.1 * beta0 q (σ₁ j))
    (h₂ : ∀ j, beta0 q j * g.1.1 = (γ₂ j).1.1 * beta0 q (σ₂ j)) :
    σ₁ = σ₂ ∧ γ₁ = γ₂ := by
  have hcq1 : q.Coprime (11 * 1) := by simpa using hcq
  let σq := Classical.choose (bezout_sl2 (11 * 1) q hcq1)
  have hrel : ∀ j : Fin (q + 1),
      beta0 q j = (if j.1 < q then (1 : SL2Z) else σq⁻¹).1 * betaPrime 1 q hcq1 j := fun j => by
    by_cases hj : j.1 < q
    · simp [beta0, betaPrime, hj]
    · simp only [beta0, betaPrime, hj, ↓reduceIte]
      change _ = σq⁻¹.1 * (σq.1 * _)
      rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  have hpair : ∀ j, σ₁ j = σ₂ j ∧ γ₁ j = γ₂ j := fun j => by
    have heq := (h₁ j).symm.trans (h₂ j)
    rw [hrel (σ₁ j), hrel (σ₂ j), ← Matrix.mul_assoc, ← Matrix.mul_assoc] at heq
    have hAd : ¬ ((q : ℤ) ∣
        ((γ₁ j).1.1 * (if (σ₁ j).1 < q then (1 : SL2Z) else σq⁻¹).1).det) := by
      have hd1 : ((γ₁ j).1.1 * (if (σ₁ j).1 < q then (1 : SL2Z) else σq⁻¹).1).det = 1 := by
        by_cases hj : (σ₁ j).1 < q <;> simp [hj, (γ₁ j).1.2, sl2_adj_det]
      rw [hd1]; exact_mod_cast hq.not_dvd_one
    obtain ⟨hσj, hAj⟩ := prime_right_unique hq hcq1 hAd heq
    rw [hσj] at hAj
    exact ⟨hσj, Subtype.ext (Subtype.ext (cancel_right_of_det_ne_zero
      (by by_cases hj : (σ₂ j).1 < q <;> simp [hj, sl2_adj_det]) hAj))⟩
  exact ⟨funext (fun j => (hpair j).1), funext (fun j => (hpair j).2)⟩

private noncomputable def heckeT0 (q : ℕ) (hq : q.Prime) (hcq : q.Coprime 11)
    (ψ : Hom3 (CongruenceSubgroup.Gamma0 11)) :
    Hom3 (CongruenceSubgroup.Gamma0 11) where
  toFun g := ∑ j : Fin (q + 1),
    ψ.toFun (Classical.choose (Classical.choose_spec (beta0_step hq hcq g)) j)
  map_mul' g h := by
    let σg := Classical.choose (beta0_step hq hcq g)
    let hg := Classical.choose_spec (beta0_step hq hcq g)
    let γg := Classical.choose hg
    obtain ⟨hbijg, hstepg⟩ := Classical.choose_spec hg
    let σh := Classical.choose (beta0_step hq hcq h)
    let hh := Classical.choose_spec (beta0_step hq hcq h)
    let γh := Classical.choose hh
    obtain ⟨_, hsteph⟩ := Classical.choose_spec hh
    let hgh := Classical.choose_spec (beta0_step hq hcq (g * h))
    let γgh := Classical.choose hgh
    obtain ⟨_, hstepgh⟩ := Classical.choose_spec hgh
    have hcomp : ∀ j, beta0 q j * (g * h).1.1 =
        (γg j * γh (σg j)).1.1 * beta0 q (σh (σg j)) := fun j => by
      change beta0 q j * (g.1.1 * h.1.1) =
        ((γg j).1.1 * (γh (σg j)).1.1) * beta0 q (σh (σg j))
      rw [← Matrix.mul_assoc, hstepg j, Matrix.mul_assoc, hsteph (σg j), ← Matrix.mul_assoc]
    obtain ⟨_, hγeq⟩ := beta0_step_unique hq hcq (g * h) hstepgh hcomp
    change ∑ j, ψ.toFun (γgh j) = (∑ j, ψ.toFun (γg j)) + ∑ j, ψ.toFun (γh j)
    have hγi : ∀ j, γgh j = γg j * γh (σg j) := congrFun hγeq
    simp only [hγi, ψ.map_mul', Finset.sum_add_distrib]
    exact congrArg _ (hbijg.sum_comp (fun j => ψ.toFun (γh j)))

private lemma heckeT0_apply {q : ℕ} (hq : q.Prime) (hcq : q.Coprime 11)
    (ψ : Hom3 (CongruenceSubgroup.Gamma0 11)) (g : CongruenceSubgroup.Gamma0 11)
    {σ : Fin (q + 1) → Fin (q + 1)}
    {γ : Fin (q + 1) → CongruenceSubgroup.Gamma0 11}
    (h : ∀ j, beta0 q j * g.1.1 = (γ j).1.1 * beta0 q (σ j)) :
    (heckeT0 q hq hcq ψ).toFun g = ∑ j : Fin (q + 1), ψ.toFun (γ j) := by
  let hg := Classical.choose_spec (beta0_step hq hcq g)
  obtain ⟨_, hγ⟩ := beta0_step_unique hq hcq g (Classical.choose_spec hg).2 h
  change ∑ j, ψ.toFun (Classical.choose hg j) = _
  rw [hγ]

private lemma cor10_heckeT {q : ℕ} (hq : q.Prime) (hcq : q.Coprime 33)
    (y : H1 (CongruenceSubgroup.Gamma1 11) 3 4) :
    cor10 (qH1 (CongruenceSubgroup.Gamma1 11)
      (doubleCosetOp (CongruenceSubgroup.Gamma1 11)
        (CongruenceSubgroup.Gamma1 11) 3 4 ![![(1 : ℤ), 0], ![0, (q : ℤ)]] y)) =
    heckeT0 q hq (Nat.Coprime.coprime_dvd_right (by norm_num) hcq)
      (cor10 (qH1 (CongruenceSubgroup.Gamma1 11) y)) := by
  have hcq11 : q.Coprime 11 := Nat.Coprime.coprime_dvd_right (by norm_num) hcq
  have hcq1 : q.Coprime (11 * 1) := by simpa using hcq11
  have hq3 : ¬ ((3 : ℤ) ∣ (q : ℤ)) := fun h =>
    Nat.prime_three.not_dvd_one (hcq ▸ Nat.dvd_gcd (by exact_mod_cast h) (by norm_num))
  have hg1 : Gamma10 11 1 = CongruenceSubgroup.Gamma1 11 := gamma10_one_eq 11
  obtain ⟨hsq, htq0⟩ := betaPrime_transversal (Or.inl rfl) hq hcq1
  have htq : IsLeftTransversal (CongruenceSubgroup.Gamma1 11)
      (CongruenceSubgroup.Gamma1 11) ![![(1 : ℤ), 0], ![0, (q : ℤ)]]
      (betaPrime 1 q hcq1) := hg1 ▸ htq0
  set φ := qH1 (CongruenceSubgroup.Gamma1 11) y
  let A : Fin (q + 1) × Fin 10 → Matrix (Fin 2) (Fin 2) ℤ :=
    fun r => betaPrime 1 q hcq1 r.1 * (rho10 r.2).1
  let B : Fin 10 × Fin (q + 1) → Matrix (Fin 2) (Fin 2) ℤ :=
    fun p => (rho10 p.1).1 * beta0 q p.2
  let σq := Classical.choose (bezout_sl2 (11 * 1) q hcq1)
  have hrel0 : ∀ j : Fin (q + 1),
      beta0 q j = (if j.1 < q then (1 : SL2Z) else σq⁻¹).1 * betaPrime 1 q hcq1 j := fun j => by
    by_cases hj : j.1 < q
    · simp [beta0, betaPrime, hj]
    · simp only [beta0, betaPrime, hj, ↓reduceIte]
      change _ = σq⁻¹.1 * (σq.1 * _)
      rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  have hA_uniq : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = (q : ℤ) → (11 : ℤ) ∣ M 1 0 →
      ∃! r : Fin (q + 1) × Fin 10, ∃ δ : CongruenceSubgroup.Gamma1 11, M = δ.1.1 * A r := by
    intro M hdet hc
    have h0ne : (M 0 0 : ZMod 11) ≠ 0 := fun h0 => by
      have hd : (M.det : ZMod 11) = (q : ZMod 11) := by rw [hdet]; simp
      rw [Matrix.det_fin_two] at hd; push_cast at hd
      rw [h0, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr hc] at hd; simp at hd
      have h11q : 11 ∣ q := (ZMod.natCast_eq_zero_iff q 11).mp hd.symm
      exact (by norm_num : ¬ (11 ∣ 1)) (hcq11 ▸ Nat.dvd_gcd h11q (dvd_refl 11))
    let v := ((M 0 0 : ZMod 11)⁻¹).val
    have hv_pos : 0 < v := Nat.pos_of_ne_zero (fun h => inv_ne_zero h0ne (by
      rw [← ZMod.natCast_zmod_val (M 0 0 : ZMod 11)⁻¹, show (M 0 0 : ZMod 11)⁻¹.val = 0 from h,
          Nat.cast_zero]))
    have hv_lt : v < 11 := ZMod.val_lt _
    let i0 : Fin 10 := ⟨v - 1, by omega⟩
    have hi0 : ((rho10 i0).1 1 1 : ZMod 11) = (M 0 0 : ZMod 11)⁻¹ := by
      rw [rho10_entry11]; simp only [i0,
          show v - 1 + 1 = v by omega]; exact ZMod.natCast_zmod_val _
    have hMi : M * (rho10 i0)⁻¹.1 ∈ dSet (11 * 1) q 1 := by
      have hrc := mem_gamma0_iff.mp (rho10_mem_gamma0 i0)
      have hrcz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr hrc
      have hinv : (rho10 i0)⁻¹.1 = Matrix.of ![![(rho10 i0).1 1 1, -(rho10 i0).1 0 1],
          ![-(rho10 i0).1 1 0, (rho10 i0).1 0 0]] := by
        rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      exact ⟨by simp [hdet, sl2_adj_det],
        by simp only [hinv, Matrix.mul_apply, Fin.sum_univ_two, Nat.mul_one]

           exact dvd_add (dvd_mul_of_dvd_left (by simpa using hc) _) (dvd_mul_of_dvd_right (by
               simpa using dvd_neg.mpr hrc) _),
        by simp [hinv, Matrix.mul_apply, Fin.sum_univ_two, hrcz, hi0, mul_inv_cancel₀ h0ne]⟩
    obtain ⟨j0, ⟨δ0, hδ0⟩,
        hjuniq⟩ := htq.2 (M * (rho10 i0)⁻¹.1) (by rw [← hg1]; exact hsq.symm ▸ hMi)
    refine ⟨(j0, i0), ⟨δ0, by
      calc M = (M * (rho10 i0)⁻¹.1) * (rho10 i0).1 := by
            rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
              inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
        _ = δ0.1.1 * A (j0, i0) := by rw [hδ0]; simp [A, Matrix.mul_assoc]⟩, ?_⟩
    rintro ⟨j, i⟩ ⟨δ, hδ⟩
    have hi : i = i0 := by
      obtain ⟨hd0, _, _⟩ := mem_gamma1_iff.mp δ.2
      have hmemj : betaPrime 1 q hcq1 j ∈ dSet (11 * 1) q 1 := hsq ▸ htq0.1 j
      obtain ⟨_, hbc, hb0⟩ := hmemj
      have hcz1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (by simpa using hbc)
      have hcz2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr
        (mem_gamma0_iff.mp (rho10_mem_gamma0 i))
      have h00 : (M 0 0 : ZMod 11) = ((rho10 i).1 0 0 : ZMod 11) := by
        simp [hδ, A, Matrix.mul_apply, Fin.sum_univ_two, hd0, hb0, hcz1, hcz2]
      have hrd : ((rho10 i).1 0 0 : ZMod 11) * ((rho10 i).1 1 1 : ZMod 11) = 1 := by
        have hd : ((rho10 i).1.det : ZMod 11) = 1 := by rw [(rho10 i).2, Int.cast_one]
        rw [Matrix.det_fin_two] at hd; push_cast at hd; simpa [hcz2] using hd
      have hri : ((rho10 i).1 1 1 : ZMod 11) = (M 0 0 : ZMod 11)⁻¹ :=
        (inv_eq_of_mul_eq_one_right (h00 ▸ hrd)).symm
      rw [rho10_entry11] at hri
      have hvi := congrArg ZMod.val hri
      rw [ZMod.val_natCast_of_lt (by omega)] at hvi
      exact Fin.ext (by simp only [i0]; omega)
    subst hi
    exact Prod.ext (hjuniq j ⟨δ, by
      calc M * (rho10 i0)⁻¹.1
          = δ.1.1 * (betaPrime 1 q hcq1 j * ((rho10 i0).1 * (rho10 i0)⁻¹.1)) := by
            rw [hδ]; simp [A, Matrix.mul_assoc]
        _ = δ.1.1 * betaPrime 1 q hcq1 j := by
            rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
              Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]⟩) rfl
  have hB_in : ∀ p : Fin 10 × Fin (q + 1), (B p).det = (q : ℤ) ∧ (11 : ℤ) ∣ (B p) 1 0 :=
    fun p => by
      have hrc := mem_gamma0_iff.mp (rho10_mem_gamma0 p.1)
      refine ⟨by by_cases hj : p.2.1 < q <;> simp [B, beta0, hj, Matrix.det_mul,
          Matrix.det_fin_two_of, (rho10 p.1).2], ?_⟩
      by_cases hj : p.2.1 < q <;>
        simp only [B, beta0, hj, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one,
            add_zero]
      · exact hrc
      · exact dvd_mul_of_dvd_left hrc _
  have hexB : ∀ p : Fin 10 × Fin (q + 1),
      ∃ (r : Fin (q + 1) × Fin 10) (δ : CongruenceSubgroup.Gamma1 11), B p = δ.1.1 * A r :=
    fun p => let ⟨r, hr, _⟩ := hA_uniq (B p) (hB_in p).1 (hB_in p).2; ⟨r, hr⟩
  choose e δ he using hexB
  have heBij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr
      ⟨fun p₁ p₂ heq => by
    have ha : ∀ p, (δ p).1⁻¹.1 * B p = A (e p) := fun p => by
      rw [he p, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
        inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    have hrel : (δ p₁).1⁻¹.1 * B p₁ = (δ p₂).1⁻¹.1 * B p₂ :=
        (ha p₁).trans ((congrArg A heq).trans (ha p₂).symm)
    simp only [B, hrel0, ← Matrix.mul_assoc] at hrel
    have hAd : ¬ ((q : ℤ) ∣
        ((δ p₁).1⁻¹.1 * (rho10 p₁.1).1 *
          (if p₁.2.1 < q then (1 : SL2Z) else σq⁻¹).1).det) := by
      have hd1 : ((δ p₁).1⁻¹.1 * (rho10 p₁.1).1 *
          (if p₁.2.1 < q then (1 : SL2Z) else σq⁻¹).1).det = 1 := by
        by_cases hj : p₁.2.1 < q <;> simp [hj, (rho10 p₁.1).2, sl2_adj_det]
      rw [hd1]; exact_mod_cast hq.not_dvd_one
    obtain ⟨hj, hX⟩ := prime_right_unique hq hcq1 hAd hrel
    rw [hj] at hX
    have hY : (δ p₁).1⁻¹ * rho10 p₁.1 = (δ p₂).1⁻¹ * rho10 p₂.1 := Subtype.ext
      (cancel_right_of_det_ne_zero (by by_cases h : p₂.2.1 < q <;> simp [h, sl2_adj_det]) hX)
    obtain ⟨k, _, hk⟩ := rho10_coset_unique ⟨rho10 p₁.1, rho10_mem_gamma0 p₁.1⟩
    exact Prod.ext ((hk p₁.1 (by simp)).trans (hk p₂.1 (by
      have : rho10 p₁.1 * (rho10 p₂.1)⁻¹ = (δ p₁).1 * (δ p₂).1⁻¹ := by
        calc rho10 p₁.1 * (rho10 p₂.1)⁻¹
            = (δ p₁).1 * ((δ p₁).1⁻¹ * rho10 p₁.1) * (rho10 p₂.1)⁻¹ := by simp
          _ = (δ p₁).1 * (δ p₂).1⁻¹ := by rw [hY]; simp [mul_assoc]
      dsimp only; rw [this]; exact mul_mem (δ p₁).2 (inv_mem (δ p₂).2))).symm) hj,
      by simp only [Fintype.card_prod, Fintype.card_fin, mul_comm]⟩
  refine hom3_ext (fun g => ?_)
  obtain ⟨σr, γr, _, hstepr⟩ := rho10_step g
  choose σt γt _ hstept using fun h : CongruenceSubgroup.Gamma1 11 => transversal_step htq h
  obtain ⟨σb, γb, hσbbij, hstepb⟩ := beta0_step hq hcq11 g
  choose σr2 γr2 hσr2bij hstepr2 using fun h : CongruenceSubgroup.Gamma0 11 => rho10_step h
  rw [cor10_apply _ g hstepr, heckeT0_apply hq hcq11 _ g hstepb]
  have hqdet : Matrix.det (![![(1 : ℤ), 0], ![0,
      (q : ℤ)]] : Matrix (Fin 2) (Fin 2) ℤ) = (q : ℤ) := by
    change (mat2 1 0 0 (q : ℤ)).det = (q : ℤ); simp [mat2]
  have hqd0 : Matrix.det (![![(1 : ℤ), 0], ![0, (q : ℤ)]] : Matrix (Fin 2) (Fin 2) ℤ) ≠ 0 := by
    rw [hqdet]; exact Nat.cast_ne_zero.mpr hq.ne_zero
  have hqd3 : ¬ ((3 : ℤ) ∣ Matrix.det (![![(1 : ℤ), 0], ![0,
      (q : ℤ)]] : Matrix (Fin 2) (Fin 2) ℤ)) := by
    rwa [hqdet]
  simp_rw [fun i => qH1_doubleCoset_coprime hqd0 hqd3 htq y (γr i) (hstept (γr i)),
    fun j => cor10_apply φ (γb j) (hstepr2 (γb j))]
  let sA : Fin (q + 1) × Fin 10 → Fin (q + 1) × Fin 10 := fun r => (σt (γr r.2) r.1, σr r.2)
  let gA : Fin (q + 1) × Fin 10 → CongruenceSubgroup.Gamma1 11 := fun r => γt (γr r.2) r.1
  let sB : Fin 10 × Fin (q + 1) → Fin 10 × Fin (q + 1) := fun p => (σr2 (γb p.2) p.1, σb p.2)
  let gB : Fin 10 × Fin (q + 1) → CongruenceSubgroup.Gamma1 11 := fun p => γr2 (γb p.2) p.1
  have hsBbij : Function.Bijective sB := Finite.injective_iff_bijective.mp (by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have hj : j₁ = j₂ := hσbbij.1 (congrArg Prod.snd heq)
    subst hj
    exact Prod.ext ((hσr2bij (γb j₁)).1 (congrArg Prod.fst heq)) rfl)
  have hrelGB : ∀ p : Fin 10 × Fin (q + 1), gB p = δ p * gA (e p) * (δ (sB p))⁻¹ := fun p => by
    have h1 : B p * g.1.1 = (δ p * gA (e p)).1.1 * A (sA (e p)) := by
      rw [he p]; simp only [A, gA, sA, Matrix.mul_assoc]
      have hrg : (rho10 (e p).2).1 * g.1.1 = (γr (e p).2).1.1 * (rho10 (σr (e p).2)).1 :=
        congrArg Subtype.val (hstepr (e p).2)
      rw [hrg, ← Matrix.mul_assoc (betaPrime 1 q hcq1 _), hstept (γr (e p).2) (e p).1]
      simp [Matrix.mul_assoc]
    have h2 : B p * g.1.1 = (gB p * δ (sB p)).1.1 * A (e (sB p)) := by
      have hb : B p * g.1.1 = (gB p).1.1 * B (sB p) := by
        simp only [B, gB, sB, Matrix.mul_assoc, hstepb p.2]
        rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, hstepr2 (γb p.2) p.1,
          Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      rw [hb, he (sB p), ← Matrix.mul_assoc]; rfl
    obtain ⟨r0, _, hr0⟩ := hA_uniq (B p * g.1.1)
      (by rw [Matrix.det_mul, (hB_in p).1, g.1.2, mul_one])
      (by simp only [Matrix.mul_apply, Fin.sum_univ_two]
          exact dvd_add (dvd_mul_of_dvd_left (hB_in p).2 _)
            (dvd_mul_of_dvd_right (mem_gamma0_iff.mp g.2) _))
    have hreq := (hr0 _ ⟨δ p * gA (e p), h1⟩).trans (hr0 _ ⟨gB p * δ (sB p), h2⟩).symm
    have h12 := h1.symm.trans h2; rw [hreq] at h12
    have hAdet : (A (e (sB p))).det ≠ 0 := by
      simp [A, (hsq ▸ htq0.1 (e (sB p)).1).1, (rho10 _).2, hq.ne_zero]
    have hgeq : δ p * gA (e p) = gB p * δ (sB p) :=
      Subtype.ext (Subtype.ext (cancel_right_of_det_ne_zero hAdet h12))
    rw [hgeq, mul_inv_cancel_right]
  rw [Finset.sum_comm (f := fun j i => φ.toFun (γr2 (γb j) i)),
    ← Fintype.sum_prod_type (fun p : Fin 10 × Fin (q + 1) => φ.toFun (gB p))]
  simp_rw [hrelGB, φ.map_mul', hom3_inv]
  have hsp : ∀ p : Fin 10 × Fin (q + 1),
      φ.toFun (δ p) + φ.toFun (gA (e p)) + -φ.toFun (δ (sB p)) =
      φ.toFun (gA (e p)) + (φ.toFun (δ p) - φ.toFun (δ (sB p))) := fun _ => by ring
  simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [heBij.sum_comp (fun r => φ.toFun (gA r)),
    hsBbij.sum_comp (fun p => φ.toFun (δ p)), sub_self, add_zero,
    Fintype.sum_prod_type, Finset.sum_comm]

/-! #### `J`-involution on `Hom3 (Gamma0 11)` and commutation with `heckeT0` -/

private def jConjSL (g : SL2Z) : SL2Z :=
  mkSL2 (g.1 0 0) (-g.1 0 1) (-g.1 1 0) (g.1 1 1)
    (by have := g.2; rw [Matrix.det_fin_two] at this; linarith)

private def jConjG0 (g : CongruenceSubgroup.Gamma0 11) : CongruenceSubgroup.Gamma0 11 :=
  ⟨jConjSL g.1, mem_gamma0_iff.mpr (dvd_neg.mpr (mem_gamma0_iff.mp g.2))⟩

private lemma jConjG0_mul (g h : CongruenceSubgroup.Gamma0 11) :
    jConjG0 (g * h) = jConjG0 g * jConjG0 h := by
  apply Subtype.ext; apply Subtype.ext
  change (jConjSL (g.1 * h.1)).1 = (jConjSL g.1).1 * (jConjSL h.1).1
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [jConjSL, mkSL2, mat2, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring

private lemma jConjG0_invol (g : CongruenceSubgroup.Gamma0 11) :
    jConjG0 (jConjG0 g) = g := by
  apply Subtype.ext; apply Subtype.ext
  ext r s; fin_cases r <;> fin_cases s <;> simp [jConjG0, jConjSL, mkSL2, mat2]

private def jHom (ψ : Hom3 (CongruenceSubgroup.Gamma0 11)) :
    Hom3 (CongruenceSubgroup.Gamma0 11) where
  toFun g := ψ.toFun (jConjG0 g)
  map_mul' g h := by rw [jConjG0_mul, ψ.map_mul']

private lemma jHom_heckeT0 {q : ℕ} (hq : q.Prime) (hcq : q.Coprime 11)
    (ψ : Hom3 (CongruenceSubgroup.Gamma0 11)) :
    jHom (heckeT0 q hq hcq ψ) = heckeT0 q hq hcq (jHom ψ) := by
  let J : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-1, 0], ![0, 1]]
  have hJconj : ∀ g : CongruenceSubgroup.Gamma0 11, J * g.1.1 * J = (jConjG0 g).1.1 := fun g => by
    ext r s
    change ((J * g.1.1) * J) r s = (jConjSL g.1).1 r s
    fin_cases r <;> fin_cases s <;>
    · simp only [J, jConjSL, mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
      ring
  have hJsq : J * J = 1 := by ext r s; fin_cases r <;> fin_cases s <;> simp [J]
  let invJ : Fin (q + 1) → Fin (q + 1) := fun j =>
    if j.1 = 0 ∨ j.1 = q then j else ⟨q - j.1, by omega⟩
  have hinvJ : Function.Involutive invJ := fun j => by
    by_cases h : j.1 = 0 ∨ j.1 = q
    · simp only [invJ, h, ↓reduceIte]
    · have hjlt := j.2
      have h2 : ¬ (q - j.1 = 0 ∨ q - j.1 = q) := by omega
      simp only [invJ, h, h2, ↓reduceIte]; exact Fin.ext (by dsimp only; omega)
  let δJ : Fin (q + 1) → CongruenceSubgroup.Gamma0 11 := fun j =>
    if j.1 = 0 ∨ j.1 = q then 1
    else ⟨mkSL2 1 (-1) 0 1 (by norm_num), mem_gamma0_iff.mpr (by simp [mkSL2, mat2])⟩
  have hJbeta : ∀ j : Fin (q + 1),
      J * beta0 q j * J = (δJ j).1.1 * beta0 q (invJ j) := fun j => by
    by_cases h0 : j.1 = 0
    · have hjlt : j.1 < q := by have := hq.pos; have := j.2; omega
      simp only [invJ, δJ, h0, true_or, ↓reduceIte, beta0]
      ext r s; fin_cases r <;> fin_cases s <;> simp [J]
    · by_cases hq' : j.1 = q
      · have hjlt : ¬ (j.1 < q) := by omega
        simp only [invJ, δJ, hq', or_true, ↓reduceIte, beta0]
        ext r s; fin_cases r <;> fin_cases s <;> simp [J]
      · have h1 : ¬ (j.1 = 0 ∨ j.1 = q) := by omega
        have hjlt : j.1 < q := by have := hq.pos; have := j.2; omega
        have hqlt : q - j.1 < q := by omega
        simp only [invJ, δJ, h1, ↓reduceIte, beta0, hjlt, hqlt]
        ext r s; fin_cases r <;> fin_cases s <;> simp [J, mkSL2, mat2]; omega
  have hδsym : ∀ j, δJ (invJ j) = δJ j := fun j => by
    by_cases h : j.1 = 0 ∨ j.1 = q
    · simp only [invJ, δJ, h, ↓reduceIte]
    · have hjlt := j.2
      have h2 : ¬ (q - j.1 = 0 ∨ q - j.1 = q) := by omega
      simp only [invJ, δJ, h, h2, ↓reduceIte]
  refine hom3_ext (fun g => ?_)
  obtain ⟨σ, γ, hσbij, hstep⟩ := beta0_step hq hcq (jConjG0 g)
  change (heckeT0 q hq hcq ψ).toFun (jConjG0 g) = (heckeT0 q hq hcq (jHom ψ)).toFun g
  rw [heckeT0_apply hq hcq ψ (jConjG0 g) hstep]
  let σ' : Fin (q + 1) → Fin (q + 1) := fun j => invJ (σ (invJ j))
  let γ' : Fin (q + 1) → CongruenceSubgroup.Gamma0 11 := fun j =>
    jConjG0 (δJ (invJ j) * γ (invJ j) * (δJ (σ (invJ j)))⁻¹)
  have hstep' : ∀ j, beta0 q j * g.1.1 = (γ' j).1.1 * beta0 q (σ' j) := fun j => by
    have h1 : J * (beta0 q j * g.1.1) * J =
        ((δJ (invJ j)).1.1 * (γ (invJ j)).1.1 * (δJ (σ (invJ j)))⁻¹.1.1) *
          (J * beta0 q (σ' j) * J) := by
      calc J * (beta0 q j * g.1.1) * J
          = (J * beta0 q j * J) * (J * g.1.1 * J) := by
            simp only [Matrix.mul_assoc]; congr 2
            rw [← Matrix.mul_assoc J J, hJsq, Matrix.one_mul]
        _ = (δJ j).1.1 * (beta0 q (invJ j) * (jConjG0 g).1.1) := by
            rw [hJbeta j, hJconj g, Matrix.mul_assoc]
        _ = (δJ (invJ j)).1.1 * ((γ (invJ j)).1.1 * beta0 q (σ (invJ j))) := by
            rw [hδsym j, hstep (invJ j)]
        _ = _ := by
            have hb : (δJ (σ (invJ j)))⁻¹.1.1 * (J * beta0 q (σ' j) * J) =
                beta0 q (σ (invJ j)) := by
              rw [hJbeta (σ' j)]
              simp only [σ', hδsym]
              rw [hinvJ (σ (invJ j)), ← Matrix.mul_assoc,
                show (δJ (σ (invJ j)))⁻¹.1.1 = (δJ (σ (invJ j))).1⁻¹.1 from rfl,
                ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
                Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
            rw [← hb]; simp only [Matrix.mul_assoc]
    calc beta0 q j * g.1.1
        = J * (J * (beta0 q j * g.1.1) * J) * J := by
          simp only [Matrix.mul_assoc, hJsq, Matrix.mul_one]
          rw [← Matrix.mul_assoc, hJsq, Matrix.one_mul]
      _ = (J * (δJ (invJ j) * γ (invJ j) * (δJ (σ (invJ j)))⁻¹).1.1 * J) *
            beta0 q (σ' j) := by
          rw [h1]
          change J * (((δJ (invJ j)).1.1 * (γ (invJ j)).1.1 * (δJ (σ (invJ j)))⁻¹.1.1) *
              (J * beta0 q (σ' j) * J)) * J =
            (J * ((δJ (invJ j)).1.1 * (γ (invJ j)).1.1 * (δJ (σ (invJ j)))⁻¹.1.1) * J) *
              beta0 q (σ' j)
          simp only [Matrix.mul_assoc, hJsq, Matrix.mul_one]
      _ = (γ' j).1.1 * beta0 q (σ' j) := by rw [hJconj]
  rw [heckeT0_apply hq hcq (jHom ψ) g hstep']
  have hterm : ∀ j, (jHom ψ).toFun (γ' j) =
      ψ.toFun (γ (invJ j)) + (ψ.toFun (δJ (invJ j)) - ψ.toFun (δJ (σ (invJ j)))) := fun j => by
    change ψ.toFun (jConjG0 (γ' j)) = _
    simp only [γ', jConjG0_invol, ψ.map_mul', hom3_inv]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hinvJ.bijective.sum_comp (fun k => ψ.toFun (γ k)),
    hinvJ.bijective.sum_comp (fun k => ψ.toFun (δJ k)),
    show (∑ x, ψ.toFun (δJ (σ (invJ x)))) = ∑ k,
        ψ.toFun (δJ k) from (hσbij.comp hinvJ.bijective).sum_comp (fun k => ψ.toFun (δJ k)),
        sub_self, add_zero]

private def jEvenProj (ψ : Hom3 (CongruenceSubgroup.Gamma0 11)) :
    Hom3 (CongruenceSubgroup.Gamma0 11) :=
  hom3Smul 2 (ψ + jHom ψ)

private lemma jHom_jEvenProj (ψ : Hom3 (CongruenceSubgroup.Gamma0 11)) :
    jHom (jEvenProj ψ) = jEvenProj ψ :=
  hom3_ext (fun g => by
    change (2 : ZMod 3) * (ψ.toFun (jConjG0 g) + ψ.toFun (jConjG0 (jConjG0 g))) =
      (2 : ZMod 3) * (ψ.toFun g + ψ.toFun (jConjG0 g))
    rw [jConjG0_invol, add_comm])

private lemma jEvenProj_of_even {ψ : Hom3 (CongruenceSubgroup.Gamma0 11)}
    (h : jHom ψ = ψ) : jEvenProj ψ = ψ :=
  hom3_ext (fun g => by
    have hg : ψ.toFun (jConjG0 g) = ψ.toFun g := congrFun (congrArg Hom3.toFun h) g
    change (2 : ZMod 3) * (ψ.toFun g + ψ.toFun (jConjG0 g)) = ψ.toFun g
    rw [hg, show (2 : ZMod 3) * (ψ.toFun g + ψ.toFun g) = (4 : ZMod 3) * ψ.toFun g by ring]
    have h4 : (4 : ZMod 3) = 1 := rfl
    rw [h4, one_mul])

private lemma jEvenProj_heckeT0 {q : ℕ} (hq : q.Prime) (hcq : q.Coprime 11)
    (ψ : Hom3 (CongruenceSubgroup.Gamma0 11)) :
    jEvenProj (heckeT0 q hq hcq ψ) = heckeT0 q hq hcq (jEvenProj ψ) := by
  refine hom3_ext (fun g => ?_)
  obtain ⟨σ, γ, _, hstep⟩ := beta0_step hq hcq g
  have h1 : (heckeT0 q hq hcq (jEvenProj ψ)).toFun g =
      (2 : ZMod 3) * ((heckeT0 q hq hcq ψ).toFun g +
        (heckeT0 q hq hcq (jHom ψ)).toFun g) := by
    rw [heckeT0_apply hq hcq _ g hstep, heckeT0_apply hq hcq ψ g hstep,
      heckeT0_apply hq hcq (jHom ψ) g hstep]
    change ∑ j, (2 : ZMod 3) * (ψ.toFun (γ j) + (jHom ψ).toFun (γ j)) = _
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [h1, ← jHom_heckeT0 hq hcq ψ]; rfl

/-! ### Section 6: Klein ping-pong for `SL(2, ℤ)`, Schreier generators of `Γ₀(11)`, and `c₀` -/

private def matS : SL2Z := mkSL2 0 (-1) 1 0 (by norm_num)
private def matT : SL2Z := mkSL2 1 1 0 1 (by norm_num)
private def matU : SL2Z := mkSL2 0 (-1) 1 1 (by norm_num)
private def matU2 : SL2Z := matU * matU

private lemma sl2_basic_rels :
    matS * matS = -1 ∧ matU * matU2 = -1 ∧ matU2 * matU = -1 ∧
      matT = -(matS * matU) ∧ matT⁻¹ = -(matU2 * matS) ∧ matS⁻¹ = -matS := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [matS, matT, matU, matU2, mkSL2_inv, mkSL2_mul, mkSL2_neg]
    apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;> simp [mkSL2, mat2]

private inductive UExp : Type
  | one : UExp
  | two : UExp

private def uMat : UExp → SL2Z
  | .one => matU
  | .two => matU2

private inductive AltWord : Type
  | nil : AltWord
  | consS : AltWord → AltWord
  | consU : UExp → AltWord → AltWord

private def AltWord.isRed : AltWord → Prop
  | .nil => True
  | .consS .nil => True
  | .consS (.consS _) => False
  | .consS (.consU e w) => (AltWord.consU e w).isRed
  | .consU _ .nil => True
  | .consU _ (.consU _ _) => False
  | .consU _ (.consS w) => (AltWord.consS w).isRed

private def AltWord.eval : AltWord → SL2Z
  | .nil => 1
  | .consS w => matS * w.eval
  | .consU e w => uMat e * w.eval

private def AltWord.mulS : AltWord → AltWord
  | .consS w => w
  | w => .consS w

private def AltWord.mulU : UExp → AltWord → AltWord
  | .one, .consU .one w => .consU .two w
  | .one, .consU .two w => w
  | .two, .consU .one w => w
  | .two, .consU .two w => .consU .one w
  | e, w => .consU e w

private lemma mulS_spec {w : AltWord} (hw : w.isRed) :
    (w.mulS).isRed ∧ ((w.mulS).eval = matS * w.eval ∨ (w.mulS).eval = -(matS * w.eval)) := by
  obtain ⟨hS2, _, _, _, _, _⟩ := sl2_basic_rels
  cases w with
  | nil => exact ⟨trivial, Or.inl rfl⟩
  | consS w' =>
    have hw' : w'.isRed := by cases w' <;> simp [AltWord.isRed] at hw ⊢; exact hw
    refine ⟨hw', Or.inr ?_⟩
    simp only [AltWord.mulS, AltWord.eval, ← mul_assoc, hS2]
    apply Subtype.ext; simp
  | consU e w' => exact ⟨hw, Or.inl rfl⟩

private lemma mulU_spec (e : UExp) {w : AltWord} (hw : w.isRed) :
    (w.mulU e).isRed ∧
      ((w.mulU e).eval = uMat e * w.eval ∨ (w.mulU e).eval = -(uMat e * w.eval)) := by
  obtain ⟨_, hU3, hU3', _, _, _⟩ := sl2_basic_rels
  have hU4 : matU2 * matU2 = -matU := by
    change matU2 * (matU * matU) = -matU
    rw [← mul_assoc, hU3']; apply Subtype.ext; simp
  cases w with
  | nil => cases e <;> exact ⟨trivial, Or.inl rfl⟩
  | consS w' => cases e <;> exact ⟨hw, Or.inl rfl⟩
  | consU e' w' =>
    have hw' : w'.isRed := by cases w' <;> simp [AltWord.isRed] at hw ⊢; exact hw
    cases e <;> cases e'
    · exact ⟨by cases w' <;> exact hw, Or.inl (by simp [AltWord.mulU, AltWord.eval, uMat, matU2,
        mul_assoc])⟩
    · refine ⟨hw', Or.inr ?_⟩
      simp only [AltWord.mulU, AltWord.eval, uMat, ← mul_assoc, hU3]
      apply Subtype.ext; simp
    · refine ⟨hw', Or.inr ?_⟩
      simp only [AltWord.mulU, AltWord.eval, uMat, ← mul_assoc, hU3']
      apply Subtype.ext; simp
    · refine ⟨by cases w' <;> exact hw, Or.inr ?_⟩
      simp only [AltWord.mulU, AltWord.eval, uMat, ← mul_assoc, hU4]
      apply Subtype.ext; simp

private def pingAct (g : SL2Z) (v : ℤ × ℤ) : ℤ × ℤ :=
  (g.1 0 0 * v.1 + g.1 0 1 * v.2, g.1 1 0 * v.1 + g.1 1 1 * v.2)

private lemma pingAct_mul (g h : SL2Z) (v : ℤ × ℤ) :
    pingAct (g * h) v = pingAct g (pingAct h v) := by
  simp only [pingAct, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> ring

private def inPingA (v : ℤ × ℤ) : Prop := (0 < v.1 ∧ 0 < v.2) ∨ (v.1 < 0 ∧ v.2 < 0)
private def inPingB (v : ℤ × ℤ) : Prop := (0 < v.1 ∧ v.2 < 0) ∨ (v.1 < 0 ∧ 0 < v.2)
private def pingNorm (v : ℤ × ℤ) : ℤ := |v.1| + |v.2|

private def altStartVec : AltWord → ℤ × ℤ
  | .nil => (1, 1)
  | .consS .nil => (1, -1)
  | .consU _ .nil => (1, 1)
  | .consS (.consS w) => altStartVec (.consS w)
  | .consS (.consU e w) => altStartVec (.consU e w)
  | .consU _ (.consS w) => altStartVec (.consS w)
  | .consU _ (.consU e w) => altStartVec (.consU e w)

private lemma altWord_ping_pong : ∀ w : AltWord, w.isRed → w ≠ .nil →
    w.eval ≠ 1 ∧ w.eval ≠ -1 := by
  have hS : ∀ v,
      inPingB v → inPingA (pingAct matS v) ∧ pingNorm (pingAct matS v) = pingNorm v := by
    rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩) <;>
      simp only [inPingA, pingAct, pingNorm, matS, mkSL2, mat2, Matrix.of_apply,
          Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, neg_one_mul, zero_add,
        one_mul, add_zero]
    · exact ⟨Or.inl ⟨by omega, hx⟩, by
        rw [abs_of_pos (by omega), abs_of_pos hx, abs_of_neg hy]; ring⟩
    · exact ⟨Or.inr ⟨by omega, hx⟩, by
        rw [abs_of_neg (by omega), abs_of_neg hx, abs_of_pos hy]; ring⟩
  have hU : ∀ (e : UExp) (v : ℤ × ℤ), inPingA v →
      inPingB (pingAct (uMat e) v) ∧ pingNorm v < pingNorm (pingAct (uMat e) v) := by
    rintro (_ | _) ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · refine ⟨Or.inr ⟨by simp [pingAct, uMat, matU, mkSL2, mat2]; omega,
        by simp [pingAct, uMat, matU, mkSL2, mat2]; omega⟩, ?_⟩
      simp only [pingNorm, pingAct, uMat, matU, mkSL2, mat2, Matrix.of_apply,
          Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [abs_of_pos hx, abs_of_pos hy, abs_of_neg (by omega), abs_of_pos (by omega)]; omega
    · refine ⟨Or.inl ⟨by simp [pingAct, uMat, matU, mkSL2, mat2]; omega,
        by simp [pingAct, uMat, matU, mkSL2, mat2]; omega⟩, ?_⟩
      simp only [pingNorm, pingAct, uMat, matU, mkSL2, mat2, Matrix.of_apply,
          Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [abs_of_neg hx, abs_of_neg hy, abs_of_pos (by omega), abs_of_neg (by omega)]; omega
    · refine ⟨Or.inr ⟨by
        simp only [pingAct, uMat, matU2, matU, mkSL2_mul]; simp [mkSL2, mat2]; omega,
        by simp only [pingAct, uMat, matU2, matU, mkSL2_mul]; simp [mkSL2, mat2]; omega⟩, ?_⟩
      simp only [pingNorm, pingAct, uMat, matU2, matU, mkSL2_mul]
      simp only [mkSL2, mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
      rw [abs_of_pos hx, abs_of_pos hy, abs_of_neg (by omega), abs_of_pos (by omega)]; omega
    · refine ⟨Or.inl ⟨by
        simp only [pingAct, uMat, matU2, matU, mkSL2_mul]; simp [mkSL2, mat2]; omega,
        by simp only [pingAct, uMat, matU2, matU, mkSL2_mul]; simp [mkSL2, mat2]; omega⟩, ?_⟩
      simp only [pingNorm, pingAct, uMat, matU2, matU, mkSL2_mul]
      simp only [mkSL2, mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
      rw [abs_of_neg hx, abs_of_neg hy, abs_of_pos (by omega), abs_of_neg (by omega)]; omega
  -- Pick starting vector depending on last letter: (1, -1) if ends in S, (1, 1) if ends in U
  have hmain : ∀ w : AltWord, w.isRed →
      (∀ w', w = .consS w' → inPingA (pingAct w.eval (altStartVec w)) ∧
        (w' = .nil ∨ pingNorm (altStartVec w) < pingNorm (pingAct w.eval (altStartVec w)))) ∧
      (∀ e w', w = .consU e w' → inPingB (pingAct w.eval (altStartVec w)) ∧
        pingNorm (altStartVec w) < pingNorm (pingAct w.eval (altStartVec w))) := by
    intro w
    induction w with
    | nil => intro _; exact And.intro (fun _ h => by cases h) (fun _ _ h => by cases h)
    | consS w' ih =>
      intro hw
      refine And.intro (fun _ h => ?_) (fun _ _ h => by cases h)
      cases h
      cases w' with
      | nil =>
        have h1 := hS (1, -1) (Or.inl ⟨by omega, by omega⟩)
        have hev : (AltWord.consS .nil).eval = matS := mul_one matS
        exact And.intro (by simpa only [hev, altStartVec] using h1.1) (Or.inl rfl)
      | consS _ => exact False.elim hw
      | consU e w'' =>
        obtain ⟨hb, hlt⟩ := (ih hw).2 e w'' rfl
        obtain ⟨ha, heq⟩ := hS _ hb
        have hsv : altStartVec (.consS (.consU e w'')) = altStartVec (.consU e w'') := rfl
        rw [hsv, AltWord.eval, pingAct_mul]
        exact ⟨ha, Or.inr (heq ▸ hlt)⟩
    | consU e w' ih =>
      intro hw
      refine And.intro (fun _ h => by cases h) (fun _ _ h => ?_)
      cases h
      cases w' with
      | nil =>
        have h1 := hU e (1, 1) (Or.inl ⟨by omega, by omega⟩)
        have hev : (AltWord.consU e .nil).eval = uMat e := mul_one (uMat e)
        simpa only [hev, altStartVec] using h1
      | consU _ _ => exact False.elim hw
      | consS w'' =>
        obtain ⟨ha, hle⟩ := (ih hw).1 w'' rfl
        obtain ⟨hb, hlt⟩ := hU e _ ha
        have hsv : altStartVec (.consU e (.consS w'')) = altStartVec (.consS w'') := rfl
        rw [hsv, AltWord.eval, pingAct_mul]
        refine ⟨hb, ?_⟩
        rcases hle with rfl | hlt0
        · have heq := (hS (1, -1) (Or.inl ⟨by omega, by omega⟩)).2
          have hv : pingAct (AltWord.consS .nil).eval (altStartVec (.consS .nil)) =
              pingAct matS (1,
                  -1) := by rw [show (AltWord.consS .nil).eval = matS from mul_one matS]; rfl
          dsimp only [altStartVec]
          rw [← heq, ← hv]; exact hlt
        · exact lt_trans hlt0 hlt
  have hnorm_pm : ∀ v : ℤ × ℤ, pingNorm (pingAct 1 v) = pingNorm v ∧
      pingNorm (pingAct (-1) v) = pingNorm v := by
    rintro ⟨x, y⟩; simp [pingAct, pingNorm]
  intro w hw hne
  cases w with
  | nil => exact absurd rfl hne
  | consS w' =>
    obtain ⟨ha, hcase⟩ := (hmain _ hw).1 w' rfl
    rcases hcase with rfl | hlt
    · constructor <;> intro he <;> rw [he] at ha <;>
        simp [altStartVec, pingAct, inPingA] at ha
    · constructor <;> intro he <;> rw [he] at hlt
      · rw [(hnorm_pm _).1] at hlt; exact lt_irrefl _ hlt
      · rw [(hnorm_pm _).2] at hlt; exact lt_irrefl _ hlt
  | consU e w' =>
    obtain ⟨_, hlt⟩ := (hmain _ hw).2 e w' rfl
    constructor <;> intro he <;> rw [he] at hlt
    · rw [(hnorm_pm _).1] at hlt; exact lt_irrefl _ hlt
    · rw [(hnorm_pm _).2] at hlt; exact lt_irrefl _ hlt

private lemma altWord_unique : ∀ {w₁ w₂ : AltWord}, w₁.isRed → w₂.isRed →
    (w₁.eval = w₂.eval ∨ w₁.eval = -w₂.eval) → w₁ = w₂ := by
  have hneg_mul : ∀ a b : SL2Z, a * (-b) = -(a * b) := fun a b => Subtype.ext (by simp)
  have hneg_neg : ∀ a : SL2Z, -(-a) = a := fun a => Subtype.ext (by simp)
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ _ hw₂ h
    by_contra hne
    obtain ⟨h1, h2⟩ := altWord_ping_pong w₂ hw₂ (Ne.symm hne)
    rcases h with h | h
    · exact h1 h.symm
    · exact h2 (by have := congrArg (-·) h; rw [hneg_neg] at this; exact this.symm)
  | consS w₁' ih =>
    intro w₂ hw₁ hw₂ h
    obtain ⟨hS2, _, _, _, _, _⟩ := sl2_basic_rels
    have hw₁' : w₁'.isRed := by cases w₁' <;> simp [AltWord.isRed] at hw₁ ⊢; exact hw₁
    obtain ⟨hred2, hev2⟩ := mulS_spec hw₂
    have heq' : w₁'.eval = (w₂.mulS).eval ∨ w₁'.eval = -(w₂.mulS).eval := by
      have hlhs : matS * (AltWord.consS w₁').eval = -w₁'.eval := by
        simp only [AltWord.eval, ← mul_assoc, hS2]; exact Subtype.ext (by simp)
      rcases h with h | h <;> rcases hev2 with h2 | h2
      · right; have h0 := congrArg (matS * ·) h; rw [hlhs, ← h2] at h0; exact sl2_neg_eq_iff.mp h0
      · left; have h0 := congrArg (matS * ·) h; rw [hlhs] at h0; rw [h2, ← h0, sl2_neg_neg]
      · left; have h0 := congrArg (matS * ·) h; rw [hlhs, hneg_mul, ← h2] at h0
        simpa [sl2_neg_neg] using congrArg (-·) h0
      · right; have h0 := congrArg (matS * ·) h; rw [hlhs, hneg_mul] at h0
        have h0' : w₁'.eval = matS * w₂.eval :=
            by simpa only [sl2_neg_neg] using congrArg Neg.neg h0
        exact h0'.trans (sl2_neg_eq_iff.mp h2.symm)
    have hsub := ih hw₁' hred2 heq'
    cases w₂ with
    | nil => simp only [AltWord.mulS] at hsub; exact False.elim (by rw [hsub] at hw₁; exact hw₁)
    | consS w₂' => simp only [AltWord.mulS] at hsub; rw [hsub]
    | consU _ _ =>
      simp only [AltWord.mulS] at hsub
      exact False.elim (by rw [hsub] at hw₁; exact hw₁)
  | consU e w₁' ih =>
    intro w₂ hw₁ hw₂ h
    obtain ⟨_, hU3, hU3', _, _, _⟩ := sl2_basic_rels
    have hw₁' : w₁'.isRed := by cases w₁' <;> simp [AltWord.isRed] at hw₁ ⊢; exact hw₁
    let eInv : UExp := match e with | .one => .two | .two => .one
    have heInv : uMat eInv * uMat e = -1 := by
      cases e <;> simp [eInv, uMat, hU3, hU3']
    obtain ⟨hred2, hev2⟩ := mulU_spec eInv hw₂
    have heq' : w₁'.eval = (w₂.mulU eInv).eval ∨ w₁'.eval = -(w₂.mulU eInv).eval := by
      have hlhs : uMat eInv * (AltWord.consU e w₁').eval = -w₁'.eval := by
        simp only [AltWord.eval, ← mul_assoc, heInv]; exact Subtype.ext (by simp)
      rcases h with h | h <;> rcases hev2 with h2 | h2
      · right; have h0 := congrArg (uMat eInv * ·) h; rw [hlhs,
          ← h2] at h0; exact sl2_neg_eq_iff.mp h0
      · left; have h0 := congrArg (uMat eInv * ·) h; rw [hlhs] at h0; rw [h2, ← h0, sl2_neg_neg]
      · left; have h0 := congrArg (uMat eInv * ·) h; rw [hlhs, hneg_mul, ← h2] at h0
        simpa [sl2_neg_neg] using congrArg (-·) h0
      · right; have h0 := congrArg (uMat eInv * ·) h; rw [hlhs, hneg_mul] at h0
        have h0' : w₁'.eval = uMat eInv * w₂.eval := by
          simpa only [sl2_neg_neg] using congrArg Neg.neg h0
        exact h0'.trans (sl2_neg_eq_iff.mp h2.symm)
    have hsub := ih hw₁' hred2 heq'
    cases e <;> cases w₂
    · simp only [eInv, AltWord.mulU] at hsub; rw [hsub] at hw₁; exact False.elim hw₁
    · simp only [eInv, AltWord.mulU] at hsub; rw [hsub] at hw₁; exact False.elim hw₁
    · rename_i e₂ w₂'; cases e₂
      · simp only [eInv, AltWord.mulU] at hsub; rw [hsub]
      · simp only [eInv, AltWord.mulU] at hsub; rw [hsub] at hw₁; exact False.elim hw₁
    · simp only [eInv, AltWord.mulU] at hsub; rw [hsub] at hw₁; exact False.elim hw₁
    · simp only [eInv, AltWord.mulU] at hsub; rw [hsub] at hw₁; exact False.elim hw₁
    · rename_i e₂ w₂'; cases e₂
      · simp only [eInv, AltWord.mulU] at hsub; rw [hsub] at hw₁; exact False.elim hw₁
      · simp only [eInv, AltWord.mulU] at hsub; rw [hsub]

private lemma sl2_gen_and_word (g : SL2Z) :
    g ∈ Subgroup.closure ({matS, matT} : Set SL2Z) ∧
      ∃ w : AltWord, w.isRed ∧ (g = w.eval ∨ g = -w.eval) := by
  let H := Subgroup.closure ({matS, matT} : Set SL2Z)
  have hSm : matS ∈ H := Subgroup.subset_closure (Or.inl rfl)
  have hTm : matT ∈ H := Subgroup.subset_closure (Or.inr rfl)
  obtain ⟨hS2, _, _, hTrel, hTirel, hSirel⟩ := sl2_basic_rels
  have hneg1 : (-1 : SL2Z) ∈ H := hS2 ▸ mul_mem hSm hSm
  have hpm_mul : ∀ (x y : SL2Z),
      (∃ w : AltWord, w.isRed ∧ (y = w.eval ∨ y = -w.eval)) →
      (x = matS ∨ x = matT ∨ x = matT⁻¹) →
      ∃ w : AltWord, w.isRed ∧ (x * y = w.eval ∨ x * y = -w.eval) := by
    have hstepS : ∀ y, (∃ w : AltWord, w.isRed ∧ (y = w.eval ∨ y = -w.eval)) →
        ∃ w : AltWord, w.isRed ∧ (matS * y = w.eval ∨ matS * y = -w.eval) := by
      rintro y ⟨w, hw, hy⟩
      obtain ⟨hr, hev⟩ := mulS_spec hw
      refine ⟨w.mulS, hr, ?_⟩
      rcases hy with rfl | rfl <;> rcases hev with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Subtype.ext (by simpa using congrArg (fun z : SL2Z => -z.1) h.symm))
      · exact Or.inr (Subtype.ext (by rw [h]; simp))
      · exact Or.inl (by rw [sl2_mul_neg, ← h])
    have hstepU : ∀ (e : UExp) y, (∃ w : AltWord, w.isRed ∧ (y = w.eval ∨ y = -w.eval)) →
        ∃ w : AltWord, w.isRed ∧ (uMat e * y = w.eval ∨ uMat e * y = -w.eval) := by
      rintro e y ⟨w, hw, hy⟩
      obtain ⟨hr, hev⟩ := mulU_spec e hw
      refine ⟨w.mulU e, hr, ?_⟩
      rcases hy with rfl | rfl <;> rcases hev with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Subtype.ext (by simpa using congrArg (fun z : SL2Z => -z.1) h.symm))
      · exact Or.inr (Subtype.ext (by rw [h]; simp))
      · exact Or.inl (by rw [sl2_mul_neg, ← h])
    have hneg : ∀ y, (∃ w : AltWord, w.isRed ∧ (y = w.eval ∨ y = -w.eval)) →
        ∃ w : AltWord, w.isRed ∧ (-y = w.eval ∨ -y = -w.eval) := by
      rintro y ⟨w, hw, rfl | rfl⟩
      · exact ⟨w, hw, Or.inr rfl⟩
      · exact ⟨w, hw, Or.inl (Subtype.ext (by simp))⟩
    intro x y hy hx
    rcases hx with rfl | rfl | rfl
    · exact hstepS y hy
    · have : matT * y = -(matS * (uMat .one * y)) :=
        Subtype.ext (by rw [hTrel]; simp [uMat, Matrix.mul_assoc])
      rw [this]; exact hneg _ (hstepS _ (hstepU .one y hy))
    · have : matT⁻¹ * y = -(uMat .two * (matS * y)) :=
        Subtype.ext (by rw [hTirel]; simp [uMat, Matrix.mul_assoc])
      rw [this]; exact hneg _ (hstepU .two _ (hstepS y hy))
  have hTpow : ∀ (k : ℤ) (y : SL2Z),
      y ∈ H ∧ (∃ w : AltWord, w.isRed ∧ (y = w.eval ∨ y = -w.eval)) →
      matT ^ k * y ∈ H ∧ (∃ w : AltWord, w.isRed ∧
        (matT ^ k * y = w.eval ∨ matT ^ k * y = -w.eval)) := by
    have hnat : ∀ (n : ℕ) (y : SL2Z),
        y ∈ H ∧ (∃ w : AltWord, w.isRed ∧ (y = w.eval ∨ y = -w.eval)) →
        (matT ^ n * y ∈ H ∧ (∃ w : AltWord, w.isRed ∧
          (matT ^ n * y = w.eval ∨ matT ^ n * y = -w.eval))) ∧
        ((matT⁻¹) ^ n * y ∈ H ∧ (∃ w : AltWord, w.isRed ∧
          ((matT⁻¹) ^ n * y = w.eval ∨ (matT⁻¹) ^ n * y = -w.eval))) := by
      intro n
      induction n with
      | zero => intro y hy; simp only [pow_zero, one_mul]; exact ⟨hy, hy⟩
      | succ n ih =>
        intro y hy
        obtain ⟨⟨h1, hw1⟩, ⟨h2, hw2⟩⟩ := ih y hy
        rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
        exact ⟨⟨mul_mem hTm h1, hpm_mul matT _ hw1 (Or.inr (Or.inl rfl))⟩,
          ⟨mul_mem (inv_mem hTm) h2, hpm_mul matT⁻¹ _ hw2 (Or.inr (Or.inr rfl))⟩⟩
    intro k y hy
    cases k with
    | ofNat n => simpa using (hnat n y hy).1
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow]; exact (hnat (n + 1) y hy).2
  have hTpow_mat : ∀ k : ℤ, (matT ^ k).1 = mat2 1 k 0 1 := by
    have hnat : ∀ n : ℕ, (matT ^ n).1 = mat2 1 (n : ℤ) 0 1 := by
      intro n; induction n with
      | zero => ext r s; fin_cases r <;> fin_cases s <;> simp [mat2]
      | succ n ih =>
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
        ext r s; fin_cases r <;> fin_cases s <;>
          simp [matT, mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two]; ring
    intro k
    cases k with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      rw [zpow_negSucc, Matrix.SpecialLinearGroup.coe_inv, hnat (n + 1), Matrix.adjugate_fin_two]
      ext r s; fin_cases r <;> fin_cases s <;> simp [mat2]; omega
  -- Strong induction on (g.1 1 0).natAbs
  suffices hall : ∀ m : ℕ, ∀ g : SL2Z, (g.1 1 0).natAbs = m →
      g ∈ H ∧ ∃ w : AltWord, w.isRed ∧ (g = w.eval ∨ g = -w.eval) from hall _ g rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro g hm
    by_cases hc0 : g.1 1 0 = 0
    · have hdet : g.1 0 0 * g.1 1 1 = 1 := by
        have := g.2; rw [Matrix.det_fin_two, hc0] at this; linarith
      have ha : g.1 0 0 = 1 ∨ g.1 0 0 = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hdet
      rcases ha with ha | ha
      · have hd : g.1 1 1 = 1 := by rw [ha] at hdet; linarith
        have hgeq : g = matT ^ (g.1 0 1) * 1 := by
          rw [mul_one]; apply Subtype.ext; rw [hTpow_mat]
          ext r s; fin_cases r <;> fin_cases s <;> simp [mat2, ha, hc0, hd]
        rw [hgeq]
        exact hTpow (g.1 0 1) 1 ⟨one_mem H, ⟨.nil, trivial, Or.inl rfl⟩⟩
      · have hd : g.1 1 1 = -1 := by rw [ha] at hdet; linarith
        have hgeq : g = matT ^ (-g.1 0 1) * (-1) := by
          apply Subtype.ext
          change g.1 = (matT ^ (-g.1 0 1)).1 * (-1)
          rw [hTpow_mat]
          ext r s; fin_cases r <;> fin_cases s <;> simp [mat2, ha, hc0, hd]
        rw [hgeq]
        exact hTpow (-g.1 0 1) (-1) ⟨hneg1, ⟨.nil, trivial, Or.inr rfl⟩⟩
    · let q : ℤ := g.1 0 0 / g.1 1 0
      let g' : SL2Z := matS⁻¹ * (matT ^ (-q) * g)
      have hg'10 : g'.1 1 0 = -(g.1 0 0 % g.1 1 0) := by
        have hs : matS⁻¹.1 = mat2 0 1 (-1) 0 := by
          rw [hSirel]; simp only [matS,
              mkSL2_neg]; ext r s; fin_cases r <;> fin_cases s <;> simp [mkSL2, mat2]
        change (matS⁻¹.1 * ((matT ^ (-q)).1 * g.1)) 1 0 = _
        rw [hs, hTpow_mat]
        simp only [mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hdiv := Int.mul_ediv_add_emod (g.1 0 0) (g.1 1 0)
        simp only [q]; linarith
      have hlt : (g'.1 1 0).natAbs < m := by
        rw [← hm, hg'10, Int.natAbs_neg]
        have h1 : 0 ≤ g.1 0 0 % g.1 1 0 := Int.emod_nonneg _ hc0
        have h2 : g.1 0 0 % g.1 1 0 < |g.1 1 0| := Int.emod_lt_abs _ hc0
        have h3 : ((g.1 0 0 % g.1 1 0).natAbs : ℤ) < ((g.1 1 0).natAbs : ℤ) := by
          rw [Int.natAbs_of_nonneg h1, Int.natCast_natAbs]; exact h2
        exact_mod_cast h3
      obtain ⟨hg'H, hg'W⟩ := ih _ hlt g' rfl
      have hgeq : g = matT ^ q * (matS * g') := by
        simp [g', ← mul_assoc]
      rw [hgeq]
      exact hTpow q (matS * g')
        ⟨mul_mem hSm hg'H, hpm_mul matS g' hg'W (Or.inl rfl)⟩

/-! #### Right action of `SL(2, ℤ)` on `ℙ¹(𝔽₁₁) = Fin 12` and explicit cocycle `c₀` -/

private def p1Act (x : Fin 12) (g : SL2Z) : Fin 12 :=
  let u : ZMod 11 := if x.1 = 11 then 0 else 1
  let v : ZMod 11 := if x.1 = 11 then 1 else (x.1 : ZMod 11)
  let u' : ZMod 11 := u * (g.1 0 0 : ZMod 11) + v * (g.1 1 0 : ZMod 11)
  let v' : ZMod 11 := u * (g.1 0 1 : ZMod 11) + v * (g.1 1 1 : ZMod 11)
  if u' = 0 then ⟨11, by norm_num⟩
  else ⟨(v' * u'⁻¹).val, lt_trans (ZMod.val_lt _) (by norm_num)⟩

private lemma p1Act_mul (x : Fin 12) (g h : SL2Z) :
    p1Act (p1Act x g) h = p1Act x (g * h) := by
  let u : ZMod 11 := if x.1 = 11 then 0 else 1
  let v : ZMod 11 := if x.1 = 11 then 1 else (x.1 : ZMod 11)
  have huv_ne : ¬ (u = 0 ∧ v = 0) := by
    by_cases hx : x.1 = 11 <;> simp [u, v, hx]
  let u1 : ZMod 11 := u * (g.1 0 0 : ZMod 11) + v * (g.1 1 0 : ZMod 11)
  let v1 : ZMod 11 := u * (g.1 0 1 : ZMod 11) + v * (g.1 1 1 : ZMod 11)
  have hv1_ne : u1 = 0 → v1 ≠ 0 := fun hu1 hv1 => by
    have hgd : (g.1 0 0 : ZMod 11) * (g.1 1 1 : ZMod 11) -
        (g.1 0 1 : ZMod 11) * (g.1 1 0 : ZMod 11) = 1 := by
      have hd : (g.1.det : ZMod 11) = 1 := by rw [g.2, Int.cast_one]
      rw [Matrix.det_fin_two] at hd; push_cast at hd; exact hd
    have hu0 : u = 0 := by
      calc u = u * ((g.1 0 0 : ZMod 11) * (g.1 1 1 : ZMod 11) -
            (g.1 0 1 : ZMod 11) * (g.1 1 0 : ZMod 11)) := by rw [hgd, mul_one]
        _ = u1 * (g.1 1 1 : ZMod 11) - v1 * (g.1 1 0 : ZMod 11) := by simp only [u1, v1]; ring
        _ = 0 := by rw [hu1, hv1]; ring
    have hv0 : v = 0 := by
      calc v = v * ((g.1 0 0 : ZMod 11) * (g.1 1 1 : ZMod 11) -
            (g.1 0 1 : ZMod 11) * (g.1 1 0 : ZMod 11)) := by rw [hgd, mul_one]
        _ = v1 * (g.1 0 0 : ZMod 11) - u1 * (g.1 0 1 : ZMod 11) := by simp only [u1, v1]; ring
        _ = 0 := by rw [hu1, hv1]; ring
    exact huv_ne ⟨hu0, hv0⟩
  have hproj : ∀ (c : ZMod 11), c ≠ 0 → ∀ (a b : ZMod 11),
      (if c * a = 0 then (⟨11, by norm_num⟩ : Fin 12)
       else ⟨((c * b) * (c * a)⁻¹).val, lt_trans (ZMod.val_lt _) (by norm_num)⟩) =
      (if a = 0 then ⟨11, by norm_num⟩
       else ⟨(b * a⁻¹).val, lt_trans (ZMod.val_lt _) (by norm_num)⟩) := by
    intro c hc a b
    by_cases ha : a = 0
    · simp [ha]
    · have hca : c * a ≠ 0 := mul_ne_zero hc ha
      simp only [hca, ha, ↓reduceIte, Fin.mk.injEq]
      congr 1
      rw [mul_inv_rev, show c * b * (a⁻¹ * c⁻¹) = (c * c⁻¹) * (b * a⁻¹) by ring,
          mul_inv_cancel₀ hc, one_mul]
  have hrhs_u : u * ((g * h).1 0 0 : ZMod 11) + v * ((g * h).1 1 0 : ZMod 11) =
      u1 * (h.1 0 0 : ZMod 11) + v1 * (h.1 1 0 : ZMod 11) := by
    simp only [u1, v1, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast; ring
  have hrhs_v : u * ((g * h).1 0 1 : ZMod 11) + v * ((g * h).1 1 1 : ZMod 11) =
      u1 * (h.1 0 1 : ZMod 11) + v1 * (h.1 1 1 : ZMod 11) := by
    simp only [u1, v1, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast; ring
  by_cases hu1 : u1 = 0
  · have hpx : p1Act x g = ⟨11, by norm_num⟩ := by
      dsimp only [p1Act]; exact if_pos hu1
    rw [hpx]
    have h1 := (hproj v1 (hv1_ne hu1) (h.1 1 0 : ZMod 11) (h.1 1 1 : ZMod 11)).symm
    have heu : u * ((g * h).1 0 0 : ZMod 11) + v * ((g * h).1 1 0 : ZMod 11) =
        v1 * (h.1 1 0 : ZMod 11) := by
      rw [hrhs_u, hu1, zero_mul, zero_add]
    have hev : u * ((g * h).1 0 1 : ZMod 11) + v * ((g * h).1 1 1 : ZMod 11) =
        v1 * (h.1 1 1 : ZMod 11) := by
      rw [hrhs_v, hu1, zero_mul, zero_add]
    dsimp only [p1Act]
    simp only [↓reduceIte, zero_mul, one_mul, zero_add]
    let mkP : ZMod 11 → ZMod 11 → Fin 12 := fun a b =>
      if a = 0 then ⟨11, by norm_num⟩ else ⟨(b * a⁻¹).val, lt_trans (ZMod.val_lt _) (by norm_num)⟩
    refine h1.trans ?_
    change mkP (v1 * (h.1 1 0 : ZMod 11)) (v1 * (h.1 1 1 : ZMod 11)) =
      mkP (u * ((g * h).1 0 0 : ZMod 11) + v * ((g * h).1 1 0 : ZMod 11))
        (u * ((g * h).1 0 1 : ZMod 11) + v * ((g * h).1 1 1 : ZMod 11))
    rw [heu, hev]
  · let mkP : ZMod 11 → ZMod 11 → Fin 12 := fun a b =>
      if a = 0 then ⟨11, by norm_num⟩ else ⟨(b * a⁻¹).val, lt_trans (ZMod.val_lt _) (by norm_num)⟩
    have hlt11 : (v1 * u1⁻¹).val ≠ 11 := ne_of_lt (ZMod.val_lt _)
    have hpx : p1Act x g = ⟨(v1 * u1⁻¹).val, lt_trans (ZMod.val_lt _) (by norm_num)⟩ := by
      dsimp only [p1Act]; exact if_neg hu1
    rw [hpx]
    have hlhs : p1Act ⟨(v1 * u1⁻¹).val, lt_trans (ZMod.val_lt _) (by norm_num)⟩ h =
        mkP ((h.1 0 0 : ZMod 11) + v1 * u1⁻¹ * (h.1 1 0 : ZMod 11))
          ((h.1 0 1 : ZMod 11) + v1 * u1⁻¹ * (h.1 1 1 : ZMod 11)) := by
      dsimp only [p1Act, mkP]
      simp only [hlt11, ↓reduceIte, ZMod.natCast_zmod_val, one_mul]
    rw [hlhs]
    have hsc : mkP (u1 * ((h.1 0 0 : ZMod 11) + v1 * u1⁻¹ * (h.1 1 0 : ZMod 11)))
        (u1 * ((h.1 0 1 : ZMod 11) + v1 * u1⁻¹ * (h.1 1 1 : ZMod 11))) =
        mkP ((h.1 0 0 : ZMod 11) + v1 * u1⁻¹ * (h.1 1 0 : ZMod 11))
          ((h.1 0 1 : ZMod 11) + v1 * u1⁻¹ * (h.1 1 1 : ZMod 11)) :=
      hproj u1 hu1 _ _
    rw [← hsc]
    have ha : u1 * ((h.1 0 0 : ZMod 11) + v1 * u1⁻¹ * (h.1 1 0 : ZMod 11)) =
        u1 * (h.1 0 0 : ZMod 11) + v1 * (h.1 1 0 : ZMod 11) := by
      rw [mul_add,
          show u1 * (v1 * u1⁻¹ * (h.1 1 0 : ZMod 11)) =
          (u1 * u1⁻¹) * (v1 * (h.1 1 0 : ZMod 11)) by ring,
        mul_inv_cancel₀ hu1, one_mul]
    have hb : u1 * ((h.1 0 1 : ZMod 11) + v1 * u1⁻¹ * (h.1 1 1 : ZMod 11)) =
        u1 * (h.1 0 1 : ZMod 11) + v1 * (h.1 1 1 : ZMod 11) := by
      rw [mul_add,
          show u1 * (v1 * u1⁻¹ * (h.1 1 1 : ZMod 11)) =
          (u1 * u1⁻¹) * (v1 * (h.1 1 1 : ZMod 11)) by ring,
        mul_inv_cancel₀ hu1, one_mul]
    change _ = mkP (u * ((g * h).1 0 0 : ZMod 11) + v * ((g * h).1 1 0 : ZMod 11))
      (u * ((g * h).1 0 1 : ZMod 11) + v * ((g * h).1 1 1 : ZMod 11))
    rw [ha, hb, hrhs_u, hrhs_v]

private lemma p1Act_neg (x : Fin 12) (g : SL2Z) : p1Act x (-g) = p1Act x g := by
  have h1 : p1Act x (-1 : SL2Z) = x := by
    dsimp only [p1Act]
    by_cases hx : x.1 = 11
    · simp only [hx, ↓reduceIte]
      exact Fin.ext (by simp [hx])
    · have hlt : x.1 < 11 := by omega
      have hne : ((-1 : ZMod 11)) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      simp only [hx, ↓reduceIte, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by norm_num : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by norm_num : (1 : Fin 2) ≠ 0),
        Int.cast_neg, Int.cast_one, Int.cast_zero, mul_neg, mul_one, mul_zero]

      have hinv : (-1 : ZMod 11)⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by norm_num)
      simp only [neg_zero, add_zero, zero_add, hne, ↓reduceIte, hinv, mul_neg, mul_one, neg_neg]
      exact Fin.ext (ZMod.val_natCast_of_lt hlt)
  have hng : -g = (-1 : SL2Z) * g := Subtype.ext (by simp)
  rw [hng, ← p1Act_mul, h1]

private lemma p1Act_gamma0 {g : SL2Z} (hg : g ∈ CongruenceSubgroup.Gamma0 11) :
    p1Act 11 g = 11 := by
  have hcz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (mem_gamma0_iff.mp hg)
  simp [p1Act, hcz]

private lemma p1Act_U_table :
    p1Act 3 matU = 8 ∧ p1Act 8 matU = 5 ∧ p1Act 5 matU = 3 ∧
    (∀ x : Fin 12, p1Act x matU = ![11, 0, 6, 8, 9, 3, 10, 4, 5, 7, 2, 1] x) ∧
    (∀ x : Fin 12, p1Act x matS = ![11, 10, 5, 7, 8, 2, 9, 3, 4, 6, 1, 0] x) := by
  have hmk : ∀ (a b k : ℕ), a < 11 → b < 11 → 0 < a → b * a = 1 + 11 * k →
      (a : ZMod 11) ≠ 0 ∧ (a : ZMod 11)⁻¹ = (b : ZMod 11) := by
    intro a b k ha _ ha0 hba
    have hne : (a : ZMod 11) ≠ 0 := fun h => by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt ha] at hv; change a = 0 at hv; omega
    have hmul : (b : ZMod 11) * (a : ZMod 11) = 1 := by
      rw [← Nat.cast_mul, hba, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
        zero_mul, add_zero, Nat.cast_one]
    exact ⟨hne, inv_eq_of_mul_eq_one_left hmul⟩
  have hred : ∀ (u v : ZMod 11) (a b k r q : ℕ)
      (_ : a < 11) (_ : b < 11) (_ : 0 < a) (hr : r < 11), b * a = 1 + 11 * k →
      u = (a : ZMod 11) → v * (b : ZMod 11) = ((r + 11 * q : ℕ) : ZMod 11) →
      (if u = 0 then (⟨11, by norm_num⟩ : Fin 12)
       else ⟨(v * u⁻¹).val, lt_trans (ZMod.val_lt _) (by norm_num)⟩) = ⟨r, by omega⟩ := by
    intro u v a b k r q ha hb ha0 hr hba hu hvb
    obtain ⟨hne, hinv⟩ := hmk a b k ha hb ha0 hba
    rw [hu, if_neg hne, hinv, hvb, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, add_zero]
    exact Fin.ext (by dsimp only; exact ZMod.val_natCast_of_lt hr)
  have h11z : (11 : ZMod 11) = 0 := ZMod.natCast_self 11
  have hU : ∀ x : Fin 12, p1Act x matU = ![11, 0, 6, 8, 9, 3, 10, 4, 5, 7, 2, 1] x := by
    intro x; dsimp only [p1Act, matU, mkSL2, mat2, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    fin_cases x
    · simp
    · exact hred _ _ 1 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num)
    · exact hred _ _ 2 6 1 6 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num)
    · exact hred _ _ 3 4 1 8 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num)
    · exact hred _ _ 4 3 1 9 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num)
    · exact hred _ _ 5 9 4 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num)
    · exact hred _ _ 6 2 1 10 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num)
    · exact hred _ _ 7 8 5 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num)
    · exact hred _ _ 8 7 5 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num)
    · exact hred _ _ 9 5 4 7 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num)
    · exact hred _ _ 10 10 9 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num)
    · exact hred _ _ 1 1 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num)
  have hS : ∀ x : Fin 12, p1Act x matS = ![11, 10, 5, 7, 8, 2, 9, 3, 4, 6, 1, 0] x := by
    intro x; dsimp only [p1Act, matS, mkSL2, mat2, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    fin_cases x
    · simp
    · exact hred _ _ 1 1 0 10 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by push_cast; linear_combination -h11z)
    · exact hred _ _ 2 6 1 5 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by push_cast; linear_combination -h11z)
    · exact hred _ _ 3 4 1 7 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by push_cast; linear_combination -h11z)
    · exact hred _ _ 4 3 1 8 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by push_cast; linear_combination -h11z)
    · exact hred _ _ 5 9 4 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by push_cast; linear_combination -h11z)
    · exact hred _ _ 6 2 1 9 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by push_cast; linear_combination -h11z)
    · exact hred _ _ 7 8 5 3 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by push_cast; linear_combination -h11z)
    · exact hred _ _ 8 7 5 4 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by push_cast; linear_combination -h11z)
    · exact hred _ _ 9 5 4 6 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by push_cast; linear_combination -h11z)
    · exact hred _ _ 10 10 9 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by push_cast; linear_combination -h11z)
    · exact hred _ _ 1 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num)
  exact ⟨hU 3, hU 8, hU 5, hU, hS⟩

private noncomputable def cU1 (x : Fin 12) : MvPolynomial (Fin 2) ℤ_[3] :=
  if x = 3 then v22
  else if x = 8 then v22
  else if x = 5 then -symAction 3 matU2.1 v22 - symAction 3 matU.1 v22
  else 0

private noncomputable def cUE : UExp → Fin 12 → MvPolynomial (Fin 2) ℤ_[3]
  | .one, x => cU1 x
  | .two, x => cU1 x + symAction 3 matU.1 (cU1 (p1Act x matU))

private lemma cU1_homog (x : Fin 12) : (cU1 x).IsHomogeneous 4 := by
  dsimp only [cU1]
  split_ifs
  · exact v22_isHomogeneous
  · exact v22_isHomogeneous
  · exact ((MvPolynomial.homogeneousSubmodule (Fin 2) ℤ_[3] 4).neg_mem
      (symAction_isHomogeneous _ v22_isHomogeneous)).sub
      (symAction_isHomogeneous _ v22_isHomogeneous)
  · exact MvPolynomial.isHomogeneous_zero _ _ _

private lemma cUE_homog (e : UExp) (x : Fin 12) : (cUE e x).IsHomogeneous 4 := by
  cases e
  · exact cU1_homog x
  · exact (cU1_homog x).add (symAction_isHomogeneous _ (cU1_homog _))

private lemma cU1_cycle (x : Fin 12) :
    cU1 x + symAction 3 matU.1 (cU1 (p1Act x matU)) +
      symAction 3 matU2.1 (cU1 (p1Act x matU2)) = 0 := by
  obtain ⟨_, hU3, hU3', _, _, _⟩ := sl2_basic_rels
  have hU4 : symAction 3 (matU2.1 * matU2.1) v22 = symAction 3 matU.1 v22 := by
    have hm : matU2.1 * matU2.1 = (-1) * matU.1 := by
      have : matU2 * (matU * matU) = -matU := by
        rw [← mul_assoc, hU3']; exact Subtype.ext (by simp)
      simpa [matU2] using congrArg Subtype.val this
    rw [hm, symAction_mul, symAction_neg_one_four (symAction_isHomogeneous _ v22_isHomogeneous)]
  have hU3v : symAction 3 (matU.1 * matU2.1) v22 = v22 := by
    rw [show matU.1 * matU2.1 = (-1 : Matrix (Fin 2) (Fin 2) ℤ) from
      congrArg Subtype.val hU3, symAction_neg_one_four v22_isHomogeneous]
  have hU3v' : symAction 3 (matU2.1 * matU.1) v22 = v22 := by
    rw [show matU2.1 * matU.1 = (-1 : Matrix (Fin 2) (Fin 2) ℤ) from
      congrArg Subtype.val hU3', symAction_neg_one_four v22_isHomogeneous]
  have hp2 : p1Act x matU2 = p1Act (p1Act x matU) matU := (p1Act_mul x matU matU).symm
  rw [hp2]
  have hUt := p1Act_U_table.2.2.2.1
  have hU2m : matU.1 * matU.1 = matU2.1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul]; rfl
  have hstep : ∀ (i j k : Fin 12), p1Act i matU = j → p1Act j matU = k →
      cU1 i + symAction 3 matU.1 (cU1 j) + symAction 3 matU2.1 (cU1 k) = 0 →
      cU1 i + symAction 3 matU.1 (cU1 (p1Act i matU)) +
        symAction 3 matU2.1 (cU1 (p1Act (p1Act i matU) matU)) = 0 :=
    fun _ _ _ h1 h2 h0 => by rwa [h1, h2]
  fin_cases x
  · exact hstep 0 11 1 (hUt 0) (hUt 11) (by simp [cU1])
  · exact hstep 1 0 11 (hUt 1) (hUt 0) (by simp [cU1])
  · exact hstep 2 6 10 (hUt 2) (hUt 6) (by simp [cU1])
  · exact hstep 3 8 5 (hUt 3) (hUt 8) (by
      dsimp only [cU1]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, map_sub, map_neg,
        ← symAction_mul, hU4, hU3v']; abel)
  · exact hstep 4 9 7 (hUt 4) (hUt 9) (by simp [cU1])
  · exact hstep 5 3 8 (hUt 5) (hUt 3) (by
      dsimp only [cU1]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; abel)
  · exact hstep 6 10 2 (hUt 6) (hUt 10) (by simp [cU1])
  · exact hstep 7 4 9 (hUt 7) (hUt 4) (by simp [cU1])
  · exact hstep 8 5 3 (hUt 8) (hUt 5) (by
      dsimp only [cU1]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, map_sub, map_neg,
        ← symAction_mul, hU2m, hU3v]; abel)
  · exact hstep 9 7 4 (hUt 9) (hUt 7) (by simp [cU1])
  · exact hstep 10 2 6 (hUt 10) (hUt 2) (by simp [cU1])
  · exact hstep 11 1 0 (hUt 11) (hUt 1) (by simp [cU1])

private lemma qMap_cUE (e : UExp) (x : Fin 12) :
    qMap (cUE e x) =
      match e with
      | .one => if x = 3 ∨ x = 8 ∨ x = 5 then 1 else 0
      | .two => if x = 3 ∨ x = 8 ∨ x = 5 then 2 else 0 := by
  have hq1 : ∀ y : Fin 12, qMap (cU1 y) = if y = 3 ∨ y = 8 ∨ y = 5 then 1 else 0 := by
    intro y
    by_cases h3 : y = 3
    · subst h3; simp [cU1, qMap_v22]
    · by_cases h8 : y = 8
      · subst h8; simp [cU1, qMap_v22]
      · by_cases h5 : y = 5
        · subst h5
          simp only [cU1, Fin.reduceEq, ↓reduceIte, qMap_sub, qMap_neg,
            qMap_symAction _ v22_isHomogeneous, matU2.2, matU.2, qMap_v22]
          rfl
        · simp [cU1, h3, h8, h5, qMap_zero]
  cases e
  · exact hq1 x
  · dsimp only [cUE]
    rw [qMap_add, qMap_symAction _ (cU1_homog _), matU.2, hq1 x, hq1 (p1Act x matU)]
    obtain ⟨h3, h8, h5, hUt, _⟩ := p1Act_U_table
    fin_cases x <;> simp [hUt] <;> rfl

private noncomputable def cocWord : AltWord → Fin 12 → MvPolynomial (Fin 2) ℤ_[3]
  | .nil, _ => 0
  | .consS w, x => symAction 3 matS.1 (cocWord w (p1Act x matS))
  | .consU e w, x => cUE e x + symAction 3 (uMat e).1 (cocWord w (p1Act x (uMat e)))

private lemma cocWord_homog : ∀ (w : AltWord) (x : Fin 12),
    (cocWord w x).IsHomogeneous 4
  | .nil, _ => MvPolynomial.isHomogeneous_zero _ _ _
  | .consS w, _ => symAction_isHomogeneous _ (cocWord_homog w _)
  | .consU e w, x => (cUE_homog e x).add (symAction_isHomogeneous _ (cocWord_homog w _))

private lemma cocWord_mulS (w : AltWord) (x : Fin 12) :
    cocWord w.mulS x = symAction 3 matS.1 (cocWord w (p1Act x matS)) := by
  obtain ⟨hS2, _, _, _, _, _⟩ := sl2_basic_rels
  cases w with
  | nil => rfl
  | consU _ _ => rfl
  | consS w' =>
    simp only [AltWord.mulS, cocWord, ← symAction_mul, p1Act_mul]
    rw [show matS.1 * matS.1 = (-1 : Matrix (Fin 2) (Fin 2) ℤ) from congrArg Subtype.val hS2,
      show matS * matS = -1 from hS2,
      show (-1 : SL2Z) = -(1 : SL2Z) from rfl, p1Act_neg,
      symAction_neg_one_four (cocWord_homog w' _)]
    have h1 : p1Act x 1 = x := by
      fin_cases x <;> simp [p1Act] <;> rfl
    rw [h1]

private lemma cocWord_mulU (e : UExp) (w : AltWord) (x : Fin 12) :
    cocWord (w.mulU e) x =
      cUE e x + symAction 3 (uMat e).1 (cocWord w (p1Act x (uMat e))) := by
  obtain ⟨_, hU3, hU3', _, _, _⟩ := sl2_basic_rels
  have h1 : ∀ y : Fin 12, p1Act y 1 = y := fun y => by
        fin_cases y <;> simp [p1Act] <;> rfl
  have hU4act : ∀ y, p1Act y (matU2 * matU2) = p1Act y matU := fun y => by
    have : matU2 * matU2 = -matU := by
      change matU2 * (matU * matU) = -matU; rw [← mul_assoc, hU3']; exact Subtype.ext (by simp)
    rw [this, p1Act_neg]
  have hU4sym : ∀ {f : MvPolynomial (Fin 2) ℤ_[3]}, f.IsHomogeneous 4 →
      symAction 3 (matU2.1 * matU2.1) f = symAction 3 matU.1 f := fun {f} hf => by
    have : matU2.1 * matU2.1 = (-1) * matU.1 := by
      have : matU2 * (matU * matU) = -matU := by
        rw [← mul_assoc, hU3']; exact Subtype.ext (by simp)
      simpa [matU2] using congrArg Subtype.val this
    rw [this, symAction_mul, symAction_neg_one_four (symAction_isHomogeneous _ hf)]
  cases w with
  | nil => cases e <;> rfl
  | consS _ => cases e <;> rfl
  | consU e' w' =>
    cases e <;> cases e'
    · simp only [AltWord.mulU, cocWord, uMat, cUE, map_add, ← symAction_mul, p1Act_mul]
      rw [show matU * matU = matU2 from rfl, show matU.1 * matU.1 = matU2.1 from rfl, add_assoc]
    · simp only [AltWord.mulU, cocWord, uMat, cUE, map_add, ← symAction_mul, p1Act_mul]
      rw [show matU * matU = matU2 from rfl, show matU.1 * matU.1 = matU2.1 from rfl,
        hU3, show (-1 : SL2Z) = -(1 : SL2Z) from rfl, p1Act_neg, h1,
        show matU.1 * matU2.1 = -1 from congrArg Subtype.val hU3,
        symAction_neg_one_four (cocWord_homog w' _), ← add_assoc, ← add_assoc,
        cU1_cycle x, zero_add]
    · simp only [AltWord.mulU, cocWord, uMat, cUE, map_add, ← symAction_mul, p1Act_mul]
      rw [hU3', show (-1 : SL2Z) = -(1 : SL2Z) from rfl, p1Act_neg, h1,
        show matU2.1 * matU.1 = -1 from congrArg Subtype.val hU3',
        symAction_neg_one_four (cocWord_homog w' _), ← add_assoc, cU1_cycle x, zero_add]
    · simp only [AltWord.mulU, cocWord, uMat, cUE, map_add, ← symAction_mul, p1Act_mul]
      rw [hU3', show (-1 : SL2Z) = -(1 : SL2Z) from rfl, p1Act_neg, h1,
        show matU2.1 * matU.1 = -1 from congrArg Subtype.val hU3',
        symAction_neg_one_four (cU1_homog _), hU4act, hU4sym (cocWord_homog w' _)]
      have hcyc := cU1_cycle x
      have hadd : cU1 x + symAction 3 matU.1 (cU1 (p1Act x matU)) +
          symAction 3 matU2.1 (cU1 (p1Act x matU2)) + cU1 x = cU1 x := by
        rw [hcyc, zero_add]
      rw [← add_assoc, ← add_assoc, hadd]

private def altMul : AltWord → AltWord → AltWord
  | .nil, w₂ => w₂
  | .consS w₁, w₂ => (altMul w₁ w₂).mulS
  | .consU e w₁, w₂ => (altMul w₁ w₂).mulU e

private lemma altMul_spec (w₁ : AltWord) {w₂ : AltWord} (hw₂ : w₂.isRed) :
    (altMul w₁ w₂).isRed ∧
      ((altMul w₁ w₂).eval = w₁.eval * w₂.eval ∨
        (altMul w₁ w₂).eval = -(w₁.eval * w₂.eval)) ∧
      (∀ x : Fin 12, cocWord (altMul w₁ w₂) x =
        cocWord w₁ x + symAction 3 w₁.eval.1 (cocWord w₂ (p1Act x w₁.eval))) := by
  induction w₁ with
  | nil =>
    refine ⟨hw₂, Or.inl (by simp [altMul, AltWord.eval]), fun x => ?_⟩
    have h1 : p1Act x 1 = x := by
            fin_cases x <;> simp [p1Act] <;> rfl
    simp [altMul, cocWord, AltWord.eval, symAction_one, h1]
  | consS w₁ ih =>
    obtain ⟨hr, hev, hcoc⟩ := ih
    obtain ⟨hr', hev'⟩ := mulS_spec hr
    refine ⟨hr', ?_, fun x => ?_⟩
    · rcases hev with h1 | h1 <;> rcases hev' with h2 | h2
      · left; simp [altMul, AltWord.eval, h2, h1, mul_assoc]
      · right; apply Subtype.ext; simp [altMul, AltWord.eval, h2, h1, Matrix.mul_assoc]
      · right; apply Subtype.ext; simp [altMul, AltWord.eval, h2, h1, Matrix.mul_assoc]
      · left; apply Subtype.ext; simp [altMul, AltWord.eval, h2, h1, Matrix.mul_assoc]
    · simp only [altMul, cocWord_mulS, hcoc, cocWord, AltWord.eval, map_add,
        ← symAction_mul, p1Act_mul, Matrix.SpecialLinearGroup.coe_mul]
  | consU e w₁ ih =>
    obtain ⟨hr, hev, hcoc⟩ := ih
    obtain ⟨hr', hev'⟩ := mulU_spec e hr
    refine ⟨hr', ?_, fun x => ?_⟩
    · rcases hev with h1 | h1 <;> rcases hev' with h2 | h2
      · left; simp [altMul, AltWord.eval, h2, h1, mul_assoc]
      · right; apply Subtype.ext; simp [altMul, AltWord.eval, h2, h1, Matrix.mul_assoc]
      · right; apply Subtype.ext; simp [altMul, AltWord.eval, h2, h1, Matrix.mul_assoc]
      · left; apply Subtype.ext; simp [altMul, AltWord.eval, h2, h1, Matrix.mul_assoc]
    · simp only [altMul, cocWord_mulU, hcoc, cocWord, AltWord.eval, map_add,
        ← symAction_mul, p1Act_mul, Matrix.SpecialLinearGroup.coe_mul, add_assoc]

private noncomputable def wordOf (g : SL2Z) : AltWord :=
  Classical.choose (sl2_gen_and_word g).2

private lemma cocSL_mul_aux (g h : SL2Z) (x : Fin 12) (w1 w2 w12 : AltWord)
    (heg : g = w1.eval ∨ g = -w1.eval)
    (hrh : w2.isRed) (heh : h = w2.eval ∨ h = -w2.eval)
    (hrgh : w12.isRed) (hegh : g * h = w12.eval ∨ g * h = -w12.eval) :
    cocWord w12 x = cocWord w1 x + symAction 3 g.1 (cocWord w2 (p1Act x g)) := by
  obtain ⟨hrm, hevm, hcocm⟩ := altMul_spec w1 hrh
  have hweq : w12 = altMul w1 w2 := by
    refine altWord_unique hrgh hrm ?_
    have hprod : w1.eval * w2.eval = g * h ∨ w1.eval * w2.eval = -(g * h) := by
      have hg' : w1.eval = g ∨ w1.eval = -g :=
        heg.imp Eq.symm (fun h0 => sl2_neg_eq_iff.mp h0.symm)
      have hh' : w2.eval = h ∨ w2.eval = -h :=
        heh.imp Eq.symm (fun h0 => sl2_neg_eq_iff.mp h0.symm)
      rcases hg' with hg | hg <;> rcases hh' with hh | hh
      · exact Or.inl (by rw [hg, hh])
      · exact Or.inr (by rw [hg, hh, sl2_mul_neg])
      · exact Or.inr (by rw [hg, hh, sl2_neg_mul])
      · exact Or.inl (by rw [hg, hh, sl2_neg_mul, sl2_mul_neg, sl2_neg_neg])
    have h1 : w12.eval = g * h ∨ w12.eval = -(g * h) :=
      hegh.imp Eq.symm (fun h0 => sl2_neg_eq_iff.mp h0.symm)
    have h2 : (altMul w1 w2).eval = g * h ∨ (altMul w1 w2).eval = -(g * h) := by
      rcases hevm with hm | hm <;> rcases hprod with hp | hp
      · exact Or.inl (hm.trans hp)
      · exact Or.inr (hm.trans hp)
      · exact Or.inr (hm.trans (congrArg Neg.neg hp))
      · exact Or.inl ((hm.trans (congrArg Neg.neg hp)).trans (sl2_neg_neg _))
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (h1.trans h2.symm)
    · exact Or.inr (h1.trans (sl2_neg_eq_iff.mpr h2).symm)
    · exact Or.inr (h1.trans (congrArg Neg.neg h2.symm))
    · exact Or.inl (h1.trans h2.symm)
  rw [hweq, hcocm x]
  refine congrArg (cocWord w1 x + ·) ?_
  rcases heg with hg | hg
  · rw [hg]
  · rw [hg, p1Act_neg]
    have hnm : (-w1.eval).1 = (-1 : Matrix (Fin 2) (Fin 2) ℤ) * w1.eval.1 := by
      rw [Matrix.SpecialLinearGroup.coe_neg, neg_one_mul]
    rw [hnm, symAction_mul,
      symAction_neg_one_four (symAction_isHomogeneous _ (cocWord_homog w2 (p1Act x w1.eval)))]

private lemma cocSL_mul (g h : SL2Z) (x : Fin 12) :
    cocWord (wordOf (g * h)) x =
      cocWord (wordOf g) x + symAction 3 g.1 (cocWord (wordOf h) (p1Act x g)) :=
  cocSL_mul_aux g h x (wordOf g) (wordOf h) (wordOf (g * h))
    (Classical.choose_spec (sl2_gen_and_word g).2).2
    (Classical.choose_spec (sl2_gen_and_word h).2).1
    (Classical.choose_spec (sl2_gen_and_word h).2).2
    (Classical.choose_spec (sl2_gen_and_word (g * h)).2).1
    (Classical.choose_spec (sl2_gen_and_word (g * h)).2).2

private noncomputable def c0G0 : Cocycles (CongruenceSubgroup.Gamma0 11) 3 4 :=
  ⟨fun g => cocWord (wordOf g.1) 11,
    fun g => cocWord_homog _ _,
    fun g h => by
      change cocWord (wordOf (g.1 * h.1)) 11 = _
      rw [cocSL_mul, p1Act_gamma0 g.2]⟩

private noncomputable def c0G1 : Cocycles (CongruenceSubgroup.Gamma1 11) 3 4 :=
  ⟨fun g => cocWord (wordOf g.1) 11,
    fun g => cocWord_homog _ _,
    fun g h => by
      change cocWord (wordOf (g.1 * h.1)) 11 = _
      rw [cocSL_mul, p1Act_gamma0 (mem_gamma0_iff.mpr (mem_gamma1_iff.mp g.2).2.2)]⟩

private noncomputable def phiPlus : Hom3 (CongruenceSubgroup.Gamma0 11) :=
  qH1 (CongruenceSubgroup.Gamma0 11) (Submodule.Quotient.mk c0G0)

private lemma qH1_c0G1 :
    qH1 (CongruenceSubgroup.Gamma1 11) (Submodule.Quotient.mk c0G1) = res10 phiPlus :=
  hom3_ext (fun _ => rfl)

/-! #### Explicit generators `g₀, g₁, g₂` of `Γ₀(11)`, evaluation of `phiPlus`, and `α₂ = 1` -/

private def g0El : CongruenceSubgroup.Gamma0 11 :=
  ⟨mkSL2 1 1 0 1 (by norm_num), mem_gamma0_iff.mpr (by simp [mkSL2, mat2])⟩

private def g1El : CongruenceSubgroup.Gamma0 11 :=
  ⟨mkSL2 (-3) (-2) 11 7 (by norm_num), mem_gamma0_iff.mpr ⟨1, by simp [mkSL2, mat2]⟩⟩

private def g2El : CongruenceSubgroup.Gamma0 11 :=
  ⟨mkSL2 (-4) (-3) 11 8 (by norm_num), mem_gamma0_iff.mpr ⟨1, by simp [mkSL2, mat2]⟩⟩

private def negEl : CongruenceSubgroup.Gamma0 11 :=
  ⟨-1, mem_gamma0_iff.mpr (by simp)⟩

private lemma phiPlus_vals :
    phiPlus.toFun g0El = 0 ∧ phiPlus.toFun g1El = 1 ∧ phiPlus.toFun g2El = 2 := by
  have hstepS : ∀ (g : SL2Z) (x : Fin 12),
      qMap (cocWord (wordOf (matS * g)) x) = qMap (cocWord (wordOf g) (p1Act x matS)) := by
    intro g x
    rw [cocSL_mul, qMap_add, qMap_symAction _ (cocWord_homog _ _), matS.2]
    have hwS : wordOf matS = .consS .nil :=
      altWord_unique (Classical.choose_spec (sl2_gen_and_word matS).2).1
        (show (AltWord.consS .nil).isRed from trivial)
        (by have hev : (AltWord.consS .nil).eval = matS := mul_one matS
            rcases (Classical.choose_spec (sl2_gen_and_word matS).2).2 with h | h
            · exact Or.inl (h.symm.trans hev.symm)
            · exact Or.inr ((sl2_neg_eq_iff.mp h.symm).trans (congrArg (-·) hev.symm)))
    simp [hwS, cocWord, qMap_zero]
  have hstepU : ∀ (e : UExp) (g : SL2Z) (x : Fin 12),
      qMap (cocWord (wordOf (uMat e * g)) x) =
        (match e with
         | .one => if x = 3 ∨ x = 8 ∨ x = 5 then (1 : ZMod 3) else 0
         | .two => if x = 3 ∨ x = 8 ∨ x = 5 then (2 : ZMod 3) else 0) +
        qMap (cocWord (wordOf g) (p1Act x (uMat e))) := by
    intro e g x
    rw [cocSL_mul, qMap_add, qMap_symAction _ (cocWord_homog _ _), (uMat e).2]
    have hwU : wordOf (uMat e) = .consU e .nil :=
      altWord_unique (Classical.choose_spec (sl2_gen_and_word (uMat e)).2).1
        (show (AltWord.consU e .nil).isRed from trivial)
        (by have hev : (AltWord.consU e .nil).eval = uMat e := mul_one (uMat e)
            rcases (Classical.choose_spec (sl2_gen_and_word (uMat e)).2).2 with h | h
            · exact Or.inl (h.symm.trans hev.symm)
            · exact Or.inr ((sl2_neg_eq_iff.mp h.symm).trans (congrArg (-·) hev.symm)))
    rw [hwU]; simp [cocWord, qMap_cUE]
  have h1 : ∀ x : Fin 12, qMap (cocWord (wordOf 1) x) = 0 := fun x => by
    have hw1 : wordOf 1 = .nil :=
      altWord_unique (Classical.choose_spec (sl2_gen_and_word 1).2).1
        (show AltWord.nil.isRed from trivial)
        (by rcases (Classical.choose_spec (sl2_gen_and_word 1).2).2 with h | h
            · exact Or.inl h.symm
            · exact Or.inr (sl2_neg_eq_iff.mp h.symm))
    simp [hw1, cocWord, qMap_zero]
  have hneg : ∀ (g : SL2Z) (x : Fin 12),
      qMap (cocWord (wordOf (-g)) x) = qMap (cocWord (wordOf g) x) := fun g x => by
    have hw : wordOf (-g) = wordOf g := by
      obtain ⟨hr1, he1⟩ := Classical.choose_spec (sl2_gen_and_word (-g)).2
      obtain ⟨hr2, he2⟩ := Classical.choose_spec (sl2_gen_and_word g).2
      refine altWord_unique hr1 hr2 ?_
      have h1' : (wordOf (-g)).eval = -g ∨ (wordOf (-g)).eval = g :=
        he1.imp Eq.symm (fun h => (sl2_neg_eq_iff.mp h.symm).trans (sl2_neg_neg g))
      have h2' : (wordOf g).eval = g ∨ (wordOf g).eval = -g :=
        he2.imp Eq.symm (fun h => sl2_neg_eq_iff.mp h.symm)
      rcases h1' with h1 | h1 <;> rcases h2' with h2 | h2
      · exact Or.inr (h1.trans (congrArg Neg.neg h2.symm))
      · exact Or.inl (h1.trans h2.symm)
      · exact Or.inl (h1.trans h2.symm)
      · exact Or.inr (h1.trans (sl2_neg_eq_iff.mpr h2).symm)
    rw [hw]
  obtain ⟨_, _, _, hUt, hSt⟩ := p1Act_U_table
  have hU2t : ∀ x : Fin 12, p1Act x (uMat .two) = p1Act (p1Act x matU) matU :=
    fun x => (p1Act_mul x matU matU).symm
  have hU1t : ∀ x : Fin 12, p1Act x (uMat .one) = p1Act x matU := fun _ => rfl
  have hg0_fac : g0El.1 = -(matS * (uMat .one * 1)) := by
    dsimp only [g0El, matS, uMat, matU]
    simp only [mul_one, mkSL2_mul, mkSL2_neg]
    apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;> simp [mkSL2, mat2]
  have hg1_fac : g1El.1 = -(uMat .one * (matS * (uMat .one * (matS * (uMat .one *
      (matS * (uMat .two * (matS * (uMat .one * (matS * (uMat .two * 1))))))))))) := by
    dsimp only [g1El, matS, uMat, matU, matU2]
    simp only [mul_one, mkSL2_mul, mkSL2_neg]
    apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;> simp [mkSL2, mat2]
  have hg2_fac : g2El.1 = -(uMat .one * (matS * (uMat .one * (matS * (uMat .two *
      (matS * (uMat .one * (matS * (uMat .one * (matS * (uMat .two * 1))))))))))) := by
    dsimp only [g2El, matS, uMat, matU, matU2]
    simp only [mul_one, mkSL2_mul, mkSL2_neg]
    apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;> simp [mkSL2, mat2]
  refine ⟨?_, ?_, ?_⟩
  · change qMap (cocWord (wordOf g0El.1) 11) = 0
    rw [hg0_fac, hneg, hstepS, hstepU, h1]
    simp [hSt]
  · change qMap (cocWord (wordOf g1El.1) 11) = 1
    rw [hg1_fac, hneg]
    simp only [hstepU, hstepS, h1, hU1t, hU2t, hUt, hSt,

      Fin.reduceEq, or_self, ↓reduceIte, zero_add, add_zero]; rfl
  · change qMap (cocWord (wordOf g2El.1) 11) = 2
    rw [hg2_fac, hneg]
    simp only [hstepU, hstepS, h1, hU1t, hU2t, hUt, hSt,

      Fin.reduceEq, or_self, ↓reduceIte, zero_add, add_zero]; rfl

private def cosetR (i : Fin 12) : SL2Z :=
  if i.1 = 11 then 1 else mkSL2 0 (-1) 1 (i.1 : ℤ) (by norm_num)

private lemma p1Act_cosetR (i : Fin 12) : p1Act 11 (cosetR i) = i := by
    fin_cases i <;> simp [cosetR, p1Act, mkSL2, mat2] <;> rfl

private lemma gamma0_generated :
    Subgroup.closure ({negEl, g0El, g1El, g2El} : Set (CongruenceSubgroup.Gamma0 11)) = ⊤ := by
  let K := Subgroup.closure ({negEl, g0El, g1El, g2El} : Set (CongruenceSubgroup.Gamma0 11))
  have hn : negEl ∈ K := Subgroup.subset_closure (Or.inl rfl)
  have h0 : g0El ∈ K := Subgroup.subset_closure (Or.inr (Or.inl rfl))
  have h1 : g1El ∈ K := Subgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl)))
  have h2 : g2El ∈ K := Subgroup.subset_closure (Or.inr (Or.inr (Or.inr rfl)))
  have hmem_of : ∀ (x : SL2Z) (k : CongruenceSubgroup.Gamma0 11),
      k ∈ K → x = k.1 → ∃ k' : CongruenceSubgroup.Gamma0 11, k' ∈ K ∧ x = k'.1 :=
    fun x k hk hx => ⟨k, hk, hx⟩
  have hmat : ∀ {a b : SL2Z}, a.1 = b.1 → a = b := fun h => Subtype.ext h
  have hschS : ∀ i : Fin 12, ∃ k ∈ K,
      cosetR i * matS * (cosetR (p1Act i matS))⁻¹ = k.1 := by
    have hSt := p1Act_U_table.2.2.2.2
    have hm : ∀ (w : CongruenceSubgroup.Gamma0 11), w ∈ K →
        ∀ x : SL2Z, x.1 = w.1.1 → ∃ k ∈ K, x = k.1 :=
      fun w hw x hx => ⟨w, hw, Subtype.ext hx⟩
    have h52 : g1El * g2El⁻¹ ∈ K := mul_mem h1 (inv_mem h2)
    have h73 : g1El * g2El⁻¹ * g1El⁻¹ ∈ K := mul_mem h52 (inv_mem h1)
    have h101 : g1El * g2El⁻¹ * g1El⁻¹ * g2El ∈ K := mul_mem h73 h2
    have hnv : negEl.1 = mkSL2 (-1) 0 0 (-1) (by norm_num) := by
      apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;> simp [negEl, mkSL2, mat2]
    have hg1v : g1El.1 = mkSL2 (-3) (-2) 11 7 (by norm_num) := rfl
    have hg2v : g2El.1 = mkSL2 (-4) (-3) 11 8 (by norm_num) := rfl
    have h1v : (1 : CongruenceSubgroup.Gamma0 11).1 = mkSL2 1 0 0 1 (by norm_num) := by
      apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;> simp [mkSL2, mat2]
    have hrv : ∀ j : Fin 12, cosetR j =
        if j.1 = 11 then mkSL2 1 0 0 1 (by norm_num)
        else mkSL2 0 (-1) 1 (j.1 : ℤ) (by ring) := fun j => by
      dsimp only [cosetR]; split_ifs
      · exact h1v
      · rfl
    have hSv : matS = mkSL2 0 (-1) 1 0 (by norm_num) := rfl
    have hmeq : ∀ {a b : SL2Z}, a = b → a.1 = b.1 := congrArg Subtype.val
    intro i
    fin_cases i
    · exact hm negEl hn _ (by
          apply hmeq
          rw [hSt, hrv, hrv, hSv]
          repeat first | rw [hnv] | rw [hg1v] | rw [hg2v] | rw [h1v]
          norm_num [mkSL2_inv, mkSL2_mul])
    · exact hm (inv_mem h101 |> fun h => (g1El * g2El⁻¹ * g1El⁻¹ * g2El)⁻¹) (inv_mem h101) _
        (by
          apply hmeq
          rw [hSt, hrv, hrv, hSv]
          repeat first | rw [Subgroup.coe_mul] | rw [Subgroup.coe_inv]
          repeat first | rw [hnv] | rw [hg1v] | rw [hg2v] | rw [h1v]
          norm_num [mkSL2_inv, mkSL2_mul])
    · exact hm (negEl * (g2El * g1El⁻¹)) (mul_mem hn (mul_mem h2 (inv_mem h1))) _
        (by
          apply hmeq
          rw [hSt, hrv, hrv, hSv]
          repeat first | rw [Subgroup.coe_mul] | rw [Subgroup.coe_inv]
          repeat first | rw [hnv] | rw [hg1v] | rw [hg2v] | rw [h1v]
          norm_num [mkSL2_inv, mkSL2_mul])
    · exact hm (negEl * (g1El * g2El * g1El⁻¹))
        (mul_mem hn (mul_mem (mul_mem h1 h2) (inv_mem h1))) _
        (by
          apply hmeq
          rw [hSt, hrv, hrv, hSv]
          repeat first | rw [Subgroup.coe_mul] | rw [Subgroup.coe_inv]
          repeat first | rw [hnv] | rw [hg1v] | rw [hg2v] | rw [h1v]
          norm_num [mkSL2_inv, mkSL2_mul])
    · exact hm (negEl * (h52 |> fun _ => g1El * g2El⁻¹ * g1El * g2El * g1El⁻¹))
        (mul_mem hn (mul_mem (mul_mem (mul_mem h52 h1) h2) (inv_mem h1))) _
        (by
          apply hmeq
          rw [hSt, hrv, hrv, hSv]
          repeat first | rw [Subgroup.coe_mul] | rw [Subgroup.coe_inv]
          repeat first | rw [hnv] | rw [hg1v] | rw [hg2v] | rw [h1v]
          norm_num [mkSL2_inv, mkSL2_mul])
    · exact hm (g1El * g2El⁻¹) h52 _
        (by
          apply hmeq
          rw [hSt, hrv, hrv, hSv]
          repeat first | rw [Subgroup.coe_mul] | rw [Subgroup.coe_inv]
          repeat first | rw [hnv] | rw [hg1v] | rw [hg2v] | rw [h1v]
          norm_num [mkSL2_inv, mkSL2_mul])
    · exact hm (negEl * (g1El * g2El⁻¹ * g2El⁻¹ * g1El * g2El * g1El⁻¹))
        (mul_mem hn (mul_mem (mul_mem (mul_mem (mul_mem h52 (inv_mem h2)) h1) h2)
          (inv_mem h1))) _
        (by
          apply hmeq
          rw [hSt, hrv, hrv, hSv]
          repeat first | rw [Subgroup.coe_mul] | rw [Subgroup.coe_inv]
          repeat first | rw [hnv] | rw [hg1v] | rw [hg2v] | rw [h1v]
          norm_num [mkSL2_inv, mkSL2_mul])
    · exact hm (g1El * g2El⁻¹ * g1El⁻¹) h73 _
        (by
          apply hmeq
          rw [hSt, hrv, hrv, hSv]
          repeat first | rw [Subgroup.coe_mul] | rw [Subgroup.coe_inv]
          repeat first | rw [hnv] | rw [hg1v] | rw [hg2v] | rw [h1v]
          norm_num [mkSL2_inv, mkSL2_mul])
    · exact hm (g1El * g2El⁻¹ * g1El⁻¹ * g2El * g1El⁻¹) (mul_mem h101 (inv_mem h1)) _
        (by
          apply hmeq
          rw [hSt, hrv, hrv, hSv]
          repeat first | rw [Subgroup.coe_mul] | rw [Subgroup.coe_inv]
          repeat first | rw [hnv] | rw [hg1v] | rw [hg2v] | rw [h1v]
          norm_num [mkSL2_inv, mkSL2_mul])
    · exact hm (g1El * g2El⁻¹ * g1El⁻¹ * g2El * g2El * g1El⁻¹)
        (mul_mem (mul_mem h101 h2) (inv_mem h1)) _
        (by
          apply hmeq
          rw [hSt, hrv, hrv, hSv]
          repeat first | rw [Subgroup.coe_mul] | rw [Subgroup.coe_inv]
          repeat first | rw [hnv] | rw [hg1v] | rw [hg2v] | rw [h1v]
          norm_num [mkSL2_inv, mkSL2_mul])
    · exact hm (negEl * (g1El * g2El⁻¹ * g1El⁻¹ * g2El)) (mul_mem hn h101) _
        (by
          apply hmeq
          rw [hSt, hrv, hrv, hSv]
          repeat first | rw [Subgroup.coe_mul] | rw [Subgroup.coe_inv]
          repeat first | rw [hnv] | rw [hg1v] | rw [hg2v] | rw [h1v]
          norm_num [mkSL2_inv, mkSL2_mul])
    · exact hm 1 (one_mem K) _
        (by
          apply hmeq
          rw [hSt, hrv, hrv, hSv]
          repeat first | rw [hnv] | rw [hg1v] | rw [hg2v] | rw [h1v]
          norm_num [mkSL2_inv, mkSL2_mul])
  have hschT : ∀ i : Fin 12, ∃ k ∈ K,
      cosetR i * matT * (cosetR (p1Act i matT))⁻¹ = k.1 := by
    have h73 : g1El * g2El⁻¹ * g1El⁻¹ ∈ K := mul_mem (mul_mem h1 (inv_mem h2)) (inv_mem h1)
    have h101 : g1El * g2El⁻¹ * g1El⁻¹ * g2El ∈ K := mul_mem h73 h2
    intro i
    by_cases hi11 : i.1 = 11
    · have hi : i = 11 := Fin.ext hi11; subst hi
      have hp : p1Act 11 matT = 11 := by simp [p1Act, matT, mkSL2, mat2]
      exact ⟨g0El, h0, by rw [hp]; simp [cosetR]; rfl⟩
    · by_cases hi10 : i.1 = 10
      · have hi : i = 10 := Fin.ext hi10; subst hi
        have hp : p1Act 10 matT = 0 := by
          dsimp only [p1Act, matT, mkSL2, mat2]; norm_num; rfl
        refine ⟨g1El * g2El⁻¹ * g1El⁻¹ * g2El * g0El⁻¹, mul_mem h101 (inv_mem h0),
          Subtype.ext ?_⟩
        have hg0v : g0El.1 = mkSL2 1 1 0 1 (by norm_num) := rfl
        have hg1v : g1El.1 = mkSL2 (-3) (-2) 11 7 (by norm_num) := rfl
        have hg2v : g2El.1 = mkSL2 (-4) (-3) 11 8 (by norm_num) := rfl
        have hc10 : cosetR 10 = mkSL2 0 (-1) 1 10 (by norm_num) := rfl
        have hc0 : cosetR 0 = mkSL2 0 (-1) 1 0 (by norm_num) := rfl
        have hTv : matT = mkSL2 1 1 0 1 (by norm_num) := rfl
        have heq : cosetR 10 * matT * (cosetR 0)⁻¹ =
            (g1El * g2El⁻¹ * g1El⁻¹ * g2El * g0El⁻¹).1 := by
          rw [hc10, hc0, hTv]
          repeat first | rw [Subgroup.coe_mul] | rw [Subgroup.coe_inv]
          rw [hg0v, hg1v, hg2v]; norm_num [mkSL2_inv, mkSL2_mul]
        rw [hp, heq]
      · have hlt : i.1 + 1 < 11 := by omega
        have hp : p1Act i matT = ⟨i.1 + 1, by omega⟩ := by
          dsimp only [p1Act, matT, mkSL2, mat2]
          simp only [hi11, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Int.cast_one, Int.cast_zero, mul_one, mul_zero,
            add_zero, one_ne_zero, inv_one]
          exact Fin.ext (by
            dsimp only; rw [show (1 : ZMod 11) + (i.1 : ZMod 11) =
              ((i.1 + 1 : ℕ) : ZMod 11) by push_cast; ring, ZMod.val_natCast_of_lt hlt])
        refine ⟨1, one_mem K, Subtype.ext ?_⟩
        rw [hp]
        have hn11 : i.1 + 1 ≠ 11 := by omega
        simp only [cosetR, hi11, hn11, ↓reduceIte, matT, mkSL2_inv, mkSL2_mul]
        ext r s; fin_cases r <;> fin_cases s <;> simp [mkSL2, mat2]; ring
  -- Schreier subgroup closure: set of g ∈ SL2Z with ∀ i, ∃ k ∈ K, R_i * g * R_{i·g}⁻¹ = k
  let Ssub : Subgroup SL2Z :=
    { carrier := {g | ∀ i : Fin 12, ∃ k ∈ K, cosetR i * g * (cosetR (p1Act i g))⁻¹ = k.1}
      one_mem' := fun i => by
        have h1 : p1Act i 1 = i := by
                    fin_cases i <;> simp [p1Act] <;> rfl
        exact ⟨1, one_mem K, by simp [h1]⟩
      mul_mem' := fun {a b} ha hb i => by
        obtain ⟨ka, hka, hea⟩ := ha i
        obtain ⟨kb, hkb, heb⟩ := hb (p1Act i a)
        refine ⟨ka * kb, mul_mem hka hkb, ?_⟩
        rw [← p1Act_mul]
        calc cosetR i * (a * b) * (cosetR (p1Act (p1Act i a) b))⁻¹
            = (cosetR i * a * (cosetR (p1Act i a))⁻¹) *
                (cosetR (p1Act i a) * b * (cosetR (p1Act (p1Act i a) b))⁻¹) := by
              simp [mul_assoc]
          _ = (ka * kb).1 := by rw [hea, heb]; rfl
      inv_mem' := fun {a} ha i => by
        let j := p1Act i a⁻¹
        have hja : p1Act j a = i := by
          simp only [j, p1Act_mul, inv_mul_cancel]
          by_cases h11 : i.1 = 11
          · have hi : i = 11 := Fin.ext h11; subst hi; simp [p1Act]
          · have hlt : i.1 < 11 := by omega
            dsimp only [p1Act]
            simp only [h11, ↓reduceIte, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq,
              Matrix.one_apply_ne (by norm_num : (1 : Fin 2) ≠ 0),
              Matrix.one_apply_ne (by norm_num : (0 : Fin 2) ≠ 1),
              Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero, zero_add,
              one_ne_zero, inv_one]
            exact Fin.ext (ZMod.val_natCast_of_lt hlt)
        obtain ⟨ka, hka, hea⟩ := ha j
        refine ⟨ka⁻¹, inv_mem hka, ?_⟩
        change cosetR i * a⁻¹ * (cosetR j)⁻¹ = ka.1⁻¹
        rw [← hea, hja]; simp [mul_assoc] }
  have htop : ∀ g : SL2Z, g ∈ Ssub := fun g =>
    (Subgroup.closure_le _).mpr (by
      rintro x (rfl | rfl)
      · exact hschS
      · exact hschT) (sl2_gen_and_word g).1
  rw [eq_top_iff]
  intro g _
  obtain ⟨k, hk, hek⟩ := htop g.1 11
  rw [p1Act_gamma0 g.2] at hek
  have hr11 : cosetR 11 = 1 := by simp [cosetR]
  rw [hr11, one_mul, inv_one, mul_one] at hek
  have hgk : g = k := Subtype.ext hek
  rwa [hgk]

private lemma hom3_gamma0_ext {ψ₁ ψ₂ : Hom3 (CongruenceSubgroup.Gamma0 11)}
    (h0 : ψ₁.toFun g0El = ψ₂.toFun g0El)
    (h1 : ψ₁.toFun g1El = ψ₂.toFun g1El)
    (h2 : ψ₁.toFun g2El = ψ₂.toFun g2El) : ψ₁ = ψ₂ := by
  have hneg : ∀ ψ : Hom3 (CongruenceSubgroup.Gamma0 11), ψ.toFun negEl = 0 := fun ψ => by
    have hsq : negEl * negEl = 1 := Subtype.ext (Subtype.ext (by simp [negEl]))
    have hm := ψ.map_mul' negEl negEl
    rw [hsq, hom3_one] at hm
    have h2z : (2 : ZMod 3) * (2 * ψ.toFun negEl) = 0 := by
      have : (2 : ZMod 3) * ψ.toFun negEl = 0 := by linear_combination -hm
      rw [this, mul_zero]
    have h4 : (4 : ZMod 3) = 1 := rfl
    linear_combination h2z - ψ.toFun negEl * h4
  let E : Subgroup (CongruenceSubgroup.Gamma0 11) :=
    { carrier := {g | ψ₁.toFun g = ψ₂.toFun g}
      one_mem' := by change ψ₁.toFun 1 = ψ₂.toFun 1; rw [hom3_one, hom3_one]
      mul_mem' := fun {a b} ha hb => by
        change ψ₁.toFun (a * b) = ψ₂.toFun (a * b)
        rw [ψ₁.map_mul', ψ₂.map_mul', ha, hb]
      inv_mem' := fun {a} ha => by
        change ψ₁.toFun a⁻¹ = ψ₂.toFun a⁻¹
        rw [hom3_inv, hom3_inv, ha] }
  have hle : Subgroup.closure ({negEl, g0El, g1El, g2El} : Set _) ≤ E :=
    (Subgroup.closure_le _).mpr (by
      rintro x (rfl | rfl | rfl | rfl)
      · change ψ₁.toFun negEl = ψ₂.toFun negEl; rw [hneg, hneg]
      · exact h0
      · exact h1
      · exact h2)
  rw [gamma0_generated] at hle
  exact hom3_ext (fun g => hle (Subgroup.mem_top g))

private lemma jConj_gens :
    jConjG0 g0El = g0El⁻¹ ∧
    jConjG0 g1El = g0El * g2El⁻¹ * g0El⁻¹ ∧
    jConjG0 g2El = g0El * g1El⁻¹ * g0El⁻¹ := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply Subtype.ext
    simp only [jConjG0, jConjSL, g0El, g1El, g2El, Subgroup.coe_mul, Subgroup.coe_inv,
      mkSL2_inv, mkSL2_mul]
    ext r s; fin_cases r <;> fin_cases s <;> simp [mkSL2, mat2]

private lemma jEven_eq_smul_phiPlus {ψ : Hom3 (CongruenceSubgroup.Gamma0 11)}
    (hψ : jHom ψ = ψ) : ψ = hom3Smul (ψ.toFun g1El) phiPlus := by
  obtain ⟨hj0, hj1, hj2⟩ := jConj_gens
  obtain ⟨hp0, hp1, hp2⟩ := phiPlus_vals
  have h3 : (3 : ZMod 3) = 0 := rfl
  have h4 : (4 : ZMod 3) = 1 := rfl
  have hev : ∀ g, ψ.toFun (jConjG0 g) = ψ.toFun g :=
    fun g => congrFun (congrArg Hom3.toFun hψ) g
  have hψ0 : ψ.toFun g0El = 0 := by
    have h := hev g0El; rw [hj0, hom3_inv] at h
    linear_combination -2 * h - ψ.toFun g0El * h3
  have hψ2 : ψ.toFun g2El = 2 * ψ.toFun g1El := by
    have h := hev g1El
    rw [hj1, ψ.map_mul', ψ.map_mul', hom3_inv, hom3_inv] at h
    linear_combination -h - ψ.toFun g1El * h3
  refine hom3_gamma0_ext ?_ ?_ ?_
  · change ψ.toFun g0El = ψ.toFun g1El * phiPlus.toFun g0El; rw [hψ0, hp0, mul_zero]
  · change ψ.toFun g1El = ψ.toFun g1El * phiPlus.toFun g1El; rw [hp1, mul_one]
  · change ψ.toFun g2El = ψ.toFun g1El * phiPlus.toFun g2El; rw [hψ2, hp2, mul_comm]

private lemma jHom_phiPlus : jHom phiPlus = phiPlus := by
  obtain ⟨hj0, hj1, hj2⟩ := jConj_gens
  obtain ⟨hp0, hp1, hp2⟩ := phiPlus_vals
  refine hom3_gamma0_ext ?_ ?_ ?_
  · change phiPlus.toFun (jConjG0 g0El) = phiPlus.toFun g0El
    rw [hj0, hom3_inv, hp0, neg_zero]
  · change phiPlus.toFun (jConjG0 g1El) = phiPlus.toFun g1El
    rw [hj1, phiPlus.map_mul', phiPlus.map_mul', hom3_inv, hom3_inv, hp0, hp2, hp1]; rfl
  · change phiPlus.toFun (jConjG0 g2El) = phiPlus.toFun g2El
    rw [hj2, phiPlus.map_mul', phiPlus.map_mul', hom3_inv, hom3_inv, hp0, hp1, hp2]; rfl

private lemma heckeT0_two_phiPlus_g1 :
    (heckeT0 2 Nat.prime_two (by norm_num) phiPlus).toFun g1El = 1 := by
  let σ : Fin 3 → Fin 3 := ![0, 2, 1]
  let γ : Fin 3 → CongruenceSubgroup.Gamma0 11 :=
    ![g1El * g2El⁻¹ * g1El⁻¹, negEl * (g0El * g1El⁻¹ * g0El), g1El⁻¹ * g2El * g0El⁻¹]
  have hstep : ∀ j : Fin 3, beta0 2 j * g1El.1.1 = (γ j).1.1 * beta0 2 (σ j) := by
    intro j
    have hnv : negEl.1 = mkSL2 (-1) 0 0 (-1) (by norm_num) := by
      apply Subtype.ext; ext r s; fin_cases r <;> fin_cases s <;> simp [negEl, mkSL2, mat2]
    have hg0v : g0El.1 = mkSL2 1 1 0 1 (by norm_num) := rfl
    have hg1v : g1El.1 = mkSL2 (-3) (-2) 11 7 (by norm_num) := rfl
    have hg2v : g2El.1 = mkSL2 (-4) (-3) 11 8 (by norm_num) := rfl
    have hγ0 : (γ 0).1 = mkSL2 (-3) (-1) 22 7 (by norm_num) := by
      change (g1El * g2El⁻¹ * g1El⁻¹).1 = _
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hg1v, hg2v, mkSL2_inv, mkSL2_mul]; norm_num
    have hγ1 : (γ 1).1 = mkSL2 4 5 11 14 (by norm_num) := by
      change (negEl * (g0El * g1El⁻¹ * g0El)).1 = _
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hnv, hg0v, hg1v, mkSL2_inv,
          mkSL2_mul]; norm_num
    have hγ2 : (γ 2).1 = mkSL2 (-6) 1 11 (-2) (by norm_num) := by
      change (g1El⁻¹ * g2El * g0El⁻¹).1 = _
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hg0v, hg1v, hg2v, mkSL2_inv,
          mkSL2_mul]; norm_num
    fin_cases j
    · change beta0 2 0 * g1El.1.1 = (γ 0).1.1 * beta0 2 0
      rw [hγ0, hg1v]; ext r s; fin_cases r <;> fin_cases s <;>
        simp [beta0, mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two]
    · change beta0 2 1 * g1El.1.1 = (γ 1).1.1 * beta0 2 2
      rw [hγ1, hg1v]; ext r s; fin_cases r <;> fin_cases s <;>
        simp [beta0, mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two]
    · change beta0 2 2 * g1El.1.1 = (γ 2).1.1 * beta0 2 1
      rw [hγ2, hg1v]; ext r s; fin_cases r <;> fin_cases s <;>
        simp [beta0, mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  rw [heckeT0_apply Nat.prime_two (by norm_num) phiPlus g1El hstep]
  obtain ⟨hp0, hp1, hp2⟩ := phiPlus_vals
  have hpn : phiPlus.toFun negEl = 0 := by
    have h := phiPlus.map_mul' negEl negEl
    have hsq : negEl * negEl = 1 := Subtype.ext (Subtype.ext (by simp [negEl]))
    rw [hsq, hom3_one] at h
    have h3 : (3 : ZMod 3) = 0 := rfl
    linear_combination -2 * h - phiPlus.toFun negEl * h3
  rw [Fin.sum_univ_three]
  have hγ2 : γ 2 = g1El⁻¹ * g2El * g0El⁻¹ := rfl
  simp only [Fin.isValue, hγ2, γ, Matrix.cons_val_zero, Matrix.cons_val_one,
    phiPlus.map_mul', hom3_inv, hp0, hp1, hp2, hpn]
  exact rfl

/-! ### Section 7: Non-Eisenstein maximal ideal `𝔪 = ker ψ` and disproof of `mo-198447` -/

private noncomputable def bigPhi (y : H1 (CongruenceSubgroup.Gamma1 11) 3 4) :
    Hom3 (CongruenceSubgroup.Gamma0 11) :=
  jEvenProj (cor10 (qH1 (CongruenceSubgroup.Gamma1 11) y))

private noncomputable def phiVal (y : H1 (CongruenceSubgroup.Gamma1 11) 3 4) : ZMod 3 :=
  (bigPhi y).toFun g1El

private lemma phiVal_zero : phiVal 0 = 0 := by
  simp only [phiVal, bigPhi, map_zero, cor10_zero]; rfl

private lemma phiVal_add (y₁ y₂ : H1 (CongruenceSubgroup.Gamma1 11) 3 4) :
    phiVal (y₁ + y₂) = phiVal y₁ + phiVal y₂ := by
  simp only [phiVal, bigPhi, map_add, cor10_add]
  change (2 : ZMod 3) * (((cor10 (qH1 _ y₁)).toFun g1El + (cor10 (qH1 _ y₂)).toFun g1El) +
      ((cor10 (qH1 _ y₁)).toFun (jConjG0 g1El) + (cor10 (qH1 _ y₂)).toFun (jConjG0 g1El))) =
    (2 : ZMod 3) * ((cor10 (qH1 _ y₁)).toFun g1El + (cor10 (qH1 _ y₁)).toFun (jConjG0 g1El)) +
      (2 : ZMod 3) * ((cor10 (qH1 _ y₂)).toFun g1El + (cor10 (qH1 _ y₂)).toFun (jConjG0 g1El))
  ring

private lemma phiVal_smul_padic (r : ℤ_[3]) (y : H1 (CongruenceSubgroup.Gamma1 11) 3 4) :
    phiVal (r • y) = PadicInt.toZMod r * phiVal y := by
  simp only [phiVal, bigPhi, qH1_smul, cor10_smul]
  change (2 : ZMod 3) * (PadicInt.toZMod r * (cor10 (qH1 _ y)).toFun g1El +
      PadicInt.toZMod r * (cor10 (qH1 _ y)).toFun (jConjG0 g1El)) =
    PadicInt.toZMod r * ((2 : ZMod 3) *
      ((cor10 (qH1 _ y)).toFun g1El + (cor10 (qH1 _ y)).toFun (jConjG0 g1El)))
  ring

private lemma phiVal_c0 : phiVal (Submodule.Quotient.mk c0G1) = 1 := by
  simp only [phiVal, bigPhi, qH1_c0G1, cor10_res10, jEvenProj_of_even jHom_phiPlus]
  exact phiPlus_vals.2.1

private lemma phiVal_pr2 (x : H1 (Gamma10 11 3) 3 4) :
    phiVal (pr2 11 3 3 4 x) = 0 := by
  simp only [phiVal, bigPhi, qH1_pr2_zero, cor10_zero]; rfl

private lemma phiVal_diamond (d : (ZMod 11)ˣ) (y : H1 (CongruenceSubgroup.Gamma1 11) 3 4) :
    phiVal (diamondEnd 11 11 (CongruenceSubgroup.Gamma1 11) 3 4 d y) = phiVal y := by
  simp only [phiVal, bigPhi, cor10_diamond]

private lemma phiVal_heckeT {q : ℕ} (hq : q.Prime) (hcq : q.Coprime 33)
    (y : H1 (CongruenceSubgroup.Gamma1 11) 3 4) :
    phiVal (doubleCosetOp (CongruenceSubgroup.Gamma1 11)
      (CongruenceSubgroup.Gamma1 11) 3 4 ![![(1 : ℤ), 0], ![0, (q : ℤ)]] y) =
    (heckeT0 q hq (Nat.Coprime.coprime_dvd_right (by norm_num) hcq) phiPlus).toFun g1El *
      phiVal y := by
  have hcq11 : q.Coprime 11 := Nat.Coprime.coprime_dvd_right (by norm_num) hcq
  simp only [phiVal, bigPhi, cor10_heckeT hq hcq, jEvenProj_heckeT0 hq hcq11]
  have heq : bigPhi y = hom3Smul (phiVal y) phiPlus :=
    jEven_eq_smul_phiPlus (jHom_jEvenProj _)
  change (heckeT0 q hq hcq11 (bigPhi y)).toFun g1El = _
  rw [heq]
  obtain ⟨σ, γ, _, hstep⟩ := beta0_step hq hcq11 g1El
  rw [heckeT0_apply hq hcq11 _ g1El hstep, heckeT0_apply hq hcq11 phiPlus g1El hstep]
  change ∑ j, phiVal y * phiPlus.toFun (γ j) = _
  rw [← Finset.mul_sum, mul_comm]; rfl

private lemma hecke_eigen (t : HeckeAlgebra 11 3 4) :
    ∃ a : ZMod 3, ∀ y : H1 (CongruenceSubgroup.Gamma1 11) 3 4,
      phiVal (t • y) = a * phiVal y := by
  suffices hall : ∀ e ∈ Algebra.adjoin ℤ_[3] (heckeGenerators 11 3 4),
      ∃ a : ZMod 3, ∀ y, phiVal (e.2 y) = a * phiVal y from hall t.1 t.2.1
  intro e he
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ he
  · rintro g (⟨q, hq, hnd, rfl⟩ | ⟨d, rfl⟩)
    · exact ⟨_, fun y => phiVal_heckeT hq (hq.coprime_iff_not_dvd.mpr hnd) y⟩
    · exact ⟨1, fun y => by rw [one_mul]; exact phiVal_diamond d y⟩
  · intro r
    exact ⟨PadicInt.toZMod r, fun y => phiVal_smul_padic r y⟩
  · rintro e₁ e₂ _ _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
    exact ⟨a₁ + a₂, fun y => by
      change phiVal (e₁.2 y + e₂.2 y) = _
      rw [phiVal_add, ha₁, ha₂, add_mul]⟩
  · rintro e₁ e₂ _ _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
    exact ⟨a₁ * a₂, fun y => by
      change phiVal (e₁.2 (e₂.2 y)) = _
      rw [ha₁, ha₂, mul_assoc]⟩

private noncomputable def eigenChar : HeckeAlgebra 11 3 4 →+* ZMod 3 where
  toFun t := phiVal (t • Submodule.Quotient.mk c0G1)
  map_one' := by rw [one_smul, phiVal_c0]
  map_zero' := by rw [zero_smul, phiVal_zero]
  map_add' t₁ t₂ := by rw [add_smul, phiVal_add]
  map_mul' t₁ t₂ := by
    obtain ⟨a₁, ha₁⟩ := hecke_eigen t₁
    have hc₁ : phiVal (t₁ • Submodule.Quotient.mk c0G1) = a₁ := by
      rw [ha₁, phiVal_c0, mul_one]
    have hmul : phiVal ((t₁ * t₂) • Submodule.Quotient.mk c0G1) =
        phiVal (t₁ • (t₂ • Submodule.Quotient.mk c0G1)) := rfl
    rw [hmul, ha₁, hc₁]

private lemma phiVal_hecke_smul (t : HeckeAlgebra 11 3 4)
    (y : H1 (CongruenceSubgroup.Gamma1 11) 3 4) :
    phiVal (t • y) = eigenChar t * phiVal y := by
  obtain ⟨a, ha⟩ := hecke_eigen t
  have hc : eigenChar t = a := by
    change phiVal (t • Submodule.Quotient.mk c0G1) = a
    rw [ha, phiVal_c0, mul_one]
  rw [ha, hc]

private noncomputable def mIdeal : Ideal (HeckeAlgebra 11 3 4) :=
  RingHom.ker eigenChar

private lemma mIdeal_isMaximal : mIdeal.IsMaximal := by
  have hsurj : Function.Surjective eigenChar := fun z =>
    ⟨(z.val : HeckeAlgebra 11 3 4), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  let eqv : (HeckeAlgebra 11 3 4 ⧸ mIdeal) ≃+* ZMod 3 :=
    RingEquiv.ofBijective (RingHom.kerLift eigenChar)
      ⟨RingHom.kerLift_injective eigenChar,
        fun z => let ⟨t, ht⟩ := hsurj z; ⟨Ideal.Quotient.mk mIdeal t, ht⟩⟩
  exact Ideal.Quotient.maximal_of_isField mIdeal
    (eqv.toMulEquiv.isField (Field.toIsField (ZMod 3)))

private lemma mIdeal_not_eisenstein : ¬ IsEisensteinMaximalIdeal 11 3 4 mIdeal := by
  rintro ⟨F, hF, φ, e, he, χ₁, χ₂, hker, hprimes⟩
  let _ : Field F := hF
  have h3F : (3 : F) = 0 := by
    have h3m : (3 : HeckeAlgebra 11 3 4) ∈ RingHom.ker φ := by
      rw [hker]; change eigenChar 3 = 0; rw [map_ofNat]; rfl
    simpa [map_ofNat] using h3m
  have hcop2 : Nat.Coprime 2 (11 * 3) := by norm_num
  have hcop2_11 : Nat.Coprime 2 11 := by norm_num
  obtain ⟨t2, ht2⟩ := generator_mem_heckeAlgebra
    (Or.inl ⟨2, Nat.prime_two, by norm_num, rfl⟩)
  obtain ⟨d2, hd2⟩ := generator_mem_heckeAlgebra
    (Or.inr ⟨ZMod.unitOfCoprime 2 hcop2_11, rfl⟩)
  have hψt2 : eigenChar t2 = 1 := by
    change phiVal (t2.1.2 (Submodule.Quotient.mk c0G1)) = 1
    rw [congrArg Prod.snd ht2]; dsimp only [heckeTPair]
    rw [phiVal_heckeT Nat.prime_two hcop2, heckeT0_two_phiPlus_g1, phiVal_c0, one_mul]
  have hψd2 : eigenChar d2 = 1 := by
    change phiVal (d2.1.2 (Submodule.Quotient.mk c0G1)) = 1
    rw [congrArg Prod.snd hd2]; dsimp only [diamondPair]
    rw [phiVal_diamond, phiVal_c0]
  have hφt2 : φ t2 = 1 := by
    have hm : t2 - 1 ∈ RingHom.ker φ := by
      rw [hker]; change eigenChar (t2 - 1) = 0
      rw [map_sub, map_one, hψt2, sub_self]
    exact sub_eq_zero.mp (by simpa [map_sub, map_one] using hm)
  have hφd2 : φ d2 = 1 := by
    have hm : d2 - 1 ∈ RingHom.ker φ := by
      rw [hker]; change eigenChar (d2 - 1) = 0
      rw [map_sub, map_one, hψd2, sub_self]
    exact sub_eq_zero.mp (by simpa [map_sub, map_one] using hm)
  obtain ⟨htr, hdet⟩ := hprimes 2 Nat.prime_two hcop2
  let u2 : (ZMod ((11 * 3) ^ e))ˣ := ZMod.unitOfCoprime 2 (hcop2.pow_right e)
  set x : F := (χ₁ u2 : F)
  set y : F := (χ₂ u2 : F)
  have hxy_add : x + y = 1 := by
    have := htr t2 ht2; rwa [hφt2, eq_comm] at this
  have hxy_mul : x * y = 2 := by
    have h1 := (hdet hcop2_11 d2 hd2).symm
    rw [hφd2, mul_one] at h1
    linear_combination h1 + 10 * h3F
  have hx2 : x ^ 2 - x - 1 = 0 := by
    linear_combination x * hxy_add - hxy_mul - h3F
  have hx4 : x ^ 4 = -1 := by
    linear_combination (x ^ 2 + x + 2) * hx2 + (x + 1) * h3F
  obtain ⟨e0, rfl⟩ : ∃ e0 : ℕ, e = e0 + 1 := ⟨e - 1, (Nat.sub_add_cancel he).symm⟩
  let m0 : ℕ := 5 * 3 ^ e0 * 11 ^ e0
  have hm0_odd : Odd m0 :=
    ((show Odd 5 from ⟨2, by norm_num⟩).mul ((show Odd 3 from ⟨1, by norm_num⟩).pow)).mul
      ((show Odd 11 from ⟨5, by norm_num⟩).pow)
  have hcard : Fintype.card (ZMod ((11 * 3) ^ (e0 + 1)))ˣ = 4 * m0 := by
    let _ : NeZero ((11 * 3) ^ (e0 + 1)) := ⟨by positivity⟩
    rw [ZMod.card_units_eq_totient, mul_pow,
      Nat.totient_mul ((show Nat.Coprime 11 3 by norm_num).pow (e0 + 1) (e0 + 1)),
      Nat.totient_prime_pow prime_eleven (Nat.succ_pos e0),
      Nat.totient_prime_pow Nat.prime_three (Nat.succ_pos e0)]
    simp only [Nat.succ_sub_one, m0]; ring
  have hu2_pow : u2 ^ (4 * m0) = 1 := by rw [← hcard]; exact pow_card_eq_one
  have hx_one : x ^ (4 * m0) = 1 := by
    have : ((χ₁ (u2 ^ (4 * m0)) : Fˣ) : F) = x ^ (4 * m0) := by simp [x, map_pow]
    rw [← this, hu2_pow, map_one, Units.val_one]
  have hx_neg : x ^ (4 * m0) = -1 := by
    rw [pow_mul, hx4, hm0_odd.neg_one_pow]
  have h2F : (2 : F) = 0 := by linear_combination hx_neg - hx_one
  have h1F : (1 : F) = 0 := by linear_combination h3F - h2F
  exact one_ne_zero h1F

private lemma pr12_not_surjective :
    ¬ Function.Surjective
      (LocalizedModule.map (@Ideal.primeCompl _ _ mIdeal mIdeal_isMaximal.isPrime)
        (pr12 11 3 4)) := by
  let _ : mIdeal.IsPrime := mIdeal_isMaximal.isPrime
  intro hsurj
  let target : LocalizedModule mIdeal.primeCompl
      (H1 (CongruenceSubgroup.Gamma1 11) 3 4 × H1 (CongruenceSubgroup.Gamma1 11) 3 4) :=
    LocalizedModule.mk (0, Submodule.Quotient.mk c0G1) 1
  obtain ⟨z, hz⟩ := hsurj target
  induction z using LocalizedModule.induction_on with
  | h x s =>
    rw [LocalizedModule.map_mk] at hz
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp hz
    have h2 : (u : HeckeAlgebra 11 3 4) • ((1 : HeckeAlgebra 11 3 4) • pr2 11 3 3 4 x) =
        (u : HeckeAlgebra 11 3 4) • ((s : HeckeAlgebra 11 3 4) •
          Submodule.Quotient.mk c0G1) :=
      congrArg Prod.snd hu
    rw [one_smul] at h2
    have hpr : (u : HeckeAlgebra 11 3 4) • pr2 11 3 3 4 x =
        pr2 11 3 3 4 ((u : HeckeAlgebra 11 3 4) • x) :=
      (LinearMap.congr_fun u.1.2.2.1.2 x).symm
    rw [hpr] at h2
    have hv := congrArg phiVal h2
    rw [phiVal_pr2, phiVal_hecke_smul, phiVal_hecke_smul, phiVal_c0, mul_one] at hv
    have hu0 : eigenChar (u : HeckeAlgebra 11 3 4) ≠ 0 := u.2
    have hs0 : eigenChar (s : HeckeAlgebra 11 3 4) ≠ 0 := s.2
    exact mul_ne_zero hu0 hs0 hv.symm

end OMAMo198447

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198447.main) := by
  intro hmain
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact OMAMo198447.pr12_not_surjective
    (hmain 11 (by norm_num) 3 (by norm_num) (by norm_num) 4 (by norm_num)
      OMAMo198447.mIdeal OMAMo198447.mIdeal_isMaximal
      OMAMo198447.mIdeal_not_eisenstein)
