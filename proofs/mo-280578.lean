import OMAStatements.S_mo_280578

open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct

namespace OMA.P_mo_280578

private abbrev A₀ (K : Type) [Field K] := OMA.S_mo_280578.A K
private abbrev B₀ (K : Type) [Field K] := OMA.S_mo_280578.B K

private structure B₉ (K : Type) where
  fn : Fin 3 × Fin 3 → K

private lemma B₉.ext {K : Type} {f g : B₉ K} (h : f.fn = g.fn) : f = g := by
  cases f; cases g; congr

section B₉Algebra
variable (K : Type) [Field K]

private def mulB₉ (f g : Fin 3 × Fin 3 → K) (p : Fin 3 × Fin 3) : K :=
  match p.1, p.2 with
  | 0, 0 => f (0, 0) * g (0, 0)
  | i, 0 => f (0, 0) * g (i, 0) + f (i, 0) * g (0, 0)
  | 0, j => f (0, 0) * g (0, j) + f (0, j) * g (0, 0)
  | i, j => f (0, 0) * g (i, j) + f (i, j) * g (0, 0) + f (i, 0) * g (0, j) + f (0, j) * g (i, 0)

private instance : CommRing (B₉ K) where
  add f g := ⟨f.fn + g.fn⟩
  zero := ⟨0⟩
  neg f := ⟨-f.fn⟩
  sub f g := ⟨f.fn - g.fn⟩
  mul f g := ⟨mulB₉ K f.fn g.fn⟩
  one := ⟨(Pi.single (0, 0) 1 : Fin 3 × Fin 3 → K)⟩
  nsmul n f := ⟨n • f.fn⟩
  zsmul z f := ⟨z • f.fn⟩
  add_assoc _ _ _ := B₉.ext (add_assoc _ _ _)
  zero_add _ := B₉.ext (zero_add _)
  add_zero _ := B₉.ext (add_zero _)
  neg_add_cancel _ := B₉.ext (neg_add_cancel _)
  add_comm _ _ := B₉.ext (add_comm _ _)
  sub_eq_add_neg _ _ := B₉.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := B₉.ext (zero_nsmul _)
  nsmul_succ n _ := B₉.ext (succ_nsmul _ n)
  zsmul_zero' _ := B₉.ext (zero_zsmul _)
  zsmul_succ' n x := B₉.ext (funext fun p => by
    change ((n.succ : ℤ) • x.fn) p = ((n : ℤ) • x.fn + x.fn) p
    simp [Nat.cast_succ]; ring)
  zsmul_neg' n x := B₉.ext (funext fun p => by
    change (Int.negSucc n • x.fn) p = -(((n + 1 : ℕ) : ℤ) • x.fn) p
    simp [Int.negSucc_eq]; ring)
  mul_assoc a b c := B₉.ext (funext fun ⟨i, j⟩ => by
    change mulB₉ K (mulB₉ K a.fn b.fn) c.fn (i, j) = mulB₉ K a.fn (mulB₉ K b.fn c.fn) (i, j)
    fin_cases i <;> fin_cases j <;> simp [mulB₉] <;> ring)
  one_mul a := B₉.ext (funext fun ⟨i, j⟩ => by
    change mulB₉ K (Pi.single (0, 0) 1) a.fn (i, j) = a.fn (i, j)
    fin_cases i <;> fin_cases j <;> simp [mulB₉])
  mul_one a := B₉.ext (funext fun ⟨i, j⟩ => by
    change mulB₉ K a.fn (Pi.single (0, 0) 1) (i, j) = a.fn (i, j)
    fin_cases i <;> fin_cases j <;> simp [mulB₉])
  left_distrib a b c := B₉.ext (funext fun ⟨i, j⟩ => by
    change mulB₉ K a.fn (b.fn + c.fn) (i, j) = mulB₉ K a.fn b.fn (i, j) + mulB₉ K a.fn c.fn (i, j)
    fin_cases i <;> fin_cases j <;> simp [mulB₉] <;> ring)
  right_distrib a b c := B₉.ext (funext fun ⟨i, j⟩ => by
    change mulB₉ K (a.fn + b.fn) c.fn (i, j) = mulB₉ K a.fn c.fn (i, j) + mulB₉ K b.fn c.fn (i, j)
    fin_cases i <;> fin_cases j <;> simp [mulB₉] <;> ring)
  zero_mul a := B₉.ext (funext fun ⟨i, j⟩ => by
    change mulB₉ K 0 a.fn (i, j) = 0
    fin_cases i <;> fin_cases j <;> simp [mulB₉])
  mul_zero a := B₉.ext (funext fun ⟨i, j⟩ => by
    change mulB₉ K a.fn 0 (i, j) = 0
    fin_cases i <;> fin_cases j <;> simp [mulB₉])
  mul_comm a b := B₉.ext (funext fun ⟨i, j⟩ => by
    change mulB₉ K a.fn b.fn (i, j) = mulB₉ K b.fn a.fn (i, j)
    fin_cases i <;> fin_cases j <;> simp [mulB₉] <;> ring)

private lemma B₉_add (f g : B₉ K) (p : Fin 3 × Fin 3) : (f + g).fn p = f.fn p + g.fn p := rfl
private lemma B₉_zero (p : Fin 3 × Fin 3) : (0 : B₉ K).fn p = 0 := rfl
private lemma B₉_neg (f : B₉ K) (p : Fin 3 × Fin 3) : (-f).fn p = -f.fn p := rfl
private lemma B₉_mul (f g : B₉ K) (p : Fin 3 × Fin 3) : (f * g).fn p = mulB₉ K f.fn g.fn p := rfl
private lemma B₉_one (p : Fin 3 × Fin 3) : (1 : B₉ K).fn p = (Pi.single (0, 0) (1 : K) : Fin 3 × Fin 3 → K) p := rfl

private instance : Algebra K (B₉ K) where
  algebraMap :=
    { toFun := fun k => ⟨(Pi.single (0, 0) k : Fin 3 × Fin 3 → K)⟩
      map_one' := rfl
      map_mul' := fun a b => B₉.ext (funext fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> simp [B₉_mul, mulB₉])
      map_zero' := B₉.ext (funext fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> simp [B₉_zero])
      map_add' := fun a b => B₉.ext (funext fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> simp [B₉_add]) }
  smul k f := ⟨k • f.fn⟩
  commutes' _ _ := mul_comm _ _
  smul_def' k f := B₉.ext (funext fun ⟨i, j⟩ => by
    change k * f.fn (i, j) = mulB₉ K (Pi.single (0, 0) k) f.fn (i, j)
    fin_cases i <;> fin_cases j <;> simp [mulB₉])

private lemma B₉_smul (k : K) (f : B₉ K) (p : Fin 3 × Fin 3) : (k • f).fn p = k * f.fn p := rfl

private lemma algebraMap_B₉ (k : K) (p : Fin 3 × Fin 3) :
    (algebraMap K (B₉ K) k).fn p = if p = (0, 0) then k else 0 := by
  change (Pi.single (0, 0) k : Fin 3 × Fin 3 → K) p = _
  rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp

private noncomputable def toA (c₁ c₂ : B₉ K) (hc₁ : c₁ * c₁ = 0) (hc₂ : c₂ * c₂ = 0) (hc₁₂ : c₁ * c₂ = 0) :
    A₀ K →ₐ[K] B₉ K :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![c₁, c₂]) fun _ hp =>
    (Ideal.span_le.mpr (by
      rintro x (rfl | rfl | rfl)
      · simp [RingHom.mem_ker, sq, hc₁]
      · simp [RingHom.mem_ker, sq, hc₂]
      · simp [RingHom.mem_ker, hc₁₂]) :
      Ideal.span _ ≤ RingHom.ker (MvPolynomial.aeval ![c₁, c₂]).toRingHom) hp

private noncomputable def genA : Fin 3 → A₀ K :=
  ![1, Ideal.Quotient.mk _ (MvPolynomial.X 0), Ideal.Quotient.mk _ (MvPolynomial.X 1)]

private lemma toA_gen (c₁ c₂ : B₉ K) (hc₁ : c₁ * c₁ = 0) (hc₂ : c₂ * c₂ = 0) (hc₁₂ : c₁ * c₂ = 0)
    (i : Fin 3) : toA K c₁ c₂ hc₁ hc₂ hc₁₂ (genA K i) = ![1, c₁, c₂] i := by
  fin_cases i
  · exact map_one _
  · change MvPolynomial.aeval ![c₁, c₂] (MvPolynomial.X 0) = c₁; simp
  · change MvPolynomial.aeval ![c₁, c₂] (MvPolynomial.X 1) = c₂; simp

private noncomputable def toB₉ : B₀ K →ₐ[K] B₉ K :=
  let c₁₀ : B₉ K := ⟨(Pi.single (1, 0) 1 : Fin 3 × Fin 3 → K)⟩
  let c₂₀ : B₉ K := ⟨(Pi.single (2, 0) 1 : Fin 3 × Fin 3 → K)⟩
  let c₀₁ : B₉ K := ⟨(Pi.single (0, 1) 1 : Fin 3 × Fin 3 → K)⟩
  let c₀₂ : B₉ K := ⟨(Pi.single (0, 2) 1 : Fin 3 × Fin 3 → K)⟩
  let h10 : c₁₀ * c₁₀ = 0 := B₉.ext (funext fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> simp [c₁₀, B₉_mul, B₉_zero, mulB₉])
  let h20 : c₂₀ * c₂₀ = 0 := B₉.ext (funext fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> simp [c₂₀, B₉_mul, B₉_zero, mulB₉])
  let h120 : c₁₀ * c₂₀ = 0 := B₉.ext (funext fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> simp [c₁₀, c₂₀, B₉_mul, B₉_zero, mulB₉])
  let h01 : c₀₁ * c₀₁ = 0 := B₉.ext (funext fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> simp [c₀₁, B₉_mul, B₉_zero, mulB₉])
  let h02 : c₀₂ * c₀₂ = 0 := B₉.ext (funext fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> simp [c₀₂, B₉_mul, B₉_zero, mulB₉])
  let h012 : c₀₁ * c₀₂ = 0 := B₉.ext (funext fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> simp [c₀₁, c₀₂, B₉_mul, B₉_zero, mulB₉])
  let lBase := toA K c₁₀ c₂₀ h10 h20 h120
  let lMap : (A₀ K)ᵐᵒᵖ →ₐ[K] B₉ K :=
    { toFun := fun x => lBase x.unop
      map_one' := lBase.map_one
      map_mul' := fun x y => by
        change lBase (y.unop * x.unop) = lBase x.unop * lBase y.unop
        rw [map_mul, mul_comm]
      map_zero' := lBase.map_zero
      map_add' := fun x y => lBase.map_add x.unop y.unop
      commutes' := fun k => by
        change lBase (algebraMap K (A₀ K) k) = algebraMap K (B₉ K) k
        exact lBase.commutes k }
  Algebra.TensorProduct.lift lMap (toA K c₀₁ c₀₂ h01 h02 h012) fun _ _ => Commute.all _ _

private lemma A₀_exists_coords (a : A₀ K) : ∃ c : Fin 3 → K, a = ∑ i : Fin 3, c i • genA K i := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C k =>
    refine ⟨![k, 0, 0], ?_⟩
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_smul, add_zero, genA]
    change Ideal.Quotient.mk _ (algebraMap K (MvPolynomial (Fin 2) K) k) = k • (1 : A₀ K)
    rw [← Algebra.algebraMap_eq_smul_one]; rfl
  | add p q hp hq =>
    rcases hp with ⟨cp, hcp⟩; rcases hq with ⟨cq, hcq⟩
    refine ⟨cp + cq, ?_⟩
    rw [map_add, hcp, hcq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
  | mul_X p j hp =>
    rcases hp with ⟨c, hc⟩
    have h00 : genA K 1 * genA K 1 = 0 := by
      change (Ideal.Quotient.mk _ (MvPolynomial.X 0) : A₀ K) * Ideal.Quotient.mk _ (MvPolynomial.X 0) = 0
      rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
    have h11 : genA K 2 * genA K 2 = 0 := by
      change (Ideal.Quotient.mk _ (MvPolynomial.X 1) : A₀ K) * Ideal.Quotient.mk _ (MvPolynomial.X 1) = 0
      rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
    have h01 : genA K 1 * genA K 2 = 0 := by
      change (Ideal.Quotient.mk _ (MvPolynomial.X 0) : A₀ K) * Ideal.Quotient.mk _ (MvPolynomial.X 1) = 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
    rw [map_mul, hc]
    fin_cases j
    · refine ⟨![0, c 0, 0], ?_⟩
      change (∑ i : Fin 3, c i • genA K i) * genA K 1 = _
      simp only [Fin.sum_univ_three, add_mul, smul_mul_assoc, h00, mul_comm (genA K 2) (genA K 1), h01,
        smul_zero, add_zero, zero_smul, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change c 0 • (1 * genA K 1) = c 0 • genA K 1; rw [one_mul]
    · refine ⟨![0, 0, c 0], ?_⟩
      change (∑ i : Fin 3, c i • genA K i) * genA K 2 = _
      simp only [Fin.sum_univ_three, add_mul, smul_mul_assoc, h01, h11,
        smul_zero, add_zero, zero_smul, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change c 0 • (1 * genA K 2) = c 0 • genA K 2; rw [one_mul]

private noncomputable def invB₉ : B₉ K →ₗ[K] B₀ K where
  toFun f := ∑ i : Fin 3, ∑ j : Fin 3, f.fn (i, j) • (MulOpposite.op (genA K i) ⊗ₜ[K] genA K j)
  map_add' _ _ := by simp only [B₉_add, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [B₉_smul, RingHom.id_apply, Finset.smul_sum, smul_smul]

private noncomputable def equivB₉ : B₀ K ≃ₐ[K] B₉ K := by
  have hgen : ∀ i j : Fin 3,
      toB₉ K (MulOpposite.op (genA K i) ⊗ₜ[K] genA K j) = ⟨(Pi.single (i, j) 1 : Fin 3 × Fin 3 → K)⟩ := fun i j => by
    dsimp only [toB₉]; rw [Algebra.TensorProduct.lift_tmul]
    dsimp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, MulOpposite.unop_op]
    rw [toA_gen, toA_gen]
    fin_cases i <;> fin_cases j <;>
      exact B₉.ext (funext fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> simp [B₉_mul, mulB₉, B₉_one])
  have hinv_single : ∀ i j : Fin 3,
      invB₉ K ⟨(Pi.single (i, j) 1 : Fin 3 × Fin 3 → K)⟩ = MulOpposite.op (genA K i) ⊗ₜ[K] genA K j := fun i j => by
    dsimp [invB₉]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]
  refine AlgEquiv.ofBijective (toB₉ K) ⟨fun x y h => ?_, fun f => ⟨invB₉ K f, ?_⟩⟩
  · have hleft : ∀ z : B₀ K, invB₉ K (toB₉ K z) = z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add _ _ hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        obtain ⟨x', rfl⟩ := MulOpposite.op_surjective x
        obtain ⟨cx, rfl⟩ := A₀_exists_coords K x'
        obtain ⟨cy, rfl⟩ := A₀_exists_coords K y
        have hop : MulOpposite.op (∑ i : Fin 3, cx i • genA K i) =
            ∑ i : Fin 3, cx i • MulOpposite.op (genA K i) := by
          simp only [Fin.sum_univ_three, MulOpposite.op_add, MulOpposite.op_smul]
        rw [hop]
        simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul,
          TensorProduct.tmul_smul, map_sum, map_smul, hgen, hinv_single]
    rw [← hleft x, h, hleft y]
  · simp only [invB₉, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hgen]
    exact B₉.ext (funext fun ⟨a, b⟩ => by
      simp only [Fin.sum_univ_three, B₉_add, B₉_smul]
      fin_cases a <;> fin_cases b <;> simp)

private def m₉ : Ideal (B₉ K) where
  carrier := {f | f.fn (0, 0) = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.fn (0, 0) = 0 at ha; change b.fn (0, 0) = 0 at hb
    change (a + b).fn (0, 0) = 0; simp [B₉_add, ha, hb]
  smul_mem' a {b} hb := by
    change b.fn (0, 0) = 0 at hb
    change (a * b).fn (0, 0) = 0; simp [B₉_mul, mulB₉, hb]

private lemma mem_m₉_sq (f : B₉ K) :
    f ∈ m₉ K ^ 2 ↔ f.fn (0, 0) = 0 ∧ f.fn (1, 0) = 0 ∧ f.fn (2, 0) = 0 ∧ f.fn (0, 1) = 0 ∧ f.fn (0, 2) = 0 := by
  constructor
  · intro hf; rw [sq] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun _ _ hx hy => ?_)
    · change a.fn (0, 0) = 0 at ha; change b.fn (0, 0) = 0 at hb
      simp [B₉_mul, mulB₉, ha, hb]
    · simp [B₉_add, hx, hy]
  · rintro ⟨h00, h10, h20, h01, h02⟩
    have hf : f = f.fn (1, 1) • (⟨(Pi.single (1, 0) 1 : Fin 3 × Fin 3 → K)⟩ * ⟨(Pi.single (0, 1) 1 : Fin 3 × Fin 3 → K)⟩) +
        f.fn (1, 2) • (⟨(Pi.single (1, 0) 1 : Fin 3 × Fin 3 → K)⟩ * ⟨(Pi.single (0, 2) 1 : Fin 3 × Fin 3 → K)⟩) +
        f.fn (2, 1) • (⟨(Pi.single (2, 0) 1 : Fin 3 × Fin 3 → K)⟩ * ⟨(Pi.single (0, 1) 1 : Fin 3 × Fin 3 → K)⟩) +
        f.fn (2, 2) • (⟨(Pi.single (2, 0) 1 : Fin 3 × Fin 3 → K)⟩ * ⟨(Pi.single (0, 2) 1 : Fin 3 × Fin 3 → K)⟩) :=
      B₉.ext (funext fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> simp [B₉_add, B₉_smul, B₉_mul, mulB₉, h00, h10, h20, h01, h02])
    have hm : ∀ p : Fin 3 × Fin 3, p ≠ (0, 0) → (⟨(Pi.single p 1 : Fin 3 × Fin 3 → K)⟩ : B₉ K) ∈ m₉ K :=
      fun p hp => by change (Pi.single p (1 : K) : Fin 3 × Fin 3 → K) (0, 0) = 0; simp [hp.symm]
    rw [hf, sq]; refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
      (rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (hm _ (by decide)) (hm _ (by decide))))

private lemma m₉_cube : m₉ K ^ 3 = ⊥ := by
  rw [eq_bot_iff, pow_succ, Ideal.mul_le]; intro f hf g hg
  rw [mem_m₉_sq] at hf; change g.fn (0, 0) = 0 at hg
  exact B₉.ext (funext fun ⟨a, b⟩ => by
    fin_cases a <;> fin_cases b <;> simp [B₉_mul, B₉_zero, mulB₉, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2, hg])

end B₉Algebra

section Resolution
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]

private def mIdeal (eB : R ≃ₐ[K] B₉ K) : Ideal R := Ideal.map eB.symm.toRingHom (m₉ K)

private lemma mem_mIdeal (eB : R ≃ₐ[K] B₉ K) {x : R} : x ∈ mIdeal eB ↔ eB x ∈ m₉ K := by
  rw [mIdeal, Ideal.mem_map_iff_of_surjective eB.symm.toRingHom eB.symm.surjective]
  exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx]; change eB (eB.symm y) ∈ m₉ K; rwa [eB.apply_symm_apply],
    fun hx => ⟨eB x, hx, eB.symm_apply_apply x⟩⟩

private def B₉_linEquiv : B₉ K ≃ₗ[K] (Fin 3 × Fin 3 → K) :=
  { toFun := B₉.fn, invFun := B₉.mk, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
    left_inv := fun _ => rfl, right_inv := fun _ => rfl }

private lemma R_finite (eB : R ≃ₐ[K] B₉ K) : Module.Finite K R :=
  Module.Finite.equiv (eB.toLinearEquiv.trans B₉_linEquiv).symm

private lemma R_finrank (eB : R ≃ₐ[K] B₉ K) : Module.finrank K R = 9 := by
  rw [eB.toLinearEquiv.finrank_eq, B₉_linEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_fin]

private lemma m_finrank (eB : R ≃ₐ[K] B₉ K) : Module.finrank K (mIdeal eB) = 8 := by
  let idx : Fin 8 → Fin 3 × Fin 3 := ![(1, 0), (2, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)]
  let e : (mIdeal eB) ≃ₗ[K] (Fin 8 → K) :=
    { toFun := fun ⟨x, _⟩ r => (eB x).fn (idx r)
      invFun := fun v => ⟨eB.symm ⟨fun p => match p with
        | (0, 0) => 0 | (1, 0) => v 0 | (2, 0) => v 1 | (0, 1) => v 2 | (0, 2) => v 3
        | (1, 1) => v 4 | (1, 2) => v 5 | (2, 1) => v 6 | (2, 2) => v 7⟩, (mem_mIdeal eB).mpr (by simp [m₉])⟩
      map_add' := fun _ _ => by ext; simp [B₉_add]
      map_smul' := fun _ _ => by ext; simp [B₉_smul]
      left_inv := fun ⟨x, hx⟩ => by
        rw [mem_mIdeal] at hx; ext1; apply eB.injective; apply B₉.ext; funext ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> simp [m₉, idx] at hx ⊢; exact hx.symm
      right_inv := fun _ => by ext r; fin_cases r <;> simp [idx] }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma m2_finrank (eB : R ≃ₐ[K] B₉ K) : Module.finrank K (mIdeal eB ^ 2 : Ideal R) = 4 := by
  have hmem : ∀ x : R, x ∈ (mIdeal eB ^ 2 : Ideal R) ↔ eB x ∈ m₉ K ^ 2 := fun x => by
    rw [mIdeal, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective eB.symm.toRingHom eB.symm.surjective]
    exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx]; change eB (eB.symm y) ∈ m₉ K ^ 2; rwa [eB.apply_symm_apply],
      fun hx => ⟨eB x, hx, eB.symm_apply_apply x⟩⟩
  let idx : Fin 4 → Fin 3 × Fin 3 := ![(1, 1), (1, 2), (2, 1), (2, 2)]
  let e : (mIdeal eB ^ 2 : Ideal R) ≃ₗ[K] (Fin 4 → K) :=
    { toFun := fun ⟨x, _⟩ r => (eB x).fn (idx r)
      invFun := fun v => ⟨eB.symm ⟨fun p => match p with
        | (1, 1) => v 0 | (1, 2) => v 1 | (2, 1) => v 2 | (2, 2) => v 3 | _ => 0⟩,
        (hmem _).mpr (by simp only [AlgEquiv.apply_symm_apply, mem_m₉_sq]; simp)⟩
      map_add' := fun _ _ => by ext; simp [B₉_add]
      map_smul' := fun _ _ => by ext; simp [B₉_smul]
      left_inv := fun ⟨x, hx⟩ => by
        rw [hmem, mem_m₉_sq] at hx; ext1; apply eB.injective; apply B₉.ext; funext ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> simp [idx, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]
      right_inv := fun _ => by ext r; fin_cases r <;> simp [idx] }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma m_cube_bot (eB : R ≃ₐ[K] B₉ K) : mIdeal eB ^ 3 = ⊥ := by
  rw [mIdeal, ← Ideal.map_pow, m₉_cube, Ideal.map_bot]

private lemma R_decomp (eB : R ≃ₐ[K] B₉ K) (b : R) : ∃ k : K, b - algebraMap K R k ∈ mIdeal eB :=
  ⟨(eB b).fn (0, 0), (mem_mIdeal eB).mpr (by simp [m₉, B₉_add, B₉_neg, sub_eq_add_neg, algebraMap_B₉])⟩

private lemma nakayama (eB : R ≃ₐ[K] B₉ K) {N : Type} [AddCommGroup N] [Module R N]
    (S : Submodule R N) (hS : S ⊔ mIdeal eB • ⊤ = ⊤) : S = ⊤ := by
  have hstep : ∀ I J : Ideal R, S ⊔ I • ⊤ = ⊤ → S ⊔ J • ⊤ = ⊤ → S ⊔ (J * I) • ⊤ = ⊤ := fun I J hI hJ => by
    have h1 : J • (⊤ : Submodule R N) = J • (S ⊔ I • ⊤) := by rw [hI]
    rw [Submodule.smul_sup, ← Submodule.mul_smul] at h1
    have hJS : J • S ≤ S := Submodule.smul_le.mpr fun r _ _ hs => S.smul_mem r hs
    exact eq_top_iff.mpr (calc (⊤ : Submodule R N)
        = S ⊔ J • ⊤ := hJ.symm
      _ = S ⊔ (J • S ⊔ (J * I) • ⊤) := by rw [← h1]
      _ ≤ S ⊔ (J * I) • ⊤ := sup_le le_sup_left (sup_le (hJS.trans le_sup_left) le_sup_right))
  have h2 := hstep (mIdeal eB) (mIdeal eB) hS hS
  have h3 := hstep (mIdeal eB * mIdeal eB) (mIdeal eB) h2 hS
  rw [show mIdeal eB * (mIdeal eB * mIdeal eB) = mIdeal eB ^ 3 by ring, m_cube_bot eB,
    Submodule.bot_smul, sup_bot_eq] at h3
  exact h3

private lemma hom_free_finrank (a : ℕ) (T : Type) [AddCommGroup T] [Module R T]
    [Module K T] [IsScalarTower K R T] [Module.Finite K T] :
    Module.finrank K ((Fin a → R) →ₗ[R] T) = Module.finrank K T * a := by
  let e : ((Fin a → R) →ₗ[R] T) ≃ₗ[K] (Fin a → T) :=
    { toFun := fun f r => f (Pi.single r 1)
      invFun := fun v =>
        { toFun := fun x => ∑ r, x r • v r
          map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by
        apply LinearMap.ext; intro x
        have hx : x = ∑ r, x r • Pi.single r 1 := by ext i; simp [Finset.sum_apply, Pi.single_apply]
        change ∑ r, x r • f (Pi.single r 1) = f x
        conv_rhs => rw [hx, map_sum]
        simp [map_smul]
      right_inv := fun _ => by ext; simp }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm]

private lemma ext_shift {N : Type} [AddCommGroup N] [Module R N]
    {a : ℕ} (π : (Fin a → R) →ₗ[R] N) (hπ : Function.Surjective π)
    (hExt : ∀ i > 0, @Subsingleton (@Ext (ModuleCat.{0} R) _ _
      (HasExt.standard _) (ModuleCat.of _ N) (ModuleCat.of _ R) i)) :
    (∀ i > 0, @Subsingleton (@Ext (ModuleCat.{0} R) _ _
      (HasExt.standard _) (ModuleCat.of _ (LinearMap.ker π)) (ModuleCat.of _ R) i)) ∧
    Function.Surjective (fun g : (Fin a → R) →ₗ[R] R => g.comp (LinearMap.ker π).subtype) := by
  let _ : HasExt (ModuleCat.{0} R) := HasExt.standard _
  let F := ModuleCat.of R (Fin a → R); let M_K := ModuleCat.of R (LinearMap.ker π)
  let f : M_K ⟶ F := ModuleCat.ofHom (LinearMap.ker π).subtype
  let g : F ⟶ ModuleCat.of R N := ModuleCat.ofHom π
  let S := ShortComplex.moduleCatMkOfKerLERange f g (by change π.ker.subtype.range ≤ π.ker; rw [Submodule.range_subtype])
  have hS : S.ShortExact :=
    { exact := ShortComplex.Exact.moduleCat_of_range_eq_ker f g
        (by change π.ker.subtype.range = π.ker; exact Submodule.range_subtype π.ker)
      mono_f := (ModuleCat.mono_iff_injective f).mpr Subtype.coe_injective
      epi_g := (ModuleCat.epi_iff_surjective g).mpr hπ }
  have : Projective S.X₂ := ModuleCat.projective_of_categoryTheory_projective F
  refine ⟨fun i hi => ⟨fun x y => ?_⟩, fun h => ?_⟩
  · have hz : ∀ z : Ext M_K (ModuleCat.of R R) i, z = 0 := fun z => by
      obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₁ hS (ModuleCat.of R R) z rfl
        (@Subsingleton.elim _ (hExt (1 + i) (by omega)) _ _)
      rcases i with _ | j; · omega
      · rw [← hw, Ext.eq_zero_of_projective w, Ext.comp_zero]; rfl
    rw [hz x, hz y]
  · obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS (ModuleCat.of R R)
      (Ext.mk₀ (ModuleCat.ofHom h)) rfl (@Subsingleton.elim _ (hExt 1 one_pos) _ _)
    obtain ⟨g₀, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₂; refine ⟨g₀.hom, ?_⟩
    rw [Ext.mk₀_comp_mk₀] at hx₂; exact ModuleCat.hom_ext_iff.mp ((Ext.mk₀_bijective _ _).1 hx₂)

private lemma step_cover (eB : R ≃ₐ[K] B₉ K) {N : Type} [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module K N] [IsScalarTower K R N] :
    ∃ π : (Fin (Module.finrank K (N ⧸ (mIdeal eB • (⊤ : Submodule R N)).restrictScalars K)) → R) →ₗ[R] N,
      Function.Surjective π ∧ LinearMap.ker π ≤ mIdeal eB • ⊤ := by
  have : Module.Finite K R := R_finite eB
  have : Module.Finite K N := Module.Finite.trans R N
  set mN : Submodule R N := mIdeal eB • ⊤
  set mNK : Submodule K N := mN.restrictScalars K
  set Q := N ⧸ mNK
  set a := Module.finrank K Q
  let bQ : Module.Basis (Fin a) K Q := Module.finBasis K Q
  let qmk : N →ₗ[K] Q := mNK.mkQ
  let v : Fin a → N := fun r => Quotient.out (bQ r)
  have hv : ∀ r, qmk (v r) = bQ r := fun r => Quotient.out_eq (bQ r)
  let π : (Fin a → R) →ₗ[R] N :=
    { toFun := fun f => ∑ r, f r • v r
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
  refine ⟨π, ?_, fun f hf => ?_⟩
  · rw [← LinearMap.range_eq_top]; refine nakayama eB (LinearMap.range π) (eq_top_iff.mpr fun x _ => ?_)
    let c := bQ.repr (qmk x); let x₀ : N := π fun r => algebraMap K R (c r)
    have hdiff : x - x₀ ∈ mN := by
      change x - x₀ ∈ mNK
      rw [← Submodule.Quotient.mk_eq_zero mNK]
      change qmk (x - x₀) = 0
      rw [map_sub]
      have hmk : qmk x₀ = qmk x := by
        dsimp only [x₀, π, LinearMap.coe_mk, AddHom.coe_mk]; rw [map_sum]
        simp_rw [show ∀ r, qmk (algebraMap K R (c r) • v r) = c r • bQ r from
          fun r => by rw [algebraMap_smul, map_smul, hv r]]
        exact bQ.sum_repr (qmk x)
      rw [hmk, sub_self]
    rw [← add_sub_cancel x₀ x]; exact Submodule.add_mem_sup ⟨_, rfl⟩ hdiff
  · have hmk0 : (∑ r, (eB (f r)).fn (0, 0) • bQ r : Q) = 0 := by
      have h0 : qmk (π f) = 0 := by rw [LinearMap.mem_ker.mp hf, map_zero]
      dsimp only [π, LinearMap.coe_mk, AddHom.coe_mk] at h0; rw [map_sum] at h0
      rw [← h0]; refine Finset.sum_congr rfl fun r _ => ?_
      obtain ⟨k, hk⟩ := R_decomp eB (f r)
      have hkeq : (eB (f r)).fn (0, 0) = k := by
        have h1 := (mem_mIdeal eB).mp hk
        rw [map_sub, AlgEquiv.commutes] at h1
        change (eB (f r) - algebraMap K (B₉ K) k).fn (0, 0) = 0 at h1
        rw [sub_eq_add_neg, B₉_add, B₉_neg, algebraMap_B₉] at h1
        simpa [add_neg_eq_zero] using h1
      have hmem : (f r - algebraMap K R k) • v r ∈ mN :=
        Submodule.smul_mem_smul hk Submodule.mem_top
      have hsub : qmk ((f r - algebraMap K R k) • v r) = 0 :=
        (Submodule.mkQ_apply mNK _).trans
          ((Submodule.Quotient.mk_eq_zero mNK).mpr ((Submodule.restrictScalars_mem K mN _).mpr hmem))
      rw [sub_smul, map_sub, sub_eq_zero, algebraMap_smul, qmk.map_smul k (v r), hv r] at hsub
      rw [hkeq]; exact hsub.symm
    have hfm : ∀ r, f r ∈ mIdeal eB := fun r =>
      (mem_mIdeal eB).mpr (by
        change (eB (f r)).fn (0, 0) = 0
        exact Fintype.linearIndependent_iff.mp bQ.linearIndependent _ hmk0 r)
    rw [show f = ∑ r, f r • Pi.single r 1 by ext r; simp [Finset.sum_apply, Pi.single_apply]]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem_smul (hfm r) Submodule.mem_top

private lemma m2_ker_sub (eB : R ≃ₐ[K] B₉ K) {a : ℕ} {N' : Type} [AddCommGroup N'] [Module R N']
    {π : (Fin a → R) →ₗ[R] N'} (hker : LinearMap.ker π ≤ mIdeal eB • ⊤) :
    mIdeal eB ^ 2 • (⊤ : Submodule R (LinearMap.ker π)) = ⊥ := by
  rw [eq_bot_iff, Submodule.smul_le]; intro r hr ⟨x, hx⟩ _; rw [Submodule.mem_bot]; ext1
  have hmem : r • x ∈ mIdeal eB ^ 3 • (⊤ : Submodule R (Fin a → R)) := by
    rw [pow_succ, Submodule.mul_smul]; exact Submodule.smul_mem_smul hr (hker hx)
  rwa [m_cube_bot eB, Submodule.bot_smul, Submodule.mem_bot] at hmem

private lemma bound_a (eB : R ≃ₐ[K] B₉ K) {N : Type} [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module K N] [IsScalarTower K R N] :
    let mN : Submodule R N := mIdeal eB • ⊤
    4 * Module.finrank K (N ⧸ mN.restrictScalars K) ≤ Module.finrank K (N →ₗ[R] R) := by
  intro mN
  have : Module.Finite K R := R_finite eB
  have : Module.Finite K N := Module.Finite.trans R N
  let Q := N ⧸ mN.restrictScalars K; let M2 := (mIdeal eB ^ 2 : Ideal R)
  let Φ : (Q →ₗ[K] M2) →ₗ[K] (N →ₗ[R] R) :=
    { toFun := fun φ =>
        { toFun := fun x => (φ (Submodule.Quotient.mk x)).1
          map_add' := fun _ _ => by simp [map_add]
          map_smul' := fun b x => by
            obtain ⟨k, hk⟩ := R_decomp eB b
            have hmk : (Submodule.Quotient.mk (b • x) : Q) = k • Submodule.Quotient.mk x := by
              have h1 : b • x - algebraMap K R k • x ∈ mN := by
                rw [← sub_smul]; exact Submodule.smul_mem_smul hk Submodule.mem_top
              rwa [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero, algebraMap_smul] at h1
            have hy : (b - algebraMap K R k) * (φ (Submodule.Quotient.mk x)).1 = 0 := by
              have hmem : (b - algebraMap K R k) * (φ (Submodule.Quotient.mk x)).1 ∈ mIdeal eB ^ 3 := by
                rw [pow_succ']; exact Ideal.mul_mem_mul hk (φ (Submodule.Quotient.mk x)).2
              rwa [m_cube_bot eB, Ideal.mem_bot] at hmem
            simp only [RingHom.id_apply, hmk, map_smul, smul_eq_mul]
            rw [sub_mul, sub_eq_zero] at hy; simpa [Algebra.smul_def] using hy.symm }
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hinj : Function.Injective Φ := fun _ _ h => by
    ext x; exact LinearMap.congr_fun h x
  calc 4 * Module.finrank K Q = Module.finrank K Q * Module.finrank K M2 := by rw [m2_finrank eB]; ring
    _ = Module.finrank K (Q →ₗ[K] M2) := (Module.finrank_linearMap K K Q M2).symm
    _ ≤ Module.finrank K (N →ₗ[R] R) := LinearMap.finrank_le_finrank_of_injective hinj

private lemma resMap_mem_m2 (eB : R ≃ₐ[K] B₉ K) {a : ℕ}
    (f : (Fin a → R) →ₗ[R] (mIdeal eB : Ideal R)) {x : Fin a → R} (hx : x ∈ mIdeal eB • (⊤ : Submodule R (Fin a → R))) :
    (f x).1 ∈ mIdeal eB ^ 2 := by
  refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) (fun _ _ hu hv => ?_)
  · rw [map_smul, SetLike.val_smul, smul_eq_mul, sq]; exact Ideal.mul_mem_mul hr (f y).2
  · rw [map_add]; exact add_mem hu hv

private lemma resMap_mem_bot (eB : R ≃ₐ[K] B₉ K) {a : ℕ}
    (f : (Fin a → R) →ₗ[R] (mIdeal eB : Ideal R)) {x : Fin a → R} (hmx : x ∈ mIdeal eB ^ 2 • (⊤ : Submodule R (Fin a → R))) :
    (f x).1 = 0 := by
  have hmem : (f x).1 ∈ mIdeal eB ^ 3 := by
    refine Submodule.smul_induction_on hmx (fun r hr y _ => ?_) (fun _ _ hu hv => ?_)
    · rw [map_smul, SetLike.val_smul, smul_eq_mul, pow_succ]; exact Ideal.mul_mem_mul hr (f y).2
    · rw [map_add]; exact add_mem hu hv
  rwa [m_cube_bot eB, Ideal.mem_bot] at hmem

private def resMapFun (eB : R ≃ₐ[K] B₉ K) {N : Type} [AddCommGroup N] [Module R N]
    {a : ℕ} (π : (Fin a → R) →ₗ[R] N) (hker : LinearMap.ker π ≤ mIdeal eB • ⊤)
    (f : (Fin a → R) →ₗ[R] (mIdeal eB : Ideal R)) :
    (LinearMap.ker π ⧸ (((mIdeal eB ^ 2) • (⊤ : Submodule R (Fin a → R))).comap
      (LinearMap.ker π).subtype).restrictScalars K) →ₗ[K] (mIdeal eB ^ 2 : Ideal R) :=
  Submodule.liftQ
    ((((mIdeal eB ^ 2) • (⊤ : Submodule R (Fin a → R))).comap (LinearMap.ker π).subtype).restrictScalars K)
    { toFun := fun ⟨x, hx⟩ => ⟨(f x).1, resMap_mem_m2 eB f (hker hx)⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
    (fun ⟨_, _⟩ hmx => LinearMap.mem_ker.mpr (Subtype.ext (resMap_mem_bot eB f hmx)))

private def resMap (eB : R ≃ₐ[K] B₉ K) {N : Type} [AddCommGroup N] [Module R N]
    {a : ℕ} (π : (Fin a → R) →ₗ[R] N) (hker : LinearMap.ker π ≤ mIdeal eB • ⊤) :
    ((Fin a → R) →ₗ[R] (mIdeal eB : Ideal R)) →ₗ[K]
      ((LinearMap.ker π ⧸ (((mIdeal eB ^ 2) • (⊤ : Submodule R (Fin a → R))).comap
        (LinearMap.ker π).subtype).restrictScalars K) →ₗ[K] (mIdeal eB ^ 2 : Ideal R)) where
  toFun := resMapFun eB π hker
  map_add' _ _ := by
    apply LinearMap.ext; intro w; obtain ⟨⟨_, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    simp only [resMapFun, LinearMap.add_apply, Submodule.liftQ_apply]; apply Subtype.ext; rfl
  map_smul' _ _ := by
    apply LinearMap.ext; intro w; obtain ⟨⟨_, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    simp only [resMapFun, LinearMap.smul_apply, RingHom.id_apply, Submodule.liftQ_apply]; apply Subtype.ext; rfl

private lemma resMap_apply_mk (eB : R ≃ₐ[K] B₉ K) {N : Type} [AddCommGroup N] [Module R N]
    {a : ℕ} (π : (Fin a → R) →ₗ[R] N) (hker : LinearMap.ker π ≤ mIdeal eB • ⊤)
    (f : (Fin a → R) →ₗ[R] (mIdeal eB : Ideal R)) (x : Fin a → R) (hx : x ∈ LinearMap.ker π) :
    (resMap eB π hker f (Submodule.Quotient.mk ⟨x, hx⟩)).1 = (f x).1 := rfl

private lemma resMap_ker_le (eB : R ≃ₐ[K] B₉ K) {N : Type} [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module K N] [IsScalarTower K R N]
    {a : ℕ} (π : (Fin a → R) →ₗ[R] N) (hπ : Function.Surjective π) (hker : LinearMap.ker π ≤ mIdeal eB • ⊤) :
    Module.finrank K (LinearMap.ker (resMap eB π hker)) ≤ Module.finrank K (N →ₗ[R] R) := by
  have : Module.Finite K R := R_finite eB
  have : Module.Finite K N := Module.Finite.trans R N
  have hkill : ∀ (f : (Fin a → R) →ₗ[R] (mIdeal eB : Ideal R)), f ∈ LinearMap.ker (resMap eB π hker) →
      LinearMap.ker π ≤ LinearMap.ker ((mIdeal eB).subtype.comp f) := fun f hf x hx => by
    have h0 := congrArg Subtype.val (LinearMap.congr_fun (LinearMap.mem_ker.mp hf) (Submodule.Quotient.mk ⟨x, hx⟩))
    rw [resMap_apply_mk] at h0
    exact LinearMap.mem_ker.mpr h0
  let ψ : LinearMap.ker (resMap eB π hker) →ₗ[K] (N →ₗ[R] R) :=
    { toFun := fun ⟨f, hf⟩ =>
        (Submodule.liftQ (LinearMap.ker π) ((mIdeal eB).subtype.comp f) (hkill f hf)).comp
          (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => by
        apply LinearMap.ext; intro x; obtain ⟨y, rfl⟩ := hπ x
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [← LinearMap.quotKerEquivOfSurjective_apply_mk π hπ y, LinearEquiv.symm_apply_apply,
          Submodule.liftQ_apply, Submodule.liftQ_apply, Submodule.liftQ_apply]; simp
      map_smul' := fun _ ⟨_, _⟩ => by
        apply LinearMap.ext; intro x; obtain ⟨y, rfl⟩ := hπ x
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, RingHom.id_apply]
        rw [← LinearMap.quotKerEquivOfSurjective_apply_mk π hπ y, LinearEquiv.symm_apply_apply,
          Submodule.liftQ_apply, Submodule.liftQ_apply]; simp }
  refine LinearMap.finrank_le_finrank_of_injective (f := ψ) fun ⟨_, _⟩ ⟨_, _⟩ h => ?_
  apply Subtype.ext; apply LinearMap.ext; intro x; apply Subtype.ext
  have hx := LinearMap.congr_fun h (π x)
  dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hx
  rw [← LinearMap.quotKerEquivOfSurjective_apply_mk π hπ x, LinearEquiv.symm_apply_apply,
    Submodule.liftQ_apply, Submodule.liftQ_apply] at hx
  exact hx

private lemma m2F_comap_finrank (eB : R ≃ₐ[K] B₉ K) {N : Type} [AddCommGroup N] [Module R N]
    (hm2 : mIdeal eB ^ 2 • (⊤ : Submodule R N) = ⊥) {a : ℕ} (π : (Fin a → R) →ₗ[R] N) :
    Module.finrank K ((((mIdeal eB ^ 2) • (⊤ : Submodule R (Fin a → R))).comap
      (LinearMap.ker π).subtype).restrictScalars K) = 4 * a := by
  have : Module.Finite K R := R_finite eB
  have : Module.Finite K (mIdeal eB ^ 2 : Ideal R) :=
    Module.Finite.of_injective ((mIdeal eB ^ 2 : Ideal R).subtype.restrictScalars K) Subtype.coe_injective
  let m2F : Submodule R (Fin a → R) := (mIdeal eB ^ 2) • ⊤
  have hm2F_le : m2F ≤ LinearMap.ker π :=
    Submodule.smul_le.mpr fun r hr x _ => by
      rw [LinearMap.mem_ker, map_smul]
      have hx : r • π x ∈ mIdeal eB ^ 2 • (⊤ : Submodule R N) := Submodule.smul_mem_smul hr Submodule.mem_top
      rwa [hm2, Submodule.mem_bot] at hx
  let e1 : ((m2F.comap (LinearMap.ker π).subtype).restrictScalars K) ≃ₗ[K] m2F :=
    { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩, invFun := fun ⟨x, hx⟩ => ⟨⟨x, hm2F_le hx⟩, hx⟩,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e2 : m2F ≃ₗ[K] (Fin a → (mIdeal eB ^ 2 : Ideal R)) :=
    { toFun := fun ⟨x, hx⟩ r => ⟨x r, by
        refine Submodule.smul_induction_on hx (fun _ hc y _ => ?_) (fun _ _ hu hv => add_mem hu hv)
        simpa using Ideal.mul_mem_right (y r) _ hc⟩
      invFun := fun v => ⟨fun r => (v r).1, by
        rw [show (fun r => (v r).1) = ∑ r, (v r).1 • Pi.single r 1 by ext r; simp [Finset.sum_apply, Pi.single_apply]]
        exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem_smul (v r).2 Submodule.mem_top⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl }
  rw [e1.finrank_eq, e2.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, m2_finrank eB, mul_comm]

private lemma bound_b_aux (eB : R ≃ₐ[K] B₉ K) {N : Type} [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module K N] [IsScalarTower K R N]
    (hm2 : mIdeal eB ^ 2 • (⊤ : Submodule R N) = ⊥)
    {a : ℕ} (ha : a = Module.finrank K (N ⧸ (mIdeal eB • (⊤ : Submodule R N)).restrictScalars K))
    (π : (Fin a → R) →ₗ[R] N) (hπ : Function.Surjective π) (hker : LinearMap.ker π ≤ mIdeal eB • ⊤) :
    4 * Module.finrank K ((mIdeal eB • (⊤ : Submodule R N)).restrictScalars K) ≤
      8 * a + Module.finrank K (N →ₗ[R] R) := by
  have : Module.Finite K R := R_finite eB
  have : Module.Finite K N := Module.Finite.trans R N
  have : Module.Finite K (mIdeal eB : Ideal R) :=
    Module.Finite.of_injective ((mIdeal eB : Ideal R).subtype.restrictScalars K) Subtype.coe_injective
  have : Module.Finite K (mIdeal eB ^ 2 : Ideal R) :=
    Module.Finite.of_injective ((mIdeal eB ^ 2 : Ideal R).subtype.restrictScalars K) Subtype.coe_injective
  have : Module.Finite K (LinearMap.ker π) :=
    Module.Finite.of_injective ((LinearMap.ker π).subtype.restrictScalars K) Subtype.coe_injective
  set b := Module.finrank K ((mIdeal eB • (⊤ : Submodule R N)).restrictScalars K)
  let W := LinearMap.ker π ⧸ (((mIdeal eB ^ 2) • (⊤ : Submodule R (Fin a → R))).comap
    (LinearMap.ker π).subtype).restrictScalars K
  have hker_le := resMap_ker_le eB π hπ hker
  have hm2F_dim := m2F_comap_finrank eB hm2 π
  have hN'_dim : Module.finrank K (LinearMap.ker π) + Module.finrank K N = 9 * a := by
    have hF : Module.finrank K (Fin a → R) = 9 * a := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, R_finrank eB, mul_comm]
    have hπK : Function.Surjective (π.restrictScalars K) := hπ
    have h1 := LinearMap.finrank_range_add_finrank_ker (π.restrictScalars K)
    rw [LinearMap.range_eq_top.mpr hπK, finrank_top] at h1
    linarith [show Module.finrank K (LinearMap.ker (π.restrictScalars K)) = Module.finrank K (LinearMap.ker π) from rfl]
  have hN_dim : a + b = Module.finrank K N := by
    rw [ha]; exact Submodule.finrank_quotient_add_finrank ((mIdeal eB • (⊤ : Submodule R N)).restrictScalars K)
  have hW_dim : Module.finrank K W + b = 4 * a := by
    have hq := Submodule.finrank_quotient_add_finrank
      ((((mIdeal eB ^ 2) • (⊤ : Submodule R (Fin a → R))).comap (LinearMap.ker π).subtype).restrictScalars K)
    rw [hm2F_dim] at hq
    change Module.finrank K W + 4 * a = Module.finrank K (LinearMap.ker π) at hq
    omega
  have hF_hom : Module.finrank K ((Fin a → R) →ₗ[R] (mIdeal eB : Ideal R)) = 8 * a := by
    rw [hom_free_finrank, m_finrank eB]
  have hrk := LinearMap.finrank_range_add_finrank_ker (resMap eB π hker)
  have hrng : Module.finrank K (LinearMap.range (resMap eB π hker)) ≤ 4 * Module.finrank K W :=
    (Submodule.finrank_le _).trans (by
      rw [Module.finrank_linearMap K K W (mIdeal eB ^ 2 : Ideal R), m2_finrank eB, mul_comm])
  omega

private lemma bound_b (eB : R ≃ₐ[K] B₉ K) {N : Type} [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module K N] [IsScalarTower K R N]
    (hm2 : mIdeal eB ^ 2 • (⊤ : Submodule R N) = ⊥) :
    let mN : Submodule R N := mIdeal eB • ⊤
    let a := Module.finrank K (N ⧸ mN.restrictScalars K)
    let b := Module.finrank K (mN.restrictScalars K)
    4 * b ≤ 8 * a + Module.finrank K (N →ₗ[R] R) := by
  obtain ⟨π, hπ, hker⟩ := step_cover eB (N := N)
  exact bound_b_aux eB hm2 rfl π hπ hker

private lemma div_finrank (eB : R ≃ₐ[K] B₉ K) (k : ℕ) :
    ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N] [Module K N] [IsScalarTower K R N],
    (∀ i > 0, @Subsingleton (@Ext (ModuleCat.{0} R) _ _ (HasExt.standard _) (ModuleCat.of _ N) (ModuleCat.of _ R) i)) →
    mIdeal eB ^ 2 • (⊤ : Submodule R N) = ⊥ →
    4 ^ k ∣ Module.finrank K (N ⧸ (mIdeal eB • (⊤ : Submodule R N)).restrictScalars K) := by
  have : Module.Finite K R := R_finite eB
  induction k with
  | zero => intros; simp
  | succ k ih =>
    intro N _ _ _ _ _ hExtN hm2N
    have : Module.Finite K N := Module.Finite.trans R N
    obtain ⟨π, hπ, hker⟩ := step_cover eB (N := N); let N' := LinearMap.ker π
    have hm2N' := m2_ker_sub eB hker; obtain ⟨hExtN', hsurj⟩ := ext_shift π hπ hExtN
    have : Module.Finite K N' := Module.Finite.of_injective (N'.subtype.restrictScalars K) Subtype.coe_injective
    have : Module.Finite R N' := Module.Finite.of_restrictScalars_finite K R N'
    have hdiv' := ih N' hExtN' hm2N'
    let a := Module.finrank K (N ⧸ (mIdeal eB • (⊤ : Submodule R N)).restrictScalars K)
    let b := Module.finrank K ((mIdeal eB • (⊤ : Submodule R N)).restrictScalars K)
    let a' := Module.finrank K (N' ⧸ (mIdeal eB • (⊤ : Submodule R N')).restrictScalars K)
    let b' := Module.finrank K ((mIdeal eB • (⊤ : Submodule R N')).restrictScalars K)
    let d := Module.finrank K (N →ₗ[R] R); let d' := Module.finrank K (N' →ₗ[R] R)
    have hdd' : d + d' = 9 * a := by
      let compπ : (N →ₗ[R] R) →ₗ[K] ((Fin a → R) →ₗ[R] R) :=
        { toFun := fun g => g.comp π, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let compι : ((Fin a → R) →ₗ[R] R) →ₗ[K] (N' →ₗ[R] R) :=
        { toFun := fun g => g.comp (LinearMap.ker π).subtype, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective compπ := fun _ _ h => by
        ext x; obtain ⟨y, rfl⟩ := hπ x; exact LinearMap.congr_fun h y
      have hker_eq : LinearMap.range compπ = LinearMap.ker compι := by
        ext f; constructor
        · rintro ⟨_, rfl⟩; ext ⟨_, hx⟩; simp [compπ, compι, LinearMap.mem_ker.mp hx]
        · intro hf; refine ⟨(Submodule.liftQ (LinearMap.ker π) f fun x hx =>
            LinearMap.congr_fun (LinearMap.mem_ker.mp hf) ⟨x, hx⟩).comp
              (π.quotKerEquivOfSurjective hπ).symm.toLinearMap, ?_⟩
          apply LinearMap.ext; intro y
          dsimp only [compπ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          rw [← LinearMap.quotKerEquivOfSurjective_apply_mk π hπ y, LinearEquiv.symm_apply_apply]; rfl
      have hF_hom : Module.finrank K ((Fin a → R) →ₗ[R] R) = 9 * a := by rw [hom_free_finrank, R_finrank eB]
      have hrk := LinearMap.finrank_range_add_finrank_ker compι
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ← hker_eq, LinearMap.finrank_range_of_inj hinj, hF_hom] at hrk
      linarith
    have hdim_eq : a + b + a' + b' = 9 * a := by
      have hF : Module.finrank K (Fin a → R) = 9 * a := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, R_finrank eB, mul_comm]
      have hπK : Function.Surjective (π.restrictScalars K) := hπ
      have h1 := LinearMap.finrank_range_add_finrank_ker (π.restrictScalars K)
      rw [LinearMap.range_eq_top.mpr hπK, finrank_top] at h1
      have hN : a + b = Module.finrank K N := Submodule.finrank_quotient_add_finrank _
      have hN' : a' + b' = Module.finrank K N' := Submodule.finrank_quotient_add_finrank _
      linarith [show Module.finrank K (LinearMap.ker (π.restrictScalars K)) = Module.finrank K N' from rfl]
    have ha1 : 4 * a ≤ d := bound_a eB (N := N)
    have ha2 : 4 * a' ≤ d' := bound_a eB (N := N')
    have hb1 : 4 * b ≤ 8 * a + d := bound_b eB hm2N
    have hb2 : 4 * b' ≤ 8 * a' + d' := bound_b eB hm2N'
    have h4a' : 4 * a' = 5 * a := by omega
    exact (Nat.Coprime.pow_left _ (by norm_num : Nat.Coprime 4 5)).dvd_of_dvd_mul_left
      (by rw [← h4a', pow_succ']; exact mul_dvd_mul_left 4 hdiv')

private lemma no_ext_implies_proj (eB : R ≃ₐ[K] B₉ K) (M : Type) [AddCommGroup M] [Module R M]
    [Module.Finite R M]
    (hnone : ∀ i > 0, @Subsingleton (@Ext (ModuleCat.{0} R) _ _
      (HasExt.standard _) (ModuleCat.of _ M) (ModuleCat.of _ R) i)) :
    Module.Projective R M := by
  let _ : Module K M := Module.compHom M (algebraMap K R)
  have : IsScalarTower K R M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite K R := R_finite eB
  obtain ⟨π₀, hπ₀, hker₀⟩ := step_cover eB (N := M)
  let N₁ := LinearMap.ker π₀
  have hm2N₁ := m2_ker_sub eB hker₀
  obtain ⟨hExtN₁, _⟩ := ext_shift π₀ hπ₀ hnone
  have : Module.Finite K N₁ := Module.Finite.of_injective (N₁.subtype.restrictScalars K) Subtype.coe_injective
  have : Module.Finite R N₁ := Module.Finite.of_restrictScalars_finite K R N₁
  have ha₁ : Module.finrank K (N₁ ⧸ (mIdeal eB • (⊤ : Submodule R N₁)).restrictScalars K) = 0 := by
    by_contra hne; have hpos := Nat.pos_of_ne_zero hne
    have hle := Nat.le_of_dvd hpos (div_finrank eB
      (Module.finrank K (N₁ ⧸ (mIdeal eB • (⊤ : Submodule R N₁)).restrictScalars K)) N₁ hExtN₁ hm2N₁)
    exact absurd hle (not_le.mpr (Nat.lt_pow_self (by norm_num : 1 < 4)))
  have : Subsingleton (N₁ ⧸ (mIdeal eB • (⊤ : Submodule R N₁)).restrictScalars K) :=
    Module.finrank_zero_iff.mp ha₁
  have hNm : mIdeal eB • (⊤ : Submodule R N₁) = ⊤ := eq_top_iff.mpr fun x _ =>
    (Submodule.Quotient.mk_eq_zero ((mIdeal eB • (⊤ : Submodule R N₁)).restrictScalars K)).mp (Subsingleton.elim _ _)
  have hN₁_bot : (⊤ : Submodule R N₁) = ⊥ := (nakayama eB ⊥ (by simpa using hNm)).symm
  have hker_bot : LinearMap.ker π₀ = ⊥ := eq_bot_iff.mpr fun x hx => by
    change x = 0
    have h0 : (⟨x, hx⟩ : N₁) ∈ (⊥ : Submodule R N₁) := hN₁_bot ▸ Submodule.mem_top
    exact congrArg Subtype.val ((Submodule.mem_bot R).mp h0)
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective π₀ ⟨LinearMap.ker_eq_bot.mp hker_bot, hπ₀⟩)

end Resolution
end OMA.P_mo_280578

theorem OMA.solution : type_of% @OMA.S_mo_280578.main := by
  intro K _ M _ _ _ _ _ hproj; by_contra hnone; push Not at hnone
  exact hproj (OMA.P_mo_280578.no_ext_implies_proj (R := OMA.S_mo_280578.B K) (OMA.P_mo_280578.equivB₉ K) M hnone)
