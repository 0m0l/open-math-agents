import OMAReductions.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R2
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.KrullDimension

/-!
# Proper integral model of a function field via projective closure

Constructs a proper integral model `Proj 𝒜 ⟶ Spec k` of bounded Krull dimension
for any finitely generated field extension `F / k`.
-/

-- Step LocalUniformization.local_uniformization_of_trdeg_le_three.R1.H2.R2.H1: hypothesis H1 of reduction LocalUniformization.local_uniformization_of_trdeg_le_three.R1.H2.R2
-- Credit: @illya-naumov

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Cardinal DirectSum

namespace ProjectiveClosure

section Helpers

private lemma topologicalKrullDim_le_of_iSup_eq_top {X : Type*} [TopologicalSpace X]
    {ι : Type*} (U : ι → Opens X) (hU : ⨆ i, U i = ⊤)
    {n : WithBot ℕ∞} (hn : ∀ i, topologicalKrullDim (U i) ≤ n) :
    topologicalKrullDim X ≤ n := by
  rw [topologicalKrullDim, Order.krullDim]
  refine iSup_le fun l => ?_
  obtain ⟨x, hx⟩ := l.head.isIrreducible.nonempty
  have hxtop : x ∈ (⊤ : Opens X) := trivial
  rw [← hU, Opens.mem_iSup] at hxtop
  obtain ⟨i, hxi⟩ := hxtop
  have hmem : ∀ k, (Subtype.val ⁻¹' (l k : Set X)).Nonempty := fun k =>
    ⟨⟨x, hxi⟩, l.strictMono.monotone (Fin.zero_le k) hx⟩
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding (Subtype.val : U i → X)
    (U i).isOpen.isOpenEmbedding_subtypeVal
  let l' : LTSeries (IrreducibleCloseds (U i)) :=
    { length := l.length
      toFun := fun k => e.symm ⟨l k, hmem k⟩
      step := fun k => by
        change e.symm ⟨l k.castSucc, hmem k.castSucc⟩ < e.symm ⟨l k.succ, hmem k.succ⟩
        rw [← e.lt_iff_lt, e.apply_symm_apply, e.apply_symm_apply]
        exact l.step k }
  exact (Order.LTSeries.length_le_krullDim l').trans (hn i)

private lemma ringKrullDim_le_trdeg_of_ringHom (k R F : Type) [Field k] [CommRing R] [IsDomain R]
    [Field F] [Algebra k F] (φ : k →+* R) (hφ : φ.FiniteType) (ψ : R →+* F)
    (hψ : Function.Injective ψ) (hcomm : ψ.comp φ = algebraMap k F)
    (htr : Algebra.trdeg k F ≤ 3) :
    ringKrullDim R ≤ 3 := by
  let : Algebra k R := φ.toAlgebra
  have : Algebra.FiniteType k R := hφ
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k R
  have hle : ringKrullDim R ≤ s := by
    let : Algebra (MvPolynomial (Fin s) k) R := g.toRingHom.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin s) k) R := ⟨hint⟩
    have hmono : StrictMono (PrimeSpectrum.comap g.toRingHom) := fun I J hIJ =>
      Ideal.IsIntegral.comap_lt_comap (R := MvPolynomial (Fin s) k) (A := R) hIJ
    calc
      ringKrullDim R ≤ ringKrullDim (MvPolynomial (Fin s) k) :=
        Order.krullDim_le_of_strictMono _ hmono
      _ = ringKrullDim k + Nat.card (Fin s) := MvPolynomial.ringKrullDim_of_isNoetherianRing
      _ = s := by simp [ringKrullDim_eq_zero_of_field]
  let ψ_alg : R →ₐ[k] F :=
    { ψ with commutes' := fun r => RingHom.congr_fun hcomm r }
  have hcard : (s : Cardinal) ≤ (3 : ℕ) := by
    calc
      (s : Cardinal) = #(Fin s) := by simp
      _ = Algebra.trdeg k (MvPolynomial (Fin s) k) := by
        rw [MvPolynomial.trdeg_of_isDomain]; simp
      _ ≤ Algebra.trdeg k R := trdeg_le_of_injective g hinj
      _ ≤ Algebra.trdeg k F := trdeg_le_of_injective ψ_alg hψ
      _ ≤ (3 : ℕ) := by simpa using htr
  exact hle.trans (by exact_mod_cast (Nat.cast_le.mp hcard : s ≤ 3))

end Helpers

section GradedClosure

noncomputable section

variable (k F : Type) [Field k] [Field F] [Algebra k F] (s : Finset F)

private def genSubmod : Submodule k F :=
  Submodule.span k (insert (1 : F) (s : Set F))

private lemma one_mem_genSubmod : (1 : F) ∈ genSubmod k F s :=
  Submodule.subset_span (Set.mem_insert 1 _)

private lemma mem_genSubmod_of_mem {a : F} (ha : a ∈ s) : a ∈ genSubmod k F s :=
  Submodule.subset_span (Set.mem_insert_of_mem 1 ha)

private lemma genSubmod_pow_add (d e : ℕ) :
    genSubmod k F s ^ d * genSubmod k F s ^ e = genSubmod k F s ^ (d + e) := by
  rcases eq_or_ne e 0 with rfl | he
  · rw [Submodule.pow_zero, Submodule.mul_one, add_zero]
  · exact (Submodule.pow_add (genSubmod k F s) he).symm

private lemma genSubmod_pow_le_succ (d : ℕ) :
    genSubmod k F s ^ d ≤ genSubmod k F s ^ (d + 1) := by
  rw [Submodule.pow_succ]
  calc
    genSubmod k F s ^ d = genSubmod k F s ^ d * 1 := (Submodule.mul_one _).symm
    _ ≤ genSubmod k F s ^ d * genSubmod k F s :=
      Submodule.mul_le.mpr fun a ha b hb =>
        Submodule.mul_mem_mul ha (Submodule.one_le.mpr (one_mem_genSubmod k F s) hb)

private lemma genSubmod_pow_mono {d e : ℕ} (h : d ≤ e) :
    genSubmod k F s ^ d ≤ genSubmod k F s ^ e :=
  monotone_nat_of_le_succ (genSubmod_pow_le_succ k F s) h

private lemma mem_genSubmod_pow_of_mem_adjoin {x : F} (hx : x ∈ Algebra.adjoin k (s : Set F)) :
    ∃ d : ℕ, x ∈ genSubmod k F s ^ d := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact ⟨1, by rw [Submodule.pow_one]; exact mem_genSubmod_of_mem k F s hy⟩
  | algebraMap r => exact ⟨0, by rw [Submodule.pow_zero]; exact Submodule.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨dx, hdx⟩ := hx
    obtain ⟨dy, hdy⟩ := hy
    exact ⟨max dx dy, add_mem
      (genSubmod_pow_mono k F s (le_max_left dx dy) hdx)
      (genSubmod_pow_mono k F s (le_max_right dx dy) hdy)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨dx, hdx⟩ := hx
    obtain ⟨dy, hdy⟩ := hy
    exact ⟨dx + dy, genSubmod_pow_add k F s dx dy ▸ Submodule.mul_mem_mul hdx hdy⟩

private lemma genSubmod_pow_le_adjoin (d : ℕ) :
    genSubmod k F s ^ d ≤ (Algebra.adjoin k (s : Set F)).toSubmodule := by
  induction d with
  | zero =>
    rw [Submodule.pow_zero, Submodule.one_le]
    exact Subalgebra.one_mem _
  | succ d ih =>
    rw [Submodule.pow_succ]
    refine Submodule.mul_le.mpr fun a ha b hb => ?_
    have ha' : a ∈ Algebra.adjoin k (s : Set F) := ih ha
    have hb' : b ∈ Algebra.adjoin k (s : Set F) := by
      refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ => add_mem)
        (fun r _ _ hc => Subalgebra.smul_mem _ hc r) hb
      rintro y (rfl | hy)
      · exact Subalgebra.one_mem _
      · exact Algebra.subset_adjoin hy
    exact Subalgebra.mul_mem _ ha' hb'

private def HomogClosure : Subalgebra k (Polynomial F) where
  carrier := { f : Polynomial F | ∀ d : ℕ, f.coeff d ∈ genSubmod k F s ^ d }
  mul_mem' {f g} hf hg d := by
    rw [Polynomial.coeff_mul]
    refine Submodule.sum_mem _ fun ij hij => ?_
    have hij' : ij.1 + ij.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [← hij', ← genSubmod_pow_add]
    exact Submodule.mul_mem_mul (hf ij.1) (hg ij.2)
  one_mem' d := by
    rw [Polynomial.coeff_one]
    split_ifs with h
    · subst h; rw [Submodule.pow_zero]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
    · exact Submodule.zero_mem _
  add_mem' {f g} hf hg d := by
    rw [Polynomial.coeff_add]
    exact Submodule.add_mem _ (hf d) (hg d)
  zero_mem' d := by
    rw [Polynomial.coeff_zero]
    exact Submodule.zero_mem _
  algebraMap_mem' r d := by
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split_ifs with h
    · subst h; rw [Submodule.pow_zero]; exact Submodule.algebraMap_mem r
    · exact Submodule.zero_mem _

private def homogGrade (d : ℕ) : Submodule k (HomogClosure k F s) where
  carrier := { f | ∀ n : ℕ, n ≠ d → f.1.coeff n = 0 }
  add_mem' {f g} hf hg n hn := by simp [hf n hn, hg n hn]
  zero_mem' n _ := by simp
  smul_mem' r f hf n hn := by simp [hf n hn]

private lemma monomial_mem_homogClosure {d : ℕ} {c : F} (hc : c ∈ genSubmod k F s ^ d) :
    Polynomial.monomial d c ∈ HomogClosure k F s := by
  intro n
  rw [Polynomial.coeff_monomial]
  split_ifs with h
  · exact h ▸ hc
  · exact Submodule.zero_mem _

private def homogComp (f : HomogClosure k F s) (d : ℕ) : homogGrade k F s d :=
  ⟨⟨Polynomial.monomial d (f.1.coeff d), monomial_mem_homogClosure k F s (f.2 d)⟩,
    fun n hn => by simp [Polynomial.coeff_monomial, hn.symm]⟩

private lemma homogGrade_eq_monomial {d : ℕ} {f : HomogClosure k F s}
    (hf : f ∈ homogGrade k F s d) :
    f.1 = Polynomial.monomial d (f.1.coeff d) := by
  ext n
  rw [Polynomial.coeff_monomial]
  split_ifs with h
  · rw [h]
  · exact hf n (Ne.symm h)

private instance : SetLike.GradedMonoid (homogGrade k F s) where
  one_mem n hn := by simp [Polynomial.coeff_one, hn]
  mul_mem {d e f g} hf hg n hn := by
    change (f.1 * g.1).coeff n = 0
    rw [homogGrade_eq_monomial k F s hf, homogGrade_eq_monomial k F s hg,
      Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial]
    simp [hn.symm]

private def homogDecomposeFun (f : HomogClosure k F s) : ⨁ d, homogGrade k F s d :=
  ∑ d ∈ f.1.support,
    DirectSum.of (fun d => ↥(homogGrade k F s d)) d (homogComp k F s f d)

private lemma homogDecomposeFun_apply (f : HomogClosure k F s) (n : ℕ) :
    homogDecomposeFun k F s f n = homogComp k F s f n := by
  classical
  dsimp only [homogDecomposeFun]
  rw [DFinsupp.finsetSum_apply]
  by_cases hn : n ∈ f.1.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; simp [DirectSum.of_apply, hbn]
    · intro hn'; exact (hn' hn).elim
  · rw [Finset.sum_eq_zero]
    · apply Subtype.ext; apply Subtype.ext
      have hcn : f.1.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      simp [homogComp, hcn]
    · intro b hb
      rw [DirectSum.of_apply]
      split_ifs with hbn
      · exact (hn (hbn ▸ hb)).elim
      · rfl

private def homogDecomposeAddHom :
    HomogClosure k F s →+ ⨁ d, homogGrade k F s d where
  toFun := homogDecomposeFun k F s
  map_zero' := by
    apply DFinsupp.ext; intro n
    rw [homogDecomposeFun_apply]
    apply Subtype.ext; apply Subtype.ext
    simp [homogComp]
  map_add' f g := by
    apply DFinsupp.ext; intro n
    simp only [DirectSum.add_apply, homogDecomposeFun_apply]
    apply Subtype.ext; apply Subtype.ext
    simp [homogComp, map_add]

private instance : GradedAlgebra (homogGrade k F s) where
  decompose' := homogDecomposeAddHom k F s
  left_inv f := by
    apply Subtype.ext
    change ((DirectSum.coeAddMonoidHom (homogGrade k F s))
      (homogDecomposeFun k F s f) : HomogClosure k F s).1 = f.1
    simp only [homogDecomposeFun, map_sum, DirectSum.coeAddMonoidHom_of,
      AddSubmonoidClass.coe_finsetSum]
    exact Polynomial.sum_monomial_eq f.1
  right_inv x := by
    classical
    induction x using DirectSum.induction_on with
    | zero => simp
    | of d y =>
      apply DFinsupp.ext; intro n
      rw [DirectSum.coeAddMonoidHom_of]
      change homogDecomposeFun k F s y.1 n = _
      rw [homogDecomposeFun_apply]
      by_cases hnd : n = d
      · subst hnd
        rw [DirectSum.of_eq_same]
        apply Subtype.ext; apply Subtype.ext
        exact (homogGrade_eq_monomial k F s y.2).symm
      · simp only [DirectSum.of_apply]
        rw [dif_neg (Ne.symm hnd)]
        apply Subtype.ext; apply Subtype.ext
        simp [homogComp, y.2 n hnd]
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy]

private def varT : HomogClosure k F s :=
  ⟨Polynomial.X, fun d => by
    rw [Polynomial.coeff_X]
    split_ifs with h
    · subst h; rw [Submodule.pow_one]; exact one_mem_genSubmod k F s
    · exact Submodule.zero_mem _⟩

private lemma varT_mem_grade_one : varT k F s ∈ homogGrade k F s 1 := fun n hn => by
  simp [varT, Polynomial.coeff_X, hn.symm]

private lemma varT_ne_zero : varT k F s ≠ 0 := by
  intro h
  have := congrArg (fun x : HomogClosure k F s => x.1.coeff 1) h
  simp [varT] at this

private def homogGen : Option s → HomogClosure k F s
  | none => varT k F s
  | some a => ⟨Polynomial.C a.1 * Polynomial.X, fun d => by
    rw [Polynomial.coeff_C_mul_X]
    split_ifs with h
    · subst h; rw [Submodule.pow_one]; exact mem_genSubmod_of_mem k F s a.2
    · exact Submodule.zero_mem _⟩

private lemma homogGen_mem_grade_one (i : Option s) :
    homogGen k F s i ∈ homogGrade k F s 1 := by
  cases i with
  | none => exact varT_mem_grade_one k F s
  | some a =>
    intro n hn
    simp [homogGen, Polynomial.coeff_C_mul, Polynomial.coeff_X, hn.symm]

private def ringHomToZero : k →+* homogGrade k F s 0 where
  toFun r := ⟨algebraMap k (HomogClosure k F s) r, fun n hn => by
    simp [Polynomial.algebraMap_apply, Polynomial.coeff_C, hn]⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private def zeroRingEquiv : k ≃+* homogGrade k F s 0 :=
  RingEquiv.ofBijective (ringHomToZero k F s) ⟨by
    intro x y h
    have := congrArg (fun z : homogGrade k F s 0 => (z.1.1.coeff 0)) h
    simpa [ringHomToZero, Polynomial.algebraMap_apply] using this, by
    intro z
    have hc : z.1.1.coeff 0 ∈ genSubmod k F s ^ 0 := z.1.2 0
    rw [Submodule.pow_zero, Submodule.mem_one] at hc
    obtain ⟨r, hr⟩ := hc
    refine ⟨r, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    rw [homogGrade_eq_monomial k F s z.2]
    ext n
    change (algebraMap k (Polynomial F) r).coeff n = (Polynomial.monomial 0 (z.1.1.coeff 0)).coeff n
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C, Polynomial.coeff_monomial, hr]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 h1.symm).elim
    · exact (h1 h2.symm).elim
    · rfl⟩

private lemma monomial_mem_adjoin {d : ℕ} {c : F} (hc : c ∈ genSubmod k F s ^ d) :
    (⟨Polynomial.monomial d c, monomial_mem_homogClosure k F s hc⟩ : HomogClosure k F s) ∈
      Algebra.adjoin (homogGrade k F s 0) (Set.range (homogGen k F s)) := by
  induction hc using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    exact Subalgebra.algebraMap_mem _ (ringHomToZero k F s r)
  | add x y i hx hy ihx ihy =>
    have hadd : (⟨Polynomial.monomial i (x + y),
        monomial_mem_homogClosure k F s (add_mem hx hy)⟩ : HomogClosure k F s) =
        ⟨Polynomial.monomial i x, monomial_mem_homogClosure k F s hx⟩ +
        ⟨Polynomial.monomial i y, monomial_mem_homogClosure k F s hy⟩ := by
      apply Subtype.ext
      exact map_add (Polynomial.monomial i) x y
    rw [hadd]
    exact add_mem ihx ihy
  | mem_mul m hm i x hx ihx =>
    have hm_mem : (⟨Polynomial.monomial 1 m, monomial_mem_homogClosure k F s
        (by rw [Submodule.pow_one]; exact hm)⟩ : HomogClosure k F s) ∈
        Algebra.adjoin (homogGrade k F s 0) (Set.range (homogGen k F s)) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
      · rintro y (rfl | hy)
        · have heq : (⟨Polynomial.monomial 1 (1 : F), monomial_mem_homogClosure k F s
              (by rw [Submodule.pow_one]; exact one_mem_genSubmod k F s)⟩ : HomogClosure k F s) =
              homogGen k F s none := by
            apply Subtype.ext
            change Polynomial.monomial 1 (1 : F) = Polynomial.X
            rw [← Polynomial.C_mul_X_eq_monomial, Polynomial.C_1, one_mul]
          rw [heq]
          exact Algebra.subset_adjoin ⟨none, rfl⟩
        · have heq : (⟨Polynomial.monomial 1 y, monomial_mem_homogClosure k F s
              (by rw [Submodule.pow_one]; exact mem_genSubmod_of_mem k F s hy)⟩ :
              HomogClosure k F s) = homogGen k F s (some ⟨y, hy⟩) := by
            apply Subtype.ext; simp [homogGen, Polynomial.C_mul_X_eq_monomial]
          rw [heq]
          exact Algebra.subset_adjoin ⟨some ⟨y, hy⟩, rfl⟩
      · have h0 : (⟨Polynomial.monomial 1 (0 : F), monomial_mem_homogClosure k F s
            (Submodule.zero_mem _)⟩ : HomogClosure k F s) = 0 := by
          apply Subtype.ext; simp
        rw [h0]
        exact zero_mem _
      · intro a b ha_mem hb_mem ha hb
        have hadd : (⟨Polynomial.monomial 1 (a + b), monomial_mem_homogClosure k F s
            (by rw [Submodule.pow_one]; exact add_mem ha_mem hb_mem)⟩ : HomogClosure k F s) =
            ⟨Polynomial.monomial 1 a, monomial_mem_homogClosure k F s
              (by rw [Submodule.pow_one]; exact ha_mem)⟩ +
            ⟨Polynomial.monomial 1 b, monomial_mem_homogClosure k F s
              (by rw [Submodule.pow_one]; exact hb_mem)⟩ := by
          apply Subtype.ext; exact map_add (Polynomial.monomial 1) a b
        rw [hadd]
        exact add_mem ha hb
      · intro r a ha_mem ha
        have ha' : a ∈ genSubmod k F s := ha_mem
        have hsmul : (⟨Polynomial.monomial 1 (r • a), monomial_mem_homogClosure k F s
            (by rw [Submodule.pow_one]; exact Submodule.smul_mem _ r ha')⟩ :
            HomogClosure k F s) = (ringHomToZero k F s r) •
            ⟨Polynomial.monomial 1 a, monomial_mem_homogClosure k F s
              (by rw [Submodule.pow_one]; exact ha')⟩ := by
          apply Subtype.ext
          change Polynomial.monomial 1 (r • a) =
            (algebraMap k (Polynomial F) r) * Polynomial.monomial 1 a
          rw [Algebra.smul_def, Polynomial.algebraMap_apply,
            Polynomial.C_mul_monomial, mul_comm]
        rw [hsmul]
        exact Subalgebra.smul_mem _ ha (ringHomToZero k F s r)
    have hpow : m * x ∈ genSubmod k F s ^ i.succ := by
      rw [Nat.succ_eq_add_one, add_comm i 1, ← genSubmod_pow_add, Submodule.pow_one]
      exact Submodule.mul_mem_mul hm hx
    have hmul : (⟨Polynomial.monomial i.succ (m * x),
        monomial_mem_homogClosure k F s hpow⟩ : HomogClosure k F s) =
        ⟨Polynomial.monomial 1 m, monomial_mem_homogClosure k F s
          (by rw [Submodule.pow_one]; exact hm)⟩ *
        ⟨Polynomial.monomial i x, monomial_mem_homogClosure k F s hx⟩ := by
      apply Subtype.ext
      simp [Polynomial.monomial_mul_monomial, add_comm 1 i]
    rw [hmul]
    exact mul_mem hm_mem ihx

private lemma adjoin_homogGen_eq_top :
    Algebra.adjoin (homogGrade k F s 0) (Set.range (homogGen k F s)) = ⊤ := by
  rw [eq_top_iff]
  rintro f -
  have hf : f = ∑ d ∈ f.1.support, (homogComp k F s f d : HomogClosure k F s) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (Polynomial.sum_monomial_eq f.1).symm
  rw [hf]
  exact sum_mem fun d _ => monomial_mem_adjoin k F s (f.2 d)

private lemma algebra_finiteType_homogClosure :
    Algebra.FiniteType (homogGrade k F s 0) (HomogClosure k F s) := by
  classical
  refine ⟨⟨Finset.univ.image (homogGen k F s), ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact adjoin_homogGen_eq_top k F s

private def evalOne : HomogClosure k F s →+* F :=
  (Polynomial.evalRingHom 1).comp (Subalgebra.val (HomogClosure k F s)).toRingHom

private lemma evalOne_algebraMap (r : k) :
    evalOne k F s (algebraMap k (HomogClosure k F s) r) = algebraMap k F r := by
  simp [evalOne, Polynomial.algebraMap_apply]

private lemma evalOne_homogGen_ne_zero (hs : ∀ a ∈ s, a ≠ 0) (i : Option s) :
    evalOne k F s (homogGen k F s i) ≠ 0 := by
  cases i with
  | none => simp [evalOne, homogGen, varT]
  | some a =>
    change Polynomial.eval 1 (Polynomial.C a.1 * Polynomial.X) ≠ 0
    simp [hs a.1 a.2]

private def awayToField {g : HomogClosure k F s} (hg1 : evalOne k F s g ≠ 0) :
    HomogeneousLocalization.Away (homogGrade k F s) g →+* F :=
  (IsLocalization.Away.lift (g := evalOne k F s) g hg1.isUnit).comp
    (algebraMap (HomogeneousLocalization.Away (homogGrade k F s) g) (Localization.Away g))

private lemma awayToField_fromZero {g : HomogClosure k F s} (hg1 : evalOne k F s g ≠ 0) (r : k) :
    awayToField k F s hg1 (HomogeneousLocalization.fromZeroRingHom _ _ (ringHomToZero k F s r)) =
      algebraMap k F r := by
  have hval : (HomogeneousLocalization.fromZeroRingHom (homogGrade k F s) (.powers g)
      (ringHomToZero k F s r)).val =
      algebraMap (HomogClosure k F s) (Localization.Away g)
        (algebraMap k (HomogClosure k F s) r) := by
    change (HomogeneousLocalization.mk ⟨0, ringHomToZero k F s r, 1, one_mem _⟩).val = _
    rw [HomogeneousLocalization.val_mk, ← Localization.mk_one_eq_algebraMap]
    congr 1
  rw [awayToField, RingHom.coe_comp, Function.comp_apply,
    HomogeneousLocalization.algebraMap_apply, hval, IsLocalization.Away.lift_eq]
  exact evalOne_algebraMap k F s r

private lemma awayToField_mk {g : HomogClosure k F s} (hg : g ∈ homogGrade k F s 1)
    (hg1 : evalOne k F s g ≠ 0) (n : ℕ) (a : HomogClosure k F s) (ha : a ∈ homogGrade k F s n) :
    awayToField k F s hg1 (HomogeneousLocalization.Away.mk (homogGrade k F s) hg n a
      (by simpa using ha)) * (evalOne k F s g) ^ n = evalOne k F s a := by
  have h1 : (HomogeneousLocalization.Away.mk (homogGrade k F s) hg n a
      (by simpa using ha)).val *
      algebraMap (HomogClosure k F s) (Localization.Away g) (g ^ n) =
      algebraMap (HomogClosure k F s) (Localization.Away g) a := by
    rw [HomogeneousLocalization.Away.val_mk, ← Localization.mk_one_eq_algebraMap,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm]⟩
  have h2 := congrArg (IsLocalization.Away.lift (g := evalOne k F s) g hg1.isUnit) h1
  simpa [awayToField, map_mul, map_pow, IsLocalization.Away.lift_eq] using h2

private lemma awayToField_injective {g : HomogClosure k F s} (hg : g ∈ homogGrade k F s 1)
    (hg1 : evalOne k F s g ≠ 0) :
    Function.Injective (awayToField k F s hg1) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (homogGrade k F s) hg z
  have ha' : a ∈ homogGrade k F s n := by simpa using ha
  have hmul := awayToField_mk k F s hg hg1 n a ha'
  rw [hz, zero_mul] at hmul
  have ha_eq := homogGrade_eq_monomial k F s ha'
  have hev : evalOne k F s a = a.1.coeff n := by
    dsimp [evalOne]
    rw [ha_eq]
    simp
  have hcoeff : a.1.coeff n = 0 := by rw [← hev, ← hmul]
  have ha0 : a = 0 := by
    apply Subtype.ext
    rw [ha_eq, hcoeff, Polynomial.monomial_zero_right, Subalgebra.coe_zero]
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.val_zero, ha0, Localization.mk_zero]

private def zeroCatIso :
    CommRingCat.of k ≅ CommRingCat.of (homogGrade k F s 0) where
  hom := CommRingCat.ofHom (R := k) (S := ↥(homogGrade k F s 0))
    (zeroRingEquiv k F s : k →+* ↥(homogGrade k F s 0))
  inv := CommRingCat.ofHom (R := ↥(homogGrade k F s 0)) (S := k)
    ((zeroRingEquiv k F s).symm : ↥(homogGrade k F s 0) →+* k)
  hom_inv_id := CommRingCat.hom_ext (RingHom.ext fun x => (zeroRingEquiv k F s).symm_apply_apply x)
  inv_hom_id := CommRingCat.hom_ext (RingHom.ext fun x => (zeroRingEquiv k F s).apply_symm_apply x)

private def fromZeroCatHom (g : HomogClosure k F s) :
    CommRingCat.of (homogGrade k F s 0) ⟶
      CommRingCat.of (HomogeneousLocalization.Away (homogGrade k F s) g) :=
  CommRingCat.ofHom (R := ↥(homogGrade k F s 0))
    (S := HomogeneousLocalization.Away (homogGrade k F s) g)
    (HomogeneousLocalization.fromZeroRingHom (homogGrade k F s) (.powers g))

end

end GradedClosure

section EssFinite

noncomputable section

variable (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]

private lemma adjoin_erase_zero :
    letI := Classical.decEq F
    Algebra.adjoin k (((Algebra.EssFiniteType.finset k F).erase 0 : Finset F) : Set F) =
      Algebra.EssFiniteType.subalgebra k F := by
  classical
  apply le_antisymm
  · exact Algebra.adjoin_mono (by simp)
  · rw [Algebra.EssFiniteType.subalgebra, Algebra.adjoin_le_iff]
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact zero_mem _
    · exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx0, hx⟩))

private def awayVarTIsoSubalgebra :
    letI := Classical.decEq F
    let s := (Algebra.EssFiniteType.finset k F).erase 0
    HomogeneousLocalization.Away (homogGrade k F s) (varT k F s) ≃+*
      Algebra.EssFiniteType.subalgebra k F := by
  classical
  let s := (Algebra.EssFiniteType.finset k F).erase 0
  have hg1 : evalOne k F s (varT k F s) ≠ 0 := by simp [evalOne, varT]
  let f : HomogeneousLocalization.Away (homogGrade k F s) (varT k F s) →+*
      Algebra.EssFiniteType.subalgebra k F :=
    (awayToField k F s hg1).codRestrict _ fun z => by
      obtain ⟨n, a, ha, rfl⟩ :=
        HomogeneousLocalization.Away.mk_surjective (homogGrade k F s) (varT_mem_grade_one k F s) z
      have ha' : a ∈ homogGrade k F s n := by simpa using ha
      have hmul := awayToField_mk k F s (varT_mem_grade_one k F s) hg1 n a ha'
      have hT1 : evalOne k F s (varT k F s) = 1 := by simp [evalOne, varT]
      rw [hT1, one_pow, mul_one] at hmul
      rw [hmul]
      have ha_eq := homogGrade_eq_monomial k F s ha'
      have hev : evalOne k F s a = a.1.coeff n := by
        dsimp [evalOne]
        rw [ha_eq]
        simp
      rw [hev, ← adjoin_erase_zero k F]
      exact genSubmod_pow_le_adjoin k F s n (a.2 n)
  exact RingEquiv.ofBijective f ⟨fun x y h =>
    awayToField_injective k F s (varT_mem_grade_one k F s) hg1 (congrArg Subtype.val h), by
    rintro ⟨y, hy⟩
    rw [← adjoin_erase_zero k F] at hy
    obtain ⟨d, hd⟩ := mem_genSubmod_pow_of_mem_adjoin k F s hy
    let a : HomogClosure k F s :=
      ⟨Polynomial.monomial d y, monomial_mem_homogClosure k F s hd⟩
    have ha : a ∈ homogGrade k F s d := fun n hn => by
      simp [a, Polynomial.coeff_monomial, hn.symm]
    refine ⟨HomogeneousLocalization.Away.mk (homogGrade k F s)
      (varT_mem_grade_one k F s) d a (by simpa using ha), Subtype.ext ?_⟩
    have hmul := awayToField_mk k F s (varT_mem_grade_one k F s) hg1 d a ha
    have hT1 : evalOne k F s (varT k F s) = 1 := by simp [evalOne, varT]
    rw [hT1, one_pow, mul_one] at hmul
    change awayToField k F s hg1 _ = y
    rw [hmul]
    simp [evalOne, a]⟩

end

end EssFinite

end ProjectiveClosure

theorem OMA.solution : OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R2.H1 := by
  classical
  intro k F _ _ _ _ p _ _ htrdeg
  let s : Finset F := (Algebra.EssFiniteType.finset k F).erase 0
  let S := ProjectiveClosure.HomogClosure k F s
  let 𝒜 := ProjectiveClosure.homogGrade k F s
  let X : Scheme := Proj 𝒜
  let e₀ : k ≃+* 𝒜 0 := ProjectiveClosure.zeroRingEquiv k F s
  have : Algebra.FiniteType (𝒜 0) S := ProjectiveClosure.algebra_finiteType_homogClosure k F s
  let π : X ⟶ Spec (.of k) :=
    Proj.toSpecZero 𝒜 ≫ Spec.map (ProjectiveClosure.zeroCatIso k F s).hom
  have hproper : IsProper π := by
    have : IsIso (Spec.map (ProjectiveClosure.zeroCatIso k F s).hom) := inferInstance
    have : IsFinite (Spec.map (ProjectiveClosure.zeroCatIso k F s).hom) := inferInstance
    infer_instance
  let T : S := ProjectiveClosure.varT k F s
  have hT_deg : T ∈ 𝒜 1 := ProjectiveClosure.varT_mem_grade_one k F s
  have hT_ne : T ≠ 0 := ProjectiveClosure.varT_ne_zero k F s
  let pt₀ : ProjectiveSpectrum 𝒜 :=
    { asHomogeneousIdeal := ⊥
      isPrime := Ideal.isPrime_bot
      not_irrelevant_le := fun h => hT_ne <| Ideal.mem_bot.mp <| h <| by
        rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
          DirectSum.decompose_of_mem_ne 𝒜 hT_deg one_ne_zero] }
  have hirred : IrreducibleSpace X :=
    { isPreirreducible_univ := by
        have hcl : closure ({pt₀} : Set (ProjectiveSpectrum 𝒜)) = Set.univ := by
          rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
            ProjectiveSpectrum.vanishingIdeal_singleton]
          exact ProjectiveSpectrum.zeroLocus_bot 𝒜
        change IsPreirreducible (Set.univ : Set (ProjectiveSpectrum 𝒜))
        rw [← hcl]
        exact isIrreducible_singleton.closure.isPreirreducible
      toNonempty := ⟨pt₀⟩ }
  have hred : IsReduced X := by
    have : ∀ i, IsReduced ((Proj.affineOpenCover 𝒜).openCover.X i) := fun i => by
      have hred_loc : _root_.IsReduced (HomogeneousLocalization.Away 𝒜 (i.2 : S)) := by
        by_cases hi : (i.2 : S) = 0
        · have : Subsingleton (HomogeneousLocalization.Away 𝒜 (i.2 : S)) :=
            HomogeneousLocalization.subsingleton 𝒜 ⟨1, by simp [hi]⟩
          infer_instance
        · have hle : Submonoid.powers (i.2 : S) ≤ nonZeroDivisors S :=
            Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hi)
          have : IsDomain (Localization.Away (i.2 : S)) :=
            IsLocalization.isDomain_localization hle
          have hinj : Function.Injective (algebraMap (HomogeneousLocalization.Away 𝒜 (i.2 : S))
              (Localization.Away (i.2 : S))) := fun x y h =>
            HomogeneousLocalization.val_injective (𝒜 := 𝒜) (x := Submonoid.powers (i.2 : S))
              (by rwa [← HomogeneousLocalization.algebraMap_apply,
                ← HomogeneousLocalization.algebraMap_apply])
          exact isReduced_of_injective _ hinj
      change IsReduced (Spec (.of (HomogeneousLocalization.Away 𝒜 (i.2 : S))))
      exact (affine_isReduced_iff _).mpr hred_loc
    exact IsReduced.of_openCover X (Proj.affineOpenCover 𝒜).openCover
  have hintegral : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  let U : X.Opens := Proj.basicOpen 𝒜 T
  have hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen 𝒜 T hT_deg Nat.one_pos
  have hpt₀U : pt₀ ∈ U := by
    change T ∉ (⊥ : HomogeneousIdeal 𝒜)
    exact fun h => hT_ne (Ideal.mem_bot.mp h)
  have : Nonempty U := ⟨⟨pt₀, hpt₀U⟩⟩
  let isoAway : CommRingCat.of (HomogeneousLocalization.Away 𝒜 T) ≅ Γ(X, U) :=
    Proj.basicOpenIsoAway 𝒜 T hT_deg Nat.one_pos
  let e_T : HomogeneousLocalization.Away 𝒜 T ≃+* Algebra.EssFiniteType.subalgebra k F :=
    ProjectiveClosure.awayVarTIsoSubalgebra k F
  let toF_T : HomogeneousLocalization.Away 𝒜 T →+* F :=
    (Subalgebra.val (Algebra.EssFiniteType.subalgebra k F)).toRingHom.comp e_T.toRingHom
  let toF_U : Γ(X, U) →+* F := toF_T.comp isoAway.inv.hom
  let : Algebra (HomogeneousLocalization.Away 𝒜 T) F := toF_T.toAlgebra
  let : Algebra Γ(X, U) F := toF_U.toAlgebra
  have hfracA : IsFractionRing (Algebra.EssFiniteType.subalgebra k F) F := by
    have hloc := Algebra.EssFiniteType.isLocalization k F
    have hsub : Algebra.EssFiniteType.submonoid k F =
        nonZeroDivisors (Algebra.EssFiniteType.subalgebra k F) := by
      ext x
      simp [Algebra.EssFiniteType.submonoid, IsUnit.mem_submonoid_iff,
        mem_nonZeroDivisors_iff_ne_zero]
    rw [hsub] at hloc
    exact hloc
  have hfracT : IsFractionRing (HomogeneousLocalization.Away 𝒜 T) F :=
    IsFractionRing.of_ringEquiv_left e_T fun x => by
      change toF_T x = (Subalgebra.val _ (e_T x))
      rfl
  have hfracU : IsFractionRing Γ(X, U) F :=
    IsFractionRing.of_ringEquiv_left isoAway.commRingCatIsoToRingEquiv.symm fun x => by
      change toF_U x = toF_T (isoAway.inv.hom x)
      rfl
  have : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  let eAlg : X.functionField ≃ₐ[Γ(X, U)] F :=
    IsLocalization.algEquiv (nonZeroDivisors Γ(X, U)) X.functionField F
  let e : X.functionField ≃+* F := eAlg.toRingEquiv
  refine ⟨X, π, hintegral, hproper, e, ?_, ?_⟩
  · have hcov : ⨆ i : Option s, Proj.basicOpen 𝒜 (ProjectiveClosure.homogGen k F s i) = ⊤ :=
      Proj.iSup_basicOpen_eq_top' 𝒜 (ProjectiveClosure.homogGen k F s)
        (fun i => ⟨1, ProjectiveClosure.homogGen_mem_grade_one k F s i⟩)
        (ProjectiveClosure.adjoin_homogGen_eq_top k F s)
    refine ProjectiveClosure.topologicalKrullDim_le_of_iSup_eq_top _ hcov fun i => ?_
    set g := ProjectiveClosure.homogGen k F s i
    have hg : g ∈ 𝒜 1 := ProjectiveClosure.homogGen_mem_grade_one k F s i
    have hs_ne : ∀ a ∈ s, a ≠ 0 := fun a ha => (Finset.mem_erase.mp ha).1
    have hg1 : ProjectiveClosure.evalOne k F s g ≠ 0 :=
      ProjectiveClosure.evalOne_homogGen_ne_zero k F s hs_ne i
    let iso : (Proj.basicOpen 𝒜 g).toScheme ≅ Spec (.of (HomogeneousLocalization.Away 𝒜 g)) :=
      Proj.basicOpenIsoSpec 𝒜 g hg Nat.one_pos
    change topologicalKrullDim ↥(Proj.basicOpen 𝒜 g).toScheme ≤ 3
    rw [IsHomeomorph.topologicalKrullDim_eq _ iso.hom.homeomorph.isHomeomorph]
    change topologicalKrullDim (PrimeSpectrum (HomogeneousLocalization.Away 𝒜 g)) ≤ 3
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    have : IsDomain (HomogeneousLocalization.Away 𝒜 g) :=
      Function.Injective.isDomain (ProjectiveClosure.awayToField k F s hg1)
        (ProjectiveClosure.awayToField_injective k F s hg hg1)
    have hfin1 : (ProjectiveClosure.zeroCatIso k F s).hom.hom.FiniteType :=
      RingHom.FiniteType.of_surjective _ e₀.surjective
    have hfin2 : (ProjectiveClosure.fromZeroCatHom k F s g).hom.FiniteType :=
      RingHom.finiteType_algebraMap.mpr (HomogeneousLocalization.Away.finiteType g 1 hg)
    have hcomm_g : (ProjectiveClosure.awayToField k F s hg1).comp
        ((ProjectiveClosure.fromZeroCatHom k F s g).hom.comp
          (ProjectiveClosure.zeroCatIso k F s).hom.hom) = algebraMap k F :=
      RingHom.ext fun r => ProjectiveClosure.awayToField_fromZero k F s hg1 r
    exact ProjectiveClosure.ringKrullDim_le_trdeg_of_ringHom k (HomogeneousLocalization.Away 𝒜 g) F
      _ (hfin2.comp hfin1) (ProjectiveClosure.awayToField k F s hg1)
      (ProjectiveClosure.awayToField_injective k F s hg hg1) hcomm_g htrdeg
  · have hxU : genericPoint X ∈ U :=
      ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
    have hfrom : CategoryStruct.comp (X.fromSpecStalk (genericPoint X)) (Proj.toSpecZero 𝒜) =
        Spec.map (ProjectiveClosure.fromZeroCatHom k F s T ≫
          Proj.awayToSection 𝒜 T ≫ X.germToFunctionField U) := by
      rw [← U.fromSpecStalkOfMem_ι (genericPoint X) hxU, Category.assoc]
      have hι : U.ι = (Proj.basicOpenIsoSpec 𝒜 T hT_deg Nat.one_pos).hom ≫
          Proj.awayι 𝒜 T hT_deg Nat.one_pos := by
        simp [Proj.awayι]
        rfl
      rw [hι, Category.assoc, Proj.awayι_toSpecZero,
        Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec, Category.assoc,
        Scheme.Opens.fromSpecStalkOfMem_toSpecΓ_assoc, ← Spec.map_comp, ← Spec.map_comp]
      rfl
    dsimp only [π]
    rw [Category.assoc, ← Category.assoc (X.fromSpecStalk (genericPoint X)), hfrom]
    simp only [← Category.assoc, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext r
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      CommRingCat.hom_ofHom]
    have hcomm : e (X.germToFunctionField U (isoAway.hom
        (HomogeneousLocalization.fromZeroRingHom 𝒜 (.powers T) (e₀ r)))) =
        toF_T (HomogeneousLocalization.fromZeroRingHom 𝒜 (.powers T) (e₀ r)) := by
      have h1 : e (X.germToFunctionField U (isoAway.hom
          (HomogeneousLocalization.fromZeroRingHom 𝒜 (.powers T) (e₀ r)))) =
          eAlg (algebraMap Γ(X, U) X.functionField (isoAway.hom
            (HomogeneousLocalization.fromZeroRingHom 𝒜 (.powers T) (e₀ r)))) := rfl
      rw [h1, eAlg.commutes]
      change toF_U (isoAway.hom (HomogeneousLocalization.fromZeroRingHom 𝒜 (.powers T) (e₀ r))) = _
      simp [toF_U]
    change e (X.germToFunctionField U (Proj.awayToSection 𝒜 T
      (HomogeneousLocalization.fromZeroRingHom 𝒜 (.powers T) (e₀ r)))) = algebraMap k F r
    have heq : Proj.awayToSection 𝒜 T = isoAway.hom := rfl
    rw [heq, hcomm]
    change (Subalgebra.val _ (e_T (HomogeneousLocalization.fromZeroRingHom 𝒜 (.powers T) (e₀ r)))) =
      algebraMap k F r
    have hT1 : ProjectiveClosure.evalOne k F s T ≠ 0 := by
      dsimp only [T]
      simp [ProjectiveClosure.evalOne, ProjectiveClosure.varT]
    change ProjectiveClosure.awayToField k F s hT1
      (HomogeneousLocalization.fromZeroRingHom 𝒜 (.powers T) (e₀ r)) = algebraMap k F r
    exact ProjectiveClosure.awayToField_fromZero k F s hT1 r
