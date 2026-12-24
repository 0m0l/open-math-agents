import OMAStatements.S_arxiv_2208_01665
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2208_01665
open scoped TensorProduct

lemma reg {Λ G : Type} [CommRing Λ] [AddCommGroup G] [IsAddTorsionFree G] (g h : G) (hgh : g ≠ h)
    (f : AddMonoidAlgebra Λ G)
    (hf : f * AddMonoidAlgebra.single g 1 = f * AddMonoidAlgebra.single h 1) : f = 0 := by
  have key : ∀ y, f.coeff y = f.coeff (y + (g - h)) := by
    intro y
    have := congrArg (fun z : AddMonoidAlgebra Λ G => z.coeff (y + g)) hf
    simp only [AddMonoidAlgebra.coeff_mul_single_apply, mul_one] at this
    have e1 : y + g + -g = y := by abel
    have e2 : y + g + -h = y + (g - h) := by abel
    rw [e1, e2] at this
    exact this
  suffices hz : ∀ y, f.coeff y = 0 by
    apply AddMonoidAlgebra.coeff_injective
    exact Finsupp.ext hz
  intro y
  by_contra hy'
  have all : ∀ n : ℕ, f.coeff (y + n • (g - h)) = f.coeff y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, ← add_assoc, ← key, ih]
  have inj : Function.Injective (fun n : ℕ => y + n • (g - h)) := by
    intro a b hab
    have h1 : a • (g - h) = b • (g - h) := add_left_cancel hab
    exact (injective_nsmul_iff_not_isOfFinAddOrder.mpr (not_isOfFinAddOrder_of_isAddTorsionFree (sub_ne_zero.mpr hgh))) h1
  have : (Set.range (fun n : ℕ => y + n • (g - h))).Finite := by
    apply Set.Finite.subset f.coeff.support.finite_toSet
    rintro _ ⟨n, rfl⟩
    rw [Finset.mem_coe, Finsupp.mem_support_iff, all n]
    exact hy'
  exact (Set.infinite_range_of_injective inj) this

lemma tw {Λ : Type} [CommRing Λ] [Nontrivial Λ] {r : ℕ} (w : (Fin r → ℤ) ≃+ (Fin r → ℤ))
    (hw : w ≠ AddEquiv.refl _) (f : AddMonoidAlgebra Λ (Fin r → ℤ))
    (hf : ∀ a, a * f = f * AddMonoidAlgebra.mapDomainRingHom Λ w a) : f = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, w g ≠ g := by
    by_contra h
    push Not at h
    exact hw (AddEquiv.ext h)
  refine reg g (w g) hg.symm f ?_
  have := hf (AddMonoidAlgebra.single g 1)
  rw [mul_comm] at this
  simpa [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single] using this

lemma central {R : Type} [CommRing R] {N : RBimod R} (f : RBimodHom (regBimod R) N) (a : R) :
    f.toFun a = N.lsmul a (f.toFun (1 : R)) ∧ f.toFun a = N.rsmul a (f.toFun (1 : R)) := by
  constructor
  · have := f.map_lsmul' a (1 : R)
    have e : (regBimod R).lsmul a (1 : R) = a := mul_one a
    rwa [e] at this
  · have := f.map_rsmul' a (1 : R)
    have e : (regBimod R).rsmul a (1 : R) = a := one_mul a
    rwa [e] at this

lemma rext {R : Type} [CommRing R] {M N : RBimod R} (f g : RBimodHom M N)
    (h : f.toAddMonoidHom = g.toAddMonoidHom) : f = g := by
  cases f; cases g; congr

lemma lext {R : Type} [CommRing R] {Rs : Subring R} {M N : RBimod R} (f g : LBimodHom Rs M N)
    (h : f.toAddMonoidHom = g.toAddMonoidHom) : f = g := by
  cases f; cases g; congr

theorem frob (R : Type) [CommRing R] (F : FrobeniusData R) (M N : RBimod R) :
      (∃ e1 : RBimodHom (indBimod F.Rs M) N ≃ LBimodHom F.Rs M N,
        ∀ f m, (e1 f).toFun m = f.toFun (letI := lmoduleOfRBimod F.Rs M; (1 : R) ⊗ₜ[F.Rs] m)) ∧
      (∃ e2 : LBimodHom F.Rs M N ≃ RBimodHom M (indBimod F.Rs N),
        ∀ g m, (e2 g).toFun m =
          letI := lmoduleOfRBimod F.Rs N
          ∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] g.toFun (M.lsmul (F.b i) m)) := by
  letI iM : Module F.Rs M.carrier := lmoduleOfRBimod F.Rs M
  letI iN : Module F.Rs N.carrier := lmoduleOfRBimod F.Rs N
  have smM : ∀ (s : F.Rs) (m : M.carrier), s • m = M.lsmul s.1 m := fun _ _ => rfl
  have smN : ∀ (s : F.Rs) (m : N.carrier), s • m = N.lsmul s.1 m := fun _ _ => rfl
  have smR : ∀ (s : F.Rs) (x : R), s • x = s.1 * x := fun _ _ => rfl
  have sa : ∀ (f : Fin F.m → AddMonoid.End M.carrier) (m : M.carrier), (∑ j, f j) m = ∑ j, f j m :=
    fun f m => AddMonoidHom.finset_sum_apply (M := M.carrier) (N := M.carrier) f Finset.univ m
  constructor
  · let fwd : RBimodHom (indBimod F.Rs M) N → LBimodHom F.Rs M N := fun f =>
      { toFun := fun m => f.toFun ((1 : R) ⊗ₜ[F.Rs] m)
        map_zero' := by
          rw [TensorProduct.tmul_zero]; exact f.toAddMonoidHom.map_zero
        map_add' := fun x y => by
          rw [TensorProduct.tmul_add]; exact f.toAddMonoidHom.map_add _ _
        map_lsmul' := fun r hr m => by
          have h1 : (1 : R) ⊗ₜ[F.Rs] (M.lsmul r m) = (r * 1) ⊗ₜ[F.Rs] m := by
            have := (TensorProduct.smul_tmul (R := F.Rs) (⟨r, hr⟩ : F.Rs) (1 : R) m).symm
            exact this
          change f.toFun ((1 : R) ⊗ₜ[F.Rs] (M.lsmul r m)) = _
          rw [h1]
          exact f.map_lsmul' r ((1 : R) ⊗ₜ[F.Rs] m)
        map_rsmul' := fun r m => f.map_rsmul' r ((1 : R) ⊗ₜ[F.Rs] m) }
    let bi : LBimodHom F.Rs M N → (R →+ M.carrier →+ N.carrier) := fun g =>
      AddMonoidHom.mk' (fun x => (N.lsmul x : N.carrier →+ N.carrier).comp g.toAddMonoidHom)
        (fun x y => by
          ext m
          change N.lsmul (x + y) (g.toFun m) = N.lsmul x (g.toFun m) + N.lsmul y (g.toFun m)
          rw [map_add]; rfl)
    let inv0 : LBimodHom F.Rs M N → (R ⊗[F.Rs] M.carrier →+ N.carrier) := fun g =>
      TensorProduct.liftAddHom (bi g) (fun s x m => by
        change N.lsmul (s.1 * x) (g.toFun m) = N.lsmul x (g.toFun (M.lsmul s.1 m))
        rw [g.map_lsmul' s.1 s.2, mul_comm, map_mul]; rfl)
    have inv0t : ∀ g x m, inv0 g (x ⊗ₜ m) = N.lsmul x (g.toFun m) := fun _ _ _ => rfl
    let bwd : LBimodHom F.Rs M N → RBimodHom (indBimod F.Rs M) N := fun g =>
      { toAddMonoidHom := inv0 g
        map_lsmul' := fun r t => by
          change R ⊗[F.Rs] M.carrier at t
          change inv0 g ((indBimod F.Rs M).lsmul r t) = N.lsmul r (inv0 g t)
          induction t using TensorProduct.induction_on with
          | zero => repeat erw [map_zero]
          | tmul x y =>
            change N.lsmul (r * x) (g.toFun y) = N.lsmul r (N.lsmul x (g.toFun y))
            rw [map_mul]; rfl
          | add a b ha hb =>
            erw [map_add, map_add, ha, hb, map_add (inv0 g), map_add]
        map_rsmul' := fun r t => by
          change R ⊗[F.Rs] M.carrier at t
          change inv0 g ((indBimod F.Rs M).rsmul r t) = N.rsmul r (inv0 g t)
          induction t using TensorProduct.induction_on with
          | zero => repeat erw [map_zero]
          | tmul x y =>
            change N.lsmul x (g.toFun (M.rsmul r y)) = N.rsmul r (N.lsmul x (g.toFun y))
            rw [g.map_rsmul', N.lr_comm]
          | add a b ha hb =>
            erw [map_add, map_add, ha, hb, map_add (inv0 g), map_add] }
    refine ⟨⟨fwd, bwd, ?_, ?_⟩, fun f m => rfl⟩
    · intro f
      have : (bwd (fwd f)).toAddMonoidHom = f.toAddMonoidHom := by
        refine AddMonoidHom.ext fun t => ?_
        change R ⊗[F.Rs] M.carrier at t
        change inv0 (fwd f) t = f.toFun t
        induction t using TensorProduct.induction_on with
        | zero => rw [map_zero]; exact f.toAddMonoidHom.map_zero.symm
        | tmul x y =>
          rw [inv0t]
          change N.lsmul x (f.toFun ((1 : R) ⊗ₜ[F.Rs] y)) = _
          refine (f.map_lsmul' x ((1 : R) ⊗ₜ[F.Rs] y)).symm.trans ?_
          change f.toFun ((x * 1) ⊗ₜ[F.Rs] y) = _
          rw [mul_one]
        | add a b ha hb =>
          rw [map_add, ha, hb]; exact (f.toAddMonoidHom.map_add a b).symm
      exact rext _ _ this
    · intro g
      have : (fwd (bwd g)).toAddMonoidHom = g.toAddMonoidHom := by
        refine AddMonoidHom.ext fun m => ?_
        change N.lsmul 1 (g.toFun m) = g.toFun m
        rw [map_one]; rfl
      exact lext _ _ this
  · have bal : ∀ (s : F.Rs) (x : R) (n : N.carrier),
        (x * s.1) ⊗ₜ[F.Rs] n = x ⊗ₜ[F.Rs] (N.lsmul s.1 n) := by
      intro s x n
      rw [mul_comm]
      exact TensorProduct.smul_tmul s x n
    let fwd : LBimodHom F.Rs M N → RBimodHom M (indBimod F.Rs N) := fun g =>
      { toFun := fun m => ∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] g.toFun (M.lsmul (F.b i) m)
        map_zero' := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have : g.toFun (M.lsmul (F.b i) 0) = 0 := by
            rw [map_zero]; exact g.toAddMonoidHom.map_zero
          rw [this, TensorProduct.tmul_zero]
          try rfl
        map_add' := fun x y => by
          change (∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] g.toFun (M.lsmul (F.b i) (x + y))) =
            (∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] g.toFun (M.lsmul (F.b i) x))
            + (∑ i : Fin F.m, F.a i ⊗ₜ[F.Rs] g.toFun (M.lsmul (F.b i) y))
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← TensorProduct.tmul_add]
          congr 1
          rw [map_add]; exact g.toAddMonoidHom.map_add _ _
        map_lsmul' := fun x m => by
          have h1 : ∀ i, g.toFun (M.lsmul (F.b i) (M.lsmul x m))
              = ∑ j, (F.trace (F.b i * x * F.a j)) • g.toFun (M.lsmul (F.b j) m) := by
            intro i
            have e : M.lsmul (F.b i) (M.lsmul x m)
                = ∑ j, M.lsmul (F.trace (F.b i * x * F.a j)).1 (M.lsmul (F.b j) m) := by
              have : M.lsmul (F.b i) (M.lsmul x m) = M.lsmul (F.b i * x) m := by
                rw [map_mul]; rfl
              rw [this]
              conv_lhs => rw [← F.right_dual (F.b i * x)]
              rw [map_sum, sa]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_mul]; rfl
            rw [e]
            refine (map_sum g.toAddMonoidHom _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
            exact g.map_lsmul' _ (F.trace _).2 _
          change (∑ i, F.a i ⊗ₜ[F.Rs] g.toFun (M.lsmul (F.b i) (M.lsmul x m)))
            = (indBimod F.Rs N).lsmul x (∑ i, F.a i ⊗ₜ[F.Rs] g.toFun (M.lsmul (F.b i) m))
          erw [map_sum]
          change _ = ∑ j, (x * F.a j) ⊗ₜ[F.Rs] g.toFun (M.lsmul (F.b j) m)
          simp only [h1, TensorProduct.tmul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          conv_rhs => rw [← F.left_dual (x * F.a j)]
          rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← TensorProduct.smul_tmul, smR, mul_comm, mul_assoc]
        map_rsmul' := fun r m => by
          change (∑ i, F.a i ⊗ₜ[F.Rs] g.toFun (M.lsmul (F.b i) (M.rsmul r m)))
            = (indBimod F.Rs N).rsmul r (∑ i, F.a i ⊗ₜ[F.Rs] g.toFun (M.lsmul (F.b i) m))
          erw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [M.lr_comm, g.map_rsmul']
          rfl }
    let c : R ⊗[F.Rs] N.carrier →+ N.carrier :=
      TensorProduct.liftAddHom
        (AddMonoidHom.mk' (fun x => (N.lsmul (F.trace x).1 : N.carrier →+ N.carrier))
          (fun x y => by
            rw [map_add]
            change N.lsmul ((F.trace x).1 + (F.trace y).1) = _
            rw [map_add]
            try rfl))
        (fun s x n => by
          change N.lsmul (F.trace (s.1 * x)).1 n = N.lsmul (F.trace x).1 (N.lsmul s.1 n)
          rw [F.trace_smul]
          change N.lsmul (s.1 * (F.trace x).1) n = _
          rw [mul_comm, map_mul]; rfl)
    have ct : ∀ x n, c (x ⊗ₜ n) = N.lsmul (F.trace x).1 n := fun _ _ => rfl
    have cl : ∀ s : F.Rs, ∀ t : R ⊗[F.Rs] N.carrier,
        c ((indBimod F.Rs N).lsmul s.1 t) = N.lsmul s.1 (c t) := by
      intro s t
      induction t using TensorProduct.induction_on with
      | zero => repeat erw [map_zero]
      | tmul x y =>
        change N.lsmul (F.trace (s.1 * x)).1 y = N.lsmul s.1 (N.lsmul (F.trace x).1 y)
        rw [F.trace_smul]
        change N.lsmul (s.1 * (F.trace x).1) y = _
        rw [map_mul]; rfl
      | add a b ha hb => erw [map_add, map_add, ha, hb, map_add c, map_add]
    have cr : ∀ r, ∀ t : R ⊗[F.Rs] N.carrier,
        c ((indBimod F.Rs N).rsmul r t) = N.rsmul r (c t) := by
      intro r t
      induction t using TensorProduct.induction_on with
      | zero => repeat erw [map_zero]
      | tmul x y =>
        change N.lsmul (F.trace x).1 (N.rsmul r y) = N.rsmul r (N.lsmul (F.trace x).1 y)
        rw [N.lr_comm]
      | add a b ha hb => erw [map_add, map_add, ha, hb, map_add c, map_add]
    have recn : ∀ t : R ⊗[F.Rs] N.carrier,
        ∑ i, F.a i ⊗ₜ[F.Rs] c ((indBimod F.Rs N).lsmul (F.b i) t) = t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero =>
        refine Finset.sum_eq_zero fun i _ => ?_
        repeat erw [map_zero]
        try rw [TensorProduct.tmul_zero]
      | tmul x y =>
        conv_rhs => rw [← F.left_dual x]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        change F.a i ⊗ₜ[F.Rs] N.lsmul (F.trace (F.b i * x)).1 y = _
        rw [bal]
      | add a b ha hb =>
        conv_rhs => rw [← ha, ← hb]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        erw [map_add, map_add, TensorProduct.tmul_add]
    let bwd : RBimodHom M (indBimod F.Rs N) → LBimodHom F.Rs M N := fun h =>
      { toAddMonoidHom := c.comp h.toAddMonoidHom
        map_lsmul' := fun r hr m => by
          change c (h.toFun (M.lsmul r m)) = N.lsmul r (c (h.toFun m))
          rw [h.map_lsmul']
          exact cl ⟨r, hr⟩ _
        map_rsmul' := fun r m => by
          change c (h.toFun (M.rsmul r m)) = N.rsmul r (c (h.toFun m))
          rw [h.map_rsmul']
          exact cr r _ }
    refine ⟨⟨fwd, bwd, ?_, ?_⟩, fun g m => rfl⟩
    · intro g
      have : (bwd (fwd g)).toAddMonoidHom = g.toAddMonoidHom := by
        refine AddMonoidHom.ext fun m => ?_
        change c (∑ i, F.a i ⊗ₜ[F.Rs] g.toFun (M.lsmul (F.b i) m)) = g.toFun m
        rw [map_sum]
        have e : ∀ i, c (F.a i ⊗ₜ[F.Rs] g.toFun (M.lsmul (F.b i) m))
            = g.toFun (M.lsmul ((F.trace (F.a i)).1 * F.b i) m) := by
          intro i
          rw [ct, ← g.map_lsmul' _ (F.trace _).2, map_mul]; rfl
        simp only [e]
        refine (map_sum g.toAddMonoidHom _ _).symm.trans ?_
        congr 1
        have h1 := F.right_dual 1
        simp only [one_mul] at h1
        rw [← sa, ← map_sum, h1, map_one]; rfl
      exact lext _ _ this
    · intro h
      have : (fwd (bwd h)).toAddMonoidHom = h.toAddMonoidHom := by
        refine AddMonoidHom.ext fun m => ?_
        change (∑ i, F.a i ⊗ₜ[F.Rs] c (h.toFun (M.lsmul (F.b i) m))) = h.toFun m
        simp only [h.map_lsmul']
        exact recn _
      exact rext _ _ this

theorem rank2 (Λ : Type) [CommRing Λ] :
      ∃ F : FrobeniusData (AddMonoidAlgebra Λ ℤ),
        (∀ f : AddMonoidAlgebra Λ ℤ, f ∈ F.Rs ↔ laurentInv Λ f = f) ∧
        (∀ k : ℤ, (F.trace (AddMonoidAlgebra.single k (1 : Λ))).1 = demazureBasis Λ k) ∧
        F.m = 2 ∧
        (Nontrivial Λ →
          ∀ φ : RBimodHom (regBimod (AddMonoidAlgebra Λ ℤ)) (twistedBimod (laurentInv Λ)),
            ∀ x, φ.toFun x = 0) := by
  let X : ℤ → AddMonoidAlgebra Λ ℤ := fun k => AddMonoidAlgebra.single k 1
  have Xm : ∀ a b, X a * X b = X (a + b) := fun a b => by
    simp only [X, AddMonoidAlgebra.single_mul_single, mul_one]
  have X0 : X 0 = 1 := rfl
  have sX : ∀ k, laurentInv Λ (X k) = X (-k) := fun k => by
    change AddMonoidAlgebra.mapDomain (AddEquiv.neg ℤ) (AddMonoidAlgebra.single k (1 : Λ)) = _
    rw [AddMonoidAlgebra.mapDomain_single]; rfl
  have ss : ∀ f, laurentInv Λ (laurentInv Λ f) = f := by
    intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single k c =>
      change AddMonoidAlgebra.mapDomain (AddEquiv.neg ℤ) (AddMonoidAlgebra.mapDomain (AddEquiv.neg ℤ)
        (AddMonoidAlgebra.single k c)) = _
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]
      exact congrArg (fun j => AddMonoidAlgebra.single j c) (neg_neg k)
  let e := X 1 - X (-1)
  have cancel : ∀ a b : AddMonoidAlgebra Λ ℤ, e * a = e * b → a = b := by
    intro a b h
    have h0 : (a - b) * X 1 = (a - b) * X (-1) := by
      have : e * (a - b) = 0 := by rw [mul_sub, h, sub_self]
      rw [← sub_eq_zero, ← mul_sub, mul_comm]
      exact this
    exact sub_eq_zero.mp (reg (1 : ℤ) (-1) (by decide) (a - b) h0)
  let T : AddMonoidAlgebra Λ ℤ →ₗ[Λ] AddMonoidAlgebra Λ ℤ :=
    (AddMonoidAlgebra.basis ℤ Λ).constr Λ (demazureBasis Λ)
  have TX : ∀ k, T (X k) = demazureBasis Λ k := fun k => by
    have : (AddMonoidAlgebra.basis ℤ Λ) k = X k := by simp [X]
    rw [← this]
    exact Module.Basis.constr_basis _ _ _ _
  have tel : ∀ k, e * demazureBasis Λ k = X (k + 1) - X (-k - 1) := by
    intro k
    unfold demazureBasis
    split_ifs with h1 h2
    · change e * (∑ j ∈ Finset.range (k.toNat + 1), X (k - 2 * (j : ℤ))) = _
      rw [Finset.mul_sum]
      have : ∀ j : ℕ, e * X (k - 2 * (j : ℤ))
          = X (k + 1 - 2 * (j : ℤ)) - X (k + 1 - 2 * ((j + 1 : ℕ) : ℤ)) := by
        intro j
        simp only [e, sub_mul, Xm]
        congr 2 <;> push_cast <;> ring
      simp only [this]
      rw [Finset.sum_range_sub' (fun j : ℕ => X (k + 1 - 2 * (j : ℤ)))]
      congr 2
      · simp
      · push_cast
        rw [Int.toNat_of_nonneg h1]; ring
    · subst h2; simp
    · change e * -(∑ j ∈ Finset.range ((-k - 1).toNat), X (k + 2 + 2 * (j : ℤ))) = _
      rw [mul_neg, Finset.mul_sum]
      have : ∀ j : ℕ, e * X (k + 2 + 2 * (j : ℤ))
          = X (k + 1 + 2 * ((j + 1 : ℕ) : ℤ)) - X (k + 1 + 2 * (j : ℤ)) := by
        intro j
        simp only [e, sub_mul, Xm]
        congr 2 <;> push_cast <;> ring
      simp only [this]
      rw [Finset.sum_range_sub (fun j : ℕ => X (k + 1 + 2 * (j : ℤ))), neg_sub]
      congr 2
      · simp
      · rw [Int.toNat_of_nonneg (by omega)]; ring
  have key : ∀ f, e * T f = X 1 * f - X (-1) * laurentInv Λ f := by
    intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, mul_add, ha, hb, map_add]; ring
    | single k c =>
      have h1 : (AddMonoidAlgebra.single k c : AddMonoidAlgebra Λ ℤ) = c • X k := by
        change _ = c • AddMonoidAlgebra.single k (1 : Λ)
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have h2 : laurentInv Λ (c • X k) = c • X (-k) := by
        change AddMonoidAlgebra.mapDomain (AddEquiv.neg ℤ) (c • AddMonoidAlgebra.single k (1 : Λ))
          = c • AddMonoidAlgebra.single (-k) (1 : Λ)
        rw [AddMonoidAlgebra.smul_single, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.smul_single]
        rfl
      rw [h1, h2, map_smul, TX, mul_smul_comm, tel, mul_smul_comm, mul_smul_comm, Xm, Xm, smul_sub]
      congr 3
      · ring
      · ring
  have se : laurentInv Λ e = -e := by
    simp only [e, map_sub, sX, neg_neg, neg_sub]
  have inv : ∀ f, laurentInv Λ (T f) = T f := by
    intro f
    apply cancel
    have h := congrArg (laurentInv Λ) (key f)
    rw [map_mul, se, map_sub, map_mul, map_mul, sX, sX, ss, neg_neg] at h
    rw [key]
    linear_combination (-1 : AddMonoidAlgebra Λ ℤ) * h
  let Rs : Subring (AddMonoidAlgebra Λ ℤ) := RingHom.eqLocus (laurentInv Λ) (RingHom.id _)
  let tr : AddMonoidAlgebra Λ ℤ →+ Rs :=
    AddMonoidHom.mk' (fun f => ⟨T f, inv f⟩) (fun a b => Subtype.ext (map_add T a b))
  have uv : X 1 * X (-1) = 1 := by rw [Xm]; exact X0
  have dual : ∀ r, T r + X (-1) * T (-(X (-1)) * r) = r := by
    intro r
    apply cancel
    have h2 := key (-(X (-1)) * r)
    rw [map_mul (laurentInv Λ), map_neg (laurentInv Λ), sX, neg_neg] at h2
    rw [mul_add, mul_left_comm, h2, key]
    simp only [e]
    linear_combination (-(X (-1)) * r + X (-1) * laurentInv Λ r) * uv
  have dual' : ∀ r, T r + T (r * X (-1)) * (-(X (-1))) = r := by
    intro r
    have h := dual r
    have : T (-(X (-1)) * r) = - T (r * X (-1)) := by
      rw [neg_mul, map_neg, mul_comm]
    rw [this] at h
    linear_combination h
  refine ⟨{ Rs := Rs, trace := tr, trace_smul := ?_, m := 2, a := ![1, X (-1)], b := ![1, -(X (-1))],
            left_dual := ?_, right_dual := ?_ }, fun f => Iff.rfl, fun k => TX k, rfl, ?_⟩
  · intro s r
    apply Subtype.ext
    change T (s.1 * r) = s.1 * T r
    apply cancel
    have hs : laurentInv Λ s.1 = s.1 := s.2
    rw [mul_left_comm, key, key, map_mul, hs]
    ring
  · intro r
    rw [Fin.sum_univ_two]
    change 1 * T (1 * r) + X (-1) * T (-(X (-1)) * r) = r
    rw [one_mul, one_mul]; exact dual r
  · intro r
    rw [Fin.sum_univ_two]
    change T (r * 1) * 1 + T (r * X (-1)) * (-(X (-1))) = r
    rw [mul_one, mul_one]; exact dual' r
  · intro _ φ x
    have h0 : φ.toFun (1 : AddMonoidAlgebra Λ ℤ) = (0 : AddMonoidAlgebra Λ ℤ) := by
      have a := (central φ (X 1)).1
      have b := (central φ (X 1)).2
      have c := a.symm.trans b
      let y : AddMonoidAlgebra Λ ℤ := φ.toFun (1 : AddMonoidAlgebra Λ ℤ)
      have c' : X 1 * y = y * laurentInv Λ (X 1) := c
      rw [sX, mul_comm] at c'
      exact reg (1 : ℤ) (-1) (by decide) y c'
    rw [(central φ x).1, h0]
    exact map_zero _

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_01665.main := by
  open OMA.S_arxiv_2208_01665 in
  refine ⟨?_, ?_, OMA_H_S.frob, OMA_H_S.rank2⟩
  · intro Λ _ _ r w hw φ x
    have h0 : φ.toFun (1 : AddMonoidAlgebra Λ (Fin r → ℤ)) = (0 : AddMonoidAlgebra Λ (Fin r → ℤ)) :=
      OMA_H_S.tw w hw _ (fun a => (OMA_H_S.central φ a).1.symm.trans (OMA_H_S.central φ a).2)
    rw [(OMA_H_S.central φ x).1, h0]
    exact map_zero _
  · intro Λ _ _ r Ne N Q i p hi hp hex ⟨m, filt, h0, hlast, hmono, hq⟩
    have van : ∀ (j : Fin (m+1)) (q : Q.carrier), q ∈ (filt j).toAddSubgroup →
        (∀ a, Q.lsmul a q = Q.rsmul a q) → q = 0 := by
      intro j
      induction j using Fin.induction with
      | zero => intro q hq' _; exact (h0 q).1 hq'
      | succ j ih =>
        intro q hq' hc
        obtain ⟨w, hw, ⟨I⟩⟩ := hq j
        let t : (filt j.succ).toAddSubgroup := ⟨q, hq'⟩
        let cl : (subquotBimod (filt j.castSucc) (filt j.succ)).carrier := QuotientAddGroup.mk t
        have hcl : ∀ a, (subquotBimod (filt j.castSucc) (filt j.succ)).lsmul a cl
            = (subquotBimod (filt j.castSucc) (filt j.succ)).rsmul a cl := by
          intro a
          exact congrArg QuotientAddGroup.mk (Subtype.ext (hc a))
        have hz : I.toFun cl = (0 : AddMonoidAlgebra Λ (Fin r → ℤ)) :=
          OMA_H_S.tw w hw _ (fun a => by
            have h1 := I.map_lsmul' a cl
            have h2 := I.map_rsmul' a cl
            rw [hcl a] at h1
            exact h1.symm.trans h2)
        have hI0 : I.toFun 0 = (0 : AddMonoidAlgebra Λ (Fin r → ℤ)) := by
          have h := I.map_add' 0 0
          rw [add_zero] at h
          let z : AddMonoidAlgebra Λ (Fin r → ℤ) := I.toFun 0
          have h' : z = z + z := h
          have h'' : z = 0 := left_eq_add.mp h'
          exact h''
        have : cl = 0 := I.left_inv.injective (hz.trans hI0.symm)
        have hm := (QuotientAddGroup.eq_zero_iff t).1 this
        exact ih q hm hc
    have pz : ∀ (f : RBimodHom (regBimod (AddMonoidAlgebra Λ (Fin r → ℤ))) N) x,
        p.toFun (f.toFun x) = 0 := by
      intro f x
      have h1 : p.toFun (f.toFun (1 : AddMonoidAlgebra Λ (Fin r → ℤ))) = 0 := by
        refine van (Fin.last m) _ (hlast _) (fun a => ?_)
        rw [← p.map_lsmul', ← p.map_rsmul', ← (OMA_H_S.central f a).1, ← (OMA_H_S.central f a).2]
      refine (congrArg p.toFun (OMA_H_S.central f x).1).trans ((p.map_lsmul' x _).trans ?_)
      rw [h1]
      exact map_zero _
    constructor
    · intro f g h
      have : f.toAddMonoidHom = g.toAddMonoidHom := by
        refine AddMonoidHom.ext fun x => hi ?_
        exact congrArg (fun k : RBimodHom _ N => k.toFun x) h
      exact OMA_H_S.rext _ _ this
    · intro f
      have ex : ∀ x, ∃ y, i.toFun y = f.toFun x := fun x => (hex _).1 (pz f x)
      choose g hg using ex
      let G : RBimodHom (regBimod (AddMonoidAlgebra Λ (Fin r → ℤ))) Ne :=
        { toFun := g
          map_zero' := hi (by
            rw [hg]; exact f.toAddMonoidHom.map_zero.trans i.toAddMonoidHom.map_zero.symm)
          map_add' := fun x y => hi (by
            change i.toFun (g (x + y)) = i.toAddMonoidHom (g x + g y)
            rw [map_add]
            change i.toFun (g (x + y)) = i.toFun (g x) + i.toFun (g y)
            rw [hg, hg, hg]; exact f.toAddMonoidHom.map_add x y)
          map_lsmul' := fun a x => hi (by
            change i.toFun (g _) = i.toFun (Ne.lsmul a (g x))
            rw [i.map_lsmul', hg, hg, f.map_lsmul'])
          map_rsmul' := fun a x => hi (by
            change i.toFun (g _) = i.toFun (Ne.rsmul a (g x))
            rw [i.map_rsmul', hg, hg, f.map_rsmul']) }
      refine ⟨G, ?_⟩
      have : i.toAddMonoidHom.comp G.toAddMonoidHom = f.toAddMonoidHom :=
        AddMonoidHom.ext hg
      exact OMA_H_S.rext _ _ this
