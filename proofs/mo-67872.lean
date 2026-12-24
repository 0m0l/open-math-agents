import OMAStatements.S_mo_67872

open OMA.S_mo_67872 TensorProduct Coalgebra
open scoped TensorProduct
namespace Patch67872
noncomputable section

variable {p N : ℕ} [Fact p.Prime] [Fact (¬ p ∣ N)]

lemma locInj {x : ℤ} {S T : Type} [CommRing S] [Algebra ℤ S]
    [IsLocalization.Away x S] [CommRing T] [CharZero T] (f : S →+* T) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨n,a,h⟩ := IsLocalization.Away.surj x z
  have ca (k : ℤ) : algebraMap ℤ S k = (k : S) := by
    simpa using map_intCast (algebraMap ℤ S) k
  rw [ca, ca] at h
  have ha := congrArg f h
  simp [hz] at ha
  have : a = 0 := Int.cast_eq_zero.mp ha.symm
  subst a
  exact ((IsLocalization.Away.algebraMap_isUnit (S := S) x).pow n).mul_right_cancel
    (by rw [ca]; simpa using h)

lemma glueScalar (u : Away p N) (v : ℤ_[p])
    (h : awayToField p N u = padicToField p N v) :
    ∃ r : Base N, algebraMap (Base N) (Away p N) r = u ∧
      algebraMap (Base N) ℤ_[p] r = v := by
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj ((p : ℤ) * N) u
  rw [map_mul, map_natCast, map_natCast] at ha
  have ca : algebraMap ℤ (Away p N) a = (a : Away p N) := by
    simp
  rw [ca] at ha
  have hv : v * ((p : ℤ_[p]) * N)^n = a := by
    apply (show Function.Injective (algebraMap ℤ_[p] ℚ_[p]) from Subtype.val_injective)
    have e := congrArg (awayToField p N) ha
    simp only [map_mul, map_pow, map_natCast, map_intCast, h] at e ⊢
    exact e
  have hd : (p : ℤ)^n ∣ a := by
    apply (PadicInt.norm_int_le_pow_iff_dvd (p := p)).mp
    rw [← hv, mul_comm (p : ℤ_[p]), mul_pow, ← mul_assoc, norm_mul, norm_pow,
      PadicInt.norm_p, zpow_neg, zpow_natCast, inv_pow]
    exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)
  obtain ⟨b,hb⟩ := hd
  have hu : IsUnit ((N : Base N)^n) := by
    simpa using (IsLocalization.Away.algebraMap_isUnit (S := Base N) (N : ℤ)).pow n
  obtain ⟨r,hr⟩ := (show (N : Base N)^n ∣ (b : Base N) from hu.dvd)
  have he : algebraMap (Base N) (Away p N) r = u := by
    have hp : IsUnit ((p : Away p N)^n) := by
      have hh := IsLocalization.Away.algebraMap_isUnit (S := Away p N) ((p : ℤ) * N)
      rw [map_mul, map_natCast, map_natCast] at hh
      exact (isUnit_of_mul_isUnit_left hh).pow n
    have hn : IsUnit ((N : Away p N)^n) := by
      simpa using hu.map (algebraMap (Base N) (Away p N))
    have e := congrArg (algebraMap (Base N) (Away p N)) hr
    simp only [map_intCast, map_mul, map_pow, map_natCast] at e
    rw [hb, Int.cast_mul, Int.cast_pow, Int.cast_natCast, e, mul_pow] at ha
    apply hn.mul_right_cancel
    apply hp.mul_right_cancel
    linear_combination -ha
  refine ⟨r,he,?_⟩
  apply (show Function.Injective (algebraMap ℤ_[p] ℚ_[p]) from Subtype.val_injective)
  rw [← he, AlgHom.commutes] at h
  exact h

section
variable {R S K M ι : Type} [CommRing R] [CommRing S] [CommRing K]
    [Algebra R S] [Algebra R K] [AddCommGroup M] [Module R M]

lemma tensorInj [Module.Free R M] (hi : Function.Injective (algebraMap R S)) :
    Function.Injective (fun x : M => (1 : S) ⊗ₜ[R] x) := by
  let b := Module.Free.chooseBasis R M
  intro x y h
  apply b.ext_elem_iff.mpr
  intro i
  apply hi
  simpa [Module.Basis.baseChange_repr_tmul, Algebra.smul_def] using
    ((b.baseChange S).ext_elem_iff.mp h i)

lemma coord (b : Module.Basis ι R M) (f : S →ₐ[R] K) (z : S ⊗[R] M) (i : ι) :
    (b.baseChange K).repr (TensorProduct.map f.toLinearMap LinearMap.id z) i =
      f ((b.baseChange S).repr z i) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | tmul x y => simp [Module.Basis.baseChange_repr_tmul]

end

lemma glue {M : Type} [AddCommGroup M] [Module (Base N) M]
    [Module.Free (Base N) M] [Module.Finite (Base N) M]
    (u : Away p N ⊗[Base N] M) (v : ℤ_[p] ⊗[Base N] M)
    (h : TensorProduct.map (awayToField p N).toLinearMap LinearMap.id u =
      TensorProduct.map (padicToField p N).toLinearMap LinearMap.id v) :
    ∃ m : M, (1 : Away p N) ⊗ₜ[Base N] m = u ∧ (1 : ℤ_[p]) ⊗ₜ[Base N] m = v := by
  let b := Module.Free.chooseBasis (Base N) M
  have hh (i : Module.Free.ChooseBasisIndex (Base N) M) :=
    glueScalar _ _ ((coord b (awayToField p N) u i).symm.trans
      ((congrArg (fun z => (b.baseChange ℚ_[p]).repr z i) h).trans
        (coord b (padicToField p N) v i)))
  choose r hr hs using hh
  obtain ⟨m,hm⟩ := b.equivFun.surjective r
  rw [Module.Basis.equivFun_apply] at hm
  refine ⟨m, (b.baseChange _).ext_elem_iff.mpr ?_, (b.baseChange _).ext_elem_iff.mpr ?_⟩
  · intro i
    simpa [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, ← hm] using hr i
  · intro i
    simpa [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, ← hm] using hs i

section
variable {R S K A B : Type} [CommRing R] [CommRing S] [CommRing K]
    [Algebra R S] [Algebra R K] [CommRing A] [CommRing B]
    [Bialgebra R A] [Bialgebra R B]

def push (f : S →ₐ[R] K) (A : Type) [CommRing A] [Bialgebra R A] :
    S ⊗[R] A →ₗ[R] K ⊗[R] A :=
  TensorProduct.map f.toLinearMap LinearMap.id

lemma push_smul (f : S →ₐ[R] K) (x : S) (z : S ⊗[R] A) :
    push f A (x • z) = f x • push f A z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [smul_add, ha, hb]
  | tmul a b => simp [push, smul_tmul', smul_eq_mul]

def extend (f : S →ₐ[R] K) (e : S ⊗[R] A ≃ₐc[S] S ⊗[R] B) :
    K ⊗[R] A →ₗ[K] K ⊗[R] B :=
  AlgebraTensorModule.lift (LinearMap.toSpanSingleton K _
    ((push f B).comp (((e : S ⊗[R] A →ₗ[S] S ⊗[R] B).restrictScalars R).comp
      (TensorProduct.mk R S A 1))))

lemma extend_tmul (f : S →ₐ[R] K) (e : S ⊗[R] A ≃ₐc[S] S ⊗[R] B) (k : K) (a : A) :
    extend f e (k ⊗ₜ a) = k • push f B (e (1 ⊗ₜ a)) := rfl

lemma extend_push (f : S →ₐ[R] K) (e : S ⊗[R] A ≃ₐc[S] S ⊗[R] B) (z : S ⊗[R] A) :
    extend f e (push f A z) = push f B (e z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | tmul x a =>
    change extend f e (f x ⊗ₜ a) = _
    rw [extend_tmul, ← push_smul, ← map_smul, smul_tmul', smul_eq_mul, mul_one]

lemma extend_inj (f : S →ₐ[R] K) (e : S ⊗[R] A ≃ₐc[S] S ⊗[R] B) :
    Function.Injective (extend f e) := by
  suffices Function.LeftInverse (extend f e.symm) (extend f e) from this.injective
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | tmul k a =>
    rw [extend_tmul, map_smul, extend_push, e.symm_apply_apply]
    simp [push, smul_tmul']

end

lemma inverseAgree {A B : Type} [CommRing A] [CommRing B]
    [HopfAlgebra (Base N) A] [HopfAlgebra (Base N) B]
    {u : Away p N ⊗[Base N] A ≃ₐc[Away p N] Away p N ⊗[Base N] B}
    {v : ℤ_[p] ⊗[Base N] A ≃ₐc[ℤ_[p]] ℤ_[p] ⊗[Base N] B}
    (h : Agree p N u v) : Agree p N u.symm v.symm := by
  have he : extend (awayToField p N) u = extend (padicToField p N) v := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [ha,hb]
    | tmul k a =>
      rw [extend_tmul, extend_tmul]
      exact congrArg (k • ·) (h a)
  intro b
  apply extend_inj (awayToField p N) u
  change extend _ u (push _ A _) = extend _ u (push _ A _)
  rw [extend_push, he, extend_push, u.apply_symm_apply, v.apply_symm_apply]
  simp [push]

section
variable {R S A B : Type} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [CommRing B] [Bialgebra R A] [Bialgebra R B]

open AlgebraTensorModule

lemma delta (a : A) :
    comul (R := S) ((1 : S) ⊗ₜ[R] a) =
      distribBaseChange R S A A (1 ⊗ₜ comul (R := R) a) := by
  rw [comul_tmul, Bialgebra.comul_one]
  generalize comul (R := R) a = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [tmul_add,hx,hy]
  | tmul x y =>
    rw [distribBaseChange_tmul]
    rfl

lemma descend [Module.Free R B] (hi : Function.Injective (algebraMap R S))
    (e : A ≃ₐ[R] B) (v : S ⊗[R] A ≃ₐc[S] S ⊗[R] B)
    (h : ∀ a, (1 : S) ⊗ₜ[R] e a = v (1 ⊗ₜ a)) :
    ∃ f : A ≃ₐc[R] B, ∀ a, f a = e a := by
  refine ⟨BialgEquiv.ofAlgEquiv e ?_ ?_, fun _ => rfl⟩
  · ext a
    change counit (R := R) (e a) = counit (R := R) a
    apply hi
    have hc := CoalgHomClass.counit_comp_apply v ((1 : S) ⊗ₜ[R] a)
    rw [← h, counit_tmul, counit_tmul] at hc
    simpa [Algebra.smul_def] using hc
  · ext a
    change TensorProduct.map e.toLinearMap e.toLinearMap (comul (R := R) a) =
      comul (R := R) (e a)
    apply tensorInj hi
    apply (distribBaseChange R S B B).injective
    rw [← delta, h, ← CoalgHomClass.map_comp_comul_apply, delta]
    generalize comul (R := R) a = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [tmul_add,hx,hy]
    | tmul x y => simp [distribBaseChange_tmul, h]

end

lemma makeAlg {R S A B : Type} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [CommRing B] [Bialgebra R A] [Bialgebra R B]
    [Module.Free R A] [Module.Free R B]
    (hi : Function.Injective (algebraMap R S))
    (v : S ⊗[R] A ≃ₐc[S] S ⊗[R] B) (f : A → B) (g : B → A)
    (hf : ∀ a, (1 : S) ⊗ₜ[R] f a = v (1 ⊗ₜ a))
    (hg : ∀ b, (1 : S) ⊗ₜ[R] g b = v.symm (1 ⊗ₜ b)) :
    ∃ e : A ≃ₐ[R] B, ∀ a, e a = f a := by
  refine ⟨{ toFun := f
            invFun := g
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_
            map_add' := ?_
            commutes' := ?_ }, fun _ => rfl⟩
  · intro a
    apply tensorInj hi
    dsimp only
    rw [hg, hf, v.symm_apply_apply]
  · intro b
    apply tensorInj hi
    dsimp only
    rw [hf, hg, v.apply_symm_apply]
  · intro a b
    apply tensorInj hi
    dsimp only
    have mulT (C : Type) [CommRing C] [Algebra R C] (x y : C) :
        (1 : S) ⊗ₜ[R] (x*y) = (1 ⊗ₜ x) * (1 ⊗ₜ y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [hf, mulT A, map_mul, mulT B, hf, hf]
  · intro a b
    apply tensorInj hi
    dsimp only
    rw [hf, tmul_add, map_add, tmul_add, hf, hf]
  · intro r
    apply tensorInj hi
    dsimp only
    have unitT (C : Type) [CommRing C] [Algebra R C] :
        (1 : S) ⊗ₜ[R] algebraMap R C r =
          algebraMap S (S ⊗[R] C) (algebraMap R S r) := by
      rw [← Algebra.smul_def r (1 : C) |>.trans (mul_one _)]
      rw [tmul_smul, smul_tmul', Algebra.smul_def, mul_one]
      rfl
    rw [hf, unitT A, unitT B]
    exact AlgHomClass.commutes v _

end
end Patch67872

open Patch67872

theorem OMA.solution : type_of% @OMA.S_mo_67872.main := by
  intro p N hp hn A B _ _ _ _ _ _ _ _ u v h
  have hi : Function.Injective (algebraMap (Base N) ℤ_[p]) :=
    locInj (x := (N : ℤ)) _
  choose f fu fv using fun a => glue _ _ (h a)
  choose g gu gv using fun b => glue _ _ (inverseAgree h b)
  obtain ⟨e,he⟩ := makeAlg hi v f g fv gv
  obtain ⟨d,hd⟩ := descend hi e v (fun a => by rw [he, fv])
  refine ⟨d, ⟨fun a => by rw [hd, he, fu], fun a => by rw [hd, he, fv]⟩, ?_⟩
  intro d' hd'
  ext a
  rw [hd, he]
  exact tensorInj hi ((hd'.2 a).trans (fv a).symm)
