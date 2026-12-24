import OMAStatements.S_mo_385928

open scoped TensorProduct
open OMA.S_mo_385928 Polynomial TrivSqZeroExt Module
open Algebra.TensorProduct

namespace OMA.P_mo_385928

noncomputable section

abbrev K := DualNumber ℤ
abbrev p : ℤ[X] := X ^ 2 - C 1
abbrev A := AdjoinRoot p
abbrev q : A[X] := 2 * X
abbrev B := AdjoinRoot q
abbrev x : B := AdjoinRoot.of q (AdjoinRoot.root p)
abbrev y : B := AdjoinRoot.root q
abbrev ε (R : Type) [CommRing R] : R ⊗[ℤ] K := 1 ⊗ₜ DualNumber.eps

def toDual (R : Type) [CommRing R] : R ⊗[ℤ] K →ₐ[ℤ] DualNumber R :=
  Algebra.TensorProduct.lift (inlAlgHom ℤ R R)
    (DualNumber.lift ⟨⟨Algebra.ofId ℤ _, DualNumber.eps⟩,
      DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩)
    fun _ _ => Commute.all _ _

lemma recover {R : Type} [CommRing R] (z : R ⊗[ℤ] K) :
    z = (toDual R z).fst ⊗ₜ 1 + (toDual R z).snd ⊗ₜ DualNumber.eps := by
  induction z with
  | zero => simp
  | tmul r k =>
    have h1 : (toDual R (r ⊗ₜ k)).fst = k.fst • r := by
      simp [toDual, DualNumber.lift_apply_apply, mul_comm]
    have h2 : (toDual R (r ⊗ₜ k)).snd = k.snd • r := by
      simp [toDual, DualNumber.lift_apply_apply, mul_comm]
    rw [h1, h2, TensorProduct.smul_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_add]
    congr 1
    ext <;> simp
  | add a b ha hb =>
    conv_lhs => rw [ha, hb]
    simp [TensorProduct.add_tmul, add_add_add_comm]

lemma coords {R : Type} [CommRing R] (a b : R) :
    toDual R (a ⊗ₜ 1 + b ⊗ₜ DualNumber.eps) = inl a + inr b := by
  ext <;> simp [toDual]

lemma root_sq : AdjoinRoot.root p ^ 2 = 1 := by
  simpa [sub_eq_zero] using AdjoinRoot.eval₂_root p

lemma x_sq : x ^ 2 = 1 := by
  rw [← map_pow, root_sq, map_one]

lemma two_y : 2 * y = 0 := by
  have h : q.eval₂ (AdjoinRoot.of q) y = 0 := AdjoinRoot.eval₂_root q
  simpa only [eval₂_mul, eval₂_ofNat, eval₂_X] using h

def toB {R : Type} [CommRing R] (a b : R)
    (ha : a ^ 2 = 1) (hb : 2 * b = 0) : B →ₐ[ℤ] R :=
  AdjoinRoot.liftAlgHom q
    (AdjoinRoot.liftAlgHom p (Algebra.ofId ℤ R) a (by simp [ha]))
    b (by simpa only [eval₂_mul, eval₂_ofNat, eval₂_X] using hb)

def universal : A →ₐ[ℤ] B ⊗[ℤ] K :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId ℤ _) (x ⊗ₜ 1 + y ⊗ₜ DualNumber.eps) (by
    have h : (x ⊗ₜ[ℤ] (1 : K) + y ⊗ₜ DualNumber.eps) ^ 2 = 1 := by
      have e : ε B ^ 2 = 0 := by simp [sq, DualNumber.eps_mul_eps]
      have m : y ⊗ₜ[ℤ] (DualNumber.eps : K) = y ⊗ₜ 1 * ε B := by simp
      have t : (2 : B ⊗[ℤ] K) * y ⊗ₜ 1 = 0 := by
        rw [show (2 : B ⊗[ℤ] K) = (2 : B) ⊗ₜ 1 from (map_ofNat (includeLeft : B →ₐ[ℤ] B ⊗[ℤ] K) 2).symm,
          tmul_mul_tmul, two_y, TensorProduct.zero_tmul]
      rw [m, add_sq, mul_pow, e, tmul_pow, x_sq, one_pow, ← one_def]
      linear_combination (x ⊗ₜ[ℤ] (1 : K) * ε B) * t
    simp [h])

lemma map_universal {R : Type} [CommRing R] (f : B →ₐ[ℤ] R) :
    toDual R (Algebra.TensorProduct.map f (AlgHom.id ℤ K) (universal (AdjoinRoot.root p))) =
      inl (f x) + inr (f y) := by
  simp [universal, coords]

lemma represents : Represents ℤ A K B universal := by
  intro R _ rAlg
  obtain rfl : rAlg = Ring.toIntAlgebra R := Subsingleton.elim _ _
  constructor
  · intro f g h
    have hr := congrArg (toDual R) (AlgHom.congr_fun h (AdjoinRoot.root p))
    simp only [AlgHom.comp_apply, map_universal] at hr
    apply AdjoinRoot.algHom_ext'
    · apply AdjoinRoot.algHom_ext
      simpa using congrArg TrivSqZeroExt.fst hr
    · simpa using congrArg TrivSqZeroExt.snd hr
  · intro g
    set z := g (AdjoinRoot.root p) with hz
    have h : toDual R z ^ 2 = 1 := by
      rw [hz, ← map_pow, ← map_pow, root_sq, map_one, map_one]
    have ha : (toDual R z).fst ^ 2 = 1 := by
      simpa using congrArg TrivSqZeroExt.fst h
    have hb : 2 * (toDual R z).snd = 0 := by
      have := congrArg TrivSqZeroExt.snd h
      simp [sq] at this
      linear_combination (toDual R z).fst * this - 2 * (toDual R z).snd * ha
    refine ⟨toB _ _ ha hb, AdjoinRoot.algHom_ext ?_⟩
    change _ = z
    conv_rhs => rw [recover z]
    simp [universal, toB]

lemma derivation_A_zero (d : Derivation ℤ A A) : d = 0 := by
  have h := congrArg d root_sq
  simp [sq] at h
  let : Module.Free ℤ A := (monic_X_pow_sub_C (1 : ℤ) two_ne_zero).free_adjoinRoot
  have h2 : (2 : ℤ) • d (AdjoinRoot.root p) = 0 := by
    rw [zsmul_eq_mul]
    push_cast
    linear_combination AdjoinRoot.root p * h - 2 * d (AdjoinRoot.root p) * root_sq
  refine Derivation.ext_of_adjoin_eq_top _ AdjoinRoot.adjoinRoot_eq_top ?_
  rintro _ rfl
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

lemma toB_x {R : Type} [CommRing R] (a b : R) (ha hb) : toB a b ha hb x = a := by
  simp [toB]

lemma toB_y {R : Type} [CommRing R] (a b : R) (ha hb) : toB a b ha hb y = b := by
  simp [toB]

def F : B →ₐ[ℤ] DualNumber B :=
  toB (inl x) (inl y + inr y) (by rw [sq, inl_mul_inl, ← sq, x_sq, inl_one])
    (by
    rw [two_mul]
    ext
    all_goals simpa [two_mul] using two_y)

lemma F_fst (b : B) : (F b).fst = b := by
  have : (fstHom ℤ B B).comp F = AlgHom.id ℤ B := by
    apply AdjoinRoot.algHom_ext'
    · apply AdjoinRoot.algHom_ext
      change (F x).fst = x
      exact congrArg TrivSqZeroExt.fst (toB_x _ _ _ _)
    · change (F y).fst = y
      exact (congrArg TrivSqZeroExt.fst (toB_y _ _ _ _)).trans (by simp)
  exact AlgHom.congr_fun this b

def D : Derivation ℤ B B :=
  Derivation.mk' ((sndHom B B).restrictScalars ℤ ∘ₗ F.toLinearMap) fun a b => by
    simp [F_fst, mul_comm]

end

end OMA.P_mo_385928

open OMA.P_mo_385928 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385928.main) := by
  intro h
  let : Module.Free ℤ K := inferInstanceAs (Module.Free ℤ (ℤ × ℤ))
  let : Module.Finite ℤ K := inferInstanceAs (Module.Finite ℤ (ℤ × ℤ))
  obtain ⟨e⟩ := h ℤ A K B universal represents
  let : Subsingleton (Module.Dual A (Ω[A⁄ℤ])) :=
    ⟨fun f g => (KaehlerDifferential.linearMapEquivDerivation ℤ A).injective
      ((derivation_A_zero _).trans (derivation_A_zero _).symm)⟩
  have he := e.injective (Subsingleton.elim (e D.liftKaehlerDifferential) (e 0))
  have h1 : D y = 0 := by
    simpa using LinearMap.congr_fun he (KaehlerDifferential.D ℤ B y)
  have h2 : y = 0 := by
    have hF : F y = inl y + inr y := toB_y _ _ _ _
    change (F y).snd = 0 at h1
    simpa [hF] using h1
  have h3 : (2 : ZMod 2) * 1 = 0 := by decide
  exact one_ne_zero <| (toB_y (1 : ZMod 2) 1 (one_pow 2) h3).symm.trans <|
    (congrArg (toB 1 1 (one_pow 2) h3) h2).trans (map_zero _)
