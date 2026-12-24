import OMAStatements.S_mo_351330

open OMA.S_mo_351330
open WithConv Coalgebra Bialgebra
open scoped TensorProduct

namespace OMA.P_mo_351330

variable (R H S : Type) [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing S] [Algebra R S]

lemma one_eval (x : H) :
    (1 : WithConv ((S ⊗[R] H) →ₐ[S] (S ⊗[R] H))) (1 ⊗ₜ x) =
    (1 : S) ⊗ₜ[R] (1 : WithConv (H →ₐ[R] H)) x := by
  simp only [AlgHom.convOne_apply, TensorProduct.counit_tmul, Bialgebra.counit_one]
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
    Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]

lemma pow_eval (n : ℕ) (x : H) :
    (toConv (AlgHom.id S (S ⊗[R] H)) ^ n) (1 ⊗ₜ x) =
    (1 : S) ⊗ₜ[R] (toConv (AlgHom.id R H) ^ n) x := by
  induction n generalizing x with
  | zero => simpa using one_eval R H S x
  | succ n ih =>
    rw [pow_succ, pow_succ, AlgHom.convMul_apply, AlgHom.convMul_apply,
      TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    generalize Coalgebra.comul (R := R) x = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
        Algebra.TensorProduct.lift_tmul]
      change (toConv (AlgHom.id S (S ⊗[R] H)) ^ n) (1 ⊗ₜ a) * (1 ⊗ₜ b) =
        (1 : S) ⊗ₜ[R] ((toConv (AlgHom.id R H) ^ n) a * b)
      rw [ih]
      simp
    | add a b ha hb =>
      simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) ha hb

lemma ext_right {f g : (S ⊗[R] H) →ₐ[S] (S ⊗[R] H)}
    (h : ∀ x : H, f (1 ⊗ₜ x) = g (1 ⊗ₜ x)) : f = g := by
  apply Algebra.TensorProduct.ext'
  intro a b
  have ha : (a ⊗ₜ[R] b) = algebraMap S (S ⊗[R] H) a * (1 ⊗ₜ b) := by simp
  rw [ha, map_mul, map_mul, f.commutes, g.commutes, h]

lemma separate [IsNoetherianRing R] [Module.Finite R H] (x : H)
    (hx : ∀ (m : Ideal R), m.IsMaximal → ∀ k : ℕ, 0 < k →
      (1 : R ⧸ m ^ k) ⊗ₜ[R] x = 0) : x = 0 := by
  let I : Ideal R := LinearMap.ker ((LinearMap.id : R →ₗ[R] R).smulRight x)
  by_contra hn
  have hI : I ≠ ⊤ := by
    intro he
    have hh : (1 : R) ∈ I := by rw [he]; trivial
    change (1 : R) • x = 0 at hh
    exact hn (by simpa using hh)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal I hI
  have hmem : x ∈ (⨅ k : ℕ, m ^ k • (⊤ : Submodule R H)) := by
    rw [Submodule.mem_iInf]
    intro k
    by_cases hk : k = 0
    · rw [hk, pow_zero, Ideal.one_eq_top, Submodule.top_smul]; trivial
    · have hh := congrArg (TensorProduct.quotTensorEquivQuotSMul H (m ^ k))
        (hx m hm k (Nat.pos_of_ne_zero hk))
      simpa only [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero,
        Submodule.Quotient.mk_eq_zero] using hh
  obtain ⟨r, hr⟩ := (m.mem_iInf_smul_pow_eq_bot_iff x).mp hmem
  have hh : 1 - (r : R) ∈ I := by
    change (1 - (r : R)) • x = 0
    rw [sub_smul, one_smul, hr, sub_self]
  have h1 : (1 : R) ∈ m := by
    have hsum := m.add_mem (hle hh) r.property
    simpa using hsum
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)

end OMA.P_mo_351330

open OMA.P_mo_351330

theorem OMA.solution : type_of% @OMA.S_mo_351330.main := by
  intro R _ _ H _ _ _ n
  constructor
  · intro h m hm k hk
    apply WithConv.ext
    apply ext_right R H (R ⧸ m ^ k)
    intro x
    change (toConv (AlgHom.id (R ⧸ m ^ k) ((R ⧸ m ^ k) ⊗[R] H)) ^ n) _ =
      (1 : WithConv (((R ⧸ m ^ k) ⊗[R] H) →ₐ[R ⧸ m ^ k] ((R ⧸ m ^ k) ⊗[R] H))) _
    rw [pow_eval, one_eval, h]
  · intro h
    apply WithConv.ext
    apply AlgHom.ext
    intro x
    apply sub_eq_zero.mp
    apply separate R H
    intro m hm k hk
    have he := congrArg (fun f : WithConv (((R ⧸ m ^ k) ⊗[R] H) →ₐ[R ⧸ m ^ k] ((R ⧸ m ^ k) ⊗[R] H)) =>
      f (1 ⊗ₜ[R] x)) (h m hm k hk)
    change (toConv (AlgHom.id (R ⧸ m ^ k) ((R ⧸ m ^ k) ⊗[R] H)) ^ n) (1 ⊗ₜ x) =
      (1 : WithConv (((R ⧸ m ^ k) ⊗[R] H) →ₐ[R ⧸ m ^ k] ((R ⧸ m ^ k) ⊗[R] H))) (1 ⊗ₜ x) at he
    rw [pow_eval, one_eval] at he
    rw [TensorProduct.tmul_sub]
    exact sub_eq_zero.mpr he
