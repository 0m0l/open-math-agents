import OMAStatements.S_mo_257791
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Defs

open scoped TensorProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257791.main) := by
  intro hmain
  let R := Polynomial ℚ
  let X : R := Polynomial.X
  let S := Localization.Away X
  -- 1. Diagonal multiplication map S ⊗[R] S →ₐ[R] S is bijective
  have hdiag : Function.Bijective (Algebra.TensorProduct.lmul' R (S := S)) := by
    constructor
    · intro t₁ t₂ ht
      have hsec : ∀ t : S ⊗[R] S, (Algebra.TensorProduct.lmul' R (S := S) t) ⊗ₜ[R] (1 : S) = t := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [map_add, TensorProduct.add_tmul, hx, hy]
        | tmul s₁ s₂ =>
          change (s₁ * s₂) ⊗ₜ[R] (1 : S) = s₁ ⊗ₜ[R] s₂
          induction s₂ using Localization.induction_on with
          | H a =>
            rcases a with ⟨r, t⟩
            let u : S := Localization.mk 1 t
            have hs2 : Localization.mk r t = r • u := by
              rw [Algebra.smul_def]
              change Localization.mk r t = Localization.mk r 1 * Localization.mk 1 t
              rw [Localization.mk_mul, mul_one, one_mul]
            have htu : t.1 • u = (1 : S) := by
              rw [Algebra.smul_def]
              change Localization.mk t.1 1 * Localization.mk 1 t = 1
              rw [Localization.mk_mul, mul_one, one_mul]
              exact Localization.mk_self t
            rw [hs2]
            calc (s₁ * (r • u)) ⊗ₜ[R] (1 : S)
                = (s₁ * (r • u)) ⊗ₜ[R] (t.1 • u) := by rw [htu]
              _ = (t.1 • (s₁ * (r • u))) ⊗ₜ[R] u := by
                    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
              _ = (s₁ * (r • (t.1 • u))) ⊗ₜ[R] u := by
                    rw [← mul_smul_comm, smul_comm]
              _ = (r • s₁) ⊗ₜ[R] u := by
                    rw [htu, mul_smul_comm, mul_one]
              _ = s₁ ⊗ₜ[R] (r • u) := by
                    rw [TensorProduct.smul_tmul]
      rw [← hsec t₁, ← hsec t₂, ht]
    · intro s
      refine ⟨s ⊗ₜ[R] 1, ?_⟩
      simp
  -- 2. Local ring isomorphism at every prime P of S
  have hloc : ∀ (P : Ideal S) [P.IsPrime],
      Nonempty (Localization.AtPrime (P.comap (algebraMap R S)) ≃ₐ[R] Localization.AtPrime P) := by
    intro P hP
    let p : Ideal R := P.comap (algebraMap R S)
    have hX_unit_S : IsUnit (algebraMap R S X) := IsLocalization.Away.algebraMap_isUnit X
    have hX_not_p : X ∈ p.primeCompl := by
      intro hXp
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hXp hX_unit_S)
    have hX_unit_Lp : IsUnit (algebraMap R (Localization.AtPrime p) X) :=
      IsLocalization.map_units (Localization.AtPrime p) ⟨X, hX_not_p⟩
    let toFun : Localization.AtPrime p →ₐ[R] Localization.AtPrime P :=
      IsLocalization.liftAlgHom (M := p.primeCompl) (f := Algebra.ofId R (Localization.AtPrime P))
        (fun y => by
          have hyP : algebraMap R S y.1 ∈ P.primeCompl := y.2
          have := IsLocalization.map_units (Localization.AtPrime P) ⟨algebraMap R S y.1, hyP⟩
          simpa [IsScalarTower.algebraMap_apply R S (Localization.AtPrime P)] using this)
    let ψ : S →ₐ[R] Localization.AtPrime p :=
      { toRingHom := IsLocalization.Away.lift X hX_unit_Lp
        commutes' := fun r => IsLocalization.lift_eq (M := Submonoid.powers X) _ r }
    have hψ_units : ∀ y : P.primeCompl, IsUnit (ψ y.1) := by
      intro y
      rcases IsLocalization.mk'_surjective (Submonoid.powers X) y.1 with ⟨⟨r, z⟩, hmk⟩
      rcases (show ∃ n : ℕ, X ^ n = z.1 from z.2) with ⟨n, hz⟩
      have hmul : algebraMap R S z.1 * y.1 = algebraMap R S r := by
        rw [← hmk]
        exact IsLocalization.mk'_spec' S r z
      have hz_unit_S : IsUnit (algebraMap R S z.1) := by
        rw [← hz, map_pow]
        exact hX_unit_S.pow n
      have hr_not_p : r ∈ p.primeCompl := by
        intro hrp
        have hmem : algebraMap R S z.1 * y.1 ∈ P := by
          rw [hmul]
          exact hrp
        rcases hP.mem_or_mem hmem with hzP | hyP
        · exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hzP hz_unit_S)
        · exact y.2 hyP
      have hr_unit : IsUnit (algebraMap R (Localization.AtPrime p) r) :=
        IsLocalization.map_units (Localization.AtPrime p) ⟨r, hr_not_p⟩
      have hψ_mul : ψ (algebraMap R S z.1) * ψ y.1 = algebraMap R (Localization.AtPrime p) r := by
        rw [← map_mul, hmul, ψ.commutes]
      exact isUnit_of_mul_isUnit_right (hψ_mul.symm ▸ hr_unit)
    let invFun : Localization.AtPrime P →ₐ[R] Localization.AtPrime p :=
      { toRingHom := IsLocalization.lift (M := P.primeCompl) (g := ψ.toRingHom) hψ_units
        commutes' := fun r => by
          show IsLocalization.lift (M := P.primeCompl) (g := ψ.toRingHom) hψ_units
              (algebraMap S (Localization.AtPrime P) (algebraMap R S r)) =
            algebraMap R (Localization.AtPrime p) r
          rw [IsLocalization.lift_eq]
          exact ψ.commutes r }
    have hleft : ∀ x : Localization.AtPrime p, invFun (toFun x) = x := by
      have heq : invFun.comp toFun = AlgHom.id R (Localization.AtPrime p) := by
        apply IsLocalization.algHom_ext p.primeCompl
        ext
      intro x
      exact AlgHom.congr_fun heq x
    have hright : ∀ y : Localization.AtPrime P, toFun (invFun y) = y := by
      have hS : ∀ s : S, toFun (ψ s) = algebraMap S (Localization.AtPrime P) s := by
        have heq : toFun.comp ψ = IsScalarTower.toAlgHom R S (Localization.AtPrime P) := by
          apply IsLocalization.algHom_ext (Submonoid.powers X)
          ext
        intro s
        exact AlgHom.congr_fun heq s
      have heq : toFun.comp invFun = AlgHom.id R (Localization.AtPrime P) := by
        apply AlgHom.ext
        intro y
        induction y using Localization.induction_on with
        | H a =>
          rcases a with ⟨s, t⟩
          have ht : IsUnit (algebraMap S (Localization.AtPrime P) t.1) :=
            IsLocalization.map_units (Localization.AtPrime P) t
          apply ht.mul_left_cancel
          have h1 : algebraMap S (Localization.AtPrime P) t.1 * Localization.mk s t =
              algebraMap S (Localization.AtPrime P) s := by
            rw [Localization.mk_eq_mk']
            exact IsLocalization.mk'_spec' (Localization.AtPrime P) s t
          calc algebraMap S (Localization.AtPrime P) t.1 * toFun (invFun (Localization.mk s t))
              = toFun (invFun (algebraMap S (Localization.AtPrime P) t.1)) *
                  toFun (invFun (Localization.mk s t)) := by
                    rw [show invFun (algebraMap S (Localization.AtPrime P) t.1) = ψ t.1 from
                      IsLocalization.lift_eq hψ_units t.1, hS]
            _ = toFun (invFun (algebraMap S (Localization.AtPrime P) t.1 * Localization.mk s t)) := by
                  rw [← map_mul, ← map_mul]
            _ = toFun (invFun (algebraMap S (Localization.AtPrime P) s)) := by rw [h1]
            _ = algebraMap S (Localization.AtPrime P) s := by
                  rw [show invFun (algebraMap S (Localization.AtPrime P) s) = ψ s from
                    IsLocalization.lift_eq hψ_units s, hS]
            _ = algebraMap S (Localization.AtPrime P) t.1 * Localization.mk s t := h1.symm
      intro y
      exact AlgHom.congr_fun heq y
    exact ⟨AlgEquiv.ofAlgHom toFun invFun
      (AlgHom.ext hright) (AlgHom.ext hleft)⟩
  -- 3. Contradict Module.Finite R S
  have hfin : Module.Finite R S := hmain R S hdiag hloc
  rcases hfin.fg_top with ⟨s, hs⟩
  have hclear_finset : ∀ (t : Finset S),
      ∃ N : ℕ, ∀ x ∈ t, ∃ r : R, algebraMap R S (X ^ N) * x = algebraMap R S r := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    | @insert a t' _ ih =>
      rcases ih with ⟨N, hN⟩
      rcases IsLocalization.mk'_surjective (Submonoid.powers X) a with ⟨⟨ra, za⟩, hmk⟩
      rcases (show ∃ n : ℕ, X ^ n = za.1 from za.2) with ⟨na, hya⟩
      refine ⟨N + na, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · refine ⟨X ^ N * ra, ?_⟩
        have hspec : algebraMap R S za.1 * x = algebraMap R S ra := by
          rw [← hmk]
          exact IsLocalization.mk'_spec' S ra za
        rw [pow_add, map_mul, mul_assoc, hya, hspec, ← map_mul]
      · rcases hN x hx' with ⟨rx, hrx⟩
        refine ⟨X ^ na * rx, ?_⟩
        rw [pow_add, mul_comm (X ^ N) (X ^ na), map_mul, mul_assoc, hrx, ← map_mul]
  rcases hclear_finset s with ⟨N, hN⟩
  have hclear_all : ∀ y : S, ∃ r : R, algebraMap R S (X ^ N) * y = algebraMap R S r := by
    intro y
    have hy : y ∈ Submodule.span R (s : Set S) := by
      rw [hs]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro x hx
      exact hN x hx
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨rx, hrx⟩ ⟨ry, hry⟩
      exact ⟨rx + ry, by rw [mul_add, hrx, hry, map_add]⟩
    · rintro c x _ ⟨rx, hrx⟩
      refine ⟨c * rx, ?_⟩
      rw [Algebra.smul_def, mul_left_comm, hrx, ← map_mul]
  let pN1 : Submonoid.powers X := ⟨X ^ (N + 1), ⟨N + 1, rfl⟩⟩
  let y0 : S := Localization.mk 1 pN1
  rcases hclear_all y0 with ⟨r, hr⟩
  have h1 : algebraMap R S (X ^ (N + 1)) * y0 = (1 : S) := by
    change Localization.mk (X ^ (N + 1)) 1 * Localization.mk 1 pN1 = 1
    rw [Localization.mk_mul, mul_one, one_mul]
    exact Localization.mk_self pN1
  have h2 : algebraMap R S (X * r) = algebraMap R S 1 := by
    rw [map_mul, ← hr, ← mul_assoc, ← map_mul, ← pow_succ', h1, map_one]
  have hinj : Function.Injective (algebraMap R S) := by
    apply IsLocalization.injective (M := Submonoid.powers X) S
    intro z hz
    rcases (show ∃ n : ℕ, X ^ n = z from hz) with ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n Polynomial.X_ne_zero)
  have hXr : X * r = 1 := hinj h2
  have hev := congrArg (Polynomial.evalRingHom (0 : ℚ)) hXr
  rw [map_mul, map_one] at hev
  change Polynomial.eval 0 Polynomial.X * Polynomial.eval 0 r = 1 at hev
  rw [Polynomial.eval_X, zero_mul] at hev
  exact zero_ne_one hev
