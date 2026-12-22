import OMAStatements.S_mo_360822
import Mathlib

-- Problem: mo-360822
-- Upstream: https://mathoverflow.net/questions/360822
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_360822
open OMA.S_mo_360822
universe u
variable {K : Type u} [Field K] {W U V : Type u} [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

noncomputable def te (K W V : Type u) [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] [Module.Finite K W] :
    TensorProduct K W V ≃ₗ[K] (Module.Dual K W →ₗ[K] V) :=
  (TensorProduct.congr (Module.evalEquiv K W) (LinearEquiv.refl K V)).trans
    (dualTensorHomEquiv K (Module.Dual K W) V)

lemma left (A : W →ₗ[K] U) (t : TensorProduct K W V) (p : Module.Dual K U) :
    tensorToHomDual K U V (TensorProduct.map A LinearMap.id t) p =
      tensorToHomDual K W V t (p.comp A) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w v => simp [tensorToHomDual, dualTensorHom_apply]
  | add a b ha hb => simp [ha, hb]

lemma right (B : V →ₗ[K] V) (t : TensorProduct K W V) (p : Module.Dual K W) :
    tensorToHomDual K W V (TensorProduct.map LinearMap.id B t) p =
      B (tensorToHomDual K W V t p) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w v => simp [tensorToHomDual, dualTensorHom_apply]
  | add a b ha hb => simp [ha, hb]

lemma equivT (A : W →ₗ[K] W) (B : V →ₗ[K] V) (t : TensorProduct K W V) :
    tensorToHomDual K W V (diagonalTensorAction K A B t) =
      homAction K (dualAction K A) B (tensorToHomDual K W V t) := by
  ext p
  simp only [diagonalTensorAction, LinearMap.add_apply, map_add, left, right,
    homAction, LinearMap.sub_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply,
    dualAction, LinearMap.neg_apply, map_neg, sub_neg_eq_add]
  rw [add_comm]
  rfl

variable {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]

lemma single (F : CompletedTensor K M V) (n : ℕ) (p : Module.Dual K (M n)) :
    completedTensorToHom K M V F (DFinsupp.single n p) = tensorToHomDual K (M n) V (F n) p := by
  simp [completedTensorToHom]

lemma bij [∀ n, Module.Finite K (M n)] :
    Function.Bijective (completedTensorToHom K M V) := by
  exact ((LinearEquiv.piCongrRight fun n => te K (M n) V).trans
    (DFinsupp.lsum K (M := fun n => Module.Dual K (M n)) (N := V))).bijective

lemma equivC (A : ∀ n, M n →ₗ[K] M n) (B : V →ₗ[K] V) (F : CompletedTensor K M V) :
    completedTensorToHom K M V (completedTensorAction K M V A B F) =
      homAction K (restrictedDualAction K M A) B (completedTensorToHom K M V F) := by
  apply DFinsupp.lhom_ext
  intro n p
  simp only [single, completedTensorAction, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, equivT, homAction, LinearMap.sub_apply, LinearMap.llcomp_apply,
    LinearMap.lcomp_apply, restrictedDualAction, DFinsupp.lsum_single, DFinsupp.lsingle_apply]

lemma equivP (A : ∀ n m, M n →ₗ[K] M m) (d : ℕ) (B : V →ₗ[K] V) (F : CompletedTensor K M V) :
    completedTensorToHom K M V (diagonalPosAction K M V A d B F) =
      homAction K (contragredientPosAction K M A d) B (completedTensorToHom K M V F) := by
  apply DFinsupp.lhom_ext
  intro m p
  simp only [single, diagonalPosAction, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, homAction, LinearMap.sub_apply, LinearMap.llcomp_apply,
    LinearMap.lcomp_apply, contragredientPosAction, DFinsupp.lsum_single,
    LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, right, left,
    LinearMap.neg_apply, map_neg, DFinsupp.lsingle_apply, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [add_comm]
  rfl

lemma coord (A : ∀ n m, M n →ₗ[K] M m) (d : ℕ)
    (h : ∀ n m, m + d < n → A n m = 0)
    (m : ℕ) (p : Module.Dual K (M m)) (n : ℕ) :
    contragredientPosAction K M A d (DFinsupp.single m p) n = -(p.comp (A n m)) := by
  simp only [contragredientPosAction, DFinsupp.lsum_single, LinearMap.sum_apply,
    LinearMap.comp_apply, DFinsupp.lsingle_apply, DFinsupp.finsetSum_apply]
  rw [Finset.sum_eq_single n]
  · rw [DFinsupp.single_eq_same]
    rfl
  · intro j _ hj
    exact DFinsupp.single_eq_of_ne (Ne.symm hj)
  · intro hn
    simp only [Finset.mem_range, not_lt] at hn
    rw [DFinsupp.single_eq_same, h n m (by omega)]
    ext w
    simp

lemma degree (A : ∀ n, M n →ₗ[K] M n) (q : RestrictedDual K M) (n : ℕ) :
    restrictedDualAction K M A q n = dualAction K (A n) (q n) := by
  have e : (DFinsupp.lapply n).comp (restrictedDualAction K M A) =
      (dualAction K (A n)).comp (DFinsupp.lapply n) := by
    apply DFinsupp.lhom_ext
    intro m p
    by_cases h : n = m
    · subst m
      simp [restrictedDualAction]
    · simp [restrictedDualAction, DFinsupp.single_eq_of_ne h]
  exact DFunLike.congr_fun e q

lemma comm (A : ∀ n, M n →ₗ[K] M n) (P Q : ∀ n m, M n →ₗ[K] M m) (d e : ℕ)
    (hp : ∀ n m, m + d < n → P n m = 0) (hq : ∀ n m, m + e < n → Q n m = 0)
    (hc : ∀ n m w, A m (P n m w) - P n m (A n w) = Q n m w)
    (q : RestrictedDual K M) :
    restrictedDualAction K M A (contragredientPosAction K M P d q) = contragredientPosAction K M Q e q +
      contragredientPosAction K M P d (restrictedDualAction K M A q) := by
  let X := restrictedDualAction K M A
  let Y := contragredientPosAction K M P d
  have he : X.comp Y = contragredientPosAction K M Q e + Y.comp X := by
    apply DFinsupp.lhom_ext
    intro m p
    ext n w
    simp only [X, Y, LinearMap.add_apply, LinearMap.comp_apply, DFinsupp.add_apply,
      degree, coord P d hp, coord Q e hq]
    simp only [restrictedDualAction, DFinsupp.lsum_single, LinearMap.comp_apply,
      DFinsupp.lsingle_apply, coord P d hp, dualAction, LinearMap.neg_apply,
      LinearMap.lcomp_apply, ← hc, map_sub]
    abel
  exact DFunLike.congr_fun he q

lemma inv [∀ n, Module.Finite K (M n)] (A : ∀ n m, M n →ₗ[K] M m) (d : ℕ)
    (B : V →ₗ[K] V) (F : CompletedTensor K M V) :
    diagonalPosAction K M V A d B F = 0 ↔
      ∀ q, completedTensorToHom K M V F (contragredientPosAction K M A d q) =
        B (completedTensorToHom K M V F q) := by
  rw [← (bij (K := K) (M := M) (V := V)).1.eq_iff, map_zero, equivP,
    LinearMap.ext_iff]
  simp only [homAction, LinearMap.sub_apply, LinearMap.llcomp_apply,
    LinearMap.lcomp_apply, LinearMap.zero_apply, sub_eq_zero]
  exact forall_congr' fun _ => eq_comm

lemma stable {T : Type u} [AddCommMonoid T] [Module K T]
    (X Y Z : T →ₗ[K] T) (A B C : V →ₗ[K] V)
    (hx : ∀ t, X (Y t) = Z t + Y (X t)) (ha : ∀ v, A (B v) - B (A v) = C v)
    (f : T →ₗ[K] V) (hy : ∀ t, f (Y t) = B (f t)) (hz : ∀ t, f (Z t) = C (f t))
    (q : T) : homAction K X A f (Y q) = B (homAction K X A f q) := by
  simp only [homAction, LinearMap.sub_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply,
    hx, map_add, hz, hy, map_sub, ← ha]
  abel

end OMA.Aux_mo_360822

open OMA.S_mo_360822 OMA.Aux_mo_360822

theorem OMA.solution : type_of% @OMA.S_mo_360822.main := by
  intro K _ D
  let := D.addL
  let := D.modL
  let := D.addM
  let := D.modM
  let := D.finM
  let := D.addV
  let := D.modV
  let H := completedTensorToHom K D.M D.V
  let T := tensorToHomDual K (D.M 0) D.V
  let P := fun a => diagonalPosAction K D.M D.V (D.actPos_M a) (D.degBound a) (D.actPos_V a)
  let R := fun a => contragredientPosAction K D.M (D.actPos_M a) (D.degBound a)
  have ht : Function.Bijective T := (te K (D.M 0) D.V).bijective
  have hh : Function.Bijective H := bij
  have hi (F : CompletedTensor K D.M D.V) :
      (∀ a, P a F = 0) ↔ ∀ a q, H F (R a q) = D.actPos_V a (H F q) :=
    forall_congr' fun a => inv _ _ _ _
  refine ⟨⟨ht, fun x => equivT _ _⟩, ⟨hh, fun x => equivC _ _⟩, hi, ?_⟩
  intro g hg
  have uniq (F G : CompletedTensor K D.M D.V) (hf : ∀ a, P a F = 0)
      (hk : ∀ a, P a G = 0) (h : F 0 = G 0) : F = G := by
    apply hh.1
    have he := D.freeGen_restrictedDual.1 (a₁ := ⟨H F, (hi F).mp hf⟩)
      (a₂ := ⟨H G, (hi G).mp hk⟩)
    apply congrArg Subtype.val (he ?_)
    ext p
    simp only [H, LinearMap.comp_apply, DFinsupp.lsingle_apply, single, h]
  have ex (w : D.L) : ∃ F : CompletedTensor K D.M D.V, (∀ a, P a F = 0) ∧ F 0 = g w := by
    obtain ⟨f, hf⟩ := D.freeGen_restrictedDual.2 (T (g w))
    obtain ⟨F, hF⟩ := hh.2 f.val
    refine ⟨F, (hi F).mpr (by rw [hF]; exact f.property), ht.1 ?_⟩
    change f.val.comp (DFinsupp.lsingle 0) = T (g w) at hf
    rw [← hf, ← hF]
    ext p
    exact (single F 0 p).symm
  choose f hf hf0 using ex
  let Φ : D.L →ₗ[K] CompletedTensor K D.M D.V :=
    { toFun := f
      map_add' := fun w v => uniq _ _ (hf _) (fun a => by rw [map_add, hf, hf, add_zero])
        (by simp [hf0])
      map_smul' := fun c w => uniq _ _ (hf _) (fun a => by simp [hf])
        (by simp [hf0]) }
  refine ⟨Φ, ⟨?_, fun a w => hf w a, hf0⟩, ?_⟩
  · intro x w
    apply uniq _ _ (hf _)
    · apply (hi _).mpr
      unfold H
      rw [equivC]
      intro a
      exact stable (restrictedDualAction K D.M (D.actG_M x)) (R a) (R (D.adPos x a))
        (D.actG_V x) (D.actPos_V a) (D.actPos_V (D.adPos x a))
        (comm (D.actG_M x) (D.actPos_M a) (D.actPos_M (D.adPos x a)) _ _
          (D.actPos_M_eq_zero a)
          (D.actPos_M_eq_zero (D.adPos x a)) (D.comm_M x a)) (D.comm_V x a)
        (H (f w)) ((hi _).mp (hf w) a) ((hi _).mp (hf w) (D.adPos x a))
    · change f _ 0 = diagonalTensorAction K (D.actG_M x 0) (D.actG_V x) (f w 0)
      rw [hf0, hg, hf0]
  · rintro Ψ ⟨_, hp, h0⟩
    apply LinearMap.ext
    intro w
    exact uniq _ _ (fun a => hp a w) (hf w) ((h0 w).trans (hf0 w).symm)
