import OMAStatements.S_mo_484753
import Mathlib.Analysis.InnerProductSpace.Adjoint

open OMA.S_mo_484753
open scoped RealInnerProductSpace

namespace OMA.P_mo_484753

theorem detNegId {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] :
    (-LinearMap.id : E →ₗ[ℝ] E).det = (-1 : ℝ) ^ Module.finrank ℝ E := by
  rw [← neg_one_smul ℝ, LinearMap.det_smul]
  simp

theorem detNoNeg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] E)
    (hf : ∀ x y, inner ℝ (f x) (f y) = inner ℝ (x) (y))
    (hk : LinearMap.ker (f + 1) = ⊥) : f.det = 1 := by
  have hleft : f.adjoint * f = 1 := by
    ext x
    apply ext_inner_right ℝ
    intro y
    simpa only [Module.End.mul_apply, Module.End.one_apply, LinearMap.adjoint_inner_left]
      using hf x y
  have hmul : (f + 1).adjoint * f = f + 1 := by
    rw [map_add, LinearMap.adjoint_one, add_mul, hleft, one_mul, add_comm]
  have hdet : (f + 1).adjoint.det = (f + 1).det := by
    let b := stdOrthonormalBasis ℝ E
    rw [← LinearMap.det_toMatrix b.toBasis (f + 1).adjoint, LinearMap.toMatrix_adjoint b b]
    rw [Matrix.det_conjTranspose, star_trivial, LinearMap.det_toMatrix]
  have hn : (f + 1).det ≠ 0 := by simpa [LinearMap.det_eq_zero_iff_ker_ne_bot, hk]
  have h := congrArg LinearMap.det hmul
  rw [map_mul, hdet] at h
  exact mul_left_cancel₀ hn (h.trans (mul_one _).symm)

theorem detOrth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] E)
    (hf : ∀ x y, inner ℝ (f x) (f y) = inner ℝ (x) (y)) :
    f.det = (-1 : ℝ) ^ Module.finrank ℝ (LinearMap.ker (f + 1)) := by
  let K := LinearMap.ker (f + 1)
  have hneg (x : E) (hx : x ∈ K) : f x = -x :=
    eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hx)
  let p : E →ₗ[ℝ] E := f
  have hQ : Kᗮ ≤ Kᗮ.comap p := by
    intro x hx
    refine (Submodule.mem_orthogonal _ _).2 fun y hy => ?_
    have h := hf y x
    rw [hneg y hy, inner_neg_left, (Submodule.mem_orthogonal _ _).1 hx y hy] at h
    exact neg_eq_zero.mp h
  let q : Kᗮ →ₗ[ℝ] Kᗮ := p.restrict fun _ hx => hQ hx
  have hq : q.det = 1 := by
    apply detNoNeg q (fun x y => hf x y)
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxK : (x : E) ∈ K := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    exact Subtype.ext (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).1 x.2 x hxK))
  let e := K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal
  let b : (K × Kᗮ) →ₗ[ℝ] K × Kᗮ := (-LinearMap.id).prodMap q
  have hc : e.conj b = f := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨y,z⟩, rfl⟩ := e.surjective x
    simpa [e, b, q, LinearEquiv.conj_apply_apply, map_add, hneg y y.2, p]
  have hd : f.det = b.det := by
    rw [← hc, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]
  change f.det = (-1 : ℝ) ^ Module.finrank ℝ K
  rw [hd, show b = (-LinearMap.id).prodMap q from rfl, LinearMap.det_prodMap,
    detNegId, hq, mul_one]

theorem fixedDet {G : Type} [Group G] {n : ℕ} (V : OrthogonalRep G n)
    (T : EquivOrthAut V) (H : Subgroup G) :
    (fixedRestriction V T H).det = (-1 : ℝ) ^ Module.finrank ℝ (negOneFixedSubspace V T H) := by
  let W := fixedSubspace V H
  let f := fixedRestriction V T H
  let E := LinearMap.ker (f + 1)
  let e : E ≃ₗ[ℝ] negOneFixedSubspace V T H :=
    { toFun := fun x => ⟨x.1.1, congrArg Subtype.val (LinearMap.mem_ker.mp x.2), x.1.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, Subtype.ext x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← e.finrank_eq]
  let i (x : W) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x.1
  letI c : InnerProductSpace.Core ℝ W :=
    { inner := fun x y => inner ℝ (i x) (i y)
      conj_inner_symm := fun x y => inner_conj_symm _ _
      re_inner_nonneg := fun x => inner_self_nonneg
      add_left := fun x y z => by
        rw [show i (x + y) = i x + i y from rfl, inner_add_left]
      smul_left := fun x y r => by
        rw [show i (r • x) = r • i x from rfl, inner_smul_left]
      definite := fun _ h => Subtype.ext (congrArg (WithLp.ofLp) (inner_self_eq_zero.mp h)) }
  letI := c.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ W)
  apply detOrth f
  intro x y
  change inner ℝ (i (f x)) (i (f y)) = inner ℝ (i x) (i y)
  simp only [i, EuclideanSpace.inner_toLp_toLp, star_trivial]
  exact T.isOrth y.1 x.1

theorem sumSign {G : Type} [Group G] {n m : ℕ} (V : OrthogonalRep G n)
    (W : OrthogonalRep G m) (H : Subgroup G) :
    tomDieckSign (directSumRep V W) H = tomDieckSign V H * tomDieckSign W H := by
  let e : (Fin (n+m) → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) × (Fin m → ℝ) :=
    (LinearEquiv.piCongrLeft ℝ (fun _ => ℝ) finSumFinEquiv).symm.trans
      (LinearEquiv.sumArrowLequivProdArrow _ _ _ _)
  have hf (x : Fin (n+m) → ℝ) (g : G) :
      e ((directSumRep V W).ρ g x) = (V.ρ g (e x).1, W.ρ g (e x).2) := by
    apply Prod.ext <;> funext j
    · change (directSumRep V W).ρ g x (Fin.castAdd m j) = V.ρ g (fun k => x (Fin.castAdd m k)) j
      simp [directSumRep, j.isLt]
    · change (directSumRep V W).ρ g x (Fin.natAdd n j) = W.ρ g (fun k => x (Fin.natAdd n k)) j
      have h : ¬ (Fin.natAdd n j).val < n := by simp [Fin.natAdd]
      simp [directSumRep, h, Fin.natAdd]
  have hm : (fixedSubspace (directSumRep V W) H).map e.toLinearMap =
      (fixedSubspace V H).prod (fixedSubspace W H) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun g hg => congrArg Prod.fst ((hf x g).symm.trans (congrArg e (hx g hg))),
        fun g hg => congrArg Prod.snd ((hf x g).symm.trans (congrArg e (hx g hg)))⟩
    · intro hy
      refine ⟨e.symm y, fun g hg => e.injective ?_, e.apply_symm_apply y⟩
      rw [hf, e.apply_symm_apply]
      exact Prod.ext (hy.1 g hg) (hy.2 g hg)
  let d := (e.ofSubmodules _ _ hm).trans
    (show ((fixedSubspace V H).prod (fixedSubspace W H) : Submodule ℝ _) ≃ₗ[ℝ]
        (fixedSubspace V H) × (fixedSubspace W H) from
      { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  simp only [tomDieckSign, d.finrank_eq, Module.finrank_prod, pow_add]

theorem complexSign {G : Type} [Group G] {n : ℕ} (V : OrthogonalRep G n)
    (h : HasEquivComplexStructure V) (H : Subgroup G) : tomDieckSign V H = 1 := by
  obtain ⟨J, hJ, hj⟩ := h
  let W := fixedSubspace V H
  let j : W →ₗ[ℝ] W := J.restrict (fun x hx g hg => by rw [← hj, hx g hg])
  have hsq : j * j = -LinearMap.id := by
    exact LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun hJ x.1)
  have hd := congrArg LinearMap.det hsq
  rw [map_mul, detNegId] at hd
  apply Even.neg_one_pow
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).1
  have hnon := mul_self_nonneg j.det
  by_contra hn
  have ho : Odd (Module.finrank ℝ W) := Nat.not_even_iff_odd.mp
    (fun he => hn (he.neg_one_pow))
  rw [ho.neg_one_pow] at hd
  linarith

def trivialRep (n : ℕ) : OrthogonalRep C2 n where
  ρ := 1
  isOrth _ _ _ := rfl

def scalar : C2 → ℝ
  | .one => 1
  | .neg => -1

def signRep : OrthogonalRep C2 1 where
  ρ :=
    { toFun := fun g => scalar g • 1
      map_one' := by change (1 : ℝ) • _ = _; exact one_smul _ _
      map_mul' := by
        intro a b
        have h : scalar (a * b) = scalar a * scalar b := by
          cases a <;> cases b
          · change (1 : ℝ) = 1 * 1; norm_num
          · change (-1 : ℝ) = 1 * -1; norm_num
          · change (-1 : ℝ) = -1 * 1; norm_num
          · change (1 : ℝ) = -1 * -1; norm_num
        simp only [h, mul_smul, smul_mul_assoc, one_mul] }
  isOrth g x y := by
    change dotProduct (scalar g • x) (scalar g • y) = dotProduct x y
    cases g <;> simp [scalar, neg_dotProduct, dotProduct_neg]

theorem botSign {n : ℕ} (V : OrthogonalRep C2 n) :
    tomDieckSign V ⊥ = (-1 : ℤ) ^ n := by
  have h : fixedSubspace V ⊥ = ⊤ := by
    ext x
    change (∀ g ∈ (⊥ : Subgroup C2), _) ↔ True
    simp [Subgroup.mem_bot]
  rw [tomDieckSign, h]
  simp [finrank_top, Module.finrank_pi_fintype]

theorem trivialSign (n : ℕ) (H : Subgroup C2) :
    tomDieckSign (trivialRep n) H = (-1 : ℤ) ^ n := by
  have h : fixedSubspace (trivialRep n) H = ⊤ := by
    ext x
    exact iff_of_true (fun _ _ => rfl) trivial
  rw [tomDieckSign, h]
  simp [finrank_top, Module.finrank_pi_fintype]

theorem signTop : tomDieckSign signRep ⊤ = 1 := by
  have h : fixedSubspace signRep ⊤ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hneg : -x = x := by
      simpa [signRep, scalar] using hx C2.neg (Subgroup.mem_top _)
    funext i
    have hi := congrFun hneg i
    change -x i = x i at hi
    change x i = 0
    linarith
  rw [tomDieckSign, h]
  simp

theorem surjectSign (u : Subgroup C2 → ℤ) (hu : ∀ H, u H = 1 ∨ u H = -1) :
    ∃ (n : ℕ) (V : OrthogonalRep C2 n), ∀ H, tomDieckSign V H = u H := by
  have hh (H : Subgroup C2) : H = ⊥ ∨ H = ⊤ := by
    by_cases h : C2.neg ∈ H
    · right
      apply top_unique
      intro g _
      cases g
      · exact H.one_mem
      · exact h
    · left
      apply le_bot_iff.mp
      intro g hg
      cases g
      · exact Subgroup.one_mem _
      · exact (h hg).elim
  rcases hu ⊥ with ha | ha <;> rcases hu ⊤ with hb | hb
  · exact ⟨0, trivialRep 0, fun H => (hh H).elim
      (fun h => by simp [h, ha, trivialSign]) (fun h => by simp [h, hb, trivialSign])⟩
  · exact ⟨2, directSumRep (trivialRep 1) signRep, fun H => (hh H).elim
      (fun h => by norm_num [h, ha, botSign])
      (fun h => by simp [h, hb, sumSign, trivialSign, signTop])⟩
  · exact ⟨1, signRep, fun H => (hh H).elim
      (fun h => by simp [h, ha, botSign]) (fun h => by simp [h, hb, signTop])⟩
  · exact ⟨1, trivialRep 1, fun H => (hh H).elim
      (fun h => by simp [h, ha, trivialSign]) (fun h => by simp [h, hb, trivialSign])⟩

end OMA.P_mo_484753

open OMA.P_mo_484753

theorem OMA.solution : type_of% @OMA.S_mo_484753.main := by
  refine ⟨?_, ?_, @sumSign, ?_, @complexSign, surjectSign⟩
  · intro G _ n V T
    refine ⟨?_, fixedDet V T⟩
    intro g x hx
    change T.toLinearMap x + x = 0 at hx
    change T.toLinearMap (V.ρ g x) + V.ρ g x = 0
    rw [T.comm, ← map_add, hx, map_zero]
  · intro G _ n V H
    have h : fixedRestriction V (negIdAut V) H = -LinearMap.id := by ext; rfl
    rw [h, detNegId]
    norm_cast
  · intro G _ n V H
    rw [sumSign, tomDieckSign, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
