import OMAStatements.S_mo_372841

namespace OMA.P_mo_372841

open OMA.S_mo_372841
open scoped MultiplierAlgebra Matrix.Norms.L2Operator

noncomputable section

private theorem fst_injective {A : Type} [NonUnitalCStarAlgebra A] :
    Function.Injective (fun m : 𝓜(ℂ, A) => m.fst) := by
  intro m n h
  change m.fst = n.fst at h
  apply DoubleCentralizer.ext ℂ A
  refine Prod.ext h (ContinuousLinearMap.ext fun x => ?_)
  have he (y : A) : (m.snd x - n.snd x) * y = 0 := by
    rw [sub_mul, m.central, n.central, h, sub_self]
  exact sub_eq_zero.mp ((CStarRing.mul_star_self_eq_zero_iff _).mp (he _))

private theorem snd_injective {A : Type} [NonUnitalCStarAlgebra A] :
    Function.Injective (fun m : 𝓜(ℂ, A) => m.snd) := by
  intro m n h
  change m.snd = n.snd at h
  apply DoubleCentralizer.ext ℂ A
  refine Prod.ext (ContinuousLinearMap.ext fun y => ?_) h
  have he (x : A) : x * (m.fst y - n.fst y) = 0 := by
    rw [mul_sub, ← m.central, ← n.central, h, sub_self]
  exact sub_eq_zero.mp ((CStarRing.star_mul_self_eq_zero_iff _).mp (he _))

private theorem mul_embed {A : Type} [NonUnitalCStarAlgebra A] (m : 𝓜(ℂ, A)) (a : A) :
    m * embed A a = embed A (m.fst a) := by
  apply snd_injective
  apply ContinuousLinearMap.ext
  intro x
  exact m.central x a

private theorem embed_mul {A : Type} [NonUnitalCStarAlgebra A] (m : 𝓜(ℂ, A)) (a : A) :
    embed A a * m = embed A (m.snd a) := by
  apply fst_injective
  apply ContinuousLinearMap.ext
  intro x
  exact (m.central a x).symm

private theorem sandwich_embed {A : Type} [NonUnitalCStarAlgebra A]
    (p : 𝓜(ℂ, A)) (a : A) :
    p * embed A a * p = embed A (p.fst (p.snd a)) := by
  rw [mul_assoc, embed_mul, mul_embed]

private theorem snd_one_eq_fst_one {A : Type} [CStarAlgebra A] (m : 𝓜(ℂ, A)) :
    m.snd 1 = m.fst 1 := by
  simpa using m.central 1 1

private theorem embed_eval {A : Type} [CStarAlgebra A] (m : 𝓜(ℂ, A)) :
    embed A (m.fst 1) = m := by
  apply fst_injective
  apply ContinuousLinearMap.ext
  intro x
  change m.fst 1 * x = m.fst x
  simpa [snd_one_eq_fst_one] using m.central 1 x

private theorem embed_one (A : Type) [CStarAlgebra A] :
    embed A 1 = (1 : 𝓜(ℂ, A)) := by
  simpa [DoubleCentralizer.one_fst] using embed_eval (1 : 𝓜(ℂ, A))

private def evalUnit (A : Type) [CStarAlgebra A] : 𝓜(ℂ, A) →⋆ₙₐ[ℂ] A where
  toFun m := m.fst 1
  map_zero' := by simp
  map_add' m n := by simp
  map_smul' c m := by
    change (c • m).fst 1 = c • m.fst 1
    rw [DoubleCentralizer.smul_fst]
    rfl
  map_mul' m n := by
    change m.fst (n.fst 1) = m.fst 1 * n.fst 1
    simpa [snd_one_eq_fst_one] using (m.central 1 (n.fst 1)).symm
  map_star' m := by simp [snd_one_eq_fst_one]

@[simp] private theorem eval_embed (A : Type) [CStarAlgebra A] (x : A) :
    evalUnit A (embed A x) = x := by
  change x * 1 = x
  exact mul_one x

private theorem eval_continuous (A : Type) [CStarAlgebra A] :
    @Continuous _ _ (strictTopology A) _ (evalUnit A) := by
  let : TopologicalSpace 𝓜(ℂ, A) := strictTopology A
  change Continuous (fun m : 𝓜(ℂ, A) => m.fst 1)
  have h : Continuous (fun m : 𝓜(ℂ, A) =>
      ((fun a : A => m.fst a), fun a : A => m.snd a)) :=
    continuous_induced_dom
  exact (continuous_apply (1 : A)).comp h.fst

private theorem embed_continuous (A : Type) [NonUnitalCStarAlgebra A] :
    @Continuous _ _ _ (strictTopology A) (embed A) := by
  apply continuous_induced_rng.mpr
  exact (continuous_pi fun a => continuous_id.mul continuous_const).prodMk
    (continuous_pi fun a => continuous_const.mul continuous_id)

private def liftHom {A B : Type} [CStarAlgebra A] [CStarAlgebra B] [FiniteDimensional ℂ A]
    (f : A →⋆ₙₐ[ℂ] B) : GeneralizedHom A B where
  hom := (embed B).comp (f.comp (evalUnit A))
  continuous := by
    let : TopologicalSpace 𝓜(ℂ, A) := strictTopology A
    let : TopologicalSpace 𝓜(ℂ, B) := strictTopology B
    let F : A →ₗ[ℂ] B :=
      { toFun := f, map_add' := map_add f, map_smul' := map_smul f }
    change Continuous (fun m : 𝓜(ℂ, A) => embed B (F (evalUnit A m)))
    exact (embed_continuous B).comp
      (F.continuous_of_finiteDimensional.comp (eval_continuous A))

@[simp] private theorem liftHom_apply {A B : Type}
    [CStarAlgebra A] [CStarAlgebra B] [FiniteDimensional ℂ A]
    (f : A →⋆ₙₐ[ℂ] B) (a : A) :
    (liftHom f).hom (embed A a) = embed B (f a) := by
  change embed B (f (evalUnit A (embed A a))) = _
  rw [eval_embed]

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ

private def cornerMap : ℂ →⋆ₙₐ[ℂ] M where
  toFun z := Matrix.single 0 0 z
  map_zero' := Matrix.single_zero _ _
  map_add' := Matrix.single_add _ _
  map_mul' a b := by simp
  map_smul' c z := (Matrix.smul_single c 0 0 z).symm
  map_star' z := by simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single]

private theorem cornerMap_apply (z : ℂ) : cornerMap z = Matrix.single 0 0 z := rfl

private theorem cornerMap_full : IsFullCorner (liftHom cornerMap) := by
  let p : M := Matrix.single 0 0 1
  refine ⟨?_, embed M p, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    simp only [liftHom_apply] at hab
    have h := congrArg (fun m : 𝓜(ℂ, M) => evalUnit M m 0 0) hab
    simpa [cornerMap_apply] using h
  · rw [← map_star]
    congr 1
    simp [p, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single]
  · rw [← map_mul]
    congr 1
    simp [p]
  · apply Set.ext
    intro m
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨cornerMap a, ?_⟩
      change embed M ((embed M p).fst ((embed M p).snd (cornerMap a))) =
        (liftHom cornerMap).hom (embed ℂ a)
      rw [liftHom_apply]
      congr 1
      change p * (cornerMap a * p) = cornerMap a
      simp [p, cornerMap_apply]
    · rintro ⟨b, rfl⟩
      refine ⟨b 0 0, ?_⟩
      change (liftHom cornerMap).hom (embed ℂ (b 0 0)) =
        embed M ((embed M p).fst ((embed M p).snd b))
      rw [liftHom_apply]
      congr 1
      change cornerMap (b 0 0) = p * (b * p)
      rw [← mul_assoc]
      simp [p, cornerMap_apply]
  · refine Dense.mono ?_ dense_univ
    intro b _
    rw [Matrix.matrix_eq_sum_single b]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro k _
    apply Submodule.subset_span
    refine ⟨(Matrix.single i 0 (b i k), Matrix.single 0 k 1), ?_⟩
    change Matrix.single i 0 (b i k) * (p * Matrix.single 0 k 1) = _
    simp [p]

private def signs (i : Fin 2) : ℂ := if i = 0 then 1 else -1

private def signMatrix : M := Matrix.diagonal signs

private theorem star_signMatrix : star signMatrix = signMatrix := by
  rw [Matrix.star_eq_conjTranspose, signMatrix, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  by_cases hi : i = 0 <;> simp [signs, hi]

private theorem signMatrix_sq : signMatrix * signMatrix = 1 := by
  rw [signMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases hi : i = 0 <;> simp [signs, hi]

private def signUnitary : unitary M :=
  ⟨signMatrix, Unitary.mem_iff.mpr ⟨by rw [star_signMatrix, signMatrix_sq],
    by rw [star_signMatrix, signMatrix_sq]⟩⟩

private def twist : M →⋆ₙₐ[ℂ] M :=
  (Unitary.conjStarAlgAut ℂ M signUnitary).toNonUnitalStarAlgHom

private theorem twist_apply (a : M) (i j : Fin 2) :
    twist a i j = signs i * a i j * signs j := by
  change (signMatrix * a * star signMatrix) i j = _
  rw [star_signMatrix]
  simp [signMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]

private theorem twist_corner (z : ℂ) : twist (cornerMap z) = cornerMap z := by
  ext i j
  rw [twist_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [cornerMap_apply, signs, hi, hj, eq_comm]

private theorem twist_moves (a : M) (ha : a = Matrix.single 0 1 1) : twist a ≠ a := by
  subst a
  intro h
  have he := congrArg (fun b : M => b 0 1) h
  change twist (Matrix.single 0 1 1) 0 1 = Matrix.single 0 1 1 0 1 at he
  rw [twist_apply] at he
  norm_num [signs] at he

private def diagonalHom : M →⋆ₙₐ[ℂ] M × M :=
  (NonUnitalStarAlgHom.id ℂ M).prod (NonUnitalStarAlgHom.id ℂ M)

private def twistedHom : M →⋆ₙₐ[ℂ] M × M :=
  (NonUnitalStarAlgHom.id ℂ M).prod twist

private theorem counterexample : ¬ (type_of% @OMA.S_mo_372841.main) := by
  intro h
  -- Use the same full corner as both legs, so the second leg extends by the identity.
  let j := liftHom cornerMap
  let u := liftHom twistedHom
  let v := liftHom diagonalHom
  have hc : u.hom.comp j.hom = v.hom.comp j.hom := by
    apply NonUnitalStarAlgHom.ext
    intro m
    obtain ⟨z, rfl⟩ : m ∈ Set.range (embed ℂ) := ⟨m.fst 1, embed_eval m⟩
    change u.hom (j.hom (embed ℂ z)) = v.hom (j.hom (embed ℂ z))
    simp only [u, v, j, liftHom_apply]
    congr 1
    exact Prod.ext rfl (twist_corner z)
  obtain ⟨D, inst, g, i, hp, hi⟩ := h ℂ M M j j cornerMap_full
  obtain ⟨w, ⟨hwg, hwi⟩, _⟩ := hp.2 (M × M) u v hc
  obtain ⟨_, p, _, hpp, hrange, _⟩ := hi
  let b := i.hom (embed M 1)
  obtain ⟨d, hd⟩ : b ∈ Set.range (fun d : D => embed D (p.fst (p.snd d))) := by
    rw [← hrange]
    exact ⟨1, rfl⟩
  change embed D (p.fst (p.snd d)) = b at hd
  have hfix : p * b * p = b := by
    rw [← hd, ← sandwich_embed]
    calc
      p * (p * embed D d * p) * p = (p * p) * embed D d * (p * p) := by
        simp only [mul_assoc]
      _ = p * embed D d * p := by rw [hpp]
  have hl : p * b = b := by
    calc
      p * b = p * (p * b * p) := congrArg (p * ·) hfix.symm
      _ = p * b * p := by simp only [← mul_assoc, hpp]
      _ = b := hfix
  have hr : b * p = b := by
    calc
      b * p = (p * b * p) * p := congrArg (· * p) hfix.symm
      _ = p * b * p := by rw [mul_assoc (p * b), hpp]
      _ = b := hfix
  let a : M := Matrix.single 0 1 1
  let y := g.hom (embed M a)
  have hy : b * y * b ∈ Set.range (fun x => i.hom (embed M x)) := by
    rw [hrange]
    let e := p.fst (p.snd d)
    have he : embed D e = b := hd
    refine ⟨(y * b).snd e, ?_⟩
    change embed D (p.fst (p.snd ((y * b).snd e))) = b * y * b
    rw [← sandwich_embed, ← embed_mul, he, ← mul_assoc, hl, mul_assoc, mul_assoc, hr]
    exact (mul_assoc b y b).symm
  obtain ⟨x, hx⟩ := hy
  change i.hom (embed M x) = b * y * b at hx
  have hwb : w.hom b = 1 := by
    change (w.hom.comp i.hom) (embed M 1) = _
    rw [hwi]
    exact (liftHom_apply diagonalHom 1).trans (embed_one (M × M))
  have hwy : w.hom y = embed (M × M) (a, twist a) := by
    change (w.hom.comp g.hom) (embed M a) = _
    rw [hwg]
    exact liftHom_apply twistedHom a
  have hxi : w.hom (i.hom (embed M x)) = embed (M × M) (x, x) := by
    change (w.hom.comp i.hom) (embed M x) = _
    rw [hwi]
    exact liftHom_apply diagonalHom x
  have hEq : embed (M × M) (x, x) = embed (M × M) (a, twist a) := by
    rw [← hxi, hx, map_mul, map_mul, hwb, hwy, one_mul, mul_one]
  have hab : (x, x) = (a, twist a) := by
    simpa using congrArg (evalUnit (M × M)) hEq
  exact twist_moves a rfl ((congrArg Prod.snd hab).symm.trans (congrArg Prod.fst hab))

end

end OMA.P_mo_372841

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372841.main) :=
  OMA.P_mo_372841.counterexample
