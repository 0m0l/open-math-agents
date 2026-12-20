import OMAStatements.S_mo_272476

open CategoryTheory CategoryTheory.Limits MonoidalCategory ZeroObject

namespace OMA.P_mo_272476

universe u v

variable {k : Type u} {G : Type v} [Field k] [Group G]

noncomputable section

private abbrev endRep (M : Rep.{u} k G) : Rep.{u} k G := (Rep.ihom M).obj M

private def dualTensorIso (M : Rep.{u} k G) [Module.Finite k M] :
    Rep.of M.ρ.dual ⊗ M ≅ endRep M :=
  Rep.mkIso (.mk (dualTensorHomEquiv k M.V M.V) (M.ρ.dualTensorHom_comm M.ρ))

-- Internal Hom preserves epimorphisms because a surjective linear map has a linear section.
private theorem projectiveTensor (M Q : Rep.{u} k G) (hQ : Projective Q) :
    Projective (M ⊗ Q) := by
  have : (ihom M).PreservesEpimorphisms := ⟨fun {X Y} f hf => by
    apply (Rep.epi_iff_surjective _).mpr
    have hs : Function.Surjective f.hom := (Rep.epi_iff_surjective f).mp hf
    obtain ⟨s, hs⟩ := f.hom.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr hs)
    intro g
    change M.V →ₗ[k] Y.V at g
    refine ⟨s.comp g, ?_⟩
    change f.hom.toLinearMap.comp (s.comp g) = g
    rw [← LinearMap.comp_assoc, hs, LinearMap.id_comp]⟩
  exact (ihom.adjunction M).map_projective Q hQ

private abbrev unitRep : Rep.{u} k G := Rep.trivial k G k

private def encode (M : Rep.{u} k G) :
    (M ⟶ M) ≃ₗ[k] (unitRep ⟶ endRep M) :=
  Linear.homCongr k (ρ_ M).symm (Iso.refl M) ≪≫ₗ
    Rep.MonoidalClosed.linearHomEquiv M unitRep M

private def unitEval : (unitRep (k := k) (G := G) ⟶ unitRep) →ₗ[k] k where
  toFun f := f.hom 1
  map_add' f g := by rw [Rep.add_hom]; rfl
  map_smul' a f := by rw [Rep.smul_hom]; rfl

private theorem unitEval_zero {f : unitRep (k := k) (G := G) ⟶ unitRep}
    (hf : unitEval f = 0) : f = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change f.hom.toLinearMap x = 0
  rw [← mul_one x]
  change f.hom.toLinearMap (x • (1 : k)) = 0
  rw [map_smul]
  change x • unitEval f = 0
  rw [hf, smul_zero]

private def coefficient {M Q : Rep.{u} k G} (e : endRep M ≅ unitRep ⊞ Q) :
    (M ⟶ M) →ₗ[k] k :=
  unitEval.comp ((Linear.rightComp k _ (e.hom ≫ biprod.fst)).comp (encode M).toLinearMap)

-- A map with zero trivial component factors through the projective part after uncurrying.
private theorem factors_of_coefficient_zero {M Q : Rep.{u} k G}
    (e : endRep M ≅ unitRep ⊞ Q) {f : M ⟶ M} (hf : coefficient e f = 0) :
    ∃ a : M ⟶ M ⊗ Q, ∃ b : M ⊗ Q ⟶ M, a ≫ b = f := by
  let c := encode M f
  let a := c ≫ e.hom ≫ biprod.snd
  let b : Q ⟶ endRep M := biprod.inr ≫ e.inv
  have hz : c ≫ e.hom ≫ biprod.fst = 0 := unitEval_zero hf
  have hab : a ≫ b = c := by
    have htotal : (biprod.fst : unitRep ⊞ Q ⟶ unitRep) ≫ biprod.inl +
        (biprod.snd : unitRep ⊞ Q ⟶ Q) ≫ biprod.inr = 𝟙 _ := biprod.total
    have hz' : (c ≫ e.hom) ≫ biprod.fst = 0 := by simpa only [Category.assoc] using hz
    calc
      a ≫ b = ((c ≫ e.hom) ≫
          (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr)) ≫ e.inv := by
        simp only [a, b, Preadditive.comp_add, ← Category.assoc, hz', zero_comp, zero_add]
      _ = c := by rw [htotal]; simp
  refine ⟨(ρ_ M).inv ≫ M ◁ a, (Rep.tensorHomEquiv M Q M).symm b, ?_⟩
  rw [Category.assoc]
  have hnat := (ihom.adjunction M).homEquiv_naturality_left_symm a b
  rw [Rep.homEquiv_def, Rep.homEquiv_def] at hnat
  change _ = (M ◁ a) ≫ _ at hnat
  have hc : (Rep.tensorHomEquiv M unitRep M).symm c = (ρ_ M).hom ≫ f := by
    change (Rep.tensorHomEquiv M unitRep M).symm
      (Rep.tensorHomEquiv M unitRep M ((ρ_ M).hom ≫ f)) = _
    exact Equiv.symm_apply_apply _ _
  calc
    _ = (ρ_ M).inv ≫ (Rep.tensorHomEquiv M unitRep M).symm (a ≫ b) :=
      congrArg (fun t : M ⊗ unitRep ⟶ M => (ρ_ M).inv ≫ t) hnat.symm
    _ = (ρ_ M).inv ≫ (ρ_ M).hom ≫ f := by rw [hab, hc]
    _ = f := Iso.inv_hom_id_assoc _ _

private theorem projective_of_scaled_factor {A M Q : Rep.{u} k G}
    (e : endRep M ≅ unitRep ⊞ Q) (hQ : Projective Q)
    {f : M ⟶ M} (hf : coefficient e f = 0)
    (i : A ⟶ M) (r : M ⟶ A) {s : k} (hs : s ≠ 0)
    (h : i ≫ f ≫ r = s • 𝟙 A) : Projective A := by
  obtain ⟨a, b, hab⟩ := factors_of_coefficient_zero e hf
  have := projectiveTensor M Q hQ
  let re : Retract A (M ⊗ Q) :=
    ⟨i ≫ a, s⁻¹ • (b ≫ r), by
      rw [Linear.comp_smul, Category.assoc, ← Category.assoc a, hab, h,
        smul_smul, inv_mul_cancel₀ hs, one_smul]⟩
  exact re.projective

private theorem orthogonal_projective {M Q A B : Rep.{u} k G}
    (e : endRep M ≅ unitRep ⊞ Q) (hQ : Projective Q)
    (i : A ⟶ M) (r : M ⟶ A) (j : B ⟶ M) (s : M ⟶ B)
    (hir : i ≫ r = 𝟙 A) (hjs : j ≫ s = 𝟙 B) (hjr : j ≫ r = 0) :
    Projective A ∨ Projective B := by
  by_cases ha : coefficient e (r ≫ i) = 0
  · left
    apply projective_of_scaled_factor e hQ ha i r (s := (1 : k)) one_ne_zero
    simp [← Category.assoc, hir]
  · right
    let f := coefficient e (r ≫ i) • (s ≫ j) - coefficient e (s ≫ j) • (r ≫ i)
    have hf : coefficient e f = 0 := by
      simp [f, smul_eq_mul, mul_comm]
    apply projective_of_scaled_factor e hQ hf j s ha
    simp [f, Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul,
      Linear.smul_comp, ← Category.assoc, hjs, hjr]

private def underlyingIso {A B : Rep.{u} k G} (e : A ≅ B) : A.V ≃ₗ[k] B.V :=
  LinearEquiv.ofLinearMap (e.hom.hom.toLinearMap) (e.inv.hom.toLinearMap)
    (by ext x; exact congrArg (fun f : B ⟶ B => f.hom x) e.inv_hom_id)
    (by ext x; exact congrArg (fun f : A ⟶ A => f.hom x) e.hom_inv_id)

private def biprodEquiv (A B : Rep.{u} k G) : (A ⊞ B : Rep k G).V ≃ₗ[k] A.V × B.V :=
  LinearEquiv.ofLinearMap
    ((biprod.fst : A ⊞ B ⟶ A).hom.toLinearMap.prod
      (biprod.snd : A ⊞ B ⟶ B).hom.toLinearMap)
    ((biprod.inl : A ⟶ A ⊞ B).hom.toLinearMap.coprod
      (biprod.inr : B ⟶ A ⊞ B).hom.toLinearMap)
    (by
      have h₁ (a : A) := congrArg (fun f : A ⟶ A => f.hom a) (biprod.inl_fst (X := A) (Y := B))
      have h₂ (b : B) := congrArg (fun f : B ⟶ A => f.hom b) (biprod.inr_fst (X := A) (Y := B))
      have h₃ (a : A) := congrArg (fun f : A ⟶ B => f.hom a) (biprod.inl_snd (X := A) (Y := B))
      have h₄ (b : B) := congrArg (fun f : B ⟶ B => f.hom b) (biprod.inr_snd (X := A) (Y := B))
      ext x <;>
        simp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.inl_apply,
          LinearMap.inr_apply, LinearMap.id_apply, map_zero, add_zero, zero_add,
          LinearMap.prod_apply] <;>
        first | exact h₁ x | exact h₂ x | exact h₃ x | exact h₄ x)
    (by
      ext x
      have h := congrArg (fun f : A ⊞ B ⟶ A ⊞ B => f.hom x) (biprod.total (X := A) (Y := B))
      exact h)

private theorem finite_left {A B : Rep.{u} k G}
    (i : A ⟶ B) (r : B ⟶ A) (h : i ≫ r = 𝟙 A) [Module.Finite k B] :
    Module.Finite k A :=
  Module.Finite.of_injective i.hom.toLinearMap
    (Function.LeftInverse.injective fun x => congrArg (fun f : A ⟶ A => f.hom x) h)

private theorem nonzero_of_end_split {M Q : Rep.{u} k G}
    (e : endRep M ≅ unitRep ⊞ Q) : ¬ IsZero M := by
  intro hz
  have : Subsingleton M.V := (Rep.isZero_iff k G M).mp hz
  have : Subsingleton (endRep M).V := by
    change Subsingleton (M.V →ₗ[k] M.V)
    infer_instance
  have : Subsingleton (unitRep (k := k) (G := G) ⊞ Q : Rep k G).V :=
    (underlyingIso e).symm.injective.subsingleton
  have : Subsingleton (k × Q.V) := (biprodEquiv unitRep Q).symm.injective.subsingleton
  exact one_ne_zero (congrArg Prod.fst (Subsingleton.elim ((1 : k), (0 : Q)) (0, 0)))

private theorem decompose {M Q : Rep.{u} k G} [Module.Finite k M]
    (e : endRep M ≅ unitRep ⊞ Q) (hQ : Projective Q) :
    ∃ A P : Rep.{u} k G, Indecomposable A ∧ Projective P ∧ Nonempty (M ≅ A ⊞ P) := by
  classical
  -- Choose the smallest nonzero summand with a projective complement.
  let candidate (n : ℕ) := ∃ A P : Rep.{u} k G,
    ¬ IsZero A ∧ Projective P ∧ Nonempty (M ≅ A ⊞ P) ∧ Module.finrank k A.V = n
  have hex : ∃ n, candidate n :=
    ⟨Module.finrank k M.V, M, 0, nonzero_of_end_split e, (isZero_zero _).projective,
      ⟨isoBiprodZero (isZero_zero _)⟩, rfl⟩
  obtain ⟨A, P, hA, hP, ⟨d⟩, hrank⟩ := Nat.find_spec hex
  refine ⟨A, P, ⟨hA, ?_⟩, hP, ⟨d⟩⟩
  intro Y Z f
  by_contra h
  push Not at h
  let iA : A ⟶ M := biprod.inl ≫ d.inv
  let rA : M ⟶ A := d.hom ≫ biprod.fst
  have hiA : iA ≫ rA = 𝟙 A := by simp [iA, rA]
  have : Module.Finite k A := finite_left iA rA hiA
  have smaller {B C : Rep.{u} k G} (g : A ≅ B ⊞ C)
      (hB : ¬ IsZero B) (hC : ¬ IsZero C) (hC' : Projective C) : False := by
    have : Module.Finite k B := finite_left (biprod.inl ≫ g.inv) (g.hom ≫ biprod.fst) (by simp)
    have : Module.Finite k C := finite_left (biprod.inr ≫ g.inv) (g.hom ≫ biprod.snd) (by simp)
    have hs := ((underlyingIso g).trans (biprodEquiv B C)).finrank_eq
    rw [Module.finrank_prod] at hs
    have : Nontrivial C.V := not_subsingleton_iff_nontrivial.mp
      (fun hsub => hC ((Rep.isZero_iff k G C).mpr hsub))
    have hp : 0 < Module.finrank k C.V := Module.finrank_pos
    have := hP
    have := hC'
    have hb : candidate (Module.finrank k B.V) :=
      ⟨B, C ⊞ P, hB, inferInstance,
        ⟨d ≪≫ biprod.mapIso g (Iso.refl P) ≪≫ biprod.associator B C P⟩, rfl⟩
    have hl := Nat.find_min' hex hb
    omega
  let i : Y ⟶ M := biprod.inl ≫ f.inv ≫ iA
  let r : M ⟶ Y := rA ≫ f.hom ≫ biprod.fst
  let j : Z ⟶ M := biprod.inr ≫ f.inv ≫ iA
  let s : M ⟶ Z := rA ≫ f.hom ≫ biprod.snd
  have hir : i ≫ r = 𝟙 Y := by simp [i, r, reassoc_of% hiA]
  have hjs : j ≫ s = 𝟙 Z := by simp [j, s, reassoc_of% hiA]
  have hjr : j ≫ r = 0 := by simp [j, r, reassoc_of% hiA]
  rcases orthogonal_projective e hQ i r j s hir hjs hjr with hy | hz
  · exact smaller (f ≪≫ biprod.braiding Y Z) h.2 h.1 hy
  · exact smaller f h.1 h.2 hz

end

end OMA.P_mo_272476

theorem OMA.solution : type_of% @OMA.S_mo_272476.main := by
  intro k G _ _ _ p hp _ hG M _ Q hQ e
  exact OMA.P_mo_272476.decompose
    ((OMA.P_mo_272476.dualTensorIso M).symm ≪≫ e) hQ
