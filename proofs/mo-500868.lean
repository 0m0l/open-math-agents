import OMAStatements.S_mo_500868
import Mathlib

namespace OMA.P_mo_500868
open OMA.S_mo_500868

lemma normHom_val {G : Type} [Group G] (H : Subgroup G) (M : Type)
    [CommGroup M] [MulDistribMulAction G M] [Fintype H] (x : M) :
    (normHom H M x : M) = ∏ h : H, (h : G) • x := rfl

lemma smul_prod'' {G : Type} [Group G] {M : Type} [CommGroup M] [MulDistribMulAction G M]
    {ι : Type} [Fintype ι] (g : G) (f : ι → M) : g • ∏ i, f i = ∏ i, g • f i := by
  change MulDistribMulAction.toMonoidHom M g (∏ i, f i) = _
  rw [map_prod]; rfl

def cEquiv {G : Type} [Group G] (H : Subgroup G) [hN : H.Normal] (g : G) : H ≃ H where
  toFun h := ⟨g⁻¹ * h * g, by simpa using hN.conj_mem h h.2 g⁻¹⟩
  invFun h := ⟨g * h * g⁻¹, hN.conj_mem h h.2 g⟩
  left_inv h := by ext; simp [mul_assoc]
  right_inv h := by ext; simp [mul_assoc]

end OMA.P_mo_500868

open OMA.S_mo_500868 OMA.P_mo_500868 in
/-- Norm maps kill augmentation generators by reindexing, descend via conjugation-reindexing,
compose via the bijection `G/H × H → G`; inverse limits are handled by evaluation, and the
tower limit is not finitely generated since `|S|` vectors cannot span `(ZMod p)^(|S|+1)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_500868.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G M _ _ _ _
    rw [augSubgroup, Subgroup.closure_le]
    rintro _ ⟨g, x, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    apply Subtype.ext
    rw [normHom_val, normHom_val]
    exact Fintype.prod_equiv (Equiv.mulRight (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup G))) _ _
      (fun h => by simp [mul_smul])
  · intro G _ H hN _ M _ _
    have key : ∀ (g : G) (x : M),
        normHom H M (g • x) = (QuotientGroup.mk g : G ⧸ H) • normHom H M x := by
      intro g x
      apply Subtype.ext
      obtain ⟨h0, hh0⟩ := QuotientGroup.mk_out_eq_mul H g
      have hfix : (h0 : G) • (∏ h : H, (h : G) • x) = ∏ h : H, (h : G) • x :=
        (normHom H M x).2 h0 h0.2
      change ∏ h : H, (h : G) • g • x =
        (Quotient.out (QuotientGroup.mk g : G ⧸ H)) • ∏ h : H, (h : G) • x
      rw [hh0, mul_smul, hfix, smul_prod'']
      refine Fintype.prod_equiv (cEquiv H g) _ _ (fun h => ?_)
      show (h : G) • g • x = g • ((g⁻¹ * h * g) • x)
      rw [← mul_smul, ← mul_smul]
      congr 1
      group
    refine ⟨QuotientGroup.map _ _ (normHom H M) ?_, fun x => rfl⟩
    rw [augSubgroup, Subgroup.closure_le]
    rintro _ ⟨g, x, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, map_mul, map_inv, key]
    exact Subgroup.subset_closure ⟨_, _, rfl⟩
  · intro G _ H hN _ _ _ M _ _ x
    have e1 : ((normHom (⊤ : Subgroup (G ⧸ H)) (fixedSubgroup H M) (normHom H M x)).1 : M)
        = ∏ q : (⊤ : Subgroup (G ⧸ H)), ∏ h : H, (Quotient.out (q : G ⧸ H) * h) • x := by
      rw [normHom_val, SubmonoidClass.coe_finsetProd]
      refine Finset.prod_congr rfl (fun q _ => ?_)
      change Quotient.out (q : G ⧸ H) • (∏ h : H, (h : G) • x) = _
      rw [smul_prod'']; simp only [mul_smul]
    rw [e1, normHom_val, ← Fintype.prod_prod_type' (fun (q : (⊤ : Subgroup (G ⧸ H))) (h : H) => (Quotient.out (q : G ⧸ H) * h) • x)]
    refine Fintype.prod_bijective
      (fun p => (⟨Quotient.out (p.1 : G ⧸ H) * p.2, Subgroup.mem_top _⟩ : (⊤ : Subgroup G)))
      ⟨?_, ?_⟩ _ _ (fun p => rfl)
    · rintro ⟨q1, h1⟩ ⟨q2, h2⟩ heq
      have hv : Quotient.out (q1 : G ⧸ H) * h1 = Quotient.out (q2 : G ⧸ H) * h2 :=
        congrArg Subtype.val heq
      have hq : (q1 : G ⧸ H) = q2 := by
        have := congrArg (QuotientGroup.mk (s := H)) hv
        rwa [QuotientGroup.mk_mul_of_mem _ h1.2, QuotientGroup.mk_mul_of_mem _ h2.2,
          QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
      have hq' : q1 = q2 := Subtype.ext hq
      subst hq'
      have : h1 = h2 := Subtype.ext (mul_left_cancel hv)
      rw [this]
    · rintro ⟨g, _⟩
      have hm : (Quotient.out (QuotientGroup.mk g : G ⧸ H))⁻¹ * g ∈ H :=
        QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
      refine ⟨(⟨QuotientGroup.mk g, Subgroup.mem_top _⟩, ⟨_, hm⟩), ?_⟩
      apply Subtype.ext
      simp
  · intro I _ A _ τ U_K _ π hcompat i₀ hbot
    refine ⟨(π i₀).comp ((Pi.evalMonoidHom A i₀).comp (invLimit I A τ).subtype),
      fun x => rfl, fun hinj => ?_⟩
    intro x y hxy
    have h0 : π i₀ (x.1 i₀) = π i₀ (y.1 i₀) := hxy
    apply Subtype.ext
    funext j
    apply hinj j
    rw [← hcompat (hbot j), ← hcompat (hbot j), x.2 (hbot j), y.2 (hbot j)]
    exact h0
  · intro I _ A _ τ hτ_id hτ_comp L_max htop
    exact ⟨{
      toFun := fun x => x.1 L_max
      invFun := fun a => ⟨fun i => τ (htop i) a, fun {i j} h => hτ_comp h (htop j) a⟩
      left_inv := fun x => Subtype.ext (funext fun i => x.2 (htop i))
      right_inv := fun a => hτ_id L_max (htop L_max) a
      map_mul' := fun x y => rfl }⟩
  · intro p _
    refine ⟨?_, ?_, ?_⟩
    · intro n
      show Nat.card (Fin n → ZMod p) = p ^ n
      simp
    · intro n m h v
      refine ⟨fun i => if hi : i.1 < n then v ⟨i.1, hi⟩ else 1, ?_⟩
      funext i
      simp [towerProj]
    · intro S
      set N := S.card + 1 with hN
      refine ⟨N, (Pi.evalMonoidHom (towerGroup p) N).comp
        (invLimit ℕ (towerGroup p) (fun h => towerProj p h)).subtype, ?_, ?_⟩
      · intro v
        refine ⟨⟨fun m i => if hi : i.1 < N then v ⟨i.1, hi⟩ else 1, ?_⟩, ?_⟩
        · intro i j h
          funext k
          simp [towerProj]
        · funext i
          simp
      · intro htop
        let toV : towerGroup p N → (Fin N → ZMod p) := fun v i => Multiplicative.toAdd (v i)
        let T : Finset (Fin N → ZMod p) := S.image (fun x => toV (x.1 N))
        have hmem : ∀ g ∈ Subgroup.closure (S : Set (invLimit ℕ (towerGroup p)
            (fun h => towerProj p h))), toV (g.1 N) ∈ Submodule.span (ZMod p) (T : Set (Fin N → ZMod p)) := by
          intro g hg
          induction hg using Subgroup.closure_induction with
          | mem x hx =>
            exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
          | one =>
            have : toV ((1 : invLimit ℕ (towerGroup p) (fun h => towerProj p h)).1 N) = 0 := rfl
            rw [this]; exact zero_mem _
          | mul x y _ _ hx hy =>
            have : toV ((x * y).1 N) = toV (x.1 N) + toV (y.1 N) := rfl
            rw [this]; exact add_mem hx hy
          | inv x _ hx =>
            have : toV (x⁻¹.1 N) = - toV (x.1 N) := rfl
            rw [this]; exact neg_mem hx
        have hspan : Submodule.span (ZMod p) (T : Set (Fin N → ZMod p)) = ⊤ := by
          rw [eq_top_iff]
          intro w _
          have hw : (fun i => Multiplicative.ofAdd (w i) : towerGroup p N) ∈
              Subgroup.map ((Pi.evalMonoidHom (towerGroup p) N).comp
                (invLimit ℕ (towerGroup p) (fun h => towerProj p h)).subtype)
                (Subgroup.closure (S : Set _)) := by
            rw [htop]; exact Subgroup.mem_top _
          obtain ⟨g, hg, hgw⟩ := Subgroup.mem_map.1 hw
          have e : toV (g.1 N) = w := by
            funext i
            show Multiplicative.toAdd (g.1 N i) = w i
            rw [show g.1 N = _ from hgw]
            rfl
          rw [← e]
          exact hmem g hg
        have h1 : (T : Set (Fin N → ZMod p)).finrank (ZMod p) ≤ T.card :=
          finrank_span_finset_le_card T
        have h2 : T.card ≤ S.card := Finset.card_image_le
        unfold Set.finrank at h1
        rw [hspan, finrank_top, Module.finrank_fin_fun] at h1
        omega
