import OMAStatements.S_mo_500868
import Mathlib

open OMA.S_mo_500868

namespace OMA.P_mo_500868

theorem part1 : ∀ (G M : Type) [Group G] [Fintype (⊤ : Subgroup G)] [CommGroup M]
    [MulDistribMulAction G M],
    augSubgroup G M ≤ MonoidHom.ker (normHom (⊤ : Subgroup G) M) := by
  intro G M _ _ _ _
  rw [augSubgroup, Subgroup.closure_le]
  rintro _ ⟨g, x, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  apply Subtype.ext
  show (∏ h : (⊤ : Subgroup G), (h : G) • ((g • x) * x⁻¹)) = 1
  simp only [smul_mul', smul_inv', ← mul_smul, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [Fintype.prod_equiv (Equiv.mulRight (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup G)))
    (fun h : (⊤ : Subgroup G) => ((h : G) * g) • x) (fun h => (h : G) • x) (fun h => rfl),
    mul_inv_cancel]

theorem part2 : ∀ (G : Type) [Group G] (H : Subgroup G) [H.Normal] [Fintype H] (M : Type)
    [CommGroup M] [MulDistribMulAction G M],
    ∃ trans : H0 G M →* H0 (G ⧸ H) (fixedSubgroup H M),
      ∀ x : M, trans (QuotientGroup.mk x) = QuotientGroup.mk (normHom H M x) := by
  intro G _ H _ _ M _ _
  have hfix : ∀ (g : G) (y : fixedSubgroup H M),
      (((QuotientGroup.mk g : G ⧸ H) • y : fixedSubgroup H M) : M) = g • (y : M) := by
    intro g y
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H g
    show Quotient.out (QuotientGroup.mk g : G ⧸ H) • (y : M) = g • (y : M)
    rw [hk, mul_smul, y.2 k k.2]
  have hgen : ∀ (g : G) (x : M),
      normHom H M (g • x) = (QuotientGroup.mk g : G ⧸ H) • normHom H M x := by
    intro g x
    apply Subtype.ext
    rw [hfix]
    show (∏ h : H, (h : G) • (g • x)) = g • ∏ h : H, (h : G) • x
    rw [Finset.smul_prod']
    simp only [← mul_smul]
    refine Fintype.prod_equiv (MulAut.conjNormal g⁻¹).toEquiv _ _ (fun h => ?_)
    show ((h : G) * g) • x = (g * ((MulAut.conjNormal g⁻¹ h : H) : G)) • x
    rw [MulAut.conjNormal_apply]
    congr 1
    group
  have hle : augSubgroup G M ≤
      (augSubgroup (G ⧸ H) (fixedSubgroup H M)).comap (normHom H M) := by
    rw [augSubgroup, Subgroup.closure_le]
    rintro _ ⟨g, x, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, map_mul, map_inv, hgen]
    exact Subgroup.subset_closure ⟨QuotientGroup.mk g, normHom H M x, rfl⟩
  exact ⟨QuotientGroup.map _ _ (normHom H M) hle, fun x => rfl⟩

theorem part3 : ∀ (G : Type) [Group G] (H : Subgroup G) [H.Normal] [Fintype (⊤ : Subgroup G)]
    [Fintype H] [Fintype (⊤ : Subgroup (G ⧸ H))]
    (M : Type) [CommGroup M] [MulDistribMulAction G M] (x : M),
    ((normHom (⊤ : Subgroup (G ⧸ H)) (fixedSubgroup H M) (normHom H M x)).1 : M) =
      (normHom (⊤ : Subgroup G) M x).1 := by
  intro G _ H _ _ _ _ M _ _ x
  show ((∏ q : (⊤ : Subgroup (G ⧸ H)), ((q : G ⧸ H) • normHom H M x : fixedSubgroup H M) :
      fixedSubgroup H M) : M) = ∏ g : (⊤ : Subgroup G), (g : G) • x
  rw [Subgroup.val_finset_prod]
  have hterm : ∀ q : (⊤ : Subgroup (G ⧸ H)),
      (((q : G ⧸ H) • normHom H M x : fixedSubgroup H M) : M) =
        ∏ h : H, (Quotient.out (q : G ⧸ H) * h) • x := by
    intro q
    show Quotient.out (q : G ⧸ H) • ∏ h : H, (h : G) • x = _
    rw [Finset.smul_prod']
    simp only [mul_smul]
  simp only [hterm]
  rw [← Fintype.prod_prod_type' (fun (q : (⊤ : Subgroup (G ⧸ H))) (h : H) =>
    (Quotient.out (q : G ⧸ H) * h) • x)]
  refine Fintype.prod_bijective (fun qh : (⊤ : Subgroup (G ⧸ H)) × H =>
    (⟨Quotient.out (qh.1 : G ⧸ H) * qh.2, Subgroup.mem_top _⟩ : (⊤ : Subgroup G)))
    ⟨?_, ?_⟩ _ _ (fun qh => rfl)
  · rintro ⟨q1, h1⟩ ⟨q2, h2⟩ heq
    have heq' : Quotient.out (q1 : G ⧸ H) * (h1 : G) = Quotient.out (q2 : G ⧸ H) * (h2 : G) :=
      congrArg Subtype.val heq
    have hq : (q1 : G ⧸ H) = q2 := by
      have := congrArg (fun a : G => (QuotientGroup.mk a : G ⧸ H)) heq'
      rwa [QuotientGroup.mk_mul_of_mem _ h1.2, QuotientGroup.mk_mul_of_mem _ h2.2,
        QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
    obtain rfl : q1 = q2 := Subtype.ext hq
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel heq'))
  · intro g
    refine ⟨(⟨QuotientGroup.mk g.1, Subgroup.mem_top _⟩,
      ⟨(Quotient.out (QuotientGroup.mk g.1 : G ⧸ H))⁻¹ * g.1,
        QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩), ?_⟩
    apply Subtype.ext
    show Quotient.out (QuotientGroup.mk g.1 : G ⧸ H) *
      ((Quotient.out (QuotientGroup.mk g.1 : G ⧸ H))⁻¹ * g.1) = g.1
    group

theorem part4 : ∀ (I : Type) [Preorder I] (A : I → Type) [∀ i, CommGroup (A i)]
    (τ : ∀ {i j : I}, i ≤ j → A j →* A i) (U_K : Type) [CommGroup U_K]
    (π : ∀ i : I, A i →* U_K) (hcompat : ∀ {i j : I} (h : i ≤ j) (y : A j), π i (τ h y) = π j y)
    (i₀ : I) (hbot : ∀ j : I, i₀ ≤ j),
    ∃ π_lim : invLimit I A τ →* U_K,
      (∀ x : invLimit I A τ, π_lim x = π i₀ (x.1 i₀)) ∧
      ((∀ i : I, Function.Injective (π i)) → Function.Injective π_lim) := by
  intro I _ A _ τ U_K _ π hcompat i₀ hbot
  refine ⟨(π i₀).comp ((Pi.evalMonoidHom A i₀).comp (invLimit I A τ).subtype),
    fun x => rfl, fun hinj x y hxy => ?_⟩
  apply Subtype.ext
  funext j
  apply hinj j
  rw [← hcompat (hbot j) (x.1 j), ← hcompat (hbot j) (y.1 j), x.2 (hbot j), y.2 (hbot j)]
  exact hxy

theorem part5 : ∀ (I : Type) [Preorder I] (A : I → Type) [∀ i, CommGroup (A i)]
    (τ : ∀ {i j : I}, i ≤ j → A j →* A i)
    (hτ_id : ∀ (i : I) (h : i ≤ i) (y : A i), τ h y = y)
    (hτ_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (y : A k),
      τ hij (τ hjk y) = τ (le_trans hij hjk) y)
    (L_max : I) (htop : ∀ i : I, i ≤ L_max),
    Nonempty (invLimit I A τ ≃* A L_max) := by
  intro I _ A _ τ hτ_id hτ_comp L_max htop
  exact ⟨{ toFun := fun x => x.1 L_max
           invFun := fun y => ⟨fun i => τ (htop i) y, fun {i j} h => hτ_comp h (htop j) y⟩
           left_inv := fun x => Subtype.ext (funext fun i => x.2 (htop i))
           right_inv := fun y => hτ_id _ _ y
           map_mul' := fun x y => rfl }⟩

theorem part6 : ∀ (p : ℕ) [Fact (Nat.Prime p)],
    (∀ n : ℕ, Nat.card (towerGroup p n) = p ^ n) ∧
    (∀ {n m : ℕ} (h : n ≤ m), Function.Surjective (towerProj p h)) ∧
    (∀ S : Finset (invLimit ℕ (towerGroup p) (fun h => towerProj p h)),
      ∃ (n : ℕ) (π_n : invLimit ℕ (towerGroup p) (fun h => towerProj p h) →* towerGroup p n),
        Function.Surjective π_n ∧
        Subgroup.map π_n (Subgroup.closure (S : Set _)) ≠ ⊤) := by
  intro p _
  refine ⟨fun n => ?_, fun {n m} h => ?_, fun S => ?_⟩
  · rw [Nat.card_fun]
    simp [Nat.card_zmod]
  · intro v
    refine ⟨fun i => if hi : i.1 < n then v ⟨i.1, hi⟩ else 1, ?_⟩
    funext i
    show (if hi : i.1 < n then v ⟨i.1, hi⟩ else 1) = v i
    rw [dif_pos i.2]
  · set n := S.card + 1 with hn
    let X := invLimit ℕ (towerGroup p) (fun h => towerProj p h)
    let πn : X →* towerGroup p n := (Pi.evalMonoidHom (towerGroup p) n).comp X.subtype
    refine ⟨n, πn, ?_, ?_⟩
    · intro v
      refine ⟨⟨fun k => fun i : Fin k => if hi : i.1 < n then v ⟨i.1, hi⟩ else 1,
        fun {i j} h => rfl⟩, ?_⟩
      funext i
      show (if hi : i.1 < n then v ⟨i.1, hi⟩ else 1) = v i
      rw [dif_pos i.2]
    · intro htop
      let f : towerGroup p n → (Fin n → ZMod p) := fun v i => Multiplicative.toAdd (v i)
      let W : Finset (Fin n → ZMod p) := S.image (fun s => f (πn s))
      have hmem : ∀ x ∈ Subgroup.closure (S : Set X),
          f (πn x) ∈ Submodule.span (ZMod p) (W : Set (Fin n → ZMod p)) := by
        intro x hx
        induction hx using Subgroup.closure_induction with
        | mem x hx =>
          exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
        | one =>
          have h1 : f (πn 1) = 0 := by rw [map_one]; rfl
          rw [h1]; exact Submodule.zero_mem _
        | mul x y _ _ hx hy =>
          have h1 : f (πn (x * y)) = f (πn x) + f (πn y) := by rw [map_mul]; rfl
          rw [h1]; exact Submodule.add_mem _ hx hy
        | inv x _ hx =>
          have h1 : f (πn x⁻¹) = - f (πn x) := by rw [map_inv]; rfl
          rw [h1]; exact Submodule.neg_mem _ hx
      have hspan : Submodule.span (ZMod p) (W : Set (Fin n → ZMod p)) = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro w
        have hv : (fun i => Multiplicative.ofAdd (w i) : towerGroup p n) ∈
            Subgroup.map πn (Subgroup.closure (S : Set X)) := by
          rw [htop]; exact Subgroup.mem_top _
        obtain ⟨x, hx, hxv⟩ := hv
        have := hmem x hx
        rw [hxv] at this
        exact this
      have hrank := finrank_span_finset_le_card (R := ZMod p) W
      unfold Set.finrank at hrank
      rw [hspan, finrank_top, Module.finrank_fin_fun] at hrank
      have hW : W.card ≤ S.card := Finset.card_image_le
      omega

end OMA.P_mo_500868

theorem OMA.solution : type_of% @OMA.S_mo_500868.main := by
  exact ⟨OMA.P_mo_500868.part1, OMA.P_mo_500868.part2, OMA.P_mo_500868.part3,
    OMA.P_mo_500868.part4, OMA.P_mo_500868.part5, OMA.P_mo_500868.part6⟩
