import OMAStatements.S_mo_155491

open OMA.S_mo_155491

private noncomputable def reynolds {k G M : Type} [Field k] [Group G] [Fintype G]
    [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
    (x : M) : M :=
  (Fintype.card G : k)⁻¹ • ∑ g : G, g • x

private lemma reynolds_inv {k G M : Type} [Field k] [Group G] [Fintype G]
    [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
    (h : G) (x : M) : h • reynolds (k := k) (G := G) x = reynolds (k := k) (G := G) x := by
  unfold reynolds
  rw [smul_comm, Finset.smul_sum]
  congr 1
  simp_rw [smul_smul]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)

private lemma reynolds_of_inv {k G M : Type} [Field k] [Group G] [Fintype G]
    [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
    (hcard : (Fintype.card G : k) ≠ 0) {x : M} (hx : ∀ g : G, g • x = x) :
    reynolds (k := k) (G := G) x = x := by
  unfold reynolds
  simp_rw [hx, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

private lemma reynolds_map {k G M N : Type} [Field k] [Group G] [Fintype G]
    [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
    [AddCommGroup N] [Module k N] [DistribMulAction G N] [SMulCommClass G k N]
    (f : M →ₗ[k] N) (hf : ∀ (g : G) (x : M), f (g • x) = g • f x) (x : M) :
    f (reynolds (k := k) (G := G) x) = reynolds (k := k) (G := G) (f x) := by
  unfold reynolds
  rw [map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact hf g x

theorem OMA.solution : type_of% @OMA.S_mo_155491.main := by
  intro k G _ _ _ hcard C _ _ _ _ d hd_sq hd_eq
  constructor
  · refine ⟨{
      toFun := fun x => ⟨⟨x.1.1, congrArg Subtype.val (LinearMap.mem_ker.mp x.2)⟩, x.1.2⟩
      invFun := fun y => ⟨⟨y.1.1, y.2⟩, Subtype.ext (LinearMap.mem_ker.mp y.1.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }⟩
  · intro n
    let Zinv := LinearMap.ker (dInv C d hd_eq (n + 1))
    let Binv := (LinearMap.range (dInv C d hd_eq n)).comap Zinv.subtype
    let Z := LinearMap.ker (d (n + 1))
    let B := (LinearMap.range (d n)).comap Z.subtype
    let inclZ : Zinv →ₗ[k] Z :=
      { toFun := fun x => ⟨x.1.1, congrArg Subtype.val (LinearMap.mem_ker.mp x.2)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hB : Binv ≤ B.comap inclZ := by
      rintro x ⟨y, hy⟩
      refine ⟨y.1, ?_⟩
      exact congrArg Subtype.val hy
    let φ0 : Cohom (fun m => invSub k G (C m)) (dInv C d hd_eq) n →ₗ[k] Cohom C d n :=
      Submodule.mapQ Binv B inclZ hB
    have hφ0_inv : ∀ q, φ0 q ∈ cohomInvSub C d hd_eq n := by
      intro q
      refine Submodule.Quotient.induction_on _ q fun x g => ?_
      change (Submodule.Quotient.mk (⟨g • x.1.1, _⟩ : Z) : Cohom C d n) =
        Submodule.Quotient.mk (⟨x.1.1, _⟩ : Z)
      congr 1
      apply Subtype.ext
      exact x.1.2 g
    let φ : Cohom (fun m => invSub k G (C m)) (dInv C d hd_eq) n →ₗ[k]
        cohomInvSub C d hd_eq n :=
      φ0.codRestrict (cohomInvSub C d hd_eq n) hφ0_inv
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      refine Submodule.Quotient.induction_on _ q (fun x hx => ?_) hq
      have h0 : φ0 (Submodule.Quotient.mk x) = 0 := congrArg Subtype.val hx
      change Submodule.Quotient.mk (inclZ x) = 0 at h0
      rw [Submodule.Quotient.mk_eq_zero] at h0 ⊢
      rcases h0 with ⟨y, hy⟩
      refine ⟨⟨reynolds (k := k) (G := G) y, fun g => reynolds_inv g y⟩, ?_⟩
      apply Subtype.ext
      change d n (reynolds (k := k) (G := G) y) = x.1.1
      rw [reynolds_map (d n) (hd_eq n) y, hy]
      exact reynolds_of_inv hcard x.1.2
    have hsurj : Function.Surjective φ := by
      rintro ⟨q, hq⟩
      refine Submodule.Quotient.induction_on _ q (fun x hx => ?_) hq
      let rx : C (n + 1) := reynolds (k := k) (G := G) x.1
      have hrx_inv : ∀ g : G, g • rx = rx := fun g => reynolds_inv g x.1
      have hrx_ker : d (n + 1) rx = 0 := by
        rw [reynolds_map (d (n + 1)) (hd_eq (n + 1)) x.1, LinearMap.mem_ker.mp x.2]
        unfold reynolds
        simp
      let z : Zinv := ⟨⟨rx, hrx_inv⟩, Subtype.ext hrx_ker⟩
      refine ⟨Submodule.Quotient.mk z, ?_⟩
      apply Subtype.ext
      change Submodule.Quotient.mk (inclZ z) = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq]
      have hdiff_mem : ∀ g : G, g • x.1 - x.1 ∈ LinearMap.range (d n) := by
        intro g
        have hg := hx g
        change Submodule.Quotient.mk ⟨g • x.1, _⟩ = Submodule.Quotient.mk x at hg
        rw [Submodule.Quotient.eq] at hg
        exact hg
      have hsum_mem : (∑ g : G, (g • x.1 - x.1)) ∈ LinearMap.range (d n) :=
        Submodule.sum_mem _ (fun g _ => hdiff_mem g)
      have hsmul_mem : (Fintype.card G : k)⁻¹ • (∑ g : G, (g • x.1 - x.1)) ∈
          LinearMap.range (d n) :=
        Submodule.smul_mem _ _ hsum_mem
      have hdiff_eq : rx - x.1 = (Fintype.card G : k)⁻¹ • (∑ g : G, (g • x.1 - x.1)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
          smul_sub, smul_smul, inv_mul_cancel₀ hcard, one_smul]
        rfl
      change rx - x.1 ∈ LinearMap.range (d n)
      rw [hdiff_eq]
      exact hsmul_mem
    exact ⟨LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩
