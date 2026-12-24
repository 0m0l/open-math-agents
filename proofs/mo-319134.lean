import OMAStatements.S_mo_319134
import Mathlib

open scoped Topology

namespace OMA_mo_319134_proof

section ProfiniteTorsion

-- Uniform right-N-invariance from local right-N_h-invariance on a compact group
private lemma exists_uniform_openNormal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {α : Type*} {m : ℕ}
    (f : (Fin m → G) → α)
    (hloc : ∀ h : Fin m → G, ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧
      ∀ u : Fin m → G, (∀ i, u i ∈ N) → f (fun i => h i * u i) = f h) :
    ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧
      ∀ (h u : Fin m → G), (∀ i, u i ∈ N) → f (fun i => h i * u i) = f h := by
  classical
  let N_of (h : Fin m → G) : Subgroup G := (hloc h).choose
  have hN_norm : ∀ h, (N_of h).Normal := fun h => (hloc h).choose_spec.1
  have hN_open : ∀ h, IsOpen (N_of h : Set G) := fun h => (hloc h).choose_spec.2.1
  have hN_eq : ∀ h (u : Fin m → G), (∀ i, u i ∈ N_of h) → f (fun i => h i * u i) = f h :=
    fun h => (hloc h).choose_spec.2.2
  let U (h : Fin m → G) : Set (Fin m → G) := {x | ∀ i, (h i)⁻¹ * x i ∈ N_of h}
  have hU_open : ∀ h, IsOpen (U h) := fun h => by
    have : U h = ⋂ i : Fin m, (fun x : Fin m → G => (h i)⁻¹ * x i) ⁻¹' (N_of h : Set G) := by
      ext x; simp [U]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      (hN_open h).preimage ((continuous_const.mul (continuous_apply i)))
  have hU_mem : ∀ h, h ∈ U h := fun h i => by simp
  have hcover : (Set.univ : Set (Fin m → G)) ⊆ ⋃ h : Fin m → G, U h :=
    fun h _ => Set.mem_iUnion.mpr ⟨h, hU_mem h⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hU_open hcover
  let N : Subgroup G := ⨅ h ∈ S, N_of h
  have hN_n : N.Normal :=
    ⟨fun a ha g => Subgroup.mem_iInf.mpr fun h => Subgroup.mem_iInf.mpr fun hh =>
      (hN_norm h).conj_mem a (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp ha h) hh) g⟩
  have hN_o : IsOpen (N : Set G) := by
    have : (N : Set G) = ⋂ h ∈ S, (N_of h : Set G) := by
      ext g; simp [N]
    rw [this]
    exact S.finite_toSet.isOpen_biInter fun h _ => hN_open h
  have hN_le : ∀ h ∈ S, N ≤ N_of h := fun h hh => biInf_le N_of hh
  refine ⟨N, hN_n, hN_o, fun x u hu => ?_⟩
  obtain ⟨h, hhS, hxh⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
  have h1 : f x = f h := by
    have heq : x = fun i => h i * ((h i)⁻¹ * x i) := by funext i; simp
    rw [heq]; exact hN_eq h _ hxh
  have h2 : f (fun i => x i * u i) = f h := by
    have heq : (fun i => x i * u i) = fun i => h i * (((h i)⁻¹ * x i) * u i) := by
      funext i; simp [mul_assoc]
    rw [heq]
    exact hN_eq h _ fun i => (N_of h).mul_mem (hxh i) (hN_le h hhS (hu i))
  rw [h2, h1]

-- Core torsion lemma for homogeneous continuous cocycles on a compact group
private lemma torsion_core {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {M : Type*} [AddCommGroup M] [DistribMulAction G M]
    (n : ℕ) (f : (Fin (n + 2) → G) → M)
    (heq : ∀ g h, f (fun i => g * h i) = g • f h)
    (hloc : ∀ h : Fin (n + 2) → G, ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧
      ∀ u : Fin (n + 2) → G, (∀ i, u i ∈ N) → f (fun i => h i * u i) = f h)
    (hcoc : ∀ h : Fin (n + 3) → G, ∑ i : Fin (n + 3), (-1 : ℤ) ^ i.val • f (i.removeNth h) = 0) :
    ∃ (N : Subgroup G) (b : (Fin (n + 1) → G) → M),
      N.Normal ∧ IsOpen (N : Set G) ∧
      (∀ g h, b (fun i => g * h i) = g • b h) ∧
      (∀ (h u : Fin (n + 1) → G), (∀ i, u i ∈ N) → b (fun i => h i * u i) = b h) ∧
      0 < Nat.card (G ⧸ N) ∧
      ∀ h : Fin (n + 2) → G, ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • b (i.removeNth h) =
        Nat.card (G ⧸ N) • f h := by
  classical
  obtain ⟨N, hN_norm, hN_open, hN_inv⟩ := exists_uniform_openNormal f hloc
  haveI : N.Normal := hN_norm
  haveI : Finite (G ⧸ N) := by
    have hcov : (Set.univ : Set G) ⊆ ⋃ q : G ⧸ N, (QuotientGroup.mk (s := N)) ⁻¹' {q} :=
      fun g _ => Set.mem_iUnion.mpr ⟨QuotientGroup.mk g, rfl⟩
    have hopen : ∀ q : G ⧸ N, IsOpen ((QuotientGroup.mk (s := N)) ⁻¹' {q}) := fun q => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have : (QuotientGroup.mk (s := N)) ⁻¹' {QuotientGroup.mk g} = (fun x => g⁻¹ * x) ⁻¹' (N : Set G) := by
        ext x; simp [QuotientGroup.eq]
        rw [show x⁻¹ * g = (g⁻¹ * x)⁻¹ by group]; exact N.inv_mem_iff
      rw [this]
      exact hN_open.preimage (continuous_const.mul continuous_id)
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
    exact Finite.of_surjective (fun q : S => q.1) fun q => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨q', hq'S, hgq'⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ g))
      exact ⟨⟨q', hq'S⟩, hgq'.symm⟩
  haveI : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  let rep (q : G ⧸ N) : G := (QuotientGroup.mk_surjective q).choose
  have hrep : ∀ q : G ⧸ N, QuotientGroup.mk (s := N) (rep q) = q :=
    fun q => (QuotientGroup.mk_surjective q).choose_spec
  let b (h : Fin (n + 1) → G) : M := ∑ q : G ⧸ N, f (Fin.cons (rep q) h)
  have hb_inv : ∀ (h u : Fin (n + 1) → G), (∀ i, u i ∈ N) → b (fun i => h i * u i) = b h := by
    intro h u hu
    refine Finset.sum_congr rfl fun q _ => ?_
    have heq_arg : Fin.cons (α := fun _ => G) (rep q) (fun i => h i * u i) =
        fun i => (Fin.cons (α := fun _ => G) (rep q) h) i * (Fin.cons (α := fun _ => G) 1 u) i := by
      funext i; refine Fin.cases (by simp) (fun _ => by simp) i
    rw [heq_arg]
    exact hN_inv _ _ fun i => Fin.cases N.one_mem hu i
  have hb_eq : ∀ g h, b (fun i => g * h i) = g • b h := by
    intro g h
    simp only [b, Finset.smul_sum]
    have hstep : ∀ q : G ⧸ N, f (Fin.cons (α := fun _ => G) (rep q) (fun i => g * h i)) =
        g • f (Fin.cons (α := fun _ => G) (rep (QuotientGroup.mk (s := N) g⁻¹ * q)) h) := by
      intro q
      have heq_arg : Fin.cons (α := fun _ => G) (rep q) (fun i => g * h i) =
          fun i => g * (Fin.cons (α := fun _ => G) (g⁻¹ * rep q) h) i := by
        funext i; refine Fin.cases (by simp) (fun _ => by simp) i
      rw [heq_arg, heq]
      congr 1
      let r' := rep (QuotientGroup.mk (s := N) g⁻¹ * q)
      have hcoset : r'⁻¹ * (g⁻¹ * rep q) ∈ N := by
        rw [← QuotientGroup.eq]
        change QuotientGroup.mk (s := N) r' = QuotientGroup.mk (s := N) (g⁻¹ * rep q)
        rw [hrep, QuotientGroup.mk_mul, hrep]
      have harg2 : Fin.cons (α := fun _ => G) (g⁻¹ * rep q) h =
          fun i => (Fin.cons (α := fun _ => G) r' h) i *
            (Fin.cons (α := fun _ => G) (r'⁻¹ * (g⁻¹ * rep q)) (fun _ => 1)) i := by
        funext i; refine Fin.cases (by simp) (fun _ => by simp) i
      rw [harg2]
      exact hN_inv _ _ fun i => Fin.cases hcoset (fun _ => N.one_mem) i
    simp_rw [hstep]
    refine Finset.sum_equiv (Equiv.mulLeft (QuotientGroup.mk (s := N) g⁻¹)) (fun _ => by simp)
      (fun _ _ => rfl)
  have hb_cob : ∀ h : Fin (n + 2) → G,
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • b (i.removeNth h) = Nat.card (G ⧸ N) • f h := by
    intro h
    simp only [b, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ q : G ⧸ N,
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • f (Fin.cons (α := fun _ => G) (rep q) (i.removeNth h)) = f h := by
      intro q
      have hc := hcoc (Fin.cons (α := fun _ => G) (rep q) h)
      rw [Fin.sum_univ_succ] at hc
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero, Fin.tail_cons] at hc
      have hrest : ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.succ.val •
            f (i.succ.removeNth (Fin.cons (α := fun _ => G) (rep q) h)) =
          - ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • f (Fin.cons (α := fun _ => G) (rep q) (i.removeNth h)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hrem : i.succ.removeNth (Fin.cons (α := fun _ => G) (rep q) h) =
            Fin.cons (α := fun _ => G) (rep q) (i.removeNth h) := by
          funext j
          refine Fin.cases ?_ ?_ j
          · simp [Fin.removeNth, Fin.succAbove]
          · intro k
            simp only [Fin.removeNth, Fin.succAbove, Fin.cons_succ]
            by_cases hlt : k.castSucc < i
            · rw [if_pos (by simpa [Fin.lt_def] using hlt), if_pos hlt,
                show k.succ.castSucc = k.castSucc.succ from Fin.ext rfl, Fin.cons_succ]
            · rw [if_neg (by simpa [Fin.lt_def] using hlt), if_neg hlt, Fin.cons_succ]
        rw [hrem, Fin.val_succ, pow_succ]; simp [neg_smul]
      rw [hrest] at hc
      exact (eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])).symm
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
  have hpos : 0 < Nat.card (G ⧸ N) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨1⟩
  exact ⟨N, b, hN_norm, hN_open, hb_eq, hb_inv, hpos, hb_cob⟩

end ProfiniteTorsion

theorem main_proof {G : Type _} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]
    (_hbasis : ∀ s ∈ 𝓝 (1 : G), ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ (N : Set G) ⊆ s)
    {M : Type _} [AddCommGroup M] [DistribMulAction G M] :
    let isCocycle (n : ℕ) (f : (Fin (n + 1) → G) → M) : Prop :=
      (∀ g h, f (fun i => g * h i) = g • f h) ∧
      (∀ h : Fin (n + 1) → G, ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧
        ∀ u : Fin (n + 1) → G, (∀ i, u i ∈ N) → f (fun i => h i * u i) = f h) ∧
      (∀ h : Fin (n + 2) → G, ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • f (i.removeNth h) = 0)
    let isCochain (n : ℕ) (b : (Fin (n + 1) → G) → M) : Prop :=
      (∀ g h, b (fun i => g * h i) = g • b h) ∧
      (∀ h : Fin (n + 1) → G, ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧
        ∀ u : Fin (n + 1) → G, (∀ i, u i ∈ N) → b (fun i => h i * u i) = b h)
    (∀ (n : ℕ) (f : (Fin (n + 2) → G) → M), isCocycle (n + 1) f →
      ∃ (k : ℕ) (b : (Fin (n + 1) → G) → M), 0 < k ∧ isCochain n b ∧
        ∀ h : Fin (n + 2) → G, ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • b (i.removeNth h) = k • f h) ∧
    ((∀ (k : ℕ), 0 < k → ∀ m : M, ∃! m' : M, k • m' = m) →
      ∀ (n : ℕ) (f : (Fin (n + 2) → G) → M), isCocycle (n + 1) f →
        ∃ b : (Fin (n + 1) → G) → M, isCochain n b ∧
          ∀ h : Fin (n + 2) → G, ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • b (i.removeNth h) = f h) ∧
    (∀ (K : Type _) [Field K] (n : ℕ)
      (f : (Fin (n + 2) → (SeparableClosure K ≃ₐ[K] SeparableClosure K)) →
        Additive (SeparableClosure K)ˣ),
      (∀ g h, f (fun i => g * h i) =
        Additive.ofMul (Units.map g.toRingEquiv.toRingHom.toMonoidHom (Additive.toMul (f h)))) →
      (∀ h, ∃ L : FiniteGaloisIntermediateField K (SeparableClosure K),
        ∀ u : Fin (n + 2) → (SeparableClosure K ≃ₐ[K] SeparableClosure K),
          (∀ i, u i ∈ L.fixingSubgroup) → f (fun i => h i * u i) = f h) →
      (∀ h : Fin (n + 3) → (SeparableClosure K ≃ₐ[K] SeparableClosure K),
        ∑ i : Fin (n + 3), (-1 : ℤ) ^ i.val • f (i.removeNth h) = 0) →
      ∃ (k : ℕ) (b : (Fin (n + 1) → (SeparableClosure K ≃ₐ[K] SeparableClosure K)) →
        Additive (SeparableClosure K)ˣ),
        0 < k ∧
        (∀ g h, b (fun i => g * h i) =
          Additive.ofMul (Units.map g.toRingEquiv.toRingHom.toMonoidHom (Additive.toMul (b h)))) ∧
        (∀ h, ∃ L : FiniteGaloisIntermediateField K (SeparableClosure K),
          ∀ u : Fin (n + 1) → (SeparableClosure K ≃ₐ[K] SeparableClosure K),
            (∀ i, u i ∈ L.fixingSubgroup) → b (fun i => h i * u i) = b h) ∧
        (∀ h, ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • b (i.removeNth h) = k • f h) ∧
        (IsAlgClosed K → k = 1)) := by
  intro isCocycle isCochain
  refine ⟨?_, ?_, ?_⟩
  · rintro n f ⟨heq, hloc, hcoc⟩
    obtain ⟨N, b, hNn, hNo, hbeq, hbinv, hpos, hbcob⟩ := torsion_core n f heq hloc hcoc
    exact ⟨Nat.card (G ⧸ N), b, hpos, ⟨hbeq, fun h => ⟨N, hNn, hNo, fun u hu => hbinv h u hu⟩⟩, hbcob⟩
  · intro hdiv n f ⟨heq, hloc, hcoc⟩
    obtain ⟨N, b, hNn, hNo, hbeq, hbinv, hpos, hbcob⟩ := torsion_core n f heq hloc hcoc
    let k := Nat.card (G ⧸ N)
    let b' (h : Fin (n + 1) → G) : M := (hdiv k hpos (b h)).choose
    have hb'_spec : ∀ h, k • b' h = b h := fun h => (hdiv k hpos (b h)).choose_spec.1
    have hb'_uniq : ∀ h m', k • m' = b h → m' = b' h :=
      fun h m' hm' => (hdiv k hpos (b h)).choose_spec.2 m' hm'
    refine ⟨b', ⟨?_, ?_⟩, ?_⟩
    · intro g h
      exact (hb'_uniq _ (g • b' h) (by rw [smul_comm, hb'_spec, hbeq])).symm
    · intro h
      refine ⟨N, hNn, hNo, fun u hu => ?_⟩
      exact hb'_uniq h (b' (fun i => h i * u i)) (by rw [hb'_spec, hbinv h u hu])
    · intro h
      have heq1 : k • (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • b' (i.removeNth h)) = k • f h := by
        rw [Finset.smul_sum]
        have hstep : ∑ i : Fin (n + 2), k • ((-1 : ℤ) ^ i.val • b' (i.removeNth h)) =
            ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • b (i.removeNth h) :=
          Finset.sum_congr rfl fun i _ => by rw [smul_comm, hb'_spec]
        rw [hstep, hbcob h]
      obtain ⟨m₀, hm₀, hm₀_u⟩ := hdiv k hpos (k • f h)
      exact (hm₀_u _ heq1).trans (hm₀_u _ rfl).symm
  · intro K _ n f heq hloc hcoc
    let G_K := SeparableClosure K ≃ₐ[K] SeparableClosure K
    letI : MulAction G_K (SeparableClosure K)ˣ :=
      { smul := fun g x => Units.map g.toRingEquiv.toRingHom.toMonoidHom x
        one_smul := fun x => Units.ext rfl
        mul_smul := fun g₁ g₂ x => Units.ext rfl }
    letI : DistribMulAction G_K (Additive (SeparableClosure K)ˣ) :=
      { smul := fun g x => Additive.ofMul (g • Additive.toMul x)
        one_smul := fun x => by change Additive.ofMul ((1 : G_K) • Additive.toMul x) = x; simp
        mul_smul := fun g₁ g₂ x => by
          change Additive.ofMul ((g₁ * g₂) • Additive.toMul x) =
            Additive.ofMul (g₁ • (g₂ • Additive.toMul x))
          rw [mul_smul]
        smul_zero := fun g => by
          change Additive.ofMul (g • (1 : (SeparableClosure K)ˣ)) = 0
          have : g • (1 : (SeparableClosure K)ˣ) = 1 := Units.ext (map_one g)
          rw [this]; rfl
        smul_add := fun g x y => by
          change Additive.ofMul (g • (Additive.toMul x * Additive.toMul y)) =
            Additive.ofMul (g • Additive.toMul x * g • Additive.toMul y)
          congr 1; exact Units.ext (map_mul g _ _) }
    have hloc' : ∀ h : Fin (n + 2) → G_K, ∃ N : Subgroup G_K, N.Normal ∧ IsOpen (N : Set G_K) ∧
        ∀ u : Fin (n + 2) → G_K, (∀ i, u i ∈ N) → f (fun i => h i * u i) = f h := by
      intro h
      obtain ⟨L, hL⟩ := hloc h
      have hL_norm : L.fixingSubgroup.Normal := by
        haveI : Normal K L := L.isGalois.to_normal
        infer_instance
      have hL_open : IsOpen (L.fixingSubgroup : Set G_K) := by
        have hnhds : (L.fixingSubgroup : Set G_K) ∈ 𝓝 (1 : G_K) :=
          (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mpr ⟨L, subset_rfl⟩
        exact Subgroup.isOpen_of_mem_nhds L.fixingSubgroup hnhds
      exact ⟨L.fixingSubgroup, hL_norm, hL_open, hL⟩
    obtain ⟨N, b, hNn, hNo, hbeq, hbinv, hpos, hbcob⟩ :=
      torsion_core n f heq hloc' hcoc
    have hN_L : ∃ L : FiniteGaloisIntermediateField K (SeparableClosure K),
        L.fixingSubgroup ≤ N := by
      have hnhds : (N : Set G_K) ∈ 𝓝 (1 : G_K) := hNo.mem_nhds N.one_mem
      obtain ⟨L, hL⟩ :=
        (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp hnhds
      exact ⟨L, hL⟩
    obtain ⟨L, hLsub⟩ := hN_L
    have hk_alg : IsAlgClosed K → Nat.card (G_K ⧸ N) = 1 := fun hclosed => by
      haveI : IsAlgClosed K := hclosed
      haveI : Subsingleton G_K := by
        refine ⟨fun g₁ g₂ => AlgEquiv.ext fun x => ?_⟩
        have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
        have hirr := minpoly.irreducible hint
        have hmonic : (minpoly K x).Monic := minpoly.monic hint
        have hdeg_ne : (minpoly K x).degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree hmonic.ne_zero]
          exact_mod_cast (minpoly.natDegree_pos hint).ne'
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (minpoly K x) hdeg_ne
        have hdvd : Polynomial.X - Polynomial.C r ∣ minpoly K x :=
          Polynomial.dvd_iff_isRoot.mpr hr
        have hxm : (Polynomial.X - Polynomial.C r).Monic := Polynomial.monic_X_sub_C r
        have heq_p : minpoly K x = Polynomial.X - Polynomial.C r := by
          obtain ⟨q, hq⟩ := hdvd
          have hunit : IsUnit q := (hirr.isUnit_or_isUnit hq).resolve_left fun hu => by
            have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
            rw [Polynomial.natDegree_X_sub_C] at h0; omega
          have hq_lc : q.leadingCoeff = 1 := by
            have := congrArg Polynomial.leadingCoeff hq
            rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul, hxm.leadingCoeff, one_mul] at this
            exact this.symm
          have hq1 : q = 1 := by
            have hqC := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hunit)
            rw [hqC, Polynomial.leadingCoeff_C] at hq_lc
            rw [hqC, hq_lc, map_one]
          simp [hq, hq1]
        have haev : Polynomial.aeval x (Polynomial.X - Polynomial.C r) = 0 := by
          rw [← heq_p]; exact minpoly.aeval K x
        have hx : x = algebraMap K (SeparableClosure K) r := by
          simpa [sub_eq_zero] using haev
        rw [hx, g₁.commutes, g₂.commutes]
      haveI : Subsingleton (G_K ⧸ N) := ⟨fun a b => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
        exact congrArg QuotientGroup.mk (Subsingleton.elim x y)⟩
      exact Nat.card_unique
    exact ⟨Nat.card (G_K ⧸ N), b, hpos, hbeq,
      fun h => ⟨L, fun u hu => hbinv h u fun i => hLsub (hu i)⟩, hbcob, hk_alg⟩

end OMA_mo_319134_proof

theorem OMA.solution : type_of% @OMA.S_mo_319134.main :=
  fun hbasis => OMA_mo_319134_proof.main_proof hbasis
