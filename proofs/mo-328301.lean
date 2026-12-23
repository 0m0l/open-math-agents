import OMAStatements.S_mo_328301

open OMA.S_mo_328301

private lemma exists_graded_decomp {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (F : ℕ → Submodule k V) (hF0 : F 0 = ⊥) (hFmono : Monotone F) (hFtop : (⨆ n, F n) = ⊤) :
    ∃ (C : ℕ → Submodule k V),
      (∀ m, (⨆ i ≤ m, C i) = F m) ∧
      DirectSum.IsInternal C ∧
      (∀ n, Nonempty (C n ≃ₗ[k] Gr F n)) := by
  classical
  have hcomp : ∀ n, ∃ U : Submodule k (F n), IsCompl ((F (n - 1)).comap (F n).subtype) U :=
    fun n => Submodule.exists_isCompl _
  choose U hU using hcomp
  let C : ℕ → Submodule k V := fun n => (U n).map (F n).subtype
  have hC_le : ∀ n, C n ≤ F n := by
    intro n x hx
    rcases hx with ⟨y, _, rfl⟩
    exact y.2
  have hC_sup : ∀ n, F (n - 1) ⊔ C n = F n := by
    intro n
    apply le_antisymm
    · exact sup_le (hFmono (Nat.sub_le n 1)) (hC_le n)
    · intro x hx
      have h1 : (⟨x, hx⟩ : F n) ∈ (F (n - 1)).comap (F n).subtype ⊔ U n := by
        rw [(hU n).sup_eq_top]; trivial
      rw [Submodule.mem_sup] at h1
      rcases h1 with ⟨a, ha, b, hb, hab⟩
      have hval : (a : V) + (b : V) = x := congrArg Subtype.val hab
      rw [← hval]
      exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
  have hC_disj : ∀ n, Disjoint (F (n - 1)) (C n) := by
    intro n
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    have hy1 : y ∈ (F (n - 1)).comap (F n).subtype := hx1
    have hy0 : y = 0 := Submodule.disjoint_def.mp (hU n).disjoint y hy1 hy
    simp [hy0]
  have hC_iSup : ∀ m, (⨆ i ≤ m, C i) = F m := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.le_zero, iSup_iSup_eq_left]
      exact le_antisymm (hC_le 0 |>.trans_eq hF0) bot_le |>.trans hF0.symm
    | succ m ih =>
      have hsplit : (⨆ i ≤ m + 1, C i) = (⨆ i ≤ m, C i) ⊔ C (m + 1) := by
        apply le_antisymm
        · refine iSup₂_le fun i hi => ?_
          rcases Nat.le_succ_iff.mp hi with hle | rfl
          · exact le_sup_of_le_left (le_iSup₂_of_le i hle le_rfl)
          · exact le_sup_right
        · refine sup_le (iSup₂_le fun i hi => le_iSup₂_of_le i (Nat.le_succ_of_le hi) le_rfl) ?_
          exact le_iSup₂_of_le (m + 1) le_rfl le_rfl
      rw [hsplit, ih]
      exact hC_sup (m + 1)
  have hInt : DirectSum.IsInternal C := by
    constructor
    · intro f g hfg
      have hfg' : DirectSum.coeLinearMap C f = DirectSum.coeLinearMap C g := hfg
      have hsub : DirectSum.coeLinearMap C (f - g) = 0 := by
        rw [map_sub, hfg', sub_self]
      suffices hzero : ∀ d : DirectSum ℕ (fun i => C i), DirectSum.coeLinearMap C d = 0 → d = 0 by
        exact sub_eq_zero.mp (hzero (f - g) hsub)
      intro d hd
      by_contra hne
      have hsupp : d.support.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (mt DFinsupp.support_eq_empty.mp hne)
      let m := d.support.max' hsupp
      have hm_mem : m ∈ d.support := Finset.max'_mem d.support hsupp
      have hsum : ∑ i ∈ d.support, (d i : V) = 0 := by
        simpa [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum] using hd
      rw [← Finset.add_sum_erase _ _ hm_mem] at hsum
      have hdm_eq : (d m : V) = - ∑ i ∈ d.support.erase m, (d i : V) :=
        eq_neg_of_add_eq_zero_left hsum
      have hdm_F : (d m : V) ∈ F (m - 1) := by
        rw [hdm_eq]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_)
        have himem : i ∈ d.support := Finset.mem_of_mem_erase hi
        have hine : i ≠ m := Finset.ne_of_mem_erase hi
        have hile : i ≤ m := Finset.le_max' d.support i himem
        exact hFmono (by omega) (hC_le i (d i).2)
      have hdm0 : (d m : V) = 0 := Submodule.disjoint_def.mp (hC_disj m) (d m : V) hdm_F (d m).2
      exact DFinsupp.mem_support_iff.mp hm_mem (Subtype.ext hdm0)
    · intro x
      have hx : x ∈ ⨆ m, F m := by rw [hFtop]; trivial
      have hdir : Directed (· ≤ ·) F := hFmono.directed_le
      obtain ⟨m, hxm⟩ := (Submodule.mem_iSup_of_directed F hdir).mp hx
      have hmem_range : ∀ m, ∀ y ∈ F m, y ∈ LinearMap.range (DirectSum.coeLinearMap C) := by
        intro m
        induction m with
        | zero =>
          intro y hy
          have hy0 : y = 0 := by simpa [hF0] using hy
          rw [hy0]
          exact Submodule.zero_mem _
        | succ m ih =>
          intro y hy
          rw [← hC_sup (m + 1), Submodule.mem_sup] at hy
          rcases hy with ⟨a, ha, b, hb, rfl⟩
          exact Submodule.add_mem _ (ih a ha)
            ⟨DirectSum.lof k ℕ (fun j => C j) (m + 1) ⟨b, hb⟩, by simp⟩
      exact hmem_range m x hxm
  refine ⟨C, hC_iSup, hInt, ?_⟩
  · intro n
    let e1 : U n ≃ₗ[k] C n :=
      Submodule.equivMapOfInjective (F n).subtype (Submodule.injective_subtype (F n)) (U n)
    let qmap : U n →ₗ[k] Gr F n :=
      (Submodule.mkQ ((F (n - 1)).comap (F n).subtype)).comp (U n).subtype
    have hq_bij : Function.Bijective qmap := by
      constructor
      · intro a b hab
        have hsub : (a : F n) - (b : F n) ∈ (F (n - 1)).comap (F n).subtype :=
          (Submodule.Quotient.eq _).mp hab
        have hmemU : (a : F n) - (b : F n) ∈ U n := Submodule.sub_mem _ a.2 b.2
        have h0 : (a : F n) - (b : F n) = 0 :=
          Submodule.disjoint_def.mp (hU n).disjoint _ hsub hmemU
        exact Subtype.ext (sub_eq_zero.mp h0)
      · intro y
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        have hx : x ∈ (F (n - 1)).comap (F n).subtype ⊔ U n := by
          rw [(hU n).sup_eq_top]; trivial
        rw [Submodule.mem_sup] at hx
        rcases hx with ⟨a, ha, b, hb, rfl⟩
        refine ⟨⟨b, hb⟩, ?_⟩
        change Submodule.Quotient.mk b = Submodule.Quotient.mk (a + b)
        rw [Submodule.Quotient.eq]
        have : b - (a + b) = -a := by abel
        rw [this]
        exact Submodule.neg_mem _ ha
    let e2 : U n ≃ₗ[k] Gr F n := LinearEquiv.ofBijective qmap hq_bij
    exact ⟨e1.symm.trans e2⟩

private lemma gr_S_equiv {k : Type} [Field k]
    (M : ℕ × ℕ → Type) [∀ p, AddCommGroup (M p)] [∀ p, Module k (M p)]
    (n : ℕ) (hn : n ≠ 0) :
    let S : ℕ → Submodule k (DirectSum (ℕ × ℕ) M) := fun m =>
      { carrier := {x | ∀ p : ℕ × ℕ, m < p.1 + p.2 → x p = 0}
        add_mem' := fun hx hy p hp => by simp [hx p hp, hy p hp]
        zero_mem' := fun p _ => by simp
        smul_mem' := fun c x hx p hp => by rw [DFinsupp.smul_apply, hx p hp, smul_zero] }
    Nonempty (Gr S n ≃ₗ[k] DirectSum (Fin (n + 1)) (fun p => M (p.1, n - p.1))) := by
  classical
  intro S
  let N : Fin (n + 1) → Type := fun p => M (p.1, n - p.1)
  let π : S n →ₗ[k] DirectSum (Fin (n + 1)) N :=
    ∑ p : Fin (n + 1),
      (DirectSum.lof k (Fin (n + 1)) N p).comp
        ((DirectSum.component k (ℕ × ℕ) M (p.1, n - p.1)).comp (S n).subtype)
  have hπ_apply : ∀ (x : S n) (p : Fin (n + 1)), π x p = x.1 (p.1, n - p.1) := by
    intro x p
    simp only [π, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, DirectSum.lof_eq_of]
    rw [DFinsupp.finsetSum_apply]
    rw [Finset.sum_eq_single p]
    · simp only [DirectSum.of_eq_same]; rfl
    · intro q _ hqp
      exact DirectSum.of_eq_of_ne q p _ hqp.symm
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  have hπ_surj : Function.Surjective π := by
    intro y
    let x : DirectSum (ℕ × ℕ) M :=
      ∑ p : Fin (n + 1), DirectSum.lof k (ℕ × ℕ) M (p.1, n - p.1) (y p)
    have hx : x ∈ S n := by
      intro q hq
      simp only [x, DirectSum.lof_eq_of]
      rw [DFinsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      have hne : (p.1, n - p.1) ≠ q := by
        intro heq
        subst heq
        have := p.2
        omega
      exact DirectSum.of_eq_of_ne (p.1, n - p.1) q _ hne.symm
    refine ⟨⟨x, hx⟩, ?_⟩
    ext p
    rw [hπ_apply]
    simp only [x, DirectSum.lof_eq_of]
    rw [DFinsupp.finsetSum_apply]
    rw [Finset.sum_eq_single p]
    · simp [DirectSum.of_eq_same]
    · intro q _ hqp
      have hne : (q.1, n - q.1) ≠ (p.1, n - p.1) := by
        intro heq
        apply hqp
        ext
        exact congrArg Prod.fst heq
      exact DirectSum.of_eq_of_ne (q.1, n - q.1) (p.1, n - p.1) _ hne.symm
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  have hπ_ker : LinearMap.ker π = (S (n - 1)).comap (S n).subtype := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · intro hx q hq
      by_cases hqn : n < q.1 + q.2
      · exact x.2 q hqn
      · rcases q with ⟨q1, q2⟩
        simp only at hq hqn ⊢
        have hq1 : q1 < n + 1 := by omega
        have hq2 : q2 = n - q1 := by omega
        subst hq2
        have h0 := congrArg (fun f : DirectSum (Fin (n + 1)) N => f ⟨q1, hq1⟩) hx
        rw [hπ_apply] at h0
        simpa using h0
    · intro hx
      ext p
      rw [hπ_apply]
      have hgt : n - 1 < p.1 + (n - p.1) := by
        have := p.2
        omega
      simpa using hx (p.1, n - p.1) hgt
  exact ⟨(Submodule.quotEquivOfEq _ _ hπ_ker.symm).trans
    (LinearMap.quotKerEquivOfSurjective π hπ_surj)⟩

private lemma gr_map_equiv {k A B : Type} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (ψ : A ≃ₗ[k] B)
    (F : ℕ → Submodule k A) (S : ℕ → Submodule k B)
    (hmap : ∀ m, (F m).map (ψ : A →ₗ[k] B) = S m) (n : ℕ) :
    Nonempty (Gr F n ≃ₗ[k] Gr S n) := by
  let eSn : F n ≃ₗ[k] S n :=
    (Submodule.equivMapOfInjective (ψ : A →ₗ[k] B) ψ.injective (F n)).trans
      (LinearEquiv.ofEq _ _ (hmap n))
  have heSn_val : ∀ y : F n, (eSn y : B) = ψ (y : A) := fun _ => rfl
  have heSn_sub : ((F (n - 1)).comap (F n).subtype).map (eSn : F n →ₗ[k] S n) =
      (S (n - 1)).comap (S n).subtype := by
    ext ⟨x, hx⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have hval : ψ (y : A) = x := by
        rw [← heSn_val y]
        exact congrArg Subtype.val hxy
      rw [← hval, ← hmap (n - 1)]
      exact Submodule.mem_map_of_mem hy
    · intro hx1
      rw [← hmap (n - 1)] at hx1
      rcases hx1 with ⟨y, hy1, hxy⟩
      have hxy' : ψ y = x := hxy
      have hyn : y ∈ F n := by
        have hmem : ψ y ∈ S n := by rw [hxy']; exact hx
        rw [← hmap n] at hmem
        rcases hmem with ⟨z, hz, hzy⟩
        have : z = y := ψ.injective hzy
        rwa [← this]
      refine ⟨⟨y, hyn⟩, hy1, ?_⟩
      apply Subtype.ext
      rw [heSn_val]
      exact hxy'
  exact ⟨Submodule.Quotient.equiv ((F (n - 1)).comap (F n).subtype)
    ((S (n - 1)).comap (S n).subtype) eSn heSn_sub⟩

theorem OMA.solution : type_of% @OMA.S_mo_328301.main := by
  intro k V W _ _ _ _ _ F G hF0 hFmono hFtop hG0 hGmono hGtop n
  classical
  by_cases hn : n = 0
  · subst hn
    have hsub1 : Subsingleton (Gr (tensorFilt F G) 0) := by
      have h0 : tensorFilt F G 0 = ⊥ := by
        unfold tensorFilt
        rw [eq_bot_iff]
        refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
        have hp : p = 0 := by omega
        subst hp
        rw [LinearMap.range_le_iff_comap, eq_top_iff]
        intro t ht
        clear ht
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => exact Submodule.add_mem _ hx hy
        | tmul v w =>
          have hv : (v : V) = 0 := by simpa [hF0] using v.2
          simp [hv]
      have : Subsingleton (tensorFilt F G 0) := by
        rw [h0]; infer_instance
      infer_instance
    have hsub2 : Subsingleton (DirectSum (Fin 1) (fun p => TensorProduct k (Gr F p.1) (Gr G (0 - p.1)))) := by
      have : ∀ p : Fin 1, Subsingleton (TensorProduct k (Gr F p.1) (Gr G (0 - p.1))) := by
        intro p
        have hp : p.1 = 0 := by omega
        have : Subsingleton (F p.1) := by rw [hp, hF0]; infer_instance
        have : Subsingleton (Gr F p.1) := inferInstance
        infer_instance
      infer_instance
    exact ⟨{
      toFun := 0
      invFun := 0
      map_add' := fun _ _ => Subsingleton.elim _ _
      map_smul' := fun _ _ => Subsingleton.elim _ _
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
    }⟩
  obtain ⟨C₁, hC₁_iSup, hInt₁, he₁⟩ := exists_graded_decomp F hF0 hFmono hFtop
  obtain ⟨C₂, hC₂_iSup, hInt₂, he₂⟩ := exists_graded_decomp G hG0 hGmono hGtop
  let e₁ : ∀ i, C₁ i ≃ₗ[k] Gr F i := fun i => Classical.choice (he₁ i)
  let e₂ : ∀ j, C₂ j ≃ₗ[k] Gr G j := fun j => Classical.choice (he₂ j)
  let φ₁ : DirectSum ℕ (fun i => C₁ i) ≃ₗ[k] V :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap C₁) hInt₁
  let φ₂ : DirectSum ℕ (fun j => C₂ j) ≃ₗ[k] W :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap C₂) hInt₂
  let M : ℕ × ℕ → Type := fun p => TensorProduct k (C₁ p.1) (C₂ p.2)
  let ψ : TensorProduct k V W ≃ₗ[k] DirectSum (ℕ × ℕ) M :=
    (TensorProduct.congr φ₁ φ₂).symm.trans
      (TensorProduct.directSum k k (fun i => ↥(C₁ i)) (fun j => ↥(C₂ j)))
  let S : ℕ → Submodule k (DirectSum (ℕ × ℕ) M) := fun m =>
    { carrier := {x | ∀ p : ℕ × ℕ, m < p.1 + p.2 → x p = 0}
      add_mem' := fun hx hy p hp => by simp [hx p hp, hy p hp]
      zero_mem' := fun p _ => by simp
      smul_mem' := fun c x hx p hp => by rw [DFinsupp.smul_apply, hx p hp, smul_zero] }
  have hψ_lof : ∀ (i j : ℕ) (v : C₁ i) (w : C₂ j),
      ψ (TensorProduct.tmul k (v : V) (w : W)) =
        DirectSum.lof k (ℕ × ℕ) M (i, j) (TensorProduct.tmul k v w) := by
    intro i j v w
    have h1 : φ₁.symm (v : V) = DirectSum.lof k ℕ (fun i => C₁ i) i v := by
      apply φ₁.injective
      rw [φ₁.apply_symm_apply]
      exact (DirectSum.coeLinearMap_of C₁ i v).symm
    have h2 : φ₂.symm (w : W) = DirectSum.lof k ℕ (fun j => C₂ j) j w := by
      apply φ₂.injective
      rw [φ₂.apply_symm_apply]
      exact (DirectSum.coeLinearMap_of C₂ j w).symm
    change (TensorProduct.directSum k k (fun i => ↥(C₁ i)) (fun j => ↥(C₂ j)))
      (TensorProduct.tmul k (φ₁.symm (v : V)) (φ₂.symm (w : W))) = _
    rw [h1, h2]
    simp [TensorProduct.directSum]
    rfl
  have hmap_S : ∀ m, (tensorFilt F G m).map (ψ : TensorProduct k V W →ₗ[k] DirectSum (ℕ × ℕ) M) = S m := by
    intro m
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      unfold tensorFilt
      refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
      rw [LinearMap.range_le_iff_comap, eq_top_iff]
      intro t ht
      clear ht
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => exact Submodule.add_mem _ hx hy
      | tmul v w =>
        have hmem_vw : ∀ (p' q' : ℕ) (x : V) (y : W),
            x ∈ F p' → y ∈ G q' → p' + q' ≤ m → ψ (TensorProduct.tmul k x y) ∈ S m := by
          intro p' q' x y hx hy hpq'
          induction p' generalizing x with
          | zero =>
            have hx0 : x = 0 := by simpa [hF0] using hx
            simp [hx0]
          | succ p' ihp =>
            rw [← hC₁_iSup (p' + 1)] at hx
            -- split F (p' + 1) = F p' ⊔ C₁ (p' + 1)
            have hx_sup : x ∈ F p' ⊔ C₁ (p' + 1) := by
              have hle : (⨆ i ≤ p' + 1, C₁ i) ≤ F p' ⊔ C₁ (p' + 1) := by
                refine iSup₂_le fun i hi => ?_
                rcases Nat.le_succ_iff.mp hi with hle | rfl
                · rw [← hC₁_iSup p']
                  exact le_sup_of_le_left (le_iSup₂_of_le i hle le_rfl)
                · exact le_sup_right
              exact hle hx
            rw [Submodule.mem_sup] at hx_sup
            rcases hx_sup with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
            rw [TensorProduct.add_tmul, map_add]
            refine Submodule.add_mem _ (ihp x₁ hx₁ (by omega)) ?_
            clear ihp hx hx₁ x₁
            induction q' generalizing y with
            | zero =>
              have hy0 : y = 0 := by simpa [hG0] using hy
              simp [hy0]
            | succ q' ihq =>
              rw [← hC₂_iSup (q' + 1)] at hy
              have hy_sup : y ∈ G q' ⊔ C₂ (q' + 1) := by
                have hle : (⨆ j ≤ q' + 1, C₂ j) ≤ G q' ⊔ C₂ (q' + 1) := by
                  refine iSup₂_le fun j hj => ?_
                  rcases Nat.le_succ_iff.mp hj with hle | rfl
                  · rw [← hC₂_iSup q']
                    exact le_sup_of_le_left (le_iSup₂_of_le j hle le_rfl)
                  · exact le_sup_right
                exact hle hy
              rw [Submodule.mem_sup] at hy_sup
              rcases hy_sup with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
              rw [TensorProduct.tmul_add, map_add]
              refine Submodule.add_mem _ (ihq y₁ hy₁ (by omega)) ?_
              have hval := hψ_lof (p' + 1) (q' + 1) ⟨x₂, hx₂⟩ ⟨y₂, hy₂⟩
              rw [hval]
              intro r hr
              have hne : (p' + 1, q' + 1) ≠ r := by
                intro heq
                subst heq
                omega
              exact DirectSum.of_eq_of_ne (p' + 1, q' + 1) r _ hne.symm
        exact hmem_vw p q v.1 w.1 v.2 w.2 hpq.le
    · intro x hx
      rw [Submodule.mem_map]
      refine ⟨ψ.symm x, ?_, ψ.apply_symm_apply x⟩
      have hxsum : x = ∑ p ∈ x.support, DirectSum.lof k (ℕ × ℕ) M p (x p) := by
        exact (DFinsupp.sum_single (f := x)).symm
      rw [hxsum, map_sum]
      refine Submodule.sum_mem _ fun p hp => ?_
      have hp_le : p.1 + p.2 ≤ m := by
        by_contra hlt
        push Not at hlt
        exact DFinsupp.mem_support_iff.mp hp (hx p hlt)
      have hmem_t : ∀ t : M p, ψ.symm (DirectSum.lof k (ℕ × ℕ) M p t) ∈ tensorFilt F G m := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb =>
          rw [map_add, map_add]
          exact Submodule.add_mem _ ha hb
        | tmul v w =>
          have hpre : ψ.symm (DirectSum.lof k (ℕ × ℕ) M p (TensorProduct.tmul k v w)) =
              TensorProduct.tmul k (v : V) (w : W) := by
            apply ψ.injective
            rw [ψ.apply_symm_apply, hψ_lof]
          rw [hpre]
          let q := m - p.1
          have hpq : p.1 + q = m := by omega
          have hvF : (v : V) ∈ F p.1 := by
            rw [← hC₁_iSup p.1]
            exact Submodule.mem_iSup_of_mem p.1 (Submodule.mem_iSup_of_mem le_rfl v.2)
          have hwG : (w : W) ∈ G q := by
            have hw1 : (w : W) ∈ G p.2 := by
              rw [← hC₂_iSup p.2]
              exact Submodule.mem_iSup_of_mem p.2 (Submodule.mem_iSup_of_mem le_rfl w.2)
            exact hGmono (by omega) hw1
          have hmem : TensorProduct.tmul k (v : V) (w : W) ∈
              LinearMap.range (TensorProduct.map (F p.1).subtype (G q).subtype) :=
            ⟨TensorProduct.tmul k ⟨v, hvF⟩ ⟨w, hwG⟩, rfl⟩
          unfold tensorFilt
          exact Submodule.mem_iSup_of_mem p.1 (Submodule.mem_iSup_of_mem q
            (Submodule.mem_iSup_of_mem hpq hmem))
      exact hmem_t (x p)
  obtain ⟨eGr1⟩ := gr_map_equiv (k := k) (A := TensorProduct k V W) (B := DirectSum (ℕ × ℕ) M)
    ψ (tensorFilt F G) S hmap_S n
  obtain ⟨eGr2⟩ := gr_S_equiv (k := k) M n hn
  let eGr3 : DirectSum (Fin (n + 1)) (fun p => M (p.1, n - p.1)) ≃ₗ[k]
      DirectSum (Fin (n + 1)) (fun p => TensorProduct k (Gr F p.1) (Gr G (n - p.1))) :=
    DFinsupp.mapRange.linearEquiv (fun p => TensorProduct.congr (e₁ p.1) (e₂ (n - p.1)))
  exact ⟨(eGr1.trans eGr2).trans eGr3⟩
