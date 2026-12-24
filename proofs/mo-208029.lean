import OMAStatements.S_mo_208029

open scoped TensorProduct

noncomputable section

namespace MO208029Proof

open OMA.S_mo_208029
open Classical
open scoped Pointwise

/-! ### Module 1: Edge-Map Injectivity in a First-Quadrant Spectral Sequence -/

/-- Canonical evaluation `H^0_nr(K/k, A) →+ A` at the unique empty tuple `Fin.elim0`. -/
def evalH0Nr (k K : Type*) [Field k] [Field K] [Algebra k K]
    (A : Type*) [AddCommGroup A] : UnramifiedCohomology k K A 0 →+ A :=
  (QuotientAddGroup.lift
    (@ContCoboundaries (SeparableClosure K ≃ₐ[K] SeparableClosure K) A _ _ _
      (trivialDistribMulAction _ A) 0)
    { toFun := fun f => f.1 Fin.elim0
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun x hx => by
      have hx0 : x = 0 := AddSubgroup.mem_bot.mp hx
      subst hx0
      rfl)).comp (UnramifiedCohomology k K A 0).subtype

lemma evalH0Nr_coeffToH0Nr (k K : Type*) [Field k] [Field K] [Algebra k K]
    (A : Type*) [AddCommGroup A] (a : A) :
    evalH0Nr k K A (coeffToH0Nr k K A a) = a :=
  rfl

lemma coeffToH0Nr_evalH0Nr (k K : Type*) [Field k] [Field K] [Algebra k K]
    (A : Type*) [AddCommGroup A] (α : UnramifiedCohomology k K A 0) :
    coeffToH0Nr k K A (evalH0Nr k K A α) = α := by
  rcases α with ⟨q, hq⟩
  induction q using QuotientAddGroup.induction_on with
  | H f =>
    apply Subtype.ext
    change QuotientAddGroup.mk (constZeroCocycle _ A (f.1 Fin.elim0)) = QuotientAddGroup.mk f
    congr 1
    apply Subtype.ext
    apply LocallyConstant.ext
    intro x
    have hx : x = Fin.elim0 := Subsingleton.elim _ _
    subst hx
    rfl

lemma contCohomologyMapCoeff_coeffToH0Nr_injective (k L K K_L : Type)
    [Field k] [Field L] [Algebra k L]
    [Field K] [Algebra k K]
    [Field K_L] [Algebra k K_L] [Algebra L K_L] [Algebra K K_L]
    [IsScalarTower k L K_L] [IsScalarTower k K K_L]
    (A : Type) [AddCommGroup A]
    (act : ∀ q : ℕ, DistribMulAction (L ≃ₐ[k] L) (UnramifiedCohomology L K_L A q))
    (h0_triv : ∀ (g : L ≃ₐ[k] L) (a : A),
      letI := act 0
      g • coeffToH0Nr L K_L A a = coeffToH0Nr L K_L A a)
    (n : ℕ) :
    Function.Injective
      (@contCohomologyMapCoeff (L ≃ₐ[k] L) A (UnramifiedCohomology L K_L A 0)
        _ _ _ _ (act 0) (coeffToH0Nr L K_L A) h0_triv n) := by
  let _ := act 0
  have heval_smul : ∀ (g : L ≃ₐ[k] L) (α : UnramifiedCohomology L K_L A 0),
      evalH0Nr L K_L A (g • α) = evalH0Nr L K_L A α := by
    intro g α
    conv_lhs => rw [← coeffToH0Nr_evalH0Nr L K_L A α, h0_triv g]
    rfl
  rw [injective_iff_map_eq_zero]
  intro c hc
  induction c using QuotientAddGroup.induction_on with
  | H f =>
    cases n with
    | zero =>
      have h0 := AddSubgroup.mem_bot.mp ((QuotientAddGroup.eq_zero_iff _).mp hc)
      have hf : f = 0 := by
        apply Subtype.ext
        apply LocallyConstant.ext
        intro x
        have hval : coeffToH0Nr L K_L A (f.1 x) = 0 := by
          have := congrArg (fun z => z.1 x) h0
          exact this
        have := congrArg (evalH0Nr L K_L A) hval
        simpa [evalH0Nr_coeffToH0Nr] using this
      rw [hf]
      rfl
    | succ m =>
      have hmem := (QuotientAddGroup.eq_zero_iff _).mp hc
      rcases hmem with ⟨h, hh⟩
      apply (QuotientAddGroup.eq_zero_iff f).mpr
      refine ⟨LocallyConstant.mapAddMonoidHom (evalH0Nr L K_L A) h, ?_⟩
      funext g
      have hEval : evalH0Nr L K_L A (cochainDiffFun (L ≃ₐ[k] L)
          (UnramifiedCohomology L K_L A 0) m h g) = f.1 g := by
        have := congrArg (evalH0Nr L K_L A) (congrFun hh g)
        exact this.trans (evalH0Nr_coeffToH0Nr L K_L A (f.1 g))
      change @cochainDiffFun (L ≃ₐ[k] L) A _ _ (trivialDistribMulAction _ A) m
          (fun x => evalH0Nr L K_L A (h x)) g = f.1 g
      rw [← hEval]
      change evalH0Nr L K_L A (h (fun i => g i.succ)) +
          (Finset.univ.sum fun j : Fin m =>
            ((-1 : ℤ) ^ (j.val + 1)) • evalH0Nr L K_L A (h _)) +
          ((-1 : ℤ) ^ (m + 1)) • evalH0Nr L K_L A (h _) =
        evalH0Nr L K_L A
          (g 0 • h (fun i => g i.succ) +
            (Finset.univ.sum fun j : Fin m =>
              ((-1 : ℤ) ^ (j.val + 1)) • h _) +
            ((-1 : ℤ) ^ (m + 1)) • h _)
      rw [map_add, map_add, heval_smul, map_sum, map_zsmul]
      congr 2
      exact Finset.sum_congr rfl fun j _ => (map_zsmul (evalH0Nr L K_L A) _ _).symm

lemma edge_inflation_injective_of_subsingleton_E01 (k L K K_L : Type)
    [Field k] [Field L] [Algebra k L]
    [Field K] [Algebra k K]
    [Field K_L] [Algebra k K_L] [Algebra L K_L] [Algebra K K_L]
    [IsScalarTower k L K_L] [IsScalarTower k K K_L]
    (A : Type) [AddCommGroup A]
    (act : ∀ q : ℕ, DistribMulAction (L ≃ₐ[k] L) (UnramifiedCohomology L K_L A q))
    (S : UnramifiedHochschildSerre k L K K_L A act)
    (hE01 : Subsingleton (S.E 2 0 1))
    (h0_triv : ∀ (g : L ≃ₐ[k] L) (a : A),
      letI := act 0
      g • coeffToH0Nr L K_L A a = coeffToH0Nr L K_L A a)
    (ι : K_L →ₐ[K] SeparableClosure K)
    (ρ : (SeparableClosure K ≃ₐ[K] SeparableClosure K) →* (L ≃ₐ[k] L))
    (hρ_cont : Continuous ρ)
    (hρ : ∀ (g : SeparableClosure K ≃ₐ[K] SeparableClosure K) (l : L),
      g (ι (algebraMap L K_L l)) = ι (algebraMap L K_L (ρ g l))) :
    Function.Injective (contCohomologyMap (A := A) ρ hρ_cont 2) := by
  intro c₁ c₂ hEq
  have h1 := S.edge_eq_inflation 2 h0_triv ι ρ hρ_cont hρ c₁
  have h2 := S.edge_eq_inflation 2 h0_triv ι ρ hρ_cont hρ c₂
  have hVal : ∀ (x y : S.E 2 2 0),
      let step (m : ℕ) (z : S.E (m + 2) 2 0) : S.E (m + 3) 2 0 :=
        letI := S.instAddCommGroup (m + 2) ((2 : ℤ) - ((m + 2 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ)
        letI := S.instAddCommGroup (m + 2) 2 0
        letI := S.instAddCommGroup (m + 2) ((2 : ℤ) + ((m + 2 : ℕ) : ℤ))
          ((0 : ℤ) - ((m + 2 : ℕ) : ℤ) + 1)
        letI := S.instAddCommGroup (m + 3) 2 0
        let hqIn : (0 : ℤ) = ((m + 1 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) + 1 :=
          Eq.symm
            (Eq.trans
              (congrArg (· + 1)
                (Eq.trans
                  (congrArg (((m + 1 : ℕ) : ℤ) - ·) (Nat.cast_succ (m + 1)))
                  (Eq.trans (sub_add_eq_sub_sub _ _ _)
                    (Eq.trans (congrArg (· - 1) (sub_self _)) (zero_sub 1)))))
              (neg_add_cancel 1))
        let hqNeg : (0 : ℤ) - ((m + 2 : ℕ) : ℤ) + 1 < 0 :=
          Eq.mp
            (congrArg (· < 0)
              (congrArg (· + 1) (zero_sub ((m + 2 : ℕ) : ℤ))).symm)
            (neg_add_lt_iff_lt_add.mpr
              (Eq.mp (congrArg ((1 : ℤ) < ·) (add_zero ((m + 2 : ℕ) : ℤ)).symm)
                (Int.ofNat_lt.mpr (Nat.succ_lt_succ (Nat.zero_lt_succ m)))))
        (S.pageIso (m + 2)
          ((2 : ℤ) - ((m + 2 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ)
          2 0
          ((2 : ℤ) + ((m + 2 : ℕ) : ℤ)) ((0 : ℤ) - ((m + 2 : ℕ) : ℤ) + 1)
          (Nat.le_add_left 2 m) (sub_add_cancel _ _).symm hqIn rfl rfl).symm
          (QuotientAddGroup.mk
            ⟨z, @Subsingleton.elim _
              (S.firstQuadrant (m + 2)
                ((2 : ℤ) + ((m + 2 : ℕ) : ℤ)) ((0 : ℤ) - ((m + 2 : ℕ) : ℤ) + 1)
                (Or.inr hqNeg)) _ _⟩)
      let toInfty (z : S.E 2 2 0) : (m : ℕ) → S.E (m + 2) 2 0 :=
        Nat.rec (motive := fun m => S.E (m + 2) 2 0) z (fun m acc => step m acc)
      let edgeVal (z : S.E 2 2 0) : UnramifiedCohomology k K A 2 :=
        QuotientAddGroup.lift
          ((S.F 2 3).comap (S.F 2 2).subtype)
          (S.F 2 2).subtype
          (fun _ hy => AddSubgroup.mem_bot.mp (S.F_top 2 ▸ hy))
          (S.gradedIso 2 0 (toInfty z 2))
      ((edgeVal x : UnramifiedCohomology k K A 2) : GaloisCohomology K A 2) =
        ((edgeVal y : UnramifiedCohomology k K A 2) : GaloisCohomology K A 2) →
      x = y := by
    intro x y
    dsimp only
    intro hxy
    have hEdge :
        QuotientAddGroup.lift
          ((S.F 2 3).comap (S.F 2 2).subtype)
          (S.F 2 2).subtype
          (fun _ hy => AddSubgroup.mem_bot.mp (S.F_top 2 ▸ hy))
          (S.gradedIso 2 0 _) =
        QuotientAddGroup.lift
          ((S.F 2 3).comap (S.F 2 2).subtype)
          (S.F 2 2).subtype
          (fun _ hy => AddSubgroup.mem_bot.mp (S.F_top 2 ▸ hy))
          (S.gradedIso 2 0 _) := Subtype.ext hxy
    have hLiftInj : Function.Injective
        (QuotientAddGroup.lift
          ((S.F 2 3).comap (S.F 2 2).subtype)
          (S.F 2 2).subtype
          (fun _ hy => AddSubgroup.mem_bot.mp (S.F_top 2 ▸ hy))) := by
      intro q₁ q₂ hq
      induction q₁ using QuotientAddGroup.induction_on with
      | H a₁ =>
        induction q₂ using QuotientAddGroup.induction_on with
        | H a₂ =>
          have ha : a₁ = a₂ := Subtype.ext hq
          rw [ha]
    have hStep2 :
        (let _ := S.instAddCommGroup 3 ((2 : ℤ) - ((3 : ℕ) : ℤ)) ((2 : ℕ) : ℤ)
         let _ := S.instAddCommGroup 3 2 0
         let _ := S.instAddCommGroup 3 ((2 : ℤ) + ((3 : ℕ) : ℤ)) ((0 : ℤ) - ((3 : ℕ) : ℤ) + 1)
         let _ := S.instAddCommGroup 4 2 0
         ∀ (a b : S.E 3 2 0)
           (hqIn : (0 : ℤ) = ((2 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) + 1)
           (hqNeg : (0 : ℤ) - ((3 : ℕ) : ℤ) + 1 < 0),
           (S.pageIso 3 ((2 : ℤ) - ((3 : ℕ) : ℤ)) ((2 : ℕ) : ℤ) 2 0
             ((2 : ℤ) + ((3 : ℕ) : ℤ)) ((0 : ℤ) - ((3 : ℕ) : ℤ) + 1)
             (Nat.le_add_left 2 1) (sub_add_cancel _ _).symm hqIn rfl rfl).symm
             (QuotientAddGroup.mk ⟨a, @Subsingleton.elim _
               (S.firstQuadrant 3 _ _ (Or.inr hqNeg)) _ _⟩) =
           (S.pageIso 3 ((2 : ℤ) - ((3 : ℕ) : ℤ)) ((2 : ℕ) : ℤ) 2 0
             ((2 : ℤ) + ((3 : ℕ) : ℤ)) ((0 : ℤ) - ((3 : ℕ) : ℤ) + 1)
             (Nat.le_add_left 2 1) (sub_add_cancel _ _).symm hqIn rfl rfl).symm
             (QuotientAddGroup.mk ⟨b, @Subsingleton.elim _
               (S.firstQuadrant 3 _ _ (Or.inr hqNeg)) _ _⟩) → a = b) := by
      let _ := S.instAddCommGroup 3 ((2 : ℤ) - ((3 : ℕ) : ℤ)) ((2 : ℕ) : ℤ)
      let _ := S.instAddCommGroup 3 2 0
      let _ := S.instAddCommGroup 3 ((2 : ℤ) + ((3 : ℕ) : ℤ)) ((0 : ℤ) - ((3 : ℕ) : ℤ) + 1)
      let _ := S.instAddCommGroup 4 2 0
      dsimp only
      intro a b hqIn hqNeg hab
      have hSub : Subsingleton (S.E 3 ((2 : ℤ) - ((3 : ℕ) : ℤ)) ((2 : ℕ) : ℤ)) :=
        S.firstQuadrant 3 _ _ (Or.inl (by norm_num))
      have hq := (S.pageIso 3 _ _ 2 0 _ _ _ _ _ _ _).symm.injective hab
      have hmem := (QuotientAddGroup.eq).mp hq
      rcases hmem with ⟨z, hz⟩
      have hz0 : z = 0 := @Subsingleton.elim _ hSub z 0
      rw [hz0, map_zero] at hz
      have hsub0 : -a + b = 0 := hz.symm
      have := add_eq_zero_iff_eq_neg.mp hsub0
      exact neg_inj.mp (by simpa using this)
    have hStep1 :
        (let _ := S.instAddCommGroup 2 ((2 : ℤ) - ((2 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)
         let _ := S.instAddCommGroup 2 2 0
         let _ := S.instAddCommGroup 2 ((2 : ℤ) + ((2 : ℕ) : ℤ)) ((0 : ℤ) - ((2 : ℕ) : ℤ) + 1)
         let _ := S.instAddCommGroup 3 2 0
         ∀ (a b : S.E 2 2 0)
           (hqIn : (0 : ℤ) = ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) + 1)
           (hqNeg : (0 : ℤ) - ((2 : ℕ) : ℤ) + 1 < 0),
           (S.pageIso 2 ((2 : ℤ) - ((2 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) 2 0
             ((2 : ℤ) + ((2 : ℕ) : ℤ)) ((0 : ℤ) - ((2 : ℕ) : ℤ) + 1)
             (Nat.le_add_left 2 0) (sub_add_cancel _ _).symm hqIn rfl rfl).symm
             (QuotientAddGroup.mk ⟨a, @Subsingleton.elim _
               (S.firstQuadrant 2 _ _ (Or.inr hqNeg)) _ _⟩) =
           (S.pageIso 2 ((2 : ℤ) - ((2 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) 2 0
             ((2 : ℤ) + ((2 : ℕ) : ℤ)) ((0 : ℤ) - ((2 : ℕ) : ℤ) + 1)
             (Nat.le_add_left 2 0) (sub_add_cancel _ _).symm hqIn rfl rfl).symm
             (QuotientAddGroup.mk ⟨b, @Subsingleton.elim _
               (S.firstQuadrant 2 _ _ (Or.inr hqNeg)) _ _⟩) → a = b) := by
      let _ := S.instAddCommGroup 2 ((2 : ℤ) - ((2 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)
      let _ := S.instAddCommGroup 2 2 0
      let _ := S.instAddCommGroup 2 ((2 : ℤ) + ((2 : ℕ) : ℤ)) ((0 : ℤ) - ((2 : ℕ) : ℤ) + 1)
      let _ := S.instAddCommGroup 3 2 0
      dsimp only
      intro a b hqIn hqNeg hab
      have hSub : Subsingleton (S.E 2 ((2 : ℤ) - ((2 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)) := by
        simpa using hE01
      have hq := (S.pageIso 2 _ _ 2 0 _ _ _ _ _ _ _).symm.injective hab
      have hmem := (QuotientAddGroup.eq).mp hq
      rcases hmem with ⟨z, hz⟩
      have hz0 : z = 0 := @Subsingleton.elim _ hSub z 0
      rw [hz0, map_zero] at hz
      have hsub0 : -a + b = 0 := hz.symm
      have := add_eq_zero_iff_eq_neg.mp hsub0
      exact neg_inj.mp (by simpa using this)
    let _ := S.instAddCommGroup 4 2 0
    have h4 := (S.gradedIso 2 0).injective (hLiftInj hEdge)
    have h3 := hStep2 _ _ (by norm_num) (by norm_num) h4
    exact hStep1 x y (by norm_num) (by norm_num) h3
  have hE2 := hVal _ _ (h1.trans (hEq.trans h2.symm))
  let _ := S.instAddCommGroup 2 2 0
  let _ := act 0
  have hCoeff := (S.e2Iso 2 0).symm.injective hE2
  exact contCohomologyMapCoeff_coeffToH0Nr_injective k L K K_L A act h0_triv 2 hCoeff

/-! ### Module 2: Functoriality, Inner-Automorphism Invariance, and Canonical Galois Action -/

lemma contCohomologyMap_id (G A : Type*) [Group G] [TopologicalSpace G] [AddCommGroup A]
    (n : ℕ) (α : ContCohomologyTriv G A n) :
    contCohomologyMap (MonoidHom.id G) continuous_id n α = α := by
  induction α using QuotientAddGroup.induction_on with
  | H f =>
    cases n <;> rfl

lemma contCohomologyMap_comp {G H K A : Type*}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [Group K] [TopologicalSpace K] [AddCommGroup A]
    (φ : G →* H) (hφ : Continuous φ) (ψ : H →* K) (hψ : Continuous ψ)
    (n : ℕ) (α : ContCohomologyTriv K A n) :
    contCohomologyMap (ψ.comp φ) (hψ.comp hφ) n α =
      contCohomologyMap φ hφ n (contCohomologyMap ψ hψ n α) := by
  induction α using QuotientAddGroup.induction_on with
  | H f =>
    cases n <;> rfl

lemma contCohomologyMap_congr {G H A : Type*}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [AddCommGroup A]
    {φ₁ φ₂ : G →* H} (h : φ₁ = φ₂) (h₁ : Continuous φ₁) (h₂ : Continuous φ₂)
    (n : ℕ) (α : ContCohomologyTriv H A n) :
    contCohomologyMap φ₁ h₁ n α = contCohomologyMap φ₂ h₂ n α := by
  subst h
  rfl

/-- Simplicial face map `d_r : (Fin (m + 1) → G) → (Fin m → G)` for `r : Fin (m + 2)`. -/
def faceMap {G : Type*} [Monoid G] (m : ℕ) (r : Fin (m + 2)) (x : Fin (m + 1) → G)
    (t : Fin m) : G :=
  if r.val = 0 then x t.succ
  else if r.val ≤ m then
    if t.val < r.val - 1 then x t.castSucc
    else if t.val = r.val - 1 then x t.castSucc * x t.succ
    else x t.succ
  else x t.castSucc

lemma cochainDiffFun_triv_eq_sum_faceMap {G A : Type*} [Monoid G] [AddCommGroup A]
    (m : ℕ) (f : (Fin m → G) → A) (x : Fin (m + 1) → G) :
    @cochainDiffFun G A _ _ (trivialDistribMulAction G A) m f x =
      Finset.univ.sum fun r : Fin (m + 2) =>
        ((-1 : ℤ) ^ r.val) • f (faceMap m r x) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  unfold cochainDiffFun
  change f (fun i => x i.succ) + _ + _ = _
  rw [add_assoc]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    funext t
    have hj2 : j.val + 1 ≤ m := by omega
    simp [faceMap, hj2]
  · congr 2
    funext t
    have h2 : ¬ (m + 1 ≤ m) := by omega
    simp [faceMap, h2]

/-- Prism insertion map `s_i : (Fin k → G) → (Fin (k + 1) → G)` for conjugation by `n₀`:
inserts `n₀` at index `i` and conjugates coordinates strictly after `i` by `n₀`. -/
def prismMap {G : Type*} [Group G] (n₀ : G) {k : ℕ} (i : Fin (k + 1)) (g : Fin k → G)
    (j : Fin (k + 1)) : G :=
  if h1 : j.val < i.val then g ⟨j.val, by omega⟩
  else if h2 : j.val = i.val then n₀
  else n₀⁻¹ * g ⟨j.val - 1, by omega⟩ * n₀

lemma prismMap_lt {G : Type*} [Group G] (n₀ : G) {k : ℕ} (i : Fin (k + 1)) (g : Fin k → G)
    (j : Fin (k + 1)) (h : j.val < i.val) :
    prismMap n₀ i g j = g ⟨j.val, by omega⟩ := by
  simp [prismMap, h]

lemma prismMap_eq {G : Type*} [Group G] (n₀ : G) {k : ℕ} (i : Fin (k + 1)) (g : Fin k → G)
    (j : Fin (k + 1)) (h : j.val = i.val) :
    prismMap n₀ i g j = n₀ := by
  simp [prismMap, h]

lemma prismMap_gt {G : Type*} [Group G] (n₀ : G) {k : ℕ} (i : Fin (k + 1)) (g : Fin k → G)
    (j : Fin (k + 1)) (h : i.val < j.val) :
    prismMap n₀ i g j = n₀⁻¹ * g ⟨j.val - 1, by omega⟩ * n₀ := by
  have h1 : ¬ (j.val < i.val) := by omega
  have h2 : ¬ (j.val = i.val) := by omega
  simp [prismMap, h1, h2]

lemma continuous_prismMap {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n₀ : G) {k : ℕ} (i : Fin (k + 1)) :
    Continuous (prismMap n₀ i : (Fin k → G) → (Fin (k + 1) → G)) := by
  refine continuous_pi fun j => ?_
  unfold prismMap
  split_ifs
  · exact continuous_apply _
  · exact continuous_const
  · exact (continuous_const.mul (continuous_apply _)).mul continuous_const

lemma faceMap_zero {G : Type*} [Monoid G] (m : ℕ) (r : Fin (m + 2)) (hr : r.val = 0)
    (x : Fin (m + 1) → G) (t : Fin m) :
    faceMap m r x t = x t.succ := by
  simp [faceMap, hr]

lemma faceMap_last {G : Type*} [Monoid G] (m : ℕ) (r : Fin (m + 2)) (hr : r.val = m + 1)
    (x : Fin (m + 1) → G) (t : Fin m) :
    faceMap m r x t = x t.castSucc := by
  have h1 : r.val ≠ 0 := by omega
  have h2 : ¬ (r.val ≤ m) := by omega
  simp [faceMap, h1, h2]

lemma faceMap_mid_lt {G : Type*} [Monoid G] (m : ℕ) (r : Fin (m + 2))
    (hr0 : r.val ≠ 0) (hrm : r.val ≤ m) (x : Fin (m + 1) → G) (t : Fin m)
    (ht : t.val < r.val - 1) :
    faceMap m r x t = x t.castSucc := by
  simp [faceMap, hr0, hrm, ht]

lemma faceMap_mid_eq {G : Type*} [Monoid G] (m : ℕ) (r : Fin (m + 2))
    (hr0 : r.val ≠ 0) (hrm : r.val ≤ m) (x : Fin (m + 1) → G) (t : Fin m)
    (ht : t.val = r.val - 1) :
    faceMap m r x t = x t.castSucc * x t.succ := by
  simp [faceMap, hr0, hrm, ht]

lemma faceMap_mid_gt {G : Type*} [Monoid G] (m : ℕ) (r : Fin (m + 2))
    (hr0 : r.val ≠ 0) (hrm : r.val ≤ m) (x : Fin (m + 1) → G) (t : Fin m)
    (ht : r.val - 1 < t.val) :
    faceMap m r x t = x t.succ := by
  have h1 : ¬ (t.val < r.val - 1) := by omega
  have h2 : ¬ (t.val = r.val - 1) := by omega
  simp [faceMap, hr0, hrm, h1, h2]

lemma faceMap_prismMap_zero_zero {G : Type*} [Group G] (n₀ : G) {n : ℕ} (g : Fin n → G) :
    faceMap n 0 (prismMap n₀ 0 g) = fun t => n₀⁻¹ * g t * n₀ := by
  funext t
  rw [faceMap_zero _ _ rfl, prismMap_gt _ _ _ _ (by simp)]
  rfl

lemma faceMap_prismMap_last_last {G : Type*} [Group G] (n₀ : G) {n : ℕ} (g : Fin n → G) :
    faceMap n ⟨n + 1, by omega⟩ (prismMap n₀ ⟨n, by omega⟩ g) = g := by
  funext t
  rw [faceMap_last _ _ rfl, prismMap_lt _ _ _ _ (by simp [t.isLt])]
  rfl

lemma faceMap_prismMap_diag {G : Type*} [Group G] (n₀ : G) {n : ℕ}
    (i : Fin n) (g : Fin n → G) :
    faceMap n ⟨i.val + 1, by omega⟩ (prismMap n₀ i.castSucc g) =
      faceMap n ⟨i.val + 1, by omega⟩ (prismMap n₀ i.succ g) := by
  funext t
  have hr0 : (⟨i.val + 1, by omega⟩ : Fin (n + 2)).val ≠ 0 := by simp
  have hrm : (⟨i.val + 1, by omega⟩ : Fin (n + 2)).val ≤ n := by exact i.isLt
  rcases lt_trichotomy t.val i.val with hlt | heq | hgt
  · rw [faceMap_mid_lt _ _ hr0 hrm _ _ (by simp [hlt]),
      faceMap_mid_lt _ _ hr0 hrm _ _ (by simp [hlt]),
      prismMap_lt _ _ _ _ (by simp [hlt]),
      prismMap_lt _ _ _ _ (by simp; omega)]
  · rw [faceMap_mid_eq _ _ hr0 hrm _ _ (by simp [heq]),
      faceMap_mid_eq _ _ hr0 hrm _ _ (by simp [heq]),
      prismMap_eq _ _ _ _ (by simp [heq]),
      prismMap_gt _ _ _ _ (by simp [heq]),
      prismMap_lt _ _ _ _ (by simp [heq]),
      prismMap_eq _ _ _ _ (by simp [heq])]
    have hidx : (⟨(t.succ : Fin (n + 1)).val - 1, by simp⟩ : Fin n) =
        ⟨(t.castSucc : Fin (n + 1)).val, by simp⟩ := by
      ext; simp
    rw [hidx]
    group
  · rw [faceMap_mid_gt _ _ hr0 hrm _ _ (by simp [hgt]),
      faceMap_mid_gt _ _ hr0 hrm _ _ (by simp [hgt]),
      prismMap_gt _ _ _ _ (by simp; omega),
      prismMap_gt _ _ _ _ (by simp; omega)]

lemma faceMap_prismMap_lt {G : Type*} [Group G] (n₀ : G) {k : ℕ}
    (i : Fin (k + 1)) (r : Fin (k + 2)) (hir : r.val ≤ i.val) (g : Fin (k + 1) → G) :
    faceMap (k + 1) r.castSucc (prismMap n₀ i.succ g) =
      prismMap n₀ i (faceMap k r g) := by
  funext t
  by_cases hr0 : r.val = 0
  · rw [faceMap_zero _ _ (by simp [hr0])]
    rcases lt_trichotomy t.val i.val with hlt | heq | hgt
    · rw [prismMap_lt _ _ _ _ (by simp; omega), prismMap_lt _ _ _ _ hlt,
        faceMap_zero _ _ hr0]
      rfl
    · rw [prismMap_eq _ _ _ _ (by simp [heq]), prismMap_eq _ _ _ _ heq]
    · rw [prismMap_gt _ _ _ _ (by simp; omega), prismMap_gt _ _ _ _ hgt,
        faceMap_zero _ _ hr0]
      congr 2; apply congrArg g; ext; simp; omega
  · have hrm1 : r.castSucc.val ≤ k + 1 := by simp; omega
    have hrm2 : r.val ≤ k := by omega
    have hr0' : r.castSucc.val ≠ 0 := by simp [hr0]
    rcases lt_trichotomy t.val (r.val - 1) with htl | hte | htr
    · rw [faceMap_mid_lt _ _ hr0' hrm1 _ _ (by simp [htl]),
        prismMap_lt _ _ _ _ (by simp; omega),
        prismMap_lt _ _ _ _ (by omega),
        faceMap_mid_lt _ _ hr0 hrm2 _ _ (by simp [htl])]
      rfl
    · rw [faceMap_mid_eq _ _ hr0' hrm1 _ _ (by simp [hte]),
        prismMap_lt _ _ _ _ (by simp; omega),
        prismMap_lt _ _ _ _ (by simp; omega),
        prismMap_lt _ _ _ _ (by omega),
        faceMap_mid_eq _ _ hr0 hrm2 _ _ (by simp [hte])]
      rfl
    · rw [faceMap_mid_gt _ _ hr0' hrm1 _ _ (by simp [htr])]
      rcases lt_trichotomy t.val i.val with hlt | heq | hgt
      · rw [prismMap_lt _ _ _ _ (by simp; omega), prismMap_lt _ _ _ _ hlt,
          faceMap_mid_gt _ _ hr0 hrm2 _ _ (by simp [htr])]
        rfl
      · rw [prismMap_eq _ _ _ _ (by simp [heq]), prismMap_eq _ _ _ _ heq]
      · rw [prismMap_gt _ _ _ _ (by simp; omega), prismMap_gt _ _ _ _ hgt,
          faceMap_mid_gt _ _ hr0 hrm2 _ _ (by simp; omega)]
        congr 2; apply congrArg g; ext; simp; omega

lemma faceMap_prismMap_gt {G : Type*} [Group G] (n₀ : G) {k : ℕ}
    (i : Fin (k + 1)) (r : Fin (k + 2)) (hir : i.val < r.val) (g : Fin (k + 1) → G) :
    faceMap (k + 1) r.succ (prismMap n₀ i.castSucc g) =
      prismMap n₀ i (faceMap k r g) := by
  funext t
  by_cases hrl : r.val = k + 1
  · rw [faceMap_last _ _ (by simp [hrl])]
    rcases lt_trichotomy t.val i.val with hlt | heq | hgt
    · rw [prismMap_lt _ _ _ _ (by simp [hlt]), prismMap_lt _ _ _ _ hlt,
        faceMap_last _ _ hrl]
      rfl
    · rw [prismMap_eq _ _ _ _ (by simp [heq]), prismMap_eq _ _ _ _ heq]
    · rw [prismMap_gt _ _ _ _ (by simp [hgt]), prismMap_gt _ _ _ _ hgt,
        faceMap_last _ _ hrl]
      rfl
  · have hr0 : r.val ≠ 0 := by omega
    have hr0' : r.succ.val ≠ 0 := by simp
    have hrm1 : r.succ.val ≤ k + 1 := by simp; omega
    have hrm2 : r.val ≤ k := by omega
    rcases lt_trichotomy t.val i.val with hlt | heq | hgt
    · rw [faceMap_mid_lt _ _ hr0' hrm1 _ _ (by simp; omega),
        prismMap_lt _ _ _ _ (by simp [hlt]),
        prismMap_lt _ _ _ _ hlt,
        faceMap_mid_lt _ _ hr0 hrm2 _ _ (by simp; omega)]
      rfl
    · rw [faceMap_mid_lt _ _ hr0' hrm1 _ _ (by simp; omega),
        prismMap_eq _ _ _ _ (by simp [heq]),
        prismMap_eq _ _ _ _ heq]
    · rw [prismMap_gt _ _ _ _ hgt]
      rcases lt_trichotomy t.val r.val with htr1 | htr2 | htr3
      · rw [faceMap_mid_lt _ _ hr0' hrm1 _ _ (by simp [htr1]),
          prismMap_gt _ _ _ _ (by simp [hgt]),
          faceMap_mid_lt _ _ hr0 hrm2 _ _ (by simp; omega)]
        rfl
      · rw [faceMap_mid_eq _ _ hr0' hrm1 _ _ (by simp [htr2]),
          prismMap_gt _ _ _ _ (by simp [hgt]),
          prismMap_gt _ _ _ _ (by simp; omega),
          faceMap_mid_eq _ _ hr0 hrm2 _ _ (by simp; omega)]
        have hidx1 : (⟨(t.castSucc : Fin (k + 2)).val - 1, by omega⟩ : Fin (k + 1)) =
            (⟨t.val - 1, by omega⟩ : Fin k).castSucc := by ext; simp
        have hidx2 : (⟨(t.succ : Fin (k + 2)).val - 1, by omega⟩ : Fin (k + 1)) =
            (⟨t.val - 1, by omega⟩ : Fin k).succ := by ext; simp; omega
        rw [hidx1, hidx2]
        group
      · rw [faceMap_mid_gt _ _ hr0' hrm1 _ _ (by simp [htr3]),
          prismMap_gt _ _ _ _ (by simp; omega),
          faceMap_mid_gt _ _ hr0 hrm2 _ _ (by simp; omega)]
        congr 2; apply congrArg g; ext; simp; omega

/-- Inner-automorphism invariance of continuous group cohomology with trivial coefficients:
conjugation by any `n₀ ∈ G` acts as the identity on `H^n_cts(G, A)` for every `n : ℕ`. -/
lemma contCohomologyMap_conj_eq_id {G A : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup A]
    (n₀ : G) (n : ℕ)
    (conjHom : G →* G) (hconj : ∀ g, conjHom g = n₀⁻¹ * g * n₀)
    (hcont : Continuous conjHom) (α : ContCohomologyTriv G A n) :
    contCohomologyMap conjHom hcont n α = α := by
  induction α using QuotientAddGroup.induction_on with
  | H f =>
    cases n with
    | zero =>
      apply congrArg QuotientAddGroup.mk
      apply Subtype.ext
      apply LocallyConstant.ext
      intro g
      have hg : (fun i : Fin 0 => conjHom (g i)) = g := Subsingleton.elim _ _
      change f.1 (fun i => conjHom (g i)) = f.1 g
      rw [hg]
    | succ k =>
      change QuotientAddGroup.mk (contCocyclesMap conjHom hcont (k + 1) f) = QuotientAddGroup.mk f
      rw [QuotientAddGroup.eq, neg_add_eq_sub, ← neg_mem_iff, neg_sub]
      change (contCocyclesMap conjHom hcont (k + 1) f) - f ∈
        @ContCoboundaries G A _ _ _ (trivialDistribMulAction G A) (k + 1)
      let hLC : LocallyConstant (Fin k → G) A :=
        Finset.univ.sum fun i : Fin (k + 1) =>
          ((-1 : ℤ) ^ i.val) •
            LocallyConstant.comapAddMonoidHom
              ⟨prismMap n₀ i, continuous_prismMap n₀ i⟩ f.1
      refine ⟨hLC, ?_⟩
      funext g
      have hCocycle : ∀ i : Fin (k + 2),
          Finset.univ.sum (fun r : Fin (k + 3) =>
            ((-1 : ℤ) ^ r.val) • f.1 (faceMap (k + 1) r (prismMap n₀ i g))) = 0 := by
        intro i
        have hfi : @cochainDiffFun G A _ _ (trivialDistribMulAction G A) (k + 1) f.1
            (prismMap n₀ i g) = 0 := congrFun f.2 (prismMap n₀ i g)
        rw [cochainDiffFun_triv_eq_sum_faceMap] at hfi
        exact hfi
      have hDoubleZero :
          Finset.univ.sum (fun i : Fin (k + 2) =>
            Finset.univ.sum (fun r : Fin (k + 3) =>
              ((-1 : ℤ) ^ (i.val + r.val)) •
                f.1 (faceMap (k + 1) r (prismMap n₀ i g)))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hstep :
            Finset.univ.sum (fun r : Fin (k + 3) =>
              ((-1 : ℤ) ^ (i.val + r.val)) •
                f.1 (faceMap (k + 1) r (prismMap n₀ i g))) =
            ((-1 : ℤ) ^ i.val) •
              Finset.univ.sum (fun r : Fin (k + 3) =>
                ((-1 : ℤ) ^ r.val) • f.1 (faceMap (k + 1) r (prismMap n₀ i g))) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [pow_add, mul_zsmul]
        rw [hstep, hCocycle i, zsmul_zero]
      let T : Fin (k + 2) × Fin (k + 3) → A := fun p =>
        ((-1 : ℤ) ^ (p.1.val + p.2.val)) • f.1 (faceMap (k + 1) p.2 (prismMap n₀ p.1 g))
      have hProdZero : Finset.univ.sum T = 0 := by
        rw [Fintype.sum_prod_type]
        exact hDoubleZero
      have hBoundary :
          @cochainDiffFun G A _ _ (trivialDistribMulAction G A) k hLC g =
            Finset.univ.sum (fun p : Fin (k + 1) × Fin (k + 2) =>
              ((-1 : ℤ) ^ (p.1.val + p.2.val)) •
                f.1 (prismMap n₀ p.1 (faceMap k p.2 g))) := by
        rw [cochainDiffFun_triv_eq_sum_faceMap]
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hh : hLC (faceMap k r g) =
            Finset.univ.sum (fun i : Fin (k + 1) =>
              ((-1 : ℤ) ^ i.val) • f.1 (prismMap n₀ i (faceMap k r g))) := by
          change (LocallyConstant.evalAddMonoidHom (faceMap k r g)) hLC = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [LocallyConstant.evalAddMonoidHom]
        rw [hh, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_comm i.val r.val, pow_add, mul_zsmul]
      let S_off : Finset (Fin (k + 2) × Fin (k + 3)) :=
        Finset.univ.filter fun p => p.2.val < p.1.val ∨ p.1.val + 1 < p.2.val
      let S_diag : Finset (Fin (k + 2) × Fin (k + 3)) :=
        Finset.univ.filter fun p => p.2.val = p.1.val ∨ p.2.val = p.1.val + 1
      have hSplit : Finset.univ.sum T = S_off.sum T + S_diag.sum T := by
        rw [← Finset.sum_union]
        · congr 1
          ext p
          simp only [S_off, S_diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, true_iff]
          omega
        · rw [Finset.disjoint_filter]
          intro p _ h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
      have hDiagVal : S_diag.sum T =
          f.1 (fun t => n₀⁻¹ * g t * n₀) - f.1 g := by
        let S_lo : Finset (Fin (k + 2) × Fin (k + 3)) :=
          Finset.univ.image fun i : Fin (k + 2) => (i, i.castSucc)
        let S_hi : Finset (Fin (k + 2) × Fin (k + 3)) :=
          Finset.univ.image fun i : Fin (k + 2) => (i, i.succ)
        have hEqDiag : S_diag = S_lo ∪ S_hi := by
          ext ⟨i, r⟩
          simp only [S_diag, S_lo, S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
            Finset.mem_univ, true_and, Prod.mk.injEq]
          constructor
          · rintro (h | h)
            · left; exact ⟨i, rfl, Fin.ext h.symm⟩
            · right; exact ⟨i, rfl, Fin.ext h.symm⟩
          · rintro (⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩)
            · left; rfl
            · right; rfl
        have hDisjLH : Disjoint S_lo S_hi := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [S_lo, S_hi, Finset.mem_image, Finset.mem_univ, true_and] at hp1 hp2
          rcases hp1 with ⟨i, rfl⟩
          rcases hp2 with ⟨j, hj⟩
          have h1 : j = i := congrArg Prod.fst hj
          subst h1
          have h2 := congrArg (fun q => q.2.val) hj
          simp at h2
        rw [hEqDiag, Finset.sum_union hDisjLH]
        rw [Finset.sum_image (by intro a _ b _ h; exact congrArg Prod.fst h)]
        rw [Finset.sum_image (by intro a _ b _ h; exact congrArg Prod.fst h)]
        rw [Fin.sum_univ_succ (n := k + 1), Fin.sum_univ_castSucc (n := k + 1)]
        have hCancel :
            (Finset.univ.sum fun i : Fin (k + 1) => T (i.succ, i.succ.castSucc)) +
            (Finset.univ.sum fun i : Fin (k + 1) => T (i.castSucc, i.castSucc.succ)) = 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun i _ => ?_
          change ((-1 : ℤ) ^ ((i.val + 1) + (i.val + 1))) •
              f.1 (faceMap (k + 1) ⟨i.val + 1, by omega⟩ (prismMap n₀ i.succ g)) +
            ((-1 : ℤ) ^ (i.val + (i.val + 1))) •
              f.1 (faceMap (k + 1) ⟨i.val + 1, by omega⟩ (prismMap n₀ i.castSucc g)) = 0
          rw [faceMap_prismMap_diag n₀ i g]
          have he1 : (i.val + 1) + (i.val + 1) = 2 * (i.val + 1) := by omega
          have he2 : i.val + (i.val + 1) = 2 * i.val + 1 := by omega
          rw [he1, he2, pow_mul, neg_one_sq, one_pow, one_zsmul,
            pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_zsmul]
          exact add_neg_cancel _
        have hFirst : T (0, (0 : Fin (k + 2)).castSucc) = f.1 (fun t => n₀⁻¹ * g t * n₀) := by
          change ((-1 : ℤ) ^ (0 + 0)) • f.1 (faceMap (k + 1) 0 (prismMap n₀ 0 g)) = _
          rw [faceMap_prismMap_zero_zero, add_zero, pow_zero, one_zsmul]
        have hLast : T (Fin.last (k + 1), (Fin.last (k + 1)).succ) = -f.1 g := by
          change ((-1 : ℤ) ^ ((k + 1) + (k + 2))) •
            f.1 (faceMap (k + 1) ⟨k + 2, by omega⟩ (prismMap n₀ ⟨k + 1, by omega⟩ g)) = _
          rw [faceMap_prismMap_last_last]
          have ho : (k + 1) + (k + 2) = 2 * (k + 1) + 1 := by omega
          rw [ho, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_zsmul]
        change T (0, (0 : Fin (k + 2)).castSucc) +
            (∑ x : Fin (k + 1), T (x.succ, x.succ.castSucc)) +
            ((∑ x : Fin (k + 1), T (x.castSucc, x.castSucc.succ)) +
              T (Fin.last (k + 1), (Fin.last (k + 1)).succ)) = _
        rw [hFirst, hLast]
        calc
          f.1 (fun t => n₀⁻¹ * g t * n₀) +
              (∑ x : Fin (k + 1), T (x.succ, x.succ.castSucc)) +
              ((∑ x : Fin (k + 1), T (x.castSucc, x.castSucc.succ)) + -f.1 g)
            = f.1 (fun t => n₀⁻¹ * g t * n₀) - f.1 g +
              ((∑ x : Fin (k + 1), T (x.succ, x.succ.castSucc)) +
               (∑ x : Fin (k + 1), T (x.castSucc, x.castSucc.succ))) := by abel
          _ = f.1 (fun t => n₀⁻¹ * g t * n₀) - f.1 g := by rw [hCancel, add_zero]
      have hOffVal : S_off.sum T =
          -@cochainDiffFun G A _ _ (trivialDistribMulAction G A) k hLC g := by
        rw [hBoundary, ← Finset.sum_neg_distrib]
        let emb : Fin (k + 1) × Fin (k + 2) → Fin (k + 2) × Fin (k + 3) := fun p =>
          if p.2.val ≤ p.1.val then (p.1.succ, p.2.castSucc) else (p.1.castSucc, p.2.succ)
        have hemb_inj : Function.Injective emb := by
          rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h
          dsimp only [emb] at h
          split_ifs at h with h1 h2 h2
          · exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst h))
              (Fin.castSucc_injective _ (congrArg Prod.snd h))
          · exfalso
            have hf := congrArg (fun q => q.1.val) h
            have hs := congrArg (fun q => q.2.val) h
            simp at hf hs; omega
          · exfalso
            have hf := congrArg (fun q => q.1.val) h
            have hs := congrArg (fun q => q.2.val) h
            simp at hf hs; omega
          · exact Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst h))
              (Fin.succ_injective _ (congrArg Prod.snd h))
        have hIm : Finset.univ.image emb = S_off := by
          ext ⟨i, r⟩
          simp only [S_off, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨i', r'⟩, h⟩
            dsimp only [emb] at h
            split_ifs at h with hle
            · have hf := congrArg (fun q => q.1.val) h
              have hs := congrArg (fun q => q.2.val) h
              simp at hf hs; omega
            · have hf := congrArg (fun q => q.1.val) h
              have hs := congrArg (fun q => q.2.val) h
              simp at hf hs; omega
          · rintro (hlt | hgt)
            · refine ⟨(⟨i.val - 1, by omega⟩, ⟨r.val, by omega⟩), ?_⟩
              have hle : r.val ≤ i.val - 1 := by omega
              simp only [emb, hle, ↓reduceIte, Prod.mk.injEq]
              exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp)⟩
            · refine ⟨(⟨i.val, by omega⟩, ⟨r.val - 1, by omega⟩), ?_⟩
              have hle : ¬ (r.val - 1 ≤ i.val) := by omega
              simp only [emb, hle, ↓reduceIte, Prod.mk.injEq]
              exact ⟨Fin.ext (by simp), Fin.ext (by simp; omega)⟩
        rw [← hIm, Finset.sum_image (fun a _ b _ h => hemb_inj h)]
        refine Finset.sum_congr rfl fun ⟨i, r⟩ _ => ?_
        dsimp only [emb, T]
        split_ifs with hle
        · rw [faceMap_prismMap_lt n₀ i r hle g]
          have hpow : (i.succ.val + r.castSucc.val) = (i.val + r.val) + 1 := by simp; omega
          rw [hpow, pow_succ, mul_zsmul, neg_one_zsmul, zsmul_neg]
        · have hgt : i.val < r.val := by omega
          rw [faceMap_prismMap_gt n₀ i r hgt g]
          have hpow : (i.castSucc.val + r.succ.val) = (i.val + r.val) + 1 := by simp; omega
          rw [hpow, pow_succ, mul_zsmul, neg_one_zsmul, zsmul_neg]
      rw [hSplit, hOffVal, hDiagVal] at hProdZero
      have hRes : @cochainDiffFun G A _ _ (trivialDistribMulAction G A) k hLC g =
          f.1 (fun t => n₀⁻¹ * g t * n₀) - f.1 g :=
        neg_add_eq_zero.mp hProdZero
      have hfun : (fun t => conjHom (g t)) = fun t => n₀⁻¹ * g t * n₀ := funext fun t => hconj (g t)
      change @cochainDiffFun G A _ _ (trivialDistribMulAction G A) k hLC g =
        f.1 (fun t => conjHom (g t)) - f.1 g
      rw [hRes, hfun]

/-! ### Canonical Galois Action on `UnramifiedCohomology L K_L A q` -/

lemma normal_separableClosure_over_base (K K_L : Type*)
    [Field K] [Field K_L] [Algebra K K_L] [IsGalois K K_L] :
    Normal K (SeparableClosure K_L) := by
  have _ : Algebra.IsSeparable K (SeparableClosure K_L) :=
    Algebra.IsSeparable.trans K K_L (SeparableClosure K_L)
  exact { toIsAlgebraic := Algebra.IsSeparable.isAlgebraic K (SeparableClosure K_L)
          splits' := fun x =>
            IsSepClosed.splits_codomain (minpoly K x) (Algebra.IsSeparable.isSeparable K x) }

/-- Conjugation automorphism `g ↦ σtilde⁻¹ ∘ g ∘ σtilde` on `Gal(K_L^sep / K_L)`. -/
def conjGalHom {K K_L : Type*} [Field K] [Field K_L] [Algebra K K_L]
    (σ : K_L ≃ₐ[K] K_L)
    (σtilde : SeparableClosure K_L ≃ₐ[K] SeparableClosure K_L)
    (hσ : ∀ x : K_L, σtilde (algebraMap K_L (SeparableClosure K_L) x) =
      algebraMap K_L (SeparableClosure K_L) (σ x)) :
    (SeparableClosure K_L ≃ₐ[K_L] SeparableClosure K_L) →*
      (SeparableClosure K_L ≃ₐ[K_L] SeparableClosure K_L) where
  toFun g :=
    { toFun := fun x => σtilde.symm (g (σtilde x))
      invFun := fun x => σtilde.symm (g.symm (σtilde x))
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => by simp
      map_add' := fun x y => by simp
      commutes' := fun r => by
        rw [hσ r, g.commutes (σ r), ← hσ r, σtilde.symm_apply_apply] }
  map_one' := by ext x; simp
  map_mul' g₁ g₂ := by ext x; simp

lemma continuous_conjGalHom {K K_L : Type*} [Field K] [Field K_L] [Algebra K K_L]
    (σ : K_L ≃ₐ[K] K_L)
    (σtilde : SeparableClosure K_L ≃ₐ[K] SeparableClosure K_L)
    (hσ : ∀ x : K_L, σtilde (algebraMap K_L (SeparableClosure K_L) x) =
      algebraMap K_L (SeparableClosure K_L) (σ x)) :
    Continuous (conjGalHom σ σtilde hσ) := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro U hU
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  rcases hU with ⟨F, hF_fin, hF_sub⟩
  have _ := hF_fin
  let F' : IntermediateField K_L (SeparableClosure K_L) :=
    { carrier := σtilde '' (F : Set (SeparableClosure K_L))
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, F.add_mem ha hb, map_add _ _ _⟩
      zero_mem' := ⟨0, F.zero_mem, map_zero _⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, F.mul_mem ha hb, map_mul _ _ _⟩
      one_mem' := ⟨1, F.one_mem, map_one _⟩
      inv_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, F.inv_mem ha, map_inv₀ _ _⟩
      algebraMap_mem' := fun r =>
        ⟨algebraMap K_L _ (σ.symm r), F.algebraMap_mem (σ.symm r), by
          rw [hσ, σ.apply_symm_apply]⟩ }
  have hF'_fin : FiniteDimensional K_L F' := by
    classical
    have hSpan : ∃ s : Finset F', Submodule.span K_L (s : Set F') = ⊤ := by
      obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K_L) (M := F)
      refine ⟨s.image (fun x : F => (⟨σtilde x.1, x.1, x.2, rfl⟩ : F')), ?_⟩
      rw [eq_top_iff]
      rintro ⟨y, a, ha, rfl⟩ _
      have ha_mem : (⟨a, ha⟩ : F) ∈ Submodule.span K_L (s : Set F) := hs.symm ▸ Submodule.mem_top
      refine Submodule.span_induction
        (p := fun u _ => (⟨σtilde u.1, u.1, u.2, rfl⟩ : F') ∈
          Submodule.span K_L ((s.image (fun x : F => (⟨σtilde x.1, x.1, x.2, rfl⟩ : F'))) : Set F'))
        ?_ ?_ ?_ ?_ ha_mem
      · intro x hx
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      · have h0 : (⟨σtilde (0 : F).1, (0 : F).1, (0 : F).2, rfl⟩ : F') = 0 :=
          Subtype.ext (map_zero σtilde)
        rw [h0]
        exact Submodule.zero_mem _
      · intro u v _ _ hu hv
        have huv : (⟨σtilde (u + v : F).1, (u + v : F).1, (u + v : F).2, rfl⟩ : F') =
            ⟨σtilde u.1, u.1, u.2, rfl⟩ + ⟨σtilde v.1, v.1, v.2, rfl⟩ :=
          Subtype.ext (map_add σtilde u.1 v.1)
        rw [huv]
        exact Submodule.add_mem _ hu hv
      · intro r u _ hu
        have hru : (⟨σtilde (r • u : F).1, (r • u : F).1, (r • u : F).2, rfl⟩ : F') =
            σ r • (⟨σtilde u.1, u.1, u.2, rfl⟩ : F') := by
          apply Subtype.ext
          change σtilde (r • u.1) = σ r • σtilde u.1
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, hσ r]
        rw [hru]
        exact Submodule.smul_mem _ (σ r) hu
    rcases hSpan with ⟨s, hs⟩
    exact Module.Finite.of_fg_top ⟨s, hs⟩
  rw [krullTopology_mem_nhds_one_iff]
  refine ⟨F', hF'_fin, ?_⟩
  intro g hg
  apply hF_sub
  intro x
  have hx' : σtilde x.1 ∈ F' := ⟨x.1, x.2, rfl⟩
  have hgx : g (σtilde x.1) = σtilde x.1 := hg ⟨σtilde x.1, hx'⟩
  change σtilde.symm (g (σtilde x.1)) = x.1
  rw [hgx, σtilde.symm_apply_apply]

lemma conjGalHom_preserves_unramified {k L K K_L : Type*}
    [Field k] [Field L] [Algebra k L]
    [Field K] [Algebra k K]
    [Field K_L] [Algebra k K_L] [Algebra L K_L] [Algebra K K_L]
    [IsScalarTower k L K_L] [IsScalarTower k K K_L]
    (A : Type*) [AddCommGroup A] (q : ℕ)
    (galEquiv : (K_L ≃ₐ[K] K_L) ≃* (L ≃ₐ[k] L))
    (hgalEquiv : ∀ (σ : K_L ≃ₐ[K] K_L) (l : L),
      σ (algebraMap L K_L l) = algebraMap L K_L (galEquiv σ l))
    (σ : K_L ≃ₐ[K] K_L)
    (σtilde : SeparableClosure K_L ≃ₐ[K] SeparableClosure K_L)
    (hσ : ∀ x : K_L, σtilde (algebraMap K_L (SeparableClosure K_L) x) =
      algebraMap K_L (SeparableClosure K_L) (σ x))
    (α : GaloisCohomology K_L A q)
    (hα : α ∈ UnramifiedCohomology L K_L A q) :
    contCohomologyMap (conjGalHom σ σtilde hσ) (continuous_conjGalHom σ σtilde hσ) q α ∈
      UnramifiedCohomology L K_L A q := by
  intro R hDVR hL Rtilde hExt
  let R' : ValuationSubring K_L := σ.symm • R
  have hR'_dvr : IsDiscreteValuationRing R' := by
    let e : R ≃+* R' :=
      { toFun := fun x => ⟨σ.symm x.1, ValuationSubring.smul_mem_pointwise_smul σ.symm x.1 R x.2⟩
        invFun := fun y => ⟨σ y.1, by
          have := ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.mp y.2
          simpa using this⟩
        left_inv := fun x => Subtype.ext (σ.apply_symm_apply x.1)
        right_inv := fun y => Subtype.ext (σ.symm_apply_apply y.1)
        map_mul' := fun x y => Subtype.ext (map_mul σ.symm x.1 y.1)
        map_add' := fun x y => Subtype.ext (map_add σ.symm x.1 y.1) }
    exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  have hR'_L : ∀ l : L, algebraMap L K_L l ∈ R' := by
    intro l
    have hmem : algebraMap L K_L (galEquiv σ l) ∈ R := hL (galEquiv σ l)
    have hact := ValuationSubring.smul_mem_pointwise_smul σ.symm _ R hmem
    have heq : σ.symm (algebraMap L K_L (galEquiv σ l)) = algebraMap L K_L l := by
      rw [← hgalEquiv σ l, σ.symm_apply_apply]
    simpa [AlgEquiv.smul_def, heq] using hact
  let Rtilde' : ValuationSubring (SeparableClosure K_L) := σtilde.symm • Rtilde
  have hExt' : ∀ x : K_L, algebraMap K_L (SeparableClosure K_L) x ∈ Rtilde' ↔ x ∈ R' := by
    intro x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
      ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change σtilde (algebraMap K_L _ x) ∈ Rtilde ↔ σ x ∈ R
    rw [hσ, hExt]
  obtain ⟨β', hβ'⟩ := hα R' hR'_dvr hR'_L Rtilde' hExt'
  let conjD : (Rtilde.decompositionSubgroup K_L) →* (Rtilde'.decompositionSubgroup K_L) :=
    { toFun := fun g =>
        ⟨conjGalHom σ σtilde hσ g.1, by
          change (conjGalHom σ σtilde hσ g.1) • Rtilde' = Rtilde'
          ext x
          rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
          change σtilde.symm (g.1.symm (σtilde x)) ∈ Rtilde' ↔ x ∈ Rtilde'
          rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
            ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
          change σtilde (σtilde.symm (g.1.symm (σtilde x))) ∈ Rtilde ↔ σtilde x ∈ Rtilde
          rw [σtilde.apply_symm_apply]
          have hg : g.1 • Rtilde = Rtilde := g.2
          have := ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem (g := g.1) (S := Rtilde)
            (x := σtilde x)
          rw [hg] at this
          exact this.symm⟩
      map_one' := by ext x; simp
      map_mul' := fun g₁ g₂ => by ext x; simp }
  have hconjD_cont : Continuous conjD := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_conjGalHom σ σtilde hσ).comp continuous_subtype_val
  have hconjD_inertia : ∀ g ∈ Rtilde.inertiaSubgroup K_L,
      conjD g ∈ Rtilde'.inertiaSubgroup K_L := by
    intro g hg
    change (MulSemiringAction.toRingAut (Rtilde'.decompositionSubgroup K_L)
      (IsLocalRing.ResidueField Rtilde')) (conjD g) = 1
    ext r
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective r
    have hσy : σtilde y.1 ∈ Rtilde := by
      have := ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.mp y.2
      exact this
    have hg_eq : (MulSemiringAction.toRingAut (Rtilde.decompositionSubgroup K_L)
        (IsLocalRing.ResidueField Rtilde)) g
        (IsLocalRing.residue Rtilde ⟨σtilde y.1, hσy⟩) =
        IsLocalRing.residue Rtilde ⟨σtilde y.1, hσy⟩ := by
      have h1 : (MulSemiringAction.toRingAut (Rtilde.decompositionSubgroup K_L)
          (IsLocalRing.ResidueField Rtilde)) g = 1 := hg
      rw [h1]
      rfl
    have hdiff_R : g.1 (σtilde y.1) - σtilde y.1 ∈ Rtilde.nonunits := by
      have hker : (⟨g.1 (σtilde y.1), by
          have hmem : g.1 • (σtilde y.1) ∈ g.1 • Rtilde :=
            ValuationSubring.smul_mem_pointwise_smul g.1 (σtilde y.1) Rtilde hσy
          rw [g.2] at hmem
          exact hmem⟩ : Rtilde) - ⟨σtilde y.1, hσy⟩ ∈ IsLocalRing.maximalIdeal Rtilde := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change IsLocalRing.residue Rtilde _ - IsLocalRing.residue Rtilde _ = 0
        rw [sub_eq_zero]
        exact hg_eq
      exact ValuationSubring.coe_mem_nonunits_iff.mpr hker
    have hdiff_R' : ((conjD g).1 y.1 - y.1) ∈ Rtilde'.nonunits := by
      change σtilde.symm (g.1 (σtilde y.1)) - y.1 ∈ Rtilde'.nonunits
      have heq : σtilde.symm (g.1 (σtilde y.1)) - y.1 =
          σtilde.symm (g.1 (σtilde y.1) - σtilde y.1) := by
        rw [map_sub, σtilde.symm_apply_apply]
      rw [heq, ValuationSubring.mem_nonunits_iff_or]
      rw [ValuationSubring.mem_nonunits_iff_or] at hdiff_R
      rcases hdiff_R with h0 | hinv
      · left; rw [h0, map_zero]
      · right
        intro hmem
        apply hinv
        have h1 := ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.mp hmem
        change σtilde (σtilde.symm (g.1 (σtilde y.1) - σtilde y.1))⁻¹ ∈ Rtilde at h1
        rwa [map_inv₀, σtilde.apply_symm_apply] at h1
    change IsLocalRing.residue Rtilde' (conjD g • y) = IsLocalRing.residue Rtilde' y
    rw [← sub_eq_zero]
    change IsLocalRing.residue Rtilde' ((conjD g • y) - y) = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    exact ValuationSubring.coe_mem_nonunits_iff.mp hdiff_R'
  let conjQ :
      ((Rtilde.decompositionSubgroup K_L) ⧸ (Rtilde.inertiaSubgroup K_L)) →*
      ((Rtilde'.decompositionSubgroup K_L) ⧸ (Rtilde'.inertiaSubgroup K_L)) :=
    QuotientGroup.map (Rtilde.inertiaSubgroup K_L) (Rtilde'.inertiaSubgroup K_L)
      conjD hconjD_inertia
  have hconjQ_cont : Continuous conjQ :=
    (QuotientGroup.isQuotientMap_mk (Rtilde.inertiaSubgroup K_L)).continuous_iff.mpr
      (continuous_quot_mk.comp hconjD_cont)
  refine ⟨contCohomologyMap conjQ hconjQ_cont q β', ?_⟩
  have h1 :
      contCohomologyMap (QuotientGroup.mk' (Rtilde.inertiaSubgroup K_L)) continuous_quot_mk q
        (contCohomologyMap conjQ hconjQ_cont q β') =
      contCohomologyMap (conjQ.comp (QuotientGroup.mk' (Rtilde.inertiaSubgroup K_L)))
        (hconjQ_cont.comp continuous_quot_mk) q β' :=
    (contCohomologyMap_comp _ _ _ _ q β').symm
  have h2 :
      contCohomologyMap (Rtilde.decompositionSubgroup K_L).subtype continuous_subtype_val q
        (contCohomologyMap (conjGalHom σ σtilde hσ) (continuous_conjGalHom σ σtilde hσ) q α) =
      contCohomologyMap ((conjGalHom σ σtilde hσ).comp (Rtilde.decompositionSubgroup K_L).subtype)
        ((continuous_conjGalHom σ σtilde hσ).comp continuous_subtype_val) q α :=
    (contCohomologyMap_comp _ _ _ _ q α).symm
  have hcomm1 : conjQ.comp (QuotientGroup.mk' (Rtilde.inertiaSubgroup K_L)) =
      (QuotientGroup.mk' (Rtilde'.inertiaSubgroup K_L)).comp conjD := by
    ext g; rfl
  have hcomm2 : (conjGalHom σ σtilde hσ).comp (Rtilde.decompositionSubgroup K_L).subtype =
      (Rtilde'.decompositionSubgroup K_L).subtype.comp conjD := by
    ext g; rfl
  exact calc
    contCohomologyMap (QuotientGroup.mk' (Rtilde.inertiaSubgroup K_L)) continuous_quot_mk q
        (contCohomologyMap conjQ hconjQ_cont q β')
      = contCohomologyMap (conjQ.comp (QuotientGroup.mk' (Rtilde.inertiaSubgroup K_L)))
          (hconjQ_cont.comp continuous_quot_mk) q β' := h1
    _ = contCohomologyMap ((QuotientGroup.mk' (Rtilde'.inertiaSubgroup K_L)).comp conjD)
          (continuous_quot_mk.comp hconjD_cont) q β' :=
        contCohomologyMap_congr hcomm1 _ _ q β'
    _ = contCohomologyMap conjD hconjD_cont q
          (contCohomologyMap (QuotientGroup.mk' (Rtilde'.inertiaSubgroup K_L))
            continuous_quot_mk q β') :=
        contCohomologyMap_comp _ _ _ _ q β'
    _ = contCohomologyMap conjD hconjD_cont q
          (contCohomologyMap (Rtilde'.decompositionSubgroup K_L).subtype
            continuous_subtype_val q α) := congrArg _ hβ'
    _ = contCohomologyMap ((Rtilde'.decompositionSubgroup K_L).subtype.comp conjD)
          (continuous_subtype_val.comp hconjD_cont) q α :=
        (contCohomologyMap_comp _ _ _ _ q α).symm
    _ = contCohomologyMap ((conjGalHom σ σtilde hσ).comp (Rtilde.decompositionSubgroup K_L).subtype)
          ((continuous_conjGalHom σ σtilde hσ).comp continuous_subtype_val) q α :=
        contCohomologyMap_congr hcomm2.symm _ _ q α
    _ = contCohomologyMap (Rtilde.decompositionSubgroup K_L).subtype continuous_subtype_val q
          (contCohomologyMap (conjGalHom σ σtilde hσ) (continuous_conjGalHom σ σtilde hσ) q α) :=
        h2.symm

/-- Canonical lift of `σ : Gal(K_L / K)` to `Gal(K_L^sep / K)`. -/
def canonicalLift {K K_L : Type*} [Field K] [Field K_L] [Algebra K K_L] [IsGalois K K_L]
    (σ : K_L ≃ₐ[K] K_L) : SeparableClosure K_L ≃ₐ[K] SeparableClosure K_L :=
  letI := normal_separableClosure_over_base K K_L
  σ.liftNormal (SeparableClosure K_L)

lemma canonicalLift_commutes {K K_L : Type*} [Field K] [Field K_L] [Algebra K K_L] [IsGalois K K_L]
    (σ : K_L ≃ₐ[K] K_L) (x : K_L) :
    canonicalLift σ (algebraMap K_L (SeparableClosure K_L) x) =
      algebraMap K_L (SeparableClosure K_L) (σ x) := by
  let _ := normal_separableClosure_over_base K K_L
  exact σ.liftNormal_commutes (SeparableClosure K_L) x

/-- Any two lifts of `σ : Gal(K_L / K)` to `Gal(K_L^sep / K)` induce the exact same map on
`H^q(K_L, A)` by inner-automorphism invariance. -/
lemma contCohomologyMap_conjGalHom_indep {K K_L : Type*}
    [Field K] [Field K_L] [Algebra K K_L]
    (A : Type*) [AddCommGroup A] (q : ℕ)
    (σ : K_L ≃ₐ[K] K_L)
    (σ₁ σ₂ : SeparableClosure K_L ≃ₐ[K] SeparableClosure K_L)
    (hσ₁ : ∀ x : K_L, σ₁ (algebraMap K_L (SeparableClosure K_L) x) =
      algebraMap K_L (SeparableClosure K_L) (σ x))
    (hσ₂ : ∀ x : K_L, σ₂ (algebraMap K_L (SeparableClosure K_L) x) =
      algebraMap K_L (SeparableClosure K_L) (σ x))
    (α : GaloisCohomology K_L A q) :
    contCohomologyMap (conjGalHom σ σ₁ hσ₁) (continuous_conjGalHom σ σ₁ hσ₁) q α =
      contCohomologyMap (conjGalHom σ σ₂ hσ₂) (continuous_conjGalHom σ σ₂ hσ₂) q α := by
  let n₀ : SeparableClosure K_L ≃ₐ[K_L] SeparableClosure K_L :=
    { toFun := fun x => σ₂.symm (σ₁ x)
      invFun := fun x => σ₁.symm (σ₂ x)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => by simp
      map_add' := fun x y => by simp
      commutes' := fun r => by
        rw [hσ₁ r, ← hσ₂ r, σ₂.symm_apply_apply] }
  let innerHom : (SeparableClosure K_L ≃ₐ[K_L] SeparableClosure K_L) →*
      (SeparableClosure K_L ≃ₐ[K_L] SeparableClosure K_L) :=
    { toFun := fun g => n₀⁻¹ * g * n₀
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by group }
  have hinner_cont : Continuous innerHom :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hcomp : conjGalHom σ σ₁ hσ₁ = innerHom.comp (conjGalHom σ σ₂ hσ₂) := by
    ext g x
    simp [conjGalHom, innerHom, n₀]
  rw [contCohomologyMap_congr hcomp _ (hinner_cont.comp (continuous_conjGalHom σ σ₂ hσ₂)),
    contCohomologyMap_comp (φ := conjGalHom σ σ₂ hσ₂) (hφ := continuous_conjGalHom σ σ₂ hσ₂)
      (ψ := innerHom) (hψ := hinner_cont),
    contCohomologyMap_conj_eq_id n₀ q innerHom (fun _ => rfl) hinner_cont]

/-- Existence of the canonical `DistribMulAction` of `Gal(L/k)` on `H^q_nr(K_L/L, A)`
for all `q : ℕ`. -/
lemma exists_canonicalGaloisAction (k L K K_L : Type*)
    [Field k] [Field L] [Algebra k L]
    [Field K] [Algebra k K]
    [Field K_L] [Algebra k K_L] [Algebra L K_L] [Algebra K K_L]
    [IsScalarTower k L K_L] [IsScalarTower k K K_L]
    [IsGalois K K_L]
    (A : Type*) [AddCommGroup A]
    (galEquiv : (K_L ≃ₐ[K] K_L) ≃* (L ≃ₐ[k] L))
    (hgalEquiv : ∀ (σ : K_L ≃ₐ[K] K_L) (l : L),
      σ (algebraMap L K_L l) = algebraMap L K_L (galEquiv σ l)) :
    ∃ act : ∀ q : ℕ, DistribMulAction (L ≃ₐ[k] L) (UnramifiedCohomology L K_L A q),
      IsCanonicalGaloisAction k L K K_L A galEquiv act := by
  let act (q : ℕ) : DistribMulAction (L ≃ₐ[k] L) (UnramifiedCohomology L K_L A q) :=
    { smul := fun τ α =>
        let σ := galEquiv.symm τ
        ⟨contCohomologyMap (conjGalHom σ (canonicalLift σ) (canonicalLift_commutes σ))
            (continuous_conjGalHom σ (canonicalLift σ) (canonicalLift_commutes σ)) q α.1,
          conjGalHom_preserves_unramified A q galEquiv hgalEquiv σ
            (canonicalLift σ) (canonicalLift_commutes σ) α.1 α.2⟩
      one_smul := fun α => by
        apply Subtype.ext
        have h1 : galEquiv.symm (1 : L ≃ₐ[k] L) = 1 := map_one _
        change contCohomologyMap
          (conjGalHom (galEquiv.symm 1) (canonicalLift (galEquiv.symm 1))
            (canonicalLift_commutes (galEquiv.symm 1))) _ q α.1 = α.1
        have hId : ∀ x : K_L, (AlgEquiv.refl : SeparableClosure K_L ≃ₐ[K] SeparableClosure K_L)
            (algebraMap K_L (SeparableClosure K_L) x) =
            algebraMap K_L (SeparableClosure K_L) ((galEquiv.symm 1) x) := by
          intro x; rw [h1]; rfl
        rw [contCohomologyMap_conjGalHom_indep A q (galEquiv.symm 1)
          (canonicalLift (galEquiv.symm 1)) AlgEquiv.refl _ hId]
        have hEqId : conjGalHom (galEquiv.symm 1) AlgEquiv.refl hId = MonoidHom.id _ := by
          ext g x; rfl
        rw [contCohomologyMap_congr hEqId _ continuous_id, contCohomologyMap_id]
      mul_smul := fun τ₁ τ₂ α => by
        apply Subtype.ext
        set σ₁ := galEquiv.symm τ₁
        set σ₂ := galEquiv.symm τ₂
        have hmul : galEquiv.symm (τ₁ * τ₂) = σ₁ * σ₂ := map_mul _ τ₁ τ₂
        change contCohomologyMap
          (conjGalHom (galEquiv.symm (τ₁ * τ₂))
            (canonicalLift (galEquiv.symm (τ₁ * τ₂)))
            (canonicalLift_commutes (galEquiv.symm (τ₁ * τ₂)))) _ q α.1 =
          contCohomologyMap (conjGalHom σ₁ (canonicalLift σ₁) (canonicalLift_commutes σ₁)) _ q
            (contCohomologyMap (conjGalHom σ₂ (canonicalLift σ₂) (canonicalLift_commutes σ₂)) _ q
              α.1)
        let σ₁₂ := (canonicalLift σ₁) * (canonicalLift σ₂)
        have hσ₁₂ : ∀ x : K_L, σ₁₂ (algebraMap K_L (SeparableClosure K_L) x) =
            algebraMap K_L (SeparableClosure K_L) ((galEquiv.symm (τ₁ * τ₂)) x) := by
          intro x
          rw [hmul]
          change canonicalLift σ₁ (canonicalLift σ₂ (algebraMap K_L _ x)) =
            algebraMap K_L _ (σ₁ (σ₂ x))
          rw [canonicalLift_commutes σ₂, canonicalLift_commutes σ₁]
        rw [contCohomologyMap_conjGalHom_indep A q (galEquiv.symm (τ₁ * τ₂))
          (canonicalLift (galEquiv.symm (τ₁ * τ₂))) σ₁₂ _ hσ₁₂]
        have hcomp : conjGalHom (galEquiv.symm (τ₁ * τ₂)) σ₁₂ hσ₁₂ =
            (conjGalHom σ₂ (canonicalLift σ₂) (canonicalLift_commutes σ₂)).comp
              (conjGalHom σ₁ (canonicalLift σ₁) (canonicalLift_commutes σ₁)) := by
          ext g x
          rfl
        rw [contCohomologyMap_congr hcomp _
          ((continuous_conjGalHom σ₂ (canonicalLift σ₂) (canonicalLift_commutes σ₂)).comp
            (continuous_conjGalHom σ₁ (canonicalLift σ₁) (canonicalLift_commutes σ₁))),
          contCohomologyMap_comp
            (φ := conjGalHom σ₁ (canonicalLift σ₁) (canonicalLift_commutes σ₁))
            (hφ := continuous_conjGalHom σ₁ (canonicalLift σ₁) (canonicalLift_commutes σ₁))
            (ψ := conjGalHom σ₂ (canonicalLift σ₂) (canonicalLift_commutes σ₂))
            (hψ := continuous_conjGalHom σ₂ (canonicalLift σ₂) (canonicalLift_commutes σ₂))]
      smul_zero := fun τ => by
        apply Subtype.ext
        exact map_zero _
      smul_add := fun τ α β => by
        apply Subtype.ext
        exact map_add _ α.1 β.1 }
  refine ⟨act, ?_⟩
  intro q σ σtilde hσ conjHom hconj hcont α
  change contCohomologyMap
    (conjGalHom (galEquiv.symm (galEquiv σ))
      (canonicalLift (galEquiv.symm (galEquiv σ)))
      (canonicalLift_commutes (galEquiv.symm (galEquiv σ)))) _ q α.1 =
    contCohomologyMap conjHom hcont q α.1
  have hsym : galEquiv.symm (galEquiv σ) = σ := MulEquiv.symm_apply_apply galEquiv σ
  have hσ' : ∀ x : K_L, σtilde (algebraMap K_L (SeparableClosure K_L) x) =
      algebraMap K_L (SeparableClosure K_L) ((galEquiv.symm (galEquiv σ)) x) := by
    intro x; rw [hsym]; exact hσ x
  rw [contCohomologyMap_conjGalHom_indep A q (galEquiv.symm (galEquiv σ))
    (canonicalLift (galEquiv.symm (galEquiv σ))) σtilde _ hσ']
  have hEq : conjGalHom (galEquiv.symm (galEquiv σ)) σtilde hσ' = conjHom := by
    ext g x
    exact congrArg Subtype.val (hconj g x).symm
  exact contCohomologyMap_congr hEq _ hcont q α.1

/-! ### Module 3: The Smooth Anisotropic Conic Function Field `ℝ(C)` over `ℝ` -/

lemma isGalois_real_complex : IsGalois ℝ ℂ := by
  have hNorm : Normal ℝ ℂ :=
    { toIsAlgebraic := Algebra.IsAlgebraic.of_finite ℝ ℂ
      splits' := fun x => IsAlgClosed.splits _ }
  exact { to_isSeparable := inferInstance, to_normal := hNorm }

/-- Ring homomorphism `ℂ[X] →+* RatFunc ℂ` sending `c ↦ conj c` and `X ↦ -X⁻¹`. -/
def sigmaPoly : Polynomial ℂ →+* RatFunc ℂ :=
  Polynomial.eval₂RingHom (RatFunc.C.comp (starRingEnd ℂ)) (-(RatFunc.X : RatFunc ℂ)⁻¹)

lemma sigmaPoly_ne_zero (p : Polynomial ℂ) (hp : p ≠ 0) : sigmaPoly p ≠ 0 := by
  intro h0
  set d := p.natDegree
  let q : Polynomial ℂ :=
    Finset.sum (Finset.range (d + 1)) fun i =>
      Polynomial.C (starRingEnd ℂ (p.coeff i) * (-1 : ℂ) ^ i) * Polynomial.X ^ (d - i)
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hmul : (RatFunc.X : RatFunc ℂ) ^ d * sigmaPoly p =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q := by
    unfold sigmaPoly
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    simp only [q, map_sum, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      RingHom.comp_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (RatFunc.X : RatFunc ℂ) ^ d * (-(RatFunc.X : RatFunc ℂ)⁻¹) ^ i =
        RatFunc.C ((-1 : ℂ) ^ i) * (RatFunc.X : RatFunc ℂ) ^ (d - i) := by
      have hneg : (-(RatFunc.X : RatFunc ℂ)⁻¹) ^ i =
          (-1 : RatFunc ℂ) ^ i * ((RatFunc.X : RatFunc ℂ) ^ i)⁻¹ := by
        rw [show (-(RatFunc.X : RatFunc ℂ)⁻¹) = (-1 : RatFunc ℂ) * (RatFunc.X)⁻¹ by ring,
          mul_pow, inv_pow]
      rw [hneg]
      have hcast : (-1 : RatFunc ℂ) ^ i = RatFunc.C ((-1 : ℂ) ^ i) := by
        rw [map_pow, map_neg, map_one]
      rw [hcast]
      have hXd : (RatFunc.X : RatFunc ℂ) ^ d =
          (RatFunc.X : RatFunc ℂ) ^ (d - i) * (RatFunc.X : RatFunc ℂ) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hid]
      rw [hXd]
      have hXi : (RatFunc.X : RatFunc ℂ) ^ i ≠ 0 := pow_ne_zero i hX
      field_simp [hXi]
    calc
      (RatFunc.X : RatFunc ℂ) ^ d *
          (RatFunc.C (starRingEnd ℂ (p.coeff i)) * (-(RatFunc.X : RatFunc ℂ)⁻¹) ^ i)
        = RatFunc.C (starRingEnd ℂ (p.coeff i)) *
            ((RatFunc.X : RatFunc ℂ) ^ d * (-(RatFunc.X : RatFunc ℂ)⁻¹) ^ i) := by ring
      _ = RatFunc.C (starRingEnd ℂ (p.coeff i)) *
            (RatFunc.C ((-1 : ℂ) ^ i) * (RatFunc.X : RatFunc ℂ) ^ (d - i)) := by rw [hpow]
      _ = RatFunc.C (starRingEnd ℂ (p.coeff i)) * RatFunc.C (-1 : ℂ) ^ i *
            (RatFunc.X : RatFunc ℂ) ^ (d - i) := by rw [map_pow]; ring
  rw [h0, mul_zero] at hmul
  have hq0 : q = 0 := RatFunc.algebraMap_injective ℂ (by simpa using hmul.symm)
  have heval0 : q.eval 0 = 0 := by rw [hq0, Polynomial.eval_zero]
  have heval : q.eval 0 = starRingEnd ℂ (p.coeff d) * (-1 : ℂ) ^ d := by
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_eq_single d]
    · simp
    · intro i hi hne
      have hid : i < d := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        omega
      have hpos : d - i ≠ 0 := by omega
      simp [zero_pow hpos]
    · intro hd
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
  rw [heval] at heval0
  have hlead : p.coeff d ≠ 0 := by
    simpa [d] using Polynomial.leadingCoeff_ne_zero.mpr hp
  have hstar : starRingEnd ℂ (p.coeff d) ≠ 0 := by
    intro hs
    apply hlead
    have := congrArg (starRingEnd ℂ) hs
    simpa using this
  have hpow1 : (-1 : ℂ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  exact mul_ne_zero hstar hpow1 heval0

/-- Ring endomorphism `RatFunc ℂ →+* RatFunc ℂ` sending `c ↦ conj c` and `X ↦ -X⁻¹`. -/
def sigmaRingHom : RatFunc ℂ →+* RatFunc ℂ :=
  RatFunc.liftRingHom sigmaPoly fun p hp =>
    mem_nonZeroDivisors_of_ne_zero (sigmaPoly_ne_zero p (nonZeroDivisors.ne_zero hp))

lemma sigmaRingHom_algebraMap (p : Polynomial ℂ) :
    sigmaRingHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) = sigmaPoly p :=
  RatFunc.liftRingHom_algebraMap _ _ p

lemma sigmaRingHom_C (c : ℂ) :
    sigmaRingHom (RatFunc.C c) = RatFunc.C (starRingEnd ℂ c) := by
  rw [← RatFunc.algebraMap_C, sigmaRingHom_algebraMap]
  simp [sigmaPoly]

lemma sigmaRingHom_X :
    sigmaRingHom (RatFunc.X : RatFunc ℂ) = -(RatFunc.X : RatFunc ℂ)⁻¹ := by
  rw [← RatFunc.algebraMap_X, sigmaRingHom_algebraMap]
  simp [sigmaPoly]

lemma sigmaRingHom_invol (z : RatFunc ℂ) : sigmaRingHom (sigmaRingHom z) = z := by
  have hpoly : (sigmaRingHom.comp sigmaRingHom).comp (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) := by
    apply Polynomial.ringHom_ext'
    · ext c
      simp [RingHom.comp_apply, RatFunc.algebraMap_C, sigmaRingHom_C]
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X, sigmaRingHom_X, map_neg, map_inv₀]
      have hX0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
      field_simp [hX0]
  rw [← RatFunc.num_div_denom z, map_div₀, map_div₀]
  have h1 := RingHom.congr_fun hpoly z.num
  have h2 := RingHom.congr_fun hpoly z.denom
  simp only [RingHom.comp_apply] at h1 h2
  rw [h1, h2]

/-- The `ℝ`-algebra involution `σ : ℂ(u) ≃ₐ[ℝ] ℂ(u)` sending `c ↦ conj c` and `u ↦ -u⁻¹`. -/
def sigmaConic : RatFunc ℂ ≃ₐ[ℝ] RatFunc ℂ where
  toFun := sigmaRingHom
  invFun := sigmaRingHom
  left_inv := sigmaRingHom_invol
  right_inv := sigmaRingHom_invol
  map_mul' := sigmaRingHom.map_mul
  map_add' := sigmaRingHom.map_add
  commutes' r := by
    change sigmaRingHom (RatFunc.C (r : ℂ)) = RatFunc.C (r : ℂ)
    rw [sigmaRingHom_C, Complex.conj_ofReal]

lemma sigmaConic_C (c : ℂ) : sigmaConic (RatFunc.C c) = RatFunc.C (starRingEnd ℂ c) :=
  sigmaRingHom_C c

lemma sigmaConic_X : sigmaConic (RatFunc.X : RatFunc ℂ) = -(RatFunc.X : RatFunc ℂ)⁻¹ :=
  sigmaRingHom_X

lemma sigmaConic_sq (z : RatFunc ℂ) : sigmaConic (sigmaConic z) = z :=
  sigmaRingHom_invol z

/-- The function field `K = ℝ(C) ⊂ ℂ(u)` of the smooth anisotropic conic `x² + y² + 1 = 0`,
defined as the fixed field of the involution `sigmaConic`. -/
def ConicK : IntermediateField ℝ (RatFunc ℂ) where
  carrier := { z : RatFunc ℂ | sigmaConic z = z }
  mul_mem' ha hb := by
    show sigmaConic (_ * _) = _
    rw [map_mul, ha, hb]
  one_mem' := map_one sigmaConic
  add_mem' ha hb := by
    show sigmaConic (_ + _) = _
    rw [map_add, ha, hb]
  zero_mem' := map_zero sigmaConic
  algebraMap_mem' r := sigmaConic.commutes r
  inv_mem' := fun {a} ha => by
    show sigmaConic a⁻¹ = a⁻¹
    rw [map_inv₀, ha]

lemma mem_ConicK_iff (z : RatFunc ℂ) : z ∈ ConicK ↔ sigmaConic z = z := Iff.rfl

/-- Real part `(z + σ(z)) / 2 ∈ ConicK` of any `z ∈ ℂ(u)`. -/
def conicRe (z : RatFunc ℂ) : ConicK :=
  ⟨(z + sigmaConic z) / 2, by
    rw [mem_ConicK_iff, map_div₀, map_add, sigmaConic_sq, map_ofNat, add_comm]⟩

/-- Imaginary part `(z - σ(z)) / (2 i) ∈ ConicK` of any `z ∈ ℂ(u)`. -/
def conicIm (z : RatFunc ℂ) : ConicK :=
  ⟨(z - sigmaConic z) / (2 * RatFunc.C Complex.I), by
    rw [mem_ConicK_iff, map_div₀, map_sub, sigmaConic_sq, map_mul, map_ofNat, sigmaConic_C]
    have hI : starRingEnd ℂ Complex.I = -Complex.I := Complex.conj_I
    rw [hI, map_neg]
    have hI0 : (RatFunc.C Complex.I : RatFunc ℂ) ≠ 0 := by
      intro h
      exact Complex.I_ne_zero (RatFunc.C_injective (h.trans (map_zero RatFunc.C).symm))
    field_simp [hI0]
    ring⟩

lemma conic_decomp (z : RatFunc ℂ) :
    (conicRe z : RatFunc ℂ) + RatFunc.C Complex.I * (conicIm z : RatFunc ℂ) = z := by
  change (z + sigmaConic z) / 2 +
    RatFunc.C Complex.I * ((z - sigmaConic z) / (2 * RatFunc.C Complex.I)) = z
  have hI0 : (RatFunc.C Complex.I : RatFunc ℂ) ≠ 0 := by
    intro h
    exact Complex.I_ne_zero (RatFunc.C_injective (h.trans (map_zero RatFunc.C).symm))
  field_simp [hI0]
  ring

lemma conic_I_not_mem : (RatFunc.C Complex.I : RatFunc ℂ) ∉ ConicK := by
  rw [mem_ConicK_iff, sigmaConic_C, Complex.conj_I]
  intro h
  have h2 : (2 : ℂ) * Complex.I = 0 := by
    have hc := RatFunc.C_injective h
    calc (2 : ℂ) * Complex.I = Complex.I - (-Complex.I) := by ring
      _ = 0 := sub_eq_zero.mpr hc.symm
  exact (mul_ne_zero (by norm_num) Complex.I_ne_zero) h2

lemma conic_decomp_unique (a b : ConicK)
    (h : (a : RatFunc ℂ) + RatFunc.C Complex.I * (b : RatFunc ℂ) = 0) :
    a = 0 ∧ b = 0 := by
  have hs := congrArg sigmaConic h
  rw [map_add, map_mul, map_zero, sigmaConic_C, Complex.conj_I, map_neg,
    a.2, b.2] at hs
  have ha2 : (2 : RatFunc ℂ) * (a : RatFunc ℂ) = 0 := by
    calc (2 : RatFunc ℂ) * (a : RatFunc ℂ)
        = ((a : RatFunc ℂ) + RatFunc.C Complex.I * (b : RatFunc ℂ)) +
          ((a : RatFunc ℂ) + -RatFunc.C Complex.I * (b : RatFunc ℂ)) := by ring
      _ = 0 + 0 := by rw [h, hs]
      _ = 0 := add_zero 0
  have ha0 : (a : RatFunc ℂ) = 0 :=
    (mul_eq_zero.mp ha2).resolve_left (by norm_num)
  have hb0 : (b : RatFunc ℂ) = 0 := by
    rw [ha0, zero_add] at h
    have hI0 : (RatFunc.C Complex.I : RatFunc ℂ) ≠ 0 := by
      intro hc
      exact Complex.I_ne_zero (RatFunc.C_injective (hc.trans (map_zero RatFunc.C).symm))
    exact (mul_eq_zero.mp h).resolve_left hI0
  exact ⟨Subtype.ext ha0, Subtype.ext hb0⟩

lemma finiteDimensional_conicK : FiniteDimensional ConicK (RatFunc ℂ) := by
  refine Module.Finite.of_fg_top ⟨{1, RatFunc.C Complex.I}, ?_⟩
  rw [eq_top_iff]
  intro z _
  rw [← conic_decomp z]
  have h1 : (conicRe z : RatFunc ℂ) = conicRe z • (1 : RatFunc ℂ) := by
    change (conicRe z : RatFunc ℂ) = (conicRe z : RatFunc ℂ) * 1
    rw [mul_one]
  have h2 : RatFunc.C Complex.I * (conicIm z : RatFunc ℂ) =
      conicIm z • (RatFunc.C Complex.I : RatFunc ℂ) := by
    change RatFunc.C Complex.I * (conicIm z : RatFunc ℂ) =
      (conicIm z : RatFunc ℂ) * RatFunc.C Complex.I
    rw [mul_comm]
  rw [h1, h2]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

lemma isGalois_conicK : IsGalois ConicK (RatFunc ℂ) := by
  have _ : FiniteDimensional ConicK (RatFunc ℂ) := finiteDimensional_conicK
  have hNorm : Normal ConicK (RatFunc ℂ) :=
    { toIsAlgebraic := Algebra.IsAlgebraic.of_finite ConicK (RatFunc ℂ)
      splits' := fun z => by
        let s : ConicK := ⟨z + sigmaConic z, by
          rw [mem_ConicK_iff, map_add, sigmaConic_sq, add_comm]⟩
        let p : ConicK := ⟨z * sigmaConic z, by
          rw [mem_ConicK_iff, map_mul, sigmaConic_sq, mul_comm]⟩
        let f : Polynomial ConicK :=
          Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p
        have hf_map : Polynomial.map (algebraMap ConicK (RatFunc ℂ)) f =
            (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (sigmaConic z)) := by
          simp only [f, s, p, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
          change Polynomial.X ^ 2 - Polynomial.C (z + sigmaConic z) * Polynomial.X +
              Polynomial.C (z * sigmaConic z) = _
          simp only [map_add, map_mul]
          ring
        have hf_eval : Polynomial.aeval z f = 0 := by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map, hf_map]
          simp
        have hf_ne : f ≠ 0 := by
          intro hf0
          have h1 : (Polynomial.map (algebraMap ConicK (RatFunc ℂ)) f).natDegree = 2 := by
            rw [hf_map, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z)
              (Polynomial.X_sub_C_ne_zero (sigmaConic z)),
              Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
          rw [hf0, Polynomial.map_zero, Polynomial.natDegree_zero] at h1
          omega
        have hdvd : Polynomial.map (algebraMap ConicK (RatFunc ℂ)) (minpoly ConicK z) ∣
            Polynomial.map (algebraMap ConicK (RatFunc ℂ)) f :=
          Polynomial.map_dvd (algebraMap ConicK (RatFunc ℂ)) (minpoly.dvd ConicK z hf_eval)
        have hf_splits : (Polynomial.map (algebraMap ConicK (RatFunc ℂ)) f).Splits := by
          rw [hf_map]
          exact (Polynomial.Splits.X_sub_C z).mul (Polynomial.Splits.X_sub_C (sigmaConic z))
        have hf_map_ne : Polynomial.map (algebraMap ConicK (RatFunc ℂ)) f ≠ 0 := by
          rw [hf_map]
          exact mul_ne_zero (Polynomial.X_sub_C_ne_zero z)
            (Polynomial.X_sub_C_ne_zero (sigmaConic z))
        exact hf_splits.of_dvd hf_map_ne hdvd }
  exact { to_isSeparable := inferInstance, to_normal := hNorm }

/-- `sigmaConic` upgraded to a `ConicK`-algebra automorphism of `RatFunc ℂ`. -/
def sigmaConicK : RatFunc ℂ ≃ₐ[ConicK] RatFunc ℂ where
  toFun := sigmaConic
  invFun := sigmaConic
  left_inv := sigmaConic_sq
  right_inv := sigmaConic_sq
  map_mul' := sigmaConic.map_mul
  map_add' := sigmaConic.map_add
  commutes' x := x.2

lemma conicK_algEquiv_cases (g : RatFunc ℂ ≃ₐ[ConicK] RatFunc ℂ) :
    g = 1 ∨ g = sigmaConicK := by
  have hsq : (g (RatFunc.C Complex.I)) ^ 2 = -1 := by
    rw [← map_pow]
    have hI2 : (RatFunc.C Complex.I : RatFunc ℂ) ^ 2 = algebraMap ConicK (RatFunc ℂ) (-1) := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one, map_neg, map_one]
    rw [hI2, g.commutes, map_neg, map_one]
  have hfac : (g (RatFunc.C Complex.I) - RatFunc.C Complex.I) *
      (g (RatFunc.C Complex.I) + RatFunc.C Complex.I) = 0 := by
    have hI2 : (RatFunc.C Complex.I : RatFunc ℂ) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    calc (g (RatFunc.C Complex.I) - RatFunc.C Complex.I) *
          (g (RatFunc.C Complex.I) + RatFunc.C Complex.I)
        = (g (RatFunc.C Complex.I)) ^ 2 - (RatFunc.C Complex.I) ^ 2 := by ring
      _ = -1 - (-1) := by rw [hsq, hI2]
      _ = 0 := sub_self _
  have hcomm : ∀ a : ConicK, g (a : RatFunc ℂ) = (a : RatFunc ℂ) := g.commutes
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left
    ext z
    rw [← conic_decomp z, map_add, map_mul, hcomm, hcomm, sub_eq_zero.mp h1]
    rfl
  · right
    ext z
    rw [← conic_decomp z, map_add, map_mul, hcomm, hcomm,
      eq_neg_of_add_eq_zero_left h2]
    change (conicRe z : RatFunc ℂ) + -RatFunc.C Complex.I * (conicIm z : RatFunc ℂ) =
      sigmaConic ((conicRe z : RatFunc ℂ) + RatFunc.C Complex.I * (conicIm z : RatFunc ℂ))
    rw [map_add, map_mul, sigmaConic_C, Complex.conj_I, map_neg, (conicRe z).2, (conicIm z).2]

lemma sigmaConicK_ne_one : sigmaConicK ≠ 1 := by
  intro h
  have hI := congrArg (fun f : RatFunc ℂ ≃ₐ[ConicK] RatFunc ℂ => f (RatFunc.C Complex.I)) h
  exact conic_I_not_mem hI

lemma conjAe_ne_one : Complex.conjAe ≠ 1 := by
  intro h
  have hI := congrArg (fun f : ℂ ≃ₐ[ℝ] ℂ => f Complex.I) h
  simp only [Complex.conjAe_coe, Complex.conj_I, AlgEquiv.one_apply] at hI
  have h2 : (2 : ℂ) * Complex.I = 0 := by
    calc (2 : ℂ) * Complex.I = Complex.I - (-Complex.I) := by ring
      _ = 0 := sub_eq_zero.mpr hI.symm
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero h2

lemma complex_algEquiv_cases (g : ℂ ≃ₐ[ℝ] ℂ) :
    g = 1 ∨ g = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj g.toAlgHom with h | h
  · left; exact AlgEquiv.coe_toAlgHom_injective h
  · right; exact AlgEquiv.coe_toAlgHom_injective h

/-- Restriction isomorphism `Gal(ℂ(u) / ℝ(C)) ≃* Gal(ℂ / ℝ)`. -/
def galEquivConic : (RatFunc ℂ ≃ₐ[ConicK] RatFunc ℂ) ≃* (ℂ ≃ₐ[ℝ] ℂ) where
  toFun g := if g = 1 then 1 else Complex.conjAe
  invFun h := if h = 1 then 1 else sigmaConicK
  left_inv g := by
    rcases conicK_algEquiv_cases g with rfl | rfl
    · simp
    · simp [sigmaConicK_ne_one, conjAe_ne_one]
  right_inv h := by
    rcases complex_algEquiv_cases h with rfl | rfl
    · simp
    · simp [conjAe_ne_one, sigmaConicK_ne_one]
  map_mul' g₁ g₂ := by
    have hsq1 : sigmaConicK * sigmaConicK = 1 := by
      ext z; exact sigmaConic_sq z
    have hsq2 : Complex.conjAe * Complex.conjAe = 1 := by
      ext c; exact Complex.conj_conj c
    rcases conicK_algEquiv_cases g₁ with rfl | rfl <;>
      rcases conicK_algEquiv_cases g₂ with rfl | rfl <;>
      simp [sigmaConicK_ne_one, hsq1, hsq2]

lemma galEquivConic_spec (g : RatFunc ℂ ≃ₐ[ConicK] RatFunc ℂ) (c : ℂ) :
    g (algebraMap ℂ (RatFunc ℂ) c) = algebraMap ℂ (RatFunc ℂ) (galEquivConic g c) := by
  rcases conicK_algEquiv_cases g with rfl | rfl
  · simp [galEquivConic]
  · simp only [galEquivConic, MulEquiv.coe_mk, Equiv.coe_fn_mk, sigmaConicK_ne_one, ↓reduceIte,
      Complex.conjAe_coe]
    exact sigmaConic_C c

/-- Tensor-product base-change isomorphism `ℂ ⊗[ℝ] ConicK ≃ₐ[ℝ] RatFunc ℂ`. -/
def eTensorConic : (ℂ ⊗[ℝ] ConicK) ≃ₐ[ℝ] RatFunc ℂ :=
  let fwd : (ℂ ⊗[ℝ] ConicK) →ₐ[ℝ] RatFunc ℂ :=
    Algebra.TensorProduct.lift
      { toRingHom := RatFunc.C
        commutes' := fun _ => rfl }
      ConicK.val
      (fun _ _ => mul_comm _ _)
  let bwd : RatFunc ℂ → ℂ ⊗[ℝ] ConicK := fun z =>
    (1 : ℂ) ⊗ₜ[ℝ] conicRe z + Complex.I ⊗ₜ[ℝ] conicIm z
  have hleft : ∀ t : ℂ ⊗[ℝ] ConicK, bwd (fwd t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero, bwd]
      have h1 : conicRe 0 = 0 := Subtype.ext (by simp [conicRe])
      have h2 : conicIm 0 = 0 := Subtype.ext (by simp [conicIm])
      rw [h1, h2, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
    | tmul c x =>
      have hfwd : fwd (c ⊗ₜ[ℝ] x) = RatFunc.C c * (x : RatFunc ℂ) := by
        simp [fwd]
        rfl
      rw [hfwd]
      have hre : conicRe (RatFunc.C c * (x : RatFunc ℂ)) = algebraMap ℝ ConicK c.re * x := by
        apply Subtype.ext
        change (RatFunc.C c * (x : RatFunc ℂ) + sigmaConic (RatFunc.C c * (x : RatFunc ℂ))) / 2 =
          RatFunc.C (c.re : ℂ) * (x : RatFunc ℂ)
        rw [map_mul, sigmaConic_C, x.2]
        have hcc : c + starRingEnd ℂ c = 2 * (c.re : ℂ) := by
          simpa [mul_comm] using Complex.add_conj c
        have hCc : RatFunc.C c + RatFunc.C (starRingEnd ℂ c) =
            2 * RatFunc.C (c.re : ℂ) := by
          rw [← map_add, hcc, map_mul, map_ofNat]
        calc (RatFunc.C c * (x : RatFunc ℂ) + RatFunc.C (starRingEnd ℂ c) * (x : RatFunc ℂ)) / 2
            = ((RatFunc.C c + RatFunc.C (starRingEnd ℂ c)) * (x : RatFunc ℂ)) / 2 := by ring
          _ = (2 * RatFunc.C (c.re : ℂ) * (x : RatFunc ℂ)) / 2 := by rw [hCc]
          _ = RatFunc.C (c.re : ℂ) * (x : RatFunc ℂ) := by ring
      have him : conicIm (RatFunc.C c * (x : RatFunc ℂ)) = algebraMap ℝ ConicK c.im * x := by
        apply Subtype.ext
        change (RatFunc.C c * (x : RatFunc ℂ) - sigmaConic (RatFunc.C c * (x : RatFunc ℂ))) /
            (2 * RatFunc.C Complex.I) = RatFunc.C (c.im : ℂ) * (x : RatFunc ℂ)
        rw [map_mul, sigmaConic_C, x.2]
        have hcc : c - starRingEnd ℂ c = 2 * Complex.I * (c.im : ℂ) := by
          apply Complex.ext <;> simp
          ring
        have hCc : RatFunc.C c - RatFunc.C (starRingEnd ℂ c) =
            2 * RatFunc.C Complex.I * RatFunc.C (c.im : ℂ) := by
          rw [← map_sub, hcc, map_mul, map_mul, map_ofNat]
        have hI0 : (RatFunc.C Complex.I : RatFunc ℂ) ≠ 0 := by
          intro hc
          exact Complex.I_ne_zero (RatFunc.C_injective (hc.trans (map_zero RatFunc.C).symm))
        calc (RatFunc.C c * (x : RatFunc ℂ) - RatFunc.C (starRingEnd ℂ c) * (x : RatFunc ℂ)) /
              (2 * RatFunc.C Complex.I)
            = ((RatFunc.C c - RatFunc.C (starRingEnd ℂ c)) * (x : RatFunc ℂ)) /
              (2 * RatFunc.C Complex.I) := by ring
          _ = (2 * RatFunc.C Complex.I * RatFunc.C (c.im : ℂ) * (x : RatFunc ℂ)) /
              (2 * RatFunc.C Complex.I) := by rw [hCc]
          _ = RatFunc.C (c.im : ℂ) * (x : RatFunc ℂ) := by field_simp [hI0]
      simp only [bwd, hre, him]
      have h1 : (1 : ℂ) ⊗ₜ[ℝ] (algebraMap ℝ ConicK c.re * x) = (c.re : ℂ) ⊗ₜ[ℝ] x := by
        rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Complex.real_smul, mul_one]
      have h2 : Complex.I ⊗ₜ[ℝ] (algebraMap ℝ ConicK c.im * x) =
          ((c.im : ℂ) * Complex.I) ⊗ₜ[ℝ] x := by
        rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Complex.real_smul]
      rw [h1, h2, ← TensorProduct.add_tmul, Complex.re_add_im c]
    | add t₁ t₂ ht₁ ht₂ =>
      have hre_add : conicRe (fwd (t₁ + t₂)) = conicRe (fwd t₁) + conicRe (fwd t₂) := by
        apply Subtype.ext
        change (fwd (t₁ + t₂) + sigmaConic (fwd (t₁ + t₂))) / 2 =
          (fwd t₁ + sigmaConic (fwd t₁)) / 2 + (fwd t₂ + sigmaConic (fwd t₂)) / 2
        rw [map_add, map_add]
        ring
      have him_add : conicIm (fwd (t₁ + t₂)) = conicIm (fwd t₁) + conicIm (fwd t₂) := by
        apply Subtype.ext
        change (fwd (t₁ + t₂) - sigmaConic (fwd (t₁ + t₂))) / (2 * RatFunc.C Complex.I) =
          (fwd t₁ - sigmaConic (fwd t₁)) / (2 * RatFunc.C Complex.I) +
          (fwd t₂ - sigmaConic (fwd t₂)) / (2 * RatFunc.C Complex.I)
        rw [map_add, map_add]
        ring
      simp only [bwd, hre_add, him_add, TensorProduct.tmul_add]
      calc (1 : ℂ) ⊗ₜ[ℝ] conicRe (fwd t₁) + (1 : ℂ) ⊗ₜ[ℝ] conicRe (fwd t₂) +
            (Complex.I ⊗ₜ[ℝ] conicIm (fwd t₁) + Complex.I ⊗ₜ[ℝ] conicIm (fwd t₂))
          = bwd (fwd t₁) + bwd (fwd t₂) := by dsimp only [bwd]; abel
        _ = t₁ + t₂ := by rw [ht₁, ht₂]
  have hright : ∀ z : RatFunc ℂ, fwd (bwd z) = z := by
    intro z
    simp only [bwd, map_add]
    change RatFunc.C 1 * (conicRe z : RatFunc ℂ) +
      RatFunc.C Complex.I * (conicIm z : RatFunc ℂ) = z
    rw [map_one, one_mul]
    exact conic_decomp z
  AlgEquiv.ofAlgHom fwd
    { toFun := bwd
      map_one' := by
        have h := hleft 1
        simpa [map_one] using h
      map_mul' := fun x y => by
        apply Function.LeftInverse.injective hleft
        rw [hright, map_mul, hright, hright]
      map_zero' := by
        have h := hleft 0
        simpa [map_zero] using h
      map_add' := fun x y => by
        apply Function.LeftInverse.injective hleft
        rw [hright, map_add, hright, hright]
      commutes' := fun r => by
        apply Function.LeftInverse.injective hleft
        rw [hright, AlgHom.commutes] }
    (AlgHom.ext hright)
    (AlgHom.ext hleft)

lemma eTensorConic_L (c : ℂ) :
    eTensorConic (c ⊗ₜ[ℝ] 1) = algebraMap ℂ (RatFunc ℂ) c := by
  change RatFunc.C c * (1 : RatFunc ℂ) = RatFunc.C c
  rw [mul_one]

lemma eTensorConic_K (x : ConicK) :
    eTensorConic (1 ⊗ₜ[ℝ] x) = algebraMap ConicK (RatFunc ℂ) x := by
  change RatFunc.C 1 * (x : RatFunc ℂ) = (x : RatFunc ℂ)
  rw [map_one, one_mul]

/-- Finite generation of `ConicK = ℝ(x, y)` over `ℝ`, with
`x = (u - u⁻¹)/2`, `y = (u + u⁻¹)/(2i)`. -/
lemma conicK_fg : ∃ S : Finset ConicK, IntermediateField.adjoin ℝ (S : Set ConicK) = ⊤ := by
  let x₀ : ConicK := conicRe RatFunc.X
  let y₀ : ConicK := conicIm RatFunc.X
  refine ⟨{x₀, y₀}, ?_⟩
  set E₀ : IntermediateField ℝ ConicK :=
    IntermediateField.adjoin ℝ (({x₀, y₀} : Finset ConicK) : Set ConicK)
  have hx₀ : x₀ ∈ E₀ := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hy₀ : y₀ ∈ E₀ := IntermediateField.subset_adjoin ℝ _ (by simp)
  let M : Subfield (RatFunc ℂ) :=
    { carrier := { z : RatFunc ℂ | ∃ a b : ConicK, a ∈ E₀ ∧ b ∈ E₀ ∧
        z = (a : RatFunc ℂ) + RatFunc.C Complex.I * (b : RatFunc ℂ) }
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂,
          E₀.sub_mem (E₀.mul_mem ha₁ ha₂) (E₀.mul_mem hb₁ hb₂),
          E₀.add_mem (E₀.mul_mem ha₁ hb₂) (E₀.mul_mem hb₁ ha₂), ?_⟩
        have hI2 : (RatFunc.C Complex.I : RatFunc ℂ) ^ 2 = -1 := by
          rw [← map_pow, Complex.I_sq, map_neg, map_one]
        change _ = ((a₁ : RatFunc ℂ) * a₂ - b₁ * b₂) +
          RatFunc.C Complex.I * ((a₁ : RatFunc ℂ) * b₂ + b₁ * a₂)
        linear_combination (b₁ : RatFunc ℂ) * (b₂ : RatFunc ℂ) * hI2
      one_mem' := ⟨1, 0, E₀.one_mem, E₀.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
        refine ⟨a₁ + a₂, b₁ + b₂, E₀.add_mem ha₁ ha₂, E₀.add_mem hb₁ hb₂, ?_⟩
        change _ = ((a₁ : RatFunc ℂ) + a₂) + RatFunc.C Complex.I * ((b₁ : RatFunc ℂ) + b₂)
        ring
      zero_mem' := ⟨0, 0, E₀.zero_mem, E₀.zero_mem, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, b, ha, hb, rfl⟩
        refine ⟨-a, -b, E₀.neg_mem ha, E₀.neg_mem hb, ?_⟩
        change _ = -(a : RatFunc ℂ) + RatFunc.C Complex.I * (-(b : RatFunc ℂ))
        ring
      inv_mem' := by
        rintro z ⟨a, b, ha, hb, rfl⟩
        by_cases hz : (a : RatFunc ℂ) + RatFunc.C Complex.I * (b : RatFunc ℂ) = 0
        · rw [hz, inv_zero]
          exact ⟨0, 0, E₀.zero_mem, E₀.zero_mem, by simp⟩
        · have hnorm : (a ^ 2 + b ^ 2 : ConicK) ≠ 0 := by
            intro h0
            have h0' : (a : RatFunc ℂ) ^ 2 + (b : RatFunc ℂ) ^ 2 = 0 :=
              congrArg Subtype.val h0
            have hI2 : (RatFunc.C Complex.I : RatFunc ℂ) ^ 2 = -1 := by
              rw [← map_pow, Complex.I_sq, map_neg, map_one]
            have hprod : ((a : RatFunc ℂ) + RatFunc.C Complex.I * (b : RatFunc ℂ)) *
                ((a : RatFunc ℂ) - RatFunc.C Complex.I * (b : RatFunc ℂ)) = 0 := by
              linear_combination h0' - (b : RatFunc ℂ) ^ 2 * hI2
            have hconj0 := (mul_eq_zero.mp hprod).resolve_left hz
            have hsig : sigmaConic ((a : RatFunc ℂ) + RatFunc.C Complex.I * (b : RatFunc ℂ)) =
                (a : RatFunc ℂ) - RatFunc.C Complex.I * (b : RatFunc ℂ) := by
              rw [map_add, map_mul, sigmaConic_C, Complex.conj_I, map_neg, a.2, b.2]
              ring
            rw [← hsig] at hconj0
            exact hz (sigmaConic.injective (hconj0.trans (map_zero sigmaConic).symm))
          refine ⟨a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2),
            E₀.div_mem ha (E₀.add_mem (E₀.pow_mem ha 2) (E₀.pow_mem hb 2)),
            E₀.div_mem (E₀.neg_mem hb) (E₀.add_mem (E₀.pow_mem ha 2) (E₀.pow_mem hb 2)), ?_⟩
          have hnorm' : (a : RatFunc ℂ) ^ 2 + (b : RatFunc ℂ) ^ 2 ≠ 0 := fun h =>
            hnorm (Subtype.ext h)
          have hI2 : (RatFunc.C Complex.I : RatFunc ℂ) ^ 2 = -1 := by
            rw [← map_pow, Complex.I_sq, map_neg, map_one]
          change ((a : RatFunc ℂ) + RatFunc.C Complex.I * (b : RatFunc ℂ))⁻¹ =
            (a : RatFunc ℂ) / ((a : RatFunc ℂ) ^ 2 + (b : RatFunc ℂ) ^ 2) +
            RatFunc.C Complex.I * (-(b : RatFunc ℂ) / ((a : RatFunc ℂ) ^ 2 + (b : RatFunc ℂ) ^ 2))
          apply inv_eq_of_mul_eq_one_right
          field_simp [hnorm']
          linear_combination -(b : RatFunc ℂ) ^ 2 * hI2 }
  have hC : ∀ c : ℂ, RatFunc.C c ∈ M := by
    intro c
    refine ⟨algebraMap ℝ ConicK c.re, algebraMap ℝ ConicK c.im,
      E₀.algebraMap_mem c.re, E₀.algebraMap_mem c.im, ?_⟩
    change RatFunc.C c = RatFunc.C (c.re : ℂ) + RatFunc.C Complex.I * RatFunc.C (c.im : ℂ)
    rw [← map_mul, ← map_add, mul_comm Complex.I, Complex.re_add_im c]
  have hX : (RatFunc.X : RatFunc ℂ) ∈ M :=
    ⟨x₀, y₀, hx₀, hy₀, (conic_decomp RatFunc.X).symm⟩
  have hPoly : ∀ p : Polynomial ℂ, algebraMap (Polynomial ℂ) (RatFunc ℂ) p ∈ M := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]; exact M.add_mem hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      exact M.mul_mem (hC c) (M.pow_mem hX n)
  have hAll : ∀ z : RatFunc ℂ, z ∈ M := by
    intro z
    rw [← RatFunc.num_div_denom z]
    exact M.div_mem (hPoly z.num) (hPoly z.denom)
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b, ha, hb, hzab⟩ := hAll (z : RatFunc ℂ)
  have hdiff : ((a - z : ConicK) : RatFunc ℂ) + RatFunc.C Complex.I * (b : RatFunc ℂ) = 0 := by
    change (a : RatFunc ℂ) - (z : RatFunc ℂ) + RatFunc.C Complex.I * (b : RatFunc ℂ) = 0
    rw [hzab]; ring
  have haz : a - z = 0 := (conic_decomp_unique (a - z) b hdiff).1
  have heq : z = a := (sub_eq_zero.mp haz).symm
  rw [heq]
  exact ha

/-! ### Module 5: Nonzero Class `[c2] ∈ H^2(Gal(ℂ/ℝ), ZMod 2)` -/

/-- The standard nontrivial 2-cocycle of `Gal(ℂ/ℝ) ≃ ℤ/2ℤ` with coefficients in `ZMod 2`. -/
def c2LC : LocallyConstant (Fin 2 → (ℂ ≃ₐ[ℝ] ℂ)) (ZMod 2) :=
  ⟨fun g => if g 0 = Complex.conjAe ∧ g 1 = Complex.conjAe then 1 else 0,
    IsLocallyConstant.of_discrete _⟩

lemma c2LC_mem_cocycles :
    c2LC ∈ @ContCocycles (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2) _ _ _
      (trivialDistribMulAction (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2)) 2 := by
  funext g
  change @cochainDiffFun (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2) _ _ (trivialDistribMulAction _ _) 2 c2LC g = 0
  rw [cochainDiffFun_triv_eq_sum_faceMap, Fin.sum_univ_four]
  have hsq : Complex.conjAe * Complex.conjAe = 1 := by ext c; exact Complex.conj_conj c
  rcases complex_algEquiv_cases (g 0) with h0 | h0 <;>
    rcases complex_algEquiv_cases (g 1) with h1 | h1 <;>
    rcases complex_algEquiv_cases (g 2) with h2 | h2 <;>
    (simp [c2LC, faceMap, h0, h1, h2, hsq, conjAe_ne_one.symm]; try decide)

/-- The nonzero class `[c2] ∈ H^2(Gal(ℂ/ℝ), ZMod 2)`. -/
def c2Class : ContCohomologyTriv (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2) 2 :=
  QuotientAddGroup.mk ⟨c2LC, c2LC_mem_cocycles⟩

lemma c2Class_ne_zero : c2Class ≠ 0 := by
  intro h0
  rcases (QuotientAddGroup.eq_zero_iff _).mp h0 with ⟨h, hh⟩
  have h11 : @cochainDiffFun (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2) _ _ (trivialDistribMulAction _ _) 1 h
      (fun _ => 1) = c2LC (fun _ => 1) := congrFun hh (fun _ => 1)
  have hcc : @cochainDiffFun (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2) _ _ (trivialDistribMulAction _ _) 1 h
      (fun _ => Complex.conjAe) = c2LC (fun _ => Complex.conjAe) :=
    congrFun hh (fun _ => Complex.conjAe)
  have hsq : Complex.conjAe * Complex.conjAe = 1 := by ext c; exact Complex.conj_conj c
  have hv1 : h (fun _ => 1) = 0 := by
    rw [cochainDiffFun_triv_eq_sum_faceMap, Fin.sum_univ_three] at h11
    have hf0 : faceMap 1 0 (fun _ : Fin 2 => (1 : ℂ ≃ₐ[ℝ] ℂ)) = fun _ => 1 := by
      funext i; simp [faceMap]
    have hf1 : faceMap 1 1 (fun _ : Fin 2 => (1 : ℂ ≃ₐ[ℝ] ℂ)) = fun _ => 1 := by
      funext i; simp [faceMap]
    have hf2 : faceMap 1 2 (fun _ : Fin 2 => (1 : ℂ ≃ₐ[ℝ] ℂ)) = fun _ => 1 := by
      funext i; simp [faceMap]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
      Fin.val_two, neg_one_sq, hf0, hf1, hf2, c2LC, LocallyConstant.coe_mk,
      conjAe_ne_one.symm, and_self, ↓reduceIte] at h11
    rw [add_neg_cancel, zero_add] at h11
    exact h11
  have hvc : h (fun _ => Complex.conjAe) + h (fun _ => Complex.conjAe) = (1 : ZMod 2) := by
    rw [cochainDiffFun_triv_eq_sum_faceMap, Fin.sum_univ_three] at hcc
    have hf0 : faceMap 1 0 (fun _ : Fin 2 => Complex.conjAe) = fun _ => Complex.conjAe := by
      funext i; simp [faceMap]
    have hf1 : faceMap 1 1 (fun _ : Fin 2 => Complex.conjAe) = fun _ => 1 := by
      funext i; simp [faceMap, hsq]
    have hf2 : faceMap 1 2 (fun _ : Fin 2 => Complex.conjAe) = fun _ => Complex.conjAe := by
      funext i; simp [faceMap]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
      Fin.val_two, neg_one_sq, hf0, hf1, hf2, hv1, neg_zero, add_zero, c2LC,
      LocallyConstant.coe_mk, and_self, ↓reduceIte] at hcc
    exact hcc
  have hchar : h (fun _ => Complex.conjAe) + h (fun _ => Complex.conjAe) = (0 : ZMod 2) := by
    have : ∀ x : ZMod 2, x + x = 0 := by decide
    exact this _
  rw [hchar] at hvc
  exact (by decide : (0 : ZMod 2) ≠ 1) hvc

/-! ### Module 6: Degree-4 Cyclic Extension `F / ConicK` Splitting `inf([c2])` -/

/-- Ring homomorphism `ℂ[X] →+* RatFunc ℂ` sending `c ↦ conj c` and `X ↦ I * X⁻¹`. -/
def tauPoly : Polynomial ℂ →+* RatFunc ℂ :=
  Polynomial.eval₂RingHom (RatFunc.C.comp (starRingEnd ℂ))
    (RatFunc.C Complex.I * (RatFunc.X : RatFunc ℂ)⁻¹)

lemma tauPoly_ne_zero (p : Polynomial ℂ) (hp : p ≠ 0) : tauPoly p ≠ 0 := by
  intro h0
  set d := p.natDegree
  let q : Polynomial ℂ :=
    Finset.sum (Finset.range (d + 1)) fun i =>
      Polynomial.C (starRingEnd ℂ (p.coeff i) * Complex.I ^ i) * Polynomial.X ^ (d - i)
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hmul : (RatFunc.X : RatFunc ℂ) ^ d * tauPoly p =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q := by
    unfold tauPoly
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    simp only [q, map_sum, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      RingHom.comp_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (RatFunc.X : RatFunc ℂ) ^ d *
          (RatFunc.C Complex.I * (RatFunc.X : RatFunc ℂ)⁻¹) ^ i =
        RatFunc.C (Complex.I ^ i) * (RatFunc.X : RatFunc ℂ) ^ (d - i) := by
      rw [mul_pow, inv_pow, ← map_pow]
      have hXd : (RatFunc.X : RatFunc ℂ) ^ d =
          (RatFunc.X : RatFunc ℂ) ^ (d - i) * (RatFunc.X : RatFunc ℂ) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hid]
      rw [hXd]
      have hXi : (RatFunc.X : RatFunc ℂ) ^ i ≠ 0 := pow_ne_zero i hX
      field_simp [hXi]
    calc
      (RatFunc.X : RatFunc ℂ) ^ d *
          (RatFunc.C (starRingEnd ℂ (p.coeff i)) *
            (RatFunc.C Complex.I * (RatFunc.X : RatFunc ℂ)⁻¹) ^ i)
        = RatFunc.C (starRingEnd ℂ (p.coeff i)) *
            ((RatFunc.X : RatFunc ℂ) ^ d *
              (RatFunc.C Complex.I * (RatFunc.X : RatFunc ℂ)⁻¹) ^ i) := by ring
      _ = RatFunc.C (starRingEnd ℂ (p.coeff i)) *
            (RatFunc.C (Complex.I ^ i) * (RatFunc.X : RatFunc ℂ) ^ (d - i)) := by rw [hpow]
      _ = RatFunc.C (starRingEnd ℂ (p.coeff i)) * RatFunc.C Complex.I ^ i *
            (RatFunc.X : RatFunc ℂ) ^ (d - i) := by rw [map_pow]; ring
  rw [h0, mul_zero] at hmul
  have hq0 : q = 0 := RatFunc.algebraMap_injective ℂ (by simpa using hmul.symm)
  have heval0 : q.eval 0 = 0 := by rw [hq0, Polynomial.eval_zero]
  have heval : q.eval 0 = starRingEnd ℂ (p.coeff d) * Complex.I ^ d := by
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_eq_single d]
    · simp
    · intro i hi hne
      have hid : i < d := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        omega
      have hpos : d - i ≠ 0 := by omega
      simp [zero_pow hpos]
    · intro hd
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
  rw [heval] at heval0
  have hlead : p.coeff d ≠ 0 := by
    simpa [d] using Polynomial.leadingCoeff_ne_zero.mpr hp
  have hstar : starRingEnd ℂ (p.coeff d) ≠ 0 := by
    intro hs
    apply hlead
    have := congrArg (starRingEnd ℂ) hs
    simpa using this
  exact mul_ne_zero hstar (pow_ne_zero d Complex.I_ne_zero) heval0

/-- Ring endomorphism `RatFunc ℂ →+* RatFunc ℂ` sending `c ↦ conj c` and `α ↦ I * α⁻¹`. -/
def tauRingHom : RatFunc ℂ →+* RatFunc ℂ :=
  RatFunc.liftRingHom tauPoly fun p hp =>
    mem_nonZeroDivisors_of_ne_zero (tauPoly_ne_zero p (nonZeroDivisors.ne_zero hp))

lemma tauRingHom_algebraMap (p : Polynomial ℂ) :
    tauRingHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) = tauPoly p :=
  RatFunc.liftRingHom_algebraMap _ _ p

lemma tauRingHom_C (c : ℂ) :
    tauRingHom (RatFunc.C c) = RatFunc.C (starRingEnd ℂ c) := by
  rw [← RatFunc.algebraMap_C, tauRingHom_algebraMap]
  simp [tauPoly]

lemma tauRingHom_X :
    tauRingHom (RatFunc.X : RatFunc ℂ) = RatFunc.C Complex.I * (RatFunc.X : RatFunc ℂ)⁻¹ := by
  rw [← RatFunc.algebraMap_X, tauRingHom_algebraMap]
  simp [tauPoly]

lemma tauRingHom_sq_X :
    tauRingHom (tauRingHom (RatFunc.X : RatFunc ℂ)) = -(RatFunc.X : RatFunc ℂ) := by
  rw [tauRingHom_X, map_mul, map_inv₀, tauRingHom_C, tauRingHom_X, Complex.conj_I, map_neg]
  have hI0 : (RatFunc.C Complex.I : RatFunc ℂ) ≠ 0 := by
    intro h
    exact Complex.I_ne_zero (RatFunc.C_injective (h.trans (map_zero RatFunc.C).symm))
  have hX0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  field_simp [hI0, hX0]

lemma tauRingHom_pow4 (z : RatFunc ℂ) :
    tauRingHom (tauRingHom (tauRingHom (tauRingHom z))) = z := by
  have hpoly :
      (tauRingHom.comp (tauRingHom.comp (tauRingHom.comp tauRingHom))).comp
        (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) := by
    apply Polynomial.ringHom_ext'
    · ext c
      simp [RingHom.comp_apply, RatFunc.algebraMap_C, tauRingHom_C]
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X, tauRingHom_sq_X, map_neg, neg_neg]
  rw [← RatFunc.num_div_denom z]
  simp only [map_div₀]
  have h1 := RingHom.congr_fun hpoly z.num
  have h2 := RingHom.congr_fun hpoly z.denom
  simp only [RingHom.comp_apply] at h1 h2
  rw [h1, h2]

/-- The order-4 `ℝ`-algebra automorphism `τ : ℂ(α) ≃ₐ[ℝ] ℂ(α)` with
`τ(c) = conj c`, `τ(α) = i α⁻¹`. -/
def tauAut : RatFunc ℂ ≃ₐ[ℝ] RatFunc ℂ where
  toFun := tauRingHom
  invFun z := tauRingHom (tauRingHom (tauRingHom z))
  left_inv := tauRingHom_pow4
  right_inv z := by simpa using tauRingHom_pow4 z
  map_mul' := tauRingHom.map_mul
  map_add' := tauRingHom.map_add
  commutes' r := by
    change tauRingHom (RatFunc.C (r : ℂ)) = RatFunc.C (r : ℂ)
    rw [tauRingHom_C, Complex.conj_ofReal]

/-- The squaring field embedding `sqEmb : ℂ(u) →+* ℂ(α)` sending `u ↦ α²`. -/
def sqPoly : Polynomial ℂ →+* RatFunc ℂ :=
  Polynomial.eval₂RingHom RatFunc.C ((RatFunc.X : RatFunc ℂ) ^ 2)

lemma sqPoly_eq_comp (p : Polynomial ℂ) :
    sqPoly p = algebraMap (Polynomial ℂ) (RatFunc ℂ) (p.comp (Polynomial.X ^ 2)) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, Polynomial.add_comp, map_add, ha, hb]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [sqPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X]

lemma sqPoly_ne_zero (p : Polynomial ℂ) (hp : p ≠ 0) : sqPoly p ≠ 0 := by
  intro h0
  rw [sqPoly_eq_comp] at h0
  have hcomp0 : p.comp (Polynomial.X ^ 2) = 0 :=
    RatFunc.algebraMap_injective ℂ (by simpa using h0)
  have hlead : (p.comp (Polynomial.X ^ 2)).leadingCoeff = p.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_pow]; norm_num),
      Polynomial.leadingCoeff_X_pow, one_pow, mul_one]
  have hne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  rw [hcomp0, Polynomial.leadingCoeff_zero] at hlead
  exact hne hlead.symm

/-- The field embedding `ℂ(u) →+* ℂ(α)` sending `u ↦ α²`. -/
def sqRingHom : RatFunc ℂ →+* RatFunc ℂ :=
  RatFunc.liftRingHom sqPoly fun p hp =>
    mem_nonZeroDivisors_of_ne_zero (sqPoly_ne_zero p (nonZeroDivisors.ne_zero hp))

lemma sqRingHom_algebraMap (p : Polynomial ℂ) :
    sqRingHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) = sqPoly p :=
  RatFunc.liftRingHom_algebraMap _ _ p

lemma sqRingHom_C (c : ℂ) : sqRingHom (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_C, sqRingHom_algebraMap]
  simp [sqPoly]

lemma sqRingHom_X : sqRingHom (RatFunc.X : RatFunc ℂ) = (RatFunc.X : RatFunc ℂ) ^ 2 := by
  rw [← RatFunc.algebraMap_X, sqRingHom_algebraMap]
  simp [sqPoly]

lemma tau_comp_sq (z : RatFunc ℂ) : tauAut (sqRingHom z) = sqRingHom (sigmaConic z) := by
  have hpoly : (tauRingHom.comp sqRingHom).comp (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
      (sqRingHom.comp sigmaRingHom).comp (algebraMap (Polynomial ℂ) (RatFunc ℂ)) := by
    apply Polynomial.ringHom_ext'
    · ext c
      simp [RingHom.comp_apply, RatFunc.algebraMap_C, sqRingHom_C, tauRingHom_C, sigmaRingHom_C]
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X, sqRingHom_X, sigmaRingHom_X,
        map_neg, map_inv₀]
      rw [map_pow, tauRingHom_X, mul_pow, ← map_pow, Complex.I_sq, map_neg, map_one, inv_pow]
      ring
  rw [← RatFunc.num_div_denom z]
  change tauRingHom (sqRingHom _) = sqRingHom (sigmaRingHom _)
  simp only [map_div₀]
  have h1 := RingHom.congr_fun hpoly z.num
  have h2 := RingHom.congr_fun hpoly z.denom
  simp only [RingHom.comp_apply] at h1 h2
  rw [h1, h2]

/-- A separate type copy of `RatFunc ℂ` representing the cyclic degree-4 extension `F = ℂ(α)`
over `ConicK` (via `sqRingHom ∘ ConicK.val`), avoiding `Algebra` clashes with `RatFunc ℂ`. -/
def CyclicF : Type := RatFunc ℂ

instance : Field CyclicF := inferInstanceAs (Field (RatFunc ℂ))

/-- Equivalence between `CyclicF` and `RatFunc ℂ`. -/
def cyclicFEquiv : CyclicF ≃+* RatFunc ℂ := RingEquiv.refl (RatFunc ℂ)

/-- `ConicK`-algebra structure on `CyclicF` induced by `sqRingHom ∘ ConicK.val`. -/
instance instAlgebraConicKCyclicF : Algebra ConicK CyclicF :=
  RingHom.toAlgebra (cyclicFEquiv.symm.toRingHom.comp (sqRingHom.comp ConicK.val.toRingHom))

/-- `tauAut` viewed as a `ConicK`-algebra automorphism of `CyclicF`. -/
def tauCyclicF : CyclicF ≃ₐ[ConicK] CyclicF where
  toFun z := cyclicFEquiv.symm (tauAut (cyclicFEquiv z))
  invFun z := cyclicFEquiv.symm (tauAut.symm (cyclicFEquiv z))
  left_inv z := by simp
  right_inv z := by simp
  map_mul' x y := by simp
  map_add' x y := by simp
  commutes' x := by
    change tauAut (sqRingHom (x : RatFunc ℂ)) = sqRingHom (x : RatFunc ℂ)
    rw [tau_comp_sq, x.2]

/-- The `ConicK`-algebra embedding `RatFunc ℂ →ₐ[ConicK] CyclicF` (`u ↦ α²`). -/
def sqEmbK : RatFunc ℂ →ₐ[ConicK] CyclicF where
  toRingHom := cyclicFEquiv.symm.toRingHom.comp sqRingHom
  commutes' _ := rfl

lemma tauCyclicF_sqEmbK (z : RatFunc ℂ) :
    tauCyclicF (sqEmbK z) = sqEmbK (sigmaConic z) :=
  tau_comp_sq z

lemma sq_mem_even (z : RatFunc ℂ) (hz : tauAut (tauAut z) = z) :
    ∃ w : RatFunc ℂ, sqRingHom w = z := by
  have hpoly : ∀ p : Polynomial ℂ,
      ∃ (a b : Polynomial ℂ),
        p = a.comp (Polynomial.X ^ 2) + Polynomial.X * b.comp (Polynomial.X ^ 2) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rcases h₁ with ⟨a₁, b₁, rfl⟩
      rcases h₂ with ⟨a₂, b₂, rfl⟩
      refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
      simp only [Polynomial.add_comp]
      ring
    | monomial n c =>
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · refine ⟨Polynomial.monomial k c, 0, ?_⟩
        simp only [Polynomial.zero_comp, mul_zero, add_zero, ← Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          ← pow_mul, two_mul]
      · refine ⟨0, Polynomial.monomial k c, ?_⟩
        simp only [Polynomial.zero_comp, zero_add, ← Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          ← pow_mul]
        rw [pow_succ, two_mul]; ring
  have hcomp_sq : ∀ a : Polynomial ℂ,
      sqRingHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) a) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (a.comp (Polynomial.X ^ 2)) := by
    intro a
    rw [sqRingHom_algebraMap, sqPoly_eq_comp]
  have hdecomp : ∀ x : RatFunc ℂ,
      ∃ u v : RatFunc ℂ, x = sqRingHom u + RatFunc.X * sqRingHom v := by
    intro x
    rcases hpoly x.num with ⟨a₁, b₁, hnum⟩
    rcases hpoly x.denom with ⟨a₂, b₂, hden⟩
    let u₁ := algebraMap (Polynomial ℂ) (RatFunc ℂ) a₁
    let v₁ := algebraMap (Polynomial ℂ) (RatFunc ℂ) b₁
    let u₂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) a₂
    let v₂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) b₂
    have hx_num : algebraMap (Polynomial ℂ) (RatFunc ℂ) x.num =
        sqRingHom u₁ + RatFunc.X * sqRingHom v₁ := by
      rw [hnum, map_add, map_mul, RatFunc.algebraMap_X, ← hcomp_sq a₁, ← hcomp_sq b₁]
    have hx_den : algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom =
        sqRingHom u₂ + RatFunc.X * sqRingHom v₂ := by
      rw [hden, map_add, map_mul, RatFunc.algebraMap_X, ← hcomp_sq a₂, ← hcomp_sq b₂]
    have hden_ne : sqRingHom u₂ + RatFunc.X * sqRingHom v₂ ≠ 0 := by
      rw [← hx_den]
      exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x)
    have htau2_sq : ∀ w : RatFunc ℂ, tauAut (tauAut (sqRingHom w)) = sqRingHom w := by
      intro w; rw [tau_comp_sq, tau_comp_sq, sigmaConic_sq]
    have hden_conj_ne : sqRingHom u₂ - RatFunc.X * sqRingHom v₂ ≠ 0 := by
      have h1 : tauAut (tauAut (sqRingHom u₂ + RatFunc.X * sqRingHom v₂)) =
          sqRingHom u₂ - RatFunc.X * sqRingHom v₂ := by
        rw [map_add, map_add, map_mul, map_mul, htau2_sq u₂, htau2_sq v₂]
        change sqRingHom u₂ + tauRingHom (tauRingHom RatFunc.X) * sqRingHom v₂ = _
        rw [tauRingHom_sq_X]; ring
      rw [← h1]
      intro hc
      exact hden_ne (tauAut.injective (tauAut.injective (hc.trans (by simp))))
    have hnorm_ne : u₂ ^ 2 - RatFunc.X * v₂ ^ 2 ≠ 0 := by
      intro h0
      have hsq0 : sqRingHom (u₂ ^ 2 - RatFunc.X * v₂ ^ 2) = 0 := by rw [h0, map_zero]
      rw [map_sub, map_pow, map_mul, map_pow, sqRingHom_X] at hsq0
      have hfac : (sqRingHom u₂ + RatFunc.X * sqRingHom v₂) *
          (sqRingHom u₂ - RatFunc.X * sqRingHom v₂) = 0 := by
        linear_combination hsq0
      exact (mul_ne_zero hden_ne hden_conj_ne) hfac
    refine ⟨(u₁ * u₂ - RatFunc.X * v₁ * v₂) / (u₂ ^ 2 - RatFunc.X * v₂ ^ 2),
      (v₁ * u₂ - u₁ * v₂) / (u₂ ^ 2 - RatFunc.X * v₂ ^ 2), ?_⟩
    rw [← RatFunc.num_div_denom x, hx_num, hx_den]
    simp only [map_div₀, map_sub, map_mul, map_pow, sqRingHom_X]
    have hsq_norm_ne : sqRingHom u₂ ^ 2 - RatFunc.X ^ 2 * sqRingHom v₂ ^ 2 ≠ 0 := by
      intro h0
      have hfac : (sqRingHom u₂ + RatFunc.X * sqRingHom v₂) *
          (sqRingHom u₂ - RatFunc.X * sqRingHom v₂) = 0 := by linear_combination h0
      exact (mul_ne_zero hden_ne hden_conj_ne) hfac
    field_simp [hden_ne, hsq_norm_ne]
    ring
  rcases hdecomp z with ⟨u, v, rfl⟩
  have htau2_sq : ∀ w : RatFunc ℂ, tauAut (tauAut (sqRingHom w)) = sqRingHom w := by
    intro w; rw [tau_comp_sq, tau_comp_sq, sigmaConic_sq]
  have h2 : tauAut (tauAut (sqRingHom u + RatFunc.X * sqRingHom v)) =
      sqRingHom u - RatFunc.X * sqRingHom v := by
    rw [map_add, map_add, map_mul, map_mul, htau2_sq u, htau2_sq v]
    change sqRingHom u + tauRingHom (tauRingHom RatFunc.X) * sqRingHom v = _
    rw [tauRingHom_sq_X]; ring
  rw [h2] at hz
  have hv0 : sqRingHom v = 0 := by
    have h2Xv : (2 : RatFunc ℂ) * RatFunc.X * sqRingHom v = 0 := by
      linear_combination -hz
    exact (mul_eq_zero.mp h2Xv).resolve_left (mul_ne_zero (by norm_num) RatFunc.X_ne_zero)
  refine ⟨u, ?_⟩
  rw [hv0, mul_zero, add_zero]

lemma isGalois_cyclicF : FiniteDimensional ConicK CyclicF ∧ IsGalois ConicK CyclicF := by
  have hspan : ∀ z : CyclicF, ∃ a b c d : ConicK,
      z = algebraMap ConicK CyclicF a +
        algebraMap ConicK CyclicF b * (cyclicFEquiv.symm (RatFunc.C Complex.I)) +
        algebraMap ConicK CyclicF c * (cyclicFEquiv.symm RatFunc.X) +
        algebraMap ConicK CyclicF d *
          (cyclicFEquiv.symm (RatFunc.C Complex.I * RatFunc.X)) := by
    intro z
    let z0 : RatFunc ℂ := cyclicFEquiv z
    let zEven : RatFunc ℂ := (z0 + tauAut (tauAut z0)) / 2
    let zOdd : RatFunc ℂ := (z0 - tauAut (tauAut z0)) / (2 * RatFunc.X)
    have heven : tauAut (tauAut zEven) = zEven := by
      change tauAut (tauAut ((z0 + tauAut (tauAut z0)) / 2)) = _
      rw [map_div₀, map_div₀, map_add, map_add, map_ofNat, map_ofNat]
      have h4 : tauAut (tauAut (tauAut (tauAut z0))) = z0 := tauRingHom_pow4 z0
      rw [h4, add_comm]
    have hodd : tauAut (tauAut zOdd) = zOdd := by
      change tauAut (tauAut ((z0 - tauAut (tauAut z0)) / (2 * RatFunc.X))) =
        (z0 - tauAut (tauAut z0)) / (2 * RatFunc.X)
      rw [map_div₀, map_div₀, map_sub, map_sub, map_mul, map_mul, map_ofNat, map_ofNat]
      have h4 : tauAut (tauAut (tauAut (tauAut z0))) = z0 := tauRingHom_pow4 z0
      have hX2 : tauAut (tauAut (RatFunc.X : RatFunc ℂ)) = -(RatFunc.X : RatFunc ℂ) :=
        tauRingHom_sq_X
      rw [h4, hX2]
      have hX0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
      field_simp [hX0]; ring
    obtain ⟨w₁, hw₁⟩ := sq_mem_even zEven heven
    obtain ⟨w₂, hw₂⟩ := sq_mem_even zOdd hodd
    refine ⟨conicRe w₁, conicIm w₁, conicRe w₂, conicIm w₂, ?_⟩
    apply cyclicFEquiv.injective
    have hz0 : z0 = zEven + RatFunc.X * zOdd := by
      change z0 = (z0 + tauAut (tauAut z0)) / 2 +
        RatFunc.X * ((z0 - tauAut (tauAut z0)) / (2 * RatFunc.X))
      have hX0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
      field_simp [hX0]; ring
    change z0 = sqRingHom (conicRe w₁ : RatFunc ℂ) +
      sqRingHom (conicIm w₁ : RatFunc ℂ) * RatFunc.C Complex.I +
      sqRingHom (conicRe w₂ : RatFunc ℂ) * RatFunc.X +
      sqRingHom (conicIm w₂ : RatFunc ℂ) * (RatFunc.C Complex.I * RatFunc.X)
    conv_lhs => rw [hz0, ← hw₁, ← hw₂, ← conic_decomp w₁, ← conic_decomp w₂]
    simp only [map_add, map_mul, sqRingHom_C]
    ring
  have hFD : FiniteDimensional ConicK CyclicF := by
    refine Module.Finite.of_fg_top
      ⟨{1, cyclicFEquiv.symm (RatFunc.C Complex.I), cyclicFEquiv.symm RatFunc.X,
        cyclicFEquiv.symm (RatFunc.C Complex.I * RatFunc.X)}, ?_⟩
    rw [eq_top_iff]
    intro z _
    rcases hspan z with ⟨a, b, c, d, rfl⟩
    have h1 : algebraMap ConicK CyclicF a = a • (1 : CyclicF) := by
      rw [Algebra.smul_def, mul_one]
    have h2 : algebraMap ConicK CyclicF b * cyclicFEquiv.symm (RatFunc.C Complex.I) =
        b • cyclicFEquiv.symm (RatFunc.C Complex.I) := (Algebra.smul_def b _).symm
    have h3 : algebraMap ConicK CyclicF c * cyclicFEquiv.symm RatFunc.X =
        c • cyclicFEquiv.symm RatFunc.X := (Algebra.smul_def c _).symm
    have h4 : algebraMap ConicK CyclicF d *
        cyclicFEquiv.symm (RatFunc.C Complex.I * RatFunc.X) =
        d • cyclicFEquiv.symm (RatFunc.C Complex.I * RatFunc.X) := (Algebra.smul_def d _).symm
    rw [h1, h2, h3, h4]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hFixed : ∀ z : CyclicF, tauCyclicF z = z →
      ∃ x : ConicK, algebraMap ConicK CyclicF x = z := by
    intro z hz
    have hz1 : tauAut (cyclicFEquiv z) = cyclicFEquiv z := hz
    have hz2 : tauAut (tauAut (cyclicFEquiv z)) = cyclicFEquiv z := by rw [hz1, hz1]
    obtain ⟨w, hw⟩ := sq_mem_even (cyclicFEquiv z) hz2
    have hsw : sigmaConic w = w := by
      apply sqRingHom.injective
      rw [← tau_comp_sq, hw, hz1]
    exact ⟨⟨w, hsw⟩, cyclicFEquiv.injective hw⟩
  have hNorm : Normal ConicK CyclicF :=
    { toIsAlgebraic := Algebra.IsAlgebraic.of_finite ConicK CyclicF
      splits' := fun z => by
        let pF : Polynomial CyclicF :=
          (Polynomial.X - Polynomial.C z) *
          (Polynomial.X - Polynomial.C (tauCyclicF z)) *
          (Polynomial.X - Polynomial.C (tauCyclicF (tauCyclicF z))) *
          (Polynomial.X - Polynomial.C (tauCyclicF (tauCyclicF (tauCyclicF z))))
        have hpF_inv : Polynomial.map tauCyclicF.toRingHom pF = pF := by
          simp only [pF, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          have h4 : tauCyclicF (tauCyclicF (tauCyclicF (tauCyclicF z))) = z :=
            tauRingHom_pow4 (cyclicFEquiv z)
          change (Polynomial.X - Polynomial.C (tauCyclicF z)) *
            (Polynomial.X - Polynomial.C (tauCyclicF (tauCyclicF z))) *
            (Polynomial.X - Polynomial.C (tauCyclicF (tauCyclicF (tauCyclicF z)))) *
            (Polynomial.X - Polynomial.C (tauCyclicF (tauCyclicF (tauCyclicF (tauCyclicF z))))) = _
          rw [h4]; ring
        have hcoeff : ∀ n : ℕ, ∃ c : ConicK, algebraMap ConicK CyclicF c = pF.coeff n := by
          intro n
          apply hFixed
          have := congrArg (fun q => q.coeff n) hpF_inv
          simpa [Polynomial.coeff_map] using this
        choose cFun hcFun using hcoeff
        let f : Polynomial ConicK :=
          Finset.sum (Finset.range (pF.natDegree + 1)) fun n =>
            Polynomial.monomial n (cFun n)
        have hf_map : Polynomial.map (algebraMap ConicK CyclicF) f = pF := by
          ext n
          simp only [f, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
            Polynomial.coeff_monomial]
          by_cases hn : n ≤ pF.natDegree
          · rw [Finset.sum_eq_single n]
            · simp [hcFun n]
            · intro m _ hmn; simp [hmn]
            · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) h
          · rw [Finset.sum_eq_zero]
            · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
            · intro m hm
              have hmn : m ≠ n := by
                have := Finset.mem_range.mp hm; omega
              simp [hmn]
        have hf_eval : Polynomial.aeval z f = 0 := by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map, hf_map]
          simp [pF]
        have hpF_ne : pF ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
            (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _))
            (Polynomial.X_sub_C_ne_zero _)
        have hpF_splits : pF.Splits :=
          (((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
            (Polynomial.Splits.X_sub_C _)).mul (Polynomial.Splits.X_sub_C _)
        have hdvd := Polynomial.map_dvd (algebraMap ConicK CyclicF) (minpoly.dvd ConicK z hf_eval)
        rw [hf_map] at hdvd
        exact hpF_splits.of_dvd hpF_ne hdvd }
  exact ⟨hFD, { to_isSeparable := inferInstance, to_normal := hNorm }⟩

lemma cyclicF_gal_cases (g : CyclicF ≃ₐ[ConicK] CyclicF) :
    g = 1 ∨ g = tauCyclicF ∨ g = tauCyclicF ^ 2 ∨ g = tauCyclicF ^ 3 := by
  have hX4 : ∀ x : CyclicF,
      (g (cyclicFEquiv.symm (RatFunc.C Complex.I)) = cyclicFEquiv.symm (RatFunc.C Complex.I) ∨
       g (cyclicFEquiv.symm (RatFunc.C Complex.I)) = -cyclicFEquiv.symm (RatFunc.C Complex.I)) := by
    intro _
    have hI2 : (cyclicFEquiv.symm (RatFunc.C Complex.I)) ^ 2 = algebraMap ConicK CyclicF (-1) := by
      apply cyclicFEquiv.injective
      change (RatFunc.C Complex.I : RatFunc ℂ) ^ 2 = sqRingHom (-1)
      rw [← map_pow, Complex.I_sq, map_neg, map_one, map_neg, map_one]
    have hgI2 : (g (cyclicFEquiv.symm (RatFunc.C Complex.I))) ^ 2 = -1 := by
      rw [← map_pow, hI2, g.commutes, map_neg, map_one]
    have hfac : (g (cyclicFEquiv.symm (RatFunc.C Complex.I)) -
          cyclicFEquiv.symm (RatFunc.C Complex.I)) *
        (g (cyclicFEquiv.symm (RatFunc.C Complex.I)) +
          cyclicFEquiv.symm (RatFunc.C Complex.I)) = 0 := by
      have hc : (cyclicFEquiv.symm (RatFunc.C Complex.I)) ^ 2 = -1 := by
        rw [hI2, map_neg, map_one]
      calc _ = (g (cyclicFEquiv.symm (RatFunc.C Complex.I))) ^ 2 -
            (cyclicFEquiv.symm (RatFunc.C Complex.I)) ^ 2 := by ring
        _ = -1 - (-1) := by rw [hgI2, hc]
        _ = 0 := sub_self _
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  have hdet : ∀ (g₁ g₂ : CyclicF ≃ₐ[ConicK] CyclicF),
      g₁ (cyclicFEquiv.symm (RatFunc.C Complex.I)) =
        g₂ (cyclicFEquiv.symm (RatFunc.C Complex.I)) →
      g₁ (cyclicFEquiv.symm RatFunc.X) = g₂ (cyclicFEquiv.symm RatFunc.X) →
      g₁ = g₂ := by
    intro g₁ g₂ hI hX
    have hC : ∀ c : ℂ, g₁ (cyclicFEquiv.symm (RatFunc.C c)) =
        g₂ (cyclicFEquiv.symm (RatFunc.C c)) := by
      intro c
      have hc : cyclicFEquiv.symm (RatFunc.C c) =
          algebraMap ConicK CyclicF (algebraMap ℝ ConicK c.re) +
          algebraMap ConicK CyclicF (algebraMap ℝ ConicK c.im) *
            cyclicFEquiv.symm (RatFunc.C Complex.I) := by
        apply cyclicFEquiv.injective
        change RatFunc.C c = sqRingHom (RatFunc.C (c.re : ℂ)) +
          sqRingHom (RatFunc.C (c.im : ℂ)) * RatFunc.C Complex.I
        rw [sqRingHom_C, sqRingHom_C, ← map_mul, ← map_add, Complex.re_add_im c]
      rw [hc, map_add, map_add, map_mul, map_mul, g₁.commutes, g₂.commutes,
        g₁.commutes, g₂.commutes, hI]
    have hP : ∀ p : Polynomial ℂ,
        g₁ (cyclicFEquiv.symm (algebraMap (Polynomial ℂ) (RatFunc ℂ) p)) =
          g₂ (cyclicFEquiv.symm (algebraMap (Polynomial ℂ) (RatFunc ℂ) p)) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add a b ha hb =>
        simp only [map_add] at ha hb ⊢; rw [ha, hb]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        simp only [map_mul, map_pow, hC c, hX]
    ext z
    have hz : z = cyclicFEquiv.symm (algebraMap (Polynomial ℂ) (RatFunc ℂ) (cyclicFEquiv z).num) /
        cyclicFEquiv.symm (algebraMap (Polynomial ℂ) (RatFunc ℂ) (cyclicFEquiv z).denom) := by
      apply cyclicFEquiv.injective
      change cyclicFEquiv z = _ / _
      exact (RatFunc.num_div_denom (cyclicFEquiv z)).symm
    rw [hz, map_div₀, map_div₀, hP, hP]
  -- Since `x₀ = (u - u⁻¹)/2` and `y₀ = (u + u⁻¹)/(2i)` are fixed by `g`,
  -- `g(α²)` is `α²` (when `g(i) = i`) or `-α⁻²` (when `g(i) = -i`).
  have hsq_u : (cyclicFEquiv.symm RatFunc.X) ^ 2 =
      algebraMap ConicK CyclicF (conicRe RatFunc.X) +
      cyclicFEquiv.symm (RatFunc.C Complex.I) *
        algebraMap ConicK CyclicF (conicIm RatFunc.X) := by
    apply cyclicFEquiv.injective
    change (RatFunc.X : RatFunc ℂ) ^ 2 =
      sqRingHom (conicRe RatFunc.X : RatFunc ℂ) +
      RatFunc.C Complex.I * sqRingHom (conicIm RatFunc.X : RatFunc ℂ)
    conv_lhs => rw [← sqRingHom_X, ← conic_decomp RatFunc.X]
    rw [map_add, map_mul, sqRingHom_C]
  rcases hX4 0 with hI | hI
  · have hgX2 : (g (cyclicFEquiv.symm RatFunc.X)) ^ 2 = (cyclicFEquiv.symm RatFunc.X) ^ 2 := by
      rw [← map_pow, hsq_u, map_add, map_mul, g.commutes, g.commutes, hI, ← hsq_u]
    have hfac : (g (cyclicFEquiv.symm RatFunc.X) - cyclicFEquiv.symm RatFunc.X) *
        (g (cyclicFEquiv.symm RatFunc.X) + cyclicFEquiv.symm RatFunc.X) = 0 := by
      linear_combination hgX2
    rcases mul_eq_zero.mp hfac with hX | hX
    · left
      exact hdet g 1 (by simpa using hI) (by simpa using sub_eq_zero.mp hX)
    · right; right; left
      refine hdet g (tauCyclicF ^ 2) ?_ ?_
      · rw [hI]
        apply cyclicFEquiv.injective
        change RatFunc.C Complex.I = tauRingHom (tauRingHom (RatFunc.C Complex.I))
        rw [tauRingHom_C, tauRingHom_C, Complex.conj_conj]
      · rw [eq_neg_of_add_eq_zero_left hX]
        apply cyclicFEquiv.injective
        change -(RatFunc.X : RatFunc ℂ) = tauRingHom (tauRingHom RatFunc.X)
        exact tauRingHom_sq_X.symm
  · have hgX2 : (g (cyclicFEquiv.symm RatFunc.X)) ^ 2 =
        (cyclicFEquiv.symm (RatFunc.C Complex.I * (RatFunc.X : RatFunc ℂ)⁻¹)) ^ 2 := by
      rw [← map_pow, hsq_u, map_add, map_mul, g.commutes, g.commutes, hI]
      apply cyclicFEquiv.injective
      change sqRingHom (conicRe RatFunc.X : RatFunc ℂ) +
        -RatFunc.C Complex.I * sqRingHom (conicIm RatFunc.X : RatFunc ℂ) =
        (RatFunc.C Complex.I * (RatFunc.X : RatFunc ℂ)⁻¹) ^ 2
      have hs : sqRingHom (sigmaConic RatFunc.X) =
          sqRingHom (conicRe RatFunc.X : RatFunc ℂ) +
            -RatFunc.C Complex.I * sqRingHom (conicIm RatFunc.X : RatFunc ℂ) := by
        conv_lhs => rw [← conic_decomp RatFunc.X]
        rw [map_add, map_mul, sigmaConic_C, Complex.conj_I, map_neg,
          (conicRe RatFunc.X).2, (conicIm RatFunc.X).2, map_add, map_mul, map_neg, sqRingHom_C]
      rw [← hs, sigmaConic_X, map_neg, map_inv₀, sqRingHom_X, mul_pow, ← map_pow, Complex.I_sq,
        map_neg, map_one, inv_pow]
      ring
    have hfac : (g (cyclicFEquiv.symm RatFunc.X) -
          cyclicFEquiv.symm (RatFunc.C Complex.I * (RatFunc.X : RatFunc ℂ)⁻¹)) *
        (g (cyclicFEquiv.symm RatFunc.X) +
          cyclicFEquiv.symm (RatFunc.C Complex.I * (RatFunc.X : RatFunc ℂ)⁻¹)) = 0 := by
      linear_combination hgX2
    rcases mul_eq_zero.mp hfac with hX | hX
    · right; left
      refine hdet g tauCyclicF ?_ ?_
      · rw [hI]
        apply cyclicFEquiv.injective
        change -RatFunc.C Complex.I = tauRingHom (RatFunc.C Complex.I)
        rw [tauRingHom_C, Complex.conj_I, map_neg]
      · rw [sub_eq_zero.mp hX]
        apply cyclicFEquiv.injective
        exact tauRingHom_X.symm
    · right; right; right
      refine hdet g (tauCyclicF ^ 3) ?_ ?_
      · rw [hI]
        apply cyclicFEquiv.injective
        change -RatFunc.C Complex.I =
          tauRingHom (tauRingHom (tauRingHom (RatFunc.C Complex.I)))
        rw [tauRingHom_C, tauRingHom_C, tauRingHom_C, Complex.conj_conj, Complex.conj_I, map_neg]
      · rw [eq_neg_of_add_eq_zero_left hX]
        apply cyclicFEquiv.injective
        change -(RatFunc.C Complex.I * (RatFunc.X : RatFunc ℂ)⁻¹) =
          tauRingHom (tauRingHom (tauRingHom RatFunc.X))
        rw [tauRingHom_sq_X, map_neg, tauRingHom_X]

lemma tauCyclicF_order4 :
    tauCyclicF ^ 4 = 1 ∧ tauCyclicF ^ 2 ≠ 1 ∧ tauCyclicF ≠ 1 ∧ tauCyclicF ^ 3 ≠ 1 ∧
      tauCyclicF ^ 3 ≠ tauCyclicF ∧ tauCyclicF ^ 2 ≠ tauCyclicF ∧
      tauCyclicF ^ 3 ≠ tauCyclicF ^ 2 := by
  have h4 : tauCyclicF ^ 4 = 1 := by
    ext z
    exact tauRingHom_pow4 (cyclicFEquiv z)
  have h2ne1 : tauCyclicF ^ 2 ≠ 1 := by
    intro h
    have hx := congrArg (fun f : CyclicF ≃ₐ[ConicK] CyclicF =>
      cyclicFEquiv (f (cyclicFEquiv.symm RatFunc.X))) h
    change tauRingHom (tauRingHom RatFunc.X) = RatFunc.X at hx
    rw [tauRingHom_sq_X] at hx
    have h2x : (2 : RatFunc ℂ) * RatFunc.X = 0 := by linear_combination -hx
    exact (mul_ne_zero (by norm_num : (2 : RatFunc ℂ) ≠ 0) RatFunc.X_ne_zero) h2x
  have h1ne : tauCyclicF ≠ 1 := by
    intro h
    apply h2ne1
    rw [h, one_pow]
  have h3ne1 : tauCyclicF ^ 3 ≠ 1 := by
    intro h
    apply h1ne
    calc tauCyclicF = tauCyclicF ^ 4 * (tauCyclicF ^ 3)⁻¹ := by group
      _ = 1 * 1⁻¹ := by rw [h4, h]
      _ = 1 := by simp
  have h3ne1' : tauCyclicF ^ 3 ≠ tauCyclicF := by
    intro h
    apply h2ne1
    have := congrArg (· * tauCyclicF⁻¹) h
    simpa [pow_succ, pow_two, mul_assoc] using this
  have h2ne1' : tauCyclicF ^ 2 ≠ tauCyclicF := by
    intro h
    apply h1ne
    have := congrArg (· * tauCyclicF⁻¹) h
    simpa [pow_two, mul_assoc] using this
  have h3ne2 : tauCyclicF ^ 3 ≠ tauCyclicF ^ 2 := by
    intro h
    apply h1ne
    have := congrArg (· * (tauCyclicF ^ 2)⁻¹) h
    simpa [pow_succ, mul_assoc] using this
  exact ⟨h4, h2ne1, h1ne, h3ne1, h3ne1', h2ne1', h3ne2⟩

/-- The projection homomorphism `π : Gal(CyclicF / ConicK) →* Gal(ℂ / ℝ)` sending `τ ↦ conjAe`. -/
def piCyclicF : (CyclicF ≃ₐ[ConicK] CyclicF) →* (ℂ ≃ₐ[ℝ] ℂ) where
  toFun g := if g = 1 ∨ g = tauCyclicF ^ 2 then 1 else Complex.conjAe
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have hord := tauCyclicF_order4
    have hsq : Complex.conjAe * Complex.conjAe = 1 := by ext c; exact Complex.conj_conj c
    have hm11 : tauCyclicF * tauCyclicF = tauCyclicF ^ 2 := (pow_two _).symm
    have hm12 : tauCyclicF * tauCyclicF ^ 2 = tauCyclicF ^ 3 := (pow_succ' tauCyclicF 2).symm
    have hm21 : tauCyclicF ^ 2 * tauCyclicF = tauCyclicF ^ 3 := (pow_succ _ 2).symm
    have hm13 : tauCyclicF * tauCyclicF ^ 3 = 1 := by rw [← pow_succ', hord.1]
    have hm31 : tauCyclicF ^ 3 * tauCyclicF = 1 := by rw [← pow_succ, hord.1]
    have hm22 : tauCyclicF ^ 2 * tauCyclicF ^ 2 = 1 := by rw [← pow_add, hord.1]
    have hm23 : tauCyclicF ^ 2 * tauCyclicF ^ 3 = tauCyclicF := by
      rw [← pow_add, show (2 : ℕ) + 3 = 4 + 1 by rfl, pow_add, hord.1, one_mul, pow_one]
    have hm32 : tauCyclicF ^ 3 * tauCyclicF ^ 2 = tauCyclicF := by
      rw [← pow_add, show (3 : ℕ) + 2 = 4 + 1 by rfl, pow_add, hord.1, one_mul, pow_one]
    have hm33 : tauCyclicF ^ 3 * tauCyclicF ^ 3 = tauCyclicF ^ 2 := by
      rw [← pow_add, show (3 : ℕ) + 3 = 4 + 2 by rfl, pow_add, hord.1, one_mul]
    rcases cyclicF_gal_cases g₁ with rfl | rfl | rfl | rfl <;>
      rcases cyclicF_gal_cases g₂ with rfl | rfl | rfl | rfl <;>
      simp [mul_one, one_mul, hm11, hm12, hm21, hm13, hm31, hm22, hm23, hm32, hm33,
        hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2.2.1.symm, hord.2.2.2.2.2.2, hsq]

lemma piCyclicF_kills_c2 :
    have _ : FiniteDimensional ConicK CyclicF := isGalois_cyclicF.1
    contCohomologyMap (A := ZMod 2) piCyclicF continuous_of_discreteTopology 2 c2Class = 0 := by
  have _ : FiniteDimensional ConicK CyclicF := isGalois_cyclicF.1
  have hord := tauCyclicF_order4
  have hm11 : tauCyclicF * tauCyclicF = tauCyclicF ^ 2 := (pow_two _).symm
  have hm12 : tauCyclicF * tauCyclicF ^ 2 = tauCyclicF ^ 3 := (pow_succ' tauCyclicF 2).symm
  have hm21 : tauCyclicF ^ 2 * tauCyclicF = tauCyclicF ^ 3 := (pow_succ _ 2).symm
  have hm13 : tauCyclicF * tauCyclicF ^ 3 = 1 := by rw [← pow_succ', hord.1]
  have hm31 : tauCyclicF ^ 3 * tauCyclicF = 1 := by rw [← pow_succ, hord.1]
  have hm22 : tauCyclicF ^ 2 * tauCyclicF ^ 2 = 1 := by rw [← pow_add, hord.1]
  have hm23 : tauCyclicF ^ 2 * tauCyclicF ^ 3 = tauCyclicF := by
    rw [← pow_add, show (2 : ℕ) + 3 = 4 + 1 by rfl, pow_add, hord.1, one_mul, pow_one]
  have hm32 : tauCyclicF ^ 3 * tauCyclicF ^ 2 = tauCyclicF := by
    rw [← pow_add, show (3 : ℕ) + 2 = 4 + 1 by rfl, pow_add, hord.1, one_mul, pow_one]
  have hm33 : tauCyclicF ^ 3 * tauCyclicF ^ 3 = tauCyclicF ^ 2 := by
    rw [← pow_add, show (3 : ℕ) + 3 = 4 + 2 by rfl, pow_add, hord.1, one_mul]
  let bF : LocallyConstant (Fin 1 → (CyclicF ≃ₐ[ConicK] CyclicF)) (ZMod 2) :=
    ⟨fun g => if g 0 = tauCyclicF ^ 2 ∨ g 0 = tauCyclicF ^ 3 then 1 else 0,
      IsLocallyConstant.of_discrete _⟩
  have hπ1 : piCyclicF 1 = 1 := piCyclicF.map_one
  have hπt : piCyclicF tauCyclicF = Complex.conjAe := by
    simp [piCyclicF, hord.2.2.1, hord.2.2.2.2.2.1.symm]
  have hπ2 : piCyclicF (tauCyclicF ^ 2) = 1 := by simp [piCyclicF]
  have hπ3 : piCyclicF (tauCyclicF ^ 3) = Complex.conjAe := by
    simp [piCyclicF, hord.2.2.2.1, hord.2.2.2.2.2.2]
  have hb1 : bF (fun _ => 1) = 0 := by simp [bF, hord.2.1.symm, hord.2.2.2.1.symm]
  have hbt : bF (fun _ => tauCyclicF) = 0 := by
    simp [bF, hord.2.2.2.2.2.1.symm, hord.2.2.2.2.1.symm]
  have hb2 : bF (fun _ => tauCyclicF ^ 2) = 1 := by simp [bF]
  have hb3 : bF (fun _ => tauCyclicF ^ 3) = 1 := by simp [bF]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨bF, ?_⟩
  funext g
  change @cochainDiffFun (CyclicF ≃ₐ[ConicK] CyclicF) (ZMod 2) _ _
      (trivialDistribMulAction _ _) 1 bF g =
    c2LC (fun i => piCyclicF (g i))
  rw [cochainDiffFun_triv_eq_sum_faceMap, Fin.sum_univ_three]
  have hf0 : faceMap 1 0 g = fun _ => g 1 := by funext i; fin_cases i; simp [faceMap]
  have hf1 : faceMap 1 1 g = fun _ => g 0 * g 1 := by funext i; fin_cases i; simp [faceMap]
  have hf2 : faceMap 1 2 g = fun _ => g 0 := by funext i; fin_cases i; simp [faceMap]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    Fin.val_two, neg_one_sq, hf0, hf1, hf2]
  rcases cyclicF_gal_cases (g 0) with h0 | h0 | h0 | h0 <;>
    rcases cyclicF_gal_cases (g 1) with h1 | h1 | h1 | h1 <;>
    (simp only [c2LC, LocallyConstant.coe_mk, h0, h1, mul_one, one_mul,
      hm11, hm12, hm21, hm13, hm31, hm22, hm23, hm32, hm33,
      hb1, hbt, hb2, hb3, hπ1, hπt, hπ2, hπ3,
      conjAe_ne_one.symm, and_self, and_false, false_and, ↓reduceIte]; decide)

/-- Explicit inflation splitting: there exist an embedding `ι : RatFunc ℂ →ₐ[ConicK] K^sep` and
a continuous restriction `ρ : Gal(K^sep / ConicK) →* Gal(ℂ / ℝ)` such that `inf_ρ([c2]) = 0`. -/
lemma exists_splitting_inflation_conic :
    ∃ (ι : RatFunc ℂ →ₐ[ConicK] SeparableClosure ConicK)
      (ρ : (SeparableClosure ConicK ≃ₐ[ConicK] SeparableClosure ConicK) →* (ℂ ≃ₐ[ℝ] ℂ))
      (hρ_cont : Continuous ρ),
      (∀ (g : SeparableClosure ConicK ≃ₐ[ConicK] SeparableClosure ConicK) (c : ℂ),
        g (ι (algebraMap ℂ (RatFunc ℂ) c)) = ι (algebraMap ℂ (RatFunc ℂ) (ρ g c))) ∧
      contCohomologyMap (A := ZMod 2) ρ hρ_cont 2 c2Class = 0 := by
  have hFG := isGalois_cyclicF
  have _ : FiniteDimensional ConicK CyclicF := hFG.1
  have _ : IsGalois ConicK CyclicF := hFG.2
  let ιF : CyclicF →ₐ[ConicK] SeparableClosure ConicK :=
    IsSepClosed.lift (K := ConicK) (L := CyclicF) (M := SeparableClosure ConicK)
  let ι : RatFunc ℂ →ₐ[ConicK] SeparableClosure ConicK := ιF.comp sqEmbK
  let E_F : IntermediateField ConicK (SeparableClosure ConicK) := ιF.fieldRange
  let eF : CyclicF ≃ₐ[ConicK] E_F := AlgEquiv.ofInjectiveField ιF
  have _ : Normal ConicK E_F := Normal.of_algEquiv eF
  have _ : FiniteDimensional ConicK E_F := Module.Finite.equiv eF.toLinearEquiv
  let eGalF : (E_F ≃ₐ[ConicK] E_F) ≃* (CyclicF ≃ₐ[ConicK] CyclicF) :=
    { toFun := fun g => eF.trans (g.trans eF.symm)
      invFun := fun g => eF.symm.trans (g.trans eF)
      left_inv := fun g => by ext x; simp
      right_inv := fun g => by ext x; simp
      map_mul' := fun g₁ g₂ => by ext x; simp }
  let ρF : (SeparableClosure ConicK ≃ₐ[ConicK] SeparableClosure ConicK) →*
      (CyclicF ≃ₐ[ConicK] CyclicF) :=
    eGalF.toMonoidHom.comp (AlgEquiv.restrictNormalHom (F := ConicK) E_F)
  have hρF_cont : Continuous ρF := by
    change Continuous (fun g => eGalF (AlgEquiv.restrictNormalHom (F := ConicK) E_F g))
    exact continuous_of_discreteTopology.comp (InfiniteGalois.restrictNormalHom_continuous E_F)
  have hρF_spec : ∀ (g : SeparableClosure ConicK ≃ₐ[ConicK] SeparableClosure ConicK) (x : CyclicF),
      g (ιF x) = ιF (ρF g x) := by
    intro g x
    have h1 : ((g.restrictNormal E_F (eF x) : E_F) : SeparableClosure ConicK) = g (ιF x) :=
      AlgEquiv.restrictNormal_commutes g E_F (eF x)
    have h3 : ιF (ρF g x) = ((g.restrictNormal E_F (eF x) : E_F) : SeparableClosure ConicK) := by
      have he : ∀ y : E_F, ιF (eF.symm y) = (y : SeparableClosure ConicK) := fun y =>
        congrArg Subtype.val (eF.apply_symm_apply y)
      exact he (g.restrictNormal E_F (eF x))
    exact h1.symm.trans h3.symm
  let ρ : (SeparableClosure ConicK ≃ₐ[ConicK] SeparableClosure ConicK) →* (ℂ ≃ₐ[ℝ] ℂ) :=
    piCyclicF.comp ρF
  have hρ_cont : Continuous ρ := by
    change Continuous (fun g => piCyclicF (ρF g))
    exact continuous_of_discreteTopology.comp hρF_cont
  have hord := tauCyclicF_order4
  have hρ_spec : ∀ (g : SeparableClosure ConicK ≃ₐ[ConicK] SeparableClosure ConicK) (c : ℂ),
      g (ι (algebraMap ℂ (RatFunc ℂ) c)) = ι (algebraMap ℂ (RatFunc ℂ) (ρ g c)) := by
    intro g c
    change g (ιF (sqEmbK (RatFunc.C c))) = ιF (sqEmbK (RatFunc.C (piCyclicF (ρF g) c)))
    rw [hρF_spec g]
    congr 1
    rcases cyclicF_gal_cases (ρF g) with h | h | h | h
    · rw [h]; simp [piCyclicF]
    · rw [h]
      have hπt : piCyclicF tauCyclicF = Complex.conjAe := by
        simp [piCyclicF, hord.2.2.1, hord.2.2.2.2.2.1.symm]
      rw [hπt, tauCyclicF_sqEmbK, sigmaConic_C, Complex.conjAe_coe]
    · rw [h]
      have hπ2 : piCyclicF (tauCyclicF ^ 2) = 1 := by simp [piCyclicF]
      rw [hπ2, AlgEquiv.one_apply, pow_two, AlgEquiv.mul_apply,
        tauCyclicF_sqEmbK, tauCyclicF_sqEmbK, sigmaConic_sq]
    · rw [h]
      have hπ3 : piCyclicF (tauCyclicF ^ 3) = Complex.conjAe := by
        simp [piCyclicF, hord.2.2.2.1, hord.2.2.2.2.2.2]
      rw [hπ3, Complex.conjAe_coe,
        show tauCyclicF ^ 3 = tauCyclicF * (tauCyclicF * tauCyclicF) by rw [pow_succ', pow_two],
        AlgEquiv.mul_apply, AlgEquiv.mul_apply,
        tauCyclicF_sqEmbK, tauCyclicF_sqEmbK, tauCyclicF_sqEmbK, sigmaConic_sq, sigmaConic_C]
  refine ⟨ι, ρ, hρ_cont, hρ_spec, ?_⟩
  have hcomp :=
    contCohomologyMap_comp ρF hρF_cont piCyclicF continuous_of_discreteTopology 2 c2Class
  have hpi0 := piCyclicF_kills_c2
  dsimp only [ρ]
  rw [hcomp, hpi0, map_zero]

/-! ### Module 4: Vanishing of `H^1_nr(ℂ(u)/ℂ, ZMod 2)` -/

/-- The discrete valuation ring `ℂ[u]_{(u - a)}` inside `RatFunc ℂ` for any `a : ℂ`. -/
def dvrAt (a : ℂ) : ValuationSubring (RatFunc ℂ) where
  carrier := { x : RatFunc ℂ | ∃ (p q : Polynomial ℂ), q.eval a ≠ 0 ∧
    x = algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q }
  mul_mem' := by
    rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * p₂, q₁ * q₂, by simp [Polynomial.eval_mul, hq₁, hq₂], ?_⟩
    simp only [map_mul]
    ring
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by simp [Polynomial.eval_mul, hq₁, hq₂], ?_⟩
    have h1 : algebraMap (Polynomial ℂ) (RatFunc ℂ) q₁ ≠ 0 :=
      RatFunc.algebraMap_ne_zero (fun h => hq₁ (by rw [h, Polynomial.eval_zero]))
    have h2 : algebraMap (Polynomial ℂ) (RatFunc ℂ) q₂ ≠ 0 :=
      RatFunc.algebraMap_ne_zero (fun h => hq₂ (by rw [h, Polynomial.eval_zero]))
    simp only [map_add, map_mul]
    field_simp [h1, h2]
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    refine ⟨-p, q, hq, ?_⟩
    rw [map_neg]
    ring
  mem_or_inv_mem' x := by
    by_cases hx : x = 0
    · left; rw [hx]; exact ⟨0, 1, by simp, by simp⟩
    · have hnum_ne : x.num ≠ 0 := by
        intro h0
        apply hx
        rw [← RatFunc.num_div_denom x, h0, map_zero, zero_div]
      have hden_ne : x.denom ≠ 0 := RatFunc.denom_ne_zero x
      obtain ⟨p₀, hp, hndvd_p⟩ := x.num.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hnum_ne a
      obtain ⟨q₀, hq, hndvd_q⟩ := x.denom.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hden_ne a
      have hp₀_a : p₀.eval a ≠ 0 := fun h => hndvd_p (Polynomial.dvd_iff_isRoot.mpr h)
      have hq₀_a : q₀.eval a ≠ 0 := fun h => hndvd_q (Polynomial.dvd_iff_isRoot.mpr h)
      have hπ_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - Polynomial.C a) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a)
      set m := x.num.rootMultiplicity a
      set n := x.denom.rootMultiplicity a
      rcases le_total n m with hnm | hmn
      · left
        refine ⟨(Polynomial.X - Polynomial.C a) ^ (m - n) * p₀, q₀, hq₀_a, ?_⟩
        rw [← RatFunc.num_div_denom x, hp, hq]
        simp only [map_mul, map_pow]
        have hpow : (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - Polynomial.C a)) ^ m =
            (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - Polynomial.C a)) ^ (m - n) *
            (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - Polynomial.C a)) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hnm]
        rw [hpow]
        have hq₀_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) q₀ ≠ 0 :=
          RatFunc.algebraMap_ne_zero (fun h => hq₀_a (by rw [h, Polynomial.eval_zero]))
        field_simp [pow_ne_zero n hπ_ne, hq₀_ne]
      · right
        refine ⟨(Polynomial.X - Polynomial.C a) ^ (n - m) * q₀, p₀, hp₀_a, ?_⟩
        rw [← RatFunc.num_div_denom x, inv_div, hp, hq]
        simp only [map_mul, map_pow]
        have hpow : (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - Polynomial.C a)) ^ n =
            (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - Polynomial.C a)) ^ (n - m) *
            (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - Polynomial.C a)) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hmn]
        rw [hpow]
        have hp₀_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) p₀ ≠ 0 :=
          RatFunc.algebraMap_ne_zero (fun h => hp₀_a (by rw [h, Polynomial.eval_zero]))
        field_simp [pow_ne_zero m hπ_ne, hp₀_ne]

lemma dvrAt_contains_C (a c : ℂ) : algebraMap ℂ (RatFunc ℂ) c ∈ dvrAt a :=
  ⟨Polynomial.C c, 1, by simp, by simp [RatFunc.algebraMap_C]⟩

lemma dvrAt_isUnit_iff (a : ℂ) (z : dvrAt a) (p q : Polynomial ℂ) (hq : q.eval a ≠ 0)
    (hz : (z : RatFunc ℂ) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q) :
    IsUnit z ↔ p.eval a ≠ 0 := by
  constructor
  · rintro ⟨⟨z₁, z₂, h12, _⟩, rfl⟩ hp0
    rcases z₂.2 with ⟨p', q', hq', hz₂⟩
    have hmul : (z₁ : RatFunc ℂ) * (z₂ : RatFunc ℂ) = 1 := congrArg Subtype.val h12
    rw [hz, hz₂] at hmul
    have hq_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 :=
      RatFunc.algebraMap_ne_zero (fun h => hq (by rw [h, Polynomial.eval_zero]))
    have hq'_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) q' ≠ 0 :=
      RatFunc.algebraMap_ne_zero (fun h => hq' (by rw [h, Polynomial.eval_zero]))
    have hclear : algebraMap (Polynomial ℂ) (RatFunc ℂ) (p * p') =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (q * q') := by
      simp only [map_mul]
      field_simp [hq_ne, hq'_ne] at hmul
      exact hmul
    have hpoly := RatFunc.algebraMap_injective ℂ hclear
    have hev := congrArg (Polynomial.eval a) hpoly
    simp only [Polynomial.eval_mul, hp0, zero_mul] at hev
    exact mul_ne_zero hq hq' hev.symm
  · intro hp
    have hq_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 :=
      RatFunc.algebraMap_ne_zero (fun h => hq (by rw [h, Polynomial.eval_zero]))
    have hp_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) p ≠ 0 :=
      RatFunc.algebraMap_ne_zero (fun h => hp (by rw [h, Polynomial.eval_zero]))
    let w : dvrAt a :=
      ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) q / algebraMap (Polynomial ℂ) (RatFunc ℂ) p,
        ⟨q, p, hp, rfl⟩⟩
    refine isUnit_iff_exists_inv.mpr ⟨w, ?_⟩
    apply Subtype.ext
    change (z : RatFunc ℂ) * (w : RatFunc ℂ) = 1
    rw [hz]
    change (algebraMap _ _ p / algebraMap _ _ q) * (algebraMap _ _ q / algebraMap _ _ p) = 1
    field_simp [hp_ne, hq_ne]

lemma dvrAt_isDVR (a : ℂ) : IsDiscreteValuationRing (dvrAt a) := by
  let π : dvrAt a :=
    ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - Polynomial.C a),
      ⟨Polynomial.X - Polynomial.C a, 1, by simp, by simp⟩⟩
  have hπ_irr : Irreducible π := by
    refine ⟨?_, ?_⟩
    · intro hu
      have hne := (dvrAt_isUnit_iff a π (Polynomial.X - Polynomial.C a) 1 (by simp)
        (by simp [π])).mp hu
      exact hne (by simp)
    · intro u v huv
      rcases u.2 with ⟨p₁, q₁, hq₁, hu_eq⟩
      rcases v.2 with ⟨p₂, q₂, hq₂, hv_eq⟩
      have hval : (π : RatFunc ℂ) = (u : RatFunc ℂ) * (v : RatFunc ℂ) :=
        congrArg Subtype.val huv
      rw [hu_eq, hv_eq] at hval
      have hq₁_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) q₁ ≠ 0 :=
        RatFunc.algebraMap_ne_zero (fun h => hq₁ (by rw [h, Polynomial.eval_zero]))
      have hq₂_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) q₂ ≠ 0 :=
        RatFunc.algebraMap_ne_zero (fun h => hq₂ (by rw [h, Polynomial.eval_zero]))
      have hclear : algebraMap (Polynomial ℂ) (RatFunc ℂ)
            ((Polynomial.X - Polynomial.C a) * q₁ * q₂) =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (p₁ * p₂) := by
        simp only [map_mul]
        change (π : RatFunc ℂ) * _ * _ = _
        rw [hval]
        field_simp [hq₁_ne, hq₂_ne]
      have hpoly := RatFunc.algebraMap_injective ℂ hclear
      have hq1_ne0 : q₁ ≠ 0 := fun h => hq₁ (by rw [h, Polynomial.eval_zero])
      have hq2_ne0 : q₂ ≠ 0 := fun h => hq₂ (by rw [h, Polynomial.eval_zero])
      have hlhs_ne : (Polynomial.X - Polynomial.C a) * q₁ * q₂ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero a) hq1_ne0) hq2_ne0
      have hrhs_ne : p₁ * p₂ ≠ 0 := hpoly ▸ hlhs_ne
      have hmult := congrArg (Polynomial.rootMultiplicity a) hpoly
      rw [Polynomial.rootMultiplicity_mul hlhs_ne,
        Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a) hq1_ne0),
        Polynomial.rootMultiplicity_mul hrhs_ne,
        Polynomial.rootMultiplicity_X_sub_C_self,
        Polynomial.rootMultiplicity_eq_zero hq₁,
        Polynomial.rootMultiplicity_eq_zero hq₂] at hmult
      simp only [add_zero] at hmult
      have h0 : p₁.rootMultiplicity a = 0 ∨ p₂.rootMultiplicity a = 0 := by omega
      rcases h0 with h1 | h2
      · left
        have hp1_ne : p₁ ≠ 0 := left_ne_zero_of_mul hrhs_ne
        have hp1_a : p₁.eval a ≠ 0 := fun h =>
          by
            have hpos := (Polynomial.rootMultiplicity_pos hp1_ne).mpr h
            omega
        exact (dvrAt_isUnit_iff a u p₁ q₁ hq₁ hu_eq).mpr hp1_a
      · right
        have hp2_ne : p₂ ≠ 0 := right_ne_zero_of_mul hrhs_ne
        have hp2_a : p₂.eval a ≠ 0 := fun h =>
          by
            have hpos := (Polynomial.rootMultiplicity_pos hp2_ne).mpr h
            omega
        exact (dvrAt_isUnit_iff a v p₂ q₂ hq₂ hv_eq).mpr hp2_a
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨π, hπ_irr, ?_⟩
  intro z hz
  rcases z.2 with ⟨p, q, hq, hz_eq⟩
  have hp_ne : p ≠ 0 := by
    intro h0
    apply hz
    apply Subtype.ext
    rw [hz_eq, h0, map_zero, zero_div]
    rfl
  obtain ⟨p₀, hp_fac, hndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp_ne a
  have hp₀_a : p₀.eval a ≠ 0 := fun h => hndvd (Polynomial.dvd_iff_isRoot.mpr h)
  let u : dvrAt a :=
    ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) p₀ / algebraMap (Polynomial ℂ) (RatFunc ℂ) q,
      ⟨p₀, q, hq, rfl⟩⟩
  have hu : IsUnit u := (dvrAt_isUnit_iff a u p₀ q hq rfl).mpr hp₀_a
  refine ⟨p.rootMultiplicity a, ⟨hu.unit, ?_⟩⟩
  apply Subtype.ext
  change (π : RatFunc ℂ) ^ (p.rootMultiplicity a) * (u : RatFunc ℂ) = (z : RatFunc ℂ)
  conv_rhs => rw [hz_eq, hp_fac]
  simp only [π, u, map_mul, map_pow]
  ring

lemma dvrAt_residue_C (a : ℂ) (x : RatFunc ℂ) (hx : x ∈ dvrAt a) :
    ∃ c : ℂ, x - RatFunc.C c ∈ (dvrAt a).nonunits := by
  rcases hx with ⟨p, q, hq, rfl⟩
  let c : ℂ := p.eval a / q.eval a
  refine ⟨c, ?_⟩
  have hmem : algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q -
      RatFunc.C c ∈ dvrAt a :=
    (dvrAt a).sub_mem ⟨p, q, hq, rfl⟩ (dvrAt_contains_C a c)
  have hq_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 :=
    RatFunc.algebraMap_ne_zero (fun h => hq (by rw [h, Polynomial.eval_zero]))
  have heq : (⟨_ - RatFunc.C c, hmem⟩ : dvrAt a).1 =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (p - Polynomial.C c * q) /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q := by
    simp only [map_sub, map_mul, RatFunc.algebraMap_C]
    field_simp [hq_ne]
  have hnotUnit : ¬ IsUnit (⟨_ - RatFunc.C c, hmem⟩ : dvrAt a) := by
    rw [dvrAt_isUnit_iff a _ (p - Polynomial.C c * q) q hq heq]
    push Not
    simp [c, hq]
  exact ValuationSubring.coe_mem_nonunits_iff.mpr
    ((IsLocalRing.mem_maximalIdeal _).mpr hnotUnit)

/-- If a valuation subring `R` of `RatFunc ℂ` contains `ℂ` and has residue field `ℂ`,
then for every extension `Rtilde` of `R` to `SeparableClosure (RatFunc ℂ)`, the inertia
subgroup equals the entire decomposition subgroup (`I_{Rtilde} = D_{Rtilde}`). -/
lemma inertia_eq_top_of_residue_C (R : ValuationSubring (RatFunc ℂ))
    (hC : ∀ c : ℂ, RatFunc.C c ∈ R)
    (hRes : ∀ x ∈ R, ∃ c : ℂ, x - RatFunc.C c ∈ R.nonunits)
    (Rtilde : ValuationSubring (SeparableClosure (RatFunc ℂ)))
    (hExt : ∀ x : RatFunc ℂ, algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) x ∈ Rtilde ↔
      x ∈ R) :
    Rtilde.inertiaSubgroup (RatFunc ℂ) = ⊤ := by
  have hExt_nu : ∀ x : RatFunc ℂ, x ∈ R.nonunits →
      algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) x ∈ Rtilde.nonunits := by
    intro x hx
    rw [ValuationSubring.mem_nonunits_iff_or] at hx ⊢
    rcases hx with rfl | hinv
    · left; exact map_zero _
    · right
      rw [← map_inv₀, hExt]
      exact hinv
  have hRtilde_C : ∀ c : ℂ, algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ))
      (RatFunc.C c) ∈ Rtilde := fun c => (hExt _).mpr (hC c)
  rw [eq_top_iff]
  intro g _
  change (MulSemiringAction.toRingAut (Rtilde.decompositionSubgroup (RatFunc ℂ))
    (IsLocalRing.ResidueField Rtilde)) g = 1
  ext r
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
  -- Prove `∃ c : ℂ, x.1 - algebraMap _ _ (RatFunc.C c) ∈ Rtilde.nonunits`.
  have hx_res : ∃ c : ℂ, x.1 -
      algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) (RatFunc.C c) ∈ Rtilde.nonunits := by
    let p : Polynomial (RatFunc ℂ) := minpoly (RatFunc ℂ) x.1
    have hp_ne : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x.1)
    have hsup : p.support.Nonempty := Polynomial.support_nonempty.mpr hp_ne
    obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image p.support
      (fun i => R.valuation (p.coeff i)) hsup
    have hpj_ne : p.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj_mem
    let b : ℕ → RatFunc ℂ := fun i => p.coeff i / p.coeff j
    have hb_mem : ∀ i ∈ p.support, b i ∈ R := by
      intro i hi
      rw [← ValuationSubring.valuation_le_one_iff]
      dsimp only [b]
      rw [map_div₀]
      have hpos : R.valuation (p.coeff j) ≠ 0 := by
        simpa [Valuation.zero_iff] using hpj_ne
      exact div_le_one_of_le₀ (hj_max i hi) zero_le
    have hbj : b j = 1 := div_self hpj_ne
    have hb_sum : Finset.sum p.support (fun i =>
        algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) (b i) * x.1 ^ i) = 0 := by
      have haev : Polynomial.aeval x.1 p = 0 := minpoly.aeval (RatFunc ℂ) x.1
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at haev
      have hdiv := congrArg
        (fun z => (algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) (p.coeff j))⁻¹ * z) haev
      rw [mul_zero, Finset.mul_sum] at hdiv
      rw [← hdiv]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [b]
      rw [map_div₀, div_eq_inv_mul, mul_assoc]
    have hchoose : ∀ i : ℕ, ∃ c : ℂ,
        (i ∈ p.support → b i - RatFunc.C c ∈ R.nonunits) ∧ (i = j → c = 1) := by
      intro i
      by_cases hij : i = j
      · refine ⟨1, fun _ => ?_, fun _ => rfl⟩
        rw [hij, hbj, map_one, sub_self]
        exact R.nonunits.zero_mem
      · by_cases hi : i ∈ p.support
        · obtain ⟨c, hc⟩ := hRes (b i) (hb_mem i hi)
          exact ⟨c, fun _ => hc, fun h => absurd h hij⟩
        · exact ⟨0, fun h => absurd h hi, fun h => absurd h hij⟩
    choose cFun hc_nu hc_j using hchoose
    let q : Polynomial ℂ := Finset.sum p.support fun i => Polynomial.monomial i (cFun i)
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hcoeff : q.coeff j = 0 := by rw [hq0, Polynomial.coeff_zero]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j] at hcoeff
      · simp [hc_j j rfl] at hcoeff
      · intro i _ hij; simp [Polynomial.coeff_monomial, hij]
      · intro hj; exact absurd hj_mem hj
    let ιC : ℂ →+* SeparableClosure (RatFunc ℂ) :=
      (algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ))).comp RatFunc.C
    have hq_eval_nu : Polynomial.eval₂ ιC x.1 q ∈ Rtilde.nonunits := by
      have hsum : Polynomial.eval₂ ιC x.1 q =
          Finset.sum p.support (fun i =>
            -(algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) (b i - RatFunc.C (cFun i)) *
              x.1 ^ i)) := by
        have h1 : Polynomial.eval₂ ιC x.1 q =
            Finset.sum p.support (fun i => ιC (cFun i) * x.1 ^ i) := by
          simp only [q, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
        rw [h1, ← sub_zero (Finset.sum p.support fun i => ιC (cFun i) * x.1 ^ i), ← hb_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [ιC, RingHom.comp_apply, map_sub]
        ring
      rw [hsum]
      refine Rtilde.nonunits.sum_mem fun i hi => ?_
      refine Rtilde.nonunits.neg_mem ?_
      have hnu := hExt_nu (b i - RatFunc.C (cFun i)) ((hc_nu i) hi)
      have hxpow : x.1 ^ i ∈ Rtilde := Rtilde.pow_mem x.2 i
      rw [ValuationSubring.mem_nonunits_iff] at hnu ⊢
      rw [map_mul]
      calc Rtilde.valuation (algebraMap (RatFunc ℂ) _ (b i - RatFunc.C (cFun i))) *
            Rtilde.valuation (x.1 ^ i)
          ≤ Rtilde.valuation (algebraMap (RatFunc ℂ) _ (b i - RatFunc.C (cFun i))) * 1 :=
            mul_le_mul_right ((Rtilde.valuation_le_one_iff _).mpr hxpow) _
        _ < 1 := by simpa using hnu
    have hsplits : q.Splits := IsAlgClosed.splits q
    have hprod := hsplits.eq_prod_roots
    have hprod_eval : Polynomial.eval₂ ιC x.1 q =
        ιC q.leadingCoeff * (q.roots.map fun a => x.1 - ιC a).prod := by
      conv_lhs => rw [hprod]
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_multiset_prod,
        Multiset.map_map]
      congr 2
      exact Multiset.map_congr rfl fun a _ => by simp
    rw [hprod_eval] at hq_eval_nu
    have hlead_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hprod_nu : (q.roots.map fun a => x.1 - ιC a).prod ∈ Rtilde.nonunits := by
      have hinv_mem : ιC q.leadingCoeff⁻¹ ∈ Rtilde := hRtilde_C q.leadingCoeff⁻¹
      have hmul : ιC q.leadingCoeff⁻¹ * (ιC q.leadingCoeff *
          (q.roots.map fun a => x.1 - ιC a).prod) ∈ Rtilde.nonunits := by
        rw [ValuationSubring.mem_nonunits_iff] at hq_eval_nu ⊢
        rw [map_mul]
        calc Rtilde.valuation (ιC q.leadingCoeff⁻¹) * Rtilde.valuation _
            ≤ 1 * Rtilde.valuation _ :=
              mul_le_mul_left ((Rtilde.valuation_le_one_iff _).mpr hinv_mem) _
          _ < 1 := by rw [one_mul]; exact hq_eval_nu
      have hcancel : ιC q.leadingCoeff⁻¹ * ιC q.leadingCoeff = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hlead_ne, map_one]
      rw [← mul_assoc, hcancel, one_mul] at hmul
      exact hmul
    -- A product of elements of `Rtilde` lies in `Rtilde.nonunits` iff one factor does.
    have hfactor : ∀ s : Multiset ℂ,
        (s.map fun a => x.1 - ιC a).prod ∈ Rtilde.nonunits →
        ∃ a ∈ s, x.1 - ιC a ∈ Rtilde.nonunits := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro h1
        simp only [Multiset.map_zero, Multiset.prod_zero] at h1
        exact absurd (Rtilde.mem_nonunits_iff.mp h1) (by simp)
      | cons a s ih =>
        intro h
        simp only [Multiset.map_cons, Multiset.prod_cons] at h
        have hmem_a : x.1 - ιC a ∈ Rtilde := Rtilde.sub_mem x.2 (hRtilde_C a)
        have hmem_s : (s.map fun b => x.1 - ιC b).prod ∈ Rtilde := by
          refine Rtilde.toSubring.multiset_prod_mem _ ?_
          intro y hy
          rcases Multiset.mem_map.mp hy with ⟨b, _, rfl⟩
          exact Rtilde.sub_mem x.2 (hRtilde_C b)
        have hprime : (IsLocalRing.maximalIdeal Rtilde).IsPrime := inferInstance
        have hmul_max : (⟨x.1 - ιC a, hmem_a⟩ : Rtilde) *
            ⟨(s.map fun b => x.1 - ιC b).prod, hmem_s⟩ ∈ IsLocalRing.maximalIdeal Rtilde :=
          ValuationSubring.coe_mem_nonunits_iff.mp h
        rcases hprime.mem_or_mem hmul_max with ha | hs
        · exact ⟨a, Multiset.mem_cons_self a s, ValuationSubring.coe_mem_nonunits_iff.mpr ha⟩
        · obtain ⟨b, hb, hbn⟩ := ih (ValuationSubring.coe_mem_nonunits_iff.mpr hs)
          exact ⟨b, Multiset.mem_cons_of_mem hb, hbn⟩
    obtain ⟨c, _, hc⟩ := hfactor q.roots hprod_nu
    exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := hx_res
  change IsLocalRing.residue Rtilde (g • x) = IsLocalRing.residue Rtilde x
  rw [← sub_eq_zero]
  change IsLocalRing.residue Rtilde ((g • x) - x) = 0
  rw [IsLocalRing.residue_eq_zero_iff]
  apply ValuationSubring.coe_mem_nonunits_iff.mp
  change g.1 x.1 - x.1 ∈ Rtilde.nonunits
  have hfix : g.1 (algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) (RatFunc.C c)) =
      algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) (RatFunc.C c) :=
    g.1.commutes (RatFunc.C c)
  have hdiff : g.1 x.1 - x.1 =
      g.1 (x.1 - algebraMap (RatFunc ℂ) _ (RatFunc.C c)) -
      (x.1 - algebraMap (RatFunc ℂ) _ (RatFunc.C c)) := by
    rw [map_sub, hfix]; ring
  rw [hdiff]
  refine Rtilde.nonunits.sub_mem ?_ hc
  rw [ValuationSubring.mem_nonunits_iff_or] at hc ⊢
  rcases hc with h0 | hinv
  · left; rw [h0, map_zero]
  · right
    intro hmem
    apply hinv
    have h1 := ValuationSubring.smul_mem_pointwise_smul g.1.symm _ Rtilde hmem
    have hg : g.1.symm • Rtilde = Rtilde := by
      have : g.1 • Rtilde = Rtilde := g.2
      calc g.1.symm • Rtilde = g.1.symm • (g.1 • Rtilde) := by rw [this]
        _ = Rtilde := by
            rw [← mul_smul, show g.1.symm * g.1 = 1 from inv_mul_cancel g.1, one_smul]
    rw [hg] at h1
    change g.1.symm ((g.1 (x.1 - algebraMap (RatFunc ℂ) _ (RatFunc.C c)))⁻¹) ∈ Rtilde at h1
    rwa [map_inv₀, g.1.symm_apply_apply] at h1

/-- Incomparability of valuation subrings lying over the same valuation subring in any
algebraic field extension `F / E`. -/
lemma valuationSubring_incomparable {E F : Type*} [Field E] [Field F] [Algebra E F]
    [Algebra.IsAlgebraic E F] (V W : ValuationSubring F) (hVW : V ≤ W)
    (hEq : ∀ x : E, algebraMap E F x ∈ V ↔ algebraMap E F x ∈ W) :
    V = W := by
  apply le_antisymm hVW
  intro x hxW
  by_contra hxV
  have hx0 : x ≠ 0 := fun h => hxV (h ▸ V.zero_mem)
  set y : F := x⁻¹
  have hy_nu : y ∈ V.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff_or]
    right
    simpa [y] using hxV
  let R_E : ValuationSubring E :=
    { carrier := { e : E | algebraMap E F e ∈ V }
      mul_mem' := fun ha hb => by
        show algebraMap E F (_ * _) ∈ V; rw [map_mul]; exact V.toSubring.mul_mem ha hb
      one_mem' := by show algebraMap E F 1 ∈ V; rw [map_one]; exact V.one_mem
      add_mem' := fun ha hb => by
        show algebraMap E F (_ + _) ∈ V; rw [map_add]; exact V.toSubring.add_mem ha hb
      zero_mem' := by show algebraMap E F 0 ∈ V; rw [map_zero]; exact V.zero_mem
      neg_mem' := fun ha => by
        show algebraMap E F (-_) ∈ V; rw [map_neg]; exact V.toSubring.neg_mem ha
      mem_or_inv_mem' := fun e => by
        simpa [map_inv₀] using V.mem_or_inv_mem (algebraMap E F e) }
  let p : Polynomial E := minpoly E x
  have hp_ne : p ≠ 0 := minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hsup : p.support.Nonempty := Polynomial.support_nonempty.mpr hp_ne
  obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image p.support
    (fun i => R_E.valuation (p.coeff i)) hsup
  have hpj_ne : p.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj_mem
  let b : ℕ → E := fun i => p.coeff i / p.coeff j
  have hb_mem : ∀ i ∈ p.support, b i ∈ R_E := by
    intro i hi
    rw [← ValuationSubring.valuation_le_one_iff]
    dsimp only [b]
    rw [map_div₀]
    exact div_le_one_of_le₀ (hj_max i hi) zero_le
  have hbj : b j = 1 := div_self hpj_ne
  have hbj_not_nu : b j ∉ R_E.nonunits := by
    rw [hbj, ValuationSubring.mem_nonunits_iff]
    simp
  let S_unit : Finset ℕ := p.support.filter fun i => b i ∉ R_E.nonunits
  have hS_ne : S_unit.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj_mem, hbj_not_nu⟩⟩
  let k : ℕ := S_unit.max' hS_ne
  have hk_mem : k ∈ S_unit := Finset.max'_mem S_unit hS_ne
  have hk_sup : k ∈ p.support := (Finset.mem_filter.mp hk_mem).1
  have hk_not_nu : b k ∉ R_E.nonunits := (Finset.mem_filter.mp hk_mem).2
  have hb_sum : Finset.sum p.support (fun i => algebraMap E F (b i) * x ^ i) = 0 := by
    have haev : Polynomial.aeval x p = 0 := minpoly.aeval E x
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at haev
    have hdiv := congrArg (fun z => (algebraMap E F (p.coeff j))⁻¹ * z) haev
    rw [mul_zero, Finset.mul_sum] at hdiv
    rw [← hdiv]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [b]
    rw [map_div₀, div_eq_inv_mul, mul_assoc]
  have hmul_yk : Finset.sum p.support (fun i => algebraMap E F (b i) * x ^ i * y ^ k) = 0 := by
    have := congrArg (fun z => z * y ^ k) hb_sum
    rw [zero_mul, Finset.sum_mul] at this
    exact this
  have hbk_eq : algebraMap E F (b k) =
      -(Finset.sum (p.support.erase k) fun i => algebraMap E F (b i) * x ^ i * y ^ k) := by
    have hsplit := Finset.add_sum_erase p.support
      (fun i => algebraMap E F (b i) * x ^ i * y ^ k) hk_sup
    rw [hmul_yk] at hsplit
    have hxy : x ^ k * y ^ k = 1 := by
      dsimp only [y]
      rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
    have hterm : algebraMap E F (b k) * x ^ k * y ^ k = algebraMap E F (b k) := by
      rw [mul_assoc, hxy, mul_one]
    rw [hterm] at hsplit
    exact eq_neg_of_add_eq_zero_left hsplit
  have hbk_nu : algebraMap E F (b k) ∈ V.nonunits := by
    rw [hbk_eq]
    refine V.nonunits.neg_mem (V.nonunits.sum_mem fun i hi => ?_)
    have hi_ne : i ≠ k := (Finset.mem_erase.mp hi).1
    have hi_sup : i ∈ p.support := (Finset.mem_erase.mp hi).2
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · -- `i < k`: `x^i * y^k = y^(k - i) ∈ V.nonunits` and `b i ∈ V`.
      have hpow : x ^ i * y ^ k = y ^ (k - i) := by
        have hk_eq : k = i + (k - i) := (Nat.add_sub_cancel' (le_of_lt hlt)).symm
        conv_lhs => rw [hk_eq, pow_add]
        dsimp only [y]
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, one_mul]
      rw [mul_assoc, hpow]
      have hbi_V : algebraMap E F (b i) ∈ V := hb_mem i hi_sup
      have hy_pow : y ^ (k - i) ∈ V.nonunits := by
        have hpos : 0 < k - i := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - i ≠ 0)
        rw [hm, pow_succ]
        have hyV : y ^ m ∈ V := V.pow_mem (ValuationSubring.nonunits_le hy_nu) m
        rw [ValuationSubring.mem_nonunits_iff] at hy_nu ⊢
        rw [map_mul]
        calc V.valuation (y ^ m) * V.valuation y ≤ 1 * V.valuation y :=
              mul_le_mul_left ((V.valuation_le_one_iff _).mpr hyV) _
          _ < 1 := by simpa using hy_nu
      rw [ValuationSubring.mem_nonunits_iff] at hy_pow ⊢
      rw [map_mul]
      calc V.valuation (algebraMap E F (b i)) * V.valuation (y ^ (k - i))
          ≤ 1 * V.valuation (y ^ (k - i)) :=
            mul_le_mul_left ((V.valuation_le_one_iff _).mpr hbi_V) _
        _ < 1 := by simpa using hy_pow
    · -- `i > k`: `b i ∈ R_E.nonunits`, so `b i ∈ W.nonunits`, and `x^i * y^k = x^(i - k) ∈ W`.
      have hbi_nu : b i ∈ R_E.nonunits := by
        by_contra hnot
        have hi_S : i ∈ S_unit := Finset.mem_filter.mpr ⟨hi_sup, hnot⟩
        have hle := Finset.le_max' S_unit i hi_S
        omega
      have hbi_W_nu : algebraMap E F (b i) ∈ W.nonunits := by
        rw [ValuationSubring.mem_nonunits_iff_or] at hbi_nu ⊢
        rcases hbi_nu with h0 | hinv
        · left; rw [h0, map_zero]
        · right
          rw [← map_inv₀, ← hEq]
          exact hinv
      have hpow : x ^ i * y ^ k = x ^ (i - k) := by
        have hi_eq : i = (i - k) + k := (Nat.sub_add_cancel (le_of_lt hgt)).symm
        conv_lhs => rw [hi_eq, pow_add]
        dsimp only [y]
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, mul_one]
      rw [mul_assoc, hpow]
      have hx_pow : x ^ (i - k) ∈ W := W.pow_mem hxW (i - k)
      have hprod_W : algebraMap E F (b i) * x ^ (i - k) ∈ W.nonunits := by
        rw [ValuationSubring.mem_nonunits_iff] at hbi_W_nu ⊢
        rw [map_mul]
        calc W.valuation (algebraMap E F (b i)) * W.valuation (x ^ (i - k))
            ≤ W.valuation (algebraMap E F (b i)) * 1 :=
              mul_le_mul_right ((W.valuation_le_one_iff _).mpr hx_pow) _
          _ < 1 := by simpa using hbi_W_nu
      exact (ValuationSubring.nonunits_le_nonunits.mpr hVW) hprod_W
  apply hk_not_nu
  rw [ValuationSubring.mem_nonunits_iff_or] at hbk_nu ⊢
  rcases hbk_nu with h0 | hinv
  · left; exact (algebraMap E F).injective (h0.trans (map_zero _).symm)
  · right
    change algebraMap E F (b k)⁻¹ ∉ V
    rwa [map_inv₀]

/-- Transitivity of `Gal(F / E)` on valuation subrings of `F` containing `ℂ` and lying over
the same valuation subring of `E`, for any finite Galois extension `F / E` over `ℂ`. -/
lemma finite_galois_valuationSubring_transitive {E F : Type*} [Field E] [Field F]
    [Algebra E F] [FiniteDimensional E F] [IsGalois E F]
    [Algebra ℂ E] [Algebra ℂ F] [IsScalarTower ℂ E F]
    (B₁ B₂ : ValuationSubring F)
    (hC₁ : ∀ c : ℂ, algebraMap ℂ F c ∈ B₁)
    (hC₂ : ∀ c : ℂ, algebraMap ℂ F c ∈ B₂)
    (hEq : ∀ x : E, algebraMap E F x ∈ B₁ ↔ algebraMap E F x ∈ B₂) :
    ∃ σ : F ≃ₐ[E] F, σ • B₁ = B₂ := by
  have : Fintype (F ≃ₐ[E] F) := Fintype.ofFinite (F ≃ₐ[E] F)
  -- Step 1: Define `A = ⋂ τ, τ • B₁` and prove `A ≤ B₂`.
  let A : Subring F := ⨅ τ : F ≃ₐ[E] F, (τ • B₁).toSubring
  have hmem_A : ∀ x : F, x ∈ A ↔ ∀ τ : F ≃ₐ[E] F, τ x ∈ B₁ := by
    intro x
    simp only [A, Subring.mem_iInf, ValuationSubring.mem_toSubring,
      ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    constructor
    · intro h τ
      simpa [AlgEquiv.smul_def] using h τ.symm
    · intro h τ
      simpa [AlgEquiv.smul_def] using h τ.symm
  have hA_le_B2 : A ≤ B₂.toSubring := by
    intro x hx
    by_contra hx2
    have hx0 : x ≠ 0 := fun h => hx2 (h ▸ B₂.zero_mem)
    let f : Polynomial F := Finset.univ.prod fun τ : F ≃ₐ[E] F =>
      Polynomial.X - Polynomial.C (τ x)
    have hf_monic : f.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun τ _ => Polynomial.monic_X_sub_C (τ x)
    have hf_deg : f.natDegree = Fintype.card (F ≃ₐ[E] F) := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun τ _ => Polynomial.monic_X_sub_C (τ x)]
      simp
    have hf_eval : f.eval x = 0 := by
      simp only [f, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (1 : F ≃ₐ[E] F)) (by simp)
    have hf_inv : ∀ g : F ≃ₐ[E] F, Polynomial.map g.toRingHom f = f := by
      intro g
      simp only [f, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun τ => by simp
    have hf_in_B1 : ∀ n : ℕ, f.coeff n ∈ B₁ := by
      have hpoly : ∀ (s : Finset (F ≃ₐ[E] F)) (n : ℕ),
          (s.prod fun τ => Polynomial.X - Polynomial.C (τ x)).coeff n ∈ B₁ := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro n
          simp only [Finset.prod_empty, Polynomial.coeff_one]
          split_ifs
          · exact B₁.one_mem
          · exact B₁.zero_mem
        | insert τ s hτ ih =>
          intro n
          rw [Finset.prod_insert hτ, Polynomial.coeff_mul]
          refine B₁.toSubring.sum_mem fun p _ => B₁.toSubring.mul_mem ?_ (ih p.2)
          rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
          refine B₁.sub_mem ?_ ?_
          · split_ifs
            · exact B₁.one_mem
            · exact B₁.zero_mem
          · split_ifs
            · exact (hmem_A x).mp hx τ
            · exact B₁.zero_mem
      exact hpoly Finset.univ
    have hf_in_B2 : ∀ n : ℕ, f.coeff n ∈ B₂ := by
      intro n
      have hfix : ∀ g : F ≃ₐ[E] F, g (f.coeff n) = f.coeff n := by
        intro g
        have := congrArg (fun q => q.coeff n) (hf_inv g)
        simpa [Polynomial.coeff_map] using this
      have hmemE : f.coeff n ∈ (algebraMap E F).range :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed (f.coeff n)).mpr hfix
      rcases hmemE with ⟨e, he⟩
      rw [← he]
      exact (hEq e).mp (he.symm ▸ hf_in_B1 n)
    -- Since `x ∉ B₂`, `x⁻¹ ∈ B₂.nonunits`, dividing `f.eval x = 0` by `x^d` contradicts `1 ∉ m`.
    have hy_nu : x⁻¹ ∈ B₂.nonunits := by
      rw [ValuationSubring.mem_nonunits_iff_or]; right; simpa using hx2
    set d := f.natDegree
    have hd_pos : 0 < d := by rw [hf_deg]; exact Fintype.card_pos
    have hsum : f.eval x = x ^ d + Finset.sum (Finset.range d) fun i => f.coeff i * x ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm,
        show f.coeff d = 1 from hf_monic.leadingCoeff, one_mul]
    rw [hf_eval] at hsum
    have h1_eq : (1 : F) =
        -(Finset.sum (Finset.range d) fun i => f.coeff i * (x⁻¹) ^ (d - i)) := by
      have hmul := congrArg (fun z => z * (x⁻¹) ^ d) hsum.symm
      rw [zero_mul, add_mul, Finset.sum_mul, ← mul_pow, mul_inv_cancel₀ hx0, one_pow] at hmul
      have hrewrite : Finset.sum (Finset.range d) (fun i => f.coeff i * x ^ i * (x⁻¹) ^ d) =
          Finset.sum (Finset.range d) (fun i => f.coeff i * (x⁻¹) ^ (d - i)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hid : i ≤ d := le_of_lt (Finset.mem_range.mp hi)
        have hd_eq : d = i + (d - i) := (Nat.add_sub_cancel' hid).symm
        rw [mul_assoc]
        congr 1
        conv_lhs =>
          rw [hd_eq, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, one_mul]
      rw [hrewrite] at hmul
      exact eq_neg_of_add_eq_zero_left hmul
    have h1_nu : (1 : F) ∈ B₂.nonunits := by
      rw [h1_eq]
      refine B₂.nonunits.neg_mem (B₂.nonunits.sum_mem fun i hi => ?_)
      have hid : 0 < d - i := by have := Finset.mem_range.mp hi; omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d - i ≠ 0)
      have hy_pow : (x⁻¹) ^ (d - i) ∈ B₂.nonunits := by
        rw [hm, pow_succ]
        have hyB : (x⁻¹) ^ m ∈ B₂ := B₂.pow_mem (ValuationSubring.nonunits_le hy_nu) m
        rw [ValuationSubring.mem_nonunits_iff] at hy_nu ⊢
        rw [map_mul]
        calc B₂.valuation ((x⁻¹) ^ m) * B₂.valuation x⁻¹ ≤ 1 * B₂.valuation x⁻¹ :=
              mul_le_mul_left ((B₂.valuation_le_one_iff _).mpr hyB) _
          _ < 1 := by simpa using hy_nu
      rw [ValuationSubring.mem_nonunits_iff] at hy_pow ⊢
      rw [map_mul]
      calc B₂.valuation (f.coeff i) * B₂.valuation ((x⁻¹) ^ (d - i))
          ≤ 1 * B₂.valuation ((x⁻¹) ^ (d - i)) :=
            mul_le_mul_left ((B₂.valuation_le_one_iff _).mpr (hf_in_B2 i)) _
        _ < 1 := by simpa using hy_pow
    exact absurd (B₂.mem_nonunits_iff.mp h1_nu) (by simp)
  -- Step 2: Prime avoidance on `Q = m_{B₂} ∩ A ⊆ ⋃ τ, (m_{τ • B₁} ∩ A)`.
  have hA_le_tau : ∀ τ : F ≃ₐ[E] F, A ≤ (τ • B₁).toSubring := fun τ => iInf_le _ τ
  let Q : Ideal A := Ideal.comap (Subring.inclusion hA_le_B2) (IsLocalRing.maximalIdeal B₂)
  let P : (F ≃ₐ[E] F) → Ideal A := fun τ =>
    Ideal.comap (Subring.inclusion (hA_le_tau τ)) (IsLocalRing.maximalIdeal ↥(τ • B₁))
  have hP_prime : ∀ τ : F ≃ₐ[E] F, (P τ).IsPrime := fun τ => Ideal.IsPrime.comap _
  have hQ_sub : (Q : Set A) ⊆ ⋃ τ ∈ (Finset.univ : Finset (F ≃ₐ[E] F)), (P τ : Set A) := by
    intro x hx
    have hx_nu : (x : F) ∈ B₂.nonunits := ValuationSubring.coe_mem_nonunits_iff.mpr hx
    let N : F := Finset.univ.prod fun τ : F ≃ₐ[E] F => τ (x : F)
    have hN_fix : ∀ g : F ≃ₐ[E] F, g N = N := by
      intro g
      simp only [N, map_prod]
      exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun τ => by simp
    obtain ⟨e, he⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed N).mpr hN_fix
    have hN_B2_nu : N ∈ B₂.nonunits := by
      have hsplit := Finset.mul_prod_erase Finset.univ (fun τ : F ≃ₐ[E] F => τ (x : F))
        (Finset.mem_univ (1 : F ≃ₐ[E] F))
      have hrest : (Finset.univ.erase (1 : F ≃ₐ[E] F)).prod
          (fun τ : F ≃ₐ[E] F => τ (x : F)) ∈ B₂ := by
        refine B₂.toSubring.prod_mem fun τ _ => hA_le_B2 ?_
        rw [hmem_A]
        intro σ
        simpa using (hmem_A (x : F)).mp x.2 (σ * τ)
      change _ = N at hsplit
      rw [← hsplit, AlgEquiv.one_apply]
      rw [ValuationSubring.mem_nonunits_iff] at hx_nu ⊢
      rw [map_mul]
      calc B₂.valuation (x : F) * B₂.valuation _ ≤ B₂.valuation (x : F) * 1 :=
            mul_le_mul_right ((B₂.valuation_le_one_iff _).mpr hrest) _
        _ < 1 := by simpa using hx_nu
    have hN_B1_nu : N ∈ B₁.nonunits := by
      rw [← he] at hN_B2_nu ⊢
      rw [ValuationSubring.mem_nonunits_iff_or] at hN_B2_nu ⊢
      rcases hN_B2_nu with h0 | hinv
      · left; exact h0
      · right
        rw [← map_inv₀] at hinv ⊢
        exact mt (hEq e⁻¹).mp hinv
    have hprod_max : (Finset.univ.prod fun τ : F ≃ₐ[E] F =>
        (⟨τ (x : F), (hmem_A (x : F)).mp x.2 τ⟩ : B₁)) ∈ IsLocalRing.maximalIdeal B₁ := by
      apply ValuationSubring.coe_mem_nonunits_iff.mp
      simpa [N, SubmonoidClass.coe_finsetProd] using hN_B1_nu
    have hprime1 : (IsLocalRing.maximalIdeal B₁).IsPrime := inferInstance
    obtain ⟨τ, _, hτ_max⟩ := hprime1.prod_mem_iff.mp hprod_max
    have hτ_nu : τ (x : F) ∈ B₁.nonunits := ValuationSubring.coe_mem_nonunits_iff.mpr hτ_max
    refine Set.mem_iUnion₂.mpr ⟨τ.symm, Finset.mem_univ _, ?_⟩
    change (⟨(x : F), hA_le_tau τ.symm x.2⟩ : ↥(τ.symm • B₁)) ∈
      IsLocalRing.maximalIdeal ↥(τ.symm • B₁)
    apply ValuationSubring.coe_mem_nonunits_iff.mp
    rw [ValuationSubring.mem_nonunits_iff_or] at hτ_nu ⊢
    rcases hτ_nu with h0 | hinv
    · left; exact τ.injective (h0.trans (map_zero τ).symm)
    · right
      intro hmem
      apply hinv
      have h1 := ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.mp hmem
      change τ (x : F)⁻¹ ∈ B₁ at h1
      rwa [map_inv₀] at h1
  obtain ⟨σ, _, hQ_le_Pσ⟩ :=
    (Ideal.subset_union_prime (1 : F ≃ₐ[E] F) (1 : F ≃ₐ[E] F)
      (fun τ _ _ _ => hP_prime τ)).mp hQ_sub
  -- Step 3: Infinite residue avoidance over `ℂ` proves `σ • B₁ ≤ B₂`.
  have hle : σ • B₁ ≤ B₂ := by
    intro z hzσ
    by_contra hz2
    let bad : (F ≃ₐ[E] F) → Set ℂ := fun τ =>
      { c : ℂ | z - algebraMap ℂ F c ∈ (τ • B₁).nonunits }
    have hbad_sub : ∀ τ : F ≃ₐ[E] F, (bad τ).Subsingleton := by
      intro τ c₁ hc₁ c₂ hc₂
      by_contra hne
      have hdiff : algebraMap ℂ F (c₂ - c₁) ∈ (τ • B₁).nonunits := by
        have : algebraMap ℂ F (c₂ - c₁) = (z - algebraMap ℂ F c₁) - (z - algebraMap ℂ F c₂) := by
          rw [map_sub]; ring
        rw [this]
        exact (τ • B₁).nonunits.sub_mem hc₁ hc₂
      have hC_tau : ∀ c : ℂ, algebraMap ℂ F c ∈ τ • B₁ := by
        intro c
        rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
        have hfix : τ.symm (algebraMap ℂ F c) = algebraMap ℂ F c := by
          rw [IsScalarTower.algebraMap_apply ℂ E F, τ.symm.commutes]
        change τ.symm (algebraMap ℂ F c) ∈ B₁
        rw [hfix]
        exact hC₁ c
      have hinv : algebraMap ℂ F (c₂ - c₁)⁻¹ ∈ τ • B₁ := hC_tau (c₂ - c₁)⁻¹
      have h1_nu : (1 : F) ∈ (τ • B₁).nonunits := by
        have h1 : (1 : F) = algebraMap ℂ F (c₂ - c₁) * algebraMap ℂ F (c₂ - c₁)⁻¹ := by
          rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm hne)), map_one]
        rw [h1, ValuationSubring.mem_nonunits_iff] at *
        rw [map_mul]
        calc (τ • B₁).valuation (algebraMap ℂ F (c₂ - c₁)) *
              (τ • B₁).valuation (algebraMap ℂ F (c₂ - c₁)⁻¹)
            ≤ (τ • B₁).valuation (algebraMap ℂ F (c₂ - c₁)) * 1 :=
              mul_le_mul_right (((τ • B₁).valuation_le_one_iff _).mpr hinv) _
          _ < 1 := by simpa using hdiff
      exact absurd ((τ • B₁).mem_nonunits_iff.mp h1_nu) (by simp)
    have hfin : (⋃ τ : F ≃ₐ[E] F, bad τ).Finite :=
      Set.finite_iUnion fun τ => (hbad_sub τ).finite
    have hinf : (Set.univ : Set ℂ).Infinite := Set.infinite_univ
    obtain ⟨c, _, hc_good⟩ := (hinf.sdiff hfin).nonempty
    have hc_not_bad : ∀ τ : F ≃ₐ[E] F, z - algebraMap ℂ F c ∉ (τ • B₁).nonunits := by
      intro τ h
      exact hc_good (Set.mem_iUnion.mpr ⟨τ, h⟩)
    set w : F := (z - algebraMap ℂ F c)⁻¹
    have hC_tau : ∀ (τ : F ≃ₐ[E] F) (c' : ℂ), algebraMap ℂ F c' ∈ τ • B₁ := by
      intro τ c'
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      change τ.symm (algebraMap ℂ F c') ∈ B₁
      rw [IsScalarTower.algebraMap_apply ℂ E F, τ.symm.commutes, ← IsScalarTower.algebraMap_apply]
      exact hC₁ c'
    have hw_in_A : w ∈ A := by
      rw [hmem_A]
      intro τ
      have hmem_tau : w ∈ τ.symm • B₁ := by
        by_cases hzt : z ∈ τ.symm • B₁
        · have hsub : z - algebraMap ℂ F c ∈ τ.symm • B₁ :=
            (τ.symm • B₁).sub_mem hzt (hC_tau τ.symm c)
          have hnot_nu := hc_not_bad τ.symm
          rw [ValuationSubring.mem_nonunits_iff_or] at hnot_nu
          push Not at hnot_nu
          exact hnot_nu.2
        · have hsub_not : z - algebraMap ℂ F c ∉ τ.symm • B₁ := fun h => by
            have hadd : z - algebraMap ℂ F c + algebraMap ℂ F c ∈ τ.symm • B₁ :=
              (τ.symm • B₁).toSubring.add_mem h (hC_tau τ.symm c)
            rw [sub_add_cancel] at hadd
            exact hzt hadd
          exact ((τ.symm • B₁).mem_or_inv_mem (z - algebraMap ℂ F c)).resolve_left hsub_not
      simpa [AlgEquiv.smul_def] using
        ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.mp hmem_tau
    have hw_in_Q : (⟨w, hw_in_A⟩ : A) ∈ Q := by
      change (⟨w, hA_le_B2 hw_in_A⟩ : B₂) ∈ IsLocalRing.maximalIdeal B₂
      apply ValuationSubring.coe_mem_nonunits_iff.mp
      rw [ValuationSubring.mem_nonunits_iff_or]
      right
      change (z - algebraMap ℂ F c)⁻¹⁻¹ ∉ B₂
      rw [inv_inv]
      intro hsub
      have hadd : z - algebraMap ℂ F c + algebraMap ℂ F c ∈ B₂ :=
        B₂.toSubring.add_mem hsub (hC₂ c)
      rw [sub_add_cancel] at hadd
      exact hz2 hadd
    have hw_in_Pσ : (⟨w, hw_in_A⟩ : A) ∈ P σ := hQ_le_Pσ hw_in_Q
    have hw_σ_nu : w ∈ (σ • B₁).nonunits := ValuationSubring.coe_mem_nonunits_iff.mpr hw_in_Pσ
    have hsub_σ : z - algebraMap ℂ F c ∈ σ • B₁ := (σ • B₁).sub_mem hzσ (hC_tau σ c)
    rw [ValuationSubring.mem_nonunits_iff_or] at hw_σ_nu
    rcases hw_σ_nu with hw0 | hwinv
    · have hz0 : z - algebraMap ℂ F c = 0 := inv_eq_zero.mp hw0
      exact hc_not_bad σ (hz0 ▸ (σ • B₁).nonunits.zero_mem)
    · exact hwinv (by simpa [w] using hsub_σ)
  -- Step 4: Conclude `σ • B₁ = B₂` by incomparability.
  refine ⟨σ, valuationSubring_incomparable (E := E) (σ • B₁) B₂ hle fun x => ?_⟩
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change σ.symm (algebraMap E F x) ∈ B₁ ↔ algebraMap E F x ∈ B₂
  rw [σ.symm.commutes]
  exact hEq x

/-- Infinite Galois transitivity on valuation subrings of `SeparableClosure (RatFunc ℂ)`
containing `ℂ` and agreeing on an intermediate field `E`, by compactness of `Gal(K_L^sep / E)`. -/
lemma infinite_galois_valuationSubring_transitive
    (E : IntermediateField (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)))
    (A₁ A₂ : ValuationSubring (SeparableClosure (RatFunc ℂ)))
    (hC₁ : ∀ c : ℂ, algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) (RatFunc.C c) ∈ A₁)
    (hC₂ : ∀ c : ℂ, algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) (RatFunc.C c) ∈ A₂)
    (hEq : ∀ x : E, (x : SeparableClosure (RatFunc ℂ)) ∈ A₁ ↔
      (x : SeparableClosure (RatFunc ℂ)) ∈ A₂) :
    ∃ h : SeparableClosure (RatFunc ℂ) ≃ₐ[E] SeparableClosure (RatFunc ℂ), h • A₁ = A₂ := by
  have _ : IsGalois E (SeparableClosure (RatFunc ℂ)) :=
    IsGalois.tower_top_of_isGalois (RatFunc ℂ) E (SeparableClosure (RatFunc ℂ))
  let C : FiniteGaloisIntermediateField E (SeparableClosure (RatFunc ℂ)) →
      Set (SeparableClosure (RatFunc ℂ) ≃ₐ[E] SeparableClosure (RatFunc ℂ)) := fun F =>
    { h | ∀ x : F, h (x : SeparableClosure (RatFunc ℂ)) ∈ A₂ ↔
      (x : SeparableClosure (RatFunc ℂ)) ∈ A₁ }
  have hC_nonempty : ∀ F, (C F).Nonempty := by
    intro F
    let _ : Algebra ℂ E :=
      RingHom.toAlgebra ((algebraMap (RatFunc ℂ) E).comp RatFunc.C)
    let _ : Algebra ℂ F :=
      RingHom.toAlgebra ((algebraMap E F).comp ((algebraMap (RatFunc ℂ) E).comp RatFunc.C))
    have _ : IsScalarTower ℂ E F :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let B₁ : ValuationSubring F :=
      { carrier := { x : F | (x : SeparableClosure (RatFunc ℂ)) ∈ A₁ }
        mul_mem' := fun ha hb => A₁.toSubring.mul_mem ha hb
        one_mem' := A₁.one_mem
        add_mem' := fun ha hb => A₁.toSubring.add_mem ha hb
        zero_mem' := A₁.zero_mem
        neg_mem' := fun ha => A₁.toSubring.neg_mem ha
        mem_or_inv_mem' := fun x => A₁.mem_or_inv_mem (x : SeparableClosure (RatFunc ℂ)) }
    let B₂ : ValuationSubring F :=
      { carrier := { x : F | (x : SeparableClosure (RatFunc ℂ)) ∈ A₂ }
        mul_mem' := fun ha hb => A₂.toSubring.mul_mem ha hb
        one_mem' := A₂.one_mem
        add_mem' := fun ha hb => A₂.toSubring.add_mem ha hb
        zero_mem' := A₂.zero_mem
        neg_mem' := fun ha => A₂.toSubring.neg_mem ha
        mem_or_inv_mem' := fun x => A₂.mem_or_inv_mem (x : SeparableClosure (RatFunc ℂ)) }
    obtain ⟨σ, hσ⟩ := finite_galois_valuationSubring_transitive B₁ B₂
      (fun c => hC₁ c) (fun c => hC₂ c) (fun x => hEq x)
    let h := σ.liftNormal (SeparableClosure (RatFunc ℂ))
    refine ⟨h, fun x => ?_⟩
    have hcomm : h (x : SeparableClosure (RatFunc ℂ)) = (σ x : SeparableClosure (RatFunc ℂ)) :=
      σ.liftNormal_commutes (SeparableClosure (RatFunc ℂ)) x
    rw [hcomm]
    have hmem : σ x ∈ B₂ ↔ σ x ∈ σ • B₁ := by rw [hσ]
    rw [show (σ x : SeparableClosure (RatFunc ℂ)) ∈ A₂ ↔ σ x ∈ B₂ from Iff.rfl, hmem,
      ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change σ.symm (σ x) ∈ B₁ ↔ x ∈ B₁
    rw [σ.symm_apply_apply]
  have hC_closed : ∀ F, IsClosed (C F) := by
    intro F
    rw [← isOpen_compl_iff]
    rw [isOpen_iff_mem_nhds]
    intro h hh
    have hopen : IsOpen (F.toIntermediateField.fixingSubgroup :
        Set (SeparableClosure (RatFunc ℂ) ≃ₐ[E] SeparableClosure (RatFunc ℂ))) :=
      IntermediateField.fixingSubgroup_isOpen F.toIntermediateField
    have hnhds : ((fun g => h * g) '' (F.toIntermediateField.fixingSubgroup :
        Set (SeparableClosure (RatFunc ℂ) ≃ₐ[E] SeparableClosure (RatFunc ℂ)))) ∈ nhds h := by
      have hmap := (Homeomorph.mulLeft h).isOpenMap _ hopen
      exact hmap.mem_nhds ⟨1, F.toIntermediateField.fixingSubgroup.one_mem, mul_one h⟩
    refine Filter.mem_of_superset hnhds ?_
    rintro _ ⟨g, hg, rfl⟩ hmem
    apply hh
    intro x
    have hgx : g (x : SeparableClosure (RatFunc ℂ)) = (x : SeparableClosure (RatFunc ℂ)) :=
      hg x
    have := hmem x
    simpa [AlgEquiv.mul_apply, hgx] using this
  have hC_compact : ∀ F, IsCompact (C F) := fun F => (hC_closed F).isCompact
  have hC_dir : Directed (· ⊇ ·) C := by
    intro F₁ F₂
    refine ⟨F₁ ⊔ F₂, ?_, ?_⟩
    · intro h hh x
      have hx : x.1 ∈ (F₁ ⊔ F₂).toIntermediateField :=
        (le_sup_left : F₁.toIntermediateField ≤ F₁.toIntermediateField ⊔ F₂.toIntermediateField) x.2
      exact hh ⟨x.1, hx⟩
    · intro h hh x
      have hx : x.1 ∈ (F₁ ⊔ F₂).toIntermediateField :=
        (le_sup_right : F₂.toIntermediateField ≤ F₁.toIntermediateField ⊔ F₂.toIntermediateField)
          x.2
      exact hh ⟨x.1, hx⟩
  obtain ⟨h, hh⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
      hC_dir hC_nonempty hC_compact hC_closed
  refine ⟨h, ?_⟩
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  have h_all : ∀ y : SeparableClosure (RatFunc ℂ), h y ∈ A₂ ↔ y ∈ A₁ := by
    intro y
    let Fy := FiniteGaloisIntermediateField.adjoin E ({y} : Set (SeparableClosure (RatFunc ℂ)))
    have hy : y ∈ Fy.toIntermediateField :=
      FiniteGaloisIntermediateField.subset_adjoin E _ (Set.mem_singleton y)
    exact (Set.mem_iInter.mp hh Fy) ⟨y, hy⟩
  have := h_all (h.symm x)
  simpa [AlgEquiv.smul_def] using this.symm

/-- Any nonzero non-square `f₀ ∈ RatFunc ℂ` has a point `a : ℂ` where `f₀.num * f₀.denom` has odd
root multiplicity. -/
lemma ratFuncC_exists_odd_rootMultiplicity (f₀ : RatFunc ℂ)
    (hf₀_not_sq : ∀ s : RatFunc ℂ, s ^ 2 ≠ f₀) :
    ∃ a : ℂ, Odd ((f₀.num * f₀.denom).rootMultiplicity a) := by
  let P : Polynomial ℂ := f₀.num * f₀.denom
  have hden_ne : f₀.denom ≠ 0 := RatFunc.denom_ne_zero f₀
  by_contra hall
  have heven : ∀ a : ℂ, Even (P.rootMultiplicity a) := fun a =>
    Nat.not_odd_iff_even.mp fun h => hall ⟨a, h⟩
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hP_prod := hsplits.eq_prod_roots
  have hlead_sq : ∃ c₀ : ℂ, c₀ ^ 2 = P.leadingCoeff := by
    have hsp := IsAlgClosed.splits (Polynomial.X ^ 2 - Polynomial.C P.leadingCoeff)
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C P.leadingCoeff).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]
      decide
    obtain ⟨c₀, hc₀⟩ := hsp.exists_eval_eq_zero hdeg
    exact ⟨c₀, sub_eq_zero.mp (by simpa using hc₀)⟩
  obtain ⟨c₀, hc₀⟩ := hlead_sq
  let rHalf : Polynomial ℂ :=
    P.roots.toFinset.prod fun a => (Polynomial.X - Polynomial.C a) ^ (P.rootMultiplicity a / 2)
  have hrHalf_sq : rHalf ^ 2 = (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [← Finset.prod_pow]
    have hprod_finset : (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod =
        P.roots.toFinset.prod fun a =>
          (Polynomial.X - Polynomial.C a) ^ (P.roots.count a) :=
      Finset.prod_multiset_map_count P.roots (fun a => Polynomial.X - Polynomial.C a)
    rw [hprod_finset]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← pow_mul, Polynomial.count_roots]
    rcases heven a with ⟨k, hk⟩
    have h2k : P.rootMultiplicity a / 2 * 2 = P.rootMultiplicity a := by omega
    rw [h2k]
  have hP_sq : (Polynomial.C c₀ * rHalf) ^ 2 = P := by
    rw [mul_pow, ← map_pow, hc₀, hrHalf_sq, ← hP_prod]
  let s : RatFunc ℂ :=
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c₀ * rHalf) /
    algebraMap (Polynomial ℂ) (RatFunc ℂ) f₀.denom
  apply hf₀_not_sq s
  dsimp only [s]
  rw [div_pow, ← map_pow, hP_sq]
  dsimp only [P]
  rw [map_mul, pow_two]
  have hd_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) f₀.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero hden_ne
  conv_rhs => rw [← RatFunc.num_div_denom f₀]
  field_simp [hd_ne]

/-- For a quadratic Galois extension `E / ℂ(u)` ramified at `a : ℂ` (with uniformizer `γE`
satisfying `τE γE = -γE` and `γE² = w * (u - a)` for a unit `w ∈ dvrAt a`), there exists an
extension `Rtilde` of `dvrAt a` to `SeparableClosure (RatFunc ℂ)` and an element
`g ∈ D_{Rtilde}` whose restriction to `E` equals `τE`. -/
lemma ratFuncC_quadratic_ramified_decomp (a : ℂ)
    (E : IntermediateField (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)))
    [FiniteDimensional (RatFunc ℂ) E] [IsGalois (RatFunc ℂ) E]
    (g₀ : SeparableClosure (RatFunc ℂ) ≃ₐ[RatFunc ℂ] SeparableClosure (RatFunc ℂ))
    (τE : E ≃ₐ[RatFunc ℂ] E)
    (hτE_def : τE = AlgEquiv.restrictNormalHom (F := RatFunc ℂ) E g₀)
    (hτE_sq : τE * τE = 1)
    (hgalE_cases : ∀ σ : E ≃ₐ[RatFunc ℂ] E, σ = 1 ∨ σ = τE)
    (γE : E) (hγE_ne : γE ≠ 0) (hτE_γE : τE γE = -γE)
    (w : RatFunc ℂ) (hw_mem : w ∈ dvrAt a) (hw_unit : IsUnit (⟨w, hw_mem⟩ : dvrAt a))
    (hwinv_mem : w⁻¹ ∈ dvrAt a)
    (hγE_sq : γE ^ 2 = algebraMap (RatFunc ℂ) E
      (w * algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - Polynomial.C a))) :
    ∃ (Rtilde : ValuationSubring (SeparableClosure (RatFunc ℂ)))
      (_ : ∀ x : RatFunc ℂ,
        algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) x ∈ Rtilde ↔ x ∈ dvrAt a)
      (g : SeparableClosure (RatFunc ℂ) ≃ₐ[RatFunc ℂ] SeparableClosure (RatFunc ℂ)),
      g ∈ Rtilde.decompositionSubgroup (RatFunc ℂ) ∧
      g (γE : SeparableClosure (RatFunc ℂ)) = -(γE : SeparableClosure (RatFunc ℂ)) := by
  let π : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - Polynomial.C a)
  have hπ_ne : π ≠ 0 := RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a)
  obtain ⟨Rtilde, hRtilde_sub, hRtilde_loc⟩ :=
    IsLocalRing.exists_factor_valuationRing
      ((algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ))).comp (dvrAt a).subtype)
  have hExt : ∀ x : RatFunc ℂ,
      algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) x ∈ Rtilde ↔ x ∈ dvrAt a := by
    intro x
    constructor
    · intro hx
      by_contra hnot
      have hinv : x⁻¹ ∈ (dvrAt a).nonunits := by
        rw [ValuationSubring.mem_nonunits_iff_or]; right; simpa using hnot
      have hinv_mem : x⁻¹ ∈ dvrAt a := ValuationSubring.nonunits_le hinv
      have hnot_u : ¬ IsUnit (⟨x⁻¹, hinv_mem⟩ : dvrAt a) :=
        (IsLocalRing.mem_maximalIdeal _).mp (ValuationSubring.coe_mem_nonunits_iff.mp hinv)
      have hnot_u' : ¬ IsUnit (⟨algebraMap (RatFunc ℂ) _ x⁻¹,
          hRtilde_sub ⟨x⁻¹, hinv_mem⟩⟩ : Rtilde.toSubring) :=
        fun hu => hnot_u (hRtilde_loc.map_nonunit ⟨x⁻¹, hinv_mem⟩ hu)
      have hx_ne : x ≠ 0 := fun h => hnot (h ▸ (dvrAt a).zero_mem)
      apply hnot_u'
      refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap (RatFunc ℂ) _ x, hx⟩, ?_⟩
      apply Subtype.ext
      change algebraMap (RatFunc ℂ) _ x⁻¹ * algebraMap (RatFunc ℂ) _ x = 1
      rw [← map_mul, inv_mul_cancel₀ hx_ne, map_one]
    · intro hx
      exact hRtilde_sub ⟨x, hx⟩
  have hfac_dvr : ∀ s : RatFunc ℂ, s ≠ 0 →
      ∃ (u : RatFunc ℂ) (hu : u ∈ dvrAt a) (r : ℤ),
        IsUnit (⟨u, hu⟩ : dvrAt a) ∧ s = u * π ^ r := by
    intro s hs
    have hsn : s.num ≠ 0 := fun h => hs (by rw [← RatFunc.num_div_denom s, h, map_zero, zero_div])
    have hsd : s.denom ≠ 0 := RatFunc.denom_ne_zero s
    obtain ⟨sp, hsp, hsp_nd⟩ := s.num.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hsn a
    obtain ⟨sq, hsq, hsq_nd⟩ := s.denom.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hsd a
    have hsp_a : sp.eval a ≠ 0 := fun h => hsp_nd (Polynomial.dvd_iff_isRoot.mpr h)
    have hsq_a : sq.eval a ≠ 0 := fun h => hsq_nd (Polynomial.dvd_iff_isRoot.mpr h)
    let u : RatFunc ℂ :=
      algebraMap (Polynomial ℂ) (RatFunc ℂ) sp / algebraMap (Polynomial ℂ) (RatFunc ℂ) sq
    have hu : u ∈ dvrAt a := ⟨sp, sq, hsq_a, rfl⟩
    refine ⟨u, hu, (s.num.rootMultiplicity a : ℤ) - (s.denom.rootMultiplicity a : ℤ),
      (dvrAt_isUnit_iff a ⟨u, hu⟩ sp sq hsq_a rfl).mpr hsp_a, ?_⟩
    conv_lhs => rw [← RatFunc.num_div_denom s, hsp, hsq]
    simp only [map_mul, map_pow]
    change (π ^ _ * algebraMap _ _ sp) / (π ^ _ * algebraMap _ _ sq) = u * π ^ _
    rw [zpow_sub₀ hπ_ne, zpow_natCast, zpow_natCast]
    dsimp only [u]
    ring
  have hπ_nu : π ∈ (dvrAt a).nonunits := by
    have hmem : π ∈ dvrAt a := ⟨Polynomial.X - Polynomial.C a, 1, by simp, by simp [π]⟩
    change (⟨π, hmem⟩ : dvrAt a).1 ∈ (dvrAt a).nonunits
    rw [ValuationSubring.coe_mem_nonunits_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      dvrAt_isUnit_iff a ⟨π, hmem⟩ (Polynomial.X - Polynomial.C a) 1 (by simp) (by simp [π])]
    simp
  have hpow_dvr_iff : ∀ (u : RatFunc ℂ) (hu : u ∈ dvrAt a),
      IsUnit (⟨u, hu⟩ : dvrAt a) → ∀ r : ℤ, u * π ^ r ∈ dvrAt a ↔ 0 ≤ r := by
    intro u hu hu_u r
    have hu_inv : u⁻¹ ∈ dvrAt a := by
      rcases isUnit_iff_exists_inv.mp hu_u with ⟨v, hv⟩
      have hv_eq : (v : RatFunc ℂ) = u⁻¹ :=
        eq_inv_of_mul_eq_one_right (congrArg Subtype.val hv)
      exact hv_eq ▸ v.2
    have hπ_mem : π ∈ dvrAt a := ValuationSubring.nonunits_le hπ_nu
    constructor
    · intro hmem
      by_contra hneg
      have hpos : 0 < -r := by omega
      have hπr : π ^ r ∈ dvrAt a := by
        have hu0 : u ≠ 0 := fun h0 => by
          rcases isUnit_iff_exists_inv.mp hu_u with ⟨v, hv⟩
          have : (0 : RatFunc ℂ) * (v : RatFunc ℂ) = 1 := h0 ▸ congrArg Subtype.val hv
          simp at this
        have : π ^ r = u⁻¹ * (u * π ^ r) := by field_simp [hu0]
        rw [this]
        exact (dvrAt a).toSubring.mul_mem hu_inv hmem
      obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hpos)
      have hd_pos : 0 < d := by omega
      obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      have hinv_π : π⁻¹ ∈ dvrAt a := by
        have hr_eq : r = -(d : ℤ) := by omega
        rw [hr_eq, zpow_neg, zpow_natCast, hd', pow_succ] at hπr
        have : π⁻¹ = (π ^ d' * π)⁻¹ * π ^ d' := by
          field_simp [hπ_ne, pow_ne_zero d' hπ_ne]
        rw [this]
        exact (dvrAt a).toSubring.mul_mem hπr ((dvrAt a).pow_mem hπ_mem d')
      have hnu := (dvrAt a).mem_nonunits_iff_or.mp hπ_nu
      exact hnu.resolve_left hπ_ne hinv_π
    · intro hr
      obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hr
      rw [zpow_natCast]
      exact (dvrAt a).toSubring.mul_mem hu ((dvrAt a).pow_mem hπ_mem d)
  have hpow_nu_of_pos : ∀ (u : RatFunc ℂ), u ∈ dvrAt a → ∀ d : ℕ, 0 < d →
      u * π ^ d ∈ (dvrAt a).nonunits := by
    intro u hu d hd
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hπ_mem : π ∈ dvrAt a := ValuationSubring.nonunits_le hπ_nu
    have hmem : u * π ^ d' ∈ dvrAt a :=
      (dvrAt a).toSubring.mul_mem hu ((dvrAt a).pow_mem hπ_mem d')
    rw [pow_succ, ← mul_assoc, ValuationSubring.mem_nonunits_iff]
    rw [ValuationSubring.mem_nonunits_iff] at hπ_nu
    rw [map_mul]
    calc (dvrAt a).valuation (u * π ^ d') * (dvrAt a).valuation π
        ≤ 1 * (dvrAt a).valuation π :=
          mul_le_mul_left (((dvrAt a).valuation_le_one_iff _).mpr hmem) _
      _ < 1 := by simpa using hπ_nu
  have hsq_nu : ∀ z : SeparableClosure (RatFunc ℂ),
      z ^ 2 ∈ Rtilde.nonunits → z ∈ Rtilde.nonunits := by
    intro z hz2
    by_contra hz
    have hinv : z⁻¹ ∈ Rtilde := by
      rw [ValuationSubring.mem_nonunits_iff_or] at hz
      push Not at hz
      exact hz.2
    have h1_nu : (1 : SeparableClosure (RatFunc ℂ)) ∈ Rtilde.nonunits := by
      have hz0 : z ≠ 0 := fun h => hz (h ▸ Rtilde.nonunits.zero_mem)
      have h1 : (1 : SeparableClosure (RatFunc ℂ)) = z ^ 2 * (z⁻¹) ^ 2 := by
        rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
      rw [h1, ValuationSubring.mem_nonunits_iff]
      rw [ValuationSubring.mem_nonunits_iff] at hz2
      rw [map_mul]
      calc Rtilde.valuation (z ^ 2) * Rtilde.valuation ((z⁻¹) ^ 2)
          ≤ Rtilde.valuation (z ^ 2) * 1 :=
            mul_le_mul_right ((Rtilde.valuation_le_one_iff _).mpr (Rtilde.pow_mem hinv 2)) _
        _ < 1 := by simpa using hz2
    exact absurd (Rtilde.mem_nonunits_iff.mp h1_nu) (by simp)
  have h1_add_nu_inv : ∀ m : SeparableClosure (RatFunc ℂ),
      m ∈ Rtilde.nonunits → (1 + m)⁻¹ ∈ Rtilde := by
    intro m hm
    have hnot : 1 + m ∉ Rtilde.nonunits := by
      intro h1m
      have h1 : (1 : SeparableClosure (RatFunc ℂ)) ∈ Rtilde.nonunits := by
        simpa using Rtilde.nonunits.sub_mem h1m hm
      exact absurd (Rtilde.mem_nonunits_iff.mp h1) (by simp)
    rw [ValuationSubring.mem_nonunits_iff_or] at hnot
    push Not at hnot
    exact hnot.2
  have hExt_nu : ∀ x : RatFunc ℂ, x ∈ (dvrAt a).nonunits →
      algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) x ∈ Rtilde.nonunits := by
    intro x hx
    rw [ValuationSubring.mem_nonunits_iff_or] at hx ⊢
    rcases hx with rfl | hinv
    · left; exact map_zero _
    · right; rw [← map_inv₀, hExt]; exact hinv
  have hγ_nu : (γE : SeparableClosure (RatFunc ℂ)) ∈ Rtilde.nonunits := by
    apply hsq_nu
    have hsq : (γE : SeparableClosure (RatFunc ℂ)) ^ 2 =
        algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) (w * π) :=
      congrArg Subtype.val hγE_sq
    rw [hsq]
    apply hExt_nu
    simpa [pow_one] using hpow_nu_of_pos w hw_mem 1 (by norm_num)
  have hγ_mem : (γE : SeparableClosure (RatFunc ℂ)) ∈ Rtilde :=
    ValuationSubring.nonunits_le hγ_nu
  have hmem_E_iff : ∀ s t : RatFunc ℂ,
      algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) s +
        algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) t *
          (γE : SeparableClosure (RatFunc ℂ)) ∈ Rtilde ↔
      s ∈ dvrAt a ∧ t ∈ dvrAt a := by
    intro s t
    constructor
    · intro hst
      have ht_only : ∀ t' : RatFunc ℂ,
          algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) t' *
            (γE : SeparableClosure (RatFunc ℂ)) ∈ Rtilde → t' ∈ dvrAt a := by
        intro t' ht'
        by_cases ht0 : t' = 0
        · rw [ht0]; exact (dvrAt a).zero_mem
        · have hsq_in : algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ))
              (t' ^ 2 * w * π) ∈ Rtilde := by
            have h1 : (algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) t' *
                (γE : SeparableClosure (RatFunc ℂ))) ^ 2 ∈ Rtilde := Rtilde.pow_mem ht' 2
            have hsq : (γE : SeparableClosure (RatFunc ℂ)) ^ 2 =
                algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) (w * π) :=
              congrArg Subtype.val hγE_sq
            rw [mul_pow, hsq, ← map_pow, ← map_mul, ← mul_assoc] at h1
            exact h1
          rw [hExt] at hsq_in
          obtain ⟨u, hu, r, hu_u, rfl⟩ := hfac_dvr t' ht0
          have huw_mem : u ^ 2 * w ∈ dvrAt a :=
            (dvrAt a).toSubring.mul_mem ((dvrAt a).pow_mem hu 2) hw_mem
          have huw_u : IsUnit (⟨u ^ 2 * w, huw_mem⟩ : dvrAt a) :=
            (hu_u.pow 2).mul hw_unit
          have hrew : (u * π ^ r) ^ 2 * w * π = (u ^ 2 * w) * π ^ (2 * r + 1) := by
            rw [mul_pow, pow_two (π ^ r), ← zpow_add₀ hπ_ne, show r + r = 2 * r by omega,
              zpow_add₀ hπ_ne, zpow_one]
            ring
          rw [hrew, hpow_dvr_iff (u ^ 2 * w) huw_mem huw_u (2 * r + 1)] at hsq_in
          exact (hpow_dvr_iff u hu hu_u r).mpr (by omega)
      by_cases hs0 : s = 0
      · rw [hs0, map_zero, zero_add] at hst
        exact ⟨hs0 ▸ (dvrAt a).zero_mem, ht_only t hst⟩
      · by_cases ht0 : t = 0
        · rw [ht0, map_zero, zero_mul, add_zero, hExt] at hst
          exact ⟨hst, ht0 ▸ (dvrAt a).zero_mem⟩
        · obtain ⟨u₁, hu₁, r₁, hu₁_u, hs_eq⟩ := hfac_dvr s hs0
          obtain ⟨u₂, hu₂, r₂, hu₂_u, ht_eq⟩ := hfac_dvr t ht0
          have hu₁_inv : u₁⁻¹ ∈ dvrAt a := by
            rcases isUnit_iff_exists_inv.mp hu₁_u with ⟨v, hv⟩
            exact (eq_inv_of_mul_eq_one_right (congrArg Subtype.val hv)) ▸ v.2
          have hu₂_inv : u₂⁻¹ ∈ dvrAt a := by
            rcases isUnit_iff_exists_inv.mp hu₂_u with ⟨v, hv⟩
            exact (eq_inv_of_mul_eq_one_right (congrArg Subtype.val hv)) ▸ v.2
          rcases le_or_gt r₁ r₂ with hr | hr
          · let mE : SeparableClosure (RatFunc ℂ) :=
              algebraMap (RatFunc ℂ) _ (t / s) * (γE : SeparableClosure (RatFunc ℂ))
            have hmE_nu : mE ∈ Rtilde.nonunits := by
              apply hsq_nu
              have hsq : (γE : SeparableClosure (RatFunc ℂ)) ^ 2 =
                  algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) (w * π) :=
                congrArg Subtype.val hγE_sq
              have hm2 : mE ^ 2 = algebraMap (RatFunc ℂ) _ ((t / s) ^ 2 * (w * π)) := by
                dsimp only [mE]; rw [mul_pow, hsq, ← map_pow, ← map_mul]
              rw [hm2]
              apply hExt_nu
              obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hr)
              have hts : (t / s) ^ 2 * (w * π) =
                  ((u₂ * u₁⁻¹) ^ 2 * w) * π ^ (2 * d + 1) := by
                rw [hs_eq, ht_eq]
                have hdiv : u₂ * π ^ r₂ / (u₁ * π ^ r₁) = (u₂ * u₁⁻¹) * π ^ (d : ℤ) := by
                  have h1 : π ^ r₂ / π ^ r₁ = π ^ (d : ℤ) := by rw [← zpow_sub₀ hπ_ne, hd]
                  rw [← h1]; ring
                rw [hdiv, mul_pow, zpow_natCast, ← pow_mul, mul_comm d 2, pow_succ]
                ring
              rw [hts]
              exact hpow_nu_of_pos _
                ((dvrAt a).toSubring.mul_mem
                  ((dvrAt a).pow_mem ((dvrAt a).toSubring.mul_mem hu₂ hu₁_inv) 2) hw_mem)
                (2 * d + 1) (by omega)
            have hs_in : algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) s ∈ Rtilde := by
              have h1m_ne : (1 : SeparableClosure (RatFunc ℂ)) + mE ≠ 0 := by
                intro h0
                have h1 : (1 : SeparableClosure (RatFunc ℂ)) ∈ Rtilde.nonunits := by
                  have : (1 : SeparableClosure (RatFunc ℂ)) = -mE := eq_neg_of_add_eq_zero_left h0
                  rw [this]; exact Rtilde.nonunits.neg_mem hmE_nu
                exact absurd (Rtilde.mem_nonunits_iff.mp h1) (by simp)
              have hfac : algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) s +
                  algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) t *
                    (γE : SeparableClosure (RatFunc ℂ)) =
                  algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) s * (1 + mE) := by
                dsimp only [mE]
                rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hs0]
              have heq : algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) s =
                  (algebraMap (RatFunc ℂ) _ s + algebraMap (RatFunc ℂ) _ t *
                    (γE : SeparableClosure (RatFunc ℂ))) * (1 + mE)⁻¹ := by
                rw [hfac, mul_inv_cancel_right₀ h1m_ne]
              rw [heq]
              exact Rtilde.toSubring.mul_mem hst (h1_add_nu_inv mE hmE_nu)
            rw [hExt] at hs_in
            have hr1_nn : 0 ≤ r₁ := (hpow_dvr_iff u₁ hu₁ hu₁_u r₁).mp (hs_eq ▸ hs_in)
            exact ⟨hs_in, ht_eq ▸ (hpow_dvr_iff u₂ hu₂ hu₂_u r₂).mpr (le_trans hr1_nn hr)⟩
          · let mE : SeparableClosure (RatFunc ℂ) :=
              algebraMap (RatFunc ℂ) _ (s / t) * (γE : SeparableClosure (RatFunc ℂ))⁻¹
            have hγ_ne' : (γE : SeparableClosure (RatFunc ℂ)) ≠ 0 :=
              fun h => hγE_ne (Subtype.ext h)
            have hmE_nu : mE ∈ Rtilde.nonunits := by
              apply hsq_nu
              have hsq : (γE : SeparableClosure (RatFunc ℂ)) ^ 2 =
                  algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) (w * π) :=
                congrArg Subtype.val hγE_sq
              have hm2 : mE ^ 2 = algebraMap (RatFunc ℂ) _ ((s / t) ^ 2 * (w * π)⁻¹) := by
                dsimp only [mE]
                rw [mul_pow, inv_pow, hsq, ← map_pow, ← map_inv₀, ← map_mul]
              rw [hm2]
              apply hExt_nu
              obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r₁ - r₂ - 1)
              have hst_eq : (s / t) ^ 2 * (w * π)⁻¹ =
                  ((u₁ * u₂⁻¹) ^ 2 * w⁻¹) * π ^ (2 * d + 1) := by
                rw [hs_eq, ht_eq]
                have hdiv : u₁ * π ^ r₁ / (u₂ * π ^ r₂) =
                    (u₁ * u₂⁻¹) * π ^ ((d : ℤ) + 1) := by
                  have h1 : π ^ r₁ / π ^ r₂ = π ^ ((d : ℤ) + 1) := by
                    rw [← zpow_sub₀ hπ_ne]; congr 1; omega
                  rw [← h1]; ring
                rw [hdiv, mul_pow, mul_inv, zpow_add₀ hπ_ne, zpow_one, zpow_natCast,
                  mul_pow, mul_pow, ← pow_mul, mul_comm d 2, pow_succ, pow_two π]
                field_simp [hπ_ne]
                rw [pow_succ π (2 * d)]
                ring
              rw [hst_eq]
              exact hpow_nu_of_pos _
                ((dvrAt a).toSubring.mul_mem
                  ((dvrAt a).pow_mem ((dvrAt a).toSubring.mul_mem hu₁ hu₂_inv) 2) hwinv_mem)
                (2 * d + 1) (by omega)
            have htγ_in : algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) t *
                (γE : SeparableClosure (RatFunc ℂ)) ∈ Rtilde := by
              have h1m_ne : (1 : SeparableClosure (RatFunc ℂ)) + mE ≠ 0 := by
                intro h0
                have h1 : (1 : SeparableClosure (RatFunc ℂ)) ∈ Rtilde.nonunits := by
                  have : (1 : SeparableClosure (RatFunc ℂ)) = -mE := eq_neg_of_add_eq_zero_left h0
                  rw [this]; exact Rtilde.nonunits.neg_mem hmE_nu
                exact absurd (Rtilde.mem_nonunits_iff.mp h1) (by simp)
              have hfac : algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) s +
                  algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) t *
                    (γE : SeparableClosure (RatFunc ℂ)) =
                  (algebraMap (RatFunc ℂ) _ t * (γE : SeparableClosure (RatFunc ℂ))) *
                    (1 + mE) := by
                dsimp only [mE]
                rw [mul_add, mul_one]
                have ht_ne' : algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) t ≠ 0 :=
                  fun h => ht0 ((algebraMap (RatFunc ℂ) _).injective (h.trans (map_zero _).symm))
                rw [map_div₀]
                field_simp [ht_ne', hγ_ne']
                ring
              have heq : algebraMap (RatFunc ℂ) _ t * (γE : SeparableClosure (RatFunc ℂ)) =
                  (algebraMap (RatFunc ℂ) _ s + algebraMap (RatFunc ℂ) _ t *
                    (γE : SeparableClosure (RatFunc ℂ))) * (1 + mE)⁻¹ := by
                rw [hfac, mul_inv_cancel_right₀ h1m_ne]
              rw [heq]
              exact Rtilde.toSubring.mul_mem hst (h1_add_nu_inv mE hmE_nu)
            have ht_in : t ∈ dvrAt a := ht_only t htγ_in
            have hr2_nn : 0 ≤ r₂ := (hpow_dvr_iff u₂ hu₂ hu₂_u r₂).mp (ht_eq ▸ ht_in)
            exact ⟨hs_eq ▸ (hpow_dvr_iff u₁ hu₁ hu₁_u r₁).mpr (by omega), ht_in⟩
    · rintro ⟨hs, ht⟩
      exact Rtilde.toSubring.add_mem ((hExt s).mpr hs)
        (Rtilde.toSubring.mul_mem ((hExt t).mpr ht) hγ_mem)
  have hE_decomp : ∀ z : E, ∃ s t : RatFunc ℂ,
      z = algebraMap (RatFunc ℂ) E s + algebraMap (RatFunc ℂ) E t * γE := by
    intro z
    have hsqz : τE (τE z) = z := by
      have := congrArg (fun φ : E ≃ₐ[RatFunc ℂ] E => φ z) hτE_sq
      simpa using this
    have hs_fix : ∀ σ : E ≃ₐ[RatFunc ℂ] E, σ ((z + τE z) / 2) = (z + τE z) / 2 := by
      intro σ
      rcases hgalE_cases σ with rfl | rfl
      · rfl
      · rw [map_div₀, map_add, map_ofNat, hsqz, add_comm]
    have ht_fix : ∀ σ : E ≃ₐ[RatFunc ℂ] E, σ ((z - τE z) / (2 * γE)) = (z - τE z) / (2 * γE) := by
      intro σ
      rcases hgalE_cases σ with rfl | rfl
      · rfl
      · rw [map_div₀, map_sub, map_mul, map_ofNat, hsqz, hτE_γE]
        field_simp [hγE_ne]; ring
    obtain ⟨s, hs⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hs_fix
    obtain ⟨t, ht⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr ht_fix
    refine ⟨s, t, ?_⟩
    rw [hs, ht]
    field_simp [hγE_ne]; ring
  have hg0_γ : g₀ (γE : SeparableClosure (RatFunc ℂ)) = -(γE : SeparableClosure (RatFunc ℂ)) := by
    have hcomm : ((g₀.restrictNormal E γE : E) : SeparableClosure (RatFunc ℂ)) =
        g₀ (γE : SeparableClosure (RatFunc ℂ)) := AlgEquiv.restrictNormal_commutes g₀ E γE
    have hτ : g₀.restrictNormal E γE = τE γE := by rw [hτE_def]; rfl
    rw [← hcomm, hτ, hτE_γE]
    rfl
  have hg0_inv_γ : g₀.symm (γE : SeparableClosure (RatFunc ℂ)) =
      -(γE : SeparableClosure (RatFunc ℂ)) := by
    apply g₀.injective
    rw [g₀.apply_symm_apply, map_neg, hg0_γ, neg_neg]
  have hAgree_E : ∀ z : E, (z : SeparableClosure (RatFunc ℂ)) ∈ Rtilde ↔
      (z : SeparableClosure (RatFunc ℂ)) ∈ g₀ • Rtilde := by
    intro z
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    rcases hE_decomp z with ⟨s, t, rfl⟩
    have hz_val : ((algebraMap (RatFunc ℂ) E s + algebraMap (RatFunc ℂ) E t * γE : E) :
        SeparableClosure (RatFunc ℂ)) =
        algebraMap (RatFunc ℂ) _ s + algebraMap (RatFunc ℂ) _ t *
          (γE : SeparableClosure (RatFunc ℂ)) := rfl
    have hg0_inv_z : g₀.symm ((algebraMap (RatFunc ℂ) E s + algebraMap (RatFunc ℂ) E t * γE : E) :
        SeparableClosure (RatFunc ℂ)) =
        algebraMap (RatFunc ℂ) _ s + algebraMap (RatFunc ℂ) _ (-t) *
          (γE : SeparableClosure (RatFunc ℂ)) := by
      rw [hz_val, map_add, map_mul, g₀.symm.commutes, g₀.symm.commutes, hg0_inv_γ, map_neg]
      ring
    change ((algebraMap (RatFunc ℂ) E s + algebraMap (RatFunc ℂ) E t * γE : E) :
        SeparableClosure (RatFunc ℂ)) ∈ Rtilde ↔
      g₀.symm ((algebraMap (RatFunc ℂ) E s + algebraMap (RatFunc ℂ) E t * γE : E) :
        SeparableClosure (RatFunc ℂ)) ∈ Rtilde
    rw [hg0_inv_z, hz_val, hmem_E_iff, hmem_E_iff]
    exact ⟨fun ⟨hs, ht⟩ => ⟨hs, (dvrAt a).toSubring.neg_mem ht⟩,
      fun ⟨hs, ht⟩ => ⟨hs, by simpa using (dvrAt a).toSubring.neg_mem ht⟩⟩
  have hC_Rt : ∀ c : ℂ, algebraMap (RatFunc ℂ) _ (RatFunc.C c) ∈ Rtilde :=
    fun c => (hExt _).mpr (dvrAt_contains_C a c)
  have hC_g0Rt : ∀ c : ℂ, algebraMap (RatFunc ℂ) _ (RatFunc.C c) ∈ g₀ • Rtilde := by
    intro c
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change g₀.symm (algebraMap (RatFunc ℂ) _ (RatFunc.C c)) ∈ Rtilde
    rw [g₀.symm.commutes]
    exact hC_Rt c
  obtain ⟨hE, hhE⟩ :=
    infinite_galois_valuationSubring_transitive E Rtilde (g₀ • Rtilde) hC_Rt hC_g0Rt hAgree_E
  let hK : SeparableClosure (RatFunc ℂ) ≃ₐ[RatFunc ℂ] SeparableClosure (RatFunc ℂ) :=
    hE.restrictScalars (RatFunc ℂ)
  let g : SeparableClosure (RatFunc ℂ) ≃ₐ[RatFunc ℂ] SeparableClosure (RatFunc ℂ) := hK⁻¹ * g₀
  refine ⟨Rtilde, hExt, g, ?_, ?_⟩
  · change (hK⁻¹ * g₀) • Rtilde = Rtilde
    have hhK : hK • Rtilde = g₀ • Rtilde := hhE
    rw [mul_smul, ← hhK, inv_smul_smul]
  · change hK.symm (g₀ (γE : SeparableClosure (RatFunc ℂ))) = _
    rw [hg0_γ, map_neg]
    have hfixγ : hK.symm (γE : SeparableClosure (RatFunc ℂ)) =
        (γE : SeparableClosure (RatFunc ℂ)) := hE.symm.commutes γE
    rw [hfixγ]

/-- Any nonzero non-square `f₀ ∈ RatFunc ℂ` factors at some `a : ℂ` as `(u - a)^(2k+1) * w`
where `w` is a unit of `dvrAt a`. -/
lemma ratFuncC_quadratic_uniformizer (f₀ : RatFunc ℂ) (hf₀_ne : f₀ ≠ 0)
    (hf₀_not_sq : ∀ s : RatFunc ℂ, s ^ 2 ≠ f₀) :
    ∃ (a : ℂ) (k : ℤ) (w : RatFunc ℂ) (hw_mem : w ∈ dvrAt a),
      IsUnit (⟨w, hw_mem⟩ : dvrAt a) ∧ w⁻¹ ∈ dvrAt a ∧
      f₀ = (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - Polynomial.C a)) ^
        (2 * k + 1) * w := by
  obtain ⟨a, ha⟩ := ratFuncC_exists_odd_rootMultiplicity f₀ hf₀_not_sq
  have hnum_ne : f₀.num ≠ 0 := fun h0 =>
    hf₀_ne (by rw [← RatFunc.num_div_denom f₀, h0, map_zero, zero_div])
  have hden_ne : f₀.denom ≠ 0 := RatFunc.denom_ne_zero f₀
  have hP_ne : f₀.num * f₀.denom ≠ 0 := mul_ne_zero hnum_ne hden_ne
  obtain ⟨p₀, hp₀_eq, hp₀_ndvd⟩ :=
    f₀.num.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hnum_ne a
  obtain ⟨q₀, hq₀_eq, hq₀_ndvd⟩ :=
    f₀.denom.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hden_ne a
  have hp₀_a : p₀.eval a ≠ 0 := fun h => hp₀_ndvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hq₀_a : q₀.eval a ≠ 0 := fun h => hq₀_ndvd (Polynomial.dvd_iff_isRoot.mpr h)
  set m := f₀.num.rootMultiplicity a
  set n := f₀.denom.rootMultiplicity a
  have hmn_odd : Odd (m + n) := by
    have := Polynomial.rootMultiplicity_mul hP_ne (x := a)
    simpa [m, n, this] using ha
  have hk_ex : ∃ k : ℤ, (m : ℤ) - (n : ℤ) = 2 * k + 1 := by
    rcases hmn_odd with ⟨r, hr⟩
    refine ⟨(r : ℤ) - (n : ℤ), ?_⟩
    omega
  obtain ⟨k, hk⟩ := hk_ex
  let π : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - Polynomial.C a)
  have hπ_ne : π ≠ 0 := RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a)
  let w : RatFunc ℂ :=
    algebraMap (Polynomial ℂ) (RatFunc ℂ) p₀ / algebraMap (Polynomial ℂ) (RatFunc ℂ) q₀
  have hw_mem : w ∈ dvrAt a := ⟨p₀, q₀, hq₀_a, rfl⟩
  have hw_unit : IsUnit (⟨w, hw_mem⟩ : dvrAt a) :=
    (dvrAt_isUnit_iff a ⟨w, hw_mem⟩ p₀ q₀ hq₀_a rfl).mpr hp₀_a
  have hwinv_mem : w⁻¹ ∈ dvrAt a := ⟨q₀, p₀, hp₀_a, by simp [w]⟩
  refine ⟨a, k, w, hw_mem, hw_unit, hwinv_mem, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom f₀, hp₀_eq, hq₀_eq]
  simp only [map_mul, map_pow]
  change (π ^ m * algebraMap _ _ p₀) / (π ^ n * algebraMap _ _ q₀) = π ^ (2 * k + 1) * w
  have hpow : π ^ m / π ^ n = π ^ (2 * k + 1) := by
    rw [← zpow_natCast π m, ← zpow_natCast π n, ← zpow_sub₀ hπ_ne, hk]
  dsimp only [w]
  rw [← hpow]
  ring

/-- Generic degree-1 unramifiedness evaluation: if `πQ^*(ψ) = ιD^*(f)` in `H^1(D, A)` (trivial
action) and `πQ d = 1`, then `f(ιD d) = 0`. -/
lemma contCohomologyMap_eq_degree1_eval
    {G D Q A : Type*} [Group G] [TopologicalSpace G] [Group D] [TopologicalSpace D]
    [Group Q] [TopologicalSpace Q] [AddCommGroup A]
    (ιD : D →* G) (hιD : Continuous ιD)
    (πQ : D →* Q) (hπQ : Continuous πQ)
    (f : @ContCocycles G A _ _ _ (trivialDistribMulAction G A) 1)
    (ψ : @ContCocycles Q A _ _ _ (trivialDistribMulAction Q A) 1)
    (heq : contCohomologyMap (A := A) πQ hπQ 1 (QuotientAddGroup.mk ψ) =
      contCohomologyMap (A := A) ιD hιD 1 (QuotientAddGroup.mk f))
    (d : D) (hd : πQ d = 1) :
    f.1 (fun _ => ιD d) = 0 := by
  have hdiff_mem := QuotientAddGroup.eq.mp heq
  rcases hdiff_mem with ⟨h0, hh0⟩
  have h0_zero : ∀ v, @cochainDiffFun D A _ _ (trivialDistribMulAction D A) 0 h0 v = 0 := by
    intro v
    rw [cochainDiffFun_triv_eq_sum_faceMap, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul]
    have hfv : faceMap 0 0 v = faceMap 0 1 v := Subsingleton.elim _ _
    rw [hfv, add_neg_cancel]
  have heval := congrFun hh0 (fun _ => d)
  change @cochainDiffFun D A _ _ (trivialDistribMulAction D A) 0 h0 (fun _ => d) =
    -ψ.1 (fun _ => πQ d) + f.1 (fun _ => ιD d) at heval
  rw [h0_zero] at heval
  have hraw : -ψ.1 (fun _ => πQ d) + f.1 (fun _ => ιD d) = 0 := heval.symm
  rw [hd] at hraw
  have hfg_eq_ψ : f.1 (fun _ => ιD d) = ψ.1 (fun _ => 1) := (neg_add_eq_zero.mp hraw).symm
  have hψ_one : ψ.1 (fun _ => 1) = 0 := by
    have hdiff : @cochainDiffFun Q A _ _ (trivialDistribMulAction Q A) 1 ψ.1 (fun _ => 1) = 0 :=
      congrFun ψ.2 (fun _ => 1)
    rw [cochainDiffFun_triv_eq_sum_faceMap, Fin.sum_univ_three] at hdiff
    have hf0 : faceMap 1 0 (fun _ : Fin 2 => (1 : Q)) = fun _ => 1 := by funext i; simp [faceMap]
    have hf1 : faceMap 1 1 (fun _ : Fin 2 => (1 : Q)) = fun _ => 1 := by funext i; simp [faceMap]
    have hf2 : faceMap 1 2 (fun _ : Fin 2 => (1 : Q)) = fun _ => 1 := by funext i; simp [faceMap]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
      Fin.val_two, neg_one_sq, hf0, hf1, hf2] at hdiff
    rw [add_neg_cancel, zero_add] at hdiff
    exact hdiff
  rw [hfg_eq_ψ, hψ_one]

/-- Any unramified 1-cocycle `f` representing `γ ∈ H^1_nr(ℂ(u)/ℂ, ZMod 2)` vanishes on every
inertia element of any DVR extension `Rtilde` over a `ℂ`-DVR `R`. -/
lemma unramifiedH1_vanishes_on_inertia
    (R : ValuationSubring (RatFunc ℂ)) (hDVR : IsDiscreteValuationRing R)
    (hC : ∀ c : ℂ, algebraMap ℂ (RatFunc ℂ) c ∈ R)
    (Rtilde : ValuationSubring (SeparableClosure (RatFunc ℂ)))
    (hExt : ∀ x : RatFunc ℂ,
      algebraMap (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) x ∈ Rtilde ↔ x ∈ R)
    (γ : UnramifiedCohomology ℂ (RatFunc ℂ) (ZMod 2) 1)
    (f : @ContCocycles (SeparableClosure (RatFunc ℂ) ≃ₐ[RatFunc ℂ] SeparableClosure (RatFunc ℂ))
      (ZMod 2) _ _ _ (trivialDistribMulAction _ _) 1)
    (hf : QuotientAddGroup.mk f = (γ : GaloisCohomology (RatFunc ℂ) (ZMod 2) 1))
    (g : SeparableClosure (RatFunc ℂ) ≃ₐ[RatFunc ℂ] SeparableClosure (RatFunc ℂ))
    (hg_decomp : g ∈ Rtilde.decompositionSubgroup (RatFunc ℂ))
    (hg_inertia : (⟨g, hg_decomp⟩ : Rtilde.decompositionSubgroup (RatFunc ℂ)) ∈
      Rtilde.inertiaSubgroup (RatFunc ℂ)) :
    f.1 (fun _ => g) = 0 := by
  obtain ⟨βq, hβq⟩ := γ.2 R hDVR hC Rtilde hExt
  rcases QuotientAddGroup.mk_surjective βq with ⟨ψ, rfl⟩
  rw [← hf] at hβq
  exact contCohomologyMap_eq_degree1_eval _ _ _ _ f ψ hβq ⟨g, hg_decomp⟩
    ((QuotientGroup.eq_one_iff _).mpr hg_inertia)

/-- `H^1_nr(ℂ(u)/ℂ, ZMod 2) = 0`: every unramified quadratic Galois character of `ℂ(u)` over `ℂ`
vanishes. -/
lemma unramifiedH1_ratFuncC_subsingleton :
    Subsingleton (UnramifiedCohomology ℂ (RatFunc ℂ) (ZMod 2) 1) := by
  refine ⟨fun α β => ?_⟩
  suffices hzero : ∀ γ : UnramifiedCohomology ℂ (RatFunc ℂ) (ZMod 2) 1, γ = 0 by
    rw [hzero α, hzero β]
  intro γ
  by_contra hγ_ne
  have hγ1_ne : (γ : GaloisCohomology (RatFunc ℂ) (ZMod 2) 1) ≠ 0 :=
    fun h => hγ_ne (Subtype.ext h)
  rcases QuotientAddGroup.mk_surjective (γ : GaloisCohomology (RatFunc ℂ) (ZMod 2) 1) with ⟨f, hf⟩
  have hf_ne : ∃ g₀ : SeparableClosure (RatFunc ℂ) ≃ₐ[RatFunc ℂ] SeparableClosure (RatFunc ℂ),
      f.1 (fun _ => g₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hγ1_ne
    rw [← hf]
    have hf0 : f = 0 := by
      apply Subtype.ext
      apply LocallyConstant.ext
      intro x
      have hx : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
      rw [hx]
      exact hall (x 0)
    rw [hf0]
    rfl
  obtain ⟨g₀, hg₀⟩ := hf_ne
  have hf_mul : ∀ g₁ g₂ : SeparableClosure (RatFunc ℂ) ≃ₐ[RatFunc ℂ] SeparableClosure (RatFunc ℂ),
      f.1 (fun _ => g₁ * g₂) = f.1 (fun _ => g₁) + f.1 (fun _ => g₂) := by
    intro g₁ g₂
    let v : Fin 2 → (SeparableClosure (RatFunc ℂ) ≃ₐ[RatFunc ℂ] SeparableClosure (RatFunc ℂ)) :=
      ![g₁, g₂]
    have hdiff : @cochainDiffFun _ (ZMod 2) _ _ (trivialDistribMulAction _ _) 1 f.1 v = 0 :=
      congrFun f.2 v
    rw [cochainDiffFun_triv_eq_sum_faceMap, Fin.sum_univ_three] at hdiff
    have hf0 : faceMap 1 0 v = fun _ => g₂ := by funext i; fin_cases i; simp [faceMap, v]
    have hf1 : faceMap 1 1 v = fun _ => g₁ * g₂ := by funext i; fin_cases i; simp [faceMap, v]
    have hf2 : faceMap 1 2 v = fun _ => g₁ := by funext i; fin_cases i; simp [faceMap, v]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
      Fin.val_two, neg_one_sq, hf0, hf1, hf2] at hdiff
    have hsub : f.1 (fun _ => g₁) + f.1 (fun _ => g₂) - f.1 (fun _ => g₁ * g₂) = 0 := by
      rw [sub_eq_add_neg]
      calc f.1 (fun _ => g₁) + f.1 (fun _ => g₂) + -f.1 (fun _ => g₁ * g₂)
          = f.1 (fun _ => g₂) + -f.1 (fun _ => g₁ * g₂) + f.1 (fun _ => g₁) := by abel
        _ = 0 := hdiff
    exact (sub_eq_zero.mp hsub).symm
  have hf_one : f.1 (fun _ => 1) = 0 := by
    have h11 := hf_mul 1 1
    rw [mul_one] at h11
    have h2 : ∀ x : ZMod 2, x = x + x → x = 0 := by decide
    exact h2 _ h11
  have hf_inv : ∀ g, f.1 (fun _ => g⁻¹) = -f.1 (fun _ => g) := by
    intro g
    have := hf_mul g g⁻¹
    rw [mul_inv_cancel, hf_one] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  let Hker : Subgroup (SeparableClosure (RatFunc ℂ) ≃ₐ[RatFunc ℂ] SeparableClosure (RatFunc ℂ)) :=
    { carrier := { g | f.1 (fun _ => g) = 0 }
      mul_mem' := fun ha hb => by
        show f.1 (fun _ => _ * _) = 0; rw [hf_mul, ha, hb, add_zero]
      one_mem' := hf_one
      inv_mem' := fun ha => by
        show f.1 (fun _ => _⁻¹) = 0; rw [hf_inv, ha, neg_zero] }
  have hH_normal : Hker.Normal :=
    ⟨fun n hn g => by
      show f.1 (fun _ => g * n * g⁻¹) = 0
      rw [hf_mul, hf_mul, hn, add_zero, hf_inv, add_neg_cancel]⟩
  have hH_open : IsOpen (Hker :
      Set (SeparableClosure (RatFunc ℂ) ≃ₐ[RatFunc ℂ] SeparableClosure (RatFunc ℂ))) := by
    have hcont : Continuous (fun g : SeparableClosure (RatFunc ℂ) ≃ₐ[RatFunc ℂ]
        SeparableClosure (RatFunc ℂ) => (fun _ : Fin 1 => g)) :=
      continuous_pi fun _ => continuous_id
    have hlc : IsLocallyConstant (fun g => f.1 (fun _ => g)) :=
      f.1.isLocallyConstant.comp_continuous hcont
    exact hlc.isOpen_fiber 0
  have hH_closed : IsClosed (Hker :
      Set (SeparableClosure (RatFunc ℂ) ≃ₐ[RatFunc ℂ] SeparableClosure (RatFunc ℂ))) := by
    have hcont : Continuous (fun g : SeparableClosure (RatFunc ℂ) ≃ₐ[RatFunc ℂ]
        SeparableClosure (RatFunc ℂ) => (fun _ : Fin 1 => g)) :=
      continuous_pi fun _ => continuous_id
    have hlc : IsLocallyConstant (fun g => f.1 (fun _ => g)) :=
      f.1.isLocallyConstant.comp_continuous hcont
    exact hlc.isClosed_fiber 0
  let E : IntermediateField (RatFunc ℂ) (SeparableClosure (RatFunc ℂ)) :=
    IntermediateField.fixedField Hker
  have hfixE : E.fixingSubgroup = Hker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨Hker, hH_closed⟩
  have hE_fin_gal : FiniteDimensional (RatFunc ℂ) E ∧ IsGalois (RatFunc ℂ) E :=
    (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).mp
      ⟨hfixE.symm ▸ hH_open, hfixE.symm ▸ hH_normal⟩
  have _ : FiniteDimensional (RatFunc ℂ) E := hE_fin_gal.1
  have _ : IsGalois (RatFunc ℂ) E := hE_fin_gal.2
  let τE : E ≃ₐ[RatFunc ℂ] E := AlgEquiv.restrictNormalHom (F := RatFunc ℂ) E g₀
  have hτE_ne : τE ≠ 1 := by
    intro h1
    have hg0_mem : g₀ ∈ E.fixingSubgroup := by
      rw [← E.restrictNormalHom_ker]
      exact h1
    rw [hfixE] at hg0_mem
    exact hg₀ hg0_mem
  have hτE_sq : τE * τE = 1 := by
    have hg2 : g₀ * g₀ ∈ Hker := by
      show f.1 (fun _ => g₀ * g₀) = 0
      rw [hf_mul]
      have : ∀ x : ZMod 2, x + x = 0 := by decide
      exact this _
    rw [← hfixE, ← E.restrictNormalHom_ker] at hg2
    simpa [τE, map_mul] using hg2
  have hgalE_cases : ∀ σ : E ≃ₐ[RatFunc ℂ] E, σ = 1 ∨ σ = τE := by
    intro σ
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := RatFunc ℂ) (K₁ := E)
      (SeparableClosure (RatFunc ℂ)) σ
    by_cases hg : f.1 (fun _ => g) = 0
    · left
      have hg_mem : g ∈ E.fixingSubgroup := hfixE.symm ▸ hg
      rw [← E.restrictNormalHom_ker] at hg_mem
      exact hg_mem
    · right
      have hz2 : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x = y := by decide
      have hprod : g₀⁻¹ * g ∈ Hker := by
        show f.1 (fun _ => g₀⁻¹ * g) = 0
        rw [hf_mul, hf_inv, hz2 _ _ hg₀ hg, neg_add_cancel]
      rw [← hfixE, ← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv] at hprod
      exact (inv_mul_eq_one.mp hprod).symm
  have hθ_ex : ∃ θ : E, τE θ ≠ θ := by
    by_contra hall
    push Not at hall
    exact hτE_ne (AlgEquiv.ext hall)
  obtain ⟨θ, hθ⟩ := hθ_ex
  let β : E := θ - τE θ
  have hβ_ne : β ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ)
  have hτE_β : τE β = -β := by
    dsimp only [β]
    rw [map_sub]
    have hsqθ : τE (τE θ) = θ := by
      have := congrArg (fun φ : E ≃ₐ[RatFunc ℂ] E => φ θ) hτE_sq
      simpa using this
    rw [hsqθ]
    ring
  have hβ2_fix : ∀ σ : E ≃ₐ[RatFunc ℂ] E, σ (β ^ 2) = β ^ 2 := by
    intro σ
    rcases hgalE_cases σ with rfl | rfl
    · rfl
    · rw [map_pow, hτE_β, neg_sq]
  obtain ⟨f₀, hf₀⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (β ^ 2)).mpr hβ2_fix
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hf₀
    exact hβ_ne (eq_zero_of_pow_eq_zero hf₀.symm)
  have hf₀_not_sq : ∀ s : RatFunc ℂ, s ^ 2 ≠ f₀ := by
    intro s hs
    have hfac : (β - algebraMap (RatFunc ℂ) E s) * (β + algebraMap (RatFunc ℂ) E s) = 0 := by
      calc (β - algebraMap (RatFunc ℂ) E s) * (β + algebraMap (RatFunc ℂ) E s)
          = β ^ 2 - (algebraMap (RatFunc ℂ) E s) ^ 2 := by ring
        _ = algebraMap (RatFunc ℂ) E f₀ - algebraMap (RatFunc ℂ) E (s ^ 2) := by
            rw [← hf₀, map_pow]
        _ = 0 := by rw [hs, sub_self]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hβs : β = algebraMap (RatFunc ℂ) E s := sub_eq_zero.mp h1
      have hfixβ : τE β = β := by rw [hβs, τE.commutes]
      rw [hτE_β] at hfixβ
      have h2β : (2 : E) * β = 0 := by linear_combination -hfixβ
      exact (mul_ne_zero (by norm_num : (2 : E) ≠ 0) hβ_ne) h2β
    · have hβs : β = -algebraMap (RatFunc ℂ) E s := eq_neg_of_add_eq_zero_left h2
      have hfixβ : τE β = β := by rw [hβs, map_neg, τE.commutes]
      rw [hτE_β] at hfixβ
      have h2β : (2 : E) * β = 0 := by linear_combination -hfixβ
      exact (mul_ne_zero (by norm_num : (2 : E) ≠ 0) hβ_ne) h2β
  obtain ⟨a, k, w, hw_mem, hw_unit, hwinv_mem, hf₀_fac⟩ :=
    ratFuncC_quadratic_uniformizer f₀ hf₀_ne hf₀_not_sq
  let π : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - Polynomial.C a)
  have hπ_ne : π ≠ 0 := RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a)
  let γE : E := β * algebraMap (RatFunc ℂ) E (π ^ (-k))
  have hγE_ne : γE ≠ 0 := by
    refine mul_ne_zero hβ_ne fun h => ?_
    exact zpow_ne_zero (-k) hπ_ne ((algebraMap (RatFunc ℂ) E).injective (h.trans (map_zero _).symm))
  have hτE_γE : τE γE = -γE := by
    dsimp only [γE]
    rw [map_mul, hτE_β, τE.commutes]
    ring
  have hγE_sq : γE ^ 2 = algebraMap (RatFunc ℂ) E (w * π) := by
    dsimp only [γE]
    rw [mul_pow, ← hf₀, ← map_pow, ← map_mul, hf₀_fac]
    congr 1
    have hpow : π ^ (2 * k + 1) * (π ^ (-k)) ^ 2 = π := by
      rw [pow_two (π ^ (-k)), ← zpow_add₀ hπ_ne, ← zpow_add₀ hπ_ne,
        show (2 * k + 1) + (-k + -k) = 1 by omega, zpow_one]
    calc π ^ (2 * k + 1) * w * (π ^ (-k)) ^ 2
        = w * (π ^ (2 * k + 1) * (π ^ (-k)) ^ 2) := by ring
      _ = w * π := by rw [hpow]
  obtain ⟨Rtilde, hExt, g, hg_decomp, hg_γ⟩ :=
    ratFuncC_quadratic_ramified_decomp a E g₀ τE rfl hτE_sq hgalE_cases γE hγE_ne hτE_γE
      w hw_mem hw_unit hwinv_mem hγE_sq
  have hg_inertia : (⟨g, hg_decomp⟩ : Rtilde.decompositionSubgroup (RatFunc ℂ)) ∈
      Rtilde.inertiaSubgroup (RatFunc ℂ) := by
    rw [inertia_eq_top_of_residue_C (dvrAt a) (dvrAt_contains_C a) (dvrAt_residue_C a) Rtilde hExt]
    trivial
  have hg_ker : g ∈ Hker :=
    unramifiedH1_vanishes_on_inertia (dvrAt a) (dvrAt_isDVR a) (dvrAt_contains_C a)
      Rtilde hExt γ f hf g hg_decomp hg_inertia
  rw [← hfixE] at hg_ker
  have h1 : g (γE : SeparableClosure (RatFunc ℂ)) = (γE : SeparableClosure (RatFunc ℂ)) :=
    hg_ker γE
  rw [hg_γ] at h1
  have h2γ : (2 : SeparableClosure (RatFunc ℂ)) * (γE : SeparableClosure (RatFunc ℂ)) = 0 := by
    linear_combination -h1
  have hγ_ne' : (γE : SeparableClosure (RatFunc ℂ)) ≠ 0 := fun h => hγE_ne (Subtype.ext h)
  exact (mul_ne_zero (by norm_num : (2 : SeparableClosure (RatFunc ℂ)) ≠ 0) hγ_ne') h2γ

/-! ### Module 7: Final Disproof Assembly -/

end MO208029Proof

open MO208029Proof OMA.S_mo_208029

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208029.main) := by
  intro hMain
  have _ : IsGalois ℝ ℂ := isGalois_real_complex
  have _ : FiniteDimensional ConicK (RatFunc ℂ) := finiteDimensional_conicK
  have _ : IsGalois ConicK (RatFunc ℂ) := isGalois_conicK
  obtain ⟨act, hact⟩ :=
    exists_canonicalGaloisAction ℝ ℂ ConicK (RatFunc ℂ) (ZMod 2) galEquivConic galEquivConic_spec
  obtain ⟨S⟩ := hMain ℝ ℂ ConicK (RatFunc ℂ) conicK_fg eTensorConic eTensorConic_L eTensorConic_K
    galEquivConic galEquivConic_spec 2 (le_refl 2) act hact
  -- Step 1: `H^1_nr(ℂ(u)/ℂ, ZMod 2) = 0`, hence `E_2^{0,1} = 0`.
  have hSubH1 : Subsingleton (UnramifiedCohomology ℂ (RatFunc ℂ) (ZMod 2) 1) :=
    unramifiedH1_ratFuncC_subsingleton
  have hSubC0 : Subsingleton (@ContCohomology (ℂ ≃ₐ[ℝ] ℂ)
      (UnramifiedCohomology ℂ (RatFunc ℂ) (ZMod 2) 1) _ _ _ (act 1) 0) := by
    let _ := act 1
    refine ⟨fun x y => ?_⟩
    induction x using QuotientAddGroup.induction_on with
    | H fx =>
      induction y using QuotientAddGroup.induction_on with
      | H fy =>
        congr 1
        apply Subtype.ext
        apply LocallyConstant.ext
        intro g
        exact @Subsingleton.elim _ hSubH1 _ _
  have hE01 : Subsingleton (S.E 2 0 1) := by
    let _ := S.instAddCommGroup 2 0 1
    let _ := act 1
    exact (S.e2Iso 0 1).toEquiv.subsingleton
  -- Step 2: `act 0` is trivial on `coeffToH0Nr`.
  have h0_triv : ∀ (g : ℂ ≃ₐ[ℝ] ℂ) (a : ZMod 2),
      let _ := act 0
      g • coeffToH0Nr ℂ (RatFunc ℂ) (ZMod 2) a = coeffToH0Nr ℂ (RatFunc ℂ) (ZMod 2) a := by
    intro g a
    let _ := act 0
    apply Subtype.ext
    let σ := galEquivConic.symm g
    have hact0 := hact 0 σ (canonicalLift σ) (canonicalLift_commutes σ)
      (conjGalHom σ (canonicalLift σ) (canonicalLift_commutes σ))
      (fun _ _ => rfl)
      (continuous_conjGalHom σ (canonicalLift σ) (canonicalLift_commutes σ))
      (coeffToH0Nr ℂ (RatFunc ℂ) (ZMod 2) a)
    have hgs : galEquivConic σ = g := MulEquiv.apply_symm_apply galEquivConic g
    rw [hgs] at hact0
    rw [hact0]
    rfl
  -- Step 3: Obtain `ι, ρ` splitting `c2Class`, contradicting edge-map injectivity!
  obtain ⟨ι, ρ, hρ_cont, hρ_spec, hρ_kill⟩ := exists_splitting_inflation_conic
  have hinj := edge_inflation_injective_of_subsingleton_E01 ℝ ℂ ConicK (RatFunc ℂ) (ZMod 2)
    act S hE01 h0_triv ι ρ hρ_cont hρ_spec
  have hc0 : c2Class = 0 := hinj (hρ_kill.trans (map_zero _).symm)
  exact c2Class_ne_zero hc0


end
