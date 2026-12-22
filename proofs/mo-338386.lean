import OMAStatements.S_mo_338386

namespace OMA.P_mo_338386

open OMA.S_mo_338386
open scoped BigOperators

section LinearFinsupp

private noncomputable def zsmulHom {N : Type*} [AddCommGroup N] (x : N) : ℤ →+ N where
  toFun k := k • x
  map_zero' := zero_zsmul x
  map_add' a b := add_zsmul x a b

/-- Extends a map on basis elements `α → N` to an additive homomorphism `(α →₀ ℤ) →+ N`. -/
noncomputable def extendZ {α N : Type*} [AddCommGroup N] (f : α → N) : (α →₀ ℤ) →+ N :=
  Finsupp.liftAddHom fun a => zsmulHom (f a)

@[simp]
lemma extendZ_single {α N : Type*} [AddCommGroup N] (f : α → N) (a : α) (k : ℤ) :
    extendZ f (Finsupp.single a k) = k • f a :=
  Finsupp.liftAddHom_apply_single (fun a => zsmulHom (f a)) a k

lemma extendZ_single_one {α N : Type*} [AddCommGroup N] (f : α → N) (a : α) :
    extendZ f (Finsupp.single a (1 : ℤ)) = f a := by
  simp

lemma addHom_ext_one {α N : Type*} [AddCommGroup N] {F G : (α →₀ ℤ) →+ N}
    (h : ∀ a : α, F (Finsupp.single a (1 : ℤ)) = G (Finsupp.single a (1 : ℤ))) : F = G := by
  refine Finsupp.addHom_ext fun a k => ?_
  have hs : Finsupp.single a k = k • Finsupp.single a (1 : ℤ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_zsmul, map_zsmul, h a]

end LinearFinsupp

section EuclideanCenter

private noncomputable def rawCenter {d : ℕ} (F : Finset (EuclideanSpace ℝ (Fin d)))
    (hF : F.Nonempty) : EuclideanSpace ℝ (Fin d) :=
  let p := (Finset.exists_max_image (F ×ˢ F) (fun p => dist p.1 p.2) (hF.product hF)).choose
  (1 / 2 : ℝ) • (p.1 + p.2)

private lemma dist_rawCenter_le {d : ℕ} (F : Finset (EuclideanSpace ℝ (Fin d)))
    (hF : F.Nonempty) {D : ℝ} (hD0 : 0 ≤ D)
    (hDiam : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ D) :
    ∀ z ∈ F, dist z (rawCenter F hF) ≤ (7 / 8 : ℝ) * D := by
  intro z hz
  classical
  set S := F ×ˢ F
  have hS : S.Nonempty := hF.product hF
  set hmax := Finset.exists_max_image S (fun p => dist p.1 p.2) hS
  set p := hmax.choose
  have hp_mem : p ∈ S := hmax.choose_spec.1
  have hp_max : ∀ q ∈ S, dist q.1 q.2 ≤ dist p.1 p.2 := hmax.choose_spec.2
  have hx0 : p.1 ∈ F := (Finset.mem_product.mp hp_mem).1
  have hy0 : p.2 ∈ F := (Finset.mem_product.mp hp_mem).2
  have hzx : dist z p.1 ≤ dist p.1 p.2 := hp_max (z, p.1) (Finset.mem_product.mpr ⟨hz, hx0⟩)
  have hzy : dist z p.2 ≤ dist p.1 p.2 := hp_max (z, p.2) (Finset.mem_product.mpr ⟨hz, hy0⟩)
  have hxyD : dist p.1 p.2 ≤ D := hDiam p.1 hx0 p.2 hy0
  change dist z ((1 / 2 : ℝ) • (p.1 + p.2)) ≤ (7 / 8 : ℝ) * D
  simp only [dist_eq_norm] at hzx hzy hxyD ⊢
  have h1 := norm_add_sq_real (z - p.1) (z - p.2)
  have h2 := norm_sub_sq_real (z - p.1) (z - p.2)
  have hsum_id : (z - p.1) + (z - p.2) = (2 : ℝ) • (z - (1 / 2 : ℝ) • (p.1 + p.2)) := by
    module
  have hsub_id : (z - p.1) - (z - p.2) = -(p.1 - p.2) := by
    abel
  have hpara : 4 * ‖z - (1 / 2 : ℝ) • (p.1 + p.2)‖ ^ 2 + ‖p.1 - p.2‖ ^ 2 =
      2 * (‖z - p.1‖ ^ 2 + ‖z - p.2‖ ^ 2) := by
    have hn1 : ‖(z - p.1) + (z - p.2)‖ ^ 2 = 4 * ‖z - (1 / 2 : ℝ) • (p.1 + p.2)‖ ^ 2 := by
      rw [hsum_id, norm_smul, Real.norm_of_nonneg (by positivity)]
      ring
    have hn2 : ‖(z - p.1) - (z - p.2)‖ ^ 2 = ‖p.1 - p.2‖ ^ 2 := by
      rw [hsub_id, norm_neg]
    linarith
  have hzx_sq : ‖z - p.1‖ ^ 2 ≤ ‖p.1 - p.2‖ ^ 2 := by nlinarith [norm_nonneg (z - p.1)]
  have hzy_sq : ‖z - p.2‖ ^ 2 ≤ ‖p.1 - p.2‖ ^ 2 := by nlinarith [norm_nonneg (z - p.2)]
  have hxy_sq : ‖p.1 - p.2‖ ^ 2 ≤ D ^ 2 := by nlinarith [norm_nonneg (p.1 - p.2)]
  have hbound_sq : ‖z - (1 / 2 : ℝ) • (p.1 + p.2)‖ ^ 2 ≤ ((7 / 8 : ℝ) * D) ^ 2 := by
    nlinarith
  have h78 : 0 ≤ (7 / 8 : ℝ) * D := by positivity
  nlinarith [norm_nonneg (z - (1 / 2 : ℝ) • (p.1 + p.2))]

private lemma dist_rawCenter_rawCenter {d : ℕ}
    {F₁ F₂ : Finset (EuclideanSpace ℝ (Fin d))} (h₁ : F₁.Nonempty) (h₂ : F₂.Nonempty)
    (hsub : F₁ ⊆ F₂) {D : ℝ} (hD0 : 0 ≤ D)
    (hDiam : ∀ x ∈ F₂, ∀ y ∈ F₂, dist x y ≤ D) :
    dist (rawCenter F₁ h₁) (rawCenter F₂ h₂) ≤ (7 / 8 : ℝ) * D := by
  classical
  set S₁ := F₁ ×ˢ F₁
  set hmax₁ := Finset.exists_max_image S₁ (fun p => dist p.1 p.2) (h₁.product h₁)
  set p := hmax₁.choose
  have hp_mem : p ∈ S₁ := hmax₁.choose_spec.1
  have hx1 : p.1 ∈ F₂ := hsub (Finset.mem_product.mp hp_mem).1
  have hy1 : p.2 ∈ F₂ := hsub (Finset.mem_product.mp hp_mem).2
  have hdx := dist_rawCenter_le F₂ h₂ hD0 hDiam p.1 hx1
  have hdy := dist_rawCenter_le F₂ h₂ hD0 hDiam p.2 hy1
  change dist ((1 / 2 : ℝ) • (p.1 + p.2)) (rawCenter F₂ h₂) ≤ (7 / 8 : ℝ) * D
  rw [dist_eq_norm] at hdx hdy ⊢
  have hsplit : (1 / 2 : ℝ) • (p.1 + p.2) - rawCenter F₂ h₂ =
      (1 / 2 : ℝ) • (p.1 - rawCenter F₂ h₂) + (1 / 2 : ℝ) • (p.2 - rawCenter F₂ h₂) := by
    module
  rw [hsplit]
  calc
    ‖(1 / 2 : ℝ) • (p.1 - rawCenter F₂ h₂) + (1 / 2 : ℝ) • (p.2 - rawCenter F₂ h₂)‖
      ≤ ‖(1 / 2 : ℝ) • (p.1 - rawCenter F₂ h₂)‖ + ‖(1 / 2 : ℝ) • (p.2 - rawCenter F₂ h₂)‖ :=
        norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖p.1 - rawCenter F₂ h₂‖ + (1 / 2 : ℝ) * ‖p.2 - rawCenter F₂ h₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ (1 / 2 : ℝ) * ((7 / 8 : ℝ) * D) + (1 / 2 : ℝ) * ((7 / 8 : ℝ) * D) := by linarith
    _ = (7 / 8 : ℝ) * D := by ring

end EuclideanCenter

section FullSimplicial

variable {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))

/-- Unconstrained ordered `n`-simplices on `K`. -/
abbrev FullSimp (n : ℕ) : Type _ := Fin (n + 1) → K

/-- The `i`-th face of an unconstrained simplex. -/
def faceFull {n : ℕ} (σ : FullSimp K (n + 1)) (i : Fin (n + 2)) : FullSimp K n :=
  fun k => σ (i.succAbove k)

/-- The simplicial boundary operator on unconstrained integer chains. -/
noncomputable def bdFull (n : ℕ) : (FullSimp K (n + 1) →₀ ℤ) →+ (FullSimp K n →₀ ℤ) :=
  extendZ fun σ =>
    ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (faceFull K σ i) (1 : ℤ)

/-- Augmentation on unconstrained `0`-chains. -/
noncomputable def augFull : (FullSimp K 0 →₀ ℤ) →+ ℤ :=
  extendZ fun _ => (1 : ℤ)

@[simp]
lemma bdFull_single {n : ℕ} (σ : FullSimp K (n + 1)) :
    bdFull K n (Finsupp.single σ (1 : ℤ)) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (faceFull K σ i) (1 : ℤ) :=
  extendZ_single_one _ _

@[simp]
lemma augFull_single (σ : FullSimp K 0) :
    augFull K (Finsupp.single σ (1 : ℤ)) = 1 :=
  extendZ_single_one _ _

lemma augFull_bdFull (c : FullSimp K 1 →₀ ℤ) : augFull K (bdFull K 0 c) = 0 := by
  have hhom : (augFull K).comp (bdFull K 0) = 0 := by
    refine addHom_ext_one fun σ => ?_
    simp [Fin.sum_univ_two]
  exact DFunLike.congr_fun hhom c

lemma bdFull_bdFull (n : ℕ) (c : FullSimp K (n + 2) →₀ ℤ) :
    bdFull K n (bdFull K (n + 1) c) = 0 := by
  have hhom : (bdFull K n).comp (bdFull K (n + 1)) = 0 := by
    refine addHom_ext_one fun σ => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, bdFull_single, map_sum,
      map_zsmul]
    let g : Fin (n + 3) × Fin (n + 2) → (FullSimp K n →₀ ℤ) := fun p =>
      ((-1 : ℤ) ^ (p.1 : ℕ) * (-1 : ℤ) ^ (p.2 : ℕ)) •
        Finsupp.single (faceFull K (faceFull K σ p.1) p.2) (1 : ℤ)
    have hsum :
        (∑ i : Fin (n + 3), ∑ j : Fin (n + 2),
          ((-1 : ℤ) ^ (i : ℕ)) • ((-1 : ℤ) ^ (j : ℕ)) •
            Finsupp.single (faceFull K (faceFull K σ i) j) (1 : ℤ)) =
          ∑ p : Fin (n + 3) × Fin (n + 2), g p := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [g]
      rw [smul_smul]
    simp_rw [Finset.smul_sum]
    rw [hsum]
    classical
    let A := Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => p.2.castSucc < p.1)
    let B := Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => ¬ p.2.castSucc < p.1)
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : A ∪ B = Finset.univ := by
      ext p
      simp [A, B]
      exact lt_or_ge p.2.castSucc p.1
    rw [← hunion, Finset.sum_union hdisj]
    have hAB : ∑ p ∈ A, g p = - ∑ q ∈ B, g q := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij'
        (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
        (fun q _ => (q.1.succAbove q.2, q.2.predAbove q.1))
        (fun p hp => ?_)
        (fun q hq => ?_)
        (fun p _ => ?_)
        (fun q _ => ?_)
        (fun p hp => ?_)
      · rcases p with ⟨i, j⟩
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp ⊢
        rw [Fin.succAbove_of_castSucc_lt _ _ hp, Fin.predAbove_of_castSucc_lt _ _ hp]
        change j.1 ≤ (i.pred (Fin.ne_zero_of_lt hp)).1
        simp only [Fin.val_pred]
        have : j.1 < i.1 := hp
        omega
      · rcases q with ⟨i, j⟩
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq ⊢
        rw [Fin.succAbove_of_le_castSucc _ _ hq, Fin.predAbove_of_le_castSucc _ _ hq]
        change (i.castPred (by
          intro hlast
          have hi : (i : ℕ) ≤ (j : ℕ) := hq
          have hj := j.isLt
          have hil : (i : ℕ) = n + 2 := by rw [hlast]; rfl
          omega)).1 < j.1 + 1
        change i.1 < j.1 + 1
        have : i.1 ≤ j.1 := hq
        omega
      · rcases p with ⟨i, j⟩
        ext
        · exact congrArg Fin.val (Fin.succAbove_succAbove_predAbove i j)
        · exact congrArg Fin.val (Fin.predAbove_predAbove_succAbove i j)
      · rcases q with ⟨i, j⟩
        ext
        · exact congrArg Fin.val (Fin.succAbove_succAbove_predAbove i j)
        · exact congrArg Fin.val (Fin.predAbove_predAbove_succAbove i j)
      · rcases p with ⟨i, j⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        dsimp [g]
        have hface :
            faceFull K (faceFull K σ (i.succAbove j)) (j.predAbove i) =
              faceFull K (faceFull K σ i) j := by
          funext k
          exact congrArg σ (Fin.succAbove_succAbove_succAbove_predAbove i j k)
        have hidx : (i.succAbove j : ℕ) + (j.predAbove i : ℕ) + 1 = (i : ℕ) + (j : ℕ) := by
          rw [Fin.succAbove_of_castSucc_lt _ _ hp, Fin.predAbove_of_castSucc_lt _ _ hp]
          simp only [Fin.val_castSucc, Fin.val_pred]
          have : j.1 < i.1 := hp
          omega
        rw [hface, ← neg_smul]
        congr 1
        rw [← pow_add, ← pow_add, ← hidx, pow_succ]
        ring
    rw [hAB, neg_add_cancel]
  exact DFunLike.congr_fun hhom c

/-- Cone of a simplex or chain at basepoint `p : K`. -/
noncomputable def cone (p : K) (n : ℕ) : (FullSimp K n →₀ ℤ) →+ (FullSimp K (n + 1) →₀ ℤ) :=
  extendZ fun σ => Finsupp.single (Fin.cons p σ) (1 : ℤ)

@[simp]
lemma cone_single (p : K) {n : ℕ} (σ : FullSimp K n) :
    cone K p n (Finsupp.single σ (1 : ℤ)) = Finsupp.single (Fin.cons p σ) (1 : ℤ) :=
  extendZ_single_one _ _

lemma bdFull_cone_zero (p : K) (c : FullSimp K 0 →₀ ℤ) :
    bdFull K 0 (cone K p 0 c) = c - (augFull K c) • Finsupp.single (fun _ => p) (1 : ℤ) := by
  let augS : (FullSimp K 0 →₀ ℤ) →+ (FullSimp K 0 →₀ ℤ) :=
    { toFun := fun x => (augFull K x) • Finsupp.single (fun _ => p) (1 : ℤ)
      map_zero' := by simp
      map_add' := fun x y => by rw [map_add, add_zsmul] }
  have hhom : (bdFull K 0).comp (cone K p 0) = AddMonoidHom.id _ - augS := by
    refine addHom_ext_one fun σ => ?_
    rw [AddMonoidHom.comp_apply, cone_single, bdFull_single, Fin.sum_univ_two,
      Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, one_smul,
      AddMonoidHom.sub_apply, AddMonoidHom.id_apply, sub_eq_add_neg]
    have hf0 : faceFull K (Fin.cons p σ) 0 = σ := by
      ext k
      simp [faceFull]
    have hf1 : faceFull K (Fin.cons p σ) 1 = fun _ => p := by
      ext k
      fin_cases k
      simp [faceFull]
    rw [hf0, hf1]
    dsimp [augS]
    rw [augFull_single, one_smul]
  exact DFunLike.congr_fun hhom c

lemma bdFull_cone_succ (p : K) (n : ℕ) (c : FullSimp K (n + 1) →₀ ℤ) :
    bdFull K (n + 1) (cone K p (n + 1) c) = c - cone K p n (bdFull K n c) := by
  have hhom :
      (bdFull K (n + 1)).comp (cone K p (n + 1)) =
        AddMonoidHom.id _ - (cone K p n).comp (bdFull K n) := by
    refine addHom_ext_one fun σ => ?_
    rw [AddMonoidHom.comp_apply, cone_single, bdFull_single, Fin.sum_univ_succ,
      Fin.val_zero, pow_zero, one_smul, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      AddMonoidHom.comp_apply, bdFull_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    have hf0 : faceFull K (Fin.cons p σ) 0 = σ := by
      ext k
      simp [faceFull]
    rw [hf0]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, cone_single, Fin.val_succ]
    have hfj : faceFull K (Fin.cons p σ) j.succ = Fin.cons p (faceFull K σ j) := by
      ext k
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩ <;> simp [faceFull]
    rw [hfj, pow_succ', neg_one_mul, neg_smul]
  exact DFunLike.congr_fun hhom c

end FullSimplicial

section SubdivisionAndPrism

variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}

/-- Snap a point of `ℝ^d` to a point of `K` within distance `1`. -/
private noncomputable def snap (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) : K :=
  ⟨(hnet x).choose, (hnet x).choose_spec.1⟩

private lemma dist_snap_le (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) : dist x (snap hnet x : EuclideanSpace ℝ (Fin d)) ≤ 1 :=
  (hnet x).choose_spec.2

/-- Vertex chosen for a nonempty finite subset `F ⊆ K`, preserving singletons. -/
private noncomputable def Bset
    (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (hK_ne : K.Nonempty) (F : Finset K) : K := by
  classical
  exact if h : ∃ a : K, F = {a} then h.choose
  else if hne : F.Nonempty then snap hnet (rawCenter (F.image Subtype.val) (hne.image _))
  else ⟨hK_ne.some, hK_ne.some_mem⟩

private lemma Bset_singleton (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (hK_ne : K.Nonempty) (a : K) : Bset hnet hK_ne {a} = a := by
  classical
  have hex : ∃ b : K, ({a} : Finset K) = {b} := ⟨a, rfl⟩
  dsimp [Bset]
  rw [dif_pos hex]
  have hsing : ({a} : Finset K) = {hex.choose} := hex.choose_spec
  have ha_mem : a ∈ ({hex.choose} : Finset K) := hsing ▸ Finset.mem_singleton_self a
  exact (Finset.mem_singleton.mp ha_mem).symm

private lemma dist_Bset_rawCenter_le
    (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (hK_ne : K.Nonempty) (F : Finset K) (hF : F.Nonempty) :
    dist (Bset hnet hK_ne F : EuclideanSpace ℝ (Fin d))
      (rawCenter (F.image Subtype.val) (hF.image _)) ≤ 1 := by
  classical
  dsimp [Bset]
  split_ifs with hs
  · have hrc : rawCenter (F.image Subtype.val) (hF.image _) = (hs.choose : EuclideanSpace ℝ (Fin d)) := by
      have hFs : F = {hs.choose} := hs.choose_spec
      have him : F.image Subtype.val = {(hs.choose : EuclideanSpace ℝ (Fin d))} := by
        conv_lhs => rw [hFs]
        rw [Finset.image_singleton]
      set S := (F.image Subtype.val) ×ˢ (F.image Subtype.val)
      have hS : S.Nonempty := (hF.image _).product (hF.image _)
      set p := (Finset.exists_max_image S (fun p => dist p.1 p.2) hS).choose
      have hp_mem : p ∈ S := (Finset.exists_max_image S (fun p => dist p.1 p.2) hS).choose_spec.1
      have hp1 : p.1 = (hs.choose : EuclideanSpace ℝ (Fin d)) := by
        have := (Finset.mem_product.mp hp_mem).1
        rw [him, Finset.mem_singleton] at this
        exact this
      have hp2 : p.2 = (hs.choose : EuclideanSpace ℝ (Fin d)) := by
        have := (Finset.mem_product.mp hp_mem).2
        rw [him, Finset.mem_singleton] at this
        exact this
      change (1 / 2 : ℝ) • (p.1 + p.2) = _
      rw [hp1, hp2, ← two_smul ℝ _, smul_smul]
      norm_num
    rw [hrc, dist_self]
    norm_num
  · rw [dist_comm]
    exact dist_snap_le hnet _

private lemma dist_Bset_mem_le
    (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (hK_ne : K.Nonempty) {F : Finset K} (hF : F.Nonempty) {D : ℝ} (hD0 : 0 ≤ D)
    (hDiam : ∀ x ∈ F, ∀ y ∈ F, dist (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) ≤ D)
    {a : K} (ha : a ∈ F) :
    dist (a : EuclideanSpace ℝ (Fin d)) (Bset hnet hK_ne F : EuclideanSpace ℝ (Fin d)) ≤
      (7 / 8 : ℝ) * D + 1 := by
  have h1 : dist (a : EuclideanSpace ℝ (Fin d)) (rawCenter (F.image Subtype.val) (hF.image _)) ≤
      (7 / 8 : ℝ) * D := by
    refine dist_rawCenter_le (F.image Subtype.val) (hF.image _) hD0 ?_ (a : EuclideanSpace ℝ (Fin d))
      (Finset.mem_image_of_mem _ ha)
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
    exact hDiam x' hx' y' hy'
  have h2 := dist_Bset_rawCenter_le hnet hK_ne F hF
  calc
    dist (a : EuclideanSpace ℝ (Fin d)) (Bset hnet hK_ne F : EuclideanSpace ℝ (Fin d))
      ≤ dist (a : EuclideanSpace ℝ (Fin d)) (rawCenter (F.image Subtype.val) (hF.image _)) +
          dist (rawCenter (F.image Subtype.val) (hF.image _))
            (Bset hnet hK_ne F : EuclideanSpace ℝ (Fin d)) := dist_triangle _ _ _
    _ ≤ (7 / 8 : ℝ) * D + 1 := by
        rw [dist_comm (rawCenter _ _)]
        linarith

private lemma dist_Bset_Bset_le
    (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (hK_ne : K.Nonempty) {F₁ F₂ : Finset K} (h₁ : F₁.Nonempty) (h₂ : F₂.Nonempty)
    (hsub : F₁ ⊆ F₂) {D : ℝ} (hD0 : 0 ≤ D)
    (hDiam : ∀ x ∈ F₂, ∀ y ∈ F₂, dist (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) ≤ D) :
    dist (Bset hnet hK_ne F₁ : EuclideanSpace ℝ (Fin d))
      (Bset hnet hK_ne F₂ : EuclideanSpace ℝ (Fin d)) ≤ (7 / 8 : ℝ) * D + 2 := by
  have h1 := dist_Bset_rawCenter_le hnet hK_ne F₁ h₁
  have h2 := dist_Bset_rawCenter_le hnet hK_ne F₂ h₂
  have hm : dist (rawCenter (F₁.image Subtype.val) (h₁.image _))
      (rawCenter (F₂.image Subtype.val) (h₂.image _)) ≤ (7 / 8 : ℝ) * D := by
    refine dist_rawCenter_rawCenter (h₁.image _) (h₂.image _) (Finset.image_subset_image hsub) hD0 ?_
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
    exact hDiam x' hx' y' hy'
  calc
    dist (Bset hnet hK_ne F₁ : EuclideanSpace ℝ (Fin d))
        (Bset hnet hK_ne F₂ : EuclideanSpace ℝ (Fin d))
      ≤ dist (Bset hnet hK_ne F₁ : EuclideanSpace ℝ (Fin d))
            (rawCenter (F₁.image Subtype.val) (h₁.image _)) +
          dist (rawCenter (F₁.image Subtype.val) (h₁.image _))
            (rawCenter (F₂.image Subtype.val) (h₂.image _)) +
          dist (rawCenter (F₂.image Subtype.val) (h₂.image _))
            (Bset hnet hK_ne F₂ : EuclideanSpace ℝ (Fin d)) := by
        have ht1 := dist_triangle
          (Bset hnet hK_ne F₁ : EuclideanSpace ℝ (Fin d))
          (rawCenter (F₁.image Subtype.val) (h₁.image _))
          (Bset hnet hK_ne F₂ : EuclideanSpace ℝ (Fin d))
        have ht2 := dist_triangle
          (rawCenter (F₁.image Subtype.val) (h₁.image _))
          (rawCenter (F₂.image Subtype.val) (h₂.image _))
          (Bset hnet hK_ne F₂ : EuclideanSpace ℝ (Fin d))
        linarith
    _ ≤ 1 + (7 / 8 : ℝ) * D + 1 := by
        rw [dist_comm (rawCenter (F₂.image Subtype.val) (h₂.image _))]
        linarith
    _ = (7 / 8 : ℝ) * D + 2 := by ring

/-- Barycenter vertex `B σ` of an ordered simplex `σ`. -/
private noncomputable def Bvert
    (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (hK_ne : K.Nonempty) {n : ℕ} (σ : FullSimp K n) : K :=
  Bset hnet hK_ne (Finset.univ.image σ)

/-- Barycentric subdivision operator `sd` on unconstrained chains. -/
private noncomputable def sd
    (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (hK_ne : K.Nonempty) : ∀ n : ℕ, (FullSimp K n →₀ ℤ) →+ (FullSimp K n →₀ ℤ)
  | 0 => AddMonoidHom.id _
  | n + 1 =>
      extendZ fun σ =>
        cone K (Bvert hnet hK_ne σ) n (sd hnet hK_ne n (bdFull K n (Finsupp.single σ (1 : ℤ))))

private lemma bdFull_sd
    (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (hK_ne : K.Nonempty) :
    ∀ (n : ℕ) (c : FullSimp K (n + 1) →₀ ℤ),
      bdFull K n (sd hnet hK_ne (n + 1) c) = sd hnet hK_ne n (bdFull K n c)
  | 0, c => by
    have hhom :
        (bdFull K 0).comp (sd hnet hK_ne 1) = (sd hnet hK_ne 0).comp (bdFull K 0) := by
      refine addHom_ext_one fun σ => ?_
      simp only [AddMonoidHom.comp_apply, sd, extendZ_single_one, AddMonoidHom.id_apply]
      rw [bdFull_cone_zero, augFull_bdFull, zero_smul, sub_zero]
    exact DFunLike.congr_fun hhom c
  | n + 1, c => by
    have hhom :
        (bdFull K (n + 1)).comp (sd hnet hK_ne (n + 2)) =
          (sd hnet hK_ne (n + 1)).comp (bdFull K (n + 1)) := by
      refine addHom_ext_one fun σ => ?_
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
      conv_lhs => rhs; rw [sd, extendZ_single_one]
      rw [bdFull_cone_succ, bdFull_sd hnet hK_ne n, bdFull_bdFull, map_zero, map_zero, sub_zero]
    exact DFunLike.congr_fun hhom c

/-- Chain homotopy `T` between `id` and `sd`. -/
private noncomputable def homotT
    (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (hK_ne : K.Nonempty) : ∀ n : ℕ, (FullSimp K n →₀ ℤ) →+ (FullSimp K (n + 1) →₀ ℤ)
  | 0 => 0
  | n + 1 =>
      extendZ fun σ =>
        cone K (Bvert hnet hK_ne σ) (n + 1)
          (sd hnet hK_ne (n + 1) (Finsupp.single σ (1 : ℤ)) - Finsupp.single σ (1 : ℤ) -
            homotT hnet hK_ne n (bdFull K n (Finsupp.single σ (1 : ℤ))))

private lemma bdFull_homotT
    (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (hK_ne : K.Nonempty) :
    ∀ (n : ℕ) (c : FullSimp K (n + 1) →₀ ℤ),
      bdFull K (n + 1) (homotT hnet hK_ne (n + 1) c) + homotT hnet hK_ne n (bdFull K n c) =
        sd hnet hK_ne (n + 1) c - c
  | 0, c => by
    have hhom :
        (bdFull K 1).comp (homotT hnet hK_ne 1) + (homotT hnet hK_ne 0).comp (bdFull K 0) =
          sd hnet hK_ne 1 - AddMonoidHom.id _ := by
      refine addHom_ext_one fun σ => ?_
      simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.zero_apply,
        add_zero, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, homotT, extendZ_single_one,
        sub_zero]
      rw [bdFull_cone_succ, map_sub, bdFull_sd hnet hK_ne 0, sd, AddMonoidHom.id_apply, sub_self,
        map_zero, sub_zero]
    exact DFunLike.congr_fun hhom c
  | n + 1, c => by
    have hhom :
        (bdFull K (n + 2)).comp (homotT hnet hK_ne (n + 2)) +
            (homotT hnet hK_ne (n + 1)).comp (bdFull K (n + 1)) =
          sd hnet hK_ne (n + 2) - AddMonoidHom.id _ := by
      refine addHom_ext_one fun σ => ?_
      rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        AddMonoidHom.sub_apply, AddMonoidHom.id_apply]
      conv_lhs => lhs; rhs; rw [homotT, extendZ_single_one]
      rw [bdFull_cone_succ]
      have hbd_zero :
          bdFull K (n + 1)
            (sd hnet hK_ne (n + 2) (Finsupp.single σ (1 : ℤ)) - Finsupp.single σ (1 : ℤ) -
              homotT hnet hK_ne (n + 1) (bdFull K (n + 1) (Finsupp.single σ (1 : ℤ)))) = 0 := by
        rw [map_sub, map_sub, bdFull_sd hnet hK_ne (n + 1)]
        have hih := bdFull_homotT hnet hK_ne n (bdFull K (n + 1) (Finsupp.single σ (1 : ℤ)))
        rw [bdFull_bdFull, map_zero, add_zero] at hih
        rw [hih, sub_self]
      rw [hbd_zero, map_zero, sub_zero]
      abel
    exact DFunLike.congr_fun hhom c

/-- Diameter predicate for simplices in a chain. -/
def ChainDiam (D : ℝ) {n : ℕ} (c : FullSimp K n →₀ ℤ) : Prop :=
  ∀ σ ∈ c.support, ∀ i j : Fin (n + 1),
    dist (σ i : EuclideanSpace ℝ (Fin d)) (σ j : EuclideanSpace ℝ (Fin d)) ≤ D

private lemma chainDiam_mono {D₁ D₂ : ℝ} (h : D₁ ≤ D₂) {n : ℕ} {c : FullSimp K n →₀ ℤ}
    (hc : ChainDiam D₁ c) : ChainDiam D₂ c :=
  fun σ hσ i j => (hc σ hσ i j).trans h

private lemma chainDiam_add {D : ℝ} {n : ℕ} {c₁ c₂ : FullSimp K n →₀ ℤ}
    (h₁ : ChainDiam D c₁) (h₂ : ChainDiam D c₂) : ChainDiam D (c₁ + c₂) := by
  intro σ hσ i j
  rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h | h
  · exact h₁ σ h i j
  · exact h₂ σ h i j

private lemma chainDiam_neg {D : ℝ} {n : ℕ} {c : FullSimp K n →₀ ℤ}
    (hc : ChainDiam D c) : ChainDiam D (-c) := by
  intro σ hσ i j
  rw [Finsupp.support_neg] at hσ
  exact hc σ hσ i j

private lemma chainDiam_sub {D : ℝ} {n : ℕ} {c₁ c₂ : FullSimp K n →₀ ℤ}
    (h₁ : ChainDiam D c₁) (h₂ : ChainDiam D c₂) : ChainDiam D (c₁ - c₂) := by
  rw [sub_eq_add_neg]
  exact chainDiam_add h₁ (chainDiam_neg h₂)

private lemma chainDiam_zsmul {D : ℝ} {n : ℕ} (a : ℤ) {c : FullSimp K n →₀ ℤ}
    (hc : ChainDiam D c) : ChainDiam D (a • c) := by
  intro σ hσ i j
  exact hc σ (Finsupp.support_smul hσ) i j

private lemma chainDiam_finset_sum {ι : Type*} {s : Finset ι} {D : ℝ} {n : ℕ}
    {f : ι → FullSimp K n →₀ ℤ} (hf : ∀ x ∈ s, ChainDiam D (f x)) :
    ChainDiam D (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro σ hσ
    simp at hσ
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact chainDiam_add (hf x (Finset.mem_insert_self x s))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

private lemma chainDiam_extendZ {α : Type*} {D : ℝ} {n : ℕ} (f : α → FullSimp K n →₀ ℤ)
    {c : α →₀ ℤ} (hc : ∀ a ∈ c.support, ChainDiam D (f a)) :
    ChainDiam D (extendZ f c) := by
  have hsum : extendZ f c = c.sum (fun a k => k • f a) := rfl
  rw [hsum, Finsupp.sum]
  exact chainDiam_finset_sum fun a ha => chainDiam_zsmul (c a) (hc a ha)

private lemma chainDiam_bdFull {D : ℝ} {n : ℕ} {c : FullSimp K (n + 1) →₀ ℤ}
    (hc : ChainDiam D c) : ChainDiam D (bdFull K n c) := by
  refine chainDiam_extendZ _ fun σ hσ => ?_
  refine chainDiam_finset_sum fun i _ => chainDiam_zsmul _ ?_
  intro τ hτ a b
  have hτeq : τ = faceFull K σ i := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
  subst hτeq
  exact hc σ hσ (i.succAbove a) (i.succAbove b)

/-- A simplex whose vertices are nested `Bset` points of faces in `A`. -/
private def AllNested (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (hK_ne : K.Nonempty) (A : Finset K) {m : ℕ} (τ : FullSimp K m) : Prop :=
  ∃ v : Fin (m + 1) → Finset K,
    (∀ i, (v i).Nonempty ∧ v i ⊆ A ∧ τ i = Bset hnet hK_ne (v i)) ∧
    ∀ i j, v i ⊆ v j ∨ v j ⊆ v i

/-- A simplex whose vertices are either nested `Bset` points or original vertices in `A`. -/
private def GoodSimplex (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (hK_ne : K.Nonempty) (A : Finset K) {m : ℕ} (τ : FullSimp K m) : Prop :=
  ∃ v : Fin (m + 1) → Finset K,
    (∀ i, (v i).Nonempty ∧ v i ⊆ A ∧ τ i = Bset hnet hK_ne (v i)) ∧
    ∀ i j, v i ⊆ v j ∨ v j ⊆ v i ∨ ((∃ a ∈ A, v i = {a}) ∧ (∃ b ∈ A, v j = {b}))

private lemma allNested_to_goodSimplex
    {hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1}
    {hK_ne : K.Nonempty} {A : Finset K} {m : ℕ} {τ : FullSimp K m}
    (h : AllNested hnet hK_ne A τ) : GoodSimplex hnet hK_ne A τ := by
  rcases h with ⟨v, hv, hnest⟩
  exact ⟨v, hv, fun i j => (hnest i j).elim Or.inl (fun h' => Or.inr (Or.inl h'))⟩

private lemma allNested_mono
    {hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1}
    {hK_ne : K.Nonempty} {A₁ A₂ : Finset K} (hsub : A₁ ⊆ A₂) {m : ℕ} {τ : FullSimp K m}
    (h : AllNested hnet hK_ne A₁ τ) : AllNested hnet hK_ne A₂ τ := by
  rcases h with ⟨v, hv, hnest⟩
  exact ⟨v, fun i => ⟨(hv i).1, (hv i).2.1.trans hsub, (hv i).2.2⟩, hnest⟩

private lemma goodSimplex_mono
    {hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1}
    {hK_ne : K.Nonempty} {A₁ A₂ : Finset K} (hsub : A₁ ⊆ A₂) {m : ℕ} {τ : FullSimp K m}
    (h : GoodSimplex hnet hK_ne A₁ τ) : GoodSimplex hnet hK_ne A₂ τ := by
  rcases h with ⟨v, hv, hgood⟩
  refine ⟨v, fun i => ⟨(hv i).1, (hv i).2.1.trans hsub, (hv i).2.2⟩, fun i j => ?_⟩
  rcases hgood i j with h1 | h2 | ⟨⟨a, ha, hvi⟩, ⟨b, hb, hvj⟩⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨⟨a, hsub ha, hvi⟩, ⟨b, hsub hb, hvj⟩⟩)

private lemma goodSimplex_self
    (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (hK_ne : K.Nonempty) {m : ℕ} (σ : FullSimp K m) :
    GoodSimplex hnet hK_ne (Finset.univ.image σ) σ := by
  refine ⟨fun i => {σ i}, fun i => ⟨Finset.singleton_nonempty _, ?_, ?_⟩, fun i j => ?_⟩
  · exact Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · exact (Bset_singleton hnet hK_ne (σ i)).symm
  · exact Or.inr (Or.inr ⟨⟨σ i, Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩,
      ⟨σ j, Finset.mem_image_of_mem _ (Finset.mem_univ j), rfl⟩⟩)

private lemma allNested_cone
    {hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1}
    {hK_ne : K.Nonempty} {A : Finset K} (hA : A.Nonempty) {m : ℕ} {τ : FullSimp K m}
    (h : AllNested hnet hK_ne A τ) :
    AllNested hnet hK_ne A (Fin.cons (Bset hnet hK_ne A) τ) := by
  rcases h with ⟨v, hv, hnest⟩
  refine ⟨Fin.cons A v, fun i => ?_, fun i j => ?_⟩
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · exact ⟨hA, Finset.Subset.refl A, rfl⟩
    · exact hv i'
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact Or.inl (Finset.Subset.refl A)
    · exact Or.inr (hv j').2.1
    · exact Or.inl (hv i').2.1
    · exact hnest i' j'

private lemma goodSimplex_cone
    {hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1}
    {hK_ne : K.Nonempty} {A : Finset K} (hA : A.Nonempty) {m : ℕ} {τ : FullSimp K m}
    (h : GoodSimplex hnet hK_ne A τ) :
    GoodSimplex hnet hK_ne A (Fin.cons (Bset hnet hK_ne A) τ) := by
  rcases h with ⟨v, hv, hgood⟩
  refine ⟨Fin.cons A v, fun i => ?_, fun i j => ?_⟩
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · exact ⟨hA, Finset.Subset.refl A, rfl⟩
    · exact hv i'
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact Or.inl (Finset.Subset.refl A)
    · exact Or.inr (Or.inl (hv j').2.1)
    · exact Or.inl (hv i').2.1
    · exact hgood i' j'

private lemma support_extendZ_prop {α β : Type*} (f : α → β →₀ ℤ) (P : β → Prop)
    {c : α →₀ ℤ} (hc : ∀ a ∈ c.support, ∀ b ∈ (f a).support, P b) :
    ∀ b ∈ (extendZ f c).support, P b := by
  classical
  intro b hb
  have hsum : extendZ f c = c.sum (fun a k => k • f a) := rfl
  rw [hsum, Finsupp.sum] at hb
  have hex := Finsupp.support_finsetSum hb
  rcases Finset.mem_biUnion.mp hex with ⟨a, ha, hb'⟩
  exact hc a ha b (Finsupp.support_smul hb')

private lemma support_cone_prop {p : K} {n : ℕ} {c : FullSimp K n →₀ ℤ}
    {P : FullSimp K (n + 1) → Prop}
    (hc : ∀ ρ ∈ c.support, P (Fin.cons p ρ)) :
    ∀ η ∈ (cone K p n c).support, P η :=
  support_extendZ_prop _ P fun ρ hρ η hη => by
    have hηeq : η = Fin.cons p ρ := Finset.mem_singleton.mp (Finsupp.support_single_subset hη)
    rw [hηeq]
    exact hc ρ hρ

private lemma support_add_prop {β : Type*} {c₁ c₂ : β →₀ ℤ} {P : β → Prop}
    (h₁ : ∀ b ∈ c₁.support, P b) (h₂ : ∀ b ∈ c₂.support, P b) :
    ∀ b ∈ (c₁ + c₂).support, P b := by
  classical
  intro b hb
  rcases Finset.mem_union.mp (Finsupp.support_add hb) with h | h
  · exact h₁ b h
  · exact h₂ b h

private lemma support_sub_prop {β : Type*} {c₁ c₂ : β →₀ ℤ} {P : β → Prop}
    (h₁ : ∀ b ∈ c₁.support, P b) (h₂ : ∀ b ∈ c₂.support, P b) :
    ∀ b ∈ (c₁ - c₂).support, P b := by
  rw [sub_eq_add_neg]
  refine support_add_prop h₁ fun b hb => ?_
  rw [Finsupp.support_neg] at hb
  exact h₂ b hb

private lemma sd_allNested
    (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (hK_ne : K.Nonempty) :
    ∀ (n : ℕ) (σ : FullSimp K n) (τ : FullSimp K n),
      τ ∈ (sd hnet hK_ne n (Finsupp.single σ (1 : ℤ))).support →
        AllNested hnet hK_ne (Finset.univ.image σ) τ := by
  intro n
  induction n with
  | zero =>
    intro σ τ hτ
    rw [sd, AddMonoidHom.id_apply] at hτ
    have hτeq : τ = σ := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
    rw [hτeq]
    refine ⟨fun _ => {σ 0}, fun i => ⟨Finset.singleton_nonempty _, ?_, ?_⟩, fun i j => ?_⟩
    · fin_cases i
      exact Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 1)))
    · fin_cases i
      exact (Bset_singleton hnet hK_ne (σ 0)).symm
    · fin_cases i; fin_cases j
      exact Or.inl (Finset.Subset.refl _)
  | succ n ih =>
    classical
    intro σ τ hτ
    rw [sd, extendZ_single_one] at hτ
    refine support_cone_prop (fun ρ hρ => allNested_cone (Finset.univ_nonempty.image σ) ?_) τ hτ
    rw [bdFull_single, map_sum] at hρ
    rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hρ) with ⟨i, _, hρ'⟩
    rw [map_zsmul] at hρ'
    have hface := ih (faceFull K σ i) ρ (Finsupp.support_smul hρ')
    refine allNested_mono ?_ hface
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (i.succAbove k))

private lemma homotT_goodSimplex
    (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (hK_ne : K.Nonempty) :
    ∀ (n : ℕ) (σ : FullSimp K n) (τ : FullSimp K (n + 1)),
      τ ∈ (homotT hnet hK_ne n (Finsupp.single σ (1 : ℤ))).support →
        GoodSimplex hnet hK_ne (Finset.univ.image σ) τ := by
  intro n
  induction n with
  | zero =>
    intro σ τ hτ
    rw [homotT] at hτ
    simp at hτ
  | succ n ih =>
    classical
    intro σ τ hτ
    rw [homotT, extendZ_single_one] at hτ
    refine support_cone_prop (fun ρ hρ => goodSimplex_cone (Finset.univ_nonempty.image σ) ?_) τ hτ
    refine support_sub_prop ?_ ?_ ρ hρ
    · refine support_sub_prop ?_ ?_
      · intro ρ' hρ'
        exact allNested_to_goodSimplex (sd_allNested hnet hK_ne (n + 1) σ ρ' hρ')
      · intro ρ' hρ'
        have hρeq : ρ' = σ := Finset.mem_singleton.mp (Finsupp.support_single_subset hρ')
        rw [hρeq]
        exact goodSimplex_self hnet hK_ne σ
    · intro ρ' hρ'
      rw [bdFull_single, map_sum] at hρ'
      rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hρ') with ⟨i, _, hρ''⟩
      rw [map_zsmul] at hρ''
      have hih := ih (faceFull K σ i) ρ' (Finsupp.support_smul hρ'')
      refine goodSimplex_mono ?_ hih
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (i.succAbove k))

private lemma allNested_diam_le
    {hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1}
    {hK_ne : K.Nonempty} {A : Finset K} {D : ℝ} (hD0 : 0 ≤ D)
    (hDiam : ∀ x ∈ A, ∀ y ∈ A, dist (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) ≤ D)
    {m : ℕ} {τ : FullSimp K m} (h : AllNested hnet hK_ne A τ) :
    ∀ i j : Fin (m + 1), dist (τ i : EuclideanSpace ℝ (Fin d)) (τ j : EuclideanSpace ℝ (Fin d)) ≤
      (7 / 8 : ℝ) * D + 2 := by
  intro i j
  rcases h with ⟨v, hv, hnest⟩
  rw [(hv i).2.2, (hv j).2.2]
  rcases hnest i j with hij | hji
  · exact dist_Bset_Bset_le hnet hK_ne (hv i).1 (hv j).1 hij hD0 fun x hx y hy =>
      hDiam x ((hv j).2.1 hx) y ((hv j).2.1 hy)
  · rw [dist_comm]
    exact dist_Bset_Bset_le hnet hK_ne (hv j).1 (hv i).1 hji hD0 fun x hx y hy =>
      hDiam x ((hv i).2.1 hx) y ((hv i).2.1 hy)

private lemma goodSimplex_diam_le
    {hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1}
    {hK_ne : K.Nonempty} {A : Finset K} {D : ℝ} (hD0 : 0 ≤ D)
    (hDiam : ∀ x ∈ A, ∀ y ∈ A, dist (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) ≤ D)
    {m : ℕ} {τ : FullSimp K m} (h : GoodSimplex hnet hK_ne A τ) :
    ∀ i j : Fin (m + 1), dist (τ i : EuclideanSpace ℝ (Fin d)) (τ j : EuclideanSpace ℝ (Fin d)) ≤
      max D ((7 / 8 : ℝ) * D + 2) := by
  intro i j
  rcases h with ⟨v, hv, hgood⟩
  rw [(hv i).2.2, (hv j).2.2]
  rcases hgood i j with hij | hji | ⟨⟨a, ha, hvi⟩, ⟨b, hb, hvj⟩⟩
  · exact (dist_Bset_Bset_le hnet hK_ne (hv i).1 (hv j).1 hij hD0 fun x hx y hy =>
      hDiam x ((hv j).2.1 hx) y ((hv j).2.1 hy)).trans (le_max_right _ _)
  · rw [dist_comm]
    exact (dist_Bset_Bset_le hnet hK_ne (hv j).1 (hv i).1 hji hD0 fun x hx y hy =>
      hDiam x ((hv i).2.1 hx) y ((hv i).2.1 hy)).trans (le_max_right _ _)
  · rw [hvi, hvj, Bset_singleton, Bset_singleton]
    exact (hDiam a ha b hb).trans (le_max_left _ _)

private lemma chainDiam_sd
    (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (hK_ne : K.Nonempty) {D : ℝ} (hD0 : 0 ≤ D) {n : ℕ} {c : FullSimp K n →₀ ℤ}
    (hc : ChainDiam D c) :
    ChainDiam ((7 / 8 : ℝ) * D + 2) (sd hnet hK_ne n c) := by
  cases n with
  | zero =>
    rw [sd, AddMonoidHom.id_apply]
    intro σ hσ i j
    fin_cases i
    fin_cases j
    simp only [dist_self]
    positivity
  | succ m =>
    rw [sd]
    refine chainDiam_extendZ _ fun σ hσ τ hτ => ?_
    have hτ' : τ ∈ (sd hnet hK_ne (m + 1) (Finsupp.single σ (1 : ℤ))).support := by
      rwa [sd, extendZ_single_one]
    have han := sd_allNested hnet hK_ne (m + 1) σ τ hτ'
    refine allNested_diam_le hD0 ?_ han
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
    exact hc σ hσ a b

private lemma chainDiam_homotT
    (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (hK_ne : K.Nonempty) {D : ℝ} (hD0 : 0 ≤ D) {n : ℕ} {c : FullSimp K n →₀ ℤ}
    (hc : ChainDiam D c) :
    ChainDiam (max D ((7 / 8 : ℝ) * D + 2)) (homotT hnet hK_ne n c) := by
  cases n with
  | zero =>
    rw [homotT]
    intro σ hσ
    simp at hσ
  | succ m =>
    rw [homotT]
    refine chainDiam_extendZ _ fun σ hσ τ hτ => ?_
    have hτ' : τ ∈ (homotT hnet hK_ne (m + 1) (Finsupp.single σ (1 : ℤ))).support := by
      rwa [homotT, extendZ_single_one]
    have hg := homotT_goodSimplex hnet hK_ne (m + 1) σ τ hτ'
    refine goodSimplex_diam_le hD0 ?_ hg
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
    exact hc σ hσ a b

/-- Map every vertex of a chain by `f : K → K`. -/
noncomputable def mapChain (f : K → K) (n : ℕ) : (FullSimp K n →₀ ℤ) →+ (FullSimp K n →₀ ℤ) :=
  extendZ fun σ => Finsupp.single (f ∘ σ) (1 : ℤ)

@[simp]
lemma mapChain_single (f : K → K) {n : ℕ} (σ : FullSimp K n) :
    mapChain f n (Finsupp.single σ (1 : ℤ)) = Finsupp.single (f ∘ σ) (1 : ℤ) :=
  extendZ_single_one _ _

lemma bdFull_mapChain (f : K → K) (n : ℕ) (c : FullSimp K (n + 1) →₀ ℤ) :
    bdFull K n (mapChain f (n + 1) c) = mapChain f n (bdFull K n c) := by
  have hhom : (bdFull K n).comp (mapChain f (n + 1)) = (mapChain f n).comp (bdFull K n) := by
    refine addHom_ext_one fun σ => ?_
    simp only [AddMonoidHom.comp_apply, mapChain_single, bdFull_single, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
  exact DFunLike.congr_fun hhom c

/-- The `i`-th prism simplex joining `f ∘ σ` and `g ∘ σ`. -/
def prismSimp {n : ℕ} (f g : K → K) (σ : FullSimp K n) (i : Fin (n + 1)) : FullSimp K (n + 1) :=
  fun k =>
    if h : k.1 ≤ i.1 then f (σ ⟨k.1, Nat.lt_of_le_of_lt h i.isLt⟩)
    else g (σ ⟨k.1 - 1, by omega⟩)

/-- Intermediate `n`-simplex `[f(σ 0), ..., f(σ (s-1)), g(σ s), ..., g(σ n)]`. -/
def midSimp {n : ℕ} (f g : K → K) (σ : FullSimp K n) (s : ℕ) : FullSimp K n :=
  fun m => if m.1 < s then f (σ m) else g (σ m)

/-- Prism chain homotopy between `mapChain f` and `mapChain g`. -/
noncomputable def prism (f g : K → K) (n : ℕ) :
    (FullSimp K n →₀ ℤ) →+ (FullSimp K (n + 1) →₀ ℤ) :=
  extendZ fun σ =>
    ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (prismSimp f g σ i) (1 : ℤ)

@[simp]
lemma prism_single (f g : K → K) {n : ℕ} (σ : FullSimp K n) :
    prism f g n (Finsupp.single σ (1 : ℤ)) =
      ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (prismSimp f g σ i) (1 : ℤ) :=
  extendZ_single_one _ _

lemma bdFull_prism_zero (f g : K → K) (c : FullSimp K 0 →₀ ℤ) :
    bdFull K 0 (prism f g 0 c) = mapChain g 0 c - mapChain f 0 c := by
  have hhom :
      (bdFull K 0).comp (prism f g 0) = mapChain g 0 - mapChain f 0 := by
    refine addHom_ext_one fun σ => ?_
    rw [AddMonoidHom.comp_apply, prism_single, Fin.sum_univ_one, Fin.val_zero, pow_zero,
      one_smul, bdFull_single, Fin.sum_univ_two, AddMonoidHom.sub_apply,
      mapChain_single, mapChain_single]
    rw [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, one_smul, sub_eq_add_neg]
    have h0 : faceFull K (prismSimp f g σ 0) 0 = g ∘ σ := by
      ext k
      fin_cases k
      simp [faceFull, prismSimp]
    have h1 : faceFull K (prismSimp f g σ 0) 1 = f ∘ σ := by
      ext k
      fin_cases k
      simp [faceFull, prismSimp]
    rw [h0, h1]
  exact DFunLike.congr_fun hhom c

lemma bdFull_prism_succ (f g : K → K) (n : ℕ) (c : FullSimp K (n + 1) →₀ ℤ) :
    bdFull K (n + 1) (prism f g (n + 1) c) + prism f g n (bdFull K n c) =
      mapChain g (n + 1) c - mapChain f (n + 1) c := by
  have hhom :
      (bdFull K (n + 1)).comp (prism f g (n + 1)) + (prism f g n).comp (bdFull K n) =
        mapChain g (n + 1) - mapChain f (n + 1) := by
    refine addHom_ext_one fun σ => ?_
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, prism_single, map_sum, map_zsmul,
      bdFull_single, AddMonoidHom.sub_apply, mapChain_single]
    let termL : Fin (n + 2) × Fin (n + 3) → (FullSimp K (n + 1) →₀ ℤ) := fun p =>
      ((-1 : ℤ) ^ (p.1 : ℕ) * (-1 : ℤ) ^ (p.2 : ℕ)) •
        Finsupp.single (faceFull K (prismSimp f g σ p.1) p.2) (1 : ℤ)
    let termR : Fin (n + 2) × Fin (n + 1) → (FullSimp K (n + 1) →₀ ℤ) := fun q =>
      ((-1 : ℤ) ^ (q.1 : ℕ) * (-1 : ℤ) ^ (q.2 : ℕ)) •
        Finsupp.single (prismSimp f g (faceFull K σ q.1) q.2) (1 : ℤ)
    have hsumL :
        (∑ i : Fin (n + 2), ∑ j : Fin (n + 3),
          ((-1 : ℤ) ^ (i : ℕ)) • ((-1 : ℤ) ^ (j : ℕ)) •
            Finsupp.single (faceFull K (prismSimp f g σ i) j) (1 : ℤ)) =
          ∑ p : Fin (n + 2) × Fin (n + 3), termL p := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [termL]
      rw [smul_smul]
    have hsumR :
        (∑ j' : Fin (n + 2), ∑ i' : Fin (n + 1),
          ((-1 : ℤ) ^ (j' : ℕ)) • ((-1 : ℤ) ^ (i' : ℕ)) •
            Finsupp.single (prismSimp f g (faceFull K σ j') i') (1 : ℤ)) =
          ∑ q : Fin (n + 2) × Fin (n + 1), termR q := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp [termR]
      rw [smul_smul]
    simp_rw [Finset.smul_sum]
    rw [hsumL, hsumR]
    classical
    let L_lt := Finset.univ.filter (fun p : Fin (n + 2) × Fin (n + 3) => p.2.1 < p.1.1)
    let L_eq := Finset.univ.filter (fun p : Fin (n + 2) × Fin (n + 3) => p.2.1 = p.1.1)
    let L_succ := Finset.univ.filter (fun p : Fin (n + 2) × Fin (n + 3) => p.2.1 = p.1.1 + 1)
    let L_gt := Finset.univ.filter (fun p : Fin (n + 2) × Fin (n + 3) => p.1.1 + 1 < p.2.1)
    let R_le := Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.1.1 ≤ q.2.1)
    let R_gt := Finset.univ.filter (fun q : Fin (n + 2) × Fin (n + 1) => q.2.1 < q.1.1)
    have hL_part : Finset.univ = L_lt ∪ L_eq ∪ L_succ ∪ L_gt := by
      ext p
      simp only [L_lt, L_eq, L_succ, L_gt, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      omega
    have hL_d1 : Disjoint L_lt L_eq := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hL_d2 : Disjoint (L_lt ∪ L_eq) L_succ := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega,
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
    have hL_d3 : Disjoint (L_lt ∪ L_eq ∪ L_succ) L_gt := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega,
         Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩,
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
    have hR_part : Finset.univ = R_le ∪ R_gt := by
      ext q
      simp only [R_le, R_gt, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      omega
    have hR_d : Disjoint R_le R_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hLR1 : ∑ p ∈ L_lt, termL p = - ∑ q ∈ R_le, termR q := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij'
        (fun p hp => (⟨p.2.1, by simp [L_lt] at hp; omega⟩,
                      ⟨p.1.1 - 1, by simp [L_lt] at hp; omega⟩))
        (fun q hq => (q.2.succ, q.1.castSucc))
        (fun p hp => ?_)
        (fun q hq => ?_)
        (fun p hp => ?_)
        (fun q hq => ?_)
        (fun p hp => ?_)
      · rcases p with ⟨i, j⟩
        simp only [L_lt, R_le, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        omega
      · rcases q with ⟨j', i'⟩
        simp only [L_lt, R_le, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        change j'.1 < i'.1 + 1
        omega
      · rcases p with ⟨i, j⟩
        simp only [L_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        ext <;> simp <;> omega
      · rcases q with ⟨j', i'⟩
        ext <;> simp
      · rcases p with ⟨i, j⟩
        simp only [L_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        dsimp [termL, termR]
        have hface :
            faceFull K (prismSimp f g σ i) j =
              prismSimp f g (faceFull K σ ⟨j.1, by omega⟩) ⟨i.1 - 1, by omega⟩ := by
          funext k
          dsimp [faceFull, prismSimp]
          have hjb : j.1 < i.1 := hp
          by_cases hkj : k.1 < j.1
          · have h1 : (j.succAbove k).1 = k.1 := by
              rw [Fin.succAbove_of_castSucc_lt j k (Fin.lt_def.mpr hkj)]
              rfl
            have h2 : k.1 ≤ i.1 - 1 := by omega
            have h3 : (j.succAbove k).1 ≤ i.1 := by rw [h1]; omega
            rw [dif_pos h3, dif_pos h2]
            have hs : ((⟨j.1, by omega⟩ : Fin (n + 2)).succAbove ⟨k.1, by omega⟩).1 = k.1 := by
              rw [Fin.succAbove_of_castSucc_lt (⟨j.1, by omega⟩ : Fin (n + 2))
                (⟨k.1, by omega⟩ : Fin (n + 1)) (Fin.lt_def.mpr hkj)]
              rfl
            refine congrArg f (congrArg σ (Fin.ext ?_))
            dsimp only
            omega
          · have h1 : (j.succAbove k).1 = k.1 + 1 := by
              rw [Fin.succAbove_of_le_castSucc j k
                (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))]
              rfl
            by_cases hki : k.1 ≤ i.1 - 1
            · have h3 : (j.succAbove k).1 ≤ i.1 := by rw [h1]; omega
              rw [dif_pos h3, dif_pos hki]
              have hs : ((⟨j.1, by omega⟩ : Fin (n + 2)).succAbove ⟨k.1, by omega⟩).1 = k.1 + 1 := by
                rw [Fin.succAbove_of_le_castSucc (⟨j.1, by omega⟩ : Fin (n + 2))
                  (⟨k.1, by omega⟩ : Fin (n + 1)) (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))]
                rfl
              refine congrArg f (congrArg σ (Fin.ext ?_))
              dsimp only
              omega
            · have h3 : ¬ (j.succAbove k).1 ≤ i.1 := by rw [h1]; omega
              rw [dif_neg h3, dif_neg hki]
              have hs : ((⟨j.1, by omega⟩ : Fin (n + 2)).succAbove ⟨k.1 - 1, by omega⟩).1 = k.1 := by
                rw [Fin.succAbove_of_le_castSucc (⟨j.1, by omega⟩ : Fin (n + 2))
                  (⟨k.1 - 1, by omega⟩ : Fin (n + 1))
                  (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; change j.1 ≤ k.1 - 1; omega))]
                change (k.1 - 1) + 1 = k.1
                omega
              refine congrArg g (congrArg σ (Fin.ext ?_))
              dsimp only
              omega
        rw [hface, ← neg_smul]
        congr 1
        have hpow : (-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (j : ℕ) =
            - ((-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^ ((i : ℕ) - 1)) := by
          have hi0 : 1 ≤ (i : ℕ) := by omega
          have := pow_succ (-1 : ℤ) ((i : ℕ) - 1)
          rw [Nat.sub_add_cancel hi0] at this
          rw [this]
          ring
        exact hpow
    have hLR2 : ∑ p ∈ L_gt, termL p = - ∑ q ∈ R_gt, termR q := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij'
        (fun p hp => (⟨p.2.1 - 1, by simp [L_gt] at hp; omega⟩,
                      ⟨p.1.1, by simp [L_gt] at hp; omega⟩))
        (fun q hq => (q.2.castSucc, q.1.succ))
        (fun p hp => ?_)
        (fun q hq => ?_)
        (fun p hp => ?_)
        (fun q hq => ?_)
        (fun p hp => ?_)
      · rcases p with ⟨i, j⟩
        simp only [L_gt, R_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        omega
      · rcases q with ⟨j', i'⟩
        simp only [L_gt, R_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        change i'.1 + 1 < j'.1 + 1
        omega
      · rcases p with ⟨i, j⟩
        simp only [L_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        ext <;> simp <;> omega
      · rcases q with ⟨j', i'⟩
        ext <;> simp
      · rcases p with ⟨i, j⟩
        simp only [L_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        dsimp [termL, termR]
        have hface :
            faceFull K (prismSimp f g σ i) j =
              prismSimp f g (faceFull K σ ⟨j.1 - 1, by omega⟩) ⟨i.1, by omega⟩ := by
          funext k
          dsimp [faceFull, prismSimp]
          have hjb : i.1 + 1 < j.1 := hp
          by_cases hki : k.1 ≤ i.1
          · have hkj : k.1 < j.1 := by omega
            have h1 : (j.succAbove k).1 = k.1 := by
              rw [Fin.succAbove_of_castSucc_lt j k (Fin.lt_def.mpr hkj)]
              rfl
            have h3 : (j.succAbove k).1 ≤ i.1 := by rw [h1]; omega
            rw [dif_pos h3, dif_pos hki]
            have hs :
                ((⟨j.1 - 1, by omega⟩ : Fin (n + 2)).succAbove ⟨k.1, by omega⟩).1 = k.1 := by
              rw [Fin.succAbove_of_castSucc_lt (⟨j.1 - 1, by omega⟩ : Fin (n + 2))
                (⟨k.1, by omega⟩ : Fin (n + 1)) (Fin.lt_def.mpr (by change k.1 < j.1 - 1; omega))]
              rfl
            refine congrArg f (congrArg σ (Fin.ext ?_))
            dsimp only
            omega
          · by_cases hkj : k.1 < j.1
            · have h1 : (j.succAbove k).1 = k.1 := by
                rw [Fin.succAbove_of_castSucc_lt j k (Fin.lt_def.mpr hkj)]
                rfl
              have h3 : ¬ (j.succAbove k).1 ≤ i.1 := by rw [h1]; omega
              rw [dif_neg h3, dif_neg hki]
              have hs :
                  ((⟨j.1 - 1, by omega⟩ : Fin (n + 2)).succAbove ⟨k.1 - 1, by omega⟩).1 =
                    k.1 - 1 := by
                rw [Fin.succAbove_of_castSucc_lt (⟨j.1 - 1, by omega⟩ : Fin (n + 2))
                  (⟨k.1 - 1, by omega⟩ : Fin (n + 1))
                  (Fin.lt_def.mpr (by change k.1 - 1 < j.1 - 1; omega))]
                rfl
              refine congrArg g (congrArg σ (Fin.ext ?_))
              dsimp only
              omega
            · have h1 : (j.succAbove k).1 = k.1 + 1 := by
                rw [Fin.succAbove_of_le_castSucc j k
                  (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))]
                rfl
              have h3 : ¬ (j.succAbove k).1 ≤ i.1 := by rw [h1]; omega
              rw [dif_neg h3, dif_neg hki]
              have hs :
                  ((⟨j.1 - 1, by omega⟩ : Fin (n + 2)).succAbove ⟨k.1 - 1, by omega⟩).1 = k.1 := by
                rw [Fin.succAbove_of_le_castSucc (⟨j.1 - 1, by omega⟩ : Fin (n + 2))
                  (⟨k.1 - 1, by omega⟩ : Fin (n + 1))
                  (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; change j.1 - 1 ≤ k.1 - 1; omega))]
                change (k.1 - 1) + 1 = k.1
                omega
              refine congrArg g (congrArg σ (Fin.ext ?_))
              dsimp only
              omega
        rw [hface, ← neg_smul]
        congr 1
        have hj0 : 1 ≤ (j : ℕ) := by omega
        have := pow_succ (-1 : ℤ) ((j : ℕ) - 1)
        rw [Nat.sub_add_cancel hj0] at this
        rw [this]
        ring
    have hLeq : ∑ p ∈ L_eq, termL p =
        ∑ i : Fin (n + 2), Finsupp.single (midSimp f g σ i.1) (1 : ℤ) := by
      refine Finset.sum_bij'
        (fun p _ => p.1)
        (fun i _ => (i, ⟨i.1, by omega⟩))
        (fun p _ => Finset.mem_univ _)
        (fun i _ => by simp [L_eq])
        (fun p hp => by
          simp only [L_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          ext <;> simp [hp])
        (fun i _ => rfl)
        (fun p hp => ?_)
      rcases p with ⟨i, j⟩
      simp only [L_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      dsimp [termL]
      have hface : faceFull K (prismSimp f g σ i) j = midSimp f g σ i.1 := by
        funext k
        dsimp [faceFull, prismSimp, midSimp]
        by_cases hki : k.1 < i.1
        · have h1 : (j.succAbove k).1 = k.1 := by
            rw [Fin.succAbove_of_castSucc_lt j k (Fin.lt_def.mpr (by change k.1 < j.1; omega))]
            rfl
          have h2 : (j.succAbove k).1 ≤ i.1 := by rw [h1]; omega
          rw [dif_pos h2, if_pos hki]
          refine congrArg f (congrArg σ (Fin.ext ?_))
          dsimp only
          omega
        · have h1 : (j.succAbove k).1 = k.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc j k
              (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; change j.1 ≤ k.1; omega))]
            rfl
          have h2 : ¬ (j.succAbove k).1 ≤ i.1 := by rw [h1]; omega
          rw [dif_neg h2, if_neg hki]
          refine congrArg g (congrArg σ (Fin.ext ?_))
          dsimp only
          omega
      have hij : (j : ℕ) = (i : ℕ) := hp
      rw [hface, hij, ← pow_add, show (i : ℕ) + (i : ℕ) = 2 * (i : ℕ) by omega,
        pow_mul, neg_one_sq, one_pow, one_smul]
    have hLsucc : ∑ p ∈ L_succ, termL p =
        - ∑ i : Fin (n + 2), Finsupp.single (midSimp f g σ (i.1 + 1)) (1 : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij'
        (fun p _ => p.1)
        (fun i _ => (i, ⟨i.1 + 1, by omega⟩))
        (fun p _ => Finset.mem_univ _)
        (fun i _ => by simp [L_succ])
        (fun p hp => by
          simp only [L_succ, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          ext <;> simp [hp])
        (fun i _ => rfl)
        (fun p hp => ?_)
      rcases p with ⟨i, j⟩
      simp only [L_succ, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      dsimp [termL]
      have hface : faceFull K (prismSimp f g σ i) j = midSimp f g σ (i.1 + 1) := by
        funext k
        dsimp [faceFull, prismSimp, midSimp]
        by_cases hki : k.1 < i.1 + 1
        · have h1 : (j.succAbove k).1 = k.1 := by
            rw [Fin.succAbove_of_castSucc_lt j k (Fin.lt_def.mpr (by change k.1 < j.1; omega))]
            rfl
          have h2 : (j.succAbove k).1 ≤ i.1 := by rw [h1]; omega
          rw [dif_pos h2, if_pos hki]
          refine congrArg f (congrArg σ (Fin.ext ?_))
          dsimp only
          omega
        · have h1 : (j.succAbove k).1 = k.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc j k
              (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; change j.1 ≤ k.1; omega))]
            rfl
          have h2 : ¬ (j.succAbove k).1 ≤ i.1 := by rw [h1]; omega
          rw [dif_neg h2, if_neg hki]
          refine congrArg g (congrArg σ (Fin.ext ?_))
          dsimp only
          omega
      have hij : (j : ℕ) = (i : ℕ) + 1 := hp
      have hpow : (-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ ((i : ℕ) + 1) = -1 := by
        rw [← pow_add, show (i : ℕ) + ((i : ℕ) + 1) = 2 * (i : ℕ) + 1 by omega,
          pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hface, hij, hpow, neg_smul, one_smul]
    have hteles :
        (∑ i : Fin (n + 2), Finsupp.single (midSimp f g σ i.1) (1 : ℤ)) -
          ∑ i : Fin (n + 2), Finsupp.single (midSimp f g σ (i.1 + 1)) (1 : ℤ) =
          Finsupp.single (g ∘ σ) (1 : ℤ) - Finsupp.single (f ∘ σ) (1 : ℤ) := by
      have h1 : (∑ i : Fin (n + 2), Finsupp.single (midSimp f g σ i.1) (1 : ℤ)) =
          ∑ k ∈ Finset.range (n + 2), Finsupp.single (midSimp f g σ k) (1 : ℤ) :=
        Fin.sum_univ_eq_sum_range (fun k : ℕ => Finsupp.single (midSimp f g σ k) (1 : ℤ)) (n + 2)
      have h2 : (∑ i : Fin (n + 2), Finsupp.single (midSimp f g σ (i.1 + 1)) (1 : ℤ)) =
          ∑ k ∈ Finset.range (n + 2), Finsupp.single (midSimp f g σ (k + 1)) (1 : ℤ) :=
        Fin.sum_univ_eq_sum_range (fun k : ℕ => Finsupp.single (midSimp f g σ (k + 1)) (1 : ℤ)) (n + 2)
      rw [h1, h2, ← Finset.sum_sub_distrib, Finset.sum_range_sub']
      have hm0 : midSimp f g σ 0 = g ∘ σ := by
        ext k
        simp [midSimp]
      have hmn : midSimp f g σ (n + 2) = f ∘ σ := by
        ext k
        simp [midSimp, k.isLt]
      rw [hm0, hmn]
    rw [hL_part, Finset.sum_union hL_d3, Finset.sum_union hL_d2, Finset.sum_union hL_d1,
      hR_part, Finset.sum_union hR_d, hLR1, hLR2, hLeq, hLsucc]
    calc
      (- ∑ q ∈ R_le, termR q + ∑ i : Fin (n + 2), Finsupp.single (midSimp f g σ i.1) (1 : ℤ) +
          - ∑ i : Fin (n + 2), Finsupp.single (midSimp f g σ (i.1 + 1)) (1 : ℤ) +
          - ∑ q ∈ R_gt, termR q) +
        (∑ q ∈ R_le, termR q + ∑ q ∈ R_gt, termR q)
        = (∑ i : Fin (n + 2), Finsupp.single (midSimp f g σ i.1) (1 : ℤ)) -
            ∑ i : Fin (n + 2), Finsupp.single (midSimp f g σ (i.1 + 1)) (1 : ℤ) := by abel
      _ = Finsupp.single (g ∘ σ) (1 : ℤ) - Finsupp.single (f ∘ σ) (1 : ℤ) := hteles
  exact DFunLike.congr_fun hhom c

end SubdivisionAndPrism

section MainProof

private lemma sum_alt_signs (N : ℕ) :
    (∑ i : Fin N, (-1 : ℤ) ^ (i : ℕ)) = if N % 2 = 0 then 0 else 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℤ) ^ k) N]
  induction N using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | k
    · simp
    · simp
    · rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hk := ih k (by omega)
      have halt : (-1 : ℤ) ^ k + (-1 : ℤ) ^ (k + 1) = 0 := by
        rw [pow_succ']
        ring
      rw [add_assoc, halt, add_zero, hk]
      have hmod : (k + 2) % 2 = k % 2 := by omega
      rw [hmod]

private noncomputable def bdHom {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) (n : ℕ) :
    (Simp K δ (n + 1) →₀ ℤ) →+ (Simp K δ n →₀ ℤ) where
  toFun := bd K δ n
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ a b => add_zsmul _ a b

private noncomputable def augHom {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    (Simp K δ 0 →₀ ℤ) →+ ℤ where
  toFun := aug K δ
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

private noncomputable def mapFullHom {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) (n : ℕ) :
    (Simp K δ n →₀ ℤ) →+ (FullSimp K n →₀ ℤ) where
  toFun := Finsupp.mapDomain Subtype.val
  map_zero' := Finsupp.mapDomain_zero
  map_add' _ _ := Finsupp.mapDomain_add

private lemma mapFullHom_single {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) {n : ℕ}
    (σ : Simp K δ n) (a : ℤ) :
    mapFullHom K δ n (Finsupp.single σ a) = Finsupp.single σ.1 a :=
  Finsupp.mapDomain_single

private lemma bd_single {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) (n : ℕ)
    (σ : Simp K δ (n + 1)) :
    bd K δ n (Finsupp.single σ (1 : ℤ)) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (face σ i) (1 : ℤ) := by
  let F : Simp K δ (n + 1) → ℤ → (Simp K δ n →₀ ℤ) :=
    fun σ' c => c • ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (face σ' i) (1 : ℤ)
  have h1 : (Finsupp.single σ (1 : ℤ)).sum F = F σ 1 :=
    Finsupp.sum_single_index (zero_smul _ _)
  have h2 : F σ 1 = ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (face σ i) (1 : ℤ) :=
    one_smul _ _
  exact h1.trans h2

private lemma mapDomain_bdFull {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) (n : ℕ)
    (b : Simp K δ (n + 1) →₀ ℤ) :
    Finsupp.mapDomain Subtype.val (bd K δ n b) = bdFull K n (Finsupp.mapDomain Subtype.val b) := by
  have hhom :
      (mapFullHom K δ n).comp (bdHom K δ n) = (bdFull K n).comp (mapFullHom K δ (n + 1)) := by
    refine addHom_ext_one fun σ => ?_
    have hL : ((mapFullHom K δ n).comp (bdHom K δ n)) (Finsupp.single σ (1 : ℤ)) =
        ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (faceFull K σ.1 i) (1 : ℤ) := by
      change mapFullHom K δ n (bd K δ n (Finsupp.single σ (1 : ℤ))) = _
      rw [bd_single, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, mapFullHom_single]
      rfl
    have hR : ((bdFull K n).comp (mapFullHom K δ (n + 1))) (Finsupp.single σ (1 : ℤ)) =
        ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (faceFull K σ.1 i) (1 : ℤ) := by
      change bdFull K n (mapFullHom K δ (n + 1) (Finsupp.single σ (1 : ℤ))) = _
      rw [mapFullHom_single, bdFull_single]
    exact hL.trans hR.symm
  exact DFunLike.congr_fun hhom b

private lemma mapDomain_augFull {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (c : Simp K δ 0 →₀ ℤ) :
    augFull K (Finsupp.mapDomain Subtype.val c) = aug K δ c := by
  have hhom : (augFull K).comp (mapFullHom K δ 0) = augHom K δ := by
    refine addHom_ext_one fun σ => ?_
    rw [AddMonoidHom.comp_apply, mapFullHom_single, augFull_single]
    change (1 : ℤ) = (Finsupp.single σ (1 : ℤ)).sum (fun _ x => x)
    rw [Finsupp.sum_single_index rfl]
  exact DFunLike.congr_fun hhom c

private lemma lift_ofFull {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) {n : ℕ}
    (bFull : FullSimp K n →₀ ℤ) (hb : ChainDiam δ bFull) :
    ∃ b : Simp K δ n →₀ ℤ, Finsupp.mapDomain Subtype.val b = bFull := by
  refine ⟨Finsupp.comapDomain Subtype.val bFull Subtype.val_injective.injOn, ?_⟩
  refine Finsupp.mapDomain_comapDomain Subtype.val Subtype.val_injective bFull ?_
  intro σ hσ
  exact ⟨⟨σ, hb σ hσ⟩, rfl⟩

private noncomputable def sdHomot
    {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hnet : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (hK_ne : K.Nonempty) (n : ℕ) :
    ℕ → (FullSimp K (n + 1) →₀ ℤ) → (FullSimp K (n + 2) →₀ ℤ)
  | 0, _ => 0
  | k + 1, x =>
      sdHomot hnet hK_ne n k x +
        homotT hnet hK_ne (n + 1) ((⇑(sd hnet hK_ne (n + 1)))^[k] x)

/-- Homology of the Vietoris-Rips complex of a 1-net in Euclidean space vanishes in positive
degrees and equals `ℤ` in degree 0 for all `δ ≥ 32`. -/
theorem solution_main : type_of% @OMA.S_mo_338386.main := by
  intro d K _hcount hinf hnet _hdisc
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exfalso
    have : Finite (EuclideanSpace ℝ (Fin 0)) := Finite.of_subsingleton
    exact hinf.not_finite (Set.toFinite K)
  have hK_ne : K.Nonempty := by
    obtain ⟨y, hy, _⟩ := hnet 0
    exact ⟨y, hy⟩
  refine ⟨32, fun δ hδ => ⟨?_, ?_⟩⟩
  · intro c hc_aug
    set cFull := Finsupp.mapDomain Subtype.val c
    have hc_aug_full : augFull K cFull = 0 := by
      rw [mapDomain_augFull, hc_aug]
    have hK_p0 : K := ⟨hK_ne.some, hK_ne.some_mem⟩
    have hpath : ∀ σ : FullSimp K 0,
        ∃ p : FullSimp K 1 →₀ ℤ, ChainDiam 3 p ∧
          bdFull K 0 p = Finsupp.single σ (1 : ℤ) - Finsupp.single (fun _ => hK_p0) (1 : ℤ) := by
      intro σ
      obtain ⟨M, hM⟩ := exists_nat_ge (dist (σ 0 : EuclideanSpace ℝ (Fin d))
        (hK_p0 : EuclideanSpace ℝ (Fin d)))
      let M' := max M 1
      have hM' : 1 ≤ M' := le_max_right _ _
      have hMdist : dist (σ 0 : EuclideanSpace ℝ (Fin d)) (hK_p0 : EuclideanSpace ℝ (Fin d)) ≤ M' :=
        hM.trans (Nat.cast_le.mpr (le_max_left _ _))
      let w : ℕ → K := fun s =>
        if s = 0 then σ 0
        else if M' ≤ s then hK_p0
        else snap hnet
          ((1 - (s : ℝ) / M') • (σ 0 : EuclideanSpace ℝ (Fin d)) +
            ((s : ℝ) / M') • (hK_p0 : EuclideanSpace ℝ (Fin d)))
      have hw0 : w 0 = σ 0 := by simp [w]
      have hwM : w M' = hK_p0 := by
        dsimp [w]
        split_ifs with h0 h1
        · omega
        · rfl
        · exact absurd le_rfl h1
      let seg : ℕ → FullSimp K 0 := fun s _ => w s
      let edge : ℕ → FullSimp K 1 := fun s => Fin.cons (w (s + 1)) (seg s)
      let p : FullSimp K 1 →₀ ℤ := ∑ s ∈ Finset.range M', Finsupp.single (edge s) (1 : ℤ)
      refine ⟨p, ?_, ?_⟩
      · refine chainDiam_finset_sum fun s hs => ?_
        intro τ hτ i j
        have hτeq : τ = edge s := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
        subst hτeq
        have hs' : s < M' := Finset.mem_range.mp hs
        have hdist_step :
            dist (w s : EuclideanSpace ℝ (Fin d)) (w (s + 1) : EuclideanSpace ℝ (Fin d)) ≤ 3 := by
          let lin : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
            (1 - (t : ℝ) / M') • (σ 0 : EuclideanSpace ℝ (Fin d)) +
              ((t : ℝ) / M') • (hK_p0 : EuclideanSpace ℝ (Fin d))
          have hlin_w : ∀ t ≤ M', dist (w t : EuclideanSpace ℝ (Fin d)) (lin t) ≤ 1 := by
            intro t ht
            dsimp [w, lin]
            split_ifs with h0 hMle
            · subst h0; simp
            · have htM : t = M' := by omega
              subst htM
              have hMne : (M' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              rw [div_self hMne, sub_self, zero_smul, one_smul, zero_add, dist_self]
              norm_num
            · rw [dist_comm]
              exact dist_snap_le hnet _
          have hlin_diff : dist (lin s) (lin (s + 1)) ≤ 1 := by
            dsimp [lin]
            rw [dist_eq_norm]
            have hdiff :
                ((1 - (s : ℝ) / M') • (σ 0 : EuclideanSpace ℝ (Fin d)) +
                  ((s : ℝ) / M') • (hK_p0 : EuclideanSpace ℝ (Fin d))) -
                ((1 - ((s + 1 : ℕ) : ℝ) / M') • (σ 0 : EuclideanSpace ℝ (Fin d)) +
                  (((s + 1 : ℕ) : ℝ) / M') • (hK_p0 : EuclideanSpace ℝ (Fin d))) =
                ((1 : ℝ) / M') •
                  ((σ 0 : EuclideanSpace ℝ (Fin d)) - (hK_p0 : EuclideanSpace ℝ (Fin d))) := by
              push_cast
              module
            rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
            have hMpos : (0 : ℝ) < M' := Nat.cast_pos.mpr (by omega)
            rw [one_div_mul_eq_div, div_le_one hMpos]
            exact hMdist
          have ht1 := hlin_w s (by omega)
          have ht2 := hlin_w (s + 1) (by omega)
          calc
            dist (w s : EuclideanSpace ℝ (Fin d)) (w (s + 1) : EuclideanSpace ℝ (Fin d))
              ≤ dist (w s : EuclideanSpace ℝ (Fin d)) (lin s) + dist (lin s) (lin (s + 1)) +
                  dist (lin (s + 1)) (w (s + 1) : EuclideanSpace ℝ (Fin d)) := by
                have a1 := dist_triangle (w s : EuclideanSpace ℝ (Fin d)) (lin s)
                  (w (s + 1) : EuclideanSpace ℝ (Fin d))
                have a2 := dist_triangle (lin s) (lin (s + 1))
                  (w (s + 1) : EuclideanSpace ℝ (Fin d))
                linarith
            _ ≤ 1 + 1 + 1 := by
                rw [dist_comm (lin (s + 1))]
                linarith
            _ = 3 := by norm_num
        fin_cases i <;> fin_cases j
        · simp [dist_self]
        · simpa [edge, seg, dist_comm] using hdist_step
        · simpa [edge, seg] using hdist_step
        · simp [dist_self]
      · dsimp [p]
        rw [map_sum]
        have hbd_edge : ∀ s : ℕ,
            bdFull K 0 (Finsupp.single (edge s) (1 : ℤ)) =
              Finsupp.single (seg s) (1 : ℤ) - Finsupp.single (seg (s + 1)) (1 : ℤ) := by
          intro s
          rw [bdFull_single, Fin.sum_univ_two]
          simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
            sub_eq_add_neg]
          have hf0 : faceFull K (edge s) 0 = seg s := by
            ext k
            fin_cases k
            simp [faceFull, edge]
          have hf1 : faceFull K (edge s) 1 = seg (s + 1) := by
            ext k
            fin_cases k
            simp [faceFull, edge, seg]
          rw [hf0, hf1]
        simp_rw [hbd_edge]
        rw [Finset.sum_range_sub']
        have hs0 : seg 0 = σ := by
          ext k
          fin_cases k
          simp [seg, hw0]
        have hsM : seg M' = fun _ => hK_p0 := by
          ext k
          fin_cases k
          simp [seg, hwM]
        rw [hs0, hsM]
    choose pathF hpath_diam hpath_bd using hpath
    let bFull : FullSimp K 1 →₀ ℤ := extendZ pathF cFull
    have hb_diam : ChainDiam δ bFull := by
      refine chainDiam_mono (by linarith : (3 : ℝ) ≤ δ) ?_
      exact chainDiam_extendZ pathF fun σ _ => hpath_diam σ
    have hb_bd : bdFull K 0 bFull = cFull := by
      let augS : (FullSimp K 0 →₀ ℤ) →+ (FullSimp K 0 →₀ ℤ) :=
        { toFun := fun x => (augFull K x) • Finsupp.single (fun _ => hK_p0) (1 : ℤ)
          map_zero' := by simp
          map_add' := fun x y => by rw [map_add, add_zsmul] }
      have hhom : (bdFull K 0).comp (extendZ pathF) = AddMonoidHom.id _ - augS := by
        refine addHom_ext_one fun σ => ?_
        rw [AddMonoidHom.comp_apply, extendZ_single_one, AddMonoidHom.sub_apply,
          AddMonoidHom.id_apply]
        change bdFull K 0 (pathF σ) =
          Finsupp.single σ 1 - (augFull K (Finsupp.single σ 1)) • Finsupp.single (fun _ => hK_p0) 1
        rw [augFull_single, one_smul]
        exact hpath_bd σ
      have h1 := DFunLike.congr_fun hhom cFull
      rw [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply] at h1
      change bdFull K 0 bFull = cFull - (augFull K cFull) • Finsupp.single (fun _ => hK_p0) 1 at h1
      rw [hc_aug_full, zero_smul, sub_zero] at h1
      exact h1
    obtain ⟨b, hb_eq⟩ := lift_ofFull K δ bFull hb_diam
    refine ⟨b, ?_⟩
    apply Finsupp.mapDomain_injective Subtype.val_injective
    rw [mapDomain_bdFull, hb_eq, hb_bd]
  · intro n c hc_bd
    set cFull := Finsupp.mapDomain Subtype.val c
    have hc_diam : ChainDiam δ cFull := by
      intro σ hσ i j
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hσ) with ⟨σ', _, rfl⟩
      exact σ'.2 i j
    have hc_bd_full : bdFull K n cFull = 0 := by
      change bdFull K n (Finsupp.mapDomain Subtype.val c) = 0
      rw [← mapDomain_bdFull, hc_bd]
      exact Finsupp.mapDomain_zero
    have hr78 : (0 : ℝ) ≤ 7 / 8 ∧ (7 / 8 : ℝ) < 1 := by constructor <;> norm_num
    obtain ⟨N, hN⟩ :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr78.1 hr78.2).eventually
        (eventually_le_nhds (by positivity : (0 : ℝ) < 1 / δ))).exists
    have hsd_bd : ∀ k : ℕ, ∀ x : FullSimp K (n + 1) →₀ ℤ,
        bdFull K n x = 0 →
        bdFull K (n + 1) (sdHomot hnet hK_ne n k x) = (⇑(sd hnet hK_ne (n + 1)))^[k] x - x := by
      intro k
      induction k with
      | zero =>
        intro x _
        simp [sdHomot]
      | succ k ih =>
        intro x hx
        have hx_bd : bdFull K n ((⇑(sd hnet hK_ne (n + 1)))^[k] x) = 0 := by
          clear ih
          induction k with
          | zero => simpa using hx
          | succ m ihm =>
            rw [Function.iterate_succ_apply', bdFull_sd hnet hK_ne n, ihm, map_zero]
        have ht := bdFull_homotT hnet hK_ne n ((⇑(sd hnet hK_ne (n + 1)))^[k] x)
        rw [hx_bd, map_zero, add_zero] at ht
        dsimp only [sdHomot]
        rw [map_add, ih x hx, ht, Function.iterate_succ_apply']
        abel
    have hsd_diam : ∀ k : ℕ, ∀ x : FullSimp K (n + 1) →₀ ℤ,
        ChainDiam δ x →
        ChainDiam ((7 / 8 : ℝ) ^ k * (δ - 16) + 16) ((⇑(sd hnet hK_ne (n + 1)))^[k] x) ∧
        ChainDiam δ (sdHomot hnet hK_ne n k x) := by
      intro k
      induction k with
      | zero =>
        intro x hx
        constructor
        · refine chainDiam_mono (by simp : δ ≤ (7 / 8 : ℝ) ^ 0 * (δ - 16) + 16) hx
        · intro σ hσ
          simp [sdHomot] at hσ
      | succ k ih =>
        intro x hx
        obtain ⟨hd1, hd2⟩ := ih x hx
        have hd_le_δ : (7 / 8 : ℝ) ^ k * (δ - 16) + 16 ≤ δ := by
          have hp0 : (7 / 8 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
        have hd_cur : ChainDiam δ ((⇑(sd hnet hK_ne (n + 1)))^[k] x) :=
          chainDiam_mono hd_le_δ hd1
        have hsd_step := chainDiam_sd hnet hK_ne (by
          have hp0 : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ k := by positivity
          nlinarith) hd1
        have hsd_simp :
            (7 / 8 : ℝ) * ((7 / 8 : ℝ) ^ k * (δ - 16) + 16) + 2 =
              (7 / 8 : ℝ) ^ (k + 1) * (δ - 16) + 16 := by
          rw [pow_succ']
          ring
        have hT_step := chainDiam_homotT hnet hK_ne (by linarith : (0 : ℝ) ≤ δ) hd_cur
        have hmax_δ : max δ ((7 / 8 : ℝ) * δ + 2) ≤ δ := max_le le_rfl (by linarith)
        constructor
        · simpa only [Function.iterate_succ_apply', hsd_simp] using hsd_step
        · dsimp only [sdHomot]
          exact chainDiam_add hd2 (chainDiam_mono hmax_δ hT_step)
    obtain ⟨hc'_diam17, hsdH_diam⟩ := hsd_diam N cFull hc_diam
    set c' := (⇑(sd hnet hK_ne (n + 1)))^[N] cFull
    have hc'_diam : ChainDiam 17 c' := by
      refine chainDiam_mono ?_ hc'_diam17
      have hδpos : 0 < δ := by linarith
      have hmul : (7 / 8 : ℝ) ^ N * δ ≤ 1 := (le_div_iff₀ hδpos).mp hN
      have hpow0 : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ N := by positivity
      nlinarith
    have hc'_bd : bdFull K n c' = 0 := by
      clear hsd_diam hsd_bd hc'_diam17 hc'_diam hsdH_diam hN
      dsimp [c']
      induction N with
      | zero => simpa using hc_bd_full
      | succ m ihm =>
        rw [Function.iterate_succ_apply', bdFull_sd hnet hK_ne n, ihm, map_zero]
    by_cases hc'_zero : c' = 0
    · have hbd_eq : bdFull K (n + 1) (- sdHomot hnet hK_ne n N cFull) = cFull := by
        rw [map_neg, hsd_bd N cFull hc_bd_full]
        change -(c' - cFull) = cFull
        rw [hc'_zero, zero_sub, neg_neg]
      obtain ⟨b, hb_eq⟩ := lift_ofFull K δ (- sdHomot hnet hK_ne n N cFull) (chainDiam_neg hsdH_diam)
      refine ⟨b, ?_⟩
      apply Finsupp.mapDomain_injective Subtype.val_injective
      rw [mapDomain_bdFull, hb_eq, hbd_eq]
    · have hsup_ne : c'.support.Nonempty := Finsupp.support_nonempty_iff.mpr hc'_zero
      let p₀ : K := ⟨hK_ne.some, hK_ne.some_mem⟩
      let V : Finset K := insert p₀ (c'.support.biUnion fun σ => Finset.univ.image σ)
      have hV_ne : V.Nonempty := Finset.insert_nonempty _ _
      let R0 : ℝ := V.sup' hV_ne fun v =>
        dist (v : EuclideanSpace ℝ (Fin d)) (p₀ : EuclideanSpace ℝ (Fin d))
      obtain ⟨M, hM⟩ := exists_nat_ge R0
      let M' := max M 1
      have hM' : 1 ≤ M' := le_max_right _ _
      have hR_le : ∀ v ∈ V, dist (v : EuclideanSpace ℝ (Fin d)) (p₀ : EuclideanSpace ℝ (Fin d)) ≤ M' := by
        intro v hv
        exact (Finset.le_sup' (f := fun w : K =>
          dist (w : EuclideanSpace ℝ (Fin d)) (p₀ : EuclideanSpace ℝ (Fin d))) hv).trans
          (hM.trans (Nat.cast_le.mpr (le_max_left _ _)))
      let φ : ℕ → K → K := fun s v =>
        if s = 0 then v
        else if M' ≤ s then p₀
        else snap hnet
          ((1 - (s : ℝ) / M') • (v : EuclideanSpace ℝ (Fin d)) +
            ((s : ℝ) / M') • (p₀ : EuclideanSpace ℝ (Fin d)))
      have hφ0 : φ 0 = id := by
        ext v
        simp [φ]
      have hφM : φ M' = fun _ => p₀ := by
        funext v
        dsimp [φ]
        split_ifs with h0 h1
        · omega
        · rfl
        · omega
      let lin : ℕ → K → EuclideanSpace ℝ (Fin d) := fun s v =>
        (1 - (s : ℝ) / M') • (v : EuclideanSpace ℝ (Fin d)) +
          ((s : ℝ) / M') • (p₀ : EuclideanSpace ℝ (Fin d))
      have hφ_lin : ∀ s ≤ M', ∀ v : K,
          dist (φ s v : EuclideanSpace ℝ (Fin d)) (lin s v) ≤ 1 := by
        intro s hs v
        dsimp [φ, lin]
        split_ifs with h0 hMle
        · subst h0; simp
        · have hsM : s = M' := by omega
          subst hsM
          have hMne : (M' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [div_self hMne, sub_self, zero_smul, one_smul, zero_add, dist_self]
          norm_num
        · rw [dist_comm]
          exact dist_snap_le hnet _
      have hP_diam : ∀ s < M', ChainDiam δ (prism (φ s) (φ (s + 1)) (n + 1) c') := by
        intro s hs
        refine chainDiam_extendZ _ fun σ hσ => ?_
        refine chainDiam_finset_sum fun i _ => chainDiam_zsmul _ ?_
        intro τ hτ a b
        have hτeq : τ = prismSimp (φ s) (φ (s + 1)) σ i :=
          Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
        subst hτeq
        have hpair : ∀ k : Fin (n + 3),
            ∃ u : ℕ, (u = s ∨ u = s + 1) ∧ ∃ idx : Fin (n + 2),
              prismSimp (φ s) (φ (s + 1)) σ i k = φ u (σ idx) := by
          intro k
          dsimp [prismSimp]
          split_ifs with hk
          · exact ⟨s, Or.inl rfl, ⟨k.1, Nat.lt_of_le_of_lt hk i.isLt⟩, rfl⟩
          · exact ⟨s + 1, Or.inr rfl, ⟨k.1 - 1, by omega⟩, rfl⟩
        rcases hpair a with ⟨ua, hua, ia, ha_eq⟩
        rcases hpair b with ⟨ub, hub, ib, hb_eq⟩
        rw [ha_eq, hb_eq]
        have hua_le : ua ≤ M' := by rcases hua with rfl | rfl <;> omega
        have hub_le : ub ≤ M' := by rcases hub with rfl | rfl <;> omega
        have hσa_V : σ ia ∈ V := Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨σ, hσ, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
        have hσb_V : σ ib ∈ V := Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨σ, hσ, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
        have hlin_ab : dist (lin ua (σ ia)) (lin ub (σ ib)) ≤ 18 := by
          have hd1 : dist (lin ua (σ ia)) (lin ua (σ ib)) ≤ 17 := by
            dsimp [lin]
            rw [dist_eq_norm]
            have hdiff :
                ((1 - (ua : ℝ) / M') • (σ ia : EuclideanSpace ℝ (Fin d)) +
                  ((ua : ℝ) / M') • (p₀ : EuclideanSpace ℝ (Fin d))) -
                ((1 - (ua : ℝ) / M') • (σ ib : EuclideanSpace ℝ (Fin d)) +
                  ((ua : ℝ) / M') • (p₀ : EuclideanSpace ℝ (Fin d))) =
                (1 - (ua : ℝ) / M') •
                  ((σ ia : EuclideanSpace ℝ (Fin d)) - (σ ib : EuclideanSpace ℝ (Fin d))) := by
              module
            have h01 : 0 ≤ 1 - (ua : ℝ) / M' := by
              have hMpos : (0 : ℝ) < M' := Nat.cast_pos.mpr (by omega)
              rw [sub_nonneg, div_le_one hMpos]
              exact Nat.cast_le.mpr hua_le
            have hle1 : 1 - (ua : ℝ) / M' ≤ 1 := by
              have : (0 : ℝ) ≤ (ua : ℝ) / M' := by positivity
              linarith
            rw [hdiff, norm_smul, Real.norm_of_nonneg h01, ← dist_eq_norm]
            have hdσ := hc'_diam σ hσ ia ib
            nlinarith
          have hd2 : dist (lin ua (σ ib)) (lin ub (σ ib)) ≤ 1 := by
            dsimp [lin]
            rw [dist_eq_norm]
            have hdiff :
                ((1 - (ua : ℝ) / M') • (σ ib : EuclideanSpace ℝ (Fin d)) +
                  ((ua : ℝ) / M') • (p₀ : EuclideanSpace ℝ (Fin d))) -
                ((1 - (ub : ℝ) / M') • (σ ib : EuclideanSpace ℝ (Fin d)) +
                  ((ub : ℝ) / M') • (p₀ : EuclideanSpace ℝ (Fin d))) =
                (((ub : ℝ) - (ua : ℝ)) / M') •
                  ((σ ib : EuclideanSpace ℝ (Fin d)) - (p₀ : EuclideanSpace ℝ (Fin d))) := by
              module
            rw [hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
            have habs : |((ub : ℝ) - (ua : ℝ)) / M'| ≤ 1 / (M' : ℝ) := by
              rw [abs_div, abs_of_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < M')]
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              rcases hua with rfl | rfl <;> rcases hub with rfl | rfl
              · simp
              · push_cast; norm_num
              · push_cast; norm_num
              · simp
            have hMpos : (0 : ℝ) < M' := Nat.cast_pos.mpr (by omega)
            have hdR := hR_le (σ ib) hσb_V
            calc
              |((ub : ℝ) - (ua : ℝ)) / M'| *
                  dist (σ ib : EuclideanSpace ℝ (Fin d)) (p₀ : EuclideanSpace ℝ (Fin d))
                ≤ (1 / (M' : ℝ)) * M' := by
                  exact mul_le_mul habs hdR dist_nonneg (by positivity)
              _ = 1 := one_div_mul_cancel hMpos.ne'
          exact (dist_triangle _ _ _).trans (by linarith)
        have hfa := hφ_lin ua hua_le (σ ia)
        have hfb := hφ_lin ub hub_le (σ ib)
        calc
          dist (φ ua (σ ia) : EuclideanSpace ℝ (Fin d)) (φ ub (σ ib) : EuclideanSpace ℝ (Fin d))
            ≤ dist (φ ua (σ ia) : EuclideanSpace ℝ (Fin d)) (lin ua (σ ia)) +
                dist (lin ua (σ ia)) (lin ub (σ ib)) +
                dist (lin ub (σ ib)) (φ ub (σ ib) : EuclideanSpace ℝ (Fin d)) := by
              have t1 := dist_triangle (φ ua (σ ia) : EuclideanSpace ℝ (Fin d)) (lin ua (σ ia))
                (φ ub (σ ib) : EuclideanSpace ℝ (Fin d))
              have t2 := dist_triangle (lin ua (σ ia)) (lin ub (σ ib))
                (φ ub (σ ib) : EuclideanSpace ℝ (Fin d))
              linarith
          _ ≤ 1 + 18 + 1 := by
              rw [dist_comm (lin ub (σ ib))]
              linarith
          _ ≤ δ := by linarith
      let Ptot : FullSimp K (n + 2) →₀ ℤ :=
        ∑ s ∈ Finset.range M', prism (φ s) (φ (s + 1)) (n + 1) c'
      have hPtot_diam : ChainDiam δ Ptot :=
        chainDiam_finset_sum fun s hs => hP_diam s (Finset.mem_range.mp hs)
      have hPtot_bd : bdFull K (n + 1) Ptot =
          mapChain (fun _ => p₀) (n + 1) c' - c' := by
        dsimp [Ptot]
        rw [map_sum]
        have hstep : ∀ s : ℕ,
            bdFull K (n + 1) (prism (φ s) (φ (s + 1)) (n + 1) c') =
              mapChain (φ (s + 1)) (n + 1) c' - mapChain (φ s) (n + 1) c' := by
          intro s
          have hp := bdFull_prism_succ (φ s) (φ (s + 1)) n c'
          rw [hc'_bd, map_zero, add_zero] at hp
          exact hp
        simp_rw [hstep]
        rw [Finset.sum_range_sub (fun s => mapChain (φ s) (n + 1) c'), hφM, hφ0]
        have hmap_id : mapChain (id : K → K) (n + 1) c' = c' := by
          have hhom : mapChain (id : K → K) (n + 1) = AddMonoidHom.id _ := by
            refine addHom_ext_one fun σ => ?_
            simp
          exact DFunLike.congr_fun hhom c'
        rw [hmap_id]
      let cst : ∀ m : ℕ, FullSimp K m := fun m _ => p₀
      let α : ℤ := extendZ (fun _ : FullSimp K (n + 1) => (1 : ℤ)) c'
      have hmap_cst : mapChain (fun _ => p₀) (n + 1) c' =
          α • Finsupp.single (cst (n + 1)) (1 : ℤ) := by
        let constHom : (FullSimp K (n + 1) →₀ ℤ) →+ (FullSimp K (n + 1) →₀ ℤ) :=
          { toFun := fun x =>
              (extendZ (fun _ : FullSimp K (n + 1) => (1 : ℤ)) x) • Finsupp.single (cst (n + 1)) (1 : ℤ)
            map_zero' := by simp
            map_add' := fun x y => by rw [map_add, add_zsmul] }
        have hhom : mapChain (fun _ => p₀) (n + 1) = constHom := by
          refine addHom_ext_one fun σ => ?_
          rw [mapChain_single]
          change Finsupp.single ((fun _ => p₀) ∘ σ) (1 : ℤ) =
            (extendZ (fun _ : FullSimp K (n + 1) => (1 : ℤ)) (Finsupp.single σ 1)) •
              Finsupp.single (cst (n + 1)) 1
          rw [extendZ_single_one, one_smul]
          congr 1
        exact DFunLike.congr_fun hhom c'
      have hbd_cst : ∀ m : ℕ,
          bdFull K m (Finsupp.single (cst (m + 1)) (1 : ℤ)) =
            (if (m + 2) % 2 = 0 then (0 : ℤ) else 1) • Finsupp.single (cst m) (1 : ℤ) := by
        intro m
        rw [bdFull_single]
        have hfc : ∀ i : Fin (m + 2), faceFull K (cst (m + 1)) i = cst m := fun _ => rfl
        simp_rw [hfc, ← Finset.sum_smul, sum_alt_signs (m + 2)]
      have hex_tail : ∃ tail : FullSimp K (n + 2) →₀ ℤ,
          ChainDiam δ tail ∧ bdFull K (n + 1) tail = mapChain (fun _ => p₀) (n + 1) c' := by
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · refine ⟨α • Finsupp.single (cst (m + m + 2)) (1 : ℤ), ?_, ?_⟩
          · refine chainDiam_zsmul _ fun τ hτ i j => ?_
            have hτeq : τ = cst (m + m + 2) :=
              Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
            subst hτeq
            simp [cst, dist_self]
            linarith
          · rw [map_zsmul, hbd_cst (m + m + 1)]
            have hmod : (m + m + 1 + 2) % 2 = 1 := by omega
            simp only [hmod, one_ne_zero, ↓reduceIte, one_smul, hmap_cst]
        · have hbd_zero : bdFull K (2 * m + 1) (mapChain (fun _ => p₀) (2 * m + 2) c') = 0 := by
            rw [bdFull_mapChain, hc'_bd, map_zero]
          rw [hmap_cst, map_zsmul, hbd_cst (2 * m + 1)] at hbd_zero
          have hmod : (2 * m + 1 + 2) % 2 = 1 := by omega
          simp only [hmod, one_ne_zero, ↓reduceIte, one_smul] at hbd_zero
          have hα0 : α = 0 := by
            have hval := congrArg (fun f : FullSimp K (2 * m + 1) →₀ ℤ => f (cst (2 * m + 1)))
              hbd_zero
            simpa using hval
          refine ⟨0, ?_, ?_⟩
          · intro τ hτ
            simp at hτ
          · rw [hmap_cst, hα0, zero_smul, map_zero]
      rcases hex_tail with ⟨tail, htail_diam, htail_bd⟩
      let bFull : FullSimp K (n + 2) →₀ ℤ := tail - Ptot - sdHomot hnet hK_ne n N cFull
      have hb_diam : ChainDiam δ bFull :=
        chainDiam_sub (chainDiam_sub htail_diam hPtot_diam) hsdH_diam
      have hb_bd : bdFull K (n + 1) bFull = cFull := by
        dsimp [bFull]
        rw [map_sub, map_sub, htail_bd, hPtot_bd, hsd_bd N cFull hc_bd_full]
        abel
      obtain ⟨b, hb_eq⟩ := lift_ofFull K δ bFull hb_diam
      refine ⟨b, ?_⟩
      apply Finsupp.mapDomain_injective Subtype.val_injective
      rw [mapDomain_bdFull, hb_eq, hb_bd]

end MainProof

end OMA.P_mo_338386

theorem OMA.solution : type_of% @OMA.S_mo_338386.main :=
  OMA.P_mo_338386.solution_main
