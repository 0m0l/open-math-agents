import OMAStatements.S_mo_60655

namespace OMA.Subfactor60655

open Set OMA.S_mo_60655
open scoped Classical

noncomputable section

private def FinPerm : Subgroup (Equiv.Perm ℕ) :=
  Subgroup.closure {s | ∃ a b : ℕ, s = Equiv.swap a b}

private abbrev G := ↥FinPerm

private def swap (a b : ℕ) : G :=
  ⟨Equiv.swap a b, Subgroup.subset_closure ⟨a, b, rfl⟩⟩

private def act (g : G) (n : ℕ) : ℕ := g.val n

private lemma act_mul (g h : G) (n : ℕ) : act (g * h) n = act g (act h n) := rfl

private lemma inv_act (g : G) (n : ℕ) : act g⁻¹ (act g n) = n := g.val.symm_apply_apply n

private lemma act_inv (g : G) (n : ℕ) : act g (act g⁻¹ n) = n := g.val.apply_symm_apply n

private lemma act_inj (g : G) : Function.Injective (act g) := g.val.injective

private lemma inverse_fixed (g : G) (hg : act g 0 = 0) : act g⁻¹ 0 = 0 := by
  conv_lhs => rw [← hg]
  exact inv_act g 0

private lemma moved_nonzero_target (g : G) (hg : g ≠ 1) :
    ∃ j : ℕ, act g j ≠ j ∧ act g j ≠ 0 := by
  have hmove : ∃ j : ℕ, act g j ≠ j := by
    by_contra h
    push Not at h
    exact hg (Subtype.ext (Equiv.ext h))
  obtain ⟨j, hj⟩ := hmove
  by_cases h : act g j = 0
  · have hj₀ : j ≠ 0 := by
      intro h'
      subst j
      exact hj h
    have hn : act g 0 ≠ 0 := fun e => hj₀ (act_inj g (h.trans e.symm))
    exact ⟨0, hn, hn⟩
  · exact ⟨j, hj, h⟩

private lemma many_conjugates (g : G) (hg : g ≠ 1) :
    ∃ h : ℕ → G, (∀ n, act (h n) 0 = 0) ∧
      Function.Injective (fun n => h n * g * (h n)⁻¹) := by
  obtain ⟨j, hj, hj₀⟩ := moved_nonzero_target g hg
  let h (n : ℕ) := swap (act g j) (j+n+1)
  have fixes (n) : act (h n) 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne hj₀.symm (by omega)
  have fixes_j (n) : act (h n) j = j :=
    Equiv.swap_apply_of_ne_of_ne hj.symm (by omega)
  have inv_j (n) : act (h n)⁻¹ j = j := by
    conv_lhs => rw [← fixes_j n]
    exact inv_act _ _
  have coeff (n) : act (h n * g * (h n)⁻¹) j = j+n+1 := by
    rw [act_mul, act_mul, inv_j]
    exact Equiv.swap_apply_left _ _
  refine ⟨h, fixes, ?_⟩
  intro a b e
  have he := congrArg (fun u : G => act u j) e
  simp only [coeff] at he
  omega

private abbrev Hil := lp (fun _ : G => ℂ) 2

private lemma two_real : (2 : ENNReal).toReal = 2 := by norm_num
private lemma two_real_pos : 0 < (2 : ENNReal).toReal := by norm_num

private lemma sq_summable (f : Hil) : Summable (fun i : G => ‖f i‖ ^ 2) := by
  simpa only [two_real, ← Real.rpow_natCast, Nat.cast_ofNat] using
    (lp.memℓp f).summable two_real_pos

private def pull (s : Equiv.Perm G) (f : Hil) : Hil :=
  ⟨fun i => f (s i), memℓp_gen <| s.summable_iff.mpr ((lp.memℓp f).summable two_real_pos)⟩

private lemma pull_apply (s : Equiv.Perm G) (f : Hil) (i : G) : pull s f i = f (s i) := rfl

private def pullIso (s : Equiv.Perm G) : Hil ≃ₗᵢ[ℂ] Hil where
  toFun := pull s
  invFun := pull s.symm
  left_inv f := by ext i; simp [pull_apply]
  right_inv f := by ext i; simp [pull_apply]
  map_add' f g := by ext i; rfl
  map_smul' c f := by ext i; rfl
  norm_map' f := by
    change ‖pull s f‖ = ‖f‖
    rw [lp.norm_eq_tsum_rpow two_real_pos, lp.norm_eq_tsum_rpow two_real_pos]
    simp only [pull_apply]
    congr 1
    exact s.tsum_eq (fun i : G => ‖f i‖ ^ (2 : ENNReal).toReal)

private def Left (g : G) : Op Hil := (pullIso (Equiv.mulLeft g⁻¹) : Hil →L[ℂ] Hil)

private def Right (g : G) : Op Hil := (pullIso (Equiv.mulRight g) : Hil →L[ℂ] Hil)

private lemma left_apply (g : G) (f : Hil) (i : G) : Left g f i = f (g⁻¹ * i) := rfl

private lemma right_apply (g : G) (f : Hil) (i : G) : Right g f i = f (i * g) := rfl

private lemma star_left (g : G) : star (Left g) = Left g⁻¹ := by
  rw [Left, ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
  apply ContinuousLinearMap.ext
  intro f
  ext i
  change f ((Equiv.mulLeft g⁻¹).symm i) = f ((g⁻¹)⁻¹ * i)
  rw [Equiv.mulLeft_symm]
  rfl

private lemma star_right (g : G) : star (Right g) = Right g⁻¹ := by
  rw [Right, ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
  apply ContinuousLinearMap.ext
  intro f
  ext i
  change f ((Equiv.mulRight g).symm i) = f (i * g⁻¹)
  rw [Equiv.mulRight_symm]
  rfl

private lemma commute_shift (g h : G) : Right h * Left g = Left g * Right h := by
  apply ContinuousLinearMap.ext
  intro f
  ext i
  change Right h (Left g f) i = Left g (Right h f) i
  simp only [left_apply, right_apply, mul_assoc]

private def rightSet : Set (Op Hil) := range Right

private def smallLeft : Set (Op Hil) := {T | ∃ g : G, act g 0 = 0 ∧ T = Left g}

private def N : VonNeumannAlgebra Hil where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ rightSet
  centralizer_centralizer' := by
    change (rightSet ∪ star rightSet).centralizer.centralizer.centralizer =
      (rightSet ∪ star rightSet).centralizer
    exact Set.centralizer_centralizer_centralizer _

private def X : StarSubalgebra ℂ (Op Hil) := StarSubalgebra.centralizer ℂ smallLeft

private lemma mem_N (T : Op Hil) : T ∈ N ↔ ∀ g : G, Right g * T = T * Right g := by
  change T ∈ StarSubalgebra.centralizer ℂ rightSet ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h g
    exact (h _ ⟨g, rfl⟩).1
  · rintro h _ ⟨g, rfl⟩
    exact ⟨h g, by rw [star_right]; exact h g⁻¹⟩

private lemma mem_X (T : Op Hil) : T ∈ X ↔ ∀ g : G, act g 0 = 0 →
    Left g * T = T * Left g := by
  rw [X, StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h g hg
    exact (h _ ⟨g, hg, rfl⟩).1
  · rintro h _ ⟨g, hg, rfl⟩
    exact ⟨h g hg, by rw [star_left]; exact h g⁻¹ (inverse_fixed g hg)⟩

private lemma left_mem_N (g : G) : Left g ∈ N :=
  (mem_N _).2 (commute_shift g)

private lemma commutant_le_X (T : Op Hil) (hT : T ∈ N.commutant) : T ∈ X :=
  (mem_X _).2 fun g _ => VonNeumannAlgebra.mem_commutant_iff.mp hT _ (left_mem_N g)

private def delta (g : G) : Hil := by
  classical
  exact lp.single 2 g 1

private lemma delta_val (g k : G) : delta g k = if k = g then 1 else 0 := by
  classical
  simp [delta, lp.single_apply, Pi.single_apply]

private lemma delta_translate (g : G) : Right g⁻¹ (delta 1) = delta g := by
  ext k
  simp [right_apply, delta_val, mul_inv_eq_one]

private lemma delta_conj (g : G) : Left g (Right g (delta 1)) = delta 1 := by
  ext k
  simp only [left_apply, right_apply, delta_val]
  have h : g⁻¹ * k * g = 1 ↔ k = 1 := by
    constructor
    · intro hr
      calc k = g * (g⁻¹ * k * g) * g⁻¹ := by group
        _ = 1 := by rw [hr]; group
    · rintro rfl
      simp
  simp only [h]

private lemma scalar_of_both (T : Op Hil) (hN : T ∈ N) (hX : T ∈ X) :
    ∃ a : ℂ, T = a • (1 : Op Hil) := by
  classical
  let v := T (delta 1)
  have hinv (g : G) (hg : act g 0 = 0) : Left g (Right g v) = v := by
    have hR := congrArg (fun A : Op Hil => A (delta 1)) ((mem_N _).mp hN g)
    have hL := congrArg (fun A : Op Hil => A (Right g (delta 1))) ((mem_X _).mp hX g hg)
    change Right g (T (delta 1)) = T (Right g (delta 1)) at hR
    change Left g (T (Right g (delta 1))) = T (Left g (Right g (delta 1))) at hL
    dsimp only [v]
    rw [hR, hL, delta_conj]
  have hcoef (g h : G) (hh : act h 0 = 0) : v (h * g * h⁻¹) = v g := by
    have hc := congrArg (fun f : Hil => f (h * g * h⁻¹)) (hinv h hh)
    simp only [left_apply, right_apply] at hc
    have he : h⁻¹ * (h * g * h⁻¹) * h = g := by group
    rw [he] at hc
    exact hc.symm
  have vanish (g : G) (hg : g ≠ 1) : v g = 0 := by
    obtain ⟨h, hh, hdistinct⟩ := many_conjugates g hg
    have hsum : Summable (fun _ : ℕ => ‖v g‖ ^ 2) := by
      simpa only [Function.comp_def, hcoef _ _ (hh _)] using
        (sq_summable v).comp_injective hdistinct
    have hzero : ‖v g‖ ^ 2 = 0 := (summable_const_iff _).mp hsum
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  have hv : v = v 1 • delta 1 := by
    ext g
    by_cases hg : g = 1
    · simp [hg, delta_val, lp.coeFn_smul]
    · simp [hg, vanish g hg, delta_val, lp.coeFn_smul]
  have on_delta (g : G) : T (delta g) = v 1 • delta g := by
    have hR := congrArg (fun A : Op Hil => A (delta 1)) ((mem_N _).mp hN g⁻¹)
    change Right g⁻¹ v = T (Right g⁻¹ (delta 1)) at hR
    rw [hv, map_smul, delta_translate] at hR
    exact hR.symm
  refine ⟨v 1, ?_⟩
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ENNReal) ≠ ⊤)
  intro g
  apply ContinuousLinearMap.ext
  intro a
  change T (lp.single 2 g a) = (v 1) • lp.single 2 g a
  have he : lp.single 2 g a = a • delta g := by
    change lp.single 2 g a = a • lp.single (E := fun _ : G => ℂ) 2 g (1 : ℂ)
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [he, map_smul, on_delta, smul_comm]

private lemma isFactor_N : IsFactor Hil N := by
  intro T hT h
  exact scalar_of_both T hT (commutant_le_X _ h)

private def cut (f : Hil) : Hil :=
  ⟨fun g => if act g 0 = 0 then f g else 0, (lp.memℓp f).mono' (by
    intro g
    by_cases h : act g 0 = 0 <;> simp [h])⟩

private lemma cut_apply (f : Hil) (g : G) :
    cut f g = if act g 0 = 0 then f g else 0 := rfl

private def cutLin : Hil →ₗ[ℂ] Hil where
  toFun := cut
  map_add' a b := by
    ext g
    by_cases h : act g 0 = 0 <;> simp [cut_apply, h, lp.coeFn_add]
  map_smul' a b := by
    ext g
    by_cases h : act g 0 = 0 <;> simp [cut_apply, h, lp.coeFn_smul]

private def Q : Op Hil := cutLin.mkContinuous 1 (by
  intro f
  rw [one_mul]
  apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
  intro g
  change ‖cut f g‖ ≤ ‖f g‖
  by_cases h : act g 0 = 0 <;> simp [cut_apply, h])

private lemma Q_apply (f : Hil) (g : G) :
    Q f g = if act g 0 = 0 then f g else 0 := cut_apply f g

private lemma Q_in_X : Q ∈ X := by
  apply (mem_X Q).2
  intro h hh
  apply ContinuousLinearMap.ext
  intro f
  ext g
  change Left h (Q f) g = Q (Left h f) g
  simp only [left_apply, Q_apply]
  have hfix : act (h⁻¹ * g) 0 = 0 ↔ act g 0 = 0 := by
    rw [act_mul]
    constructor
    · intro he
      have he' := congrArg (act h) he
      rwa [act_inv, hh] at he'
    · intro he
      rw [he, inverse_fixed h hh]
  simp only [hfix]

private lemma Q_not_in_commutant : Q ∉ N.commutant := by
  let g := swap 0 1
  have hg : act g 0 ≠ 0 := by
    change Equiv.swap (0 : ℕ) 1 0 ≠ 0
    simp
  intro h
  have he := VonNeumannAlgebra.mem_commutant_iff.mp h (Left g) (left_mem_N g)
  have hval := congrArg (fun T : Op Hil => T (delta 1) g) he
  change Left g (Q (delta 1)) g = Q (Left g (delta 1)) g at hval
  have h1 : act (1 : G) 0 = 0 := rfl
  simp [Q_apply, left_apply, delta_val, hg, h1] at hval

private def singleSeq {H : Type} [NormedAddCommGroup H] (x : H) (n : ℕ) : H :=
  if n = 0 then x else 0

private lemma summable_singleSeq {H : Type} [NormedAddCommGroup H] (x : H) :
    Summable (fun n => ‖singleSeq x n‖ ^ 2) := by
  apply summable_of_ne_finset_zero (s := {0})
  intro n hn
  have h : n ≠ 0 := by simpa using hn
  simp [singleSeq, h]

private lemma uw_eval {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H) :
    @Continuous (Op H) ℂ (ultraweak H) inferInstance (fun T => inner ℂ (T x) y) := by
  let c : Coefficients H :=
    ⟨singleSeq x, singleSeq y, summable_singleSeq x, summable_singleSeq y⟩
  have he : functional H c = (fun T : Op H => inner ℂ (T x) y) := by
    funext T
    unfold functional
    rw [tsum_eq_single 0]
    · simp [c, singleSeq]
    · intro n hn
      simp [c, singleSeq, hn]
  rw [← he]
  apply continuous_iff_le_induced.mpr
  exact iInf_le _ c

private lemma uw_closed_comm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Set (Op H)) : UltraweakClosed H S.centralizer := by
  letI : TopologicalSpace (Op H) := ultraweak H
  have hexpand : S.centralizer = ⋂ g ∈ S, ⋂ x : H, ⋂ y : H,
      {T : Op H | inner ℂ (T (g x)) y = inner ℂ (T x) (g.adjoint y)} := by
    ext T
    simp only [Set.mem_centralizer_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro h g hg x y
      have he := congrArg (fun A : Op H => A x) (h g hg)
      change g (T x) = T (g x) at he
      rw [ContinuousLinearMap.adjoint_inner_right, he]
    · intro h g hg
      apply ContinuousLinearMap.ext
      intro x
      change g (T x) = T (g x)
      apply ext_inner_right ℂ
      intro y
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact (h g hg x y).symm
  change IsClosed S.centralizer
  rw [hexpand]
  exact isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (uw_eval (g x) y) (uw_eval x (g.adjoint y))

private lemma closed_X : UltraweakClosed Hil (X : Set (Op Hil)) := by
  rw [X, StarSubalgebra.coe_centralizer]
  exact uw_closed_comm _

private lemma closed_commutant : UltraweakClosed Hil (N.commutant : Set (Op Hil)) := by
  rw [VonNeumannAlgebra.coe_commutant]
  exact uw_closed_comm _

private def XTarget : Target Hil N where
  sub := X.toSubalgebra.toSubmodule
  closed := closed_X
  bimod := by
    intro S hS T hT
    exact ⟨X.mul_mem (commutant_le_X _ hS) hT, X.mul_mem hT (commutant_le_X _ hS)⟩

private lemma not_in_image (V : Source Hil N) :
    ((XTarget.sub : Submodule ℂ (Op Hil)) : Set (Op Hil)) ≠ productClosure Hil V := by
  letI : TopologicalSpace (Op Hil) := ultraweak Hil
  intro he
  change (X : Set (Op Hil)) = productClosure Hil V at he
  have hV (T : Op Hil) (hT : T ∈ V.sub) : T ∈ X := by
    change T ∈ (X : Set (Op Hil))
    rw [he]
    apply subset_closure
    exact Submodule.subset_span ⟨T, hT, 1, one_mem N.commutant, mul_one T⟩
  have hsub : Submodule.span ℂ (Set.image2 (· * ·) (V.sub : Set (Op Hil)) N.commutant) ≤
      N.commutant.toStarSubalgebra.toSubalgebra.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T, hT, S, hS, rfl⟩
    obtain ⟨a, ha⟩ := scalar_of_both T (V.inside hT) (hV T hT)
    change T * S ∈ N.commutant
    rw [ha, smul_mul_assoc, one_mul]
    exact N.commutant.toStarSubalgebra.smul_mem hS a
  have hcl : productClosure Hil V ⊆ (N.commutant : Set (Op Hil)) :=
    closure_minimal hsub closed_commutant
  have hQ : Q ∈ productClosure Hil V := he ▸ Q_in_X
  exact Q_not_in_commutant (hcl hQ)

end

end OMA.Subfactor60655

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_60655.main) := by
  intro h
  open OMA.Subfactor60655 in
  obtain ⟨f, hf, he⟩ := h Hil N isFactor_N
  open OMA.Subfactor60655 in
  obtain ⟨V, hV⟩ := hf.2 XTarget
  exact OMA.Subfactor60655.not_in_image V (by simpa [hV] using he V)
