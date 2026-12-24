import OMAStatements.S_mo_436897
import Mathlib

open OMA.S_mo_436897

private lemma affAct_one {V : Type} [AddCommGroup V] [Module ℝ V]
    {W : Subgroup (V ≃ₗ[ℝ] V)} {L : AddSubgroup V}
    {hL : ∀ w ∈ W, ∀ v ∈ L, w v ∈ L} (x : V) :
    affAct (1 : Waff W L hL) x = x := by
  change (1 : V ≃ₗ[ℝ] V) x + 0 = x
  simp

private lemma affAct_mul {V : Type} [AddCommGroup V] [Module ℝ V]
    {W : Subgroup (V ≃ₗ[ℝ] V)} {L : AddSubgroup V}
    {hL : ∀ w ∈ W, ∀ v ∈ L, w v ∈ L}
    (g h : Waff W L hL) (x : V) :
    affAct (g * h) x = affAct g (affAct h x) := by
  change (g.right.1 * h.right.1) x +
      ((Multiplicative.toAdd g.left).1 + g.right.1 (Multiplicative.toAdd h.left).1) =
    g.right.1 (h.right.1 x + (Multiplicative.toAdd h.left).1) + (Multiplicative.toAdd g.left).1
  rw [map_add]
  change g.right.1 (h.right.1 x) +
      ((Multiplicative.toAdd g.left).1 + g.right.1 (Multiplicative.toAdd h.left).1) =
    (g.right.1 (h.right.1 x) + g.right.1 (Multiplicative.toAdd h.left).1) +
      (Multiplicative.toAdd g.left).1
  abel

private lemma affAct_inv {V : Type} [AddCommGroup V] [Module ℝ V]
    {W : Subgroup (V ≃ₗ[ℝ] V)} {L : AddSubgroup V}
    {hL : ∀ w ∈ W, ∀ v ∈ L, w v ∈ L}
    (g : Waff W L hL) (x : V) (hx : affAct g x = x) :
    affAct g⁻¹ x = x := by
  have h1 : affAct g (affAct g⁻¹ x) = x := by
    rw [← affAct_mul, mul_inv_cancel, affAct_one]
  have h2 : g.right.1 (affAct g⁻¹ x) = g.right.1 x := by
    dsimp [affAct] at h1 hx
    exact add_right_cancel (h1.trans hx.symm)
  exact g.right.1.injective h2

private lemma inj_of_common_fixed_point {V : Type} [AddCommGroup V] [Module ℝ V]
    {W : Subgroup (V ≃ₗ[ℝ] V)} {L : AddSubgroup V}
    {hL : ∀ w ∈ W, ∀ v ∈ L, w v ∈ L}
    (S : Set (Waff W L hL)) (x₀ : V) (hfix : ∀ s ∈ S, affAct s x₀ = x₀) :
    let H : Subgroup (Waff W L hL) := Subgroup.closure S
    let π : Waff W L hL →* W := SemidirectProduct.rightHom
    Function.Injective (π.comp H.subtype) ∧ Nonempty (H ≃* H.map π) := by
  intro H π
  let stab : Subgroup (Waff W L hL) :=
    { carrier := { g | affAct g x₀ = x₀ }
      one_mem' := affAct_one x₀
      mul_mem' := fun {a b} ha hb => by
        change affAct (a * b) x₀ = x₀
        rw [affAct_mul, hb, ha]
      inv_mem' := fun {a} ha => affAct_inv a x₀ ha }
  have hH_le : H ≤ stab := (Subgroup.closure_le stab).mpr fun s hs => hfix s hs
  have hinj : Function.Injective (π.comp H.subtype) := by
    rw [injective_iff_map_eq_one]
    intro ⟨g, hg⟩ hπ
    have hright : g.right = 1 := hπ
    have hfx : affAct g x₀ = x₀ := hH_le hg
    have hleft_val : (Multiplicative.toAdd g.left).1 = 0 := by
      dsimp [affAct] at hfx
      rw [hright] at hfx
      change x₀ + (Multiplicative.toAdd g.left).1 = x₀ at hfx
      exact add_left_cancel (hfx.trans (add_zero x₀).symm)
    have hleft : g.left = 1 := by
      apply Multiplicative.toAdd.injective
      exact Subtype.ext hleft_val
    apply Subtype.ext
    exact SemidirectProduct.ext hleft hright
  refine ⟨hinj, ⟨MulEquiv.ofBijective ((π.comp H.subtype).codRestrict (H.map π) fun x => ⟨x.1, x.2, rfl⟩) ?_⟩⟩
  refine ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun ⟨y, hy⟩ => ?_⟩
  rcases hy with ⟨g, hg, rfl⟩
  exact ⟨⟨g, hg⟩, rfl⟩

private lemma exists_solution_of_linearIndependent {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ι : Type} (α : ι → Module.Dual ℝ V) (c : ι → ℝ)
    (I : Set ι) (hLI : LinearIndependent ℝ (fun i : I => α i)) :
    ∃ x₀ : V, ∀ i ∈ I, α i x₀ = c i := by
  classical
  have : Finite I := hLI.finite
  letI : Fintype I := Fintype.ofFinite I
  let T : V →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun x i => α i.1 x
      map_add' := fun x y => funext fun i => map_add (α i.1) x y
      map_smul' := fun r x => funext fun i => map_smul (α i.1) r x }
  have hsurj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hlt : LinearMap.range T < ⊤ := lt_top_iff_ne_top.mpr hne
    rcases SetLike.exists_of_lt hlt with ⟨y₀, _, hy₀⟩
    rcases Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance with ⟨φ, hφ_ne, hφ_bot⟩
    have hφ_range : ∀ x : V, φ (T x) = 0 := fun x => by
      have hmem : φ (T x) ∈ (LinearMap.range T).map φ := ⟨T x, ⟨x, rfl⟩, rfl⟩
      rw [hφ_bot] at hmem
      exact hmem
    have hsum : ∑ i : I, φ (Pi.single i 1) • α i.1 = 0 := by
      ext x
      rw [LinearMap.sum_apply, LinearMap.zero_apply]
      have hTx : T x = ∑ i : I, T x i • Pi.single i (1 : ℝ) := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
        · intro h; exact (h (Finset.mem_univ j)).elim
      have := hφ_range x
      rw [hTx, map_sum] at this
      simpa [T, map_smul, smul_eq_mul, mul_comm] using this
    have hcoeff : ∀ i : I, φ (Pi.single i 1) = 0 :=
      Fintype.linearIndependent_iff.mp hLI (fun i => φ (Pi.single i 1)) hsum
    apply hφ_ne
    apply LinearMap.ext
    intro y
    have hy : y = ∑ i : I, y i • Pi.single i (1 : ℝ) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hy, map_sum]
    simp [map_smul, hcoeff]
  rcases hsurj (fun i => c i.1) with ⟨x₀, hx₀⟩
  exact ⟨x₀, fun i hi => congrFun hx₀ ⟨i, hi⟩⟩

private lemma swap_mem_adj_closure (n : ℕ) (hn : 2 ≤ n) :
    ∀ a b : Fin n, a < b →
      (⟨1, ⟨permToLinA n (Equiv.swap a b), ⟨Equiv.swap a b, rfl⟩⟩⟩ : WaffA n) ∈
        Subgroup.closure (reflA n hn '' Set.univ) := by
  have hadj : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkn : k < n) →
      (⟨1, ⟨permToLinA n (Equiv.swap ⟨k - 1, by omega⟩ ⟨k, hkn⟩),
        ⟨Equiv.swap ⟨k - 1, by omega⟩ ⟨k, hkn⟩, rfl⟩⟩⟩ : WaffA n) ∈
        Subgroup.closure (reflA n hn '' Set.univ) := fun k hk1 hkn => by
    apply Subgroup.subset_closure
    refine ⟨⟨k, hkn⟩, Set.mem_univ _, ?_⟩
    have hne : k ≠ 0 := by omega
    simp [reflA, hne]
  have hstep : ∀ d a : ℕ, (ha : a + d + 1 < n) →
      (⟨1, ⟨permToLinA n (Equiv.swap ⟨a, by omega⟩ ⟨a + d + 1, ha⟩),
        ⟨Equiv.swap ⟨a, by omega⟩ ⟨a + d + 1, ha⟩, rfl⟩⟩⟩ : WaffA n) ∈
        Subgroup.closure (reflA n hn '' Set.univ) := by
    intro d
    induction d with
    | zero =>
      intro a ha
      have h := hadj (a + 1) (by omega) ha
      simpa using h
    | succ d ih =>
      intro a ha
      let i : Fin n := ⟨a, by omega⟩
      let m : Fin n := ⟨a + d + 1, by omega⟩
      let j : Fin n := ⟨a + d + 2, by omega⟩
      have h1 := ih a (by omega)
      have h2 := hadj (a + d + 2) (by omega) (by omega)
      have hm_eq : (⟨a + d + 2 - 1, by omega⟩ : Fin n) = m := Fin.ext (by dsimp [m])
      have h2' : (⟨1, ⟨permToLinA n (Equiv.swap m j), ⟨Equiv.swap m j, rfl⟩⟩⟩ : WaffA n) ∈
          Subgroup.closure (reflA n hn '' Set.univ) := by
        simpa [hm_eq, j] using h2
      have hconj : (⟨1, ⟨permToLinA n (Equiv.swap m j), ⟨Equiv.swap m j, rfl⟩⟩⟩ : WaffA n) *
          ⟨1, ⟨permToLinA n (Equiv.swap i m), ⟨Equiv.swap i m, rfl⟩⟩⟩ *
          ⟨1, ⟨permToLinA n (Equiv.swap m j), ⟨Equiv.swap m j, rfl⟩⟩⟩ =
          ⟨1, ⟨permToLinA n (Equiv.swap i j), ⟨Equiv.swap i j, rfl⟩⟩⟩ := by
        have hperm : Equiv.swap m j * Equiv.swap i m * Equiv.swap m j = Equiv.swap i j := by
          ext x
          simp only [Equiv.Perm.mul_apply]
          have him : i ≠ m := fun h => by have := congrArg Fin.val h; dsimp [i, m] at this; omega
          have hmj : m ≠ j := fun h => by have := congrArg Fin.val h; dsimp [m, j] at this; omega
          have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [i, j] at this; omega
          by_cases hxi : x = i
          · subst hxi; rw [Equiv.swap_apply_of_ne_of_ne him hij, Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases hxm : x = m
            · subst hxm; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij.symm hmj.symm, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne him.symm hmj]
            · by_cases hxj : x = j
              · subst hxj; rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne him hij, Equiv.swap_apply_right]
              · simp [Equiv.swap_apply_of_ne_of_ne hxm hxj, Equiv.swap_apply_of_ne_of_ne hxi hxm,
                      Equiv.swap_apply_of_ne_of_ne hxi hxj]
        apply SemidirectProduct.ext
        · change (1 * (latticeMulAut _ _ _ _ 1)) * (latticeMulAut _ _ _ _ 1) = 1
          simp
        · apply Subtype.ext
          change permToLinA n (Equiv.swap m j) * permToLinA n (Equiv.swap i m) *
            permToLinA n (Equiv.swap m j) = permToLinA n (Equiv.swap i j)
          rw [← map_mul, ← map_mul, hperm]
      rw [show (⟨a + (d + 1) + 1, ha⟩ : Fin n) = j from Fin.ext (by dsimp [j]; omega)]
      rw [← hconj]
      exact mul_mem (mul_mem h2' h1) h2'
  intro a b hab
  have hlt : a.1 < b.1 := Fin.lt_def.mp hab
  have h := hstep (b.1 - a.1 - 1) a.1 (by omega)
  have hb_eq : (⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ : Fin n) = b := Fin.ext (by dsimp only; omega)
  simpa [hb_eq] using h

private lemma reflA_univ_not_inj (n : ℕ) (hn : 2 ≤ n) :
    ¬ Function.Injective
      ((SemidirectProduct.rightHom : WaffA n →* weylGroupA n).comp
        (Subgroup.closure (reflA n hn '' Set.univ)).subtype) := by
  intro hinj
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨n - 1, by omega⟩
  have hlt : i0 < i1 := Fin.lt_def.mpr (by dsimp [i0, i1]; omega)
  have hs0 : reflA n hn i0 ∈ Subgroup.closure (reflA n hn '' Set.univ) :=
    Subgroup.subset_closure ⟨i0, Set.mem_univ _, rfl⟩
  let r : WaffA n := ⟨1, ⟨permToLinA n (Equiv.swap i0 i1), ⟨Equiv.swap i0 i1, rfl⟩⟩⟩
  have hr : r ∈ Subgroup.closure (reflA n hn '' Set.univ) :=
    swap_mem_adj_closure n hn i0 i1 hlt
  have hprod_mem : reflA n hn i0 * r ∈ Subgroup.closure (reflA n hn '' Set.univ) :=
    mul_mem hs0 hr
  have hπ_eq : SemidirectProduct.rightHom (reflA n hn i0 * r) =
      SemidirectProduct.rightHom (1 : WaffA n) := by
    rw [map_mul, map_one]
    apply Subtype.ext
    change permToLinA n (Equiv.swap i0 i1) * permToLinA n (Equiv.swap i0 i1) = 1
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  have heq : (⟨reflA n hn i0 * r, hprod_mem⟩ : Subgroup.closure (reflA n hn '' Set.univ)) = 1 :=
    hinj (by simpa using hπ_eq)
  have hleft_eq : (reflA n hn i0 * r).left = 1 := congrArg (fun x => x.1.left) heq
  have hval := congrArg (fun u => (Multiplicative.toAdd u).1.1 i0) hleft_eq
  have hne : i0 ≠ i1 := ne_of_lt hlt
  simp [reflA, r, i0, i1, hne] at hval

theorem OMA.solution : type_of% @OMA.S_mo_436897.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: General Lusztig 6.2-6.3 mechanism
    intro V _ _ _ W L hL ι α v c s _ hact I hLI
    rcases exists_solution_of_linearIndependent α c I hLI with ⟨x₀, hx₀⟩
    have hfix : ∀ i ∈ I, affAct (s i) x₀ = x₀ := fun i hi => by
      rw [hact i x₀, hx₀ i hi, sub_self, zero_smul, sub_zero]
    refine ⟨⟨x₀, hfix⟩, ?_⟩
    exact inj_of_common_fixed_point (s '' I) x₀ (by rintro _ ⟨i, hi, rfl⟩; exact hfix i hi)
  · -- Part 2: Concrete affine type A_{n-1} (n ≥ 2)
    intro n hn
    refine ⟨?_, reflA_univ_not_inj n hn⟩
    intro I hI
    have hex : ∃ j : Fin n, j ∉ I := by
      by_contra hall
      push Not at hall
      exact hI (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex with ⟨j, hj⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨n - 1, by omega⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    let y : Fin n → ℝ := fun m => if m.1 < j.1 then 0 else -1
    have hsum_y : ∑ m : Fin n, y m = -((n - j.1 : ℕ) : ℝ) := by
      have hcard : (Finset.univ.filter (fun m : Fin n => ¬ m.1 < j.1)).card = n - j.1 := by
        have hbij : (Finset.univ.filter (fun m : Fin n => ¬ m.1 < j.1)).image Fin.val =
            Finset.Ico j.1 n := by
          ext t
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            not_lt, Finset.mem_Ico]
          constructor
          · rintro ⟨m, hm, rfl⟩; exact ⟨hm, m.2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨t, h2⟩, h1, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ico]
      dsimp [y]
      have : ∀ m : Fin n, (if m.1 < j.1 then (0 : ℝ) else -1) =
          if ¬ m.1 < j.1 then (-1 : ℝ) else 0 := fun m => by by_cases h : m.1 < j.1 <;> simp [h]
      simp_rw [this]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, hcard]
      simp
    let sh : ℝ := ((n - j.1 : ℕ) : ℝ) / (n : ℝ)
    let x₀ : hyperplaneSub n :=
      ⟨fun m => y m + sh, by
        change ∑ m : Fin n, (y m + sh) = 0
        rw [Finset.sum_add_distrib, hsum_y, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        dsimp [sh]
        rw [nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne', neg_add_cancel]⟩
    have hfix : ∀ s ∈ reflA n hn '' (I : Set (Fin n)), affAct s x₀ = x₀ := by
      rintro _ ⟨k, hk, rfl⟩
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      by_cases hk0 : k.1 = 0
      · have hj0 : j.1 ≠ 0 := fun h => hkj (Fin.ext (by omega))
        apply Subtype.ext; funext m
        have hne01 : i0 ≠ i1 := fun h => by
          have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
        have hx0_i0 : x₀.1 i0 = 0 + sh := by
          dsimp [x₀, y, i0]; rw [if_pos (by omega)]
        have hx0_i1 : x₀.1 i1 = -1 + sh := by
          dsimp [x₀, y, i1]; rw [if_neg (by have := j.2; omega)]
        have hact0 : (affAct (reflA n hn k) x₀).1 m = x₀.1 ((Equiv.swap i0 i1) m) +
            ((if m = i0 then (1 : ℝ) else 0) - (if m = i1 then 1 else 0)) := by
          simp only [reflA, hk0, dite_true, affAct, permToLinA, MonoidHom.coe_mk, OneHom.coe_mk,
            LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Equiv.swap_inv]
          rfl
        rw [hact0]
        by_cases hm0 : m = i0
        · rw [hm0, Equiv.swap_apply_left, if_pos rfl, if_neg hne01, sub_zero, hx0_i1, hx0_i0]; ring
        · by_cases hm1 : m = i1
          · rw [hm1, Equiv.swap_apply_right, if_neg hne01.symm, if_pos rfl, zero_sub, hx0_i0, hx0_i1]; ring
          · rw [Equiv.swap_apply_of_ne_of_ne hm0 hm1, if_neg hm0, if_neg hm1, sub_self, add_zero]
      · let a : Fin n := ⟨k.1 - 1, by omega⟩
        let b : Fin n := ⟨k.1, k.2⟩
        have hx_eq : x₀.1 a = x₀.1 b := by
          dsimp [x₀, y, a, b]
          have hne_val : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
          by_cases hlt : k.1 < j.1
          · rw [if_pos (by omega), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
        apply Subtype.ext; funext m
        have hact_eq : affAct (reflA n hn k) x₀ =
            ⟨fun t => x₀.1 ((Equiv.swap a b)⁻¹ t), by
              change ∑ t, x₀.1 ((Equiv.swap a b)⁻¹ t) = 0
              rw [Equiv.sum_comp (Equiv.swap a b)⁻¹ x₀.1]; exact x₀.2⟩ := by
          apply Subtype.ext; funext t
          simp [reflA, hk0, affAct, permToLinA, a, b]
        rw [congrArg (fun z : hyperplaneSub n => z.1 m) hact_eq]
        change x₀.1 ((Equiv.swap a b)⁻¹ m) = x₀.1 m
        rw [Equiv.swap_inv]
        by_cases hma : m = a
        · rw [hma, Equiv.swap_apply_left, hx_eq]
        · by_cases hmb : m = b
          · rw [hmb, Equiv.swap_apply_right, hx_eq]
          · rw [Equiv.swap_apply_of_ne_of_ne hma hmb]
    exact inj_of_common_fixed_point (reflA n hn '' (I : Set (Fin n))) x₀ hfix
  · -- Part 3: Reducible product A_1 × A_1 counterexample
    dsimp only
    refine ⟨?_, ?_⟩
    · intro h
      have hmem : (Sum.inr (0 : Fin 2) : Fin 2 ⊕ Fin 2) ∈ Set.range Sum.inl := by
        rw [h]; trivial
      rcases hmem with ⟨k, hk⟩
      cases hk
    · intro hinj
      let I : Set (Fin 2 ⊕ Fin 2) := Set.range Sum.inl
      have hs0 : reflA1Prod (Sum.inl 0) ∈ Subgroup.closure (reflA1Prod '' I) :=
        Subgroup.subset_closure ⟨Sum.inl 0, ⟨0, rfl⟩, rfl⟩
      have hs1 : reflA1Prod (Sum.inl 1) ∈ Subgroup.closure (reflA1Prod '' I) :=
        Subgroup.subset_closure ⟨Sum.inl 1, ⟨1, rfl⟩, rfl⟩
      have hprod_mem : reflA1Prod (Sum.inl 0) * reflA1Prod (Sum.inl 1) ∈
          Subgroup.closure (reflA1Prod '' I) := mul_mem hs0 hs1
      have hπ_eq : projA1Prod (reflA1Prod (Sum.inl 0) * reflA1Prod (Sum.inl 1)) =
          projA1Prod (1 : WaffA 2 × WaffA 2) := by
        apply Prod.ext
        · apply Subtype.ext
          change permToLinA 2 (Equiv.swap (0 : Fin 2) 1) *
              permToLinA 2 (Equiv.swap (0 : Fin 2) 1) = 1
          rw [← map_mul, Equiv.swap_mul_self, map_one]
        · simp [projA1Prod, reflA1Prod]
      have heq : (⟨reflA1Prod (Sum.inl 0) * reflA1Prod (Sum.inl 1), hprod_mem⟩ :
          Subgroup.closure (reflA1Prod '' I)) = 1 :=
        hinj (by simpa using hπ_eq)
      have hleft_eq : (reflA 2 (by decide) 0 * reflA 2 (by decide) 1).left = 1 :=
        congrArg (fun x => x.1.1.left) heq
      have hval := congrArg (fun u => (Multiplicative.toAdd u).1.1 (0 : Fin 2)) hleft_eq
      simp [reflA] at hval
