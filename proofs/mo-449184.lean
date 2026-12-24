import OMAStatements.S_mo_449184

open OMA.S_mo_449184

namespace OMA.P_mo_449184

lemma sympFlag_ext {k : Type} [Field k] {V W : SympFlag k}
    (h1 : V.v1 = W.v1) (h2 : V.v2 = W.v2) (h3 : V.v3 = W.v3) : V = W := by
  cases V
  cases W
  simp only [SympFlag.mk.injEq]
  exact ⟨h1, h2, h3⟩

lemma mapFlag_one {k : Type} [Field k] (V : SympFlag k) : mapFlag 1 V = V := by
  apply sympFlag_ext <;> simp [mapFlag]

lemma mapFlag_mul {k : Type} [Field k] (a b : Sp4 k) (V : SympFlag k) :
    mapFlag (a * b) V = mapFlag a (mapFlag b V) := by
  apply sympFlag_ext
  · change V.v1.map (a.1.toLinearMap ∘ₗ b.1.toLinearMap) = (V.v1.map b.1.toLinearMap).map a.1.toLinearMap
    rw [Submodule.map_comp]
  · change V.v2.map (a.1.toLinearMap ∘ₗ b.1.toLinearMap) = (V.v2.map b.1.toLinearMap).map a.1.toLinearMap
    rw [Submodule.map_comp]
  · change V.v3.map (a.1.toLinearMap ∘ₗ b.1.toLinearMap) = (V.v3.map b.1.toLinearMap).map a.1.toLinearMap
    rw [Submodule.map_comp]

lemma flagLevel_mono {k : Type} [Field k] (V : SympFlag k) {i j : Fin 5} (hij : i ≤ j) :
    flagLevel V i ≤ flagLevel V j := by
  fin_cases i <;> fin_cases j <;> simp_all [flagLevel, V.h12, V.h23, V.h12.trans V.h23]

lemma flagLevel_mapFlag {k : Type} [Field k] (g : Sp4 k) (V : SympFlag k) (i : Fin 5) :
    flagLevel (mapFlag g V) i = (flagLevel V i).map g.1.toLinearMap := by
  fin_cases i
  · simp [flagLevel]
  · rfl
  · rfl
  · rfl
  · simp [flagLevel, Submodule.map_top, LinearMap.range_eq_top.mpr g.1.surjective]

lemma mem_flagLevel_stdFlag {k : Type} [Field k] (i : Fin 5) (x : Fin 4 → k) :
    x ∈ flagLevel (stdFlag k) i ↔ ∀ m : Fin 4, (i : ℕ) ≤ (m : ℕ) → x m = 0 := by
  fin_cases i
  · simp only [flagLevel, Submodule.mem_bot, Fin.val_zero, zero_le, forall_true_left]
    exact funext_iff
  · simp only [flagLevel, stdFlag, Submodule.mem_span_singleton, Fin.val_one]
    constructor
    · rintro ⟨a, rfl⟩ m hm
      fin_cases m <;> simp_all
    · intro hx
      refine ⟨x 0, ?_⟩
      ext m
      fin_cases m
      · simp
      · simpa using (hx 1 (by decide)).symm
      · simpa using (hx 2 (by decide)).symm
      · simpa using (hx 3 (by decide)).symm
  · simp only [flagLevel, stdFlag, Submodule.mem_span_pair, Fin.val_two]
    constructor
    · rintro ⟨a, b, rfl⟩ m hm
      fin_cases m <;> simp_all
    · intro hx
      refine ⟨x 0, x 1, ?_⟩
      ext m
      fin_cases m
      · simp
      · simp
      · simpa using (hx 2 (by decide)).symm
      · simpa using (hx 3 (by decide)).symm
  · simp only [flagLevel, stdFlag]
    constructor
    · intro hx m hm
      rw [Submodule.mem_span_insert] at hx
      rcases hx with ⟨a, z, hz, rfl⟩
      rw [Submodule.mem_span_pair] at hz
      rcases hz with ⟨b, c, rfl⟩
      fin_cases m <;> simp_all
    · intro hx
      rw [Submodule.mem_span_insert]
      refine ⟨x 0, x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1, ?_, ?_⟩
      · rw [Submodule.mem_span_pair]
        exact ⟨x 1, x 2, rfl⟩
      · ext m
        fin_cases m
        · simp
        · simp
        · simp
        · simpa using hx 3 (by decide)
  · simp only [flagLevel, Submodule.mem_top, true_iff]
    intro m hm
    omega

lemma mem_BPlus_iff {k : Type} [Field k] (g : Sp4 k) :
    g ∈ BPlus k ↔ ∀ i j : Fin 4, j < i → g.1 (Pi.single j 1) i = 0 := by
  constructor
  · intro hg i j hji
    have hmem : Pi.single j (1 : k) ∈ flagLevel (stdFlag k) j.succ := by
      rw [mem_flagLevel_stdFlag]
      intro m hm
      have hne : m ≠ j := by
        intro h; subst h; simp at hm
      simp [Pi.single_eq_of_ne hne]
    have hmap : g.1 (Pi.single j 1) ∈ flagLevel (mapFlag g (stdFlag k)) j.succ := by
      rw [flagLevel_mapFlag]
      exact ⟨Pi.single j 1, hmem, rfl⟩
    change mapFlag g (stdFlag k) = stdFlag k at hg
    rw [hg, mem_flagLevel_stdFlag] at hmap
    exact hmap i (Nat.succ_le_of_lt hji)
  · intro hg
    change mapFlag g (stdFlag k) = stdFlag k
    have hle : ∀ r : Fin 5, (flagLevel (stdFlag k) r).map g.1.toLinearMap ≤ flagLevel (stdFlag k) r := by
      intro r y hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, mem_flagLevel_stdFlag] at hx
      rw [mem_flagLevel_stdFlag]
      have hdecomp : x = ∑ j : Fin 4, x j • Pi.single j (1 : k) := by
        ext m; simp [Finset.sum_apply, Pi.single_apply]
      intro i hi
      rw [hdecomp, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : (j : ℕ) < (r : ℕ)
      · have hji : j < i := Fin.lt_def.mpr (lt_of_lt_of_le hj hi)
        change x j * g.1 (Pi.single j 1) i = 0
        rw [hg i j hji, mul_zero]
      · rw [hx j (not_lt.mp hj), zero_mul]
    apply sympFlag_ext
    · exact Submodule.eq_of_le_of_finrank_eq (hle 1) (by rw [SympFlag.dim1, (stdFlag k).dim1])
    · exact Submodule.eq_of_le_of_finrank_eq (hle 2) (by rw [SympFlag.dim2, (stdFlag k).dim2])
    · exact Submodule.eq_of_le_of_finrank_eq (hle 3) (by rw [SympFlag.dim3, (stdFlag k).dim3])

lemma borelOfFlag_mapFlag {k : Type} [Field k] (h : Sp4 k) (U : SympFlag k) :
    borelOfFlag (mapFlag h U) = Subgroup.map (MulAut.conj h).toMonoidHom (borelOfFlag U) := by
  ext x
  simp only [Subgroup.mem_map, MulAut.conj_apply]
  change mapFlag x (mapFlag h U) = mapFlag h U ↔ ∃ y : Sp4 k, mapFlag y U = U ∧ h * y * h⁻¹ = x
  constructor
  · intro hx
    refine ⟨h⁻¹ * x * h, ?_, by group⟩
    rw [mapFlag_mul, mapFlag_mul, hx, ← mapFlag_mul, inv_mul_cancel, mapFlag_one]
  · rintro ⟨y, hy, rfl⟩
    rw [← mapFlag_mul, show h * y * h⁻¹ * h = h * y by group, mapFlag_mul, hy]

def unipC (k : Type) [Field k] : Sp4 k where
  val :=
    { toFun := fun x i =>
        match i with
        | ⟨0, _⟩ => x 0 + x 3
        | ⟨1, _⟩ => x 1
        | ⟨2, _⟩ => x 2
        | ⟨3, _⟩ => x 3
      map_add' := fun x y => by ext i; fin_cases i <;> dsimp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> dsimp <;> ring
      invFun := fun x i =>
        match i with
        | ⟨0, _⟩ => x 0 - x 3
        | ⟨1, _⟩ => x 1
        | ⟨2, _⟩ => x 2
        | ⟨3, _⟩ => x 3
      left_inv := fun x => by ext i; fin_cases i <;> dsimp <;> ring
      right_inv := fun x => by ext i; fin_cases i <;> dsimp <;> ring }
  property := fun x y => by dsimp [omega]; ring

def unipB (k : Type) [Field k] : Sp4 k where
  val :=
    { toFun := fun x i =>
        match i with
        | ⟨0, _⟩ => x 0 + x 2
        | ⟨1, _⟩ => x 1 + x 3
        | ⟨2, _⟩ => x 2
        | ⟨3, _⟩ => x 3
      map_add' := fun x y => by ext i; fin_cases i <;> dsimp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> dsimp <;> ring
      invFun := fun x i =>
        match i with
        | ⟨0, _⟩ => x 0 - x 2
        | ⟨1, _⟩ => x 1 - x 3
        | ⟨2, _⟩ => x 2
        | ⟨3, _⟩ => x 3
      left_inv := fun x => by ext i; fin_cases i <;> dsimp <;> ring
      right_inv := fun x => by ext i; fin_cases i <;> dsimp <;> ring }
  property := fun x y => by dsimp [omega]; ring

def unipA (k : Type) [Field k] : Sp4 k where
  val :=
    { toFun := fun x i =>
        match i with
        | ⟨0, _⟩ => x 0 + x 1
        | ⟨1, _⟩ => x 1
        | ⟨2, _⟩ => x 2 - x 3
        | ⟨3, _⟩ => x 3
      map_add' := fun x y => by ext i; fin_cases i <;> dsimp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> dsimp <;> ring
      invFun := fun x i =>
        match i with
        | ⟨0, _⟩ => x 0 - x 1
        | ⟨1, _⟩ => x 1
        | ⟨2, _⟩ => x 2 + x 3
        | ⟨3, _⟩ => x 3
      left_inv := fun x => by ext i; fin_cases i <;> dsimp <;> ring
      right_inv := fun x => by ext i; fin_cases i <;> dsimp <;> ring }
  property := fun x y => by dsimp [omega]; ring

def unipD (k : Type) [Field k] : Sp4 k where
  val :=
    { toFun := fun x i =>
        match i with
        | ⟨0, _⟩ => x 0
        | ⟨1, _⟩ => x 1 + x 2
        | ⟨2, _⟩ => x 2
        | ⟨3, _⟩ => x 3
      map_add' := fun x y => by ext i; fin_cases i <;> dsimp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> dsimp <;> ring
      invFun := fun x i =>
        match i with
        | ⟨0, _⟩ => x 0
        | ⟨1, _⟩ => x 1 - x 2
        | ⟨2, _⟩ => x 2
        | ⟨3, _⟩ => x 3
      left_inv := fun x => by ext i; fin_cases i <;> dsimp <;> ring
      right_inv := fun x => by ext i; fin_cases i <;> dsimp <;> ring }
  property := fun x y => by dsimp [omega]; ring

lemma unipC_mem (k : Type) [Field k] : unipC k ∈ BPlus k := by
  rw [mem_BPlus_iff]
  intro i j hji
  fin_cases i <;> fin_cases j <;> simp_all [unipC]

lemma unipB_mem (k : Type) [Field k] : unipB k ∈ BPlus k := by
  rw [mem_BPlus_iff]
  intro i j hji
  fin_cases i <;> fin_cases j <;> simp_all [unipB]

lemma unipA_mem (k : Type) [Field k] : unipA k ∈ BPlus k := by
  rw [mem_BPlus_iff]
  intro i j hji
  fin_cases i <;> fin_cases j <;> simp_all [unipA]

lemma unipD_mem (k : Type) [Field k] : unipD k ∈ BPlus k := by
  rw [mem_BPlus_iff]
  intro i j hji
  fin_cases i <;> fin_cases j <;> simp_all [unipD]

lemma eq_stdFlag_of_BPlus_le {k : Type} [Field k] (U : SympFlag k)
    (hU : BPlus k ≤ borelOfFlag U) : U = stdFlag k := by
  have hv1_ne : U.v1 ≠ ⊥ := by
    intro h
    have hd := U.dim1
    rw [h, finrank_bot] at hd
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv1_ne
  have hv1_eq : U.v1 = Submodule.span k {v} := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)
    · rw [finrank_span_singleton hv_ne, U.dim1]
  have hfix : ∀ u : Sp4 k, u ∈ BPlus k → ∃ c : k, u.1 v = c • v := by
    intro u hu
    have hmem : u.1 v ∈ U.v1 := by
      have hgu : mapFlag u U = U := hU hu
      have h1 : U.v1.map u.1.toLinearMap = U.v1 := congrArg SympFlag.v1 hgu
      rw [← h1]
      exact ⟨v, hv_mem, rfl⟩
    rw [hv1_eq, Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  have hv3 : v 3 = 0 := by
    rcases hfix (unipC k) (unipC_mem k) with ⟨c, hc⟩
    have h3 : v 3 = c * v 3 := congrFun hc 3
    have h0 : v 0 + v 3 = c * v 0 := congrFun hc 0
    by_contra hne
    have hc1 : c = 1 := by
      have : (1 - c) * v 3 = 0 := by linear_combination h3
      rcases mul_eq_zero.mp this with h | h
      · linear_combination -h
      · exact absurd h hne
    subst hc1
    exact hne (by linear_combination h0)
  have hv2 : v 2 = 0 := by
    rcases hfix (unipB k) (unipB_mem k) with ⟨c, hc⟩
    have h2 : v 2 = c * v 2 := congrFun hc 2
    have h0 : v 0 + v 2 = c * v 0 := congrFun hc 0
    by_contra hne
    have hc1 : c = 1 := by
      have : (1 - c) * v 2 = 0 := by linear_combination h2
      rcases mul_eq_zero.mp this with h | h
      · linear_combination -h
      · exact absurd h hne
    subst hc1
    exact hne (by linear_combination h0)
  have hv1 : v 1 = 0 := by
    rcases hfix (unipA k) (unipA_mem k) with ⟨c, hc⟩
    have h1 : v 1 = c * v 1 := congrFun hc 1
    have h0 : v 0 + v 1 = c * v 0 := congrFun hc 0
    by_contra hne
    have hc1 : c = 1 := by
      have : (1 - c) * v 1 = 0 := by linear_combination h1
      rcases mul_eq_zero.mp this with h | h
      · linear_combination -h
      · exact absurd h hne
    subst hc1
    exact hne (by linear_combination h0)
  have hv1_std : U.v1 = (stdFlag k).v1 := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [U.dim1, (stdFlag k).dim1])
    rw [hv1_eq, Submodule.span_le, Set.singleton_subset_iff]
    change v ∈ flagLevel (stdFlag k) 1
    rw [mem_flagLevel_stdFlag]
    intro m hm
    fin_cases m <;> simp_all
  have hv3_std : U.v3 = (stdFlag k).v3 := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [U.dim3, (stdFlag k).dim3])
    intro y hy
    change y ∈ flagLevel (stdFlag k) 3
    rw [mem_flagLevel_stdFlag]
    intro m hm
    have hm3 : m = 3 := by fin_cases m <;> simp_all
    subst hm3
    have he0 : Pi.single 0 (1 : k) ∈ U.v1 := by
      rw [hv1_std]
      exact Submodule.subset_span (Set.mem_singleton _)
    have ho := U.orth13 (Pi.single 0 1) he0 y hy
    simpa [omega] using ho
  have hv2_std : U.v2 = (stdFlag k).v2 := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [U.dim2, (stdFlag k).dim2])
    intro y hy
    change y ∈ flagLevel (stdFlag k) 2
    rw [mem_flagLevel_stdFlag]
    have hy3 : y 3 = 0 := by
      have hy' : y ∈ flagLevel (stdFlag k) 3 := by
        change y ∈ (stdFlag k).v3
        rw [← hv3_std]
        exact U.h23 hy
      rw [mem_flagLevel_stdFlag] at hy'
      exact hy' 3 (by decide)
    have hyd : (unipD k).1 y ∈ U.v2 := by
      have hgu : mapFlag (unipD k) U = U := hU (unipD_mem k)
      have h2 : U.v2.map (unipD k).1.toLinearMap = U.v2 := congrArg SympFlag.v2 hgu
      rw [← h2]
      exact ⟨y, hy, rfl⟩
    have hdiff : (unipD k).1 y - y ∈ U.v2 := U.v2.sub_mem hyd hy
    have ho := U.iso2 ((unipD k).1 y - y) hdiff y hy
    have hy2sq : y 2 * y 2 = 0 := by
      dsimp [omega, unipD] at ho
      linear_combination ho
    have hy2 : y 2 = 0 := mul_self_eq_zero.mp hy2sq
    intro m hm
    fin_cases m <;> simp_all
  exact sympFlag_ext hv1_std hv2_std hv3_std

lemma borelRelPos_iff_exists_mapFlag {k : Type} [Field k] (w : WeylSp4) (V : SympFlag k) :
    BorelRelPos k w V ↔ ∃ g ∈ BPlus k, V = mapFlag (g * weylRep k w) (stdFlag k) := by
  constructor
  · rintro ⟨g, hg, hB⟩
    refine ⟨g, hg, ?_⟩
    let h : Sp4 k := g * weylRep k w
    have h1 : borelOfFlag (mapFlag h⁻¹ V) = BPlus k := by
      ext x
      rw [borelOfFlag_mapFlag, hB]
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        convert hz using 1
        dsimp [h]
        group
      · intro hx
        refine ⟨h * x * h⁻¹, ⟨x, hx, rfl⟩, by group⟩
    have h2 : mapFlag h⁻¹ V = stdFlag k :=
      eq_stdFlag_of_BPlus_le (mapFlag h⁻¹ V) (by rw [h1])
    calc
      V = mapFlag 1 V := (mapFlag_one V).symm
      _ = mapFlag (h * h⁻¹) V := by rw [mul_inv_cancel]
      _ = mapFlag h (mapFlag h⁻¹ V) := mapFlag_mul h h⁻¹ V
      _ = mapFlag h (stdFlag k) := by rw [h2]
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg, borelOfFlag_mapFlag (g * weylRep k w) (stdFlag k)⟩

lemma weylSign_ne_zero {k : Type} [Field k] (w : WeylSp4) (l : Fin 4) :
    weylSign k w l ≠ 0 := by
  simp only [weylSign]
  split_ifs <;> norm_num

lemma weylRep_single {k : Type} [Field k] (w : WeylSp4) (l : Fin 4) :
    (weylRep k w).1 (Pi.single l 1) = weylSign k w l • Pi.single (w.1 l) 1 := by
  ext m
  change weylSign k w (w.1.symm m) * (Pi.single l (1 : k) : Fin 4 → k) (w.1.symm m) =
    weylSign k w l * (Pi.single (w.1 l) (1 : k) : Fin 4 → k) m
  by_cases hm : m = w.1 l
  · subst hm
    simp
  · have hne : w.1.symm m ≠ l := by
      intro h; exact hm (by rw [← h, Equiv.apply_symm_apply])
    simp [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne hne]

lemma mem_flagLevel_weylRep {k : Type} [Field k] (w : WeylSp4) (j : Fin 5) (x : Fin 4 → k) :
    x ∈ flagLevel (mapFlag (weylRep k w) (stdFlag k)) j ↔
      ∀ m : Fin 4, m ∉ (Finset.univ.filter fun l : Fin 4 => (l : ℕ) < j).image w.1 → x m = 0 := by
  rw [flagLevel_mapFlag]
  constructor
  · rintro ⟨y, hy, rfl⟩ m hm
    rw [SetLike.mem_coe, mem_flagLevel_stdFlag] at hy
    have hge : (j : ℕ) ≤ (w.1.symm m : ℕ) := by
      by_contra hlt
      apply hm
      refine Finset.mem_image.mpr ⟨w.1.symm m, ?_, Equiv.apply_symm_apply w.1 m⟩
      simp [not_le.mp hlt]
    change weylSign k w (w.1.symm m) * y (w.1.symm m) = 0
    rw [hy (w.1.symm m) hge, mul_zero]
  · intro hx
    refine ⟨(weylRep k w).1.symm x, ?_, (weylRep k w).1.apply_symm_apply x⟩
    rw [SetLike.mem_coe, mem_flagLevel_stdFlag]
    intro l hl
    change weylSign k w l * x (w.1 l) = 0
    have hnot : w.1 l ∉ (Finset.univ.filter fun a : Fin 4 => (a : ℕ) < j).image w.1 := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨a, ha, haw⟩
      have hal : a = l := w.1.injective haw
      subst hal
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      omega
    rw [hx (w.1 l) hnot, mul_zero]

def coordSubmodule (k : Type) [Field k] (S : Finset (Fin 4)) : Submodule k (Fin 4 → k) where
  carrier := {x | ∀ m : Fin 4, m ∉ S → x m = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy m hm => by simp [hx m hm, hy m hm]
  smul_mem' := fun c _ hx m hm => by simp [hx m hm]

lemma finrank_coord_submodule (k : Type) [Field k] (S : Finset (Fin 4)) :
    Module.finrank k (coordSubmodule k S) = S.card := by
  let e : coordSubmodule k S ≃ₗ[k] (S → k) :=
    { toFun := fun x m => x.1 m.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun m => if h : m ∈ S then f ⟨m, h⟩ else 0, by
        intro m hm; simp [hm]⟩
      left_inv := fun x => by
        ext m
        by_cases h : m ∈ S
        · simp [h]
        · simp [h, x.2 m h]
      right_inv := fun f => by
        ext ⟨m, hm⟩
        simp [hm] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

lemma flagRelPos_of_exists_mapFlag {k : Type} [Field k] (w : WeylSp4) (V : SympFlag k)
    (hV : ∃ g ∈ BPlus k, V = mapFlag (g * weylRep k w) (stdFlag k)) :
    FlagRelPos k w V := by
  rcases hV with ⟨g, hg, rfl⟩
  intro i j
  have h1 : flagLevel (stdFlag k) i = (flagLevel (stdFlag k) i).map g.1.toLinearMap := by
    have hgb : mapFlag g (stdFlag k) = stdFlag k := hg
    rw [← flagLevel_mapFlag, hgb]
  have h2 : flagLevel (mapFlag (g * weylRep k w) (stdFlag k)) j =
      (flagLevel (mapFlag (weylRep k w) (stdFlag k)) j).map g.1.toLinearMap := by
    rw [mapFlag_mul, flagLevel_mapFlag]
  rw [h1, h2, ← Submodule.map_inf _ g.1.injective, LinearEquiv.finrank_map_eq]
  let S : Finset (Fin 4) :=
    (Finset.univ.filter fun l : Fin 4 => (l : ℕ) < i) ∩
      (Finset.univ.filter fun l : Fin 4 => (l : ℕ) < j).image w.1
  have hsub : flagLevel (stdFlag k) i ⊓ flagLevel (mapFlag (weylRep k w) (stdFlag k)) j =
      coordSubmodule k S := by
    ext x
    simp only [Submodule.mem_inf, mem_flagLevel_stdFlag, mem_flagLevel_weylRep,
      coordSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hxi, hxj⟩ m hm
      simp only [S, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hm
      rcases hm with h1 | h2
      · exact hxi m (not_lt.mp h1)
      · exact hxj m h2
    · intro hx
      refine ⟨fun m hm => hx m ?_, fun m hm => hx m ?_⟩
      · simp only [S, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro hlt; omega
      · simp only [S, Finset.mem_inter, not_and]
        intro _; exact hm
  rw [hsub]
  exact finrank_coord_submodule k S

lemma omega_add_left {k : Type} [Field k] (x y z : Fin 4 → k) :
    omega k (x + y) z = omega k x z + omega k y z := by
  dsimp [omega]; ring

lemma omega_add_right {k : Type} [Field k] (x y z : Fin 4 → k) :
    omega k x (y + z) = omega k x y + omega k x z := by
  dsimp [omega]; ring

lemma omega_smul_left {k : Type} [Field k] (c : k) (x y : Fin 4 → k) :
    omega k (c • x) y = c * omega k x y := by
  dsimp [omega]; ring

lemma omega_smul_right {k : Type} [Field k] (c : k) (x y : Fin 4 → k) :
    omega k x (c • y) = c * omega k x y := by
  dsimp [omega]; ring

lemma omega_sum_left {k : Type} [Field k] {ι : Type} (s : Finset ι) (f : ι → Fin 4 → k) (y : Fin 4 → k) :
    omega k (∑ i ∈ s, f i) y = ∑ i ∈ s, omega k (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [omega]
  | insert a s ha ih => rw [Finset.sum_insert ha, omega_add_left, ih, Finset.sum_insert ha]

lemma omega_sum_right {k : Type} [Field k] {ι : Type} (s : Finset ι) (x : Fin 4 → k) (f : ι → Fin 4 → k) :
    omega k x (∑ i ∈ s, f i) = ∑ i ∈ s, omega k x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [omega]
  | insert a s ha ih => rw [Finset.sum_insert ha, omega_add_right, ih, Finset.sum_insert ha]

lemma omega_symm {k : Type} [Field k] (x y : Fin 4 → k) :
    omega k x y = - omega k y x := by
  dsimp [omega]; ring

lemma exists_upper_vec {k : Type} [Field k] (w : WeylSp4) (V : SympFlag k)
    (hF : FlagRelPos k w V) (a : Fin 4) :
    ∃ x : Fin 4 → k,
      x ∈ flagLevel (stdFlag k) a.succ ∧
      x ∈ flagLevel V (w.1.symm a).succ ∧
      x a = 1 := by
  let l : Fin 4 := w.1.symm a
  have hlt : Module.finrank k (↥(flagLevel (stdFlag k) a.castSucc ⊓ flagLevel V l.succ)) <
      Module.finrank k (↥(flagLevel (stdFlag k) a.succ ⊓ flagLevel V l.succ)) := by
    rw [hF a.castSucc l.succ, hF a.succ l.succ]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a, ?_, ?_⟩
      · simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
          Finset.mem_image]
        refine ⟨Nat.lt_succ_self _, l, Nat.lt_succ_self _, Equiv.apply_symm_apply w.1 a⟩
      · simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_castSucc,
          lt_self_iff_false, false_and, not_false_eq_true]
    · intro m hm
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.coe_castSucc, Fin.val_succ] at hm ⊢
      exact ⟨Nat.lt_succ_of_lt hm.1, hm.2⟩
  have hle : flagLevel (stdFlag k) a.castSucc ⊓ flagLevel V l.succ ≤
      flagLevel (stdFlag k) a.succ ⊓ flagLevel V l.succ :=
    inf_le_inf_right _ (flagLevel_mono (stdFlag k) (Fin.castSucc_le_succ a))
  have hne : flagLevel (stdFlag k) a.castSucc ⊓ flagLevel V l.succ ≠
      flagLevel (stdFlag k) a.succ ⊓ flagLevel V l.succ := by
    intro heq
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hex : ∃ y ∈ flagLevel (stdFlag k) a.succ ⊓ flagLevel V l.succ,
      y ∉ flagLevel (stdFlag k) a.castSucc ⊓ flagLevel V l.succ := by
    by_contra hall
    push_neg at hall
    exact hne (le_antisymm hle hall)
  rcases hex with ⟨y, ⟨hy_std, hy_V⟩, hy_not⟩
  have hya_ne : y a ≠ 0 := by
    intro hya
    apply hy_not
    refine ⟨?_, hy_V⟩
    rw [SetLike.mem_coe, mem_flagLevel_stdFlag] at hy_std ⊢
    intro m hm
    rcases eq_or_lt_of_le hm with heq | hlt'
    · have hma : m = a := Fin.ext heq.symm
      rw [hma, hya]
    · exact hy_std m (Nat.succ_le_of_lt hlt')
  refine ⟨(y a)⁻¹ • y, Submodule.smul_mem _ _ hy_std, Submodule.smul_mem _ _ hy_V, ?_⟩
  simp [hya_ne]

lemma weyl_symm_rev (w : WeylSp4) (a : Fin 4) :
    w.1.symm (Fin.rev a) = Fin.rev (w.1.symm a) := by
  apply w.1.injective
  rw [Equiv.apply_symm_apply, w.2, Equiv.apply_symm_apply]

lemma exists_mapFlag_of_flagRelPos {k : Type} [Field k] (w : WeylSp4) (V : SympFlag k)
    (hF : FlagRelPos k w V) :
    ∃ g ∈ BPlus k, V = mapFlag (g * weylRep k w) (stdFlag k) := by
  let l : Fin 4 → Fin 4 := fun a => w.1.symm a
  have hex : ∀ a : Fin 4, ∃ x : Fin 4 → k,
      x ∈ flagLevel (stdFlag k) a.succ ∧ x ∈ flagLevel V (l a).succ ∧ x a = 1 :=
    fun a => exists_upper_vec w V hF a
  let x : Fin 4 → (Fin 4 → k) := fun a => Classical.choose (hex a)
  have hx_std : ∀ a : Fin 4, x a ∈ flagLevel (stdFlag k) a.succ :=
    fun a => (Classical.choose_spec (hex a)).1
  have hx_V : ∀ a : Fin 4, x a ∈ flagLevel V (l a).succ :=
    fun a => (Classical.choose_spec (hex a)).2.1
  have hx_diag : ∀ a : Fin 4, x a a = 1 :=
    fun a => (Classical.choose_spec (hex a)).2.2
  have hx_upper : ∀ a m : Fin 4, a < m → x a m = 0 := by
    intro a m ham
    have h := (mem_flagLevel_stdFlag a.succ (x a)).mp (hx_std a) m
    exact h (Nat.succ_le_of_lt ham)
  let c1 : k := omega k (x 2) (x 3)
  let c2 : k := omega k (x 1) (x 3)
  let v : Fin 4 → (Fin 4 → k) := fun a =>
    match a with
    | ⟨0, _⟩ => x 0
    | ⟨1, _⟩ => x 1
    | ⟨2, _⟩ => x 2
    | ⟨3, _⟩ => x 3 + c1 • x 1 - c2 • x 2
  have hv_upper : ∀ a m : Fin 4, a < m → v a m = 0 := by
    intro a m ham
    fin_cases a
    · exact hx_upper 0 m ham
    · exact hx_upper 1 m ham
    · exact hx_upper 2 m ham
    · exact absurd ham (not_lt_of_ge (Fin.le_last m))
  have hrev_add : ∀ a : Fin 4, (l a : ℕ) + (l (Fin.rev a) : ℕ) = 3 := by
    intro a
    have h := weyl_symm_rev w a
    change (w.1.symm a : ℕ) + (w.1.symm (Fin.rev a) : ℕ) = 3
    rw [h]
    simp [Fin.val_rev]
    omega
  have hl_inj : Function.Injective l := w.1.symm.injective
  have hv_V : ∀ a : Fin 4, v a ∈ flagLevel V (l a).succ := by
    intro a
    fin_cases a
    · exact hx_V 0
    · exact hx_V 1
    · exact hx_V 2
    · change x 3 + c1 • x 1 - c2 • x 2 ∈ flagLevel V (l 3).succ
      have hterm1 : c1 • x 1 ∈ flagLevel V (l 3).succ := by
        by_cases h13 : l 1 ≤ l 3
        · exact Submodule.smul_mem _ _ (flagLevel_mono V (Fin.succ_le_succ_iff.mpr h13) (hx_V 1))
        · have hc1_zero : c1 = 0 := by
            have h31 : l 3 < l 1 := not_le.mp h13
            have h03 : (l 0 : ℕ) + (l 3 : ℕ) = 3 := by
              simpa [Fin.rev] using hrev_add 0
            have h12 : (l 1 : ℕ) + (l 2 : ℕ) = 3 := by
              simpa [Fin.rev] using hrev_add 1
            have hne10 : l 1 ≠ l 0 := fun h => by have := hl_inj h; simp at this
            have hne13 : l 1 ≠ l 3 := ne_of_gt h31
            have hne23 : l 2 ≠ l 3 := fun h => by have := hl_inj h; simp at this
            by_cases hl3 : l 3 = 0
            · have hx3_v1 : x 3 ∈ V.v1 := by
                have h := hx_V 3
                rw [hl3] at h
                exact h
              have hl2_le : (l 2).succ ≤ 3 := by
                have : (l 2 : ℕ) ≤ 2 := by
                  have hne20 : l 2 ≠ l 0 := fun h => by have := hl_inj h; simp at this
                  omega
                exact Nat.succ_le_of_lt (Nat.lt_succ_of_le this)
              have hx2_v3 : x 2 ∈ V.v3 := flagLevel_mono V hl2_le (hx_V 2)
              have := V.orth13 (x 3) hx3_v1 (x 2) hx2_v3
              show omega k (x 2) (x 3) = 0
              rw [omega_symm, this, neg_zero]
            · have hl2_zero : l 2 = 0 := by
                have hval : (l 2 : ℕ) = 0 := by omega
                exact Fin.ext hval
              have hx2_v1 : x 2 ∈ V.v1 := by
                have h := hx_V 2
                rw [hl2_zero] at h
                exact h
              have hl3_le : (l 3).succ ≤ 3 := by
                have : (l 3 : ℕ) ≤ 2 := by omega
                exact Nat.succ_le_of_lt (Nat.lt_succ_of_le this)
              have hx3_v3 : x 3 ∈ V.v3 := flagLevel_mono V hl3_le (hx_V 3)
              exact V.orth13 (x 2) hx2_v1 (x 3) hx3_v3
          rw [hc1_zero, zero_smul]
          exact Submodule.zero_mem _
      have hterm2 : c2 • x 2 ∈ flagLevel V (l 3).succ := by
        by_cases h23 : l 2 ≤ l 3
        · exact Submodule.smul_mem _ _ (flagLevel_mono V (Fin.succ_le_succ_iff.mpr h23) (hx_V 2))
        · have hc2_zero : c2 = 0 := by
            have h32 : l 3 < l 2 := not_le.mp h23
            have h03 : (l 0 : ℕ) + (l 3 : ℕ) = 3 := by
              simpa [Fin.rev] using hrev_add 0
            have h12 : (l 1 : ℕ) + (l 2 : ℕ) = 3 := by
              simpa [Fin.rev] using hrev_add 1
            have hne20 : l 2 ≠ l 0 := fun h => by have := hl_inj h; simp at this
            have hne10 : l 1 ≠ l 0 := fun h => by have := hl_inj h; simp at this
            by_cases hl3 : l 3 = 0
            · have hx3_v1 : x 3 ∈ V.v1 := by
                have h := hx_V 3
                rw [hl3] at h
                exact h
              have hl1_le : (l 1).succ ≤ 3 := by
                have : (l 1 : ℕ) ≤ 2 := by omega
                exact Nat.succ_le_of_lt (Nat.lt_succ_of_le this)
              have hx1_v3 : x 1 ∈ V.v3 := flagLevel_mono V hl1_le (hx_V 1)
              have := V.orth13 (x 3) hx3_v1 (x 1) hx1_v3
              show omega k (x 1) (x 3) = 0
              rw [omega_symm, this, neg_zero]
            · have hl1_zero : l 1 = 0 := by
                have hval : (l 1 : ℕ) = 0 := by omega
                exact Fin.ext hval
              have hx1_v1 : x 1 ∈ V.v1 := by
                have h := hx_V 1
                rw [hl1_zero] at h
                exact h
              have hl3_le : (l 3).succ ≤ 3 := by
                have : (l 3 : ℕ) ≤ 2 := by omega
                exact Nat.succ_le_of_lt (Nat.lt_succ_of_le this)
              have hx3_v3 : x 3 ∈ V.v3 := flagLevel_mono V hl3_le (hx_V 3)
              exact V.orth13 (x 1) hx1_v1 (x 3) hx3_v3
          rw [hc2_zero, zero_smul]
          exact Submodule.zero_mem _
      exact Submodule.sub_mem _ (Submodule.add_mem _ (hx_V 3) hterm1) hterm2
  have hv_omega : ∀ a b : Fin 4, omega k (v a) (v b) = omega k (Pi.single a 1) (Pi.single b 1) := by
    have h01 : x 0 1 = 0 := hx_upper 0 1 (by decide)
    have h02 : x 0 2 = 0 := hx_upper 0 2 (by decide)
    have h03 : x 0 3 = 0 := hx_upper 0 3 (by decide)
    have h12 : x 1 2 = 0 := hx_upper 1 2 (by decide)
    have h13 : x 1 3 = 0 := hx_upper 1 3 (by decide)
    have h23 : x 2 3 = 0 := hx_upper 2 3 (by decide)
    have h00 : x 0 0 = 1 := hx_diag 0
    have h11 : x 1 1 = 1 := hx_diag 1
    have h22 : x 2 2 = 1 := hx_diag 2
    have h33 : x 3 3 = 1 := hx_diag 3
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [v, c1, c2, omega, h00, h01, h02, h03, h11, h12, h13, h22, h23, h33] <;> ring
  let L : (Fin 4 → k) →ₗ[k] (Fin 4 → k) :=
    { toFun := fun y => ∑ a : Fin 4, y a • v a
      map_add' := fun y z => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hL_single : ∀ a : Fin 4, L (Pi.single a 1) = v a := by
    intro a
    change ∑ b : Fin 4, (Pi.single a (1 : k) : Fin 4 → k) b • v b = v a
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [Pi.single_eq_of_ne hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hL_omega : ∀ y z : Fin 4 → k, omega k (L y) (L z) = omega k y z := by
    intro y z
    have hdecomp : ∀ u : Fin 4 → k, u = ∑ a : Fin 4, u a • Pi.single a (1 : k) := by
      intro u; ext m; simp [Finset.sum_apply, Pi.single_apply]
    change omega k (∑ a : Fin 4, y a • v a) (∑ b : Fin 4, z b • v b) = omega k y z
    rw [omega_sum_left]
    conv_rhs => rw [hdecomp y, hdecomp z, omega_sum_left]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [omega_sum_right, omega_sum_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [omega_smul_left, omega_smul_right, omega_smul_left, omega_smul_right, hv_omega a b]
  have hL_inj : Function.Injective L := by
    intro y z hyz
    have hdiff : L (y - z) = 0 := by rw [map_sub, hyz, sub_self]
    have h0 : ∀ u : Fin 4 → k, omega k (y - z) u = 0 := by
      intro u
      rw [← hL_omega (y - z) u, hdiff]
      simp [omega]
    have e0 := h0 (Pi.single 3 1)
    have e1 := h0 (Pi.single 2 1)
    have e2 := h0 (Pi.single 1 1)
    have e3 := h0 (Pi.single 0 1)
    simp only [omega, Pi.single_apply, Fin.reduceEq, ite_true, ite_false,
      mul_one, mul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_eq_zero,
      Pi.sub_apply] at e0 e1 e2 e3
    ext m
    fin_cases m
    · exact sub_eq_zero.mp e0
    · exact sub_eq_zero.mp e1
    · exact sub_eq_zero.mp e2
    · exact sub_eq_zero.mp e3
  let g : Sp4 k := ⟨LinearEquiv.ofInjectiveEndo L hL_inj, hL_omega⟩
  have hg_mem : g ∈ BPlus k := by
    rw [mem_BPlus_iff]
    intro i j hji
    change L (Pi.single j 1) i = 0
    rw [hL_single]
    exact hv_upper j i hji
  refine ⟨g, hg_mem, ?_⟩
  have hgw_single : ∀ a : Fin 4, (g * weylRep k w).1 (Pi.single a 1) = weylSign k w a • v (w.1 a) := by
    intro a
    change g.1 ((weylRep k w).1 (Pi.single a 1)) = weylSign k w a • v (w.1 a)
    rw [weylRep_single, map_smul]
    change weylSign k w a • L (Pi.single (w.1 a) 1) = weylSign k w a • v (w.1 a)
    rw [hL_single]
  have hgw_mem : ∀ a : Fin 4, (g * weylRep k w).1 (Pi.single a 1) ∈ flagLevel V a.succ := by
    intro a
    rw [hgw_single]
    refine Submodule.smul_mem _ _ ?_
    have h := hv_V (w.1 a)
    have hla : l (w.1 a) = a := Equiv.symm_apply_apply w.1 a
    rw [hla] at h
    exact h
  have hle : ∀ r : Fin 5, flagLevel (mapFlag (g * weylRep k w) (stdFlag k)) r ≤ flagLevel V r := by
    intro r y hy
    rw [flagLevel_mapFlag] at hy
    rcases hy with ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, mem_flagLevel_stdFlag] at hu
    have hdecomp : u = ∑ a : Fin 4, u a • Pi.single a (1 : k) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    change (g * weylRep k w).1 u ∈ flagLevel V r
    rw [hdecomp, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [map_smul]
    by_cases ha : (a : ℕ) < (r : ℕ)
    · exact Submodule.smul_mem _ _ (flagLevel_mono V (Nat.succ_le_of_lt ha) (hgw_mem a))
    · rw [hu a (not_lt.mp ha), zero_smul]
      exact Submodule.zero_mem _
  symm
  apply sympFlag_ext
  · exact Submodule.eq_of_le_of_finrank_eq (hle 1) (by rw [SympFlag.dim1, V.dim1])
  · exact Submodule.eq_of_le_of_finrank_eq (hle 2) (by rw [SympFlag.dim2, V.dim2])
  · exact Submodule.eq_of_le_of_finrank_eq (hle 3) (by rw [SympFlag.dim3, V.dim3])

end OMA.P_mo_449184

theorem OMA.solution : type_of% @OMA.S_mo_449184.main := by
  intro k _
  refine ⟨fun g => OMA.P_mo_449184.mem_BPlus_iff g, fun w V => ?_⟩
  rw [OMA.P_mo_449184.borelRelPos_iff_exists_mapFlag]
  exact ⟨OMA.P_mo_449184.flagRelPos_of_exists_mapFlag w V,
    OMA.P_mo_449184.exists_mapFlag_of_flagRelPos w V⟩
