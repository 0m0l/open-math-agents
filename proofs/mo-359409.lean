import OMAStatements.S_mo_359409

-- Counterexample to mo-359409: pyramid over C(4, 6) in R^5 (7 vertices).
-- Edge graph is K_7 (hence vertex-transitive), but base vertices lie in a 6-vertex facet
-- whereas the apex does not.

namespace OMA.Disproof_mo_359409

private def vCoords : Fin 7 → Fin 5 → ℤ
  | 0 => ![0, 0, 0, 0, 0]
  | 1 => ![1, 0, 0, 0, 0]
  | 2 => ![0, 1, 0, 0, 0]
  | 3 => ![0, 0, 1, 0, 0]
  | 4 => ![0, 0, 0, 1, 0]
  | 5 => ![-1, 1, -1, 1, 0]
  | 6 => ![0, 0, 0, 0, 1]

private noncomputable def v (i : Fin 7) (j : Fin 5) : ℝ := (vCoords i j : ℝ)

private def dotInt (w u : Fin 5 → ℤ) : ℤ := ∑ j : Fin 5, w j * u j

private noncomputable def lin (w : Fin 5 → ℤ) : (Fin 5 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j : Fin 5, (w j : ℝ) * x j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_left_comm]

private lemma lin_v (w : Fin 5 → ℤ) (i : Fin 7) :
    lin w (v i) = (dotInt w (vCoords i) : ℝ) := by
  simp [lin, v, dotInt]

private lemma mem_vertexFaces_of_int (w : Fin 5 → ℤ) (c : ℤ) (s : Set (Fin 7))
    (hle : ∀ i : Fin 7, dotInt w (vCoords i) ≤ c)
    (heq : ∀ i : Fin 7, dotInt w (vCoords i) = c ↔ i ∈ s) :
    s ∈ OMA.S_mo_359409.vertexFaces v := by
  refine ⟨lin w, (c : ℝ), ?_, ?_⟩
  · intro i
    rw [lin_v]
    exact_mod_cast hle i
  · ext i
    simp only [Set.mem_ofPred_eq, lin_v]
    rw [Int.cast_inj]
    exact (heq i).symm

private def vertCert : Fin 7 → (Fin 5 → ℤ) × ℤ
  | 0 => (![-2, -2, -1, -2, -2], 0)
  | 1 => (![1, -2, -2, -2, -2], 1)
  | 2 => (![-2, 2, 1, -2, -2], 2)
  | 3 => (![-2, -2, 1, -2, -2], 1)
  | 4 => (![-2, -2, 1, 2, -2], 2)
  | 5 => (![-2, -2, -2, -1, -2], 1)
  | 6 => (![-2, -2, -2, -2, 1], 1)

private def edgeCert : Fin 7 → Fin 7 → (Fin 5 → ℤ) × ℤ
  | 0, 1 => (![0, -2, -2, -2, -2], 0)
  | 0, 2 => (![-1, 0, -1, -3, -3], 0)
  | 0, 3 => (![-2, -2, 0, -2, -2], 0)
  | 0, 4 => (![-1, -3, -1, 0, -3], 0)
  | 0, 5 => (![-2, -2, -2, -2, -2], 0)
  | 0, 6 => (![-2, -2, -1, -2, 0], 0)
  | 1, 2 => (![1, 1, -2, -2, -2], 1)
  | 1, 3 => (![1, -2, 1, -2, -2], 1)
  | 1, 4 => (![1, -2, -2, 1, -2], 1)
  | 1, 5 => (![1, 0, -2, 0, -2], 1)
  | 1, 6 => (![1, -2, -2, -2, 1], 1)
  | 2, 3 => (![-2, 1, 1, -2, -2], 1)
  | 2, 4 => (![2, 3, 2, 3, -3], 3)
  | 2, 5 => (![-2, 1, 0, -2, -2], 1)
  | 2, 6 => (![-2, 2, 1, -2, 2], 2)
  | 3, 4 => (![-2, -2, 1, 1, -2], 1)
  | 3, 5 => (![-2, 0, 1, 0, -2], 1)
  | 3, 6 => (![-2, -2, 1, -2, 1], 1)
  | 4, 5 => (![-2, -2, 0, 1, -2], 1)
  | 4, 6 => (![-2, -2, 1, 2, 2], 2)
  | 5, 6 => (![-2, -2, -2, -1, 1], 1)
  | _, _ => (![0, 0, 0, 0, 0], 0)

private lemma vertCert_le : ∀ a i : Fin 7,
    dotInt (vertCert a).1 (vCoords i) ≤ (vertCert a).2 := by decide

private lemma vertCert_eq : ∀ a i : Fin 7,
    (dotInt (vertCert a).1 (vCoords i) = (vertCert a).2 ↔ i = a) := by decide

private lemma edgeCert_le : ∀ a b i : Fin 7, a < b →
    dotInt (edgeCert a b).1 (vCoords i) ≤ (edgeCert a b).2 := by decide

private lemma edgeCert_eq : ∀ a b i : Fin 7, a < b →
    (dotInt (edgeCert a b).1 (vCoords i) = (edgeCert a b).2 ↔ i = a ∨ i = b) := by decide

private lemma singleton_mem (a : Fin 7) :
    ({a} : Set (Fin 7)) ∈ OMA.S_mo_359409.vertexFaces v :=
  mem_vertexFaces_of_int (vertCert a).1 (vertCert a).2 {a}
    (vertCert_le a) (fun i => by simpa using vertCert_eq a i)

private lemma pair_mem_of_lt {a b : Fin 7} (hab : a < b) :
    ({a, b} : Set (Fin 7)) ∈ OMA.S_mo_359409.vertexFaces v :=
  mem_vertexFaces_of_int (edgeCert a b).1 (edgeCert a b).2 {a, b}
    (fun i => edgeCert_le a b i hab)
    (fun i => by simpa using edgeCert_eq a b i hab)

private lemma pair_mem {a b : Fin 7} (hab : a ≠ b) :
    ({a, b} : Set (Fin 7)) ∈ OMA.S_mo_359409.vertexFaces v := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact pair_mem_of_lt h
  · exact (hab rfl).elim
  · rw [Set.pair_comm]
    exact pair_mem_of_lt h

private lemma vCoords_injective : ∀ a b : Fin 7, (∀ j : Fin 5, vCoords a j = vCoords b j) → a = b := by
  decide

private lemma v_injective : Function.Injective v := by
  intro a b hab
  apply vCoords_injective a b
  intro j
  have hj := congrFun hab j
  simp only [v, Int.cast_inj] at hj
  exact hj

private lemma v_affineSpan_top : affineSpan ℝ (Set.range v) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let w : Fin 7 → ℝ
    | 0 => 1 - (x 0 + x 1 + x 2 + x 3 + x 4)
    | 1 => x 0
    | 2 => x 1
    | 3 => x 2
    | 4 => x 3
    | 5 => 0
    | 6 => x 4
  have hw : ∑ i : Fin 7, w i = 1 := by
    simp only [Fin.sum_univ_seven, w]
    ring
  have hcomb : Finset.univ.affineCombination ℝ v w = x := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_seven, w]
    fin_cases j <;> simp [v, vCoords]
  rw [← hcomb]
  exact affineCombination_mem_affineSpan hw v

private lemma empty_mem : (∅ : Set (Fin 7)) ∈ OMA.S_mo_359409.vertexFaces v := by
  have h1 : ∀ i : Fin 7, dotInt ![0, 0, 0, 0, 0] (vCoords i) ≤ 1 := by decide
  have h2 : ∀ i : Fin 7, dotInt ![0, 0, 0, 0, 0] (vCoords i) ≠ 1 := by decide
  exact mem_vertexFaces_of_int ![0, 0, 0, 0, 0] 1 ∅ h1 (fun i => by simp [h2 i])

private lemma univ_mem : (Set.univ : Set (Fin 7)) ∈ OMA.S_mo_359409.vertexFaces v := by
  have h1 : ∀ i : Fin 7, dotInt ![0, 0, 0, 0, 0] (vCoords i) ≤ 0 := by decide
  have h2 : ∀ i : Fin 7, dotInt ![0, 0, 0, 0, 0] (vCoords i) = 0 := by decide
  exact mem_vertexFaces_of_int ![0, 0, 0, 0, 0] 0 Set.univ h1 (fun i => by simp [h2 i])

private lemma base_mem : ({i : Fin 7 | i ≠ 6} : Set (Fin 7)) ∈ OMA.S_mo_359409.vertexFaces v := by
  have h1 : ∀ i : Fin 7, dotInt ![0, 0, 0, 0, -1] (vCoords i) ≤ 0 := by decide
  have h2 : ∀ i : Fin 7, dotInt ![0, 0, 0, 0, -1] (vCoords i) = 0 ↔ i ≠ 6 := by decide
  exact mem_vertexFaces_of_int ![0, 0, 0, 0, -1] 0 {i : Fin 7 | i ≠ 6} h1
    (fun i => by simpa [Set.mem_ofPred_eq] using h2 i)

private lemma v_radon : v 0 + v 2 + v 4 = v 1 + v 3 + v 5 := by
  ext j
  fin_cases j <;> simp [v, vCoords]

private lemma fin7_cases_ne_six {m : Fin 7} (hm : m ≠ 6) :
    m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by
  revert m hm
  decide

end OMA.Disproof_mo_359409

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359409.main) := by
  intro hmain
  have hv : ∀ i : Fin 7, ({i} : Set (Fin 7)) ∈ OMA.S_mo_359409.vertexFaces OMA.Disproof_mo_359409.v :=
    OMA.Disproof_mo_359409.singleton_mem
  have hedge : ∀ i j : Fin 7, ∃ e : Equiv.Perm (Fin 7), e i = j ∧
      ∀ a b : Fin 7, a ≠ b →
        (({a, b} : Set (Fin 7)) ∈ OMA.S_mo_359409.vertexFaces OMA.Disproof_mo_359409.v ↔
         ({e a, e b} : Set (Fin 7)) ∈ OMA.S_mo_359409.vertexFaces OMA.Disproof_mo_359409.v) := by
    intro i j
    refine ⟨Equiv.swap i j, Equiv.swap_apply_left i j, ?_⟩
    intro a b hab
    exact iff_of_true (OMA.Disproof_mo_359409.pair_mem hab)
      (OMA.Disproof_mo_359409.pair_mem ((Equiv.swap i j).injective.ne hab))
  obtain ⟨e, he⟩ := hmain 5 7 OMA.Disproof_mo_359409.v
    OMA.Disproof_mo_359409.v_injective OMA.Disproof_mo_359409.v_affineSpan_top hv hedge 0 6
  let P := ↥(OMA.S_mo_359409.vertexFaces OMA.Disproof_mo_359409.v)
  let bot : P := ⟨∅, OMA.Disproof_mo_359409.empty_mem⟩
  let top : P := ⟨Set.univ, OMA.Disproof_mo_359409.univ_mem⟩
  have hle_top : ∀ x : P, x ≤ top := fun x => Set.subset_univ x.val
  have hbot_le : ∀ x : P, bot ≤ x := fun x => Set.empty_subset x.val
  have he_top : e top = top := by
    apply le_antisymm (hle_top _)
    calc top = e (e.symm top) := (e.apply_symm_apply top).symm
      _ ≤ e top := e.monotone (hle_top _)
  have hes_bot : e.symm bot = bot := by
    apply le_antisymm _ (hbot_le _)
    calc e.symm bot ≤ e.symm (e bot) := e.symm.monotone (hbot_le _)
      _ = bot := e.symm_apply_apply bot
  have he_bot : e bot = bot := e.eq_symm_apply.mp hes_bot.symm
  let F : P := ⟨{i : Fin 7 | i ≠ 6}, OMA.Disproof_mo_359409.base_mem⟩
  let G : P := e F
  have hF_lt : F < top := by
    rw [lt_iff_le_and_ne]
    refine ⟨hle_top F, ?_⟩
    intro hEq
    have : (6 : Fin 7) ∈ F.val := by rw [hEq]; trivial
    exact this rfl
  have hG_ne_top : G.val ≠ Set.univ := by
    intro hEq
    have hG_top : G = top := Subtype.ext hEq
    have : F = top := e.injective (hG_top.trans he_top.symm)
    exact hF_lt.ne this
  have h6_mem_G : (6 : Fin 7) ∈ G.val := by
    have h0_le_F : (⟨{0}, hv 0⟩ : P) ≤ F := by
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      decide
    have h6_le_G : (⟨{6}, hv 6⟩ : P) ≤ G := by
      have h_eq : e ⟨{0}, hv 0⟩ = ⟨{6}, hv 6⟩ := Subtype.ext he
      rw [← h_eq]
      exact e.monotone h0_le_F
    exact h6_le_G rfl
  let a : Fin 6 → P := fun i => ⟨{i.castSucc}, hv i.castSucc⟩
  have ha_le_F : ∀ i : Fin 6, a i ≤ F := by
    intro i x hx
    dsimp only [a, F] at hx ⊢
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact (Fin.castSucc_lt_last i).ne
  have hea_ne_bot : ∀ i : Fin 6, (e (a i)).val ≠ ∅ := by
    intro i hEmpty
    have he_a_bot : e (a i) = bot := Subtype.ext hEmpty
    have : e.symm bot = a i := e.symm_apply_eq.mpr he_a_bot.symm
    rw [hes_bot] at this
    have : i.castSucc ∈ (bot : P).val := by rw [this]; rfl
    exact this
  have hex_k : ∀ i : Fin 6, ∃ k : Fin 7, e (a i) = ⟨{k}, hv k⟩ ∧ k ∈ G.val := by
    intro i
    obtain ⟨k, hk⟩ := Set.nonempty_iff_ne_empty.mpr (hea_ne_bot i)
    have hk_le : (⟨{k}, hv k⟩ : P) ≤ e (a i) := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rwa [hx]
    have hsym_le : e.symm ⟨{k}, hv k⟩ ≤ a i := by
      calc e.symm ⟨{k}, hv k⟩ ≤ e.symm (e (a i)) := e.symm.monotone hk_le
        _ = a i := e.symm_apply_apply (a i)
    have hsym_ne : (e.symm ⟨{k}, hv k⟩).val ≠ ∅ := by
      intro hEmpty
      have h1 : e.symm ⟨{k}, hv k⟩ = bot := Subtype.ext hEmpty
      have h2 : (⟨{k}, hv k⟩ : P) = e bot := e.symm_apply_eq.mp h1
      have h3 : (⟨{k}, hv k⟩ : P) = bot := h2.trans he_bot
      have : k ∈ (bot : P).val := by rw [← h3]; rfl
      exact this
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hsym_ne
    have hy_eq : y = i.castSucc := hsym_le hy
    have hsym_eq : e.symm ⟨{k}, hv k⟩ = a i := by
      apply le_antisymm hsym_le
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rwa [hx, ← hy_eq]
    have he_eq : e (a i) = ⟨{k}, hv k⟩ := e.eq_symm_apply.mp hsym_eq.symm
    refine ⟨k, he_eq, ?_⟩
    have h_le_G : e (a i) ≤ G := e.monotone (ha_le_F i)
    exact h_le_G hk
  choose k hk_eq hk_mem using hex_k
  have hk_inj : Function.Injective k := by
    intro i j hij
    have he_ij : e (a i) = e (a j) := by rw [hk_eq i, hk_eq j, hij]
    have ha_ij : a i = a j := e.injective he_ij
    have hmem : i.castSucc ∈ (a j).val := by rw [← ha_ij]; rfl
    exact Fin.castSucc_inj.mp hmem
  have hm_exists : ∃ m : Fin 7, m ∉ G.val := by
    by_contra hAll
    push Not at hAll
    exact hG_ne_top (Set.eq_univ_of_forall hAll)
  obtain ⟨m, hm_not_mem⟩ := hm_exists
  have hm_ne_6 : m ≠ 6 := fun h => hm_not_mem (h ▸ h6_mem_G)
  have hsub : Finset.image k Finset.univ ⊆ Finset.univ.erase m := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    rw [Finset.mem_erase]
    exact ⟨fun h => hm_not_mem (h ▸ hk_mem i), Finset.mem_univ _⟩
  have himg_eq : Finset.image k Finset.univ = Finset.univ.erase m := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective _ hk_inj, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
  have hall_ne_m : ∀ x : Fin 7, x ≠ m → x ∈ G.val := by
    intro x hxm
    have hx_er : x ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hxm, Finset.mem_univ x⟩
    rw [← himg_eq, Finset.mem_image] at hx_er
    obtain ⟨i, _, rfl⟩ := hx_er
    exact hk_mem i
  obtain ⟨L, c, _, hG_eq⟩ := G.property
  have hL_eq : ∀ x : Fin 7, x ≠ m → L (OMA.Disproof_mo_359409.v x) = c := by
    intro x hxm
    have hxG : x ∈ G.val := hall_ne_m x hxm
    rw [hG_eq] at hxG
    exact hxG
  have hrad := congrArg L OMA.Disproof_mo_359409.v_radon
  simp only [map_add] at hrad
  have hm_mem : m ∈ G.val := by
    rw [hG_eq]
    change L (OMA.Disproof_mo_359409.v m) = c
    rcases OMA.Disproof_mo_359409.fin7_cases_ne_six hm_ne_6 with
      rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := hL_eq 1 (by decide)
      have h2 := hL_eq 2 (by decide)
      have h3 := hL_eq 3 (by decide)
      have h4 := hL_eq 4 (by decide)
      have h5 := hL_eq 5 (by decide)
      linarith
    · have h0 := hL_eq 0 (by decide)
      have h2 := hL_eq 2 (by decide)
      have h3 := hL_eq 3 (by decide)
      have h4 := hL_eq 4 (by decide)
      have h5 := hL_eq 5 (by decide)
      linarith
    · have h0 := hL_eq 0 (by decide)
      have h1 := hL_eq 1 (by decide)
      have h3 := hL_eq 3 (by decide)
      have h4 := hL_eq 4 (by decide)
      have h5 := hL_eq 5 (by decide)
      linarith
    · have h0 := hL_eq 0 (by decide)
      have h1 := hL_eq 1 (by decide)
      have h2 := hL_eq 2 (by decide)
      have h4 := hL_eq 4 (by decide)
      have h5 := hL_eq 5 (by decide)
      linarith
    · have h0 := hL_eq 0 (by decide)
      have h1 := hL_eq 1 (by decide)
      have h2 := hL_eq 2 (by decide)
      have h3 := hL_eq 3 (by decide)
      have h5 := hL_eq 5 (by decide)
      linarith
    · have h0 := hL_eq 0 (by decide)
      have h1 := hL_eq 1 (by decide)
      have h2 := hL_eq 2 (by decide)
      have h3 := hL_eq 3 (by decide)
      have h4 := hL_eq 4 (by decide)
      linarith
  exact hm_not_mem hm_mem
