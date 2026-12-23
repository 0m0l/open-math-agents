import OMAStatements.S_mo_333084

open Finset

private lemma zmod2_eq_one_of_ne_zero (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma zmod2_vec_eq_of_add_eq_zero {r : ℕ} (a b : Fin r → ZMod 2) (h : a + b = 0) :
    b = a := by
  ext j
  have hj := congr_fun h j
  simp only [Pi.add_apply, Pi.zero_apply] at hj
  have ha : a j = 0 ∨ a j = 1 := by
    generalize a j = x
    fin_cases x
    · left; rfl
    · right; rfl
  have hb : b j = 0 ∨ b j = 1 := by
    generalize b j = y
    fin_cases y
    · left; rfl
    · right; rfl
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all

private lemma exists_parity_columns (n r d : ℕ) (hd : 1 ≤ d)
    (hbound : (∑ i ∈ Finset.range (d - 1), Nat.choose (n - 1) i) < 2 ^ r) :
    ∀ m ≤ n, ∃ h : Fin m → (Fin r → ZMod 2),
      ∀ v : Fin m → ZMod 2, v ≠ 0 →
        (Finset.univ.filter (fun i => v i ≠ 0)).card < d →
        (∑ i : Fin m, v i • h i) ≠ 0 := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨Fin.elim0, ?_⟩
    intro v hv _
    exact absurd (Subsingleton.elim v 0) hv
  | succ m ih =>
    intro hm
    rcases ih (Nat.le_of_succ_le hm) with ⟨h, hh⟩
    let S : Finset (Finset (Fin m)) :=
      (Finset.range (d - 1)).biUnion (fun i => Finset.powersetCard i (Finset.univ : Finset (Fin m)))
    let B : Finset (Fin r → ZMod 2) := S.image (fun s => ∑ i ∈ s, h i)
    have hB_card : B.card < Fintype.card (Fin r → ZMod 2) := by
      calc B.card ≤ S.card := Finset.card_image_le
        _ ≤ ∑ i ∈ Finset.range (d - 1),
              (Finset.powersetCard i (Finset.univ : Finset (Fin m))).card := Finset.card_biUnion_le
        _ = ∑ i ∈ Finset.range (d - 1), Nat.choose m i := by
              congr 1; ext i; simp [Finset.card_powersetCard]
        _ ≤ ∑ i ∈ Finset.range (d - 1), Nat.choose (n - 1) i := by
              apply Finset.sum_le_sum
              intro i _
              exact Nat.choose_le_choose i (by omega)
        _ < 2 ^ r := hbound
        _ = Fintype.card (Fin r → ZMod 2) := by
              simp [Fintype.card_pi, ZMod.card]
    have hex : ∃ w : Fin r → ZMod 2, w ∉ B := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin r → ZMod 2)) ⊆ B := fun w _ => hall w
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ] at hle
      omega
    rcases hex with ⟨w, hw⟩
    refine ⟨Fin.snoc h w, ?_⟩
    intro v hv hcard hsum
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
    by_cases hlast : v (Fin.last m) = 0
    · rw [hlast, zero_smul, add_zero] at hsum
      let v' : Fin m → ZMod 2 := fun i => v i.castSucc
      have hv' : v' ≠ 0 := by
        intro h0
        apply hv
        ext i
        refine Fin.lastCases ?_ ?_ i
        · exact hlast
        · intro j
          exact congr_fun h0 j
      have hcard' : (Finset.univ.filter (fun i : Fin m => v' i ≠ 0)).card < d := by
        have hle : (Finset.univ.filter (fun i : Fin m => v' i ≠ 0)).card ≤
            (Finset.univ.filter (fun i : Fin (m + 1) => v i ≠ 0)).card := by
          let f : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
          rw [← Finset.card_map f]
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_map] at hx
          rcases hx with ⟨j, hj, rfl⟩
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, hj.2⟩
        omega
      exact hh v' hv' hcard' hsum
    · have hlast1 : v (Fin.last m) = 1 := zmod2_eq_one_of_ne_zero _ hlast
      rw [hlast1, one_smul] at hsum
      let s : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => v i.castSucc ≠ 0)
      have hs_sum : (∑ i : Fin m, v i.castSucc • h i) = ∑ i ∈ s, h i := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
          (fun i : Fin m => v i.castSucc ≠ 0)]
        have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin m => v i.castSucc ≠ 0),
            v i.castSucc • h i) = ∑ i ∈ s, h i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_filter] at hi
          rw [zmod2_eq_one_of_ne_zero _ hi.2, one_smul]
        have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ v i.castSucc ≠ 0),
            v i.castSucc • h i) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [Finset.mem_filter] at hi
          push Not at hi
          rw [hi.2, zero_smul]
        rw [h1, h2, add_zero]
      rw [hs_sum] at hsum
      have hw_eq : w = ∑ i ∈ s, h i := zmod2_vec_eq_of_add_eq_zero _ _ hsum
      have hs_card : s.card < d - 1 := by
        let f : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
        have hsub : insert (Fin.last m) (s.map f) ⊆
            Finset.univ.filter (fun i : Fin (m + 1) => v i ≠ 0) := by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_map] at hx
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hx with rfl | ⟨j, hj, rfl⟩
          · exact hlast
          · rw [Finset.mem_filter] at hj
            exact hj.2
        have hnotmem : Fin.last m ∉ s.map f := by
          intro hm'
          rw [Finset.mem_map] at hm'
          rcases hm' with ⟨j, _, hj⟩
          exact Fin.castSucc_ne_last j hj
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map] at hle
        omega
      have hs_mem : s ∈ S := by
        rw [Finset.mem_biUnion]
        refine ⟨s.card, Finset.mem_range.mpr hs_card, ?_⟩
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ s, rfl⟩
      exact hw (Finset.mem_image.mpr ⟨s, hs_mem, hw_eq.symm⟩)

theorem OMA.solution : type_of% @OMA.S_mo_333084.main := by
  intro n k d hd hkn hbound
  rcases exists_parity_columns n (n - k) d hd hbound n (le_refl n) with ⟨h, hh⟩
  let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - k) → ZMod 2) :=
    { toFun := fun v => ∑ i : Fin n, v i • h i
      map_add' := fun u v => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp [mul_smul, Finset.smul_sum] }
  refine ⟨LinearMap.ker L, ?_, ?_⟩
  · have hrank := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by
      simp
    have hcod : Module.finrank (ZMod 2) (LinearMap.range L) ≤ n - k := by
      calc Module.finrank (ZMod 2) (LinearMap.range L)
          ≤ Module.finrank (ZMod 2) (Fin (n - k) → ZMod 2) := Submodule.finrank_le _
        _ = n - k := by simp
    rw [hdom] at hrank
    omega
  · intro v hv hv0
    by_contra hlt
    push Not at hlt
    exact hh v hv0 hlt hv
