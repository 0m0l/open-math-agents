import OMAStatements.S_mo_363869

namespace OMA.S_mo_363869

private def A0 : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1, 0, 0, 1;
     0, 1, 0, 1;
     0, 0, 1, 1]

private noncomputable def decode0 (y : Fin 3 → ℝ) : Fin 4 → Fin 2 := by
  classical
  exact if y 1 = 0 ∨ y 0 = y 2 then ![0, 0, 1, 1] else ![0, 1, 0, 1]

private lemma support_ncard_eq_two {x : Fin 4 → ℝ} (hx : ExactlySparse 2 x) :
    ∃ i j : Fin 4, i < j ∧ x i ≠ 0 ∧ x j ≠ 0 ∧ ∀ k : Fin 4, k ≠ i → k ≠ j → x k = 0 := by
  unfold ExactlySparse at hx
  have hfin : (Function.support x).Finite := Set.toFinite _
  have hcard : hfin.toFinset.card = 2 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hx
  rw [Finset.card_eq_two] at hcard
  rcases hcard with ⟨a, b, hab, hset⟩
  have hmem : ∀ k : Fin 4, x k ≠ 0 ↔ k = a ∨ k = b := by
    intro k
    have : k ∈ hfin.toFinset ↔ k = a ∨ k = b := by rw [hset]; simp
    simpa [Set.Finite.mem_toFinset, Function.mem_support] using this
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨a, b, hlt, (hmem a).mpr (Or.inl rfl), (hmem b).mpr (Or.inr rfl), ?_⟩
    intro k hka hkb
    by_contra hxk
    rcases (hmem k).mp hxk with rfl | rfl <;> contradiction
  · refine ⟨b, a, hgt, (hmem b).mpr (Or.inr rfl), (hmem a).mpr (Or.inl rfl), ?_⟩
    intro k hkb hka
    by_contra hxk
    rcases (hmem k).mp hxk with rfl | rfl <;> contradiction

private lemma allowsPartition_A0 : AllowsPartition 2 A0 := by
  refine ⟨decode0, ?_⟩
  intro x hx
  obtain ⟨i, j, hij, hxi, hxj, hzero⟩ := support_ncard_eq_two hx
  have hmul : A0.mulVec x = ![x 0 + x 3, x 1 + x 3, x 2 + x 3] := by
    ext k
    fin_cases k <;> simp [A0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hcases :
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
    fin_cases i <;> fin_cases j <;> simp_all
  have hsep : ∀ c : Fin 2, (∃ k ∈ ({i, j} : Finset (Fin 4)), decode0 (A0.mulVec x) k = c) →
      decode0 (A0.mulVec x) i ≠ decode0 (A0.mulVec x) j →
      ∃! k : Fin 4, x k ≠ 0 ∧ decode0 (A0.mulVec x) k = c := by
    intro c _ hne
    have hcases_c : decode0 (A0.mulVec x) i = c ∨ decode0 (A0.mulVec x) j = c := by
      have hi := decode0 (A0.mulVec x) i
      have hj := decode0 (A0.mulVec x) j
      fin_cases c <;> fin_cases hi <;> fin_cases hj <;> simp_all
    rcases hcases_c with hic | hjc
    · refine ⟨i, ⟨hxi, hic⟩, ?_⟩
      rintro k ⟨hxk, hkc⟩
      by_contra hki
      have hkj : k = j := by
        by_contra hkj
        exact hxk (hzero k hki hkj)
      rw [hkj] at hkc
      exact hne (hic.trans hkc.symm)
    · refine ⟨j, ⟨hxj, hjc⟩, ?_⟩
      rintro k ⟨hxk, hkc⟩
      by_contra hkj
      have hki : k = i := by
        by_contra hki
        exact hxk (hzero k hki hkj)
      rw [hki] at hkc
      exact hne (hkc.trans hjc.symm)
  have hne_col : decode0 (A0.mulVec x) i ≠ decode0 (A0.mulVec x) j := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hx2 : x 2 = 0 := hzero 2 (by decide) (by decide)
      have hx3 : x 3 = 0 := hzero 3 (by decide) (by decide)
      have hcond : ¬ ((A0.mulVec x) 1 = 0 ∨ (A0.mulVec x) 0 = (A0.mulVec x) 2) := by
        rw [hmul]; simp [hx2, hx3, hxi, hxj]
      simp [decode0, hcond]
    · have hx1 : x 1 = 0 := hzero 1 (by decide) (by decide)
      have hx3 : x 3 = 0 := hzero 3 (by decide) (by decide)
      have hcond : (A0.mulVec x) 1 = 0 ∨ (A0.mulVec x) 0 = (A0.mulVec x) 2 := by
        left; rw [hmul]; simp [hx1, hx3]
      simp [decode0, hcond]
    · have hx1 : x 1 = 0 := hzero 1 (by decide) (by decide)
      have hx2 : x 2 = 0 := hzero 2 (by decide) (by decide)
      have hcond : ¬ ((A0.mulVec x) 1 = 0 ∨ (A0.mulVec x) 0 = (A0.mulVec x) 2) := by
        rw [hmul]; simp [hx1, hx2, hxi, hxj]
      simp [decode0, hcond]
    · have hx0 : x 0 = 0 := hzero 0 (by decide) (by decide)
      have hx3 : x 3 = 0 := hzero 3 (by decide) (by decide)
      have hcond : ¬ ((A0.mulVec x) 1 = 0 ∨ (A0.mulVec x) 0 = (A0.mulVec x) 2) := by
        rw [hmul]; simp [hx0, hx3, hxi, hxj.symm]
      simp [decode0, hcond]
    · have hx0 : x 0 = 0 := hzero 0 (by decide) (by decide)
      have hx2 : x 2 = 0 := hzero 2 (by decide) (by decide)
      have hcond : (A0.mulVec x) 1 = 0 ∨ (A0.mulVec x) 0 = (A0.mulVec x) 2 := by
        right; rw [hmul]; simp [hx0, hx2]
      simp [decode0, hcond]
    · have hx0 : x 0 = 0 := hzero 0 (by decide) (by decide)
      have hx1 : x 1 = 0 := hzero 1 (by decide) (by decide)
      have hcond : ¬ ((A0.mulVec x) 1 = 0 ∨ (A0.mulVec x) 0 = (A0.mulVec x) 2) := by
        rw [hmul]; simp [hx0, hx1, hxi, hxj]
      simp [decode0, hcond]
  intro c
  apply hsep c _ hne_col
  by_cases hc : decode0 (A0.mulVec x) i = c
  · exact ⟨i, by simp, hc⟩
  · refine ⟨j, by simp, ?_⟩
    revert hc hne_col
    generalize decode0 (A0.mulVec x) i = a
    generalize decode0 (A0.mulVec x) j = b
    intro hc hne_col
    fin_cases c <;> fin_cases a <;> fin_cases b <;> simp_all

private lemma exactlySparse_two_iff (x : Fin 4 → ℝ) (i j : Fin 4) (hij : i ≠ j)
    (hi : x i ≠ 0) (hj : x j ≠ 0) (h0 : ∀ k, k ≠ i → k ≠ j → x k = 0) :
    ExactlySparse 2 x := by
  unfold ExactlySparse
  have hsupp : Function.support x = ({i, j} : Set (Fin 4)) := by
    ext k
    simp only [Function.mem_support, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hxk
      by_contra h
      push Not at h
      exact hxk (h0 k h.1 h.2)
    · rintro (rfl | rfl)
      · exact hi
      · exact hj
  rw [hsupp, Set.ncard_pair hij]

private lemma split_nonzero_vec (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    ∃ x y : Fin 4 → ℝ, ExactlySparse 2 x ∧ ExactlySparse 2 y ∧ x ≠ y ∧ x - y = v := by
  have hfin : (Function.support v).Finite := Set.toFinite _
  let S : Finset (Fin 4) := hfin.toFinset
  have hSpos : 1 ≤ S.card := by
    rw [Finset.one_le_card]
    have : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    rcases this with ⟨i, hi⟩
    exact ⟨i, by simpa [S, Set.Finite.mem_toFinset, Function.mem_support] using hi⟩
  have hSle : S.card ≤ 4 := by
    simpa using Finset.card_le_univ S
  have hmemS : ∀ i : Fin 4, i ∈ S ↔ v i ≠ 0 := fun i => by
    simp [S, Set.Finite.mem_toFinset, Function.mem_support]
  have hcases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · rw [Finset.card_eq_one] at h1
    rcases h1 with ⟨a, ha⟩
    have hva : v a ≠ 0 := (hmemS a).mp (by rw [ha]; simp)
    have hv0 : ∀ k, k ≠ a → v k = 0 := fun k hk => by
      by_contra hvk
      have hkS : k ∈ S := (hmemS k).mpr hvk
      rw [ha, Finset.mem_singleton] at hkS
      exact hk hkS
    obtain ⟨b, hba⟩ : ∃ b : Fin 4, b ≠ a := by
      fin_cases a
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    let x : Fin 4 → ℝ := fun k => if k = a then 2 * v a else if k = b then 1 else 0
    let y : Fin 4 → ℝ := fun k => if k = a then v a else if k = b then 1 else 0
    refine ⟨x, y, ?_, ?_, ?_, ?_⟩
    · refine exactlySparse_two_iff x a b hba.symm (by simp [x, hva]) (by simp [x, hba]) ?_
      intro k hka hkb; simp [x, hka, hkb]
    · refine exactlySparse_two_iff y a b hba.symm (by simp [y, hva]) (by simp [y, hba]) ?_
      intro k hka hkb; simp [y, hka, hkb]
    · intro hxy
      have h0 := congrFun hxy a
      simp [x, y] at h0
      apply hva; linarith
    · ext k
      by_cases hka : k = a
      · subst hka; simp [x, y]; ring
      · by_cases hkb : k = b
        · subst hkb; simp [x, y, hka, hv0 k hka]
        · simp [x, y, hka, hkb, hv0 k hka]
  · rw [Finset.card_eq_two] at h2
    rcases h2 with ⟨a, b, hab, hS⟩
    have hva : v a ≠ 0 := (hmemS a).mp (by rw [hS]; simp)
    have hvb : v b ≠ 0 := (hmemS b).mp (by rw [hS]; simp)
    have hv0 : ∀ k, k ≠ a → k ≠ b → v k = 0 := fun k hka hkb => by
      by_contra hvk
      have hkS : k ∈ S := (hmemS k).mpr hvk
      rw [hS] at hkS; simp [hka, hkb] at hkS
    let x : Fin 4 → ℝ := fun k => 2 * v k
    let y : Fin 4 → ℝ := v
    refine ⟨x, y, ?_, ?_, ?_, ?_⟩
    · refine exactlySparse_two_iff x a b hab (by simp [x, hva]) (by simp [x, hvb]) ?_
      intro k hka hkb; simp [x, hv0 k hka hkb]
    · exact exactlySparse_two_iff y a b hab hva hvb hv0
    · intro hxy
      have h0 := congrFun hxy a
      simp [x, y] at h0
      apply hva; linarith
    · ext k; simp [x, y]; ring
  · rw [Finset.card_eq_three] at h3
    rcases h3 with ⟨a, b, c, hab, hac, hbc, hS⟩
    have hva : v a ≠ 0 := (hmemS a).mp (by rw [hS]; simp)
    have hvb : v b ≠ 0 := (hmemS b).mp (by rw [hS]; simp)
    have hvc : v c ≠ 0 := (hmemS c).mp (by rw [hS]; simp)
    have hv0 : ∀ k, k ≠ a → k ≠ b → k ≠ c → v k = 0 := fun k hka hkb hkc => by
      by_contra hvk
      have hkS : k ∈ S := (hmemS k).mpr hvk
      rw [hS] at hkS; simp [hka, hkb, hkc] at hkS
    let x : Fin 4 → ℝ := fun k => if k = a then v a else if k = b then 2 * v b else 0
    let y : Fin 4 → ℝ := fun k => if k = b then v b else if k = c then -v c else 0
    refine ⟨x, y, ?_, ?_, ?_, ?_⟩
    · refine exactlySparse_two_iff x a b hab (by simp [x, hva]) (by simp [x, hab.symm, hvb]) ?_
      intro k hka hkb; simp [x, hka, hkb]
    · refine exactlySparse_two_iff y b c hbc (by simp [y, hvb]) (by simp [y, hbc.symm, hvc]) ?_
      intro k hkb hkc; simp [y, hkb, hkc]
    · intro hxy
      have := congrFun hxy a
      simp [x, y, hab, hac] at this
      exact hva this
    · ext k
      by_cases hka : k = a
      · subst hka; simp [x, y, hab, hac]
      · by_cases hkb : k = b
        · subst hkb; simp [x, y, hka]; ring
        · by_cases hkc : k = c
          · subst hkc; simp [x, y, hka, hkb]
          · simp [x, y, hka, hkb, hkc, hv0 k hka hkb hkc]
  · have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h4)
    have hvall : ∀ k : Fin 4, v k ≠ 0 := fun k => (hmemS k).mp (by rw [hSu]; simp)
    let x : Fin 4 → ℝ := fun k => if k = 0 ∨ k = 1 then v k else 0
    let y : Fin 4 → ℝ := fun k => if k = 2 ∨ k = 3 then -v k else 0
    refine ⟨x, y, ?_, ?_, ?_, ?_⟩
    · refine exactlySparse_two_iff x 0 1 (by decide) (by simp [x, hvall 0]) (by simp [x, hvall 1]) ?_
      intro k h0 h1; fin_cases k <;> simp_all [x]
    · refine exactlySparse_two_iff y 2 3 (by decide) (by simp [y, hvall 2]) (by simp [y, hvall 3]) ?_
      intro k h2 h3; fin_cases k <;> simp_all [y]
    · intro hxy
      have := congrFun hxy 0
      simp [x, y] at this
      exact hvall 0 this
    · ext k
      fin_cases k <;> simp [x, y]

private lemma not_allowsRecovery (r : ℕ) (hr : r ≤ 3) (B : Matrix (Fin r) (Fin 4) ℝ) :
    ¬ AllowsRecovery 2 B := by
  intro hrec
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin r → ℝ) := Matrix.mulVecLin B
  have hlt : Module.finrank ℝ (Fin r → ℝ) < Module.finrank ℝ (Fin 4 → ℝ) := by
    simp only [Module.finrank_fin_fun]
    omega
  have hnotinj : ¬ Function.Injective L := fun hinj =>
    not_le_of_gt hlt (LinearMap.finrank_le_finrank_of_injective hinj)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨v, hvker, hvne⟩
  obtain ⟨x, y, hx, hy, hxy, hsub⟩ := split_nonzero_vec v hvne
  have heq : B.mulVec x = B.mulVec y := by
    have hL : L (x - y) = 0 := by
      rw [hsub]
      exact LinearMap.mem_ker.mp hvker
    rw [map_sub, sub_eq_zero] at hL
    simpa [L] using hL
  exact hxy (hrec hx hy heq)

end OMA.S_mo_363869

theorem OMA.solution : type_of% @OMA.S_mo_363869.main :=
  ⟨2, 4, 3, by omega, by omega, by omega,
    ⟨OMA.S_mo_363869.A0, OMA.S_mo_363869.allowsPartition_A0⟩,
    OMA.S_mo_363869.not_allowsRecovery⟩
