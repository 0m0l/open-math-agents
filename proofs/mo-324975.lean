import OMAStatements.S_mo_324975
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_324975_pf

open OMA.S_mo_324975 Finset

theorem prod_unit_sub_one {ι : Type*} (s : Finset ι) (z : ι → ℂ) (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    ‖(∏ i ∈ s, z i) - 1‖ ≤ ∑ i ∈ s, ‖z i - 1‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have h1 : ‖z a‖ = 1 := hz a (mem_insert_self a s)
    have ih' := ih (fun i hi => hz i (mem_insert_of_mem hi))
    calc ‖z a * ∏ i ∈ s, z i - 1‖ = ‖z a * ((∏ i ∈ s, z i) - 1) + (z a - 1)‖ := by ring_nf
      _ ≤ ‖z a * ((∏ i ∈ s, z i) - 1)‖ + ‖z a - 1‖ := norm_add_le _ _
      _ = ‖(∏ i ∈ s, z i) - 1‖ + ‖z a - 1‖ := by rw [norm_mul, h1, one_mul]
      _ ≤ _ := by linarith

theorem norm_weight {w d : ℕ} (t : Fin d → ℂ) (ht : ∀ i, ‖t i‖ = 1) (T : Filling w d) :
    ‖weight t T‖ = 1 := by
  unfold weight
  rw [norm_prod]
  refine prod_eq_one fun c _ => ?_
  rw [norm_prod]
  exact prod_eq_one fun x _ => ht x

theorem mem_tabs {w d : ℕ} (h : Fin w → ℕ) (T : Filling w d) : T ∈ tabs d h ↔ Valid h T := by
  unfold tabs; simp

theorem part1 {w d : ℕ} (h : Fin w → ℕ) (t : Fin d → ℂ) (ht : ∀ i, ‖t i‖ = 1) :
    ‖schur h t‖ ≤ ((tabs d h).card : ℝ) := by
  unfold schur
  refine (norm_sum_le _ _).trans ?_
  simp [norm_weight t ht]


theorem re_bound (W : ℂ) (hW : ‖W‖ = 1) (r : ℝ) (hr : ‖W - 1‖ ≤ r) : 1 - r ^ 2 / 2 ≤ W.re := by
  have h1 : ‖W‖ ^ 2 = W.re ^ 2 + W.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : ‖W - 1‖ ^ 2 = (W.re - 1) ^ 2 + W.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h3 : ‖W - 1‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
  rw [hW] at h1
  nlinarith

theorem part2 {w d : ℕ} (h : Fin w → ℕ) (t : Fin d → ℂ) (ht : ∀ i, ‖t i‖ = 1) (u : ℝ)
    (hu : ∀ i j, ‖t i - t j‖ < u) :
    ((tabs d h).card : ℝ) * (1 - ((∑ c, (h c : ℝ)) * u) ^ 2 / 2) ≤ ‖schur h t‖ := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have hw : ∀ T : Filling w 0, weight t T = 1 := fun T => by
      unfold weight
      refine prod_eq_one fun c _ => ?_
      have : T c = ∅ := Finset.eq_empty_of_forall_notMem (fun x => x.elim0)
      rw [this, prod_empty]
    have hs : schur h t = ((tabs 0 h).card : ℂ) := by
      unfold schur; simp [hw]
    rw [hs, Complex.norm_natCast]
    have : 0 ≤ ((∑ c, (h c : ℝ)) * u) ^ 2 / 2 := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) (tabs 0 h).card]
  set t0 := t ⟨0, hd⟩
  have ht0 : ‖t0‖ = 1 := ht _
  have ht0' : t0 ≠ 0 := by intro h0; rw [h0, norm_zero] at ht0; exact zero_ne_one ht0
  set N := ∑ c, h c
  let W : Filling w d → ℂ := fun T => ∏ c, ∏ x ∈ T c, (t x / t0)
  have hdec : ∀ T ∈ tabs d h, weight t T = t0 ^ N * W T := by
    intro T hT
    have hv := ((mem_tabs h T).1 hT).1
    unfold weight
    have : ∀ c, ∏ x ∈ T c, t x = t0 ^ h c * ∏ x ∈ T c, (t x / t0) := by
      intro c
      rw [← hv c, ← prod_const, ← prod_mul_distrib]
      refine prod_congr rfl fun x _ => ?_
      field_simp
    simp_rw [this]
    rw [prod_mul_distrib, prod_pow_eq_pow_sum]
  have hWn : ∀ T, ‖W T‖ = 1 := by
    intro T
    simp only [W, norm_prod, norm_div, ht, ht0, div_one]
    simp
  have hWb : ∀ T ∈ tabs d h, ‖W T - 1‖ ≤ (∑ c, (h c : ℝ)) * u := by
    intro T hT
    have hv := ((mem_tabs h T).1 hT).1
    have hz : ∀ (c : Fin w) (x : Fin d), ‖t x / t0‖ = 1 := fun c x => by rw [norm_div, ht, ht0, div_one]
    calc ‖W T - 1‖ ≤ ∑ c, ‖(∏ x ∈ T c, (t x / t0)) - 1‖ := by
          refine prod_unit_sub_one _ _ fun c _ => ?_
          rw [norm_prod]; exact prod_eq_one fun x _ => hz c x
      _ ≤ ∑ c, ∑ x ∈ T c, ‖t x / t0 - 1‖ :=
          sum_le_sum fun c _ => prod_unit_sub_one _ _ fun x _ => hz c x
      _ ≤ ∑ c, ∑ x ∈ T c, u := by
          refine sum_le_sum fun c _ => sum_le_sum fun x _ => ?_
          have : t x / t0 - 1 = (t x - t0) / t0 := by field_simp
          rw [this, norm_div, ht0, div_one]
          exact (hu x _).le
      _ = (∑ c, (h c : ℝ)) * u := by
          simp only [sum_const, nsmul_eq_mul, hv, sum_mul]
  have hs : schur h t = t0 ^ N * ∑ T ∈ tabs d h, W T := by
    unfold schur
    rw [mul_sum]
    exact sum_congr rfl hdec
  rw [hs, norm_mul, norm_pow, ht0, one_pow, one_mul]
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  have := sum_le_sum fun T hT => re_bound (W T) (hWn T) _ (hWb T hT)
  rw [sum_const, nsmul_eq_mul] at this
  linarith


/-- Initial segment column. -/
def seg (d m : ℕ) : Finset (Fin d) := univ.filter (fun x : Fin d => x.val < m)

theorem card_seg {d m : ℕ} (hm : m ≤ d) : (seg d m).card = m := by
  unfold seg; rw [Fin.card_filter_val_lt]; omega

theorem below_seg {d m : ℕ} (hm : m ≤ d) (k : ℕ) : below (seg d m) k = min m k := by
  unfold below seg
  rw [filter_filter]
  have : (univ.filter fun x : Fin d => x.val < m ∧ x.val < k) =
      univ.filter fun x : Fin d => x.val < min m k := by
    ext x; simp
  rw [this, Fin.card_filter_val_lt]; omega

theorem below_le_k {d : ℕ} (X : Finset (Fin d)) (k : ℕ) : below X k ≤ k := by
  unfold below
  calc (X.filter fun x => x.val < k).card ≤ (univ.filter fun x : Fin d => x.val < k).card :=
        card_le_card (filter_subset_filter _ (subset_univ _))
    _ = min d k := Fin.card_filter_val_lt
    _ ≤ k := min_le_right _ _

theorem below_le_card {d : ℕ} (X : Finset (Fin d)) (k : ℕ) : below X k ≤ X.card :=
  card_le_card (filter_subset _ _)

theorem valid_mk {w d : ℕ} (h : Fin w → ℕ) (hanti : Antitone h) (hd : ∀ c, h c ≤ d)
    (cs : Fin w) (hlast : ∀ e, cs < e → h e = 0) (X : Finset (Fin d)) (hX : X.card = h cs) :
    Valid h (fun c => if c = cs then X else seg d (h c)) := by
  constructor
  · intro c
    by_cases hc : c = cs
    · subst hc; simp [hX]
    · simp [hc, card_seg (hd c)]
  · intro c e hce k
    by_cases he : e = cs
    · subst he
      have hc : c ≠ e := ne_of_lt hce
      simp only [if_neg hc, if_true]
      rw [below_seg (hd c)]
      have h1 := below_le_card X k
      have h2 := below_le_k X k
      have h3 : h e ≤ h c := hanti hce.le
      omega
    · by_cases hc : c = cs
      · subst hc
        have h0 := hlast e hce
        simp only [if_neg he, h0]
        rw [below_seg (Nat.zero_le d)]; simp
      · simp only [if_neg he, if_neg hc]
        rw [below_seg (hd c), below_seg (hd e)]
        have h3 : h e ≤ h c := hanti hce.le
        omega

theorem part3 {w d : ℕ} (h : Fin w → ℕ) (hanti : Antitone h) (t : Fin d → ℂ)
    (ht : ∀ i, ‖t i‖ = 1) (u : ℝ) (hu0 : 0 ≤ u) (hd : ∀ c, h c ≤ d)
    (hc0 : ∃ c, 0 < h c ∧ h c < d) (hij : ∃ i j, u < ‖t i - t j‖) :
    ‖schur h t‖ ≤ ((tabs d h).card : ℝ) - 2 + Real.sqrt (4 - u ^ 2) := by
  classical
  obtain ⟨c0, hc0p, hc0d⟩ := hc0
  obtain ⟨i, j, hij⟩ := hij
  have hne : i ≠ j := by
    rintro rfl; simp at hij; linarith
  have hmem0 : c0 ∈ univ.filter (fun c => 0 < h c) := by simp [hc0p]
  set cs := (univ.filter (fun c => 0 < h c)).max' ⟨c0, hmem0⟩ with hcs
  have hcs_mem := max'_mem (univ.filter (fun c => 0 < h c)) ⟨c0, hmem0⟩
  rw [← hcs] at hcs_mem
  have hcsp : 0 < h cs := (mem_filter.1 hcs_mem).2
  have hc0cs : c0 ≤ cs := le_max' _ _ hmem0
  have hcsd : h cs < d := lt_of_le_of_lt (hanti hc0cs) hc0d
  have hlast : ∀ e, cs < e → h e = 0 := by
    intro e he
    by_contra hne0
    have : e ∈ univ.filter (fun c => 0 < h c) := by simp; omega
    have := le_max' _ _ this
    rw [← hcs] at this
    exact absurd he (not_lt.mpr this)
  have hcardE : h cs - 1 ≤ ((univ.erase i).erase j).card := by
    rw [card_erase_of_mem (by simp [Ne.symm hne]), card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq hcardE
  have hjA : j ∉ A := fun hj => by simpa using hAsub hj
  have hiA : i ∉ A := fun hi => by simpa using hAsub hi
  set S := insert j A
  set S' := insert i A
  have hS : S.card = h cs := by rw [card_insert_of_notMem hjA]; omega
  have hS' : S'.card = h cs := by rw [card_insert_of_notMem hiA]; omega
  set T : Filling w d := fun c => if c = cs then S else seg d (h c)
  set T' : Filling w d := fun c => if c = cs then S' else seg d (h c)
  have hT : T ∈ tabs d h := (mem_tabs h T).2 (valid_mk h hanti hd cs hlast S hS)
  have hT' : T' ∈ tabs d h := (mem_tabs h T').2 (valid_mk h hanti hd cs hlast S' hS')
  have hTT' : T' ≠ T := by
    intro heq
    have := congrFun heq cs
    simp only [T, T', if_pos rfl] at this
    have hj : j ∈ S := mem_insert_self j A
    rw [← this] at hj
    rcases mem_insert.1 hj with h1 | h1
    · exact hne h1.symm
    · exact hjA h1
  set R := ∏ c ∈ univ.erase cs, ∏ x ∈ T c, t x
  have hR : ∏ c ∈ univ.erase cs, ∏ x ∈ T' c, t x = R := by
    refine prod_congr rfl fun c hc => ?_
    have hc' : c ≠ cs := ne_of_mem_erase hc
    simp [T, T', hc']
  have hwT : weight t T = t j * ((∏ x ∈ A, t x) * R) := by
    unfold weight
    rw [← mul_prod_erase univ _ (mem_univ cs)]
    simp only [T, if_pos rfl, S, prod_insert hjA]
    ring
  have hwT' : weight t T' = t i * ((∏ x ∈ A, t x) * R) := by
    unfold weight
    rw [← mul_prod_erase univ _ (mem_univ cs), hR]
    simp only [T', if_pos rfl, S', prod_insert hiA]
    ring
  have hQ : ‖(∏ x ∈ A, t x) * R‖ = 1 := by
    have := norm_weight t ht T
    rw [hwT, norm_mul, ht, one_mul] at this
    exact this
  have hpair : ‖weight t T + weight t T'‖ ≤ Real.sqrt (4 - u ^ 2) := by
    rw [hwT, hwT', ← add_mul, norm_mul, hQ, mul_one]
    have hpar := parallelogram_law_with_norm ℝ (t i) (t j)
    rw [ht, ht] at hpar
    have hsq : u ^ 2 < ‖t i - t j‖ ^ 2 := by
      have := mul_self_lt_mul_self hu0 hij; nlinarith
    rw [add_comm (t j)]
    rw [← Real.sqrt_sq (norm_nonneg (t i + t j))]
    exact Real.sqrt_le_sqrt (by linarith)
  have hT'mem : T' ∈ (tabs d h).erase T := mem_erase.2 ⟨hTT', hT'⟩
  have hsum : schur h t = (weight t T + weight t T') +
      ∑ X ∈ ((tabs d h).erase T).erase T', weight t X := by
    unfold schur
    rw [← add_sum_erase _ _ hT, ← add_sum_erase _ _ hT'mem]
    ring
  have hcard : (((tabs d h).erase T).erase T').card + 2 = (tabs d h).card := by
    rw [← card_erase_add_one hT, ← card_erase_add_one hT'mem]
  have hrest : ‖∑ X ∈ ((tabs d h).erase T).erase T', weight t X‖ ≤
      ((((tabs d h).erase T).erase T').card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_weight t ht]
  have hcardR : ((((tabs d h).erase T).erase T').card : ℝ) = ((tabs d h).card : ℝ) - 2 := by
    rw [← hcard]; push_cast; ring
  rw [hsum]
  refine (norm_add_le _ _).trans ?_
  rw [hcardR] at hrest
  linarith

end OMA.S_mo_324975_pf

theorem OMA.solution : type_of% @OMA.S_mo_324975.main := by
  intro w d h hanti t ht u hu
  refine ⟨OMA.S_mo_324975_pf.part1 h t ht, fun hu' => OMA.S_mo_324975_pf.part2 h t ht u hu',
    fun hd hc hij => OMA.S_mo_324975_pf.part3 h hanti t ht u hu hd hc hij⟩
