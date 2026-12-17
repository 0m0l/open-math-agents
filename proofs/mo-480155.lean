import OMAStatements.S_mo_480155

open OMA.S_mo_480155
open Finset Filter Topology

namespace OMA.P_mo_480155

lemma cos_bound (a : ℝ) (ha : 0 < Real.sin (a / 2)) (m : ℕ) :
    |∑ k ∈ Icc 1 m, Real.cos (a * (k : ℝ))| ≤ 1 / Real.sin (a / 2) := by
  have hI : Icc 1 m = Ico 1 (m+1) := by ext k; simp <;> omega
  rw [hI, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have h : (∑ k ∈ range m, Real.cos (a * ((1+k : ℕ) : ℝ))) =
      ∑ k ∈ range m, Real.cos (a * k + a) := by
    apply sum_congr rfl
    intro k hk
    push_cast
    congr 1
    ring
  rw [h, le_div_iff₀ ha, ← abs_of_pos ha, ← abs_mul, mul_comm, Real.sin_mul_sum_cos, abs_mul]
  exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)

lemma box_mem {d N : ℕ} {n : Fin d → ℕ}
    (h : n ∈ Fintype.piFinset (fun _ : Fin d => Icc 1 N)) (i : Fin d) :
    1 ≤ n i ∧ n i ≤ N := mem_Icc.mp (Fintype.mem_piFinset.mp h i)

lemma osc {d N : ℕ} (S : Finset (Fin d → ℕ))
    (hbox : S ⊆ Fintype.piFinset (fun _ : Fin d => Icc 1 N))
    (hdown : ∀ n ∈ S, ∀ i k, 1 ≤ k → k ≤ n i → Function.update n i k ∈ S)
    (a : Fin d → ℝ) (ha : ∀ i, 0 < Real.sin (a i / 2))
    (t : Finset (Fin d)) (ht : t.Nonempty)
    (hN : 1 ≤ N) :
    |∑ n ∈ S, ∏ j ∈ t, Real.cos (a j * (n j : ℝ))| ≤
      (∑ i, 1 / Real.sin (a i / 2)) * (N : ℝ) ^ (d-1) := by
  classical
  obtain ⟨i, hi⟩ := ht
  let g := fun n : Fin d → ℕ => Function.update n i 1
  let B := S.image g
  have hb : B ⊆ (Fintype.piFinset (fun _ : Fin d => Icc 1 N)).filter (fun n => n i = 1) := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hv
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, by simp [g]⟩
    intro j
    by_cases hj : j = i
    · subst j; simp [g, hN]
    · simpa [g, Function.update_of_ne hj] using Fintype.mem_piFinset.mp (hbox hn) j
  have hbcard : B.card ≤ N^(d-1) := by
    refine (card_le_card hb).trans_eq ?_
    rw [Fintype.card_filter_piFinset_const_eq_of_mem _ _ (mem_Icc.mpr ⟨le_rfl,hN⟩)]
    simp
  rw [← sum_fiberwise_of_maps_to (g := g) (t := B) (fun n hn => mem_image_of_mem g hn)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ v ∈ B, 1 / Real.sin (a i / 2) := by
      apply sum_le_sum
      intro v hv
      let F := S.filter (fun n => g n = v)
      let U := F.image (fun n => n i)
      have hU : U.Nonempty := by
        obtain ⟨n, hn, he⟩ := mem_image.mp hv
        exact ⟨n i, mem_image_of_mem _ (mem_filter.mpr ⟨hn, he⟩)⟩
      let m := U.max' hU
      have hm : m ∈ U := max'_mem _ _
      obtain ⟨w, hw, hwi⟩ := mem_image.mp hm
      have hwi' := (mem_filter.mp hw).2
      have hUeq : U = Icc 1 m := by
        ext k
        constructor
        · intro hk
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
          exact mem_Icc.mpr ⟨(box_mem (hbox (mem_filter.mp hn).1) i).1, le_max' U _ hk⟩
        · intro hk
          obtain ⟨hk1,hkm⟩ := mem_Icc.mp hk
          have hwk := hdown w (mem_filter.mp hw).1 i k hk1 (hwi ▸ hkm)
          refine mem_image.mpr ⟨Function.update w i k, mem_filter.mpr ⟨hwk, ?_⟩, by simp⟩
          simpa [g, Function.update_idem] using hwi'
      let p := ∏ j ∈ t.erase i, Real.cos (a j * (v j : ℝ))
      have hp : |p| ≤ 1 := by
        dsimp [p]
        rw [abs_prod]
        exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
      have heq : (∑ n ∈ F, ∏ j ∈ t, Real.cos (a j * (n j : ℝ))) =
            p * ∑ k ∈ U, Real.cos (a i * (k : ℝ)) := by
        rw [mul_sum, sum_image]
        · apply sum_congr rfl
          intro n hn
          rw [← prod_erase_mul t _ hi]
          congr 1
          apply prod_congr rfl
          intro j hj
          have hji := (mem_erase.mp hj).1
          have h := congrFun (mem_filter.mp hn).2 j
          simpa [g, Function.update_of_ne hji] using congrArg (fun z : ℕ => Real.cos (a j * (z : ℝ))) h
        · intro n hn w hw h
          funext j
          by_cases hj : j = i
          · simpa [hj] using h
          · have hh := congrFun ((mem_filter.mp hn).2.trans (mem_filter.mp hw).2.symm) j
            simpa [g, Function.update_of_ne hj] using hh
      change |∑ n ∈ F, _| ≤ _
      rw [heq, abs_mul, hUeq]
      exact mul_le_of_le_one_left (abs_nonneg _) hp |>.trans (cos_bound _ (ha i) _)
    _ = (B.card : ℝ) * (1 / Real.sin (a i / 2)) := by simp
    _ ≤ (N : ℝ) ^ (d-1) * (∑ j, 1 / Real.sin (a j / 2)) := by
      apply mul_le_mul
      · exact_mod_cast hbcard
      · exact single_le_sum (f := fun j => 1 / Real.sin (a j / 2)) (fun j _ => div_nonneg zero_le_one (ha j).le) (mem_univ i)
      · exact div_nonneg zero_le_one (ha i).le
      · positivity
    _ = _ := mul_comm _ _

lemma prod_bound {d N : ℕ} (S : Finset (Fin d → ℕ))
    (hbox : S ⊆ Fintype.piFinset (fun _ : Fin d => Icc 1 N))
    (hdown : ∀ n ∈ S, ∀ i k, 1 ≤ k → k ≤ n i → Function.update n i k ∈ S)
    (a : Fin d → ℝ) (ha : ∀ i, 0 < Real.sin (a i / 2)) (hN : 1 ≤ N) :
    |(∑ n ∈ S, ∏ j, (1 - Real.cos (a j * (n j : ℝ)))) - (S.card : ℝ)| ≤
      (2 : ℝ)^d * (∑ i, 1 / Real.sin (a i / 2)) * (N : ℝ)^(d-1) := by
  classical
  let T := (univ : Finset (Fin d)).powerset
  let f := fun t : Finset (Fin d) => (-1 : ℝ)^t.card * ∑ n ∈ S, ∏ j ∈ t, Real.cos (a j * (n j : ℝ))
  have heq : (∑ n ∈ S, ∏ j, (1 - Real.cos (a j * (n j : ℝ)))) = ∑ t ∈ T, f t := by
    simp only [Finset.prod_sub, prod_const_one, mul_one]
    rw [sum_comm]
    exact sum_congr rfl (fun t _ => (mul_sum _ _ _).symm)
  have h0 : (∅ : Finset (Fin d)) ∈ T := by simp [T]
  rw [heq, ← sum_erase_add _ _ h0]
  have hf : f ∅ = (S.card : ℝ) := by simp [f]
  rw [hf, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ t ∈ T.erase ∅, (∑ i, 1 / Real.sin (a i / 2)) * (N : ℝ)^(d-1) := by
      apply sum_le_sum
      intro t ht
      simp only [f, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact osc S hbox hdown a ha t (nonempty_iff_ne_empty.mpr (mem_erase.mp ht).1) hN
    _ ≤ ∑ t ∈ T, (∑ i, 1 / Real.sin (a i / 2)) * (N : ℝ)^(d-1) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => mul_nonneg (sum_nonneg fun j _ => div_nonneg zero_le_one (ha j).le) (by positivity))
    _ = _ := by simp [T, mul_assoc]

lemma mode_down {d : ℕ} {L E : ℝ} {n : Fin d → ℕ}
    (hn : n ∈ modes d L E) (i : Fin d) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n i) :
    Function.update n i k ∈ modes d L E := by
  unfold modes at hn ⊢
  obtain ⟨hn, he⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simpa using mem_Icc.mpr ⟨hk, hk'.trans (box_mem hn i).2⟩
    · simpa [Function.update_of_ne hj] using Fintype.mem_piFinset.mp hn j
  · refine (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (sq_nonneg _)).trans he
    intro j _
    apply pow_le_pow_left₀ (by positivity)
    by_cases hj : j = i
    · subst j; simpa using (Nat.cast_le.mpr hk' : (k : ℝ) ≤ n i)
    · simp [Function.update_of_ne hj]

lemma kernel_eq (d : ℕ) (L E : ℝ) (hL : 0 < L) (x : Fin d → ℝ) :
    specKernel d L E x x = (1 / L)^d *
      ∑ n ∈ modes d L E, ∏ j, (1 - Real.cos ((2 * Real.pi * x j / L) * (n j : ℝ))) := by
  unfold specKernel eigfun
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [← prod_mul_distrib, show (1/L)^d = ∏ j : Fin d, (1/L) by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  rw [show 2 * Real.pi * x j / L * (n j : ℝ) = 2 * (Real.pi * n j * x j / L) by ring,
    Real.cos_two_mul_eq_one_sub]
  have h := Real.sq_sqrt (show 0 ≤ 2 / L by positivity)
  calc
    _ = Real.sqrt (2/L)^2 * Real.sin (Real.pi * n j * x j / L)^2 := by ring
    _ = _ := by rw [h]; ring

end OMA.P_mo_480155

open OMA.P_mo_480155

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_480155.main := by
  classical
  intro d hd L hL x hx
  let a := fun j => 2 * Real.pi * x j / L
  have ha : ∀ i, 0 < Real.sin (a i / 2) := by
    intro i
    apply Real.sin_pos_of_pos_of_lt_pi
    · have := (hx i).1; dsimp [a]; positivity
    · dsimp [a]; rw [show 2 * Real.pi * x i / L / 2 = Real.pi * (x i / L) by ring]
      exact mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one hL).mpr (hx i).2)
  let C : ℝ := 4 * (d + 1)
  have hC : 1 ≤ C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) d]
  let r := fun E : ℝ => L * Real.sqrt E
  let m := fun E => ⌊r E / C⌋₊
  have hr : Tendsto r atTop atTop := Real.tendsto_sqrt_atTop.const_mul_atTop hL
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp (hr.atTop_div_const (by linarith))
  let K := (2 : ℝ)^d * (∑ i, 1 / Real.sin (a i / 2)) * (3*C)^(d-1)
  have hlim : Tendsto (fun E => K / (m E : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat K).comp hm
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ), hm.eventually_ge_atTop 1] with E hE hm1
  let N := ⌈r E⌉₊
  let S := modes d L E
  have hr0 : 0 ≤ r E := by dsimp [r]; positivity
  have hc0 : 0 < C := by linarith
  have hlow : (m E : ℝ) * C ≤ r E := (le_div_iff₀ hc0).1 (Nat.floor_le (by positivity))
  have hupper : r E < ((m E : ℝ)+1)*C := (div_lt_iff₀ hc0).1 (Nat.lt_floor_add_one _)
  have hmpos : (0 : ℝ) < m E := by exact_mod_cast (show 0 < m E by omega)
  have hmR : (m E : ℝ) ≤ r E := (le_mul_of_one_le_right hmpos.le hC).trans hlow
  have hmn : m E ≤ N := by
    exact_mod_cast hmR.trans (Nat.le_ceil (r E))
  have hN : 1 ≤ N := hm1.trans hmn
  have hcard : (m E)^d ≤ S.card := by
    have hsub : Fintype.piFinset (fun _ : Fin d => Icc 1 (m E)) ⊆ S := by
      intro n hn
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j => mem_Icc.mpr
          ⟨(box_mem hn j).1, (box_mem hn j).2.trans hmn⟩), ?_⟩
      rw [mul_sum]
      have hs : (Real.sqrt E)^2 = E := Real.sq_sqrt hE
      have hh : ∀ j : Fin d, (Real.pi / L)^2 * (n j : ℝ)^2 ≤ E / ((d+1 : ℝ)^2) := by
        intro j
        have hnj : (n j : ℝ) ≤ m E := by exact_mod_cast (box_mem hn j).2
        have h1 : (n j : ℝ) * C ≤ r E := (mul_le_mul_of_nonneg_right hnj hc0.le).trans hlow
        have h2 : Real.pi * (d+1 : ℝ) ≤ C := by dsimp [C]; gcongr; exact Real.pi_lt_four.le
        have h3 : Real.pi * (d+1 : ℝ) * n j ≤ r E := by
          exact (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (n j))).trans
            (by simpa only [mul_comm C] using h1)
        have h4 : Real.pi / L * n j ≤ Real.sqrt E / (d+1 : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          rw [show Real.pi / L * n j * (d+1 : ℝ) = (Real.pi * (d+1 : ℝ) * n j) / L by ring]
          exact (div_le_iff₀ hL).2 (by simpa [r, mul_comm L] using h3)
        rw [← mul_pow, ← hs, ← div_pow]
        exact pow_le_pow_left₀ (by positivity) h4 _
      calc
        _ ≤ ∑ j : Fin d, E / (d+1 : ℝ)^2 := sum_le_sum (fun j _ => hh j)
        _ ≤ E := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          have : (d : ℝ) ≤ (d+1 : ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
          exact mul_le_mul_of_nonneg_right this hE |>.trans_eq (mul_comm _ _)
    simpa using card_le_card hsub
  have hcardR : (m E : ℝ)^d ≤ (S.card : ℝ) := by exact_mod_cast hcard
  have hpos : 0 < (S.card : ℝ) := (pow_pos hmpos _).trans_le hcardR
  have hNr : (N : ℝ) ≤ 3*C*m E := by
    have hnm : (1 : ℝ) ≤ m E := by exact_mod_cast hm1
    have h := Nat.ceil_lt_add_one hr0
    dsimp [N]
    nlinarith [mul_nonneg (sub_nonneg.mpr hnm) (sub_nonneg.mpr hC)]
  have hpb := prod_bound S (N := N) (fun n hn => (mem_filter.mp hn).1)
    (fun n hn i k hk hki => mode_down hn i k hk hki) a ha hN
  rw [Real.dist_eq, kernel_eq d L E hL x, ids]
  change |(1/L)^d * (∑ n ∈ S, ∏ j, (1 - Real.cos (a j * (n j : ℝ)))) / ((S.card : ℝ)/L^d) - 1| ≤ _
  rw [show (1/L)^d = 1/L^d by rw [div_pow, one_pow]]
  rw [show (1/L^d) * (∑ n ∈ S, ∏ j, (1 - Real.cos (a j * (n j : ℝ)))) / ((S.card : ℝ)/L^d) =
      (∑ n ∈ S, ∏ j, (1-Real.cos (a j * (n j : ℝ)))) / (S.card : ℝ) by field_simp]
  rw [div_sub_one (ne_of_gt hpos), abs_div, abs_of_pos hpos]
  apply (div_le_div_of_nonneg_right hpb hpos.le).trans
  have hA : 0 ≤ (2 : ℝ)^d * (∑ i, 1 / Real.sin (a i / 2)) :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => div_nonneg zero_le_one (ha i).le)
  refine (div_le_div_of_nonneg_left (mul_nonneg hA (by positivity)) (pow_pos hmpos _) hcardR).trans ?_
  dsimp [K]
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) N) hNr (d-1)
  rw [mul_pow] at hp
  have ht := mul_le_mul_of_nonneg_left hp hA
  apply (div_le_div_of_nonneg_right ht (pow_nonneg hmpos.le _)).trans_eq
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  simp only [Nat.add_one_sub_one, pow_succ]
  field_simp
