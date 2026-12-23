import OMAStatements.S_mo_484411

namespace OMA.S_mo_484411

lemma choose_ratio (m n : ℕ) : ∀ j, j ≤ m →
    ((m + n).choose (m - j) : ℝ) * ((n : ℝ) + 1) ^ j ≤ ((m + n).choose m : ℝ) * (m : ℝ) ^ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have ih := ih (by omega)
    have key := Nat.choose_succ_right_eq (m + n) (m - (j + 1))
    have e1 : m - (j + 1) + 1 = m - j := by omega
    have e2 : m + n - (m - (j + 1)) = n + j + 1 := by omega
    rw [e1, e2] at key
    have key' : ((m + n).choose (m - j) : ℝ) * ((m - j : ℕ) : ℝ) =
        ((m + n).choose (m - (j + 1)) : ℝ) * ((n : ℝ) + j + 1) := by
      exact_mod_cast key
    have hmj : ((m - j : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m j
    have c0 : (0 : ℝ) ≤ (m + n).choose (m - (j + 1)) := by positivity
    have c1 : (0 : ℝ) ≤ (m + n).choose (m - j) := by positivity
    have hj0 : (0:ℝ) ≤ j := by positivity
    have step : ((m + n).choose (m - (j + 1)) : ℝ) * ((n : ℝ) + 1) ≤
        ((m + n).choose (m - j) : ℝ) * m := by
      calc ((m + n).choose (m - (j + 1)) : ℝ) * ((n : ℝ) + 1)
          ≤ ((m + n).choose (m - (j + 1)) : ℝ) * ((n : ℝ) + j + 1) := by
            apply mul_le_mul_of_nonneg_left _ c0; linarith
        _ = ((m + n).choose (m - j) : ℝ) * ((m - j : ℕ) : ℝ) := key'.symm
        _ ≤ ((m + n).choose (m - j) : ℝ) * m := mul_le_mul_of_nonneg_left hmj c1
    have hn1 : (0:ℝ) ≤ ((n:ℝ) + 1) ^ j := by positivity
    have hm0 : (0:ℝ) ≤ (m:ℝ) := by positivity
    calc ((m + n).choose (m - (j + 1)) : ℝ) * ((n : ℝ) + 1) ^ (j + 1)
        = (((m + n).choose (m - (j + 1)) : ℝ) * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ j := by ring
      _ ≤ (((m + n).choose (m - j) : ℝ) * m) * ((n : ℝ) + 1) ^ j :=
          mul_le_mul_of_nonneg_right step hn1
      _ = (((m + n).choose (m - j) : ℝ) * ((n : ℝ) + 1) ^ j) * m := by ring
      _ ≤ (((m + n).choose m : ℝ) * (m : ℝ) ^ j) * m := mul_le_mul_of_nonneg_right ih hm0
      _ = ((m + n).choose m : ℝ) * (m : ℝ) ^ (j + 1) := by ring

lemma bridge_le (m n : ℕ) (h : m ≤ n) :
    bridgeBound m n ≤ 2 * (m : ℝ) / ((n - m : ℕ) + 1 : ℝ) := by
  unfold bridgeBound
  set q : ℝ := (m : ℝ) / ((n : ℝ) + 1) with hq
  have hn1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hC : (0:ℝ) < (m + n).choose m := by exact_mod_cast Nat.choose_pos (by omega)
  have hterm : ∀ j ∈ Finset.Icc 1 m, ((m + n).choose (m - j) : ℝ) / (m + n).choose m ≤ q ^ j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have := choose_ratio m n j hj.2
    rw [hq, div_pow, div_le_div_iff₀ hC (by positivity)]
    linarith
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [hq, div_lt_one hn1]; have : (m:ℝ) ≤ n := by exact_mod_cast h
    linarith
  have hsum : ∑ j ∈ Finset.Icc 1 m, q ^ j ≤ q / (1 - q) := by
    have : ∑ j ∈ Finset.Icc 1 m, q ^ j = q * ∑ i ∈ Finset.range m, q ^ i := by
      rw [Finset.mul_sum]
      have : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := rfl
      rw [this, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [this, geom_sum_eq (ne_of_lt hq1)]
    have h1q : 0 < 1 - q := by linarith
    rw [le_div_iff₀ h1q]
    have : q * ((q ^ m - 1) / (q - 1)) * (1 - q) = q * (1 - q ^ m) := by
      have hne : q - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [this]
    have : 0 ≤ q ^ m := by positivity
    nlinarith
  have hcast : (((n - m : ℕ) : ℝ) + 1) = (n : ℝ) + 1 - m := by
    rw [Nat.cast_sub h]; ring
  rw [hcast]
  have hden : 0 < (n : ℝ) + 1 - m := by
    have : (m:ℝ) ≤ n := by exact_mod_cast h
    linarith
  calc 2 * ∑ j ∈ Finset.Icc 1 m, ((m + n).choose (m - j) : ℝ) / (m + n).choose m
      ≤ 2 * ∑ j ∈ Finset.Icc 1 m, q ^ j := by
        gcongr with j hj; exact hterm j hj
    _ ≤ 2 * (q / (1 - q)) := by linarith
    _ = 2 * (m : ℝ) / ((n : ℝ) + 1 - m) := by
        rw [hq]; field_simp

open MeasureTheory

lemma emb_nonempty {m n : ℕ} (h : m ≤ n) : (Finset.univ : Finset (Fin m ↪ Fin n)).Nonempty :=
  ⟨Fin.castLEEmb h, Finset.mem_univ _⟩

lemma matchingCost_eq {m n : ℕ} (h : m ≤ n) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    matchingCost x y = Finset.univ.inf' (emb_nonempty h) (fun e : Fin m ↪ Fin n => ∑ i, |x i - y (e i)|) := by
  rw [Finset.inf'_eq_csInf_image, matchingCost, Finset.coe_univ, Set.image_univ]

lemma matchingCost_le {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) (e : Fin m ↪ Fin n) :
    matchingCost x y ≤ ∑ i, |x i - y (e i)| := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨f, rfl⟩; positivity⟩
  · exact ⟨e, rfl⟩

lemma le_matchingCost {m n : ℕ} (h : m ≤ n) (x : Fin m → ℝ) (y : Fin n → ℝ) (c : ℝ)
    (hc : ∀ e : Fin m ↪ Fin n, c ≤ ∑ i, |x i - y (e i)|) : c ≤ matchingCost x y := by
  apply le_csInf
  · exact ⟨_, ⟨Fin.castLEEmb h, rfl⟩⟩
  · rintro _ ⟨f, rfl⟩; exact hc f

lemma cost_continuous {m n : ℕ} (h : m ≤ n) :
    Continuous (fun u : Fin (m + n) → ℝ =>
      matchingCost (fun i => u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j))) := by
  simp_rw [matchingCost_eq h]
  apply Continuous.finset_inf'_apply
  intro e _
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply (Fin.castAdd n i)).sub (continuous_apply (Fin.natAdd m (e i)))).abs

def cube (N : ℕ) : Set (Fin N → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)

lemma cost_integrableOn {m n : ℕ} (h : m ≤ n) :
    IntegrableOn (fun u : Fin (m + n) → ℝ =>
      matchingCost (fun i => u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j))) (cube (m+n)) := by
  apply (cost_continuous h).continuousOn.integrableOn_compact
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

lemma cube_measure (N : ℕ) :
    (volume : Measure (Fin N → ℝ)).restrict (cube N) =
      Measure.pi (fun _ => (volume : Measure ℝ).restrict (Set.Icc 0 1)) := by
  rw [volume_pi, cube, Measure.restrict_pi_pi]

instance : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) := by
  constructor; simp

noncomputable def indI (K k : ℕ) : ℝ → ℝ := (Set.Ico ((k:ℝ)/K) (((k:ℝ)+1)/K)).indicator 1
noncomputable def indJ (K k l : ℕ) : ℝ → ℝ :=
  (Set.Icc (((k:ℝ) - (l+1))/K) (((k:ℝ)+1+(l+1))/K))ᶜ.indicator 1
noncomputable def Gnn (K L : ℕ) {n : ℕ} (a : ℝ) (y : Fin n → ℝ) : ℝ :=
  (1/(K:ℝ)) * ∑ l ∈ Finset.range L, ∑ k ∈ Finset.range K, indI K k a * ∏ j, indJ K k l (y j)

lemma indI_nonneg (K k : ℕ) (a : ℝ) : 0 ≤ indI K k a := by
  unfold indI; apply Set.indicator_nonneg; intros; simp
lemma indI_le_one (K k : ℕ) (a : ℝ) : indI K k a ≤ 1 := by
  unfold indI; apply Set.indicator_le_self'; intros; simp
lemma indJ_nonneg (K k l : ℕ) (a : ℝ) : 0 ≤ indJ K k l a := by
  unfold indJ; apply Set.indicator_nonneg; intros; simp
lemma indJ_le_one (K k l : ℕ) (a : ℝ) : indJ K k l a ≤ 1 := by
  unfold indJ; apply Set.indicator_le_self'; intros; simp

lemma prod_le_single {n : ℕ} (f : Fin n → ℝ) (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ 1) (j0 : Fin n) :
    ∏ j, f j ≤ f j0 := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j0)]
  have : ∏ j ∈ Finset.univ.erase j0, f j ≤ 1 :=
    Finset.prod_le_one (fun j _ => h0 j) (fun j _ => h1 j)
  nlinarith [h0 j0]

lemma term_le (K k l : ℕ) (hK : 0 < K) (a y : ℝ) :
    indI K k a * indJ K k l y ≤
      if k = ⌊a * K⌋₊ then (if ((l:ℝ) + 1) < K * |a - y| then 1 else 0) else 0 := by
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  by_cases ha : a ∈ Set.Ico ((k:ℝ)/K) (((k:ℝ)+1)/K)
  · have hk : k = ⌊a * K⌋₊ := by
      rw [eq_comm, Nat.floor_eq_iff]
      · rw [Set.mem_Ico, div_le_iff₀ hKr, lt_div_iff₀ hKr] at ha; exact ha
      · rw [Set.mem_Ico, div_le_iff₀ hKr] at ha; have : (0:ℝ) ≤ k := by positivity
        linarith
    rw [if_pos hk]
    by_cases hy : y ∈ (Set.Icc (((k:ℝ) - (l+1))/K) (((k:ℝ)+1+(l+1))/K))ᶜ
    · have hcond : ((l:ℝ) + 1) < K * |a - y| := by
        rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hy
        rw [Set.mem_Ico, div_le_iff₀ hKr, lt_div_iff₀ hKr] at ha
        rcases hy with hy | hy
        · rw [lt_div_iff₀ hKr] at hy
          have : a - y > 0 := by nlinarith
          rw [abs_of_pos this]; nlinarith
        · rw [div_lt_iff₀ hKr] at hy
          have : a - y < 0 := by nlinarith
          rw [abs_of_neg this]; nlinarith
      rw [if_pos hcond]
      have := indI_le_one K k a; have := indJ_le_one K k l y; have := indJ_nonneg K k l y
      nlinarith
    · have : indJ K k l y = 0 := by unfold indJ; exact Set.indicator_of_notMem hy _
      rw [this, mul_zero]; split_ifs <;> norm_num
  · have : indI K k a = 0 := by unfold indI; exact Set.indicator_of_notMem ha _
    rw [this, zero_mul]; split_ifs <;> norm_num

lemma count_le (L : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∑ l ∈ Finset.range L, (if ((l:ℝ) + 1) < D then (1:ℝ) else 0) ≤ D := by
  rw [Finset.sum_boole]
  have hsub : Finset.filter (fun l : ℕ => ((l:ℝ) + 1) < D) (Finset.range L) ⊆ Finset.range ⌊D⌋₊ := by
    intro l hl
    rw [Finset.mem_filter] at hl
    rw [Finset.mem_range]
    have : l + 1 ≤ ⌊D⌋₊ := Nat.le_floor (by push_cast; linarith [hl.2])
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_range] at this
  calc ((Finset.filter (fun l : ℕ => ((l:ℝ) + 1) < D) (Finset.range L)).card : ℝ)
      ≤ (⌊D⌋₊ : ℝ) := by exact_mod_cast this
    _ ≤ D := Nat.floor_le hD

lemma Gnn_le (K L : ℕ) (hK : 0 < K) {n : ℕ} (a : ℝ) (y : Fin n → ℝ) (j0 : Fin n) :
    Gnn K L a y ≤ |a - y j0| := by
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  unfold Gnn
  have inner : ∀ l ∈ Finset.range L, ∑ k ∈ Finset.range K, indI K k a * ∏ j, indJ K k l (y j) ≤
      (if ((l:ℝ) + 1) < K * |a - y j0| then 1 else 0) := by
    intro l _
    calc ∑ k ∈ Finset.range K, indI K k a * ∏ j, indJ K k l (y j)
        ≤ ∑ k ∈ Finset.range K, indI K k a * indJ K k l (y j0) := by
          apply Finset.sum_le_sum; intro k _
          apply mul_le_mul_of_nonneg_left _ (indI_nonneg _ _ _)
          exact prod_le_single _ (fun j => indJ_nonneg _ _ _ _) (fun j => indJ_le_one _ _ _ _) j0
      _ ≤ ∑ k ∈ Finset.range K, (if k = ⌊a * K⌋₊ then
            (if ((l:ℝ) + 1) < K * |a - y j0| then (1:ℝ) else 0) else 0) := by
          apply Finset.sum_le_sum; intro k _; exact term_le K k l hK a (y j0)
      _ ≤ (if ((l:ℝ) + 1) < K * |a - y j0| then 1 else 0) := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> norm_num
  calc 1 / (K:ℝ) * ∑ l ∈ Finset.range L, ∑ k ∈ Finset.range K, indI K k a * ∏ j, indJ K k l (y j)
      ≤ 1 / (K:ℝ) * ∑ l ∈ Finset.range L, (if ((l:ℝ) + 1) < K * |a - y j0| then (1:ℝ) else 0) := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum inner); positivity
    _ ≤ 1 / (K:ℝ) * (K * |a - y j0|) := by
        apply mul_le_mul_of_nonneg_left (count_le L _ (by positivity)); positivity
    _ = |a - y j0| := by field_simp

noncomputable abbrev unif : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc 0 1)

lemma int_prod {m n : ℕ} (f : Fin m → ℝ → ℝ) (g : Fin n → ℝ → ℝ) :
    ∫ u, (∏ i, f i (u (Fin.castAdd n i))) * ∏ j, g j (u (Fin.natAdd m j)) ∂(Measure.pi fun _ => unif) =
      (∏ i, ∫ x, f i x ∂unif) * ∏ j, ∫ x, g j x ∂unif := by
  have h : ∀ u : Fin (m + n) → ℝ, (∏ i, f i (u (Fin.castAdd n i))) * ∏ j, g j (u (Fin.natAdd m j)) =
      ∏ c, (Fin.addCases (motive := fun _ => ℝ → ℝ) f g c) (u c) := by
    intro u; rw [Fin.prod_univ_add]; simp
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod, Fin.prod_univ_add]
  simp

lemma unif_Ico (K k : ℕ) (hk : k < K) : unif.real (Set.Ico ((k:ℝ)/K) (((k:ℝ)+1)/K)) = 1 / K := by
  have hKr : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hkK : (k:ℝ) + 1 ≤ K := by exact_mod_cast hk
  rw [measureReal_restrict_apply measurableSet_Ico]
  have hsub : Set.Ico ((k:ℝ)/K) (((k:ℝ)+1)/K) ⊆ Set.Icc 0 1 := by
    intro x hx
    rw [Set.mem_Ico] at hx
    constructor
    · exact le_trans (by positivity) hx.1
    · have : ((k:ℝ)+1)/K ≤ 1 := by rw [div_le_one hKr]; exact hkK
      linarith [hx.2]
  rw [Set.inter_eq_left.mpr hsub, Real.volume_real_Ico]
  have hle : (k:ℝ)/K ≤ ((k:ℝ)+1)/K := by gcongr; linarith
  rw [max_eq_left (sub_nonneg.mpr hle)]
  field_simp; ring

lemma unif_Jc (K k l : ℕ) (hK : 0 < K) :
    1 - (2 * (l:ℝ) + 3) / K ≤ unif.real (Set.Icc (((k:ℝ) - (l+1))/K) (((k:ℝ)+1+(l+1))/K))ᶜ := by
  rw [measureReal_compl measurableSet_Icc]
  rw [isProbabilityMeasure_iff_real.mp inferInstance]
  have : unif.real (Set.Icc (((k:ℝ) - (l+1))/K) (((k:ℝ)+1+(l+1))/K)) ≤ (2 * (l:ℝ) + 3) / K := by
    rw [measureReal_restrict_apply measurableSet_Icc]
    calc volume.real (Set.Icc (((k:ℝ) - (l+1))/K) (((k:ℝ)+1+(l+1))/K) ∩ Set.Icc 0 1)
        ≤ volume.real (Set.Icc (((k:ℝ) - (l+1))/K) (((k:ℝ)+1+(l+1))/K)) :=
          measureReal_mono Set.inter_subset_left (by simp)
      _ = (2 * (l:ℝ) + 3) / K := by
          rw [Real.volume_real_Icc, max_eq_left]
          · ring
          · rw [← sub_div]; apply div_nonneg _ (by positivity); linarith
  linarith

lemma int_term {m n : ℕ} (K k l : ℕ) (hk : k < K) (hl : 2 * l + 3 ≤ K) (i0 : Fin m) :
    (1 / K) * (1 - (2 * (l:ℝ) + 3) / K) ^ n ≤ ∫ u, indI K k (u (Fin.castAdd n i0)) *
      ∏ j, indJ K k l (u (Fin.natAdd m j)) ∂(Measure.pi fun _ => unif) := by
  have hK : 0 < K := by omega
  have e : ∀ u : Fin (m + n) → ℝ, indI K k (u (Fin.castAdd n i0)) * ∏ j, indJ K k l (u (Fin.natAdd m j)) =
      (∏ i, (fun i (x : ℝ) => if i = i0 then indI K k x else 1) i (u (Fin.castAdd n i))) *
        ∏ j, (fun (_ : Fin n) => indJ K k l) j (u (Fin.natAdd m j)) := by
    intro u
    congr 1
    simp
  have hI := int_prod (m := m) (n := n) (fun i (x : ℝ) => if i = i0 then indI K k x else 1)
    (fun (_ : Fin n) => indJ K k l)
  rw [integral_congr_ae (Filter.Eventually.of_forall e)]
  refine le_of_le_of_eq ?_ hI.symm
  have h1 : ∀ i, ∫ x, (fun i (x : ℝ) => if i = i0 then indI K k x else 1) i x ∂unif =
      if i = i0 then 1 / (K:ℝ) else 1 := by
    intro i
    by_cases hi : i = i0
    · simp only [hi, if_true]
      unfold indI
      rw [integral_indicator_one measurableSet_Ico, unif_Ico K k hk]
    · simp [hi]
  simp_rw [h1]
  rw [Finset.prod_ite_eq' Finset.univ i0]
  simp only [Finset.mem_univ, if_true]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h2 : ∀ j : Fin n, 1 - (2 * (l:ℝ) + 3) / K ≤ ∫ x, indJ K k l x ∂unif := by
    intro j
    unfold indJ
    rw [integral_indicator_one measurableSet_Icc.compl]
    exact unif_Jc K k l hK
  have hpos : 0 ≤ 1 - (2 * (l:ℝ) + 3) / K := by
    have hKr : (0:ℝ) < K := by exact_mod_cast hK
    rw [sub_nonneg, div_le_one hKr]; exact_mod_cast hl
  calc (1 - (2 * (l:ℝ) + 3) / K) ^ n = ∏ _j : Fin n, (1 - (2 * (l:ℝ) + 3) / K) := by simp
    _ ≤ ∏ j : Fin n, ∫ x, indJ K k l x ∂unif :=
        Finset.prod_le_prod (fun _ _ => hpos) (fun j _ => h2 j)

lemma indI_meas (K k : ℕ) : Measurable (indI K k) := measurable_one.indicator measurableSet_Ico
lemma indJ_meas (K k l : ℕ) : Measurable (indJ K k l) := measurable_one.indicator measurableSet_Icc.compl

lemma term_integrable {m n : ℕ} (K k l : ℕ) (i0 : Fin m) :
    Integrable (fun u : Fin (m + n) → ℝ => indI K k (u (Fin.castAdd n i0)) *
      ∏ j, indJ K k l (u (Fin.natAdd m j))) (Measure.pi fun _ => unif) := by
  apply Integrable.of_bound (C := 1)
  · apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · exact (indI_meas K k).comp (measurable_pi_apply _)
    · apply Finset.measurable_prod; intro j _; exact (indJ_meas K k l).comp (measurable_pi_apply _)
  · apply Filter.Eventually.of_forall; intro u
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (indI_nonneg _ _ _)
      (Finset.prod_nonneg (fun j _ => indJ_nonneg _ _ _ _)))]
    have h1 := indI_le_one K k (u (Fin.castAdd n i0))
    have h2 : ∏ j, indJ K k l (u (Fin.natAdd m j)) ≤ 1 :=
      Finset.prod_le_one (fun j _ => indJ_nonneg _ _ _ _) (fun j _ => indJ_le_one _ _ _ _)
    have h3 := indI_nonneg K k (u (Fin.castAdd n i0))
    nlinarith [Finset.prod_nonneg (fun j (_ : j ∈ Finset.univ) => indJ_nonneg K k l (u (Fin.natAdd m j)))]

lemma int_Gnn {m n : ℕ} (L : ℕ) (i0 : Fin m) :
    (1 / ((2 * L + 3 : ℕ) : ℝ)) * ∑ l ∈ Finset.range L, (1 - (2 * (l:ℝ) + 3) / ((2 * L + 3 : ℕ) : ℝ)) ^ n ≤
      ∫ u, Gnn (2 * L + 3) L (u (Fin.castAdd n i0)) (fun j => u (Fin.natAdd m j))
        ∂(Measure.pi fun _ => unif) := by
  set K := 2 * L + 3 with hKdef
  have hK : 0 < K := by omega
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  unfold Gnn
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun k _ => term_integrable K k l i0))]
  apply Finset.sum_le_sum
  intro l hl
  rw [Finset.mem_range] at hl
  rw [integral_finsetSum _ (fun k _ => term_integrable K k l i0)]
  calc (1 - (2 * (l:ℝ) + 3) / K) ^ n = ∑ k ∈ Finset.range K, (1 / K) * (1 - (2 * (l:ℝ) + 3) / K) ^ n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    _ ≤ _ := by
        apply Finset.sum_le_sum; intro k hk
        rw [Finset.mem_range] at hk
        exact int_term K k l hk (by omega) i0

lemma pow_sub_pow_le' (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) : ∀ n : ℕ,
    a ^ (n + 1) - b ^ (n + 1) ≤ (n + 1) * (a - b) * a ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : 0 ≤ a := le_trans hb hab
    have h1 : b ^ (n + 1) ≤ a ^ (n + 1) := pow_le_pow_left₀ hb hab _
    have h2 : 0 ≤ a - b := by linarith
    calc a ^ (n + 1 + 1) - b ^ (n + 1 + 1) = a * (a ^ (n + 1) - b ^ (n + 1)) + b ^ (n + 1) * (a - b) := by ring
      _ ≤ a * ((n + 1) * (a - b) * a ^ n) + a ^ (n + 1) * (a - b) := by
          gcongr
      _ = ((n + 1 : ℕ) + 1 : ℝ) * (a - b) * a ^ (n + 1) := by push_cast; ring

lemma tele_bound (n L : ℕ) :
    (1 - 3 / ((2 * L + 3 : ℕ) : ℝ)) ^ (n + 1) / (2 * ((n:ℝ) + 1)) ≤
      (1 / ((2 * L + 3 : ℕ) : ℝ)) * ∑ l ∈ Finset.range L, (1 - (2 * (l:ℝ) + 3) / ((2 * L + 3 : ℕ) : ℝ)) ^ n := by
  set K : ℝ := ((2 * L + 3 : ℕ) : ℝ) with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  set c : ℕ → ℝ := fun l => 1 - (2 * (l:ℝ) + 3) / K with hc
  have hcL : c L = 0 := by
    simp only [hc, hK]; push_cast; field_simp; ring
  have hcnn : ∀ l, l ≤ L → 0 ≤ c l := by
    intro l hl; simp only [hc]; rw [sub_nonneg, div_le_one hKpos, hK]; push_cast
    have : (l:ℝ) ≤ L := by exact_mod_cast hl
    linarith
  have hstep : ∀ l ∈ Finset.range L, (c l ^ (n + 1) - c (l + 1) ^ (n + 1)) / (2 * ((n:ℝ) + 1)) ≤
      (1 / K) * c l ^ n := by
    intro l hl
    rw [Finset.mem_range] at hl
    have hb := hcnn (l + 1) hl
    have hdiff : c l - c (l + 1) = 2 / K := by simp only [hc]; push_cast; field_simp; ring
    have hab : c (l + 1) ≤ c l := by have : 0 < 2 / K := by positivity
                                     linarith
    have := pow_sub_pow_le' (c l) (c (l + 1)) hb hab n
    rw [hdiff] at this
    rw [div_le_iff₀ (by positivity)]
    calc c l ^ (n + 1) - c (l + 1) ^ (n + 1) ≤ (n + 1) * (2 / K) * c l ^ n := this
      _ = 1 / K * c l ^ n * (2 * ((n:ℝ) + 1)) := by field_simp
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.sum_div, Finset.sum_range_sub' (fun l => c l ^ (n + 1)), hcL, ← Finset.mul_sum] at hsum
  have hc0 : c 0 = 1 - 3 / K := by simp [hc]
  rw [hc0] at hsum
  simpa [zero_pow (Nat.succ_ne_zero n)] using hsum

lemma expectedCost_eq (m n : ℕ) : expectedCost m n =
    ∫ u, matchingCost (fun i => u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j))
      ∂(Measure.pi fun _ => unif) := by
  unfold expectedCost
  rw [show Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1) = cube (m + n) from rfl, cube_measure]

lemma cost_integrable {m n : ℕ} (h : m ≤ n) :
    Integrable (fun u : Fin (m + n) → ℝ =>
      matchingCost (fun i => u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j)))
      (Measure.pi fun _ => unif) := by
  have := cost_integrableOn h
  rw [IntegrableOn, cube_measure] at this
  exact this

lemma Gnn_nonneg (K L : ℕ) {n : ℕ} (a : ℝ) (y : Fin n → ℝ) : 0 ≤ Gnn K L a y := by
  unfold Gnn
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg; intro l _; apply Finset.sum_nonneg; intro k _
  exact mul_nonneg (indI_nonneg _ _ _) (Finset.prod_nonneg (fun j _ => indJ_nonneg _ _ _ _))

lemma Gnn_integrable {m n : ℕ} (K L : ℕ) (i0 : Fin m) :
    Integrable (fun u : Fin (m + n) → ℝ => Gnn K L (u (Fin.castAdd n i0)) (fun j => u (Fin.natAdd m j)))
      (Measure.pi fun _ => unif) := by
  unfold Gnn
  exact (integrable_finsetSum _ (fun l _ => integrable_finsetSum _
    (fun k _ => term_integrable K k l i0))).const_mul _

lemma lower_L {m n : ℕ} (h : m ≤ n) (L : ℕ) :
    (m : ℝ) * ((1 - 3 / ((2 * L + 3 : ℕ) : ℝ)) ^ (n + 1) / (2 * ((n:ℝ) + 1))) ≤ expectedCost m n := by
  rw [expectedCost_eq]
  have hK : 0 < 2 * L + 3 := by omega
  calc (m : ℝ) * ((1 - 3 / ((2 * L + 3 : ℕ) : ℝ)) ^ (n + 1) / (2 * ((n:ℝ) + 1)))
      = ∑ _i : Fin m, (1 - 3 / ((2 * L + 3 : ℕ) : ℝ)) ^ (n + 1) / (2 * ((n:ℝ) + 1)) := by simp
    _ ≤ ∑ i : Fin m, ∫ u, Gnn (2 * L + 3) L (u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j))
          ∂(Measure.pi fun _ => unif) := by
        apply Finset.sum_le_sum; intro i _
        exact le_trans (tele_bound n L) (int_Gnn L i)
    _ = ∫ u, ∑ i : Fin m, Gnn (2 * L + 3) L (u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j))
          ∂(Measure.pi fun _ => unif) := by
        rw [integral_finsetSum _ (fun i _ => Gnn_integrable _ _ i)]
    _ ≤ _ := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun u => Finset.sum_nonneg (fun i _ => Gnn_nonneg _ _ _ _))
        · exact cost_integrable h
        · apply Filter.Eventually.of_forall; intro u
          apply le_matchingCost h
          intro e
          apply Finset.sum_le_sum; intro i _
          exact Gnn_le _ _ hK _ _ (e i)

lemma lower_bound {m n : ℕ} (h : m ≤ n) :
    (m : ℝ) / (2 * ((n : ℝ) + 1)) ≤ expectedCost m n := by
  have hA : 0 ≤ (m : ℝ) / (2 * ((n : ℝ) + 1)) := by positivity
  apply le_of_forall_pos_le_add
  intro ε hε
  -- choose L large
  obtain ⟨L, hL⟩ := exists_nat_gt ((m : ℝ) * 3 / (2 * ε))
  have hLb := lower_L h L
  set K : ℝ := ((2 * L + 3 : ℕ) : ℝ) with hKdef
  have hKpos : 0 < K := by rw [hKdef]; positivity
  have hKge : (L : ℝ) ≤ K := by rw [hKdef]; push_cast; linarith
  have hbern : 1 - (n + 1 : ℕ) * (3 / K) ≤ (1 - 3 / K) ^ (n + 1) := by
    have := one_add_mul_le_pow (a := -(3 / K)) (by
      have : 3 / K ≤ 1 := by rw [div_le_one hKpos, hKdef]; push_cast; linarith
      linarith) (n + 1)
    simpa [sub_eq_add_neg, mul_neg] using this
  have hn1 : (0:ℝ) < 2 * ((n:ℝ) + 1) := by positivity
  have hm0 : (0:ℝ) ≤ m := by positivity
  have key : (m : ℝ) / (2 * ((n : ℝ) + 1)) - (m : ℝ) * 3 / (2 * K) ≤
      (m : ℝ) * ((1 - 3 / K) ^ (n + 1) / (2 * ((n:ℝ) + 1))) := by
    have : (m : ℝ) / (2 * ((n : ℝ) + 1)) - (m : ℝ) * 3 / (2 * K) =
        (m : ℝ) * ((1 - (n + 1 : ℕ) * (3 / K)) / (2 * ((n:ℝ) + 1))) := by
      push_cast; field_simp
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hm0
    exact div_le_div_of_nonneg_right hbern hn1.le
  have hsmall : (m : ℝ) * 3 / (2 * K) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have hL' : (m : ℝ) * 3 / (2 * ε) < K := lt_of_lt_of_le hL hKge
    rw [div_lt_iff₀ (by positivity)] at hL'
    linarith
  linarith

/-! ## Upper bound by sqrt -/

noncomputable def ind (a t : ℝ) : ℝ := if a ≤ t then 1 else 0

lemma ind_meas2 : Measurable (fun p : ℝ × ℝ => ind p.1 p.2) := by
  unfold ind
  exact Measurable.ite (measurableSet_le measurable_fst measurable_snd) measurable_const measurable_const

lemma abs_ind_sub (a b t : ℝ) :
    |ind a t - ind b t| = (Set.Ico (min a b) (max a b)).indicator 1 t := by
  unfold ind
  simp only [Set.indicator, Set.mem_Ico, Pi.one_apply]
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]
    by_cases h1 : a ≤ t
    · by_cases h2 : b ≤ t
      · rw [if_pos h1, if_pos h2, if_neg (by intro h; linarith [h.2])]; simp
      · rw [if_pos h1, if_neg h2, if_pos ⟨h1, by linarith⟩]; simp
    · rw [if_neg h1, if_neg (by intro h; linarith), if_neg (by intro h; exact h1 h.1)]; simp
  · rw [min_eq_right hab, max_eq_left hab]
    by_cases h1 : b ≤ t
    · by_cases h2 : a ≤ t
      · rw [if_pos h1, if_pos h2, if_neg (by intro h; linarith [h.2])]; simp
      · rw [if_pos h1, if_neg h2, if_pos ⟨h1, by linarith⟩]; simp
    · rw [if_neg h1, if_neg (by intro h; linarith), if_neg (by intro h; exact h1 h.1)]; simp

lemma abs_eq_int (a b : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |a - b| = ∫ t, |ind a t - ind b t| ∂unif := by
  simp_rw [abs_ind_sub]
  rw [integral_indicator_one measurableSet_Ico, measureReal_restrict_apply measurableSet_Ico]
  have hsub : Set.Ico (min a b) (max a b) ⊆ Set.Icc 0 1 := by
    intro t ht
    rw [Set.mem_Ico] at ht
    constructor
    · exact le_trans (le_min ha.1 hb.1) ht.1
    · exact le_trans ht.2.le (max_le ha.2 hb.2)
  rw [Set.inter_eq_left.mpr hsub, Real.volume_real_Ico_of_le (min_le_max)]
  rw [max_sub_min_eq_abs, abs_sub_comm]

lemma sorted_perm {m : ℕ} (x y : Fin m → ℝ) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i j, x i < x j → y (σ i) ≤ y (σ j) := by
  refine ⟨(Tuple.sort x).symm.trans (Tuple.sort y), ?_⟩
  intro i j hij
  simp only [Equiv.trans_apply]
  apply Tuple.monotone_sort y
  by_contra hc
  push Not at hc
  have := Tuple.monotone_sort x hc.le
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
  linarith

lemma sum_abs_ind {m : ℕ} (x y : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (hσ : ∀ i j, x i < x j → y (σ i) ≤ y (σ j)) (t : ℝ) :
    ∑ i, |ind (x i) t - ind (y (σ i)) t| = |∑ i, ind (x i) t - ∑ i, ind (y i) t| := by
  have hs : ∑ i, ind (y i) t = ∑ i, ind (y (σ i)) t := (Equiv.sum_comp σ (fun i => ind (y i) t)).symm
  rw [hs, ← Finset.sum_sub_distrib]
  by_cases hpos : ∀ i, 0 ≤ ind (x i) t - ind (y (σ i)) t
  · rw [Finset.abs_sum_of_nonneg' hpos]
    exact Finset.sum_congr rfl (fun i _ => abs_of_nonneg (hpos i))
  · push Not at hpos
    obtain ⟨j, hj⟩ := hpos
    have hneg : ∀ i, ind (x i) t - ind (y (σ i)) t ≤ 0 := by
      intro i
      by_contra hi
      push Not at hi
      unfold ind at hi hj
      by_cases a1 : x i ≤ t <;> by_cases a2 : y (σ i) ≤ t <;> by_cases a3 : x j ≤ t <;>
        by_cases a4 : y (σ j) ≤ t <;> simp only [a1, a2, a3, a4, if_true, if_false] at hi hj <;>
        (try norm_num at hi hj)
      all_goals (first | linarith | (push Not at *; have := hσ i j (by linarith); linarith))
    rw [← abs_neg, ← Finset.sum_neg_distrib, Finset.abs_sum_of_nonneg' (fun i => by linarith [hneg i])]
    exact Finset.sum_congr rfl (fun i _ => by rw [abs_of_nonpos (hneg i)])

lemma ind_nonneg (a t : ℝ) : 0 ≤ ind a t := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (a t : ℝ) : ind a t ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_sq (a t : ℝ) : ind a t * ind a t = ind a t := by unfold ind; split_ifs <;> norm_num
lemma ind_meas_t (a : ℝ) : Measurable (fun t => ind a t) :=
  ind_meas2.comp (measurable_const.prodMk measurable_id)
lemma ind_meas_a (t : ℝ) : Measurable (fun a => ind a t) :=
  ind_meas2.comp (measurable_id.prodMk measurable_const)

lemma abs_ind_sub_integrable (a b : ℝ) : Integrable (fun t => |ind a t - ind b t|) unif := by
  apply Integrable.of_bound (C := 1)
  · exact ((ind_meas_t a).sub (ind_meas_t b)).abs.aestronglyMeasurable
  · apply Filter.Eventually.of_forall; intro t
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [ind_nonneg a t, ind_le_one a t, ind_nonneg b t, ind_le_one b t]

lemma cost_le_int {m n : ℕ} (h : m ≤ n) (x : Fin m → ℝ) (y : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (hy : ∀ j, y j ∈ Set.Icc (0:ℝ) 1) :
    matchingCost x y ≤ ∫ t, |∑ i, ind (x i) t - ∑ i, ind (y (Fin.castLE h i)) t| ∂unif := by
  obtain ⟨σ, hσ⟩ := sorted_perm x (fun i => y (Fin.castLE h i))
  have h1 := matchingCost_le x y (σ.toEmbedding.trans (Fin.castLEEmb h))
  refine le_trans h1 (le_of_eq ?_)
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Fin.castLEEmb_apply]
  rw [← funext (sum_abs_ind x (fun i => y (Fin.castLE h i)) σ hσ)]
  rw [integral_finsetSum _ (fun i _ => abs_ind_sub_integrable _ _)]
  exact Finset.sum_congr rfl (fun i _ => abs_eq_int _ _ (hx i) (hy _))

lemma pi_int_bdd {N : ℕ} {F : (Fin N → ℝ) → ℝ} (hF : Measurable F) (C : ℝ) (hb : ∀ u, |F u| ≤ C) :
    Integrable F (Measure.pi fun _ => unif) :=
  Integrable.of_bound (C := C) hF.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun u => by rw [Real.norm_eq_abs]; exact hb u))

lemma int_pair {N : ℕ} (f : ℝ → ℝ) (hf : Measurable f) (c d : Fin N) :
    ∫ u, f (u c) * f (u d) ∂(Measure.pi fun _ => unif) =
      if c = d then ∫ x, f x * f x ∂unif else (∫ x, f x ∂unif) * (∫ x, f x ∂unif) := by
  by_cases hcd : c = d
  · subst hcd
    rw [if_pos rfl]
    exact integral_comp_eval (μ := fun _ => unif) (f := fun x => f x * f x) (hf.mul hf).aestronglyMeasurable
  · rw [if_neg hcd]
    let g : Fin N → ℝ → ℝ := fun k => if k = c then f else if k = d then f else fun _ => 1
    have e : ∀ u : Fin N → ℝ, f (u c) * f (u d) = ∏ k, g k (u k) := by
      intro u
      rw [Finset.prod_eq_mul_of_mem c d (Finset.mem_univ _) (Finset.mem_univ _) hcd]
      · simp [g, Ne.symm hcd]
      · intro k _ hk; simp [g, hk.1, hk.2]
    simp_rw [e]
    rw [integral_fintype_prod_eq_prod]
    rw [Finset.prod_eq_mul_of_mem c d (Finset.mem_univ _) (Finset.mem_univ _) hcd]
    · simp [g, Ne.symm hcd]
    · intro k _ hk; simp [g, hk.1, hk.2]

lemma castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro hc
  have h1 : (Fin.castAdd n i).val = i.val := rfl
  have h2 : (Fin.natAdd m j).val = m + j.val := rfl
  have := congrArg Fin.val hc
  omega

lemma int_ff {N : ℕ} (t : ℝ) (c d : Fin N) :
    ∫ u, ind (u c) t * ind (u d) t ∂(Measure.pi fun _ => unif) =
      if c = d then ∫ x, ind x t ∂unif else (∫ x, ind x t ∂unif) * (∫ x, ind x t ∂unif) := by
  rw [int_pair (fun x => ind x t) (ind_meas_a t) c d]
  simp only [ind_sq]

lemma ff_integrable {N : ℕ} (t : ℝ) (c d : Fin N) :
    Integrable (fun u => ind (u c) t * ind (u d) t) (Measure.pi fun _ => unif) := by
  apply pi_int_bdd (((ind_meas_a t).comp (measurable_pi_apply c)).mul
    ((ind_meas_a t).comp (measurable_pi_apply d))) 1
  intro u
  show |ind (u c) t * ind (u d) t| ≤ 1
  rw [abs_le]
  have := ind_nonneg (u c) t; have := ind_le_one (u c) t
  have := ind_nonneg (u d) t; have := ind_le_one (u d) t
  constructor <;> nlinarith

lemma Z_int {m n : ℕ} (h : m ≤ n) (t : ℝ) (i j : Fin m) :
    ∫ u, (ind (u (Fin.castAdd n i)) t - ind (u (Fin.natAdd m (Fin.castLE h i))) t) *
      (ind (u (Fin.castAdd n j)) t - ind (u (Fin.natAdd m (Fin.castLE h j))) t)
        ∂(Measure.pi fun _ => unif) =
      if i = j then 2 * ((∫ x, ind x t ∂unif) - (∫ x, ind x t ∂unif) ^ 2) else 0 := by
  set a := fun k : Fin m => Fin.castAdd n k
  set b := fun k : Fin m => Fin.natAdd m (Fin.castLE h k)
  have e : ∀ u : Fin (m + n) → ℝ, (ind (u (a i)) t - ind (u (b i)) t) * (ind (u (a j)) t - ind (u (b j)) t)
      = ind (u (a i)) t * ind (u (a j)) t - ind (u (a i)) t * ind (u (b j)) t
        - ind (u (b i)) t * ind (u (a j)) t + ind (u (b i)) t * ind (u (b j)) t := by intro u; ring
  refine (integral_congr_ae (Filter.Eventually.of_forall e)).trans ?_
  rw [integral_add, integral_sub, integral_sub]
  rotate_left
  all_goals try exact ff_integrable _ _ _
  all_goals try exact (ff_integrable _ _ _).sub (ff_integrable _ _ _)
  all_goals try exact ((ff_integrable _ _ _).sub (ff_integrable _ _ _)).sub (ff_integrable _ _ _)
  rw [int_ff, int_ff, int_ff, int_ff]
  have h1 : a i ≠ b j := castAdd_ne_natAdd _ _
  have h2 : b i ≠ a j := fun hc => castAdd_ne_natAdd _ _ hc.symm
  have h3 : a i = a j ↔ i = j := by
    constructor
    · intro hc; exact Fin.ext (by have := congrArg Fin.val hc; simpa [a] using this)
    · intro hc; rw [hc]
  have h4 : b i = b j ↔ i = j := by
    constructor
    · intro hc; exact Fin.ext (by have := congrArg Fin.val hc; simpa [b] using this)
    · intro hc; rw [hc]
  rw [if_neg h1, if_neg h2]
  by_cases hij : i = j
  · rw [if_pos (h3.mpr hij), if_pos (h4.mpr hij), if_pos hij]; ring
  · rw [if_neg (fun hc => hij (h3.mp hc)), if_neg (fun hc => hij (h4.mp hc)), if_neg hij]; ring

noncomputable def Zf {m n : ℕ} (h : m ≤ n) (t : ℝ) (i : Fin m) (u : Fin (m + n) → ℝ) : ℝ :=
  ind (u (Fin.castAdd n i)) t - ind (u (Fin.natAdd m (Fin.castLE h i))) t

lemma Zf_meas {m n : ℕ} (h : m ≤ n) (t : ℝ) (i : Fin m) : Measurable (Zf h t i) :=
  ((ind_meas_a t).comp (measurable_pi_apply _)).sub ((ind_meas_a t).comp (measurable_pi_apply _))

lemma Zf_abs {m n : ℕ} (h : m ≤ n) (t : ℝ) (i : Fin m) (u : Fin (m + n) → ℝ) : |Zf h t i u| ≤ 1 := by
  unfold Zf; rw [abs_le]
  have := ind_nonneg (u (Fin.castAdd n i)) t; have := ind_le_one (u (Fin.castAdd n i)) t
  have := ind_nonneg (u (Fin.natAdd m (Fin.castLE h i))) t
  have := ind_le_one (u (Fin.natAdd m (Fin.castLE h i))) t
  constructor <;> linarith

lemma ZZ_integrable {m n : ℕ} (h : m ≤ n) (t : ℝ) (i j : Fin m) :
    Integrable (fun u => Zf h t i u * Zf h t j u) (Measure.pi fun _ => unif) := by
  apply pi_int_bdd ((Zf_meas h t i).mul (Zf_meas h t j)) 1
  intro u; show |Zf h t i u * Zf h t j u| ≤ 1; rw [abs_mul]
  have := Zf_abs h t i u; have := Zf_abs h t j u
  have := abs_nonneg (Zf h t i u); have := abs_nonneg (Zf h t j u)
  nlinarith

lemma Dsq_int {m n : ℕ} (h : m ≤ n) (t : ℝ) :
    ∫ u, (∑ i, Zf h t i u) * (∑ i, Zf h t i u) ∂(Measure.pi fun _ => unif) =
      m * (2 * ((∫ x, ind x t ∂unif) - (∫ x, ind x t ∂unif) ^ 2)) := by
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ZZ_integrable h t i j))]
  simp_rw [fun i => integral_finsetSum _ (fun j (_ : j ∈ Finset.univ) => ZZ_integrable h t i j)]
  have := Z_int h t
  simp only [Zf]
  simp_rw [this]
  simp

lemma D_abs_int {m n : ℕ} (h : m ≤ n) (t : ℝ) :
    ∫ u, |∑ i, Zf h t i u| ∂(Measure.pi fun _ => unif) ≤ Real.sqrt ((m : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  set c := Real.sqrt ((m : ℝ) / 2) with hc
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hcc : c * c = (m : ℝ) / 2 := Real.mul_self_sqrt (by positivity)
  have hDi : Integrable (fun u => (∑ i, Zf h t i u) * (∑ i, Zf h t i u)) (Measure.pi fun _ => unif) := by
    simp_rw [Finset.sum_mul_sum]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ZZ_integrable h t i j))
  have hpt : ∀ u, |∑ i, Zf h t i u| ≤ ((∑ i, Zf h t i u) * (∑ i, Zf h t i u) / c + c) / 2 := by
    intro u
    set D := ∑ i, Zf h t i u
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), div_add' _ _ _ hc0.ne', le_div_iff₀ hc0]
    have : D * D = |D| * |D| := (abs_mul_abs_self D).symm
    nlinarith [sq_nonneg (|D| - c)]
  calc ∫ u, |∑ i, Zf h t i u| ∂(Measure.pi fun _ => unif)
      ≤ ∫ u, ((∑ i, Zf h t i u) * (∑ i, Zf h t i u) / c + c) / 2 ∂(Measure.pi fun _ => unif) := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun u => abs_nonneg _))
        · exact ((hDi.div_const c).add (integrable_const c)).div_const 2
        · exact Filter.Eventually.of_forall hpt
    _ = ((m * (2 * ((∫ x, ind x t ∂unif) - (∫ x, ind x t ∂unif) ^ 2))) / c + c) / 2 := by
        rw [integral_div, integral_add (hDi.div_const c) (integrable_const c), integral_div,
          Dsq_int h t]
        simp
    _ ≤ c := by
        set p := ∫ x, ind x t ∂unif
        have hp : 2 * (p - p ^ 2) ≤ 1 / 2 := by nlinarith [sq_nonneg (p - 1/2)]
        have hm0 : (0:ℝ) ≤ m := by positivity
        have : (m : ℝ) * (2 * (p - p ^ 2)) ≤ c * c := by rw [hcc]; nlinarith
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
        have : (m : ℝ) * (2 * (p - p ^ 2)) / c ≤ c := by rw [div_le_iff₀ hc0]; linarith
        linarith

lemma ae_cube {N : ℕ} : ∀ᵐ u ∂(Measure.pi fun _ : Fin N => unif), ∀ k, u k ∈ Set.Icc (0:ℝ) 1 := by
  rw [ae_all_iff]
  intro k
  exact (Measure.tendsto_eval_ae_ae (i := k)).eventually (ae_restrict_mem measurableSet_Icc)

lemma sqrt_upper {m n : ℕ} (h : m ≤ n) : expectedCost m n ≤ Real.sqrt ((m : ℝ) / 2) := by
  rw [expectedCost_eq]
  set μ := (Measure.pi fun _ : Fin (m + n) => unif)
  let F : (Fin (m + n) → ℝ) → ℝ → ℝ := fun u t => |∑ i, Zf h t i u|
  have hmeasZ : ∀ i, Measurable (fun p : (Fin (m + n) → ℝ) × ℝ => Zf h p.2 i p.1) := by
    intro i
    unfold Zf
    have hc : ∀ c : Fin (m + n), Measurable (fun p : (Fin (m + n) → ℝ) × ℝ => ind (p.1 c) p.2) := by
      intro c
      have : Measurable (fun p : (Fin (m + n) → ℝ) × ℝ => (p.1 c, p.2)) :=
        (measurable_fst.eval).prodMk measurable_snd
      exact ind_meas2.comp this
    exact (hc _).sub (hc _)
  have hInt : Integrable (Function.uncurry F) (μ.prod unif) := by
    apply Integrable.of_bound (C := m)
    · apply Measurable.aestronglyMeasurable
      exact (Finset.measurable_sum _ (fun i _ => hmeasZ i)).abs
    · apply Filter.Eventually.of_forall; intro p
      simp only [Function.uncurry, F, Real.norm_eq_abs, abs_abs]
      calc |∑ i, Zf h p.2 i p.1| ≤ ∑ i, |Zf h p.2 i p.1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, (1:ℝ) := Finset.sum_le_sum (fun i _ => Zf_abs h _ i _)
        _ = m := by simp
  have hpt : ∀ᵐ u ∂μ, matchingCost (fun i => u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j))
      ≤ ∫ t, F u t ∂unif := by
    filter_upwards [ae_cube] with u hu
    refine le_trans (cost_le_int h _ _ (fun i => hu _) (fun j => hu _)) (le_of_eq ?_)
    apply integral_congr_ae; apply Filter.Eventually.of_forall; intro t
    simp only [F, Zf, Finset.sum_sub_distrib]
  calc ∫ u, matchingCost (fun i => u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j)) ∂μ
      ≤ ∫ u, ∫ t, F u t ∂unif ∂μ := integral_mono_ae (cost_integrable h) hInt.integral_prod_left hpt
    _ = ∫ t, ∫ u, F u t ∂μ ∂unif := integral_integral_swap hInt
    _ ≤ ∫ _t, Real.sqrt ((m : ℝ) / 2) ∂unif :=
        integral_mono hInt.integral_prod_right (integrable_const _) (fun t => D_abs_int h t)
    _ = Real.sqrt ((m : ℝ) / 2) := by simp

/-! ## Walk combinatorics -/

section Walk
open Classical

variable {N : ℕ}

noncomputable def sg (B : Finset (Fin N)) (q : Fin N) : ℤ := if q ∈ B then 1 else -1

noncomputable def Wk (B : Finset (Fin N)) (i : ℕ) : ℤ := ∑ q : Fin N, if q.val < i then sg B q else 0

lemma Wk_zero (B : Finset (Fin N)) : Wk B 0 = 0 := by simp [Wk]

lemma Wk_succ (B : Finset (Fin N)) (i : ℕ) (h : i < N) : Wk B (i + 1) = Wk B i + sg B ⟨i, h⟩ := by
  unfold Wk
  have : ∀ q : Fin N, (if q.val < i + 1 then sg B q else 0) =
      (if q.val < i then sg B q else 0) + (if q = ⟨i, h⟩ then sg B q else 0) := by
    intro q
    by_cases h1 : q.val < i
    · have : q ≠ ⟨i, h⟩ := fun e => by rw [e] at h1; simp at h1
      rw [if_pos (by omega), if_pos h1, if_neg this]; ring
    · by_cases h2 : q = ⟨i, h⟩
      · subst h2; simp
      · have : q.val ≠ i := fun e => h2 (Fin.ext e)
        rw [if_neg (by omega), if_neg h1, if_neg h2]; ring
  simp_rw [this, Finset.sum_add_distrib]
  simp

lemma Wk_diff (B : Finset (Fin N)) (a b : ℕ) (hab : a ≤ b) :
    Wk B b - Wk B a = ∑ q : Fin N, if a ≤ q.val ∧ q.val < b then sg B q else 0 := by
  unfold Wk
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro q _
  by_cases h1 : q.val < a
  · rw [if_pos (by omega), if_pos h1, if_neg (by omega)]; ring
  · by_cases h2 : q.val < b
    · rw [if_pos h2, if_neg h1, if_pos ⟨by omega, h2⟩]; ring
    · rw [if_neg h2, if_neg h1, if_neg (by omega)]; ring

lemma sum_sg (B : Finset (Fin N)) : ∑ q : Fin N, sg B q = 2 * (B.card : ℤ) - N := by
  have : ∀ q : Fin N, sg B q = 2 * (if q ∈ B then (1:ℤ) else 0) - 1 := by
    intro q; unfold sg; split_ifs <;> norm_num
  simp_rw [this]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

lemma Wk_top (B : Finset (Fin N)) (i : ℕ) (h : N ≤ i) : Wk B i = 2 * (B.card : ℤ) - N := by
  rw [← sum_sg]; unfold Wk
  apply Finset.sum_congr rfl; intro q _; rw [if_pos (by omega)]

lemma Wk_diff_le (B : Finset (Fin N)) (a b : ℕ) (hab : a ≤ b) : Wk B b - Wk B a ≤ B.card := by
  rw [Wk_diff B a b hab]
  calc (∑ q : Fin N, if a ≤ q.val ∧ q.val < b then sg B q else 0)
      ≤ ∑ q : Fin N, (if q ∈ B then (1:ℤ) else 0) := by
        apply Finset.sum_le_sum; intro q _
        unfold sg; split_ifs <;> norm_num
    _ = B.card := by rw [Finset.sum_boole]; simp

lemma Wk_step (B : Finset (Fin N)) (i : ℕ) (h : i < N) :
    Wk B (i + 1) = Wk B i + 1 ∨ Wk B (i + 1) = Wk B i - 1 := by
  rw [Wk_succ B i h]; unfold sg; split_ifs
  · left; rfl
  · right; ring

lemma Wk_up (B : Finset (Fin N)) (p : Fin N) (hp : p ∈ B) : Wk B (p.val + 1) = Wk B p.val + 1 := by
  rw [Wk_succ B p.val p.2]; unfold sg; rw [if_pos hp]

lemma Wk_down (B : Finset (Fin N)) (i : ℕ) (h : i < N) (hq : (⟨i, h⟩ : Fin N) ∉ B) :
    Wk B (i + 1) = Wk B i - 1 := by
  rw [Wk_succ B i h]; unfold sg; rw [if_neg hq]; ring

lemma ivt_up (B : Finset (Fin N)) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) (c : ℤ)
    (h1 : Wk B a ≤ c) (h2 : c ≤ Wk B b) : ∃ i, a ≤ i ∧ i ≤ b ∧ Wk B i = c := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_refl _, le_refl _, le_antisymm h1 h2⟩
  | succ b hab ih =>
    by_cases hc : c ≤ Wk B b
    · obtain ⟨i, h3, h4, h5⟩ := ih (by omega) hc
      exact ⟨i, h3, by omega, h5⟩
    · refine ⟨b + 1, by omega, le_refl _, ?_⟩
      rcases Wk_step B b (by omega) with h | h <;> omega

lemma ivt_down (B : Finset (Fin N)) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) (c : ℤ)
    (h1 : Wk B b ≤ c) (h2 : c ≤ Wk B a) : ∃ i, a ≤ i ∧ i ≤ b ∧ Wk B i = c := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_refl _, le_refl _, le_antisymm h1 h2⟩
  | succ b hab ih =>
    by_cases hc : Wk B b ≤ c
    · obtain ⟨i, h3, h4, h5⟩ := ih (by omega) hc
      exact ⟨i, h3, by omega, h5⟩
    · refine ⟨b + 1, by omega, le_refl _, ?_⟩
      rcases Wk_step B b (by omega) with h | h <;> omega

lemma no_return_above (B : Finset (Fin N)) (p : Fin N) (hp : p ∈ B) (K : ℕ) (hK : K ≤ N)
    (h : ∀ r, p.val < r → r ≤ K → Wk B r ≠ Wk B p.val) :
    ∀ r, p.val < r → r ≤ K → Wk B p.val < Wk B r := by
  intro r hr1 hr2
  by_contra hc
  push Not at hc
  have hu := Wk_up B p hp
  obtain ⟨i, h1, h2, h3⟩ := ivt_down B (p.val + 1) r (by omega) (by omega) (Wk B p.val) hc (by omega)
  exact h i (by omega) (by omega) h3

end Walk

section Match
open Classical

variable {N : ℕ}

def ret (B : Finset (Fin N)) (p : Fin N) : Prop := ∃ r, p.val < r ∧ r ≤ N ∧ Wk B r = Wk B p.val

lemma hit_ex (B : Finset (Fin N)) (p : Fin N) : ∃ h, h ≤ N ∧ Wk B h = Wk B p.val := ⟨p.val, p.2.le, rfl⟩

noncomputable def fm (B : Finset (Fin N)) (p : Fin N) : ℕ :=
  if h : ret B p then Nat.find h - 1 else Nat.find (hit_ex B p) - 1

lemma fm_ret_facts (B : Finset (Fin N)) (p : Fin N) (hp : p ∈ B) (h : ret B p) :
    p.val + 1 ≤ fm B p ∧ fm B p < N ∧ Wk B (fm B p + 1) = Wk B p.val ∧
      ∀ r, p.val < r → r ≤ fm B p → Wk B r ≠ Wk B p.val := by
  have spec := Nat.find_spec h
  have hu := Wk_up B p hp
  have hne : Nat.find h ≠ p.val + 1 := by
    intro e; have := spec.2.2; rw [e, hu] at this; omega
  have hf : fm B p = Nat.find h - 1 := by unfold fm; rw [dif_pos h]
  rw [hf]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [show Nat.find h - 1 + 1 = Nat.find h by omega]; exact spec.2.2
  · intro r h1 h2 h3
    exact Nat.find_min h (show r < Nat.find h by omega) ⟨h1, by omega, h3⟩

lemma fm_left_facts (B : Finset (Fin N)) (p : Fin N) (hp : p ∈ B) (hm : 2 * B.card ≤ N)
    (h : ¬ ret B p) :
    fm B p < p.val ∧ Wk B (fm B p + 1) = Wk B p.val ∧ (∀ r, r ≤ fm B p → Wk B r ≠ Wk B p.val) ∧
      Wk B p.val < 0 := by
  have hnr : ∀ r, p.val < r → r ≤ N → Wk B r ≠ Wk B p.val := by
    intro r h1 h2 h3; exact h ⟨r, h1, h2, h3⟩
  have habove := no_return_above B p hp N le_rfl hnr
  have hWN := Wk_top B N le_rfl
  have hneg : Wk B p.val < 0 := by
    have := habove N p.2 le_rfl
    have : (2 * B.card : ℤ) ≤ N := by exact_mod_cast hm
    omega
  have spec := Nat.find_spec (hit_ex B p)
  have hle : Nat.find (hit_ex B p) ≤ p.val := Nat.find_min' _ ⟨p.2.le, rfl⟩
  have hne0 : Nat.find (hit_ex B p) ≠ 0 := by
    intro e; have := spec.2; rw [e, Wk_zero] at this; omega
  have hf : fm B p = Nat.find (hit_ex B p) - 1 := by unfold fm; rw [dif_neg h]
  rw [hf]
  refine ⟨by omega, ?_, ?_, hneg⟩
  · rw [show Nat.find (hit_ex B p) - 1 + 1 = Nat.find (hit_ex B p) by omega]; exact spec.2
  · intro r h1 h3
    exact Nat.find_min (hit_ex B p) (show r < Nat.find (hit_ex B p) by omega) ⟨by omega, h3⟩

lemma fm_lt (B : Finset (Fin N)) (p : Fin N) (hp : p ∈ B) (hm : 2 * B.card ≤ N) : fm B p < N := by
  by_cases h : ret B p
  · exact (fm_ret_facts B p hp h).2.1
  · have := (fm_left_facts B p hp hm h).1; omega

lemma fm_notin (B : Finset (Fin N)) (p : Fin N) (hp : p ∈ B) (hm : 2 * B.card ≤ N) :
    (⟨fm B p, fm_lt B p hp hm⟩ : Fin N) ∉ B := by
  intro hq
  have hu := Wk_up B ⟨fm B p, fm_lt B p hp hm⟩ hq
  simp only at hu
  by_cases h : ret B p
  · obtain ⟨h1, h2, h3, h4⟩ := fm_ret_facts B p hp h
    have hnr : ∀ r, p.val < r → r ≤ fm B p → Wk B r ≠ Wk B p.val := h4
    have := no_return_above B p hp (fm B p) h2.le hnr (fm B p) (by omega) le_rfl
    omega
  · obtain ⟨h1, h2, h3, h4⟩ := fm_left_facts B p hp hm h
    -- Wk (fm) = Wk p - 1 < Wk p < 0 = Wk 0
    have hlow : Wk B (fm B p) ≤ Wk B p.val := by omega
    obtain ⟨i, hi1, hi2, hi3⟩ := ivt_down B 0 (fm B p) (Nat.zero_le _) (by omega) (Wk B p.val) hlow
      (by rw [Wk_zero]; omega)
    exact h3 i hi2 hi3

lemma fm_inj (B : Finset (Fin N)) (hm : 2 * B.card ≤ N) (p p' : Fin N) (hp : p ∈ B) (hp' : p' ∈ B)
    (e : fm B p = fm B p') : p = p' := by
  by_contra hne
  have hne' : p.val ≠ p'.val := fun h => hne (Fin.ext h)
  have lev : Wk B p.val = Wk B p'.val := by
    have a : Wk B (fm B p + 1) = Wk B p.val := by
      by_cases h : ret B p
      · exact (fm_ret_facts B p hp h).2.2.1
      · exact (fm_left_facts B p hp hm h).2.1
    have b : Wk B (fm B p' + 1) = Wk B p'.val := by
      by_cases h : ret B p'
      · exact (fm_ret_facts B p' hp' h).2.2.1
      · exact (fm_left_facts B p' hp' hm h).2.1
    rw [← a, ← b, e]
  -- generic: if q has ret and other has same level at time ≤ ... 
  have key : ∀ q q' : Fin N, q ∈ B → q' ∈ B → fm B q = fm B q' → Wk B q.val = Wk B q'.val →
      q.val < q'.val → False := by
    intro q q' hq hq' e lev hlt
    by_cases h : ret B q
    · obtain ⟨h1, h2, h3, h4⟩ := fm_ret_facts B q hq h
      by_cases h' : ret B q'
      · obtain ⟨h1', _, _, _⟩ := fm_ret_facts B q' hq' h'
        exact h4 q'.val hlt (by omega) lev.symm
      · obtain ⟨g1, _, g3, _⟩ := fm_left_facts B q' hq' hm h'
        exact g3 q.val (by omega) lev
    · exact h ⟨q'.val, hlt, q'.2.le, lev.symm⟩
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact key p p' hp hp' e lev hlt
  · exact key p' p hp' hp e.symm lev.symm hlt

def Ev (B : Finset (Fin N)) (a b j : ℕ) : Prop := ∃ i, a ≤ i ∧ i ≤ b ∧ (j : ℤ) ≤ Wk B b - Wk B i

lemma cross_card (B : Finset (Fin N)) (hm : 2 * B.card ≤ N) (k : ℕ) (hk : k ≤ N) :
    (B.filter (fun p => ¬((p.val < k) ↔ (fm B p < k)))).card ≤
      ((Finset.Icc 1 B.card).filter (fun j => Ev B 0 k j)).card +
      ((Finset.Icc 1 B.card).filter (fun j => Ev B k N j)).card := by
  set S1 := B.filter (fun p => p.val < k ∧ ∀ r, p.val < r → r ≤ k → Wk B r ≠ Wk B p.val)
  set S2 := B.filter (fun p => k ≤ p.val ∧ ¬ ret B p)
  have hsub : B.filter (fun p => ¬((p.val < k) ↔ (fm B p < k))) ⊆ S1 ∪ S2 := by
    intro p hpm
    rw [Finset.mem_filter] at hpm
    obtain ⟨hp, hc⟩ := hpm
    rw [Finset.mem_union]
    by_cases h : ret B p
    · left
      obtain ⟨h1, h2, h3, h4⟩ := fm_ret_facts B p hp h
      have hpk : p.val < k := by
        by_contra hh; apply hc; constructor <;> intro <;> omega
      have hkf : k ≤ fm B p := by
        by_contra hh; apply hc; constructor <;> intro <;> omega
      rw [Finset.mem_filter]
      exact ⟨hp, hpk, fun r hr1 hr2 => h4 r hr1 (by omega)⟩
    · right
      obtain ⟨h1, _, _, _⟩ := fm_left_facts B p hp hm h
      have hkp : k ≤ p.val := by
        by_contra hh; apply hc; constructor <;> intro <;> omega
      rw [Finset.mem_filter]
      exact ⟨hp, hkp, h⟩
  have c1 : S1.card ≤ ((Finset.Icc 1 B.card).filter (fun j => Ev B 0 k j)).card := by
    apply Finset.card_le_card_of_injOn (fun p => (Wk B k - Wk B p.val).toNat)
    · intro p hpS
      have hpS' := Finset.mem_filter.mp (Finset.mem_coe.mp hpS)
      obtain ⟨hp, hpk, hnr⟩ := hpS'
      have hgt := no_return_above B p hp k hk hnr k hpk le_rfl
      have hle := Wk_diff_le B p.val k hpk.le
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      dsimp only
      refine ⟨⟨by omega, by omega⟩, p.val, Nat.zero_le _, hpk.le, by omega⟩
    · intro p hpS p' hpS' e
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hpS)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hpS')
      have g1 := no_return_above B p h1.1 k hk h1.2.2 k h1.2.1 le_rfl
      have g2 := no_return_above B p' h2.1 k hk h2.2.2 k h2.2.1 le_rfl
      simp only at e
      have lev : Wk B p.val = Wk B p'.val := by omega
      by_contra hne
      have hne' : p.val ≠ p'.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · exact h1.2.2 p'.val hlt h2.2.1.le lev.symm
      · exact h2.2.2 p.val hlt h1.2.1.le lev
  have c2 : S2.card ≤ ((Finset.Icc 1 B.card).filter (fun j => Ev B k N j)).card := by
    apply Finset.card_le_card_of_injOn (fun p => (Wk B N - Wk B p.val).toNat)
    · intro p hpS
      have hpS' := Finset.mem_filter.mp (Finset.mem_coe.mp hpS)
      obtain ⟨hp, hkp, hnr⟩ := hpS'
      have hnr' : ∀ r, p.val < r → r ≤ N → Wk B r ≠ Wk B p.val := by
        intro r h1 h2 h3; exact hnr ⟨r, h1, h2, h3⟩
      have hgt := no_return_above B p hp N le_rfl hnr' N p.2 le_rfl
      have hle := Wk_diff_le B p.val N p.2.le
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      dsimp only
      refine ⟨⟨by omega, by omega⟩, p.val, hkp, p.2.le, by omega⟩
    · intro p hpS p' hpS' e
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hpS)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hpS')
      have hnr1 : ∀ r, p.val < r → r ≤ N → Wk B r ≠ Wk B p.val := by
        intro r a b c; exact h1.2.2 ⟨r, a, b, c⟩
      have hnr2 : ∀ r, p'.val < r → r ≤ N → Wk B r ≠ Wk B p'.val := by
        intro r a b c; exact h2.2.2 ⟨r, a, b, c⟩
      have g1 := no_return_above B p h1.1 N le_rfl hnr1 N p.2 le_rfl
      have g2 := no_return_above B p' h2.1 N le_rfl hnr2 N p'.2 le_rfl
      simp only at e
      have lev : Wk B p.val = Wk B p'.val := by omega
      by_contra hne
      have hne' : p.val ≠ p'.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · exact hnr1 p'.val hlt p'.2.le lev.symm
      · exact hnr2 p.val hlt p.2.le lev
  calc _ ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add c1 c2

end Match

section Refl
open Classical

variable {N : ℕ}

noncomputable def gR (B : Finset (Fin N)) (a b j : ℕ) : ℕ :=
  Nat.findGreatest (fun i => a ≤ i ∧ (j : ℤ) ≤ Wk B b - Wk B i) b

noncomputable def phiR (B : Finset (Fin N)) (a b j : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun q => (q ∈ B ↔ (gR B a b j ≤ q.val ∧ q.val < b)))

lemma gR_facts (B : Finset (Fin N)) (a b j : ℕ) (hj : 1 ≤ j) (hb : b ≤ N) (hE : Ev B a b j) :
    a ≤ gR B a b j ∧ gR B a b j < b ∧ Wk B b - Wk B (gR B a b j) = j := by
  obtain ⟨i, h1, h2, h3⟩ := hE
  have sp := Nat.findGreatest_spec (P := fun i => a ≤ i ∧ (j : ℤ) ≤ Wk B b - Wk B i) h2 ⟨h1, h3⟩
  have hle := Nat.findGreatest_le (P := fun i => a ≤ i ∧ (j : ℤ) ≤ Wk B b - Wk B i) b
  unfold gR
  set g := Nat.findGreatest (fun i => a ≤ i ∧ (j : ℤ) ≤ Wk B b - Wk B i) b with hg
  have hlt : g < b := by
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso; have := sp.2; rw [h] at this; simp at this; omega
  refine ⟨sp.1, hlt, ?_⟩
  have hng := Nat.findGreatest_is_greatest (P := fun i => a ≤ i ∧ (j : ℤ) ≤ Wk B b - Wk B i)
    (show g < g + 1 by omega) (show g + 1 ≤ b by omega)
  simp only [not_and, not_le] at hng
  have := hng (by omega)
  rcases Wk_step B g (by omega) with h | h <;> [skip; skip] <;> have := sp.2 <;> omega

lemma phiR_diff (B : Finset (Fin N)) (a b j i : ℕ) (hi : gR B a b j ≤ i) (hib : i ≤ b) :
    Wk (phiR B a b j) b - Wk (phiR B a b j) i = Wk B b - Wk B i := by
  rw [Wk_diff _ _ _ hib, Wk_diff _ _ _ hib]
  apply Finset.sum_congr rfl; intro q _
  split_ifs with hq
  · unfold sg phiR
    have : q ∈ Finset.univ.filter (fun q => (q ∈ B ↔ (gR B a b j ≤ q.val ∧ q.val < b))) ↔ q ∈ B := by
      rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
      constructor
      · intro h; exact h.mpr ⟨by omega, hq.2⟩
      · intro h; exact ⟨fun _ => ⟨by omega, hq.2⟩, fun _ => h⟩
    simp only [this]
  · rfl

lemma gR_phi (B : Finset (Fin N)) (a b j : ℕ) (hj : 1 ≤ j) (hb : b ≤ N) (hE : Ev B a b j) :
    gR (phiR B a b j) a b j = gR B a b j := by
  obtain ⟨g1, g2, g3⟩ := gR_facts B a b j hj hb hE
  set g := gR B a b j with hg
  have hP : a ≤ g ∧ (j : ℤ) ≤ Wk (phiR B a b j) b - Wk (phiR B a b j) g := by
    refine ⟨g1, ?_⟩; rw [phiR_diff B a b j g le_rfl g2.le]; omega
  have hge : g ≤ gR (phiR B a b j) a b j := Nat.le_findGreatest g2.le hP
  have hE' : Ev (phiR B a b j) a b j := ⟨g, g1, g2.le, hP.2⟩
  obtain ⟨g1', g2', g3'⟩ := gR_facts (phiR B a b j) a b j hj hb hE'
  set g' := gR (phiR B a b j) a b j
  have hP' : a ≤ g' ∧ (j : ℤ) ≤ Wk B b - Wk B g' := by
    refine ⟨g1', ?_⟩; rw [← phiR_diff B a b j g' hge g2'.le]; omega
  have : g' ≤ g := Nat.le_findGreatest g2'.le hP'
  omega

lemma phiR_card (B : Finset (Fin N)) (a b j : ℕ) (hj : 1 ≤ j) (hb : b ≤ N) (hE : Ev B a b j) :
    ((phiR B a b j).card : ℤ) = N - B.card + j := by
  obtain ⟨g1, g2, g3⟩ := gR_facts B a b j hj hb hE
  have h1 := sum_sg (phiR B a b j)
  have h2 := sum_sg B
  have hd := Wk_diff B (gR B a b j) b g2.le
  have e : ∀ q : Fin N, sg (phiR B a b j) q =
      2 * (if gR B a b j ≤ q.val ∧ q.val < b then sg B q else 0) - sg B q := by
    intro q
    simp only [sg, phiR, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hw : gR B a b j ≤ q.val ∧ q.val < b <;> by_cases hq : q ∈ B <;> simp [hw, hq]
  simp_rw [e] at h1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hd, g3, h2] at h1
  linarith

lemma refl_count (m a b j : ℕ) (hj : 1 ≤ j) (hb : b ≤ N) :
    ((Finset.powersetCard m (Finset.univ : Finset (Fin N))).filter (fun B => Ev B a b j)).card ≤
      N.choose (m - j) := by
  by_cases hmN : m ≤ N
  swap
  · rw [Finset.powersetCard_eq_empty.mpr (by simpa using hmN)]; simp
  calc _ ≤ (Finset.powersetCard (N - m + j) (Finset.univ : Finset (Fin N))).card := by
        apply Finset.card_le_card_of_injOn (fun B => phiR B a b j)
        · intro B hB
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hB
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          show (phiR B a b j).card = N - m + j
          have := phiR_card B a b j hj hb hB.2
          have hm : B.card ≤ N := by
            have := Finset.card_le_univ B; simpa using this
          rw [hB.1.2] at this hm
          omega
        · intro B hB B' hB' e
          rw [Finset.mem_coe, Finset.mem_filter] at hB hB'
          have hg : gR B a b j = gR B' a b j := by
            rw [← gR_phi B a b j hj hb hB.2, ← gR_phi B' a b j hj hb hB'.2]
            simp only at e; rw [e]
          simp only at e
          ext q
          have h1 : q ∈ phiR B a b j ↔ q ∈ phiR B' a b j := by rw [e]
          unfold phiR at h1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
          rw [hg] at h1
          tauto
    _ = N.choose (N - m + j) := by simp
    _ ≤ N.choose (m - j) := by
        by_cases hjm : j ≤ m
        · rw [Nat.choose_symm_of_eq_add (show N = (N - m + j) + (m - j) by omega)]
        · rw [Nat.choose_eq_zero_of_lt (show N < N - m + j by omega)]; exact Nat.zero_le _

end Refl

section SumC
open Classical

variable {N : ℕ}

lemma sum_cross (m k : ℕ) (hk : k ≤ N) (hm : 2 * m ≤ N) :
    ∑ B ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
      (B.filter (fun p => ¬((p.val < k) ↔ (fm B p < k)))).card ≤
      ∑ j ∈ Finset.Icc 1 m, 2 * N.choose (m - j) := by
  set P := Finset.powersetCard m (Finset.univ : Finset (Fin N))
  have h1 : ∀ B ∈ P, (B.filter (fun p => ¬((p.val < k) ↔ (fm B p < k)))).card ≤
      ∑ j ∈ Finset.Icc 1 m, ((if Ev B 0 k j then 1 else 0) + (if Ev B k N j then 1 else 0)) := by
    intro B hB
    rw [Finset.mem_powersetCard] at hB
    have := cross_card B (by rw [hB.2]; exact hm) k hk
    rw [hB.2] at this
    rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
    exact this
  calc _ ≤ ∑ B ∈ P, ∑ j ∈ Finset.Icc 1 m, ((if Ev B 0 k j then 1 else 0) + (if Ev B k N j then 1 else 0)) :=
        Finset.sum_le_sum h1
    _ = ∑ j ∈ Finset.Icc 1 m, ((P.filter (fun B => Ev B 0 k j)).card + (P.filter (fun B => Ev B k N j)).card) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
    _ ≤ _ := by
        apply Finset.sum_le_sum; intro j hj
        rw [Finset.mem_Icc] at hj
        have a1 : (P.filter (fun B => Ev B 0 k j)).card ≤ N.choose (m - j) :=
          refl_count (N := N) m 0 k j hj.1 hk
        have a2 : (P.filter (fun B => Ev B k N j)).card ≤ N.choose (m - j) :=
          refl_count (N := N) m k N j hj.1 le_rfl
        omega

end SumC

section Anal
open Classical

variable {N : ℕ}

noncomputable def fN (B : Finset (Fin N)) (p : Fin N) : Fin N := if h : fm B p < N then ⟨fm B p, h⟩ else p

lemma fN_val (B : Finset (Fin N)) (p : Fin N) (hp : p ∈ B) (hm : 2 * B.card ≤ N) :
    (fN B p).val = fm B p := by
  unfold fN; rw [dif_pos (fm_lt B p hp hm)]

lemma kcount (v : Fin N → ℝ) (hv : Monotone v) (t : ℝ) (p : Fin N) :
    v p ≤ t ↔ p.val < (Finset.univ.filter (fun q => v q ≤ t)).card := by
  constructor
  · intro hp
    have : Finset.Iic p ⊆ Finset.univ.filter (fun q => v q ≤ t) := by
      intro q hq
      rw [Finset.mem_Iic] at hq
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, le_trans (hv hq) hp⟩
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this
    omega
  · intro hp
    by_contra hc
    push Not at hc
    have : Finset.univ.filter (fun q => v q ≤ t) ⊆ Finset.Iio p := by
      intro q hq
      rw [Finset.mem_filter] at hq
      rw [Finset.mem_Iio]
      by_contra hpq
      push Not at hpq
      have := hv hpq
      linarith [hq.2]
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this
    omega

lemma ind_eq_k (v : Fin N → ℝ) (hv : Monotone v) (t : ℝ) (p : Fin N) :
    ind (v p) t = if p.val < (Finset.univ.filter (fun q => v q ≤ t)).card then 1 else 0 := by
  unfold ind
  by_cases h : v p ≤ t
  · rw [if_pos h, if_pos ((kcount v hv t p).mp h)]
  · rw [if_neg h, if_neg (fun h' => h ((kcount v hv t p).mpr h'))]

lemma cross_sum_eq (v : Fin N → ℝ) (hv : Monotone v) (B : Finset (Fin N)) (hm : 2 * B.card ≤ N) (t : ℝ) :
    ∑ p ∈ B, |ind (v p) t - ind (v (fN B p)) t| =
      ((B.filter (fun p => ¬((p.val < (Finset.univ.filter (fun q => v q ≤ t)).card) ↔
        (fm B p < (Finset.univ.filter (fun q => v q ≤ t)).card)))).card : ℝ) := by
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl; intro p hp
  rw [ind_eq_k v hv t p, ind_eq_k v hv t (fN B p), fN_val B p hp hm]
  set k := (Finset.univ.filter (fun q => v q ≤ t)).card
  by_cases h1 : p.val < k <;> by_cases h2 : fm B p < k <;> simp [h1, h2]

lemma Fin_card_filter_le (S : Finset (Fin N)) : S.card ≤ N := by
  have := Finset.card_le_univ S; simpa using this

lemma total_v (m : ℕ) (hm : 2 * m ≤ N) (v : Fin N → ℝ) (hv : Monotone v)
    (hv01 : ∀ p, v p ∈ Set.Icc (0:ℝ) 1) :
    ∑ B ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)), ∑ p ∈ B, |v p - v (fN B p)| ≤
      ∑ j ∈ Finset.Icc 1 m, 2 * (N.choose (m - j) : ℝ) := by
  set P := Finset.powersetCard m (Finset.univ : Finset (Fin N))
  have hint : ∀ B ∈ P, ∀ p ∈ B, Integrable (fun t => |ind (v p) t - ind (v (fN B p)) t|) unif :=
    fun B _ p _ => abs_ind_sub_integrable _ _
  calc ∑ B ∈ P, ∑ p ∈ B, |v p - v (fN B p)|
      = ∑ B ∈ P, ∑ p ∈ B, ∫ t, |ind (v p) t - ind (v (fN B p)) t| ∂unif := by
        apply Finset.sum_congr rfl; intro B _; apply Finset.sum_congr rfl; intro p _
        exact abs_eq_int _ _ (hv01 _) (hv01 _)
    _ = ∫ t, ∑ B ∈ P, ∑ p ∈ B, |ind (v p) t - ind (v (fN B p)) t| ∂unif := by
        rw [integral_finsetSum _ (fun B hB => integrable_finsetSum _ (fun p hp => hint B hB p hp))]
        apply Finset.sum_congr rfl; intro B hB
        rw [integral_finsetSum _ (fun p hp => hint B hB p hp)]
    _ ≤ ∫ _t, ∑ j ∈ Finset.Icc 1 m, 2 * (N.choose (m - j) : ℝ) ∂unif := by
        apply integral_mono (integrable_finsetSum _ (fun B hB => integrable_finsetSum _
          (fun p hp => hint B hB p hp))) (integrable_const _)
        intro t
        simp only
        have hc : ∀ B ∈ P, ∑ p ∈ B, |ind (v p) t - ind (v (fN B p)) t| =
            ((B.filter (fun p => ¬((p.val < (Finset.univ.filter (fun q => v q ≤ t)).card) ↔
              (fm B p < (Finset.univ.filter (fun q => v q ≤ t)).card)))).card : ℝ) := by
          intro B hB
          rw [Finset.mem_powersetCard] at hB
          exact cross_sum_eq v hv B (by rw [hB.2]; exact hm) t
        rw [Finset.sum_congr rfl hc]
        have := sum_cross (N := N) m (Finset.univ.filter (fun q => v q ≤ t)).card
          (Fin_card_filter_le _) hm
        exact_mod_cast this
    _ = ∑ j ∈ Finset.Icc 1 m, 2 * (N.choose (m - j) : ℝ) := by simp

end Anal

section CostP
open Classical

lemma cost_perm {m n : ℕ} (h : m ≤ n) (u : Fin (m + n) → ℝ) (π σ : Equiv.Perm (Fin (m + n)))
    (B T : Finset (Fin (m + n))) (hB : B.card = m) (hT : ∀ p, σ p ∈ T ↔ p ∈ B)
    (hπ1 : ∀ i, π (Fin.castAdd n i) ∈ T) (hπ2 : ∀ j, π (Fin.natAdd m j) ∉ T) :
    matchingCost (fun i => u (π (Fin.castAdd n i))) (fun j => u (π (Fin.natAdd m j))) ≤
      ∑ p ∈ B, |u (σ p) - u (σ (fN B p))| := by
  have hm : 2 * B.card ≤ m + n := by omega
  set pI : Fin m → Fin (m + n) := fun i => σ.symm (π (Fin.castAdd n i)) with hpI
  have hpB : ∀ i, pI i ∈ B := by
    intro i; rw [← hT]; simp only [hpI, Equiv.apply_symm_apply]; exact hπ1 i
  have hqB : ∀ i, fN B (pI i) ∉ B := by
    intro i hc
    apply fm_notin B (pI i) (hpB i) hm
    have : fN B (pI i) = ⟨fm B (pI i), fm_lt B (pI i) (hpB i) hm⟩ := Fin.ext (fN_val B _ (hpB i) hm)
    rw [← this]; exact hc
  set c : Fin m → Fin (m + n) := fun i => π.symm (σ (fN B (pI i))) with hc
  have hcm : ∀ i, m ≤ (c i).val := by
    intro i
    by_contra hlt
    push Not at hlt
    have e1 : c i = Fin.castAdd n ⟨(c i).val, hlt⟩ := Fin.ext (by simp)
    have := hπ1 ⟨(c i).val, hlt⟩
    rw [← e1] at this
    simp only [hc, Equiv.apply_symm_apply] at this
    exact hqB i ((hT _).mp this)
  have hlt : ∀ i : Fin m, (c i).val - m < n := by
    intro i; have := (c i).2; have := i.2; omega
  let e : Fin m → Fin n := fun i => ⟨(c i).val - m, hlt i⟩
  have hne : ∀ i, Fin.natAdd m (e i) = c i := by
    intro i; apply Fin.ext; simp only [Fin.natAdd, e]; have := hcm i; omega
  have einj : Function.Injective e := by
    intro i i' hii
    have h1 : c i = c i' := by rw [← hne, ← hne, hii]
    simp only [hc, EmbeddingLike.apply_eq_iff_eq] at h1
    have h2 : fm B (pI i) = fm B (pI i') := by
      rw [← fN_val B _ (hpB i) hm, ← fN_val B _ (hpB i') hm, h1]
    have h3 := fm_inj B hm _ _ (hpB i) (hpB i') h2
    simp only [hpI, EmbeddingLike.apply_eq_iff_eq] at h3
    exact Fin.castAdd_injective m n h3
  refine le_trans (matchingCost_le _ _ ⟨e, einj⟩) (le_of_eq ?_)
  simp only [Function.Embedding.coeFn_mk]
  apply Finset.sum_bij (fun i _ => pI i)
  · intro i _; exact hpB i
  · intro i _ i' _ hii
    simp only [hpI, EmbeddingLike.apply_eq_iff_eq] at hii
    exact Fin.castAdd_injective m n hii
  · intro p hp
    have hpT := (hT p).mpr hp
    set d := π.symm (σ p)
    have hdm : d.val < m := by
      by_contra hge
      push Not at hge
      have e1 : d = Fin.natAdd m ⟨d.val - m, by have := d.2; omega⟩ := Fin.ext (by simp; omega)
      have := hπ2 ⟨d.val - m, by have := d.2; omega⟩
      rw [← e1] at this
      simp only [d, Equiv.apply_symm_apply] at this
      exact this hpT
    refine ⟨⟨d.val, hdm⟩, Finset.mem_univ _, ?_⟩
    have e1 : Fin.castAdd n ⟨d.val, hdm⟩ = d := Fin.ext (by simp)
    simp only [hpI, e1, d, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  · intro i _
    rw [hne i]
    simp only [hc, hpI, Equiv.apply_symm_apply]

end CostP

section Final
open Classical

lemma exists_perm {m n : ℕ} (T : Finset (Fin (m + n))) (hT : T.card = m) :
    ∃ π : Equiv.Perm (Fin (m + n)), (∀ i, π (Fin.castAdd n i) ∈ T) ∧ (∀ j, π (Fin.natAdd m j) ∉ T) := by
  have c1 : Fintype.card {x // x ∈ T} = m := by simp [hT]
  have c2 : Fintype.card {x // ¬ (x ∈ T)} = n := by
    rw [Fintype.card_subtype_compl, c1]; simp
  let eT : Fin m ≃ {x // x ∈ T} := (Fintype.equivFinOfCardEq c1).symm
  let eTc : Fin n ≃ {x // ¬ (x ∈ T)} := (Fintype.equivFinOfCardEq c2).symm
  refine ⟨(finSumFinEquiv.symm.trans (Equiv.sumCongr eT eTc)).trans (Equiv.sumCompl (fun x => x ∈ T)), ?_, ?_⟩
  · intro i
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (eT i).2
  · intro j
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.sumCompl_apply_inr]
    exact (eTc j).2

lemma mp_perm {N : ℕ} (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun u : Fin N → ℝ => fun c => u (π c))
      (Measure.pi fun _ => unif) (Measure.pi fun _ => unif) := by
  have := measurePreserving_piCongrLeft (α := fun _ : Fin N => ℝ) (fun _ => unif) π.symm
  convert this using 1
  funext u c
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  simp

end Final

lemma int_perm {N : ℕ} (π : Equiv.Perm (Fin N)) (G : (Fin N → ℝ) → ℝ) :
    ∫ u, G (fun c => u (π c)) ∂(Measure.pi fun _ : Fin N => unif) =
      ∫ u, G u ∂(Measure.pi fun _ : Fin N => unif) := by
  have he : MeasurableEmbedding (fun u : Fin N → ℝ => fun c => u (π c)) := by
    have := (MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) π.symm).measurableEmbedding
    convert this using 1
    funext u c
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    simp
  exact (mp_perm π).integral_comp he G

/-- The random-walk-bridge upper bound. -/
lemma bridge_upper {m n : ℕ} (h : m ≤ n) : expectedCost m n ≤ bridgeBound m n := by
  classical
  rw [expectedCost_eq]
  set μ := (Measure.pi fun _ : Fin (m + n) => unif) with hμ
  set G : (Fin (m + n) → ℝ) → ℝ := fun u =>
    matchingCost (fun i => u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j)) with hG
  set P := Finset.powersetCard m (Finset.univ : Finset (Fin (m + n))) with hP
  let πF : Finset (Fin (m + n)) → Equiv.Perm (Fin (m + n)) := fun T =>
    if hT : T.card = m then Classical.choose (exists_perm T hT) else 1
  have πF1 : ∀ T, T.card = m → ∀ i, πF T (Fin.castAdd n i) ∈ T := by
    intro T hT i; simp only [πF, dif_pos hT]; exact (Classical.choose_spec (exists_perm T hT)).1 i
  have πF2 : ∀ T, T.card = m → ∀ j, πF T (Fin.natAdd m j) ∉ T := by
    intro T hT j; simp only [πF, dif_pos hT]; exact (Classical.choose_spec (exists_perm T hT)).2 j
  set K : ℝ := ∑ j ∈ Finset.Icc 1 m, 2 * ((m + n).choose (m - j) : ℝ) with hK
  have hGi : Integrable G μ := cost_integrable h
  have hint : ∀ π : Equiv.Perm (Fin (m + n)), Integrable (fun u => G (fun c => u (π c))) μ :=
    fun π => (mp_perm π).integrable_comp_of_integrable hGi
  have heq : ∀ π : Equiv.Perm (Fin (m + n)), ∫ u, G (fun c => u (π c)) ∂μ = ∫ u, G u ∂μ :=
    fun π => int_perm π G
  haveI : IsProbabilityMeasure unif := ⟨by simp [unif]⟩
  have hpt : ∀ᵐ u ∂μ, ∑ T ∈ P, G (fun c => u (πF T c)) ≤ K := by
    filter_upwards [ae_cube (N := m + n)] with u hu
    set σ := Tuple.sort u
    have hv : Monotone (fun p => u (σ p)) := Tuple.monotone_sort u
    have hv01 : ∀ p, u (σ p) ∈ Set.Icc (0:ℝ) 1 := fun p => hu _
    have step : ∀ T ∈ P, G (fun c => u (πF T c)) ≤
        ∑ p ∈ T.map σ.symm.toEmbedding, |u (σ p) - u (σ (fN (T.map σ.symm.toEmbedding) p))| := by
      intro T hT
      have hTc : T.card = m := (Finset.mem_powersetCard.mp hT).2
      exact cost_perm h u (πF T) σ (T.map σ.symm.toEmbedding) T (by simp [hTc])
        (fun p => by rw [Finset.mem_map_equiv]; simp) (πF1 T hTc) (πF2 T hTc)
    refine le_trans (Finset.sum_le_sum step) ?_
    have hre : ∑ T ∈ P, ∑ p ∈ T.map σ.symm.toEmbedding,
        |u (σ p) - u (σ (fN (T.map σ.symm.toEmbedding) p))| =
        ∑ B ∈ P, ∑ p ∈ B, |u (σ p) - u (σ (fN B p))| := by
      apply Finset.sum_nbij' (fun T => T.map σ.symm.toEmbedding) (fun B => B.map σ.toEmbedding)
      · intro T hT
        have hT' : T.card = m := by
          first
          | exact (Finset.mem_powersetCard.mp hT).2
          | exact (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT)).2
        have hgoal : T.map σ.symm.toEmbedding ∈ P := Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hT'⟩
        first | exact hgoal | exact Finset.mem_coe.mpr hgoal
      · intro T hT
        have hT' : T.card = m := by
          first
          | exact (Finset.mem_powersetCard.mp hT).2
          | exact (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT)).2
        have hgoal : T.map σ.toEmbedding ∈ P := Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hT'⟩
        first | exact hgoal | exact Finset.mem_coe.mpr hgoal
      · intro T _; simp [Finset.map_map]
      · intro T _; simp [Finset.map_map]
      · intro T _; rfl
    rw [hre, hK]
    exact total_v (N := m + n) m (by omega) _ hv hv01
  have hsum : ((m + n).choose m : ℝ) * ∫ u, G u ∂μ = ∫ u, ∑ T ∈ P, G (fun c => u (πF T c)) ∂μ := by
    rw [integral_finsetSum _ (fun T _ => hint (πF T))]
    simp_rw [heq]
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hle : ∫ u, ∑ T ∈ P, G (fun c => u (πF T c)) ∂μ ≤ K := by
    calc _ ≤ ∫ _u, K ∂μ := integral_mono_ae (integrable_finsetSum _ (fun T _ => hint (πF T)))
          (integrable_const _) hpt
      _ = K := by simp
  have hC : (0:ℝ) < ((m + n).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have e : K = 2 * ∑ j ∈ Finset.Icc 1 m, ((m + n).choose (m - j) : ℝ) := by rw [hK, Finset.mul_sum]
  unfold bridgeBound
  rw [← Finset.sum_div, mul_div_assoc', le_div_iff₀ hC, ← e]
  have : (∫ u, G u ∂μ) * ((m + n).choose m : ℝ) = ((m + n).choose m : ℝ) * ∫ u, G u ∂μ := mul_comm _ _
  linarith

end OMA.S_mo_484411

theorem OMA.solution : type_of% @OMA.S_mo_484411.main := by
  intro m n h
  exact ⟨OMA.S_mo_484411.lower_bound h,
    le_min (OMA.S_mo_484411.sqrt_upper h) (OMA.S_mo_484411.bridge_upper h),
    OMA.S_mo_484411.bridge_le m n h⟩
