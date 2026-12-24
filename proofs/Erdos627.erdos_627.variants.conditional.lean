import FormalConjectures.ErdosProblems.«627»

namespace OMA.E627
open SimpleGraph Filter Erdos627 Combinatorics.Diagonal
open scoped Asymptotics Topology

lemma indep_of_choose_le {n s t : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hclique : G.cliqueNum ≤ s) (hn : (s + t).choose s ≤ S.card) :
    ∃ T ⊆ S, T.card = t + 1 ∧ G.IsIndepSet (T : Set (Fin n)) := by
  classical
  have hram : ∀ s t, HasRamseyProperty ((s + t).choose s) (s + 1) (t + 1) := by
    intro s t; induction s generalizing t with
    | zero => rw [Nat.choose_zero_right]; exact hasRamseyProperty_one_left (t + 1)
    | succ s ihs =>
      induction t with
      | zero => rw [Nat.add_zero, Nat.choose_self]; exact hasRamseyProperty_one_right (s + 2)
      | succ t iht =>
        rw [show (s + 1) + (t + 1) = (s + (t + 1)) + 1 by omega, Nat.choose_succ_succ]
        rw [show (s + (t + 1)).choose (s + 1) = ((s + 1) + t).choose (s + 1) by congr 1; omega]
        intro m c V hV
        exact HasRamseyProperty.step (ihs (t + 1)) iht (Nat.choose_pos (by omega)) c V hV
  let c (e : Finset (Fin n)) : Bool := decide (¬ G.IsClique (e : Set (Fin n)))
  obtain ⟨T, _, hT, hmono⟩ | ⟨T, hTS, hT, hmono⟩ := hram s t c S hn
  · have hTc : G.IsClique (T : Set (Fin n)) := fun x hx y hy hxy => by
      simpa [c, isClique_pair, hxy] using hmono {x, y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (by simp [hxy])
    have := hTc.card_le_cliqueNum; omega
  · exact ⟨T, hTS, hT, fun x hx y hy hxy => by
      simpa [c, isClique_pair, hxy] using hmono {x, y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (by simp [hxy])⟩

lemma greedyColor {n m t : ℕ} (G : SimpleGraph (Fin n)) (ht : 1 ≤ t)
    (hlarge : ∀ S : Finset (Fin n), m ≤ S.card →
      ∃ T : Finset (Fin n), T ⊆ S ∧ t ≤ T.card ∧ G.IsIndepSet (T : Set (Fin n))) :
    G.chromaticNumber.toNat ≤ n / t + m := by
  classical
  let rec color (S : Finset (Fin n)) : (G.induce (S : Set (Fin n))).Colorable (S.card / t + m) := by
    by_cases hS : m ≤ S.card
    · obtain ⟨T, hTS, htT, hI⟩ := hlarge S hS
      let R := S \ T
      have hRT : R.card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hTS
      have hlt : R.card < S.card := by omega
      obtain ⟨c⟩ := color R
      let f (x : (S : Set (Fin n))) : Fin ((R.card / t + m) + 1) :=
        if hx : x.val ∈ T then Fin.last _ else (c ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩).castSucc
      have hdiv : R.card / t + 1 ≤ S.card / t := (Nat.le_div_iff_mul_le ht).mpr
        (by rw [Nat.add_mul, Nat.one_mul]; have := Nat.div_mul_le_self R.card t; omega)
      refine Colorable.mono (by omega) ⟨Coloring.mk f fun {x y} hxy => ?_⟩
      have hxy' : G.Adj x.val y.val := hxy
      by_cases hx : x.val ∈ T <;> by_cases hy : y.val ∈ T
      · exact ((hI hx hy hxy'.ne) hxy').elim
      · simp only [f, dif_pos hx, dif_neg hy]; exact (Fin.castSucc_ne_last _).symm
      · simp [f, hx, hy, Fin.castSucc_ne_last]
      · simp only [f, dif_neg hx, dif_neg hy]
        exact (Fin.castSucc_injective _).ne (c.valid (show (G.induce (R : Set (Fin n))).Adj ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩ ⟨y.val, Finset.mem_sdiff.mpr ⟨y.property, hy⟩⟩ from hxy'))
    · exact Colorable.mono (by simpa using (Nat.le_of_lt (Nat.lt_of_not_ge hS)).trans (Nat.le_add_left m (S.card / t)))
        (G.induce (S : Set (Fin n))).colorable_of_fintype
  termination_by S.card
  let U : Finset (Fin n) := Finset.univ
  have h := (color U).of_hom
    ({ toFun := fun x => ⟨x, Finset.mem_univ x⟩, map_rel' := id } : G →g G.induce (U : Set (Fin n)))
  exact ENat.toNat_le_of_le_natCast (by simpa [U] using h.chromaticNumber_le)

lemma indep_of_ramsey_le {n w t : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hw : G.cliqueNum ≤ w) (hs : classicalRamsey (w + 1) (t + 1) ≤ S.card) :
    ∃ T ⊆ S, T.card = t + 1 ∧ G.IsIndepSet (T : Set (Fin n)) := by
  classical
  let good := {m : ℕ | ∀ H : SimpleGraph (Fin m),
    (completeGraph (Fin (w + 1))).IsContained H ∨ (completeGraph (Fin (t + 1))).IsContained Hᶜ}
  have hex : good.Nonempty := ⟨(w + t).choose w, fun H => by
    by_cases h : H.cliqueNum ≤ w
    · obtain ⟨T, _, hc, hi⟩ := indep_of_choose_le (t := t) H Finset.univ h (by simp)
      exact Or.inr ((Hᶜ.not_cliqueFree_iff_top_isContained _).mp (IsNClique.not_cliqueFree ⟨H.isClique_compl.mpr hi, hc⟩))
    · obtain ⟨T, hT⟩ := H.exists_isNClique_cliqueNum
      exact Or.inl ((H.not_cliqueFree_iff_top_isContained _).mp fun hf => hT.not_cliqueFree (CliqueFree.mono (by omega) hf))⟩
  let R := classicalRamsey (w + 1) (t + 1)
  have hr : R ∈ good := Nat.sInf_mem hex
  let i : Fin R ↪ Fin n := ((Fin.castLEEmb hs).trans S.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype (· ∈ S))
  let H := G.comap i
  rcases hr H with h | h
  · obtain ⟨U, hU⟩ := not_forall_not.mp h.not_cliqueFree
    have hc : G.IsClique ((U.map i : Finset (Fin n)) : Set (Fin n)) := fun a ha b hb hab => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
      exact hU.isClique hx hy fun e => hab (congrArg i e)
    have hbad := hc.card_le_cliqueNum; rw [Finset.card_map, hU.card_eq] at hbad; omega
  · obtain ⟨U, hU⟩ := not_forall_not.mp h.not_cliqueFree
    refine ⟨U.map i, fun a ha => ?_, by simpa [Finset.card_map] using hU.card_eq, fun a ha b hb hab => ?_⟩
    · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha; exact (S.equivFin.symm ((Fin.castLEEmb hs) x)).property
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
      exact (H.isClique_compl.mp hU.isClique) hx hy fun e => hab (congrArg i e)

lemma lower_bound (ℓ : ℝ)
    (hlim : Tendsto (fun k : ℕ ↦ Real.logb 2 (diagonalRamsey k : ℝ) / (k : ℝ)) atTop (𝓝 ℓ)) :
    ∀ c : ℝ, c < ℓ ^ 2 → ∀ᶠ n : ℕ in atTop,
      c < maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2) := by
  have hℓ : 0 ≤ ℓ := ge_of_tendsto hlim (.of_forall fun k =>
    div_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos (by norm_num)).le) (Nat.cast_nonneg _))
  intro c hc
  by_cases hc0 : c < 0
  · exact .of_forall fun n => hc0.trans_le (div_nonneg (le_ciSup_of_le (Set.finite_range _).bddAbove (⊥ : SimpleGraph (Fin n)) (by positivity)) (by positivity))
  have hcpos : 0 ≤ c := le_of_not_gt hc0
  obtain ⟨a, hca, haℓ⟩ := exists_between ((Real.sqrt_lt hcpos hℓ).mpr hc)
  obtain ⟨b, hab, hbℓ⟩ := exists_between haℓ
  have ha : 0 < a := (Real.sqrt_nonneg c).trans_lt hca
  let L (n : ℕ) := Real.logb 2 n
  let K (n : ℕ) := ⌊L n / a⌋₊
  have htK : Tendsto K atTop atTop :=
    tendsto_nat_floor_atTop.comp (((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop).atTop_div_const ha)
  filter_upwards [(hlim.comp htK) (eventually_gt_nhds hbℓ),
    (tendsto_natCast_atTop_atTop.comp htK) (eventually_gt_atTop (a / (b - a))),
    eventually_gt_atTop (1 : ℕ)] with n hg hlk hn
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hL : 0 < L n := Real.logb_pos (by norm_num) (by exact_mod_cast hn)
  have hk : 0 < (K n : ℝ) := (div_pos ha (sub_pos.mpr hab)).trans hlk
  have hlo : (K n : ℝ) * a ≤ L n := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hL.le ha.le))
  have hhi : L n < ((K n : ℝ) + 1) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have hlog : L n < Real.logb 2 (diagonalRamsey (K n)) := by
    have hlk' : a / (b - a) < (K n : ℝ) := hlk
    have := (div_lt_iff₀ (sub_pos.mpr hab)).mp hlk'
    have := (lt_div_iff₀ hk).mp hg; nlinarith
  have hr : n < diagonalRamsey (K n) := by
    have hR0 : diagonalRamsey (K n) ≠ 0 := fun h => by rw [h] at hlog; simp at hlog; linarith
    exact_mod_cast (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hnr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR0))).mp hlog
  have hratio : (n : ℝ) / (K n : ℝ) ^ 2 ≤ maxChromaticCliqueRatio n := by
    classical
    obtain ⟨G, hbad⟩ := not_forall.mp (fun h : ∀ G : SimpleGraph (Fin n),
      (completeGraph (Fin (K n))).IsContained G ∨ (completeGraph (Fin (K n))).IsContained Gᶜ => not_le_of_gt hr (Nat.sInf_le h))
    obtain ⟨hG, hGc⟩ := not_or.mp hbad
    have clf : ∀ H : SimpleGraph (Fin n), ¬ (completeGraph (Fin (K n))).IsContained H → H.cliqueNum ≤ K n := fun H hH => by
      by_contra! hlt
      obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
      exact hs.not_cliqueFree (CliqueFree.mono hlt.le (by_contra fun hf => hH ((H.not_cliqueFree_iff_top_isContained _).1 hf)))
    have h1 : ∀ H : SimpleGraph (Fin n), 1 ≤ H.cliqueNum := fun H => by
      simpa using (show H.IsClique (({⟨0, by omega⟩} : Finset (Fin n)) : Set (Fin n)) by simp).card_le_cliqueNum
    have hα : 0 < G.indepNum := (by decide : 0 < 1).trans_le (by simpa using h1 Gᶜ)
    have hχ : G.chromaticNumber ≠ ⊤ := chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_of_fintype⟩
    have hcolor := card_div_indepNum_le_chromaticNumber (G := G)
    rw [← ENat.natCast_toNat hχ] at hcolor
    have hnn := (div_le_iff₀ (show 0 < (G.indepNum : ℚ≥0) by exact_mod_cast hα)).mp
      (Nat.ceil_le.mp (by simpa [Nat.card_eq_fintype_card] using hcolor))
    have hnk : (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * K n := by
      exact_mod_cast (show n ≤ G.chromaticNumber.toNat * G.indepNum by exact_mod_cast hnn).trans
        (Nat.mul_le_mul_left _ (by simpa using clf Gᶜ hGc))
    refine le_ciSup_of_le (Set.finite_range _).bddAbove G ?_
    rw [div_le_div_iff₀ (sq_pos_of_pos hk) (by exact_mod_cast h1 G)]
    have hcG : (G.cliqueNum : ℝ) ≤ K n := by exact_mod_cast clf G hG
    calc (n : ℝ) * G.cliqueNum ≤ (n : ℝ) * K n := by gcongr
      _ ≤ ((G.chromaticNumber.toNat : ℝ) * K n) * K n := by gcongr
      _ = _ := by ring
  have hal : a ≤ L n / (K n : ℝ) := (le_div_iff₀ hk).mpr (by linarith)
  calc c < a ^ 2 := (Real.sqrt_lt hcpos ha.le).mp hca
    _ ≤ (L n / (K n : ℝ)) ^ 2 := by gcongr
    _ = ((n : ℝ) / (K n : ℝ) ^ 2) / ((n : ℝ) / L n ^ 2) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hratio (div_nonneg hnr.le (sq_nonneg _))

lemma rectangleCutoff {ℓ d b r : ℝ} (hd : 0 < d) (hb : 0 < b) (hlb : ℓ < b)
    (hr : 0 < r) (hrd : b * d < r)
    (hrect : ∀ s t k : ℕ, s * t ≤ k ^ 2 → classicalRamsey s t ≤ diagonalRamsey k)
    (hlim : Tendsto (fun k : ℕ => Real.logb 2 (diagonalRamsey k : ℝ) / k) atTop (𝓝 ℓ)) :
    ∀ᶠ n : ℕ in atTop, ∀ w t : ℕ, 1 ≤ w → 1 ≤ t → (w : ℝ) * t ≤ (d * Real.logb 2 n) ^ 2 →
      ((w + t).choose w : ℝ) ≤ (n : ℝ) ^ r ∨ (classicalRamsey (w + 1) (t + 1) : ℝ) ≤ (n : ℝ) ^ r := by
  let e := r / b
  have he : d < e := (lt_div_iff₀ hb).mpr (by linarith)
  let g := (e + d) / (2 * d)
  have hg : 1 < g := (lt_div_iff₀ (by positivity : 0 < 2 * d)).mpr (by linarith)
  have hgd : 0 < e - g * d := by
    have : g * d = (e + d) / 2 := by dsimp [g]; field_simp
    linarith
  let K := ⌈1 / (g - 1)⌉₊
  let L (n : ℕ) := Real.logb 2 n
  have hL : Tendsto L atTop atTop := (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  let k (n : ℕ) := ⌊e * L n⌋₊
  have hk : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp (hL.const_mul_atTop (hd.trans he))
  have hpoly : ∀ᶠ n : ℕ in atTop, (2 * (d * L n) ^ 2) ^ K ≤ (n : ℝ) ^ r := by
    let B := 2 * (d / Real.log 2) ^ 2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hB : 0 < B := by dsimp [B]; positivity
    filter_upwards [((isLittleO_log_rpow_rpow_atTop ((2 * K : ℕ) : ℝ) hr).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show 0 < 1 / B ^ K by positivity)] with n hn
    have := Real.log_natCast_nonneg n
    change ‖Real.log (n : ℝ) ^ ((2 * K : ℕ) : ℝ)‖ ≤ (1 / B ^ K) * ‖(n : ℝ) ^ r‖ at hn
    rw [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div_mul_eq_div] at hn
    rw [show 2 * (d * L n) ^ 2 = B * (Real.log n) ^ 2 by dsimp [B, L, Real.logb]; ring, mul_pow, ← pow_mul]
    simpa [mul_comm] using (le_div_iff₀ (pow_pos hB K)).mp hn
  filter_upwards [hpoly, hk.eventually (hlim.eventually_lt_const hlb), hk.eventually_ge_atTop 1,
    (hL.const_mul_atTop hgd).eventually_ge_atTop 1, eventually_ge_atTop 2] with n hpoly hD hk1 hgap hn w t hw ht hwt
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 := zero_lt_one.trans hn1
  have hlpos : 0 < L n := Real.logb_pos (by norm_num) hn1
  by_cases hsmall : w ≤ K ∨ t ≤ K
  · left
    have hcs : (w + t).choose w ≤ (2 * (w * t)) ^ K := by
      have : w ≤ w * t := Nat.le_mul_of_pos_right _ ht
      have : t ≤ w * t := Nat.le_mul_of_pos_left _ hw
      refine le_trans ?_ (Nat.pow_le_pow_left (by omega : w + t ≤ 2 * (w * t)) K)
      rcases hsmall with h | h
      · exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right (by omega) h)
      · rw [Nat.choose_symm_add]; exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right (by omega) h)
    exact (by exact_mod_cast hcs : ((w + t).choose w : ℝ) ≤ (2 * ((w : ℝ) * t)) ^ K).trans
      ((pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hwt (by norm_num : (0 : ℝ) ≤ 2)) K).trans hpoly)
  · push Not at hsmall
    have step (u : ℕ) (hu : K < u) : (u : ℝ) + 1 ≤ g * u := by
      have := (div_le_iff₀ (sub_pos.mpr hg)).mp ((Nat.le_ceil _).trans (by exact_mod_cast hu.le : (K : ℝ) ≤ u))
      linarith
    have hfloor : g * (d * L n) ≤ k n := by
      have := Nat.lt_floor_add_one (e * L n); change 1 ≤ (e - g * d) * L n at hgap
      change g * (d * L n) ≤ (⌊e * L n⌋₊ : ℝ); linarith
    have hnat : (w + 1) * (t + 1) ≤ (k n) ^ 2 := by
      have : ((w : ℝ) + 1) * ((t : ℝ) + 1) ≤ ((k n : ℕ) : ℝ) ^ 2 := calc
        _ ≤ (g * w) * (g * t) := mul_le_mul (step w hsmall.1) (step t hsmall.2) (by positivity) (by positivity)
        _ = g ^ 2 * ((w : ℝ) * t) := by ring
        _ ≤ g ^ 2 * (d * L n) ^ 2 := mul_le_mul_of_nonneg_left hwt (sq_nonneg _)
        _ = (g * (d * L n)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hfloor 2
      exact_mod_cast this
    right
    refine (by exact_mod_cast hrect (w + 1) (t + 1) (k n) hnat : ((classicalRamsey (w + 1) (t + 1) : ℕ) : ℝ) ≤ diagonalRamsey (k n)).trans ?_
    rcases eq_or_ne (diagonalRamsey (k n)) 0 with hzero | hpos
    · rw [hzero, Nat.cast_zero]; positivity
    refine (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos)) (Real.rpow_pos_of_pos hn0 r)).mp ?_
    rw [Real.logb_rpow_eq_mul_logb_of_pos hn0]
    have hlog := (div_lt_iff₀ (by exact_mod_cast hk1 : (0 : ℝ) < k n)).mp hD
    calc _ ≤ b * k n := hlog.le
      _ ≤ b * (e * L n) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hb.le
      _ = r * Real.logb 2 n := by dsimp [e, L]; field_simp

theorem main : type_of% @Erdos627.erdos_627.variants.conditional := by
  intro ℓ hR hlim
  refine tendsto_order.mpr ⟨lower_bound ℓ hlim, fun b0 hb0 => ?_⟩
  classical
  let ε := (b0 - ℓ ^ 2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let A := Real.sqrt (ℓ ^ 2 + ε / 2)
  let b := (max 0 ℓ + A) / 2
  let d := 1 / A
  let r := (b / A + 1) / 2
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hAsq : A ^ 2 = ℓ ^ 2 + ε / 2 := Real.sq_sqrt (by positivity)
  have hℓA : ℓ < A := by nlinarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hbA : b < A := by dsimp [b]; linarith [max_lt hA hℓA]
  have hℓb : ℓ < b := by dsimp [b]; linarith [le_max_right 0 ℓ]
  have hd : 0 < d := one_div_pos.mpr hA
  have hf : b / A < 1 := (div_lt_one hA).mpr hbA
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hrd : b * d < r := by dsimp [r, d]; rw [mul_one_div]; linarith
  have hnrm : 1 / d ^ 2 + ε / 2 = ℓ ^ 2 + ε := by dsimp [d]; rw [div_pow]; field_simp; linarith
  have htail : ∀ᶠ n : ℕ in atTop, (⌈(n : ℝ) ^ r⌉₊ : ℝ) ≤ (ε / 2) * ((n : ℝ) / Real.logb 2 n ^ 2) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    filter_upwards [((isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr hr1)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show 0 < (ε / 2) * Real.log 2 ^ 2 / 2 by positivity),
      eventually_ge_atTop 2] with n hn hn2
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hnp := zero_lt_one.trans hn1
    change ‖Real.log (n : ℝ) ^ (2 : ℝ)‖ ≤ (ε / 2) * Real.log 2 ^ 2 / 2 * ‖(n : ℝ) ^ (1 - r)‖ at hn
    rw [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnp.le _)] at hn
    have hc : (⌈(n : ℝ) ^ r⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ r := by
      have := Nat.ceil_lt_add_one (Real.rpow_nonneg hnp.le r); have := Real.one_le_rpow hn1.le hr.le; linarith
    have hrat : Real.logb 2 n ^ 2 ≤ (ε / 2 / 2) * (n : ℝ) ^ (1 - r) := by
      rw [Real.logb, div_pow, div_le_iff₀ (sq_pos_of_pos hlog2)]; linarith
    rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos (Real.logb_pos (by norm_num) hn1))]
    calc _ ≤ (2 * (n : ℝ) ^ r) * ((ε / 2 / 2) * (n : ℝ) ^ (1 - r)) := mul_le_mul hc hrat (sq_nonneg _) (by positivity)
      _ = (ε / 2) * ((n : ℝ) ^ r * (n : ℝ) ^ (1 - r)) := by ring
      _ = (ε / 2) * n := by rw [← Real.rpow_add hnp, show r + (1 - r) = 1 by ring, Real.rpow_one]
  filter_upwards [rectangleCutoff hd hb hℓb hr hrd hR hlim, htail, eventually_ge_atTop 2] with n hcut htl hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) hn1
  refine ((div_le_iff₀ (div_pos (by linarith) (sq_pos_of_pos hlog))).mpr (ciSup_le fun G => ?_)).trans_lt (show ℓ ^ 2 + ε < b0 by dsimp [ε]; linarith)
  have hw : 0 < G.cliqueNum := by
    change 1 ≤ G.cliqueNum
    simpa using (show G.IsClique (({⟨0, by omega⟩} : Finset (Fin n)) : Set (Fin n)) by simp).card_le_cliqueNum
  rw [← hnrm]
  let L := Real.logb 2 n
  let t := ⌊(d * L) ^ 2 / G.cliqueNum⌋₊
  let m := ⌈(n : ℝ) ^ r⌉₊
  have hw' : (0 : ℝ) < G.cliqueNum := Nat.cast_pos.mpr hw
  have hwt : (G.cliqueNum : ℝ) * t ≤ (d * L) ^ 2 := by
    rw [mul_comm]; exact (le_div_iff₀ hw').mp (Nat.floor_le (div_nonneg (sq_nonneg _) hw'.le))
  have hcap : G.chromaticNumber.toNat ≤ n / (t + 1) + m := by
    rcases eq_or_ne t 0 with ht0 | ht
    · rw [ht0]
      have hcol : G.chromaticNumber.toNat ≤ n := ENat.toNat_le_of_le_natCast (by simpa using G.colorable_of_fintype.chromaticNumber_le)
      simpa using hcol.trans (Nat.le_add_right _ _)
    refine greedyColor G (by omega : 1 ≤ t + 1) fun S hS => ?_
    have hSn : (n : ℝ) ^ r ≤ S.card := (Nat.le_ceil _).trans (by exact_mod_cast hS)
    obtain ⟨T, hTS, hcard, hI⟩ : ∃ T ⊆ S, T.card = t + 1 ∧ G.IsIndepSet (T : Set (Fin n)) :=
      (hcut G.cliqueNum t hw (Nat.pos_of_ne_zero ht) hwt).elim
        (fun h => indep_of_choose_le G S le_rfl (by exact_mod_cast h.trans hSn))
        (fun h => indep_of_ramsey_le G S le_rfl (by exact_mod_cast h.trans hSn))
    exact ⟨T, hTS, hcard.ge, hI⟩
  have hcolor : (G.chromaticNumber.toNat : ℝ) ≤ (n : ℝ) / (t + 1) + m := calc
    _ ≤ ((n / (t + 1) + m : ℕ) : ℝ) := by exact_mod_cast hcap
    _ ≤ _ := by push_cast; gcongr; exact_mod_cast Nat.cast_div_le (α := ℝ) (m := n) (n := t + 1)
  have hunit : (d * L) ^ 2 ≤ ((t : ℝ) + 1) * G.cliqueNum := ((div_lt_iff₀ hw').mp (Nat.lt_floor_add_one _)).le
  have hmain : ((n : ℝ) / ((t : ℝ) + 1)) / G.cliqueNum ≤ (1 / d ^ 2) * ((n : ℝ) / L ^ 2) := calc
    _ = (n : ℝ) / (((t : ℝ) + 1) * G.cliqueNum) := div_div _ _ _
    _ ≤ (n : ℝ) / (d * L) ^ 2 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hunit
    _ = _ := by field_simp
  have hmdiv : (m : ℝ) / G.cliqueNum ≤ (ε / 2) * ((n : ℝ) / L ^ 2) :=
    (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hw)).trans htl
  calc (G.chromaticNumber.toNat : ℝ) / G.cliqueNum ≤ ((n : ℝ) / ((t : ℝ) + 1) + m) / G.cliqueNum := by gcongr
    _ ≤ _ := by rw [add_div, add_mul]; exact add_le_add hmain hmdiv

end OMA.E627

theorem OMA.solution : type_of% @Erdos627.erdos_627.variants.conditional := OMA.E627.main
