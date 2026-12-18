import OMAReductions.R_wp_hadwiger_conjecture_R1_H1_R1

-- Step proof built on the merged parent proof proofs/wp-hadwiger-conjecture.R1.H1.lean by @jguo0513-gif
-- (Levi's theorem): its body is reused unchanged below (final theorem renamed OMA.reusedParent).

-- Step wp-hadwiger-conjecture.R1.H1: hypothesis H1 of reduction wp-hadwiger-conjecture.R1
-- Credit: @jguo0513-gif
-- Proof of Levi's theorem (1955): every planar convex body is covered by 4 smaller homothets,
-- and by 3 smaller homothets unless it is a parallelogram.

namespace OMA.P_wp_hadwiger_conjecture_R1_H1

open OMA.S_wp_hadwiger_conjecture

abbrev P2 := Fin 2 → ℝ

private def unitSquare : Set P2 := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

private lemma ext_P2 {x y : P2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1

private lemma mem_interior_iff_ball {K : Set P2} {x : P2} :
    x ∈ interior K ↔ ∃ δ : ℝ, 0 < δ ∧ Metric.ball x δ ⊆ K := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]

/-! ### 1. Affine equivalences and invariance -/

private noncomputable def mkLinear (a b d e : ℝ) (hdet : a * e - b * d ≠ 0) : P2 ≃ₗ[ℝ] P2 where
  toFun p := ![a * p 0 + b * p 1, d * p 0 + e * p 1]
  invFun q := ![(e * q 0 - b * q 1) / (a * e - b * d), (-d * q 0 + a * q 1) / (a * e - b * d)]
  map_add' p q := by
    apply ext_P2 <;> simp [Pi.add_apply] <;> ring
  map_smul' r p := by
    apply ext_P2 <;> simp [smul_eq_mul] <;> ring
  left_inv p := by
    apply ext_P2
    · change (e * (a * p 0 + b * p 1) - b * (d * p 0 + e * p 1)) / (a * e - b * d) = p 0
      rw [div_eq_iff hdet]; ring
    · change (-d * (a * p 0 + b * p 1) + a * (d * p 0 + e * p 1)) / (a * e - b * d) = p 1
      rw [div_eq_iff hdet]; ring
  right_inv q := by
    apply ext_P2
    · change a * ((e * q 0 - b * q 1) / (a * e - b * d)) +
        b * ((-d * q 0 + a * q 1) / (a * e - b * d)) = q 0
      calc
        a * ((e * q 0 - b * q 1) / (a * e - b * d)) +
            b * ((-d * q 0 + a * q 1) / (a * e - b * d))
          = (a * (e * q 0 - b * q 1) + b * (-d * q 0 + a * q 1)) / (a * e - b * d) := by ring
        _ = q 0 := by rw [div_eq_iff hdet]; ring
    · change d * ((e * q 0 - b * q 1) / (a * e - b * d)) +
        e * ((-d * q 0 + a * q 1) / (a * e - b * d)) = q 1
      calc
        d * ((e * q 0 - b * q 1) / (a * e - b * d)) +
            e * ((-d * q 0 + a * q 1) / (a * e - b * d))
          = (d * (e * q 0 - b * q 1) + e * (-d * q 0 + a * q 1)) / (a * e - b * d) := by ring
        _ = q 1 := by rw [div_eq_iff hdet]; ring

private noncomputable def mkAffine (a b c d e f : ℝ) (hdet : a * e - b * d ≠ 0) : P2 ≃ᵃ[ℝ] P2 :=
  (mkLinear a b d e hdet).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ P2 ![c, f])

private lemma mkAffine_apply_zero (a b c d e f : ℝ) (hdet : a * e - b * d ≠ 0) (p : P2) :
    mkAffine a b c d e f hdet p 0 = a * p 0 + b * p 1 + c := by
  simp [mkAffine, mkLinear, vadd_eq_add]
  ring

private lemma mkAffine_apply_one (a b c d e f : ℝ) (hdet : a * e - b * d ≠ 0) (p : P2) :
    mkAffine a b c d e f hdet p 1 = d * p 0 + e * p 1 + f := by
  simp [mkAffine, mkLinear, vadd_eq_add]
  ring

private lemma affineEquiv_apply_eq (f : P2 ≃ᵃ[ℝ] P2) (x : P2) :
    f x = f.linear x + f 0 := by
  have h := f.map_vadd (0 : P2) x
  rw [vadd_eq_add, add_zero, vadd_eq_add] at h
  exact h

private lemma affineEquiv_continuous (f : P2 ≃ᵃ[ℝ] P2) : Continuous f := by
  have h : (f : P2 → P2) = fun x => f.linear x + f 0 := funext (affineEquiv_apply_eq f)
  rw [h]
  exact f.linear.toLinearMap.continuous_of_finiteDimensional.add continuous_const

private noncomputable def affineHomeo (f : P2 ≃ᵃ[ℝ] P2) : P2 ≃ₜ P2 where
  toEquiv := f.toEquiv
  continuous_toFun := affineEquiv_continuous f
  continuous_invFun := affineEquiv_continuous f.symm

private lemma isCompact_affineEquiv (f : P2 ≃ᵃ[ℝ] P2) {K : Set P2} (hc : IsCompact K) :
    IsCompact (f '' K) :=
  hc.image (affineEquiv_continuous f)

private lemma convex_affineEquiv (f : P2 ≃ᵃ[ℝ] P2) {K : Set P2} (hv : Convex ℝ K) :
    Convex ℝ (f '' K) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hv hx hy ha hb hab, ?_⟩
  rw [affineEquiv_apply_eq f (a • x + b • y), affineEquiv_apply_eq f x, affineEquiv_apply_eq f y,
    map_add, map_smul, map_smul]
  have h0 : a • f 0 + b • f 0 = f 0 := by rw [← add_smul, hab, one_smul]
  calc
    a • f.linear x + b • f.linear y + f 0
      = a • f.linear x + b • f.linear y + (a • f 0 + b • f 0) := by rw [h0]
    _ = a • (f.linear x + f 0) + b • (f.linear y + f 0) := by
          simp only [smul_add]; abel

private lemma interior_affineEquiv (f : P2 ≃ᵃ[ℝ] P2) (K : Set P2) :
    interior (f '' K) = f '' interior K :=
  ((affineHomeo f).image_interior K).symm

private lemma interior_nonempty_affineEquiv (f : P2 ≃ᵃ[ℝ] P2) {K : Set P2}
    (hi : (interior K).Nonempty) : (interior (f '' K)).Nonempty := by
  rw [interior_affineEquiv]
  exact hi.image f

private lemma coveredBy_affineEquiv_mp (f : P2 ≃ᵃ[ℝ] P2) {K : Set P2} {m : ℕ}
    (h : CoveredBy K m) : CoveredBy (f '' K) m := by
  rcases h with ⟨s, v, hs, hcov⟩
  refine ⟨s, fun i => f.linear (v i) + (1 - s i) • f 0, hs, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.1 (hcov hy)
  refine Set.mem_iUnion.2 ⟨i, f x, ⟨x, hx, rfl⟩, ?_⟩
  change s i • f x + (f.linear (v i) + (1 - s i) • f 0) = f (s i • x + v i)
  rw [affineEquiv_apply_eq f (s i • x + v i), affineEquiv_apply_eq f x, map_add, map_smul]
  simp only [smul_add, sub_smul, one_smul]
  abel

private lemma coveredBy_affineEquiv (f : P2 ≃ᵃ[ℝ] P2) {K : Set P2} {m : ℕ} :
    CoveredBy (f '' K) m ↔ CoveredBy K m := by
  constructor
  · intro h
    have h' := coveredBy_affineEquiv_mp f.symm h
    rwa [Set.image_image, show (fun x => f.symm (f x)) = id from funext f.symm_apply_apply,
      Set.image_id] at h'
  · exact coveredBy_affineEquiv_mp f

private lemma isParallelepiped_affineEquiv (f : P2 ≃ᵃ[ℝ] P2) {K : Set P2} :
    IsParallelepiped (f '' K) ↔ IsParallelepiped K := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.trans f.symm, ?_⟩
    have h1 : f.symm '' (f '' K) = K := by
      rw [Set.image_image]; simp
    rw [← h1, hg, Set.image_image]
    rfl
  · rintro ⟨g, rfl⟩
    exact ⟨g.trans f, by rw [Set.image_image]; rfl⟩

private lemma coveredBy_mono {K : Set P2} {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (h : CoveredBy K m) : CoveredBy K n := by
  rcases h with ⟨s, v, hs, hcov⟩
  let g : Fin n → Fin m := fun i => if hi : i.val < m then ⟨i.val, hi⟩ else ⟨0, hm⟩
  refine ⟨fun i => s (g i), fun i => v (g i), fun i => hs (g i), ?_⟩
  intro y hy
  obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.1 (hcov hy)
  refine Set.mem_iUnion.2 ⟨⟨i.val, lt_of_lt_of_le i.isLt hmn⟩, x, hx, ?_⟩
  have hg : g ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ = i := by
    simp [g, i.isLt]
  dsimp only
  rw [hg]

/-! ### 2. The unit square: covered by 4 copies, not by 3 -/

private lemma coveredBy_unitSquare_four : CoveredBy unitSquare 4 := by
  let v : Fin 4 → P2 := ![ ![0, 0], ![1 / 4, 0], ![0, 1 / 4], ![1 / 4, 1 / 4] ]
  refine ⟨fun _ => 3 / 4, v, fun _ => by norm_num, ?_⟩
  intro y hy
  have hy0 := hy 0
  have hy1 := hy 1
  simp only [Set.mem_Icc] at hy0 hy1
  by_cases h0 : y 0 ≤ 1 / 2
  · by_cases h1 : y 1 ≤ 1 / 2
    · refine Set.mem_iUnion.2 ⟨0, ![4 / 3 * y 0, 4 / 3 * y 1], ?_, ?_⟩
      · apply forall_fin2 <;> simp <;> constructor <;> linarith
      · apply ext_P2 <;> simp [v, Pi.add_apply, smul_eq_mul] <;> ring
    · refine Set.mem_iUnion.2 ⟨2, ![4 / 3 * y 0, 4 / 3 * (y 1 - 1 / 4)], ?_, ?_⟩
      · apply forall_fin2 <;> simp <;> constructor <;> linarith
      · apply ext_P2 <;> simp [v, Pi.add_apply, smul_eq_mul] <;> ring
  · by_cases h1 : y 1 ≤ 1 / 2
    · refine Set.mem_iUnion.2 ⟨1, ![4 / 3 * (y 0 - 1 / 4), 4 / 3 * y 1], ?_, ?_⟩
      · apply forall_fin2 <;> simp <;> constructor <;> linarith
      · apply ext_P2 <;> simp [v, Pi.add_apply, smul_eq_mul] <;> ring
    · refine Set.mem_iUnion.2 ⟨3, ![4 / 3 * (y 0 - 1 / 4), 4 / 3 * (y 1 - 1 / 4)], ?_, ?_⟩
      · apply forall_fin2 <;> simp <;> constructor <;> linarith
      · apply ext_P2 <;> simp [v, Pi.add_apply, smul_eq_mul] <;> ring

private lemma not_coveredBy_unitSquare_three : ¬ CoveredBy unitSquare 3 := by
  rintro ⟨s, v, hs, hcov⟩
  let c : Fin 4 → P2 := ![ ![0, 0], ![1, 0], ![0, 1], ![1, 1] ]
  have hc_mem : ∀ k : Fin 4, c k ∈ unitSquare := by
    intro k i; fin_cases k <;> fin_cases i <;> simp [c]
  have hpick : ∀ k : Fin 4, ∃ i : Fin 3, ∃ x ∈ unitSquare, s i • x + v i = c k := by
    intro k
    obtain ⟨i, x, hx, he⟩ := Set.mem_iUnion.1 (hcov (hc_mem k))
    exact ⟨i, x, hx, he⟩
  choose idx x hx he using hpick
  obtain ⟨j, k, hjk, hidx⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by decide)
  have hdiff : ∃ coord : Fin 2, |c j coord - c k coord| = 1 := by
    fin_cases j <;> fin_cases k <;> simp_all [c]
  obtain ⟨coord, hcoord⟩ := hdiff
  have hj := congrFun (he j) coord
  have hk := congrFun (he k) coord
  rw [hidx] at hj
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj hk
  have hx1 := hx j coord
  have hx2 := hx k coord
  simp only [Set.mem_Icc] at hx1 hx2
  have hs0 := (hs (idx k)).1
  have hs1 := (hs (idx k)).2
  have hsub : c j coord - c k coord = s (idx k) * (x j coord - x k coord) := by linarith
  have habs : |x j coord - x k coord| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hlt : |c j coord - c k coord| < 1 := by
    rw [hsub, abs_mul, abs_of_pos hs0]
    nlinarith
  linarith

/-! ### 3. Illumination implies covering by smaller homothets -/

private def Illuminates (K : Set P2) {m : ℕ} (d : Fin m → P2) : Prop :=
  ∀ p ∈ K, ∃ (i : Fin m) (t : ℝ), 0 < t ∧ p + t • d i ∈ interior K

private lemma combo_mem_interior {K : Set P2} (hv : Convex ℝ K) {p q : P2}
    (hp : p ∈ K) (hq : q ∈ interior K) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (1 - r) • p + r • q ∈ interior K := by
  rcases hr1.eq_or_lt with rfl | hrlt
  · simpa using hq
  · rw [mem_interior_iff_ball] at hq ⊢
    obtain ⟨δ, hδ, hball⟩ := hq
    refine ⟨r * δ, mul_pos hr0 hδ, fun y hy => ?_⟩
    rw [Metric.mem_ball] at hy
    let q' : P2 := q + r⁻¹ • (y - ((1 - r) • p + r • q))
    have hq'_ball : q' ∈ Metric.ball q δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : q' - q = r⁻¹ • (y - ((1 - r) • p + r • q)) := by simp [q']
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr0)]
      rw [dist_eq_norm] at hy
      calc
        r⁻¹ * ‖y - ((1 - r) • p + r • q)‖ < r⁻¹ * (r * δ) := by gcongr
        _ = δ := by field_simp [hr0.ne']
    have hq'_mem : q' ∈ K := hball hq'_ball
    have hy_eq : (1 - r) • p + r • q' = y := by
      dsimp only [q']
      rw [smul_add, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
      abel
    rw [← hy_eq]
    exact hv hp hq'_mem (by linarith) (by linarith) (by ring)

private lemma exists_uniform_step {K : Set P2} (hc : IsCompact K) (hv : Convex ℝ K)
    {m : ℕ} {d : Fin m → P2} (hill : Illuminates K d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ K, ∃ i : Fin m, p + ε • d i ∈ interior K := by
  let U : ℕ → Set P2 := fun n =>
    ⋃ i : Fin m, (fun x => x + ((1 : ℝ) / ((n : ℝ) + 1)) • d i) ⁻¹' interior K
  have hU_open : ∀ n, IsOpen (U n) := fun n =>
    isOpen_iUnion fun i => isOpen_interior.preimage (continuous_id.add continuous_const)
  have hU_cov : K ⊆ ⋃ n : ℕ, U n := by
    intro p hp
    obtain ⟨i, t, ht, hpt⟩ := hill p hp
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
    refine Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨i, ?_⟩⟩
    change p + ((1 : ℝ) / ((n : ℝ) + 1)) • d i ∈ interior K
    let r : ℝ := ((1 : ℝ) / ((n : ℝ) + 1)) / t
    have hr0 : 0 < r := div_pos (by positivity) ht
    have hr1 : r ≤ 1 := (div_le_one ht).2 hn.le
    have heq : (1 - r) • p + r • (p + t • d i) = p + ((1 : ℝ) / ((n : ℝ) + 1)) • d i := by
      rw [smul_add, smul_smul, sub_smul, one_smul]
      have hrt : r * t = 1 / ((n : ℝ) + 1) := div_mul_cancel₀ _ ht.ne'
      rw [hrt]; abel
    rw [← heq]
    exact combo_mem_interior hv hp hpt hr0 hr1
  obtain ⟨F, hF⟩ := hc.elim_finite_subcover U hU_open hU_cov
  let N : ℕ := F.sup id
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun p hp => ?_⟩
  obtain ⟨n, hnF, hpn⟩ := Set.mem_iUnion₂.1 (hF hp)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hpn
  change p + ((1 : ℝ) / ((n : ℝ) + 1)) • d i ∈ interior K at hi
  have hnN : n ≤ N := Finset.le_sup (f := id) hnF
  let r : ℝ := ((n : ℝ) + 1) / ((N : ℝ) + 1)
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
    linarith
  have heq : (1 - r) • p + r • (p + ((1 : ℝ) / ((n : ℝ) + 1)) • d i) =
      p + ((1 : ℝ) / ((N : ℝ) + 1)) • d i := by
    rw [smul_add, smul_smul, sub_smul, one_smul]
    have hrm : r * (1 / ((n : ℝ) + 1)) = 1 / ((N : ℝ) + 1) := by
      dsimp only [r]; field_simp
    rw [hrm]; abel
  refine ⟨i, ?_⟩
  rw [← heq]
  exact combo_mem_interior hv hp hi hr0 hr1

private lemma coveredBy_of_interior_translates {K : Set P2} (hc : IsCompact K) (hv : Convex ℝ K)
    (h0 : (0 : P2) ∈ interior K) {m : ℕ} {w : Fin m → P2}
    (hcov : ∀ p ∈ K, ∃ i : Fin m, p + w i ∈ interior K) : CoveredBy K m := by
  let sk : ℕ → ℝ := fun k => ((k : ℝ) + 1) / ((k : ℝ) + 2)
  have hsk_pos : ∀ k, 0 < sk k := fun k => by dsimp only [sk]; positivity
  have hsk_lt : ∀ k, sk k < 1 := fun k => by
    dsimp only [sk]; rw [div_lt_one (by positivity)]; linarith
  let V : ℕ → Set P2 := fun k =>
    ⋃ i : Fin m, (fun x => (sk k)⁻¹ • (x + w i)) ⁻¹' interior K
  have hV_open : ∀ k, IsOpen (V k) := fun k =>
    isOpen_iUnion fun i =>
      isOpen_interior.preimage (by fun_prop)
  have hV_cov : K ⊆ ⋃ k : ℕ, V k := by
    intro p hp
    obtain ⟨i, hi⟩ := hcov p hp
    set y : P2 := p + w i
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hi
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hδ (show 0 < ‖y‖ + 1 by positivity))
    refine Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨i, ?_⟩⟩
    change (sk k)⁻¹ • y ∈ interior K
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : (sk k)⁻¹ • y - y = ((1 : ℝ) / ((k : ℝ) + 1)) • y := by
      have hs : (sk k)⁻¹ - 1 = 1 / ((k : ℝ) + 1) := by
        dsimp only [sk]; field_simp; ring
      rw [← hs, sub_smul, one_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hlt : 1 / ((k : ℝ) + 1) * (‖y‖ + 1) < δ :=
      (lt_div_iff₀ (show 0 < ‖y‖ + 1 by positivity)).1 hk
    have hnn : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    nlinarith
  obtain ⟨G, hG⟩ := hc.elim_finite_subcover V hV_open hV_cov
  let M : ℕ := G.sup id
  refine ⟨fun _ => sk M, fun i => -w i, fun _ => ⟨hsk_pos M, hsk_lt M⟩, ?_⟩
  intro p hp
  obtain ⟨k, hkG, hpk⟩ := Set.mem_iUnion₂.1 (hG hp)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hpk
  change (sk k)⁻¹ • (p + w i) ∈ interior K at hi
  have hkM : k ≤ M := Finset.le_sup (f := id) hkG
  have hsk_le : sk k ≤ sk M := by
    dsimp only [sk]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
    nlinarith
  let r : ℝ := sk k / sk M
  have hr0 : 0 ≤ r := div_nonneg (hsk_pos k).le (hsk_pos M).le
  have hr1 : r ≤ 1 := (div_le_one (hsk_pos M)).2 hsk_le
  refine Set.mem_iUnion.2 ⟨i, (sk M)⁻¹ • (p + w i), ?_, ?_⟩
  · have heq : (1 - r) • (0 : P2) + r • ((sk k)⁻¹ • (p + w i)) = (sk M)⁻¹ • (p + w i) := by
      rw [smul_zero, zero_add, smul_smul]
      congr 1
      dsimp only [r]
      field_simp [(hsk_pos k).ne', (hsk_pos M).ne']
    rw [← heq]
    exact hv (interior_subset h0) (interior_subset hi) (by linarith) hr0 (by ring)
  · dsimp only
    rw [smul_smul, mul_inv_cancel₀ (hsk_pos M).ne', one_smul]
    abel

private lemma coveredBy_of_illuminates {K : Set P2} (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) {m : ℕ} {d : Fin m → P2} (hill : Illuminates K d) :
    CoveredBy K m := by
  obtain ⟨z, hz⟩ := hi
  let T : P2 ≃ᵃ[ℝ] P2 := AffineEquiv.constVAdd ℝ P2 (-z)
  rw [← coveredBy_affineEquiv T]
  have hc' := isCompact_affineEquiv T hc
  have hv' := convex_affineEquiv T hv
  have h0' : (0 : P2) ∈ interior (T '' K) := by
    rw [interior_affineEquiv]
    exact ⟨z, hz, by simp [T, vadd_eq_add]⟩
  have hill' : Illuminates (T '' K) d := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, t, ht, hpt⟩ := hill p hp
    refine ⟨i, t, ht, ?_⟩
    rw [interior_affineEquiv]
    refine ⟨p + t • d i, hpt, ?_⟩
    simp [T, vadd_eq_add]; abel
  obtain ⟨ε, hε, hstep⟩ := exists_uniform_step hc' hv' hill'
  exact coveredBy_of_interior_translates hc' hv' h0' (w := fun i => ε • d i) hstep

/-! ### 4. Three-direction sector partition -/

private lemma not_illuminates_three_dirs {K : Set P2} (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) {ε : ℝ} (hε : 0 < ε) {p : P2}
    (hnot : ¬ ∃ (i : Fin 3) (t : ℝ), 0 < t ∧
      p + t • (![ ![1, -ε], ![-1, -ε], ![0, 1] ] : Fin 3 → P2) i ∈ interior K) :
    (∀ q ∈ K, p 0 ≤ q 0 ∧ p 1 + ε * p 0 ≤ q 1 + ε * q 0) ∨
    (∀ q ∈ K, q 0 ≤ p 0 ∧ p 1 - ε * p 0 ≤ q 1 - ε * q 0) ∨
    (∀ q ∈ K, q 1 - p 1 ≤ -ε * |q 0 - p 0|) := by
  let d : Fin 3 → P2 := ![ ![1, -ε], ![-1, -ε], ![0, 1] ]
  have hno : ∀ (i : Fin 3) (t : ℝ), 0 < t → p + t • d i ∉ interior K := fun i t ht h =>
    hnot ⟨i, t, ht, h⟩
  have hp_not_int : p ∉ interior K := by
    intro hpi
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hpi
    let t : ℝ := δ / (‖d 0‖ + 1)
    have ht : 0 < t := div_pos hδ (by positivity)
    have hmem : p + t • d 0 ∈ interior K := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht]
      have h1 : t * (‖d 0‖ + 1) = δ := div_mul_cancel₀ _ (by positivity)
      nlinarith
    exact hno 0 t ht hmem
  have hray0 : ∀ z ∈ interior K, ¬ (0 < z 0 - p 0 ∧ (z 1 - p 1) + ε * (z 0 - p 0) = 0) := by
    rintro z hz ⟨hu, hv0⟩
    have heq : p + (z 0 - p 0) • d 0 = z := by
      apply ext_P2 <;> simp [d, Pi.add_apply, smul_eq_mul] <;> linarith
    exact hno 0 (z 0 - p 0) hu (by rw [heq]; exact hz)
  have hray1 : ∀ z ∈ interior K, ¬ (z 0 - p 0 < 0 ∧ (z 1 - p 1) - ε * (z 0 - p 0) = 0) := by
    rintro z hz ⟨hu, hv0⟩
    have heq : p + (p 0 - z 0) • d 1 = z := by
      apply ext_P2 <;> simp [d, Pi.add_apply, smul_eq_mul] <;> linarith
    exact hno 1 (p 0 - z 0) (by linarith) (by rw [heq]; exact hz)
  have hray2 : ∀ z ∈ interior K, ¬ (z 0 - p 0 = 0 ∧ 0 < z 1 - p 1) := by
    rintro z hz ⟨hu, hv0⟩
    have heq : p + (z 1 - p 1) • d 2 = z := by
      apply ext_P2 <;> simp [d, Pi.add_apply, smul_eq_mul] <;> linarith
    exact hno 2 (z 1 - p 1) hv0 (by rw [heq]; exact hz)
  have hne_zero : ∀ z ∈ interior K, ¬ (z 0 - p 0 = 0 ∧ z 1 - p 1 = 0) := by
    rintro z hz ⟨h0, h1⟩
    have hzp : z = p := ext_P2 (by linarith) (by linarith)
    exact hp_not_int (hzp ▸ hz)
  let S1 (z : P2) : Prop := 0 < z 0 - p 0 ∧ 0 < (z 1 - p 1) + ε * (z 0 - p 0)
  let S2 (z : P2) : Prop := z 0 - p 0 < 0 ∧ 0 < (z 1 - p 1) - ε * (z 0 - p 0)
  let S3 (z : P2) : Prop := (z 1 - p 1) + ε * (z 0 - p 0) < 0 ∧ (z 1 - p 1) - ε * (z 0 - p 0) < 0
  have hpart : ∀ z ∈ interior K, S1 z ∨ S2 z ∨ S3 z := by
    intro z hz
    rcases lt_trichotomy (z 0 - p 0) 0 with hu | hu | hu
    · rcases lt_trichotomy ((z 1 - p 1) - ε * (z 0 - p 0)) 0 with h1 | h1 | h1
      · right; right; exact ⟨by nlinarith, h1⟩
      · exact (hray1 z hz ⟨hu, h1⟩).elim
      · right; left; exact ⟨hu, h1⟩
    · rcases lt_trichotomy (z 1 - p 1) 0 with h1 | h1 | h1
      · right; right; exact ⟨by nlinarith, by nlinarith⟩
      · exact (hne_zero z hz ⟨hu, h1⟩).elim
      · exact (hray2 z hz ⟨hu, h1⟩).elim
    · rcases lt_trichotomy ((z 1 - p 1) + ε * (z 0 - p 0)) 0 with h1 | h1 | h1
      · right; right; exact ⟨h1, by nlinarith⟩
      · exact (hray0 z hz ⟨hu, h1⟩).elim
      · left; exact ⟨hu, h1⟩
  have hno13 : ∀ z₁ ∈ interior K, ∀ z₂ ∈ interior K, S1 z₁ → ¬ S3 z₂ := by
    intro z₁ hz₁ z₂ hz₂ h1 h3
    have h1u : 0 < z₁ 0 - p 0 := h1.1
    set L1 := (z₁ 1 - p 1) + ε * (z₁ 0 - p 0)
    set L2 := (z₂ 1 - p 1) + ε * (z₂ 0 - p 0)
    have hL1 : 0 < L1 := h1.2
    have hL2 : L2 < 0 := h3.1
    let r : ℝ := L1 / (L1 - L2)
    have hr0 : 0 < r := div_pos hL1 (by linarith)
    have hr1 : r < 1 := (div_lt_one (by linarith)).2 (by linarith)
    let w : P2 := (1 - r) • z₁ + r • z₂
    have hw : w ∈ interior K := hv.interior hz₁ hz₂ (by linarith) hr0.le (by ring)
    have hwL : (w 1 - p 1) + ε * (w 0 - p 0) = 0 := by
      have h0 : w 0 - p 0 = (1 - r) * (z₁ 0 - p 0) + r * (z₂ 0 - p 0) := by
        simp [w, Pi.add_apply, smul_eq_mul]; ring
      have h1' : w 1 - p 1 = (1 - r) * (z₁ 1 - p 1) + r * (z₂ 1 - p 1) := by
        simp [w, Pi.add_apply, smul_eq_mul]; ring
      have hcomb : (w 1 - p 1) + ε * (w 0 - p 0) = (1 - r) * L1 + r * L2 := by
        rw [h0, h1']; dsimp only [L1, L2]; ring
      rw [hcomb]; dsimp only [r]; field_simp [show L1 - L2 ≠ 0 by linarith]; ring
    rcases lt_trichotomy (w 0 - p 0) 0 with hwu | hwu | hwu
    · have hden : 0 < (z₁ 0 - p 0) - (w 0 - p 0) := by linarith
      let t : ℝ := (z₁ 0 - p 0) / ((z₁ 0 - p 0) - (w 0 - p 0))
      have ht0 : 0 < t := div_pos h1u hden
      have ht1 : t < 1 := (div_lt_one hden).2 (by linarith)
      let w' : P2 := (1 - t) • z₁ + t • w
      have hw' : w' ∈ interior K := hv.interior hz₁ hw (by linarith) ht0.le (by ring)
      have hw'0 : w' 0 - p 0 = 0 := by
        have hlin : w' 0 - p 0 = (1 - t) * (z₁ 0 - p 0) + t * (w 0 - p 0) := by
          simp [w', Pi.add_apply, smul_eq_mul]; ring
        rw [hlin]; dsimp only [t]
        field_simp [hden.ne']; ring
      have hw'1 : 0 < w' 1 - p 1 := by
        have hlin : (w' 1 - p 1) + ε * (w' 0 - p 0) =
            (1 - t) * L1 + t * ((w 1 - p 1) + ε * (w 0 - p 0)) := by
          simp only [w', Pi.add_apply, Pi.smul_apply, smul_eq_mul, L1]; ring
        rw [hw'0, hwL, mul_zero, add_zero, mul_zero, add_zero] at hlin
        nlinarith [hL1, ht1]
      exact hray2 w' hw' ⟨hw'0, hw'1⟩
    · exact hne_zero w hw ⟨hwu, by rw [hwu, mul_zero, add_zero] at hwL; exact hwL⟩
    · exact hray0 w hw ⟨hwu, hwL⟩
  have hno23 : ∀ z₁ ∈ interior K, ∀ z₂ ∈ interior K, S2 z₁ → ¬ S3 z₂ := by
    intro z₁ hz₁ z₂ hz₂ h2 h3
    have h2u : z₁ 0 - p 0 < 0 := h2.1
    set L1 := (z₁ 1 - p 1) - ε * (z₁ 0 - p 0)
    set L2 := (z₂ 1 - p 1) - ε * (z₂ 0 - p 0)
    have hL1 : 0 < L1 := h2.2
    have hL2 : L2 < 0 := h3.2
    let r : ℝ := L1 / (L1 - L2)
    have hr0 : 0 < r := div_pos hL1 (by linarith)
    have hr1 : r < 1 := (div_lt_one (by linarith)).2 (by linarith)
    let w : P2 := (1 - r) • z₁ + r • z₂
    have hw : w ∈ interior K := hv.interior hz₁ hz₂ (by linarith) hr0.le (by ring)
    have hwL : (w 1 - p 1) - ε * (w 0 - p 0) = 0 := by
      have hcomb : (w 1 - p 1) - ε * (w 0 - p 0) = (1 - r) * L1 + r * L2 := by
        simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, L1, L2]; ring
      rw [hcomb]; dsimp only [r]; field_simp [show L1 - L2 ≠ 0 by linarith]; ring
    rcases lt_trichotomy (w 0 - p 0) 0 with hwu | hwu | hwu
    · exact hray1 w hw ⟨hwu, hwL⟩
    · exact hne_zero w hw ⟨hwu, by rw [hwu, mul_zero, sub_zero] at hwL; exact hwL⟩
    · have hden : 0 < (w 0 - p 0) - (z₁ 0 - p 0) := by linarith
      let t : ℝ := (p 0 - z₁ 0) / ((w 0 - p 0) - (z₁ 0 - p 0))
      have ht0 : 0 < t := div_pos (by linarith) hden
      have ht1 : t < 1 := (div_lt_one hden).2 (by linarith)
      let w' : P2 := (1 - t) • z₁ + t • w
      have hw' : w' ∈ interior K := hv.interior hz₁ hw (by linarith) ht0.le (by ring)
      have hw'0 : w' 0 - p 0 = 0 := by
        have hlin : w' 0 - p 0 = (1 - t) * (z₁ 0 - p 0) + t * (w 0 - p 0) := by
          simp [w', Pi.add_apply, smul_eq_mul]; ring
        rw [hlin]; dsimp only [t]
        field_simp [hden.ne']; ring
      have hw'1 : 0 < w' 1 - p 1 := by
        have hlin : (w' 1 - p 1) - ε * (w' 0 - p 0) =
            (1 - t) * L1 + t * ((w 1 - p 1) - ε * (w 0 - p 0)) := by
          simp only [w', Pi.add_apply, Pi.smul_apply, smul_eq_mul, L1]; ring
        rw [hw'0, hwL, mul_zero, sub_zero, mul_zero, add_zero] at hlin
        nlinarith [hL1, ht1]
      exact hray2 w' hw' ⟨hw'0, hw'1⟩
  have hno12 : ∀ z₁ ∈ interior K, ∀ z₂ ∈ interior K, S1 z₁ → ¬ S2 z₂ := by
    intro z₁ hz₁ z₂ hz₂ h1 h2
    have h1u : 0 < z₁ 0 - p 0 := h1.1
    have h2u : z₂ 0 - p 0 < 0 := h2.1
    have hden : 0 < (z₁ 0 - p 0) - (z₂ 0 - p 0) := by linarith
    let r : ℝ := (z₁ 0 - p 0) / ((z₁ 0 - p 0) - (z₂ 0 - p 0))
    have hr0 : 0 < r := div_pos h1u hden
    have hr1 : r < 1 := (div_lt_one hden).2 (by linarith)
    let w : P2 := (1 - r) • z₁ + r • z₂
    have hw : w ∈ interior K := hv.interior hz₁ hz₂ (by linarith) hr0.le (by ring)
    have hw0 : w 0 - p 0 = 0 := by
      have hlin : w 0 - p 0 = (1 - r) * (z₁ 0 - p 0) + r * (z₂ 0 - p 0) := by
        simp [w, Pi.add_apply, smul_eq_mul]; ring
      rw [hlin]; dsimp only [r]
      field_simp [hden.ne']; ring
    rcases lt_trichotomy (w 1 - p 1) 0 with hw1 | hw1 | hw1
    · exact hno13 z₁ hz₁ w hw h1 ⟨by rw [hw0]; linarith, by rw [hw0]; linarith⟩
    · exact hne_zero w hw ⟨hw0, hw1⟩
    · exact hray2 w hw ⟨hw0, hw1⟩
  obtain ⟨z₀, hz₀⟩ := hi
  have limit_le : ∀ (φ : P2 → ℝ), (∀ x y r, φ ((1 - r) • x + r • y) = (1 - r) * φ x + r * φ y) →
      (∀ z ∈ interior K, φ z ≤ 0) → ∀ q ∈ K, φ q ≤ 0 := by
    intro φ hφ hall q hq
    by_contra hpos
    push Not at hpos
    let δ : ℝ := φ q
    have hδ : 0 < δ := hpos
    have h0 : φ z₀ ≤ 0 := hall z₀ hz₀
    let r : ℝ := δ / (2 * (δ - φ z₀))
    have hr0 : 0 < r := div_pos hδ (by linarith)
    have hr1 : r ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hmem : (1 - r) • q + r • z₀ ∈ interior K := combo_mem_interior hv hq hz₀ hr0 hr1
    have hle := hall _ hmem
    rw [hφ] at hle
    have hval : (1 - r) * δ + r * φ z₀ = δ / 2 := by
      dsimp only [r]; field_simp [show δ - φ z₀ ≠ 0 by linarith]; ring
    linarith
  rcases hpart z₀ hz₀ with hs1 | hs2 | hs3
  · left
    have hall : ∀ z ∈ interior K, S1 z := fun z hz => by
      rcases hpart z hz with h | h | h
      · exact h
      · exact (hno12 z₀ hz₀ z hz hs1 h).elim
      · exact (hno13 z₀ hz₀ z hz hs1 h).elim
    intro q hq
    constructor
    · have h := limit_le (fun x => p 0 - x 0) (fun x y r => by simp [Pi.add_apply]; ring)
        (fun z hz => by linarith [(hall z hz).1]) q hq
      linarith
    · have h := limit_le (fun x => (p 1 + ε * p 0) - (x 1 + ε * x 0))
        (fun x y r => by simp [Pi.add_apply]; ring)
        (fun z hz => by linarith [(hall z hz).2]) q hq
      linarith
  · right; left
    have hall : ∀ z ∈ interior K, S2 z := fun z hz => by
      rcases hpart z hz with h | h | h
      · exact (hno12 z hz z₀ hz₀ h hs2).elim
      · exact h
      · exact (hno23 z₀ hz₀ z hz hs2 h).elim
    intro q hq
    constructor
    · have h := limit_le (fun x => x 0 - p 0) (fun x y r => by simp [Pi.add_apply]; ring)
        (fun z hz => by linarith [(hall z hz).1]) q hq
      linarith
    · have h := limit_le (fun x => (p 1 - ε * p 0) - (x 1 - ε * x 0))
        (fun x y r => by simp [Pi.add_apply]; ring)
        (fun z hz => by linarith [(hall z hz).2]) q hq
      linarith
  · right; right
    have hall : ∀ z ∈ interior K, S3 z := fun z hz => by
      rcases hpart z hz with h | h | h
      · exact (hno13 z hz z₀ hz₀ h hs3).elim
      · exact (hno23 z hz z₀ hz₀ h hs3).elim
      · exact h
    intro q hq
    have h1 := limit_le (fun x => (x 1 - p 1) + ε * (x 0 - p 0))
      (fun x y r => by simp [Pi.add_apply]; ring)
      (fun z hz => (hall z hz).1.le) q hq
    have h2 := limit_le (fun x => (x 1 - p 1) - ε * (x 0 - p 0))
      (fun x y r => by simp [Pi.add_apply]; ring)
      (fun z hz => (hall z hz).2.le) q hq
    rcases le_or_gt 0 (q 0 - p 0) with hnn | hneg
    · rw [abs_of_nonneg hnn]; linarith
    · rw [abs_of_neg hneg]; linarith

/-! ### 5. Existence of a non-sharp supporting line -/

private def TopNonSharp (K : Set P2) : Prop :=
  ¬ ∃ (p : P2) (_ : p ∈ K) (ε : ℝ), 0 < ε ∧ ∀ q ∈ K, q 1 - p 1 ≤ -ε * |q 0 - p 0|

private lemma exists_smooth_top {K : Set P2} (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) :
    ∃ f : P2 ≃ᵃ[ℝ] P2,
      (∀ p ∈ f '' K, 0 ≤ p 1 ∧ p 1 ≤ 1) ∧
      (∃ p ∈ f '' K, p 1 = 0) ∧
      (∃ p ∈ f '' K, p 1 = 1) ∧
      TopNonSharp (f '' K) := by
  have hKne : K.Nonempty := hi.mono interior_subset
  let X : Set ℝ := (fun p : P2 => p 0) '' K
  let Y : Set ℝ := (fun p : P2 => p 1) '' K
  have hXc : IsCompact X := hc.image (continuous_apply 0)
  have hYc : IsCompact Y := hc.image (continuous_apply 1)
  have hXne : X.Nonempty := hKne.image _
  set a : ℝ := sInf X
  set b : ℝ := sSup X
  obtain ⟨pA, hpA, hpA0⟩ := hXc.sInf_mem hXne
  obtain ⟨pB, hpB, hpB0⟩ := hXc.sSup_mem hXne
  dsimp only at hpA0 hpB0
  have hab : a < b := by
    obtain ⟨z, hz⟩ := hi
    obtain ⟨δ, hδ, hball⟩ := mem_interior_iff_ball.1 hz
    let z1 : P2 := ![z 0 - δ / 2, z 1]
    let z2 : P2 := ![z 0 + δ / 2, z 1]
    have hz1 : z1 ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]
      apply forall_fin2
      · simp [z1, Real.norm_eq_abs, abs_of_pos hδ]; linarith
      · simp [z1, hδ])
    have hz2 : z2 ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]
      apply forall_fin2
      · simp [z2, Real.norm_eq_abs, abs_of_pos hδ]; linarith
      · simp [z2, hδ])
    have h1 : a ≤ z 0 - δ / 2 := csInf_le hXc.bddBelow ⟨z1, hz1, by simp [z1]⟩
    have h2 : z 0 + δ / 2 ≤ b := le_csSup hXc.bddAbove ⟨z2, hz2, by simp [z2]⟩
    linarith
  let slice (x : ℝ) : Set ℝ := {y : ℝ | ![x, y] ∈ K}
  have hslice_closed : ∀ x, IsClosed (slice x) := fun x =>
    hc.isClosed.preimage (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id])
  have hslice_bdd : ∀ x, BddAbove (slice x) := by
    intro x
    obtain ⟨M, hM⟩ := hYc.bddAbove
    exact ⟨M, fun y hy => hM ⟨![x, y], hy, by simp⟩⟩
  have hslice_ne : ∀ x ∈ Set.Ioo a b, (slice x).Nonempty := by
    intro x hx
    let r : ℝ := (x - a) / (b - a)
    have hr0 : 0 ≤ r := div_nonneg (by linarith [hx.1]) (by linarith)
    have hr1 : r ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hx.2])
    have hmem : (1 - r) • pA + r • pB ∈ K := hv hpA hpB (by linarith) hr0 (by ring)
    refine ⟨((1 - r) • pA + r • pB) 1, ?_⟩
    change ![x, ((1 - r) • pA + r • pB) 1] ∈ K
    have heq : ![x, ((1 - r) • pA + r • pB) 1] = (1 - r) • pA + r • pB := by
      apply ext_P2
      · simp only [Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpA0, hpB0]
        dsimp only [r, a, b]; field_simp [show sSup X - sInf X ≠ 0 by linarith]; ring
      · simp
    rw [heq]; exact hmem
  let g (x : ℝ) : ℝ := sSup (slice x)
  have hg_mem : ∀ x ∈ Set.Ioo a b, ![x, g x] ∈ K := fun x hx =>
    (hslice_closed x).csSup_mem (hslice_ne x hx) (hslice_bdd x)
  have hg_le : ∀ {x y : ℝ}, ![x, y] ∈ K → y ≤ g x := fun {x y} hxy =>
    le_csSup (hslice_bdd x) hxy
  have hslope_anti : ∀ {t x u : ℝ}, t ∈ Set.Ioo a b → x ∈ Set.Ioo a b → u ∈ Set.Ioo a b →
      t < x → x < u → (g u - g x) / (u - x) ≤ (g x - g t) / (x - t) := by
    intro t x u ht hx hu htx hxu
    let r : ℝ := (x - t) / (u - t)
    have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
    have hr1 : r ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hmem : (1 - r) • ![t, g t] + r • ![u, g u] ∈ K :=
      hv (hg_mem t ht) (hg_mem u hu) (by linarith) hr0 (by ring)
    have hx_eq : ((1 - r) • ![t, g t] + r • ![u, g u]) 0 = x := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      dsimp only [r]; field_simp [show u - t ≠ 0 by linarith]; ring
    have hmem' : ![x, (1 - r) * g t + r * g u] ∈ K := by
      have : ![x, (1 - r) * g t + r * g u] = (1 - r) • ![t, g t] + r • ![u, g u] := by
        apply ext_P2
        · simpa using hx_eq.symm
        · simp [Pi.add_apply, smul_eq_mul]
      rw [this]; exact hmem
    have hgx : (1 - r) * g t + r * g u ≤ g x := hg_le hmem'
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hmul : (u - t) * ((1 - r) * g t + r * g u) = (u - x) * g t + (x - t) * g u := by
      dsimp only [r]; field_simp [show u - t ≠ 0 by linarith]; ring
    have hgx' : (u - x) * g t + (x - t) * g u ≤ (u - t) * g x := by
      nlinarith [show 0 < u - t by linarith]
    linarith
  let L (x : ℝ) : ℝ := sInf ((fun t => (g x - g t) / (x - t)) '' Set.Ioo a x)
  let R (x : ℝ) : ℝ := sSup ((fun u => (g u - g x) / (u - x)) '' Set.Ioo x b)
  have hL_ne : ∀ x ∈ Set.Ioo a b, ((fun t => (g x - g t) / (x - t)) '' Set.Ioo a x).Nonempty :=
    fun x hx => ⟨_, ⟨(a + x) / 2, ⟨by linarith [hx.1], by linarith [hx.1]⟩, rfl⟩⟩
  have hR_ne : ∀ x ∈ Set.Ioo a b, ((fun u => (g u - g x) / (u - x)) '' Set.Ioo x b).Nonempty :=
    fun x hx => ⟨_, ⟨(x + b) / 2, ⟨by linarith [hx.2], by linarith [hx.2]⟩, rfl⟩⟩
  have hL_bdd : ∀ x ∈ Set.Ioo a b, BddBelow ((fun t => (g x - g t) / (x - t)) '' Set.Ioo a x) := by
    intro x hx
    let u₀ := (x + b) / 2
    have hu₀_def : u₀ = (x + b) / 2 := rfl
    have hu₀ : u₀ ∈ Set.Ioo a b := ⟨by linarith [hx.1, hx.2, hu₀_def], by linarith [hx.2, hu₀_def]⟩
    refine ⟨(g u₀ - g x) / (u₀ - x), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hslope_anti ⟨ht.1, lt_trans ht.2 hx.2⟩ hx hu₀ ht.2 (by linarith [hx.2, hu₀_def])
  have hR_bdd : ∀ x ∈ Set.Ioo a b, BddAbove ((fun u => (g u - g x) / (u - x)) '' Set.Ioo x b) := by
    intro x hx
    let t₀ := (a + x) / 2
    have ht₀_def : t₀ = (a + x) / 2 := rfl
    have ht₀ : t₀ ∈ Set.Ioo a b := ⟨by linarith [hx.1, ht₀_def], by linarith [hx.1, hx.2, ht₀_def]⟩
    refine ⟨(g x - g t₀) / (x - t₀), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hslope_anti ht₀ hx ⟨lt_trans hx.1 hu.1, hu.2⟩ (by linarith [hx.1, ht₀_def]) hu.1
  have hRL : ∀ x ∈ Set.Ioo a b, R x ≤ L x := by
    intro x hx
    apply csSup_le (hR_ne x hx)
    rintro _ ⟨u, hu, rfl⟩
    apply le_csInf (hL_ne x hx)
    rintro _ ⟨t, ht, rfl⟩
    exact hslope_anti ⟨ht.1, lt_trans ht.2 hx.2⟩ hx ⟨lt_trans hx.1 hu.1, hu.2⟩ ht.2 hu.1
  have hsep : ∀ {x₁ x₂ : ℝ}, x₁ ∈ Set.Ioo a b → x₂ ∈ Set.Ioo a b → x₁ < x₂ → L x₂ ≤ R x₁ := by
    intro x₁ x₂ hx₁ hx₂ h12
    have h1 : L x₂ ≤ (g x₂ - g x₁) / (x₂ - x₁) :=
      csInf_le (hL_bdd x₂ hx₂) ⟨x₁, ⟨hx₁.1, h12⟩, rfl⟩
    have h2 : (g x₂ - g x₁) / (x₂ - x₁) ≤ R x₁ :=
      le_csSup (hR_bdd x₁ hx₁) ⟨x₂, ⟨h12, hx₂.2⟩, rfl⟩
    exact h1.trans h2
  have hex : ∃ x₀ ∈ Set.Ioo a b, L x₀ = R x₀ := by
    by_contra hall
    push Not at hall
    have hlt : ∀ x : Set.Ioo a b, R x.1 < L x.1 := fun x =>
      lt_of_le_of_ne (hRL x.1 x.2) (Ne.symm (hall x.1 x.2))
    choose q hq1 hq2 using fun x : Set.Ioo a b => exists_rat_btwn (hlt x)
    have hinj : Function.Injective q := by
      intro x₁ x₂ hqeq
      by_contra hne
      rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.2 hne) with h12 | h21
      · have := hsep x₁.2 x₂.2 h12
        have hq' : (q x₂ : ℝ) < (q x₁ : ℝ) := lt_of_lt_of_le (hq2 x₂) (this.trans (hq1 x₁).le)
        rw [hqeq] at hq'; exact lt_irrefl _ hq'
      · have := hsep x₂.2 x₁.2 h21
        have hq' : (q x₁ : ℝ) < (q x₂ : ℝ) := lt_of_lt_of_le (hq2 x₁) (this.trans (hq1 x₂).le)
        rw [hqeq] at hq'; exact lt_irrefl _ hq'
    have hcnt : Countable (Set.Ioo a b) := hinj.countable
    have hcard : Cardinal.mk (Set.Ioo a b) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    rw [Cardinal.mk_Ioo_real hab] at hcard
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hcard
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := hex
  set s : ℝ := R x₀
  have hsL : L x₀ = s := hx₀_eq
  have hsup_open : ∀ p ∈ K, p 0 ∈ Set.Ioo a b → p 1 - s * p 0 ≤ g x₀ - s * x₀ := by
    intro p hp hp0
    have hp1 : p 1 ≤ g (p 0) := by
      apply hg_le
      have heq : ![p 0, p 1] = p := ext_P2 (by simp) (by simp)
      rw [heq]; exact hp
    rcases lt_trichotomy (p 0) x₀ with hlt | heq | hgt
    · have hle : s ≤ (g x₀ - g (p 0)) / (x₀ - p 0) := by
        rw [← hsL]; exact csInf_le (hL_bdd x₀ hx₀) ⟨p 0, ⟨hp0.1, hlt⟩, rfl⟩
      have hmul : s * (x₀ - p 0) ≤ g x₀ - g (p 0) := (le_div_iff₀ (by linarith)).1 hle
      linarith
    · rw [heq] at hp1 ⊢; linarith
    · have hle : (g (p 0) - g x₀) / (p 0 - x₀) ≤ s :=
        le_csSup (hR_bdd x₀ hx₀) ⟨p 0, ⟨hgt, hp0.2⟩, rfl⟩
      have hmul : g (p 0) - g x₀ ≤ s * (p 0 - x₀) := (div_le_iff₀ (by linarith)).1 hle
      linarith
  have hsup_all : ∀ p ∈ K, p 1 - s * p 0 ≤ g x₀ - s * x₀ := by
    intro p hp
    let q : P2 := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • ![x₀, g x₀]
    have hqK : q ∈ K := hv hp (hg_mem x₀ hx₀) (by norm_num) (by norm_num) (by norm_num)
    have hp_lo : a ≤ p 0 := csInf_le hXc.bddBelow ⟨p, hp, rfl⟩
    have hp_hi : p 0 ≤ b := le_csSup hXc.bddAbove ⟨p, hp, rfl⟩
    have hq0 : q 0 ∈ Set.Ioo a b := by
      simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Set.mem_Ioo]
      constructor <;> linarith [hx₀.1, hx₀.2]
    have hqle := hsup_open q hqK hq0
    simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hqle
    linarith
  let Z : Set ℝ := (fun p : P2 => p 1 - s * p 0) '' K
  have hZc : IsCompact Z := hc.image ((continuous_apply 1).sub (continuous_const.mul (continuous_apply 0)))
  have hZne : Z.Nonempty := hKne.image _
  set yMin : ℝ := sInf Z
  set yMax : ℝ := g x₀ - s * x₀
  obtain ⟨pMin, hpMin, hpMin_eq⟩ := hZc.sInf_mem hZne
  dsimp only at hpMin_eq
  have hy_lt : yMin < yMax := by
    obtain ⟨z, hz⟩ := hi
    obtain ⟨δ, hδ, hball⟩ := mem_interior_iff_ball.1 hz
    let z1 : P2 := ![z 0, z 1 - δ / 2]
    let z2 : P2 := ![z 0, z 1 + δ / 2]
    have hz1 : z1 ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]
      apply forall_fin2
      · simp [z1, hδ]
      · simp [z1, Real.norm_eq_abs, abs_of_pos hδ]; linarith)
    have hz2 : z2 ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]
      apply forall_fin2
      · simp [z2, hδ]
      · simp [z2, Real.norm_eq_abs, abs_of_pos hδ]; linarith)
    have h1 : yMin ≤ z 1 - δ / 2 - s * z 0 := csInf_le hZc.bddBelow ⟨z1, hz1, by simp [z1]⟩
    have h2 : z 1 + δ / 2 - s * z 0 ≤ yMax := by
      have := hsup_all z2 hz2; simpa [z2] using this
    linarith
  let h : ℝ := yMax - yMin
  have hh : 0 < h := sub_pos.2 hy_lt
  let f : P2 ≃ᵃ[ℝ] P2 := mkAffine 1 0 0 (-s / h) (1 / h) (-yMin / h) (by
    have : 1 * (1 / h) - 0 * (-s / h) = 1 / h := by ring
    rw [this]; positivity)
  have hf0 : ∀ p : P2, f p 0 = p 0 := fun p => by
    rw [mkAffine_apply_zero]; ring
  have hf1 : ∀ p : P2, f p 1 = (p 1 - s * p 0 - yMin) / h := fun p => by
    rw [mkAffine_apply_one]; ring
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [hf1]
    have hlo : yMin ≤ p 1 - s * p 0 := csInf_le hZc.bddBelow ⟨p, hp, rfl⟩
    have hhi : p 1 - s * p 0 ≤ yMax := hsup_all p hp
    exact ⟨div_nonneg (by linarith) hh.le, (div_le_one hh).2 (by linarith [show h = yMax - yMin from rfl])⟩
  · refine ⟨f pMin, ⟨pMin, hpMin, rfl⟩, ?_⟩
    rw [hf1, hpMin_eq]
    have : sInf Z - yMin = 0 := sub_self yMin
    rw [this, zero_div]
  · refine ⟨f ![x₀, g x₀], ⟨![x₀, g x₀], hg_mem x₀ hx₀, rfl⟩, ?_⟩
    rw [hf1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact div_self hh.ne'
  · rintro ⟨p', ⟨p, hp, rfl⟩, ε, hε, hcone⟩
    have htop := hcone (f ![x₀, g x₀]) ⟨![x₀, g x₀], hg_mem x₀ hx₀, rfl⟩
    have htop1 : f ![x₀, g x₀] 1 = 1 := by
      rw [hf1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact div_self hh.ne'
    have htop0 : f ![x₀, g x₀] 0 = x₀ := by rw [hf0]; simp
    have hp1_le : f p 1 ≤ 1 := by
      rw [hf1]
      exact (div_le_one hh).2 (by linarith [hsup_all p hp])
    have hp1_eq : f p 1 = 1 := by
      rw [htop1] at htop
      have hnn : 0 ≤ ε * |f ![x₀, g x₀] 0 - f p 0| := mul_nonneg hε.le (abs_nonneg _)
      linarith
    have hp0_eq : f p 0 = x₀ := by
      rw [htop1, hp1_eq, sub_self, htop0] at htop
      have habs : |x₀ - f p 0| ≤ 0 := by nlinarith
      linarith [abs_nonpos_iff.1 habs]
    have hlt_s : s - ε * h / 2 < R x₀ := by linarith [mul_pos hε hh]
    obtain ⟨_, ⟨u, hu, rfl⟩, hu_gt⟩ := exists_lt_of_lt_csSup (hR_ne x₀ hx₀) hlt_s
    have hu_mem : ![u, g u] ∈ K := hg_mem u ⟨lt_trans hx₀.1 hu.1, hu.2⟩
    have hcu := hcone (f ![u, g u]) ⟨![u, g u], hu_mem, rfl⟩
    rw [hp1_eq, hp0_eq, hf1, hf0] at hcu
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcu
    have hux : 0 < u - x₀ := sub_pos.2 hu.1
    rw [abs_of_pos hux] at hcu
    have h1 : (s - ε * h / 2) * (u - x₀) < g u - g x₀ := (lt_div_iff₀ hux).1 hu_gt
    have h2 : (g u - s * u - yMin) / h - 1 = ((g u - g x₀) - s * (u - x₀)) / h := by
      have hhdef : h = g x₀ - s * x₀ - yMin := rfl
      rw [div_sub_one hh.ne', hhdef]
      congr 1; ring
    rw [h2] at hcu
    have h3 : (g u - g x₀) - s * (u - x₀) ≤ -ε * (u - x₀) * h := by
      have := (div_le_iff₀ hh).1 hcu; linarith
    nlinarith

/-! ### 6. Horizontal shear avoiding both bottom corners -/

private lemma topNonSharp_of_two_top {K : Set P2} (hbound : ∀ p ∈ K, p 1 ≤ 1)
    {x₁ x₂ : ℝ} (hne : x₁ ≠ x₂) (h1 : ![x₁, 1] ∈ K) (h2 : ![x₂, 1] ∈ K) :
    TopNonSharp K := by
  rintro ⟨p, hp, ε, hε, hcone⟩
  have c1 := hcone ![x₁, 1] h1
  have c2 := hcone ![x₂, 1] h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at c1 c2
  have hp1 := hbound p hp
  have h10 : |x₁ - p 0| ≤ 0 := by nlinarith [abs_nonneg (x₁ - p 0)]
  have h20 : |x₂ - p 0| ≤ 0 := by nlinarith [abs_nonneg (x₂ - p 0)]
  have e1 : x₁ - p 0 = 0 := abs_nonpos_iff.1 h10
  have e2 : x₂ - p 0 = 0 := abs_nonpos_iff.1 h20
  exact hne (by linarith)

private lemma topNonSharp_horiz_affine {K : Set P2} (htns : TopNonSharp K)
    {α m β : ℝ} (hα : 0 < α) :
    TopNonSharp (mkAffine α (-α * m) β 0 1 0 (by linarith) '' K) := by
  let f := mkAffine α (-α * m) β 0 1 0 (by linarith)
  rintro ⟨_, ⟨p, hp, rfl⟩, ε, hε, hcone⟩
  apply htns
  let ε' : ℝ := (ε * α) / (1 + ε * α * |m|)
  have hε' : 0 < ε' := div_pos (mul_pos hε hα) (by positivity)
  refine ⟨p, hp, ε', hε', fun q hq => ?_⟩
  have hc := hcone (f q) ⟨q, hq, rfl⟩
  rw [mkAffine_apply_zero, mkAffine_apply_zero, mkAffine_apply_one, mkAffine_apply_one] at hc
  have hq0 : α * q 0 + -α * m * q 1 + β - (α * p 0 + -α * m * p 1 + β) =
      α * ((q 0 - p 0) - m * (q 1 - p 1)) := by ring
  have hq1 : 0 * q 0 + 1 * q 1 + 0 - (0 * p 0 + 1 * p 1 + 0) = q 1 - p 1 := by ring
  rw [hq0, hq1, abs_mul, abs_of_pos hα] at hc
  have hpq_nn : 0 ≤ p 1 - q 1 := by
    have : 0 ≤ ε * (α * |(q 0 - p 0) - m * (q 1 - p 1)|) := by positivity
    linarith
  have htri : |q 0 - p 0| - |m| * (p 1 - q 1) ≤ |(q 0 - p 0) - m * (q 1 - p 1)| := by
    have h1 := abs_sub_abs_le_abs_sub (q 0 - p 0) (m * (q 1 - p 1))
    rw [abs_mul] at h1
    have h2 : |q 1 - p 1| = p 1 - q 1 := by
      rw [← abs_neg, neg_sub, abs_of_nonneg hpq_nn]
    rw [h2] at h1
    exact h1
  have hmul : ε * α * (|q 0 - p 0| - |m| * (p 1 - q 1)) ≤ p 1 - q 1 := by
    have : 0 ≤ ε * α := by positivity
    nlinarith
  have hden : 0 < 1 + ε * α * |m| := by positivity
  have hfinal : ε * α * |q 0 - p 0| ≤ (1 + ε * α * |m|) * (p 1 - q 1) := by linarith
  have hdiv : ε' * |q 0 - p 0| ≤ p 1 - q 1 := by
    dsimp only [ε']
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    linarith
  linarith

private lemma coveredBy_three_of_normalized {K : Set P2} (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty)
    (hstrip : ∀ p ∈ K, 0 ≤ p 1 ∧ p 1 ≤ 1)
    (hbot : ∃ p ∈ K, p 1 = 0) (htop : ∃ p ∈ K, p 1 = 1)
    (htns : TopNonSharp K)
    (hnp : ¬ IsParallelepiped K) : CoveredBy K 3 := by
  have hKne : K.Nonempty := hi.mono interior_subset
  have hXbdd_above : BddAbove ((fun p : P2 => p 0) '' K) := (hc.image (continuous_apply 0)).bddAbove
  have hXbdd_below : BddBelow ((fun p : P2 => p 0) '' K) := (hc.image (continuous_apply 0)).bddBelow
  let B : Set ℝ := {x : ℝ | ![x, 0] ∈ K}
  let T : Set ℝ := {x : ℝ | ![x, 1] ∈ K}
  have hBc : IsClosed B := hc.isClosed.preimage (continuous_pi fun i => by fin_cases i <;> [exact continuous_id; exact continuous_const])
  have hTc : IsClosed T := hc.isClosed.preimage (continuous_pi fun i => by fin_cases i <;> [exact continuous_id; exact continuous_const])
  have hBne : B.Nonempty := by
    obtain ⟨p, hp, hp1⟩ := hbot
    refine ⟨p 0, ?_⟩
    change ![p 0, 0] ∈ K
    have : ![p 0, 0] = p := ext_P2 (by simp) (by simp [hp1])
    rw [this]; exact hp
  have hTne : T.Nonempty := by
    obtain ⟨p, hp, hp1⟩ := htop
    refine ⟨p 0, ?_⟩
    change ![p 0, 1] ∈ K
    have : ![p 0, 1] = p := ext_P2 (by simp) (by simp [hp1])
    rw [this]; exact hp
  have hB_ba : BddAbove B := by
    obtain ⟨M, hM⟩ := hXbdd_above
    exact ⟨M, fun x hx => hM ⟨![x, 0], hx, by simp⟩⟩
  have hB_bb : BddBelow B := by
    obtain ⟨M, hM⟩ := hXbdd_below
    exact ⟨M, fun x hx => hM ⟨![x, 0], hx, by simp⟩⟩
  have hT_ba : BddAbove T := by
    obtain ⟨M, hM⟩ := hXbdd_above
    exact ⟨M, fun x hx => hM ⟨![x, 1], hx, by simp⟩⟩
  have hT_bb : BddBelow T := by
    obtain ⟨M, hM⟩ := hXbdd_below
    exact ⟨M, fun x hx => hM ⟨![x, 1], hx, by simp⟩⟩
  set bL : ℝ := sInf B
  set bR : ℝ := sSup B
  set tL : ℝ := sInf T
  set tR : ℝ := sSup T
  have hbL_mem : ![bL, 0] ∈ K := hBc.csInf_mem hBne hB_bb
  have hbR_mem : ![bR, 0] ∈ K := hBc.csSup_mem hBne hB_ba
  have htL_mem : ![tL, 1] ∈ K := hTc.csInf_mem hTne hT_bb
  have htR_mem : ![tR, 1] ∈ K := hTc.csSup_mem hTne hT_ba
  have hb_le : bL ≤ bR :=
    (csInf_le hB_bb hBne.some_mem).trans (le_csSup hB_ba hBne.some_mem)
  have ht_le : tL ≤ tR :=
    (csInf_le hT_bb hTne.some_mem).trans (le_csSup hT_ba hTne.some_mem)
  have hmain : ∀ (K₀ : Set P2), IsCompact K₀ → Convex ℝ K₀ → (interior K₀).Nonempty →
      (∀ p ∈ K₀, 0 ≤ p 1 ∧ p 1 ≤ 1) → TopNonSharp K₀ →
      ∀ (bL₀ bR₀ m : ℝ),
        (∀ p ∈ K₀, p 1 = 0 → bL₀ ≤ p 0 ∧ p 0 ≤ bR₀) →
        (∃ p ∈ K₀, p 1 = 0) →
        (∃ qL ∈ K₀, qL 0 - m * qL 1 < bL₀) →
        (∃ qR ∈ K₀, bR₀ < qR 0 - m * qR 1) →
        CoveredBy K₀ 3 := by
    intro K₀ hc₀ hv₀ hi₀ hst₀ htns₀ bL₀ bR₀ m hb₀ hbot₀ ⟨qL, hqL, hqL_lt⟩ ⟨qR, hqR, hqR_gt⟩
    let S : P2 ≃ᵃ[ℝ] P2 := mkAffine 1 (-m) 0 0 1 0 (by norm_num)
    let K₁ : Set P2 := S '' K₀
    have hc₁ := isCompact_affineEquiv S hc₀
    have hv₁ := convex_affineEquiv S hv₀
    have hi₁ := interior_nonempty_affineEquiv S hi₀
    have hK₁ne : K₁.Nonempty := hi₁.mono interior_subset
    let X₁ : Set ℝ := (fun p : P2 => p 0) '' K₁
    have hX₁c : IsCompact X₁ := hc₁.image (continuous_apply 0)
    set xMin : ℝ := sInf X₁
    set xMax : ℝ := sSup X₁
    have hqL_mem : S qL ∈ K₁ := ⟨qL, hqL, rfl⟩
    have hqR_mem : S qR ∈ K₁ := ⟨qR, hqR, rfl⟩
    have hSqL0 : S qL 0 = qL 0 - m * qL 1 := by rw [mkAffine_apply_zero]; ring
    have hSqR0 : S qR 0 = qR 0 - m * qR 1 := by rw [mkAffine_apply_zero]; ring
    have hxMin_lt : xMin < bL₀ := by
      have h1 : xMin ≤ S qL 0 := csInf_le hX₁c.bddBelow ⟨S qL, hqL_mem, rfl⟩
      linarith
    have hxMax_gt : bR₀ < xMax := by
      have h1 : S qR 0 ≤ xMax := le_csSup hX₁c.bddAbove ⟨S qR, hqR_mem, rfl⟩
      linarith
    obtain ⟨p₀, hp₀, hp₀1⟩ := hbot₀
    have hbLR : bL₀ ≤ bR₀ := by have := hb₀ p₀ hp₀ hp₀1; linarith
    have hx_lt : xMin < xMax := by linarith
    let w : ℝ := xMax - xMin
    have hw : 0 < w := sub_pos.2 hx_lt
    let F : P2 ≃ᵃ[ℝ] P2 := mkAffine (1 / w) (-(1 / w) * m) (-xMin / w) 0 1 0 (by
      have : 1 / w * 1 - -(1 / w) * m * 0 = 1 / w := by ring
      rw [this]; positivity)
    rw [← coveredBy_affineEquiv F]
    let K₂ : Set P2 := F '' K₀
    have hc₂ := isCompact_affineEquiv F hc₀
    have hv₂ := convex_affineEquiv F hv₀
    have hi₂ := interior_nonempty_affineEquiv F hi₀
    have htns₂ : TopNonSharp K₂ := topNonSharp_horiz_affine htns₀ (by positivity)
    have hF0 : ∀ p : P2, F p 0 = (p 0 - m * p 1 - xMin) / w := fun p => by
      rw [mkAffine_apply_zero]; ring
    have hF1 : ∀ p : P2, F p 1 = p 1 := fun p => by
      rw [mkAffine_apply_one]; ring
    have hK₂_box : ∀ p ∈ K₂, 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := by
      rintro _ ⟨p, hp, rfl⟩
      have hS0 : S p 0 = p 0 - m * p 1 := by rw [mkAffine_apply_zero]; ring
      have hlo : xMin ≤ p 0 - m * p 1 := hS0 ▸ csInf_le hX₁c.bddBelow ⟨S p, ⟨p, hp, rfl⟩, rfl⟩
      have hhi : p 0 - m * p 1 ≤ xMax := hS0 ▸ le_csSup hX₁c.bddAbove ⟨S p, ⟨p, hp, rfl⟩, rfl⟩
      rw [hF0, hF1]
      exact ⟨div_nonneg (by linarith) hw.le, (div_le_one hw).2 (by linarith [show w = xMax - xMin from rfl]),
        (hst₀ p hp).1, (hst₀ p hp).2⟩
    have hnot00 : ![0, 0] ∉ K₂ := by
      rintro ⟨p, hp, hpeq⟩
      have h1 : p 1 = 0 := by have := congrFun hpeq 1; rwa [hF1] at this
      have h0 : (p 0 - m * p 1 - xMin) / w = 0 := by have := congrFun hpeq 0; rwa [hF0] at this
      rw [h1, mul_zero, sub_zero, div_eq_zero_iff] at h0
      have hp0 : p 0 = xMin := by rcases h0 with h0 | h0; linarith; exact (hw.ne' h0).elim
      have := (hb₀ p hp h1).1
      linarith
    have hnot10 : ![1, 0] ∉ K₂ := by
      rintro ⟨p, hp, hpeq⟩
      have h1 : p 1 = 0 := by have := congrFun hpeq 1; rwa [hF1] at this
      have h0 : (p 0 - m * p 1 - xMin) / w = 1 := by have := congrFun hpeq 0; rwa [hF0] at this
      rw [h1, mul_zero, sub_zero, div_eq_one_iff_eq hw.ne'] at h0
      have hp0 : p 0 = xMax := by dsimp only [w] at h0; linarith
      have := (hb₀ p hp h1).2
      linarith
    obtain ⟨δ₁, hδ₁, hmiss₁⟩ := Metric.isOpen_iff.1 hc₂.isClosed.isOpen_compl ![0, 0] hnot00
    obtain ⟨δ₂, hδ₂, hmiss₂⟩ := Metric.isOpen_iff.1 hc₂.isClosed.isOpen_compl ![1, 0] hnot10
    let ε : ℝ := min (δ₁ / 2) (δ₂ / 2)
    have hε : 0 < ε := lt_min (half_pos hδ₁) (half_pos hδ₂)
    have hleft_hi : ∀ p ∈ K₂, p 0 = 0 → ε < p 1 := by
      intro p hp hp0
      by_contra hle
      push Not at hle
      have hmem : p ∈ Metric.ball (![0, 0] : P2) δ₁ := by
        rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ₁]
        apply forall_fin2
        · simp [hp0, hδ₁]
        · simp [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (hK₂_box p hp).2.2.1]
          have : ε ≤ δ₁ / 2 := min_le_left _ _
          linarith
      exact hmiss₁ hmem hp
    have hright_hi : ∀ p ∈ K₂, p 0 = 1 → ε < p 1 := by
      intro p hp hp0
      by_contra hle
      push Not at hle
      have hmem : p ∈ Metric.ball (![1, 0] : P2) δ₂ := by
        rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ₂]
        apply forall_fin2
        · simp [hp0, hδ₂]
        · simp [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (hK₂_box p hp).2.2.1]
          have : ε ≤ δ₂ / 2 := min_le_right _ _
          linarith
      exact hmiss₂ hmem hp
    obtain ⟨zL, hzL, hzL0⟩ := hX₁c.sInf_mem (hK₁ne.image _)
    dsimp only at hzL0
    obtain ⟨q0L, hq0L, rfl⟩ := hzL
    have hF_x0 : F q0L ∈ K₂ ∧ F q0L 0 = 0 := by
      refine ⟨⟨q0L, hq0L, rfl⟩, ?_⟩
      rw [hF0]
      have : S q0L 0 = q0L 0 - m * q0L 1 := by rw [mkAffine_apply_zero]; ring
      rw [← this, hzL0, show sInf X₁ - xMin = 0 from sub_self xMin, zero_div]
    obtain ⟨zR, hzR, hzR0⟩ := hX₁c.sSup_mem (hK₁ne.image _)
    dsimp only at hzR0
    obtain ⟨q0R, hq0R, rfl⟩ := hzR
    have hF_x1 : F q0R ∈ K₂ ∧ F q0R 0 = 1 := by
      refine ⟨⟨q0R, hq0R, rfl⟩, ?_⟩
      rw [hF0]
      have : S q0R 0 = q0R 0 - m * q0R 1 := by rw [mkAffine_apply_zero]; ring
      rw [← this, hzR0]
      exact div_self hw.ne'
    have hF_y0 : F p₀ ∈ K₂ ∧ F p₀ 1 = 0 := ⟨⟨p₀, hp₀, rfl⟩, by rw [hF1]; exact hp₀1⟩
    apply coveredBy_of_illuminates hc₂ hv₂ hi₂ (d := ![ ![1, -ε], ![-1, -ε], ![0, 1] ])
    intro p hp
    by_contra hnot
    rcases not_illuminates_three_dirs hv₂ hi₂ hε hnot with h1 | h2 | h3
    · have hp0_le := (h1 (F q0L) hF_x0.1).1
      rw [hF_x0.2] at hp0_le
      have hp0_eq : p 0 = 0 := le_antisymm hp0_le (hK₂_box p hp).1
      have hp1_le := (h1 (F p₀) hF_y0.1).2
      rw [hp0_eq, hF_y0.2] at hp1_le
      have hFp0_le : F p₀ 0 ≤ 1 := (hK₂_box (F p₀) hF_y0.1).2.1
      have hp1_gt : ε < p 1 := hleft_hi p hp hp0_eq
      nlinarith
    · have hp0_ge := (h2 (F q0R) hF_x1.1).1
      rw [hF_x1.2] at hp0_ge
      have hp0_eq : p 0 = 1 := le_antisymm (hK₂_box p hp).2.1 hp0_ge
      have hp1_le := (h2 (F p₀) hF_y0.1).2
      rw [hp0_eq, hF_y0.2] at hp1_le
      have hFp0_ge : 0 ≤ F p₀ 0 := (hK₂_box (F p₀) hF_y0.1).1
      have hp1_gt : ε < p 1 := hright_hi p hp hp0_eq
      nlinarith
    · exact htns₂ ⟨p, hp, ε, hε, h3⟩
  rcases lt_trichotomy (tR - tL) (bR - bL) with hlt | heq | hgt
  · let Flip : P2 ≃ᵃ[ℝ] P2 := mkAffine 1 0 0 0 (-1) 1 (by norm_num)
    rw [← coveredBy_affineEquiv Flip]
    let Kf := Flip '' K
    have hFlip0 : ∀ p : P2, Flip p 0 = p 0 := fun p => by rw [mkAffine_apply_zero]; ring
    have hFlip1 : ∀ p : P2, Flip p 1 = 1 - p 1 := fun p => by rw [mkAffine_apply_one]; ring
    have hst_f : ∀ p ∈ Kf, 0 ≤ p 1 ∧ p 1 ≤ 1 := by
      rintro _ ⟨p, hp, rfl⟩; rw [hFlip1]; have := hstrip p hp; constructor <;> linarith
    have ht1 : ![bL, 1] ∈ Kf := ⟨![bL, 0], hbL_mem, ext_P2 (by simp [hFlip0]) (by simp [hFlip1])⟩
    have ht2 : ![bR, 1] ∈ Kf := ⟨![bR, 0], hbR_mem, ext_P2 (by simp [hFlip0]) (by simp [hFlip1])⟩
    have htns_f : TopNonSharp Kf :=
      topNonSharp_of_two_top (fun p hp => (hst_f p hp).2) (by linarith) ht1 ht2
    let m : ℝ := ((bL - tL) + (bR - tR)) / 2
    refine hmain Kf (isCompact_affineEquiv Flip hc) (convex_affineEquiv Flip hv)
      (interior_nonempty_affineEquiv Flip hi) hst_f htns_f tL tR m ?_ ?_ ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩ hp1
      rw [hFlip1] at hp1
      have hp1' : p 1 = 1 := by linarith
      have hpm : p 0 ∈ T := by
        change ![p 0, 1] ∈ K
        have : ![p 0, 1] = p := ext_P2 (by simp) (by simp [hp1'])
        rw [this]; exact hp
      rw [hFlip0]
      exact ⟨csInf_le hT_bb hpm, le_csSup hT_ba hpm⟩
    · exact ⟨![tL, 0], ⟨![tL, 1], htL_mem, ext_P2 (by simp [hFlip0]) (by simp [hFlip1])⟩, by simp⟩
    · refine ⟨![bL, 1], ht1, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [m]; linarith
    · refine ⟨![bR, 1], ht2, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [m]; linarith
  · set mStar : ℝ := tL - bL
    have hmStarR : tR - bR = mStar := by linarith
    have hnot_para : ¬ ((∀ p ∈ K, bL ≤ p 0 - mStar * p 1) ∧ (∀ p ∈ K, p 0 - mStar * p 1 ≤ bR)) := by
      rintro ⟨hL, hR⟩
      rcases hb_le.eq_or_lt with hbeq | hblt
      · obtain ⟨z, hz⟩ := hi
        obtain ⟨δ, hδ, hball⟩ := mem_interior_iff_ball.1 hz
        let z' : P2 := ![z 0 + δ / 2, z 1]
        have hz' : z' ∈ K := hball (by
          rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]
          apply forall_fin2
          · simp [z', Real.norm_eq_abs, abs_of_pos hδ]; linarith
          · simp [z', hδ])
        have h1 := hL z (interior_subset hz)
        have h2 := hR z (interior_subset hz)
        have h3 := hR z' hz'
        simp only [z', Matrix.cons_val_zero, Matrix.cons_val_one] at h3
        linarith
      · apply hnp
        let P : P2 ≃ᵃ[ℝ] P2 := mkAffine (bR - bL) mStar bL 0 1 0 (by linarith)
        refine ⟨P, Set.Subset.antisymm ?_ ?_⟩
        · intro p hp
          have h1 := hstrip p hp
          have h2 := hL p hp
          have h3 := hR p hp
          refine ⟨![(p 0 - mStar * p 1 - bL) / (bR - bL), p 1], ?_, ?_⟩
          · apply forall_fin2
            · simp only [Matrix.cons_val_zero, Set.mem_Icc]
              exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
            · simpa using h1
          · apply ext_P2
            · rw [mkAffine_apply_zero]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
              field_simp [show bR - bL ≠ 0 by linarith]; ring
            · rw [mkAffine_apply_one]; simp
        · rintro _ ⟨x, hx, rfl⟩
          have hx0 := hx 0; have hx1 := hx 1
          simp only [Set.mem_Icc] at hx0 hx1
          let p0 : P2 := (1 - x 0) • ![bL, 0] + x 0 • ![bR, 0]
          let p1 : P2 := (1 - x 0) • ![tL, 1] + x 0 • ![tR, 1]
          have hp0 : p0 ∈ K := hv hbL_mem hbR_mem (by linarith) hx0.1 (by ring)
          have hp1 : p1 ∈ K := hv htL_mem htR_mem (by linarith) hx0.1 (by ring)
          have hmem : (1 - x 1) • p0 + x 1 • p1 ∈ K := hv hp0 hp1 (by linarith) hx1.1 (by ring)
          have heq : P x = (1 - x 1) • p0 + x 1 • p1 := by
            apply ext_P2
            · rw [mkAffine_apply_zero]
              simp only [p0, p1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
              have htL : tL = bL + mStar := by linarith
              have htR : tR = bR + mStar := by linarith
              rw [htL, htR]; ring
            · rw [mkAffine_apply_one]
              simp only [p0, p1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
                Matrix.cons_val_zero]
              ring
          rw [heq]; exact hmem
    have hbot_bnd : ∀ p ∈ K, p 1 = 0 → bL ≤ p 0 ∧ p 0 ≤ bR := by
      intro p hp hp1
      have hpm : p 0 ∈ B := by
        change ![p 0, 0] ∈ K
        have : ![p 0, 0] = p := ext_P2 (by simp) (by simp [hp1])
        rw [this]; exact hp
      exact ⟨csInf_le hB_bb hpm, le_csSup hB_ba hpm⟩
    by_cases hL : ∀ p ∈ K, bL ≤ p 0 - mStar * p 1
    · have hR' : ∃ p₂ ∈ K, bR < p₂ 0 - mStar * p₂ 1 := by
        by_contra hR; push Not at hR; exact hnot_para ⟨hL, hR⟩
      obtain ⟨p₂, hp₂, hp₂_gt⟩ := hR'
      have hp₂_pos : 0 < p₂ 1 := by
        rcases (hstrip p₂ hp₂).1.eq_or_lt with h0 | hpos
        · exfalso; have := (hbot_bnd p₂ hp₂ h0.symm).2; rw [← h0, mul_zero, sub_zero] at hp₂_gt; linarith
        · exact hpos
      let m₂ : ℝ := (p₂ 0 - bR) / p₂ 1
      have hm₂_gt : mStar < m₂ := (lt_div_iff₀ hp₂_pos).2 (by linarith)
      let m : ℝ := (mStar + m₂) / 2
      refine hmain K hc hv hi hstrip htns bL bR m hbot_bnd hbot ?_ ?_
      · refine ⟨![tL, 1], htL_mem, ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        dsimp only [m]; linarith
      · refine ⟨p₂, hp₂, ?_⟩
        have hm_lt : m < m₂ := by dsimp only [m]; linarith
        have := (lt_div_iff₀ hp₂_pos).1 hm_lt
        linarith
    · push Not at hL
      obtain ⟨p₁, hp₁, hp₁_lt⟩ := hL
      have hp₁_pos : 0 < p₁ 1 := by
        rcases (hstrip p₁ hp₁).1.eq_or_lt with h0 | hpos
        · exfalso; have := (hbot_bnd p₁ hp₁ h0.symm).1; rw [← h0, mul_zero, sub_zero] at hp₁_lt; linarith
        · exact hpos
      let m₁ : ℝ := (p₁ 0 - bL) / p₁ 1
      have hm₁_lt : m₁ < mStar := (div_lt_iff₀ hp₁_pos).2 (by linarith)
      let m : ℝ := (m₁ + mStar) / 2
      refine hmain K hc hv hi hstrip htns bL bR m hbot_bnd hbot ?_ ?_
      · refine ⟨p₁, hp₁, ?_⟩
        have hm_gt : m₁ < m := by dsimp only [m]; linarith
        have := (div_lt_iff₀ hp₁_pos).1 hm_gt
        linarith
      · refine ⟨![tR, 1], htR_mem, ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        dsimp only [m]; linarith
  · have hbot_bnd : ∀ p ∈ K, p 1 = 0 → bL ≤ p 0 ∧ p 0 ≤ bR := by
      intro p hp hp1
      have hpm : p 0 ∈ B := by
        change ![p 0, 0] ∈ K
        have : ![p 0, 0] = p := ext_P2 (by simp) (by simp [hp1])
        rw [this]; exact hp
      exact ⟨csInf_le hB_bb hpm, le_csSup hB_ba hpm⟩
    let m : ℝ := ((tL - bL) + (tR - bR)) / 2
    refine hmain K hc hv hi hstrip htns bL bR m hbot_bnd hbot ?_ ?_
    · refine ⟨![tL, 1], htL_mem, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [m]; linarith
    · refine ⟨![tR, 1], htR_mem, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [m]; linarith

/-! ### 7. Main theorem (Levi 1955) -/

private theorem levi_theorem (K : Set P2) (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) :
    CoveredBy K (2 ^ 2) ∧ (¬ CoveredBy K (2 ^ 2 - 1) ↔ IsParallelepiped K) := by
  by_cases hp : IsParallelepiped K
  · rcases hp with ⟨f, rfl⟩
    have h4 : CoveredBy (f '' unitSquare) 4 := (coveredBy_affineEquiv f).2 coveredBy_unitSquare_four
    have hn3 : ¬ CoveredBy (f '' unitSquare) 3 := by
      rw [coveredBy_affineEquiv f]; exact not_coveredBy_unitSquare_three
    exact ⟨h4, iff_of_true hn3 ⟨f, rfl⟩⟩
  · obtain ⟨f, hstrip, hbot, htop, htns⟩ := exists_smooth_top hc hv hi
    have hnp' : ¬ IsParallelepiped (f '' K) := by
      rwa [isParallelepiped_affineEquiv f]
    have h3' : CoveredBy (f '' K) 3 :=
      coveredBy_three_of_normalized (isCompact_affineEquiv f hc) (convex_affineEquiv f hv)
        (interior_nonempty_affineEquiv f hi) hstrip hbot htop htns hnp'
    have h3 : CoveredBy K 3 := (coveredBy_affineEquiv f).1 h3'
    have h4 : CoveredBy K 4 := coveredBy_mono (by decide) (by decide) h3
    exact ⟨h4, iff_of_false (not_not.2 h3) hp⟩

end OMA.P_wp_hadwiger_conjecture_R1_H1

theorem OMA.reusedParent : OMA.R_wp_hadwiger_conjecture_R1.H1 :=
  OMA.P_wp_hadwiger_conjecture_R1_H1.levi_theorem

-- H2 is the non-parallelogram half of Levi's theorem (the parent's statement R1.H1).
theorem OMA.solution : OMA.R_wp_hadwiger_conjecture_R1_H1_R1.H2 := by
  intro K hc hv hi hp
  have h := (OMA.reusedParent K hc hv hi).2
  by_contra h3
  first
    | exact hp (h.mp h3)
    | exact hp (h.mp (by norm_num; exact h3))
