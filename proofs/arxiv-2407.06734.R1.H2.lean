import OMAReductions.R_arxiv_2407_06734_R1
import Mathlib

/-!
# arxiv-2407.06734.R1.H2: Uniform step approximation of compactly supported BV data

Given a nonnegative compactly supported `f : ℝ → ℝ` with `BoundedVariationOn f univ` and `ε > 0`,
define the monotone cumulative variation `V x = (eVariationOn f (Iic x)).toReal`.
Choose `R > 0` strictly beyond the support of `f` (so `f = 0` outside `(-R, R)`), and take
`N = ⌊V R / ε⌋₊`. For `k = 0, ..., N + 1`, let `c k = sInf ({x ∈ Icc (-R) R | k * ε ≤ V x} ∪ {R})`.
Define the monotone pullback `φ : ℝ → ℝ` fixing every cut point `c k`, mapping `(-∞, -R)` to
`-R - 1`, `(R, ∞)` to `R + 1`, and each open subinterval `(c k, c (k + 1))` to its midpoint.
Then `g := f ∘ φ` is nonnegative, supported on `[-R, R]`, constant off `cuts`, satisfies
`eVariationOn g univ ≤ eVariationOn f univ` by monotonicity of `φ`, and obeys `|g x - f x| ≤ ε`
everywhere because `V` varies by less than `ε` on each open subinterval `(c k, c (k + 1))`.
-/

open Set Filter MeasureTheory
open scoped ENNReal

namespace OMA.Proof_arxiv_2407_06734_R1_H2

private lemma eVariationOn_comp_monotone {f : ℝ → ℝ} {φ : ℝ → ℝ} (hφ : Monotone φ) :
    eVariationOn (f ∘ φ) univ ≤ eVariationOn f univ := by
  rw [eVariationOn]
  refine iSup_le ?_
  rintro ⟨n, u, hu, _⟩
  exact eVariationOn.sum_le (f := f) (u := φ ∘ u) (hφ.comp hu) (fun _ => mem_univ _)

end OMA.Proof_arxiv_2407_06734_R1_H2

theorem OMA.solution : OMA.R_arxiv_2407_06734_R1.H2 := by
  classical
  intro f hf0 hfv ⟨R₀, hR₀⟩ ε hε
  set R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [le_max_right R₀ 0]
  have hR_gt : R₀ < R := by dsimp [R]; linarith [le_max_left R₀ 0]
  have hf_out : ∀ x : ℝ, x ≤ -R ∨ R ≤ x → f x = 0 := by
    intro x hx
    apply hR₀
    intro hmem
    rcases hx with hxl | hxr <;> linarith [hmem.1, hmem.2]
  let V : ℝ → ℝ := fun x => (eVariationOn f (Iic x)).toReal
  have hV_fin : ∀ x : ℝ, eVariationOn f (Iic x) ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top hfv (eVariationOn.mono f (subset_univ _))
  have hV_nonneg : ∀ x : ℝ, 0 ≤ V x := fun x => ENNReal.toReal_nonneg
  have hV_mono : Monotone V := fun x y hxy =>
    ENNReal.toReal_mono (hV_fin y) (eVariationOn.mono f (Iic_subset_Iic.mpr hxy))
  have hV_diff : ∀ x y : ℝ, x ≤ y → |f y - f x| ≤ V y - V x := by
    intro x y hxy
    have hunion : eVariationOn f (Iic y) = eVariationOn f (Iic x) + eVariationOn f (Icc x y) := by
      rw [← Iic_union_Icc_eq_Iic hxy]
      exact eVariationOn.union f isGreatest_Iic (isLeast_Icc hxy)
    have hIcc_fin : eVariationOn f (Icc x y) ≠ ⊤ :=
      ne_top_of_le_ne_top hfv (eVariationOn.mono f (subset_univ _))
    have hV_eq : V y = V x + (eVariationOn f (Icc x y)).toReal := by
      dsimp [V]
      rw [hunion, ENNReal.toReal_add (hV_fin x) hIcc_fin]
    have hed : edist (f y) (f x) ≤ eVariationOn f (Icc x y) :=
      eVariationOn.edist_le f ⟨hxy, le_rfl⟩ ⟨le_rfl, hxy⟩
    have hdist : dist (f y) (f x) ≤ (eVariationOn f (Icc x y)).toReal := by
      rw [← ENNReal.toReal_ofReal (dist_nonneg (x := f y) (y := f x))]
      rw [← edist_dist]
      exact ENNReal.toReal_mono hIcc_fin hed
    rw [Real.dist_eq] at hdist
    linarith
  set N : ℕ := Nat.floor (V R / ε)
  have hVR_lt : V R < ((N + 1 : ℕ) : ℝ) * ε := by
    have hlt : V R / ε < (N : ℝ) + 1 := Nat.lt_floor_add_one (V R / ε)
    have := (div_lt_iff₀ hε).mp hlt
    push_cast
    linarith
  let S : ℕ → Set ℝ := fun k => {x ∈ Icc (-R) R | (k : ℝ) * ε ≤ V x} ∪ {R}
  have hS_nonempty : ∀ k, (S k).Nonempty := fun k => ⟨R, Or.inr rfl⟩
  have hS_bdd : ∀ k, BddBelow (S k) := fun k => by
    refine ⟨-R, fun x hx => ?_⟩
    rcases hx with ⟨⟨hx1, _⟩, _⟩ | rfl
    · exact hx1
    · linarith
  let c : ℕ → ℝ := fun k => sInf (S k)
  have hc_mono : Monotone c := by
    intro i j hij
    apply csInf_le_csInf (hS_bdd i) (hS_nonempty j)
    intro x hx
    rcases hx with ⟨hxI, hxV⟩ | rfl
    · left
      refine ⟨hxI, le_trans ?_ hxV⟩
      have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      exact mul_le_mul_of_nonneg_right hijR hε.le
    · exact Or.inr rfl
  have hc_ge : ∀ k, -R ≤ c k := fun k => le_csInf (hS_nonempty k) fun x hx => by
    rcases hx with ⟨⟨hx1, _⟩, _⟩ | rfl
    · exact hx1
    · linarith
  have hc_le : ∀ k, c k ≤ R := fun k => csInf_le (hS_bdd k) (Or.inr rfl)
  have hc_zero : c 0 = -R := by
    apply le_antisymm
    · refine csInf_le (hS_bdd 0) (Or.inl ⟨⟨le_rfl, by linarith⟩, ?_⟩)
      simp [hV_nonneg (-R)]
    · exact hc_ge 0
  have hc_top : c (N + 1) = R := by
    apply le_antisymm (hc_le (N + 1))
    refine le_csInf (hS_nonempty (N + 1)) fun x hx => ?_
    rcases hx with ⟨⟨_, hx2⟩, hxV⟩ | rfl
    · exfalso
      have h1 : V x ≤ V R := hV_mono hx2
      linarith
    · exact le_rfl
  let cuts : Finset ℝ := (Finset.range (N + 2)).image c
  have hnegR_mem : -R ∈ cuts := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), hc_zero⟩
  have hR_mem : R ∈ cuts := Finset.mem_image.mpr ⟨N + 1, Finset.mem_range.mpr (by omega), hc_top⟩
  let idx : ℝ → ℕ := fun x => ((Finset.range (N + 2)).filter (fun i => c i < x)).sup id
  have hidx_mono : Monotone idx := by
    intro x y hxy
    apply Finset.sup_mono
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, lt_of_lt_of_le hi.2 hxy⟩
  have hidx_props : ∀ x : ℝ, -R < x → x < R → x ∉ cuts →
      idx x ≤ N ∧ c (idx x) < x ∧ x < c (idx x + 1) := by
    intro x hx1 hx2 hxnot
    let F := (Finset.range (N + 2)).filter (fun i => c i < x)
    have h0F : 0 ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rw [hc_zero]; exact hx1⟩
    have hFne : F.Nonempty := ⟨0, h0F⟩
    obtain ⟨k, hkF, hkmax⟩ := Finset.exists_mem_eq_sup F hFne id
    have hkeq : idx x = k := hkmax
    rw [hkeq]
    simp only [F, Finset.mem_filter, Finset.mem_range] at hkF
    have hk_le : k ≤ N := by
      by_contra hgt
      have hke : k = N + 1 := by omega
      rw [hke, hc_top] at hkF
      linarith
    have hnext_ge : x ≤ c (k + 1) := by
      by_contra hlt
      push Not at hlt
      have hk1F : k + 1 ∈ F := by
        simp only [F, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hlt⟩
      have hle : k + 1 ≤ idx x := Finset.le_sup (f := id) hk1F
      omega
    have hnext_ne : x ≠ c (k + 1) := by
      intro heq
      apply hxnot
      exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), heq.symm⟩
    exact ⟨hk_le, hkF.2, lt_of_le_of_ne hnext_ge hnext_ne⟩
  let φ : ℝ → ℝ := fun x =>
    if x < -R then -R - 1
    else if R < x then R + 1
    else if x ∈ cuts then x
    else (c (idx x) + c (idx x + 1)) / 2
  have hφ_in_Icc : ∀ x : ℝ, -R ≤ x → x ≤ R → -R ≤ φ x ∧ φ x ≤ R := by
    intro x hx1 hx2
    have h1 : ¬ x < -R := not_lt.mpr hx1
    have h2 : ¬ R < x := not_lt.mpr hx2
    dsimp [φ]
    rw [if_neg h1, if_neg h2]
    by_cases hxc : x ∈ cuts
    · rw [if_pos hxc]; exact ⟨hx1, hx2⟩
    · rw [if_neg hxc]
      constructor <;> linarith [hc_ge (idx x), hc_ge (idx x + 1), hc_le (idx x), hc_le (idx x + 1)]
  have hφ_mono : Monotone φ := by
    intro x y hxy
    by_cases hxL : x < -R
    · have hφx : φ x = -R - 1 := if_pos hxL
      rw [hφx]
      by_cases hyL : y < -R
      · dsimp [φ]; rw [if_pos hyL]
      · push Not at hyL
        by_cases hyR : R < y
        · dsimp [φ]; rw [if_neg (not_lt.mpr hyL), if_pos hyR]; linarith
        · push Not at hyR
          linarith [(hφ_in_Icc y hyL hyR).1]
    · push Not at hxL
      have hyL : ¬ y < -R := not_lt.mpr (le_trans hxL hxy)
      by_cases hyR : R < y
      · have hφy : φ y = R + 1 := by dsimp [φ]; rw [if_neg hyL, if_pos hyR]
        rw [hφy]
        by_cases hxR : R < x
        · dsimp [φ]; rw [if_neg (not_lt.mpr hxL), if_pos hxR]
        · push Not at hxR
          linarith [(hφ_in_Icc x hxL hxR).2]
      · push Not at hyR
        have hxR : x ≤ R := le_trans hxy hyR
        have hφx_def : φ x = if x ∈ cuts then x else (c (idx x) + c (idx x + 1)) / 2 := by
          dsimp [φ]; rw [if_neg (not_lt.mpr hxL), if_neg (not_lt.mpr hxR)]
        have hφy_def : φ y = if y ∈ cuts then y else (c (idx y) + c (idx y + 1)) / 2 := by
          dsimp [φ]; rw [if_neg hyL, if_neg (not_lt.mpr hyR)]
        rw [hφx_def, hφy_def]
        by_cases hxc : x ∈ cuts <;> by_cases hyc : y ∈ cuts
        · rw [if_pos hxc, if_pos hyc]; exact hxy
        · rw [if_pos hxc, if_neg hyc]
          have hy1 : -R < y := lt_of_le_of_ne (le_trans hxL hxy) (fun h => hyc (h ▸ hnegR_mem))
          have hy2 : y < R := lt_of_le_of_ne hyR (fun h => hyc (h.symm ▸ hR_mem))
          obtain ⟨_, hcy1, hcy2⟩ := hidx_props y hy1 hy2 hyc
          obtain ⟨j, hjr, hjx⟩ := Finset.mem_image.mp hxc
          have hcj_lt : c j < y := by
            rw [hjx]
            exact lt_of_le_of_ne hxy (fun h => hyc (h ▸ hxc))
          have hj_le : j ≤ idx y := by
            apply Finset.le_sup (f := id)
            exact Finset.mem_filter.mpr ⟨hjr, hcj_lt⟩
          have hxj : x ≤ c (idx y) := by rw [← hjx]; exact hc_mono hj_le
          linarith
        · rw [if_neg hxc, if_pos hyc]
          have hx1 : -R < x := lt_of_le_of_ne hxL (fun h => hxc (h ▸ hnegR_mem))
          have hx2 : x < R := lt_of_le_of_ne hxR (fun h => hxc (h.symm ▸ hR_mem))
          obtain ⟨_, hcx1, hcx2⟩ := hidx_props x hx1 hx2 hxc
          obtain ⟨j, _, hjy⟩ := Finset.mem_image.mp hyc
          have hidx_lt : idx x < j := by
            by_contra hge
            push Not at hge
            have := hc_mono hge
            linarith
          have h1 : c (idx x + 1) ≤ y := by rw [← hjy]; exact hc_mono (by omega)
          linarith
        · rw [if_neg hxc, if_neg hyc]
          have hx1 : -R < x := lt_of_le_of_ne hxL (fun h => hxc (h ▸ hnegR_mem))
          have hx2 : x < R := lt_of_le_of_ne hxR (fun h => hxc (h.symm ▸ hR_mem))
          have hy1 : -R < y := lt_of_le_of_ne (le_trans hxL hxy) (fun h => hyc (h ▸ hnegR_mem))
          have hy2 : y < R := lt_of_le_of_ne hyR (fun h => hyc (h.symm ▸ hR_mem))
          obtain ⟨_, hcx1, hcx2⟩ := hidx_props x hx1 hx2 hxc
          obtain ⟨_, hcy1, hcy2⟩ := hidx_props y hy1 hy2 hyc
          have hle : idx x ≤ idx y := hidx_mono hxy
          rcases hle.eq_or_lt with heq | hlt
          · rw [heq]
          · have h1 : c (idx x + 1) ≤ c (idx y) := hc_mono (by omega)
            linarith
  let g : ℝ → ℝ := f ∘ φ
  refine ⟨g, fun x => hf0 (φ x), ⟨R, ?_⟩, ⟨cuts, ?_⟩,
    OMA.Proof_arxiv_2407_06734_R1_H2.eVariationOn_comp_monotone hφ_mono, ?_⟩
  · intro x hx
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hxL | hxR
    · dsimp [g, φ]; rw [if_pos hxL]
      exact hf_out (-R - 1) (Or.inl (by linarith))
    · dsimp [g, φ]; rw [if_neg (by linarith), if_pos hxR]
      exact hf_out (R + 1) (Or.inr (by linarith))
  · intro x y hxy hdisj
    have hnotmem : ∀ z ∈ Icc x y, z ∉ cuts := fun z hz hzc =>
      Set.disjoint_left.mp hdisj hz (Finset.mem_coe.mpr hzc)
    have hxnot : x ∉ cuts := hnotmem x ⟨le_rfl, hxy⟩
    have hynot : y ∉ cuts := hnotmem y ⟨hxy, le_rfl⟩
    have hnegR_not : -R ∉ Icc x y := fun h => hnotmem (-R) h hnegR_mem
    have hR_not : R ∉ Icc x y := fun h => hnotmem R h hR_mem
    by_cases hxL : x < -R
    · have hyL : y < -R := by
        by_contra hyge; push Not at hyge
        exact hnegR_not ⟨hxL.le, hyge⟩
      dsimp [g, φ]; rw [if_pos hxL, if_pos hyL]
    · push Not at hxL
      have hx1 : -R < x := lt_of_le_of_ne hxL (fun h => hxnot (h ▸ hnegR_mem))
      by_cases hxR : R < x
      · have hyR : R < y := lt_of_lt_of_le hxR hxy
        dsimp [g, φ]; rw [if_neg (by linarith), if_pos hxR, if_neg (by linarith), if_pos hyR]
      · push Not at hxR
        have hx2 : x < R := lt_of_le_of_ne hxR (fun h => hxnot (h.symm ▸ hR_mem))
        have hy2 : y < R := by
          by_contra hyge; push Not at hyge
          exact hR_not ⟨hxR, hyge⟩
        have hy1 : -R < y := lt_of_lt_of_le hx1 hxy
        obtain ⟨hxk_le, hcx1, hcx2⟩ := hidx_props x hx1 hx2 hxnot
        have hidx_eq : idx x = idx y := by
          apply le_antisymm (hidx_mono hxy)
          obtain ⟨hyk_le, hcy1, _⟩ := hidx_props y hy1 hy2 hynot
          by_contra hlt
          push Not at hlt
          have h1 : c (idx x + 1) ≤ c (idx y) := hc_mono (by omega)
          have hc_in : c (idx x + 1) ∈ Icc x y := ⟨hcx2.le, le_trans h1 hcy1.le⟩
          have hc_mem : c (idx x + 1) ∈ cuts :=
            Finset.mem_image.mpr ⟨idx x + 1, Finset.mem_range.mpr (by omega), rfl⟩
          exact hnotmem _ hc_in hc_mem
        dsimp [g, φ]
        rw [if_neg (by linarith), if_neg (by linarith), if_neg hxnot,
            if_neg (by linarith), if_neg (by linarith), if_neg hynot, hidx_eq]
  · intro x
    by_cases hxL : x < -R
    · dsimp [g, φ]; rw [if_pos hxL]
      rw [hf_out (-R - 1) (Or.inl (by linarith)), hf_out x (Or.inl hxL.le)]
      simpa using hε.le
    · push Not at hxL
      by_cases hxR : R < x
      · dsimp [g, φ]; rw [if_neg (by linarith), if_pos hxR]
        rw [hf_out (R + 1) (Or.inr (by linarith)), hf_out x (Or.inr hxR.le)]
        simpa using hε.le
      · push Not at hxR
        by_cases hxc : x ∈ cuts
        · dsimp [g, φ]; rw [if_neg (by linarith), if_neg (by linarith), if_pos hxc]
          simpa using hε.le
        · have hx1 : -R < x := lt_of_le_of_ne hxL (fun h => hxc (h ▸ hnegR_mem))
          have hx2 : x < R := lt_of_le_of_ne hxR (fun h => hxc (h.symm ▸ hR_mem))
          obtain ⟨hk_le, hcx1, hcx2⟩ := hidx_props x hx1 hx2 hxc
          set k := idx x
          set m := (c k + c (k + 1)) / 2
          have hm1 : c k < m := by dsimp [m]; linarith
          have hm2 : m < c (k + 1) := by dsimp [m]; linarith
          have hinterval_bound : ∀ z : ℝ, c k < z → z < c (k + 1) →
              (k : ℝ) * ε ≤ V z ∧ V z < ((k + 1 : ℕ) : ℝ) * ε := by
            intro z hz1 hz2
            have hzR : z < R := lt_of_lt_of_le hz2 (hc_le (k + 1))
            have hznegR : -R < z := lt_of_le_of_lt (hc_ge k) hz1
            constructor
            · obtain ⟨w, hwS, hwz⟩ := exists_lt_of_csInf_lt (hS_nonempty k) hz1
              rcases hwS with ⟨_, hwV⟩ | rfl
              · exact le_trans hwV (hV_mono hwz.le)
              · linarith
            · by_contra hge
              push Not at hge
              have hzS : z ∈ S (k + 1) := Or.inl ⟨⟨hznegR.le, hzR.le⟩, hge⟩
              have hle : c (k + 1) ≤ z := csInf_le (hS_bdd (k + 1)) hzS
              linarith
          have ⟨hVx1, hVx2⟩ := hinterval_bound x hcx1 hcx2
          have ⟨hVm1, hVm2⟩ := hinterval_bound m hm1 hm2
          have hφx : φ x = m := by
            dsimp [φ]; rw [if_neg (by linarith), if_neg (by linarith), if_neg hxc]
          change |f (φ x) - f x| ≤ ε
          rw [hφx]
          rcases le_total x m with hxm | hmx
          · have hd := hV_diff x m hxm
            have : ((k + 1 : ℕ) : ℝ) * ε = (k : ℝ) * ε + ε := by push_cast; ring
            linarith
          · have hd := hV_diff m x hmx
            rw [abs_sub_comm] at hd
            have : ((k + 1 : ℕ) : ℝ) * ε = (k : ℝ) * ε + ε := by push_cast; ring
            linarith
