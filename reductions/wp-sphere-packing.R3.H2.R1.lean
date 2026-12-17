import OMAReductions.R_wp_sphere_packing_R3

/-!
# Excluded volume in dimension five by sampling the scaled `D₅` lattice

The sites are `√2 • (c + 2z)` with `c` one of the sixteen even weight binary
words of length five and `z ∈ ℤ⁵`. They form `√2 • D₅`, whose minimal distance
is `2` and whose covolume is `8 √2`. Sample the excluded set at all sites. For
each word the half-open sampling boxes `[0, 2√2)⁵` are disjoint, so the
integral of its hit count costs at most one copy of the excluded volume. The
parameter box has volume `128 √2 = 16 · 8 √2`.

If a finite packing hits too few sites, a smallest such family has exactly
one more center than sites. Every site is hit at least twice, and a shared
site crosses every nontrivial cut. This bounds the diameter. The covering
radius `√(5/2) < 2` of the lattice then forces a pair of centers within
`√(5/2)` of the same site. Moving that site into the base period leaves the
bounded replacement test in `H2`. `H1` is the covering radius estimate on a
single box, a finite geometric check; `H2` is the conditional local input.
-/

namespace OMA.R_wp_sphere_packing_R3_H2_R1

open Set Metric MeasureTheory OMA.S_wp_sphere_packing
open scoped Classical ENNReal

private def word : Fin 16 → Fin 5 → ℝ :=
  ![![0,0,0,0,0], ![1,1,0,0,0], ![1,0,1,0,0], ![1,0,0,1,0], ![1,0,0,0,1], ![0,1,1,0,0],
      ![0,1,0,1,0], ![0,1,0,0,1], ![0,0,1,1,0], ![0,0,1,0,1], ![0,0,0,1,1], ![1,1,1,1,0],
      ![1,1,1,0,1], ![1,1,0,1,1], ![1,0,1,1,1], ![0,1,1,1,1]]

private noncomputable def site (j : (Fin 16 × (Fin 5 → ℤ))) : (EuclideanSpace ℝ (Fin 5)) :=
  WithLp.toLp 2 (fun i => Real.sqrt 2 * (word j.1 i + 2 * (j.2 i : ℝ)))

private def box : Set (EuclideanSpace ℝ (Fin 5)) :=
  WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin 5 => Ico (0 : ℝ) (2 * Real.sqrt 2))

private lemma box_meas : MeasurableSet box :=
  (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).preimage
    (PiLp.volume_preserving_ofLp (Fin 5)).measurable

private lemma box_vol : volume box = ENNReal.ofReal (128 * Real.sqrt 2) := by
  unfold box
  rw [(PiLp.volume_preserving_ofLp (Fin 5)).measure_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).nullMeasurableSet,
    Real.volume_pi_Ico]
  simp only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]
  congr 1
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  calc (2 * Real.sqrt 2) ^ 5 = 32 * (Real.sqrt 2 ^ 2) ^ 2 * Real.sqrt 2 := by ring
    _ = 128 * Real.sqrt 2 := by rw [h2]; ring

private lemma unique_period (a : Fin 16) {z w : (Fin 5 → ℤ)} {x : (EuclideanSpace ℝ (Fin 5))}
    (hz : x - site (a,z) ∈ box) (hw : x - site (a,w) ∈ box) : z = w := by
  funext i
  have h := hz i (mem_univ i)
  have k := hw i (mem_univ i)
  change 0 ≤ x i - Real.sqrt 2 * (word a i + 2 * (z i : ℝ)) ∧
    x i - Real.sqrt 2 * (word a i + 2 * (z i : ℝ)) < 2 * Real.sqrt 2 at h
  change 0 ≤ x i - Real.sqrt 2 * (word a i + 2 * (w i : ℝ)) ∧
    x i - Real.sqrt 2 * (word a i + 2 * (w i : ℝ)) < 2 * Real.sqrt 2 at k
  have hs : 0 < Real.sqrt 2 := by positivity
  have h₁ : z i < w i + 1 := by
    have : Real.sqrt 2 * (2 * (z i : ℝ)) < Real.sqrt 2 * (2 * ((w i : ℝ) + 1)) := by linarith
    exact_mod_cast (show (z i : ℝ) < w i + 1 by linarith [lt_of_mul_lt_mul_left this hs.le])
  have h₂ : w i < z i + 1 := by
    have : Real.sqrt 2 * (2 * (w i : ℝ)) < Real.sqrt 2 * (2 * ((z i : ℝ) + 1)) := by linarith
    exact_mod_cast (show (w i : ℝ) < z i + 1 by linarith [lt_of_mul_lt_mul_left this hs.le])
  omega

private def hits (U : Set (EuclideanSpace ℝ (Fin 5))) (j : (Fin 16 × (Fin 5 → ℤ))) : Set (EuclideanSpace ℝ (Fin 5)) :=
  box ∩ (fun t => t + site j) ⁻¹' U

private lemma sampling (U : Set (EuclideanSpace ℝ (Fin 5))) (hu : MeasurableSet U) :
    (∑' j : (Fin 16 × (Fin 5 → ℤ)), volume (hits U j)) ≤ 16 * volume U := by
  have oneWord (a : Fin 16) : (∑' z : (Fin 5 → ℤ), volume (hits U (a,z))) ≤ volume U := by
    let D (z : (Fin 5 → ℤ)) := U ∩ (fun x => x - site (a,z)) ⁻¹' box
    have hd : Pairwise (fun z w => Disjoint (D z) (D w)) := by
      intro z w h
      exact Set.disjoint_left.mpr fun _ hx hy => h (unique_period a hx.2 hy.2)
    have hm (z : (Fin 5 → ℤ)) : MeasurableSet (D z) :=
      hu.inter (box_meas.preimage (measurable_id.sub_const _))
    have eq (z : (Fin 5 → ℤ)) : volume (hits U (a,z)) = volume (D z) := by
      rw [← measure_preimage_add_right volume (site (a,z)) (D z)]
      congr 1
      ext x
      simp [hits, D, and_comm]
    simp_rw [eq]
    rw [← measure_iUnion hd hm]
    exact measure_mono (iUnion_subset fun _ => inter_subset_left)
  rw [ENNReal.tsum_prod (f := fun a z => volume (hits U (a,z))), tsum_fintype]
  exact (Finset.sum_le_sum fun a _ => oneWord a).trans (by simp)

private lemma average (U : Set (EuclideanSpace ℝ (Fin 5))) (hu : MeasurableSet U) (m : ℕ)
    (hc : ∀ t : (EuclideanSpace ℝ (Fin 5)), ∃ S : Finset (Fin 16 × (Fin 5 → ℤ)), m ≤ S.card ∧ ∀ j ∈ S, t + site j ∈ U) :
    (m : ℝ≥0∞) * ENNReal.ofReal (128 * Real.sqrt 2) ≤ 16 * volume U := by
  let f (j : (Fin 16 × (Fin 5 → ℤ))) := (hits U j).indicator (1 : (EuclideanSpace ℝ (Fin 5)) → ℝ≥0∞)
  have hm (j : (Fin 16 × (Fin 5 → ℤ))) : MeasurableSet (hits U j) :=
    box_meas.inter (hu.preimage (measurable_id.add_const _))
  have h : box.indicator (fun _ => (m : ℝ≥0∞)) ≤ fun t => ∑' j : (Fin 16 × (Fin 5 → ℤ)), f j t := by
    intro t
    by_cases ht : t ∈ box
    · rw [indicator_of_mem ht]
      obtain ⟨S, hS, hU⟩ := hc t
      refine le_trans ?_ (ENNReal.sum_le_tsum (f := fun j => f j t) S)
      have he (j) (hj : j ∈ S) : f j t = 1 :=
        indicator_of_mem (show t ∈ hits U j from ⟨ht, hU j hj⟩) _
      simpa [Finset.sum_congr rfl he] using (show (m : ℝ≥0∞) ≤ S.card by exact_mod_cast hS)
    · rw [indicator_of_notMem ht]
      exact bot_le
  have hi := lintegral_mono (μ := volume) h
  rw [lintegral_indicator box_meas, setLIntegral_const, box_vol,
    lintegral_tsum (fun j => (measurable_one.indicator (hm j)).aemeasurable)] at hi
  have he (j : (Fin 16 × (Fin 5 → ℤ))) : (∫⁻ t, f j t) = volume (hits U j) := lintegral_indicator_one (hm j)
  change (m : ℝ≥0∞) * ENNReal.ofReal (128 * Real.sqrt 2) ≤ ∑' j : (Fin 16 × (Fin 5 → ℤ)), ∫⁻ t, f j t at hi
  simp_rw [he] at hi
  exact hi.trans (sampling U hu)

private def CoverRadius : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin 5), (∀ i, 0 ≤ x i ∧ x i < 2 * Real.sqrt 2) →
    ∃ a : Fin 16, ∃ z : Fin 5 → ℤ, dist x (site (a,z)) ≤ Real.sqrt (5 / 2)

private def Replacement : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : ι → (EuclideanSpace ℝ (Fin 5))) (T : Finset (Fin 16 × (Fin 5 → ℤ))), Fintype.card ι = T.card + 1 →
    (∀ i k, i ≠ k → 2 ≤ dist (f i) (f k)) →
    (∀ i k, dist (f i) (f k) ≤ 4 * (T.card : ℝ)) →
    (∃ a : Fin 16, ∃ i k, i ≠ k ∧ dist (f i) (site (a,0)) ≤ Real.sqrt (5 / 2) ∧
      dist (f k) (site (a,0)) ≤ Real.sqrt (5 / 2)) →
    (∀ j ∈ T, ∃ i k, i ≠ k ∧ dist (f i) (site j) < 2 ∧ dist (f k) (site j) < 2) →
    ∃ i, ∃ j ∉ T, dist (f i) (site j) < 2

private lemma cover (h : CoverRadius) (x : (EuclideanSpace ℝ (Fin 5))) : ∃ j : (Fin 16 × (Fin 5 → ℤ)), dist x (site j) ≤ Real.sqrt (5 / 2) := by
  have hs : 0 < 2 * Real.sqrt 2 := by positivity
  let z : (Fin 5 → ℤ) := fun i => ⌊x i / (2 * Real.sqrt 2)⌋
  let v : (EuclideanSpace ℝ (Fin 5)) := WithLp.toLp 2 (fun i => Real.sqrt 2 * (2 * (z i : ℝ)))
  obtain ⟨a,w,hw⟩ := h (x - v) (by
    intro i
    change 0 ≤ x i - Real.sqrt 2 * (2 * (⌊x i / (2 * Real.sqrt 2)⌋ : ℝ)) ∧
      x i - Real.sqrt 2 * (2 * (⌊x i / (2 * Real.sqrt 2)⌋ : ℝ)) < 2 * Real.sqrt 2
    have h₁ := (le_div_iff₀ hs).mp (Int.floor_le (x i / (2 * Real.sqrt 2)))
    have h₂ := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (x i / (2 * Real.sqrt 2)))
    constructor <;> nlinarith)
  refine ⟨(a,w + z), ?_⟩
  have e : site (a,w + z) - v = site (a,w) := by
    ext i
    change Real.sqrt 2 * (word a i + 2 * ((w i + z i : ℤ) : ℝ)) - Real.sqrt 2 * (2 * (z i : ℝ)) =
      Real.sqrt 2 * (word a i + 2 * (w i : ℝ))
    push_cast
    ring
  rw [← dist_sub_right x (site (a,w + z)) v, e]
  exact hw

private lemma diameter (F : Finset (EuclideanSpace ℝ (Fin 5)))
    (cross : ∀ A : Finset (EuclideanSpace ℝ (Fin 5)), A ⊂ F → A.Nonempty →
      ∃ x ∈ A, ∃ y ∈ F, y ∉ A ∧ dist x y < 4)
    (x : (EuclideanSpace ℝ (Fin 5))) (hx : x ∈ F) (y : (EuclideanSpace ℝ (Fin 5))) (hy : y ∈ F) :
    dist x y ≤ 4 * ((F.card - 1 : ℕ) : ℝ) := by
  have grow (n : ℕ) (hn : n < F.card) :
      ∃ A ⊆ F, A.card = n + 1 ∧ ∀ a ∈ A, dist x a ≤ 4 * (n : ℝ) := by
    induction n with
    | zero => exact ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨A,hA,ha,hb⟩ := ih (by omega)
      have hs : A ⊂ F := ⟨hA, fun h => by have := Finset.card_le_card h; omega⟩
      obtain ⟨u,hu,v,hv,hva,hlt⟩ := cross A hs (Finset.card_pos.mp (by omega))
      refine ⟨insert v A, Finset.insert_subset hv hA, by rw [Finset.card_insert_of_notMem hva, ha], ?_⟩
      intro z hz
      rw [Nat.cast_succ]
      rcases Finset.mem_insert.mp hz with rfl | hz
      · linarith [dist_triangle x u z, hb u hu]
      · linarith [hb z hz]
  have hp := Finset.card_pos.mpr (show F.Nonempty from ⟨x,hx⟩)
  obtain ⟨A,ha,he,hb⟩ := grow (F.card - 1) (by omega)
  exact hb y ((Finset.eq_of_subset_of_card_le ha (by omega)).symm ▸ hy)

private def covers (F : Finset (EuclideanSpace ℝ (Fin 5))) (S : Finset (Fin 16 × (Fin 5 → ℤ))) : Prop :=
  ∀ x ∈ F, ∀ j : (Fin 16 × (Fin 5 → ℤ)), dist x (site j) < 2 → j ∈ S

private lemma normalize (h : Replacement) (F : Finset (EuclideanSpace ℝ (Fin 5))) (S : Finset (Fin 16 × (Fin 5 → ℤ)))
    (hp : IsSpherePacking 5 (↑F : Set (EuclideanSpace ℝ (Fin 5)))) (hc : covers F S)
    (he : F.card = S.card + 1)
    (hd : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 4 * (S.card : ℝ))
    (hdbl : ∀ j ∈ S, ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ dist x (site j) < 2 ∧ dist y (site j) < 2)
    (j₀ : (Fin 16 × (Fin 5 → ℤ))) (x y : (EuclideanSpace ℝ (Fin 5))) (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y)
    (hx' : dist x (site j₀) ≤ Real.sqrt (5 / 2)) (hy' : dist y (site j₀) ≤ Real.sqrt (5 / 2)) :
    False := by
  let v : (EuclideanSpace ℝ (Fin 5)) := WithLp.toLp 2 (fun i => Real.sqrt 2 * (2 * (j₀.2 i : ℝ)))
  let r : (Fin 16 × (Fin 5 → ℤ)) → (Fin 16 × (Fin 5 → ℤ)) := fun j => (j.1, j.2 - j₀.2)
  have hr : Function.Injective r := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simpa [r] using e
  have eq (j : (Fin 16 × (Fin 5 → ℤ))) : site (r j) = site j - v := by
    ext i
    change Real.sqrt 2 * (word j.1 i + 2 * ((j.2 i - j₀.2 i : ℤ) : ℝ)) =
      Real.sqrt 2 * (word j.1 i + 2 * (j.2 i : ℝ)) - Real.sqrt 2 * (2 * (j₀.2 i : ℝ))
    push_cast
    ring
  have eq₀ : site (j₀.1,0) = site j₀ - v := by simpa [r] using eq j₀
  obtain ⟨i,j,hj,hit⟩ := h F (fun a => a.val - v) (S.image r)
    (by rw [Fintype.card_coe, Finset.card_image_of_injective _ hr, he])
    (fun a b hab => by rw [dist_sub_right]; exact hp _ a.property _ b.property (Subtype.val_injective.ne hab))
    (fun a b => by rw [dist_sub_right, Finset.card_image_of_injective _ hr]; exact hd _ a.property _ b.property)
    ⟨j₀.1, ⟨x,hx⟩, ⟨y,hy⟩, fun e => hne (congrArg Subtype.val e),
      by simpa only [eq₀, dist_sub_right] using hx', by simpa only [eq₀, dist_sub_right] using hy'⟩
    (by
      intro j hj
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨a,ha,b,hb,hab,h₁,h₂⟩ := hdbl u hu
      exact ⟨⟨a,ha⟩, ⟨b,hb⟩, fun e => hab (congrArg Subtype.val e),
        by simpa only [eq, dist_sub_right] using h₁, by simpa only [eq, dist_sub_right] using h₂⟩)
  let k : (Fin 16 × (Fin 5 → ℤ)) := (j.1,j.2 + j₀.2)
  have hk : r k = j := by simp [r,k]
  have hh : site j = site k - v := hk ▸ eq k
  rw [hh, dist_sub_right] at hit
  exact hj (Finset.mem_image.mpr ⟨k,hc _ i.property k hit,hk⟩)

private lemma count_sites (h₁ : CoverRadius) (h₂ : Replacement) (F : Finset (EuclideanSpace ℝ (Fin 5)))
    (hp : IsSpherePacking 5 (↑F : Set (EuclideanSpace ℝ (Fin 5)))) (S : Finset (Fin 16 × (Fin 5 → ℤ))) (hc : covers F S) :
    F.card ≤ S.card := by
  induction F using Finset.strongInductionOn generalizing S with
  | _ F ih =>
    by_contra! bad
    have small (A : Finset (EuclideanSpace ℝ (Fin 5))) (ha : A ⊂ F) (T : Finset (Fin 16 × (Fin 5 → ℤ))) (ht : covers A T) :
        A.card ≤ T.card :=
      ih A ha (fun x hx y hy => hp x (ha.1 hx) y (ha.1 hy)) T ht
    obtain ⟨x₀,hx₀⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
    have he : F.card = S.card + 1 := by
      have h := small _ (Finset.erase_ssubset hx₀) S
        (fun x hx => hc x (Finset.mem_of_mem_erase hx))
      rw [Finset.card_erase_of_mem hx₀] at h
      omega
    have dbl (j : (Fin 16 × (Fin 5 → ℤ))) (hj : j ∈ S) (x : (EuclideanSpace ℝ (Fin 5))) (hx : x ∈ F) :
        ∃ y ∈ F, y ≠ x ∧ dist y (site j) < 2 := by
      by_contra! h
      have h' := small _ (Finset.erase_ssubset hx) (S.erase j) (by
        intro y hy k hk
        obtain ⟨hyx,hyF⟩ := Finset.mem_erase.mp hy
        refine Finset.mem_erase.mpr ⟨?_,hc y hyF k hk⟩
        rintro rfl
        exact (h y hyF hyx).not_gt hk)
      rw [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hj] at h'
      have := Finset.card_pos.mpr (show S.Nonempty from ⟨j,hj⟩)
      omega
    have cross : ∀ A : Finset (EuclideanSpace ℝ (Fin 5)), A ⊂ F → A.Nonempty →
        ∃ x ∈ A, ∃ y ∈ F, y ∉ A ∧ dist x y < 4 := by
      intro A ha hne
      let touch := fun j : (Fin 16 × (Fin 5 → ℤ)) => ∃ x ∈ A, dist x (site j) < 2
      have hA := small A ha (S.filter touch) (fun x hx j hj =>
        Finset.mem_filter.mpr ⟨hc x (ha.1 hx) j hj, x,hx,hj⟩)
      have hs : F \ A ⊂ F := by
        obtain ⟨a,ha'⟩ := hne
        exact (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
          ⟨a,ha.1 ha',fun h => (Finset.mem_sdiff.mp h).2 ha'⟩
      by_contra! h
      have hB := small _ hs (S.filter fun j => ¬ touch j) (by
        intro y hy j hj
        obtain ⟨hyF,hyA⟩ := Finset.mem_sdiff.mp hy
        refine Finset.mem_filter.mpr ⟨hc _ hyF _ hj, ?_⟩
        rintro ⟨x,hx,hxj⟩
        rw [dist_comm] at hj
        linarith [h x hx y hyF hyA, dist_triangle x (site j) y])
      rw [Finset.card_sdiff_of_subset ha.1] at hB
      have ht : (S.filter touch).card + (S.filter fun j => ¬ touch j).card = S.card :=
        Finset.card_filter_add_card_filter_not touch
      omega
    choose g hg using cover h₁
    have gm : MapsTo g (↑F : Set (EuclideanSpace ℝ (Fin 5))) (↑S : Set (Fin 16 × (Fin 5 → ℤ))) := by
      intro x hx
      exact hc x hx _ ((hg x).trans_lt ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)))
    obtain ⟨x,hx,y,hy,hne,hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to bad gm
    refine normalize h₂ F S hp hc he ?_ ?_ (g x) x y hx hy hne (hg x) (hxy.symm ▸ hg y)
    · intro a ha b hb
      simpa only [he, Nat.add_sub_cancel] using diameter F cross a ha b hb
    · intro j hj
      obtain ⟨a,ha,_,ha'⟩ := dbl j hj x₀ hx₀
      obtain ⟨b,hb,hba,hb'⟩ := dbl j hj a ha
      exact ⟨a,ha,b,hb,hba.symm,ha',hb'⟩

/-- The covering-radius estimate on a single cube. -/
def H1 : Prop :=
  let c : Fin 16 → Fin 5 → ℝ :=
    ![![0,0,0,0,0], ![1,1,0,0,0], ![1,0,1,0,0], ![1,0,0,1,0], ![1,0,0,0,1], ![0,1,1,0,0],
      ![0,1,0,1,0], ![0,1,0,0,1], ![0,0,1,1,0], ![0,0,1,0,1], ![0,0,0,1,1], ![1,1,1,1,0],
      ![1,1,1,0,1], ![1,1,0,1,1], ![1,0,1,1,1], ![0,1,1,1,1]]
  ∀ x : EuclideanSpace ℝ (Fin 5), (∀ i, 0 ≤ x i ∧ x i < 2 * Real.sqrt 2) →
    ∃ a : Fin 16, ∃ z : Fin 5 → ℤ,
      dist x (WithLp.toLp 2 (fun i => Real.sqrt 2 * (c a i + 2 * (z i : ℝ)))) ≤ Real.sqrt (5 / 2)

/-- A normalized replacement test. In a patch with one extra center,
each removed site must be shared. One base word even has two nearby
centers in its closed covering ball. -/
def H2 : Prop :=
  let c : Fin 16 → Fin 5 → ℝ :=
    ![![0,0,0,0,0], ![1,1,0,0,0], ![1,0,1,0,0], ![1,0,0,1,0], ![1,0,0,0,1], ![0,1,1,0,0],
      ![0,1,0,1,0], ![0,1,0,0,1], ![0,0,1,1,0], ![0,0,1,0,1], ![0,0,0,1,1], ![1,1,1,1,0],
      ![1,1,1,0,1], ![1,1,0,1,1], ![1,0,1,1,1], ![0,1,1,1,1]]
  let p : (Fin 16 × (Fin 5 → ℤ)) → EuclideanSpace ℝ (Fin 5) :=
    fun j => WithLp.toLp 2 (fun i => Real.sqrt 2 * (c j.1 i + 2 * (j.2 i : ℝ)))
  ∀ (ι : Type) [Fintype ι] (f : ι → EuclideanSpace ℝ (Fin 5))
    (S : Finset (Fin 16 × (Fin 5 → ℤ))), Fintype.card ι = S.card + 1 →
    (∀ i k, i ≠ k → 2 ≤ dist (f i) (f k)) →
    (∀ i k, dist (f i) (f k) ≤ 4 * (S.card : ℝ)) →
    (∃ a : Fin 16, ∃ i k, i ≠ k ∧ dist (f i) (p (a,0)) ≤ Real.sqrt (5 / 2) ∧
      dist (f k) (p (a,0)) ≤ Real.sqrt (5 / 2)) →
    (∀ j ∈ S, ∃ i k, i ≠ k ∧ dist (f i) (p j) < 2 ∧ dist (f k) (p j) < 2) →
    ∃ i, ∃ j ∉ S, dist (f i) (p j) < 2

theorem main : H1 → H2 → OMA.R_wp_sphere_packing_R3.H2 := by
  intro h₁ h₂ F hp _ _
  let U := ⋃ x ∈ F, ball x (2 : ℝ)
  have hu : MeasurableSet U :=
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball).measurableSet
  have bound := average U hu F.card (by
    intro t
    let A := {j : (Fin 16 × (Fin 5 → ℤ)) | t + site j ∈ U}
    rcases A.finite_or_infinite with h | h
    · refine ⟨h.toFinset, ?_, fun j hj => h.mem_toFinset.mp hj⟩
      let f := fun x : (EuclideanSpace ℝ (Fin 5)) => x - t
      have hi : Function.Injective f := fun _ _ e => sub_left_inj.mp e
      have pack : IsSpherePacking 5 (↑(F.image f) : Set (EuclideanSpace ℝ (Fin 5))) := by
        intro a ha b hb hab
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
        unfold f
        rw [dist_sub_right]
        exact hp _ hx _ hy (fun e => hab (congrArg f e))
      rw [← Finset.card_image_of_injective F hi]
      apply count_sites h₁ h₂ _ pack
      intro a ha j hj
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      apply h.mem_toFinset.mpr
      refine Set.mem_iUnion₂.mpr ⟨x,hx,?_⟩
      rw [mem_ball, dist_comm, dist_eq_norm, show x - (t + site j) = f x - site j by unfold f; abel,
        ← dist_eq_norm]
      exact hj
    · obtain ⟨S,hs,he⟩ := h.exists_subset_card_eq F.card
      exact ⟨S,he.ge,fun _ hj => hs hj⟩)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp)
    (show volume U ≠ ⊤ from OMA.R_wp_sphere_packing_R3.excluded_finite F)) bound
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 128 * Real.sqrt 2 by positivity)] at hr
  change (F.card : ℝ) * (8 * Real.sqrt 2) ≤ (volume U).toReal
  linarith

end OMA.R_wp_sphere_packing_R3_H2_R1
