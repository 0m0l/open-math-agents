import OMAStatements.S_mo_356531
import Mathlib
open Set Filter Metric
open scoped Topology

namespace OMA_Helpers

variable {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

def carrier (G : Subgroup Bˣ) : Set B := Units.val '' (G : Set Bˣ)

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
theorem one_mem_carrier (G : Subgroup Bˣ) : (1 : B) ∈ carrier G :=
  ⟨1, G.one_mem, rfl⟩

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
theorem infDist_step (G : Subgroup Bˣ) {p : B} (hp : p ∈ carrier G) (v w : B) :
    infDist w (carrier G) ≤
      ‖w - p * v‖ + (1 + ‖p - 1‖) * infDist v (carrier G) := by
  obtain ⟨g, hg, rfl⟩ := hp
  let c : ℝ := 1 + ‖(g : B) - 1‖
  have hc : 0 < c := by dsimp [c]; positivity
  have hb : (infDist w (carrier G) - ‖w - (g : B) * v‖) / c ≤ infDist v (carrier G) := by
    apply (le_infDist ⟨1, one_mem_carrier G⟩).2
    rintro y ⟨k, hk, rfl⟩
    apply (div_le_iff₀ hc).2
    have hgk : (↑(g * k) : B) ∈ carrier G := ⟨g * k, G.mul_mem hg hk, rfl⟩
    have hmul : ‖(g : B) * (v - (k : B))‖ ≤ c * ‖v - (k : B)‖ := by
      calc
        ‖(g : B) * (v - (k : B))‖ =
            ‖((g : B) - 1) * (v - (k : B)) + (v - (k : B))‖ := by
              rw [sub_mul, one_mul, sub_add_cancel]
        _ ≤ ‖((g : B) - 1) * (v - (k : B))‖ + ‖v - (k : B)‖ := norm_add_le _ _
        _ ≤ c * ‖v - (k : B)‖ := by
          dsimp [c]
          rw [add_mul, one_mul, add_comm]
          exact add_le_add_right (norm_mul_le _ _) _
    calc
      infDist w (carrier G) - ‖w - (g : B) * v‖ ≤
          dist w (↑(g * k) : B) - ‖w - (g : B) * v‖ :=
            sub_le_sub_right (infDist_le_dist_of_mem hgk) _
      _ ≤ dist v (k : B) * c := by
        rw [dist_eq_norm, dist_eq_norm, mul_comm _ c, Units.val_mul]
        have he : w - (g : B) * (k : B) =
            (w - (g : B) * v) + (g : B) * (v - (k : B)) := by
          rw [mul_sub, ← add_sub_assoc, sub_add_cancel]
        rw [he]
        linarith [norm_add_le (w - (g : B) * v) ((g : B) * (v - (k : B)))]
  linarith [(div_le_iff₀ hc).1 hb]

omit [CompleteSpace B] in
theorem infDist_slope (G : Subgroup Bˣ) {m s : ℝ → B} {a b x : ℝ}
    (hx : x ∈ Ico a b) (hd : HasDerivWithinAt s (m x * s x) (Icc a b) x)
    (hm : m x ∈ OMA.S_mo_356531.tangentSpace B G)
    {r : ℝ} (hr : ‖m x‖ * infDist (s x) (carrier G) < r) :
    ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ *
      (infDist (s z) (carrier G) - infDist (s x) (carrier G)) < r := by
  obtain ⟨γ, hγ, hγ0, η, hη, hG⟩ := hm
  let p : ℝ → B := fun z => γ (z - x)
  let q : ℝ → B := fun z => s z - p z * s x
  let d : ℝ := infDist (s x) (carrier G)
  have hd0 : 0 ≤ d := infDist_nonneg
  let ε : ℝ := (r - ‖m x‖ * d) / (d + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hr) (by linarith)
  have he : (‖m x‖ + ε) * d + ε = r := by
    have h := (eq_div_iff (by linarith : d + 1 ≠ 0)).mp (show ε = _ from rfl)
    linarith only [h, show (‖m x‖ + ε) * d + ε =
      ‖m x‖ * d + ε * (d + 1) by ring]
  have hp0 : p x = 1 := by simp [p, hγ0]
  have hq0 : q x = 0 := by simp [q, hp0]
  have hp : HasDerivAt p (m x) x := by
    have h := (hasDerivAt_id x).sub_const x
    have hh : HasDerivAt γ (m x) (id x - x) := by simpa using hγ
    simpa [p, Function.comp_def] using hh.scomp x (h := fun z : ℝ => z - x) h
  have hq : HasDerivWithinAt q 0 (Icc a b) x := by
    simpa [q, Pi.sub_def] using hd.sub ((hp.mul_const (s x)).hasDerivWithinAt (s := Icc a b))
  have hI : Icc a b ∈ 𝓝[>] x := by
    apply mem_of_superset ((nhdsWithin_mono x Ioi_subset_Ici_self) (Icc_mem_nhdsGE hx.2))
    exact Icc_subset_Icc_left hx.1
  have hq' := (hq.mono_of_mem_nhdsWithin hI).limsup_norm_slope_le
    (r := ε) (by simpa using hε)
  have hp' := (hp.hasDerivWithinAt (s := Ioi x)).limsup_norm_slope_le
    (r := ‖m x‖ + ε) (by linarith)
  have hg' : ∀ᶠ z in 𝓝[>] x, p z ∈ carrier G := by
    have h : ContinuousAt (fun z : ℝ => z - x) x :=
      continuousAt_id.sub continuousAt_const
    have hh : ∀ᶠ z in 𝓝 x, z - x ∈ Ioo (-η) η := by
      apply h.tendsto
      apply isOpen_Ioo.mem_nhds
      change x - x ∈ Ioo (-η) η
      simpa using (show -η < 0 ∧ 0 < η from ⟨by linarith, hη⟩)
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with z hz
    obtain ⟨g, hg, hgz⟩ := hG (z - x) hz
    exact ⟨g, hg, hgz⟩
  apply Eventually.frequently
  filter_upwards [hp', hq', hg', eventually_mem_nhdsWithin (a := x) (s := Ioi x)]
    with z hpz hqz hgz hzx
  have hz : 0 < z - x := sub_pos.mpr hzx
  rw [Real.norm_eq_abs, abs_of_pos hz, hp0] at hpz
  rw [Real.norm_eq_abs, abs_of_pos hz, hq0, sub_zero] at hqz
  change (z - x)⁻¹ * (infDist (s z) (carrier G) - d) < r
  calc
    _ ≤ (z - x)⁻¹ * (‖q z‖ + ‖p z - 1‖ * d) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hz.le)
      have h := infDist_step G hgz (s x) (s z)
      change infDist (s z) (carrier G) ≤ ‖q z‖ + (1 + ‖p z - 1‖) * d at h
      rw [add_mul, one_mul] at h
      linarith
    _ = ((z - x)⁻¹ * ‖p z - 1‖) * d + (z - x)⁻¹ * ‖q z‖ := by ring
    _ < (‖m x‖ + ε) * d + ε := add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_right hpz.le hd0) hqz
    _ = r := he

omit [NormedAlgebra ℝ B] in
theorem image_mem_of_isUnit (G : Subgroup Bˣ) (hG : IsClosed (G : Set Bˣ))
    {v : B} (hv : IsUnit v) (hc : v ∈ closure (carrier G)) : v ∈ carrier G := by
  obtain ⟨g, rfl⟩ := hv
  refine ⟨g, ?_, rfl⟩
  have h := Units.isOpenEmbedding_val.isEmbedding.closure_eq_preimage_closure_image (G : Set Bˣ)
  rw [hG.closure_eq] at h
  rw [h]
  exact hc

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
theorem coefficient_bound {m : ℝ → B} {a b : ℝ} (hm : ContinuousOn m (Icc a b)) :
    ∃ K : NNReal, ∀ x ∈ Icc a b, ‖m x‖ ≤ (K : ℝ) := by
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hm.norm
  exact ⟨⟨max K 0, le_max_right _ _⟩, fun x hx =>
    (hK (mem_image_of_mem (fun t => ‖m t‖) hx)).trans (le_max_left _ _)⟩

omit [CompleteSpace B] in
theorem stays_in_closure (G : Subgroup Bˣ) {m s : ℝ → B} {a b : ℝ}
    (hm : ContinuousOn m (Icc a b)) (htan : ∀ x ∈ Icc a b, m x ∈ OMA.S_mo_356531.tangentSpace B G)
    (hs : ∀ x ∈ Icc a b, HasDerivWithinAt s (m x * s x) (Icc a b) x)
    (ha : s a ∈ carrier G) (x : ℝ) (hx : x ∈ Icc a b) : s x ∈ closure (carrier G) := by
  obtain ⟨K, hK⟩ := coefficient_bound hm
  have hsc : ContinuousOn s (Icc a b) := fun y hy => (hs y hy).continuousWithinAt
  have hd := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun y => infDist (s y) (carrier G))
    (f' := fun y => ‖m y‖ * infDist (s y) (carrier G))
    (K := (K : ℝ)) (δ := 0) (ε := 0)
    ((continuous_infDist_pt _).comp_continuousOn hsc)
    (fun y hy _ hr => infDist_slope G hy (hs y ⟨hy.1, hy.2.le⟩) (htan y ⟨hy.1, hy.2.le⟩) hr)
    (by rw [infDist_zero_of_mem ha])
    (fun y hy => by
      rw [add_zero]
      exact mul_le_mul_of_nonneg_right (hK y ⟨hy.1, hy.2.le⟩) infDist_nonneg)
    x hx
  rw [gronwallBound_ε0, zero_mul] at hd
  by_contra hn
  exact (not_lt_of_ge hd) ((infDist_pos_iff_notMem_closure ⟨1, one_mem_carrier G⟩).1 hn)

end OMA_Helpers

namespace OMA_Helpers

variable {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

def Follows (m s : ℝ → B) (J : Set ℝ) : Prop :=
  ∀ x ∈ J, HasDerivWithinAt s (m x * s x) J x

omit [CompleteSpace B] in
theorem Follows.restrict {m s : ℝ → B} {J K : Set ℝ} (h : Follows m s J) (hK : K ⊆ J) :
    Follows m s K :=
  fun x hx => (h x (hK hx)).mono hK

omit [CompleteSpace B] in
theorem Follows.mul_const {m s : ℝ → B} {J : Set ℝ} (h : Follows m s J) (k : B) :
    Follows m (fun x => s x * k) J := by
  intro x hx
  simpa only [mul_assoc] using (h x hx).mul_const k

theorem local_solution (G : Subgroup Bˣ) (hG : IsClosed (G : Set Bˣ)) {I : Set ℝ}
    (hI : IsOpen I) {m : ℝ → B} (hm : ContinuousOn m I)
    (htan : ∀ x ∈ I, m x ∈ OMA.S_mo_356531.tangentSpace B G)
    {x : ℝ} (hx : x ∈ I) :
    ∃ a b : ℝ, a < x ∧ x < b ∧ ∃ s : ℝ → B,
      Follows m s (Icc a b) ∧ MapsTo s (Icc a b) (carrier G) := by
  obtain ⟨ρ, hρ, hρI⟩ := Metric.mem_nhds_iff.1 (hI.mem_nhds hx)
  have hJ : Icc (x - ρ / 2) (x + ρ / 2) ⊆ I := by
    intro t ht
    apply hρI
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨K, hK⟩ := coefficient_bound (hm.mono hJ)
  let L : NNReal := K * (‖(1 : B)‖₊ + 1)
  let δ : ℝ := min (ρ / 2) ((1 / 4) / ((L : ℝ) + 1))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδρ : δ ≤ ρ / 2 := min_le_left _ _
  have hδL : δ * ((L : ℝ) + 1) ≤ 1 / 4 :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  let a := x - δ
  let b := x + δ
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hsub : Icc a b ⊆ Icc (x - ρ / 2) (x + ρ / 2) :=
    Icc_subset_Icc (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  have hIab := hsub.trans hJ
  let t₀ : Icc a b := ⟨a, left_mem_Icc.2 hab⟩
  let R : NNReal := 1 / 2
  have hR : (R : ℝ) = 1 / 2 := by norm_num [R]
  have hP : IsPicardLindelof (fun t (v : B) => m t * v) t₀ 1 R 0 L K := by
    constructor
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro v _ w _
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hK t (hsub ht)) (norm_nonneg _))
    · intro v _
      exact (hm.mono hIab).mul continuousOn_const
    · intro t ht v hv
      have hv' : ‖v - 1‖ ≤ 1 / 2 := by
        simpa [dist_eq_norm, hR] using Metric.mem_closedBall.1 hv
      have hv'' : ‖v‖ ≤ ‖(1 : B)‖ + 1 := by
        have h := norm_add_le (v - 1) (1 : B)
        rw [sub_add_cancel] at h
        linarith
      exact (norm_mul_le _ _).trans
        (mul_le_mul (hK t (hsub ht)) hv'' (norm_nonneg _) K.coe_nonneg)
    · change (L : ℝ) * max (b - a) (a - a) ≤ (R : ℝ) - ((0 : NNReal) : ℝ)
      rw [sub_self, max_eq_left (sub_nonneg.2 hab), hR, NNReal.coe_zero, sub_zero]
      dsimp [a, b]
      nlinarith
  have hc : (1 : B) ∈ closedBall (1 : B) ((0 : NNReal) : ℝ) := by simp
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hP hc
  change ODE.FunSpace.next hP hc α = α at hα
  have hstart : α.compProj a = (1 : B) := by
    change α.compProj (t₀ : ℝ) = _
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  have hs : Follows m α.compProj (Icc a b) := by
    intro t ht
    apply (ODE.hasDerivWithinAt_picard_Icc t₀.2 hP.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hP.mul_max_le) 1 ht).congr
    · intro z hz
      rw [ODE.FunSpace.compProj_of_mem hz, ← hα, ODE.FunSpace.next_apply]
      rw [hα]
    · rw [ODE.FunSpace.compProj_of_mem ht, ← hα, ODE.FunSpace.next_apply]
      rw [hα]
  refine ⟨a, b, by dsimp [a]; linarith, by dsimp [b]; linarith, α.compProj, hs, ?_⟩
  intro t ht
  apply image_mem_of_isUnit G hG
  · have hb : α.compProj t ∈ ball (1 : B) 1 := by
      apply Metric.mem_ball.2
      have h := Metric.mem_closedBall.1 (α.compProj_mem_closedBall hP.mul_max_le (t := t))
      rw [hR] at h
      linarith
    by_contra ht'
    exact (nonunits.subset_compl_ball ht') hb
  · apply stays_in_closure G (hm.mono hIab) (fun u hu => htan u (hIab hu)) hs _ t ht
    rw [hstart]
    exact one_mem_carrier G

end OMA_Helpers

namespace OMA_Helpers

variable {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
theorem mul_mem_carrier (G : Subgroup Bˣ) {v w : B}
    (hv : v ∈ carrier G) (hw : w ∈ carrier G) : v * w ∈ carrier G := by
  obtain ⟨g, hg, rfl⟩ := hv
  obtain ⟨k, hk, rfl⟩ := hw
  exact ⟨g * k, G.mul_mem hg hk, Units.val_mul _ _⟩

omit [CompleteSpace B] in
theorem with_initial_value (G : Subgroup Bˣ) {m s : ℝ → B} {J : Set ℝ}
    (hs : Follows m s J) (hG : MapsTo s J (carrier G)) {y : ℝ} (hy : y ∈ J)
    {v : B} (hv : v ∈ carrier G) :
    ∃ u : ℝ → B, u y = v ∧ Follows m u J ∧ MapsTo u J (carrier G) := by
  obtain ⟨g, hg, hgy⟩ := hG hy
  obtain ⟨k, hk, rfl⟩ := hv
  let c : Bˣ := g⁻¹ * k
  refine ⟨fun z => s z * (c : B), ?_, hs.mul_const _, fun z hz => ?_⟩
  · change s y * (c : B) = (k : B)
    rw [← hgy, ← Units.val_mul]
    simp [c]
  · exact mul_mem_carrier G (hG hz) ⟨c, G.mul_mem (G.inv_mem hg) hk, rfl⟩

omit [CompleteSpace B] in
theorem join_solutions (G : Subgroup Bˣ) {m u v : ℝ → B} {a y b : ℝ}
    (hay : a ≤ y) (hyb : y ≤ b)
    (hu : Follows m u (Icc a y)) (hv : Follows m v (Icc y b))
    (huG : MapsTo u (Icc a y) (carrier G)) (hvG : MapsTo v (Icc y b) (carrier G))
    (heq : u y = v y) :
    ∃ w : ℝ → B, w a = u a ∧ Follows m w (Icc a b) ∧ MapsTo w (Icc a b) (carrier G) := by
  let w : ℝ → B := fun z => if z ≤ y then u z else v z
  have hl : EqOn w u (Icc a y) := fun z hz => if_pos hz.2
  have hr : EqOn w v (Icc y b) := by
    intro z hz
    rcases hz.1.eq_or_lt with h | h
    · subst z
      simpa [w] using heq
    · exact if_neg h.not_ge
  refine ⟨w, hl (left_mem_Icc.2 hay), ?_, ?_⟩
  · intro z hz
    rw [← Icc_union_Icc_eq_Icc hay hyb]
    apply HasDerivWithinAt.union
    · by_cases h : z ∈ Icc a y
      · rw [hl h]
        exact (hu z h).congr (fun _ hw => hl hw) (hl h)
      · exact HasFDerivWithinAt.of_notMem_closure (by simpa [isClosed_Icc.closure_eq] using h)
    · by_cases h : z ∈ Icc y b
      · rw [hr h]
        exact (hv z h).congr (fun _ hw => hr hw) (hr h)
      · exact HasFDerivWithinAt.of_notMem_closure (by simpa [isClosed_Icc.closure_eq] using h)
  · rw [← Icc_union_Icc_eq_Icc hay hyb]
    intro z hz
    rcases hz with hz | hz
    · rw [hl hz]
      exact huG hz
    · rw [hr hz]
      exact hvG hz

theorem compact_solution (G : Subgroup Bˣ) (hG : IsClosed (G : Set Bˣ)) {I : Set ℝ}
    (hI : IsOpen I) {m : ℝ → B} (hm : ContinuousOn m I)
    (htan : ∀ x ∈ I, m x ∈ OMA.S_mo_356531.tangentSpace B G)
    {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ I) :
    ∃ s : ℝ → B, s a = 1 ∧ Follows m s (Icc a b) ∧ MapsTo s (Icc a b) (carrier G) := by
  classical
  let S : Set ℝ := {z | ∃ s : ℝ → B, s a = 1 ∧ Follows m s (Icc a z) ∧
    MapsTo s (Icc a z) (carrier G)}
  have hdown : ∀ {y z}, y ≤ z → z ∈ S → y ∈ S := by
    rintro y z hyz ⟨s, hsa, hs, hsG⟩
    have hsub : Icc a y ⊆ Icc a z := Icc_subset_Icc le_rfl hyz
    exact ⟨s, hsa, hs.restrict hsub, fun t ht => hsG (hsub ht)⟩
  have hloc : ∀ x ∈ Icc a b, ∃ l r, x ∈ Ioo l r ∧
      ∀ y ∈ Ioo l r, ∀ z ∈ Ioo l r, y ∈ S → z ∈ S := by
    intro x hx
    obtain ⟨l, r, hxl, hxr, u, hu, huG⟩ := local_solution G hG hI hm htan (hJ hx)
    refine ⟨l, r, ⟨hxl, hxr⟩, ?_⟩
    intro y hy z hz hyS
    by_cases hzy : z ≤ y
    · exact hdown hzy hyS
    have hyz : y ≤ z := le_of_lt (lt_of_not_ge hzy)
    by_cases hya : a ≤ y
    · obtain ⟨s, hsa, hs, hsG⟩ := hyS
      have hy' : y ∈ Icc l r := ⟨hy.1.le, hy.2.le⟩
      obtain ⟨v, hvy, hv, hvG⟩ := with_initial_value G hu huG hy' (hsG (right_mem_Icc.2 hya))
      have hsub : Icc y z ⊆ Icc l r := Icc_subset_Icc hy.1.le hz.2.le
      obtain ⟨w, hwa, hw, hwG⟩ :=
        join_solutions G hya hyz hs (hv.restrict hsub) hsG (fun _ ht => hvG (hsub ht)) hvy.symm
      exact ⟨w, hwa.trans hsa, hw, hwG⟩
    · by_cases haz : a ≤ z
      · have ha' : a ∈ Icc l r := ⟨hy.1.le.trans (le_of_not_ge hya), haz.trans hz.2.le⟩
        obtain ⟨v, hva, hv, hvG⟩ := with_initial_value G hu huG ha' (one_mem_carrier G)
        have hsub : Icc a z ⊆ Icc l r := Icc_subset_Icc ha'.1 hz.2.le
        exact ⟨v, hva, hv.restrict hsub, fun _ ht => hvG (hsub ht)⟩
      · have he : Icc a z = ∅ := Icc_eq_empty haz
        exact ⟨fun _ => 1, rfl, by simp [Follows, he], by simp [MapsTo, he]⟩
  have haS : a ∈ S := by
    obtain ⟨l, r, hl, hr, u, hu, huG⟩ := local_solution G hG hI hm htan (hJ (left_mem_Icc.2 hab))
    have ha' : a ∈ Icc l r := ⟨hl.le, hr.le⟩
    obtain ⟨v, hva, hv, hvG⟩ := with_initial_value G hu huG ha' (one_mem_carrier G)
    have hsub : Icc a a ⊆ Icc l r := Icc_subset_Icc ha'.1 ha'.2
    exact ⟨v, hva, hv.restrict hsub, fun _ ht => hvG (hsub ht)⟩
  have hcover : Icc a b ⊆ interior S ∪ interior Sᶜ := by
    intro x hx
    obtain ⟨l, r, hx', hp⟩ := hloc x hx
    by_cases hs : x ∈ S
    · exact Or.inl (mem_interior_iff_mem_nhds.2 <|
        mem_of_superset (isOpen_Ioo.mem_nhds hx') (fun z hz => hp x hx' z hz hs))
    · exact Or.inr (mem_interior_iff_mem_nhds.2 <|
        mem_of_superset (isOpen_Ioo.mem_nhds hx') (fun z hz hzs => hs (hp z hz x hx' hzs)))
  have haInt : a ∈ interior S := by
    rcases hcover (left_mem_Icc.2 hab) with hi | hi
    · exact hi
    · exact (interior_subset hi haS).elim
  have hall := isPreconnected_Icc.subset_left_of_subset_union isOpen_interior isOpen_interior
    (disjoint_compl_right.mono interior_subset interior_subset) hcover
    ⟨a, left_mem_Icc.2 hab, haInt⟩
  have hb : b ∈ S := interior_subset (hall (right_mem_Icc.2 hab))
  exact hb

end OMA_Helpers

namespace OMA_Helpers

variable {B : Type} [NormedRing B] [NormedAlgebra ℝ B]

theorem forward_unique {m u v : ℝ → B} {a b : ℝ}
    (hm : ContinuousOn m (Icc a b)) (hu : Follows m u (Icc a b)) (hv : Follows m v (Icc a b))
    (ha : u a = v a) : EqOn u v (Icc a b) := by
  obtain ⟨K, hK⟩ := coefficient_bound hm
  let w : ℝ → B := u - v
  have hw : Follows m w (Icc a b) := by
    intro x hx
    simpa only [w, Pi.sub_apply, mul_sub] using (hu x hx).sub (hv x hx)
  have hc : ContinuousOn w (Icc a b) := fun x hx => (hw x hx).continuousWithinAt
  have bound := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := w) (f' := fun x => m x * w x) (δ := 0) (K := (K : ℝ)) (ε := 0) hc
    (fun x hx => (hw x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl)))
    (by simp [w, ha])
    (fun x hx => by
      rw [add_zero]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hK x ⟨hx.1, hx.2.le⟩) (norm_nonneg _)))
  intro x hx
  have h := bound x hx
  rw [gronwallBound_ε0, zero_mul] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

theorem reverse_follows {m u : ℝ → B} {a b : ℝ} (hu : Follows m u (Icc a b)) :
    Follows (fun z => -m (-z)) (fun z => u (-z)) (Icc (-b) (-a)) := by
  have hmap : MapsTo (fun z : ℝ => -z) (Icc (-b) (-a)) (Icc a b) := by
    intro z hz
    exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  intro z hz
  simpa [Function.comp_def] using
    (hu (-z) (hmap hz)).scomp z (h := fun w : ℝ => -w)
      (hasDerivAt_neg z).hasDerivWithinAt hmap

theorem interval_unique {m u v : ℝ → B} {a b c : ℝ}
    (hm : ContinuousOn m (Icc a b)) (hu : Follows m u (Icc a b)) (hv : Follows m v (Icc a b))
    (hc : c ∈ Icc a b) (he : u c = v c) : EqOn u v (Icc a b) := by
  intro x hx
  by_cases hcx : c ≤ x
  · have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc hc.1 le_rfl
    exact forward_unique (hm.mono hsub) (hu.restrict hsub) (hv.restrict hsub) he ⟨hcx, hx.2⟩
  · have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hc.2
    have hmap : MapsTo (fun z : ℝ => -z) (Icc (-c) (-a)) (Icc a c) := by
      intro z hz
      exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hmc : ContinuousOn (fun z : ℝ => -m (-z)) (Icc (-c) (-a)) :=
      ((hm.mono hsub).comp continuous_neg.continuousOn hmap).neg
    have hd := forward_unique hmc (reverse_follows (hu.restrict hsub))
      (reverse_follows (hv.restrict hsub)) (by simpa using he)
    have hmem : -x ∈ Icc (-c) (-a) := ⟨by linarith [lt_of_not_ge hcx], by linarith [hx.1]⟩
    simpa using hd hmem

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_356531.main := by
  classical
  intro B _ _ _ G hG I hI h0 hconv m hm htan
  have hex (t : I) : ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ a < (t : ℝ) ∧ (t : ℝ) < b ∧
      Icc a b ⊆ I ∧ ∃ u : ℝ → B, u 0 = 1 ∧ Follows m u (Icc a b) ∧
        MapsTo u (Icc a b) (carrier G) := by
    let l := min (0 : ℝ) (t : ℝ)
    let r := max (0 : ℝ) (t : ℝ)
    have hl : l ∈ I := by
      rcases min_choice (0 : ℝ) (t : ℝ) with h | h
      · simpa only [l, h] using h0
      · simpa only [l, h] using t.property
    have hr : r ∈ I := by
      rcases max_choice (0 : ℝ) (t : ℝ) with h | h
      · simpa only [r, h] using h0
      · simpa only [r, h] using t.property
    obtain ⟨a, _, hleft, hla, hsuba⟩ := exists_Icc_mem_subset_of_mem_nhds (hI.mem_nhds hl)
    obtain ⟨_, b, hright, hrb, hsubb⟩ := exists_Icc_mem_subset_of_mem_nhds (hI.mem_nhds hr)
    have hal := (Icc_mem_nhds_iff.1 hla).1
    have hrb' := (Icc_mem_nhds_iff.1 hrb).2
    have ha0 : a < 0 := hal.trans_le (min_le_left _ _)
    have hb0 : 0 < b := (le_max_left _ _).trans_lt hrb'
    have hsub := hconv a (hsuba (left_mem_Icc.2 (hleft.1.trans hleft.2))) b
      (hsubb (right_mem_Icc.2 (hright.1.trans hright.2)))
    obtain ⟨v, _, hv, hvG⟩ := compact_solution G hG hI hm htan (ha0.trans hb0).le hsub
    obtain ⟨u, hu0, hu, huG⟩ := with_initial_value G hv hvG
      (show (0 : ℝ) ∈ Icc a b from ⟨ha0.le, hb0.le⟩) (one_mem_carrier G)
    exact ⟨a, b, ha0, hb0, hal.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hrb',
      hsub, u, hu0, hu, huG⟩
  choose a b ha0 hb0 hat hbt hsub u hu0 hu huG using hex
  let s : ℝ → B := fun z => if hz : z ∈ I then u ⟨z, hz⟩ z else 1
  have hagree (t z : I) (hz : (z : ℝ) ∈ Icc (a t) (b t)) : s z = u t z := by
    have h0t : (0 : ℝ) ∈ Icc (a t) (b t) := ⟨(ha0 t).le, (hb0 t).le⟩
    have h0z : (0 : ℝ) ∈ Icc (a z) (b z) := ⟨(ha0 z).le, (hb0 z).le⟩
    let J := Icc (max (a z) (a t)) (min (b z) (b t))
    have hj : Icc (a z) (b z) ∩ Icc (a t) (b t) = J := Icc_inter_Icc
    have hzJ : (z : ℝ) ∈ J := hj ▸ ⟨⟨(hat z).le, (hbt z).le⟩, hz⟩
    have h0J : (0 : ℝ) ∈ J := hj ▸ ⟨h0z, h0t⟩
    have hjz : J ⊆ Icc (a z) (b z) := hj ▸ inter_subset_left
    have hjt : J ⊆ Icc (a t) (b t) := hj ▸ inter_subset_right
    have he := interval_unique (hm.mono (hjz.trans (hsub z))) ((hu z).restrict hjz)
      ((hu t).restrict hjt) h0J ((hu0 z).trans (hu0 t).symm)
    simpa only [s, dif_pos z.property] using he hzJ
  have hs0 : s 0 = 1 := by simpa only [s, dif_pos h0] using hu0 ⟨0, h0⟩
  refine ⟨s, ⟨?_, hs0⟩, ?_, ?_⟩
  · intro t ht
    let z : I := ⟨t, ht⟩
    have hmem : t ∈ Icc (a z) (b z) := ⟨(hat z).le, (hbt z).le⟩
    have hnhds : Icc (a z) (b z) ∈ 𝓝 t := Icc_mem_nhds (hat z) (hbt z)
    have he : s =ᶠ[𝓝 t] u z := by
      filter_upwards [hnhds] with x hx
      exact hagree z ⟨x, hsub z hx⟩ hx
    rw [hagree z z hmem]
    exact ((hu z t hmem).hasDerivAt hnhds).congr_of_eventuallyEq he
  · rintro s' ⟨hs', hs'0⟩ t ht
    let z : I := ⟨t, ht⟩
    have hmem : t ∈ Icc (a z) (b z) := ⟨(hat z).le, (hbt z).le⟩
    have hf : Follows m s' (Icc (a z) (b z)) :=
      fun x hx => (hs' x (hsub z hx)).hasDerivWithinAt
    have he := interval_unique (hm.mono (hsub z)) hf (hu z)
      ⟨(ha0 z).le, (hb0 z).le⟩ (hs'0.trans (hu0 z).symm)
    exact (he hmem).trans (hagree z z hmem).symm
  · intro t ht
    let z : I := ⟨t, ht⟩
    have hmem : t ∈ Icc (a z) (b z) := ⟨(hat z).le, (hbt z).le⟩
    rw [hagree z z hmem]
    exact huG z hmem
