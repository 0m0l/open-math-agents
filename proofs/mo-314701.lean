import OMAStatements.S_mo_314701
import Mathlib

-- Problem: Can scalar curvature and diameter control volume? Round 2
-- Upstream: formal-conjectures statements/mo-314701.lean:0 (declaration OMA.S_mo_314701.main)
-- Credit: @magician-blue (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! The example is `M = S²(r) × (ℝ/ℓℤ)^(n-2)` with `r² = 2/(n(n-1))` and `ℓ = 2π √((n+1)/(n(n-1)))`.
Its diameter is at most `√(π²r² + (n-2)ℓ²/4) = π`, `Ric ≥ 0`, `scal = 2/r² = n(n-1)`, and its volume
`4πr²ℓ^(n-2)` exceeds the volume of the unit sphere for every `n ≥ 3`. -/

/-! The example: `M = S²(rad) × (ℝ / len ℤ)^(k+1)`, dimension `n = 3 + k`. -/
namespace OMA.P314701

open MeasureTheory Bundle Set Filter Topology
open scoped Manifold ContDiff Bundle

noncomputable section

abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin (3 + k))
abbrev V := EuclideanSpace ℝ (Fin 3)
/-- ambient coordinates: the sphere, the cosines, the sines -/
abbrev Ix (k : ℕ) := Fin 3 ⊕ Fin (k + 1) ⊕ Fin (k + 1)
abbrev F (k : ℕ) := EuclideanSpace ℝ (Ix k)

/-- radius of the sphere factor -/
def rad (k : ℕ) : ℝ := √(2 / ((3 + k) * (2 + k)))
/-- radius of each circle factor -/
def rho (k : ℕ) : ℝ := √((4 + k) / ((3 + k) * (2 + k)))
/-- length of each circle factor -/
def len (k : ℕ) : ℝ := 2 * Real.pi * rho k

lemma rad_pos (k : ℕ) : 0 < rad k := by unfold rad; positivity
lemma rho_pos (k : ℕ) : 0 < rho k := by unfold rho; positivity
lemma len_pos (k : ℕ) : 0 < len k := by have := rho_pos k; unfold len; positivity
lemma rad_sq (k : ℕ) : rad k ^ 2 = 2 / ((3 + k) * (2 + k)) := Real.sq_sqrt (by positivity)
lemma rho_sq (k : ℕ) : rho k ^ 2 = (4 + k) / ((3 + k) * (2 + k)) := Real.sq_sqrt (by positivity)
lemma rad_rho (k : ℕ) : rad k ^ 2 + (k + 1) * rho k ^ 2 = 1 := by
  rw [rad_sq, rho_sq]; field_simp; ring

instance (k : ℕ) : Fact (0 < len k) := ⟨len_pos k⟩

def Mfd (k : ℕ) : Type := Metric.sphere (0 : V) 1 × (Fin (k + 1) → AddCircle (len k))

variable {k : ℕ}

instance : TopologicalSpace (Mfd k) :=
  inferInstanceAs (TopologicalSpace (Metric.sphere (0 : V) 1 × (Fin (k + 1) → AddCircle (len k))))
instance : T2Space (Mfd k) :=
  inferInstanceAs (T2Space (Metric.sphere (0 : V) 1 × (Fin (k + 1) → AddCircle (len k))))
instance : CompactSpace (Mfd k) :=
  inferInstanceAs (CompactSpace (Metric.sphere (0 : V) 1 × (Fin (k + 1) → AddCircle (len k))))
instance : MeasurableSpace (Mfd k) :=
  inferInstanceAs (MeasurableSpace (Metric.sphere (0 : V) 1 × (Fin (k + 1) → AddCircle (len k))))
instance : BorelSpace (Mfd k) :=
  inferInstanceAs (BorelSpace (Metric.sphere (0 : V) 1 × (Fin (k + 1) → AddCircle (len k))))
instance : ConnectedSpace (Mfd k) := by
  haveI : ConnectedSpace (Metric.sphere (0 : V) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  exact inferInstanceAs
    (ConnectedSpace (Metric.sphere (0 : V) 1 × (Fin (k + 1) → AddCircle (len k))))

/-- the first three coordinates -/
def X (k : ℕ) : E k →L[ℝ] V := LinearMap.toContinuousLinearMap
  { toFun := fun w => WithLp.toLp 2 fun i => w (Fin.castAdd k i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

@[simp] lemma X_apply (w : E k) (i : Fin 3) : X k w i = w (Fin.castAdd k i) := rfl

/-- the open set `(ℝ³ ∖ 0) × ℝ^k` that covers the manifold -/
def U (k : ℕ) : Set (E k) := {w | X k w ≠ 0}

lemma isOpen_U : IsOpen (U k) := isOpen_ne.preimage (X k).continuous

/-- arclength coordinates on the torus factor -/
def sig (w : E k) : Fin (k + 1) → ℝ :=
  Fin.cons (rad k * Real.log ‖X k w‖) (fun j => w (Fin.natAdd 3 j))

/-- radial projection to the unit sphere -/
def dirn (w : E k) : Metric.sphere (0 : V) 1 :=
  if h : X k w = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖X k w‖⁻¹ • X k w, by simp [norm_smul, h]⟩

lemma dirn_coe {w : E k} (hw : w ∈ U k) : (dirn w : V) = ‖X k w‖⁻¹ • X k w := by
  have h : X k w ≠ 0 := hw
  simp [dirn, h]

/-- the covering map `U k → Mfd k` -/
def pr (w : E k) : Mfd k := (dirn w, fun j => ((sig w j : ℝ) : AddCircle (len k)))

/-- the inverse of `w ↦ (dirn w, sig w)` -/
def lift (u : Metric.sphere (0 : V) 1) (s : Fin (k + 1) → ℝ) : E k :=
  WithLp.toLp 2 (Fin.append (fun i => Real.exp (s 0 / rad k) * (u : V) i) (fun j => s j.succ))

/-- the isometric embedding into a product of round spheres -/
def emb (p : Mfd k) : F k :=
  WithLp.toLp 2 (Sum.elim (fun a => rad k * (p.1 : V) a)
    (Sum.elim (fun j => rho k * ((p.2 j).toCircle : ℂ).re)
      (fun j => rho k * ((p.2 j).toCircle : ℂ).im)))

/-- the differential of `sig` at `w` -/
def dsig (w v : E k) : Fin (k + 1) → ℝ :=
  Fin.cons (rad k * (‖X k w‖ ^ 2)⁻¹ * inner ℝ (X k w) (X k v)) (fun j => v (Fin.natAdd 3 j))

/-- the differential of `emb ∘ pr` at `w` -/
def dF (w v : E k) : F k :=
  WithLp.toLp 2 (Sum.elim
    (fun a => rad k * (‖X k w‖⁻¹ * X k v a - (‖X k w‖ ^ 3)⁻¹ * inner ℝ (X k w) (X k v) * X k w a))
    (Sum.elim (fun j => -Real.sin (sig w j / rho k) * dsig w v j)
      (fun j => Real.cos (sig w j / rho k) * dsig w v j)))

/-- block projections of the ambient space: `none` is the sphere, `some j` the `j`-th circle -/
def blk (k : ℕ) (b : Option (Fin (k + 1))) : F k →L[ℝ] F k := LinearMap.toContinuousLinearMap
  { toFun := fun c => WithLp.toLp 2 (Sum.elim (fun a => if b = none then c (Sum.inl a) else 0)
      (Sum.elim (fun j => if b = some j then c (Sum.inr (Sum.inl j)) else 0)
        (fun j => if b = some j then c (Sum.inr (Sum.inr j)) else 0)))
    map_add' := fun x y => by
      ext i; rcases i with a | j | j <;> simp <;> split_ifs <;> simp
    map_smul' := fun t x => by
      ext i; rcases i with a | j | j <;> simp }

/-- radii of the blocks -/
def Rb (k : ℕ) : Option (Fin (k + 1)) → ℝ
  | none => rad k
  | some _ => rho k

lemma Rb_pos (b : Option (Fin (k + 1))) : 0 < Rb k b := by
  cases b
  exacts [rad_pos k, rho_pos k]

end

end OMA.P314701

/-! Charts of `Mfd k`: local inverses of the covering map `pr : U k → Mfd k`. -/
namespace OMA.P314701

open MeasureTheory Bundle Set Filter Topology
open scoped Manifold ContDiff Bundle

noncomputable section
variable {k : ℕ}

/-! ### `lift` inverts `w ↦ (dirn w, sig w)` -/

lemma ch_X_lift (u : Metric.sphere (0 : V) 1) (s : Fin (k + 1) → ℝ) :
    X k (lift u s) = Real.exp (s 0 / rad k) • (u : V) := by
  ext i
  exact Fin.append_left (fun i => Real.exp (s 0 / rad k) * (u : V) i) (fun j => s j.succ) i

lemma ch_lift_natAdd (u : Metric.sphere (0 : V) 1) (s : Fin (k + 1) → ℝ) (j : Fin k) :
    lift u s (Fin.natAdd 3 j) = s j.succ :=
  Fin.append_right (fun i => Real.exp (s 0 / rad k) * (u : V) i) (fun j => s j.succ) j

lemma ch_norm_X_lift (u : Metric.sphere (0 : V) 1) (s : Fin (k + 1) → ℝ) :
    ‖X k (lift u s)‖ = Real.exp (s 0 / rad k) := by
  rw [ch_X_lift, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, Real.abs_exp]

lemma ch_lift_mem (u : Metric.sphere (0 : V) 1) (s : Fin (k + 1) → ℝ) : lift u s ∈ U k := by
  change X k (lift u s) ≠ 0
  rw [← norm_pos_iff, ch_norm_X_lift]
  exact Real.exp_pos _

lemma ch_sig_lift (u : Metric.sphere (0 : V) 1) (s : Fin (k + 1) → ℝ) : sig (lift u s) = s := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [sig, Fin.cons_zero, ch_norm_X_lift, Real.log_exp]
    exact mul_div_cancel₀ _ (rad_pos k).ne'
  · simp only [sig, Fin.cons_succ, ch_lift_natAdd]

lemma ch_dirn_lift (u : Metric.sphere (0 : V) 1) (s : Fin (k + 1) → ℝ) : dirn (lift u s) = u := by
  apply Subtype.ext
  rw [dirn_coe (ch_lift_mem u s), ch_norm_X_lift, ch_X_lift, smul_smul,
    inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]

/-- a point is determined by `X` and the last `k` coordinates -/
lemma ch_ext {w z : E k} (hX : X k w = X k z)
    (h : ∀ j : Fin k, w (Fin.natAdd 3 j) = z (Fin.natAdd 3 j)) : w = z := by
  ext i
  exact Fin.addCases (fun i => congrArg (fun v : V => v i) hX) h i

lemma ch_lift_dirn_sig {w : E k} (hw : w ∈ U k) : lift (dirn w) (sig w) = w := by
  have h0 : 0 < ‖X k w‖ := norm_pos_iff.mpr hw
  refine ch_ext ?_ fun j => by simp only [ch_lift_natAdd, sig, Fin.cons_succ]
  rw [ch_X_lift, dirn_coe hw, smul_smul]
  simp only [sig, Fin.cons_zero]
  rw [mul_div_cancel_left₀ _ (rad_pos k).ne', Real.exp_log h0, mul_inv_cancel₀ h0.ne', one_smul]

lemma ch_continuousOn_dirn : ContinuousOn (dirn : E k → Metric.sphere (0 : V) 1) (U k) := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  have h : ContinuousOn (fun w : E k => ‖X k w‖⁻¹ • X k w) (U k) :=
    ((X k).continuous.norm.continuousOn.inv₀ fun _ hw => norm_ne_zero_iff.mpr hw).smul
      (X k).continuous.continuousOn
  exact h.congr fun w hw => dirn_coe hw

lemma ch_continuousOn_sig : ContinuousOn (sig : E k → Fin (k + 1) → ℝ) (U k) := by
  rw [continuousOn_pi]
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [sig, Fin.cons_zero]
    exact continuousOn_const.mul
      ((X k).continuous.norm.continuousOn.log fun _ hw => norm_ne_zero_iff.mpr hw)
  · simp only [sig, Fin.cons_succ]
    fun_prop

lemma ch_continuous_lift :
    Continuous fun q : Metric.sphere (0 : V) 1 × (Fin (k + 1) → ℝ) => lift q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    fun_prop
  · simp only [Fin.append_right]
    fun_prop

/-- polar coordinates `U k ≃ S² × ℝ^(k+1)` -/
def chH (k : ℕ) : OpenPartialHomeomorph (E k) (Metric.sphere (0 : V) 1 × (Fin (k + 1) → ℝ)) where
  toFun w := (dirn w, sig w)
  invFun q := lift q.1 q.2
  source := U k
  target := univ
  map_source' _ _ := trivial
  map_target' q _ := ch_lift_mem q.1 q.2
  left_inv' _ hw := ch_lift_dirn_sig hw
  right_inv' q _ := Prod.ext (ch_dirn_lift q.1 q.2) (ch_sig_lift q.1 q.2)
  open_source := isOpen_U
  open_target := isOpen_univ
  continuousOn_toFun := ch_continuousOn_dirn.prodMk ch_continuousOn_sig
  continuousOn_invFun := ch_continuous_lift.continuousOn

/-- where the circles are cut, half a turn away from `p` -/
def chCut (p : Mfd k) (j : Fin (k + 1)) : ℝ := (AddCircle.equivIco (len k) 0 (p.2 j) : ℝ) - len k / 2

lemma ch_cut_mem (p : Mfd k) (j : Fin (k + 1)) :
    p.2 j ∈ (AddCircle.openPartialHomeomorphCoe (len k) (chCut p j)).target := by
  have hu : (AddCircle.equivIco (len k) 0 (p.2 j) : ℝ) ∈
      Ioo (chCut p j) (chCut p j + len k) := by
    have := len_pos k
    unfold chCut
    constructor <;> linarith
  have hm := (AddCircle.openPartialHomeomorphCoe (len k) (chCut p j)).map_source hu
  exact (AddCircle.equivIco (len k) 0).symm_apply_apply (p.2 j) ▸ hm

/-- inverse charts: restrictions of `pr` -/
def ch (p : Mfd k) : OpenPartialHomeomorph (E k) (Mfd k) :=
  (chH k).trans ((OpenPartialHomeomorph.refl (Metric.sphere (0 : V) 1)).prod
    (OpenPartialHomeomorph.pi fun j => AddCircle.openPartialHomeomorphCoe (len k) (chCut p j)))

lemma ch_coe (p : Mfd k) : ⇑(ch p) = pr := rfl
lemma mem_ch_target (p : Mfd k) : p ∈ (ch p).target :=
  ⟨⟨trivial, fun j _ => ch_cut_mem p j⟩, trivial⟩
lemma ch_source (p : Mfd k) : ∃ a : Fin (k + 1) → ℝ,
    (ch p).source = U k ∩ {w | ∀ j, sig w j ∈ Ioo (a j) (a j + len k)} :=
  ⟨chCut p, Set.ext fun _ => ⟨fun h => ⟨h.1, fun j => h.2.2 j trivial⟩,
    fun h => ⟨h.1, trivial, fun j _ => h.2 j⟩⟩⟩

lemma ch_source_subset (p : Mfd k) : (ch p).source ⊆ U k := fun _ h => h.1

instance : ChartedSpace (E k) (Mfd k) where
  atlas := range fun p => (ch p).symm
  chartAt p := (ch p).symm
  mem_chart_source p := mem_ch_target p
  chart_mem_atlas p := mem_range_self p

/-! ### Deck transformations -/

/-- the affine map `(x, t) ↦ (c x, t + b)` -/
def chDeck (c : ℝ) (b : Fin k → ℝ) (z : E k) : E k :=
  WithLp.toLp 2 (Fin.append (fun i => c * z (Fin.castAdd k i)) (fun j => z (Fin.natAdd 3 j) + b j))

lemma ch_X_deck (c : ℝ) (b : Fin k → ℝ) (z : E k) : X k (chDeck c b z) = c • X k z := by
  ext i
  exact Fin.append_left (fun i => c * z (Fin.castAdd k i)) (fun j => z (Fin.natAdd 3 j) + b j) i

lemma ch_deck_natAdd (c : ℝ) (b : Fin k → ℝ) (z : E k) (j : Fin k) :
    chDeck c b z (Fin.natAdd 3 j) = z (Fin.natAdd 3 j) + b j :=
  Fin.append_right (fun i => c * z (Fin.castAdd k i)) (fun j => z (Fin.natAdd 3 j) + b j) j

lemma ch_contDiff_deck (c : ℝ) (b : Fin k → ℝ) : ContDiff ℝ ∞ (chDeck c b) := by
  rw [contDiff_euclidean]
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [chDeck, Fin.append_left]
    fun_prop
  · simp only [chDeck, Fin.append_right]
    fun_prop

/-- two lifts of the same point differ by a deck transformation -/
lemma ch_exists_deck {w w' : E k} (hw : w ∈ U k) (hw' : w' ∈ U k) (h : pr w = pr w') :
    ∃ g : E k → E k, ContDiff ℝ ∞ g ∧ g w = w' ∧ ∀ z ∈ U k, pr (g z) = pr z := by
  have h0 : 0 < ‖X k w‖ := norm_pos_iff.mpr hw
  have h0' : 0 < ‖X k w'‖ := norm_pos_iff.mpr hw'
  have hd : dirn w = dirn w' := congrArg Prod.fst h
  have hs (j) : ((sig w j : ℝ) : AddCircle (len k)) = (sig w' j : ℝ) := congrFun (congrArg Prod.snd h) j
  set c : ℝ := ‖X k w'‖ * ‖X k w‖⁻¹ with hc
  have hc0 : 0 < c := by positivity
  set b : Fin k → ℝ := fun j => w' (Fin.natAdd 3 j) - w (Fin.natAdd 3 j) with hb
  refine ⟨chDeck c b, ch_contDiff_deck c b, ch_ext ?_ fun j => ?_, fun z hz => ?_⟩
  · rw [ch_X_deck, hc, mul_smul, ← dirn_coe hw, hd, dirn_coe hw', smul_smul,
      mul_inv_cancel₀ h0'.ne', one_smul]
  · rw [ch_deck_natAdd]
    simp [hb]
  · have hz0 : 0 < ‖X k z‖ := norm_pos_iff.mpr hz
    have hn : ‖X k (chDeck c b z)‖ = c * ‖X k z‖ := by
      rw [ch_X_deck, norm_smul, Real.norm_of_nonneg hc0.le]
    have hgz : chDeck c b z ∈ U k := by
      change X k (chDeck c b z) ≠ 0
      rw [← norm_pos_iff, hn]
      positivity
    have hsig (j) : sig (chDeck c b z) j = sig z j + (sig w' j - sig w j) := by
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [sig, Fin.cons_zero, hn]
        rw [Real.log_mul hc0.ne' hz0.ne', hc, Real.log_mul h0'.ne' (inv_ne_zero h0.ne'), Real.log_inv]
        ring
      · simp only [sig, Fin.cons_succ, ch_deck_natAdd, hb]
    refine Prod.ext (Subtype.ext ?_) (funext fun j => ?_)
    · change (dirn (chDeck c b z) : V) = dirn z
      rw [dirn_coe hgz, dirn_coe hz, hn, ch_X_deck, smul_smul, mul_inv, mul_right_comm,
        inv_mul_cancel₀ hc0.ne', one_mul]
    · change ((sig (chDeck c b z) j : ℝ) : AddCircle (len k)) = (sig z j : ℝ)
      rw [hsig, AddCircle.coe_add, AddCircle.coe_sub, hs, sub_self, add_zero]

/-- a chart composed with `pr` is locally a deck transformation -/
lemma ch_symm_pr {p : Mfd k} {w : E k} (hw : w ∈ U k) (hp : pr w ∈ (ch p).target) :
    ContDiffAt ℝ ∞ (fun z => (ch p).symm (pr z)) w := by
  have hs : (ch p).symm (pr w) ∈ (ch p).source := (ch p).map_target hp
  obtain ⟨g, hg, hgw, hgp⟩ := ch_exists_deck hw (ch_source_subset p hs) ((ch p).right_inv hp).symm
  refine hg.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_U.mem_nhds hw,
    hg.continuous.continuousAt.preimage_mem_nhds ((ch p).open_source.mem_nhds (hgw ▸ hs))] with z hz hgz
  rw [← hgp z hz]
  exact (ch p).left_inv hgz

instance : IsManifold (𝓡 (3 + k)) ∞ (Mfd k) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  rintro w hw
  have hw' : w ∈ ((ch p).trans (ch q).symm).source := hw.1
  exact (ch_symm_pr (ch_source_subset p hw'.1) hw'.2).contDiffWithinAt

/-- the chosen lift of a point -/
def up (p : Mfd k) : E k := (ch p).symm p

lemma up_mem (p : Mfd k) : up p ∈ U k := ch_source_subset p ((ch p).map_target (mem_ch_target p))
lemma pr_up (p : Mfd k) : pr (up p) = p := (ch p).right_inv (mem_ch_target p)
lemma pr_lift (u : Metric.sphere (0 : V) 1) (s : Fin (k + 1) → ℝ) :
    pr (lift u s) = (u, fun j => ((s j : ℝ) : AddCircle (len k))) := by
  rw [pr, ch_dirn_lift, ch_sig_lift]

lemma ch_continuousOn_pr : ContinuousOn (pr : E k → Mfd k) (U k) :=
  ch_continuousOn_dirn.prodMk (continuousOn_pi.mpr fun j =>
    (AddCircle.continuous_mk' (len k)).comp_continuousOn (continuousOn_pi.mp ch_continuousOn_sig j))

lemma contMDiffAt_pr {w : E k} (hw : w ∈ U k) :
    ContMDiffAt (𝓡 (3 + k)) (𝓡 (3 + k)) ∞ (pr : E k → Mfd k) w := by
  rw [contMDiffAt_iff]
  exact ⟨ch_continuousOn_pr.continuousAt (isOpen_U.mem_nhds hw),
    (ch_symm_pr hw (mem_ch_target (pr w))).contDiffWithinAt⟩

/-- maps out of `Mfd k` are smooth as soon as their lifts are -/
lemma contMDiff_of_pr {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {h : Mfd k → N}
    (hh : ∀ w ∈ U k, ContDiffAt ℝ ∞ (h ∘ pr) w) : ContMDiff (𝓡 (3 + k)) 𝓘(ℝ, N) ∞ h := by
  intro p
  rw [contMDiffAt_iff_source]
  exact (hh (up p) (up_mem p)).contMDiffAt.contMDiffWithinAt

/-- the differential at `p`, computed at the chosen lift -/
lemma mfderiv_eq_of_pr {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {h : Mfd k → N}
    {p : Mfd k} (hh : MDifferentiableAt (𝓡 (3 + k)) 𝓘(ℝ, N) h p) (v : E k) :
    (mfderiv (𝓡 (3 + k)) 𝓘(ℝ, N) h p v : N) = fderiv ℝ (h ∘ pr) (up p) v := by
  rw [hh.mfderiv, show range (𝓡 (3 + k)) = univ from range_id, fderivWithin_univ]
  rfl

end

end OMA.P314701

/-! The embedding `emb : Mfd k → F k` into a product of round spheres, computed in the lift. -/
namespace OMA.P314701

open MeasureTheory Bundle Set Filter Topology
open scoped Manifold ContDiff Bundle

variable {k : ℕ}

lemma emb_pr {w : E k} (hw : w ∈ U k) : emb (pr w) =
    WithLp.toLp 2 (Sum.elim (fun a => rad k * (‖X k w‖⁻¹ * X k w a))
      (Sum.elim (fun j => rho k * Real.cos (sig w j / rho k))
        (fun j => rho k * Real.sin (sig w j / rho k)))) := by
  have h : ∀ j, 2 * Real.pi / len k * sig w j = sig w j / rho k := fun j => by
    have := rho_pos k
    have := Real.pi_pos
    unfold len; field_simp
  ext i
  rcases i with a | j | j
  · simp [emb, pr, dirn_coe hw]
  · simp [emb, pr, AddCircle.toCircle_apply_mk, Circle.coe_exp, h, -Complex.ofReal_div,
      Complex.exp_ofReal_mul_I_re]
  · simp [emb, pr, AddCircle.toCircle_apply_mk, Circle.coe_exp, h, -Complex.ofReal_div,
      Complex.exp_ofReal_mul_I_im]

lemma emb_contDiffAt_sig {w : E k} (hw : w ∈ U k) (j : Fin (k + 1)) :
    ContDiffAt ℝ ∞ (fun w : E k => sig w j) w := by
  have hX : X k w ≠ 0 := hw
  have h1 : ContDiffAt ℝ ∞ (fun w : E k => X k w) w := (X k).contDiff.contDiffAt
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [sig, Fin.cons_zero]
    exact contDiffAt_const.mul ((h1.norm ℝ hX).log (norm_ne_zero_iff.2 hX))
  · simp only [sig, Fin.cons_succ]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd 3 j)).contDiff.contDiffAt

lemma emb_contDiffAt {w : E k} (hw : w ∈ U k) :
    ContDiffAt ℝ ∞ ((emb : Mfd k → F k) ∘ pr) w := by
  have hX : X k w ≠ 0 := hw
  have h1 : ContDiffAt ℝ ∞ (fun w : E k => X k w) w := (X k).contDiff.contDiffAt
  have hev : ((emb : Mfd k → F k) ∘ pr) =ᶠ[𝓝 w] fun w => WithLp.toLp 2
      (Sum.elim (fun a => rad k * (‖X k w‖⁻¹ * X k w a))
      (Sum.elim (fun j => rho k * Real.cos (sig w j / rho k))
        (fun j => rho k * Real.sin (sig w j / rho k)))) := by
    filter_upwards [isOpen_U.mem_nhds hw] with y hy using emb_pr hy
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  rw [contDiffAt_euclidean]
  rintro (a | j | j)
  · exact contDiffAt_const.mul (((h1.norm ℝ hX).inv (norm_ne_zero_iff.2 hX)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt.comp w h1))
  · exact contDiffAt_const.mul ((emb_contDiffAt_sig hw j).div_const _).cos
  · exact contDiffAt_const.mul ((emb_contDiffAt_sig hw j).div_const _).sin

lemma contMDiff_emb : ContMDiff (𝓡 (3 + k)) 𝓘(ℝ, F k) ∞ (emb : Mfd k → F k) :=
  contMDiff_of_pr fun _ hw => emb_contDiffAt hw

/-- the derivative of `emb ∘ pr` is `dF` -/
lemma fderiv_emb_pr {w : E k} (hw : w ∈ U k) (v : E k) :
    fderiv ℝ ((emb : Mfd k → F k) ∘ pr) w v = dF w v := by
  have hX : X k w ≠ 0 := hw
  have hN : ‖X k w‖ ≠ 0 := norm_ne_zero_iff.2 hX
  have hr := (rho_pos k).ne'
  -- differentiate along the line `t ↦ w + t • v`
  have hl : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
  have h0 : w + (0 : ℝ) • v = w := by simp
  have h1 : HasDerivAt (((emb : Mfd k → F k) ∘ pr) ∘ fun t : ℝ => w + t • v)
      (fderiv ℝ ((emb : Mfd k → F k) ∘ pr) w v) 0 :=
    ((emb_contDiffAt hw).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
  refine h1.unique ?_
  have hx : HasDerivAt (fun t : ℝ => X k (w + t • v)) (X k v) 0 :=
    (X k).hasFDerivAt.comp_hasDerivAt 0 hl
  have hxa : ∀ a, HasDerivAt (fun t : ℝ => X k (w + t • v) a) (X k v a) 0 := fun a =>
    (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp_hasDerivAt 0 hx
  have hn : HasDerivAt (fun t : ℝ => ‖X k (w + t • v)‖) (inner ℝ (X k w) (X k v) / ‖X k w‖) 0 := by
    have := (hx.norm_sq).sqrt (by simp [hX])
    simp only [Real.sqrt_sq (norm_nonneg _), h0] at this
    convert this using 1
    field_simp
  have hs : ∀ j, HasDerivAt (fun t : ℝ => sig (w + t • v) j) (dsig w v j) 0 := by
    refine Fin.cases ?_ fun j => ?_
    · simp only [sig, dsig, Fin.cons_zero]
      refine ((hn.log (by simpa using hN)).const_mul (rad k)).congr_deriv ?_
      rw [h0]; field_simp
    · simp only [sig, dsig, Fin.cons_succ]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd 3 j)).hasFDerivAt.comp_hasDerivAt 0 hl
  have hev : (((emb : Mfd k → F k) ∘ pr) ∘ fun t : ℝ => w + t • v) =ᶠ[𝓝 0] fun t =>
      WithLp.toLp 2 (Sum.elim (fun a => rad k * (‖X k (w + t • v)‖⁻¹ * X k (w + t • v) a))
      (Sum.elim (fun j => rho k * Real.cos (sig (w + t • v) j / rho k))
        (fun j => rho k * Real.sin (sig (w + t • v) j / rho k)))) := by
    have : ∀ᶠ t : ℝ in 𝓝 0, w + t • v ∈ U k :=
      hl.continuousAt.eventually_mem (isOpen_U.mem_nhds (by simpa using hw))
    filter_upwards [this] with t ht using emb_pr ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Ix k => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    0 (f' := (dF w v).ofLp) (hasDerivAt_pi.2 ?_)
  rintro (a | j | j)
  · refine (((hn.inv (by simpa using hN)).mul (hxa a)).const_mul (rad k)).congr_deriv ?_
    simp only [dF, Sum.elim_inl, Pi.inv_apply, h0]
    field_simp
    ring
  · refine ((((hs j).div_const (rho k)).cos).const_mul (rho k)).congr_deriv ?_
    simp only [dF, Sum.elim_inl, Sum.elim_inr, h0]
    field_simp
  · refine ((((hs j).div_const (rho k)).sin).const_mul (rho k)).congr_deriv ?_
    simp only [dF, Sum.elim_inr, h0]
    field_simp

/-- the pulled back metric is diagonal -/
lemma inner_dF {w : E k} (hw : w ∈ U k) (v v' : E k) : inner ℝ (dF w v) (dF w v') =
    rad k ^ 2 * (‖X k w‖ ^ 2)⁻¹ * inner ℝ (X k v) (X k v') +
      ∑ j : Fin k, v (Fin.natAdd 3 j) * v' (Fin.natAdd 3 j) := by
  have hX : X k w ≠ 0 := hw
  have hN : ‖X k w‖ ≠ 0 := norm_ne_zero_iff.2 hX
  have h1 : ∑ a : Fin 3, (dF w v (Sum.inl a)) * (dF w v' (Sum.inl a)) =
      inner ℝ (rad k • (‖X k w‖⁻¹ • X k v - ((‖X k w‖ ^ 3)⁻¹ * inner ℝ (X k w) (X k v)) • X k w))
        (rad k • (‖X k w‖⁻¹ • X k v' -
          ((‖X k w‖ ^ 3)⁻¹ * inner ℝ (X k w) (X k v')) • X k w)) := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have h2 : ∀ j, dF w v (Sum.inr (Sum.inl j)) * dF w v' (Sum.inr (Sum.inl j)) +
      dF w v (Sum.inr (Sum.inr j)) * dF w v' (Sum.inr (Sum.inr j)) = dsig w v j * dsig w v' j := by
    intro j
    simp only [dF, Sum.elim_inr, Sum.elim_inl]
    linear_combination (dsig w v j * dsig w v' j) * Real.sin_sq_add_cos_sq (sig w j / rho k)
  have h3 : inner ℝ (dF w v) (dF w v') = ∑ a : Fin 3, (dF w v (Sum.inl a)) * (dF w v' (Sum.inl a)) +
      ∑ j, dsig w v j * dsig w v' j := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun j _ => by
        rw [← h2 j]; exact congrArg₂ _ (mul_comm _ _) (mul_comm _ _)
  rw [h3, h1, Fin.sum_univ_succ]
  simp only [dsig, Fin.cons_zero, Fin.cons_succ]
  rw [← add_assoc]
  congr 1
  simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm (X k w) (X k v), RCLike.conj_to_real]
  field_simp
  ring

/-- `sqrt det` of the metric in the lift -/
lemma sqrt_det_dF {w : E k} (hw : w ∈ U k) :
    Real.sqrt ((Matrix.of fun i j : Fin (3 + k) => (inner ℝ (dF w (EuclideanSpace.single i 1))
      (dF w (EuclideanSpace.single j 1)) : ℝ)).det) = rad k ^ 3 * (‖X k w‖ ^ 3)⁻¹ := by
  have hne : ∀ (a : Fin 3) (b : Fin k), Fin.castAdd k a ≠ Fin.natAdd 3 b := fun a b h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hne' := fun a b => (hne a b).symm
  have h1 : ∀ a : Fin 3, X k (EuclideanSpace.single (Fin.castAdd k a) 1) =
      EuclideanSpace.single a 1 := fun a => by
    ext i; simp
  have h2 : ∀ b : Fin k, X k (EuclideanSpace.single (Fin.natAdd 3 b) 1) = 0 := fun b => by
    ext i; simp [hne]
  have hM : (Matrix.of fun i j : Fin (3 + k) => (inner ℝ (dF w (EuclideanSpace.single i 1))
      (dF w (EuclideanSpace.single j 1)) : ℝ)) = Matrix.diagonal
        (Fin.append (fun _ : Fin 3 => rad k ^ 2 * (‖X k w‖ ^ 2)⁻¹) (fun _ : Fin k => 1)) := by
    ext i j
    rw [Matrix.of_apply, inner_dF hw]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) j
    · simp [h1, hne', Matrix.diagonal_apply, EuclideanSpace.inner_single_left]
    · simp [h1, h2, hne, hne']
    · simp [h1, h2, hne']
    · simp [h2, Matrix.diagonal_apply, eq_comm]
  rw [hM, Matrix.det_diagonal, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, one_pow, mul_one]
  rw [show (rad k ^ 2 * (‖X k w‖ ^ 2)⁻¹) ^ 3 = (rad k ^ 3 * (‖X k w‖ ^ 3)⁻¹) ^ 2 by ring]
  exact Real.sqrt_sq (by have := rad_pos k; positivity)

lemma emb_blk_inl (b : Option (Fin (k + 1))) (c : F k) (a : Fin 3) :
    blk k b c (Sum.inl a) = if b = none then c (Sum.inl a) else 0 := rfl
lemma emb_blk_cos (b : Option (Fin (k + 1))) (c : F k) (j : Fin (k + 1)) :
    blk k b c (Sum.inr (Sum.inl j)) = if b = some j then c (Sum.inr (Sum.inl j)) else 0 := rfl
lemma emb_blk_sin (b : Option (Fin (k + 1))) (c : F k) (j : Fin (k + 1)) :
    blk k b c (Sum.inr (Sum.inr j)) = if b = some j then c (Sum.inr (Sum.inr j)) else 0 := rfl

lemma blk_symm (b : Option (Fin (k + 1))) (x y : F k) :
    inner ℝ (blk k b x) y = inner ℝ x (blk k b y) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases i with a | j | j <;> simp only [emb_blk_inl, emb_blk_cos, emb_blk_sin] <;>
    split_ifs <;> simp

lemma blk_idem (b : Option (Fin (k + 1))) (x : F k) : blk k b (blk k b x) = blk k b x := by
  ext i
  rcases i with a | j | j <;> simp only [emb_blk_inl, emb_blk_cos, emb_blk_sin] <;>
    split_ifs <;> rfl

lemma emb_sphere (p : Mfd k) (b : Option (Fin (k + 1))) :
    inner ℝ (emb p) (blk k b (emb p)) = Rb k b ^ 2 := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [emb_blk_inl, emb_blk_cos, emb_blk_sin]
  cases b with
  | none =>
    have h : ∑ a, (p.1 : V) a ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq]; simp
    simp only [emb, Rb, Sum.elim_inl, if_true, reduceCtorEq, if_false, inner_zero_right,
      Finset.sum_const_zero, add_zero]
    calc _ = ∑ a, rad k ^ 2 * (p.1 : V) a ^ 2 := Finset.sum_congr rfl fun a _ => by
            simp [mul_pow]
      _ = _ := by rw [← Finset.mul_sum, h, mul_one]
  | some j =>
    have h : ((p.2 j).toCircle : ℂ).re ^ 2 + ((p.2 j).toCircle : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe (p.2 j).toCircle
      rw [Complex.normSq_apply] at this; linear_combination this
    simp only [emb, Rb, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false, inner_zero_right,
      Finset.sum_const_zero, zero_add, Option.some.injEq, apply_ite, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    simp [mul_pow]
    linear_combination rho k ^ 2 * h

/-- tangential part of the `j`-th circle block -/
noncomputable def embT (w : E k) (j : Fin (k + 1)) (c : F k) : ℝ :=
  -Real.sin (sig w j / rho k) * c (Sum.inr (Sum.inl j)) +
    Real.cos (sig w j / rho k) * c (Sum.inr (Sum.inr j))

/-- the preimage used in `exists_psi` -/
noncomputable def embPsi (w : E k) : F k →L[ℝ] E k := LinearMap.toContinuousLinearMap
  { toFun := fun c => WithLp.toLp 2 (Fin.append
      (fun a => ‖X k w‖ / rad k * (c (Sum.inl a) +
        (embT w 0 c - ∑ a', c (Sum.inl a') * (‖X k w‖⁻¹ * X k w a')) * (‖X k w‖⁻¹ * X k w a)))
      (fun j => embT w j.succ c))
    map_add' := fun x y => by
      ext i
      refine Fin.addCases (fun a => ?_) (fun j => ?_) i
      · simp [embT, add_mul, Finset.sum_add_distrib]; ring
      · simp [embT]; ring
    map_smul' := fun t x => by
      ext i
      refine Fin.addCases (fun a => ?_) (fun j => ?_) i
      · simp [embT, mul_assoc, ← Finset.mul_sum]; ring
      · simp [embT]; ring }

/-- the orthogonal projection to the tangent space has a tangential preimage -/
lemma exists_psi {w : E k} (hw : w ∈ U k) : ∃ Ψ : F k →L[ℝ] E k, ∀ c : F k,
    dF w (Ψ c) = c - ∑ b, ((Rb k b ^ 2)⁻¹ * inner ℝ c (blk k b (emb (pr w)))) •
      blk k b (emb (pr w)) := by
  refine ⟨embPsi w, fun c => ?_⟩
  have hX : X k w ≠ 0 := hw
  have hN : ‖X k w‖ ≠ 0 := norm_ne_zero_iff.2 hX
  have hr := (rad_pos k).ne'
  have hρ := (rho_pos k).ne'
  have hsq : ∑ a, X k w a ^ 2 = ‖X k w‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ a', c (Sum.inl a') * (‖X k w‖⁻¹ * X k w a') := ⟨_, rfl⟩
  have hXv : ∀ a, X k (embPsi w c) a = ‖X k w‖ / rad k * (c (Sum.inl a) +
      (embT w 0 c - s) * (‖X k w‖⁻¹ * X k w a)) := fun a => by
    rw [hs, X_apply]
    simp [embPsi]
  have hin : inner ℝ (X k w) (X k (embPsi w c)) = ‖X k w‖ ^ 2 / rad k * embT w 0 c := by
    have h1 : ∑ a, X k w a * c (Sum.inl a) = ‖X k w‖ * s := by
      rw [hs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by field_simp
    calc inner ℝ (X k w) (X k (embPsi w c))
        = ∑ a, X k w a * X k (embPsi w c) a := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      _ = ‖X k w‖ / rad k * (∑ a, X k w a * c (Sum.inl a)) +
            (embT w 0 c - s) / rad k * ∑ a, X k w a ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by rw [hXv]; field_simp
      _ = _ := by rw [h1, hsq]; field_simp; ring
  have hds : ∀ j, dsig w (embPsi w c) j = embT w j c := by
    refine Fin.cases ?_ fun j => ?_
    · simp only [dsig, Fin.cons_zero, hin]; field_simp
    · simp [dsig, embPsi]
  have hb0 : inner ℝ c (blk k none (emb (pr w))) = rad k * s := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [emb_blk_inl, emb_blk_cos, emb_blk_sin, emb_pr hw]
    simp only [if_true, reduceCtorEq, if_false, inner_zero_right, Finset.sum_const_zero, add_zero,
      Sum.elim_inl, hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp; ring
  have hbj : ∀ j, inner ℝ c (blk k (some j) (emb (pr w))) =
      rho k * (c (Sum.inr (Sum.inl j)) * Real.cos (sig w j / rho k) +
        c (Sum.inr (Sum.inr j)) * Real.sin (sig w j / rho k)) := fun j => by
    rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [emb_blk_inl, emb_blk_cos, emb_blk_sin, emb_pr hw]
    simp only [reduceCtorEq, if_false, inner_zero_right, Finset.sum_const_zero, zero_add,
      Sum.elim_inl, Sum.elim_inr, Option.some.injEq, apply_ite, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    simp
    ring
  ext i
  rcases i with a | j | j
  · simp [dF, hin, hXv, Fintype.sum_option, hb0, emb_blk_inl, Rb, -X_apply]
    simp only [emb_pr hw, Sum.elim_inl]
    field_simp
    ring
  · have := Real.sin_sq_add_cos_sq (sig w j / rho k)
    simp [dF, hds, Fintype.sum_option, hbj, emb_blk_cos, Rb, embT]
    simp only [emb_pr hw, Sum.elim_inl, Sum.elim_inr]
    field_simp
    linear_combination (c (Sum.inr (Sum.inl j))) * this
  · have := Real.sin_sq_add_cos_sq (sig w j / rho k)
    simp [dF, hds, Fintype.sum_option, hbj, emb_blk_sin, Rb, embT]
    simp only [emb_pr hw, Sum.elim_inr]
    field_simp
    linear_combination (c (Sum.inr (Sum.inr j))) * this

/-- the first block is spanned by three orthonormal vectors killed by the other blocks -/
lemma blk_none (c : F k) : blk k none c =
    ∑ a : Fin 3, inner ℝ (EuclideanSpace.single (Sum.inl a) (1 : ℝ) : F k) c •
      (EuclideanSpace.single (Sum.inl a) (1 : ℝ) : F k) := by
  ext i
  rcases i with a | j | j <;>
    simp [emb_blk_inl, emb_blk_cos, emb_blk_sin, EuclideanSpace.inner_single_left, Pi.single_apply]

lemma blk_ne_none (b : Option (Fin (k + 1))) (hb : b ≠ none) (a : Fin 3) :
    blk k b (EuclideanSpace.single (Sum.inl a) (1 : ℝ) : F k) = 0 := by
  ext i
  rcases i with a | j | j <;> simp [emb_blk_inl, emb_blk_cos, emb_blk_sin, hb]

end OMA.P314701

/-! Levi-Civita connection and Gauss equation of an immersion `ι : M → G` into a product of round
spheres (blocks `Q b`, radii `R b`). General `M`, nothing about `Mfd`. `mvfderiv` is Mathlib's
derivative of a vector valued function on a manifold. -/
namespace OMA.P314701

open MeasureTheory Bundle Set Filter Topology VectorField
open scoped Manifold ContDiff Bundle
open OMA.S_mo_314701

section cov_gen

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem cov_smooth_dir {H : M → G} {B : (y : M) → TangentSpace 𝓘(ℝ, E) y}
    (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ H)
    (hB : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (fun y => (B y : TangentBundle 𝓘(ℝ, E) M))) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ (fun y => mvfderiv 𝓘(ℝ, E) H y (B y)) :=
  (contMDiff_snd_tangentBundle_modelSpace G 𝓘(ℝ, G)).comp
    ((hH.contMDiff_tangentMap (m := ∞) (by simp)).comp hB)

theorem cov_mdiff_dir {H : M → G} {B : (y : M) → TangentSpace 𝓘(ℝ, E) y} {x : M}
    (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ H)
    (hB : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (fun y => (B y : TangentBundle 𝓘(ℝ, E) M)) x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, G) (fun y => mvfderiv 𝓘(ℝ, E) H y (B y)) x :=
  ((contMDiff_snd_tangentBundle_modelSpace G 𝓘(ℝ, G) (n := 1)).mdifferentiable one_ne_zero
    _).comp x (((hH.contMDiff_tangentMap (m := ∞) (by simp)).mdifferentiable (by simp) _).comp x hB)

/-- Commutator of directional derivatives; the fields only have to be differentiable at `x`. -/
theorem cov_commutator [CompleteSpace E] {H : M → G} {X Y : (y : M) → TangentSpace 𝓘(ℝ, E) y}
    {x : M} (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ H)
    (hX : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (fun y => (X y : TangentBundle 𝓘(ℝ, E) M)) x)
    (hY : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (fun y => (Y y : TangentBundle 𝓘(ℝ, E) M)) x) :
    mvfderiv 𝓘(ℝ, E) (fun y => mvfderiv 𝓘(ℝ, E) H y (Y y)) x (X x) -
      mvfderiv 𝓘(ℝ, E) (fun y => mvfderiv 𝓘(ℝ, E) H y (X y)) x (Y x) =
      mvfderiv 𝓘(ℝ, E) H x (mlieBracket 𝓘(ℝ, E) X Y x) := by
  let c := extChartAt 𝓘(ℝ, E) x
  let lift (W : (y : M) → TangentSpace 𝓘(ℝ, E) y) : E → E :=
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm W (range 𝓘(ℝ, E))
  have htarget : c.target ∈ 𝓝 (c x) := extChartAt_target_mem_nhds x
  have hbase : c.symm (c x) = x := extChartAt_to_inv x
  have hchart {y : E} (hy : y ∈ c.target) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target x hy).contMDiffAt (extChartAt_target_mem_nhds' hy)
  -- Directional derivatives pull back along the inverse chart.
  have htransfer {f : M → G} (W : (y : M) → TangentSpace 𝓘(ℝ, E) y) {y : E} (hy : y ∈ c.target)
      (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, G) f (c.symm y)) :
      fderiv ℝ (f ∘ c.symm) y (lift W y) = mvfderiv 𝓘(ℝ, E) f (c.symm y) (W (c.symm y)) := by
    have hderiv : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (range 𝓘(ℝ, E)) y =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y := by
      rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ]
    have harg : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y (lift W y) = W (c.symm y) := by
      unfold lift
      rw [mpullbackWithin_apply, ← hderiv]
      exact (isInvertible_mfderivWithin_extChartAt_symm hy).self_apply_inverse _
    calc
      _ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) (f ∘ c.symm) y (lift W y) :=
        DFunLike.congr_fun mfderiv_eq_fderiv.symm _
      _ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) f (c.symm y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y (lift W y)) :=
        mfderiv_comp_apply y hf ((hchart hy).mdifferentiableAt (by simp)) _
      _ = _ := congrArg (fun v ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) f (c.symm y) v) harg
  have hlift (W : (y : M) → TangentSpace 𝓘(ℝ, E) y)
      (hW : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
        (fun y => (W y : TangentBundle 𝓘(ℝ, E) M)) x) : DifferentiableAt ℝ (lift W) (c x) := by
    have hp := (hW.mdifferentiableWithinAt
      (s := univ)).differentiableWithinAt_mpullbackWithin_vectorField
    simp only [preimage_univ, univ_inter] at hp
    exact hp.differentiableAt (by rw [ModelWithCorners.range_eq_univ]; exact univ_mem)
  have hbracket : lift (mlieBracket 𝓘(ℝ, E) X Y) (c x) =
      lieBracket ℝ (lift X) (lift Y) (c x) := by
    have hlift_at (W : (y : M) → TangentSpace 𝓘(ℝ, E) y) : lift W (c x) = W x := by
      let D : E →L[ℝ] E := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (range 𝓘(ℝ, E)) (c x)
      change D.inverse (W (c.symm (c x))) = W x
      exact (congrArg (fun p ↦ D.inverse (W p)) hbase).trans
        (mfderivWithin_extChartAt_symm_inverse_apply (W x))
    rw [hlift_at]
    change mlieBracketWithin 𝓘(ℝ, E) X Y univ x = _
    simp only [mlieBracketWithin_apply, mfderiv_extChartAt_self, preimage_univ, univ_inter]
    change (ContinuousLinearMap.id ℝ E).inverse
      (lieBracketWithin ℝ (lift X) (lift Y) (range 𝓘(ℝ, E)) (c x)) = _
    rw [ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply,
      ModelWithCorners.range_eq_univ, lieBracketWithin_univ]
  have hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, G) H := hH.mdifferentiable (by simp)
  -- Local equality on the chart target lets us differentiate again.
  have hsecond (A B : (y : M) → TangentSpace 𝓘(ℝ, E) y)
      (hB : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
        (fun y => (B y : TangentBundle 𝓘(ℝ, E) M)) x) :
      fderiv ℝ (fun y ↦ fderiv ℝ (H ∘ c.symm) y (lift B y)) (c x) (lift A (c x)) =
        mvfderiv 𝓘(ℝ, E) (fun y => mvfderiv 𝓘(ℝ, E) H y (B y)) x (A x) := by
    have he : (fun y ↦ fderiv ℝ (H ∘ c.symm) y (lift B y)) =ᶠ[𝓝 (c x)]
        (fun y => mvfderiv 𝓘(ℝ, E) H y (B y)) ∘ c.symm :=
      Filter.Eventually.mono htarget fun y hy ↦ htransfer B hy (hf _)
    rw [he.fderiv_eq, htransfer A (mem_extChartAt_target x)
      (by rw [hbase]; exact cov_mdiff_dir hH hB), hbase]
  have hmodel : ContDiffAt ℝ ∞ (H ∘ c.symm) (c x) :=
    ((hH (c.symm (c x))).comp _ (hchart (mem_extChartAt_target x))).contDiffAt
  have hcomm := fderiv_apply_lieBracket hmodel
    (by simpa using (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
    (hlift Y hY) (hlift X hX)
  rw [← hbracket, htransfer _ (mem_extChartAt_target x) (hf _), hbase,
    hsecond X Y hY, hsecond Y X hX] at hcomm
  exact hcomm.symm

end cov_gen

section cov_calc

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

theorem cov_fd {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : M → G} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, G) f x) :
    HasFDerivAt (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (mvfderiv 𝓘(ℝ, E) f x : E →L[ℝ] G)
      (extChartAt 𝓘(ℝ, E) x x) := by
  have h : ∀ f' : E →L[ℝ] G, HasFDerivWithinAt (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) f'
      (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x x) →
      HasFDerivAt (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) f' (extChartAt 𝓘(ℝ, E) x x) := by
    intro f' h
    rwa [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
  exact h _ hf.hasMFDerivAt.2

theorem cov_mdiff_inner {f g : M → G} {x : M} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, G) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, G) g x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => (inner ℝ (f y) (g y) : ℝ)) x :=
  (differentiable_fst.inner ℝ differentiable_snd :
    Differentiable ℝ (fun p : G × G => (inner ℝ p.1 p.2 : ℝ))).comp_mdifferentiableAt
      (hf.prodMk_space hg)

theorem cov_inner {f g : M → G} {x : M} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, G) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, G) g x) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y => (inner ℝ (f y) (g y) : ℝ)) x v =
      inner ℝ (mvfderiv 𝓘(ℝ, E) f x v) (g x) + inner ℝ (f x) (mvfderiv 𝓘(ℝ, E) g x v) := by
  have h : ∀ (f' g' : E →L[ℝ] G) (k : E →L[ℝ] ℝ) (w : E),
      HasFDerivAt (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) f' (extChartAt 𝓘(ℝ, E) x x) →
      HasFDerivAt (g ∘ (extChartAt 𝓘(ℝ, E) x).symm) g' (extChartAt 𝓘(ℝ, E) x x) →
      HasFDerivAt ((fun y => (inner ℝ (f y) (g y) : ℝ)) ∘ (extChartAt 𝓘(ℝ, E) x).symm) k
        (extChartAt 𝓘(ℝ, E) x x) →
      k w = inner ℝ (f' w) (g x) + inner ℝ (f x) (g' w) := by
    intro f' g' k w h1 h2 h3
    rw [h3.unique (h1.inner ℝ h2)]
    simp [fderivInnerCLM_apply, add_comm]
  exact h _ _ _ v (cov_fd hf) (cov_fd hg) (cov_fd (cov_mdiff_inner hf hg))

theorem cov_clm (L : G →L[ℝ] G) {f : M → G} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, G) f x) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y => L (f y)) x v = L (mvfderiv 𝓘(ℝ, E) f x v) :=
  DFunLike.congr_fun (L.hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv v

end cov_calc

section cov_conn

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The connection `∇_v Z = Ψ (D_v (dι Z))`. -/
noncomputable def covOf (ι : M → G) (hι : ContMDiff (𝓡 n) 𝓘(ℝ, G) ∞ ι)
    (Ψ : ∀ x, G →L[ℝ] TangentSpace (𝓡 n) x)
    (hΨd : ∀ x (v : TangentSpace (𝓡 n) x), Ψ x (mvfderiv (𝓡 n) ι x v) = v) :
    CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) where
  toFun Z x := (Ψ x).comp (mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) ι y (Z y)) x)
  isCovariantDerivativeOnUniv :=
    { add := by
        intro σ σ' x hσ hσ' _
        have h : (fun y => mvfderiv (𝓡 n) ι y ((σ + σ') y)) =
            (fun y => mvfderiv (𝓡 n) ι y (σ y)) + fun y => mvfderiv (𝓡 n) ι y (σ' y) := by
          funext y; exact map_add _ _ _
        ext1 v
        simp only [h, mvfderiv_add (cov_mdiff_dir hι hσ) (cov_mdiff_dir hι hσ')]
        exact map_add (Ψ x) _ _
      leibniz := by
        intro σ g x hσ hg _
        have h : (fun y => mvfderiv (𝓡 n) ι y ((g • σ) y)) =
            g • fun y => mvfderiv (𝓡 n) ι y (σ y) := by
          funext y; exact (mvfderiv (𝓡 n) ι y).map_smul _ _
        ext1 v
        simp only [h, mvfderiv_smul hg (cov_mdiff_dir hι hσ)]
        refine (map_add (Ψ x) _ _).trans ?_
        refine congrArg₂ (· + ·) (map_smul (Ψ x) _ _) ((map_smul (Ψ x) _ _).trans ?_)
        exact congrArg _ (hΨd x (σ x)) }

theorem covOf_apply (ι : M → G) (hι : ContMDiff (𝓡 n) 𝓘(ℝ, G) ∞ ι)
    (Ψ : ∀ x, G →L[ℝ] TangentSpace (𝓡 n) x)
    (hΨd : ∀ x (v : TangentSpace (𝓡 n) x), Ψ x (mvfderiv (𝓡 n) ι x v) = v)
    (Z : (x : M) → TangentSpace (𝓡 n) x) (x : M) (v : TangentSpace (𝓡 n) x) :
    covOf ι hι Ψ hΨd Z x v = Ψ x (mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) ι y (Z y)) x v) := rfl

theorem covOf_torsion (ι : M → G) (hι : ContMDiff (𝓡 n) 𝓘(ℝ, G) ∞ ι)
    (Ψ : ∀ x, G →L[ℝ] TangentSpace (𝓡 n) x)
    (hΨd : ∀ x (v : TangentSpace (𝓡 n) x), Ψ x (mvfderiv (𝓡 n) ι x v) = v) :
    (covOf ι hι Ψ hΨd).torsion = 0 := by
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro X Y x hX hY
  rw [covOf_apply, covOf_apply, ← map_sub, cov_commutator hι hX hY, hΨd]

theorem covOf_metric
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    (ι : M → G) (hι : ContMDiff (𝓡 n) 𝓘(ℝ, G) ∞ ι)
    (hg : ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
      inner ℝ v w = inner ℝ (mvfderiv (𝓡 n) ι x v) (mvfderiv (𝓡 n) ι x w))
    (Ψ : ∀ x, G →L[ℝ] TangentSpace (𝓡 n) x)
    (hΨd : ∀ x (v : TangentSpace (𝓡 n) x), Ψ x (mvfderiv (𝓡 n) ι x v) = v)
    (hΨi : ∀ x (c : G) (v : TangentSpace (𝓡 n) x),
      inner ℝ (Ψ x c) v = inner ℝ c (mvfderiv (𝓡 n) ι x v)) :
    (covOf ι hι Ψ hΨd).IsMetricCompatible := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x X σ τ _ hσ hτ
  have h : (fun y => inner ℝ (σ y) (τ y)) = fun y =>
      (inner ℝ (mvfderiv (𝓡 n) ι y (σ y)) (mvfderiv (𝓡 n) ι y (τ y)) : ℝ) :=
    funext fun y => hg y _ _
  rw [h, cov_inner (cov_mdiff_dir hι hσ) (cov_mdiff_dir hι hτ)]
  show _ = inner ℝ (Ψ x _) (τ x) + inner ℝ (σ x) (Ψ x _)
  rw [real_inner_comm (Ψ x _) (σ x), hΨi, hΨi, real_inner_comm _ (mvfderiv (𝓡 n) ι x (σ x))]
  rfl

/-- the normal component of a second derivative: differentiate `⟪dι Z, Q b ι⟫ = 0` along `v` -/
theorem cov_normal (ι : M → G) (hι : ContMDiff (𝓡 n) 𝓘(ℝ, G) ∞ ι) (Q : G →L[ℝ] G)
    (hperp : ∀ x (v : TangentSpace (𝓡 n) x), inner ℝ (mvfderiv (𝓡 n) ι x v) (Q (ι x)) = 0)
    {Z : (y : M) → TangentSpace (𝓡 n) y} (hZ : IsSmoothVectorField n Z) (x : M)
    (v : TangentSpace (𝓡 n) x) :
    inner ℝ (mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) ι y (Z y)) x v) (Q (ι x)) =
      -inner ℝ (mvfderiv (𝓡 n) ι x (Z x)) (Q (mvfderiv (𝓡 n) ι x v)) := by
  have hιd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, G) ι x := hι.mdifferentiable (by simp) x
  have hZd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, G) (fun y => mvfderiv (𝓡 n) ι y (Z y)) x :=
    (cov_smooth_dir hι hZ).mdifferentiable (by simp) x
  have h := cov_inner hZd (Q.differentiable.comp_mdifferentiableAt hιd) v
  have h0 : (fun y => (inner ℝ (mvfderiv (𝓡 n) ι y (Z y)) ((Q ∘ ι) y) : ℝ)) = fun _ => 0 :=
    funext fun y => hperp y _
  rw [h0, mvfderiv_const] at h
  have h1 : mvfderiv (𝓡 n) (Q ∘ ι) x v = Q (mvfderiv (𝓡 n) ι x v) := cov_clm Q hιd v
  rw [h1] at h
  have h2 : (0 : ℝ) = inner ℝ (mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) ι y (Z y)) x v) (Q (ι x)) +
    inner ℝ (mvfderiv (𝓡 n) ι x (Z x)) (Q (mvfderiv (𝓡 n) ι x v)) := h
  linarith

/-- half of the Gauss equation -/
theorem cov_gauss_half (ι : M → G) (hι : ContMDiff (𝓡 n) 𝓘(ℝ, G) ∞ ι)
    {β : Type*} [Fintype β] (Q : β → G →L[ℝ] G) (r : β → ℝ)
    (hperp : ∀ x (v : TangentSpace (𝓡 n) x) b, inner ℝ (mvfderiv (𝓡 n) ι x v) (Q b (ι x)) = 0)
    {B C D : (y : M) → TangentSpace (𝓡 n) y}
    (hB : IsSmoothVectorField n B) (hC : IsSmoothVectorField n C) (hD : IsSmoothVectorField n D)
    (x : M) (a : TangentSpace (𝓡 n) x) :
    inner ℝ (mvfderiv (𝓡 n) (fun y =>
        mvfderiv (𝓡 n) (fun z => mvfderiv (𝓡 n) ι z (C z)) y (B y) -
          ∑ b, (r b * inner ℝ (mvfderiv (𝓡 n) (fun z => mvfderiv (𝓡 n) ι z (C z)) y (B y))
            (Q b (ι y))) • Q b (ι y)) x a) (mvfderiv (𝓡 n) ι x (D x)) =
      inner ℝ (mvfderiv (𝓡 n) (fun y =>
        mvfderiv (𝓡 n) (fun z => mvfderiv (𝓡 n) ι z (C z)) y (B y)) x a)
          (mvfderiv (𝓡 n) ι x (D x)) +
      ∑ b, r b * (inner ℝ (mvfderiv (𝓡 n) ι x (C x)) (Q b (mvfderiv (𝓡 n) ι x (B x))) *
        inner ℝ (mvfderiv (𝓡 n) ι x (D x)) (Q b (mvfderiv (𝓡 n) ι x a))) := by
  have hιd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, G) ι x := hι.mdifferentiable (by simp) x
  set W : M → G := fun y => mvfderiv (𝓡 n) (fun z => mvfderiv (𝓡 n) ι z (C z)) y (B y) with hW
  set U : M → G := fun y => W y - ∑ b, (r b * inner ℝ (W y) (Q b (ι y))) • Q b (ι y) with hU
  have hWd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, G) W x :=
    (cov_smooth_dir (cov_smooth_dir hι hC) hB).mdifferentiable (by simp) x
  have hDd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, G) (fun y => mvfderiv (𝓡 n) ι y (D y)) x :=
    (cov_smooth_dir hι hD).mdifferentiable (by simp) x
  have hUd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, G) U x := by
    have hP : Differentiable ℝ (fun p : G × G =>
        p.1 - ∑ b, (r b * (inner ℝ p.1 (Q b p.2) : ℝ)) • Q b p.2) := by
      have h2 : ∀ b, Differentiable ℝ (fun p : G × G => Q b p.2) := fun b =>
        (Q b).differentiable.comp differentiable_snd
      exact differentiable_fst.sub (Differentiable.fun_sum fun b _ =>
        ((differentiable_fst.inner ℝ (h2 b)).const_mul _).smul (h2 b))
    exact hP.comp_mdifferentiableAt (hWd.prodMk_space hιd)
  have hUW : (fun y => (inner ℝ (U y) (mvfderiv (𝓡 n) ι y (D y)) : ℝ)) =
      fun y => inner ℝ (W y) (mvfderiv (𝓡 n) ι y (D y)) := by
    funext y
    have h0 : ∀ b, (inner ℝ (Q b (ι y)) (mvfderiv (𝓡 n) ι y (D y)) : ℝ) = 0 := fun b => by
      rw [real_inner_comm]; exact hperp y _ b
    simp only [hU, inner_sub_left, sum_inner, real_inner_smul_left, h0, mul_zero,
      Finset.sum_const_zero, sub_zero]
  have h1 := cov_inner hUd hDd a
  rw [hUW, cov_inner hWd hDd a] at h1
  have hWn : ∀ b, (inner ℝ (W x) (Q b (ι x)) : ℝ) =
      -inner ℝ (mvfderiv (𝓡 n) ι x (C x)) (Q b (mvfderiv (𝓡 n) ι x (B x))) := fun b =>
    cov_normal ι hι (Q b) (fun y v => hperp y v b) hC x (B x)
  have hDn : ∀ b, (inner ℝ (Q b (ι x)) (mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) ι y (D y)) x a) : ℝ) =
      -inner ℝ (mvfderiv (𝓡 n) ι x (D x)) (Q b (mvfderiv (𝓡 n) ι x a)) := fun b => by
    rw [real_inner_comm]
    exact cov_normal ι hι (Q b) (fun y v => hperp y v b) hD x a
  have h2 : (inner ℝ (U x) (mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) ι y (D y)) x a) : ℝ) =
      inner ℝ (W x) (mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) ι y (D y)) x a) -
      ∑ b, r b * (inner ℝ (mvfderiv (𝓡 n) ι x (C x)) (Q b (mvfderiv (𝓡 n) ι x (B x))) *
        inner ℝ (mvfderiv (𝓡 n) ι x (D x)) (Q b (mvfderiv (𝓡 n) ι x a))) := by
    simp only [hU, inner_sub_left, sum_inner, real_inner_smul_left, hWn, hDn]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h2] at h1
  linarith

end cov_conn

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- commutator of directional derivatives of a vector valued function -/
theorem directional_commutator {H : M → G} {A B : (y : M) → TangentSpace (𝓡 n) y}
    (hH : ContMDiff (𝓡 n) 𝓘(ℝ, G) ∞ H) (hA : IsSmoothVectorField n A)
    (hB : IsSmoothVectorField n B) (x : M) :
    mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) H y (B y)) x (A x) -
      mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) H y (A y)) x (B x) =
      mvfderiv (𝓡 n) H x (mlieBracket (𝓡 n) A B x) := by
  exact cov_commutator hH (hA.mdifferentiable (by simp) x) (hB.mdifferentiable (by simp) x)

theorem exists_cov
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    (ι : M → G) (hι : ContMDiff (𝓡 n) 𝓘(ℝ, G) ∞ ι)
    (hg : ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
      inner ℝ v w = inner ℝ (mvfderiv (𝓡 n) ι x v) (mvfderiv (𝓡 n) ι x w))
    {β : Type*} [Fintype β] (Q : β → G →L[ℝ] G) (R : β → ℝ) (hR : ∀ b, 0 < R b)
    (hsym : ∀ b x y, inner ℝ (Q b x) y = inner ℝ x (Q b y))
    (hsph : ∀ x b, inner ℝ (ι x) (Q b (ι x)) = R b ^ 2)
    (Ψ : ∀ x, G →L[ℝ] TangentSpace (𝓡 n) x)
    (hΨ : ∀ x (c : G), mvfderiv (𝓡 n) ι x (Ψ x c) =
      c - ∑ b, ((R b ^ 2)⁻¹ * inner ℝ c (Q b (ι x))) • Q b (ι x)) :
    ∃ cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _),
      (cov.IsMetricCompatible ∧ cov.torsion = 0) ∧
      ∀ (x : M) (A B C D : (y : M) → TangentSpace (𝓡 n) y),
        IsSmoothVectorField n A → IsSmoothVectorField n B → IsSmoothVectorField n C →
        IsSmoothVectorField n D →
        @inner ℝ (TangentSpace (𝓡 n) x) _ (riemannCurvature n cov A B C x) (D x) =
          ∑ b, (R b ^ 2)⁻¹ *
            (inner ℝ (mvfderiv (𝓡 n) ι x (C x)) (Q b (mvfderiv (𝓡 n) ι x (B x))) *
              inner ℝ (mvfderiv (𝓡 n) ι x (D x)) (Q b (mvfderiv (𝓡 n) ι x (A x))) -
             inner ℝ (mvfderiv (𝓡 n) ι x (C x)) (Q b (mvfderiv (𝓡 n) ι x (A x))) *
              inner ℝ (mvfderiv (𝓡 n) ι x (D x)) (Q b (mvfderiv (𝓡 n) ι x (B x)))) := by
  have hιd : ∀ x, MDifferentiableAt (𝓡 n) 𝓘(ℝ, G) ι x := fun x => hι.mdifferentiable (by simp) x
  have hperp : ∀ x (v : TangentSpace (𝓡 n) x) b,
      inner ℝ (mvfderiv (𝓡 n) ι x v) (Q b (ι x)) = 0 := by
    intro x v b
    have h := cov_inner (hιd x) ((Q b).differentiable.comp_mdifferentiableAt (hιd x)) v
    have h0 : (fun y => (inner ℝ (ι y) ((Q b ∘ ι) y) : ℝ)) = fun _ => R b ^ 2 :=
      funext fun y => hsph y b
    have h1 : mvfderiv (𝓡 n) (Q b ∘ ι) x v = Q b (mvfderiv (𝓡 n) ι x v) :=
      cov_clm (Q b) (hιd x) v
    rw [h0, mvfderiv_const, h1] at h
    have h2 : (0 : ℝ) = inner ℝ (mvfderiv (𝓡 n) ι x v) (Q b (ι x)) +
      inner ℝ (ι x) (Q b (mvfderiv (𝓡 n) ι x v)) := h
    have h3 : (inner ℝ (ι x) (Q b (mvfderiv (𝓡 n) ι x v)) : ℝ) =
      inner ℝ (mvfderiv (𝓡 n) ι x v) (Q b (ι x)) := by rw [← hsym, real_inner_comm]
    linarith
  have hP : ∀ x (v : TangentSpace (𝓡 n) x),
      mvfderiv (𝓡 n) ι x (Ψ x (mvfderiv (𝓡 n) ι x v)) = mvfderiv (𝓡 n) ι x v := by
    intro x v
    rw [hΨ]; simp [hperp]
  have hΨd : ∀ x (v : TangentSpace (𝓡 n) x), Ψ x (mvfderiv (𝓡 n) ι x v) = v := by
    intro x v
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), hg, map_sub, hP, sub_self, inner_zero_left]
  have hΨi : ∀ x (c : G) (v : TangentSpace (𝓡 n) x),
      inner ℝ (Ψ x c) v = inner ℝ c (mvfderiv (𝓡 n) ι x v) := by
    intro x c v
    have h0 : ∀ b, (inner ℝ (Q b (ι x)) (mvfderiv (𝓡 n) ι x v) : ℝ) = 0 := fun b => by
      rw [real_inner_comm]; exact hperp x v b
    rw [hg, hΨ]
    simp only [inner_sub_left, sum_inner, real_inner_smul_left, h0, mul_zero,
      Finset.sum_const_zero, sub_zero]
  refine ⟨covOf ι hι Ψ hΨd, ⟨covOf_metric ι hι hg Ψ hΨd hΨi, covOf_torsion ι hι Ψ hΨd⟩, ?_⟩
  intro x A B C D hA hB hC hD
  have hh : ∀ (B' : (y : M) → TangentSpace (𝓡 n) y), IsSmoothVectorField n B' →
      ∀ a : TangentSpace (𝓡 n) x,
      inner ℝ (covOf ι hι Ψ hΨd (fun y => covOf ι hι Ψ hΨd C y (B' y)) x a) (D x) =
        inner ℝ (mvfderiv (𝓡 n) (fun y =>
          mvfderiv (𝓡 n) (fun z => mvfderiv (𝓡 n) ι z (C z)) y (B' y)) x a)
            (mvfderiv (𝓡 n) ι x (D x)) +
        ∑ b, (R b ^ 2)⁻¹ * (inner ℝ (mvfderiv (𝓡 n) ι x (C x)) (Q b (mvfderiv (𝓡 n) ι x (B' x))) *
          inner ℝ (mvfderiv (𝓡 n) ι x (D x)) (Q b (mvfderiv (𝓡 n) ι x a))) := by
    intro B' hB' a
    have hat : (fun y => mvfderiv (𝓡 n) ι y (covOf ι hι Ψ hΨd C y (B' y))) = _ :=
      funext fun y => hΨ y _
    rw [covOf_apply, hΨi, hat]
    exact cov_gauss_half ι hι Q (fun b => (R b ^ 2)⁻¹) hperp hB' hC hD x a
  unfold riemannCurvature
  rw [inner_sub_left, inner_sub_left, hh B hB (A x), hh A hA (B x), covOf_apply, hΨi,
    ← directional_commutator (cov_smooth_dir hι hC) hA hB x, inner_sub_left]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

end OMA.P314701

/-! Pointwise linear algebra: from the Gauss formula to `Ric ≥ 0` and `scal ≥ 2 / R b₀ ^ 2`. -/
namespace OMA.P314701

open scoped BigOperators

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  {β : Type*} [Fintype β]

omit [FiniteDimensional ℝ G] in
/-- one block of the Gauss formula is `≥ 0`: Cauchy-Schwarz for `P x`, `P y` -/
theorem ric_term (P : G →L[ℝ] G) (hsym : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hidem : ∀ x, P (P x) = P x) (x y : G) :
    0 ≤ inner ℝ x (P x) * inner ℝ y (P y) - inner ℝ x (P y) * inner ℝ y (P x) := by
  have h : ∀ x y, inner ℝ x (P y) = inner ℝ (P x) (P y) := fun x y => by rw [hsym, hidem]
  rw [h x x, h y y, h x y, h y x, real_inner_comm (P x) (P y)]
  exact sub_nonneg.2 (real_inner_mul_inner_self_le (P x) (P y))

/-- `(tr K)² - ∑ K² = 2` for the Gram matrix `K = 1 - q qᵀ / r`, `|q|² = r`, in dimension 3 -/
theorem ric_alg {n : ℕ} (x : Fin n → Fin 3 → ℝ) (q : Fin 3 → ℝ) (r : ℝ) (hr : 0 < r)
    (hq : ∑ a, q a * q a = r)
    (hK : ∀ a a', ∑ i, x i a * x i a' = (if a = a' then (1 : ℝ) else 0) - r⁻¹ * (q a * q a')) :
    ∑ j, ∑ i, ((∑ a, x j a * x j a) * (∑ a, x i a * x i a) -
      (∑ a, x j a * x i a) * (∑ a, x i a * x j a)) = 2 := by
  have h1 : r⁻¹ * (q 0 * q 0 + q 1 * q 1 + q 2 * q 2) = 1 := by
    rw [← Fin.sum_univ_three (fun a => q a * q a), hq, inv_mul_cancel₀ hr.ne']
  calc _ = ∑ a, ∑ a', ((∑ i, x i a * x i a) * (∑ i, x i a' * x i a') -
        (∑ i, x i a * x i a') * (∑ i, x i a * x i a')) := by
        simp only [Fin.sum_univ_three, Finset.sum_mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = 2 := by
        simp only [hK, Fin.sum_univ_three]
        norm_num [Fin.ext_iff]
        linear_combination (-4) * h1

/-- `Ric(v, v) ≥ 0`, termwise by Cauchy-Schwarz -/
theorem ric_nonneg {n : ℕ} (J : T →ₗ[ℝ] G) (π : β → G →L[ℝ] G) (R : β → ℝ)
    (hsym : ∀ b x y, inner ℝ (π b x) y = inner ℝ x (π b y)) (hidem : ∀ b x, π b (π b x) = π b x)
    (e : Fin n → T) (v : T) :
    0 ≤ ∑ i, ∑ b, (R b ^ 2)⁻¹ *
      (inner ℝ (J v) (π b (J v)) * inner ℝ (J (e i)) (π b (J (e i))) -
        inner ℝ (J v) (π b (J (e i))) * inner ℝ (J (e i)) (π b (J v))) :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (by positivity) (ric_term (π b) (hsym b) (hidem b) _ _)

/-- `scal ≥ 2 / R b₀ ^ 2`: the blocks other than `b₀` contribute `≥ 0`, the block `b₀` (a round
2-sphere of radius `R b₀` in the span of `ε`) contributes exactly `2 / R b₀ ^ 2` -/
theorem scal_ge {n : ℕ} (hn : Module.finrank ℝ T = n) (J : T →ₗ[ℝ] G)
    (hJ : ∀ v w, inner ℝ v w = inner ℝ (J v) (J w))
    (π : β → G →L[ℝ] G) (R : β → ℝ) (hR : ∀ b, 0 < R b)
    (hsym : ∀ b x y, inner ℝ (π b x) y = inner ℝ x (π b y)) (hidem : ∀ b x, π b (π b x) = π b x)
    (p : G) (hsph : ∀ b, inner ℝ p (π b p) = R b ^ 2)
    (Ψ : G → T) (hΨ : ∀ c : G, J (Ψ c) = c - ∑ b, ((R b ^ 2)⁻¹ * inner ℝ c (π b p)) • π b p)
    (hperp : ∀ v b, inner ℝ (J v) (π b p) = 0)
    (b₀ : β) (ε : Fin 3 → G) (hε : Orthonormal ℝ ε)
    (hε₀ : ∀ c, π b₀ c = ∑ a, inner ℝ (ε a) c • ε a) (hε' : ∀ b, b ≠ b₀ → ∀ a, π b (ε a) = 0)
    (e : Fin n → T) (he : ∀ i j, inner ℝ (e i) (e j) = if i = j then (1 : ℝ) else 0) :
    2 / R b₀ ^ 2 ≤ ∑ j, ∑ i, ∑ b, (R b ^ 2)⁻¹ *
      (inner ℝ (J (e j)) (π b (J (e j))) * inner ℝ (J (e i)) (π b (J (e i))) -
        inner ℝ (J (e j)) (π b (J (e i))) * inner ℝ (J (e i)) (π b (J (e j)))) := by
  classical
  -- `π b₀` in the frame `ε`
  have hin : ∀ c d, inner ℝ c (π b₀ d) = ∑ a, inner ℝ (ε a) c * inner ℝ (ε a) d := fun c d => by
    rw [hε₀, inner_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [real_inner_smul_right, real_inner_comm (ε a) c, mul_comm]
  -- `J ∘ Ψ` is the projection onto the image of `J`
  have hJΨ : ∀ c v, inner ℝ (J (Ψ c)) (J v) = inner ℝ c (J v) := fun c v => by
    rw [hΨ, inner_sub_left, sum_inner, Finset.sum_eq_zero, sub_zero]
    intro b _
    rw [real_inner_smul_left, real_inner_comm (J v), hperp, mul_zero]
  have hon : Orthonormal ℝ e := orthonormal_iff_ite.2 he
  let B : OrthonormalBasis (Fin n) ℝ T := OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hn])).ge
  have hB : ∀ i, B i = e i := fun i => by simp [B]
  -- `ε a` against `π b p`
  have hεp : ∀ a, inner ℝ (ε a) (π b₀ p) = inner ℝ (ε a) p := fun a => by
    rw [hin, Finset.sum_eq_single a]
    · rw [real_inner_self_eq_norm_sq, hε.1 a]; ring
    · intro a' _ h; rw [hε.2 h, zero_mul]
    · simp
  have hεp' : ∀ b, b ≠ b₀ → ∀ a, inner ℝ (ε a) (π b p) = 0 := fun b hb a => by
    rw [← hsym, hε' b hb, inner_zero_left]
  have hK : ∀ a a', ∑ i, inner ℝ (ε a) (J (e i)) * inner ℝ (ε a') (J (e i)) =
      (if a = a' then (1 : ℝ) else 0) -
        (R b₀ ^ 2)⁻¹ * (inner ℝ (ε a) p * inner ℝ (ε a') p) := fun a a' => by
    calc _ = ∑ i, inner ℝ (Ψ (ε a)) (B i) * inner ℝ (B i) (Ψ (ε a')) :=
          Finset.sum_congr rfl fun i _ => by
            rw [hB, hJ, hJΨ, real_inner_comm (Ψ (ε a')) (e i), hJ, hJΨ]
      _ = inner ℝ (ε a) (J (Ψ (ε a'))) := by rw [B.sum_inner_mul_inner, hJ, hJΨ]
      _ = _ := by
        rw [hΨ, inner_sub_right, inner_sum, orthonormal_iff_ite.1 hε, Finset.sum_eq_single b₀]
        · rw [real_inner_smul_right, hεp, hεp]; ring
        · intro b _ hb; rw [real_inner_smul_right, hεp' b hb a, mul_zero]
        · simp
  have key := ric_alg (fun i a => inner ℝ (ε a) (J (e i))) (fun a => inner ℝ (ε a) p) (R b₀ ^ 2)
    (pow_pos (hR b₀) 2) (by rw [← hin, hsph]) hK
  calc 2 / R b₀ ^ 2 = ∑ j, ∑ i, (R b₀ ^ 2)⁻¹ *
      (inner ℝ (J (e j)) (π b₀ (J (e j))) * inner ℝ (J (e i)) (π b₀ (J (e i))) -
        inner ℝ (J (e j)) (π b₀ (J (e i))) * inner ℝ (J (e i)) (π b₀ (J (e j)))) := by
        simp only [hin, ← Finset.mul_sum]
        rw [key, div_eq_inv_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (f := fun b => (R b ^ 2)⁻¹ *
          (inner ℝ (J (e j)) (π b (J (e j))) * inner ℝ (J (e i)) (π b (J (e i))) -
            inner ℝ (J (e j)) (π b (J (e i))) * inner ℝ (J (e i)) (π b (J (e j)))))
          (fun b _ => mul_nonneg (by positivity) (ric_term (π b) (hsym b) (hidem b) _ _))
          (Finset.mem_univ b₀)

end OMA.P314701

/-! The volume measure of `S²(rad) × (ℝ/len)^(k+1)`; uses `ch` only through `ch_coe`, `ch_source`,
`mem_ch_target` (and `isOpen_U`). -/
namespace OMA.P314701

open MeasureTheory Bundle Set Filter Topology
open scoped Manifold ContDiff Bundle ENNReal

variable {k : ℕ}

lemma vol_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} (hf : MeasurePreserving f μ ν)
    {g : B → ℝ≥0∞} (hg : Measurable g) :
    MeasurePreserving f (μ.withDensity (g ∘ f)) (ν.withDensity g) := by
  refine ⟨hf.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs, ← hf.map_eq, setLIntegral_map hs hg hf.measurable]
  rfl

lemma vol_split : MeasurePreserving (fun w : E k => (X k w, fun j : Fin k => w (Fin.natAdd 3 j)))
    volume (volume.prod volume) :=
  ((PiLp.volume_preserving_toLp (Fin 3)).prod (MeasurePreserving.id volume)).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 3 ⊕ Fin k => ℝ)).comp
      ((volume_measurePreserving_piCongrLeft (fun _ : Fin (3 + k) => ℝ) finSumFinEquiv).symm.comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (3 + k)))))

lemma vol_cons {S : Type*} [MeasurableSpace S] (τ : Measure S) [SFinite τ] :
    MeasurePreserving
      (fun z : (S × ℝ) × (Fin k → ℝ) => (z.1.1, (Fin.cons z.1.2 z.2 : Fin (k + 1) → ℝ)))
      ((τ.prod volume).prod volume) (τ.prod volume) := by
  have h := ((MeasurePreserving.id τ).prod
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm).comp
      (measurePreserving_prodAssoc τ (volume : Measure ℝ) (volume : Measure (Fin k → ℝ)))
  convert h using 2 with z
  exact Prod.ext rfl (Fin.insertNth_zero' z.1.2 z.2).symm

lemma vol_torus (a : Fin (k + 1) → ℝ) :
    MeasurePreserving (fun (s : Fin (k + 1) → ℝ) j => ((s j : ℝ) : AddCircle (len k)))
      (volume.restrict (univ.pi fun j => Ioo (a j) (a j + len k))) volume := by
  rw [volume_pi, Measure.restrict_pi_pi]
  refine measurePreserving_pi _ _ fun j => ?_
  rw [restrict_Ioo_eq_restrict_Ioc]
  exact AddCircle.measurePreserving_mk _ _

/-- radial projection in `ℝ³` -/
noncomputable def volDir (x : V) : Metric.sphere (0 : V) 1 :=
  if h : x = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖x‖⁻¹ • x, by simp [norm_smul, h]⟩

lemma vol_dirn (w : E k) : dirn w = volDir (X k w) := rfl

lemma vol_measurable_dir : Measurable volDir := by
  have h : Measurable fun x : V => if x = 0 then EuclideanSpace.single 0 1 else ‖x‖⁻¹ • x :=
    Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)
  have e (x : V) : (volDir x : V) = if x = 0 then EuclideanSpace.single 0 1 else ‖x‖⁻¹ • x := by
    unfold volDir
    split_ifs <;> rfl
  refine (MeasurableEmbedding.subtype_coe
    Metric.isClosed_sphere.measurableSet).measurable_comp_iff.1 ?_
  rwa [show Subtype.val ∘ volDir = _ from funext e]

/-- `r³ t⁻³ · t² dt` becomes `r² ds` for `s = r log t` -/
lemma vol_radial {r : ℝ} (hr : 0 < r) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ t : Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3 * ((t : ℝ) ^ 3)⁻¹) * H (r * Real.log t)
      ∂(Measure.volumeIoiPow 2) = ENNReal.ofReal (r ^ 2) * ∫⁻ s, H s := by
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have h := lintegral_subtype_comap (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))
    (fun t => ENNReal.ofReal (t ^ 2) *
      (ENNReal.ofReal (r ^ 3 * (t ^ 3)⁻¹) * H (r * Real.log t)))
  refine h.trans ?_
  have hi : Ioi (0 : ℝ) = (fun s => Real.exp (s / r)) '' univ := by
    ext t
    simp only [mem_Ioi, image_univ, mem_range]
    exact ⟨fun ht => ⟨r * Real.log t, by rw [mul_div_cancel_left₀ _ hr.ne', Real.exp_log ht]⟩,
      fun ⟨s, hs⟩ => hs ▸ Real.exp_pos _⟩
  rw [hi, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (f' := fun s => Real.exp (s / r) * (1 / r))
    (fun s _ => ((hasDerivAt_id' s).div_const r).exp.hasDerivWithinAt)
    (fun s _ t _ h => by simpa [hr.ne'] using h), Measure.restrict_univ,
    ← lintegral_const_mul _ hH]
  refine lintegral_congr fun s => ?_
  have he := Real.exp_pos (s / r)
  rw [Real.log_exp, mul_div_cancel₀ _ hr.ne', ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    abs_of_pos (by positivity)]
  congr 2
  field_simp

lemma vol_polar {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (fun x : V => (volDir x, r * Real.log ‖x‖))
      (((volume : Measure V).restrict {0}ᶜ).withDensity
        fun x => ENNReal.ofReal (r ^ 3 * (‖x‖ ^ 3)⁻¹))
      ((ENNReal.ofReal (r ^ 2) • (volume : Measure V).toSphere).prod volume) := by
  have hm : Measurable (fun x : V => (volDir x, r * Real.log ‖x‖)) :=
    vol_measurable_dir.prodMk (by fun_prop)
  refine ⟨hm, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  have hP := (volume : Measure V).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hP
  rw [lintegral_map hF hm, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (g := fun x => F (volDir x, r * Real.log ‖x‖)) (hF.comp hm),
    ← lintegral_subtype_comap (measurableSet_singleton _).compl]
  have h1 := hP.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
    (fun z : Metric.sphere (0 : V) 1 × Ioi (0 : ℝ) =>
      ENNReal.ofReal (r ^ 3 * ((z.2 : ℝ) ^ 3)⁻¹) * F (z.1, r * Real.log z.2))
  refine Eq.trans (lintegral_congr fun x => ?_) (h1.trans ?_)
  · have hx : (x : V) ≠ 0 := x.2
    have : volDir x = (homeomorphUnitSphereProd V x).1 := by
      apply Subtype.ext
      simp [volDir, hx]
    simp [this]
  · have h2 : Measurable fun z : Metric.sphere (0 : V) 1 × Ioi (0 : ℝ) =>
        ENNReal.ofReal (r ^ 3 * ((z.2 : ℝ) ^ 3)⁻¹) * F (z.1, r * Real.log z.2) := by
      fun_prop
    rw [lintegral_prod _ h2.aemeasurable, lintegral_prod _ hF.aemeasurable, lintegral_smul_measure,
      smul_eq_mul, ← lintegral_const_mul _ (hF.lintegral_prod_right')]
    exact lintegral_congr fun u => vol_radial hr (hF.comp measurable_prodMk_left)

/-- `w ↦ (dirn w, sig w)` carries the weighted volume of `U k` to the product measure -/
lemma vol_local : MeasurePreserving (fun w : E k => (dirn w, sig w))
    ((volume.restrict (U k)).withDensity fun w => ENNReal.ofReal (rad k ^ 3 * (‖X k w‖ ^ 3)⁻¹))
    ((ENNReal.ofReal (rad k ^ 2) • (volume : Measure V).toSphere).prod volume) := by
  have hg : Measurable fun x : V => ENNReal.ofReal (rad k ^ 3 * (‖x‖ ^ 3)⁻¹) := by fun_prop
  have h1 := (vol_split (k := k)).restrict_preimage
    ((measurableSet_singleton (0 : V)).compl.prod (MeasurableSet.univ (α := Fin k → ℝ)))
  rw [← Measure.prod_restrict, Measure.restrict_univ] at h1
  have h2 := vol_density h1 (g := fun z => ENNReal.ofReal (rad k ^ 3 * (‖z.1‖ ^ 3)⁻¹))
    (hg.comp measurable_fst)
  rw [← prod_withDensity_left hg] at h2
  have h3 := (vol_cons _).comp (((vol_polar (rad_pos k)).prod (MeasurePreserving.id volume)).comp h2)
  have hU : (fun w : E k => (X k w, fun j : Fin k => w (Fin.natAdd 3 j))) ⁻¹'
      ({0}ᶜ ×ˢ univ) = U k := by
    ext w; simp [U]
  rw [hU] at h3
  exact h3

/-- the covering map preserves the measure on the source of each chart -/
lemma vol_pr (p : Mfd k) : MeasurePreserving (pr : E k → Mfd k)
    ((volume.withDensity fun w => ENNReal.ofReal (rad k ^ 3 * (‖X k w‖ ^ 3)⁻¹)).restrict
      (ch p).source)
    ((ENNReal.ofReal (rad k ^ 2) • (volume : Measure V).toSphere).prod volume) := by
  obtain ⟨a, ha⟩ := ch_source p
  have h1 := (vol_local (k := k)).restrict_preimage (MeasurableSet.univ.prod
    (MeasurableSet.univ_pi fun j => measurableSet_Ioo (a := a j) (b := a j + len k)))
  rw [← Measure.prod_restrict, Measure.restrict_univ, ← restrict_withDensity isOpen_U.measurableSet,
    Measure.restrict_restrict (vol_local.measurable (MeasurableSet.univ.prod
      (MeasurableSet.univ_pi fun j => measurableSet_Ioo)))] at h1
  have h2 := ((MeasurePreserving.id _).prod (vol_torus a)).comp h1
  have hs : (fun w : E k => (dirn w, sig w)) ⁻¹'
      (univ ×ˢ univ.pi fun j => Ioo (a j) (a j + len k)) ∩ U k = (ch p).source := by
    rw [ha, inter_comm]
    ext w; simp
  rw [hs] at h2
  exact h2

lemma vol_total : (((ENNReal.ofReal (rad k ^ 2) • (volume : Measure V).toSphere).prod
    (volume : Measure (Fin (k + 1) → AddCircle (len k)))) univ).toReal =
      4 * Real.pi * rad k ^ 2 * len k ^ (k + 1) := by
  have hl := len_pos k
  rw [← univ_prod_univ, Measure.prod_prod, Measure.smul_apply, Measure.toSphere_apply_univ,
    EuclideanSpace.volume_ball_fin_three, finrank_euclideanSpace_fin, volume_pi, Measure.pi_univ]
  simp only [AddCircle.measure_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal hl.le, ENNReal.toReal_ofReal (sq_nonneg (rad k)),
    ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity), ENNReal.toReal_natCast]
  push_cast
  ring

theorem exists_volume (k : ℕ) : ∃ μ : Measure (Mfd k),
    (∀ (p : Mfd k) (s : Set (Mfd k)), MeasurableSet s → s ⊆ (ch p).target →
      μ s = ∫⁻ y in (ch p).symm '' s, ENNReal.ofReal (rad k ^ 3 * (‖X k y‖ ^ 3)⁻¹)) ∧
    (μ univ).toReal = 4 * Real.pi * rad k ^ 2 * len k ^ (k + 1) := by
  refine ⟨((ENNReal.ofReal (rad k ^ 2) • (volume : Measure V).toSphere).prod volume :
    Measure (Metric.sphere (0 : V) 1 × (Fin (k + 1) → AddCircle (len k)))),
    fun p s hs hsub => ?_, vol_total⟩
  have h := vol_pr p
  rw [(ch p).symm_image_eq_source_inter_preimage hsub, ch_coe, ← withDensity_apply _
    ((ch p).open_source.measurableSet.inter (h.measurable hs)), inter_comm,
    ← Measure.restrict_apply (h.measurable hs)]
  exact (h.measure_preimage hs.nullMeasurableSet).symm

end OMA.P314701

/-! Any two points are joined by a curve of speed `≤ π`, lifted to `U k`. -/
namespace OMA.P314701

open Set Filter Topology
open scoped ContDiff

variable {k : ℕ}

lemma path_norm {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) (a b : ℝ) :
    ‖a • u + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, hu, hv, inner_smul_left, inner_smul_right, huv]
  simp

lemma path_perp (u : V) : ∃ v : V, ‖v‖ = 1 ∧ inner ℝ u v = 0 := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (ℝ ∙ u)ᗮ) (by
    intro h
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    have h2 : Module.finrank ℝ V = 3 := finrank_euclideanSpace_fin
    have h3 := finrank_span_le_card (R := ℝ) ({u} : Set V)
    rw [Set.toFinset_singleton, Finset.card_singleton] at h3
    rw [h, finrank_bot] at h1
    omega)
  refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv0], ?_⟩
  rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv, mul_zero]

lemma path_circle {u u' : V} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) :
    ∃ (α : ℝ) (v : V), 0 ≤ α ∧ α ≤ Real.pi ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
      Real.cos α • u + Real.sin α • v = u' := by
  have hc := abs_le.mp (abs_real_inner_le_norm u u')
  rw [hu, hu', one_mul] at hc
  set c : ℝ := inner ℝ u u' with hcdef
  have hw : ‖u' - c • u‖ ^ 2 = 1 - c ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hu, hu', inner_smul_right, real_inner_comm, ← hcdef,
      mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hs : Real.sin (Real.arccos c) = ‖u' - c • u‖ := by
    rw [Real.sin_arccos, ← hw, Real.sqrt_sq (norm_nonneg _)]
  have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos hc.1 hc.2
  by_cases h : u' - c • u = 0
  · obtain ⟨v, hv, huv⟩ := path_perp u
    refine ⟨Real.arccos c, v, Real.arccos_nonneg _, Real.arccos_le_pi _, hv, huv, ?_⟩
    rw [hs, hcos, h, norm_zero, zero_smul, add_zero, ← sub_eq_zero, ← neg_eq_zero, neg_sub, h]
  · refine ⟨Real.arccos c, ‖u' - c • u‖⁻¹ • (u' - c • u), Real.arccos_nonneg _,
      Real.arccos_le_pi _, by simp [norm_smul, h], ?_, ?_⟩
    · rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu,
        ← hcdef]
      ring
    · rw [hs, hcos, smul_inv_smul₀ (norm_ne_zero_iff.mpr h), add_sub_cancel]

lemma path_lift {L : ℝ} (hL : 0 < L) (θ θ' : AddCircle L) :
    ∃ s δ : ℝ, (s : AddCircle L) = θ ∧ ((s + δ : ℝ) : AddCircle L) = θ' ∧ δ ^ 2 ≤ (L / 2) ^ 2 := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (θ' - (s : AddCircle L))
  have hm := toIocMod_mem_Ioc hL (-(L / 2)) d
  refine ⟨s, toIocMod hL (-(L / 2)) d, rfl, ?_, sq_le_sq' hm.1.le (by linarith [hm.2])⟩
  have h : ((toIocMod hL (-(L / 2)) d : ℝ) : AddCircle L) = (d : AddCircle L) := by
    rw [toIocMod, AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
  rw [AddCircle.coe_add, h]
  exact (congrArg _ hd).trans (add_sub_cancel _ _)

lemma path_X_lift (u : Metric.sphere (0 : V) 1) (s : Fin (k + 1) → ℝ) :
    X k (lift u s) = Real.exp (s 0 / rad k) • (u : V) := by
  ext i
  simp [lift]

lemma path_lift_natAdd (u : Metric.sphere (0 : V) 1) (s : Fin (k + 1) → ℝ) (j : Fin k) :
    lift u s (Fin.natAdd 3 j) = s j.succ := by
  simp [lift]

lemma path_norm_X_lift (u : Metric.sphere (0 : V) 1) (s : Fin (k + 1) → ℝ) :
    ‖X k (lift u s)‖ = Real.exp (s 0 / rad k) := by
  rw [path_X_lift, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, Real.abs_exp]

lemma path_lift_mem (u : Metric.sphere (0 : V) 1) (s : Fin (k + 1) → ℝ) : lift u s ∈ U k :=
  norm_ne_zero_iff.mp (by rw [path_norm_X_lift]; positivity)

lemma path_pr_lift (u : Metric.sphere (0 : V) 1) (s : Fin (k + 1) → ℝ) :
    pr (lift u s) = (u, fun j => ((s j : ℝ) : AddCircle (len k))) := by
  refine Prod.ext (Subtype.ext ?_) (funext fun j =>
    congrArg (fun r : ℝ => (r : AddCircle (len k))) (?_ : sig (lift u s) j = s j))
  · change (dirn (lift u s) : V) = u
    rw [dirn_coe (path_lift_mem u s), path_norm_X_lift, path_X_lift,
      inv_smul_smul₀ (Real.exp_pos _).ne']
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [sig, Fin.cons_zero]
      rw [path_norm_X_lift, Real.log_exp, mul_div_cancel₀ _ (rad_pos k).ne']
    · simp only [sig, Fin.cons_succ]
      exact path_lift_natAdd u s j

/-- Lift `p = (u, θ)`, `q = (u', θ')`: write `θ j = s j`, `θ' j = s j + δ j` with `|δ j| ≤ len / 2`, and
`u' = cos α • u + sin α • v` with `0 ≤ α ≤ π`, `v ⟂ u` a unit vector. The curve is
`γ t = lift (cos (α t) • u + sin (α t) • v) (s + t δ)`; the left side below is constant, equal to
`rad² α² + ∑ j, δ j ^ 2 ≤ π² (rad² + (k+1) rho²) = π²` (`rad_rho`). -/
theorem exists_path (p q : Mfd k) : ∃ γ : ℝ → E k, (∀ t, γ t ∈ U k) ∧ ContDiff ℝ ∞ γ ∧
    pr (γ 0) = p ∧ pr (γ 1) = q ∧
    ∀ t, rad k ^ 2 * (‖X k (γ t)‖ ^ 2)⁻¹ * ‖X k (deriv γ t)‖ ^ 2 +
      ∑ j : Fin k, (deriv γ t (Fin.natAdd 3 j)) ^ 2 ≤ Real.pi ^ 2 := by
  obtain ⟨u, θ⟩ := p
  obtain ⟨u', θ'⟩ := q
  have hu : ‖(u : V)‖ = 1 := norm_eq_of_mem_sphere u
  obtain ⟨α, v, hα, hαπ, hv, huv, hu'⟩ := path_circle hu (norm_eq_of_mem_sphere u')
  choose s δ hs hδ hle using fun j => path_lift (len_pos k) (θ j) (θ' j)
  have hc (t : ℝ) : Real.cos (α * t) • (u : V) + Real.sin (α * t) • v ∈ Metric.sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, path_norm hu hv huv,
      one_pow, Real.cos_sq_add_sin_sq]
  set γ : ℝ → E k := fun t => lift ⟨_, hc t⟩ (fun j => s j + t * δ j) with hγ
  have hsm : ContDiff ℝ ∞ γ := by
    refine contDiff_euclidean.mpr fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [hγ, lift, Fin.append_left, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fun_prop
    · simp only [hγ, path_lift_natAdd]
      fun_prop
  refine ⟨γ, fun t => path_lift_mem _ _, hsm, ?_, ?_, fun t => ?_⟩
  · refine (path_pr_lift _ _).trans (Prod.ext (Subtype.ext ?_) (funext fun j => ?_))
    · simp
    · simpa using hs j
  · refine (path_pr_lift _ _).trans (Prod.ext (Subtype.ext ?_) (funext fun j => ?_))
    · simpa using hu'
    · simpa using hδ j
  have hd : HasDerivAt γ (deriv γ t) t := (hsm.differentiable (by simp) t).hasDerivAt
  have hr := rad_pos k
  -- the torus coordinates
  have h2 (j : Fin k) : deriv γ t (Fin.natAdd 3 j) = δ j.succ := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd 3 j)).hasFDerivAt.comp_hasDerivAt t hd
    refine h.unique (HasDerivAt.congr_of_eventuallyEq (f := fun t => s j.succ + t * δ j.succ) ?_
      (Eventually.of_forall fun t => path_lift_natAdd ⟨_, hc t⟩ (fun j => s j + t * δ j) j))
    simpa using ((hasDerivAt_id t).mul_const (δ j.succ)).const_add (s j.succ)
  -- the sphere coordinates
  set e := Real.exp ((s 0 + t * δ 0) / rad k) with he
  have h1 : X k (deriv γ t) =
      (e * (δ 0 / rad k * Real.cos (α * t) - α * Real.sin (α * t))) • (u : V) +
      (e * (δ 0 / rad k * Real.sin (α * t) + α * Real.cos (α * t))) • v := by
    have h := (X k).hasFDerivAt.comp_hasDerivAt t hd
    refine h.unique (HasDerivAt.congr_of_eventuallyEq
      (f := fun t => Real.exp ((s 0 + t * δ 0) / rad k) •
        (Real.cos (α * t) • (u : V) + Real.sin (α * t) • v)) ?_
      (Eventually.of_forall fun t => path_X_lift _ _))
    have ha : HasDerivAt (fun t : ℝ => α * t) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have hb : HasDerivAt (fun t : ℝ => (s 0 + t * δ 0) / rad k) (δ 0 / rad k) t := by
      simpa using (((hasDerivAt_id t).mul_const (δ 0)).const_add (s 0)).div_const (rad k)
    refine (hb.exp.smul ((ha.cos.smul_const (u : V)).add (ha.sin.smul_const v))).congr_deriv ?_
    simp only [Pi.add_apply, ← he]
    module
  have h3 : ‖X k (γ t)‖ = e := path_norm_X_lift _ _
  have h4 := rad_rho k
  have h5 : ∑ j, δ j ^ 2 ≤ (k + 1) * (len k / 2) ^ 2 := by
    refine (Finset.sum_le_sum fun j _ => hle j).trans ?_
    simp
  rw [Fin.sum_univ_succ] at h5
  have h6 : (len k / 2) ^ 2 = Real.pi ^ 2 * rho k ^ 2 := by unfold len; ring
  have h7 : α ^ 2 ≤ Real.pi ^ 2 := by gcongr
  have he0 : e ≠ 0 := (Real.exp_pos _).ne'
  have h8 : rad k ^ 2 * (e ^ 2)⁻¹ * ((e * (δ 0 / rad k * Real.cos (α * t) - α * Real.sin (α * t))) ^ 2 +
      (e * (δ 0 / rad k * Real.sin (α * t) + α * Real.cos (α * t))) ^ 2) =
      δ 0 ^ 2 + rad k ^ 2 * α ^ 2 := by
    have := Real.cos_sq_add_sin_sq (α * t)
    field_simp
    linear_combination (δ 0 ^ 2 + rad k ^ 2 * α ^ 2) * this
  rw [h3, h1, path_norm hu hv huv, h8, Finset.sum_congr rfl fun j _ => by rw [h2 j]]
  rw [h6] at h5
  nlinarith [mul_le_mul_of_nonneg_left h7 (sq_nonneg (rad k))]

end OMA.P314701

/-! The volume of the example exceeds the volume of the unit sphere, in every dimension `3 + k`. -/
namespace OMA.P314701

open Real OMA.S_mo_314701

/-- square of the volume of the example -/
noncomputable def numT (k : ℕ) : ℝ :=
  16 * π ^ 2 * (2 / ((3 + k) * (2 + k))) ^ 2 * (4 * π ^ 2 * ((4 + k) / ((3 + k) * (2 + k)))) ^ (k + 1)

lemma num_sq (k : ℕ) : (4 * π * rad k ^ 2 * len k ^ (k + 1)) ^ 2 = numT k := by
  have h : 4 * π ^ 2 * ((4 + k) / ((3 + k) * (2 + k))) = len k ^ 2 := by
    unfold len; rw [mul_pow, mul_pow, rho_sq]; ring
  unfold numT; rw [← rad_sq, h]; ring

lemma num_sphere_pos (n : ℕ) : 0 < unitSphereVolume n := by
  unfold unitSphereVolume
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / 2 by positivity)
  positivity

lemma num_sphere_step (k : ℕ) :
    unitSphereVolume (3 + (k + 2)) = unitSphereVolume (3 + k) * (2 * π / (k + 4)) := by
  unfold unitSphereVolume
  have h : (((3 + (k + 2) : ℕ) : ℝ) + 1) / 2 = (((3 + k : ℕ) : ℝ) + 1) / 2 + 1 := by
    push_cast; ring
  have h0 : (0 : ℝ) < (((3 + k : ℕ) : ℝ) + 1) / 2 := by positivity
  rw [h, Real.rpow_add_one pi_pos.ne', Real.Gamma_add_one h0.ne']
  have := (Real.Gamma_pos_of_pos h0).ne'
  have h1 : (((3 + k : ℕ) : ℝ) + 1) / 2 = (k + 4) / 2 := by push_cast; ring
  rw [h1] at this ⊢
  have : (k : ℝ) + 4 ≠ 0 := by positivity
  field_simp

lemma num_step (k : ℕ) (hk : 1 ≤ k) : numT k * (2 * π / (k + 4)) ^ 2 ≤ numT (k + 2) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hπ := pi_gt_d4
  have hπ0 := pi_pos
  set q : ℝ := (4 + k) / ((3 + k) * (2 + k)) with hq
  set q' : ℝ := (6 + k) / ((5 + k) * (4 + k)) with hq'
  have hq0 : 0 < q := by positivity
  have hq'0 : 0 < q' := by positivity
  -- the ratio of the circle lengths
  have hc : q ^ (k + 1) ≤ exp 1 ^ 2 * q' ^ (k + 1) := by
    set y : ℝ := (2 * k ^ 2 + 20 * k + 44) / ((6 + k) * (3 + k) * (2 + k)) with hy
    have h1 : q = (y + 1) * q' := by
      rw [hq, hq', hy]; field_simp; ring
    have h2 : (y + 1) ^ (k + 1) ≤ exp 1 ^ 2 := by
      calc (y + 1) ^ (k + 1) ≤ exp y ^ (k + 1) :=
            pow_le_pow_left₀ (by positivity) (add_one_le_exp y) _
        _ = exp (y * (k + 1)) := by rw [← exp_nat_mul]; push_cast; ring_nf
        _ ≤ exp 2 := by
            apply exp_le_exp.mpr
            rw [hy, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith
        _ = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
    rw [h1, mul_pow]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have he : exp 1 * (5 + k) ≤ 2 * π * ((3 + k) * (2 + k) * q') := by
    have he1 := exp_one_lt_d9
    have : exp 1 * (5 + k) * ((5 + k) * (4 + k)) ≤ 2 * π * ((3 + k) * (2 + k) * (6 + k)) := by
      have h3 : exp 1 * (5 + k) * ((5 + k) * (4 + k)) ≤ 2.7183 * ((5 + k) * ((5 + k) * (4 + k))) := by
        have : 0 ≤ ((5 : ℝ) + k) * ((5 + k) * (4 + k)) := by positivity
        nlinarith
      have h4 : 6.283 * ((3 + k) * (2 + k) * (6 + k)) ≤ 2 * π * ((3 + (k : ℝ)) * (2 + k) * (6 + k)) := by
        have : 0 ≤ ((3 : ℝ) + k) * (2 + k) * (6 + k) := by positivity
        nlinarith
      have h5 : 2.7183 * ((5 + k) * ((5 + k) * (4 + k))) ≤ 6.283 * ((3 + (k : ℝ)) * (2 + k) * (6 + k)) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hk'), pow_pos (zero_lt_one.trans_le hk') 3]
      linarith
    rw [hq', show 2 * π * ((3 + k) * (2 + k) * ((6 + k) / ((5 + k) * (4 + k)))) =
      2 * π * ((3 + k) * (2 + k) * (6 + k)) / ((5 + (k : ℝ)) * (4 + k)) by ring, le_div_iff₀ (by positivity)]
    exact this
  have he2 : exp 1 ^ 2 * (5 + k) ^ 2 ≤ 4 * π ^ 2 * ((3 + k) * (2 + k)) ^ 2 * q' ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) he 2
    nlinarith [this]
  have hcast : numT (k + 2) = 16 * π ^ 2 * (2 / ((5 + k) * (4 + k))) ^ 2 * (4 * π ^ 2 * q') ^ (k + 3) := by
    unfold numT; rw [hq']; push_cast; ring_nf
  have hT : numT k = 16 * π ^ 2 * (2 / ((3 + k) * (2 + k))) ^ 2 * (4 * π ^ 2 * q) ^ (k + 1) := rfl
  have key : q ^ (k + 1) * (5 + k) ^ 2 ≤ 4 * π ^ 2 * ((3 + k) * (2 + k)) ^ 2 * q' ^ 2 * q' ^ (k + 1) := by
    calc q ^ (k + 1) * (5 + k) ^ 2 ≤ (exp 1 ^ 2 * q' ^ (k + 1)) * (5 + k) ^ 2 :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (exp 1 ^ 2 * (5 + k) ^ 2) * q' ^ (k + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he2 (by positivity)
  rw [hcast, hT]
  have e1 : 16 * π ^ 2 * (2 / ((3 + k) * (2 + k))) ^ 2 * (4 * π ^ 2 * q) ^ (k + 1) * (2 * π / (k + 4)) ^ 2 =
      (16 * π ^ 2 * 4 * (4 * π ^ 2) ^ (k + 1) * (4 * π ^ 2) /
        (((3 + k) * (2 + k)) ^ 2 * (4 + k) ^ 2 * (5 + k) ^ 2)) * (q ^ (k + 1) * (5 + k) ^ 2) := by
    rw [mul_pow (4 * π ^ 2) q]; field_simp; ring
  have e2 : 16 * π ^ 2 * (2 / ((5 + k) * (4 + k))) ^ 2 * (4 * π ^ 2 * q') ^ (k + 3) =
      (16 * π ^ 2 * 4 * (4 * π ^ 2) ^ (k + 1) * (4 * π ^ 2) /
        (((3 + k) * (2 + k)) ^ 2 * (4 + k) ^ 2 * (5 + k) ^ 2)) *
        (4 * π ^ 2 * ((3 + k) * (2 + k)) ^ 2 * q' ^ 2 * q' ^ (k + 1)) := by
    rw [mul_pow (4 * π ^ 2) q', show k + 3 = (k + 1) + 2 by ring, pow_add, pow_add q']; field_simp
    norm_num
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left key (by positivity)

lemma num_base0 : unitSphereVolume (3 + 0) ^ 2 < numT 0 := by
  have h : unitSphereVolume (3 + 0) = 2 * π ^ 2 := by
    unfold unitSphereVolume
    norm_num [Real.Gamma_two]
  rw [h]; unfold numT
  have := pi_pos
  have h4 : 0 < π ^ 4 := by positivity
  norm_num
  nlinarith

lemma num_base1 : unitSphereVolume (3 + 1) ^ 2 < numT 1 := by
  have h : unitSphereVolume (3 + 1) = 8 / 3 * π ^ 2 := by
    unfold unitSphereVolume
    have e : (((3 + 1 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 + 1 := by norm_num
    rw [e, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
      Real.rpow_add_one pi_pos.ne', Real.rpow_add_one pi_pos.ne', ← Real.sqrt_eq_rpow]
    have := (Real.sqrt_pos.mpr pi_pos).ne'
    field_simp
    norm_num
  rw [h]; unfold numT
  have hπ := pi_gt_three
  have h4 : 0 < π ^ 4 := by positivity
  have h6 : 9 * π ^ 4 < π ^ 6 := by
    have : 9 < π ^ 2 := by nlinarith
    nlinarith
  norm_num
  nlinarith

lemma num_base2 : unitSphereVolume (3 + 2) ^ 2 < numT 2 := by
  have h : unitSphereVolume (3 + 2) = π ^ 3 := by
    unfold unitSphereVolume
    have e : (((3 + 2 : ℕ) : ℝ) + 1) / 2 = 2 + 1 := by norm_num
    rw [e, Real.Gamma_add_one (by norm_num), Real.Gamma_two, show (2 : ℝ) + 1 = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
    ring
  rw [h]; unfold numT
  have hπ := pi_gt_three
  have h6 : 0 < π ^ 6 := by positivity
  have h8 : 9 * π ^ 6 < π ^ 8 := by
    have : 9 < π ^ 2 := by nlinarith
    nlinarith
  norm_num
  nlinarith

lemma num_all (k : ℕ) : unitSphereVolume (3 + k) ^ 2 < numT k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => exact num_base0
    | 1, _ => exact num_base1
    | 2, _ => exact num_base2
    | k + 3, ih =>
      have h := ih (k + 1) (by omega)
      have h2 := num_step (k + 1) (by omega)
      rw [show 3 + (k + 3) = 3 + ((k + 1) + 2) by ring, num_sphere_step, mul_pow]
      refine lt_of_lt_of_le ?_ h2
      exact mul_lt_mul_of_pos_right h (by positivity)

theorem numerics (k : ℕ) :
    unitSphereVolume (3 + k) < 4 * π * rad k ^ 2 * len k ^ (k + 1) := by
  have h := num_all k
  rw [← num_sq] at h
  have := rad_pos k
  have := len_pos k
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h

end OMA.P314701

/-! The Riemannian metric pulled back by an immersion into a Euclidean space.
Source: proofs/mo-440710.lean (immersionForm, immersionFormSmooth, immersionMetric), generalized. -/
namespace OMA.P314701

open Bundle Set Filter Topology
open scoped Manifold ContDiff Bundle

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

set_option synthInstance.maxHeartbeats 160000 in
noncomputable def immForm (u : M → G) (x : M) :
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ :=
  let D : (EuclideanSpace ℝ (Fin n)) →L[ℝ] G := mfderiv (𝓡 n) 𝓘(ℝ, G) u x
  ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) G ℝ).flip D) ∘SL ((innerSL ℝ (E := G)) ∘SL D)

lemma immForm_apply (u : M → G) (x : M) (a b : TangentSpace (𝓡 n) x) :
    immForm u x a b = inner ℝ (mvfderiv (𝓡 n) u x a) (mvfderiv (𝓡 n) u x b) := rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem immForm_smooth {u : M → G} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, G) ∞ u) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ)) ∞
      (fun x => (⟨x, immForm u x⟩ : TotalSpace ((EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ)
          (fun x => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ))) := by
  intro x
  rw [contMDiffAt_section]
  let D (y : M) := inTangentCoordinates (𝓡 n) 𝓘(ℝ, G) id u (mfderiv (𝓡 n) 𝓘(ℝ, G) u) x y
  have hD : ContMDiffAt (𝓡 n) 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)) →L[ℝ] G) ∞ D x := (hu x).mfderiv_const (by simp)
  let L := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) G ℝ).flip
  have hLs : ContMDiff 𝓘(ℝ, (EuclideanSpace ℝ (Fin n)) →L[ℝ] G) 𝓘(ℝ, (G →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) ∞ L :=
    ContinuousLinearMap.contMDiff (𝕜 := ℝ) (n := ∞) (E := (EuclideanSpace ℝ (Fin n)) →L[ℝ] G)
      (F := (G →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) L
  have hL : ContMDiffAt (𝓡 n) 𝓘(ℝ, (G →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) ∞ (fun y => L (D y)) x :=
    (hLs (D x)).comp x hD
  have hB := hL.clm_comp
    (g := fun y => L (D y)) (f := fun y => (innerSL ℝ) ∘SL D y)
    (contMDiffAt_const.clm_comp hD)
  apply hB.congr_of_eventuallyEq
  filter_upwards [(chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds (mem_chart_source _ _)] with y hy
  ext a b
  have hhy : y ∈ (trivializationAt ((EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ)
      (fun z => TangentSpace (𝓡 n) z →L[ℝ] ℝ) x).baseSet := by
    simpa using hy
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hhy]
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  simp [L, D, immForm, inTangentCoordinates, ContinuousLinearMap.inCoordinates, hy,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.one_def] <;> rfl

set_option synthInstance.maxHeartbeats 160000 in
noncomputable def immMetric {u : M → G} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, G) ∞ u)
    (hI : ∀ x, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, G) u x)) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) where
  inner := immForm u
  symm x a b := by
    let D : (EuclideanSpace ℝ (Fin n)) →L[ℝ] G := mfderiv (𝓡 n) 𝓘(ℝ, G) u x
    exact real_inner_comm (D b) (D a)
  pos x a ha := by
    let D : (EuclideanSpace ℝ (Fin n)) →L[ℝ] G := mfderiv (𝓡 n) 𝓘(ℝ, G) u x
    have hne : D a ≠ 0 := by
      intro hh
      exact ha (hI x (hh.trans D.map_zero.symm))
    change 0 < inner ℝ (D a) (D a)
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  isVonNBounded x := by
    let D : (EuclideanSpace ℝ (Fin n)) →L[ℝ] G := mfderiv (𝓡 n) 𝓘(ℝ, G) u x
    obtain ⟨K, _, hK⟩ := D.toLinearMap.injective_iff_antilipschitz.mp (hI x)
    have hs : Bornology.IsVonNBounded ℝ {a : (EuclideanSpace ℝ (Fin n)) | inner ℝ (D a) (D a) < 1} := by
      apply NormedSpace.isVonNBounded_of_isBounded ℝ
      apply (hK.isBounded_preimage (Metric.isBounded_ball (x := (0 : G)) (r := 1))).subset
      intro a ha
      change inner ℝ (D a) (D a) < 1 at ha
      rw [real_inner_self_eq_norm_sq] at ha
      change D a ∈ Metric.ball (0 : G) 1
      rw [Metric.mem_ball, dist_zero_right]
      nlinarith [norm_nonneg (D a)]
    exact hs
  contMDiff := immForm_smooth hu

end OMA.P314701

/-! Assembly. -/
namespace OMA.P314701

open MeasureTheory Bundle Set Filter Topology Manifold
open scoped Manifold ContDiff Bundle ENNReal
open OMA.S_mo_314701

noncomputable section
variable {k : ℕ}

/-! ### the metric -/

lemma main_deriv (p : Mfd k) (v : TangentSpace (𝓡 (3 + k)) p) :
    mvfderiv (𝓡 (3 + k)) (emb : Mfd k → F k) p v = dF (up p) v := by
  have h := mfderiv_eq_of_pr (h := (emb : Mfd k → F k))
    ((contMDiff_emb p).mdifferentiableAt (by simp)) v
  exact h.trans (fderiv_emb_pr (up_mem p) v)

lemma main_dF_inj {w : E k} (hw : w ∈ U k) {v : E k} (h : dF w v = 0) : v = 0 := by
  have h1 := inner_dF hw v v
  rw [h, inner_zero_left, real_inner_self_eq_norm_sq] at h1
  have hN : 0 < ‖X k w‖ := norm_pos_iff.mpr hw
  have hr := rad_pos k
  have h2 : 0 ≤ ∑ j : Fin k, v (Fin.natAdd 3 j) * v (Fin.natAdd 3 j) :=
    Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have h3 : 0 ≤ rad k ^ 2 * (‖X k w‖ ^ 2)⁻¹ * ‖X k v‖ ^ 2 := by positivity
  have h4 : rad k ^ 2 * (‖X k w‖ ^ 2)⁻¹ * ‖X k v‖ ^ 2 = 0 := by linarith
  have h5 : ∑ j : Fin k, v (Fin.natAdd 3 j) * v (Fin.natAdd 3 j) = 0 := by linarith
  have h6 : X k v = 0 := by
    have : rad k ^ 2 * (‖X k w‖ ^ 2)⁻¹ ≠ 0 := by positivity
    simpa [this] using h4
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _] at h5
  ext i
  refine Fin.addCases (fun a => ?_) (fun j => ?_) i
  · have := congrArg (fun z : V => z a) h6
    simpa using this
  · simpa using h5 j (Finset.mem_univ j)

lemma main_inj (p : Mfd k) :
    Function.Injective (mfderiv (𝓡 (3 + k)) 𝓘(ℝ, F k) (emb : Mfd k → F k) p) := by
  let D : E k →L[ℝ] F k := mvfderiv (𝓡 (3 + k)) (emb : Mfd k → F k) p
  change Function.Injective D
  refine (injective_iff_map_eq_zero D).mpr fun v hv => main_dF_inj (up_mem p) ?_
  exact (main_deriv p v).symm.trans hv

def main_metric (k : ℕ) :
    ContMDiffRiemannianMetric (𝓡 (3 + k)) ∞ (E k) (TangentSpace (𝓡 (3 + k)) : Mfd k → Type _) :=
  immMetric contMDiff_emb main_inj

instance : RiemannianBundle (TangentSpace (𝓡 (3 + k)) : Mfd k → Type _) :=
  ⟨(main_metric k).toRiemannianMetric⟩

instance : IsContMDiffRiemannianBundle (𝓡 (3 + k)) ∞ (E k)
    (TangentSpace (𝓡 (3 + k)) : Mfd k → Type _) :=
  ⟨(main_metric k).inner, (main_metric k).contMDiff, fun _ _ _ => rfl⟩

instance : IsContinuousRiemannianBundle (E k) (TangentSpace (𝓡 (3 + k)) : Mfd k → Type _) :=
  ⟨(main_metric k).inner, (main_metric k).contMDiff.continuous, fun _ _ _ => rfl⟩

lemma main_inner (p : Mfd k) (v w : TangentSpace (𝓡 (3 + k)) p) :
    inner ℝ v w = inner ℝ (mvfderiv (𝓡 (3 + k)) (emb : Mfd k → F k) p v)
      (mvfderiv (𝓡 (3 + k)) (emb : Mfd k → F k) p w) := rfl

/-- the differential of `emb` after the differential of the covering map -/
lemma main_chain {w : E k} (hw : w ∈ U k) (v : E k) :
    mvfderiv (𝓡 (3 + k)) (emb : Mfd k → F k) (pr w)
      (mfderiv (𝓡 (3 + k)) (𝓡 (3 + k)) (pr : E k → Mfd k) w v) = dF w v := by
  have hg : MDifferentiableAt (𝓡 (3 + k)) 𝓘(ℝ, F k) (emb : Mfd k → F k) (pr w) :=
    ((contMDiff_emb (k := k)) (pr w)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt (𝓡 (3 + k)) (𝓡 (3 + k)) (pr : E k → Mfd k) w :=
    (contMDiffAt_pr hw).mdifferentiableAt (by simp)
  have h2 : (mfderiv (𝓡 (3 + k)) 𝓘(ℝ, F k) ((emb : Mfd k → F k) ∘ pr) w v : F k) =
      fderiv ℝ ((emb : Mfd k → F k) ∘ pr) w v :=
    congrArg (fun L : E k →L[ℝ] F k => L v) mfderiv_eq_fderiv
  exact (mfderiv_comp_apply w hg hf v).symm.trans (h2.trans (fderiv_emb_pr hw v))

/-- tangent vectors are orthogonal to the normals: differentiate `emb_sphere` -/
lemma main_perp {w : E k} (hw : w ∈ U k) (v : E k) (b : Option (Fin (k + 1))) :
    inner ℝ (dF w v) (blk k b (emb (pr w))) = 0 := by
  let f : E k → F k := (emb : Mfd k → F k) ∘ pr
  have hd : HasFDerivAt f (fderiv ℝ f w) w :=
    ((((contMDiff_emb (k := k)) (pr w)).comp w (contMDiffAt_pr hw)).contDiffAt.differentiableAt
      (by simp)).hasFDerivAt
  have h1 := hd.inner ℝ ((blk k b).hasFDerivAt.comp w hd)
  have h2 : HasFDerivAt (fun y => (inner ℝ (f y) ((blk k b ∘ f) y) : ℝ)) (0 : E k →L[ℝ] ℝ) w := by
    have : (fun y => (inner ℝ (f y) ((blk k b ∘ f) y) : ℝ)) = fun _ => Rb k b ^ 2 :=
      funext fun y => emb_sphere (pr y) b
    rw [this]; exact hasFDerivAt_const _ _
  have h3 := congrArg (fun L : E k →L[ℝ] ℝ => L v) (h1.unique h2)
  have h4 : fderiv ℝ f w v = dF w v := fderiv_emb_pr hw v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    zero_apply, h4, Function.comp_apply] at h3
  have h5 : inner ℝ (f w) (blk k b (dF w v)) = (inner ℝ (dF w v) (blk k b (f w)) : ℝ) := by
    rw [← blk_symm, real_inner_comm]
  have h6 : (inner ℝ (dF w v) (blk k b (f w)) : ℝ) = 0 := by linarith
  exact h6

/-! ### the distance -/

instance main_emetric : EMetricSpace (Mfd k) := .ofRiemannianMetric (𝓡 (3 + k)) (Mfd k)

lemma main_edist (p q : Mfd k) : edist p q ≤ ENNReal.ofReal Real.pi := by
  change riemannianEDist (𝓡 (3 + k)) p q ≤ _
  obtain ⟨γ, hU, hγ, h0, h1, hb⟩ := exists_path p q
  have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (3 + k)) 1 ((pr : E k → Mfd k) ∘ γ) := fun t =>
    ((contMDiffAt_pr (hU t)).of_le (by simp)).comp t ((hγ.contMDiff t).of_le (by simp))
  refine (riemannianEDist_le_pathELength hs.contMDiffOn h0 h1 zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  calc _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal Real.pi := lintegral_mono fun t => ?_
    _ = ENNReal.ofReal Real.pi := by simp
  have hdγ : DifferentiableAt ℝ γ t := hγ.differentiable (by simp) t
  have hc : mfderiv 𝓘(ℝ, ℝ) (𝓡 (3 + k)) ((pr : E k → Mfd k) ∘ γ) t (1 : ℝ) =
      mfderiv (𝓡 (3 + k)) (𝓡 (3 + k)) (pr : E k → Mfd k) (γ t) (deriv γ t) := by
    have h2 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 (3 + k)) γ t (1 : ℝ) : E k) = deriv γ t :=
      (congrArg (fun L : ℝ →L[ℝ] E k => L 1) mfderiv_eq_fderiv).trans fderiv_apply_one_eq_deriv
    exact (mfderiv_comp_apply t ((contMDiffAt_pr (hU t)).mdifferentiableAt (by simp))
      hdγ.mdifferentiableAt (1 : ℝ)).trans (congrArg (fun z : E k =>
        mfderiv (𝓡 (3 + k)) (𝓡 (3 + k)) (pr : E k → Mfd k) (γ t) z) h2)
  set v : TangentSpace (𝓡 (3 + k)) (pr (γ t) : Mfd k) :=
    mfderiv (𝓡 (3 + k)) (𝓡 (3 + k)) (pr : E k → Mfd k) (γ t) (deriv γ t) with hv
  have e1 : mvfderiv (𝓡 (3 + k)) (emb : Mfd k → F k) (pr (γ t)) v = dF (γ t) (deriv γ t) :=
    main_chain (hU t) _
  have hn : ‖v‖ ^ 2 ≤ Real.pi ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, main_inner, e1, inner_dF (hU t), real_inner_self_eq_norm_sq]
    simpa only [pow_two] using hb t
  have hn' : ‖v‖ ≤ Real.pi := le_of_sq_le_sq hn Real.pi_pos.le
  have : ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 (3 + k)) ((pr : E k → Mfd k) ∘ γ) t (1 : ℝ)‖ₑ = ‖v‖ₑ := by
    exact congrArg (fun z : TangentSpace (𝓡 (3 + k)) (pr (γ t) : Mfd k) => ‖z‖ₑ) hc
  refine this.le.trans ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hn'

instance main_metricSpace : MetricSpace (Mfd k) :=
  EMetricSpace.toMetricSpace fun p q => ((main_edist p q).trans_lt ENNReal.ofReal_lt_top).ne

instance main_riem : IsRiemannianManifold (𝓡 (3 + k)) (Mfd k) := ⟨fun _ _ => rfl⟩

lemma main_diam : Metric.diam (univ : Set (Mfd k)) ≤ Real.pi := by
  refine Metric.diam_le_of_forall_dist_le Real.pi_pos.le fun p _ q _ => ?_
  rw [dist_edist]
  exact ENNReal.toReal_le_of_le_ofReal Real.pi_pos.le (main_edist p q)

/-! ### the volume -/

lemma main_volume {μ : Measure (Mfd k)}
    (hμ : ∀ (p : Mfd k) (s : Set (Mfd k)), MeasurableSet s → s ⊆ (ch p).target →
      μ s = ∫⁻ y in (ch p).symm '' s, ENNReal.ofReal (rad k ^ 3 * (‖X k y‖ ^ 3)⁻¹)) :
    IsRiemannianVolume (3 + k) (Mfd k) μ := by
  rintro _ ⟨p, rfl⟩ s hs hsub
  have hsub' : s ⊆ (ch p).target := hsub
  refine (hμ p s hs hsub').trans ?_
  have himg : (ch p).symm '' s ⊆ (ch p).source := by
    rintro _ ⟨x, hx, rfl⟩
    exact (ch p).map_target (hsub' hx)
  refine lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset himg
    (ae_restrict_of_forall_mem (ch p).open_source.measurableSet fun y hy => ?_))
  have hyU : y ∈ U k := by
    obtain ⟨a, ha⟩ := ch_source p
    exact (ha ▸ hy).1
  have hco : ((ch p).symm.symm : E k → Mfd k) = pr := by
    rw [OpenPartialHomeomorph.symm_symm, ch_coe]
  dsimp only
  rw [← sqrt_det_dF hyU]
  congr 3
  ext i j
  simp only [Matrix.of_apply]
  rw [hco, main_inner, main_chain hyU, main_chain hyU]

/-! ### the curvature -/

lemma main_curvature : HasNonnegRicciAndScalarAtLeast (3 + k) (Mfd k)
    (((3 + k : ℕ) : ℝ) * (((3 + k : ℕ) : ℝ) - 1)) := by
  let _ : IsContMDiffRiemannianBundle (𝓡 (3 + k)) 1 (E k)
      (TangentSpace (𝓡 (3 + k)) : Mfd k → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  have hex (p : Mfd k) : ∃ Ψ : F k →L[ℝ] E k, ∀ c : F k,
      mvfderiv (𝓡 (3 + k)) (emb : Mfd k → F k) p (Ψ c) = c - ∑ b, ((Rb k b ^ 2)⁻¹ *
        inner ℝ c (blk k b (emb p))) • blk k b (emb p) := by
    obtain ⟨Ψ, h⟩ := exists_psi (up_mem p)
    refine ⟨Ψ, fun c => (main_deriv p (Ψ c)).trans ?_⟩
    rw [h c, pr_up]
  choose Ψ hΨ using hex
  obtain ⟨cov, hLC, hG⟩ := exists_cov (emb : Mfd k → F k) contMDiff_emb main_inner (blk k) (Rb k)
    Rb_pos blk_symm emb_sphere Ψ hΨ
  refine ⟨cov, hLC, fun x E hE => ?_⟩
  have hfd : FiniteDimensional ℝ (TangentSpace (𝓡 (3 + k)) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (3 + k))))
  let J : TangentSpace (𝓡 (3 + k)) x →ₗ[ℝ] F k :=
    (mvfderiv (𝓡 (3 + k)) (emb : Mfd k → F k) x).toLinearMap
  have hric (W : (y : Mfd k) → TangentSpace (𝓡 (3 + k)) y) (hW : IsSmoothVectorField (3 + k) W) :
      ricciQuadratic (3 + k) cov E W x = ∑ i, ∑ b, (Rb k b ^ 2)⁻¹ *
        (inner ℝ (J (W x)) (blk k b (J (W x))) * inner ℝ (J (E i x)) (blk k b (J (E i x))) -
          inner ℝ (J (W x)) (blk k b (J (E i x))) * inner ℝ (J (E i x)) (blk k b (J (W x)))) :=
    Finset.sum_congr rfl fun i _ => hG x (E i) W W (E i) (hE.1 i) hW hW (hE.1 i)
  refine ⟨fun W hW => ?_, ?_⟩
  · rw [hric W hW]
    exact ric_nonneg J (blk k) (Rb k) blk_symm blk_idem (fun i => E i x) (W x)
  · unfold scalarCurvatureAt
    rw [Finset.sum_congr rfl fun j _ => hric (E j) (hE.1 j)]
    have hfin : Module.finrank ℝ (TangentSpace (𝓡 (3 + k)) x) = 3 + k :=
      finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3 + k)
    have hperp (v : TangentSpace (𝓡 (3 + k)) x) (b : Option (Fin (k + 1))) :
        inner ℝ (J v) (blk k b (emb x)) = 0 := by
      have h := main_perp (up_mem x) v b
      rw [pr_up] at h
      exact (congrArg (fun z => inner ℝ z (blk k b (emb x))) (main_deriv x v)).trans h
    have h := scal_ge hfin J (main_inner x) (blk k) (Rb k) Rb_pos blk_symm blk_idem (emb x)
      (emb_sphere x) (Ψ x) (hΨ x) hperp none
      (fun a => (EuclideanSpace.single (Sum.inl a) (1 : ℝ) : F k))
      ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Ix k)).comp _ Sum.inl_injective)
      blk_none blk_ne_none (fun i => E i x) hE.2
    refine le_trans (le_of_eq ?_) h
    have : Rb k none ^ 2 = 2 / ((3 + k) * (2 + k)) := rad_sq k
    rw [this]; push_cast; field_simp; ring

/-! ### conclusion -/

theorem main_thm : type_of% @OMA.S_mo_314701.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨μ, hμ, hμu⟩ := exists_volume k
  refine ⟨Mfd k, main_metricSpace, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, μ,
    main_volume hμ, main_diam, main_curvature, ?_⟩
  rw [hμu]
  exact numerics k

end

end OMA.P314701

theorem OMA.solution : type_of% @OMA.S_mo_314701.main := OMA.P314701.main_thm
