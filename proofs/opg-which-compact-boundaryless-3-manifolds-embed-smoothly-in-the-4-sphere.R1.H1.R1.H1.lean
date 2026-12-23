import OMAReductions.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R1
import Mathlib

-- Credit: @longvvy

/-!
# Orienting a compact hypersurface in the four-sphere

Stereographic projection from a point outside the image gives a compact
hypersurface in a vector space. We construct a consistent choice of local
sides by comparing two-colorings on balls and summing their differences
along subdivided radii. In coordinates where both the chosen side and the
ambient orientation agree, the tangential transition has positive determinant.
-/

open OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere
open Manifold Set Filter Topology Metric
open scoped BigOperators ContDiff Manifold

noncomputable section
namespace Hypersurface

abbrev E := Euclidean 3
abbrev P := E × ℝ
abbrev C := ZMod 2
abbrev Coord := OpenPartialHomeomorph P P

/- A coloring is locally constant off the hypersurface, and both colors
   occur arbitrarily near each point of the hypersurface. -/
def Good (S U : Set P) (c : P → C) : Prop :=
  (∀ x ∈ U, x ∉ S → ContinuousAt c x) ∧
  ∀ x ∈ U, x ∈ S → ∀ V ∈ 𝓝 x, ∀ i, ∃ y ∈ V, y ∉ S ∧ c y = i

variable {S U V : Set P} {x : P} {a : Coord} {c d : P → C}

lemma Good.mono (h : Good S U c) (hV : V ⊆ U) : Good S V c :=
  ⟨fun z hz => h.1 z (hV hz), fun z hz => h.2 z (hV hz)⟩

def side (z : P) : C := if 0 < z.2 then 1 else 0

lemma two (i : C) : i = 0 ∨ i = 1 := by
  revert i
  decide

lemma cross {X : Type} [TopologicalSpace X] {e : OpenPartialHomeomorph X P}
    {p : X} (hp : p ∈ e.source) (hz : (e p).2 = 0) {W : Set X}
    (hw : W ∈ 𝓝 p) (i : C) :
    ∃ y ∈ W, (e y).2 ≠ 0 ∧ side (e y) = i := by
  have ht := e.map_source hp
  have h : ∀ᶠ t : ℝ in 𝓝 0, ((e p).1, t) ∈ e.target ∧
      e.symm ((e p).1, t) ∈ W := by
    have hc : Tendsto (fun t : ℝ => ((e p).1, t)) (𝓝 0) (𝓝 (e p)) := by
      have hc' : Tendsto (fun t : ℝ => ((e p).1, t)) (𝓝 (e p).2) (𝓝 (e p)) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      rwa [hz] at hc'
    refine hc.eventually (p := fun z => z ∈ e.target ∧ e.symm z ∈ W) ?_
    refine (e.open_target.eventually_mem ht).and ((e.symm.continuousAt ht).eventually ?_)
    rwa [e.left_inv hp]
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp h
  rcases two i with rfl | rfl
  · obtain ⟨ht', hw'⟩ := @hb (-r / 2)
      (by rw [Real.dist_eq]; exact abs_lt.mpr (by constructor <;> linarith))
    refine ⟨_, hw', ?_⟩
    rw [e.right_inv ht']
    simp [side, not_lt.mpr (show -r / 2 ≤ 0 by linarith),
      show -r / 2 ≠ 0 by linarith]
  · obtain ⟨ht', hw'⟩ := @hb (r / 2)
      (by rw [Real.dist_eq]; exact abs_lt.mpr (by constructor <;> linarith))
    refine ⟨_, hw', ?_⟩
    rw [e.right_inv ht']
    simp [side, half_pos hr, (half_pos hr).ne']

def Flat (S : Set P) (a : Coord) (x : P) : Prop :=
  x ∈ a.source ∧ ∀ᶠ z in 𝓝 x, z ∈ S ↔ (a z).2 = 0

def Regular (S : Set P) : Prop :=
  IsClosed S ∧ ∀ x ∈ S, ∃ a, Flat S a x

lemma localSide (h : Flat S a x) : ∃ U ∈ 𝓝 x, Good S U (side ∘ a) := by
  obtain ⟨U, hU, ho, hx⟩ := _root_.mem_nhds_iff.mp ((a.open_source.eventually_mem h.1).and h.2)
  have hu : ∀ z ∈ U, z ∈ a.source ∧ (z ∈ S ↔ (a z).2 = 0) := fun _ hz => hU hz
  refine ⟨U, ho.mem_nhds hx, ?_, ?_⟩
  · intro z hz hs
    obtain ⟨ha, he⟩ := hu z hz
    have hc := (a.continuousAt ha).snd
    rcases lt_or_gt_of_ne (mt he.mpr hs) with hn | hp
    · apply (continuousAt_const (y := (0 : C))).congr
      filter_upwards [hc.eventually (gt_mem_nhds hn)] with y hy
      exact (if_neg (not_lt.mpr (le_of_lt (show (a y).2 < 0 from hy)))).symm
    · apply (continuousAt_const (y := (1 : C))).congr
      filter_upwards [hc.eventually (lt_mem_nhds hp)] with y hy
      exact (if_pos (show 0 < (a y).2 from hy)).symm
  · intro z hz hs W hw i
    obtain ⟨y, hy, hn, hi⟩ := cross (hu z hz).1 ((hu z hz).2.mp hs)
      (inter_mem hw (ho.mem_nhds hz)) i
    exact ⟨y, hy.1, mt (hu y hy.2).2.mp hn, hi⟩

lemma localGood (h : Regular S) (x : P) : ∃ U ∈ 𝓝 x, ∃ c, Good S U c := by
  by_cases hx : x ∈ S
  · obtain ⟨a, ha⟩ := h.2 x hx
    obtain ⟨U, hu, hg⟩ := localSide ha
    exact ⟨U, hu, _, hg⟩
  exact ⟨Sᶜ, h.1.isOpen_compl.mem_nhds hx, fun _ => 0,
    fun _ _ _ => continuousAt_const, fun _ hn hp => (hn hp).elim⟩

def Same (S U : Set P) (c d : P → C) :=
  ∀ y ∈ U, y ∉ S → ∀ z ∈ U, z ∉ S → c y - c z = d y - d z

lemma diffEq (i j k l : C) (h : i = j ↔ k = l) : i - j = k - l := by
  revert i j k l
  decide

lemma localUnique (h : Regular S) (x : P) (hu : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, V ⊆ U ∧ ∀ c d, Good S U c → Good S U d → Same S V c d := by
  by_cases hx : x ∈ S
  · obtain ⟨a, ha, he⟩ := h.2 x hx
    have ht := a.map_source ha
    have ht' : ∀ᶠ w in 𝓝 (a x), w ∈ a.target ∧ a.symm w ∈ U ∧
        (a.symm w ∈ S ↔ (a (a.symm w)).2 = 0) := by
      refine (a.open_target.eventually_mem ht).and ((a.symm.continuousAt ht).eventually
        (p := fun z => z ∈ U ∧ (z ∈ S ↔ (a z).2 = 0)) ?_)
      rw [a.left_inv ha]
      exact (eventually_mem_set.mpr hu).and he
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp ht'
    let V := a.source ∩ a ⁻¹' ball (a x) r
    have hv : V ∈ 𝓝 x := inter_mem (a.open_source.mem_nhds ha)
      ((a.continuousAt ha).preimage_mem_nhds (ball_mem_nhds _ hr))
    have aux : ∀ y ∈ V, y ∈ U ∧ (y ∈ S ↔ (a y).2 = 0) := by
      intro y hy
      simpa only [a.left_inv hy.1] using (hb (show dist (a y) (a x) < r from hy.2)).2
    refine ⟨V, hv, fun y hy => (aux y hy).1, ?_⟩
    have half : ∀ c, Good S U c → ∀ W : Set P, Convex ℝ W →
        (∀ v ∈ W, v.2 ≠ 0) → ∀ y ∈ V, ∀ z ∈ V, a y ∈ W → a z ∈ W → c y = c z := by
      intro c hc W hw hn y hy z hz hwy hwz
      have hcont : ContinuousOn (c ∘ a.symm) (ball (a x) r ∩ W) := by
        intro v hv'
        obtain ⟨htv, huv, hsv⟩ := hb (show dist v (a x) < r from hv'.1)
        rw [a.right_inv htv] at hsv
        exact ((hc.1 _ huv (mt hsv.mp (hn v hv'.2))).comp
          (a.symm.continuousAt htv)).continuousWithinAt
      simpa only [Function.comp_apply, a.left_inv hy.1, a.left_inv hz.1] using
        ((convex_ball (a x) r).inter hw).isPreconnected.constant hcont
          (show a y ∈ ball (a x) r ∩ W from ⟨hy.2,hwy⟩)
          (show a z ∈ ball (a x) r ∩ W from ⟨hz.2,hwz⟩)
    have key : ∀ c, Good S U c → ∀ y ∈ V, y ∉ S → ∀ z ∈ V, z ∉ S →
        (c y = c z ↔ (0 < (a y).2 ↔ 0 < (a z).2)) := by
      intro c hc
      have hconst : ∀ y ∈ V, y ∉ S → ∀ z ∈ V, z ∉ S →
          (0 < (a y).2 ↔ 0 < (a z).2) → c y = c z := by
        intro y hy ny z hz nz heq
        have hlin : IsLinearMap ℝ (fun v : P => v.2) := (LinearMap.snd ℝ E ℝ).isLinear
        by_cases hp : 0 < (a y).2
        · exact half c hc _ (convex_halfSpace_gt hlin 0) (fun _ hv' => ne_of_gt hv')
            y hy z hz hp (heq.mp hp)
        exact half c hc _ (convex_halfSpace_lt hlin 0) (fun _ hv' => ne_of_lt hv')
          y hy z hz ((lt_of_le_of_ne (not_lt.mp hp) (mt (aux y hy).2.mpr ny)))
          (lt_of_le_of_ne (not_lt.mp (mt heq.mpr hp)) (mt (aux z hz).2.mpr nz))
      intro y hy ny z hz nz
      refine ⟨fun hh => ?_, hconst y hy ny z hz nz⟩
      obtain ⟨w, hw, nw, ew⟩ := hc.2 x (aux x (mem_of_mem_nhds hv)).1 hx V hv (c y + 1)
      have n := mt (hconst y hy ny w hw nw) (show c y ≠ c w by simp [ew])
      have n' := mt (hconst z hz nz w hw nw) (show c z ≠ c w by simp [ew, hh])
      tauto
    intro c d hc hd y hy ny z hz nz
    exact diffEq _ _ _ _ ((key c hc y hy ny z hz nz).trans (key d hd y hy ny z hz nz).symm)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hu (h.1.isOpen_compl.mem_nhds hx))
  refine ⟨ball x r, ball_mem_nhds x hr, fun _ hy => (hb hy).1, ?_⟩
  intro c d hc hd y hy _ z hz _
  have k : ∀ c, Good S U c → c y = c z := fun c h' =>
    (convex_ball x r).isPreconnected.constant
      (f := c) (fun v hv => (h'.1 v (hb hv).1 (hb hv).2).continuousWithinAt) hy hz
  rw [k c hc, k d hd, sub_self, sub_self]

/-- Integrate differences along short radial segments. Two nearby radii
bound a strip of small triangles, on each of which the differences add. -/
lemma radial {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (D : P → P → C)
    (hD : ∀ x ∈ closedBall (0 : P) R, ∀ y ∈ closedBall (0 : P) R,
      ∀ z ∈ closedBall (0 : P) R, dist x y < δ → dist x z < δ → dist y z < δ →
        D x y + D y z = D x z) :
    ∃ b : P → C, ∀ x ∈ closedBall (0 : P) R, ∀ y ∈ closedBall (0 : P) R,
      dist x y < δ / 2 → b y - b x = D x y := by
  obtain ⟨n, hn⟩ := exists_nat_gt (R / (δ / 2))
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have small : 1 / (n : ℝ) * R < δ / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hn', mul_comm]
    exact (div_lt_iff₀ (half_pos hδ)).mp hn
  let K := closedBall (0 : P) R
  let t := fun i : ℕ => (i : ℝ) / n
  let p := fun i (x : P) => t i • x
  have ht (i : ℕ) (hi : i ≤ n) : ‖t i‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (show 0 ≤ t i by unfold t; positivity)]
    exact (div_le_one hn').mpr (by exact_mod_cast hi)
  have keep (i : ℕ) (hi : i ≤ n) (x : P) (hx : x ∈ K) : p i x ∈ K := by
    rw [show K = closedBall (0 : P) R from rfl, mem_closedBall, dist_zero_right]
    change dist x 0 ≤ R at hx
    rw [dist_zero_right] at hx
    rw [show p i x = t i • x from rfl, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg x) (ht i hi)).trans hx
  have step (i : ℕ) (x : P) (hx : x ∈ K) : dist (p i x) (p (i+1) x) < δ / 2 := by
    change dist x 0 ≤ R at hx
    rw [dist_zero_right] at hx
    have he : t (i+1) - t i = 1 / n := by simp [t, add_div]
    unfold p
    rw [dist_comm, dist_eq_norm, ← sub_smul, he, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx (by positivity)) small
  have near (i : ℕ) (hi : i ≤ n) (x y : P) (h : dist x y < δ / 2) :
      dist (p i x) (p i y) < δ / 2 := by
    refine lt_of_le_of_lt ((dist_smul_pair (t i) x y).trans ?_) h
    rw [dist_zero_right]
    exact mul_le_of_le_one_left dist_nonneg (ht i hi)
  have build : ∀ i ≤ n, ∃ b : P → C, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ / 2 →
      b y - b x = D (p i x) (p i y) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hz : (0 : P) ∈ K := mem_closedBall_self hR.le
      have hd : dist (0 : P) 0 < δ := by simpa using hδ
      have he := hD 0 hz 0 hz 0 hz hd hd hd
      have hd0 : D 0 0 = 0 := add_left_cancel (he.trans (add_zero _).symm)
      exact ⟨fun _ => 0, by intros; simp [p, t, hd0]⟩
    | succ i ih =>
      intro hi
      have hil := Nat.le_of_succ_le hi
      obtain ⟨b, hb⟩ := ih hil
      refine ⟨fun x => b x + D (p i x) (p (i+1) x), ?_⟩
      intro x hx y hy hxy
      have h₁ := near i hil x y hxy
      have h₂ := near (i+1) hi x y hxy
      have h₃ := step i x hx
      have h₄ := step i y hy
      have h₅ : dist (p i x) (p (i+1) y) < δ :=
        lt_of_le_of_lt (dist_triangle _ (p i y) _) (by linarith)
      have a₁ := hD _ (keep i hil x hx) _ (keep i hil y hy) _ (keep _ hi y hy)
        (by linarith) h₅ (by linarith)
      have a₂ := hD _ (keep i hil x hx) _ (keep _ hi x hx) _ (keep _ hi y hy)
        (by linarith) h₅ (by linarith)
      have he := hb x hx y hy hxy
      rw [sub_eq_iff_eq_add] at he
      dsimp only
      rw [he, eq_sub_iff_add_eq'.mpr a₂, ← a₁]
      abel
  obtain ⟨b, hb⟩ := build n le_rfl
  exact ⟨b, by simpa [K, p, t, div_self hn'.ne'] using hb⟩

lemma uniformCover (K : Set P) (hk : IsCompact K) (U : P → Set P)
    (hu : ∀ x, U x ∈ 𝓝 x) :
    ∃ δ > 0, ∀ x ∈ K, ∃ y, ball x δ ⊆ U y := by
  obtain ⟨δ, hd, h⟩ := lebesgue_number_lemma_of_metric (c := fun x => interior (U x))
    hk (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr
      (hu x)⟩)
  exact ⟨δ, hd, fun x hx => (h x hx).imp fun _ hy => hy.trans interior_subset⟩

def Coherent (S : Set P) (b : P → C) :=
  ∀ x ∈ S, ∀ a, Flat S a x → ∃ i : C, ∀ᶠ z in 𝓝 x, z ∉ S → b z = side (a z) + i

/-- The first cover provides local colorings on balls of uniform radius.
The second controls where any two such colorings differ by a constant.
The points `q x` lie off the surface so we can compare colors even at centers
on the surface. The resulting differences satisfy the triangle identity. -/
lemma globalSides (h : Regular S) (hc : IsCompact S) : ∃ b, Coherent S b := by
  classical
  obtain ⟨r, hr⟩ := hc.isBounded.subset_ball 0
  let R := max r 1
  have hR : 0 < R := lt_max_of_lt_right zero_lt_one
  have hs : S ⊆ ball (0 : P) R := hr.trans (ball_subset_ball (le_max_left _ _))
  let K := closedBall (0 : P) R
  have hk : IsCompact K := isCompact_closedBall _ _
  choose U hu u hgood using localGood h
  obtain ⟨ρ, hρ, hcov⟩ := uniformCover K hk U hu
  have big : ∀ x : P, ∃ c, x ∈ K → Good S (ball x ρ) c := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨i, hi⟩ := hcov x hx
      exact ⟨u i, fun _ => (hgood i).mono hi⟩
    exact ⟨u x, fun hh => (hx hh).elim⟩
  choose c hg using big
  let B := fun x : P => ball x (ρ/2)
  choose V hv hsub huniq using fun p : P => localUnique h p (ball_mem_nhds p (half_pos hρ))
  obtain ⟨ε, hε, hl⟩ := uniformCover K hk V hv
  let δ := ε/2
  have hd := half_pos hε
  have anchor : ∀ x : P, ∃ y, dist y x < δ ∧ y ∉ S ∧ (x ∉ S → y = x) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨y, hy, hn, _⟩ := (hgood x).2 x (mem_of_mem_nhds (hu x)) hx
        _ (ball_mem_nhds x hd) 0
      exact ⟨y, hy, hn, fun n => (n hx).elim⟩
    exact ⟨x, by simpa [δ] using hd, hx, fun _ => rfl⟩
  choose q hq hn hfix using anchor
  let D := fun x y => c x (q y) - c x (q x)
  have restrict (p z : P) (hz : z ∈ K) (hb : z ∈ B p) : Good S (B p) (c z) := by
    apply (hg z hz).mono
    intro w hw
    have hz' : dist p z < ρ / 2 := by rw [dist_comm]; exact hb
    have hw' : dist w p < ρ / 2 := hw
    exact mem_ball.mpr ((dist_triangle w p z).trans_lt (by linarith))
  have tri : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, dist x y < δ → dist x z < δ → dist y z < δ →
      D x y + D y z = D x z := by
    intro x hx y hy z _ xy xz _
    obtain ⟨p, hp⟩ := hl x hx
    have hh (w : P) (hw : dist x w < δ) : w ∈ V p ∧ q w ∈ V p := by
      have h₁ := hq w
      unfold δ at *
      exact ⟨hp (mem_ball.mpr (by rw [dist_comm]; linarith)),
        hp (mem_ball.mpr ((dist_triangle _ w _).trans_lt (by rw [dist_comm w x]; linarith)))⟩
    have cmp := huniq p (c y) (c x) (restrict p y hy (hsub p (hh y xy).1))
      (restrict p x hx (hsub p (hp (mem_ball_self hε))))
    unfold D
    rw [cmp _ (hh z xz).2 (hn z) _ (hh y xy).2 (hn y)]
    abel
  obtain ⟨b, hb⟩ := radial hR hd D tri
  refine ⟨b, ?_⟩
  intro x hx a ha
  have hxK : x ∈ K := ball_subset_closedBall (hs hx)
  obtain ⟨W, hw, hwg⟩ := localSide ha
  obtain ⟨T, ht, _, huq⟩ := localUnique h x (inter_mem (ball_mem_nhds x hρ) hw)
  have same := huq (c x) (side ∘ a) ((hg x hxK).mono inter_subset_left)
    (hwg.mono inter_subset_right)
  obtain ⟨v, hv', nv, _⟩ := (hg x hxK).2 x (mem_ball_self hρ) hx T ht 0
  refine ⟨c x v - side (a v) - c x (q x) + b x, ?_⟩
  filter_upwards [ht, isOpen_ball.mem_nhds (hs hx), ball_mem_nhds x (half_pos hd)] with y hy hy' hy''
  intro ny
  have e₁ := hb x hxK y (ball_subset_closedBall hy') (by rw [dist_comm]; exact hy'')
  change b y - b x = c x (q y) - c x (q x) at e₁
  have e₂ := same y hy ny v hv' nv
  simp only [Function.comp_apply, sub_eq_iff_eq_add] at e₂
  rw [sub_eq_iff_eq_add, hfix y ny, e₂] at e₁
  rw [e₁]
  abel

/- Local slices of an embedding. The inducing property excludes other
   sheets of the image from the chosen neighborhood. -/
variable {M : Type} [TopologicalSpace M]

lemma flatImage {X : Type} [TopologicalSpace X] {f : M → X} (hf : IsEmbedding f)
    {p : M} {e : OpenPartialHomeomorph M E} {g : OpenPartialHomeomorph X P}
    (hp : p ∈ e.source) (hg : f p ∈ g.source)
    (he : ∀ᶠ y in 𝓝 p, g (f y) = (e y, 0)) :
    ∀ᶠ z in 𝓝 (f p), z ∈ range f ↔ (g z).2 = 0 := by
  have hh : {y | g (f y) = (e y, 0)} ∈ 𝓝 p := he
  rw [hf.isInducing.nhds_eq_comap p] at hh
  obtain ⟨V, hv, hv'⟩ := mem_comap.mp hh
  have h₁ : ∀ᶠ u in 𝓝 (e p), u ∈ e.target ∧ f (e.symm u) ∈ g.source ∧
      g (f (e.symm u)) = (e (e.symm u), 0) := by
    have ht := e.map_source hp
    refine (e.open_target.eventually_mem ht).and ((e.symm.continuousAt ht).eventually
      (p := fun y => f y ∈ g.source ∧ g (f y) = (e y, 0)) ?_)
    rw [e.left_inv hp]
    exact ((hf.continuous.continuousAt).eventually (g.open_source.eventually_mem hg)).and he
  have ht : Tendsto (fun z => (g z).1) (𝓝 (f p)) (𝓝 (e p)) := by
    simpa only [he.self_of_nhds] using (g.continuousAt hg).fst.tendsto
  filter_upwards [hv, g.open_source.mem_nhds hg, ht.eventually h₁] with z hz hz' h
  constructor
  · rintro ⟨y, rfl⟩
    have hfy : g (f y) = (e y, 0) := hv' hz
    rw [hfy]
  · intro hzero
    refine ⟨e.symm (g z).1, g.injOn h.2.1 hz' ?_⟩
    rw [h.2.2, e.right_inv h.1, ← hzero]

abbrev A := Euclidean 4
abbrev X := OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere.Sphere 4

section SphereCharts

variable [ChartedSpace E M] {f : M → X}

open Module in
lemma slice (hf : IsSmoothEmbedding (𝓡 3) (𝓡 4) ∞ f) (p : M) :
    ∃ (e : OpenPartialHomeomorph M E) (g : OpenPartialHomeomorph X A) (L : A ≃L[ℝ] P),
      p ∈ e.source ∧ f p ∈ g.source ∧ g ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X ∧
      ∀ᶠ y in 𝓝 p, L (g (f y)) = (e y, 0) := by
  obtain ⟨F, nF, vF, h⟩ := hf.isImmersion.isImmersionAt p
  let i : F →ₗ[ℝ] (E × F) := LinearMap.inr ℝ E F
  have hi : Function.Injective i := fun _ _ he => congrArg Prod.snd he
  let : FiniteDimensional ℝ F := FiniteDimensional.of_injective
    (h.equiv.toLinearEquiv.toLinearMap.comp i) (h.equiv.injective.comp hi)
  have hdim : finrank ℝ F = finrank ℝ ℝ := by
    have he := h.equiv.toLinearEquiv.finrank_eq
    rw [finrank_prod] at he
    simp at he ⊢
    omega
  let l := ContinuousLinearEquiv.ofFinrankEq hdim
  let L : A ≃L[ℝ] P := h.equiv.symm.trans ((ContinuousLinearEquiv.refl ℝ E).prodCongr l)
  refine ⟨h.domChart, h.codChart, L, h.mem_domChart_source, h.mem_codChart_source,
    h.codChart_mem_maximalAtlas, ?_⟩
  filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source] with y hy
  have ht : h.domChart y ∈ (h.domChart.extend (𝓡 3)).target := by
    rw [OpenPartialHomeomorph.extend_target']
    exact ⟨_, h.domChart.map_source hy, rfl⟩
  have hw : h.codChart (f (h.domChart.symm (h.domChart y))) =
      h.equiv (h.domChart y, 0) := h.writtenInCharts ht
  rw [h.domChart.left_inv hy] at hw
  rw [hw]
  simp [L]

lemma missing (hf : IsSmoothEmbedding (𝓡 3) (𝓡 4) ∞ f) : ∃ o : X, o ∉ range f := by
  cases isEmpty_or_nonempty M with
  | inl h =>
    obtain ⟨o⟩ : Nonempty X := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
    exact ⟨o, by rintro ⟨y, _⟩; exact isEmptyElim y⟩
  | inr h =>
    obtain ⟨p⟩ := h
    obtain ⟨e, g, L, hp, hg, _, he⟩ := slice hf p
    let a := g.trans L.toHomeomorph.toOpenPartialHomeomorph
    have ha : f p ∈ a.source := ⟨hg, trivial⟩
    have hw := flatImage hf.isEmbedding hp ha he
    obtain ⟨y, hy, hn, _⟩ := cross ha (hw.self_of_nhds.mp (mem_range_self _)) hw 0
    exact ⟨y, mt hy.mp hn⟩

end SphereCharts

def Smooth (a : Coord) (z : P) :=
  ContDiffAt ℝ ∞ a z ∧ ContDiffAt ℝ ∞ a.symm (a z)

def Sliced (j : M → P) :=
  ∀ p, ∃ (e : OpenPartialHomeomorph M E) (a : Coord),
    p ∈ e.source ∧ j p ∈ a.source ∧
    (∀ᶠ z in 𝓝 (j p), Smooth a z) ∧ ∀ᶠ y in 𝓝 p, a (j y) = (e y, 0)

lemma chartSmooth {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a : OpenPartialHomeomorph Y Y} (ha : a ∈ contDiffGroupoid ∞ 𝓘(ℝ, Y)) :
    ContDiffOn ℝ ∞ a a.source := by
  have h : ContDiffOn ℝ ∞ (id ∘ a ∘ id) (id ⁻¹' a.source ∩ range (id : Y → Y)) := ha.1
  simpa using h

lemma project [ChartedSpace E M] [CompactSpace M] {f : M → X}
    (hf : IsSmoothEmbedding (𝓡 3) (𝓡 4) ∞ f) : ∃ j : M → P, IsEmbedding j ∧ Sliced j := by
  obtain ⟨o, ho⟩ := missing hf
  let : Fact (Module.finrank ℝ (Euclidean 5) = 4 + 1) := ⟨by simp [Euclidean]⟩
  let s : OpenPartialHomeomorph X A := stereographic' 4 o
  have hs (p : M) : f p ∈ s.source := by
    rw [show s.source = {o}ᶜ from stereographic'_source o]
    exact fun h => ho ⟨p, h⟩
  have hm : s ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X :=
    IsManifold.subset_maximalAtlas (show s ∈ atlas A X from ⟨o, rfl⟩)
  let B : A ≃L[ℝ] P := ContinuousLinearEquiv.ofFinrankEq
    (by simp [A, P, E, Euclidean, Module.finrank_prod])
  let j := fun y => B (s (f y))
  have hj : Continuous j := continuous_iff_continuousAt.mpr fun p =>
    B.continuous.continuousAt.comp ((s.continuousAt (hs p)).comp hf.isEmbedding.continuous.continuousAt)
  have hi : Function.Injective j := fun p q h =>
    hf.isEmbedding.injective (s.injOn (hs p) (hs q) (B.injective h))
  refine ⟨j, (hj.isClosedEmbedding hi).isEmbedding, ?_⟩
  intro p
  obtain ⟨e, g, L, hp, hg, hmg, he⟩ := slice hf p
  let u := s.symm.trans g
  have h₁ : ContDiffOn ℝ ∞ u u.source :=
    chartSmooth (IsManifold.compatible_of_mem_maximalAtlas hm hmg)
  have h₂ : ContDiffOn ℝ ∞ u.symm u.target :=
    chartSmooth (IsManifold.compatible_of_mem_maximalAtlas hmg hm)
  let a : Coord := (B.symm.toHomeomorph.toOpenPartialHomeomorph.trans u).trans
    L.toHomeomorph.toOpenPartialHomeomorph
  have hx : B.symm (j p) ∈ u.source := by
    simp only [j, B.symm_apply_apply]
    exact ⟨s.map_source (hs p), by change s.symm (s (f p)) ∈ g.source; rwa [s.left_inv (hs p)]⟩
  refine ⟨e, a, hp, ⟨⟨trivial, hx⟩, trivial⟩, ?_, ?_⟩
  · filter_upwards [B.symm.continuous.continuousAt.preimage_mem_nhds
      (u.open_source.mem_nhds hx)] with z hz
    change B.symm z ∈ u.source at hz
    have ht := u.map_source hz
    constructor
    · exact L.contDiff.contDiffAt.comp z
        ((h₁.contDiffAt (u.open_source.mem_nhds hz)).comp z B.symm.contDiff.contDiffAt)
    · have hu : L.symm (a z) ∈ u.target := by
        change L.symm (L (u (B.symm z))) ∈ u.target
        rwa [L.symm_apply_apply]
      exact B.contDiff.contDiffAt.comp (a z)
        ((h₂.contDiffAt (u.open_target.mem_nhds hu)).comp _ L.symm.contDiff.contDiffAt)
  · filter_upwards [he] with y hy
    change L (g (s.symm (B.symm (B (s (f y)))))) = _
    rwa [B.symm_apply_apply, s.left_inv (hs y)]

/- For a transition preserving the hyperplane, the determinant splits
   into the tangential determinant and the normal derivative. -/
lemma detBlock (D : P →L[ℝ] P) (T : E →L[ℝ] E)
    (h : ∀ v, D (v, 0) = (T v, 0)) :
    D.det = T.det * (D (0, 1)).2 := by
  let b := Module.finBasis ℝ E
  let u := Module.Basis.singleton Unit ℝ
  let B := b.prod u
  let N : Matrix Unit Unit ℝ := Matrix.of fun _ _ => (D (0, 1)).2
  let H := LinearMap.toMatrix B B D.toLinearMap
  let W := Matrix.of fun i j => H (Sum.inl i) (Sum.inr j)
  have he : H = Matrix.fromBlocks (LinearMap.toMatrix b b T.toLinearMap) W 0 N := by
    ext (i | i) (j | j)
    · simp [H, B, LinearMap.toMatrix_apply, Module.Basis.prod_apply, h]
    · rfl
    · simp [H, B, LinearMap.toMatrix_apply, Module.Basis.prod_apply, h]
    · simp [H, B, LinearMap.toMatrix_apply, Module.Basis.prod_apply, u, N]
  change LinearMap.det D.toLinearMap = LinearMap.det T.toLinearMap * _
  rw [← LinearMap.det_toMatrix B]
  change H.det = _
  rw [he, Matrix.det_fromBlocks_zero₂₁, LinearMap.det_toMatrix, Matrix.det_unique]
  rfl

lemma tangential {F : P → P} {g : E → E} {y : E}
    (hf : ContDiffAt ℝ ∞ F (y, 0)) (hd : 0 < (fderiv ℝ F (y, 0)).det)
    (hg : ∀ᶠ u in 𝓝 y, F (u, 0) = (g u, 0))
    (hs : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (F (y, t)).2) :
    ContDiffAt ℝ ∞ g y ∧ 0 < (fderiv ℝ g y).det := by
  have hgc : ContDiffAt ℝ ∞ g y := by
    have he : ContDiffAt ℝ ∞ (fun u => F (u, 0)) y :=
      hf.comp y (contDiffAt_id.prodMk contDiffAt_const)
    apply he.fst.congr_of_eventuallyEq
    filter_upwards [hg] with u hu
    simp [hu]
  refine ⟨hgc, ?_⟩
  have hF := (hf.differentiableAt (by simp)).hasFDerivAt
  have ht := (hgc.differentiableAt (by simp)).hasFDerivAt
  have hz : HasFDerivAt (fun _ : E => (0 : ℝ)) (0 : E →L[ℝ] ℝ) y :=
    hasFDerivAt_const _ _
  have he := (hF.comp y (hasFDerivAt_prodMk_left y (0 : ℝ))).unique
    ((ht.prodMk hz).congr_of_eventuallyEq hg)
  have hb := detBlock (fderiv ℝ F (y, 0)) (fderiv ℝ g y)
    (fun v => DFunLike.congr_fun he v)
  have hn : HasDerivAt (fun t => (F (y, t)).2) (fderiv ℝ F (y, 0) (0, 1)).2 (0 : ℝ) :=
    hF.snd.comp_hasDerivAt 0 ((hasDerivAt_const 0 y).prodMk (hasDerivAt_id' 0))
  have hle : 0 ≤ (fderiv ℝ F (y, 0) (0, 1)).2 := by
    have hlim := (hasDerivAt_iff_tendsto_slope.mp hn).mono_left
      (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ ht => ne_of_gt ht))
    apply ge_of_tendsto hlim
    filter_upwards [hs, self_mem_nhdsWithin] with t hpos htp
    simp only [slope_def_field, hg.self_of_nhds, sub_zero]
    exact div_nonneg hpos.le (le_of_lt htp)
  rw [hb] at hd
  exact pos_of_mul_pos_left hd hle

lemma invDet (ha : x ∈ a.source) (h : Smooth a x) :
    (fderiv ℝ a.symm (a x)).det * (fderiv ℝ a x).det = 1 := by
  have he : id =ᶠ[𝓝 x] (a.symm ∘ a) := by
    filter_upwards [a.open_source.mem_nhds ha] with z hz
    exact (a.left_inv hz).symm
  have hd := (((h.2.differentiableAt (by simp)).hasFDerivAt.comp x
    (h.1.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq he).unique
      (hasFDerivAt_id x)
  have hh := congrArg (fun D : P →L[ℝ] P => LinearMap.det D.toLinearMap) hd
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_comp]
  exact hh.trans LinearMap.det_id

/- Independently choose the signs of the normal and tangential coordinates. -/
def post {Y Z : Type} [TopologicalSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : OpenPartialHomeomorph Y Z) (L : Z ≃L[ℝ] Z) :=
  e.trans L.toHomeomorph.toOpenPartialHomeomorph

lemma smoothPost (L : P ≃L[ℝ] P) (h : Smooth a x) : Smooth (post a L) x := by
  refine ⟨L.contDiff.contDiffAt.comp _ h.1, ?_⟩
  change ContDiffAt ℝ ∞ (a.symm ∘ L.symm) (L (a x))
  exact (show ContDiffAt ℝ ∞ a.symm (L.symm (L (a x))) by
    rw [L.symm_apply_apply]; exact h.2).comp _ L.symm.contDiff.contDiffAt

lemma detPost (l : E ≃L[ℝ] E) (m : ℝ ≃L[ℝ] ℝ) (h : Smooth a x) :
    (fderiv ℝ (post a (l.prodCongr m)) x).det =
      LinearMap.det l.toLinearEquiv.toLinearMap * LinearMap.det m.toLinearEquiv.toLinearMap *
        (fderiv ℝ a x).det := by
  have hd := ((l.prodCongr m).hasFDerivAt.comp x
    (h.1.differentiableAt (by simp)).hasFDerivAt).fderiv
  change (fderiv ℝ ((l.prodCongr m) ∘ a) x).det = _
  rw [hd, ← LinearMap.det_prodMap]
  exact LinearMap.det_comp _ _

lemma chooseTan (r : ℝ) (hr : r ≠ 0) : ∃ l : E ≃L[ℝ] E,
    0 < LinearMap.det l.toLinearEquiv.toLinearMap * r := by
  rcases lt_or_gt_of_ne hr with hn | hp
  · refine ⟨ContinuousLinearEquiv.neg ℝ, ?_⟩
    have hd : (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E).toLinearEquiv.toLinearMap =
        (-1 : ℝ) • (LinearMap.id : E →ₗ[ℝ] E) := by
      apply LinearMap.ext
      intro v
      change -v = (-1 : ℝ) • v
      simp
    rw [hd, LinearMap.det_smul, LinearMap.det_id]
    norm_num [E, Euclidean]
    exact hn
  · refine ⟨ContinuousLinearEquiv.refl ℝ E, ?_⟩
    change 0 < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) * r
    rwa [LinearMap.det_id, one_mul]

variable {b : P → C} {j : M → P}

def Aligned (S : Set P) (b : P → C) (a : Coord) (z : P) :=
  (z ∈ S ↔ (a z).2 = 0) ∧ (z ∉ S → (0 < (a z).2 ↔ b z = 1))

lemma normal (hb : Coherent S b) (hx : x ∈ S) (ha : Flat S a x) :
    ∃ m : ℝ ≃L[ℝ] ℝ, ∀ l : E ≃L[ℝ] E, ∀ᶠ z in 𝓝 x,
      Aligned S b (post a (l.prodCongr m)) z := by
  obtain ⟨i, hi⟩ := hb x hx a ha
  have hsign : ∃ m : ℝ ≃L[ℝ] ℝ, ∀ v : P, v.2 ≠ 0 → (0 < m v.2 ↔ side v + i = 1) := by
    rcases two i with rfl | rfl
    · refine ⟨ContinuousLinearEquiv.refl ℝ ℝ, fun v _ => ?_⟩
      change 0 < v.2 ↔ _
      by_cases hp : 0 < v.2 <;> simp [side, hp]
    · refine ⟨ContinuousLinearEquiv.neg ℝ, fun v hv => ?_⟩
      change 0 < -v.2 ↔ _
      rcases lt_or_gt_of_ne hv with hn | hp
      · simp [side, hn, not_lt.mpr hn.le]
      · simp [side, hp, not_lt.mpr hp.le]
  obtain ⟨m, hm⟩ := hsign
  refine ⟨m, fun l => ?_⟩
  filter_upwards [ha.2, hi] with z hz hi'
  change (z ∈ S ↔ m (a z).2 = 0) ∧ (z ∉ S → (0 < m (a z).2 ↔ b z = 1))
  exact ⟨hz.trans (map_eq_zero_iff m m.injective).symm, fun hn => by
    rw [hi' hn]; exact hm (a z) (mt hz.mpr hn)⟩

def Oriented (j : M → P) (b : P → C) (e : OpenPartialHomeomorph M E) (a : Coord) :=
  ∀ p ∈ e.source, j p ∈ a.source ∧ a (j p) = (e p, 0) ∧ Smooth a (j p) ∧
    0 < (fderiv ℝ a (j p)).det ∧ ∀ᶠ z in 𝓝 (j p), Aligned (range j) b a z

lemma orientAt (hj : IsEmbedding j) (hs : Sliced j) (hb : Coherent (range j) b) (p : M) :
    ∃ (e : OpenPartialHomeomorph M E) (a : Coord), p ∈ e.source ∧ Oriented j b e a := by
  obtain ⟨e, a, hp, ha, hsmo, he⟩ := hs p
  have hsm := hsmo.self_of_nhds
  have hdet : (fderiv ℝ a (j p)).det ≠ 0 :=
    right_ne_zero_of_mul (show (fderiv ℝ a.symm (a (j p))).det * (fderiv ℝ a (j p)).det ≠ 0
      from (invDet ha hsm).symm ▸ one_ne_zero)
  obtain ⟨m, hm⟩ := normal hb (mem_range_self p)
    (show Flat (range j) a (j p) from ⟨ha, flatImage hj hp ha he⟩)
  have hd : LinearMap.det m.toLinearEquiv.toLinearMap ≠ 0 := by
    exact m.toLinearEquiv.isUnit_det'.ne_zero
  obtain ⟨l, hl⟩ := chooseTan _ (mul_ne_zero hd hdet)
  let L := l.prodCongr m
  let a' := post a L
  have hap : j p ∈ a'.source := ⟨ha, trivial⟩
  have hpos : 0 < (fderiv ℝ a' (j p)).det := by
    rw [show a' = post a (l.prodCongr m) from rfl, detPost l m hsm, mul_assoc]
    exact hl
  have hcont : ContinuousAt (fun z => (fderiv ℝ a' z).det) (j p) :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((smoothPost L hsm).1.continuousAt_fderiv (by simp))
  have hh : ∀ᶠ z in 𝓝 (j p), z ∈ a'.source ∧ Smooth a' z ∧
      0 < (fderiv ℝ a' z).det ∧ ∀ᶠ v in 𝓝 z, Aligned (range j) b a' v :=
    (a'.open_source.eventually_mem hap).and ((hsmo.mono fun _ hz => smoothPost L hz).and
      ((hcont.eventually (lt_mem_nhds hpos)).and (eventually_eventually_nhds.mpr (hm l))))
  have hall := (hj.continuous.continuousAt.eventually hh).and he
  obtain ⟨W, hw, ho, hpw⟩ := _root_.mem_nhds_iff.mp hall
  refine ⟨(post e l).restr W, a', ⟨⟨hp, trivial⟩, mem_interior_iff_mem_nhds.mpr
    (ho.mem_nhds hpw)⟩, ?_⟩
  intro y hy
  obtain ⟨⟨hy', hsy, hdy, hay⟩, hey⟩ := hw (interior_subset hy.2)
  refine ⟨hy', ?_, hsy, hdy, hay⟩
  change (l (a (j y)).1, m (a (j y)).2) = (l (e y), 0)
  simp [hey]

/-- Compare two oriented charts by differentiating the ambient transition. -/
lemma transition {e e' : OpenPartialHomeomorph M E} {a a' : Coord}
    (h : Oriented j b e a) (h' : Oriented j b e' a') {y : E}
    (hy : y ∈ (e.symm.trans e').source) :
    ContDiffAt ℝ ∞ (e.symm.trans e') y ∧ 0 < (fderiv ℝ (e.symm.trans e') y).det := by
  let p := e.symm y
  have hp : p ∈ e.source := e.map_target hy.1
  obtain ⟨ha, he, hc, hd, hs⟩ := h p hp
  obtain ⟨ha', he', hc', hd', hs'⟩ := h' p hy.2
  have h₀ : a (j p) = (y, 0) := he.trans (congrArg (fun v => (v, (0 : ℝ))) (e.right_inv hy.1))
  have h₁ : a.symm (y, 0) = j p := by rw [← h₀, a.left_inv ha]
  let F := a' ∘ a.symm
  have hF : ContDiffAt ℝ ∞ F (y, 0) := by
    rw [← h₀]
    exact (show ContDiffAt ℝ ∞ a' (a.symm (a (j p))) by
      rw [a.left_inv ha]; exact hc'.1).comp _ hc.2
  have hFD : 0 < (fderiv ℝ F (y, 0)).det := by
    have hinv := invDet ha hc
    have hh : 0 < (fderiv ℝ a.symm (a (j p))).det :=
      pos_of_mul_pos_left (hinv.symm ▸ zero_lt_one) hd.le
    unfold F
    rw [← h₀, fderiv_comp _ (by rw [a.left_inv ha]; exact hc'.1.differentiableAt (by simp))
      (hc.2.differentiableAt (by simp)), a.left_inv ha]
    have hmul := mul_pos hd' hh
    unfold ContinuousLinearMap.det at hmul
    rw [← LinearMap.det_comp] at hmul
    exact hmul
  apply tangential hF hFD
  · filter_upwards [(e.symm.trans e').open_source.mem_nhds hy] with u hu
    have hq := h (e.symm u) (e.map_target hu.1)
    have hq' := h' (e.symm u) hu.2
    have eq : a (j (e.symm u)) = (u, 0) := by rw [hq.2.1, e.right_inv hu.1]
    change a' (a.symm (u, 0)) = (e' (e.symm u), 0)
    rw [← eq, a.left_inv hq.1, hq'.2.1]
  · have ht : (y, (0 : ℝ)) ∈ a.target := h₀ ▸ a.map_source ha
    have hlim : Tendsto (fun t : ℝ => (y, t)) (𝓝[>] 0) (𝓝 (y, (0 : ℝ))) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
    have hlim' : Tendsto (fun t : ℝ => a.symm (y, t)) (𝓝[>] 0) (𝓝 (j p)) := by
      rw [← h₁]
      exact (a.symm.continuousAt ht).tendsto.comp hlim
    filter_upwards [hlim.eventually (a.open_target.eventually_mem ht),
      hlim'.eventually hs, hlim'.eventually hs', self_mem_nhdsWithin] with t ht' hz hz' hp'
    have heq := a.right_inv ht'
    have hn : a.symm (y, t) ∉ range j := by
      intro hm
      have hzero := hz.1.mp hm
      rw [heq] at hzero
      exact (ne_of_gt (show 0 < t from hp')) hzero
    exact (hz'.2 hn).mpr ((hz.2 hn).mp (by rw [heq]; exact hp'))

lemma smoothGroupoid {e : OpenPartialHomeomorph E E}
    (he : ContDiffOn ℝ ∞ e e.source) (he' : ContDiffOn ℝ ∞ e.symm e.target) :
    e ∈ contDiffGroupoid ∞ (𝓡 3) := by
  constructor
  · change ContDiffOn ℝ ∞ (id ∘ e ∘ id) (id ⁻¹' e.source ∩ range (id : E → E))
    simpa using he
  · change ContDiffOn ℝ ∞ (id ∘ e.symm ∘ id) (id ⁻¹' e.target ∩ range (id : E → E))
    simpa using he'

lemma orient [CompactSpace M] (hj : IsEmbedding j) (hs : Sliced j) :
    ∃ c : ChartedSpace E M, (letI := c; IsManifold (𝓡 3) ∞ M) ∧
      ∀ e ∈ c.atlas, ∀ e' ∈ c.atlas, ∀ y ∈ (e.symm.trans e').source,
        0 < (fderiv ℝ (e.symm.trans e') y).det := by
  have hc := isCompact_range hj.continuous
  have hr : Regular (range j) := by
    refine ⟨hc.isClosed, ?_⟩
    rintro _ ⟨p, rfl⟩
    obtain ⟨e, a, hp, ha, _, he⟩ := hs p
    exact ⟨a, ha, flatImage hj hp ha he⟩
  obtain ⟨b, hb⟩ := globalSides hr hc
  choose e a hmem hgood using orientAt hj hs hb
  let charts : ChartedSpace E M := ⟨range e, e, hmem, fun x => mem_range_self x⟩
  have htrans (x z : M) : ContDiffOn ℝ ∞ ((e x).symm.trans (e z))
      ((e x).symm.trans (e z)).source := fun _ hy =>
    (transition (hgood x) (hgood z) hy).1.contDiffWithinAt
  refine ⟨charts, ?_, ?_⟩
  · refine { compatible := ?_ }
    rintro _ _ ⟨x, rfl⟩ ⟨z, rfl⟩
    exact smoothGroupoid (htrans x z) (htrans z x)
  · rintro _ ⟨x, rfl⟩ _ ⟨z, rfl⟩ y hy
    exact (transition (hgood x) (hgood z) hy).2

/- A finite union of closed faces of the standard simplex is compact. -/
lemma compactRealization (code : TriangulationCode) : CompactSpace (Realization code) := by
  let T := Fin code.1 → ℝ
  let F := fun s : List ℕ => {x : T | ∀ i, x i ≠ 0 → i.val ∈ s}
  have hf (s : List ℕ) : IsClosed (F s) := by
    have he : F s = ⋂ i : Fin code.1, ⋂ (_ : i.val ∉ s), {x : T | x i = 0} := by
      ext x
      simp only [F, mem_ofPred_eq, mem_iInter]
      exact forall_congr' fun _ => by tauto
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  let U := {x : T | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∃ s ∈ code.2, ∀ i, x i ≠ 0 → i.val ∈ s}
  have hu : IsClosed U := by
    have he : U = (Ici (0 : T)) ∩ ({x : T | (∑ i, x i) = 1} ∩ ⋃ s ∈ {s | s ∈ code.2}, F s) := by
      ext x
      simp only [U, F, mem_inter_iff, mem_iUnion, mem_ofPred_eq, mem_Ici, exists_prop]
      rfl
    rw [he]
    refine isClosed_Ici.inter ((isClosed_eq ?_ continuous_const).inter
      ((List.finite_toSet code.2).isClosed_biUnion fun i _ => hf i))
    exact continuous_finsetSum _ fun i _ => continuous_apply i
  have hb : U ⊆ Icc (0 : T) (1 : T) := by
    intro x hx
    refine ⟨hx.1, fun i => ?_⟩
    exact (Finset.single_le_sum (f := x) (fun j _ => hx.1 j) (Finset.mem_univ i)).trans
      hx.2.1.le
  exact isCompact_iff_compactSpace.mp (isCompact_Icc.of_isClosed_subset hu hb)

end Hypersurface

open Hypersurface

theorem OMA.solution : OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R1.H1 := by
  intro code _ he
  obtain ⟨c, sm, f, hf⟩ := he
  let := c
  let := sm
  let := compactRealization code
  obtain ⟨j, hj, hs⟩ := project hf
  exact orient hj hs
