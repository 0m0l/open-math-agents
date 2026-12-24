import OMAStatements.S_mo_381051

/-!
# Partial linearization with a single surviving homotopy group
Source: https://mathoverflow.net/questions/381051/structures-between-pl-and-smooth
Credit: @Cameron-Lyons

This makes precise the codimension-nine suggestion by user171227 in
the source discussion. We give a tangential structure, as opposed to
postulating a new differentiability class for coordinate changes.

Take an ordered face-to-face cubulation of a PL manifold, for example
the cubical subdivision of a triangulation. In every cube delete the
union of the flats on which nine specified coordinates equal 1/2.
Include all choices of nine. These closed polyhedra agree on faces:
in the cubical dual decomposition this is the skeleton of codimension
at least nine. On the open complement give the stable tangent PL
microbundle a real vector bundle reduction, with the identification as
part of the data. One works stably, so that the tangent directions of a
parameter cube are harmless trivial summands. Use exactly the same rule
on products with cubes, counting the parameter coordinates as well.
Forgetting gives PL data, and a smoothing induces a reduction everywhere.
This description is by partial bundle data on an actual open set.

Here is a classifying model and the check on cubulations. Use the usual
reduction fibration p : E → B, the mapping-path replacement of BO → BPL.
The external smoothing input is the standard interpretation of its lifts
as stable reductions (Hirsch–Mazur, Smoothings of Piecewise Linear
Manifolds) and that F = PL/O is 6-connected with π₇ F = Θ₇ = ℤ/28
(Hirsch–Mazur and Kervaire–Milnor, Groups of homotopy spheres I).
See also the discussion of PL/O and the fibration in §18.1 of
https://www.maths.gla.ac.uk/~mpowell/topological-manifolds-lecture-notes.pdf .

An m-cube of BC is an ordinary cube in B with a continuous lift over
kept m. Face and degeneracy maps are restrictions and projections.
Cubical connections also work, since a minimum or maximum equal to 1/2
uses at least one midpoint coordinate of the input. Thus there are
natural maps Sing(BO) ≃ Sing(E) → BC → Sing(B). Over a cubical complex
with a given PL bundle, compatible cubes glue to a lift exactly on the
specified complement, by locally finite closed pasting. The same applies
to concordances, with the cubical tensor interval. In particular the
construction recovers the homotopy-invariant lifting problem over the
ordinary space, independently of the chosen cubulation: all cubical
sets are cofibrant and the displayed projection is a Kan fibration,
as proved by fills. One may equivalently use a common cubulation of a
PL cylinder relative to its ends. No compatibility of midpoint loci
under arbitrary subdivision is required.

For a horn normalize the missing face to first coordinate 1 by reflection
and permutation. Compatible data paste on walls n false. At low dimensions
project onto the horn from the exterior point (2,1/2,...,1/2). At higher
dimensions use signed radial projection from the center, clipping the
first coordinate at the top. Its only possible undefined points would
have all n transverse coordinates equal to 1/2 and have already been
removed. For a full boundary in total dimension at least nine the usual
central projection works. To extend a partial lift over a nonconstant
base cube, move from the projected point to the given point with all
coordinates traveling at unit speed until they arrive. Lift the base
homotopy and evaluate at the arrival time. This time vanishes on the
prescribed faces, so even arbitrary homotopy lifting preserves the data.

The fiber over a vertex consists of maps from kept m to F. Based
homotopy is exactly concordant, using the good subset of the prism.
The ordinary cubical singular fiber maps to it by restriction, identically
through dimension eight. Thus in degree seven the multiplication is the
usual one, by naturality. The label in typeK checks this also for explicit
concatenation. All higher groups vanish since one can fill every boundary
in those dimensions. For the cubical interpretation and passage to
realization see D. Carranza and C. Kapulkin, Homotopy groups of cubical
sets, https://arxiv.org/abs/2202.03511 , Theorems 3.20, 3.24 and 3.25.
Consequently the homotopy fiber PL/C has type K(ℤ/28,7).
-/

namespace OMA.S_mo_381051

open Filter Function Set Metric Topology
open scoped Classical unitInterval Topology Topology.Homotopy

noncomputable section

/-! ## Clipped radial coordinates -/

def clip : ℝ → I := projIcc 0 1 zero_le_one

lemma clip_cont : Continuous clip := continuous_projIcc

@[simp] lemma clip_val (x : I) : clip x = x := projIcc_val _ x

lemma clip_bot {x} (h : x ≤ 0) : clip x = 0 := projIcc_of_le_left _ h
lemma clip_top {x} (h : 1 ≤ x) : clip x = 1 := projIcc_of_right_le _ h

lemma clip_mid {x} (h : (clip x : ℝ) = 1 / 2) : x = 1 / 2 := by
  by_cases hl : x ≤ 0
  · rw [clip_bot hl] at h
    norm_num at h
  by_cases hu : 1 ≤ x
  · rw [clip_top hu] at h
    norm_num at h
  simpa only [clip,coe_projIcc,min_eq_right (le_of_not_ge hu),
    max_eq_right (le_of_not_ge hl)] using h

def stretch (c w : ℝ) (t : I) := clip (c + (t.val - c) / w)

@[simp] lemma stretch_one (c : ℝ) (t : I) : stretch c 1 t = t := by
  simp [stretch]

lemma stretch_mid {w : ℝ} (hw : 0 < w) {t : I}
    (h : (stretch (1/2) w t : ℝ) = 1 / 2) : (t : ℝ) = 1 / 2 := by
  have e := clip_mid h
  have he : (t.val - 1/2) / w = 0 := by linarith
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right hw.ne')

lemma hit_end {t : I} {w : ℝ} (hw : 0 < w) (he : w = |2 * t.val - 1|) :
    stretch (1/2) w t = 0 ∨ stretch (1/2) w t = 1 := by
  rcases le_total 0 (2 * t.val - 1) with h|h
  · rw [abs_of_nonneg h] at he
    right
    apply clip_top
    rw [← sub_le_iff_le_add',le_div_iff₀ hw]
    rw [he]
    linarith
  · rw [abs_of_nonpos h] at he
    left
    apply clip_bot
    rw [← le_sub_iff_add_le',div_le_iff₀ hw,he]
    linarith

/-! ## The denominator for boxes with or without the top face -/

section

variable {n : ℕ} {b : Bool} {u : Prism n}

/-- Use an exterior pole for horns of total dimension at most nine. -/
def pole (n : ℕ) (b : Bool) : ℝ := if b = true ∨ 8 < n then 1/2 else 2

lemma pole_pos (n b) : 0 < pole n b := by unfold pole; split <;> norm_num

def score (b : Bool) (u : Prism n) : Option (Fin n) → ℝ
  | none => if b then |2 * u.1.val - 1| else 1 - u.1.val / pole n b
  | some i => |2 * (u.2 i).val - 1|

def scale (b : Bool) (u : Prism n) :=
  Finset.univ.sup' Finset.univ_nonempty (score b u)

lemma below_scale (b) (u : Prism n) (i) : score b u i ≤ scale b u :=
  Finset.le_sup' _ (Finset.mem_univ _)

lemma extreme (b) (u : Prism n) : ∃ i, scale b u = score b u i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (score b u)
  exact ⟨i,hi⟩

lemma scale_cont (n b) : Continuous (scale (n := n) b) := by
  apply Continuous.finset_sup'_apply (f := fun i u => score b u i)
  rintro (_|i) _
  · cases b <;> simp only [score,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  · simp only [score]
    fun_prop

lemma coord_bound (a : I) : |2 * a.val - 1| ≤ 1 :=
  abs_le.mpr ⟨by linarith [a.2.1],by linarith [a.2.2]⟩

lemma scale_le_one (b) (u : Prism n) : scale b u ≤ 1 := by
  obtain ⟨_|i,h⟩ := extreme b u
  · rw [h,score]
    split
    · exact coord_bound _
    · exact sub_le_self _ (div_nonneg u.1.2.1 (pole_pos _ _).le)
  · rw [h]
    exact coord_bound _

end

/-! ## The pole does not obstruct the construction -/

section

variable {n : ℕ} {b : Bool} {u : Prism n}

lemma scale_pos (hb : b = true → 8 ≤ n) (hu : u ∈ good n) : 0 < scale b u := by
  by_contra! h
  have he : centers u.2 = univ := by
    apply eq_univ_of_forall
    intro i
    have hi := (below_scale b u (some i)).trans h
    rw [score,abs_nonpos_iff] at hi
    change (u.2 i).val = 1 / 2
    linarith
  obtain ⟨h₁,h₂⟩ := hu
  change (centers u.2).ncard ≤ 8 at h₁
  rw [he,ncard_univ,Nat.card_fin] at h₁ h₂
  have ht := (below_scale b u none).trans h
  cases b with
  | false =>
    simp only [score,pole,Bool.false_eq_true, false_or, not_lt.mpr h₁,↓reduceIte] at ht
    linarith [u.1.2.2]
  | true =>
    rw [score,if_pos rfl,abs_nonpos_iff] at ht
    exact (not_lt.mpr (hb rfl)) (h₂ (by linarith))

lemma one_on_walls (hu : u ∈ walls n b) : scale b u = 1 := by
  apply le_antisymm (scale_le_one b u)
  rcases hu.2 with h|⟨i,h⟩|⟨hb,h⟩
  · apply le_trans _ (below_scale b u none)
    cases b <;> norm_num [score,h]
  · apply le_trans _ (below_scale b u (some i))
    rcases h with h|h <;> norm_num [score,h]
  · apply le_trans _ (below_scale b u none)
    norm_num [score,h,hb]

end

/-! ## A continuous projection onto the requested faces -/

section

variable {n : ℕ} {b : Bool} {u : Prism n}

def project (b : Bool) (u : Prism n) : Prism n :=
  (stretch (pole n b) (scale b u) u.1,
   fun i => stretch (1/2) (scale b u) (u.2 i))

lemma project_cont (hb : b = true → 8 ≤ n) :
    ContinuousOn (project (n := n) b) (good n) := by
  have hs : ∀ v ∈ good n, scale b v ≠ 0 := fun _ hv => (scale_pos hb hv).ne'
  have hc := clip_cont
  have hs' := scale_cont n b
  unfold project stretch
  fun_prop (disch := assumption)

lemma project_eq : EqOn (project b) id (walls n b) := by
  intro z hz
  simp [project,one_on_walls hz]

lemma on_face (hb : b = true → 8 ≤ n) (hu : u ∈ good n) :
    (project b u).1 = 0 ∨ (project b u).2 ∈ Cube.boundary (Fin n) ∨
      (b = true ∧ (project b u).1 = 1) := by
  have hw := scale_pos hb hu
  obtain ⟨_|i,hi⟩ := extreme b u
  · cases b with
    | true =>
      have he := hit_end hw (show scale true u = |2 * u.1.val - 1| from hi)
      have hp : pole n true = 1/2 := if_pos (Or.inl rfl)
      unfold project
      simp only [hp]
      exact he.imp_right fun h => Or.inr ⟨trivial,h⟩
    | false =>
      left
      have hc := pole_pos n false
      change scale false u = 1 - u.1.val / pole n false at hi
      have h' := (div_eq_iff hc.ne').mp (show u.1.val / pole n false =
        1 - scale false u by linarith)
      apply clip_bot
      rw [← le_sub_iff_add_le',div_le_iff₀ hw]
      linarith
  · exact Or.inr (Or.inl ⟨i,hit_end hw (t := u.2 i) hi⟩)

end

/-! ## Projection preserves the retained set -/

section

variable {n : ℕ} {b : Bool} {u : Prism n}

lemma centers_le (x : Q n) : (centers x).ncard ≤ n := by
  simpa only [Nat.card_fin] using ncard_le_card (centers x)

lemma centers_lt {x : Q n} (h : x ∈ Cube.boundary (Fin n)) : (centers x).ncard < n := by
  obtain ⟨i,hi⟩ := h
  have hn : i ∉ centers x := by
    change (x i : ℝ) ≠ 1/2
    rcases hi with e|e <;> norm_num [e]
  have he := ncard_lt_ncard ((ssubset_iff_of_subset (subset_univ _)).mpr
    ⟨i,mem_univ _,hn⟩)
  simpa only [ncard_univ,Nat.card_fin] using he

lemma project_maps (hb : b = true → 8 ≤ n) :
    MapsTo (project b) (good n) (walls n b) := by
  intro z hz
  have hw := scale_pos hb hz
  have hc : centers (project b z).2 ⊆ centers z.2 :=
    fun _ h => stretch_mid hw h
  have hsize := ncard_le_ncard hc
  have face := on_face hb hz
  refine ⟨⟨hsize.trans hz.1,?_⟩,face⟩
  intro h
  by_cases hn : 8 < n
  · change (stretch (pole n b) _ _ : ℝ) = _ at h
    rw [pole,if_pos (Or.inr hn)] at h
    exact lt_of_le_of_lt hsize (hz.2 (stretch_mid hw h))
  · rcases face with e|e|⟨_,e⟩
    · rw [e] at h
      norm_num at h
    · exact lt_of_lt_of_le (centers_lt e) (not_lt.mp hn)
    · rw [e] at h
      norm_num at h

lemma retract_box (n) (b : Bool) (hb : b = true → 8 ≤ n) :
    ∃ r : Prism n → Prism n, ContinuousOn r (good n) ∧
      MapsTo r (good n) (walls n b) ∧ EqOn r id (walls n b) :=
  ⟨project b,project_cont hb,project_maps hb,project_eq⟩

end

/-! ## A continuous motion whose arrival time vanishes on fixed points -/

section

variable {n : ℕ} {b : Bool} {u : Prism n}

/-- Move each coordinate at speed one, stopping as it arrives. -/
def move (x y s : I) : I := clip (max (x.val - s.val) (min (x.val + s.val) y.val))

@[simp] lemma move_start (x y) : move x y 0 = x := by
  simp [move]

lemma move_finish {x y : I} {d : ℝ} (hd : dist x y ≤ d) : move x y (clip d) = y := by
  have h : |x.val - y.val| ≤ (clip d).val := by
    rw [Subtype.dist_eq,Real.dist_eq] at hd
    exact le_max_of_le_right (le_min
      (abs_le.mpr ⟨by linarith [x.2.1,y.2.2],by linarith [x.2.2,y.2.1]⟩) hd)
  obtain ⟨hl,hr⟩ := abs_le.mp h
  have hf : y.val ≤ x.val + (clip d).val := by linarith
  have he : x.val - (clip d).val ≤ y.val := by linarith
  rw [move,min_eq_right hf,max_eq_right he,clip_val]

def travel (x y : Prism n) (s : I) : Prism n :=
  (move x.1 y.1 s,fun i => move (x.2 i) (y.2 i) s)

@[simp] lemma travel_start (x y : Prism n) : travel x y 0 = x := by
  simp [travel]

lemma travel_finish (x y : Prism n) : travel x y (clip (dist x y)) = y := by
  apply Prod.ext
  · exact move_finish (by rw [Prod.dist_eq]; exact le_max_left _ _)
  · funext i
    apply move_finish
    rw [Prod.dist_eq]
    exact le_max_of_le_right (dist_le_pi_dist x.2 y.2 i)

@[simp] lemma travel_time_self (x : Prism n) : clip (dist x x) = 0 := by
  rw [dist_self]
  exact clip_bot le_rfl

end

/-! ## Relative filling over an arbitrary base cube -/

section

variable {n : ℕ} {b : Bool} {u : Prism n}

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

lemma lift_box (hp : lifting p) (hb : b = true → 8 ≤ n) : fills p n b := by
  obtain ⟨r,hr,hrm,hid⟩ := retract_box n b hb
  intro f a hf ha he
  let g (x : good n) := r x.1
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp hr
  have hclip := clip_cont
  let H (z : good n × I) := f (travel (g z.1) z.1.1 z.2)
  have hc : Continuous H := by
    unfold H travel move
    fun_prop
  obtain ⟨G,hG,hG₀,hG'⟩ := hp.2 (good n) H (a ∘ g) hc
    (ha.comp_continuous hg (fun z => hrm z.2)) (by
      intro z
      rw [show H (z,0) = f (g z) from congrArg f (travel_start _ _)]
      exact he (hrm z.2))
  let time (z : good n) := clip (dist (g z) z.1)
  let V (z : good n) := G (z,time z)
  have hV : Continuous V := by unfold V time; fun_prop
  let v (x : Prism n) := if h : x ∈ good n then V ⟨x,h⟩ else a x
  have hv (x) (h : x ∈ good n) : v x = V ⟨x,h⟩ := dif_pos h
  refine ⟨v,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, show (good n).domRestrict v = V from
      funext fun x => hv _ x.2]
    exact hV
  · intro x hx
    let z : good n := ⟨x,hx⟩
    rw [comp_apply,hv x hx]
    exact (hG' (z,time z)).trans (congrArg f (travel_finish _ _))
  · intro x hx
    let z : good n := ⟨x,hx.1⟩
    have ez : g z = x := hid hx
    have ht : time z = 0 := by
      change clip (dist (g z) x) = 0
      rw [ez,travel_time_self]
    rw [hv x hx.1]
    change G (z,time z) = _
    rw [ht,hG₀,comp_apply,ez]

end

/-! ## Coning a complete boundary in total dimension at least nine -/

section

variable {F : Type} [TopologicalSpace F] {x : F} {n : ℕ} {u v : Q n → F}

def shell (u v : Q n → F) (z : Prism n) := if z.1 = 1 then v z.2 else u z.2

lemma shell_cont (hu : based x n u) (hv : based x n v) :
    ContinuousOn (shell u v) (walls n true) := by
  have hm : MapsTo Prod.snd (walls n true) (kept n) := fun _ h => h.1.1
  intro z hz
  by_cases he : z.1 = 1
  · apply (hv.1.comp continuous_snd.continuousOn hm _ hz).congr_of_eventuallyEq_of_mem _ hz
    have hn : Prod.fst z ≠ (0 : I) := by simp [he]
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (continuous_fst.continuousAt.eventually_ne hn)]
      with a ha hne
    change shell u v a = v a.2
    rw [shell]
    split
    · rfl
    · rcases ha.2 with e|h|⟨_,e⟩
      · contradiction
      · exact (hu.2 _ ha.1.1 h).trans (hv.2 _ ha.1.1 h).symm
      · contradiction
  · apply (hu.1.comp continuous_snd.continuousOn hm _ hz).congr_of_eventuallyEq_of_mem _ hz
    have hn : Prod.fst z ≠ (1 : I) := he
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (continuous_fst.continuousAt.eventually_ne hn)] with a ha
    exact if_neg ha

lemma high (hn : 8 ≤ n) (hu : based x n u) (hv : based x n v) :
    concordant x n u v := by
  obtain ⟨r,hr,hm,he⟩ := retract_box n true (fun _ => hn)
  refine ⟨shell u v ∘ r, (shell_cont hu hv).comp hr hm,?_,?_⟩
  · intro y hy
    have hb : (0,y) ∈ walls n true :=
      ⟨⟨hy,by norm_num⟩,Or.inl rfl⟩
    have ht : (1,y) ∈ walls n true :=
      ⟨⟨hy,by norm_num⟩,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
    simp [he hb,he ht,shell]
  · intro z hz hb
    have h : z ∈ walls n true := ⟨hz,Or.inr (Or.inl hb)⟩
    rw [comp_apply,he h,id_eq,shell]
    split
    · exact hv.2 _ hz.1 hb
    · exact hu.2 _ hz.1 hb

end

/-! ## Agreement with ordinary based homotopy through degree seven -/

section

variable {F : Type} [TopologicalSpace F] {x : F} {n : ℕ} {u v : Q n → F}

lemma kept_all (hn : n ≤ 8) : kept n = univ :=
  eq_univ_of_forall fun y => (centers_le y).trans hn

lemma good_all (hn : n ≤ 7) : good n = univ :=
  eq_univ_of_forall fun z => ⟨(centers_le z.2).trans (by omega),
    fun _ => lt_of_le_of_lt (centers_le z.2) (by omega)⟩

lemma ordinary (hn : n ≤ 8) (hu : based x n u) :
    ∃ a : GenLoop (Fin n) F x, u = a := by
  obtain ⟨hc,he⟩ := hu
  rw [kept_all hn, continuousOn_univ] at hc
  rw [kept_all hn] at he
  exact ⟨⟨⟨u,hc⟩, fun y hy => he y (mem_univ _) hy⟩,rfl⟩

lemma low (hn : n ≤ 7) (a b : GenLoop (Fin n) F x) :
    concordant x n a b ↔ (⟦a⟧ : π_ n F x) = ⟦b⟧ := by
  rw [Quotient.eq]
  change _ ↔ a.1.HomotopicRel b.1 (Cube.boundary (Fin n))
  constructor
  · rintro ⟨H,hc,he,hr⟩
    rw [good_all hn,continuousOn_univ] at hc
    rw [kept_all (by omega : n ≤ 8)] at he
    rw [good_all hn] at hr
    refine ⟨⟨⟨⟨H,hc⟩,fun y => (he y (mem_univ _)).1,
      fun y => (he y (mem_univ _)).2⟩,?_⟩⟩
    intro t y hy
    exact (hr (t,y) (mem_univ _) hy).trans (a.2 y hy).symm
  · rintro ⟨H⟩
    exact ⟨H,H.continuous.continuousOn,fun y _ =>
      ⟨H.toHomotopy.apply_zero y,H.toHomotopy.apply_one y⟩,
      fun z _ hz => (H.eq_fst z.1 hz).trans (a.2 _ hz)⟩

end

/-! ## The cyclic label and compatibility with concatenation -/

section

variable {F : Type} [TopologicalSpace F] {x : F} {n : ℕ} {u v : Q n → F}

lemma classify (hl : ∀ n, n < 7 → Subsingleton (π_ n F x))
    (e : π_ 7 F x ≃* Theta) : typeK x := by
  refine ⟨?_,fun _ h => ordinary (by decide) h,?_⟩
  · intro m hn a b ha hb
    by_cases hm : 8 ≤ m
    · exact high hm ha hb
    obtain ⟨c,rfl⟩ := ordinary (by omega) ha
    obtain ⟨d,rfl⟩ := ordinary (by omega) hb
    exact (low (by omega) c d).mpr ((hl m (by omega)).elim _ _)
  · let L (a : GenLoop (Fin 7) F x) := e ⟦a⟧
    refine ⟨L,?_,?_,?_⟩
    · intro c
      obtain ⟨q,hq⟩ := e.surjective c
      obtain ⟨a,rfl⟩ := Quotient.exists_rep q
      exact ⟨a,hq⟩
    · intro a b
      unfold L
      rw [← HomotopyGroup.mul_spec, mul_comm]
      exact e.map_mul ⟦b⟧ ⟦a⟧
    · intro a b
      exact (low (by decide) a b).trans e.injective.eq_iff.symm

end

end

end OMA.S_mo_381051

open OMA.S_mo_381051

theorem OMA.solution : type_of% @OMA.S_mo_381051.main := by
  refine ⟨retract_box,?_,fun _ _ y => classify (x := y)⟩
  intro _ _ _ _ p hp n
  exact ⟨lift_box hp (by simp),fun hn => lift_box hp (fun _ => hn)⟩
