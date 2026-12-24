import OMAStatements.S_mo_32955

/-!
# Compact metric profiles at generic points are group balls

Astra (OpenAI Codex), 12 December 2026. AI-generated proof.
Question by Marius Buliga, MathOverflow 32955. Statement credited to
@EHRobinson. The registered existence claim is false.

In fact the result holds on a residual set in every Baire metric space.
See Profiles.residual_balls for the stronger, marked conclusion.

1. Code small balls by finite metric data to find many good nearby centers.
2. In a metric ultralimit the closed balls at all centers and radii are
   copies of the profile. To handle the boundary, use slightly larger radii
   and surjectivity of isometric self-embeddings of compact spaces.
3. The resulting proper space admits similarities between arbitrary
   centers at every positive ratio. We prove the group consequence of
   Le Donne and Nicolussi Golo, Metric Lie groups admitting dilations,
   arXiv:1901.02559, Theorem E, directly, without the Lie classification.
4. Orthogonal characters detect the identity in the compact stabilizer.
   They are unchanged by dilation conjugacy, by local constancy on the
   positive half-line. Take an ultralimit of shrinking conjugations.
   The kernel of this homomorphism acts simply transitively.
-/

noncomputable section

/-!
# Nearby centers with almost the same compact profile

A countable coding and a Baire argument. The classes need have no
measurability or continuity. Only their closures enter the Baire step.
-/
namespace Profiles
open Set Metric Filter Topology OMA.S_mo_32955

def Close {A B : Type} (a : A) (b : B) (d : A → A → ℝ) (e : B → B → ℝ)
    (ε : ℝ) : Prop :=
  ∃ R : A → B → Prop, R a b ∧ (∀ x, ∃ y, R x y) ∧ (∀ y, ∃ x, R x y) ∧
    ∀ x x' y y', R x y → R x' y' → |d x x' - e y y'| < ε

variable {A B C : Type} {a : A} {b : B} {c : C}
  {d : A → A → ℝ} {e : B → B → ℝ} {f : C → C → ℝ} {ε η : ℝ}

theorem Close.symm (h : Close a b d e ε) : Close b a e d ε := by
  obtain ⟨R,o,L,H,D⟩ := h
  exact ⟨fun y x => R x y,o,H,L,fun y y' x x' p q =>
    (abs_sub_comm ..).trans_lt (D x x' y y' p q)⟩

theorem Close.trans (h : Close a b d e ε) (k : Close b c e f η) :
    Close a c d f (ε+η) := by
  obtain ⟨R,o,L,H,D⟩ := h
  obtain ⟨S,o',L',H',D'⟩ := k
  refine ⟨fun x z => ∃ y, R x y ∧ S y z,⟨b,o,o'⟩,?_,?_,?_⟩
  · intro x
    obtain ⟨y,hy⟩ := L x
    obtain ⟨z,hz⟩ := L' y
    exact ⟨z,y,hy,hz⟩
  · intro z
    obtain ⟨y,hy⟩ := H' z
    obtain ⟨x,hx⟩ := H y
    exact ⟨x,y,hx,hy⟩
  · rintro x u z v ⟨y,hx,hz⟩ ⟨w,hu,hv⟩
    exact lt_of_le_of_lt (abs_sub_le (d x u) (e y w) (f z v))
      (add_lt_add (D _ _ _ _ hx hu) (D' _ _ _ _ hz hv))

theorem Close.mono (h : Close a b d e ε) (k : ε ≤ η) : Close a b d e η := by
  obtain ⟨R,o,L,H,D⟩ := h
  exact ⟨R,o,L,H,fun _ _ _ _ p q => (D _ _ _ _ p q).trans_le k⟩

abbrev Code := Σ n : ℕ, Fin (n+1) → Fin (n+1) → ℕ

def table (p : Code) (δ : ℝ) (i j : Fin (p.1+1)) : ℝ := p.2 i j * δ

theorem finiteCode {T : Type} [MetricSpace T] [CompactSpace T] (o : T)
    (hε : 0 < ε) :
    ∃ p : Code, Close o (0 : Fin (p.1+1)) dist (table p ε) (3*ε) := by
  obtain ⟨s,_,hs,hcov⟩ := isCompact_univ.finite_cover_balls (X:=T) hε
  let _ := hs.fintype
  let n := Fintype.card s
  let pt : Fin (n+1) → T := Fin.cons (α:=fun _ => T) o
    (fun i => ((Fintype.equivFin s).symm i).val)
  let p : Code := ⟨n,fun i j => ⌊dist (pt i) (pt j) / ε⌋₊⟩
  have tab (i j : Fin (n+1)) :
      table p ε i j ≤ dist (pt i) (pt j) ∧ dist (pt i) (pt j) < table p ε i j + ε := by
    have lo := (le_div_iff₀ hε).mp (Nat.floor_le
      (div_nonneg (dist_nonneg (x:=pt i) (y:=pt j)) hε.le))
    have hi := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one (dist (pt i) (pt j) / ε))
    rw [add_mul,one_mul] at hi
    exact ⟨lo,hi⟩
  refine ⟨p,fun x i => dist x (pt i) < ε,?_,?_,?_,?_⟩
  · simpa [pt] using hε
  · intro x
    obtain ⟨u,hu,hx⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
    refine ⟨((Fintype.equivFin s) ⟨u,hu⟩).succ,?_⟩
    simpa [pt] using (mem_ball.mp hx)
  · exact fun i => ⟨pt i,by simpa using hε⟩
  · intro x y i j hx hy
    obtain ⟨lo,hi⟩ := tab i j
    have hxy := dist_triangle4_right x y (pt i) (pt j)
    have hij := dist_triangle4_right (pt i) (pt j) x y
    rw [dist_comm (pt i) x,dist_comm (pt j) y] at hij
    rw [abs_lt]
    constructor <;> linarith

def step (n : ℕ) : ℝ := 1 / (n+1:ℝ)

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

variable {X T : Type} [MetricSpace X] [MetricSpace T]

def Model {B : Type} (x : X) (r : ℝ) (hr : 0 < r) (o : B)
    (d : B → B → ℝ) (ε : ℝ) :=
  Close (⟨x,mem_closedBall_self hr.le⟩ : closedBall x r) o
    (fun u v => dist u v / r) d ε

def ClassAt (X : Type) [MetricSpace X] (k : ℕ) (c : Code × ℕ) : Set X :=
  {x | ∀ r : ℝ, ∀ hr : 0 < r, r < step c.2 →
    Model x r hr (0 : Fin (c.1.1+1)) (table c.1 (step k)) (4 * step k)}

theorem coded [CompactSpace T] {x : X} {o : T} (h : TangentProfile x o) (k : ℕ) :
    ∃ c, x ∈ ClassAt X k c := by
  obtain ⟨p,hp⟩ := finiteCode o (step_pos k)
  obtain ⟨δ,hδ,H⟩ := h _ (step_pos k)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨(p,n),?_⟩
  intro r hr hlt
  have e : Model x r hr o dist (step k) := H r hr (hlt.trans hn)
  exact (Close.trans e hp).mono (by linarith)

def RegularAt (x : X) : Prop :=
  ∀ k c, x ∈ ClassAt X k c → x ∈ interior (closure (ClassAt X k c))

theorem generic_residual [BaireSpace X] : {x : X | RegularAt x} ∈ residual X := by
  let good (s : Set X) := (closure s)ᶜ ∪ interior (closure s)
  have d (s : Set X) : Dense (good s) := by
    apply dense_iff_inter_open.mpr
    intro V hV hn
    by_cases sub : V ⊆ closure s
    · obtain ⟨x,hx⟩ := hn
      exact ⟨x,hx,.inr (interior_maximal sub hV hx)⟩
    · obtain ⟨x,hx,h⟩ := not_subset.mp sub
      exact ⟨x,hx,.inl h⟩
  have g : Dense (⋂ i : ℕ × (Code × ℕ), good (ClassAt X i.1 i.2)) :=
    dense_iInter_of_isOpen
      (fun _ => isClosed_closure.isOpen_compl.union isOpen_interior) (fun _ => d _)
  apply mem_residual.mpr
  refine ⟨_,?_,?_,g⟩
  case refine_2 => exact IsGδ.iInter fun _ =>
    (isClosed_closure.isOpen_compl.union isOpen_interior).isGδ
  intro x hx k c h
  exact (mem_iInter.mp hx (k,c)).resolve_left (fun he => he (subset_closure h))

theorem generic [BaireSpace X] : Dense {x : X | RegularAt x} := by
  obtain ⟨_,sub,_,d⟩ := mem_residual.mp (generic_residual (X:=X))
  exact d.mono sub

/-- An arbitrarily slightly perturbed center admits the same small-scale model. -/
def Nearby (x : X) (o : T) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ y : X, dist y x < δ → ∀ η : ℝ, 0 < η →
    ∃ w : X, dist y w < η ∧ ∀ r : ℝ, ∀ hr : 0 < r, r < δ →
      Model w r hr o dist ε

theorem nearby [CompactSpace T] {x : X} {o : T}
    (g : RegularAt x) (h : TangentProfile x o) : Nearby x o := by
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < ε/9 by positivity)
  change step k < ε/9 at hk
  obtain ⟨c,hc⟩ := coded h k
  obtain ⟨s,hs,hb⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds (g k c hc))
  obtain ⟨t,ht,H⟩ := h _ (step_pos k)
  refine ⟨min s (min t (step c.2)),lt_min hs (lt_min ht (step_pos _)),?_⟩
  intro y hy η hη
  have hcy := interior_subset (hb (mem_ball.mpr (lt_min_iff.mp hy).1))
  obtain ⟨w,hw,hw'⟩ := Metric.mem_closure_iff.mp hcy η hη
  refine ⟨w,hw',?_⟩
  intro r hr hlt
  obtain ⟨ht',hn⟩ := lt_min_iff.mp (lt_min_iff.mp hlt).2
  have base : Model x r hr o dist (step k) := H r hr ht'
  exact (Close.trans (Close.trans (hw r hr hn) (Close.symm (hc r hr hn))) base).mono
    (by linarith)

end Profiles

/-!
# A pointed metric limit on a sequence of scales

Keep sequences bounded at the chosen scale along a nonprincipal
ultrafilter. Identify sequences at limiting distance zero.
-/
namespace Profiles
open Filter Topology Set Metric

abbrev uf : Ultrafilter ℕ := Ultrafilter.of atTop
abbrev large : Filter ℕ := uf

theorem smallStep : Tendsto step large (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le atTop)

theorem cluster {Y : Type} [TopologicalSpace Y] {s : Set Y} (hs : IsCompact s)
    {f : ℕ → Y} (h : ∀ᶠ n in large, f n ∈ s) :
    ∃ y ∈ s, Tendsto f large (𝓝 y) := by
  obtain ⟨y,hy,hu⟩ := hs.ultrafilter_le_nhds' (uf.map f) h
  exact ⟨y,hy,hu⟩

structure Scale (X : Type) where
  x : X
  r : ℕ → ℝ
  pos : ∀ n, 0 < r n

variable {X T : Type} [MetricSpace X] [MetricSpace T]

namespace Scale
variable (S : Scale X)

def D (n : ℕ) (x y : X) : ℝ := dist x y / S.r n

theorem Dcomm (n : ℕ) (x y : X) : S.D n x y = S.D n y x := by
  unfold D
  rw [dist_comm]

theorem Dpos (n : ℕ) (x y : X) : 0 ≤ S.D n x y :=
  div_nonneg dist_nonneg (S.pos n).le

theorem Dtri (n : ℕ) (x y z : X) : S.D n x z ≤ S.D n x y + S.D n y z := by
  unfold D
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle ..) (S.pos n).le

structure Stream where
  f : ℕ → X
  bound : ∃ C : ℝ, ∀ᶠ n in large, S.D n (f n) S.x ≤ C

theorem limExists (u v : S.Stream) :
    ∃ d : ℝ, Tendsto (fun n => S.D n (u.f n) (v.f n)) large (𝓝 d) := by
  obtain ⟨a,hu⟩ := u.bound
  obtain ⟨b,hv⟩ := v.bound
  have bd : ∀ᶠ n in large, S.D n (u.f n) (v.f n) ∈ Set.Icc 0 (a+b) := by
    filter_upwards [hu,hv] with n h k
    refine ⟨S.Dpos ..,(S.Dtri n _ S.x _).trans (add_le_add h ?_)⟩
    rwa [S.Dcomm]
  obtain ⟨d,_,hd⟩ := cluster isCompact_Icc bd
  exact ⟨d,hd⟩

def L (u v : S.Stream) := (S.limExists u v).choose

theorem limD (u v : S.Stream) :
    Tendsto (fun n => S.D n (u.f n) (v.f n)) large (𝓝 (S.L u v)) :=
  (S.limExists u v).choose_spec

instance : PseudoMetricSpace S.Stream where
  dist := S.L
  dist_self u := by
    apply tendsto_nhds_unique (S.limD u u)
    simp [D]
  dist_comm u v := by
    apply tendsto_nhds_unique (S.limD u v)
    exact (S.limD v u).congr' (.of_forall fun n => S.Dcomm ..)
  dist_triangle u v w :=
    le_of_tendsto_of_tendsto (S.limD u w) ((S.limD u v).add (S.limD v w))
      (.of_forall fun _ => S.Dtri ..)

abbrev Space := SeparationQuotient S.Stream
abbrev point (v : S.Stream) : S.Space := SeparationQuotient.mk v

instance : Nonempty S.Space :=
  ⟨S.point ⟨fun _ => S.x, 0, by simp [D]⟩⟩

theorem represent (p : S.Space) : ∃ u, S.point u = p :=
  SeparationQuotient.surjective_mk p

theorem limit (u v : S.Stream) : Tendsto (fun n => S.D n (u.f n) (v.f n)) large
    (𝓝 (dist (S.point u) (S.point v))) := S.limD u v

theorem bounded {v : ℕ → X} (u : S.Stream) {b : ℝ}
    (h : ∀ᶠ n in large, S.D n (v n) (u.f n) ≤ b) : ∃ w : S.Stream, w.f = v := by
  obtain ⟨c,hc⟩ := u.bound
  refine ⟨⟨v,b+c,?_⟩,rfl⟩
  filter_upwards [h,hc] with n hb hc'
  exact (S.Dtri n _ _ _).trans (add_le_add hb hc')

theorem same {u v : S.Stream}
    (h : ∀ᶠ n in large, S.D n (u.f n) (v.f n) ≤ step n) :
    S.point u = S.point v := by
  apply dist_le_zero.mp
  exact le_of_tendsto_of_tendsto (S.limit u v) smallStep h

end Scale

namespace Scale

/-- Correspondences at one fixed radius in the rescaled metric.
There is a common representative of the center for the whole relation. -/
structure Patch (S : Scale X) (p : S.Space) (o : T) (R : ℝ) where
  w : S.Stream
  center : S.point w = p
  rel : ℕ → X → T → Prop
  good : ∀ᶠ n in large,
    rel n (w.f n) o ∧
    (∀ u, S.D n u (w.f n) ≤ R → ∃ v, rel n u v) ∧
    (∀ v, ∃ u, S.D n u (w.f n) ≤ R ∧ rel n u v) ∧
    ∀ u u' v v', rel n u v → rel n u' v' →
      |S.D n u u' / R - dist v v'| < step n

variable {S : Scale X} {p : S.Space} {o : T} {R : ℝ}

lemma patchAt (S : Scale X) (w : X) {n : ℕ} (hr : 0 < R)
    (h : Model w (R*S.r n) (mul_pos hr (S.pos n)) o dist (step n)) :
    ∃ r : X → T → Prop,
    r w o ∧
    (∀ u, S.D n u w ≤ R → ∃ v, r u v) ∧
    (∀ v, ∃ u, S.D n u w ≤ R ∧ r u v) ∧
    ∀ u u' v v', r u v → r u' v' →
      |S.D n u u' / R - dist v v'| < step n := by
  obtain ⟨r,ro,hl,hh,hd⟩ := h
  refine ⟨fun u v => ∃ hu, r ⟨u,hu⟩ v,
    ⟨mem_closedBall_self (mul_pos hr (S.pos n)).le,ro⟩,?_,?_,?_⟩
  · intro u hu
    have hm : u ∈ closedBall w (R*S.r n) :=
      mem_closedBall.mpr ((div_le_iff₀ (S.pos n)).mp hu)
    obtain ⟨v,hv⟩ := hl ⟨u,hm⟩
    exact ⟨v,hm,hv⟩
  · intro v
    obtain ⟨u,hu⟩ := hh v
    exact ⟨u.val,(div_le_iff₀ (S.pos n)).mpr (mem_closedBall.mp u.property),u.property,hu⟩
  · rintro u u' v v' ⟨hu,hv⟩ ⟨hu',hv'⟩
    rw [D, div_div, mul_comm (S.r n) R]
    exact hd _ _ _ _ hv hv'

theorem patches {x : X} (h : Nearby x o) :
    ∃ S : Scale X, ∀ p : S.Space, ∀ R : ℝ, 0 < R → Nonempty (Patch S p o R) := by
  choose δ hd hδ using fun n => h _ (step_pos n)
  let S : Scale X := ⟨x,fun n => δ n * step n,fun n => mul_pos (hd n) (step_pos n)⟩
  have shrink (B : ℝ) : ∀ᶠ n in large, B * S.r n < δ n := by
    have h0 : Tendsto (fun n => B * step n) large (𝓝 0) := by
      simpa using smallStep.const_mul B
    filter_upwards [h0.eventually_lt_const zero_lt_one] with n hn
    calc
      B * S.r n = δ n * (B * step n) := by dsimp [S]; ring
      _ < _ := by simpa using (mul_lt_mul_of_pos_left hn (hd n))
  refine ⟨S,?_⟩
  rintro p R hr
  obtain ⟨u,rfl⟩ := S.represent p
  obtain ⟨B,hB⟩ := u.bound
  have approx : ∀ᶠ n in large, ∃ w, S.D n (u.f n) w ≤ step n ∧
      Model w (R*S.r n) (mul_pos hr (S.pos n)) o dist (step n) := by
    filter_upwards [hB,shrink B,shrink R] with n hn hb hR
    have hy : dist (u.f n) x < δ n := ((div_le_iff₀ (S.pos n)).mp hn).trans_lt hb
    obtain ⟨w,hw,H⟩ := hδ n (u.f n) hy _ (mul_pos (step_pos n) (S.pos n))
    exact ⟨w,((div_lt_iff₀ (S.pos n)).mpr hw).le,H _ _ hR⟩
  obtain ⟨w,hw⟩ := approx.choice
  have bd : ∀ᶠ n in large, S.D n (w n) (u.f n) ≤ 1 := by
    filter_upwards [hw,smallStep.eventually_lt_const zero_lt_one] with n h hn
    exact (S.Dcomm ..).trans_le (h.1.trans hn.le)
  obtain ⟨v,rfl⟩ := S.bounded u bd
  have eqn := S.same (u:=u) (v:=v) (hw.mono fun _ hn => hn.1)
  obtain ⟨r,good⟩ := (hw.mono fun _ hn => patchAt S _ hr hn.2).choice
  exact ⟨⟨v,eqn.symm,r,good⟩⟩

end Scale
end Profiles

/-!
# Passing to full closed balls at all centers and radii

An internal limit of closed balls need only contain the open ball.
Apply the same construction at slightly larger radii to handle the boundary.
-/
namespace Profiles
open Filter Topology Set Metric

variable {X T Y : Type} [MetricSpace X] [MetricSpace T] [MetricSpace Y]
  {S : Scale X} {p : S.Space} {o : T} {R : ℝ}

namespace Scale.Patch

variable (P : Patch S p o R)

def Link (a : S.Space) (b : T) : Prop :=
  ∃ (u : S.Stream) (v : ℕ → T), S.point u = a ∧ Tendsto v large (𝓝 b) ∧
    ∀ᶠ n in large, P.rel n (u.f n) (v n)

lemma root : P.Link p o :=
  ⟨P.w,fun _ => o,P.center,tendsto_const_nhds,P.good.mono fun _ h => h.1⟩

lemma forward [CompactSpace T] (a : S.Space) (ha : dist a p < R) :
    ∃ b, P.Link a b := by
  obtain ⟨u,rfl⟩ := S.represent a
  rw [← P.center] at ha
  have ev := (S.limit u P.w).eventually_lt_const ha
  obtain ⟨v,hv⟩ := (P.good.and ev |>.mono fun n h => h.1.2.1 (u.f n) h.2.le).choice
  obtain ⟨b,_,hb⟩ := cluster (f:=v) isCompact_univ (.of_forall fun _ => mem_univ _)
  exact ⟨b,u,v,rfl,hb,hv⟩

lemma backward (b : T) : ∃ a, P.Link a b ∧ dist a p ≤ R := by
  obtain ⟨u,hu⟩ := (P.good.mono fun _ h => h.2.2.1 b).choice
  obtain ⟨v,rfl⟩ := S.bounded P.w (hu.mono fun _ h => h.1)
  refine ⟨S.point v,⟨v,fun _ => b,rfl,tendsto_const_nhds,hu.mono fun _ h => h.2⟩,?_⟩
  rw [← P.center]
  exact le_of_tendsto (S.limit v P.w) (hu.mono fun _ h => h.1)

lemma exact_dist {a a' : S.Space} {b b' : T} (ha : P.Link a b) (hb : P.Link a' b') :
    dist a a' / R = dist b b' := by
  obtain ⟨u,v,rfl,hv,h⟩ := ha
  obtain ⟨u',v',rfl,hv',h'⟩ := hb
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto (((S.limit u u').div_const R).sub (hv.dist hv')).abs
    smallStep ?_
  filter_upwards [P.good,h,h'] with n g i j
  exact (g.2.2.2 _ _ _ _ i j).le

end Scale.Patch

-- Adapted from the separated-orbit argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-121036.lean#L128-L156 (via LTS Wiki)
lemma compact_onto [CompactSpace T] {f : T → T} (hf : Isometry f) :
    Function.Surjective f := by
  intro y
  by_contra hy
  let _ : Nonempty T := ⟨y⟩
  have hpos := ((isCompact_range hf.continuous).isClosed.notMem_iff_infDist_pos
    (range_nonempty f)).mp (show y ∉ range f from hy)
  let a (n : ℕ) := f^[n] y
  have sep (i j : ℕ) (h : i < j) : infDist y (range f) ≤ dist (a i) (a j) := by
    induction i generalizing j with
    | zero =>
      obtain _|k := j
      · omega
      change infDist y (range f) ≤ dist y (f^[k+1] y)
      rw [Function.iterate_succ_apply']
      exact infDist_le_dist_of_mem (mem_range_self _)
    | succ i ih =>
      obtain _|k := j
      · omega
      unfold a
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f k, hf.dist_eq]
      exact ih k (by omega)
  obtain ⟨_,_,φ,hm,he⟩ := isCompact_univ.tendsto_subseq (x:=a) (fun _ => mem_univ _)
  obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp he.cauchySeq _ hpos
  exact (not_lt.mpr (sep (φ n) (φ (n+1)) (hm (by omega)))) (hn _ le_rfl _ (by omega))

/-- At every center the closed ball has exactly the prescribed model. -/
structure Copy (q : Y) (o : T) (R : ℝ) where
  f : T → Y
  origin : f o = q
  scale : ∀ v w, dist (f v) (f w) = dist v w * R
  inside : ∀ v, dist (f v) q ≤ R
  full : ∀ a, dist a q ≤ R → ∃ v, f v = a

theorem embed_larger [CompactSpace T] (hr : 0 < R)
    (P : ∀ t : ℝ, 0 < t → Nonempty (Scale.Patch S p o t)) :
    ∃ g : closedBall p R → T, ∀ u v, dist (g u) (g v) = dist u v / R := by
  let r (n : ℕ) := R + step n
  have h (n : ℕ) : R < r n := lt_add_of_pos_right _ (step_pos n)
  let Q (n : ℕ) := (P _ (hr.trans (h n))).some
  choose t ht using fun (u : closedBall p R) (n : ℕ) =>
    (Q n).forward u.val ((mem_closedBall.mp u.property).trans_lt (h n))
  have tg (u : closedBall p R) : ∃ b, Tendsto (t u) large (𝓝 b) := by
    obtain ⟨b,_,hb⟩ := cluster (f:=t u) isCompact_univ (.of_forall fun _ => mem_univ _)
    exact ⟨b,hb⟩
  choose g hg using tg
  have tr : Tendsto r large (𝓝 R) := by simpa [r] using smallStep.const_add R
  refine ⟨g,fun u v => tendsto_nhds_unique ((hg u).dist (hg v)) ?_⟩
  have hc : Tendsto (fun _ : ℕ => dist u v) large (𝓝 (dist u v)) := tendsto_const_nhds
  exact (hc.div tr hr.ne').congr' (.of_forall fun n =>
    (Q n).exact_dist (ht u n) (ht v n))

theorem copies [CompactSpace T]
    (P : ∀ t : ℝ, 0 < t → Nonempty (Scale.Patch S p o t))
    (hr : 0 < R) : Nonempty (Copy p o R) := by
  let Q := (P R hr).some
  choose f hf hi using Q.backward
  have eq (v w : T) : dist (f v) (f w) = dist v w * R :=
    (div_eq_iff hr.ne').mp (Q.exact_dist (hf v) (hf w))
  have ori : f o = p := by
    have h := (div_eq_iff hr.ne').mp (Q.exact_dist (hf o) Q.root)
    simpa using h
  obtain ⟨g,hg⟩ := embed_larger hr P
  let j (v : T) : closedBall p R := ⟨f v,mem_closedBall.mpr (hi v)⟩
  have onto : Function.Surjective (fun v => g (j v)) := by
    apply compact_onto
    exact isometry_iff_dist_eq.mpr fun v w =>
      (hg (j v) (j w)).trans (Q.exact_dist (hf v) (hf w))
  refine ⟨⟨f,ori,eq,hi,?_⟩⟩
  intro a ha
  let b : closedBall p R := ⟨a,mem_closedBall.mpr ha⟩
  obtain ⟨v,hv⟩ := onto (g b)
  have h := (div_eq_iff hr.ne').mp (hg (j v) b).symm
  rw [show g (j v) = g b from hv, dist_self,zero_mul] at h
  exact ⟨v,dist_eq_zero.mp (show dist (f v) a = 0 from h)⟩

def Everywhere (Y : Type) [MetricSpace Y] (o : T) : Prop :=
  ∀ p : Y, ∀ r : ℝ, 0 < r → Nonempty (Copy p o r)

theorem realizable [CompactSpace T] {x : X} (h : Nearby x o) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : Nonempty Y), Everywhere Y o := by
  obtain ⟨S,H⟩ := Scale.patches h
  exact ⟨S.Space,inferInstance,inferInstance,fun p _ hr => copies (H p) hr⟩

end Profiles

/-!
# The homogeneous limit of a generic compact profile

The metric part is separate from the group classification. Below we
give our own proof of the needed group conclusion in Profiles.classify.
-/
namespace Profiles
open Set Filter Metric Topology OMA.S_mo_32955

variable {T Y : Type} [MetricSpace T] [MetricSpace Y]
  {o : T} {p q : Y} {r s : ℝ}

theorem Copy.injective (C : Copy p o r) (hr : 0 < r) : Function.Injective C.f := by
  intro x y h
  have e := C.scale x y
  rw [h,dist_self] at e
  exact dist_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right hr.ne')

theorem Copy.compact [CompactSpace T] (C : Copy p o r) (hr : 0 < r) :
    IsCompact (closedBall p r) := by
  have hf : LipschitzWith r.toNNReal C.f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [C.scale,Real.coe_toNNReal _ hr.le,mul_comm]
  have hrange : range C.f = closedBall p r := by
    ext u
    constructor
    · rintro ⟨v,rfl⟩
      exact mem_closedBall.mpr (C.inside v)
    · exact C.full u
  rw [← hrange]
  exact isCompact_range hf.continuous

theorem Everywhere.proper [CompactSpace T] (h : Everywhere Y o) :
    ProperSpace Y := by
  constructor
  intro p r
  exact ((h p (|r|+1) (by positivity)).some.compact (by positivity)).of_isClosed_subset
    isClosed_closedBall (closedBall_subset_closedBall (by linarith [le_abs_self r]))

/-- A scaled bijection on the ball, extended arbitrarily outside it. -/
theorem piece (C : Copy p o r) (D : Copy q o (r*s)) (hr : 0 < r) :
    ∃ f : Y → Y, f p = q ∧
    (∀ a b, dist a p ≤ r → dist b p ≤ r → dist (f a) (f b) = dist a b * s) ∧
    ∀ b, dist b q ≤ r*s → ∃ a, dist a p ≤ r ∧ f a = b := by
  let _ : Nonempty T := ⟨o⟩
  let g := Function.invFun C.f
  have inv (v : T) : g (C.f v) = v := Function.leftInverse_invFun (C.injective hr) v
  refine ⟨fun a => D.f (g a),?_,?_,?_⟩
  · rw [← C.origin]
    simp only [inv,D.origin]
  · intro a b ha hb
    obtain ⟨v,rfl⟩ := C.full a ha
    obtain ⟨w,rfl⟩ := C.full b hb
    simp only [inv,C.scale,D.scale,mul_assoc]
  · intro b hb
    obtain ⟨v,rfl⟩ := D.full b hb
    exact ⟨C.f v,C.inside v,by simp only [inv]⟩

/-- Isometries when s = 1 and homotheties of every positive factor. -/
def Scalable (Y : Type) [MetricSpace Y] :=
  ∀ p q : Y, ∀ s : ℝ, 0 < s → ∃ f : Y → Y, Function.Bijective f ∧ f p = q ∧
    ∀ a b : Y, dist (f a) (f b) = dist a b * s

theorem Everywhere.scalable [CompactSpace T] (h : Everywhere Y o) : Scalable Y := by
  let _ := h.proper
  intro p q s hs
  let r (n : ℕ) := (n:ℝ)+1
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have big (t : ℝ) : ∀ᶠ n in large, t ≤ r n := by
    have ht : Tendsto (fun n : ℕ => (n:ℝ)) large atTop :=
      tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le atTop)
    filter_upwards [ht.eventually (eventually_ge_atTop t)] with n hn
    exact le_trans hn (le_add_of_nonneg_right zero_le_one)
  choose f fc fd onto using fun n => piece (h p _ (hr n)).some
    (h q _ (mul_pos (hr n) hs)).some (hr n)
  have approx (a b : Y) : ∀ᶠ n in large, dist (f n a) (f n b) = dist a b * s := by
    filter_upwards [big (dist a p),big (dist b p)] with n ha hb
    exact fd n a b ha hb
  have hasLimit (a : Y) : ∃ v, Tendsto (fun n => f n a) large (𝓝 v) := by
    have ev : ∀ᶠ n in large, f n a ∈ closedBall q (dist a p * s) := by
      filter_upwards [approx a p] with n hn
      rw [fc] at hn
      exact mem_closedBall.mpr hn.le
    obtain ⟨v,_,hv⟩ := cluster (isCompact_closedBall ..) ev
    exact ⟨v,hv⟩
  choose F hF using hasLimit
  have scales (a b : Y) : dist (F a) (F b) = dist a b * s :=
    tendsto_nhds_unique ((hF a).dist (hF b)) (tendsto_const_nhds.congr' ((approx a b).mono fun _ h' => h'.symm))
  refine ⟨F,⟨?_,?_⟩,?_,scales⟩
  · intro a b hab
    have e := scales a b
    rw [hab, dist_self] at e
    exact dist_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right hs.ne')
  · intro b
    have pre : ∀ᶠ n in large, ∃ a, dist a p = dist b q / s ∧ f n a = b := by
      filter_upwards [big (dist b q / s)] with n hn
      obtain ⟨a,ha,e⟩ := onto n b ((div_le_iff₀ hs).mp hn)
      have E := fd n a p ha (by simpa using (hr n).le)
      rw [fc,e] at E
      exact ⟨a,(eq_div_iff hs.ne').mpr E.symm,e⟩
    obtain ⟨u,hu⟩ := pre.choice
    have bounded : ∀ᶠ n in large, u n ∈ closedBall p (dist b q / s) :=
      hu.mono fun _ hn => mem_closedBall.mpr hn.1.le
    obtain ⟨a,_,ha⟩ := cluster (isCompact_closedBall ..) bounded
    have step : ∀ᶠ n in large, dist (f n a) b = dist a (u n) * s := by
      filter_upwards [big (dist a p),big (dist b q / s),hu] with n hn hq e
      simpa only [e.2] using fd n a (u n) hn (e.1.trans_le hq)
    have lim0 : Tendsto (fun n => dist a (u n) * s) large (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x:=a)).dist ha).mul_const s
    exact ⟨a,tendsto_nhds_unique (hF a) (tendsto_iff_dist_tendsto_zero.mpr
      (lim0.congr' (step.mono fun _ h' => h'.symm)))⟩
  · exact tendsto_nhds_unique (hF p) (tendsto_const_nhds.congr' (.of_forall fun n => (fc n).symm))

/-- A generic compact tangent is the pointed closed unit ball of a proper
space with global similarities between all ordered pairs of centers. -/
theorem profile_model {X : Type} [MetricSpace X] [CompactSpace T] {x : X}
    (hx : RegularAt x) (h : TangentProfile x o) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (p : Y),
      Scalable Y ∧ Nonempty (Copy p o 1) := by
  obtain ⟨Y,m,n,H⟩ := realizable (nearby hx h)
  obtain ⟨p⟩ := n
  exact ⟨Y,m,H.proper,p,H.scalable,H _ _ zero_lt_one⟩

/-- The needed consequence of Le Donne and Nicolussi Golo,
*Metric Lie groups admitting dilations*, arXiv:1901.02559, Theorem E.
No tangent, surface, or ball appears in this external input. -/
def Classification : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [ProperSpace Y] [Nonempty Y], Scalable Y →
    ∃ (G : Type) (_ : Group G) (_ : MetricSpace G),
      (∀ a b c : G, dist (a * b) (a * c) = dist b c) ∧ Nonempty (Y ≃ᵢ G)

def MarkedBall (o : T) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : MetricSpace G),
    (∀ a b c : G, dist (a * b) (a * c) = dist b c) ∧
    ∃ e : T ≃ᵢ closedBall (1 : G) 1, (e o).val = 1

theorem to_marked_ball (H : Classification) (h : Scalable Y)
    [ProperSpace Y] (C : Copy p o 1) : MarkedBall o := by
  let _ : Nonempty Y := ⟨p⟩
  obtain ⟨G,grp,m,hd,⟨e⟩⟩ := H Y h
  let F (v : T) : G := (e p)⁻¹ * e (C.f v)
  have center : F o = 1 := by simp [F,C.origin]
  have DF (v w : T) : dist (F v) (F w) = dist v w := by
    unfold F
    rw [hd,e.dist_eq,C.scale,mul_one]
  have inside (v : T) : F v ∈ closedBall (1:G) 1 := by
    rw [mem_closedBall,← center]
    unfold F
    rw [hd,e.dist_eq,C.origin]
    exact C.inside v
  let f (v : T) : closedBall (1:G) 1 := ⟨F v,inside v⟩
  have iso : Isometry f := isometry_iff_dist_eq.mpr DF
  have onto : Function.Surjective f := by
    intro g
    let a := e.symm (e p * g.val)
    have ha : dist a p ≤ 1 := by
      rw [← e.dist_eq,show e a = e p * g.val from e.apply_symm_apply _]
      have dd := hd (e p) g.val 1
      rw [mul_one] at dd
      exact dd.trans_le (mem_closedBall.mp g.property)
    obtain ⟨v,hv⟩ := C.full a ha
    refine ⟨v,Subtype.ext ?_⟩
    change (e p)⁻¹ * e (C.f v) = g.val
    rw [hv,show e a = e p * g.val from e.apply_symm_apply _,inv_mul_cancel_left]
  exact ⟨G,grp,m,hd,⟨Equiv.ofBijective f ⟨iso.injective,onto⟩,iso⟩,center⟩

theorem negative (H : Classification) : ¬ (type_of% @OMA.S_mo_32955.main) := by
  rintro ⟨X,dx,n,cm,lc,sc,ch,h⟩
  obtain ⟨x,hx⟩ := (generic (X:=X)).nonempty
  obtain ⟨T,dt,ct,o,lim,contra⟩ := h x
  obtain ⟨Y,m,pr,p,scale,⟨C⟩⟩ := profile_model hx lim
  obtain ⟨G,g,mg,hd,e,_⟩ := to_marked_ball H scale C
  exact contra ⟨G,g,mg,hd,⟨e⟩⟩

end Profiles

/-!
# Separating points of a compact group

First use the left regular representation. We later extract finite-dimensional
representations from its compact covariance operators.
-/
namespace Profiles
open MeasureTheory Measure Set Filter Topology
open scoped RealInnerProductSpace ENNReal

structure Orth (K E : Type) [Group K] [TopologicalSpace K] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  op : K →* (E →L[ℝ] E)
  norm : ∀ k v, ‖op k v‖ = ‖v‖
  cont : ∀ v, Continuous fun k => op k v

namespace Orth
variable {K E : Type} [Group K] [TopologicalSpace K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (R : Orth K E)

theorem apply_mul (k l : K) (v : E) : R.op (k*l) v = R.op k (R.op l v) := by
  rw [map_mul]
  rfl

theorem preserve (k : K) (u v : E) : ⟪R.op k u, R.op k v⟫ = ⟪u,v⟫ :=
  (show E →ₗᵢ[ℝ] E from ⟨(R.op k).toLinearMap, R.norm k⟩).inner_map_map u v

def restrict (V : Submodule ℝ E) (h : ∀ k, ∀ x ∈ V, R.op k x ∈ V) : Orth K V where
  op := {
    toFun := fun k => (R.op k).restrict (h k)
    map_one' := by
      ext v
      change R.op 1 v.val = v.val
      simp
    map_mul' := by
      intro k l
      ext v
      exact R.apply_mul k l v.val }
  norm k v := R.norm k v.val
  cont v := (R.cont v.val).subtype_mk _

variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K]
  [BorelSpace K]

abbrev prob (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] : Measure K :=
  haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts K)

instance probIsProbability : IsProbabilityMeasure (prob K) := ⟨haarMeasure_self⟩

abbrev Hilb (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] := Lp ℝ 2 (prob K)

def regular : Orth K (Hilb K) where
  op := {
    toFun := fun k => (Lp.compMeasurePreservingₗᵢ ℝ _
      (measurePreserving_mul_left (prob K) k⁻¹)).toContinuousLinearMap
    map_one' := by
      apply ContinuousLinearMap.ext
      intro u
      change Lp.compMeasurePreserving (fun x : K => (1:K)⁻¹ * x) _ u = u
      simpa only [show (fun x : K => (1:K)⁻¹ * x) = id from by ext; simp] using
        (Lp.compMeasurePreserving_id_apply u)
    map_mul' := by
      intro k l
      apply ContinuousLinearMap.ext
      intro u
      change Lp.compMeasurePreserving (fun x => (k*l)⁻¹ * x) _ u =
        Lp.compMeasurePreserving _ (measurePreserving_mul_left (prob K) k⁻¹)
          (Lp.compMeasurePreserving _ (measurePreserving_mul_left (prob K) l⁻¹) u)
      rw [← Lp.compMeasurePreserving_comp_apply]
      simp [Function.comp_def, mul_assoc] }
  norm _ u := Lp.norm_compMeasurePreserving u _
  cont u := by
    let g : K → C(K,K) := fun k => ⟨fun x => k⁻¹ * x, by fun_prop⟩
    have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
      (show Continuous (fun p : K × K => p.1⁻¹ * p.2) by fun_prop)
    exact (continuous_const (y:=u)).compMeasurePreservingLp hg
      (fun k => measurePreserving_mul_left (prob K) k⁻¹) ENNReal.ofNat_ne_top

theorem faithful {k : K} (hk : k ≠ 1) : ∃ v : Hilb K, regular.op k v ≠ v := by
  obtain ⟨f,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (X:=K) (x:=1)) (isClosed_singleton (x:=k⁻¹))
    (disjoint_singleton.mpr (Ne.symm (inv_ne_one.mpr hk)))
  let g : C(K,ℝ) := ⟨fun x => f (k⁻¹ * x), by fun_prop⟩
  let j : C(K,ℝ) →L[ℝ] Hilb K := ContinuousMap.toLp 2 (prob K) ℝ
  have hg : regular.op k (j f) = j g := by
    exact Lp.toLp_compMeasurePreserving (f.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace f)) (measurePreserving_mul_left (prob K) k⁻¹)
  refine ⟨j f, fun h => ?_⟩
  rw [hg] at h
  have e : g = f := ContinuousMap.toLp_injective (prob K) h
  have a : f 1 = 0 := h0 (mem_singleton _)
  have b : f k⁻¹ = 1 := h1 (mem_singleton _)
  have c : g 1 = 1 := by simpa [g] using b
  rw [e,a] at c
  exact zero_ne_one c

end Orth
end Profiles

/-! # Finite-dimensional separation using the compact spectral theorem -/
namespace Profiles.Orth
open MeasureTheory Measure Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

section
variable {K E : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem intProb {F : Type} [NormedAddCommGroup F] {f : K → F} (hf : Continuous f) :
    Integrable f (prob K) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable (R : Orth K E) (w : E)

def covariance : E →L[ℝ] E :=
  ∫ k, rankOne ℝ (R.op k w) (R.op k w) ∂prob K

theorem integrableRank :
    Integrable (fun k => rankOne ℝ (R.op k w) (R.op k w)) (prob K) := by
  have h := R.cont w
  apply intProb
  exact (((rankOne ℝ (E:=E) (F:=E)).continuous.comp h).clm_apply h)

theorem compact_cov [CompleteSpace E] : IsCompactOperator (R.covariance w) := by
  let S := {f : E →L[ℝ] E | IsCompactOperator f}
  have hc : Convex ℝ S := by
    intro f hf g hg a b _ _ _
    exact ((show IsCompactOperator f from hf).smul a).add
      ((show IsCompactOperator g from hg).smul b)
  refine hc.integral_mem isClosed_setOfPred_isCompactOperator
    (Eventually.of_forall fun k => ?_) (R.integrableRank w)
  exact (isCompactOperator_id.comp_clm (innerSL ℝ (R.op k w))).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℝ (R.op k w))

theorem cov_apply (v : E) :
    R.covariance w v = ∫ k, ⟪R.op k w,v⟫ • R.op k w ∂prob K := by
  rw [covariance,ContinuousLinearMap.integral_apply (R.integrableRank w)]
  simp only [rankOne_apply]

theorem integrableOrbit (v : E) :
    Integrable (fun k => ⟪R.op k w,v⟫ • R.op k w) (prob K) :=
  intProb (((R.cont w).inner (𝕜:=ℝ) continuous_const).smul (R.cont w))

variable [CompleteSpace E]

theorem cov_pair (u v : E) :
    ⟪u,R.covariance w v⟫ = ∫ k, ⟪R.op k w,v⟫ * ⟪R.op k w,u⟫ ∂prob K := by
  rw [R.cov_apply,← integral_inner (R.integrableOrbit w v)]
  simp only [real_inner_smul_right,real_inner_comm u]

theorem symm_cov : (R.covariance w).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪R.covariance w u,v⟫ = ⟪u,R.covariance w v⟫
  rw [real_inner_comm,R.cov_pair,R.cov_pair]
  simp only [mul_comm]

theorem pos_cov (hw : w ≠ 0) : 0 < ⟪w,R.covariance w w⟫ := by
  rw [R.cov_pair]
  have h := (R.cont w).inner (𝕜:=ℝ) (continuous_const (y:=w))
  apply integral_pos_of_integrable_nonneg_nonzero (x:=(1:K)) (h.mul h)
    (intProb (h.mul h)) (fun k => mul_self_nonneg _)
  simpa using hw

theorem equivariant (l : K) (v : E) :
    R.covariance w (R.op l v) = R.op l (R.covariance w v) := by
  rw [R.cov_apply,R.cov_apply,← (R.op l).integral_comp_comm (R.integrableOrbit w v),
    ← integral_mul_left_eq_self (μ:=prob K) (fun k => ⟪R.op k w,R.op l v⟫ • R.op k w) l]
  simp only [R.apply_mul,R.preserve,map_smul]

/-- A moved vector yields a nonzero eigenvalue with a moved eigenvector. -/
theorem eigenspace_moves (l : K) (u : E) (hu : R.op l u ≠ u) :
    ∃ (V : Submodule ℝ E), FiniteDimensional ℝ V ∧
      (∀ k, ∀ x ∈ V, R.op k x ∈ V) ∧ ∃ v ∈ V, R.op l v ≠ v := by
  let z := R.op l u - u
  let A := R.covariance z
  have hc : IsCompactOperator A := R.compact_cov z
  have hs : A.toLinearMap.IsSymmetric := R.symm_cov z
  let V := Module.End.eigenspace A.toLinearMap
  by_contra no
  have hh (r : ℝ) (hr : r ≠ 0) (v : E) (hv : v ∈ V r) : R.op l v = v := by
    by_contra moved
    refine no ⟨V r,ContinuousLinearMap.finite_dimensional_eigenspace hc r hr,?_,v,hv,moved⟩
    intro k x hx
    have hx' : A x = r • x := Module.End.mem_eigenspace_iff.mp hx
    apply Module.End.mem_eigenspace_iff.mpr
    change A (R.op k x) = _
    rw [show A (R.op k x) = R.op k (A x) from R.equivariant z k x,hx',map_smul]
  have sub : (⨆ r, V r) ≤ LinearMap.ker (innerSL ℝ (A z)).toLinearMap := by
    refine iSup_le fun r v hv => ?_
    have hv' : A v = r • v := Module.End.mem_eigenspace_iff.mp hv
    change ⟪A z,v⟫ = 0
    rw [show ⟪A z,v⟫ = ⟪z,A v⟫ from hs z v,hv',real_inner_smul_right]
    by_cases hr : r = 0
    · rw [hr,zero_mul]
    · have ht := R.preserve l u v
      rw [hh r hr v hv] at ht
      rw [show z = R.op l u - u from rfl,inner_sub_left,ht,sub_self,mul_zero]
  have h0 : A z ∈ (⨆ r, V r)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [real_inner_comm]
    exact sub hv
  have hbot : (⨆ r, V r)ᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs
  rw [hbot, Submodule.mem_bot] at h0
  have hp : 0 < ⟪z,A z⟫ := R.pos_cov z (sub_ne_zero.mpr hu)
  rw [h0,inner_zero_right] at hp
  exact lt_irrefl _ hp

end

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

/-- Point separation, in the form needed for inverse limits of automorphisms. -/
theorem separates [T2Space K] (k : K) (test : ∀ (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (S : Orth K F), S.op k = 1) : k = 1 := by
  let _ := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  by_contra hk
  obtain ⟨u,hu⟩ := faithful hk
  obtain ⟨V,fin,inv,v,hv,mv⟩ := regular.eigenspace_moves k u hu
  have t := test V (regular.restrict V inv)
  have eq := DFunLike.congr_fun t (⟨v,hv⟩ : V)
  exact mv (congrArg Subtype.val eq)

end Profiles.Orth

/-! # Rigidity of finite-dimensional orthogonal characters -/
namespace Profiles.Orth
open MeasureTheory Measure Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

variable {K E : Type} [Group K] [TopologicalSpace K] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (R S : Orth K E)

def χ (k : K) : ℝ := LinearMap.trace ℝ E (R.op k).toLinearMap

section
variable [FiniteDimensional ℝ E]

theorem tr_sum (k : K) :
    R.χ k = ∑ i, ⟪(stdOrthonormalBasis ℝ E) i, R.op k ((stdOrthonormalBasis ℝ E) i)⟫ := by
  let b := stdOrthonormalBasis ℝ E
  rw [χ,LinearMap.trace_eq_matrix_trace ℝ b.toBasis,Matrix.trace]
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply]
  rfl

theorem cont_χ : Continuous R.χ := by
  simp_rw [funext R.tr_sum]
  exact continuous_finsetSum _ fun i _ => continuous_const.inner (R.cont _)

theorem cont_op : Continuous R.op := by
  let b := stdOrthonormalBasis ℝ E
  have eq : ⇑R.op = fun k => ∑ i, rankOne ℝ (R.op k (b i)) (b i) := by
    ext k x
    rw [_root_.sum_apply]
    simp only [rankOne_apply,← map_smul,← _root_.map_sum,b.sum_repr']
  rw [eq]
  exact continuous_finsetSum _ fun i _ =>
    ((rankOne ℝ (E:=E) (F:=E)).continuous.comp (R.cont _)).clm_apply continuous_const

theorem eq_id {k : K} (h : R.χ k = R.χ 1) : R.op k = 1 := by
  let b := stdOrthonormalBasis ℝ E
  let f (l : K) (i : Fin (Module.finrank ℝ E)) := ⟪b i, R.op l (b i)⟫
  have gap (i) : ‖b i - R.op k (b i)‖^2 = 2 * (f 1 i - f k i) := by
    simp only [f,norm_sub_sq_real,R.norm,map_one,one_apply_eq_self,
      real_inner_self_eq_norm_sq]
    ring
  have le : ∀ i ∈ Finset.univ, f k i ≤ f 1 i := by
    intro i _
    nlinarith [gap i,sq_nonneg ‖b i - R.op k (b i)‖]
  rw [R.tr_sum,R.tr_sum] at h
  have each := (Finset.sum_eq_sum_iff_of_le le).mp h
  have eq : (R.op k).toLinearMap = LinearMap.id := by
    refine b.toBasis.ext fun i => ?_
    have e := gap i
    rw [each i (Finset.mem_univ _),sub_self,mul_zero] at e
    exact (sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp e).symm
  exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun eq v

end

theorem cycle (a b : K) : R.χ (a*b) = R.χ (b*a) := by
  unfold χ
  rw [map_mul,map_mul]
  exact LinearMap.trace_mul_comm ℝ (R.op a).toLinearMap (R.op b).toLinearMap

def pre (α : K →* K) (h : Continuous α) : Orth K E where
  op := R.op.comp α
  norm k := R.norm (α k)
  cont v := (R.cont v).comp h

variable [FiniteDimensional ℝ E] [CompactSpace K] [IsTopologicalGroup K]

theorem close (h : ∀ k, ‖S.op k - R.op k‖ ≤ 1/2) (l : K) : S.χ l = R.χ l := by
  let _ := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  let _ := FiniteDimensional.complete ℝ E
  let F (k : K) := S.op k * R.op k⁻¹
  let L := ∫ k, F k ∂prob K
  have hi : Integrable F (prob K) := intProb (S.cont_op.mul (R.cont_op.comp continuous_inv))
  have near : ‖L-1‖ ≤ 1/2 := by
    have e : L - 1 = ∫ k, F k - 1 ∂prob K := by
      rw [integral_sub hi (integrable_const _)]
      simp [L]
    rw [e]
    have bound (k) : ‖F k - 1‖ ≤ 1/2 := by
      have n : ‖R.op k⁻¹‖ ≤ 1 := (R.op k⁻¹).opNorm_le_bound zero_le_one
        fun v => by simp [R.norm]
      rw [show F k - 1 = (S.op k - R.op k) * R.op k⁻¹ by
        rw [sub_mul,← map_mul,mul_inv_cancel,map_one]]
      exact (norm_mul_le _ _).trans ((mul_le_mul (h k) n (norm_nonneg _) (by norm_num)).trans
        (by norm_num))
    simpa using norm_integral_le_of_norm_le_const (μ:=prob K) (Eventually.of_forall bound)
  have unit : IsUnit L := by
    have h' : ‖1 - L‖ < 1 := by rw [norm_sub_rev]; linarith
    simpa using isUnit_one_sub_of_norm_lt_one h'
  have intertwines : S.op l * L = L * R.op l := by
    let m := ContinuousLinearMap.mul ℝ (E →L[ℝ] E)
    have e : (∫ k, S.op l * F k ∂prob K) = S.op l * L :=
      (m (S.op l)).integral_comp_comm hi
    have e' : (∫ k, F k * R.op l ∂prob K) = L * R.op l :=
      (m.flip (R.op l)).integral_comp_comm hi
    rw [← e,← e',← integral_mul_left_eq_self (μ:=prob K) (fun k => F k * R.op l) l]
    simp only [F,mul_inv_rev,map_mul,mul_assoc,
      show R.op l⁻¹ * R.op l = 1 by rw [← map_mul,inv_mul_cancel,map_one],mul_one]
  obtain ⟨u,hu⟩ := unit
  rw [← hu] at intertwines
  have e : S.op l = u.val * R.op l * ↑u⁻¹ := by
    rw [← intertwines,mul_assoc,Units.mul_inv,mul_one]
  unfold χ
  rw [e]
  change LinearMap.trace ℝ E
    ((u.val.toLinearMap * (R.op l).toLinearMap) * u.inv.toLinearMap) = _
  rw [LinearMap.trace_mul_comm,← mul_assoc,
    show u.inv.toLinearMap * u.val.toLinearMap = 1 from
      congrArg ContinuousLinearMap.toLinearMap u.inv_val,one_mul]

end Profiles.Orth

/-! # Pointwise ultralimits of similarities on proper spaces -/
namespace Profiles
open Filter Topology Set Metric

variable {Y I : Type} [MetricSpace Y] {a : Y} {l : Filter I}
  {s : I → ℝ} {t : ℝ}

def Ratio (f : Y → Y) (r : ℝ) : Prop :=
  ∀ u v, dist (f u) (f v) = dist u v * r

theorem move {f : I → Y → Y} {g : Y → Y}
    (h : ∀ i, Ratio (f i) (s i)) (hs : Tendsto s l (𝓝 t))
    (hg : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x)))
    {u : I → Y} {v : Y} (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => f i (u i)) l (𝓝 (g v)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have e := ((tendsto_iff_dist_tendsto_zero.mp hu).mul hs).add
    (tendsto_iff_dist_tendsto_zero.mp (hg v))
  rw [zero_mul,zero_add] at e
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) e
  exact (dist_triangle _ (f i v) _).trans (by rw [h i])

theorem move_iso {f : I → (Y ≃ᵢ Y)} {g : Y ≃ᵢ Y}
    (hg : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x)))
    {u : I → Y} {v : Y} (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => f i (u i)) l (𝓝 (g v)) :=
  move (f:=fun i => ⇑(f i)) (g:=⇑g) (s:=fun _ => 1)
    (fun i x y => by rw [(f i).dist_eq,mul_one]) tendsto_const_nhds hg hu

theorem move_inv {f : I → (Y ≃ Y)} {g : Y ≃ Y}
    (h : ∀ i, Ratio (f i) (s i)) (hs : Tendsto s l (𝓝 t)) (ht : 0 < t)
    (hp : ∀ i, 0 < s i) (hg : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x)))
    {u : I → Y} {v : Y} (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => (f i).symm (u i)) l (𝓝 (g.symm v)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hd := (hu.dist (hg (g.symm v))).div hs ht.ne'
  rw [g.apply_symm_apply,dist_self,zero_div] at hd
  refine hd.congr' (.of_forall fun i => ?_)
  rw [Pi.div_apply,div_eq_iff (hp i).ne', ← h i,Equiv.apply_symm_apply]

theorem radial [ProperSpace Y] (F : Ultrafilter I) {f : I → Y} (r : ℝ)
    (h : ∀ᶠ i in (F : Filter I), dist (f i) a ≤ r) :
    ∃ v, Tendsto f F (𝓝 v) := by
  obtain ⟨v,_,hv⟩ := (isCompact_closedBall a r).ultrafilter_le_nhds' (F.map f) h
  exact ⟨v,hv⟩

theorem iso_limit [ProperSpace Y] (F : Ultrafilter I) (f : I → Y ≃ Y)
    (h : ∀ i, Ratio (f i) (s i)) (hs : Tendsto s F (𝓝 t)) (ht : 0 < t)
    (hp : ∀ i, 0 < s i) (ha : Tendsto (fun i => f i a) F (𝓝 a)) :
    ∃ g : Y ≃ Y, g a = a ∧ Ratio g t ∧ ∀ x, Tendsto (fun i => f i x) F (𝓝 (g x)) := by
  have lim (x) : ∃ v, Tendsto (fun i => f i x) F (𝓝 v) := by
    have h1 := (hs.const_mul (dist x a)).add (tendsto_iff_dist_tendsto_zero.mp ha)
    apply radial (a:=a) F (dist x a * t + 1)
    filter_upwards [h1.eventually_lt_const (by linarith : dist x a * t + 0 < dist x a * t + 1)]
      with i hi
    refine (dist_triangle _ (f i a) _).trans ?_
    rw [h i]
    exact hi.le
  choose g hg using lim
  have distg : Ratio g t := fun x y => tendsto_nhds_unique ((hg x).dist (hg y))
    ((hs.const_mul (dist x y)).congr' (.of_forall fun i => (h i x y).symm))
  have inj : Function.Injective g := by
    intro x y he
    have e := distg x y
    rw [he,dist_self] at e
    exact dist_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right ht.ne')
  have onto : Function.Surjective g := by
    intro y
    have h1 := ((tendsto_const_nhds (x:=y)).dist ha).div hs ht.ne'
    obtain ⟨x,hx⟩ := radial (a:=a) (f:=fun i => (f i).symm y) F (dist y a / t + 1)
      (by
        filter_upwards [h1.eventually_lt_const (lt_add_one _)] with i hi
        rw [← mul_div_cancel_right₀ (dist _ _) (hp i).ne', ← h i,Equiv.apply_symm_apply]
        exact hi.le)
    have hh := move (f:=fun i => ⇑(f i)) h hs hg hx
    simp only [Equiv.apply_symm_apply] at hh
    exact ⟨x,tendsto_nhds_unique hh tendsto_const_nhds⟩
  exact ⟨Equiv.ofBijective g ⟨inj,onto⟩,tendsto_nhds_unique (hg a) ha,distg,hg⟩

def stabilizer (a : Y) : Subgroup (Y ≃ᵢ Y) where
  carrier := {g | g a = a}
  one_mem' := rfl
  mul_mem' := fun {x y} (hx : x a = a) (hy : y a = a) => by
    change x (y a) = a
    rw [hy,hx]
  inv_mem' := fun {x} (hx : x a = a) => by
    change x⁻¹ a = a
    exact (congrArg (⇑x⁻¹) hx).symm.trans (x.inv_apply_self _)

abbrev St (a : Y) := ↥(stabilizer a)

def view (k : St a) : Y → Y := k.val

theorem fixes (k : St a) : k.val a = a := k.property

instance stabTopology (a : Y) : TopologicalSpace (St a) :=
  .induced view inferInstance

theorem view_emb : IsEmbedding (view (a:=a)) :=
  ⟨⟨rfl⟩,fun _ _ h => Subtype.ext (IsometryEquiv.ext (congrFun h))⟩

instance stabHausdorff (a : Y) : T2Space (St a) := view_emb.t2Space

theorem pointwise {f : I → St a} {g : St a} :
    Tendsto f l (𝓝 g) ↔ ∀ x, Tendsto (fun i => (f i).val x) l (𝓝 (g.val x)) :=
  view_emb.isInducing.tendsto_nhds_iff.trans tendsto_pi_nhds

instance stabGroup (a : Y) : IsTopologicalGroup (St a) where
  continuous_mul := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply pointwise.mpr
    intro x
    exact move_iso (f:=fun i : St a × St a => i.1.val) (g:=p.1.val)
      (pointwise.mp continuous_fst.continuousAt) (pointwise.mp continuous_snd.continuousAt x)
  continuous_inv := by
    apply continuous_iff_continuousAt.mpr
    intro k
    apply pointwise.mpr
    intro x
    exact move_inv (f:=fun i : St a => i.val.toEquiv) (g:=k.val.toEquiv)
      (s:=fun _ => 1) (fun i u v => by
        change dist (i.val u) (i.val v) = _
        rw [i.val.dist_eq,mul_one]) tendsto_const_nhds zero_lt_one
      (fun _ => zero_lt_one) (pointwise.mp (tendsto_id (α:=St a))) (v:=x) tendsto_const_nhds

theorem lands [ProperSpace Y] (F : Ultrafilter I) (f : I → (Y ≃ᵢ Y))
    (ha : Tendsto (fun i => f i a) F (𝓝 a)) :
    ∃ k : St a, ∀ x, Tendsto (fun i => f i x) F (𝓝 (k.val x)) := by
  obtain ⟨g,ga,gd,gh⟩ := iso_limit (s:=fun _ => 1) F (fun i => (f i).toEquiv)
    (fun i x y => (f i).dist_eq x y |>.trans (mul_one _).symm) tendsto_const_nhds
    zero_lt_one (fun _ => zero_lt_one) ha
  have hi : Isometry g := isometry_iff_dist_eq.mpr fun x y => (gd x y).trans (mul_one _)
  exact ⟨⟨⟨g,hi⟩,ga⟩,gh⟩

instance stabCompact [ProperSpace Y] (a : Y) : CompactSpace (St a) := by
  constructor
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro F _
  obtain ⟨k,hk⟩ := lands (a:=a) F (fun i => i.val) (by
    simp_rw [fixes]
    exact tendsto_const_nhds)
  exact ⟨k,mem_univ _,show Tendsto id (F : Filter (St a)) (𝓝 k) from pointwise.mpr hk⟩

end Profiles

/-! # Dilation conjugacy, without choosing a continuous path of dilations -/
namespace Profiles
open Filter Topology Set Metric

variable {Y I : Type} [MetricSpace Y] {a : Y}

structure Dil (a : Y) where
  f : Y ≃ Y
  r : ℝ
  pos : 0 < r
  origin : f a = a
  ratio : Ratio f r

namespace Dil
variable (d : Dil a)

theorem inv_origin : d.f.symm a = a := d.f.symm_apply_eq.mpr d.origin.symm

theorem undo (x y : Y) : dist (d.f.symm x) (d.f.symm y) * d.r = dist x y := by
  rw [← d.ratio,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

def rev : Dil a where
  f := d.f.symm
  r := d.r⁻¹
  pos := inv_pos.mpr d.pos
  origin := d.inv_origin
  ratio := fun x y => by
    rw [← div_eq_mul_inv,eq_div_iff d.pos.ne']
    exact d.undo x y

def act : (Y ≃ᵢ Y) →* (Y ≃ᵢ Y) where
  toFun g := {
    toEquiv := (d.f.symm.trans g.toEquiv).trans d.f
    isometry_toFun := isometry_iff_dist_eq.mpr fun x y => by
      change dist (d.f (g (d.f.symm x))) (d.f (g (d.f.symm y))) = dist x y
      rw [d.ratio,g.dist_eq,d.undo] }
  map_one' := IsometryEquiv.ext fun x => d.f.apply_symm_apply x
  map_mul' := by
    intro g h
    apply IsometryEquiv.ext
    intro x
    change d.f (g (h (d.f.symm x))) = d.f (g (d.f.symm (d.f (h (d.f.symm x)))))
    rw [Equiv.symm_apply_apply]

theorem act_eval (g : Y ≃ᵢ Y) (x : Y) : d.act g x = d.f (g (d.f.symm x)) := rfl

theorem displacement (g : Y ≃ᵢ Y) : dist (d.act g a) a = dist (g a) a * d.r := by
  rw [d.act_eval,d.inv_origin,← d.ratio,d.origin]

def α : St a →* St a where
  toFun k := ⟨d.act k.val,by
    change d.act k.val a = a
    rw [d.act_eval,d.inv_origin,fixes,d.origin]⟩
  map_one' := Subtype.ext (map_one d.act)
  map_mul' k l := Subtype.ext (map_mul d.act k.val l.val)

theorem left (k : St a) : d.α (d.rev.α k) = k := by
  apply Subtype.ext
  apply IsometryEquiv.ext
  intro x
  change d.f (d.f.symm (k.val (d.f (d.f.symm x)))) = k.val x
  simp

theorem vary {l : Filter I} {u : I → Dil a} (hr : Tendsto (fun i => (u i).r) l (𝓝 d.r))
    (hf : ∀ x, Tendsto (fun i => (u i).f x) l (𝓝 (d.f x)))
    {v : I → St a} {k : St a} (hv : Tendsto v l (𝓝 k)) :
    Tendsto (fun i => (u i).α (v i)) l (𝓝 (d.α k)) := by
  apply pointwise.mpr
  intro x
  exact move (f:=fun i => ⇑(u i).f) (g:=⇑d.f) (fun i => (u i).ratio) hr hf
    (move_iso (f:=fun i => (v i).val) (g:=k.val) (pointwise.mp hv)
      (move_inv (f:=fun i => (u i).f) (g:=d.f) (fun i => (u i).ratio)
        hr d.pos (fun i => (u i).pos) hf (v:=x) tendsto_const_nhds))

theorem cont : Continuous d.α := continuous_iff_continuousAt.mpr fun _ =>
  d.vary (u:=fun _ => d) tendsto_const_nhds (fun _ => tendsto_const_nhds) tendsto_id

def trivial (a : Y) : Dil a where
  f := Equiv.refl _
  r := 1
  pos := zero_lt_one
  origin := rfl
  ratio := fun _ _ => (mul_one _).symm

theorem of_scale (h : Scalable Y) (s : Ioi (0:ℝ)) : ∃ d : Dil a, d.r = s.val := by
  obtain ⟨f,b,e,r⟩ := h a a s s.property
  exact ⟨⟨Equiv.ofBijective f b,s,s.property,e,r⟩,rfl⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : Orth (St a) E)

theorem same (c : Dil a) (h : c.r = d.r) (k : St a) :
    R.χ (c.α k) = R.χ (d.α k) := by
  have hi : Isometry (d.f.symm.trans c.f) := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    change dist (c.f (d.f.symm x)) (c.f (d.f.symm y)) = _
    rw [c.ratio,h,d.undo]
  let b : St a := ⟨⟨_,hi⟩, by
    change c.f (d.f.symm a) = a
    rw [d.inv_origin,c.origin]⟩
  have e : c.α k * b = b * d.α k := by
    apply Subtype.ext
    apply IsometryEquiv.ext
    intro x
    change c.f (k.val (c.f.symm (c.f (d.f.symm x)))) =
      c.f (d.f.symm (d.f (k.val (d.f.symm x))))
    simp
  rw [← mul_inv_cancel_right (c.α k) b,e,R.cycle,inv_mul_cancel_left]

variable [ProperSpace Y] [FiniteDimensional ℝ E]

theorem eventually_same {u : ℕ → Dil a}
    (hr : Tendsto (fun i => (u i).r) large (𝓝 d.r))
    (hf : ∀ x, Tendsto (fun i => (u i).f x) large (𝓝 (d.f x))) (k : St a) :
    ∀ᶠ i in large, R.χ ((u i).α k) = R.χ (d.α k) := by
  suffices h : ∀ᶠ i in large, ∀ l, ‖R.op ((u i).α l) - R.op (d.α l)‖ ≤ 1/2 by
    exact h.mono fun i hi => (R.pre d.α d.cont).close (R.pre (u i).α (u i).cont) hi k
  by_contra hh
  have hbad := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hh)
  push Not at hbad
  obtain ⟨v,hv⟩ := hbad.choice
  obtain ⟨l,_,hl⟩ := cluster (f:=v) isCompact_univ (.of_forall fun _ => mem_univ _)
  have t := ((R.cont_op.continuousAt.tendsto.comp (d.vary hr hf hl)).sub
    (R.cont_op.continuousAt.tendsto.comp (d.cont.continuousAt.tendsto.comp hl))).norm
  rw [sub_self,norm_zero] at t
  obtain ⟨i,hi,hi'⟩ := (hv.and (t.eventually_lt_const (by norm_num : (0:ℝ) < 1/2))).exists
  exact lt_asymm hi hi'

theorem invariant (h : Scalable Y) (k : St a) : R.χ (d.α k) = R.χ k := by
  choose u hu using (of_scale (a:=a) h)
  let φ (s : Ioi (0:ℝ)) := R.χ ((u s).α k)
  have constant : IsLocallyConstant φ := by
    apply (IsLocallyConstant.iff_eventually_eq φ).mpr
    intro s
    by_contra bad
    obtain ⟨b,hb,ne⟩ := frequently_iff_seq_forall.mp (not_eventually.mp bad)
    let z (i : ℕ) := u (b i)
    have hr : Tendsto (fun i => (z i).r) large (𝓝 s.val) := by
      simp only [z,hu]
      exact (continuous_subtype_val.continuousAt.tendsto.comp hb).mono_left
        (Ultrafilter.of_le atTop)
    obtain ⟨f,fa,fd,hf⟩ := iso_limit (a:=a) uf (fun i => (z i).f)
      (fun i => (z i).ratio) hr s.property (fun i => (z i).pos) (by
        simp only [origin]
        exact tendsto_const_nhds)
    let c : Dil a := ⟨f,s.val,s.property,fa,fd⟩
    obtain ⟨i,eq⟩ := (c.eventually_same R (u:=z) hr hf k).exists
    exact ne i (eq.trans ((u s).same R c (hu s).symm k))
  have _ : PreconnectedSpace (Ioi (0:ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  let s : Ioi (0:ℝ) := ⟨d.r,d.pos⟩
  let t : Ioi (0:ℝ) := ⟨1,show (0:ℝ) < 1 from zero_lt_one⟩
  have e : (trivial a).α k = k := Subtype.ext (IsometryEquiv.ext fun _ => rfl)
  exact (d.same R (u s) (hu s) k).symm.trans
    ((constant.apply_eq_of_preconnectedSpace s t).trans
      (((trivial a).same R (u t) (hu t) k).trans (congrArg R.χ e)))

end Dil
end Profiles

/-! # A simply transitive group from limits of conjugations -/
namespace Profiles
open Filter Topology Set Metric

variable {Y : Type} [MetricSpace Y] [ProperSpace Y] {a : Y}

/-- Shrinking conjugations have a pointwise limit with values in the stabilizer. -/
theorem projection (d : ℕ → Dil a) (hr : Tendsto (fun i => (d i).r) large (𝓝 0)) :
    ∃ P : (Y ≃ᵢ Y) →* St a, ∀ k : St a,
      Tendsto (fun i => (d i).α k) large (𝓝 (P k.val)) := by
  have lim (g : Y ≃ᵢ Y) : ∃ k : St a, ∀ x,
      Tendsto (fun i => (d i).act g x) large (𝓝 (k.val x)) := by
    apply lands uf
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Dil.displacement]
    simpa using hr.const_mul (dist (g a) a)
  choose p hp using lim
  have one : p 1 = 1 := by
    refine Subtype.ext (IsometryEquiv.ext fun x => ?_)
    have e := hp 1 x
    simp only [map_one] at e
    exact tendsto_nhds_unique e tendsto_const_nhds
  have mul (g h) : p (g*h) = p g * p h := by
    refine Subtype.ext (IsometryEquiv.ext fun x => ?_)
    have e := hp (g*h) x
    simp only [map_mul,IsometryEquiv.mul_apply] at e
    exact tendsto_nhds_unique e
      (move_iso (f:=fun i => (d i).act g) (g:=(p g).val) (hp g) (hp h x))
  exact ⟨⟨⟨p,one⟩,mul⟩,fun k => pointwise.mpr (hp k.val)⟩

/-- Compare the two limits using character invariance before passing to the limit. -/
theorem split_projection (h : Scalable Y) (a : Y) :
    ∃ P : (Y ≃ᵢ Y) →* St a, Function.Bijective (fun k : St a => P k.val) := by
  choose u hu using (Dil.of_scale (a:=a) h)
  let d (i : ℕ) := u ⟨step i,step_pos i⟩
  obtain ⟨P,hp⟩ := projection d (by simpa only [d,hu] using smallStep)
  have qlim (l : St a) : ∃ m, Tendsto (fun i => (d i).rev.α l) large (𝓝 m) := by
    obtain ⟨m,_,hm⟩ := cluster (f:=fun i => (d i).rev.α l) isCompact_univ
      (.of_forall fun _ => mem_univ _)
    exact ⟨m,hm⟩
  choose Q hq using qlim
  have compare (k l : St a) {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (R : Orth (St a) E) :
      R.χ (P k.val * l⁻¹) = R.χ (k * (Q l)⁻¹) := by
    have hl := R.cont_χ.continuousAt.tendsto.comp ((hp k).mul (tendsto_const_nhds (x:=l⁻¹)))
    have hr := R.cont_χ.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=k)).mul (hq l).inv)
    apply tendsto_nhds_unique hl
    refine hr.congr' (.of_forall fun i => ?_)
    have e := (d i).invariant R h (k * ((d i).rev.α l)⁻¹)
    rw [map_mul,map_inv,Dil.left] at e
    exact e.symm
  have left (k : St a) : k = Q (P k.val) := by
    apply mul_inv_eq_one.mp
    apply Orth.separates
    intro E _ _ _ R
    apply R.eq_id
    rw [← compare k (P k.val) R,mul_inv_cancel]
  have right (l : St a) : P (Q l).val = l := by
    apply mul_inv_eq_one.mp
    apply Orth.separates
    intro E _ _ _ R
    apply R.eq_id
    rw [compare (Q l) l R,mul_inv_cancel]
  exact ⟨P,(show Function.LeftInverse Q (fun k : St a => P k.val) from
    fun k => (left k).symm).injective,fun l => ⟨Q l,right l⟩⟩

/-- The orbit map of the kernel is a bijection. Transfer the metric through it. -/
theorem classify : Classification := by
  intro Y _ _ ne h
  obtain ⟨a⟩ := ne
  obtain ⟨P,inj,surj⟩ := split_projection h a
  let F (g : P.ker) := g.val a
  have free : Function.Injective F := by
    intro x y e
    have fx : (x.val⁻¹ * y.val) a = a := by
      rw [IsometryEquiv.mul_apply,← (show x.val a = y.val a from e),
        IsometryEquiv.inv_apply_self]
    let k : St a := ⟨_,fx⟩
    have t : k = 1 := by
      apply inj
      change P (x.val⁻¹ * y.val) = P 1
      rw [map_mul,map_inv,MonoidHom.mem_ker.mp x.property,MonoidHom.mem_ker.mp y.property,
        inv_one,one_mul,map_one]
    exact Subtype.ext (inv_mul_eq_one.mp (show x.val⁻¹ * y.val = 1 from
      congrArg Subtype.val t))
  have trans : Function.Surjective F := by
    intro b
    obtain ⟨f,bj,fa,fd⟩ := h a b 1 zero_lt_one
    let g : Y ≃ᵢ Y := ⟨Equiv.ofBijective f bj,
      isometry_iff_dist_eq.mpr fun x y => (fd x y).trans (mul_one _)⟩
    obtain ⟨k,hk⟩ := surj (P g)
    have mem : g * k.val⁻¹ ∈ P.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
      exact hk.symm
    refine ⟨⟨_,mem⟩,?_⟩
    change g (k.val⁻¹ a) = b
    rw [show k.val⁻¹ a = a from fixes k⁻¹]
    exact fa
  let m := MetricSpace.induced F free inferInstance
  let _ : MetricSpace P.ker := m
  have iso : Isometry F := isometry_iff_dist_eq.mpr fun _ _ => rfl
  let e : P.ker ≃ᵢ Y := ⟨Equiv.ofBijective F ⟨free,trans⟩,iso⟩
  exact ⟨P.ker,inferInstance,m,fun g x y => g.val.dist_eq (F x) (F y),⟨e.symm⟩⟩

/-- At a residual set of points, *every* compact profile is a group ball
with an isometry taking its marked point to the identity. -/
theorem residual_balls {X : Type} [MetricSpace X] [BaireSpace X] :
    ∀ᶠ x in residual X, ∀ (T : Type) [MetricSpace T] [CompactSpace T] (o : T),
      OMA.S_mo_32955.TangentProfile x o → MarkedBall o := by
  filter_upwards [generic_residual (X:=X)] with x hx
  intro T _ _ o ht
  obtain ⟨Z,m,pr,p,scale,⟨C⟩⟩ := profile_model (show RegularAt x from hx) ht
  exact to_marked_ball classify scale C

end Profiles

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_32955.main) :=
  Profiles.negative Profiles.classify
