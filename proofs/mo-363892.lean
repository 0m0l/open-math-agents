import OMAStatements.S_mo_363892

-- Problem: mo-363892
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Pod constructs an open subset of a Banach space with relative cube lifting.
-- A new coordinate stores each extension, including the prescribed maps on the cube.
-- Move realizes an orbit in its product with the positive ray as a principal bundle
-- base. The total group contracts by translating its support up the ray.
-- Patch uses collars of cubes to compare the orbit with the original space.

open Set Filter Topology BoundedContinuousFunction
open scoped unitInterval
noncomputable section
universe u
namespace Pod
open Classical

abbrev Q := ℕ → I
inductive Key (X : Type u) where
  | ht
  | par (n : ℕ)
  | val (q : Q) (x : X)
  | vec (q : Q) (n : ℕ) (k : Key X) (r : ℝ)

instance (X : Type u) : TopologicalSpace (Key X) := ⊥
instance (X : Type u) : DiscreteTopology (Key X) := ⟨rfl⟩

abbrev B (X : Type u) := Key X →ᵇ ℝ
abbrev V (X : Type u) := ℕ →ᵇ B X
variable {X : Type u}

def data (a : Q → V X) (b : Q → X) : Set (Key X)
  | .val q x => b q = x
  | .vec q n k r => a q n k = r
  | _ => False

structure Code (X : Type u) where
  a : Q → V X
  b : Q → X

def Fits (v : B X) (c : Code X) : Prop :=
  ∀ k, (k ∈ data c.a c.b → 4 < v k) ∧ (k ∉ data c.a c.b → v k < 4)

def decode (v : B X) : Option (Code X) :=
  if h : ∃ c, Fits v c then some h.choose else none

lemma dec {v : B X} {c : Code X} (h : Fits v c) : decode v = some c := by
  have he : ∃ d, Fits v d := ⟨_, h⟩
  rw [decode, dif_pos he]
  congr 1
  have sub : data c.a c.b ⊆ data he.choose.a he.choose.b := by
    intro k hk
    exact by_contra fun hn => (not_lt_of_ge ((h k).1 hk).le) ((he.choose_spec k).2 hn)
  have ha : he.choose.a = c.a := by
    funext q
    ext n k
    exact sub (a := Key.vec q n k (c.a q n k)) rfl
  have hb : he.choose.b = c.b := funext fun q => sub (a := Key.val q (c.b q)) rfl
  exact Code.mk.injEq _ _ _ _ |>.mpr ⟨ha, hb⟩

def readP (v : B X) : Q := fun i => projIcc 0 1 zero_le_one (v (.par i))

lemma read_cont : Continuous (readP (X := X)) := by
  unfold readP
  apply continuous_pi
  intro i
  exact continuous_projIcc.comp (continuous_eval_const _)


variable {N : Type} [Fintype N] [Nonempty N]
def coord (N : Type) [Fintype N] : N ↪ ℕ :=
  (Fintype.equivFin N).toEmbedding.trans Fin.valEmbedding
def project (q : Q) : N → I := q ∘ coord N
def params (z : N → I) : Q := z ∘ Function.invFun (coord N)
lemma recover (z : N → I) : project (params z) = z :=
  funext fun i => congrArg z (Function.leftInverse_invFun (coord N).injective i)
lemma proj_cont : Continuous (project (N := N)) := by unfold project; fun_prop

def raw (c : Code X) (z : N → I) (h : I) : Key X → ℝ
  | .ht => 3 * h.val
  | .par i => params z i
  | k => if k ∈ data c.a c.b then 8 else 0

def pack (c : Code X) (z : N → I) (h : I) : B X :=
  mkOfBound ⟨raw c z h, continuous_of_discreteTopology⟩ 16 (by
    have bound (k : Key X) : |raw c z h k| ≤ 8 := by
      cases k with
      | par i => rw [raw, abs_of_nonneg (params z i).2.1]; linarith [(params z i).2.2]
      | ht => rw [raw, abs_le]; constructor <;> linarith [h.2.1, h.2.2]
      | _ => simp [raw] <;> split <;> norm_num
    intro i j
    exact (dist_le_norm_add_norm ..).trans ((add_le_add (bound i) (bound j)).trans (by norm_num)))

lemma pack_app (c : Code X) (z : N → I) (h : I) (k : Key X) :
    pack c z h k = raw c z h k := rfl

lemma read_pack (c : Code X) (z : N → I) (h : I) : readP (pack c z h) = params z := by
  funext i
  simp [readP, pack_app, raw]

lemma near_pack (c : Code X) (z : N → I) (h : I) :
    ∀ᶠ v in 𝓝 (pack c z h), decode v = some c := by
  filter_upwards [Metric.ball_mem_nhds (pack c z h) (show (0:ℝ) < 1 by norm_num)] with v hv
  apply dec
  intro k
  have e := (dist_coe_le_dist k).trans_lt (Metric.mem_ball.mp hv)
  rw [Real.dist_eq, pack_app, abs_lt] at e
  cases k with
  | ht => refine ⟨fun h => False.elim h, fun _ => ?_⟩; simp [raw] at e; linarith [h.2.2]
  | par i => refine ⟨fun h => False.elim h, fun _ => ?_⟩; simp [raw] at e; linarith [(params z i).2.2]
  | _ => constructor <;> intro hk <;> simp [raw,hk] at e <;> linarith

lemma pack_cont (c : Code X) : Continuous (fun z : (N → I) × I => pack c z.1 z.2) := by
  apply LipschitzWith.continuous (K := 3)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_ofNat]
  apply (BoundedContinuousFunction.dist_le (by positivity)).2
  intro k
  rw [pack_app, pack_app]
  cases k with
  | ht =>
    simp only [raw, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (show (0:ℝ)<3 by norm_num)]
    exact mul_le_mul_of_nonneg_left (show dist x.2 y.2 ≤ dist x y from le_max_right ..) (by norm_num)
  | par i =>
    exact ((dist_le_pi_dist x.1 y.1 (Function.invFun (coord N) i)).trans (show dist x.1 y.1 ≤ dist x y from le_max_left ..)).trans
      (by linarith [dist_nonneg (x := x) (y := y)])
  | _ => simp [raw]

def put (x : V X) (n : ℕ) (v : B X) : V X :=
  mkOfBound ⟨fun i => if i = n then v else x i, continuous_of_discreteTopology⟩
    (2 * (‖v‖ + ‖x‖)) (by
      have aux (i : ℕ) : ‖if i = n then v else x i‖ ≤ ‖v‖ + ‖x‖ := by
        split <;> linarith [norm_nonneg x, norm_nonneg v, norm_coe_le_norm x i]
      intro i j
      exact (dist_le_norm_add_norm ..).trans ((add_le_add (aux i) (aux j)).trans (by linarith)))
lemma put_apply (x : V X) (n : ℕ) (v : B X) (i : ℕ) :
    put x n v i = if i = n then v else x i := rfl

lemma put_cont (n : ℕ) : Continuous (fun z : V X × B X => put z.1 n z.2) := by
  apply LipschitzWith.continuous (K := 1)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul]
  apply (BoundedContinuousFunction.dist_le dist_nonneg).2
  intro i
  rw [put_apply, put_apply]
  split
  · exact le_max_right ..
  · exact (dist_coe_le_dist _).trans (le_max_left ..)

def ht (n : ℕ) (x : V X) : ℝ := x n .ht
def arg (n : ℕ) (x : V X) := readP (x n)
lemma ht_cont (n : ℕ) : Continuous (ht (X := X) n) :=
  (continuous_eval_const _).comp (continuous_eval_const _)
lemma arg_cont (n : ℕ) : Continuous (arg (X := X) n) :=
  read_cont.comp (continuous_eval_const _)

def mix {E : Type*} [AddCommGroup E] [Module ℝ E] (t : ℝ) (x y : E) :=
  (1-t) • x + t • y
@[simp] lemma mix_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    mix 0 x y = x := by simp [mix]
@[simp] lemma mix_one {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    mix 1 x y = y := by simp [mix]
@[simp] lemma mix_self {E : Type*} [AddCommGroup E] [Module ℝ E] (t : ℝ) (x : E) :
    mix t x x = x := by rw [mix, ← add_smul]; simp

def slide (n : ℕ) (c : Code X) (x : V X) :=
  mix (min 1 (max 0 (ht n x - 1))) x (c.a (arg n x))

def step (n : ℕ) (f : V X → X) (x : V X) :=
  if ht n x ≤ 1 then f x else
  match decode (x n) with
  | none => f x
  | some c => if ht n x < 5/2 then f (slide n c x) else c.b (arg n x)

variable (pt : X)
def stage : ℕ → V X → X
  | 0 => fun _ => pt
  | n+1 => step n (stage n)

lemma prefix_eq (n : ℕ) {x y : V X} (h : ∀ i < n, x i = y i) :
    stage pt n x = stage pt n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have e := h n (by omega)
    have he : ht n x = ht n y := by simp [ht,e]
    have ae : arg n x = arg n y := by simp [arg,e]
    simp only [stage, step, he, e, ih (x := x) (y := y) (fun i hi => h i (by omega))]
    cases decode (y n) with
    | none => rfl
    | some c =>
      have : stage pt n (slide n c x) = stage pt n (slide n c y) := by
        apply ih
        intro i hi
        simp [slide,he,ae,mix,h i (by omega)]
      simp [this, ae]

def quiet (n : ℕ) : Set (V X) := interior {x | ∀ i ≥ n, ht i x ≤ 1}
lemma quiet_mono : Monotone (quiet (X := X)) := by
  intro n m h
  exact interior_mono (fun _ hx i hi => hx i (le_trans h hi))

def finalMap (x : V X) := if h : ∃ n, x ∈ quiet n then stage pt h.choose x else pt

lemma final_eq {n : ℕ} {x : V X} (hx : x ∈ quiet n) :
    finalMap pt x = stage pt n x := by
  have h : ∃ m, x ∈ quiet m := ⟨n,hx⟩
  rw [finalMap, dif_pos h]
  have stab (i j : ℕ) (hi : x ∈ quiet i) (hij : i ≤ j) :
      stage pt j x = stage pt i x := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [stage, step, if_pos (interior_subset hi j hj), ih]
  rcases le_total h.choose n with e|e
  · exact (stab _ _ h.choose_spec e).symm
  · exact stab _ _ hx e

variable [TopologicalSpace X]
def Good {E : Type*} [TopologicalSpace E] (f : E → X) (x : E) :=
  ∀ᶠ y in 𝓝 x, ContinuousAt f y

lemma transfer {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : F → X} {g : E → X} {p : E → F} {x : E}
    (hf : Good f (p x)) (hp : Continuous p)
    (e : ∀ᶠ y in 𝓝 x, f (p y) = g y) : Good g x ∧ g x = f (p x) := by
  refine ⟨?_, e.self_of_nhds.symm⟩
  filter_upwards [hp.continuousAt.tendsto.eventually hf, eventually_eventually_nhds.mpr e]
    with y hy ey
  exact (hy.comp hp.continuousAt).congr ey

def dom : Set (V X) := {x | Good (finalMap pt) x ∧ ∃ n, x ∈ quiet n}
lemma dom_open : IsOpen (dom pt) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx,n,hn⟩
  filter_upwards [eventually_eventually_nhds.mpr hx, isOpen_interior.eventually_mem hn]
    with y hy ey using ⟨hy,n,ey⟩

lemma stable {n : ℕ} {x : V X} (h : x ∈ quiet n) :
    ∀ᶠ y in 𝓝 x, finalMap pt y = stage pt n y :=
  (isOpen_interior.eventually_mem h).mono fun _ hy => final_eq pt hy

lemma replace_good {n : ℕ} {x y : V X} (h : x ∈ quiet n)
    (hx : Good (finalMap pt) x) (e : ∀ i < n, y i = x i)
    (ee : ∀ i > n, y i = x i) :
    Good (stage pt n) y ∧ stage pt n y = finalMap pt x ∧ y ∈ quiet (n+1) := by
  let p : V X → V X := fun z => put z n (x n)
  have hp : Continuous p := (put_cont n).comp (continuous_id.prodMk continuous_const)
  have py : p y = x := by
    ext i : 1
    rw [show p y = put y n (x n) from rfl, put_apply]
    split
    · subst i; rfl
    · rcases lt_or_gt_of_ne (by assumption : i ≠ n) with hi|hi
      · exact e i hi
      · exact ee i hi
  have H := transfer (p := p) (x := y) (g := stage pt n) (f := finalMap pt)
    (by rwa [py]) hp (by
      filter_upwards [hp.continuousAt.tendsto.eventually (stable pt (n := n) (x := p y)
        (by rwa [py]))] with z hz
      exact hz.trans (prefix_eq pt n (fun i hi => by simp [p, put_apply, hi.ne])))
  rw [py] at H
  refine ⟨H.1,H.2,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [hp.continuousAt.eventually_mem (show {z : V X | ∀ i ≥ n, ht i z ≤ 1} ∈
    𝓝 (p y) by rw [py]; exact mem_interior_iff_mem_nhds.mp h)] with z hz i hi
  have hh := hz i (by omega)
  simpa [ht,p,put_apply, show i ≠ n by omega] using hh

lemma quiet_put {n : ℕ} {x : V X} (h : x ∈ quiet n) (v : B X) :
    put x n v ∈ quiet (n+1) := by
  have hp : Continuous (fun z : V X => put z n (x n)) :=
    (put_cont n).comp (continuous_id.prodMk continuous_const)
  have py : put (put x n v) n (x n) = x := by
    ext i : 1
    simp [put_apply]
    split <;> simp_all
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hp.continuousAt.eventually_mem (show {z : V X | ∀ i ≥ n, ht i z ≤ 1} ∈
    𝓝 (put (put x n v) n (x n)) by rw [py]; exact mem_interior_iff_mem_nhds.mp h)] with z hz i hi
  have hh := hz i (by omega)
  simpa [ht,put_apply, show i ≠ n by omega] using hh

lemma finish {n : ℕ} {y : V X} {b : X} (hy : y ∈ quiet (n+1))
    (hg : Good (stage pt (n+1)) y ∧ stage pt (n+1) y = b) :
    y ∈ dom pt ∧ finalMap pt y = b := by
  refine ⟨⟨?_,_,hy⟩,(final_eq pt hy).trans hg.2⟩
  filter_upwards [hg.1, isOpen_interior.eventually_mem hy] with z hz ez
  exact hz.congr ((stable pt ez).mono fun _ he => he.symm)

lemma low {n : ℕ} {x : V X} (h : x ∈ quiet n) (hx : Good (finalMap pt) x)
    (v : B X) (hv : v .ht < 1) :
    put x n v ∈ dom pt ∧ finalMap pt (put x n v) = finalMap pt x := by
  obtain ⟨hg,he,hy⟩ := replace_good pt (y := put x n v) h hx
    (fun i hi => by simp [put_apply,hi.ne]) (fun i hi => by simp [put_apply,hi.ne'])
  apply finish pt hy
  rw [← he]
  apply transfer (p := id) hg continuous_id
  have hh : ht n (put x n v) < 1 := by simpa [ht,put_apply] using hv
  filter_upwards [(ht_cont n).continuousAt.eventually_lt continuousAt_const hh] with z hz
  simp [stage,step,hz.le]

lemma packed {n : ℕ} (c : Code X) (ca : Continuous c.a) (cb : Continuous c.b)
    {z : N → I} (t : I) (h : c.a (params z) ∈ quiet n)
    (hu : t ≠ 1 → ∀ᶠ q in 𝓝 (params z),
      c.a q ∈ quiet n ∧ Good (finalMap pt) (c.a q) ∧ finalMap pt (c.a q) = c.b q) :
    put (c.a (params z)) n (pack c z t) ∈ dom pt ∧
    finalMap pt (put (c.a (params z)) n (pack c z t)) = c.b (params z) := by
  let x := c.a (params z)
  let y := put x n (pack c z t)
  have hy : y n = pack c z t := by simp [y, put_apply]
  have ha : arg n y = params z := by rw [arg,hy,read_pack]
  have hh : ht n y = 3 * t.val := by rw [ht,hy,pack_app,raw]
  have hd : ∀ᶠ w in 𝓝 y, decode (w n) = some c :=
    (show Continuous (fun w : V X => w n) from continuous_eval_const _).continuousAt.tendsto.eventually
      (by rw [hy]; exact near_pack c z t)
  apply finish pt (quiet_put h _)
  change Good _ y ∧ stage pt (n+1) y = _
  by_cases lo : ht n y < 5/2
  · have ht1 : t ≠ 1 := by intro e; rw [e] at hh; norm_num at hh; linarith
    obtain ⟨_,gx,ex⟩ := (hu ht1).self_of_nhds
    have sl (i : ℕ) (hi : i ≠ n) : slide n c y i = x i := by
      simp only [slide, ha, show c.a (params z) = x from rfl, mix, BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply]
      rw [show y i = x i by simp [y,put_apply,hi], ← add_smul]
      simp
    obtain ⟨gs,es,_⟩ := replace_good pt (y := slide n c y) h gx
      (fun i hi => sl i hi.ne) (fun i hi => sl i hi.ne')
    rw [← ex, ← es]
    have cs : Continuous (slide n c) := by
      unfold slide mix
      have := ht_cont (X := X) n
      have := arg_cont (X := X) n
      fun_prop
    apply transfer gs cs
    filter_upwards [hd,(ht_cont n).continuousAt.eventually_lt continuousAt_const lo] with w hw ew
    rw [stage, step]
    split
    · rename_i hl
      simp [slide, max_eq_left (sub_nonpos.mpr hl)]
    · simp [hw,ew]
  · rw [← ha]
    apply transfer (f := c.b) (p := arg n) (Eventually.of_forall (fun _ => cb.continuousAt)) (arg_cont n)
    by_cases large : 5/2 < ht n y
    · filter_upwards [hd, continuousAt_const.eventually_lt (ht_cont n).continuousAt large] with w hw ew
      simp [stage,step,hw,show ¬ ht n w ≤ 1 by linarith,not_lt.mpr ew.le]
    have ht1 : t ≠ 1 := by intro e; rw [e] at hh; norm_num at hh; linarith
    have hn : 2 < ht n y := by linarith
    filter_upwards [hd, continuousAt_const.eventually_lt (ht_cont n).continuousAt hn,
      (arg_cont n).continuousAt.tendsto.eventually (show ∀ᶠ q in 𝓝 (arg n y), _ by
        rw [ha]; exact hu ht1)] with w hw ew qw
    simp only [stage, step, if_neg (show ¬ ht n w ≤ 1 by linarith), hw]
    split
    · simp [slide,min_eq_left (show 1 ≤ max 0 (ht n w - 1) from
        le_max_of_le_right (by linarith)), ← final_eq pt qw.1,qw.2.2]
    · rfl

def tailSet (X : Type u) := ⋃ n, quiet (X := X) n
lemma tail_convex : Convex ℝ (tailSet X) := by
  apply Directed.convex_iUnion (quiet_mono.directed_le)
  intro n
  unfold quiet
  have aux {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E) :
      Convex ℝ s → Convex ℝ (interior s) := Convex.interior
  refine aux (E := V X) _ ?_
  intro x hx y hy a b ha hb hab i hi
  change a * ht i x + b * ht i y ≤ 1
  nlinarith [hx i hi,hy i hi]

lemma zero_dom : (0 : V X) ∈ dom pt := by
  have hz : (0 : V X) ∈ quiet 0 := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [Metric.ball_mem_nhds (0 : V X) (by norm_num : (0:ℝ) < 1)] with y hy i _
    have h := (norm_coe_le_norm (y i) .ht).trans (norm_coe_le_norm y i)
    exact (le_abs_self _).trans (h.trans (by exact (dist_zero_right y).ge.trans (Metric.mem_ball.mp hy).le))
  refine ⟨?_,_,hz⟩
  filter_upwards [isOpen_interior.eventually_mem hz] with z ez
  exact (show ContinuousAt (stage pt 0) z from continuousAt_const).congr
    ((stable pt ez).mono fun _ he => he.symm)

def CanLift {E : Type u} [TopologicalSpace E] (T D : Set E) (f : E → X) :=
  ∀ {N : Type} [Fintype N] [Nonempty N] (A : Set (N → I)), IsClosed A →
    ∀ (a : (N → I) → E) (b : (N → I) → X), Continuous a → Continuous b →
    (∀ z, a z ∈ T) → (∀ z ∈ A, ∀ᶠ w in 𝓝 z, a w ∈ D ∧ f (a w) = b w) →
    ∃ g : (N → I) → E, Continuous g ∧ EqOn g a A ∧ ∀ z, g z ∈ D ∧ f (g z) = b z

lemma filler : CanLift (tailSet X) (dom pt) (finalMap pt) := by
  intro N _ _ A hA a b ca cb hta ha
  obtain ⟨n,hn⟩ := (isCompact_range ca).elim_directed_cover quiet (fun _ => isOpen_interior)
    (range_subset_iff.mpr hta) quiet_mono.directed_le
  have hq : ∀ z, a z ∈ quiet n := range_subset_iff.mp hn
  let U := interior {z | a z ∈ dom pt ∧ finalMap pt (a z) = b z}
  have hU : A ⊆ U := fun z hz => mem_interior_iff_mem_nhds.mpr (ha z hz)
  obtain ⟨r,hr,hs,hrI⟩ := exists_continuous_zero_one_of_isClosed hA
    (show IsClosed Uᶜ from isOpen_interior.isClosed_compl) (disjoint_compl_right.mono_left hU)
  let c : Code X := ⟨a ∘ project, b ∘ project⟩
  let t : (N → I) → I := fun z => projIcc 0 1 zero_le_one (2 * r z - 1)
  let s := fun z => min 1 (2 * r z)
  let g := fun z => put (a z) n (mix (s z) (a z n) (pack c z (t z)))
  have ct : Continuous t := continuous_projIcc.comp (by fun_prop)
  have cp : Continuous (fun z => pack c z (t z)) := (pack_cont c).comp (continuous_id.prodMk ct)
  refine ⟨g, ?_, ?_, ?_⟩
  · apply (put_cont n).comp (ca.prodMk ?_)
    have cn : Continuous (fun z => a z n) := (continuous_eval_const _).comp ca
    unfold s
    fun_prop
  · intro z hz
    have e : r z = 0 := hr hz
    ext i : 1
    simp [g, s, e, put_apply]
    rintro rfl; rfl
  intro z
  by_cases he : r z = 0
  · have hz : z ∈ U := by
      by_contra hnz
      have : r z = 1 := hs hnz
      linarith
    have ee : put (a z) n (a z n) = a z := by
      ext i : 1
      simp only [put_apply]
      split <;> simp_all
    simpa [g,s,he,ee] using (show a z ∈ dom pt ∧ finalMap pt (a z) = b z from Filter.Eventually.self_of_nhds (p := fun w => a w ∈ dom pt ∧ finalMap pt (a w) = b w) (mem_interior_iff_mem_nhds.mp hz))
  have aux (hz : z ∈ U) : ∀ᶠ q in 𝓝 (params z),
      c.a q ∈ quiet n ∧ Good (finalMap pt) (c.a q) ∧ finalMap pt (c.a q) = c.b q := by
    filter_upwards [proj_cont.continuousAt.eventually_mem
      (isOpen_interior.mem_nhds (show project (params z) ∈ U by rwa [recover]))] with q eq
    exact ⟨hq _, (interior_subset eq).1.1, (interior_subset eq).2⟩
  by_cases hi : 1 ≤ 2 * r z
  · have hm : c.a (params z) = a z := by simp [c,recover]
    have hb : c.b (params z) = b z := by simp [c,recover]
    have hp := packed pt (n := n) c (ca.comp proj_cont) (cb.comp proj_cont) (z := z) (t z)
      (by rw [hm]; exact hq z) (fun ht => aux (by
        by_contra hnz
        have : r z = 1 := hs hnz
        apply ht
        simp [t,this,projIcc]; norm_num))
    simpa only [hm,hb,g,s,min_eq_left hi,mix_one] using hp
  · have hz : z ∈ U := by
      by_contra hnz
      have : r z = 1 := hs hnz
      linarith
    have htz : t z = 0 := by
      apply Subtype.ext
      simp [t,projIcc, max_eq_left (show 2 * r z - 1 ≤ 0 by linarith)]
      exact Or.inr (by linarith)
    obtain ⟨hz1,hz2⟩ := (show a z ∈ dom pt ∧ finalMap pt (a z) = b z from Filter.Eventually.self_of_nhds (p := fun w => a w ∈ dom pt ∧ finalMap pt (a w) = b w) (mem_interior_iff_mem_nhds.mp hz))
    rw [← hz2]
    apply low pt (hq z) hz1.1
    simp [mix, s, min_eq_right (le_of_not_ge hi),pack_app,raw,htz]
    have hh : a z n .ht ≤ 1 := interior_subset (hq z) n le_rfl
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 1 - 2 * r z by linarith),
      lt_of_le_of_ne (hrI z).1 (Ne.symm he)]
end Pod
end
open Set Filter Topology Metric OMA.S_mo_363892
open scoped NNReal unitInterval
noncomputable section
universe u
namespace Move
variable {E : Type u} [NormedAddCommGroup E]

def Nice (f : E → E) := UniformContinuous f ∧ ∃ C : ℝ, ∀ x, dist (f x) x ≤ C

lemma Nice.comp {f g : E → E} (hf : Nice f) (hg : Nice g) : Nice (f ∘ g) := by
  obtain ⟨a,ha⟩ := hf.2
  obtain ⟨b,hb⟩ := hg.2
  exact ⟨hf.1.comp hg.1, a+b, fun x => (dist_triangle _ (g x) _).trans
    (add_le_add (ha _) (hb _))⟩

def movers (S : Set E) : Subgroup (Equiv.Perm E) where
  carrier := {f | Nice f ∧ Nice f.symm ∧ ∀ x ∉ S, f x = x}
  one_mem' := by
    have h : Nice (id : E → E) := ⟨uniformContinuous_id, 0, by simp⟩
    exact ⟨h,h,fun _ _ => rfl⟩
  mul_mem' := by
    intro f g hf hg
    exact ⟨hf.1.comp hg.1,hg.2.1.comp hf.2.1,fun x hx => by
      rw [Equiv.Perm.mul_apply,hg.2.2 x hx,hf.2.2 x hx]⟩
  inv_mem' := by
    intro f hf
    exact ⟨hf.2.1,hf.1,fun x hx => f.symm_apply_eq.mpr (hf.2.2 x hx).symm⟩

variable {S : Set E}
abbrev M (S : Set E) := ↥(movers S)
def ev (g : M S) (x : E) := g.val x
lemma nice (g : M S) : Nice (ev g) := g.property.1
lemma fixes (g : M S) (x : E) (hx : x ∉ S) : ev g x = x := g.property.2.2 x hx
@[simp] lemma ev_mul (f g : M S) (x : E) : ev (f*g) x = ev f (ev g x) := rfl
@[simp] lemma ev_one (x : E) : ev (1 : M S) x = x := rfl
@[simp] lemma cancel (g : M S) (x : E) : ev g⁻¹ (ev g x) = x := g.val.symm_apply_apply _
@[simp] lemma cancel' (g : M S) (x : E) : ev g (ev g⁻¹ x) = x := g.val.apply_symm_apply _

def Close (f g : E → E) (R e : ℝ) := ∀ x, ‖x‖ ≤ R → dist (f x) (g x) ≤ e
def box (f : M S) (R e : ℝ) : Set (M S) :=
  {g | ∃ d < e, Close (ev g) (ev f) R d ∧ Close (ev g⁻¹) (ev f⁻¹) R d}

instance mtop (S : Set E) : TopologicalSpace (M S) :=
  TopologicalSpace.generateFrom {s | ∃ f R e, s = box f R e}

variable {A : Type*} {l : Filter A}
def LocalU (F : A → E → E) (f : E → E) (l : Filter A) :=
  ∀ R e : ℝ, 0 < e → ∀ᶠ a in l, Close (F a) f R e

lemma local_id (f : M S) : LocalU ev (ev f) (𝓝 f) ∧
    LocalU (fun g : M S => ev g⁻¹) (ev f⁻¹) (𝓝 f) := by
  have h (R e : ℝ) (he : 0 < e) : ∀ᶠ g in 𝓝 f, g ∈ box f R e := by
    have ho : IsOpen (box f R e) :=
      TopologicalSpace.isOpen_generateFrom_of_mem (g := {s | ∃ a r t, s = box (S := S) a r t})
        ⟨f,R,e,rfl⟩
    exact ho.eventually_mem ⟨0,he,fun _ _ => (dist_self _).le,fun _ _ => (dist_self _).le⟩
  constructor
  · intro R e he
    filter_upwards [h R e he] with g hg x hx
    obtain ⟨d,hd,hg,_⟩ := hg
    exact (hg x hx).trans hd.le
  · intro R e he
    filter_upwards [h R e he] with g hg x hx
    obtain ⟨d,hd,_,hg⟩ := hg
    exact (hg x hx).trans hd.le

lemma cont [TopologicalSpace A] {F : A → M S}
    (h : ∀ a, LocalU (fun b => ev (F b)) (ev (F a)) (𝓝 a) ∧
      LocalU (fun b => ev (F b)⁻¹) (ev (F a)⁻¹) (𝓝 a)) : Continuous F := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨f,R,e,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro a ⟨d,hd,h₁,h₂⟩
  have hp : 0 < (e-d)/2 := by linarith
  filter_upwards [(h a).1 R _ hp,(h a).2 R _ hp] with b hb hc
  exact ⟨(e-d)/2+d,by linarith,fun x hx => (dist_triangle _ (ev (F a) x) _).trans
    (add_le_add (hb x hx) (h₁ x hx)), fun x hx =>
    (dist_triangle _ (ev (F a)⁻¹ x) _).trans (add_le_add (hc x hx) (h₂ x hx))⟩


lemma LocalU.pull {B : Type*} {k : Filter B} {p : B → A} {F : A → E → E} {f : E → E}
    (h : LocalU F f l) (hp : Tendsto p k l) : LocalU (fun b => F (p b)) f k :=
  fun R e he => hp.eventually (h R e he)

lemma LocalU.comp {F G : A → E → E} {f g : E → E}
    (hf : LocalU F f l) (hg : LocalU G g l) (nf : Nice f) (ng : Nice g) :
    LocalU (fun a => F a ∘ G a) (f ∘ g) l := by
  intro R e he
  obtain ⟨d,hd,hu⟩ := Metric.uniformContinuous_iff.mp nf.1 (e/2) (by linarith)
  obtain ⟨C,hC⟩ := ng.2
  filter_upwards [hf (d+C+R) (e/2) (by linarith),hg R (d/2) (by linarith)] with a ha hb x hx
  have h := hb x hx
  have bound : ‖G a x‖ ≤ d+C+R := by
    rw [← dist_zero_right] at hx ⊢
    linarith [dist_triangle (G a x) (g x) x,dist_triangle (G a x) x 0,hC x]
  exact (dist_triangle _ (f (G a x)) _).trans
    ((add_le_add (ha _ bound) (hu (show dist (G a x) (g x) < d by linarith)).le).trans
      (by linarith))

instance mtg (S : Set E) : IsTopologicalGroup (M S) where
  continuous_inv := by
    apply cont
    intro a
    simpa using And.intro (local_id a).2 (local_id a).1
  continuous_mul := by
    apply cont
    rintro ⟨f,g⟩
    constructor
    · exact ((local_id f).1.pull (continuous_fst.tendsto (f,g))).comp
        ((local_id g).1.pull (continuous_snd.tendsto (f,g))) (nice f) (nice g)
    · simp only [mul_inv_rev]
      exact ((local_id g).2.pull (continuous_snd.tendsto (f,g))).comp
        ((local_id f).2.pull (continuous_fst.tendsto (f,g))) (nice g⁻¹) (nice f⁻¹)

lemma ev_cont (x : E) : Continuous (fun f : M S => ev f x) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [(local_id f).1 ‖x‖ (e/2) (by linarith)] with g hg
  exact lt_of_le_of_lt (hg x le_rfl) (by linarith)

lemma plusNice (v : E) : Nice (fun x => x + v) := by
  refine ⟨uniformContinuous_id.add uniformContinuous_const, ‖v‖, fun x => ?_⟩
  simp [dist_eq_norm]

lemma LocalU.plus {v : A → E} {w : E} (h : Tendsto v l (𝓝 w)) :
    LocalU (fun a x => x + v a) (fun x => x + w) l := by
  intro R e he
  filter_upwards [Metric.tendsto_nhds.mp h e he] with a ha x _
  simpa using ha.le


variable (D : Set E)
abbrev Upper := D ×ˢ Ioi (0 : ℝ)
def v (t : I) : E × ℝ := (0, (t:ℝ)/(1-(t:ℝ)))
def shift (t : I) (g : M (Upper D)) : M (Upper D) :=
  let w := v (E := E) t
  ⟨{ toFun := fun x => ev g (x + -w) + w
     invFun := fun x => ev g⁻¹ (x + -w) + w
     left_inv := by intro x; simp
     right_inv := by intro x; simp },
    (plusNice w).comp ((nice g).comp (plusNice (-w))),
    (plusNice w).comp ((nice g⁻¹).comp (plusNice (-w))),
    by
      intro x hx
      change ev g (x + -w) + w = x
      rw [fixes]
      · simp
      · intro h
        apply hx
        have hp : 0 ≤ w.2 := div_nonneg t.property.1 (sub_nonneg.mpr t.property.2)
        have hh : 0 < x.2 + -w.2 := h.2
        exact ⟨by simpa [w,v] using h.1,show 0 < x.2 by linarith⟩⟩

def push (t : I) (g : M (Upper D)) := if t = 1 then 1 else shift D t g

lemma push_loc [TopologicalSpace A] {p : A → I} {G : A → M (Upper D)}
    (a : A) (hp : Continuous p) (hg : Continuous G) :
    LocalU (fun b => ev (push D (p b) (G b))) (ev (push D (p a) (G a))) (𝓝 a) := by
  by_cases ht : p a = 1
  · intro R e he
    have h : ∀ᶠ b in 𝓝 a, R * (1-(p b:ℝ)) < (p b:ℝ) :=
      ContinuousAt.eventually_lt (f := fun b => R * (1-(p b:ℝ)))
        (g := fun b => (p b:ℝ)) (by fun_prop) (by fun_prop) (by simp [ht])
    filter_upwards [h] with b hb x hx
    simp only [push,ht,if_true,ev_one]
    split
    · simpa using he.le
    next hn =>
      change dist (ev (G b) (x + -v (p b)) + v (p b)) x ≤ e
      have hl : (p b:ℝ) < 1 := lt_of_le_of_ne (p b).property.2 (fun h => hn (Subtype.ext h))
      have hr : R ≤ (v (E := E) (p b)).2 := (le_div_iff₀ (by linarith : 0 < 1-(p b:ℝ))).mpr hb.le
      have hxx : x.2 ≤ R := (le_abs_self _).trans ((le_max_right ‖x.1‖ ‖x.2‖).trans hx)
      rw [fixes]
      · simpa using he.le
      · intro hz
        have hz' : 0 < x.2 + -(v (E := E) (p b)).2 := hz.2
        linarith
  have hn : (1-(p a:ℝ)) ≠ 0 := sub_ne_zero.mpr (fun h => ht (Subtype.ext h.symm))
  have hw : Tendsto (fun b => v (E := E) (p b)) (𝓝 a) (𝓝 (v (p a))) := by
    apply ContinuousAt.tendsto
    unfold v
    fun_prop
  have hh := (LocalU.plus hw).comp (((local_id (G a)).1.pull (hg.tendsto a)).comp
    (LocalU.plus hw.neg) (nice _) (plusNice _)) (plusNice _) ((nice _).comp (plusNice _))
  intro R e he
  filter_upwards [hh R e he,hp.continuousAt.eventually_ne ht] with b hb hne
  simp only [push,if_neg ht,if_neg hne]
  exact hb


lemma inv_push (t : I) (g : M (Upper D)) : (push D t g)⁻¹ = push D t g⁻¹ := by
  unfold push
  split
  · simp
  · rfl

instance contract : ContractibleSpace (M (Upper D)) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨1, ⟨⟨⟨fun z => push D z.1 z.2, ?_⟩, ?_, ?_⟩⟩⟩
  · apply cont
    intro a
    constructor
    · exact push_loc D a continuous_fst continuous_snd
    · simp only [inv_push]
      exact push_loc D a continuous_fst continuous_snd.inv
  · intro g
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change ev (push D 0 g) x = ev g x
    rw [push,if_neg zero_ne_one]
    change ev g (x + -v 0) + v 0 = ev g x
    have hz : v (E := E) 0 = 0 := by ext <;> simp [v]
    simp [hz]
  · intro g
    change push D 1 g = 1
    simp [push]


variable [NormedSpace ℝ E] [CompleteSpace E]
variable {c : E} {r : ℝ}
def wt (c : E) (r : ℝ) (x : E) := max (1 - dist x c / r) 0
lemma wt_le (c x : E) (hr : 0 < r) : ‖wt c r x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (div_nonneg dist_nonneg hr.le)) zero_le_one

abbrev Near (c : E) (r : ℝ) := ↥(ball c (r/2))
def bump (y : Near c r) (x : E) := wt c r x • (y.val - c)
def slide (y : Near c r) (x : E) := x + bump y x

lemma bdist (hr : 0 < r) (y : Near c r) (x z : E) :
    dist (bump y x) (bump y z) ≤ (1/2:ℝ) * dist x z := by
  rw [bump,bump,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,← dist_eq_norm]
  have h : |wt c r x - wt c r z| ≤ dist x z / r := by
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right ((abs_dist_sub_le z x c).trans (dist_comm z x).le) hr.le
  have hy : dist y.val c < r/2 := y.property
  apply (mul_le_mul h hy.le dist_nonneg (div_nonneg dist_nonneg hr.le)).trans
  field_simp
  exact le_rfl

lemma lower (hr : 0 < r) (y : Near c r) (x z : E) :
    dist x z ≤ 2 * dist (slide y x) (slide y z) := by
  have h := dist_sub_sub_le (slide y x) (bump y x) (slide y z) (bump y z)
  simp only [slide,add_sub_cancel_right] at *
  linarith [bdist hr y x z]

lemma bij (hr : 0 < r) (y : Near c r) : Function.Bijective (slide y) := by
  constructor
  · intro x z h
    have hh := lower hr y x z
    rw [h,dist_self] at hh
    exact dist_le_zero.mp (by linarith)
  intro z
  have hc : ContractingWith (⟨1/2,by norm_num⟩ : ℝ≥0) (fun x => z - bump y x) := by
    refine ⟨by exact_mod_cast (show (1:ℝ)/2 < 1 by norm_num),LipschitzWith.of_dist_le_mul ?_⟩
    intro x w
    rw [dist_sub_left]
    exact bdist hr y _ _
  exact ⟨_, (eq_sub_iff_add_eq.mp hc.fixedPoint_isFixedPt.symm)⟩


lemma slide_dist (hr : 0 < r) (y z : Near c r) (x : E) :
    dist (slide y x) (slide z x) ≤ dist y z := by
  rw [slide,slide,dist_add_left,bump,bump,dist_smul₀,dist_sub_right]
  exact mul_le_of_le_one_left dist_nonneg (wt_le _ _ hr)

lemma disp (hr : 0 < r) (y : Near c r) (x : E) :
    dist (slide y x) x ≤ dist y.val c := by
  simp only [slide, dist_eq_norm,add_sub_cancel_left,bump,norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (wt_le _ _ hr)

def move (hr : 0 < r) (h : ball c r ⊆ S) (y : Near c r) : M S := by
  let f := Equiv.ofBijective (slide y) (bij hr y)
  have hf (x : E) : slide y (f.symm x) = x := f.apply_symm_apply x
  refine ⟨f, ⟨?_,dist y.val c,disp hr y⟩,⟨?_,dist y.val c,?_⟩,?_⟩
  · apply (show LipschitzWith 2 (slide y) from ?_).uniformContinuous
    apply LipschitzWith.of_dist_le_mul
    intro x z
    push_cast
    exact (dist_add_add_le _ _ _ _).trans (by linarith [bdist hr y x z, dist_nonneg (x := x) (y := z)])
  · apply (show LipschitzWith 2 f.symm from ?_).uniformContinuous
    apply LipschitzWith.of_dist_le_mul
    intro x z
    simpa only [hf,NNReal.coe_ofNat] using lower hr y (f.symm x) (f.symm z)
  · intro x
    simpa only [hf,dist_comm] using disp hr y (f.symm x)
  · intro x hx
    have hb : r ≤ dist x c := le_of_not_gt (fun he => hx (h (mem_ball.mpr he)))
    have hw : wt c r x = 0 := max_eq_right (sub_nonpos.mpr ((one_le_div hr).mpr hb))
    change slide y x = x
    simp [slide,bump,hw]

lemma move_at (hr : 0 < r) (h : ball c r ⊆ S) (y : Near c r) :
    ev (move hr h y) c = y.val := by
  change slide y c = _
  simp [slide,bump,wt]

lemma move_cont (hr : 0 < r) (h : ball c r ⊆ S) : Continuous (move hr h) := by
  apply cont
  intro y
  constructor
  · intro R e he
    filter_upwards [ball_mem_nhds y he] with z hz x _
    exact (slide_dist hr z y x).trans (mem_ball.mp hz).le
  · intro R e he
    filter_upwards [ball_mem_nhds y (half_pos he)] with z hz x _
    let u := ev (move hr h z)⁻¹ x
    let w := ev (move hr h y)⁻¹ x
    have hu : slide z u = x := cancel' (move hr h z) x
    have hw : slide y w = x := cancel' (move hr h y) x
    have hl := lower hr z u w
    have hd := slide_dist hr z y w
    rw [hu,dist_comm x] at hl
    rw [hw] at hd
    change dist u w ≤ e
    linarith [mem_ball.mp hz]


def orb (S : Set E) (o : E) := range (fun g : M S => ev g o)
variable {o : E}

lemma orb_sub (ho : o ∈ S) : orb S o ⊆ S := by
  rintro _ ⟨g,rfl⟩
  by_contra hx
  have h := fixes g⁻¹ _ hx
  rw [cancel] at h
  exact hx (h ▸ ho)

lemma in_orb (ho : o ∈ S) (hs : IsOpen S) {Z : Type*} [TopologicalSpace Z]
    [PreconnectedSpace Z] {a : Z → E} (ha : Continuous a) (hh : ∀ z, a z ∈ S)
    (z : Z) (hz : a z ∈ orb S o) (w : Z) : a w ∈ orb S o := by
  have hl (x : Z) : ∀ᶠ y in 𝓝 x, (a x ∈ orb S o ↔ a y ∈ orb S o) := by
    obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp hs _ (hh x)
    filter_upwards [ha.continuousAt.eventually_mem (ball_mem_nhds (a x) (half_pos hr))] with y hy
    let g := move hr h ⟨a y,hy⟩
    have hg : ev g (a x) = a y := move_at hr h _
    constructor
    · rintro ⟨f,hf⟩
      exact ⟨g*f,by simp only [ev_mul,show ev f o = a x from hf,hg]⟩
    · rintro ⟨f,hf⟩
      exact ⟨g⁻¹*f,by simp only [ev_mul,show ev f o = a y from hf,← hg,cancel]⟩
  have hc : IsClopen (a ⁻¹' orb S o) := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun x hx => (hl x).mono fun y hy => mt hy.mpr hx
    · exact isOpen_iff_mem_nhds.mpr fun x hx => (hl x).mono fun y hy => hy.mp hx
  exact (show w ∈ a ⁻¹' orb S o by rw [hc.eq_univ ⟨z,hz⟩]; trivial)

def stab (S : Set E) (o : E) : Subgroup (M S) where
  carrier := {g | ev g o = o}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    change ev b o = o at hb
    rw [mem_setOf,ev_mul,hb]
    exact ha
  inv_mem' := by
    intro a ha
    change ev a o = o at ha
    exact (congrArg (ev a⁻¹) ha.symm).trans (cancel _ _)

def proj (S : Set E) (o : E) : C(M S, ↥(orb S o)) :=
  ⟨fun g => ⟨ev g⁻¹ o,g⁻¹,rfl⟩, ((ev_cont o).comp continuous_inv).subtype_mk _⟩




lemma invariant (g : stab S o) (f : M S) : proj S o (g • f) = proj S o f := by
  apply Subtype.ext
  change ev (g.val*f)⁻¹ o = ev f⁻¹ o
  rw [mul_inv_rev,ev_mul, show ev g.val⁻¹ o = o from (g⁻¹ : stab S o).property]

lemma principal (ho : o ∈ S) (hs : IsOpen S) :
    IsPrincipalBundle (stab S o) (proj S o) := by
  refine ⟨invariant,fun b => ?_⟩
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp hs _ (orb_sub ho b.property)
  obtain ⟨k,hk⟩ := b.property
  let U : Set ↥(orb S o) := Subtype.val ⁻¹' ball b.val (r/2)
  let p := proj S o
  let m : ↥U → Near b.val r := fun y => ⟨y.val.val,y.property⟩
  have cm : Continuous m := continuous_subtype_val.subtype_val.subtype_mk _
  let s : ↥U → M S := fun y => move hr h (m y) * k
  have cs : Continuous s := ((move_cont hr h).comp cm).mul continuous_const
  have sec (y : ↥U) : ev (s y) o = y.val.val := by
    rw [show s y = _ * k from rfl,ev_mul,show ev k o = b.val from hk]
    exact move_at hr h _
  let q : ↥(p ⁻¹' U) → ↥U := fun f => ⟨p f.val,f.property⟩
  have cq : Continuous q := (p.continuous.comp continuous_subtype_val).subtype_mk _
  let a : ↥(p ⁻¹' U) → stab S o := fun f => ⟨f.val * s (q f), by
    change ev (f.val * s (q f)) o = o
    rw [ev_mul,sec]
    exact cancel' f.val o⟩
  have ca : Continuous a :=
    (continuous_subtype_val.mul (cs.comp cq)).subtype_mk _
  let d : ↥U × ↥(stab S o) → M S := fun z => z.2.val * (s z.1)⁻¹
  have cd : Continuous d := continuous_snd.subtype_val.mul (cs.comp continuous_fst).inv
  have hd (z : ↥U × ↥(stab S o)) : p (d z) = z.1.val := by
    apply (invariant z.2 (s z.1)⁻¹).trans
    apply Subtype.ext
    change ev ((s z.1)⁻¹)⁻¹ o = _
    rw [inv_inv,sec]
  let i : ↥U × ↥(stab S o) → ↥(p ⁻¹' U) :=
    fun z => ⟨d z,show p (d z) ∈ U from (hd z).symm ▸ z.1.property⟩
  have hi (z : ↥U × ↥(stab S o)) : q (i z) = z.1 := Subtype.ext (hd z)
  let φ : ↥(p ⁻¹' U) ≃ₜ ↥U × ↥(stab S o) :=
    { toFun := fun f => (q f,a f)
      invFun := i
      left_inv := by
        intro f
        apply Subtype.ext
        exact mul_inv_cancel_right _ _
      right_inv := by
        intro z
        refine Prod.ext (hi z) (Subtype.ext ?_)
        change (z.2.val * (s z.1)⁻¹) * s (q (i z)) = z.2.val
        rw [hi,inv_mul_cancel_right]
      continuous_toFun := cq.prodMk ca
      continuous_invFun := cd.subtype_mk _ }
  refine ⟨U,isOpen_ball.preimage continuous_subtype_val,mem_ball_self (half_pos hr),
    φ,fun _ => rfl,?_⟩
  intro g f hg
  have he : q ⟨g • f.val,hg⟩ = q f := Subtype.ext (invariant g _)
  refine Prod.ext he (Subtype.ext ?_)
  change g.val * f.val * s (q ⟨g • f.val,hg⟩) = g.val * (f.val * s (q f))
  rw [he,mul_assoc]

end Move
end

open Set Filter Topology OMA.S_mo_363892
open scoped unitInterval
noncomputable section
universe u
namespace Patch

def clip (t : I) := projIcc 0 1 zero_le_one (3*(t:ℝ)-1)
lemma cc : Continuous clip := continuous_projIcc.comp (by fun_prop)

lemma left {t : I} (h : 3*(t:ℝ)-1 < 0) : clip t = 0 := projIcc_of_le_left _ h.le
lemma right {t : I} (h : 1 < 3*(t:ℝ)-1) : clip t = 1 := projIcc_of_right_le _ h.le
@[simp] lemma c0 : clip 0 = 0 := left (by norm_num)
@[simp] lemma c1 : clip 1 = 1 := right (by norm_num)

variable {N : Type}
def flat (y : N → I) : N → I := fun i => clip (y i)
lemma cf : Continuous (flat (N := N)) := by exact continuous_pi fun i => cc.comp (continuous_apply i)
lemma collar {y : N → I} (hy : y ∈ Cube.boundary N) :
    ∀ᶠ w in 𝓝 y, flat w ∈ Cube.boundary N := by
  rcases hy with ⟨i,h|h⟩
  · have hh : ∀ᶠ w in 𝓝 y, 3*(w i:ℝ)-1 < 0 :=
      ContinuousAt.eventually_lt (f := fun w : N → I => 3*(w i:ℝ)-1)
        (by apply Continuous.continuousAt; fun_prop) continuousAt_const (by simp [h])
    exact hh.mono fun w hw => ⟨i,Or.inl (left hw)⟩
  · have hh : ∀ᶠ w in 𝓝 y, 1 < 3*(w i:ℝ)-1 :=
      ContinuousAt.eventually_lt (g := fun w : N → I => 3*(w i:ℝ)-1)
        continuousAt_const (by apply Continuous.continuousAt; fun_prop) (by norm_num [h])
    exact hh.mono fun w hw => ⟨i,Or.inr (right hw)⟩

lemma bd_closed (N : Type) [Fintype N] : IsClosed (Cube.boundary N) := by
  have h : Cube.boundary N = ⋃ i : N, {y : N → I | y i = 0 ∨ y i = 1} := by
    ext y; simp [Cube.boundary]
  rw [h]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

def warp (t x : I) : I :=
  projIcc 0 1 zero_le_one ((1-(t:ℝ))*(x:ℝ) + (t:ℝ)*(clip x:ℝ))
lemma w0 (x : I) : warp 0 x = x := by simp [warp,projIcc_of_mem _ x.property]
lemma w1 (x : I) : warp 1 x = clip x := by simp [warp,projIcc_of_mem _ (clip x).property]

variable {X : Type u} [TopologicalSpace X] {x : X}

lemma flat_hom (p q : GenLoop N X x) (he : ∀ y, q.val y = p.val (flat y)) :
    GenLoop.Homotopic p q := by
  let H := fun z : I × (N → I) => p.val (fun i => warp z.1 (z.2 i))
  refine ⟨⟨⟨⟨H,?_⟩,?_,?_⟩,?_⟩⟩
  · apply p.val.continuous.comp
    apply continuous_pi
    intro i
    apply continuous_projIcc.comp
    have cc := cc
    fun_prop
  · intro y
    simp [H,w0]
  · intro y
    simp [H,w1,he]
    rfl
  · intro t y hy
    change H (t,y) = p.val y
    rw [p.property y hy]
    apply p.property
    rcases hy with ⟨i,h|h⟩
    · exact ⟨i,Or.inl (by simp [h,warp,projIcc])⟩
    · refine ⟨i,Or.inr ?_⟩
      simp [h,warp,projIcc]


variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T O : Set E} {f : E → X}

def Fill (T O : Set E) (f : E → X) : Prop :=
  ∀ {N : Type} [Fintype N] [Nonempty N]
    (a : (N → I) → E) (b : (N → I) → X), Continuous a → Continuous b →
    (∀ z, a z ∈ T) → (∀ z ∈ Cube.boundary N, a z ∈ O ∧ f (a z) = b z) →
    ∃ g : C((N → I), ↥O), (∀ z ∈ Cube.boundary N, (g z).val = a (flat z)) ∧
      ∀ z, f (g z).val = b (flat z)

def pack (t : I) (y : N → I) (i : Option N) := i.elim t y
lemma cp : Continuous (fun z : I × (N → I) => pack z.1 z.2) := by
  apply continuous_pi
  intro i
  cases i
  · exact continuous_fst
  · rename_i i
    exact (continuous_apply i).comp (continuous_snd (X := I) (Y := N → I))

def blend (t : I) (a b : E) := (1-(t:ℝ)) • a + (t:ℝ) • b
@[simp] lemma b0 (a b : E) : blend 0 a b = a := by simp [blend]
@[simp] lemma b1 (a b : E) : blend 1 a b = b := by simp [blend]
@[simp] lemma bs (t : I) (a : E) : blend t a a = a := by
  rw [blend,← add_smul]; simp

variable (F : C(↥O,X)) (hf : ∀ a, F a = f a.val)
include hf

lemma surject (hsub : O ⊆ T) (fill : Fill T O f) (a : ↥O)
    [Fintype N] [Nonempty N] (p : GenLoop N X (F a)) :
    ∃ q : GenLoop N ↥O a, GenLoop.Homotopic p
      (⟨F.comp q.val,fun y hy => by simp [q.property y hy]⟩ : GenLoop N X (F a)) := by
  obtain ⟨g,hg,hf'⟩ := fill (fun _ => a.val) p.val continuous_const p.val.continuous
    (fun _ => hsub a.property) (fun z hz => ⟨a.property,(hf a).symm.trans (p.property z hz).symm⟩)
  refine ⟨⟨g, fun y hy => Subtype.ext (hg y hy)⟩,flat_hom _ _ ?_⟩
  intro y
  exact (hf _).trans (hf' y)


lemma inject (hsub : O ⊆ T) (hc : Convex ℝ T) (fill : Fill T O f) (a : ↥O)
    [Fintype N] (p q : GenLoop N ↥O a)
    (H : (F.comp p.val).HomotopyRel (F.comp q.val) (Cube.boundary N)) :
    GenLoop.Homotopic p q := by
  let y : (Option N → I) → N → I := fun z i => z (some i)
  let d := fun z : Option N → I => blend (z none) (p.val (y z)).val (q.val (y z)).val
  let b := fun z : Option N → I => H (z none,y z)
  have cy : Continuous y := by unfold y; fun_prop
  have cd : Continuous d := by unfold d blend; fun_prop
  have cb : Continuous b := H.continuous.comp ((continuous_apply none).prodMk cy)
  have hd (z) : d z ∈ T :=
    hc (hsub (p.val (y z)).property) (hsub (q.val (y z)).property)
      (sub_nonneg.mpr (z none).property.2) (z none).property.1 (sub_add_cancel _ _)
  have side (z) (hz : y z ∈ Cube.boundary N) : d z = a.val := by
    unfold d
    rw [p.property _ hz,q.property _ hz,bs]
  have ends (z) (hz : z ∈ Cube.boundary (Option N)) :
      d z ∈ O ∧ f (d z) = b z := by
    obtain ⟨i,hi⟩ := hz
    cases i with
    | none =>
      rcases hi with hi|hi
      · simp only [d,b,hi,b0,H.apply_zero,ContinuousMap.comp_apply]
        exact ⟨Subtype.property _,(hf _).symm⟩
      · simp only [d,b,hi,b1,H.apply_one,ContinuousMap.comp_apply]
        exact ⟨Subtype.property _,(hf _).symm⟩
    | some i =>
      have hy : y z ∈ Cube.boundary N := ⟨i,hi⟩
      rw [side z hy]
      refine ⟨a.property,?_⟩
      simp only [b,H.eq_fst _ hy,ContinuousMap.comp_apply,p.property _ hy,hf]
  obtain ⟨g,hg,_⟩ := fill d b cd cb hd ends
  let k := fun z : I × (N → I) => g (pack z.1 z.2)
  have ck : Continuous k := g.continuous.comp cp
  have sk (t : I) (w : N → I) (hw : w ∈ Cube.boundary N) : k (t,w) = a := by
    apply Subtype.ext
    apply (hg _ (show pack t w ∈ Cube.boundary (Option N) by
      obtain ⟨i,hi⟩ := hw
      exact ⟨some i,hi⟩)).trans
    exact side _ (show flat w ∈ Cube.boundary N from (collar hw).self_of_nhds)
  let l : I → GenLoop N ↥O a := fun t =>
    ⟨⟨fun w => k (t,w),ck.comp (continuous_const.prodMk continuous_id)⟩,sk t⟩
  have hl : GenLoop.Homotopic (l 0) (l 1) :=
    ⟨⟨⟨⟨k,ck⟩,fun _ => rfl,fun _ => rfl⟩,fun t w hw =>
      (sk t w hw).trans (sk 0 w hw).symm⟩⟩
  refine (flat_hom p (l 0) ?_).trans (hl.trans (flat_hom q (l 1) ?_).symm)
  · intro w
    apply Subtype.ext
    apply (hg (pack 0 w) ⟨none,Or.inl rfl⟩).trans
    change blend (clip 0) (p.val (flat w)).val (q.val (flat w)).val = _
    rw [c0,b0]
  · intro w
    apply Subtype.ext
    apply (hg (pack 1 w) ⟨none,Or.inr rfl⟩).trans
    change blend (clip 1) (p.val (flat w)).val (q.val (flat w)).val = _
    rw [c1,b1]


lemma weak [PathConnectedSpace X] [PathConnectedSpace ↥O]
    (hsub : O ⊆ T) (hc : Convex ℝ T) (fill : Fill T O f) :
    IsWeakHomotopyEquiv F := by
  constructor
  · obtain ⟨⟨z⟩,hs⟩ := (pathConnectedSpace_iff_zerothHomotopy (X := ↥O)).mp inferInstance
    have ht := ((pathConnectedSpace_iff_zerothHomotopy (X := X)).mp inferInstance).2
    exact ⟨fun _ _ _ => hs.elim _ _,fun _ => ⟨z,ht.elim _ _⟩⟩
  intro n a
  constructor
  · rintro ⟨p⟩ ⟨q⟩ h
    apply Quotient.sound
    have hh : (F.comp p.val).HomotopicRel (F.comp q.val) (Cube.boundary (Fin (n+1))) :=
      Quotient.exact h
    exact inject F hf hsub hc fill a p q hh.some
  · rintro ⟨p⟩
    obtain ⟨q,hq⟩ := surject F hf hsub fill a p
    exact ⟨Quotient.mk _ q,Quotient.sound hq.symm⟩

omit hf in
lemma weak_id (Y : Type u) [TopologicalSpace Y] : IsWeakHomotopyEquiv (ContinuousMap.id Y) := by
  constructor
  · have h : mapZerothHomotopy (ContinuousMap.id Y) = id := by
      funext z
      induction z using Quotient.inductionOn
      rfl
    rw [h]
    exact Function.bijective_id
  intro n y
  have h : mapHomotopyGroup (ContinuousMap.id Y) (n+1) y = id := by
    funext z
    induction z using Quotient.inductionOn
    rfl
  rw [h]
  exact Function.bijective_id

end Patch
end
open Set Filter Topology OMA.S_mo_363892 Move
open scoped unitInterval
noncomputable section
universe u
namespace Patch
variable {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace X] {T D : Set E} {f : E → X} {o : E × ℝ}

lemma orbital_fill (ho : o ∈ Upper D) (hs : IsOpen D)
    (hl : Pod.CanLift T D f) :
    Fill (Upper T) (orb (Upper D) o) (fun z => f z.1) := by
  intro N _ _ a b ca cb ha hb
  have hsub := orb_sub ho
  obtain ⟨g,cg,hg,hf⟩ := hl (Cube.boundary N) (bd_closed N)
    (fun z => (a (flat z)).1) (b ∘ flat) (ca.fst.comp cf) (cb.comp cf)
    (fun z => (ha _).1) (fun z hz => (collar hz).mono fun w hw =>
      ⟨(hsub (hb _ hw).1).1,(hb _ hw).2⟩)
  let G := fun z => (g z,(a (flat z)).2)
  have cG : Continuous G := cg.prodMk (ca.snd.comp cf)
  have eq (z) (hz : z ∈ Cube.boundary N) : G z = a (flat z) :=
    Prod.ext (hg hz) rfl
  have hG (z) : G z ∈ Upper D := ⟨(hf z).1,(ha _).2⟩
  have hz : (0 : N → I) ∈ Cube.boundary N := ⟨Classical.arbitrary N,Or.inl rfl⟩
  have hm : G 0 ∈ orb (Upper D) o := by
    rw [eq _ hz]
    exact (hb _ (collar hz).self_of_nhds).1
  have hO := in_orb ho (hs.prod isOpen_Ioi) cG hG _ hm
  exact ⟨⟨fun z => ⟨G z,hO z⟩,cG.subtype_mk _⟩,eq,fun z => (hf z).2⟩

lemma realize [PathConnectedSpace X] (ho : o ∈ Upper D) (hs : IsOpen D)
    (ht : D ⊆ T) (hc : Convex ℝ T) (hf : ∀ x ∈ D, ContinuousAt f x)
    (hl : Pod.CanLift T D f) :
    IsClassifyingSpace (stab (Upper D) o) ↥(orb (Upper D) o) ∧
    WeaklyEquivalent X ↥(orb (Upper D) o) := by
  let p := proj (Upper D) o
  have hp : Function.Surjective p := by
    rintro ⟨_,g,rfl⟩
    refine ⟨g⁻¹,Subtype.ext ?_⟩
    change ev (g⁻¹)⁻¹ o = ev g o
    rw [inv_inv]
  letI := hp.pathConnectedSpace p.continuous
  let F : C(↥(orb (Upper D) o),X) :=
    ⟨fun z => f z.val.1,continuous_iff_continuousAt.mpr fun z =>
      (hf _ (orb_sub ho z.property).1).comp (f := fun z : ↥(orb (Upper D) o) => z.val.1) continuous_subtype_val.fst.continuousAt⟩
  have sub : orb (Upper D) o ⊆ Upper T := fun z hz =>
    ⟨ht (orb_sub ho hz).1,(orb_sub ho hz).2⟩
  exact ⟨⟨M (Upper D),inferInstance,inferInstance,inferInstance,inferInstance,p,
    principal ho (hs.prod isOpen_Ioi)⟩,
    ⟨_,inferInstance,F,ContinuousMap.id _,weak (f := fun z : E × ℝ => f z.1) F (fun _ => rfl) sub
      (hc.prod (convex_Ioi _)) (orbital_fill ho hs hl),weak_id _⟩⟩

end Patch
end


open Pod Move
set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_363892.main := by
  intro X _ _
  let pt := Classical.arbitrary X
  let o : V X × ℝ := (0,1)
  have ho : o ∈ Upper (dom pt) := ⟨zero_dom pt,show (0 : ℝ) < 1 from zero_lt_one⟩
  refine ⟨stab (Upper (dom pt)) o,inferInstance,inferInstance,inferInstance,
    ↥(orb (Upper (dom pt)) o),inferInstance,?_⟩
  exact Patch.realize (T := tailSet X) (f := finalMap pt) ho (dom_open pt) (fun _ h => Set.mem_iUnion.mpr h.2)
    (tail_convex (X := X)) (fun _ h => h.1.self_of_nhds) (filler pt)

