import OMAStatements.S_mo_449897

/-!
# The Fourier algebra of a directed union, with its norm
Source: https://mathoverflow.net/questions/449897/fourier-algebra-of-the-direct-limit-of-groups
Credit: @Cameron-Lyons

For subgroup embeddings, form the bounded compatible families of
stage Fourier functions with continuous common values. Inside these,
take the closure, in the supremum of the individual Fourier norms,
of families vanishing off a common compact subset of the limit.
This produces precisely A(G), isometrically, with pointwise operations.
Compactness of the support is tested on the whole group and is not
replaced by separate compactness tests on the stages. The counterexample
at the end applies, for instance, to the union of the finite Boolean
groups of ranks n with discrete limit.

For applications of the definitions see Eymard,
L'algèbre de Fourier d'un groupe localement compact (1964),
https://www.numdam.org/item/10.24033/bsmf.1607.pdf
and the preliminaries of The weak Haagerup property II: Examples,
https://arxiv.org/pdf/1405.5820 .
The coefficient norm is the minimum product of vector norms.
By reciprocal rescaling the norms may be taken equal, and conversely
two vectors with squared norms ≤ r give a product ≤ r. Thus a continuous
invariant Gram matrix with the specified cross coefficient encodes
exactly a coefficient of norm ≤ r. Left shifts on the coordinate vectors
preserve inner products and hence induce unitary operators on their
closed span. Their action is continuous by the norm-of-difference
identity on generators, then density and isometry. This explains the
equivalent kernel definition in the statement.

Here is the key issue in gluing. Bounded positive completions chosen at
different stages may disagree, and even pointwise limits of continuous
positive kernels may be discontinuous. We take a common ultrafilter limit
of finite tests. We get continuity back by projecting onto the two cyclic
subspaces successively. These projections also force descent through
arbitrary kernels of the stage maps, allowing a second formula using
Fourier–Stieltjes algebras for non-embedding systems. All these steps are
proved below, including the Gram construction on an infinite index set.
-/

namespace OMA.S_mo_449897

open Function Filter Set
open scoped Classical Topology ComplexOrder ComplexConjugate InnerProductSpace BigOperators

noncomputable section

/-! ## A positive matrix on an arbitrary index set as a Gram matrix -/

/-- The scalar pre-inner product associated to an arbitrary positive kernel. -/
abbrev inducedCore {X : Type*} {A : Matrix X X ℂ} (h : A.PosSemidef) :
    PreInnerProductSpace.Core ℂ (X →₀ ℂ) where
  inner v w := v.sum fun i z => w.sum fun j u => star z * A i j * u
  conj_inner_symm v w := by
    rw [starRingEnd_apply]
    simp only [star_finsuppSum, Pi.star_apply, star_mul, star_star, h.1.apply]
    rw [Finsupp.sum_comm]
    simp only [mul_assoc]
  re_inner_nonneg v := (RCLike.nonneg_iff.mp (h.2 v)).1
  add_left v w u := by
    rw [Finsupp.sum_add_index'] <;> simp [add_mul, Finsupp.sum_add]
  smul_left v w c := by
    rw [Finsupp.sum_smul_index] <;>
      simp [Finsupp.mul_sum, mul_assoc]

section

universe u
open UniformSpace

lemma features {X : Type u} {A : Matrix X X ℂ} (h : A.PosSemidef) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (v : X → E), ∀ i j, ⟪v i, v j⟫_ℂ = A i j := by
  let c := inducedCore h
  let _ : SeminormedAddCommGroup (X →₀ ℂ) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  let _ : InnerProductSpace ℂ (X →₀ ℂ) := .ofCore c
  refine ⟨Completion (X →₀ ℂ), inferInstance, inferInstance, inferInstance,
    fun i => (↑(Finsupp.single i (1 : ℂ)) : Completion (X →₀ ℂ)), ?_⟩
  intro i j
  rw [Completion.inner_coe]
  change (Finsupp.single i (1 : ℂ)).sum (fun a z =>
    (Finsupp.single j (1 : ℂ)).sum fun b w => star z * A a b * w) = A i j
  simp

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- No finiteness assumption on the row set. -/
lemma gramPos {X : Type*} (v : X → E) : (Matrix.gram ℂ v).PosSemidef := by
  refine ⟨Matrix.isHermitian_gram ℂ v, ?_⟩
  intro f
  let z := f.sum fun i w => w • v i
  have h : (f.sum fun i xi => f.sum fun j xj =>
      star xi * Matrix.gram ℂ v i j * xj) = ⟪z, z⟫_ℂ := by
    unfold z
    rw [Finsupp.sum_inner]
    simp only [Finsupp.inner_sum]
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, Matrix.gram_apply,
      mul_comm]
  rw [h, RCLike.nonneg_iff]
  exact ⟨inner_self_nonneg, inner_self_im z⟩

end

/-! ## Translated inner products on a total set -/

section

variable {G : Type*} [Group G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {v : G → E} {t : G} {a b c d : E}

def OrbitGram (v : G → E) : Prop :=
  ∀ t g h, ⟪v (t * g), v (t * h)⟫_ℂ = ⟪v g, v h⟫_ℂ

def SpaceOf (v : G → E) : Submodule ℂ E :=
  (Submodule.span ℂ (Set.range v)).topologicalClosure

/-- Compare two vectors against two labellings of the same total set. -/
def Match (v : G → E) (t : G) (a b : E) : Prop :=
  ∀ g, ⟪a, v g⟫_ℂ = ⟪b, v (t * g)⟫_ℂ

lemma Match.symm (m : Match v t a b) : Match v t⁻¹ b a := by
  intro g
  simpa using (m (t⁻¹ * g)).symm

lemma Match.add (m : Match v t a b) (n : Match v t c d) :
    Match v t (a+c) (b+d) := by
  intro g
  rw [inner_add_left, m g, n g, inner_add_left]

lemma Match.sub (m : Match v t a b) (n : Match v t c d) :
    Match v t (a-c) (b-d) := by
  intro g
  rw [inner_sub_left, m g, n g, inner_sub_left]

lemma Match.smul (m : Match v t a b) (z : ℂ) : Match v t (z • a) (z • b) := by
  intro g
  rw [inner_smul_left, m g, inner_smul_left]

lemma OrbitGram.match_at (hv : OrbitGram v) (g t : G) : Match v t (v g) (v (t*g)) :=
  fun j => (hv t g j).symm

end

section

variable {G : Type*} [Group G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {v : G → E} {t : G} {a b c d : E}

/-- Transport of finite linear combinations is isometric. -/
lemma OrbitGram.transport (hv : OrbitGram v) (t : G)
    {a : E} (ha : a ∈ Submodule.span ℂ (Set.range v)) :
    ∃ b : E, Match v t a b ∧ ∀ x y, Match v t x y → ⟪x,a⟫_ℂ = ⟪y,b⟫_ℂ := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact ⟨_, hv.match_at g t, fun _ _ h => h g⟩
  | zero =>
    exact ⟨0, fun g => by simp, fun x y h => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', mx, ix⟩ := hx
    obtain ⟨y', my, iy⟩ := hy
    refine ⟨_, mx.add my, ?_⟩
    intro c d h
    rw [inner_add_right, inner_add_right, ix c d h, iy c d h]
  | smul z x _ hx =>
    obtain ⟨x', mx, ix⟩ := hx
    refine ⟨_, mx.smul z, ?_⟩
    intro c d h
    rw [inner_smul_right, inner_smul_right, ix c d h]

lemma normOfGram (h : ⟪a,a⟫_ℂ = ⟪b,b⟫_ℂ) : ‖a‖ = ‖b‖ := by
  have e : ‖a‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ) b, h]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

end

/-! ## The comparison extends to the closed span -/

section

variable {G : Type*} [Group G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {v : G → E} {t : G} {a b c d : E}

lemma selfNorm (a : E) : ‖⟪a,a⟫_ℂ‖ = ‖a‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)]

lemma Match.norm_le (m : Match v t a b) (hv : OrbitGram v) (ha : a ∈ SpaceOf v) :
    ‖a‖ ≤ ‖b‖ := by
  have closed : IsClosed {u : E | ‖⟪a,u⟫_ℂ‖ ≤ ‖b‖ * ‖u‖} :=
    isClosed_le (continuous_const.inner continuous_id).norm
      (continuous_const.mul continuous_id.norm)
  have incl : (Submodule.span ℂ (Set.range v) : Set E) ⊆
      {u : E | ‖⟪a,u⟫_ℂ‖ ≤ ‖b‖ * ‖u‖} := by
    intro u hu
    obtain ⟨w,hw,h⟩ := hv.transport t hu
    change ‖⟪a,u⟫_ℂ‖ ≤ ‖b‖ * ‖u‖
    rw [h a b m, normOfGram (h u w hw)]
    exact norm_inner_le_norm _ _
  have est : ‖⟪a,a⟫_ℂ‖ ≤ ‖b‖ * ‖a‖ := closure_minimal incl closed ha
  rw [selfNorm, sq] at est
  rcases (norm_nonneg a).eq_or_lt with e | e
  · rw [← e]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right est e

lemma Match.norm_eq (m : Match v t a b) (hv : OrbitGram v)
    (ha : a ∈ SpaceOf v) (hb : b ∈ SpaceOf v) : ‖a‖ = ‖b‖ :=
  le_antisymm (m.norm_le hv ha) (m.symm.norm_le hv hb)

end

section

variable {G : Type*} [Group G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {v : G → E} {t : G} {a b c d : E}

lemma Match.inner_eq (m : Match v t a b) (n : Match v t c d) (hv : OrbitGram v)
    (ha : a ∈ SpaceOf v) (hb : b ∈ SpaceOf v) (hc : c ∈ SpaceOf v)
    (hd : d ∈ SpaceOf v) : ⟪a,c⟫_ℂ = ⟪b,d⟫_ℂ := by
  let L := SpaceOf v
  have hi := n.smul (RCLike.I : ℂ)
  have ic := L.smul_mem (RCLike.I : ℂ) hc
  have id' := L.smul_mem (RCLike.I : ℂ) hd
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four b d,
    (m.add n).norm_eq hv (L.add_mem ha hc) (L.add_mem hb hd),
    (m.sub n).norm_eq hv (L.sub_mem ha hc) (L.sub_mem hb hd),
    (m.sub hi).norm_eq hv (L.sub_mem ha ic) (L.sub_mem hb id'),
    (m.add hi).norm_eq hv (L.add_mem ha ic) (L.add_mem hb id')]

lemma Match.unique (m : Match v 1 a b) (hv : OrbitGram v)
    (ha : a ∈ SpaceOf v) (hb : b ∈ SpaceOf v) : a = b := by
  have mb : Match v 1 b b := by intro g; rw [one_mul]
  have e := (m.sub mb).norm_eq hv ((SpaceOf v).sub_mem ha hb) ((SpaceOf v).sub_mem hb hb)
  simpa [sub_eq_zero] using e

end

/-! ## Orthogonal compression and translation invariance -/

section

variable {G : Type*}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [CompleteSpace E] {u v : G → E}

/-- Project the first family onto the closed span of the second. -/
def cut (u v : G → E) (x : G) : E :=
  (Submodule.span ℂ (Set.range v)).topologicalClosure.starProjection (u x)

lemma cut_mem (u v : G → E) (x : G) : cut u v x ∈ SpaceOf v :=
  (Submodule.span ℂ (Set.range v)).topologicalClosure.starProjection_apply_mem _

lemma cut_le (u v : G → E) (x : G) : ‖cut u v x‖ ≤ ‖u x‖ :=
  (Submodule.span ℂ (Set.range v)).topologicalClosure.norm_starProjection_apply_le _

lemma cut_inner (u v : G → E) (x y : G) : ⟪cut u v x, v y⟫_ℂ = ⟪u x, v y⟫_ℂ := by
  have m : v y ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨y, rfl⟩)
  rw [cut, Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr m]

lemma inner_cut (u v : G → E) (x y : G) : ⟪u x, cut v u y⟫_ℂ = ⟪u x, v y⟫_ℂ := by
  rw [← inner_conj_symm, cut_inner, inner_conj_symm]

variable [Group G]

lemma cut_gram (hv : OrbitGram v)
    (h : ∀ t a b, ⟪u (t*a), v (t*b)⟫_ℂ = ⟪u a, v b⟫_ℂ) : OrbitGram (cut u v) := by
  intro t a b
  have translate (x : G) : Match v t (cut u v x) (cut u v (t*x)) := by
    intro g
    rw [cut_inner, cut_inner, h]
  exact ((translate a).inner_eq (translate b) hv (cut_mem u v _) (cut_mem u v _)
    (cut_mem u v _) (cut_mem u v _)).symm

lemma cut_eq (hv : OrbitGram v) {a b : G}
    (h : ∀ x, ⟪u a, v x⟫_ℂ = ⟪u b, v x⟫_ℂ) : cut u v a = cut u v b := by
  refine Match.unique ?_ hv (cut_mem u v _) (cut_mem u v _)
  intro g
  rw [one_mul, cut_inner, cut_inner, h]

end

/-! ## From continuity of the observed coefficient to continuity of the projected vectors -/

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {X J : Type*} [TopologicalSpace X] {u : X → E} {v : J → E}

lemma weak_span (hc : ∀ t, Continuous fun g => ⟪u g, v t⟫_ℂ)
    {a : E} (ha : a ∈ Submodule.span ℂ (Set.range v)) : Continuous fun g => ⟪u g,a⟫_ℂ := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hc j
  | zero => simp only [inner_zero_right]; exact continuous_const
  | add x y _ _ hx hy =>
    simp only [inner_add_right]
    exact hx.add hy
  | smul z x _ hx =>
    simp only [inner_smul_right]
    exact continuous_const.mul hx

lemma weak_closed (hc : ∀ t, Continuous fun g => ⟪u g, v t⟫_ℂ)
    (M : ℝ) (hb : ∀ g, ‖u g‖ ≤ M)
    {a : E} (ha : a ∈ SpaceOf v) : Continuous fun g => ⟪u g,a⟫_ℂ := by
  let L : Set E := Submodule.span ℂ (Set.range v)
  have nb : (𝓝[L] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ha
  have key : TendstoUniformly (fun (z : E) (g : X) => ⟪u g,z⟫_ℂ)
      (fun g => ⟪u g,a⟫_ℂ) (𝓝[L] a) := by
    rw [Metric.tendstoUniformly_iff]
    intro ε he
    have lim : Tendsto (fun z : E => M * ‖a - z‖) (𝓝[L] a) (𝓝 0) := by
      have h : Continuous (fun z : E => M * ‖a - z‖) :=
        continuous_const.mul (continuous_const.sub continuous_id).norm
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := L) (h.tendsto a)
    filter_upwards [lim.eventually (gt_mem_nhds he)] with z hz g
    rw [dist_eq_norm, ← inner_sub_right]
    exact lt_of_le_of_lt ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hb g) (norm_nonneg _))) hz
  exact key.continuous (Filter.Eventually.frequently
    ((eventually_mem_nhdsWithin : ∀ᶠ z in 𝓝[L] a, z ∈ L).mono fun _ hz => weak_span hc hz))

end

section

variable {G : Type*} [Group G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {u v : G → E}

lemma OrbitGram.norm (h : OrbitGram u) (x : G) : ‖u x‖ = ‖u 1‖ :=
  normOfGram (by simpa using h x 1 1)

variable [TopologicalSpace G]

lemma strong (hu : OrbitGram u) (hv : ∀ g, u g ∈ SpaceOf v)
    (h : ∀ t, Continuous fun g => ⟪u g, v t⟫_ℂ) : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro a
  have w := weak_closed h ‖u 1‖ (fun x => (hu.norm x).le) (hv a)
  have sq : Continuous fun x => ‖u x - u a‖ ^ 2 := by
    simp only [norm_sub_sq (𝕜 := ℂ), hu.norm]
    exact (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp w))).add continuous_const
  have cont : Continuous fun x => ‖u x - u a‖ := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using sq.sqrt
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa using cont.tendsto a

variable [CompleteSpace E]

lemma cut_continuous (hv : OrbitGram v)
    (h : ∀ t a b, ⟪u (t*a), v (t*b)⟫_ℂ = ⟪u a, v b⟫_ℂ)
    (hc : ∀ t, Continuous fun g => ⟪u g, v t⟫_ℂ) : Continuous (cut u v) := by
  apply strong (cut_gram hv h) (cut_mem u v)
  intro t
  simpa only [cut_inner] using hc t

end

/-! ## The two families and descent through possibly non-injective maps -/

section

variable {G : Type*} [Group G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {Q : Type*} [Group Q] {φ : G →* Q} {f : Q → ℂ} {u v : G → E}

def Cross (φ : G →* Q) (f : Q → ℂ) (u v : G → E) : Prop :=
  ∀ x y, ⟪u x, v y⟫_ℂ = f (φ (x⁻¹ * y))

def Fibre (φ : G →* Q) (u : G → E) : Prop :=
  ∀ a b, φ a = φ b → u a = u b

lemma Cross.invariant (h : Cross φ f u v) (t a b : G) :
    ⟪u (t * a), v (t * b)⟫_ℂ = ⟪u a, v b⟫_ℂ := by
  rw [h, h, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

lemma Cross.flip (h : Cross φ f u v) :
    Cross φ (fun q => conj (f q⁻¹)) v u := by
  intro a b
  rw [← inner_conj_symm, h]
  simp only [← map_inv, mul_inv_rev, inv_inv]

variable [CompleteSpace E]

lemma Cross.left (h : Cross φ f u v) : Cross φ f (cut u v) v := by
  intro a b
  rw [cut_inner, h]

lemma Cross.right (h : Cross φ f u v) : Cross φ f u (cut v u) := by
  intro a b
  rw [inner_cut, h]

lemma Cross.fibre (h : Cross φ f u v) (hv : OrbitGram v) : Fibre φ (cut u v) := by
  intro a b eq
  apply cut_eq hv
  intro g
  rw [h a g, h b g, map_mul, map_mul, map_inv, map_inv, eq]

variable [TopologicalSpace G] [IsTopologicalGroup G]

lemma Cross.cont (h : Cross φ f u v) (hv : OrbitGram v) (hc : Continuous (f ∘ φ)) :
    Continuous (cut u v) := by
  apply cut_continuous hv h.invariant
  intro t
  unfold Cross at h
  simp only [h]
  exact hc.comp (continuous_inv.mul continuous_const)

end

section

variable {G : Type*} [Group G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {Q : Type*} [Group Q] {φ : G →* Q} {f : Q → ℂ} {u v : G → E}
variable [CompleteSpace E] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Successively remove vectors invisible to the opposite family.
No continuity of the initial Gram matrices is needed. -/
lemma Cross.reduce (h : Cross φ f u v) (hv : OrbitGram v)
    (hc : Continuous (f ∘ φ)) {r : ℝ} (hu' : ∀ x, ‖u x‖ ^ 2 ≤ r)
    (hv' : ∀ x, ‖v x‖ ^ 2 ≤ r) :
    ∃ U V : G → E, Cross φ f U V ∧
      (OrbitGram U ∧ Continuous U ∧ Fibre φ U ∧ ∀ x, ‖U x‖ ^ 2 ≤ r) ∧
      (OrbitGram V ∧ Continuous V ∧ Fibre φ V ∧ ∀ x, ‖V x‖ ^ 2 ≤ r) := by
  have ha := cut_gram hv h.invariant
  have hd : Continuous ((fun q : Q => conj (f q⁻¹)) ∘ φ) := by
    have hh := Complex.continuous_conj.comp (hc.comp continuous_inv)
    simpa only [Function.comp_def, map_inv] using hh
  have bd (w z : G → E) (hw : ∀ x, ‖w x‖ ^ 2 ≤ r) (a : G) :
      ‖cut w z a‖ ^ 2 ≤ r :=
    (pow_le_pow_left₀ (norm_nonneg _) (cut_le w z a) _).trans (hw a)
  exact ⟨_, _, h.left.right, ⟨ha, h.cont hv hc, h.fibre hv, bd _ _ hu'⟩,
    cut_gram ha h.left.flip.invariant, h.left.flip.cont ha hd, h.left.flip.fibre ha,
    bd _ _ hv'⟩

end

section

variable {G : Type*} [Group G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {Q : Type*} [Group Q] {φ : G →* Q} {f : Q → ℂ} {u v : G → E}

def merged (u v : G → E) (p : Bool × G) : E := if p.1 then v p.2 else u p.2

def Descends (φ : G →* Q) (K : Kernel G) : Prop :=
  ∀ (i j : Bool) (a b c d : G), φ a = φ c → φ b = φ d → K (i,a) (j,b) = K (i,c) (j,d)

lemma realizesPair (h : Cross φ f u v) (hu : OrbitGram u) (hv : OrbitGram v)
    {r : ℝ} (bu : ∀ x, ‖u x‖ ^ 2 ≤ r) (bv : ∀ x, ‖v x‖ ^ 2 ≤ r) :
    Realizes (f ∘ φ) r (Matrix.gram ℂ (merged u v)) := by
  have bd (p : Bool × G) : ‖merged u v p‖ ^ 2 ≤ r := by
    rcases p with ⟨_|_,x⟩
    · exact bu x
    · exact bv x
  refine ⟨gramPos _, ?_, h, ?_⟩
  · intro p q
    apply (norm_inner_le_norm _ _).trans
    nlinarith [bd p, bd q, sq_nonneg (‖merged u v p‖ - ‖merged u v q‖)]
  · rintro t (_|_) (_|_) a b
    · exact hu t a b
    · exact h.invariant t a b
    · exact h.flip.invariant t a b
    · exact hv t a b

lemma descendsPair (hu : Fibre φ u) (hv : Fibre φ v) :
    Descends φ (Matrix.gram ℂ (merged u v)) := by
  intro i j a b c d ac bd
  simp only [Matrix.gram_apply, merged, hu a c ac, hu b d bd, hv a c ac, hv b d bd]

lemma continuousPair [TopologicalSpace G] (hu : Continuous u) (hv : Continuous v)
    (i j : Bool) :
    Continuous fun x : G => Matrix.gram ℂ (merged u v) (i,1) (j,x) := by
  have h : Continuous fun x : G => merged u v (j,x) := by
    cases j
    · exact hu
    · exact hv
  exact continuous_const.inner h

end

/-! ## Recovering a continuous positive kernel -/

section

variable {G Q : Type*} [Group G] [Group Q] [TopologicalSpace G] [IsTopologicalGroup G]
  {φ : G →* Q} {f : Q → ℂ} {r : ℝ}

/-- A continuous coefficient of an abstract representation admits a continuous
Gram witness with the same bound. Additionally, when the coefficient
factors through φ, the new Gram witness is constant on its fibres. -/
lemma repair {K : Kernel G} (hk : Realizes (f ∘ φ) r K) (hc : Continuous (f ∘ φ)) :
    ∃ L : Kernel G, Realizes (f ∘ φ) r L ∧ Descends φ L ∧
      ∀ i j, Continuous fun x : G => L (i,1) (j,x) := by
  obtain ⟨pos, bd, cr, inv⟩ := hk
  obtain ⟨E, inst₁, inst₂, inst₃, w, hw⟩ := features pos
  let a : G → E := fun x => w (false,x)
  let b : G → E := fun x => w (true,x)
  have h : Cross φ f a b := fun x y => (hw _ _).trans (cr x y)
  have hb : OrbitGram b := by
    intro t x y
    unfold b
    rw [hw, hw, inv]
  have bw (p : Bool × G) : ‖w p‖ ^ 2 ≤ r := by
    rw [← selfNorm, hw]
    exact bd _ _
  obtain ⟨u,v,hc',⟨gu, cu, fu, bu⟩,gv,cv,fv,bv⟩ :=
    h.reduce hb hc (fun x => bw (false,x)) (fun x => bw (true,x))
  exact ⟨_, realizesPair hc' gu gv bu bv, descendsPair fu fv, continuousPair cu cv⟩

lemma continuousCoefficient {u : G → ℂ} {K : Kernel G} (hu : Realizes u r K)
    (hc : Continuous u) : Ball u r := by
  obtain ⟨L,H,_,h⟩ := repair (f := u) (φ := MonoidHom.id G) hu hc
  exact ⟨L,H,h⟩

end

/-! ## Contractive pullback of coefficients -/

section

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {u : G → ℂ} {r : ℝ}

lemma Ball.cont (h : Ball u r) : Continuous u := by
  obtain ⟨K, ⟨_, _, cross, _⟩, hc⟩ := h
  have he : (fun x => K (false,1) (true,x)) = u := by
    funext x
    rw [cross, inv_one, one_mul]
  exact he ▸ hc false true

lemma Ball.pull (h : Ball u r) {φ : H →* G} (hφ : Continuous φ) : Ball (u ∘ φ) r := by
  obtain ⟨K, ⟨psd, bd, cross, inv⟩, hc⟩ := h
  let p (a : Bool × H) := (a.1, φ a.2)
  refine ⟨K.submatrix p p, ⟨psd.submatrix p, fun _ _ => bd _ _, ?_, ?_⟩, ?_⟩
  · intro a b
    simp only [Matrix.submatrix_apply, p, cross, comp_apply, map_mul, map_inv]
  · intro t i j a b
    simp only [Matrix.submatrix_apply, p, map_mul, inv]
  · intro i j
    simp only [Matrix.submatrix_apply, p, map_one]
    exact (hc i j).comp hφ

lemma FS.cont (h : u ∈ FS) : Continuous u := by
  obtain ⟨r, hr⟩ := h
  exact Ball.cont hr

end

/-! ## Realizing arbitrary finite tests at a single stage -/

section

/-- A Gram matrix valid on a finite test set, on all of G for
positivity and the bound. -/
def OnSample {G : Type*} [Group G] (u : G → ℂ) (r : ℝ) (s : Finset G) (K : Kernel G) :
    Prop :=
  K.PosSemidef ∧ (∀ p q, ‖K p q‖ ≤ r) ∧
    (∀ a ∈ s, ∀ b ∈ s, K (false,a) (true,b) = u (a⁻¹ * b)) ∧
    ∀ (t : G) (i j : Bool) (a b : G), a ∈ s → b ∈ s → t * a ∈ s → t * b ∈ s →
      K (i,t * a) (j,t * b) = K (i,a) (j,b)

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {u : G → ℂ} {r : ℝ}

lemma sample {φ : H →* G} (hb : Ball (u ∘ φ) r) (s : Finset G)
    (hs : ∀ a ∈ s, ∃ x, φ x = a) : ∃ K, OnSample u r s K := by
  have hc := hb.cont
  obtain ⟨M, hm, _⟩ := hb
  obtain ⟨L, ⟨pos, bd, cr, inv⟩, desc, _⟩ := repair hm hc
  choose! z hz using hs
  let p (a : Bool × G) := (a.1, z a.2)
  refine ⟨L.submatrix p p, pos.submatrix p, fun _ _ => bd _ _, ?_, ?_⟩
  · intro a ha b hb'
    simp only [Matrix.submatrix_apply, p, cr, comp_apply, map_mul, map_inv, hz a ha, hz b hb']
  · intro t i j a b ha hb' hta htb
    let k := z (t * a) * (z a)⁻¹
    have kt : φ k = t := by
      unfold k
      rw [map_mul, map_inv, hz (t*a) hta, hz a ha, mul_inv_cancel_right]
    refine (desc i j (z (t*a)) (z (t*b)) (k * z a) (k * z b) ?_ ?_).trans
      (inv k i j (z a) (z b))
    · rw [hz (t*a) hta, map_mul, kt, hz a ha]
    · rw [hz (t*b) htb, map_mul, kt, hz b hb']

end

/-! ## A single limiting matrix for all tests -/

lemma gramLimit {X J : Type*} (p : Ultrafilter J)
    (L : J → Matrix X X ℂ) (r : ℝ) (bd : ∀ i a b, ‖L i a b‖ ≤ r) :
    ∃ M : Matrix X X ℂ, (∀ a b, ‖M a b‖ ≤ r) ∧
      ∀ a b, Tendsto (fun i => L i a b) p (𝓝 (M a b)) := by
  have got (a b : X) : ∃ z : ℂ, ‖z‖ ≤ r ∧
      Tendsto (fun i => L i a b) p (𝓝 z) := by
    let f := fun i => L i a b
    have ev : Metric.closedBall 0 r ∈ p.map f := by
      rw [Ultrafilter.mem_map]
      exact Filter.Eventually.of_forall fun j => by
        simpa only [Metric.mem_closedBall, dist_zero_right] using bd j a b
    obtain ⟨z, hz, h⟩ :=
      (isCompact_closedBall (0 : ℂ) r).ultrafilter_le_nhds' (p.map f) ev
    rw [Ultrafilter.coe_map] at h
    exact ⟨z, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz, h⟩
  choose m hm tm using got
  exact ⟨Matrix.of m, hm, tm⟩

lemma posLimit {X J : Type*} {p : Filter J} [p.NeBot]
    {L : J → Matrix X X ℂ} {M : Matrix X X ℂ}
    (lim : ∀ a b, Tendsto (fun i => L i a b) p (𝓝 (M a b)))
    (ps : ∀ i, (L i).PosSemidef) : M.PosSemidef := by
  constructor
  · apply Matrix.ext
    intro a b
    change star (M b a) = M a b
    exact tendsto_nhds_unique ((lim b a).star.congr'
      (Eventually.of_forall fun i => (ps i).1.apply _ _)) (lim a b)
  · intro f
    let form (K : Matrix X X ℂ) := f.sum fun a z => f.sum fun b w => star z * K a b * w
    have ht : Tendsto (fun i => form (L i)) p (𝓝 (form M)) := by
      simp only [form, Finsupp.sum]
      apply tendsto_finsetSum
      intro a _
      apply tendsto_finsetSum
      intro b _
      exact (tendsto_const_nhds.mul (lim a b)).mul tendsto_const_nhds
    exact ge_of_tendsto ht (Eventually.of_forall fun i => (ps i).2 f)

/-! ## Passing the cross coefficient and the invariance equations to the limit -/

/-- Simultaneous gluing. No consistency is required of the
diagonal witnesses at different stages. -/
lemma glue {G : Type*} [Group G] {u : G → ℂ} {r : ℝ}
    (samples : ∀ s : Finset G, ∃ K, OnSample u r s K) :
    ∃ M, Realizes u r M := by
  choose L hL using samples
  let p : Ultrafilter (Finset G) := Ultrafilter.of atTop
  have ev (x : G) : ∀ᶠ s in (p : Filter (Finset G)), x ∈ s :=
    (eventually_ge_atTop ({x} : Finset G)).mono
      (fun s h => h (Finset.mem_singleton_self _)) |>.filter_mono (Ultrafilter.of_le _)
  obtain ⟨M,b,lim⟩ := gramLimit p L r (fun s => (hL s).2.1)
  refine ⟨M, posLimit lim (fun s => (hL s).1), b, ?_, ?_⟩
  · intro a b
    refine tendsto_nhds_unique ((lim (false,a) (true,b)).congr' ?_)
      (tendsto_const_nhds (x := u (a⁻¹ * b)))
    filter_upwards [ev a, ev b] with s ha hb
    exact (hL s).2.2.1 a ha b hb
  · intro t i j a b
    refine tendsto_nhds_unique ((lim (i,t*a) (j,t*b)).congr' ?_) (lim (i,a) (j,b))
    filter_upwards [ev a, ev b, ev (t*a), ev (t*b)] with s ha hb ta tb
    exact (hL s).2.2.2 t i j a b ha hb ta tb

/-! ## The exact norm equality -/

section

variable {I G : Type*} {H : I → Type*} [Group G] [∀ i, Group (H i)]
    {φ : ∀ i, H i →* G}

lemma Covers.lift (h : Covers φ) (g : G) : ∃ i x, φ i x = g := by
  obtain ⟨i,hi⟩ := h {g}
  exact ⟨i, hi g (Finset.mem_singleton_self g)⟩

lemma Covers.unique (h : Covers φ) {u v : G → ℂ}
    (e : ∀ i, u ∘ φ i = v ∘ φ i) : u = v := by
  funext g
  obtain ⟨i,x,rfl⟩ := h.lift g
  exact congrFun (e i) x

variable [TopologicalSpace G] [IsTopologicalGroup G]
    [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]

theorem stages (m : ∀ i, Continuous (φ i)) (h : Covers φ)
    (u : G → ℂ) (r : ℝ) (hc : Continuous u) :
    Ball u r ↔ ∀ i, Ball (u ∘ φ i) r := by
  refine ⟨fun a i => a.pull (m i), ?_⟩
  intro localBalls
  have test (s : Finset G) : ∃ K, OnSample u r s K := by
    obtain ⟨i, hi⟩ := h s
    exact sample (localBalls i) s hi
  obtain ⟨K, hK⟩ := glue test
  exact continuousCoefficient hK hc

end

/-! ## Compact support under closed embeddings -/

section

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {u : G → ℂ} {φ : H →* G}

lemma Ball.zero {r : ℝ} (hr : 0 ≤ r) : Ball (0 : G → ℂ) r := by
  refine ⟨0, ⟨Matrix.PosSemidef.zero, ?_, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩,
    fun _ _ => continuous_const⟩
  intro p q
  simpa using hr

lemma compact_mem (h : u ∈ FS) (hc : HasCompactSupport u) : u ∈ Fourier := by
  refine ⟨h, fun ε he => ⟨u, h, hc, ?_⟩⟩
  rw [sub_self]
  exact Ball.zero he.le

lemma fs_pull (m : Continuous φ) (h : u ∈ FS) : u ∘ φ ∈ FS := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, hr.pull m⟩

/-- The easy direction of restriction, including control of the norm. -/
lemma fourier_pull (m : Topology.IsClosedEmbedding φ) (h : u ∈ Fourier) :
    u ∘ φ ∈ Fourier := by
  refine ⟨fs_pull m.continuous h.1, ?_⟩
  intro ε he
  obtain ⟨v, hv, hc, small⟩ := h.2 ε he
  exact ⟨v ∘ φ, fs_pull m.continuous hv, hc.comp_isClosedEmbedding m,
    small.pull m.continuous⟩

end

/-! ## Restriction to the compatible families -/

section

variable {I G : Type*} {H : I → Type*} [Group G] [∀ i, Group (H i)]
    {φ : ∀ i, H i →* G}
variable [TopologicalSpace G]
    [∀ i, TopologicalSpace (H i)]
variable {E : ∀ i, Set (H i → ℂ)} {F : ∀ i, H i → ℂ}

lemma belongs (m : ∀ i, Continuous (φ i))
    (res : ∀ u ∈ Fourier, ∀ i, u ∘ φ i ∈ E i) {u : G → ℂ} (h : u ∈ Fourier) :
    Families φ E (fun i => u ∘ φ i) := by
  have hc := FS.cont h.1
  obtain ⟨r, hr⟩ := h.1
  exact ⟨res u h, ⟨r, fun i => hr.pull (m i)⟩, u, hc, fun _ => rfl⟩

lemma encode (m : ∀ i, Continuous (φ i))
    (res : ∀ u ∈ Fourier, ∀ i, u ∘ φ i ∈ E i) {u : G → ℂ} (h : u ∈ Fourier) :
    Recovered φ E (fun i => u ∘ φ i) := by
  refine ⟨belongs m res h, ?_⟩
  intro ε he
  obtain ⟨v, hv, hc, small⟩ := h.2 ε he
  refine ⟨fun i => v ∘ φ i, belongs m res (compact_mem hv hc),
    ⟨tsupport v, hc.isCompact, ?_⟩, fun i => small.pull (m i)⟩
  intro i x hx
  by_contra n
  exact hx (subset_tsupport v n)

end

/-! ## Recovering the limit Fourier algebra -/

section

variable {I G : Type*} {H : I → Type*} [Group G] [∀ i, Group (H i)]
    {φ : ∀ i, H i →* G}
variable [TopologicalSpace G] [IsTopologicalGroup G]
    [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
variable {E : ∀ i, Set (H i → ℂ)} {F : ∀ i, H i → ℂ}

lemma getFS (m : ∀ i, Continuous (φ i)) (h : Covers φ) (a : Families φ E F) :
    ∃ u ∈ FS, ∀ i, u ∘ φ i = F i := by
  obtain ⟨_, ⟨r, hr⟩, u, hc, hu⟩ := a
  refine ⟨u, ⟨r, (stages m h u r hc).mpr ?_⟩, hu⟩
  intro i
  rw [hu i]
  exact hr i

lemma decode (m : ∀ i, Continuous (φ i)) (h : Covers φ) (a : Recovered φ E F) :
    ∃! u : G → ℂ, u ∈ Fourier ∧ ∀ i, u ∘ φ i = F i := by
  obtain ⟨u, hu, hF⟩ := getFS m h a.1
  refine ⟨u, ⟨⟨hu, ?_⟩, hF⟩, ?_⟩
  · intro ε he
    obtain ⟨W, hw, ⟨K, hc, van⟩, small⟩ := a.2 ε he
    obtain ⟨v, hv, hW⟩ := getFS m h hw
    refine ⟨v, hv, HasCompactSupport.of_support_subset_isCompact hc ?_,
      (stages m h (u - v) ε ((FS.cont hu).sub (FS.cont hv))).mpr ?_⟩
    · intro g hg
      obtain ⟨i,x,rfl⟩ := h.lift g
      by_contra n
      apply hg
      exact (congrFun (hW i) x).trans (van i x n)
    · intro i
      change Ball ((u ∘ φ i) - (v ∘ φ i)) ε
      rw [hF, hW]
      exact small i
  · intro w hw
    exact h.unique fun i => (hw.2 i).trans (hF i).symm

lemma reconstruction (m : ∀ i, Continuous (φ i)) (h : Covers φ)
    (res : ∀ u ∈ Fourier, ∀ i, u ∘ φ i ∈ E i) (F : ∀ i, H i → ℂ) :
    Recovered φ E F ↔ ∃! u : G → ℂ, u ∈ Fourier ∧ ∀ i, u ∘ φ i = F i := by
  refine ⟨decode m h, ?_⟩
  rintro ⟨u,⟨hu,rest⟩,_⟩
  rw [← funext rest]
  exact encode m res hu

end

/-! ## Relation with a directed union and the algebra operations -/

section

variable {I G : Type*} {H : I → Type*} [Group G] [∀ i, Group (H i)]
    {φ : ∀ i, H i →* G}

/-- Usual direct systems satisfy the finite-test hypothesis just by
directedness of the images and the union property. -/
theorem directed_covers (hd : Directed (· ≤ ·) (fun i => (φ i).range))
    (all : ∀ g, ∃ i, g ∈ (φ i).range) : Covers φ := by
  have : Nonempty I := (all 1).nonempty
  choose j hj using all
  intro s
  obtain ⟨k, hk⟩ := hd.finset_le (s.image j)
  exact ⟨k, fun g hg => MonoidHom.mem_range.mp (hk (j g) (Finset.mem_image_of_mem j hg) (hj g))⟩

/-- The identification preserves sums and products pointwise. -/
lemma pointwise (φ : ∀ i, H i →* G) (u v : G → ℂ) :
    (fun i => (u + v) ∘ φ i) = (fun i => u ∘ φ i) + (fun i => v ∘ φ i) ∧
    (fun i => (u * v) ∘ φ i) = (fun i => u ∘ φ i) * (fun i => v ∘ φ i) ∧
    (∀ z : ℂ, (fun i => (z • u) ∘ φ i) = z • (fun i => u ∘ φ i)) :=
  ⟨rfl, rfl, fun _ => rfl⟩

end

/-! ## Why bounded compatibility alone is insufficient -/

section

variable {G : Type*} [Group G] [TopologicalSpace G]

lemma Ball.norm_at {u : G → ℂ} {r : ℝ} (h : Ball u r) (a : G) : ‖u a‖ ≤ r := by
  obtain ⟨K, ⟨_, bd, cr, _⟩, _⟩ := h
  simpa only [cr, inv_one, one_mul] using bd (false,1) (true,a)

lemma Ball.one : Ball (1 : G → ℂ) 1 := by
  let v : Bool × G → ℂ := fun _ => 1
  have eq (a b : Bool × G) : Matrix.gram ℂ v a b = 1 := by
    simp [v]
  exact ⟨_, ⟨gramPos v, fun a b => by rw [eq, norm_one], fun _ _ => eq _ _,
    fun _ _ _ _ _ => rfl⟩, fun _ _ => by simp only [eq]; exact continuous_const⟩

lemma finite_one [Finite G] : (1 : G → ℂ) ∈ Fourier :=
  compact_mem ⟨1, Ball.one⟩ ((Set.toFinite _).isCompact)

lemma infinite_one [Infinite G] [DiscreteTopology G] : (1 : G → ℂ) ∉ Fourier := by
  intro h
  obtain ⟨u, _, hu, small⟩ := h.2 (1/2) (by norm_num)
  obtain ⟨x, hx⟩ := hu.isCompact.finite_of_discrete.exists_notMem
  have uz : u x = 0 := by
    by_contra n
    exact hx (subset_tsupport u n)
  have b := small.norm_at x
  norm_num [uz] at b

end

section

variable {I G : Type*} {H : I → Type*} [Group G] [∀ i, Group (H i)]
    {φ : ∀ i, H i →* G}
variable [TopologicalSpace G] [IsTopologicalGroup G]
    [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
variable {E : ∀ i, Set (H i → ℂ)} {F : ∀ i, H i → ℂ}

/-- The bounded inverse limit need not suffice, even for finite stages. -/
theorem missingCondition [Infinite G] [DiscreteTopology G] [∀ i, Finite (H i)]
    (m : ∀ i, Continuous (φ i)) (h : Covers φ) :
    Families φ (fun _ => Fourier) (fun _ => 1) ∧
    ¬ Recovered φ (fun _ => Fourier) (fun _ => 1) := by
  refine ⟨⟨fun _ => finite_one, ⟨1, fun _ => Ball.one⟩,
    1, continuous_const, fun _ => rfl⟩, ?_⟩
  intro a
  obtain ⟨u,⟨hu,rest⟩,_⟩ := decode m h a
  have e : u = 1 := h.unique (fun i => rest i)
  rw [e] at hu
  exact infinite_one hu

end

end

end OMA.S_mo_449897

open OMA.S_mo_449897

theorem OMA.solution : type_of% @OMA.S_mo_449897.main := by
  intro I G H _ _ _ _ _ _ _ _ _ _ φ m h
  refine ⟨stages m h, ?_, ?_⟩
  · exact reconstruction m h (fun _ hu i => fs_pull (m i) hu.1)
  · intro e
    exact reconstruction m h (fun _ hu i => fourier_pull (e i) hu)
