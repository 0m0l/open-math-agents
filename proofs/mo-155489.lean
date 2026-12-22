import OMAStatements.S_mo_155489

/-!
# The dual obstruction can be missed even by smooth transverse zeros
Source: https://mathoverflow.net/questions/155489/robust-invariants-of-a-solution-of-systems-of-equations
Credit: @Cameron-Lyons

The answer is no. In fact the boundary map can be kept exactly fixed
and the counterexamples taken arbitrarily close to a map whose zero
set does carry the dual. Here are the identifications for the explicit
Lean calculation and a version for other higher homotopy groups.

Take X = S² × D⁴, with A = S² × S³. Realize the base by the boundary
of a tetrahedron and the fiber by a single 4-simplex, with its center
at 0. Use radial homeomorphisms and the staircase triangulation of
the product. Projection of a simplex of dimension at most 3 involves
at most 4 fiber vertices. The missing barycentric coordinate in
`skeleton` puts its entire projection in the boundary. Thus the
prescribed domain A ∪ X⁽³⁾ is just A. For every base vertex v the
oriented fiber over v is a single relative 4-simplex.

Identify ℝ³ with the imaginary quaternions. Write H(q) = q 𝐢 q*.
Let w be a word in q and q*, of signed length m ≠ 0. Put Q(q) =
H(w(q)) and e = 2 length(w). On unit quaternions conjugation is
inverse, and multiplication of pointed maps into a topological
group adds their homotopy classes (interchange with concatenation).
Consequently w represents m times the identity generator in π₃(S³).
The circle bundle H on the unit sphere is the Hopf fibration. Its
long exact sequence identifies π₃(S³) with π₃(S²), since π₃(S¹) and
π₂(S¹) vanish. Orient this copy of ℤ by H. The sphere S² is simply
connected so that no basepoint transport ambiguity arises.

Use the polynomial F(x,y) = Q(y) − a(1 − |y|^e)x, with a > 0 as
small as desired. On A the restriction is exactly Q(y) and has
norm one. By the definition of the obstruction cocycle its value
on each vertex fiber is therefore m. This determines its class,
since restriction to a fiber is an isomorphism
H⁴(X,A;ℤ) ≅ H⁴(D⁴,S³;ℤ), by the relative product formula. Equivalently
in product cells the class is the constant 0-cochain m times the
relative fiber generator. Cap with the product orientation and
project to S². The fiber cap is a point and the other factor is
m times the oriented boundary of the tetrahedron, exactly `dual w`
(up to simultaneous choice of sign). Projection is a homotopy
equivalence, and there are no 3-boundaries on that triangulated S².

By multiplicativity of quaternion norms, |Q(y)| = |y|^e. At a zero
one has |y|^e = a(1 − |y|^e), hence |y| = r ∈ (0,1). Homogeneity now
gives x = Q(y/r). Thus the entire zero set is the graph parametrized
by u ↦ (Q(u),ru), with inverse y/r. In fact 0 is a regular value.
The x derivative covers the plane perpendicular to x, and the
outward radial derivative in y is e(1+a)r^(e−1)x. At a = 0 instead
the zero set is S² × {0} and inclusion is a homotopy equivalence.

Compute H₂ of the graph on the boundary of a 4-simplex via this
homeomorphism. Every tetrahedron on four distinct vertices belongs
to this boundary. Coning a 2-cycle to vertex 0 works, as checked
by `fills` on the alternating coefficient arrays. Any induced map
to H₂ of the tetrahedron boundary thus takes every cycle to the
zero cycle. Its value on noncycles is immaterial, so it satisfies
`Descends` after any extension there. This proves the failure for
inclusion followed by projection, hence for inclusion. The ordinary
comparison of simplicial and singular homology applies, and the
spaces are also compact polyhedra up to homeomorphism.

More generally, given i > d ≥ 3, G = π_{i−1}(S^{d−1}) and a map μ
representing any nonzero element of G, use S^{d−1} × D^i. Replace Q
by |y| μ(y/|y|), continued by zero, and e by 1. The same triangulation
puts the (i−1)-skeleton in A. The obstruction evaluates to [μ] on
a vertex fiber, while the graph has radius a/(1+a) and is S^{i−1}.
Its H_{d−1} with coefficients G vanishes. One can also multiply
everything by a torus of any dimension b, ignoring its coordinate.
In the target degree d−1+b, all source terms without the sphere
factor vanish by dimension and all terms with it map to zero by
i−1 > d−1. This follows by the cross product splitting for a torus
with free integral homology. The dual is [μ] times the base class.

The graph idea comes from Peter Franek and Marek Krčál, On Computability
and Triviality of Well Groups, Sect. 4, proof of Theorem 4, especially
the case j = n−1 after (6), doi:10.1007/s00454-016-9794-2. Here the
vanishing boundary factor preserves the actual skeleton data. For this
question their comparison with a second map is unnecessary. The Hopf
fibration and the cohomological identifications above are standard
external inputs. The Lean part works in these explicit coordinates,
including the homeomorphism, all signed lengths and the two chain
computations.
-/

namespace OMA.S_mo_155489

open Set Function
open scoped Classical Quaternion BigOperators Topology

noncomputable section

/-! ## The skeleton and a chain contraction in degree two -/

lemma skeleton (n : ℕ) (hn : n ≤ 4) (v : Fin n → Fin 5) :
    ∃ j, ∀ s, projected v s j = 0 := by
  have h : ¬ Surjective v := by
    intro hv
    have hk := Fintype.card_le_of_surjective v hv
    rw [Fintype.card_fin,Fintype.card_fin] at hk
    exact (show ¬5 ≤ 4 by decide) (hk.trans hn)
  unfold Surjective at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  exact ⟨j,fun s => by simp [projected,hj]⟩

def atZero (i : Fin 5) : ℤ := if i = 0 then 1 else 0

def cone (z : Tri 5) : Tet 5 := fun a b c d =>
  atZero a * z b c d - atZero b * z a c d +
    atZero c * z a b d - atZero d * z a b c

lemma cone_oriented {z : Tri 5} (hz : cycle z) : oriented (cone z) := by
  obtain ⟨h₁,h₂,_⟩ := hz
  refine ⟨?_,?_,?_⟩ <;> intro a b c d <;> dsimp only [cone]
  · rw [h₁ b a d, h₁ b a c]
    ring
  · rw [h₁ c b d, h₂ a c b]
    ring
  · rw [h₂ b d c, h₂ a d c]
    ring

lemma cone_bdry {z : Tri 5} (hz : cycle z) : boundary (cone z) = z := by
  funext i j k
  simp only [boundary, cone, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hz.2.2]
  simp [atZero]

lemma fills (z : Tri 5) (hz : cycle z) : ∃ t : Tet 5, oriented t ∧ boundary t = z :=
  ⟨cone z, cone_oriented hz, cone_bdry hz⟩

/-! ## Capping on the base -/

lemma base_cycle : cycle fundamental := by
  unfold cycle
  refine ⟨?_,?_,?_⟩
  · decide
  · decide
  · simp only [Fin.sum_univ_four]
    decide

lemma dual_cycle (w : List Bool) : cycle (dual w) := by
  obtain ⟨h₁,h₂,h₃⟩ := base_cycle
  refine ⟨?_,?_,?_⟩
  · intro i j k
    dsimp only [dual, cap]
    rw [h₁ i j k,mul_neg]
  · intro i j k
    dsimp only [dual, cap]
    rw [h₂ i j k,mul_neg]
  · intro i j
    dsimp only [dual, cap]
    rw [← Finset.mul_sum, h₃,mul_zero]

lemma dual_outside {w : List Bool} (hw : degree w ≠ 0) : misses w := by
  have hn : dual w ≠ 0 := by
    intro he
    have ht : degree w * 1 = 0 := congrFun (congrFun (congrFun he 1) 2) 3
    exact hw ((mul_one _).symm.trans ht)
  refine ⟨dual_cycle w, hn, fun L hL z hz => ?_⟩
  obtain ⟨u,hu,rfl⟩ := fills z hz
  rw [hL.2 u hu, hL.1]
  exact Ne.symm hn

/-! ## A word in a quaternion and its conjugate -/

lemma positive_deg (n : ℕ) : degree (List.replicate n true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,degree,ih,add_comm]

lemma negative_deg (n : ℕ) : degree (List.replicate n false) = -(n : ℤ) := by
  induction n with
  | zero => simp [degree]
  | succ n ih =>
    simp only [List.replicate_succ,degree,Bool.false_eq_true,if_false,ih,Nat.cast_succ]
    ring

lemma degrees (m : ℤ) : ∃ w, degree w = m := by
  cases m with
  | ofNat n => exact ⟨_,positive_deg n⟩
  | negSucc n => exact ⟨_,negative_deg (n+1)⟩

lemma power_pos {w : List Bool} (hw : degree w ≠ 0) : exponent w ≠ 0 := by
  cases w with
  | nil => exact False.elim (hw rfl)
  | cons b l => simp [exponent]

lemma word_norm (w : List Bool) (q : ℍ) : ‖word w q‖ = ‖q‖ ^ w.length := by
  induction w with
  | nil => simp [word]
  | cons b w ih =>
    cases b <;> simp only [word, if_true, Bool.false_eq_true, if_false, norm_mul,
      norm_star, ih, List.length_cons, pow_succ, mul_comm]

lemma word_smul (w : List Bool) (r : ℝ) (q : ℍ) :
    word w (r • q) = r ^ w.length • word w q := by
  induction w with
  | nil => simp [word]
  | cons b w ih =>
    cases b <;> simp only [word, if_true, Bool.false_eq_true, if_false, Quaternion.star_smul,
      ih, smul_mul_assoc, mul_smul_comm, smul_smul, List.length_cons, pow_succ]

lemma word_cont (w : List Bool) : Continuous (word w) := by
  induction w with
  | nil => exact continuous_const
  | cons b w ih =>
    cases b
    · exact continuous_id.star.mul ih
    · exact continuous_id.mul ih

/-! ## The polynomial and its restriction -/

lemma axis_norm : ‖axis‖ = 1 := by
  have h : ‖axis‖ * ‖axis‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    norm_num [axis]
  nlinarith [norm_nonneg axis]

lemma hopf_re (q : ℍ) : (hopf q).re = 0 := by
  rw [hopf, Quaternion.re_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  simp [axis]
  ring

lemma model_norm (w : List Bool) (q : ℍ) : ‖model w q‖ = ‖q‖ ^ exponent w := by
  rw [model,hopf,norm_mul,norm_mul,norm_star,axis_norm,word_norm,mul_one,exponent,pow_mul,sq]

lemma model_smul (w : List Bool) (r : ℝ) (q : ℍ) :
    model w (r • q) = r ^ exponent w • model w q := by
  dsimp only [model,hopf,exponent]
  rw [word_smul, Quaternion.star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, pow_mul, sq]

lemma model_cont (w : List Bool) : Continuous (model w) :=
  ((word_cont w).mul (continuous_const (y := axis))).mul (word_cont w).star

lemma deformation_cont (w : List Bool) (a : ℝ) : Continuous (deformation w a) := by
  have h : Continuous (fun p : X => p.2.val) := continuous_subtype_val.comp continuous_snd
  have k : Continuous (fun p : X => p.1.val) := continuous_subtype_val.comp continuous_fst
  exact ((model_cont w).comp h).sub ((continuous_const.mul
    (continuous_const.sub (h.norm.pow _))).smul k)

lemma deformation_re (w : List Bool) (a : ℝ) (p : X) :
    (deformation w a p).re = 0 := by
  simp only [deformation, model, Quaternion.re_sub, Quaternion.re_smul, hopf_re,
    p.1.property.1, smul_zero, sub_zero]

lemma rim (w : List Bool) (a : ℝ) : hasBoundary w (deformation w a) := by
  intro p hp
  have h : deformation w a p = model w p.2.val := by simp [deformation,hp]
  exact ⟨h,by rw [h,model_norm,hp,one_pow]⟩

/-! ## Arbitrarily small perturbations and a unique radius -/

lemma scale_small {e : ℕ} (he : e ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r a : ℝ, 0 < r ∧ r < 1 ∧ 0 < a ∧ a < ε ∧ a * (1 - r^e) = r^e := by
  let r := min (1/4 : ℝ) (ε/4)
  have hr : 0 < r := lt_min (by norm_num) (by linarith)
  have hb : r ≤ 1/4 := min_le_left _ _
  have hc : r ≤ ε/4 := min_le_right _ _
  have hr1 : r < 1 := by linarith
  have hk : r^e ≤ r := pow_le_of_le_one hr.le hr1.le he
  have ht : 0 < 1 - r^e := by linarith
  refine ⟨r,r^e / (1 - r^e),hr,hr1,div_pos (pow_pos hr e) ht,
    (div_lt_iff₀ ht).mpr ?_,div_mul_cancel₀ _ ht.ne'⟩
  have : ε * r^e ≤ ε * (1/4) := mul_le_mul_of_nonneg_left (hk.trans hb) hε.le
  linarith

lemma coeff_nonneg (w : List Bool) {a : ℝ} (ha : 0 < a) (p : X) :
    0 ≤ a * (1 - ‖p.2.val‖ ^ exponent w) :=
  mul_nonneg ha.le (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) p.2.property))

lemma uniform (w : List Bool) {a : ℝ} (ha : 0 < a) (p : X) :
    ‖deformation w a p - model w p.2.val‖ ≤ a := by
  rw [deformation,sub_right_comm,sub_self,zero_sub,norm_neg,
    norm_smul_of_nonneg (coeff_nonneg w ha p),p.1.property.2,mul_one]
  exact mul_le_of_le_one_right ha.le (sub_le_self _ (pow_nonneg (norm_nonneg _) _))

lemma root_radius {w : List Bool} (hw : degree w ≠ 0) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hs : a * (1 - r ^ exponent w) = r ^ exponent w)
    (p : X) (h : deformation w a p = 0) : ‖p.2.val‖ = r := by
  unfold deformation at h
  have hn := congrArg norm (sub_eq_zero.mp h)
  rw [model_norm,norm_smul_of_nonneg (coeff_nonneg w ha p),p.1.property.2,mul_one] at hn
  apply (pow_left_inj₀ (norm_nonneg _) hr.le (power_pos hw)).mp
  apply mul_left_cancel₀ (show 1 + a ≠ 0 by linarith)
  linarith

/-! ## The zero locus and its inverse parametrization -/

section

variable {w : List Bool} {a r : ℝ}

def graph (w : List Bool) (hr : 0 < r) (hb : r < 1) (u : S3) : X :=
  (⟨model w u.val,hopf_re _,by rw [model_norm,u.property,one_pow]⟩,
    ⟨r • u.val,by rw [norm_smul_of_nonneg hr.le,u.property,mul_one]; exact hb.le⟩)

lemma graph_zero (hr : 0 < r) (hb : r < 1)
    (hs : a * (1 - r ^ exponent w) = r ^ exponent w) (u : S3) :
    deformation w a (graph w hr hb u) = 0 := by
  change model w (r • u.val) - (a * (1 - ‖r • u.val‖ ^ exponent w)) • model w u.val = 0
  rw [model_smul,norm_smul_of_nonneg hr.le,u.property,mul_one,hs,sub_self]

def back (hw : degree w ≠ 0) (ha : 0 < a) (hr : 0 < r)
    (hs : a * (1 - r ^ exponent w) = r ^ exponent w)
    (p : ↥(roots (deformation w a))) : S3 :=
  ⟨r⁻¹ • p.val.2.val,by
    rw [norm_smul_of_nonneg (inv_pos.mpr hr).le,
      root_radius hw ha hr hs p.val p.property,inv_mul_cancel₀ hr.ne']⟩

lemma graph_back (hw : degree w ≠ 0) (ha : 0 < a) (hr : 0 < r) (hb : r < 1)
    (hs : a * (1 - r ^ exponent w) = r ^ exponent w)
    (p : ↥(roots (deformation w a))) :
    graph w hr hb (back hw ha hr hs p) = p.val := by
  apply Prod.ext
  · apply Subtype.ext
    change model w (r⁻¹ • p.val.2.val) = p.val.1.val
    have hx : deformation w a p.val = 0 := p.property
    unfold deformation at hx
    apply (smul_right_inj (pow_pos hr (exponent w)).ne').mp
    rw [← model_smul,smul_inv_smul₀ hr.ne',sub_eq_zero.mp hx,
      root_radius hw ha hr hs p.val p.property,hs]
  · exact Subtype.ext (smul_inv_smul₀ hr.ne' p.val.2.val)

end

/-! ## The homeomorphism -/

def identify {w : List Bool} {a r : ℝ} (hw : degree w ≠ 0) (ha : 0 < a)
    (hr : 0 < r) (hb : r < 1) (hs : a * (1 - r ^ exponent w) = r ^ exponent w) :
    S3 ≃ₜ roots (deformation w a) where
  toFun u := ⟨graph w hr hb u,graph_zero hr hb hs u⟩
  invFun := back hw ha hr hs
  left_inv u := Subtype.ext (inv_smul_smul₀ hr.ne' u.val)
  right_inv p := Subtype.ext (graph_back hw ha hr hb hs p)
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold graph
    apply Continuous.prodMk
    · exact ((model_cont w).comp continuous_subtype_val).subtype_mk _
    · apply Continuous.subtype_mk
      exact (continuous_const (y := r)).smul (show Continuous (fun u : S3 => u.val)
        from continuous_subtype_val)
  continuous_invFun := by
    unfold back
    apply Continuous.subtype_mk
    have h : Continuous (fun p : ↥(roots (deformation w a)) => p.val.2.val) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    exact (continuous_const (y := r⁻¹)).smul h

end

end OMA.S_mo_155489

open OMA.S_mo_155489

theorem OMA.solution : type_of% @OMA.S_mo_155489.main := by
  refine ⟨skeleton,fills,?_⟩
  intro m hm
  obtain ⟨w,hw⟩ := degrees m
  have hn : degree w ≠ 0 := hw.symm ▸ hm
  refine ⟨w,hw,dual_outside hn,?_⟩
  intro ε hε
  obtain ⟨r,a,hr,hb,ha,hc,hs⟩ := scale_small (power_pos hn) hε
  exact ⟨a,ha,hc,deformation_cont w a,fun p =>
    ⟨deformation_re w a p, (uniform w ha p).trans_lt hc⟩,rim w a,
    r,identify hn ha hr hb hs,hr,hb,fun _ => ⟨rfl,rfl⟩⟩
