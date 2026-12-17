import OMAStatements.S_mo_454037
open OMA.S_mo_454037
open scoped Matrix
open Matrix
namespace Mo454037
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev N := Matrix (Fin 4) (Fin 4) ℂ
open scoped Matrix.Norms.Operator
open Set Filter
abbrev E := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
noncomputable def ri : E ≃ₐ[ℝ] N := Matrix.reindexAlgEquiv ℝ ℂ finSumFinEquiv
noncomputable def bl (A D : M) : N := ri (fromBlocks A 0 0 D)
lemma bl_inj {A B C D : M} (h : bl A B = bl C D) : A = C ∧ B = D := by
  have h' := ri.injective h
  exact ⟨congrArg Matrix.toBlocks₁₁ h', congrArg Matrix.toBlocks₂₂ h'⟩
lemma bl_add (A B C D : M) : bl A B + bl C D = bl (A+C) (B+D) := by
  simp [bl, ← map_add, fromBlocks_add]
lemma bl_smul (t : ℝ) (A B : M) : t • bl A B = bl (t • A) (t • B) := by
  simp [bl, ← map_smul, fromBlocks_smul]
lemma bl_neg (A B : M) : -bl A B = bl (-A) (-B) := by
  simp [bl, ← map_neg, fromBlocks_neg]
lemma bl_mul (A B C D : M) : bl A B * bl C D = bl (A*C) (B*D) := by
  simp [bl, ← map_mul, fromBlocks_multiply]
lemma bl_one : bl 1 1 = 1 := by simp [bl, fromBlocks_one]
lemma bl_zero : bl 0 0 = 0 := by
  have h := bl_smul 0 0 0
  simpa using h.symm
lemma bl_star (A B : M) : (bl A B)ᴴ = bl Aᴴ Bᴴ := by
  change ri ((fromBlocks A 0 0 B)ᴴ) = _
  rw [fromBlocks_conjTranspose]
  simp [bl]
lemma bl_sub (A B C D : M) : bl A B - bl C D = bl (A-C) (B-D) := by
  simp only [sub_eq_add_neg, bl_neg, bl_add]
noncomputable def q (a b : ℂ) : M := !![a, b; -star b, star a]
lemma q_add (a b c d : ℂ) : q a b + q c d = q (a+c) (b+d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q, add_comm, add_left_comm]
lemma q_smul (t : ℝ) (a b : ℂ) : t • q a b = q (t • a) (t • b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q, smul_neg, star_smul]
lemma q_mul (a b c d : ℂ) :
    q a b * q c d = q (a*c-b*star d) (a*d+b*star c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [q, Matrix.mul_apply, Fin.sum_univ_two, star_mul] <;> ring
lemma q_star (a b : ℂ) : (q a b)ᴴ = q (star a) (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q]
lemma q_one : q 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q, Matrix.one_apply]
lemma q_zero : q 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q]
noncomputable def B : Subalgebra ℝ N where
  carrier := {X | ∃ a b, X = bl (q a b) (q a b)}
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by rw [bl_add, q_add]⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨_,_,by rw [bl_mul, q_mul]⟩
  algebraMap_mem' t := by
    refine ⟨t • (1 : ℂ), t • (0 : ℂ), ?_⟩
    rw [← q_smul, q_one, ← bl_smul, bl_one, Algebra.smul_def, mul_one]
lemma B_star {X : N} (h : X ∈ B) : Xᴴ ∈ B := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨star a,-b,by rw [bl_star, q_star]⟩
noncomputable def G : Subgroup (unitaryGroup (Fin 4) ℂ) where
  carrier := {U | U.val ∈ B}
  one_mem' := B.one_mem
  mul_mem' h k := B.mul_mem h k
  inv_mem' h := by
    change star _ ∈ B
    exact B_star h
noncomputable def g : Submodule ℝ N := B.toSubmodule ⊓ unitaryLieAlgebra 4
lemma g_lie : IsLieSubalgebra g := by
  intro X hX Y hY
  refine ⟨B.toSubmodule.sub_mem (B.mul_mem hX.1 hY.1) (B.mul_mem hY.1 hX.1), ?_⟩
  have hx : Xᴴ = -X := hX.2
  have hy : Yᴴ = -Y := hY.2
  change (X*Y-Y*X)ᴴ = -(X*Y-Y*X)
  simp [conjTranspose_sub, conjTranspose_mul, hx, hy, neg_sub]
open Topology
lemma q_unit (a b : ℂ) :
    bl (q a b) (q a b) * (bl (q a b) (q a b))ᴴ = 1 ↔
      a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1 := by
  rw [bl_star, q_star, bl_mul, q_mul, ← bl_one]
  have h : a * -b + b * star (star a) = 0 := by simp; ring
  rw [h, ← q_one]
  constructor
  · intro h
    have hh := congrArg (fun A : M => (A 0 0).re) (bl_inj h).1
    simp [q, Complex.mul_re, Complex.star_def] at hh
    nlinarith
  · intro h
    congr 2 <;> apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> nlinarith
abbrev P := EuclideanSpace ℝ (Fin 4)
noncomputable def param : P →ₗ[ℝ] N where
  toFun p := bl (q ⟨p 0,p 1⟩ ⟨p 2,p 3⟩) (q ⟨p 0,p 1⟩ ⟨p 2,p 3⟩)
  map_add' p r := by rw [bl_add, q_add]; rfl
  map_smul' t p := by simp only [RingHom.id_apply, bl_smul, q_smul]; congr 2 <;> apply Complex.ext <;> simp
lemma param_image :
    param '' Metric.sphere (0 : P) 1 = Subtype.val '' (G : Set (unitaryGroup (Fin 4) ℂ)) := by
  ext X
  have norm_p (p : P) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
    ring
  constructor
  · rintro ⟨p,hp,rfl⟩
    change dist p 0 = 1 at hp
    rw [dist_zero_right] at hp
    have hu : param p ∈ unitaryGroup (Fin 4) ℂ := by
      rw [mem_unitaryGroup_iff]
      exact (q_unit _ _).2 (by rw [← norm_p, hp]; norm_num)
    exact ⟨⟨param p,hu⟩,⟨_,_,rfl⟩,rfl⟩
  · rintro ⟨U,hU,rfl⟩
    obtain ⟨a,b,hab⟩ := (show U.val ∈ B from hU)
    let p : P := WithLp.toLp 2 ![a.re,a.im,b.re,b.im]
    have he : param p = U.val := by rw [hab]; rfl
    refine ⟨p,?_,he⟩
    have hu := mem_unitaryGroup_iff.mp U.property
    rw [hab] at hu
    have hh := (q_unit a b).1 hu
    have hh' : ‖p‖ ^ 2 = 1 := (norm_p p).trans hh
    change dist p 0 = 1
    rw [dist_zero_right]
    nlinarith [norm_nonneg p]
lemma G_top : IsConnected (G : Set (unitaryGroup (Fin 4) ℂ)) ∧
    IsCompact (G : Set (unitaryGroup (Fin 4) ℂ)) := by
  have hc : Continuous param := param.continuous_of_finiteDimensional
  have hr : 1 < Module.rank ℝ P := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  let F : Metric.sphere (0 : P) 1 → unitaryGroup (Fin 4) ℂ := fun p =>
    ⟨param p, by
      have h : param p ∈ param '' Metric.sphere (0 : P) 1 := ⟨p,p.property,rfl⟩
      rw [param_image] at h
      obtain ⟨U,_,he⟩ := h
      rw [← he]
      exact U.property⟩
  have hf : Continuous F := (hc.comp continuous_subtype_val).subtype_mk _
  have hF : Set.range F = (G : Set (unitaryGroup (Fin 4) ℂ)) := by
    ext U
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,_,rfl⟩
    · intro hU
      have h : U.val ∈ Subtype.val '' (G : Set (unitaryGroup (Fin 4) ℂ)) := ⟨U,hU,rfl⟩
      rw [← param_image] at h
      obtain ⟨p,hp,he⟩ := h
      exact ⟨⟨p,hp⟩,Subtype.ext he⟩
  haveI : ConnectedSpace (Metric.sphere (0 : P) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hr (0 : P) zero_le_one)
  have hk := (isCompact_sphere (0 : P) 1).image hc
  rw [param_image] at hk
  exact ⟨hF ▸ isConnected_range hf, Subtype.isCompact_iff.mpr hk⟩
lemma derivative_mem (V : Submodule ℝ N) {f : ℝ → N} {v : N}
    (h : HasDerivAt f v 0) (hf : ∀ t, f t ∈ V) : v ∈ V := by
  apply V.closed_of_finiteDimensional.mem_of_tendsto h.tendsto_slope
  exact Eventually.of_forall fun t => by
    change (t - 0)⁻¹ • (f t - f 0) ∈ V
    exact V.smul_mem _ (V.sub_mem (hf _) (hf _))
lemma exp_unit {X : N} (h : X ∈ unitaryLieAlgebra 4) (t : ℝ) :
    NormedSpace.exp (t • X) ∈ unitaryGroup (Fin 4) ℂ := by
  have hs : star (t • X) = -(t • X) := by
    change (t • X)ᴴ = -(t • X)
    rw [← smul_neg]
    change star (t • X) = t • (-X)
    rw [star_smul]
    exact congrArg (t • ·) h
  rw [mem_unitaryGroup_iff, NormedSpace.star_exp, hs]
  have hh := (NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl (t • X)))).symm
  simp only [add_neg_cancel, NormedSpace.exp_zero] at hh
  exact hh
lemma g_exp (X : N) : X ∈ g ↔ X ∈ unitaryLieAlgebra 4 ∧
    ∀ t : ℝ, NormedSpace.exp (t • X) ∈ Subtype.val '' (G : Set (unitaryGroup (Fin 4) ℂ)) := by
  constructor
  · intro h
    refine ⟨h.2, fun t => ⟨⟨_,exp_unit h.2 t⟩, ?_, rfl⟩⟩
    exact NormedSpace.exp_mem (s := B) B.toSubmodule.closed_of_finiteDimensional (B.toSubmodule.smul_mem t h.1)
  · rintro ⟨hs,h⟩
    refine ⟨?_,hs⟩
    apply derivative_mem B.toSubmodule (f := fun t : ℝ => NormedSpace.exp (t • X))
    · have hh := hasDerivAt_exp_smul_const X (0 : ℝ)
      simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hh
      exact hh
    · intro t
      obtain ⟨U,hU,he⟩ := h t
      exact he ▸ hU
noncomputable def qi (x y z : ℝ) : M := q ⟨0,x⟩ ⟨y,z⟩
noncomputable def v (x y z : ℝ) : N := bl (qi x y z) (qi x y z)
lemma v_add (x y z a b c : ℝ) : v x y z + v a b c = v (x+a) (y+b) (z+c) := by
  rw [v, v, v, bl_add, qi, qi, qi, q_add]
  congr 2 <;> apply Complex.ext <;> simp
lemma v_smul (t x y z : ℝ) : t • v x y z = v (t*x) (t*y) (t*z) := by
  simp only [v, qi, bl_smul, q_smul]
  congr 2 <;> apply Complex.ext <;> simp
lemma v_zero : v 0 0 0 = 0 := by
  have h := v_smul 0 0 0 0
  simpa using h.symm
lemma v_mem (x y z : ℝ) : v x y z ∈ g := by
  refine ⟨⟨_,_,rfl⟩, ?_⟩
  change (v x y z)ᴴ = -v x y z
  rw [v, bl_star, bl_neg]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [qi, q, Complex.star_def]
lemma g_coords {X : N} (h : X ∈ g) : ∃ x y z, X = v x y z := by
  obtain ⟨a,b,rfl⟩ := h.1
  have hs : (bl (q a b) (q a b))ᴴ = -bl (q a b) (q a b) := h.2
  rw [bl_star, bl_neg] at hs
  have hr := congrArg (fun A : M => (A 0 0).re) (bl_inj hs).1
  simp [q, Complex.star_def] at hr
  have ha : a = ⟨0,a.im⟩ := Complex.ext (by linarith) rfl
  have hb : b = ⟨b.re,b.im⟩ := Complex.ext rfl rfl
  exact ⟨a.im,b.re,b.im,by unfold v qi; conv_lhs => rw [ha,hb]⟩
lemma qi_br (x y z a b c : ℝ) :
    qi x y z * qi a b c - qi a b c * qi x y z =
      qi (2*(y*c-z*b)) (2*(z*a-x*c)) (2*(x*b-y*a)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qi, q, Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def,
      Complex.mul_re, Complex.mul_im] <;> ring
lemma v_br (x y z a b c : ℝ) :
    v x y z * v a b c - v a b c * v x y z =
      v (2*(y*c-z*b)) (2*(z*a-x*c)) (2*(x*b-y*a)) := by
  simp only [v, bl_mul, bl_sub, qi_br]
lemma vx_ne : v 1 0 0 ≠ 0 := by
  intro h
  rw [← bl_zero] at h
  have hh := congrArg (fun A : M => (A 0 0).im) (bl_inj h).1
  norm_num [qi,q] at hh
lemma simple_g : IsSimpleIdeal g g := by
  refine ⟨⟨le_rfl,g_lie⟩, ⟨v 0 1 0,v_mem ..,v 0 0 1,v_mem ..,?_⟩, ?_⟩
  · rw [v_br]
    norm_num
    intro h
    apply vx_ne
    have hh := congrArg (fun X : N => (1/2 : ℝ) • X) h
    simpa [v_smul] using hh
  intro J h
  by_cases hb : J = ⊥
  · exact Or.inl hb
  right
  obtain ⟨X,hX,hX0⟩ : ∃ X ∈ J, X ≠ (0 : N) := by
    by_contra! hh
    exact hb (le_antisymm (fun X hX => by simp [hh X hX]) bot_le)
  obtain ⟨x,y,z,rfl⟩ := g_coords (h.1 hX)
  have p (a b c : ℝ) :
      v a b c * (v a b c * v x y z - v x y z * v a b c) -
        (v a b c * v x y z - v x y z * v a b c) * v a b c + (4 : ℝ) • v x y z ∈ J :=
    J.add_mem (h.2 _ (v_mem a b c) _ (h.2 _ (v_mem a b c) _ hX)) (J.smul_mem (4 : ℝ) hX)
  have px : (4*x) • v 1 0 0 ∈ J := by
    convert p 1 0 0 using 1 <;> simp only [v_br,v_smul,v_add] <;> ring_nf
  have py : (4*y) • v 0 1 0 ∈ J := by
    convert p 0 1 0 using 1 <;> simp only [v_br,v_smul,v_add] <;> ring_nf
  have pz : (4*z) • v 0 0 1 ∈ J := by
    convert p 0 0 1 using 1 <;> simp only [v_br,v_smul,v_add] <;> ring_nf
  have unscale (t : ℝ) (ht : t ≠ 0) {Y : N} (hm : t • Y ∈ J) : Y ∈ J := by
    simpa [smul_smul, ht] using J.smul_mem t⁻¹ hm
  have xy (hx : v 1 0 0 ∈ J) : v 0 1 0 ∈ J := by
    apply unscale 2 (by norm_num)
    simpa [v_br,v_smul] using h.2 _ (v_mem 0 0 1) _ hx
  have yz (hy : v 0 1 0 ∈ J) : v 0 0 1 ∈ J := by
    apply unscale 2 (by norm_num)
    simpa [v_br,v_smul] using h.2 _ (v_mem 1 0 0) _ hy
  have zx (hz : v 0 0 1 ∈ J) : v 1 0 0 ∈ J := by
    apply unscale 2 (by norm_num)
    simpa [v_br,v_smul] using h.2 _ (v_mem 0 1 0) _ hz
  have hx : v 1 0 0 ∈ J := by
    by_cases h₁ : x = 0
    · by_cases h₂ : y = 0
      · have hz : z ≠ 0 := by
          intro h₃
          exact hX0 (by rw [h₁,h₂,h₃,v_zero])
        exact zx (unscale _ (mul_ne_zero (by norm_num) hz) pz)
      · exact zx (yz (unscale _ (mul_ne_zero (by norm_num) h₂) py))
    · exact unscale _ (mul_ne_zero (by norm_num) h₁) px
  refine le_antisymm h.1 ?_
  intro Y hY
  obtain ⟨a,b,c,rfl⟩ := g_coords hY
  simpa [v_smul,v_add] using
    J.add_mem (J.add_mem (J.smul_mem a hx) (J.smul_mem b (xy hx))) (J.smul_mem c (yz (xy hx)))
lemma g_inv : IsGInvariant G g := by
  intro U hU X hX
  have hx : Xᴴ = -X := hX.2
  refine ⟨B.mul_mem (B.mul_mem hU hX.1) (B_star hU), ?_⟩
  change (U.val * X * U.valᴴ)ᴴ = -(U.val * X * U.valᴴ)
  simp [conjTranspose_mul, hx, mul_assoc]
noncomputable def T : N →ₗ[ℝ] N where
  toFun X := bl 1 (-1) * X
  map_add' _ _ := mul_add _ _ _
  map_smul' t X := by simp [mul_smul]
lemma T_bl (A D : M) : T (bl A D) = bl A (-D) := by
  change bl 1 (-1) * bl A D = _
  simp [bl_mul]
lemma T_inj : Function.Injective T := by
  have h : bl 1 (-1) * bl 1 (-1) = 1 := by simp [bl_mul, bl_one]
  intro X Y he
  change bl 1 (-1) * X = bl 1 (-1) * Y at he
  simpa only [← mul_assoc, h, one_mul] using congrArg (bl 1 (-1) * ·) he
lemma T_conj (U : unitaryGroup (Fin 4) ℂ) (hU : U ∈ G) (X : N) :
    T (U.val * X * U.valᴴ) = U.val * T X * U.valᴴ := by
  change bl 1 (-1) * (U.val * X * U.valᴴ) = U.val * (bl 1 (-1) * X) * U.valᴴ
  have hc : bl 1 (-1) * U.val = U.val * bl 1 (-1) := by
    obtain ⟨a,b,he⟩ := (show U.val ∈ B from hU)
    simp [he, bl_mul]
  simp only [← mul_assoc, hc]
noncomputable def W : Submodule ℝ N := g.map T
lemma W_inv : IsGInvariant G W := by
  intro U hU X hX
  obtain ⟨Y,hY,rfl⟩ := hX
  exact ⟨_,g_inv U hU Y hY,T_conj U hU Y⟩
lemma bl_trace (A D : M) : (bl A D).trace = A.trace + D.trace := by
  classical
  change (∑ i, (fromBlocks A 0 0 D) (finSumFinEquiv.symm i) (finSumFinEquiv.symm i)) = _
  rw [← finSumFinEquiv.sum_comp]
  simp [Fintype.sum_sum_type, Matrix.trace]
lemma W_orth : W ≤ orthoComplement g := by
  rintro X ⟨Y,hY,rfl⟩
  obtain ⟨a,b,rfl⟩ := hY.1
  have hs : (bl (q a b) (q a b))ᴴ = -bl (q a b) (q a b) := hY.2
  rw [bl_star, bl_neg] at hs
  have hq := (bl_inj hs).1
  change T (bl (q a b) (q a b)) ∈ orthoComplement g
  rw [T_bl]
  constructor
  · change (bl (q a b) (-q a b))ᴴ = -bl (q a b) (-q a b)
    simp [bl_star, bl_neg, hq]
  · intro Z hZ
    obtain ⟨c,d,rfl⟩ := hZ.1
    simp [bl_star, bl_mul, bl_trace]
lemma g_inv_ideal (J : Submodule ℝ N) (hg : J ≤ g) (hj : IsGInvariant G J) :
    IsLieIdeal g J := by
  refine ⟨hg, ?_⟩
  intro X hX Y hY
  let f : ℝ → N := fun t => NormedSpace.exp (t • X) * Y * NormedSpace.exp (t • (-X))
  apply derivative_mem J (f := f)
  · have h₁ := hasDerivAt_exp_smul_const X (0 : ℝ)
    have h₂ := hasDerivAt_exp_smul_const (-X) (0 : ℝ)
    have he := (h₁.mul (hasDerivAt_const (x := (0 : ℝ)) Y)).mul h₂
    simp only [Pi.mul_apply, zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one,
      zero_add, add_zero] at he
    rw [sub_eq_add_neg, ← mul_neg]
    exact he
  · intro t
    obtain ⟨U,hU,he⟩ := (g_exp X).1 hX |>.2 t
    have hs : U.valᴴ = NormedSpace.exp (t • (-X)) := by
      change star U.val = _
      rw [he, NormedSpace.star_exp, star_smul]
      exact congrArg (fun A : N => NormedSpace.exp (t • A)) hX.2
    simpa only [f, ← he, ← hs] using hj U hU Y hY
lemma W_ne : W ≠ ⊥ := by
  intro h
  have hm : T (v 1 0 0) ∈ W := ⟨_,v_mem ..,rfl⟩
  rw [h] at hm
  have he : T (v 1 0 0) = 0 := by simpa using hm
  exact vx_ne (T_inj (he.trans T.map_zero.symm))
lemma W_irred (V : Submodule ℝ N) (hV : V ≤ W) (hi : IsGInvariant G V) :
    V = ⊥ ∨ V = W := by
  let J := g ⊓ V.comap T
  have hJ : IsGInvariant G J := by
    intro U hU X hX
    refine ⟨g_inv U hU X hX.1, ?_⟩
    change T (U.val * X * U.valᴴ) ∈ V
    rw [T_conj U hU]
    exact hi U hU (T X) hX.2
  have hmap : J.map T = V := by
    apply le_antisymm
    · rintro _ ⟨X,hX,rfl⟩
      exact hX.2
    · intro X hX
      obtain ⟨Y,hY,rfl⟩ := hV hX
      exact ⟨Y,⟨hY,hX⟩,rfl⟩
  rcases simple_g.2.2 J (g_inv_ideal J inf_le_left hJ) with h | h
  · left
    rw [← hmap,h,Submodule.map_bot]
  · right
    rw [← hmap,h]
    rfl
noncomputable def phi : g ≃ₗ[ℝ] W :=
  LinearEquiv.ofBijective
    (T.domRestrict g |>.codRestrict W fun X => ⟨X,X.property,rfl⟩)
    ⟨fun X Y h => Subtype.ext (T_inj (congrArg Subtype.val h)), by
      rintro ⟨X,hX⟩
      obtain ⟨Y,hY,rfl⟩ := hX
      exact ⟨⟨Y,hY⟩,rfl⟩⟩
end Mo454037

open Mo454037

theorem OMA.solution : type_of% @OMA.S_mo_454037.main := by
  refine ⟨4,G,g,inf_le_right,g_lie,G_top.1,G_top.2,g_exp,g,W,simple_g,g_inv,W_orth,W_inv,W_ne,W_irred,phi,?_⟩
  intro U hU X Y h
  change T Y.val = U.val * T X.val * U.valᴴ
  rw [h,T_conj U hU]
