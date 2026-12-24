import OMAStatements.S_mo_133651

/-!
# An affine action gives a maximal finite-depth subfactor
Source: https://mathoverflow.net/questions/133651/is-there-a-maximal-finite-depth-infinite-index-irreducible-subfactor
Credit: @Cameron-Lyons

Take a countably generated free group B acting through all affine
permutations of the rational line. Include infinitely many free letters
acting as the identity. Put H = the stabilizer of 0. The affine group is
doubly transitive, whence H is maximal, and B/H is infinite.

Here are the analytic details that make this work even for infinite
index. The core of H has infinite conjugacy orbits on B minus {1},
as is seen using free letters. This gives the trivial relative commutant
and, more strongly, recovers every intermediate von Neumann algebra
from its group elements. For an intermediate P, project δ_g onto the
closure of Pδ_1. Conjugation about g by core elements fixes the
projection, forcing its support to lie in {g}. Thus any nonzero
coefficient at g puts δ_g in the closure. The bicommutant argument in
recover turns this into membership of the translation itself, without
needing a bounded approximation assumption.

Finally an ordered tuple on the line is either constant, or an ordered
pair of distinct anchors with a shape recording the remaining affine
coordinates. The shape sets for triples and quadruples are both countably
infinite. Relabeling only the shapes gives an equivariant bijection and
hence a unitary between the two higher relative tensor powers. The
index and fusion coordinates are detailed in the statement.
-/

namespace OMA.S_mo_133651

open Set Function
open scoped Classical ComplexConjugate InnerProductSpace lp Topology

noncomputable section

/-! ## Permutation unitaries and point masses -/

section

variable {I J : Type}

def changeLabels (e : I ≃ J) (x : Space I) : Space J :=
  ⟨fun j => x (e.symm j), memℓp_gen <|
    e.symm.summable_iff.mpr ((lp.memℓp x).summable (by norm_num))⟩

def reindex (e : I ≃ J) : Space I ≃ₗᵢ[ℂ] Space J where
  toFun := changeLabels e
  invFun := changeLabels e.symm
  left_inv x := lp.ext <| funext fun i => by
    change x (e.symm (e i)) = x i
    rw [e.symm_apply_apply]
  right_inv x := lp.ext <| funext fun j => by
    change x (e (e.symm j)) = x j
    rw [e.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    exact congrArg (fun t : ℝ => t ^ (1 / (2 : ENNReal).toReal))
      (e.symm.tsum_eq (fun i => ‖x i‖ ^ (2 : ENNReal).toReal))

@[simp] lemma index_apply (e : I ≃ J) (v : Space I) (j : J) :
    reindex e v j = v (e.symm j) := rfl

lemma coord (i : I) (v : Space I) : ⟪delta i, v⟫_ℂ = v i := by
  simp [delta, lp.inner_single_left, RCLike.inner_apply]

lemma delta_val (i j : I) : delta i j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j
    simp [delta]
  · simp [delta,h]

@[simp] lemma delta_self (i : I) : delta i i = 1 := by simp [delta_val]

lemma op_ext {X Y : Op I} (h : ∀ i, X (delta i) = Y (delta i)) : X = Y := by
  have ha : star X = star Y := by
    refine ContinuousLinearMap.ext (fun v => lp.ext (funext fun i => ?_))
    rw [← coord, ← coord, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, h]
  exact star_injective ha

end

/-! ## The concrete group von Neumann algebra -/

section

variable {B : Type} [Group B]

def shift (b : B) : Op B := (reindex (Equiv.mulLeft b)).toContinuousLinearEquiv.toContinuousLinearMap

def right (b : B) : Op B := (reindex (Equiv.mulRight b)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] lemma shift_act (a : B) (v : Space B) (x : B) : shift a v x = v (a⁻¹ * x) := rfl

@[simp] lemma right_act (a : B) (v : Space B) (x : B) : right a v x = v (x * a⁻¹) := rfl

@[simp] lemma shift_delta (a b : B) : shift a (delta b) = delta (a*b) := by
  exact lp.ext <| funext fun i => by simp [delta_val, inv_mul_eq_iff_eq_mul]

@[simp] lemma right_delta (a b : B) : right a (delta b) = delta (b*a) := by
  exact lp.ext <| funext fun i => by simp [delta_val, mul_inv_eq_iff_eq_mul]

lemma shift_mul (a b : B) : shift (a*b) = shift a * shift b := by
  exact op_ext fun i => by simp [mul_assoc]

@[simp] lemma star_shift (a : B) : star (shift a) = shift a⁻¹ := by
  refine ContinuousLinearMap.ext fun v => lp.ext (funext fun i => ?_)
  rw [← coord, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  change ⟪reindex (Equiv.mulLeft a) (delta i), v⟫_ℂ = _
  rw [LinearIsometryEquiv.inner_map_eq_flip, coord, shift_act, inv_inv]
  rfl

lemma gen_iff (H : Subgroup B) (T : Op B) :
    T ∈ generators H ↔ ∃ h ∈ H, T = shift h := by
  constructor
  · rintro ⟨h, hh, ht⟩
    exact ⟨h, hh, ContinuousLinearMap.ext (fun v => lp.ext (funext (ht v)))⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h, hh, fun _ _ => rfl⟩

def algebra (H : Subgroup B) : VonNeumannAlgebra (Space B) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (generators H) : Set (Op B))
  centralizer_centralizer' := by
    exact Set.centralizer_centralizer_centralizer _

lemma algebra_eq (H : Subgroup B) :
    (algebra H : Set (Op B)) = regular H := by
  have hs : star (generators H) ⊆ generators H := by
    intro T hT
    obtain ⟨h, hh, hs⟩ := (gen_iff H (star T)).mp hT
    exact (gen_iff H T).mpr ⟨h⁻¹, H.inv_mem hh, by rw [← star_shift, ← hs, star_star]⟩
  change (StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (generators H) : Set (Op B)) : Set (Op B)) = _
  rw [StarSubalgebra.coe_centralizer_centralizer, union_eq_self_of_subset_right hs]
  rfl

end

/-! ## Columns and convolution -/

section

variable {B : Type} [Group B]

lemma shift_mem {H : Subgroup B} {b : B} (hb : b ∈ H) : shift b ∈ algebra H := by
  rw [← SetLike.mem_coe, algebra_eq]
  exact Set.subset_centralizer_centralizer ((gen_iff H _).mpr ⟨b,hb,rfl⟩)

lemma contains {H : Subgroup B} {P : VonNeumannAlgebra (Space B)}
    (h : ∀ b ∈ H, shift b ∈ P) : algebra H ≤ P := by
  intro X hX
  rw [← SetLike.mem_coe, algebra_eq] at hX
  rw [← SetLike.mem_coe, ← P.centralizer_centralizer]
  exact Set.centralizer_subset (Set.centralizer_subset (by
    intro T ht
    obtain ⟨g, hg, rfl⟩ := (gen_iff H T).mp ht
    exact h g hg)) hX

lemma rcomm {H : Subgroup B} {X : Op B} (h : X ∈ algebra H) (g : B) :
    right g * X = X * right g := by
  rw [← SetLike.mem_coe, algebra_eq] at h
  apply Set.mem_centralizer_iff.mp h
  rw [Set.mem_centralizer_iff]
  intro T hT
  obtain ⟨t, _, rfl⟩ := (gen_iff H T).mp hT
  exact op_ext fun i => by simp [mul_assoc]

def vec (X : Op B) := X (delta 1)

lemma column {H : Subgroup B} {X : Op B} (h : X ∈ algebra H) (b : B) :
    X (delta b) = right b (vec X) := by
  change _ = (right b * X) (delta 1)
  rw [rcomm h]
  simp

lemma vec_unique {H : Subgroup B} {X Y : Op B} (h : X ∈ algebra H) (k : Y ∈ algebra H)
    (he : vec X = vec Y) : X = Y := by
  exact op_ext fun b => by rw [column h, column k, he]

lemma row {H : Subgroup B} {X : Op B} (h : X ∈ algebra H) (i j : B) :
    conj (star X (delta i) j) = vec X (i * j⁻¹) := by
  rw [← coord, inner_conj_symm, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, coord, column h, right_act]

lemma convolution {H : Subgroup B} {X : Op B} (h : X ∈ algebra H) (v : Space B) (i : B) :
    X v i = ∑' j, v j * vec X (i * j⁻¹) := by
  rw [← coord, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    lp.inner_eq_tsum]
  exact tsum_congr fun j => by rw [RCLike.inner_apply, row h]

end

/-! ## The trace and the pairing for fixed matrix coefficients -/

section

variable {B : Type} [Group B]

lemma trace_mul {H : Subgroup B} {X Y : Op B} (h : X ∈ algebra H) (k : Y ∈ algebra H) :
    tr (X * Y) = tr (Y * X) := by
  change X (vec Y) 1 = Y (vec X) 1
  rw [convolution h, convolution k, ← (Equiv.inv B).tsum_eq
      (fun j => vec Y j * vec X (1 * j⁻¹))]
  exact tsum_congr fun j => by simp [mul_comm]

lemma trace_faithful {H : Subgroup B} {X : Op B} (h : X ∈ algebra H)
    (ht : tr (star X * X) = 0) : X = 0 := by
  change star X (vec X) 1 = 0 at ht
  rw [← coord, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right] at ht
  have h0 : vec X = 0 := inner_self_eq_zero.mp ht
  exact vec_unique h (zero_mem _) (by simpa [vec] using h0)

def pairVector (v : Space B) (i : B) : Space B :=
  star (changeLabels ((Equiv.inv B).trans (Equiv.mulRight i)).symm v)

lemma pairing {H : Subgroup B} {X : Op B} (h : X ∈ algebra H) (v : Space B) (i : B) :
    X v i = ⟪pairVector v i, vec X⟫_ℂ := by
  rw [convolution h, lp.inner_eq_tsum,
    ← ((Equiv.inv B).trans (Equiv.mulRight i)).tsum_eq (fun j => v j * vec X (i * j⁻¹))]
  apply tsum_congr
  intro j
  rw [RCLike.inner_apply]
  change v (j⁻¹ * i) * vec X (i * (j⁻¹*i)⁻¹) = vec X j * conj (conj (v (j⁻¹ * i)))
  simp [← mul_assoc, mul_comm (v _)]

end

/-! ## Recovering an operator from the closure of the vector space -/

section

variable {B : Type} [Group B]

abbrev AlgebraOn (B : Type) := VonNeumannAlgebra (Space B)

def vectors (P : AlgebraOn B) : Submodule ℂ (Space B) where
  carrier := {v | ∃ X ∈ P, vec X = v}
  zero_mem' := ⟨0, zero_mem _, rfl⟩
  add_mem' := by
    rintro _ _ ⟨X, h, rfl⟩ ⟨Y, k, rfl⟩
    exact ⟨X + Y, add_mem h k, rfl⟩
  smul_mem' := by
    rintro c _ ⟨X, h, rfl⟩
    exact ⟨c • X, P.toStarSubalgebra.smul_mem h c, rfl⟩

abbrev closedVectors (P : AlgebraOn B) := (vectors P).topologicalClosure

lemma vec_mem {P : AlgebraOn B} {X : Op B} (hX : X ∈ P) : vec X ∈ closedVectors P :=
  (vectors P).le_topologicalClosure ⟨X,hX,rfl⟩

lemma recover {P : AlgebraOn B} (hp : P ≤ algebra ⊤) {X : Op B} (hx : X ∈ algebra ⊤)
    (hv : vec X ∈ closedVectors P) : X ∈ P := by
  rw [← SetLike.mem_coe, ← P.centralizer_centralizer, Set.mem_centralizer_iff]
  intro Y hy
  refine op_ext fun j => lp.ext (funext fun i => ?_)
  let F := fun v : Space B => ⟪delta i, Y (right j v)⟫_ℂ
  let G := fun v : Space B => ⟪pairVector (Y (delta j)) i, v⟫_ℂ
  have cf : Continuous F := continuous_const.inner (Y.continuous.comp (right j).continuous)
  have cg : Continuous G := continuous_const.inner continuous_id
  have agree : ∀ T ∈ P, F (vec T) = G (vec T) := by
    intro T ht
    dsimp only [F,G]
    rw [coord, ← column (hp ht), ← pairing (hp ht)]
    change (Y*T) (delta j) i = (T*Y) (delta j) i
    rw [Set.mem_centralizer_iff.mp hy T ht]
  have hfg : F (vec X) = G (vec X) := by
    refine closure_minimal (s := (vectors P : Set (Space B))) ?_ (isClosed_eq cf cg) hv
    rintro _ ⟨T, ht, rfl⟩
    exact agree T ht
  dsimp only [F,G] at hfg
  rw [coord, ← column hx, ← pairing hx] at hfg
  exact hfg

end

/-! ## The sign on the subgroup separates Fourier supports -/

section

variable {B : Type} [Group B]

def reflectCoset (H : Subgroup B) (v : Space B) : Space B :=
  ⟨fun i => if i ∈ H then v i else -v i, memℓp_gen (by
    convert (lp.memℓp v).summable (by norm_num) using 1
    refine funext fun i => ?_
    split <;> simp)⟩

def signOp (H : Subgroup B) : Op B :=
  LinearIsometry.toContinuousLinearMap ({
    toFun := reflectCoset H
    map_add' := by
      intro v w
      refine lp.ext (funext fun i => ?_)
      simp only [reflectCoset, lp.coeFn_add, Pi.add_apply]
      split <;> simp [add_comm]
    map_smul' := by
      intro c v
      refine lp.ext (funext fun i => ?_)
      simp only [reflectCoset, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
      split <;> simp
    norm_map' := by
      intro v
      rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      congr 1
      refine tsum_congr fun i => ?_
      change ‖if i ∈ H then v i else -v i‖ ^ _ = _
      split <;> simp
  } : Space B →ₗᵢ[ℂ] Space B)

lemma sign_apply (H : Subgroup B) (v : Space B) (i : B) :
    signOp H v i = if i ∈ H then v i else -v i := rfl

lemma support {H : Subgroup B} {X : Op B} (hx : X ∈ algebra H) {i : B}
    (hi : i ∉ H) : vec X i = 0 := by
  rw [← SetLike.mem_coe, algebra_eq] at hx
  have hc : signOp H * X = X * signOp H := by
    apply Set.mem_centralizer_iff.mp hx
    rw [Set.mem_centralizer_iff]
    intro T ht
    obtain ⟨b,hb,rfl⟩ := (gen_iff H T).mp ht
    refine ContinuousLinearMap.ext fun v => lp.ext (funext fun j => ?_)
    simp [sign_apply, H.mul_mem_cancel_left (H.inv_mem hb)]
  have he : signOp H (delta 1) = delta 1 := by
    refine lp.ext (funext fun j => ?_)
    by_cases hj : j = 1 <;> simp [sign_apply, delta_val, hj]
  have hf : signOp H (vec X) = vec X := by
    change (signOp H * X) (delta 1) = _
    rw [hc, mul_apply_eq_comp, he]
    rfl
  have hn : signOp H (vec X) i = vec X i := congrArg (fun v : Space B => v i) hf
  rw [sign_apply, if_neg hi] at hn
  exact neg_eq_self.mp hn

end

/-! ## Infinite conjugacy orbits in the normal core -/

section

variable {B : Type} [Group B]

def coreElement (H : Subgroup B) (k : B) := ∀ g : B, g⁻¹ * k * g ∈ H

def disperses (H : Subgroup B) : Prop :=
  ∀ x : B, x ≠ 1 → ∃ k : ℕ → B, (∀ n, coreElement H (k n)) ∧
    Injective (fun n => k n * x * (k n)⁻¹)

def around (g k : B) : Equiv.Perm B :=
  (Equiv.mulLeft k).trans (Equiv.mulRight (g⁻¹ * k⁻¹ * g))

lemma centered (g k : B) : around g k g = g := by
  change k * g * (g⁻¹ * k⁻¹ * g) = g
  group

lemma inv_around (g k : B) : (around g k).symm = around g k⁻¹ := by
  ext i
  change k⁻¹ * (i * (g⁻¹ * k⁻¹ * g)⁻¹) = k⁻¹ * i * (g⁻¹ * k⁻¹⁻¹ * g)
  group

lemma vanishes {H : Subgroup B} (hd : disperses H) {g : B} {v : Space B}
    (hv : ∀ k, coreElement H k → reindex (around g k) v = v) :
    v = v g • delta g := by
  refine lp.ext (funext fun i => ?_)
  by_cases hi : i = g
  · subst i
    simp
  rw [lp.coeFn_smul, Pi.smul_apply, delta_val, if_neg hi, smul_zero]
  by_contra hne
  obtain ⟨k,hk,hk'⟩ := hd (i*g⁻¹) (fun h => hi (mul_inv_eq_one.mp h))
  let f := fun n => around g (k n) i
  have inj : Injective f := by
    intro n m he
    apply hk'
    change k n * i * (g⁻¹ * (k n)⁻¹ * g) = k m * i * (g⁻¹ * (k m)⁻¹ * g) at he
    apply mul_right_cancel (b := g)
    simpa only [mul_assoc] using he
  have same (n : ℕ) : v (f n) = v i := by
    conv_lhs => rw [← hv (k n) (hk n)]
    simp [f]
  have hs : Summable (fun _ : ℕ => ‖v i‖ ^ (2 : ENNReal).toReal) := by
    simpa only [comp_def, same] using ((lp.memℓp v).summable (by norm_num)).comp_injective inj
  exact Set.infinite_univ (Set.Finite.of_summable_const (Real.rpow_pos_of_pos
    (norm_pos_iff.mpr hne) _) hs)

end

/-! ## Relative commutant and invariance of the intermediate space -/

section

variable {B : Type} [Group B]

lemma core_inv {H : Subgroup B} {k : B} (hk : coreElement H k) : coreElement H k⁻¹ := by
  intro g
  simpa [mul_assoc] using H.inv_mem (hk g)

lemma core_mem {H : Subgroup B} {k : B} (hk : coreElement H k) : k ∈ H := by
  simpa using hk 1

lemma transport {X : Op B} (hx : X ∈ algebra ⊤) (g k : B) :
    reindex (around g k) (vec X) = vec (shift k * X * shift (g⁻¹ * k⁻¹ * g)) := by
  refine lp.ext (funext fun i => ?_)
  conv_rhs => unfold vec
  rw [mul_apply_eq_comp, shift_delta, mul_one, mul_apply_eq_comp, column hx]
  change vec X (k⁻¹ * (i * (g⁻¹ * k⁻¹ * g)⁻¹)) = vec X (k⁻¹ * i * (g⁻¹ * k⁻¹ * g)⁻¹)
  simp only [mul_assoc]

lemma irreducible {H : Subgroup B} (hd : disperses H) {X : Op B}
    (hx : X ∈ algebra ⊤) (hc : ∀ Y ∈ algebra H, X * Y = Y * X) :
    ∃ c : ℂ, X = c • (1 : Op B) := by
  have hv : ∀ k, coreElement H k → reindex (around 1 k) (vec X) = vec X := by
    intro k hk
    rw [transport hx, ← hc _ (shift_mem (core_mem hk)), mul_assoc,
      ← shift_mul, inv_one, one_mul, mul_one, mul_inv_cancel]
    have h1 : shift (1 : B) = 1 := op_ext fun b => by simp
    rw [h1, mul_one]
  refine ⟨vec X 1, vec_unique hx ?_ (vanishes hd hv)⟩
  exact (algebra (⊤ : Subgroup B)).toStarSubalgebra.smul_mem (one_mem _) _

lemma invariant {H : Subgroup B} {P : AlgebraOn B} (h : algebra H ≤ P) (hp : P ≤ algebra ⊤)
    (g : B) {k : B} (hk : coreElement H k) {v : Space B} (hv : v ∈ closedVectors P) :
    reindex (around g k) v ∈ closedVectors P := by
  refine closure_minimal (s := (vectors P : Set (Space B)))
    (t := (reindex (around g k)) ⁻¹' (closedVectors P : Set (Space B))) ?_
    ((vectors P).isClosed_topologicalClosure.preimage (reindex _).continuous) hv
  rintro _ ⟨X,hX,rfl⟩
  rw [mem_preimage, transport (hp hX)]
  exact vec_mem (mul_mem (mul_mem (h (shift_mem (core_mem hk))) hX)
    (h (shift_mem (core_inv hk g))))

end

/-! ## Isolating a nonzero coefficient by orthogonal projection -/

section

variable {B : Type} [Group B]

lemma perm_delta {I : Type} (e : Equiv.Perm I) {i : I} (he : e i = i) :
    reindex e (delta i) = delta i := by
  refine lp.ext (funext fun j => ?_)
  simp [delta_val, Equiv.symm_apply_eq, he]

omit [Group B] in
lemma fixed_projection {W : Submodule ℂ (Space B)} [W.HasOrthogonalProjection]
    {e : Equiv.Perm B} {g : B} (he : e g = g)
    (hf : ∀ v ∈ W, reindex e v ∈ W) (hi : ∀ v ∈ W, reindex e.symm v ∈ W) :
    reindex e (W.starProjection (delta g)) = W.starProjection (delta g) := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hf _ (W.starProjection_apply_mem _)) ?_
  intro w hw
  rw [show delta g - reindex e (W.starProjection (delta g)) =
      reindex e (delta g - W.starProjection (delta g)) by rw [map_sub, perm_delta e he],
      LinearIsometryEquiv.inner_map_eq_flip]
  exact (W.mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal _)
    _ (hi w hw)

lemma extract {H : Subgroup B} {P : AlgebraOn B} (hd : disperses H)
    (h : algebra H ≤ P) (hp : P ≤ algebra ⊤) {X : Op B} (hx : X ∈ P)
    {g : B} (hn : vec X g ≠ 0) : shift g ∈ P := by
  let W := closedVectors P
  have : IsClosed (W : Set (Space B)) := (vectors P).isClosed_topologicalClosure
  have : CompleteSpace W := IsClosed.completeSpace_coe
  let v := W.starProjection (delta g)
  have hv : ∀ k, coreElement H k → reindex (around g k) v = v := by
    intro k hk
    refine fixed_projection (centered g k) (fun _ => invariant h hp g hk) ?_
    rw [inv_around]
    exact fun _ => invariant h hp g (core_inv hk)
  have hs := vanishes hd hv
  have hn' : v g ≠ 0 := by
    intro hz
    have hzero : W.starProjection (delta g) = 0 := hs.trans (by rw [hz, zero_smul])
    have ho := (W.mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal (delta g))
      (vec X) (vec_mem hx)
    rw [hzero, sub_zero, coord] at ho
    exact hn ho
  have hg : delta g ∈ W := (W.smul_mem_iff hn').mp (hs ▸ W.starProjection_apply_mem (delta g))
  apply recover hp (shift_mem (Subgroup.mem_top _))
  simpa [vec] using hg

end

/-! ## All intermediate algebras come from subgroups -/

section

variable {B : Type} [Group B]

lemma algebra_mono {H J : Subgroup B} (h : H ≤ J) : algebra H ≤ algebra J :=
  contains fun _ hb => shift_mem (h hb)

lemma from_support {X : Op B} {H : Subgroup B} (hx : X ∈ algebra ⊤)
    (hs : ∀ g, g ∉ H → vec X g = 0) : X ∈ algebra H := by
  apply recover (algebra_mono le_top) hx
  rw [closedVectors, ← Submodule.orthogonal_orthogonal_eq_closure,
    Submodule.mem_orthogonal]
  intro v hv
  rw [lp.inner_eq_tsum]
  refine (tsum_congr (g := fun _ : B => (0 : ℂ)) ?_).trans tsum_zero
  intro i
  by_cases hi : i ∈ H
  · have hm : delta i ∈ vectors (algebra H) := ⟨shift i, shift_mem hi, by simp [vec]⟩
    have hz := (Submodule.mem_orthogonal _ _).mp hv (delta i) hm
    rw [coord] at hz
    rw [hz, inner_zero_left]
  · rw [hs i hi, inner_zero_right]

def detected (P : AlgebraOn B) : Subgroup B where
  carrier := {b | shift b ∈ P}
  one_mem' := by
    have h1 : shift (1 : B) = 1 := op_ext fun b => by simp
    change shift (1 : B) ∈ P
    rw [h1]
    exact one_mem P
  mul_mem' := by
    intro a b ha hb
    change shift (a*b) ∈ P
    rw [shift_mul]
    exact mul_mem ha hb
  inv_mem' := by
    intro a ha
    change shift a⁻¹ ∈ P
    rw [← star_shift]
    exact star_mem ha

lemma intermediate {H : Subgroup B} {P : AlgebraOn B} (hd : disperses H)
    (h : algebra H ≤ P) (hp : P ≤ algebra ⊤) : P = algebra (detected P) := by
  refine le_antisymm ?_ (contains (fun _ hb => hb))
  intro X hx
  apply from_support (hp hx)
  intro g hg
  by_contra hn
  exact hg (extract hd h hp hx hn)

lemma strict {H : Subgroup B} {g : B} (hg : g ∉ H) : algebra H < algebra (⊤ : Subgroup B) := by
  refine lt_of_le_not_ge (algebra_mono le_top) fun h => ?_
  have h0 := support (h (shift_mem (Subgroup.mem_top g))) hg
  simp [vec] at h0

end

/-! ## Fresh generators give infinite orbits -/

section

open FreeGroup

variable {A : Type} [DecidableEq A]

lemma no_cancel (a : A) {x : FreeGroup A} {b : A × Bool} {l : List (A × Bool)}
    (h : x.toWord = b :: l) (hne : a ≠ b.1) :
    (of a * x).toWord = (a,true) :: b :: l := by
  rw [toWord_mul, toWord_of, List.singleton_append, reduce.cons, reduce_toWord, h]
  simp [hne]

lemma lead {x : FreeGroup A} (hx : x ≠ 1) :
    ∃ a b : A, ∀ i : A, i ≠ a → i ≠ b →
      (of i * x * (of i)⁻¹).toWord.head? = some (i,true) := by
  obtain ⟨c,l,h⟩ := List.exists_cons_of_ne_nil (mt toWord_eq_nil_iff.mp hx)
  obtain ⟨d,t,hd⟩ := List.exists_cons_of_ne_nil (mt toWord_eq_nil_iff.mp (inv_ne_one.mpr hx))
  refine ⟨c.1,d.1,fun i h1 h2 => ?_⟩
  have hr : (x * (of i)⁻¹).toWord = (c :: l) ++ invRev [(i,true)] := by
    rw [← inv_inv (x * _), mul_inv_rev, inv_inv (of i), toWord_inv,
      no_cancel i hd h2, invRev_cons, ← hd, toWord_inv, invRev_invRev, h]
  rw [mul_assoc, no_cancel i (show (x * (of i)⁻¹).toWord =
    c :: (l ++ invRev [(i,true)]) from hr) h1, List.head?_cons]

lemma disperse_free {H : Subgroup (FreeGroup A)} (D : Set A) (hD : D.Infinite)
    (hcore : ∀ i ∈ D, coreElement H (of i)) : disperses H := by
  intro x hx
  obtain ⟨a,b,hl⟩ := lead hx
  let e := Set.Infinite.natEmbedding _ (hD.sdiff ((Set.finite_singleton b).insert a))
  refine ⟨fun n => of (e n).val,fun n => hcore _ (e n).property.1, ?_⟩
  have hh (n : ℕ) : (of (e n).val * x * (of (e n).val)⁻¹).toWord.head? =
      some ((e n).val,true) :=
    hl _ (fun he => (e n).property.2 (Or.inl he)) (fun he => (e n).property.2 (Or.inr he))
  intro n m he
  have t := congrArg (fun w : FreeGroup A => w.toWord.head?) he
  change (of (e n).val * x * (of (e n).val)⁻¹).toWord.head? =
    (of (e m).val * x * (of (e m).val)⁻¹).toWord.head? at t
  rw [hh, hh] at t
  exact e.injective (Subtype.ext (congrArg Prod.fst (Option.some.inj t)))

end

/-! ## An explicit countable lift of the affine action -/

abbrev Alphabet := ℕ ⊕ (ℚˣ × ℚ)
abbrev Acting := FreeGroup Alphabet

def affinePerm (a : ℚˣ) (b : ℚ) : Equiv.Perm ℚ where
  toFun x := (a : ℚ) * x + b
  invFun y := (y-b)/(a : ℚ)
  left_inv x := by simp [a.ne_zero]
  right_inv y := by dsimp only; rw [mul_div_cancel₀ _ a.ne_zero, sub_add_cancel]

def letter : Alphabet → Equiv.Perm ℚ
  | .inl _ => 1
  | .inr (a,b) => affinePerm a b

def action : Acting →* Equiv.Perm ℚ := FreeGroup.lift letter

def aff (a : ℚˣ) (b : ℚ) : Acting := FreeGroup.of (.inr (a,b))

@[simp] lemma act_aff (a : ℚˣ) (b x : ℚ) : action (aff a b) x = (a : ℚ) * x + b := by
  rw [action, aff, FreeGroup.lift_apply_of]
  rfl

lemma perm_cancel (e : Equiv.Perm ℚ) (x : ℚ) : e (e⁻¹ x) = x := e.apply_symm_apply x

lemma affine_action (g : Acting) :
    ∃ a b : ℚ, a ≠ 0 ∧ ∀ x, action g x = a * x + b := by
  induction g using FreeGroup.induction_on with
  | C1 => exact ⟨1,0,one_ne_zero,by simp⟩
  | of i =>
    rcases i with n|⟨a,b⟩
    · exact ⟨1,0,one_ne_zero,by simp [action, letter]⟩
    · exact ⟨a,b,a.ne_zero,act_aff a b⟩
  | inv_of i ih =>
    obtain ⟨a,b,ha,h⟩ := ih
    refine ⟨a⁻¹,-b / a,inv_ne_zero ha,fun x => ?_⟩
    apply (action (FreeGroup.of i)).injective
    rw [map_inv, perm_cancel, h]
    field_simp
    ring
  | mul g j hg hj =>
    obtain ⟨a,b,ha,h⟩ := hg
    obtain ⟨c,d,hc,k⟩ := hj
    exact ⟨a*c,a*d+b,mul_ne_zero ha hc,fun x => by
      rw [map_mul,Equiv.Perm.mul_apply,h,k]
      ring⟩

def zeroStab : Subgroup Acting where
  carrier := {g | action g 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro g k hg hk
    change action k 0 = 0 at hk
    change action (g*k) 0 = 0
    rwa [map_mul, Equiv.Perm.mul_apply,hk]
  inv_mem' := by
    intro g hg
    change action g⁻¹ 0 = 0
    apply (action g).injective
    rw [map_inv, perm_cancel]
    exact Eq.symm hg

/-! ## The point stabilizer is infinite, of infinite index and maximal -/

lemma countable_acting : Countable Acting := by
  have : Countable ℚˣ := (Units.val_injective (α := ℚ)).countable
  exact (FreeGroup.toWord_injective (α := Alphabet)).countable

lemma dummy_core (n : ℕ) : coreElement zeroStab (FreeGroup.of (.inl n)) := by
  intro g
  change action (g⁻¹ * FreeGroup.of (.inl n) * g) 0 = 0
  have hid : action (FreeGroup.of (.inl n)) = 1 := FreeGroup.lift_apply_of
  rw [map_mul,map_mul,map_inv,hid,mul_one,inv_mul_cancel]
  rfl

lemma dispersion : disperses zeroStab := by
  refine disperse_free (Set.range (Sum.inl : ℕ → Alphabet))
    (Set.infinite_range_of_injective Sum.inl_injective) ?_
  rintro _ ⟨i,rfl⟩
  exact dummy_core i

lemma infinite_stab : Infinite zeroStab := by
  refine Infinite.of_injective
    (fun n : ℕ => (⟨FreeGroup.of (.inl n),core_mem (dummy_core n)⟩ : zeroStab)) ?_
  intro n m h
  exact Sum.inl.inj (FreeGroup.of_injective (congrArg Subtype.val h))

lemma same_coset (a b : Acting) : a⁻¹ * b ∈ zeroStab ↔ action a 0 = action b 0 := by
  change action (a⁻¹ * b) 0 = 0 ↔ _
  rw [← (action a).injective.eq_iff, map_mul, map_inv, Equiv.Perm.mul_apply, perm_cancel, eq_comm]

lemma infinite_index : Infinite (Acting ⧸ zeroStab) := by
  refine Infinite.of_injective (fun q : ℚ => (aff 1 q : Acting ⧸ zeroStab)) ?_
  intro p q h
  simpa only [act_aff, mul_zero, zero_add] using
    (same_coset (aff 1 p) (aff 1 q)).mp (QuotientGroup.eq.mp h)

lemma maximal_stab {J : Subgroup Acting} (hj : zeroStab ≤ J) : J = zeroStab ∨ J = ⊤ := by
  by_cases h : J ≤ zeroStab
  · exact Or.inl (le_antisymm h hj)
  obtain ⟨g,hg,hn⟩ := Set.not_subset.mp h
  change action g 0 ≠ 0 at hn
  right
  rw [Subgroup.eq_top_iff']
  intro t
  by_cases ht : action t 0 = 0
  · exact hj ht
  let d : ℚˣ := Units.mk0 (action t 0 / action g 0) (div_ne_zero ht hn)
  have ha : aff d 0 ∈ zeroStab := by
    change action (aff d 0) 0 = 0
    simp
  have he : (aff d 0 * g)⁻¹ * t ∈ zeroStab := by
    rw [same_coset, map_mul, Equiv.Perm.mul_apply, act_aff, add_zero]
    exact div_mul_cancel₀ _ hn
  simpa only [mul_inv_cancel_left] using J.mul_mem (J.mul_mem (hj ha) hg) (hj he)

/-! ## Anchors and normalized coordinates -/

section

abbrev Two := {p : ℚ × ℚ // p.1 ≠ p.2}
abbrev Frame (P : Type) := ℚ ⊕ (Two × P)

def ratio (p : Two) (x : ℚ) : ℚ := (x-p.val.1)/(p.val.2-p.val.1)
def point (p : Two) (z : ℚ) : ℚ := p.val.1 + z * (p.val.2-p.val.1)

lemma point_ratio (p : Two) (x : ℚ) : point p (ratio p x) = x := by
  have hn : p.val.2 - p.val.1 ≠ 0 := sub_ne_zero.mpr p.property.symm
  rw [point, ratio, div_mul_cancel₀ _ hn, add_sub_cancel]

lemma ratio_point (p : Two) (z : ℚ) : ratio p (point p z) = z := by
  have hn : p.val.2 - p.val.1 ≠ 0 := sub_ne_zero.mpr p.property.symm
  rw [ratio, point, add_sub_cancel_left, mul_div_cancel_right₀ _ hn]

variable {P : Type}

def addPoint : ℚ × Frame P → Frame (Option (P × ℚ))
  | (x, .inl y) => if h : y = x then .inl y else .inr (⟨(y,x),h⟩,none)
  | (x, .inr (p,t)) => .inr (p,some (t,ratio p x))

def dropPoint : Frame (Option (P × ℚ)) → ℚ × Frame P
  | .inl y => (y,.inl y)
  | .inr (p,none) => (p.val.2,.inl p.val.1)
  | .inr (p,some (t,z)) => (point p z,.inr (p,t))

def grow (P : Type) : ℚ × Frame P ≃ Frame (Option (P × ℚ)) where
  toFun := addPoint
  invFun := dropPoint
  left_inv := by
    rintro ⟨x,y|⟨p,t⟩⟩
    · by_cases h : y = x
      · subst y
        simp [addPoint, dropPoint]
      · simp [addPoint, h, dropPoint]
    · simp [addPoint, dropPoint, point_ratio]
  right_inv := by
    rintro (y|⟨p,_|⟨t,z⟩⟩)
    · simp [addPoint, dropPoint]
    · simp [dropPoint, addPoint, p.property]
    · simp [addPoint, dropPoint, ratio_point]

end

/-! ## A recursive equivariant description of tuples -/

def actPair (a : Acting) (p : Two) : Two :=
  ⟨(action a p.val.1, action a p.val.2), (action a).injective.ne p.property⟩

def actFrame {P : Type} (a : Acting) : Frame P → Frame P
  | .inl y => .inl (action a y)
  | .inr (p,t) => .inr (actPair a p,t)

lemma ratio_invariant (a : Acting) (p : Two) (x : ℚ) :
    ratio (actPair a p) (action a x) = ratio p x := by
  obtain ⟨c,d,hc,h⟩ := affine_action a
  change (action a x-action a p.val.1)/(action a p.val.2-action a p.val.1) = _
  rw [h,h,h,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,← mul_sub,← mul_sub,
    mul_div_mul_left _ _ hc]
  rfl

lemma grow_natural {P : Type} (a : Acting) (x : ℚ) (f : Frame P) :
    grow P (action a x,actFrame a f) = actFrame a (grow P (x,f)) := by
  rcases f with y|⟨p,t⟩
  · by_cases h : y = x
    · subst y
      simp [grow, addPoint, actFrame]
    · have hn := (action a).injective.ne h
      simp [grow, addPoint, actFrame, h, hn, actPair]
  · simp [grow, addPoint, actFrame, ratio_invariant]

def Shape : ℕ → Type
  | 0 => Empty
  | n+1 => Option (Shape n × ℚ)

def describe : (n : ℕ) → (Fin (n+1) → ℚ) ≃ Frame (Shape n)
  | 0 =>
    { toFun := fun f => .inl (f 0)
      invFun := fun s => Sum.elim (fun y _ => y) (fun t => Empty.elim t.2) s
      left_inv := fun f => funext fun i => congrArg f (by omega)
      right_inv := by
        rintro (y|⟨p,t⟩)
        · rfl
        exact Empty.elim t }
  | n+1 =>
    (Fin.consEquiv (fun _ : Fin (n+2) => ℚ)).symm.trans
      ((Equiv.prodCongr (Equiv.refl _) (describe n)).trans (grow (Shape n)))

lemma describe_natural (a : Acting) (n : ℕ) (x : Fin (n+1) → ℚ) :
    describe n (fun j => action a (x j)) = actFrame a (describe n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change grow (Shape n) (action a (x 0), describe n (fun j => action a (x j.succ))) =
      actFrame a (grow (Shape n) (x 0,describe n (fun j => x j.succ)))
    rw [ih (fun j => x j.succ), grow_natural]

/-! ## The isomorphism between the two fusion spaces -/

lemma shape_equiv : Nonempty (Shape 2 ≃ Shape 3) := by
  have cs (n : ℕ) : Countable (Shape n) := by
    induction n with
    | zero => exact inferInstanceAs (Countable Empty)
    | succ n ih =>
      change Countable (Option (Shape n × ℚ))
      infer_instance
  have inf (n : ℕ) : Infinite (Shape (n+2)) := by
    let f := fun q : ℚ => some ((none : Option (Shape n × ℚ)),q)
    exact Infinite.of_injective f (fun _ _ h => congrArg Prod.snd (Option.some.inj h))
  have : Countable (Shape 2) := cs 2
  have : Countable (Shape 3) := cs 3
  have : Infinite (Shape 2) := inf 0
  have : Infinite (Shape 3) := inf 1
  exact nonempty_equiv_of_countable

def changeShape (e : Shape 2 ≃ Shape 3) : Frame (Shape 2) ≃ Frame (Shape 3) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) e)

lemma change_natural (e : Shape 2 ≃ Shape 3) (a : Acting) (f : Frame (Shape 2)) :
    changeShape e (actFrame a f) = actFrame a (changeShape e f) := by
  rcases f with y|⟨p,t⟩ <;> rfl

def expand (e : Shape 2 ≃ Shape 3) : (Fin 3 → ℚ) ≃ (Fin 4 → ℚ) :=
  (describe 2).trans ((changeShape e).trans (describe 3).symm)

lemma expand_natural (e : Shape 2 ≃ Shape 3) (a : Acting) (x : Fin 3 → ℚ) :
    expand e (fun j => action a (x j)) = fun j => action a (expand e x j) := by
  apply (describe 3).injective
  rw [describe_natural a 3 (expand e x)]
  simp only [expand, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [describe_natural a 2 x, change_natural]

lemma stabilization : stabilizes action := by
  obtain ⟨e⟩ := shape_equiv
  let E : Labels Acting 3 ≃ Labels Acting 4 := Equiv.prodCongr (Equiv.refl _) (expand e)
  refine ⟨reindex E.symm,fun a b v w h y => ?_⟩
  have hm : E (move action a b y) = move action a b (E y) :=
    Prod.ext rfl (expand_natural e a y.2)
  change w (E (move action a b y)) = v (E y)
  rw [hm,h]

end

end OMA.S_mo_133651

open OMA.S_mo_133651

theorem OMA.solution : type_of% @OMA.S_mo_133651.main := by
  refine ⟨Acting, inferInstance, countable_acting, action, zeroStab, algebra zeroStab, algebra ⊤,
    infinite_stab, infinite_index, fun _ => Iff.rfl, ?_, algebra_eq _, algebra_eq _, ?_,
    fun _ hx _ hy => trace_mul hx hy, fun _ hx => trace_faithful hx,
    fun _ hx => irreducible dispersion hx, ?_, stabilization⟩
  · exact fun q => ⟨aff 1 q, by simp⟩
  · apply strict (g := aff 1 1)
    change action (aff 1 1) 0 ≠ 0
    simp
  · intro P h hp
    have hd : zeroStab ≤ detected P := fun _ hg => h (shift_mem hg)
    have he := intermediate dispersion h hp
    rcases maximal_stab hd with ht|ht
    · exact Or.inl (he.trans (congrArg algebra ht))
    · exact Or.inr (he.trans (congrArg algebra ht))
