import OMAStatements.S_mo_340066

/-!
# Every finite group occurs, including A₅
Source: https://mathoverflow.net/questions/340066/a-calabi-yau-manifold-with-finite-simple-fundamental-group
Credit: @Cameron-Lyons

Use the definition in the question. No restriction to irreducible
holonomy is imposed. We give explicit equations, finite actions and
quotients. The geometry interpreting this certificate is in the
statement, including the classical Lefschetz input.

For each order m ≥ 2 the block has m weight spaces of multiplicity r.
Its r equations annihilate the vector of m-th powers using the first r
Vandermonde rows on mr distinct numbers. A point on a prefix of length
k has at least k+1 nonzero coordinates. This gives a nonsingular
Jacobian minor and, on the final locus, prevents projective fixed
points of the basic diagonal rotation. No freeness of proper powers is
needed, even for composite m.

Now take a copy of the coinduced space for every nonidentity element.
Its functions are equivariant for right multiplication by that element.
An element fixing a point would force a fixed point of its own rotation
by evaluation at the identity. We give the product homeomorphism
explicitly and apply covering-space monodromy to the quotient.
The stated classical input concerns only the individual complete
intersections. Products, actions, coverings and the fundamental group
calculation from that input are proved here.
-/

namespace OMA.S_mo_340066

open Set Function Matrix
open scoped Classical ComplexConjugate BigOperators Matrix Topology

noncomputable section

/-! ## The total degree, dimension and minimum support -/

section

variable {m : ℕ}

lemma sizes (hm : 2 ≤ m) :
    3 + rows m ≤ Fintype.card (Index m) ∧ rows m * m = Fintype.card (Index m) := by
  simp only [Index, Fintype.card_prod, Fintype.card_fin]
  refine ⟨?_, mul_comm _ _⟩
  unfold rows
  split_ifs <;> omega

lemma node_inj : Injective (node (m := m)) := by
  intro i j he
  apply (Fintype.equivFin (Index m)).injective
  exact Fin.ext (Nat.cast_injective (R := ℂ) he)

abbrev Live (z : Coord m) := {i // z i ≠ 0}

lemma many (hm : 2 ≤ m) {k : ℕ} {z : Coord m} (hn : z ≠ 0) (hz : equations k z) :
    k < Fintype.card (Live z) := by
  by_contra! h
  let n := Fintype.card (Live z)
  let e : Fin n ≃ Live z := (Fintype.equivFin _).symm
  let a := fun j => node (e j).val
  let w := fun j => z (e j).val ^ m
  have ha : Injective a := node_inj.comp (Subtype.val_injective.comp e.injective)
  have hw : w = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ha ?_
    intro i
    have he := hz (Fin.castLE h i)
    let f := fun j => node j ^ i.val * z j ^ m
    have hf : ∑ j : Live z, f j.val = 0 := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j => z j ≠ 0)] at he
      have h0 : (∑ j : {j // ¬ z j ≠ 0}, f j.val) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [f, not_not.mp j.property, zero_pow (show m ≠ 0 by omega)]
      exact (add_zero _).symm.trans ((congrArg (_ + ·) h0.symm).trans he)
    exact (Fintype.sum_equiv e _ (fun j => f j.val) (fun j => mul_comm _ _)).trans hf
  apply hn
  funext j
  by_contra hne
  let u : Live z := ⟨j,hne⟩
  have he : w (e.symm u) = 0 := congrFun hw _
  simp only [w, e.apply_symm_apply, u] at he
  exact pow_ne_zero _ hne he

end

/-! ## A nonsingular Jacobian minor for every prefix -/

section

variable {m : ℕ}

lemma independent (hm : 2 ≤ m) {k : ℕ} (z : Coord m) (hn : z ≠ 0) (hz : equations k z) :
    ∃ s : Fin k ↪ Index m, (minor k z s).det ≠ 0 := by
  let l := (Fin.castLEEmb (many hm hn hz).le).trans (Fintype.equivFin (Live z)).symm.toEmbedding
  let s : Fin k ↪ Index m := l.trans (Function.Embedding.subtype _)
  refine ⟨s, ?_⟩
  let d := fun i => (m : ℂ) * z (s i) ^ (m-1)
  have he : minor k z s = (vandermonde (node ∘ s))ᵀ * diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal, transpose_apply, vandermonde_apply]
    rfl
  rw [he, det_mul, det_transpose, det_diagonal]
  refine mul_ne_zero (det_vandermonde_ne_zero_iff.mpr (node_inj.comp s.injective)) ?_
  exact Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero
    (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ (l i).property)

end

/-! ## Points from the kernel and coordinatewise complex roots -/

section

variable {m : ℕ}

lemma raw (hm : 2 ≤ m) : ∃ z : Coord m, z ≠ 0 ∧ equations (rows m) z := by
  let A : Matrix (Fin (rows m)) (Index m) ℂ := .of fun a i => node i ^ a.val
  have ker : ¬ ∀ v, A.mulVecLin v = 0 → v = 0 := by
    intro h
    have he := LinearMap.finrank_le_finrank_of_injective
      (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h))
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin] at he
    have := (sizes hm).1
    omega
  push Not at ker
  obtain ⟨v,hv,hn⟩ := ker
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (v i) (show 0 < m by omega)
  refine ⟨z, ?_, fun a => ?_⟩
  · intro he
    apply hn
    funext i
    rw [← hz, he, Pi.zero_apply, zero_pow (show m ≠ 0 by omega)]
  · simp_rw [hz]
    exact congrFun hv a

lemma scale_equations {k : ℕ} {z : Coord m} (h : equations k z) (c : ℂ) :
    equations k (c • z) := by
  intro a
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_left_comm (node _ ^ a.val) (c^m),
    ← Finset.mul_sum, h a, mul_zero]

lemma piece_inhabited (hm : 2 ≤ m) : Nonempty (Piece m) := by
  obtain ⟨z,hn,hz⟩ := raw hm
  let c := (↑‖z‖ : ℂ)⁻¹
  refine ⟨rankOne (c • z), c • z, ?_, scale_equations hz c, rfl⟩
  simp [c, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

end

/-! ## Compact projective loci and roots of unity -/

section

variable {m : ℕ}

lemma closed_equations (m k : ℕ) : IsClosed {z : Coord m | equations k z} := by
  unfold equations
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_eq
    (continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).pow _))
    continuous_const

lemma rankOne_continuous (m : ℕ) : Continuous (rankOne (m := m)) := by
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).mul (continuous_star.comp (continuous_apply j))

lemma piece_compact (m : ℕ) : CompactSpace (Piece m) := by
  apply (isCompact_iff_compactSpace (s := locus m)).mp
  have he : locus m = rankOne '' (Metric.sphere (0 : Coord m) 1 ∩
      {z | equations (rows m) z}) := by
    ext p
    simp only [locus, mem_ofPred_eq, mem_image, mem_inter_iff, Metric.mem_sphere, dist_zero_right]
    simp only [and_assoc, eq_comm (a := p)]
  rw [he]
  exact ((isCompact_sphere _ _).inter_right (closed_equations _ _)).image
    (rankOne_continuous m)

lemma primitive (hm : 2 ≤ m) : IsPrimitiveRoot (root m) m :=
  Complex.isPrimitiveRoot_exp _ (by omega)

lemma weight_norm (hm : 2 ≤ m) (i : Index m) : ‖weight i‖ = 1 := by
  rw [weight, norm_pow, (primitive hm).norm'_eq_one (by omega), one_pow]

lemma weight_pow (hm : 2 ≤ m) (i : Index m) : weight i ^ m = 1 := by
  rw [weight, ← pow_mul, Nat.mul_comm, pow_mul, (primitive hm).pow_eq_one, one_pow]

end

/-! ## The projective rotation preserves the equations and has no fixed point -/

section

variable {m : ℕ}

lemma rotated (hm : 2 ≤ m) {p : ArrayC m} (hp : p ∈ locus m) : rotate p ∈ locus m := by
  obtain ⟨z,hz,hz',rfl⟩ := hp
  let w := fun i => weight i * z i
  have hh (i) : ‖w i‖ = ‖z i‖ := by simp [w, weight_norm hm]
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [← hz]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
    · rw [hh]
      exact norm_le_pi_norm _ _
    · rw [← hh]
      exact norm_le_pi_norm _ _
  · intro a
    simp only [w,mul_pow,weight_pow hm,one_mul]
    exact hz' a
  · funext i j
    simp only [rotate, w, rankOne, map_mul]
    ring

lemma rotate_free (hm : 2 ≤ m) {p : ArrayC m} (hp : p ∈ locus m) : rotate p ≠ p := by
  obtain ⟨z,hz,hz',rfl⟩ := hp
  intro h
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
  have same (i j : Live z) : i.val.1 = j.val.1 := by
    have he : weight i.val * conj (weight j.val) * (z i.val * conj (z j.val)) =
        z i.val * conj (z j.val) := congrFun (congrFun h i.val) j.val
    have hne := mul_ne_zero i.property ((map_ne_zero (starRingEnd ℂ)).mpr j.property)
    have ht := mul_right_cancel₀ hne (he.trans (one_mul _).symm)
    have hu : weight j.val * conj (weight j.val) = 1 := by
      simp [Complex.mul_conj',weight_norm hm]
    have hw : weight i.val = weight j.val := mul_right_cancel₀
      (right_ne_zero_of_mul (hu.trans_ne one_ne_zero)) (ht.trans hu.symm)
    exact Fin.ext ((primitive hm).pow_inj i.val.1.isLt j.val.1.isLt hw)
  have hi : Injective (fun i : Live z => i.val.2) :=
    fun i j h => Subtype.ext (Prod.ext (same i j) h)
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin] at hc
  exact (many hm hn hz').not_ge hc

end

/-! ## Powers of the rotation -/

section

variable {m : ℕ}

def turn (h : 2 ≤ m) (p : Piece m) : Piece m := ⟨rotate p.val, rotated h p.property⟩

lemma turn_continuous (h : 2 ≤ m) : Continuous (turn h) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => continuous_pi fun j => continuous_const.mul
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))

lemma turn_power (h : 2 ≤ m) (n : ℕ) (p : Piece m) (i j : Index m) :
    ((turn h)^[n] p).val i j = (weight i * conj (weight j)) ^ n * p.val i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    change weight i * conj (weight j) * (((turn h)^[n] p).val i j) = _
    rw [ih, pow_succ']
    simp only [mul_assoc]

lemma cycle (h : 2 ≤ m) (p : Piece m) : IsPeriodicPt (turn h) m p := by
  change (turn h)^[m] p = p
  exact Subtype.ext (funext fun i => funext fun j => by
    rw [turn_power, mul_pow, weight_pow h, ← map_pow, weight_pow h, map_one, one_mul, one_mul])

end

/-! ## Coordinates along each cyclic coset -/

section

variable {G : Type} [Group G] [Finite G]

lemma degree (g : Letter G) : 2 ≤ orderOf g.val := by
  have h1 := orderOf_pos g.val
  have hn : orderOf g.val ≠ 1 := mt orderOf_eq_one_iff.mp g.property
  omega

abbrev Orbit {D : Type} [Group D] (g : Letter D) := D ⧸ Subgroup.zpowers g.val

abbrev place (g : Letter G) (x : G) : Orbit g := QuotientGroup.mk x

lemma express (g : Letter G) (x : G) :
    ∃ n : ℕ, (place g x).out * g.val ^ n = x := by
  have h := QuotientGroup.eq.mp (show (QuotientGroup.mk (place g x).out : Orbit g) =
    QuotientGroup.mk x from Quotient.out_eq _)
  obtain ⟨n,_,hn⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp h)
  exact ⟨n, by rw [hn,mul_inv_cancel_left]⟩

def offset (g : Letter G) (x : G) := (express g x).choose

lemma offset_eq (g : Letter G) (x : G) : (place g x).out * g.val ^ offset g x = x :=
  (express g x).choose_spec

lemma same_turn (g : Letter G) {n m : ℕ} (h : g.val ^ n = g.val ^ m)
    (p : Piece (orderOf g.val)) : (turn (degree g))^[n] p = (turn (degree g))^[m] p := by
  have he : n % orderOf g.val = m % orderOf g.val := pow_eq_pow_iff_modEq.mp h
  rw [← (cycle (degree g) p).iterate_mod_apply n, he,
    (cycle (degree g) p).iterate_mod_apply m]

omit [Finite G] in
lemma place_succ (g : Letter G) (x : G) : place g (x * g.val) = place g x :=
  QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_zpowers _)

lemma offset_succ (g : Letter G) (x : G) :
    g.val ^ offset g (x * g.val) = g.val ^ (offset g x + 1) := by
  have h := offset_eq g (x*g.val)
  rw [place_succ] at h
  apply mul_left_cancel (a := (place g x).out)
  rw [h,pow_succ,← mul_assoc,offset_eq]

end

/-! ## The equivariance equations present a product of projective loci -/

section

variable {G : Type} [Group G] [Finite G]

def extend (u : Pieces G) : Total G :=
  ⟨fun g x => (turn (degree g))^[offset g x] (u g (place g x)),by
    intro g x
    dsimp only
    rw [place_succ,same_turn g (offset_succ g x),iterate_succ_apply']
    rfl⟩

def restrictToReps (f : Total G) : Pieces G := fun g q => f.val g q.out

lemma restricted (u : Pieces G) : restrictToReps (extend u) = u := by
  funext g q
  have hq : place g q.out = q := Quotient.out_eq _
  have ht : g.val ^ offset g q.out = g.val ^ 0 := by
    have h := offset_eq g q.out
    rw [hq] at h
    exact mul_left_cancel (h.trans (by rw [pow_zero, mul_one]))
  change (turn (degree g))^[offset g q.out] (u g (place g q.out)) = u g q
  rw [same_turn g ht, hq]
  rfl

lemma total_rule (f : Total G) (g : Letter G) (x : G) (n : ℕ) :
    f.val g (x*g.val^n) = (turn (degree g))^[n] (f.val g x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, iterate_succ_apply', ← ih]
    exact Subtype.ext (f.property g _)

lemma extended (f : Total G) : extend (restrictToReps f) = f := by
  refine Subtype.ext (funext fun g => funext fun x => ?_)
  change (turn (degree g))^[offset g x] (f.val g (place g x).out) = f.val g x
  rw [← total_rule, offset_eq]

def decompose (G : Type) [Group G] [Finite G] : Total G ≃ₜ Pieces G where
  toFun := restrictToReps
  invFun := extend
  left_inv := extended
  right_inv := restricted
  continuous_toFun := continuous_pi fun g => continuous_pi fun q =>
    (continuous_apply q.out).comp ((continuous_apply g).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun g => continuous_pi fun x =>
      ((turn_continuous (degree g)).iterate (offset g x)).comp
        ((continuous_apply (place g x)).comp (continuous_apply g))

end

/-! ## Freeness and the finite quotient covering -/

section

variable {G : Type} [Group G] [Finite G]

lemma free (a : G) (f : Total G) (he : a • f = f) : a = 1 := by
  by_contra hn
  let g : Letter G := ⟨a,hn⟩
  have hx : f.val g (a⁻¹ * a) = f.val g a :=
    congrArg (fun u : Total G => u.val g a) he
  rw [inv_mul_cancel] at hx
  have ht := f.property g 1
  rw [one_mul] at ht
  exact rotate_free (degree g) (f.val g 1).property
    (ht.symm.trans (congrArg Subtype.val hx.symm))

lemma free_cover (G : Type) [Group G] [Finite G] :
    Nonempty (Total G) ∧ CompactSpace (Total G) ∧ IsQuotientCoveringMap (projection G) G := by
  have hin (g : Letter G) : Nonempty (Piece (orderOf g.val)) :=
    piece_inhabited (degree g)
  have hc (g : Letter G) : CompactSpace (Piece (orderOf g.val)) := piece_compact _
  have ht : CompactSpace (Total G) := (decompose G).symm.compactSpace
  have hfree : IsCancelSMul G (Total G) := isCancelSMul_iff_eq_one_of_smul_eq.mpr free
  have hcont : ContinuousConstSMul G (Total G) := by
    constructor
    intro a
    apply Continuous.subtype_mk
    exact continuous_pi fun g => continuous_pi fun x =>
      (continuous_apply (a⁻¹ * x)).comp ((continuous_apply g).comp continuous_subtype_val)
  exact ⟨⟨extend (fun g _ => (hin g).some)⟩,ht,
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul⟩

end

/-! ## Passing simple connectivity from the pieces to the covering space -/

lemma product_sc {I : Type} {X : I → Type} [∀ i, TopologicalSpace (X i)]
    (h : ∀ i, SimplyConnectedSpace (X i)) : SimplyConnectedSpace (∀ i, X i) := by
  refine simply_connected_iff_paths_homotopic.mpr ⟨inferInstance,fun x y => ⟨?_⟩⟩
  intro p q
  rw [← Path.Homotopic.pi_proj p, ← Path.Homotopic.pi_proj q]
  exact congrArg Path.Homotopic.pi (funext fun i => Subsingleton.elim _ _)

lemma realizes (G : Type) [Group G] [Finite G] : construction G := by
  obtain ⟨hi,hc,hq⟩ := free_cover G
  refine ⟨hi,hc,⟨decompose G⟩,free,hq,?_⟩
  intro hL x
  have hpieces : SimplyConnectedSpace (Pieces G) :=
    product_sc fun g : Letter G => product_sc fun _ => hL _ (degree g)
  have htotal : SimplyConnectedSpace (Total G) := (decompose G).toHomotopyEquiv.simplyConnectedSpace
  let e : (projection G) ⁻¹' {x} := ⟨x.out,Quotient.out_eq x⟩
  exact ⟨(hq.fundamentalGroupEquiv e).trans (MulEquiv.inv' G).symm⟩

end

end OMA.S_mo_340066

open OMA.S_mo_340066

theorem OMA.solution : type_of% @OMA.S_mo_340066.main := by
  refine ⟨?_,alternatingGroup.isSimpleGroup (by simp),?_,realizes A5,fun D _ _ => realizes D⟩
  · intro m hm
    exact ⟨(sizes hm).1,(sizes hm).2,piece_inhabited hm,piece_compact m,
      fun _ _ _ z => independent hm z, fun _ hp => ⟨rotated hm hp,rotate_free hm hp⟩⟩
  · simp [A5,alternatingGroup.isCyclic_iff_card_le_three]
