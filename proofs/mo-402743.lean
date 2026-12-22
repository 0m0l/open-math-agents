import OMAStatements.S_mo_402743
namespace OMA.S_mo_402743
open Polynomial Set

private lemma continuous_unordered (n : ℕ) : Continuous (@unordered n) :=
  continuous_coinduced_rng

private lemma map_cont {n : ℕ} {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous (Sym.map f : Config n → Config n) := by
  apply continuous_coinduced_dom.mpr
  have eq : (Sym.map f : Config n → Config n) ∘ unordered =
      unordered ∘ (fun v : Fin n → ℂ => f ∘ v) := by
    funext v
    apply Sym.ext
    simp [unordered,Sym.map,List.map_ofFn,Function.comp_def]
  rw [eq]
  exact (continuous_unordered n).comp (continuous_pi fun i => hf.comp (continuous_apply i))

private lemma map_cancel {n : ℕ} (T : ℂ ≃L[ℝ] ℂ) (S : Config n) :
    (S.map T).map T.symm = S := by
  simp [Sym.map_map]

private lemma pts_map {n : ℕ} (f : ℂ → ℂ) (S : Config n) :
    points (S.map f) = f '' points S := by
  ext v
  exact Sym.mem_map

private lemma hull_map {n : ℕ} (T : ℂ ≃L[ℝ] ℂ) (S : Config n) :
    convexHull ℝ (points (S.map T)) = T '' convexHull ℝ (points S) := by
  rw [pts_map]
  exact (T.toLinearMap.image_convexHull _).symm

private lemma conjugate_admissible {n : ℕ} (T : ℂ ≃L[ℝ] ℂ) (D : Config (n+1) → Config n)
    (h : admissible D) : admissible (fun S => (D (S.map T.symm)).map T) := by
  refine ⟨(map_cont T.continuous).comp (h.1.comp (map_cont T.symm.continuous)), ?_, ?_, ?_⟩
  · intro S
    obtain ⟨U,hU⟩ := h.2.1 (S.map T.symm)
    refine ⟨U.map T, ?_⟩
    change (D ((U.map T).map T.symm)).map T=S
    rw [map_cancel,hU]
    exact map_cancel T.symm S
  · intro S
    rw [hull_map]
    refine (Set.image_mono (h.2.2.1 _)).trans ?_
    rw [← hull_map,show (S.map T.symm).map T=S from map_cancel T.symm S]
  · intro S z hz
    have hm : T.symm z ∈ S.map T.symm := Sym.mem_map.mpr ⟨z,hz,rfl⟩
    have hcount (U : Config n) : (U.map T).val.count z = U.val.count (T.symm z) := by
      change (U.val.map T).count z = _
      simpa using Multiset.count_map_eq_count' T U.val T.injective (T.symm z)
    rw [hcount,h.2.2.2 _ _ hm]
    exact Multiset.count_map_eq_count' T.symm S.val T.symm.injective z

private lemma covariance {n : ℕ} (T : ℂ ≃L[ℝ] ℂ) (D : Config (n+1) → Config n)
    (hu : (fun S : Config (n+1) => (D (S.map T.symm)).map T)=D)
    (S : Config (n+1)) : D (S.map T) = (D S).map T := by
  obtain hh := congrFun hu (S.map T)
  simpa only [map_cancel] using hh.symm
open Topology Metric

private lemma ordered_onto (n : ℕ) : Function.Surjective (@unordered n) := by
  rintro ⟨s,hs⟩
  obtain ⟨l,rfl⟩ : ∃ l : List ℂ, (l : Multiset ℂ)=s := ⟨_,s.coe_toList⟩
  change l.length=n at hs
  subst n
  exact ⟨l.get,Sym.ext (by change ((List.ofFn l.get : List ℂ):Multiset ℂ)=l; rw [List.ofFn_get])⟩

private noncomputable def coeffs {n : ℕ} (S : Config n) : Fin n → ℂ := fun j => (rootPoly S).coeff j

private lemma rootPoly_deg {n : ℕ} (S : Config n) : (rootPoly S).natDegree=n :=
  (natDegree_multiset_prod_X_sub_C_eq_card _).trans S.prop

private lemma rootPoly_monic {n : ℕ} (S : Config n) : (rootPoly S).Monic := monic_multisetProd_X_sub_C _

private lemma ordered_poly {n : ℕ} (v : Fin n → ℂ) : rootPoly (unordered v) = ∏ i : Fin n, (X-C (v i)) := by
  simp [rootPoly,unordered,List.map_ofFn,Fin.prod_ofFn]

private lemma coeff_cont {n : ℕ} (k : ℕ) : Continuous (fun S : Config n => (rootPoly S).coeff k) := by
  apply continuous_coinduced_dom.mpr
  have hc (s : Finset (Fin n)) (j : ℕ) : Continuous
      (fun v : Fin n → ℂ => (∏ i ∈ s, (X-C (v i))).coeff j) := by
    induction s using Finset.induction_on generalizing j with
    | empty => simp [continuous_const]
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi,sub_mul,coeff_sub,coeff_C_mul]
      apply Continuous.sub _ ((continuous_apply i).mul (ih j))
      cases j with
      | zero => simp [continuous_const]
      | succ j => simpa using ih j
  simpa only [Function.comp_def,ordered_poly] using hc Finset.univ k

private lemma coeff_injective {n : ℕ} : Function.Injective (@coeffs n) := by
  intro S T h
  have he : rootPoly S=rootPoly T := by
    ext k
    rcases lt_trichotomy k n with hk|rfl|hk
    · exact congrFun h ⟨k,hk⟩
    · simpa only [← coeff_natDegree,rootPoly_deg] using
        ((rootPoly_monic S).leadingCoeff.trans (rootPoly_monic T).leadingCoeff.symm)
    · rw [coeff_eq_zero_of_natDegree_lt (by simpa only [rootPoly_deg] using hk),
          coeff_eq_zero_of_natDegree_lt (by simpa only [rootPoly_deg] using hk)]
  apply Sym.ext
  change S.val=T.val
  exact (roots_multiset_prod_X_sub_C S.val).symm.trans ((congrArg Polynomial.roots he).trans (roots_multiset_prod_X_sub_C T.val))

private lemma ordered_bound {n : ℕ} (v : Fin n → ℂ) :
    ‖v‖ ≤ ‖coeffs (unordered v)‖ + 1 := by
  let S := unordered v
  let P := rootPoly S
  have hsup : (Finset.range n).sup (fun i => ‖P.coeff i‖₊) ≤ ‖coeffs S‖₊ := by
    apply Finset.sup_le
    intro i hi
    exact norm_le_pi_norm (coeffs S) ⟨i,Finset.mem_range.mp hi⟩
  have hb : (P.cauchyBound : ℝ) ≤ ‖coeffs S‖+1 := by
    have h : P.cauchyBound ≤ ‖coeffs S‖₊ + 1 := by
      change (rootPoly S).cauchyBound ≤ _
      rw [cauchyBound,(rootPoly_monic S).leadingCoeff,nnnorm_one,div_one,rootPoly_deg,add_le_add_iff_right]
      exact hsup
    exact_mod_cast h
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hm : v i ∈ S.val := by simp [S,unordered,List.mem_ofFn]
  have hr : P.IsRoot (v i) := by
    apply (mem_roots (rootPoly_monic S).ne_zero).mp
    simpa only [P,rootPoly,roots_multiset_prod_X_sub_C] using hm
  exact (show ‖v i‖ ≤ (P.cauchyBound : ℝ) from (hr.norm_lt_cauchyBound (rootPoly_monic S).ne_zero).le).trans hb

private lemma coeff_embedding (n : ℕ) : IsEmbedding (@coeffs n) := by
  have hc : Continuous (@coeffs n) := continuous_pi fun j => coeff_cont j
  have ho := hc.comp (continuous_unordered n)
  have hp : IsProperMap (@coeffs n ∘ unordered) := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨ho,fun {K} hK => ?_⟩
    obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall (0 : Fin n → ℂ)
    apply (isCompact_closedBall (0 : Fin n → ℂ) (r+1)).of_isClosed_subset (hK.isClosed.preimage ho)
    intro v hv
    have hh := hr hv
    simp only [Metric.mem_closedBall,dist_zero_right,Function.comp_apply] at hh ⊢
    exact (ordered_bound v).trans (by linarith)
  have hcl : IsClosedMap (@coeffs n) := by
    intro K hK
    have hh := hp.isClosedMap (unordered ⁻¹' K) (hK.preimage (continuous_unordered n))
    simpa only [Set.image_comp,Set.image_preimage_eq _ (ordered_onto n)] using hh
  exact (IsClosedEmbedding.of_continuous_injective_isClosedMap hc coeff_injective hcl).isEmbedding
private noncomputable def critical {n : ℕ} (S : Config (n+1)) : Config n :=
  ⟨(rootPoly S).derivative.roots,by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_derivative,rootPoly_deg]
    omega⟩

private lemma critical_poly {n : ℕ} (S : Config (n+1)) :
    C ((n+1:ℕ):ℂ) * rootPoly (critical S) = (rootPoly S).derivative := by
  have h := (IsAlgClosed.splits (rootPoly S).derivative).eq_prod_roots
  rw [leadingCoeff_derivative,(rootPoly_monic S).leadingCoeff,one_mul,rootPoly_deg] at h
  exact h.symm

private lemma critical_cont (n : ℕ) : Continuous (@critical n) := by
  apply (coeff_embedding n).continuous_iff.mpr
  apply continuous_pi
  intro j
  have hnum : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have he : (fun S : Config (n+1) => (coeffs ∘ critical) S j) =
      fun S => (rootPoly S).coeff (j.val+1) * (j.val+1:ℂ) / ((n+1:ℕ):ℂ) := by
    funext S
    have h := congrArg (fun P : ℂ[X] => P.coeff j.val) (critical_poly S)
    simp only [coeff_C_mul,coeff_derivative] at h
    change (rootPoly (critical S)).coeff j = _
    exact (eq_div_iff hnum).mpr ((mul_comm ..).trans h)
  rw [he]
  exact ((coeff_cont _).mul continuous_const).div_const _

private lemma primitive_exists (P : ℂ[X]) : ∃ Q : ℂ[X], Q.derivative=P := by
  refine ⟨P.sum (fun k a => monomial (k+1) (a/(k+1:ℂ))),?_⟩
  conv_rhs => rw [← P.sum_monomial_eq]
  simp only [Polynomial.sum_def,derivative_sum,derivative_monomial,Nat.add_sub_cancel,Nat.cast_add,
    Nat.cast_one]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_mul_cancel₀ _ (show (i:ℂ)+1≠0 by exact_mod_cast Nat.succ_ne_zero i)]

private lemma critical_onto (n : ℕ) : Function.Surjective (@critical n) := by
  intro S
  let P := C ((n+1:ℕ):ℂ) * rootPoly S
  have hn : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have hp : P≠0 := mul_ne_zero (C_ne_zero.mpr hn) (rootPoly_monic S).ne_zero
  obtain ⟨Q,hQ⟩ := primitive_exists P
  have hqd : Q.natDegree=n+1 := by
    have h := congrArg Polynomial.natDegree hQ
    have hd : P.natDegree=n := (natDegree_C_mul hn).trans (rootPoly_deg S)
    have hq : Q.natDegree≠0 := derivative_ne_zero.mp (hQ ▸ hp)
    rw [natDegree_derivative,hd] at h
    omega
  have hm : Q.Monic := by
    have h := congrArg Polynomial.leadingCoeff hQ
    rw [leadingCoeff_derivative,hqd] at h
    simp only [P,leadingCoeff_mul,leadingCoeff_C,(rootPoly_monic S).leadingCoeff,mul_one] at h
    exact mul_right_cancel₀ hn (h.trans (one_mul _).symm)
  let U : Config (n+1) := ⟨Q.roots,(IsAlgClosed.splits Q).natDegree_eq_card_roots.symm.trans hqd⟩
  have he : rootPoly U=Q := ((IsAlgClosed.splits Q).eq_prod_roots_of_monic hm).symm
  refine ⟨U,Sym.ext ?_⟩
  change (rootPoly U).derivative.roots=S.val
  rw [he,hQ,roots_C_mul _ hn,rootPoly,roots_multiset_prod_X_sub_C]

private lemma points_roots {n : ℕ} (S : Config n) : points S=(rootPoly S).rootSet ℂ := by
  ext z
  change z∈S.val ↔ _
  have e : S.val=(rootPoly S).roots := (roots_multiset_prod_X_sub_C _).symm
  rw [e,mem_roots (rootPoly_monic S).ne_zero,mem_rootSet]
  simp [(rootPoly_monic S).ne_zero,Polynomial.IsRoot]

private lemma critical_admissible (n : ℕ) : admissible (@critical n) := by
  refine ⟨critical_cont n,critical_onto n,?_,?_⟩
  · intro S
    rw [points_roots S]
    apply convexHull_min _ (convex_convexHull _ _)
    have hp : 0 < (rootPoly S).degree := by
      rw [degree_eq_natDegree (rootPoly_monic S).ne_zero,rootPoly_deg]
      exact_mod_cast Nat.succ_pos n
    apply Set.Subset.trans _ ((rootPoly S).rootSet_derivative_subset_convexHull_rootSet hp)
    intro z hz
    change z∈(rootPoly S).derivative.roots at hz
    have h0 := ne_zero_of_mem_roots hz
    exact mem_rootSet.mpr ⟨h0,by simpa using isRoot_of_mem_roots hz⟩
  · intro S z hz
    have hr : z∈(rootPoly S).roots := (roots_multiset_prod_X_sub_C S.val).symm ▸ hz
    have hi := (mem_roots (rootPoly_monic S).ne_zero).mp hr
    change (rootPoly S).derivative.roots.count z+1=S.val.count z
    have e : S.val=(rootPoly S).roots := (roots_multiset_prod_X_sub_C _).symm
    rw [e, count_roots, count_roots,derivative_rootMultiplicity_of_root hi]
    have hpos := (rootMultiplicity_pos (rootPoly_monic S).ne_zero).mpr hi
    omega
private def single (z : ℂ) : Config 1 := ⟨{z},by simp⟩
private def pair (z w : ℂ) : Config 2 := ⟨{z,w},by simp⟩
private noncomputable def weight (z : ℂ) : ℝ := 1+‖z‖
private lemma weight_pos (z : ℂ) : 0 < weight z := by dsimp [weight]; positivity
private noncomputable def center (S : Config 2) : ℂ :=
  ((S.val.map weight).sum)⁻¹ • (S.val.map (fun z => weight z • z)).sum
private noncomputable def biased (S : Config 2) : Config 1 := single (center S)

private lemma center_pair (x y : ℂ) : center (pair x y) =
    (weight x/(weight x+weight y)) • x + (weight y/(weight x+weight y)) • y := by
  simp [center,pair,smul_add,div_eq_inv_mul,mul_assoc]

private lemma center_swap (x y : ℂ) : center (pair x y) = center (pair y x) := by
  rw [center_pair,center_pair,add_comm (weight y) (weight x),add_comm]

private lemma center_left (x y : ℂ) : center (pair x y)=x ↔ x=y := by
  let a := weight x
  let b := weight y
  have ha : 0<a := weight_pos x
  have hb : 0<b := weight_pos y
  have hn : (a+b:ℝ)≠0 := ne_of_gt (by positivity)
  have H : center (pair x y)=x + (b/(a+b)) • (y-x) := by
    rw [center_pair]
    change (a/(a+b)) • x + (b/(a+b)) • y = x+(b/(a+b)) • (y-x)
    have he : a/(a+b) = 1-b/(a+b) := by field_simp; ring
    rw [he,sub_smul,one_smul,smul_sub]
    abel
  rw [H,add_eq_left,smul_eq_zero]
  simp only [ne_of_gt (div_pos hb (add_pos ha hb)),false_or,sub_eq_zero]
  exact eq_comm

private lemma center_right (x y : ℂ) : center (pair x y)=y ↔ x=y := by
  rw [center_swap,center_left,eq_comm]

private lemma biased_admissible : admissible biased := by
  constructor
  · have hs : Continuous single := by
      have he : single = @unordered 1 ∘ (fun z (_ : Fin 1) => z) := by
        funext z
        apply Sym.ext
        simp [single,unordered,List.ofFn_succ]
      rw [he]
      exact (continuous_unordered 1).comp (continuous_pi fun _ => continuous_id)
    apply hs.comp
    apply continuous_coinduced_dom.mpr
    have he : center ∘ unordered = fun v : Fin 2 → ℂ =>
        (weight (v 0)+weight (v 1))⁻¹ • (weight (v 0) • v 0 + weight (v 1) • v 1) := by
      funext v
      simp [center,unordered,List.ofFn_succ]
    rw [he]
    have hw : Continuous weight := continuous_const.add continuous_norm
    exact (((hw.comp (continuous_apply 0)).add (hw.comp (continuous_apply 1))).inv₀ fun v =>
      ne_of_gt (add_pos (weight_pos _) (weight_pos _))).smul
      (((hw.comp (continuous_apply 0)).smul (continuous_apply 0)).add
        ((hw.comp (continuous_apply 1)).smul (continuous_apply 1)))
  · refine ⟨?_,?_,?_⟩
    · rintro ⟨s,hs⟩
      obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp hs
      exact ⟨pair x x,by change single _ = single x; rw [(center_left x x).mpr rfl]⟩
    · rintro ⟨s,hs⟩
      obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp hs
      change convexHull ℝ (points (single (center (pair x y)))) ⊆ convexHull ℝ (points (pair x y))
      have hp : points (pair x y)={x,y} := by ext z; simp [points,pair,Sym.mem_mk]
      have hs' (z : ℂ) : points (single z)={z} := by ext u; simp [points,single,Sym.mem_mk]
      rw [hp,hs',convexHull_singleton,convexHull_pair,Set.singleton_subset_iff,center_pair]
      have hxy := add_pos (weight_pos x) (weight_pos y)
      exact ⟨_,_, (div_pos (weight_pos x) hxy).le,(div_pos (weight_pos y) hxy).le,
        by rw [← add_div,div_self hxy.ne'],rfl⟩
    · rintro ⟨s,hs⟩ z hz
      obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp hs
      change z∈({x,y}:Multiset ℂ) at hz
      change Multiset.count z ({center (pair x y)} : Multiset ℂ) + 1 = Multiset.count z {x,y}
      rcases Multiset.mem_cons.mp hz with rfl|hz
      · by_cases e : z=y
        · subst y
          simp [(center_left z z).mpr rfl]
        · simp [e,Ne.symm (mt (center_left z y).mp e)]
      · obtain rfl := Multiset.mem_singleton.mp hz
        by_cases e : x=z
        · subst x
          simp [(center_left z z).mpr rfl]
        · simp [Ne.symm e,Ne.symm (mt (center_right x z).mp e)]

private lemma biased_not_derivative : ¬ differentiates biased := by
  intro h
  let S := pair 0 1
  have hval : center S=(2/3:ℂ) := by norm_num [S,center_pair,weight,Complex.real_smul]
  have hz : (2/3:ℂ) ∈ (rootPoly S).derivative.roots := by
    rw [← h]
    change (2/3:ℂ) ∈ ({center S}:Multiset ℂ)
    simp [hval]
  have he := (isRoot_of_mem_roots hz)
  norm_num [S,pair,rootPoly,Polynomial.IsRoot,derivative_mul,derivative_sub] at he
private noncomputable def stretch : ℂ ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z : ℂ => ⟨z.re,2*z.im⟩
      invFun := fun z : ℂ => ⟨z.re,z.im/2⟩
      left_inv := fun z => by
        apply Complex.ext <;> simp
      right_inv := fun z => by
        apply Complex.ext <;> simp
        ring
      map_add' := fun z w => by
        apply Complex.ext <;> simp
        ring
      map_smul' := fun r z => by
        apply Complex.ext <;> simp
        ring }

private lemma stretched_primitive {N : ℕ} (hN : 3 ≤ N) :
    ∃ w : ℂ, w^N=1 ∧ 1<‖stretch w‖ := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ N
  have hpow := hw.pow_eq_one
  have hn : ‖w‖ = 1 := (pow_left_inj₀ (norm_nonneg w) zero_le_one (NeZero.ne N)).mp (by
    simp only [← norm_pow,hpow,norm_one,one_pow])
  have him : w.im ≠ 0 := by
    intro he
    have hs : w.re*w.re + w.im*w.im = 1 := by
      change Complex.normSq w=1
      rw [Complex.normSq_eq_norm_sq,hn,one_pow]
    have hw2 : w^2=1 := by
      apply Complex.ext <;> simp [sq,Complex.mul_re,Complex.mul_im,he]
      nlinarith [hs]
    have hdiv := hw.dvd_of_pow_eq_one 2 hw2
    have := Nat.le_of_dvd (by decide : 0<2) hdiv
    omega
  refine ⟨w,hpow,?_⟩
  have hdiff : ‖stretch w‖^2 = ‖w‖^2 + 3*w.im^2 := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    change w.re*w.re+(2*w.im)*(2*w.im)=_
    ring
  nlinarith [sq_pos_of_ne_zero him,norm_nonneg (stretch w)]

private lemma equal_moduli {n : ℕ} (S : Config (n+1))
    (hz : (rootPoly S).derivative.roots = Multiset.replicate n 0)
    {u v : ℂ} (hu : u ∈ S) (hv : v ∈ S) : ‖u‖ = ‖v‖ := by
  let P := rootPoly S
  have hm : P.Monic := monic_multisetProd_X_sub_C _
  have hd : P.natDegree = n+1 := (natDegree_multiset_prod_X_sub_C_eq_card _).trans S.prop
  have hder : P.derivative = (X^(n+1) : ℂ[X]).derivative := by
    calc
      P.derivative = _ := (IsAlgClosed.splits P.derivative).eq_prod_roots
      _ = _ := by
        change C P.derivative.leadingCoeff * (P.derivative.roots.map _).prod = _
        rw [hz,leadingCoeff_derivative,hm.leadingCoeff,one_mul,hd,derivative_X_pow]
        simp
  have hconst := eq_C_of_derivative_eq_zero (p:=P-X^(n+1)) (by rw [derivative_sub,hder,sub_self])
  have root (z : ℂ) (h : z ∈ S) : P.eval z=0 := by
    have hr : z∈P.roots := (roots_multiset_prod_X_sub_C S.val).symm ▸ h
    exact (mem_roots hm.ne_zero).mp hr
  have hp (z : ℂ) (h : z ∈ S) : -z^(n+1) = (P-X^(n+1)).coeff 0 := by
    simpa [root z h] using congrArg (Polynomial.eval z) hconst
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega : n+1≠0)).mp
  simpa only [norm_pow] using congrArg norm (neg_inj.mp ((hp u hu).trans (hp v hv).symm))

private lemma higher {n : ℕ} (hn : 2 ≤ n) (D : Config (n+1) → Config n)
    (hD : differentiates D) (hu : (fun S : Config (n+1) => (D (S.map stretch.symm)).map stretch)=D) : False := by
  let P := (X:ℂ[X])^(n+1)-C 1
  have hm : P.Monic := monic_X_pow_sub_C _ (by omega)
  have hd : P.natDegree=n+1 := natDegree_X_pow_sub_C
  let S : Config (n+1) := ⟨P.roots,(IsAlgClosed.splits P).natDegree_eq_card_roots.symm.trans hd⟩
  have hs : rootPoly S=P := ((IsAlgClosed.splits P).eq_prod_roots_of_monic hm).symm
  have hzero : (D S).val = Multiset.replicate n 0 := by
    rw [hD,hs]
    change ((X:ℂ[X])^(n+1)-C 1).derivative.roots = _
    rw [derivative_sub,derivative_C,sub_zero,derivative_X_pow, Nat.add_sub_cancel,roots_C_mul_X_pow (by exact_mod_cast Nat.succ_ne_zero n)]
    exact Multiset.nsmul_singleton _ _
  have hz : (rootPoly (S.map stretch)).derivative.roots = Multiset.replicate n 0 := by
    rw [← hD,covariance stretch D hu S]
    change ((D S).val.map stretch) = _
    rw [hzero,Multiset.map_replicate,map_zero]
  obtain ⟨w,hw,hl⟩ := stretched_primitive (N:=n+1) (by omega)
  have mem (z : ℂ) (he : z^(n+1)=1) : z ∈ S :=
    (mem_roots hm.ne_zero).mpr (by simp [P,he])
  have t := equal_moduli (S.map stretch) hz (Sym.mem_map.mpr ⟨w,mem w hw,rfl⟩)
    (Sym.mem_map.mpr ⟨1,mem 1 (one_pow _),rfl⟩)
  have h1 : stretch 1 = 1 := by apply Complex.ext <;> norm_num [stretch]
  rw [h1,norm_one] at t
  exact hl.ne' t
end OMA.S_mo_402743

open OMA.S_mo_402743 in
theorem OMA.solution : type_of% @OMA.S_mo_402743.main := by
  intro n hn
  have hD : differentiates (@critical n) := fun _ => rfl
  by_cases he : n=1
  · subst n
    exact ⟨critical,biased,critical_admissible 1,hD,biased_admissible,biased_not_derivative⟩
  · refine ⟨critical,fun S => (critical (S.map stretch.symm)).map stretch,
      critical_admissible n,hD,conjugate_admissible stretch _ (critical_admissible n),?_⟩
    intro hf
    apply higher (by omega) _ hD
    funext S
    exact Sym.ext (hf S)
