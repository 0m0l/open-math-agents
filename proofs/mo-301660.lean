import OMAStatements.S_mo_301660

/-!
Source: https://mathoverflow.net/questions/301660
Credit: @Cameron-Lyons (Codex)

First project a closed incidence set onto one affine coordinate. Chevalley
gives a constructible image. Its generic membership decides membership
for all but finitely many scalars, with the Nullstellensatz providing
actual witnesses. Apply this both to the shift comparison and to the
orbit of a single member. A cofinite set of successful shifts puts a
whole tail of the natural numbers into that orbit.
-/

namespace OMA.S_mo_301660
open MvPolynomial Filter
noncomputable section
variable {K : Type} [Field K]

section projection
open PrimeSpectrum Topology
variable {ι : Type} [Finite ι]

def genericPt (K : Type) [Field K] : PrimeSpectrum (Polynomial K) := ⟨⊥, inferInstance⟩

def rationalPt (t : K) : PrimeSpectrum (Polynomial K) :=
  ⟨RingHom.ker (Polynomial.evalRingHom t), RingHom.ker_isPrime _⟩

lemma on_basic (p : Polynomial K) :
    ∀ᶠ t in cofinite, rationalPt t ∈ basicOpen p ↔ genericPt K ∈ basicOpen p := by
  simp only [mem_basicOpen, rationalPt, genericPt, RingHom.mem_ker,
    Ideal.mem_bot, Polynomial.coe_evalRingHom]
  by_cases h : p = 0
  · simp [h]
  have hp := Polynomial.finite_setOfPred_isRoot h
  have he : ∀ᶠ t in cofinite, p.eval t ≠ 0 :=
    eventually_cofinite.mpr (by simpa [Polynomial.IsRoot] using hp)
  exact he.mono fun t ht => by simp [ht,h]

/-- On the affine line, constructible membership agrees generically with the generic point. -/
lemma on_set {S : Set (PrimeSpectrum (Polynomial K))} (hs : IsConstructible S) :
    ∀ᶠ t in cofinite, rationalPt t ∈ S ↔ genericPt K ∈ S := by
  induction S, hs using IsConstructible.induction_of_isTopologicalBasis
      _ (isTopologicalBasis_basic_opens (R := Polynomial K)) with
  | isCompact_basis i => exact isCompact_basicOpen _
  | sdiff p s hs =>
    have hu : ∀ᶠ t in cofinite, ∀ q ∈ s, rationalPt t ∈ basicOpen q ↔
        genericPt K ∈ basicOpen q := (eventually_all_finite hs).mpr (fun q _ => on_basic q)
    filter_upwards [on_basic p,hu] with t ht hq
    simp only [Set.mem_sdiff, Set.mem_iUnion, SetLike.mem_coe, ht]
    have hiff : (∃ q, ∃ _ : q ∈ s, rationalPt t ∈ basicOpen q) ↔
        (∃ q, ∃ _ : q ∈ s, genericPt K ∈ basicOpen q) := by
      constructor
      · rintro ⟨q,h,r⟩; exact ⟨q,h,(hq q h).mp r⟩
      · rintro ⟨q,h,r⟩; exact ⟨q,h,(hq q h).mpr r⟩
    rw [hiff]
  | union s hs u hu is iu =>
    filter_upwards [is,iu] with t ht hu'
    simp only [Set.mem_union,ht,hu']

def axis (K : Type) [Field K] (i : ι) : Polynomial K →+* MvPolynomial ι K :=
  (Polynomial.aeval (X i)).toRingHom

lemma image_constr (I : Ideal (MvPolynomial ι K)) (i : ι) :
    IsConstructible (PrimeSpectrum.comap (axis K i) ''
      PrimeSpectrum.zeroLocus (I : Set (MvPolynomial ι K))) := by
  classical
  let _ := Fintype.ofFinite ι
  apply isConstructible_comap_image
  · apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := Polynomial.C)
    have he : (axis K i).comp Polynomial.C = algebraMap K (MvPolynomial ι K) := by
      ext x
      simp [axis]
    rw [he, RingHom.finiteType_algebraMap]
    infer_instance
  · rw [← isConstructible_compl]
    exact (isRetrocompact_zeroLocus_compl_of_fg (IsNoetherian.noetherian I)).isConstructible
      (isClosed_zeroLocus _).isOpen_compl

omit [Finite ι] in
lemma over_generic (I : Ideal (MvPolynomial ι K)) (i : ι) :
    genericPt K ∈ PrimeSpectrum.comap (axis K i) ''
      PrimeSpectrum.zeroLocus (I : Set (MvPolynomial ι K)) ↔
      I.comap (axis K i) = ⊥ := by
  constructor
  · rintro ⟨q,hq,he⟩
    have he' := congrArg PrimeSpectrum.asIdeal he
    exact bot_unique ((Ideal.comap_mono (f := axis K i)
      (show I ≤ q.asIdeal from hq)).trans he'.le)
  intro he
  obtain ⟨P,hP,hp,hc⟩ := Ideal.exists_ideal_comap_le_prime ⊥ I he.le
  refine ⟨⟨P,hp⟩,hP,?_⟩
  exact PrimeSpectrum.ext (bot_unique hc)

lemma over_closed [IsAlgClosed K] (I : Ideal (MvPolynomial ι K)) (i : ι) (t : K) :
    rationalPt t ∈ PrimeSpectrum.comap (axis K i) ''
      PrimeSpectrum.zeroLocus (I : Set (MvPolynomial ι K)) ↔
      ∃ v : ι → K, v i = t ∧ ∀ p ∈ I, MvPolynomial.eval v p = 0 := by
  constructor
  · rintro ⟨q,hq,he⟩
    obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    obtain ⟨v,hv⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hM
    have hzero : ∀ p ∈ q.asIdeal, MvPolynomial.eval v p = 0 := by
      intro p hp
      have h := hm hp
      rw [hv,MvPolynomial.mem_vanishingIdeal_singleton_iff] at h
      simpa using h
    refine ⟨v,?_,fun p hp => hzero p ((show I ≤ q.asIdeal from hq) hp)⟩
    have hp : Polynomial.X - Polynomial.C t ∈ (rationalPt t).asIdeal := by
      simp [rationalPt]
    rw [← he] at hp
    have hf := hzero _ ((Ideal.mem_comap).mp hp)
    simpa [axis,sub_eq_zero] using hf
  · rintro ⟨v,rfl,hv⟩
    refine ⟨⟨RingHom.ker (MvPolynomial.eval v), RingHom.ker_isPrime _⟩,
      (show I ≤ RingHom.ker (MvPolynomial.eval v) from fun p hp => hv p hp),?_⟩
    have he : (MvPolynomial.eval v).comp (axis K i) = Polynomial.evalRingHom (v i) := by
      ext <;> simp [axis]
    apply PrimeSpectrum.ext
    change Ideal.comap _ (RingHom.ker (MvPolynomial.eval v)) = _
    exact congrArg RingHom.ker he

/-- The elimination ideal detects the generic behavior of a coordinate projection. -/
lemma projection [IsAlgClosed K] (I : Ideal (MvPolynomial ι K)) (i : ι) :
    ∀ᶠ t in cofinite, (∃ v : ι → K, v i = t ∧ ∀ p ∈ I, MvPolynomial.eval v p = 0) ↔
        I.comap (axis K i) = ⊥ := by
  filter_upwards [on_set (image_constr I i)] with t ht
  exact (over_closed I i t).symm.trans (ht.trans (over_generic I i))
end projection

lemma change_one (p : Form K) : change (1 : Mat K) p = p := by
  have h : (fun i : V => ∑ j, C ((1 : Mat K) i j) * X j) = (X : V → Form K) := by
    funext i
    simp [Matrix.one_apply,ite_mul]
  rw [change,h,bind₁_X_left]
  rfl

lemma change_mul (M N : Mat K) (p : Form K) :
    change N (change M p) = change (M*N) p := by
  unfold change
  rw [bind₁_bind₁]
  congr 2
  funext i
  simp only [map_sum, map_mul, bind₁_C_right, bind₁_X_right, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

lemma change_C (M : Mat K) (a : K) : change M (C a) = C a := bind₁_C_right _ _

lemma same_self (p : Form K) : Same p p :=
  ⟨1,1,by simp,one_ne_zero,by simp [change_one]⟩

lemma same_symm {p q : Form K} (h : Same p q) : Same q p := by
  obtain ⟨M,a,hM,ha,rfl⟩ := h
  have hu := isUnit_iff_ne_zero.mpr hM
  refine ⟨M⁻¹,a⁻¹,(Matrix.isUnit_nonsing_inv_det M hu).ne_zero,inv_ne_zero ha,?_⟩
  rw [map_mul, change_C, change_mul, Matrix.mul_nonsing_inv _ hu, change_one,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]

lemma same_trans {p q r : Form K} (h : Same p q) (h' : Same q r) : Same p r := by
  obtain ⟨M,a,hM,ha,rfl⟩ := h
  obtain ⟨N,b,hN,hb,rfl⟩ := h'
  refine ⟨M*N,b*a,by rw [Matrix.det_mul]; exact mul_ne_zero hM hN,mul_ne_zero hb ha,?_⟩
  rw [map_mul, map_mul, change_C, change_mul, mul_assoc]

section incidenceLemmas

def pointMatrix (v : Index → K) : Mat K := fun i j => v (.inl (i,j))

lemma specialize_change (v : Index → K) (P : Form (Rng K)) :
    MvPolynomial.map (eval v) (change (genericMatrix K) P) =
      change (pointMatrix v) (MvPolynomial.map (eval v) P) := by
  simp [change, map_bind₁,pointMatrix,genericMatrix]

lemma specialize_form (v : Index → K) (P : Form K) :
    MvPolynomial.map (eval v) (liftForm P) = P := by
  have h : (eval v).comp (C : K →+* Rng K) = RingHom.id K := by
    ext a
    simp
  rw [liftForm, MvPolynomial.map_map,h,MvPolynomial.map_id]

lemma specialize_family (v : Index → K) (p q : Form K) :
    MvPolynomial.map (eval v) (family p q) = member p q (v (.inr 0)) := by
  simp [member,family,specialize_form]

lemma specialize_det (v : Index → K) :
    eval v (invert K) = v (.inr 2) * (v (.inr 1) * (pointMatrix v).det) - 1 := by
  have h : (eval v).mapMatrix (genericMatrix K) = pointMatrix v := by
    ext i j
    simp [pointMatrix, genericMatrix,RingHom.mapMatrix_apply]
  rw [invert,map_sub,map_mul,map_mul,map_one,RingHom.map_det,h,eval_X,eval_X]

lemma eval_coeffs (v : Index → K) (P : Form (Rng K)) :
    ((fun m => coeff m P) '' (P.support : Set (V →₀ ℕ))) ⊆
      (RingHom.ker (eval v) : Set (Rng K)) ↔ MvPolynomial.map (eval v) P = 0 := by
  constructor
  · intro h
    ext m
    rw [coeff_map,coeff_zero]
    by_cases hm : m ∈ P.support
    · exact h ⟨m,hm,rfl⟩
    rw [notMem_support_iff.mp hm,map_zero]
  · rintro h _ ⟨m,_,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,← coeff_map,h,coeff_zero]

lemma incidence_point (v : Index → K) (p q r s : Form K) :
    (∀ f ∈ incidence p q r s, eval v f = 0) ↔
      v (.inr 2) * (v (.inr 1) * (pointMatrix v).det) = 1 ∧
      C (v (.inr 1)) * change (pointMatrix v) (member p q (v (.inr 0))) =
        member r s (v (.inr 0)) := by
  change incidence p q r s ≤ RingHom.ker (eval v) ↔ _
  rw [incidence, Ideal.span_le, Set.insert_subset_iff,SetLike.mem_coe, RingHom.mem_ker,
    specialize_det,sub_eq_zero,eval_coeffs,difference,map_sub,map_mul,map_C,
    eval_X,specialize_change,specialize_family,specialize_family,sub_eq_zero]

def witness (M : Mat K) (a t : K) : Index → K :=
  Sum.elim (fun ij => M ij.1 ij.2) ![t,a,(a * M.det)⁻¹]

/-- Recover an actual invertible matrix and scalar from the coefficient system. -/
lemma comparison (p q r s : Form K) (t : K) :
    (∃ v : Index → K, v (.inr 0) = t ∧ ∀ f ∈ incidence p q r s, eval v f = 0) ↔
      Same (member p q t) (member r s t) := by
  constructor
  · rintro ⟨v,rfl,h⟩
    obtain ⟨he,hv⟩ := (incidence_point v p q r s).mp h
    have hn : v (.inr 1) * (pointMatrix v).det ≠ 0 := by
      intro e
      rw [e,mul_zero] at he
      exact zero_ne_one he
    exact ⟨_,_,right_ne_zero_of_mul hn, left_ne_zero_of_mul hn,hv⟩
  · rintro ⟨M,a,hM,ha,he⟩
    refine ⟨witness M a t,rfl,(incidence_point _ p q r s).mpr ⟨?_,?_⟩⟩
    · exact inv_mul_cancel₀ (mul_ne_zero ha hM)
    · exact he

lemma comparison_generic [IsAlgClosed K] (p q r s : Form K) :
    ∀ᶠ t : K in cofinite, Same (member p q t) (member r s t) ↔
      (incidence p q r s).comap (axis K (.inr 0)) = ⊥ := by
  filter_upwards [projection (incidence p q r s) (.inr 0)] with t ht
  exact (comparison p q r s t).symm.trans ht

end incidenceLemmas

lemma has_shift [IsAlgClosed K] (p q : Form K) :
    ∀ᶠ t : K in cofinite, Same (member p q t) (member p q (t+1)) ↔ eliminant p q = ⊥ := by
  filter_upwards [comparison_generic p q (p+q) q] with t ht
  have he : member p q (t+1) = member (p+q) q t := by
    rw [member,member,map_add,map_one,add_mul,one_mul]
    ac_rfl
  rw [he]
  exact ht

lemma class_generic [IsAlgClosed K] (p q : Form K) (t : K) :
    ∀ᶠ u : K in cofinite, Same (member p q t) (member p q u) ↔
      (incidence (member p q t) 0 p q).comap (axis K (.inr 0)) = ⊥ := by
  filter_upwards [comparison_generic (member p q t) 0 p q] with u hu
  rwa [show member (member p q t) 0 u = member p q t by simp [member]] at hu

lemma many_to_general [IsAlgClosed K] [CharZero K] (p q : Form K) (t : K)
    (h : ∀ᶠ n : ℕ in atTop, Same (member p q t) (member p q n)) :
    ConstantClass p q := by
  have hh := class_generic p q t
  have hc : Tendsto (fun n : ℕ => (n : K)) atTop cofinite :=
    (Nat.cast_injective (R := K)).tendsto_cofinite.mono_left atTop_le_cofinite
  obtain ⟨n,hn,he⟩ := (h.and (hc.eventually hh)).exists
  exact ⟨t,hh.mono fun u hu => hu.mpr (he.mp hn)⟩

/-- The natural number tail is infinite in characteristic zero. -/
lemma constant_iff [IsAlgClosed K] [CharZero K] (p q : Form K) :
    ConstantClass p q ↔ eliminant p q = ⊥ := by
  constructor
  · rintro ⟨t,ht⟩
    have hi : Function.Injective (fun u : K => u+1) := fun _ _ e => add_right_cancel e
    obtain ⟨u,hu,hv,he⟩ := (ht.and ((hi.tendsto_cofinite.eventually ht).and
      (has_shift p q))).exists
    exact he.mp (same_trans (same_symm hu) hv)
  · intro h
    have hs := (has_shift p q).mono fun u hu => hu.mpr h
    have hc : Tendsto (fun n : ℕ => (n : K)) atTop cofinite :=
      (Nat.cast_injective (R := K)).tendsto_cofinite.mono_left atTop_le_cofinite
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hc.eventually hs)
    apply many_to_general p q (N : K)
    filter_upwards [eventually_ge_atTop N] with n hn
    induction n,hn using Nat.le_induction with
    | base => exact same_self _
    | succ m hm ih =>
      rw [Nat.cast_succ]
      exact same_trans ih (hN m hm)

lemma obstruction (p q : Form K) {u : Polynomial K} (hu : u ∈ eliminant p q)
    {t : K} (ht : Same (member p q t) (member p q (t+1))) : u.eval t = 0 := by
  have he : member p q (t+1) = member (p+q) q t := by
    rw [member,member,map_add,map_one,add_mul,one_mul]
    ac_rfl
  rw [he] at ht
  obtain ⟨v,hv,h⟩ := (comparison p q (p+q) q t).mpr ht
  have eq : (MvPolynomial.eval v).comp (axis K (.inr 0)) = Polynomial.evalRingHom t := by
    ext <;> simp [axis, hv]
  have h' : ((MvPolynomial.eval v).comp (axis K (.inr 0))) u = 0 :=
    h _ (Ideal.mem_comap.mp hu)
  rwa [eq] at h'

lemma classes_finite [IsAlgClosed K] [CharZero K] (p q : Form K)
    (h : eliminant p q ≠ ⊥) (t : K) :
    {u : K | Same (member p q t) (member p q u)}.Finite := by
  have hh := class_generic p q t
  have he : ∀ᶠ u : K in cofinite, ¬ Same (member p q t) (member p q u) := by
    filter_upwards [hh] with u hu
    intro he
    exact h ((constant_iff p q).mp ⟨t,hh.mono fun w hw => hw.mpr (hu.mp he)⟩)
  simpa using (eventually_cofinite.mp he)

end
end OMA.S_mo_301660

open OMA.S_mo_301660

theorem OMA.solution : type_of% @OMA.S_mo_301660.main := by
  intro K _ _ _ p q
  exact ⟨constant_iff p q, fun _ hu _ ht => obstruction p q hu ht, classes_finite p q⟩
