import OMAStatements.S_mo_255428
import Mathlib

open scoped BigOperators

namespace OMA.S_mo_255428.Proof

section General

variable {G A : Type*} [Group G] [Ring A] [StarRing A]
variable {θ : G → A → A} {ω : G → G → A}

private lemma az (hθ : IsStarAction θ) (g : G) : θ g 0 = 0 := by
  have e := hθ.1 g 0 0
  rw [add_zero] at e
  exact add_eq_left.mp e.symm

private lemma ai (hθ : IsStarAction θ) (g : G) (a : A) :
    θ g⁻¹ (θ g a) = a := by
  rw [← hθ.2.2.2.2.2, inv_mul_cancel, hθ.2.2.2.2.1]

private lemma asc (hθ : IsStarAction θ) (g : G) (a : A) :
    θ g⁻¹ (star (θ g a)) = star a := by
  rw [← hθ.2.2.2.1, ai hθ]

private lemma acentral (hθ : IsStarAction θ) (g : G) {z : A}
    (hz : ∀ b, z * b = b * z) (b : A) : θ g z * b = b * θ g z := by
  have e : θ g (θ g⁻¹ b) = b := by simpa only [inv_inv] using ai hθ g⁻¹ b
  conv_lhs => rw [← e]
  conv_rhs => rw [← e]
  rw [← hθ.2.1, hz, hθ.2.1]

private lemma scentral {z : A} (hz : ∀ b, z * b = b * z) (b : A) :
    star z * b = b * star z := by
  simpa only [star_mul, star_star] using (congrArg star (hz (star b))).symm

omit [StarRing A] in
private lemma slide {z : A} (hz : ∀ b, z * b = b * z) (a b : A) :
    a * (z * b) = z * (a * b) := by
  rw [← mul_assoc, ← hz a, mul_assoc]

omit [StarRing A] in
private lemma cancel_tail (a b c : A) (h : a * b = 1) : a * (b * c) = c := by
  rw [← mul_assoc, h, one_mul]

omit [StarRing A] in
private lemma tm_add_left (θ : G → A → A) (ω : G → G → A) (f f' v : G →₀ A) :
    twistedMul θ ω (f + f') v = twistedMul θ ω f v + twistedMul θ ω f' v := by
  unfold twistedMul
  refine Finsupp.sum_add_index' (fun g => ?_) (fun g a b => ?_)
  · simp
  · simp only [Finsupp.sum, add_mul, Finsupp.single_add, Finset.sum_add_distrib]

private lemma tm_add_right (hθ : IsStarAction θ) (ω : G → G → A)
    (u f f' : G →₀ A) :
    twistedMul θ ω u (f + f') = twistedMul θ ω u f + twistedMul θ ω u f' := by
  unfold twistedMul
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro g hg
  exact Finsupp.sum_add_index' (fun _ => by simp [az hθ])
    (fun _ _ _ => by rw [hθ.1, mul_add, add_mul, Finsupp.single_add])

private lemma tm_single (hθ : IsStarAction θ) (ω : G → G → A) (g k : G) (a b : A) :
    twistedMul θ ω (Finsupp.single g a) (Finsupp.single k b) =
      Finsupp.single (g * k) (a * θ g b * ω g k) := by
  unfold twistedMul
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp [az hθ])]

private lemma ts_add (hθ : IsStarAction θ) (ω : G → G → A) (u v : G →₀ A) :
    twistedStar θ ω (u + v) = twistedStar θ ω u + twistedStar θ ω v := by
  unfold twistedStar
  exact Finsupp.sum_add_index' (fun _ => by simp [az hθ])
    (fun _ _ _ => by rw [star_add, hθ.1, add_mul, Finsupp.single_add])

private lemma ts_single (hθ : IsStarAction θ) (ω : G → G → A) (g : G) (a : A) :
    twistedStar θ ω (Finsupp.single g a) =
      Finsupp.single g⁻¹ (θ g⁻¹ (star a) * star (ω g⁻¹ g)) := by
  unfold twistedStar
  exact Finsupp.sum_single_index (by simp [az hθ])

private lemma tm_assoc (hθ : IsStarAction θ) (hω : IsTwistedCocycle θ ω)
    (u v w : G →₀ A) :
    twistedMul θ ω (twistedMul θ ω u v) w = twistedMul θ ω u (twistedMul θ ω v w) := by
  induction u using Finsupp.induction_linear with
  | zero => simp [twistedMul]
  | add u u' ih ih' => simp only [tm_add_left, ih, ih']
  | single g a =>
    induction v using Finsupp.induction_linear with
    | zero => simp [twistedMul]
    | add v v' ih ih' => simp only [tm_add_right hθ, tm_add_left, ih, ih']
    | single k b =>
      induction w using Finsupp.induction_linear with
      | zero => simp [twistedMul]
      | add w w' ih ih' => simp only [tm_add_right hθ, ih, ih']
      | single l c =>
        simp only [tm_single hθ, mul_assoc g k l, hθ.2.1, hθ.2.2.2.2.2]
        congr 1
        simp only [mul_assoc]
        have e := hω.2.2.2 g k l
        rw [← e, ← slide (hω.1 g k)]

private lemma tm_unit (hθ : IsStarAction θ) (hω : IsTwistedCocycle θ ω) (u : G →₀ A) :
    twistedMul θ ω twistedOne u = u ∧ twistedMul θ ω u twistedOne = u := by
  induction u using Finsupp.induction_linear with
  | zero => simp [twistedMul]
  | add u v ih ih' => simp only [tm_add_left, tm_add_right hθ, ih.1, ih.2, ih'.1, ih'.2, and_self]
  | single g a =>
    simp [twistedOne, tm_single hθ, hθ.2.2.2.2.1, hθ.2.2.1,
      (hω.2.2.1 g).1, (hω.2.2.1 g).2]

private lemma coc_inv (hω : IsTwistedCocycle θ ω) (g : G) :
    θ g (ω g⁻¹ g) = ω g g⁻¹ := by
  simpa only [mul_inv_cancel, inv_mul_cancel, (hω.2.2.1 g).1,
    (hω.2.2.1 g).2, mul_one] using (hω.2.2.2 g g⁻¹ g).symm

private lemma ts_inv (hθ : IsStarAction θ) (hω : IsTwistedCocycle θ ω) (u : G →₀ A) :
    twistedStar θ ω (twistedStar θ ω u) = u := by
  induction u using Finsupp.induction_linear with
  | zero => simp [twistedStar]
  | add u u' ih ih' => simp only [ts_add hθ, ih, ih']
  | single g a =>
    simp only [ts_single hθ, inv_inv, star_mul, star_star, hθ.2.1, coc_inv hω]
    have e : θ g (star (θ g⁻¹ (star a))) = a := by
      rw [← hθ.2.2.2.1, ← hθ.2.2.2.2.2, mul_inv_cancel, hθ.2.2.2.2.1, star_star]
    rw [e, hω.1 g g⁻¹ a, mul_assoc, (hω.2.1 g g⁻¹).2, mul_one]

private lemma coc_star (hθ : IsStarAction θ) (hω : IsTwistedCocycle θ ω) (g k : G) :
    θ (k⁻¹ * g⁻¹) (star (ω g k)) * star (ω (k⁻¹ * g⁻¹) (g * k)) =
      star (ω k⁻¹ k) * θ k⁻¹ (star (ω g⁻¹ g)) * ω k⁻¹ g⁻¹ := by
  have e₁ := hω.2.2.2 (k⁻¹ * g⁻¹) g k
  rw [mul_assoc, inv_mul_cancel, mul_one] at e₁
  have e₂ := hω.2.2.2 k⁻¹ g⁻¹ g
  rw [inv_mul_cancel, (hω.2.2.1 k⁻¹).2, mul_one] at e₂
  have e : ω k⁻¹ g⁻¹ * (θ (k⁻¹ * g⁻¹) (ω g k) * ω (k⁻¹ * g⁻¹) (g * k)) =
      θ k⁻¹ (ω g⁻¹ g) * ω k⁻¹ k := by
    rw [← e₁, ← mul_assoc, e₂]
  have es := congrArg (fun x => star x * ω k⁻¹ g⁻¹) e
  simp only [star_mul, ← hθ.2.2.2.1, mul_assoc, (hω.2.1 k⁻¹ g⁻¹).1, mul_one] at es
  rw [acentral hθ _ (scentral (hω.1 g k))]
  simpa only [mul_assoc] using es

private lemma ts_mul (hθ : IsStarAction θ) (hω : IsTwistedCocycle θ ω) (u v : G →₀ A) :
    twistedStar θ ω (twistedMul θ ω u v) =
      twistedMul θ ω (twistedStar θ ω v) (twistedStar θ ω u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp [twistedMul, twistedStar]
  | add u u' ih ih' => simp only [tm_add_left, ts_add hθ, tm_add_right hθ, ih, ih']
  | single g a =>
    induction v using Finsupp.induction_linear with
    | zero => simp [twistedMul, twistedStar]
    | add v v' ih ih' => simp only [tm_add_right hθ, ts_add hθ, tm_add_left, ih, ih']
    | single k b =>
      simp only [tm_single hθ, ts_single hθ, mul_inv_rev, star_mul, hθ.2.1]
      rw [← hθ.2.2.2.1 g, ← hθ.2.2.2.2.2 (k⁻¹ * g⁻¹) g,
        mul_assoc _ g⁻¹ g, inv_mul_cancel, mul_one, ← hθ.2.2.2.2.2 k⁻¹ g⁻¹]
      congr 1
      simp only [mul_assoc, ← slide (acentral hθ _ (scentral (hω.1 g k))),
        ← slide (scentral (hω.1 k⁻¹ k)), ← coc_star hθ hω]

private lemma ru_mul (hω : IsTwistedCocycle θ ω) (g k : G) (ξ : G → A) :
    regU ω g (regU ω k ξ) = regA θ (ω g k) (regU ω (g * k) ξ) := by
  funext h
  simp only [regU, regA, mul_inv_rev, inv_inv, mul_assoc]
  rw [← mul_assoc k⁻¹ g⁻¹ h]
  rw [← mul_assoc, hω.2.2.2, mul_assoc]

private lemma ru_ra (hθ : IsStarAction θ) (hω : IsTwistedCocycle θ ω)
    (g : G) (a : A) (ξ : G → A) :
    regU ω g (regA θ a ξ) = regA θ (θ g a) (regU ω g ξ) := by
  funext h
  simp only [regU, regA, mul_inv_rev, inv_inv, ← hθ.2.2.2.2.2]
  rw [← mul_assoc, hω.1 h⁻¹ g, mul_assoc]

private lemma rr_add (hθ : IsStarAction θ) (ω : G → G → A) (u v : G →₀ A) (ξ : G → A) :
    regRep θ ω (u + v) ξ = regRep θ ω u ξ + regRep θ ω v ξ := by
  funext h
  unfold regRep
  exact Finsupp.sum_add_index' (fun _ => by simp [az hθ])
    (fun _ _ _ => by rw [hθ.1, add_mul, add_mul])

omit [StarRing A] in
private lemma rr_add_vec (θ : G → A → A) (ω : G → G → A) (u : G →₀ A) (ξ η : G → A) :
    regRep θ ω u (ξ + η) = regRep θ ω u ξ + regRep θ ω u η := by
  funext h
  simp [regRep, Pi.add_apply, mul_add, Finsupp.sum, Finset.sum_add_distrib]

private lemma rr_single (hθ : IsStarAction θ) (ω : G → G → A) (g : G) (a : A) (ξ : G → A)
    (h : G) : regRep θ ω (Finsupp.single g a) ξ h = θ h⁻¹ a * ω h⁻¹ g * ξ (g⁻¹ * h) := by
  exact Finsupp.sum_single_index (by simp [az hθ])

private lemma rr_mul (hθ : IsStarAction θ) (hω : IsTwistedCocycle θ ω)
    (u v : G →₀ A) (ξ : G → A) :
    regRep θ ω (twistedMul θ ω u v) ξ = regRep θ ω u (regRep θ ω v ξ) := by
  induction u using Finsupp.induction_linear with
  | zero =>
    funext h
    simp [twistedMul, regRep, Finsupp.sum]
  | add u u' ih ih' => simp only [tm_add_left, rr_add hθ, ih, ih']
  | single g a =>
    induction v using Finsupp.induction_linear with
    | zero =>
      funext h
      simp [twistedMul, regRep, Finsupp.sum]
    | add v v' ih ih' => simp only [tm_add_right hθ, rr_add hθ, rr_add_vec, ih, ih']
    | single k b =>
      funext h
      simp only [tm_single hθ, rr_single hθ, mul_inv_rev, inv_inv, hθ.2.1,
        hθ.2.2.2.2.2, mul_assoc]
      have e := congrArg (fun x => x * ξ (k⁻¹ * g⁻¹ * h)) (hω.2.2.2 h⁻¹ g k)
      simp only [mul_assoc] at e ⊢
      rw [← e, slide (hω.1 h⁻¹ g) (θ h⁻¹ (θ g b))]

private lemma rr_faithful (hθ : IsStarAction θ) (hω : IsTwistedCocycle θ ω)
    (u : G →₀ A) (hu : ∀ ξ : G → A, regRep θ ω u ξ = 0) : u = 0 := by
  classical
  ext h
  have e := congrFun (hu fun k => if k = 1 then 1 else 0) h
  change (∑ g ∈ u.support, θ h⁻¹ (u g) * ω h⁻¹ g * (if g⁻¹ * h = 1 then 1 else 0)) = 0 at e
  rw [Finset.sum_eq_single h] at e
  · have ez : ω h⁻¹ h * star (ω h⁻¹ h) = 1 := (hω.2.1 _ _).2
    have e' := congrArg (fun x => x * star (ω h⁻¹ h)) e
    simp only [inv_mul_cancel, if_true, mul_one, mul_assoc, ez, zero_mul] at e'
    have ei : θ h (θ h⁻¹ (u h)) = u h := by simpa only [inv_inv] using ai hθ h⁻¹ (u h)
    simpa only [ei, az hθ, Finsupp.zero_apply] using congrArg (θ h) e'
  · intro g _ hg
    simp [inv_mul_eq_one, hg]
  · intro hh
    simp [Finsupp.notMem_support_iff.mp hh, az hθ]

private def pairing (θ : G → A → A) (ω : G → G → A) (g k : G) (a b : A) : A :=
  θ g⁻¹ (star a) * star (ω g⁻¹ g) * θ g⁻¹ b * ω g⁻¹ k

private lemma pair_coeff (hθ : IsStarAction θ) (ω : G → G → A)
    [DecidableEq G] (u v : G →₀ A) (x : G) {T U : Finset G}
    (hu : u.support ⊆ T) (hv : v.support ⊆ U) :
    twistedMul θ ω (twistedStar θ ω u) v x =
      ∑ g ∈ T, ∑ k ∈ U, if g⁻¹ * k = x then pairing θ ω g k (u g) (v k) else 0 := by
  let L : (G →₀ A) →+ (G →₀ A) :=
    ⟨⟨fun w => twistedMul θ ω w v, by simp [twistedMul]⟩, fun w w' => tm_add_left θ ω w w' v⟩
  change (L (∑ g ∈ u.support, Finsupp.single g⁻¹ (θ g⁻¹ (star (u g)) * star (ω g⁻¹ g)))) x = _
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) (Finset.sum_subset hu ?_)
  · change twistedMul θ ω (Finsupp.single g⁻¹ (θ g⁻¹ (star (u g)) * star (ω g⁻¹ g))) v x = _
    unfold twistedMul
    rw [Finsupp.sum_single_index (by simp)]
    simp only [Finsupp.sum, Finsupp.finsetSum_apply]
    change (∑ k ∈ v.support, Finsupp.single (g⁻¹ * k) (pairing θ ω g k (u g) (v k)) x) = _
    simp only [Finsupp.single_apply]
    exact Finset.sum_subset hv fun k _ hk => by simp [pairing, Finsupp.notMem_support_iff.mp hk, az hθ]
  · intro g _ hg
    simp [pairing, Finsupp.notMem_support_iff.mp hg, az hθ]

private lemma expect (hθ : IsStarAction θ) (hω : IsTwistedCocycle θ ω) (u : G →₀ A) :
    condExp (twistedMul θ ω (twistedStar θ ω u) u) =
      u.sum fun g a => θ g⁻¹ (star a * a) := by
  classical
  unfold condExp
  rw [pair_coeff hθ ω u u 1 (subset_refl _) (subset_refl _)]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.sum_eq_single_of_mem g hg]
  · simp only [inv_mul_cancel, if_true, pairing, hθ.2.1, mul_assoc]
    rw [← slide (scentral (hω.1 g⁻¹ g)) (θ g⁻¹ (u g)), (hω.2.1 g⁻¹ g).1, mul_one]
  · intro k _ hk
    simp [inv_mul_eq_one, Ne.symm hk]

omit [Group G] [StarRing A] in
private lemma diag_apply (m : G → A → A) (hz : ∀ g, m g 0 = 0) (u : G →₀ A) (g : G) :
    (u.sum fun k a => Finsupp.single k (m k a)) g = m g (u g) := by
  classical
  simp only [Finsupp.sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single g]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hg
    simp [Finsupp.notMem_support_iff.mp hg, hz]

private lemma mo_apply (θ : G → A → A) (ξ u : G →₀ A) (g : G) :
    multOp θ ξ u g = hsMultiplier θ ξ g * u g :=
  diag_apply _ (fun _ => mul_zero _) u g

omit [StarRing A] in
private lemma fs_apply (θ : G → A → A) (ξ u : G →₀ A) (h g : G) :
    factorSlice θ ξ u h g = u g * θ g (ξ (g⁻¹ * h)) :=
  diag_apply (fun k a => a * θ k (ξ (k⁻¹ * h))) (fun _ => zero_mul _) u g

omit [StarRing A] in
private lemma gm_apply (c : G → A) (u : G →₀ A) (g : G) :
    gaugeMap c u g = u g * c g :=
  diag_apply (fun k a => a * c k) (fun _ => zero_mul _) u g

private lemma slice_pair (hθ : IsStarAction θ) (ω : G → G → A)
    (ξ u : G →₀ A) (hc : ∀ h a, ξ h * a = a * ξ h) (g k h : G) :
    pairing θ ω g k (factorSlice θ ξ u h g) (factorSlice θ ξ u h k) =
      (star (ξ (g⁻¹ * h)) * θ (g⁻¹ * k) (ξ (k⁻¹ * h))) * pairing θ ω g k (u g) (u k) := by
  simp only [fs_apply, pairing, star_mul, hθ.2.1, asc hθ, ← hθ.2.2.2.2.2, mul_assoc]
  simp only [slide (acentral hθ (g⁻¹ * k) (hc (k⁻¹ * h)))]

private lemma hs_reindex [DecidableEq G] (θ : G → A → A) (ξ : G →₀ A) (g k : G)
    (S : Finset G) (hS : ξ.support.image (fun j => g * j) ⊆ S) :
    (∑ h ∈ S, star (ξ (g⁻¹ * h)) * θ (g⁻¹ * k) (ξ (k⁻¹ * h))) =
      hsMultiplier θ ξ (g⁻¹ * k) := by
  rw [← Finset.sum_subset hS]
  · rw [Finset.sum_image (fun _ _ _ _ eq => mul_left_cancel eq)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  · intro h _ hh
    have hz : ξ (g⁻¹ * h) = 0 := Finsupp.notMem_support_iff.mp fun hm =>
      hh (Finset.mem_image.mpr ⟨_, hm, mul_inv_cancel_left g h⟩)
    simp [hz]

private lemma factor (hθ : IsStarAction θ) (ω : G → G → A)
    (ξ u : G →₀ A) (hc : ∀ h a, ξ h * a = a * ξ h) :
    ∃ S : Finset G,
      (∑ h ∈ S, twistedMul θ ω (twistedStar θ ω (factorSlice θ ξ u h)) (factorSlice θ ξ u h)) =
        multOp θ ξ (twistedMul θ ω (twistedStar θ ω u) u) := by
  classical
  let S := u.support.biUnion fun g => ξ.support.image fun j => g * j
  have hs (h : G) : (factorSlice θ ξ u h).support ⊆ u.support := by
    intro g hg
    contrapose! hg
    simp [fs_apply, Finsupp.notMem_support_iff.mp hg]
  refine ⟨S, ?_⟩
  ext x
  rw [Finsupp.finsetSum_apply, mo_apply, pair_coeff hθ ω u u x (subset_refl _) (subset_refl _)]
  simp_rw [pair_coeff hθ ω _ _ x (hs _) (hs _), slice_pair hθ ω ξ u hc]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases e : g⁻¹ * k = x
  · simp only [e, if_true, ← Finset.sum_mul]
    have hS : ξ.support.image (fun j => g * j) ⊆ S :=
      fun _ hh => Finset.mem_biUnion.mpr ⟨g, hg, hh⟩
    rw [← e, hs_reindex θ ξ g k S hS]
  · simp [e]

private def central (z : A) (hz : ∀ a, z * a = a * z) : Subring.center A :=
  ⟨z, Subring.mem_center_iff.mpr fun a => (hz a).symm⟩

private lemma unit_mul {a b : A} (ha : star a * a = 1 ∧ a * star a = 1)
    (hb : star b * b = 1 ∧ b * star b = 1) :
    star (a * b) * (a * b) = 1 ∧ (a * b) * star (a * b) = 1 := by
  constructor <;> simp only [star_mul, mul_assoc]
  · rw [cancel_tail _ _ _ ha.1, hb.1]
  · rw [cancel_tail _ _ _ hb.2, ha.2]

private lemma gauge_coc (hθ : IsStarAction θ) (hω : IsTwistedCocycle θ ω) (c : G → A)
    (hc1 : c 1 = 1) (hc : ∀ g a, c g * a = a * c g)
    (hu : ∀ g, star (c g) * c g = 1 ∧ c g * star (c g) = 1) :
    IsTwistedCocycle θ (coboundaryTwist θ ω c) := by
  let p (g : G) := central (c g) (hc g)
  let r (g : G) := central (star (c g)) (scentral (hc g))
  let q (g k : G) := central (ω g k) (hω.1 g k)
  let t (g : G) (a : Subring.center A) :=
    central (θ g a.val) (acentral hθ g (fun b => (Subring.mem_center_iff.mp a.property b).symm))
  let w (g k : G) := p g * t g (p k) * r (g * k) * q g k
  have t_mul (g : G) (x y : Subring.center A) : t g (x * y) = t g x * t g y :=
    Subtype.ext (hθ.2.1 g x.val y.val)
  have t_one (g : G) : t g 1 = 1 := Subtype.ext (hθ.2.2.1 g)
  have t_comp (g k : G) (x : Subring.center A) : t (g * k) x = t g (t k x) :=
    Subtype.ext (hθ.2.2.2.2.2 g k x.val)
  have rp (g : G) : r g * p g = 1 := Subtype.ext (hu g).1
  have trp (g k : G) : t g (r k) * t g (p k) = 1 := by rw [← t_mul, rp, t_one]
  have cq (g k l : G) : q g k * q (g * k) l = t g (q k l) * q g (k * l) :=
    Subtype.ext (hω.2.2.2 g k l)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g k a
    exact (Subring.mem_center_iff.mp (w g k).property a).symm
  · intro g k
    have e : star (θ g (c k)) * θ g (c k) = 1 ∧
        θ g (c k) * star (θ g (c k)) = 1 := by
      rw [← hθ.2.2.2.1, ← hθ.2.1, ← hθ.2.1, (hu k).1, (hu k).2, hθ.2.2.1]
      exact ⟨rfl, rfl⟩
    exact unit_mul (unit_mul (unit_mul (hu g) e)
      (by simpa only [star_star, and_comm] using hu (g * k))) (hω.2.1 g k)
  · intro g
    simp [coboundaryTwist, hc1, hθ.2.2.2.2.1, hθ.2.2.1, hu,
      (hω.2.2.1 g).1, (hω.2.2.1 g).2]
  · intro g k l
    have e : w g k * w (g * k) l = t g (w k l) * w g (k * l) := by
      dsimp only [w]
      simp only [t_mul, ← t_comp, ← mul_assoc g k l]
      calc
        _ = (r (g * k) * p (g * k)) *
            (p g * t g (p k) * t (g * k) (p l) * r (g * k * l) * (q g k * q (g * k) l)) := by
              ac_rfl
        _ = p g * t g (p k) * t (g * k) (p l) * r (g * k * l) * (t g (q k l) * q g (k * l)) := by
              rw [rp, one_mul, cq]
        _ = (t g (r (k * l)) * t g (p (k * l))) *
            (p g * t g (p k) * t (g * k) (p l) * r (g * k * l) * (t g (q k l) * q g (k * l))) := by
              rw [trp, one_mul]
        _ = _ := by ac_rfl
    exact congrArg Subtype.val e

omit [StarRing A] in
private lemma gm_add (c : G → A) (u v : G →₀ A) :
    gaugeMap c (u + v) = gaugeMap c u + gaugeMap c v := by
  ext g
  simp only [gm_apply, Finsupp.add_apply, add_mul]

omit [StarRing A] in
private lemma gm_single (c : G → A) (g : G) (a : A) :
    gaugeMap c (Finsupp.single g a) = Finsupp.single g (a * c g) :=
  Finsupp.sum_single_index (by simp)

private lemma gm_mul (hθ : IsStarAction θ) (ω : G → G → A) (c : G → A)
    (hc : ∀ g a, c g * a = a * c g)
    (hu : ∀ g, star (c g) * c g = 1 ∧ c g * star (c g) = 1) (u v : G →₀ A) :
    gaugeMap c (twistedMul θ (coboundaryTwist θ ω c) u v) =
      twistedMul θ ω (gaugeMap c u) (gaugeMap c v) := by
  induction u using Finsupp.induction_linear with
  | zero => simp [gaugeMap, twistedMul]
  | add u u' ih ih' => simp only [tm_add_left, gm_add, ih, ih']
  | single g a =>
    induction v using Finsupp.induction_linear with
    | zero => simp [gaugeMap, twistedMul]
    | add v v' ih ih' => simp only [tm_add_right hθ, gm_add, ih, ih']
    | single k b =>
      simp only [tm_single hθ, gm_single, coboundaryTwist, hθ.2.1, mul_assoc]
      rw [← hc (g * k) (ω g k), cancel_tail _ _ _ (hu (g * k)).1, ← slide (hc g) (θ g b)]

private lemma gm_star (hθ : IsStarAction θ) (hω : IsTwistedCocycle θ ω) (c : G → A)
    (hc1 : c 1 = 1) (hc : ∀ g a, c g * a = a * c g)
    (hu : ∀ g, star (c g) * c g = 1 ∧ c g * star (c g) = 1) (u : G →₀ A) :
    gaugeMap c (twistedStar θ (coboundaryTwist θ ω c) u) =
      twistedStar θ ω (gaugeMap c u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp [gaugeMap, twistedStar]
  | add u u' ih ih' => simp only [ts_add hθ, gm_add, ih, ih']
  | single g a =>
    simp only [ts_single hθ, gm_single, coboundaryTwist, inv_mul_cancel, hc1,
      star_one, mul_one, star_mul, ← hθ.2.2.2.1, hθ.2.1, mul_assoc, (hu g⁻¹).1]
    rw [scentral (hω.1 g⁻¹ g) (θ g⁻¹ (star (c g))),
      slide (acentral hθ g⁻¹ (scentral (hc g)))]

end General

private def trivialAction : V4 → ℂ → ℂ := fun _ z => z

private noncomputable def uniform : V4 →₀ ℂ :=
  Finsupp.single V4.e (1 / 2) + Finsupp.single V4.a (1 / 2) +
    Finsupp.single V4.b (1 / 2) + Finsupp.single V4.c (1 / 2)

private lemma trivial_star : IsStarAction trivialAction := by
  simp [IsStarAction, trivialAction]

private lemma concrete_coc : IsTwistedCocycle trivialAction omegaV4 := by
  refine ⟨fun _ _ _ => mul_comm _ _, ?_, ?_, ?_⟩
  · intro g k
    cases g <;> cases k <;> norm_num [omegaV4, Complex.star_def]
  · intro g
    change omegaV4 V4.e g = 1 ∧ omegaV4 g V4.e = 1
    cases g <;> constructor <;> rfl
  · intro g k l
    change omegaV4 g k * omegaV4 (V4.mul g k) l = omegaV4 k l * omegaV4 g (V4.mul k l)
    cases g <;> cases k <;> cases l <;> norm_num [V4.mul, omegaV4]

private lemma concrete_noncomm :
    twistedMul trivialAction omegaV4 (Finsupp.single V4.b (1 : ℂ)) (Finsupp.single V4.a 1) ≠
      twistedMul trivialAction omegaV4 (Finsupp.single V4.a 1) (Finsupp.single V4.b 1) := by
  rw [tm_single trivial_star, tm_single trivial_star]
  intro eq
  have e := congrArg (fun f : V4 →₀ ℂ => f V4.c) eq
  have ba : V4.b * V4.a = V4.c := rfl
  have ab : V4.a * V4.b = V4.c := rfl
  simp only [ba, ab, trivialAction, one_mul, omegaV4, Finsupp.single_eq_same] at e
  exact (neg_ne_self.mpr one_ne_zero) e

private lemma uniform_apply (g : V4) : uniform g = 1 / 2 := by
  cases g <;> simp [uniform]

private lemma uniform_hs (g : V4) : hsMultiplier trivialAction uniform g = 1 := by
  let T : Finset V4 := {V4.e, V4.a, V4.b, V4.c}
  have eq : uniform.support = T := by
    ext k
    rw [Finsupp.mem_support_iff, uniform_apply]
    cases k <;> simp [T]
  simp only [hsMultiplier, Finsupp.sum, eq, uniform_apply, trivialAction, Finset.sum_const]
  have cardT : T.card = 4 := by decide
  norm_num [cardT, Complex.star_def, map_div₀]


end OMA.S_mo_255428.Proof

open OMA.S_mo_255428 OMA.S_mo_255428.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_255428.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G A _ _ _ θ ω hθ hω
    exact ⟨tm_assoc hθ hω, tm_unit hθ hω, ts_inv hθ hω, ts_mul hθ hω,
      tm_single hθ ω, expect hθ hω⟩
  · intro G A _ _ _ θ ω hθ hω
    exact ⟨ru_mul hω, ru_ra hθ hω, rr_mul hθ hω, rr_faithful hθ hω⟩
  · intro G A _ _ _ θ ω hθ hω
    constructor
    · intro ξ f hc
      refine ⟨?_, factor hθ ω ξ f hc⟩
      unfold multOp twistedOne
      rw [Finsupp.sum_single_index (by simp), mul_one]
    · intro c hc1 hc hu
      refine ⟨gauge_coc hθ hω c hc1 hc hu, gm_mul hθ ω c hc hu,
        gm_star hθ hω c hc1 hc hu, ?_, ?_⟩
      · intro f
        rw [condExp, gm_apply, hc1, mul_one]
        rfl
      · intro f
        ext g
        simp only [gm_apply, mul_assoc, (hu g).2, mul_one]
  · refine ⟨trivial_star, concrete_coc, concrete_noncomm, uniform_hs, ?_⟩
    change ∀ f : V4 →₀ ℂ, multOp trivialAction uniform f = f
    intro f
    ext g
    rw [mo_apply, uniform_hs, one_mul]
