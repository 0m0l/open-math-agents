import OMAReductions.R_mo_496296_R1
import Mathlib

-- mo-496296.R1.H2: projection of the merged statement proof proofs/mo-496296.lean (landed by site claim c202612180430032536223755),
-- reused verbatim below and specialised to H2 of the reduction by @bigdegenenergy (PR #301448).

noncomputable section

namespace Degrees
open OMA.S_mo_496296 MvPolynomial Module LieAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]

abbrev Poly (V : Type) [AddCommGroup V] [Module ℂ V] :=
  MvPolynomial (Free.ChooseBasisIndex ℂ V) ℂ

abbrev atPt (x : L) : Poly L →ₐ[ℂ] ℂ :=
  aeval ((Free.chooseBasis ℂ L).repr x)

lemma invariant_iff {p : Poly L} {d : ℕ} :
    p ∈ invariantsDeg L d ↔ p.IsHomogeneous d ∧ ∀ x y, adDeriv L x y p = 0 := by
  simp only [invariantsDeg, Submodule.mem_inf, mem_homogeneousSubmodule,
    Submodule.mem_iInf, LinearMap.mem_ker]

def Detected (x : L) (d : ℕ) : Prop :=
  0 < d ∧ ∃ p ∈ invariantsDeg L d, atPt x p ≠ 0

lemma least_detected (x : L) (h : ∃ n, Detected x n) :
    ∃ e, IsFundamentalDegree L e ∧ Detected x e := by
  classical
  obtain ⟨he, p, hp, hne⟩ := Nat.find_spec h
  refine ⟨Nat.find h, ⟨he, fun hle => hne ?_⟩, Nat.find_spec h⟩
  have hz : decomposable L (Nat.find h) ≤ LinearMap.ker (atPt x).toLinearMap := by
    refine iSup_le fun a => iSup_le fun b => iSup_le fun hab =>
      Submodule.mul_le.mpr fun u hu v _ => ?_
    have hau : atPt x u = 0 := by
      by_contra hn
      exact Nat.find_min h (show a < Nat.find h by omega) ⟨hab.1, u, hu, hn⟩
    change atPt x (u * v) = 0
    rw [map_mul, hau, zero_mul]
  exact hz (hle hp)

variable [FiniteDimensional ℂ L]

lemma deriv_eq (x y : L) (p : Poly L) :
    adDeriv L x y p = ∑ i, (Free.chooseBasis ℂ L).repr ⁅x,y⁆ i *
      atPt y (pderiv i p) := by
  unfold adDeriv
  rw [Finsupp.sum_fintype _ _ (by simp), LinearMap.sum_apply]
  rfl

lemma deriv_C (x y : L) (c : ℂ) : adDeriv L x y (C c) = 0 := by
  simp [deriv_eq]

lemma deriv_X (x y : L) (i : Free.ChooseBasisIndex ℂ L) :
    adDeriv L x y (X i) = (Free.chooseBasis ℂ L).repr ⁅x,y⁆ i := by
  classical
  rw [deriv_eq, Finset.sum_eq_single i]
  · simp [pderiv_X]
  · intro j _ hji
    simp [pderiv_X, Pi.single_eq_of_ne (Ne.symm hji)]
  · simp

lemma deriv_mul (x y : L) (p q : Poly L) :
    adDeriv L x y (p * q) =
    adDeriv L x y p * atPt y q + atPt y p * adDeriv L x y q := by
  simp only [deriv_eq, pderiv_mul, map_add, map_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def linearPoly (f : Dual ℂ L) : Poly L :=
  ∑ i, C (f (Free.chooseBasis ℂ L i)) * X i

lemma linear_hom (f : Dual ℂ L) : (linearPoly f).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

lemma linear_val (f : Dual ℂ L) (y : L) : atPt y (linearPoly f) = f y := by
  conv_rhs => rw [← (Free.chooseBasis ℂ L).sum_repr y, map_sum]
  simp [linearPoly, atPt, mul_comm]

lemma linear_deriv (f : Dual ℂ L) (x y : L) :
    adDeriv L x y (linearPoly f) = f ⁅x,y⁆ := by
  conv_rhs => rw [← (Free.chooseBasis ℂ L).sum_repr ⁅x,y⁆, map_sum]
  simp [linearPoly, deriv_mul, deriv_X, deriv_C, atPt, mul_comm]

lemma vanishes_of_scaling {d : ℕ} {x y : L} {p : Poly L} (hp : p ∈ invariantsDeg L d)
    (hd : 0 < d) (hxy : ⁅x,y⁆ = y) : atPt y p = 0 := by
  obtain ⟨hh, hi⟩ := invariant_iff.mp hp
  have h := hi x y
  rw [deriv_eq, hxy] at h
  have he := congrArg (atPt y) hh.sum_X_mul_pderiv
  simp only [map_sum, map_mul, atPt, aeval_X, map_natCast, nsmul_eq_mul] at he
  exact (mul_eq_zero.mp (he.symm.trans h)).resolve_left (by exact_mod_cast hd.ne')

end Degrees
end

namespace Degrees
open Module LinearMap Algebra

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

lemma nil_of_trace (a : End ℂ V) (h : ∀ n : ℕ, trace ℂ V (a ^ (n+1)) = 0) :
    IsNilpotent a := by
  let S := ℂ[a]
  let x : S := ⟨a, self_mem_adjoin_singleton ℂ a⟩
  have : IsArtinianRing S := IsArtinianRing.of_finite ℂ S
  obtain ⟨n, hn⟩ := IsArtinian.range_smul_pow_stabilizes S x
  have hm := (hn (n+1) (by omega)).symm.trans (hn ((n+1)+(n+1)) (by omega))
  have ht : x ^ (n+1) ∈ (x ^ (n+1) • (LinearMap.id : S →ₗ[S] S)).range :=
    ⟨1, by simp⟩
  rw [hm] at ht
  obtain ⟨b,hb⟩ := ht
  change x ^ ((n+1)+(n+1)) * b = x ^ (n+1) at hb
  rw [pow_add, mul_assoc] at hb
  have hi : IsIdempotentElem (a ^ (n+1) * (b : End ℂ V)) := by
    have hi' : IsIdempotentElem (x ^ (n+1) * b) := by
      unfold IsIdempotentElem
      rw [← mul_assoc, mul_comm _ (x ^ (n+1)), hb]
    exact hi'.map S.val
  have hz : ∀ c : ℂ[a], trace ℂ V (a ^ (n+1) * (c : End ℂ V)) = 0 := by
    intro c
    induction c using Algebra.adjoin_singleton_induction ℂ a with
    | f p =>
      change trace ℂ V (a ^ (n+1) * Polynomial.aeval a p) = 0
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, add_zero]
      | monomial m r =>
        rw [Polynomial.aeval_monomial, ← Algebra.smul_def, mul_smul_comm, ← pow_add,
          map_smul, show n + 1 + m = n + m + 1 by omega, h, smul_zero]
  have hzero : a ^ (n+1) * (b : End ℂ V) = 0 := hi.eq_zero_of_trace_eq_zero (hz b)
  have hz' : x ^ (n+1) * b = 0 := Subtype.ext hzero
  rw [hz', mul_zero] at hb
  exact ⟨n+1, congrArg S.val hb.symm⟩

end Degrees

noncomputable section
namespace Degrees
open OMA.S_mo_496296 MvPolynomial Module LieAlgebra LinearMap

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

def Represents (n : ℕ) (F : L → End ℂ L) : Prop :=
  ∀ l : Dual ℂ (End ℂ L), ∃ p : Poly L, p.IsHomogeneous n ∧
    (∀ y, atPt y p = l (F y)) ∧
    ∀ x y, adDeriv L x y p = l ⁅ad ℂ L x, F y⁆

set_option maxHeartbeats 600000 in
lemma represents_pow (n : ℕ) : Represents n (fun y : L => ad ℂ L y ^ n) := by
  induction n with
  | zero =>
    intro l
    refine ⟨C (l 1), isHomogeneous_C _ _, ?_, ?_⟩
    · simp [atPt]
    · simp [deriv_C, Ring.lie_def]
  | succ n ih =>
    intro l
    let b := Free.chooseBasis ℂ L
    let f (i : Free.ChooseBasisIndex ℂ L) : Dual ℂ (End ℂ L) :=
      l.comp (LinearMap.mulRight ℂ (ad ℂ L (b i)))
    choose p hp hv hd using fun i => ih (f i)
    have he (u : End ℂ L) (z : L) :
        ∑ i, f i u * b.repr z i = l (u * ad ℂ L z) := by
      conv_rhs => rw [← b.sum_repr z, map_sum, Finset.mul_sum, map_sum]
      simp [f, mul_comm]
    refine ⟨∑ i, p i * X i, IsHomogeneous.sum _ _ _ fun i _ =>
      (hp i).mul (isHomogeneous_X _ _), ?_, ?_⟩
    · intro y
      simp only [map_sum, map_mul, hv, pow_succ]
      simp only [atPt, aeval_X]
      exact he (ad ℂ L y ^ n) y
    · intro x y
      simp only [map_sum, deriv_mul, hd, deriv_X, hv, Finset.sum_add_distrib]
      simp only [atPt, aeval_X]
      change (∑ i, f i ⁅ad ℂ L x, ad ℂ L y ^ n⁆ * b.repr y i) +
        (∑ i, f i (ad ℂ L y ^ n) * b.repr ⁅x,y⁆ i) = _
      let : LieRing (End ℂ L) := LieRing.ofAssociativeRing
      rw [he, he, ← map_add, LieHom.map_lie, pow_succ]
      simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
      congr 1
      abel

lemma trace_poly (n : ℕ) :
    ∃ p ∈ invariantsDeg L n, ∀ y, atPt y p = trace ℂ L (ad ℂ L y ^ n) := by
  obtain ⟨p, hp, hv, hd⟩ := represents_pow n (trace ℂ L)
  refine ⟨p, invariant_iff.mpr ⟨hp, fun x y => ?_⟩, hv⟩
  rw [hd, Ring.lie_def, map_sub, trace_mul_comm, sub_self]

lemma nil_of_undetected {x : L} (h : ¬ ∃ d, Detected x d) : IsNilpotent (ad ℂ L x) := by
  apply nil_of_trace
  intro n
  obtain ⟨p,hp,hv⟩ := trace_poly (L := L) (n+1)
  rw [← hv]
  exact by_contra fun hn => h ⟨n+1, Nat.succ_pos _, p, hp, hn⟩

end Degrees
end

namespace Degrees
open Module LieAlgebra LinearMap

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [HasCentralRadical ℂ L]

lemma central_of_orthogonal {z : L} (hz : ∀ y, killingForm ℂ L y z = 0) (x : L) :
    ⁅x,z⁆ = 0 := by
  have hm : z ∈ LieIdeal.killingCompl ℂ L ⊤ :=
    (LieIdeal.mem_killingCompl _ _ _).mpr fun y _ => hz y
  have hr := killingCompl_top_le_radical ℂ L hm
  rw [radical_eq_center] at hr
  exact (LieModule.mem_maxTrivSubmodule ℂ L L z).mp hr x

lemma exists_dual_operator (f : Dual ℂ L) :
    ∃ D : End ℂ L, ∀ x y, killingForm ℂ L (D x) y = f ⁅x,y⁆ := by
  let B := killingForm ℂ L
  let T : L →ₗ[ℂ] Dual ℂ L :=
    { toFun := fun x => f.comp (ad ℂ L x)
      map_add' := by intros; simp [LinearMap.comp_add]
      map_smul' := by intros; ext; simp }
  have h : ∀ x, T x ∈ B.range := by
    intro x
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := B.range),
      Submodule.mem_dualAnnihilator]
    intro z hz
    have ho : ∀ y, B y z = 0 := fun y =>
      (Submodule.mem_dualCoannihilator z).mp hz _ ⟨y,rfl⟩
    change f ⁅x,z⁆ = 0
    rw [central_of_orthogonal ho x, map_zero]
  obtain ⟨g,hg⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  refine ⟨g.comp (T.codRestrict _ h), fun x y => ?_⟩
  exact LinearMap.congr_fun (congrArg Subtype.val (LinearMap.congr_fun hg
    (T.codRestrict B.range h x))) y

lemma operator_lie (f : Dual ℂ L) (D : End ℂ L)
    (h : ∀ x y, killingForm ℂ L (D x) y = f ⁅x,y⁆) (x y : L) :
    ad ℂ L y * (D * ad ℂ L x - ad ℂ L x * D - ad ℂ L (D x)) = 0 := by
  ext z
  change ⁅y, D ⁅x,z⁆ - ⁅x,D z⁆ - ⁅D x,z⁆⁆ = 0
  apply central_of_orthogonal
  intro w
  rw [LieModule.traceForm_comm, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    LieModule.traceForm_apply_lie_apply' ℂ L L x, LieModule.traceForm_apply_lie_apply]
  change killingForm ℂ L (D ⁅x,z⁆) w - -killingForm ℂ L (D z) ⁅x,w⁆ -
    killingForm ℂ L (D x) ⁅z,w⁆ = 0
  rw [h, h, h, lie_lie, map_sub]
  abel

lemma operator_trace (f : Dual ℂ L) (D : End ℂ L)
    (h : ∀ x y, killingForm ℂ L (D x) y = f ⁅x,y⁆) (x y : L) :
    trace ℂ L (D * ad ℂ L ⁅x,y⁆) = f ⁅x,y⁆ := by
  have e := operator_lie f D h x y
  rw [mul_sub, sub_eq_zero] at e
  rw [← h, killingForm_apply_apply]
  change _ = trace ℂ L (ad ℂ L (D x) * ad ℂ L y)
  let : LieRing (End ℂ L) := LieRing.ofAssociativeRing
  rw [trace_mul_comm ℂ (ad ℂ L (D x)), ← e, LieHom.map_lie, Ring.lie_def,
    mul_sub, mul_sub, map_sub, map_sub, ← mul_assoc, trace_mul_cycle, mul_assoc,
    trace_mul_comm ℂ D (ad ℂ L y * ad ℂ L x), mul_assoc]

end Degrees

namespace Degrees
open Module LieAlgebra LinearMap

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

omit [FiniteDimensional ℂ L] in
lemma nil_mul_of_relation (A D : End ℂ L) (hn : IsNilpotent A)
    (h : A * (D * A) = A * (A * D)) : IsNilpotent (A * D) := by
  have e (m : ℕ) : A * D * A ^ m = A ^ (m+1) * D := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ A m, ← mul_assoc, ih, pow_succ A (m+1), pow_succ A m]
      simp only [mul_assoc]
      rw [h]
  obtain ⟨n, hn⟩ := hn
  have he (m : ℕ) : (A * D) ^ m = A ^ m * D ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ih, ← mul_assoc, e, pow_succ' D, mul_assoc]
  exact ⟨n, by rw [he, hn, zero_mul]⟩

variable [HasCentralRadical ℂ L]

lemma nil_scaling (x : L) (hn : IsNilpotent (ad ℂ L x))
    (hl : ∀ f : Dual ℂ L, (∀ u v : L, f ⁅u,v⁆ = 0) → f x = 0) :
    ∃ y : L, ⁅y,x⁆ = x := by
  suffices x ∈ (ad ℂ L x).range by
    obtain ⟨y,hy⟩ := this
    exact ⟨-y, by rw [neg_lie, lie_skew]; exact hy⟩
  by_contra hx
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem hx
  obtain ⟨D,hd⟩ := exists_dual_operator f
  have hc (z : L) : ⁅z,D x⁆ = 0 := by
    apply central_of_orthogonal
    intro y
    rw [LieModule.traceForm_comm]
    exact (hd x y).trans (hk ⟨y,rfl⟩)
  have he : ad ℂ L (D x) = 0 := by
    ext z
    rw [ad_apply, ← lie_skew, hc, neg_zero]
    rfl
  have ht := operator_lie f D hd x x
  rw [he, sub_zero, mul_sub, sub_eq_zero] at ht
  have hz := (isNilpotent_trace_of_isNilpotent (nil_mul_of_relation _ D hn ht)).eq_zero
  rw [trace_mul_comm] at hz
  let : LieRing (End ℂ L) := LieRing.ofAssociativeRing
  let g : Dual ℂ L := (trace ℂ L).comp ((LinearMap.mulLeft ℂ D).comp (ad ℂ L).toLinearMap)
  have hfg := hl (f-g) fun u v => sub_eq_zero.mpr (operator_trace f D hd u v).symm
  exact hf ((sub_eq_zero.mp hfg).trans hz)

end Degrees

noncomputable section
namespace Degrees
open OMA.S_mo_496296 MvPolynomial Module LieAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  (K : LieSubalgebra ℂ L)

def restriction : Poly L →ₐ[ℂ] Poly K :=
  aeval fun i => linearPoly (((Free.chooseBasis ℂ L).coord i).comp K.incl.toLinearMap)

lemma restrict_value (p : Poly L) (y : K) :
    atPt y (restriction K p) = atPt (y : L) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [atPt, restriction]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    rw [restriction, aeval_X, linear_val]
    rw [atPt, aeval_X]
    rfl

lemma restrict_deriv (p : Poly L) (x y : K) :
    adDeriv K x y (restriction K p) = adDeriv L x y p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [restriction, deriv_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, deriv_mul, deriv_mul, hp, restrict_value, restrict_value]
    simp only [restriction, aeval_X, linear_deriv, deriv_X]
    rfl

lemma restrict_invariant {n : ℕ} {p : Poly L} (hp : p ∈ invariantsDeg L n) :
    restriction K p ∈ invariantsDeg K n := by
  obtain ⟨hh, hi⟩ := invariant_iff.mp hp
  refine invariant_iff.mpr ⟨?_, fun x y => (restrict_deriv K p x y).trans (hi x y)⟩
  simpa only [one_mul, restriction] using hh.aeval
    (fun i => linearPoly (((Free.chooseBasis ℂ L).coord i).comp K.incl.toLinearMap))
    (fun _ => linear_hom _)

lemma restrict_detected {x : K} {d : ℕ} (h : Detected (x : L) d) : Detected x d := by
  obtain ⟨hd,p,hp,hv⟩ := h
  exact ⟨hd, restriction K p, restrict_invariant K hp, by rwa [restrict_value]⟩

omit [FiniteDimensional ℂ L] in
lemma restrict_nil {x : K} (h : IsNilpotent (ad ℂ L (x : L))) :
    IsNilpotent (ad ℂ K x) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, LinearMap.ext fun y => Subtype.ext ?_⟩
  have he (m : ℕ) : ((ad ℂ K x ^ m) y : L) = (ad ℂ L (x : L) ^ m) (y : L) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, ad_apply, ad_apply,
        K.coe_bracket, ih]
  rw [he, hn]
  rfl

end Degrees
end

namespace Degrees
open OMA.S_mo_496296 MvPolynomial Module LieAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

def Axis (L : Type) [LieRing L] [LieAlgebra ℂ L] (d : ℕ) : Prop :=
  ∃ x : L, Detected x d ∧ ∀ n, Detected x n → d ∣ n

lemma detected_somewhere {d : ℕ} (h : IsFundamentalDegree L d) :
    ∃ x : L, Detected x d := by
  by_contra hn
  apply h.2
  intro p hp
  have hz : p = 0 := by
    apply (invariant_iff.mp hp).1.eq_zero_of_forall_eval_eq_zero
    intro r
    obtain ⟨x,rfl⟩ := (Free.chooseBasis ℂ L).equivFun.surjective r
    have he : atPt x p = 0 := by
      by_contra hne
      exact hn ⟨x,h.1,p,hp,hne⟩
    simpa only [atPt, aeval_eq_eval, Basis.equivFun_apply] using he
  rw [hz]
  exact Submodule.zero_mem _

lemma linear_vanish {x : L} (h : ¬ Detected x 1) (f : Dual ℂ L)
    (hf : ∀ u v : L, f ⁅u,v⁆ = 0) : f x = 0 := by
  by_contra hn
  apply h
  refine ⟨one_pos, linearPoly f, invariant_iff.mpr ⟨linear_hom _, fun u v => ?_⟩, ?_⟩
  · rw [linear_deriv, hf]
  · rwa [linear_val]

lemma nonnil_of_detected [HasCentralRadical ℂ L] {x : L} {d : ℕ}
    (h : Detected x d) (h1 : ¬ Detected x 1) : ¬ IsNilpotent (ad ℂ L x) := by
  intro hn
  obtain ⟨y, hy⟩ := nil_scaling x hn (linear_vanish h1)
  obtain ⟨hd,p,hp,hv⟩ := h
  exact hv (vanishes_of_scaling hp hd hy)

lemma of_axis (K : LieSubalgebra ℂ L) [HasCentralRadical ℂ K]
    {d : ℕ} (hd : 1 < d) (h : Axis K d) :
    ∃ e, IsFundamentalDegree L e ∧ d ∣ e := by
  obtain ⟨x,hx,hdiv⟩ := h
  have h1 : ¬ Detected x 1 := fun ht => hd.not_ge (Nat.le_of_dvd one_pos (hdiv 1 ht))
  have he : ∃ n, Detected (x : L) n := by
    by_contra hn
    exact nonnil_of_detected hx h1 (restrict_nil K (nil_of_undetected hn))
  obtain ⟨e, he, hv⟩ := least_detected _ he
  exact ⟨e, he, hdiv e (restrict_detected K hv)⟩

lemma exists_fundamental [HasCentralRadical ℂ L] {x : L} (hx : x ≠ 0) :
    ∃ e, IsFundamentalDegree L e := by
  by_cases he : ∃ n, Detected x n
  · exact (least_detected x he).imp fun _ h => h.1
  obtain ⟨y, hy⟩ := nil_scaling x (nil_of_undetected he)
    (linear_vanish fun h => he ⟨1,h⟩)
  have hd : ∃ n, Detected y n := by
    by_contra hn
    obtain ⟨n, hn⟩ := nil_of_undetected hn
    have h : (ad ℂ L y ^ n) x = x :=
      (End.pow_apply _ _ _).trans (Function.iterate_fixed (f := ad ℂ L y) hy n)
    rw [hn] at h
    exact hx h.symm
  exact (least_detected y hd).imp fun _ h => h.1

lemma of_one [HasCentralRadical ℂ L] (K : LieSubalgebra ℂ L) (h : IsFundamentalDegree K 1) :
    ∃ e, IsFundamentalDegree L e ∧ 1 ∣ e := by
  obtain ⟨x,hd,p,hp,hv⟩ := detected_somewhere h
  have hx : (x : L) ≠ 0 := by
    intro he
    have hx : x = 0 := Subtype.ext he
    exact hv (vanishes_of_scaling (x := 0) hp hd (by rw [hx, zero_lie]))
  obtain ⟨e,he⟩ := exists_fundamental hx
  exact ⟨e,he,one_dvd _⟩

end Degrees

namespace Degrees
open OMA.S_mo_496296 Module LieAlgebra MvPolynomial

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

lemma nonabelian_of_degree {d : ℕ} (hd : 1 < d) (h : IsFundamentalDegree L d) :
    ¬ ∀ x y : L, ⁅x,y⁆ = 0 := by
  intro ha
  have he (n : ℕ) : invariantsDeg L n =
      homogeneousSubmodule (Free.ChooseBasisIndex ℂ L) ℂ n := by
    ext p
    rw [invariant_iff, mem_homogeneousSubmodule]
    simp [deriv_eq, ha]
  apply h.2
  have hlo : invariantsDeg L (d-1) * invariantsDeg L 1 ≤ decomposable L d :=
    le_iSup_of_le (d-1) (le_iSup_of_le 1 (le_iSup_of_le (by omega :
      0 < d-1 ∧ 0 < 1 ∧ d-1+1 = d) le_rfl))
  rw [he, he 1, ← homogeneousSubmodule_one_pow ℂ (d-1), ← pow_succ,
    Nat.sub_add_cancel (by omega : 1 ≤ d), homogeneousSubmodule_one_pow] at hlo
  rwa [he]

lemma linear_lie_sum (x y z t : L) {p : Poly L} (hp : p ∈ invariantsDeg L 1) :
    atPt (⁅x,y⁆ + ⁅z,t⁆) p = 0 := by
  obtain ⟨hh, hi⟩ := invariant_iff.mp hp
  suffices atPt (⁅x,y⁆ + ⁅z,t⁆) p = adDeriv L x y p + adDeriv L z t p by
    rw [this, hi, hi, add_zero]
  have hs : p ∈ Submodule.span ℂ (Set.range X) := by
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hh
  clear hi hh hp
  induction hs using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i,rfl⟩ := hq
    simp [deriv_X, atPt]
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, hp, hq, map_add, map_add]; abel
  | smul a q _ hq => rw [map_smul, hq, smul_add, map_smul, map_smul]

lemma killing_zero_on_sum (h : ¬ IsFundamentalDegree L 2) (x y z t : L) :
    killingForm ℂ L (⁅x,y⁆ + ⁅z,t⁆) (⁅x,y⁆ + ⁅z,t⁆) = 0 := by
  let u := ⁅x,y⁆ + ⁅z,t⁆
  have hl : invariantsDeg L 2 ≤ decomposable L 2 := by
    by_contra hn
    exact h ⟨by decide, hn⟩
  have hz : decomposable L 2 ≤ LinearMap.ker (atPt u).toLinearMap := by
    refine iSup_le fun a => iSup_le fun b => iSup_le fun hab =>
      Submodule.mul_le.mpr fun p hp q _ => ?_
    have ha : a = 1 := by omega
    subst a
    change atPt (⁅x,y⁆ + ⁅z,t⁆) (p * q) = 0
    rw [map_mul, linear_lie_sum x y z t hp, zero_mul]
  obtain ⟨p,hp,hv⟩ := trace_poly (L := L) 2
  have he : atPt u p = 0 := hz (hl hp)
  rw [hv, pow_two] at he
  exact he

lemma killing_zero_on_lie (h : ¬ IsFundamentalDegree L 2) (x y z t : L) :
    killingForm ℂ L ⁅x,y⁆ ⁅z,t⁆ = 0 := by
  have h0 (u v : L) : killingForm ℂ L ⁅u,v⁆ ⁅u,v⁆ = 0 := by
    simpa using killing_zero_on_sum h u v 0 0
  have e := killing_zero_on_sum h x y z t
  rw [map_add (killingForm ℂ L), LinearMap.add_apply, map_add, map_add, h0, h0, zero_add, add_zero,
    LieModule.traceForm_comm ℂ L L ⁅z,t⁆, ← two_mul] at e
  exact (mul_eq_zero.mp e).resolve_left two_ne_zero

lemma abelian_of_not_two [HasCentralRadical ℂ L] (h : ¬ IsFundamentalDegree L 2)
    (x y : L) : ⁅x,y⁆ = 0 := by
  have hc (z t : L) : ⁅t,⁅z,⁅x,y⁆⁆⁆ = 0 := by
    apply central_of_orthogonal
    intro w
    rw [← LieModule.traceForm_apply_lie_apply]
    exact killing_zero_on_lie h w z x y
  have hn : IsNilpotent (ad ℂ L ⁅x,y⁆) := by
    refine ⟨2, LinearMap.ext fun z => ?_⟩
    rw [pow_two, End.mul_apply, ad_apply, ad_apply, ← lie_skew ⁅x,y⁆ z, lie_neg, hc, neg_zero]
    rfl
  obtain ⟨t,ht⟩ := nil_scaling ⁅x,y⁆ hn (fun _ hf => hf x y)
  have he := hc t t
  rwa [ht, ht] at he

lemma of_two [HasCentralRadical ℂ L] (K : LieSubalgebra ℂ L) (h : IsFundamentalDegree K 2) :
    ∃ e, IsFundamentalDegree L e ∧ 2 ∣ e := by
  refine ⟨2, ?_, dvd_refl _⟩
  by_contra hn
  exact nonabelian_of_degree (by decide) h fun x y =>
    Subtype.ext (abelian_of_not_two hn x y)

end Degrees

namespace Degrees
open MvPolynomial Module
variable {σ ι : Type} [Finite σ]

lemma extend_point (S : Subalgebra ℂ (MvPolynomial σ ℂ))
    (h : Algebra.IsIntegral S (MvPolynomial σ ℂ)) (φ : S →ₐ[ℂ] ℂ) :
    ∃ y : σ → ℂ, ∀ u : S, aeval y u.val = φ u := by
  have hs : Function.Surjective φ := fun c => ⟨algebraMap ℂ S c, φ.commutes c⟩
  have : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hs
  obtain ⟨Q,hQ,he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := MvPolynomial σ ℂ) (RingHom.ker φ) (by
      intro u hu
      have hu' : u.val = 0 := hu
      have : u = 0 := Subtype.ext hu'
      rw [this]
      exact Ideal.zero_mem _)
  have hn : (zeroLocus ℂ Q).Nonempty := by
    by_contra hem
    have hz := vanishingIdeal_zeroLocus_eq_radical (K := ℂ) Q
    rw [Set.not_nonempty_iff_eq_empty.mp hem, vanishingIdeal_empty] at hz
    exact hQ.ne_top (Ideal.radical_eq_top.mp hz.symm)
  obtain ⟨y,hy⟩ := hn
  refine ⟨y,fun u => ?_⟩
  have hv : u - algebraMap ℂ S (φ u) ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, φ.commutes, Algebra.algebraMap_self_apply, sub_self]
  rw [← he] at hv
  have hz := mem_zeroLocus_iff.mp hy _ (Ideal.mem_comap.mp hv)
  change aeval y (u.val - algebraMap ℂ (MvPolynomial σ ℂ) (φ u)) = 0 at hz
  rw [map_sub, AlgHom.commutes] at hz
  exact sub_eq_zero.mp hz

lemma surj_of_integral (q : ι → MvPolynomial σ ℂ) (hi : AlgebraicIndependent ℂ q)
    (hf : Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range q)) (MvPolynomial σ ℂ))
    (r : ι → ℂ) : ∃ y : σ → ℂ, ∀ i, aeval y (q i) = r i := by
  obtain ⟨y,hy⟩ := extend_point _ hf ((aeval r).comp hi.repr)
  refine ⟨y,fun i => ?_⟩
  have he := hy (hi.aevalEquiv (X i))
  change aeval y (aeval q (X i)) = aeval r (hi.aevalEquiv.symm (hi.aevalEquiv (X i))) at he
  rwa [AlgEquiv.symm_apply_apply, aeval_X, aeval_X] at he

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

lemma surj_of_slice (q : ι → Poly L) (ρ : Poly L →ₐ[ℂ] MvPolynomial σ ℂ)
    (hi : AlgebraicIndependent ℂ (ρ ∘ q))
    (hf : Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range (ρ ∘ q))) (MvPolynomial σ ℂ))
    (r : ι → ℂ) : ∃ x : L, ∀ i, atPt x (q i) = r i := by
  obtain ⟨y,hy⟩ := surj_of_integral _ hi hf r
  let ψ := (aeval y).comp ρ
  obtain ⟨x,hx⟩ := (Free.chooseBasis ℂ L).equivFun.surjective (ψ ∘ X)
  have he : atPt x = ψ := by
    unfold atPt
    rw [← Basis.equivFun_apply, hx, ← aeval_unique]
  exact ⟨x, fun i => by rw [he]; exact hy i⟩

end Degrees

namespace Degrees
open OMA.S_mo_496296 Module MvPolynomial

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {ι : Type} (q : ι → Poly L) (w : ι → ℕ)

structure Generates : Prop where
  pos : ∀ i, 0 < w i
  inv : ∀ i, q i ∈ invariantsDeg L (w i)
  gen : ∀ n, invariantsDeg L n ≤ (Algebra.adjoin ℂ (Set.range q)).toSubmodule

lemma inv_mul {a b : ℕ} {u v : Poly L} (hu : u ∈ invariantsDeg L a)
    (hv : v ∈ invariantsDeg L b) : u * v ∈ invariantsDeg L (a+b) := by
  obtain ⟨ha,hx⟩ := invariant_iff.mp hu
  obtain ⟨hb,hy⟩ := invariant_iff.mp hv
  exact invariant_iff.mpr ⟨ha.mul hb, fun x y => by simp [deriv_mul, hx, hy]⟩

lemma generated_le (hg : Generates q w) {d : ℕ} (hd : 0 < d) :
    invariantsDeg L d ≤
      Submodule.span ℂ {p | ∃ i, w i = d ∧ q i = p} ⊔ decomposable L d := by
  let U := Submodule.span ℂ {p | ∃ i, w i = d ∧ q i = p} ⊔ decomposable L d
  have hm (s : ι →₀ ℕ) (a : ℂ) :
      (∃ c, aeval q (monomial s a) = C c) ∨
      ∃ n, 0 < n ∧ aeval q (monomial s a) ∈ invariantsDeg L n ∧
        (n = d → aeval q (monomial s a) ∈ U) := by
    apply induction_on_monomial (motive := fun p : MvPolynomial ι ℂ =>
      (∃ c, aeval q p = C c) ∨ ∃ n, 0 < n ∧ aeval q p ∈ invariantsDeg L n ∧
        (n = d → aeval q p ∈ U)) _ _ s a
    · exact fun c => Or.inl ⟨c, by simp⟩
    intro p i ih
    rw [map_mul, aeval_X]
    right
    rcases ih with ⟨c,hc⟩ | ⟨n,hn,hp,_⟩
    · rw [hc, C_mul']
      refine ⟨w i, hg.pos i, Submodule.smul_mem _ c (hg.inv i), fun hi => ?_⟩
      exact Submodule.smul_mem _ c (Submodule.mem_sup_left
        (Submodule.subset_span ⟨i,hi,rfl⟩))
    · refine ⟨n + w i, Nat.add_pos_left hn _, inv_mul hp (hg.inv i), fun he =>
        Submodule.mem_sup_right ?_⟩
      exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem (w i)
        (Submodule.mem_iSup_of_mem (show 0 < n ∧ 0 < w i ∧ n + w i = d from
          ⟨hn,hg.pos i,he⟩) (Submodule.mul_mem_mul hp (hg.inv i))))
  have hall (p : MvPolynomial ι ℂ) : homogeneousComponent d (aeval q p) ∈ U := by
    induction p using MvPolynomial.induction_on' with
    | add p r hp hr => rw [map_add, map_add]; exact U.add_mem hp hr
    | monomial s a =>
      rcases hm s a with ⟨c,hc⟩ | ⟨n,_,hp,he⟩
      · rw [hc, homogeneousComponent_of_mem (isHomogeneous_C _ _), if_neg hd.ne']
        exact U.zero_mem
      rw [homogeneousComponent_of_mem (invariant_iff.mp hp).1]
      split
      · exact he (by omega)
      · exact U.zero_mem
  intro p hp
  have h : p ∈ Algebra.adjoin ℂ (Set.range q) := hg.gen d hp
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨r,rfl⟩ := h
  have ht := hall r
  change aeval q r ∈ invariantsDeg L d at hp
  rwa [homogeneousComponent_eq_self (invariant_iff.mp hp).1] at ht

lemma index_of_degree (hg : Generates q w) {d : ℕ} (hd : IsFundamentalDegree L d) :
    ∃ i, w i = d := by
  by_contra hn
  refine hd.2 ((generated_le q w hg hd.1).trans (sup_le (Submodule.span_le.mpr ?_) le_rfl))
  rintro _ ⟨i,hi,_⟩
  exact (hn ⟨i,hi⟩).elim

lemma axis_of_surjective (hg : Generates q w)
    (hs : ∀ r : ι → ℂ, ∃ x : L, ∀ i, atPt x (q i) = r i)
    {d : ℕ} (hd : IsFundamentalDegree L d) : Axis L d := by
  obtain ⟨i,hi⟩ := index_of_degree q w hg hd
  obtain ⟨x,hx⟩ := hs (fun j => if w j = d then 1 else 0)
  refine ⟨x, ⟨hd.1, q i, hi ▸ hg.inv i, by simp [hx,hi]⟩, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro ⟨hn,p,hp,hv⟩
    by_contra hnd
    apply hv
    suffices invariantsDeg L n ≤ LinearMap.ker (atPt x).toLinearMap from this hp
    refine (generated_le q w hg hn).trans (sup_le (Submodule.span_le.mpr ?_) ?_)
    · rintro _ ⟨j,hj,rfl⟩
      change atPt x (q j) = 0
      rw [hx, hj, if_neg (show n ≠ d from fun e => hnd (dvd_of_eq e.symm))]
    · refine iSup_le fun a => iSup_le fun b => iSup_le fun hab =>
        Submodule.mul_le.mpr fun u hu v hv' => ?_
      change atPt x (u * v) = 0
      rw [map_mul]
      by_contra hm
      obtain ⟨hu0,hv0⟩ := mul_ne_zero_iff.mp hm
      apply hnd
      rw [← hab.2.2]
      exact dvd_add (ih a (by omega) ⟨hab.1,u,hu,hu0⟩)
        (ih b (by omega) ⟨hab.2.1,v,hv',hv0⟩)

end Degrees

namespace Degrees
open MvPolynomial Module
variable {σ ι : Type} [Finite σ] (q : ι → MvPolynomial σ ℂ) (w : ι → ℕ)

lemma power_bound (hz : ∀ y : σ → ℂ, (∀ i, aeval y (q i) = 0) → y = 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : MvPolynomial σ ℂ, p.IsHomogeneous n →
      p ∈ Ideal.span (Set.range q) := by
  let I := Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ))
  have hi : I ≤ (Ideal.span (Set.range q)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine mem_vanishingIdeal_iff.mpr fun y hy => ?_
    rw [aeval_X, hz y (fun j => mem_zeroLocus_iff.mp hy _ (Ideal.subset_span
      (Set.mem_range_self j)))]
    rfl
  obtain ⟨N,hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hi
    (Submodule.fg_span (Set.finite_range _))
  refine ⟨N, fun n hn p hp => hN (Ideal.pow_le_pow_right hn ?_)⟩
  change p ∈ homogeneousSubmodule σ ℂ n at hp
  rw [← homogeneousSubmodule_one_pow ℂ n] at hp
  have ho (k : ℕ) : homogeneousSubmodule σ ℂ 1 ^ k ≤
      (I ^ k).restrictScalars ℂ := by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, Ideal.one_eq_top]
      exact le_top
    | succ k ih =>
      rw [pow_succ, pow_succ]
      refine Submodule.mul_le.mpr fun a ha b hb => Ideal.mul_mem_mul (ih ha) ?_
      rw [homogeneousSubmodule_one_eq_span_X] at hb
      have hin : Submodule.span ℂ (Set.range X) ≤ I.restrictScalars ℂ :=
        Submodule.span_le.mpr fun _ h => Ideal.subset_span h
      exact hin hb
  exact ho n hp

lemma finite_homogeneous (hw : ∀ i, 0 < w i) (hq : ∀ i, (q i).IsHomogeneous (w i))
    (hz : ∀ y : σ → ℂ, (∀ i, aeval y (q i) = 0) → y = 0) :
    Module.Finite (Algebra.adjoin ℂ (Set.range q)) (MvPolynomial σ ℂ) := by
  let S := Algebra.adjoin ℂ (Set.range q)
  obtain ⟨N,hN⟩ := power_bound q hz
  let U := ⨆ i : Fin N, homogeneousSubmodule σ ℂ i.val
  let T := Submodule.span S (U : Set (MvPolynomial σ ℂ))
  have hf : U.FG := Submodule.fg_iSup _ fun i => homogeneousSubmodule_fg _ _ _
  have ht (n : ℕ) (p : MvPolynomial σ ℂ) (hp : p.IsHomogeneous n) : p ∈ T := by
    induction n using Nat.strong_induction_on generalizing p with
    | h n ih =>
      by_cases hn : n < N
      · exact Submodule.subset_span (Submodule.mem_iSup_of_mem (⟨n,hn⟩ : Fin N) hp)
      have he : ∀ u ∈ Ideal.span (Set.range q), ∀ r : MvPolynomial σ ℂ,
          homogeneousComponent n (r * u) ∈ T := by
        intro u hu
        induction hu using Submodule.span_induction with
        | zero => simp
        | add a b _ _ ha hb =>
          intro r
          rw [mul_add, map_add]
          exact T.add_mem (ha r) (hb r)
        | smul a b _ hb =>
          intro r
          rw [smul_eq_mul, ← mul_assoc]
          exact hb _
        | mem u hu =>
          obtain ⟨i,rfl⟩ := hu
          intro r
          rw [← sum_homogeneousComponent r, Finset.sum_mul, map_sum]
          apply T.sum_mem
          intro k _
          rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous k r).mul (hq i))]
          split
          · have hki := hw i
            have hk := ih k (by omega) _ (homogeneousComponent_isHomogeneous k r)
            rw [mul_comm]
            exact T.smul_mem (⟨q i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : S) hk
          · exact T.zero_mem
      have hm := he p (hN n (le_of_not_gt hn) p hp) 1
      rwa [one_mul, homogeneousComponent_eq_self hp] at hm
  have htop : T = ⊤ := by
    refine top_unique fun p _ => ?_
    rw [← sum_homogeneousComponent p]
    exact T.sum_mem fun n _ => ht _ _ (homogeneousComponent_isHomogeneous n p)
  rw [Module.finite_def, ← htop]
  exact hf.span

end Degrees

namespace Degrees
open OMA.S_mo_496296 MvPolynomial Module LieAlgebra
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]

lemma zero_of_scaled (x : H) (y : L) (h : ⁅y,(x : L)⁆ = (x : L)) : x = 0 := by
  let P := LieModule.posFittingComp ℂ H L
  have hc : IsCompl (rootSpace H 0) P :=
    LieModule.isCompl_genWeightSpace_zero_posFittingComp ℂ H L
  rw [rootSpace_zero_eq] at hc
  obtain ⟨u,hu,v,hv,e⟩ := (LieSubmodule.mem_sup _ _ y).mp
    (show y ∈ H.toLieSubmodule ⊔ P by rw [hc.sup_eq_top]; exact LieSubmodule.mem_top _)
  rw [← e, add_lie] at h
  have hv' : ⁅v,(x : L)⁆ ∈ P := by
    rw [← lie_skew]
    exact P.neg_mem (P.lie_mem (x := x) hv)
  have hv0 : ⁅v,(x : L)⁆ ∈ H.toLieSubmodule ⊓ P :=
    ⟨by rw [eq_sub_iff_add_eq'.mpr h]; exact H.sub_mem x.property (H.lie_mem hu x.property),hv'⟩
  rw [hc.inf_eq_bot, LieSubmodule.mem_bot] at hv0
  rw [hv0, add_zero] at h
  let z : H := ⟨u,hu⟩
  obtain ⟨n,hn⟩ := (LieAlgebra.isNilpotent_iff_forall (R := ℂ) (L := H)).mp
    (by infer_instance) z
  have he : (ad ℂ H z ^ n) x = x :=
    (End.pow_apply _ _ _).trans (Function.iterate_fixed (f := ad ℂ H z) (Subtype.ext h) n)
  rw [hn] at he
  exact he.symm

lemma cartan_detect [HasCentralRadical ℂ L] {x : H} (hx : ¬ ∃ d, Detected (x : L) d) :
    x = 0 := by
  obtain ⟨y, hy⟩ := nil_scaling (x : L) (nil_of_undetected hx)
    (linear_vanish fun h => hx ⟨1,h⟩)
  exact zero_of_scaled H x y hy

variable {ι : Type} {q : ι → Poly L} {w : ι → ℕ}

lemma zero_of_generators (hg : Generates q w) {x : L} (hx : ∀ i, atPt x (q i) = 0) :
    ¬ ∃ d, Detected x d := by
  rintro ⟨d,hd,p,hp,hv⟩
  have he : atPt x p = atPt (0 : L) p := by
    have hm : p ∈ Algebra.adjoin ℂ (Set.range q) := hg.gen d hp
    clear hv hp
    induction hm using Algebra.adjoin_induction with
    | mem r hr =>
      obtain ⟨i,rfl⟩ := hr
      rw [hx, vanishes_of_scaling (x := 0) (hg.inv i) (hg.pos i) (zero_lie _)]
    | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]
  exact hv (he.trans (vanishes_of_scaling (x := 0) hp hd (zero_lie _)))

lemma cartan_zero [HasCentralRadical ℂ L] (hg : Generates q w)
    (y : Free.ChooseBasisIndex ℂ H → ℂ) (hy : ∀ i, aeval y (restriction H (q i)) = 0) :
    y = 0 := by
  obtain ⟨x,rfl⟩ := (Free.chooseBasis ℂ H).equivFun.surjective y
  have he : x = 0 := by
    apply cartan_detect H
    apply zero_of_generators hg
    intro i
    rw [← restrict_value H]
    exact hy i
  rw [he, map_zero]

end Degrees

namespace Degrees
open OMA.S_mo_496296 MvPolynomial Module LieAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [HasCentralRadical ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]

lemma cartan_surjective {q : Free.ChooseBasisIndex ℂ H → Poly L}
    {w : Free.ChooseBasisIndex ℂ H → ℕ} (hg : Generates q w) :
    ∀ r : Free.ChooseBasisIndex ℂ H → ℂ, ∃ x : L, ∀ i, atPt x (q i) = r i := by
  let g := restriction H ∘ q
  have hf : Module.Finite (Algebra.adjoin ℂ (Set.range g)) (Poly H) :=
    finite_homogeneous g w hg.pos
      (fun i => (invariant_iff.mp (restrict_invariant H (hg.inv i))).1) (cartan_zero H hg)
  have hi : Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range g)) (Poly H) :=
    Algebra.IsIntegral.of_finite _ _
  have ht := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ g
    (algebraicIndependent_X (Free.ChooseBasisIndex ℂ H) ℂ).cardinalMk_le_trdeg
  exact surj_of_slice q (restriction H) ht.1 hi

def RankGenerators (L : Type) [LieRing L] [LieAlgebra ℂ L] : Prop :=
  ∃ H : LieSubalgebra ℂ L, H.IsCartanSubalgebra ∧
  ∃ (q : Free.ChooseBasisIndex ℂ H → Poly L) (w : Free.ChooseBasisIndex ℂ H → ℕ),
    Generates q w

lemma rank_axis (hg : RankGenerators L) {d : ℕ} (hd : IsFundamentalDegree L d) :
    Axis L d := by
  obtain ⟨H,hH,q,w,h⟩ := hg
  exact axis_of_surjective q w h (cartan_surjective H h) hd

theorem reduction (gen : ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [HasCentralRadical ℂ L], RankGenerators L) :
    type_of% @OMA.S_mo_496296.main := by
  intro G _ _ _ _ K hK _ d hd
  have hp := hd.1
  by_cases h1 : d = 1
  · subst d
    exact of_one K hd
  by_cases h2 : d = 2
  · subst d
    exact of_two K hd
  exact of_axis K (by omega) (rank_axis (gen K) hd)

end Degrees

noncomputable section
namespace Degrees
open OMA.S_mo_496296 MvPolynomial Module LieAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]

def dir (u : L) : Derivation ℂ (Poly L) (Poly L) :=
  mkDerivation ℂ fun i => C ((Free.chooseBasis ℂ L).repr u i)

lemma dir_X (u : L) (i : Free.ChooseBasisIndex ℂ L) :
    dir u (X i) = C ((Free.chooseBasis ℂ L).repr u i) := mkDerivation_X _ _ _

lemma diff_C (D : Derivation ℂ (Poly L) (Poly L)) (c : ℂ) : D (C c) = 0 :=
  D.map_algebraMap c

lemma dir_basis (i : Free.ChooseBasisIndex ℂ L) :
    dir (Free.chooseBasis ℂ L i) = pderiv i := by
  classical
  apply derivation_ext
  intro j
  by_cases he : j = i
  · subst j; simp [dir_X]
  · simp [dir_X, pderiv_X_of_ne he, Ne.symm he]

lemma dir_add (v u : L) : dir (v + u) = dir v + dir u := by
  apply derivation_ext
  intro i
  change dir (v + u) (X i) = dir v (X i) + dir u (X i)
  simp [dir_X]

lemma dir_comm (u v : L) (p : Poly L) : dir u (dir v p) = dir v (dir u p) := by
  have h : ⁅dir u,dir v⁆ = 0 := by
    apply derivation_ext
    intro i
    rw [Derivation.commutator_apply, dir_X, dir_X, diff_C, diff_C, sub_zero]
    rfl
  apply sub_eq_zero.mp
  rw [← Derivation.commutator_apply, h]
  rfl

variable [FiniteDimensional ℂ L]

lemma dir_linear (u : L) (f : Dual ℂ L) : dir u (linearPoly f) = C (f u) := by
  conv_rhs => rw [← (Free.chooseBasis ℂ L).sum_repr u, map_sum, map_sum]
  simp [linearPoly, Derivation.leibniz, dir_X, mul_comm]

def infAct (y : L) : Derivation ℂ (Poly L) (Poly L) :=
  mkDerivation ℂ fun i => linearPoly (((Free.chooseBasis ℂ L).coord i).comp (ad ℂ L y))

lemma infAct_X (y : L) (i : Free.ChooseBasisIndex ℂ L) :
    infAct y (X i) = linearPoly (((Free.chooseBasis ℂ L).coord i).comp (ad ℂ L y)) :=
  mkDerivation_X _ _ _

lemma dir_infAct (u y : L) (p : Poly L) :
    infAct y (dir u p) = dir u (infAct y p) - dir ⁅y,u⁆ p := by
  have he : ⁅dir u, infAct y⁆ = dir ⁅y,u⁆ := by
    apply derivation_ext
    intro i
    rw [Derivation.commutator_apply, dir_X, diff_C, sub_zero, infAct_X, dir_linear, dir_X]
    rfl
  rw [← he, Derivation.commutator_apply, sub_sub_cancel]

lemma infAct_value (y x : L) (p : Poly L) :
    atPt x (infAct y p) = adDeriv L y x p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [diff_C, map_zero, deriv_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp,
      infAct_X, linear_val, deriv_mul, deriv_X, add_comm, mul_comm (atPt x (X i))]
    rfl

lemma dir_value (y x : L) (p : Poly L) :
    atPt x (dir ⁅y,x⁆ p) = adDeriv L y x p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [diff_C, map_zero, deriv_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp,
      dir_X, deriv_mul, deriv_X, add_comm, mul_comm (atPt x (X i))]
    simp [atPt]

lemma restriction_dir (H : LieSubalgebra ℂ L) (u : H) (p : Poly L) :
    restriction H (dir (u : L) p) = dir u (restriction H p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [restriction]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, dir_X]
    simp only [restriction, aeval_X, aeval_C, dir_linear]
    rfl

lemma infAct_zero {d : ℕ} {p : Poly L} (hp : p ∈ invariantsDeg L d) (y : L) :
    infAct y p = 0 := by
  apply MvPolynomial.funext
  intro r
  obtain ⟨x,rfl⟩ := (Free.chooseBasis ℂ L).equivFun.surjective r
  rw [map_zero]
  exact (infAct_value y x p).trans ((invariant_iff.mp hp).2 y x)

end Degrees
end

noncomputable section
namespace Degrees
open OMA.S_mo_496296 MvPolynomial Module LieAlgebra LieSubalgebra

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]

def jet (x : L) : ℕ → Submodule ℂ (Poly L)
  | 0 => LinearMap.ker (atPt x).toLinearMap
  | n + 1 => ⨅ v : L, (jet x n).comap (dir v).toLinearMap

lemma jet_succ {x : L} {n : ℕ} {p : Poly L} :
    p ∈ jet x (n+1) ↔ ∀ v, dir v p ∈ jet x n := by
  rw [jet, Submodule.mem_iInf]
  rfl

variable [FiniteDimensional ℂ L]

lemma jet_orbit {x : L} {n : ℕ} {p : Poly L} (hp : p ∈ jet x n) (y : L)
    (hy : infAct y p ∈ jet x n) : dir ⁅y,x⁆ p ∈ jet x n := by
  induction n generalizing p with
  | zero =>
    change atPt x (dir ⁅y,x⁆ p) = 0
    rw [dir_value, ← infAct_value]
    exact hy
  | succ n ih =>
    rw [jet_succ] at hp hy ⊢
    intro v
    rw [dir_comm]
    apply ih (hp v)
    rw [dir_infAct]
    exact (jet x n).sub_mem (hy v) (hp _)

lemma tangent_decomp (x v : L) : ∃ u : engel ℂ x, ∃ y : L, v = u.val + ⁅y,x⁆ := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.mp
    (ad ℂ L x).eventually_isCompl_ker_pow_range_pow
  have hs := (hn (n+1) (by omega)).sup_eq_top
  obtain ⟨u,hu,z,⟨w,rfl⟩,he⟩ := Submodule.mem_sup.mp
    (show v ∈ _ ⊔ _ by rw [hs]; exact Submodule.mem_top)
  refine ⟨⟨u, (mem_engel_iff ℂ x u).mpr ⟨n+1,hu⟩⟩, -((ad ℂ L x ^ n) w), ?_⟩
  rw [neg_lie, lie_skew]
  rw [pow_succ', End.mul_apply, ad_apply] at he
  exact he.symm

lemma jet_step (x : L) {n : ℕ} {p : Poly L} (hp : p ∈ jet x n)
    (ha : ∀ y, infAct y p ∈ jet x n) (hr : restriction (engel ℂ x) p = 0) :
    p ∈ jet x (n+1) := by
  induction n generalizing p with
  | zero =>
    rw [jet_succ]
    intro v
    obtain ⟨u,y,rfl⟩ := tangent_decomp x v
    rw [dir_add, Derivation.add_apply]
    refine (jet x 0).add_mem ?_ (jet_orbit hp y (ha y))
    change atPt x (dir u.val p) = 0
    let t : engel ℂ x := ⟨x,self_mem_engel ℂ x⟩
    change atPt t.val _ = 0
    rw [← restrict_value (engel ℂ x) _ t, restriction_dir, hr, map_zero, map_zero]
  | succ n ih =>
    rw [jet_succ]
    intro v
    obtain ⟨u,y,rfl⟩ := tangent_decomp x v
    rw [dir_add, Derivation.add_apply]
    refine (jet x (n+1)).add_mem ?_ (jet_orbit hp y (ha y))
    refine ih (jet_succ.mp hp u.val) (fun z => ?_) ?_
    · rw [dir_infAct]
      exact (jet x n).sub_mem (jet_succ.mp (ha z) _) (jet_succ.mp hp _)
    · rw [restriction_dir, hr, map_zero]

lemma jet_zero {x : L} {n : ℕ} {p : Poly L} (hp : p ∈ jet x n)
    (hh : p.IsHomogeneous n) : p = 0 := by
  induction n generalizing p with
  | zero =>
    have he := homogeneousComponent_eq_self hh
    rw [homogeneousComponent_zero] at he
    have hm : atPt x p = 0 := hp
    rw [← he] at hm ⊢
    simpa [atPt] using congrArg (C (σ := Free.ChooseBasisIndex ℂ L)) hm
  | succ n ih =>
    have h (i : Free.ChooseBasisIndex ℂ L) : pderiv i p = 0 := by
      apply ih _ hh.pderiv
      rw [← dir_basis]
      exact jet_succ.mp hp _
    have he := hh.sum_X_mul_pderiv
    simp only [h, mul_zero, Finset.sum_const_zero, nsmul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

lemma restriction_zero (x : L) {d : ℕ} {p : Poly L} (hp : p ∈ invariantsDeg L d)
    (hr : restriction (engel ℂ x) p = 0) : p = 0 := by
  apply jet_zero (x := x) _ (invariant_iff.mp hp).1
  suffices ∀ n, p ∈ jet x n from this d
  intro n
  induction n with
  | zero =>
    let t : engel ℂ x := ⟨x,self_mem_engel ℂ x⟩
    change atPt t.val p = 0
    rw [← restrict_value (engel ℂ x) _ t, hr, map_zero]
  | succ n ih =>
    exact jet_step x ih (fun y => by rw [infAct_zero hp]; exact Submodule.zero_mem _) hr

end Degrees
end

namespace Degrees
open OMA.S_mo_496296 MvPolynomial Module LieAlgebra LieSubalgebra
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {ι : Type} {q : ι → Poly L} {w : ι → ℕ}

lemma component_inv (hq : ∀ i, q i ∈ invariantsDeg L (w i)) (H : LieSubalgebra ℂ L)
    {p : Poly L} (hp : p ∈ Algebra.adjoin ℂ (Set.range q)) (n : ℕ) :
    homogeneousComponent n p ∈ invariantsDeg L n ∧
      restriction H (homogeneousComponent n p) = homogeneousComponent n (restriction H p) := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hp
  obtain ⟨r,hr⟩ := hp
  change aeval q r = p at hr
  subst p
  induction r using MvPolynomial.induction_on' with
  | add p r hp hr =>
    simp only [map_add]
    exact ⟨Submodule.add_mem _ hp.1 hr.1, congrArg₂ (· + ·) hp.2 hr.2⟩
  | monomial s a =>
    have hm : ∃ m, aeval q (monomial s a) ∈ invariantsDeg L m := by
      apply induction_on_monomial (motive := fun p : MvPolynomial ι ℂ =>
        ∃ m, aeval q p ∈ invariantsDeg L m) _ _ s a
      · intro c
        refine ⟨0, ?_⟩
        rw [aeval_C]
        exact invariant_iff.mpr ⟨isHomogeneous_C _ _,fun _ _ => deriv_C _ _ _⟩
      intro p i ih
      obtain ⟨m,h⟩ := ih
      rw [map_mul, aeval_X]
      exact ⟨_, inv_mul h (hq i)⟩
    obtain ⟨m,hm⟩ := hm
    rw [homogeneousComponent_of_mem (invariant_iff.mp hm).1,
      homogeneousComponent_of_mem (invariant_iff.mp (restrict_invariant H hm)).1]
    split
    · subst n; exact ⟨hm,rfl⟩
    · exact ⟨Submodule.zero_mem _,map_zero _⟩

lemma restrict_injOn (x : L) (hq : ∀ i, q i ∈ invariantsDeg L (w i)) :
    Set.InjOn (restriction (engel ℂ x)) (Algebra.adjoin ℂ (Set.range q)) := by
  intro p hp r hr he
  apply sub_eq_zero.mp
  rw [← sum_homogeneousComponent (p-r)]
  refine Finset.sum_eq_zero fun n _ => ?_
  have hm : p-r ∈ Algebra.adjoin ℂ (Set.range q) := Subalgebra.sub_mem _ hp hr
  obtain ⟨hi,hv⟩ := component_inv hq (engel ℂ x) hm n
  apply restriction_zero x hi
  rw [hv, map_sub, he, sub_self, map_zero]

def PolynomialInvariants (L : Type) [LieRing L] [LieAlgebra ℂ L] : Prop :=
  ∃ (ι : Type) (q : ι → Poly L) (w : ι → ℕ),
    Generates q w ∧ AlgebraicIndependent ℂ q

lemma polynomial_axis [HasCentralRadical ℂ L] (hp : PolynomialInvariants L)
    {d : ℕ} (hd : IsFundamentalDegree L d) : Axis L d := by
  obtain ⟨ι,q,w,hg,hi⟩ := hp
  obtain ⟨x,hH⟩ := exists_isCartanSubalgebra_engel ℂ L
  let H := engel ℂ x
  let g := restriction H ∘ q
  have hf : Module.Finite (Algebra.adjoin ℂ (Set.range g)) (Poly H) :=
    finite_homogeneous g w hg.pos
      (fun i => (invariant_iff.mp (restrict_invariant H (hg.inv i))).1) (cartan_zero H hg)
  exact axis_of_surjective q w hg
    (surj_of_slice q (restriction H) (hi.map (restrict_injOn x hg.inv))
      (Algebra.IsIntegral.of_finite _ _)) hd

theorem polynomial_reduction (gen : ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [HasCentralRadical ℂ L], PolynomialInvariants L) :
    type_of% @OMA.S_mo_496296.main := by
  intro G _ _ _ _ K hK _ d hd
  have hp := hd.1
  by_cases h1 : d = 1
  · subst d
    exact of_one K hd
  exact of_axis K (by omega) (polynomial_axis (gen K) hd)

end Degrees

namespace Degrees
open OMA.S_mo_496296 MvPolynomial Module LieAlgebra LieSubalgebra

lemma finite_selection {ι A : Type} (R : Type) [CommRing R] [AddCommGroup A]
    [Module R A] [IsNoetherian R A] (g : ι → A) :
    ∃ s : Finset ι, ∀ i, g i ∈ Submodule.span R (g '' (s : Set ι)) := by
  classical
  obtain ⟨t,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R)
    (Set.range g)).mp (IsNoetherian.noetherian _)
  choose f hf using fun a : t => ht a.property
  refine ⟨Finset.univ.image f, fun i => ?_⟩
  have hv : g i ∈ Submodule.span R (Set.range g) := Submodule.subset_span (Set.mem_range_self i)
  rw [he] at hv
  exact Submodule.span_mono (show (t : Set A) ⊆ g '' (↑(Finset.univ.image f) : Set ι) from
    fun a ha => ⟨f ⟨a,ha⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), hf ⟨a,ha⟩⟩) hv

lemma finite_adjoin {σ ι : Type} [Finite σ] (g : ι → MvPolynomial σ ℂ) (w : ι → ℕ)
    (hw : ∀ i, 0 < w i) (hg : ∀ i, (g i).IsHomogeneous (w i))
    (hz : ∀ y : σ → ℂ, (∀ i, aeval y (g i) = 0) → y = 0) :
    ∃ s : Finset ι, ∀ i, g i ∈ Algebra.adjoin ℂ (g '' (s : Set ι)) := by
  classical
  obtain ⟨t,ht⟩ := finite_selection (MvPolynomial σ ℂ) g
  let f : t → MvPolynomial σ ℂ := fun i => g i
  let S := Algebra.adjoin ℂ (Set.range f)
  have hm : Module.Finite S (MvPolynomial σ ℂ) := by
    apply finite_homogeneous f (fun i => w i) (fun i => hw i) (fun i => hg i)
    intro y hy
    apply hz
    intro i
    have he : Ideal.span (g '' (t : Set ι)) ≤ RingHom.ker (aeval y) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j,hj,rfl⟩
      exact hy ⟨j,hj⟩
    exact he (ht i)
  have : Algebra.FiniteType ℂ S := .adjoin_of_finite (Set.finite_range _)
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℂ _
  have : IsNoetherian S (MvPolynomial σ ℂ) := isNoetherian_of_isNoetherianRing_of_finite _ _
  obtain ⟨u,hu⟩ := finite_selection S g
  let B := Algebra.adjoin ℂ (g '' (↑(t ∪ u) : Set ι))
  have hB : S ≤ B := by
    apply Algebra.adjoin_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨j,Finset.mem_union_left _ j.property,rfl⟩
  refine ⟨t ∪ u,fun i => ?_⟩
  have h : ∀ p ∈ Submodule.span S (g '' (u : Set ι)), p ∈ B := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p h =>
      obtain ⟨j,hj,rfl⟩ := h
      exact Algebra.subset_adjoin ⟨j,Finset.mem_union_right _ hj,rfl⟩
    | zero => exact B.zero_mem
    | add _ _ _ _ ha hb => exact B.add_mem ha hb
    | smul a _ _ hb => exact B.mul_mem (hB a.property) hb
  exact h _ (hu i)

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [HasCentralRadical ℂ L]

lemma finite_subfamily {ι : Type} {q : ι → Poly L} {w : ι → ℕ} (hg : Generates q w) :
    ∃ s : Finset ι, Generates (fun i : s => q i) (fun i : s => w i) := by
  obtain ⟨x,hH⟩ := exists_isCartanSubalgebra_engel ℂ L
  let H := engel ℂ x
  let ρ := restriction H
  obtain ⟨s,hs⟩ := finite_adjoin (ρ ∘ q) w hg.pos
    (fun i => (invariant_iff.mp (restrict_invariant H (hg.inv i))).1) (cartan_zero H hg)
  let B := Algebra.adjoin ℂ (Set.range (fun i : s => q i))
  have hB : B ≤ Algebra.adjoin ℂ (Set.range q) := by
    apply Algebra.adjoin_mono
    rintro _ ⟨i,rfl⟩
    exact Set.mem_range_self i.val
  have hρ : Algebra.adjoin ℂ ((ρ ∘ q) '' (s : Set ι)) ≤ B.map ρ := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨q i,Algebra.subset_adjoin ⟨⟨i,hi⟩,rfl⟩,rfl⟩
  have he : Algebra.adjoin ℂ (Set.range q) ≤ B := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    obtain ⟨p,hp,hv⟩ := Subalgebra.mem_map.mp (hρ (hs i))
    have ht : p = q i := restrict_injOn x hg.inv (hB hp)
      (Algebra.subset_adjoin (Set.mem_range_self i)) hv
    exact ht ▸ hp
  exact ⟨s, fun i => hg.pos i, fun i => hg.inv i, fun n _ hp => he (hg.gen n hp)⟩

theorem finite_generators (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [HasCentralRadical ℂ L] :
    ∃ (ι : Type) (_ : Finite ι) (q : ι → Poly L) (w : ι → ℕ), Generates q w := by
  let I := (n : ℕ) × {p : Poly L // 0 < n ∧ p ∈ invariantsDeg L n}
  let q : I → Poly L := fun i => i.2.val
  have hg : Generates q Sigma.fst := by
    refine ⟨fun i => i.2.property.1, fun i => i.2.property.2, fun n p hp => ?_⟩
    by_cases hn : 0 < n
    · exact Algebra.subset_adjoin (Set.mem_range_self (f := q) ⟨n,p,hn,hp⟩)
    have he := homogeneousComponent_eq_self (invariant_iff.mp hp).1
    rw [show n = 0 by omega, homogeneousComponent_zero] at he
    rw [← he]
    exact Subalgebra.algebraMap_mem _ _
  obtain ⟨s,hs⟩ := finite_subfamily hg
  exact ⟨s, inferInstance, _, _, hs⟩

end Degrees

namespace Degrees
open OMA.S_mo_496296 MvPolynomial Module LieAlgebra LieSubalgebra

def Irredundant {ι A : Type} [CommRing A] [Algebra ℂ A] (q : ι → A) : Prop :=
  ∀ i, q i ∉ Algebra.adjoin ℂ (q '' {j | j ≠ i})

theorem minimal_generators (L : Type) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [HasCentralRadical ℂ L] :
    ∃ (ι : Type) (_ : Finite ι) (q : ι → Poly L) (w : ι → ℕ),
      Generates q w ∧ Irredundant q := by
  classical
  obtain ⟨ι,hι,q,w,hg⟩ := finite_generators L
  let := Fintype.ofFinite ι
  let A (s : Finset ι) := Algebra.adjoin ℂ (q '' (s : Set ι))
  let T := Finset.univ.filter fun s => Algebra.adjoin ℂ (Set.range q) ≤ A s
  have ht : Finset.univ ∈ T := by simp [T,A]
  obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image T Finset.card ⟨_,ht⟩
  have he := (Finset.mem_filter.mp hs).2
  refine ⟨s, inferInstance, (s : Set ι).domRestrict q, (s : Set ι).domRestrict w,
    ⟨fun i => hg.pos i, fun i => hg.inv i, ?_⟩, ?_⟩
  · rw [Set.range_domRestrict]
    exact fun n _ hp => he (hg.gen n hp)
  intro i hi
  have hsub : A s ≤ A (s.erase i.val) := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,hj,rfl⟩
    by_cases h : j = i.val
    · subst j
      apply Algebra.adjoin_mono _ hi
      rintro _ ⟨k,hk,rfl⟩
      exact ⟨k, Finset.mem_erase.mpr ⟨fun e => hk (Subtype.ext e), k.property⟩, rfl⟩
    · exact Algebra.subset_adjoin ⟨j,Finset.mem_erase.mpr ⟨h,hj⟩,rfl⟩
  exact (Finset.card_erase_lt_of_mem i.property).not_ge
    (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.trans hsub⟩))

lemma irredundant_restriction {L : Type} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] {ι : Type} {q : ι → Poly L} {w : ι → ℕ}
    (hg : Generates q w) (hm : Irredundant q) (x : L) :
    Irredundant (restriction (engel ℂ x) ∘ q) := by
  intro i hi
  let ρ := restriction (engel ℂ x)
  let S := q '' {j | j ≠ i}
  have h : Algebra.adjoin ℂ ((ρ ∘ q) '' {j | j ≠ i}) ≤ (Algebra.adjoin ℂ S).map ρ := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨q j, Algebra.subset_adjoin ⟨j,hj,rfl⟩,rfl⟩
  obtain ⟨p,hp,he⟩ := Subalgebra.mem_map.mp (h hi)
  have hle : Algebra.adjoin ℂ S ≤ Algebra.adjoin ℂ (Set.range q) :=
    Algebra.adjoin_mono (Set.image_subset_range _ _)
  have e : p = q i := restrict_injOn x hg.inv (hle hp)
    (Algebra.subset_adjoin (Set.mem_range_self i)) he
  exact hm i (e ▸ hp)

theorem minimal_reduction (indep : ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [HasCentralRadical ℂ L] (x : L) [(engel ℂ x).IsCartanSubalgebra]
    (ι : Type) [Finite ι] (q : ι → Poly L) (w : ι → ℕ), Generates q w →
      Irredundant (restriction (engel ℂ x) ∘ q) →
      AlgebraicIndependent ℂ (restriction (engel ℂ x) ∘ q)) :
    type_of% @OMA.S_mo_496296.main := by
  apply polynomial_reduction
  intro L _ _ _ _
  obtain ⟨x,hx⟩ := exists_isCartanSubalgebra_engel ℂ L
  obtain ⟨ι,hι,q,w,hg,hm⟩ := minimal_generators L
  exact ⟨ι,q,w,hg,(indep L x ι q w hg (irredundant_restriction hg hm x)).of_comp _⟩

end Degrees

namespace Degrees
open MvPolynomial

variable {ι σ : Type}

lemma degree_sum_bound {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℂ)
    {n : ℕ} (h : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (totalDegree_add _ _).trans (max_le (h i (by simp))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma smaller_partial [Fintype ι] (p : MvPolynomial ι ℂ) (hp : 0 < p.totalDegree) :
    ∃ i, pderiv i p ≠ 0 ∧ (pderiv i p).totalDegree < p.totalDegree := by
  have hn : ∃ i, pderiv i p ≠ 0 := by
    by_contra! hz
    have he : ∑ i, X i * pderiv i p = 0 := by simp [hz]
    have he' : (∑ n ∈ Finset.range (p.totalDegree + 1),
        n • homogeneousComponent n p) = 0 := by
      conv_lhs at he => enter [2,i,2,2]; rw [← sum_homogeneousComponent p]
      simp only [map_sum, Finset.mul_sum] at he
      rw [Finset.sum_comm] at he
      simpa only [fun n => (homogeneousComponent_isHomogeneous n p).sum_X_mul_pderiv] using he
    have hzero (m : ℕ) (hm : m ∈ Finset.range (p.totalDegree + 1)) (hm0 : m ≠ 0) :
        homogeneousComponent m p = 0 := by
      have h := congrArg (homogeneousComponent m) he'
      rw [map_sum, map_zero, Finset.sum_eq_single_of_mem m hm] at h
      · rw [map_nsmul, homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous _ _),
          nsmul_eq_mul] at h
        exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hm0)
      intro j _ hj
      rw [map_nsmul, homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous _ _),
        if_neg (Ne.symm hj), smul_zero]
    have ht := sum_homogeneousComponent p
    rw [Finset.sum_eq_single_of_mem 0 (by simp) hzero, homogeneousComponent_zero] at ht
    exact hp.ne' (totalDegree_eq_zero_iff_eq_C.mpr ht.symm)
  obtain ⟨i,hi⟩ := hn
  refine ⟨i,hi,lt_of_le_of_lt (b := p.totalDegree - 1) ?_ (by omega)⟩
  conv_lhs => rw [← sum_homogeneousComponent p, map_sum]
  apply degree_sum_bound
  intro n hn
  simp only [Finset.mem_range] at hn
  exact (homogeneousComponent_isHomogeneous n p).pderiv.totalDegree_le.trans (by omega)

lemma chain_partial [Fintype ι] (f : ι → MvPolynomial σ ℂ) (j : σ)
    (p : MvPolynomial ι ℂ) :
    pderiv j (aeval f p) = ∑ i, pderiv j (f i) * aeval f (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq,mul_add,Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [map_mul,aeval_X,pderiv_mul,hp,map_add,mul_add,Finset.sum_add_distrib,
      ← mul_assoc,← Finset.sum_mul]
    simp [pderiv_X, Pi.single_apply, mul_comm]

lemma partial_relation [Fintype ι] (f : ι → MvPolynomial σ ℂ)
    (hf : ¬ AlgebraicIndependent ℂ f) :
    ∃ h : ι → MvPolynomial σ ℂ, (∃ i, h i ≠ 0) ∧
      (∀ i, h i ∈ Algebra.adjoin ℂ (Set.range f)) ∧
      ∀ j, ∑ i, pderiv j (f i) * h i = 0 := by
  classical
  rw [algebraicIndependent_iff] at hf
  push Not at hf
  have hex : ∃ n, ∃ p : MvPolynomial ι ℂ, aeval f p = 0 ∧ p ≠ 0 ∧ p.totalDegree = n := by
    obtain ⟨p,hp,hn⟩ := hf
    exact ⟨_,p,hp,hn,rfl⟩
  obtain ⟨p,hp,hn,he⟩ := Nat.find_spec hex
  have hpos : 0 < p.totalDegree := by
    by_contra! hz
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz), aeval_C] at hp
    rw [algebraMap_eq, C_eq_zero] at hp
    exact hn ((totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz)).trans (by rw [hp,map_zero]))
  obtain ⟨i,hi,hlt⟩ := smaller_partial p hpos
  refine ⟨fun i => aeval f (pderiv i p),⟨i, fun hz =>
    Nat.find_min hex (he ▸ hlt : (pderiv i p).totalDegree < Nat.find hex)
      ⟨_,hz,hi,rfl⟩⟩,fun i => ?_,fun j => ?_⟩
  · rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_,rfl⟩
  · rw [← chain_partial, hp, map_zero]

end Degrees

namespace Degrees
open MvPolynomial

variable {ι σ : Type} [Fintype ι]

lemma lowest_coeff (h : ι → MvPolynomial σ ℂ) (hn : ∃ i, h i ≠ 0) :
    ∃ c : ι → ℂ, (∃ i, c i ≠ 0) ∧ ∀ g : ι → MvPolynomial σ ℂ,
      ∑ i, g i * h i = 0 → constantCoeff (∑ i, C (c i) * g i) = 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ i d, coeff d (h i) ≠ 0 ∧ d.degree = n := by
    obtain ⟨i,hi⟩ := hn
    by_contra! hz
    apply hi
    ext d
    rw [coeff_zero]
    by_contra hne
    exact hz d.degree i d hne rfl
  obtain ⟨k,d,hk,hd⟩ := Nat.find_spec hex
  refine ⟨fun i => coeff d (h i), ⟨k,hk⟩, fun g hg => ?_⟩
  have he := congrArg (coeff d) hg
  rw [coeff_sum,coeff_zero] at he
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  rw [map_mul,constantCoeff_C,constantCoeff_eq, mul_comm,coeff_mul]
  symm
  refine Finset.sum_eq_single_of_mem (0,d)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _)) ?_
  rintro ⟨a,b⟩ hab hne
  have heq : a + b = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have ha : a.degree ≠ 0 := by
    intro he'
    rw [Finsupp.degree_eq_zero_iff] at he'
    subst a
    simp_all
  rw [← heq, map_add] at hd
  have hz : coeff b (h i) = 0 := by
    by_contra hbi
    exact Nat.find_min hex (show b.degree < Nat.find hex by omega) ⟨i,b,hbi,rfl⟩
  exact mul_eq_zero_of_right _ hz

end Degrees

namespace Degrees
open MvPolynomial
variable {ι σ : Type} {f : ι → MvPolynomial σ ℂ} {w : ι → ℕ}

lemma pos_const {n : ℕ} {p : MvPolynomial σ ℂ} (hp : p.IsHomogeneous n) (hn : 0 < n) :
    constantCoeff p = 0 := by
  have he := homogeneousComponent_of_mem (m := 0) hp
  rwa [homogeneousComponent_zero, if_neg hn.ne, C_eq_zero] at he

lemma small_component (hh : ∀ i, (f i).IsHomogeneous (w i))
    (k : ι) {p : MvPolynomial σ ℂ} (hp : p ∈ Algebra.adjoin ℂ (Set.range f))
    (n : ℕ) (hn : n < w k) :
    homogeneousComponent n p ∈ Algebra.adjoin ℂ (f '' {j | j ≠ k}) := by
  let A := Algebra.adjoin ℂ (f '' {j | j ≠ k})
  rw [Algebra.adjoin_range_eq_range_aeval] at hp
  obtain ⟨r,hr⟩ := hp
  change aeval f r = p at hr
  subst p
  induction r using MvPolynomial.induction_on generalizing n with
  | C a =>
    rw [aeval_C, algebraMap_eq, homogeneousComponent_of_mem (isHomogeneous_C _ _)]
    split
    · exact A.algebraMap_mem a
    · exact A.zero_mem
  | add p q hp hq => rw [map_add,map_add]; exact A.add_mem (hp n hn) (hq n hn)
  | mul_X p i ih =>
    rw [map_mul, aeval_X, ← sum_homogeneousComponent (aeval f p), Finset.sum_mul,map_sum]
    apply A.sum_mem
    intro m _
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous _ _).mul (hh i))]
    split
    · have hi : i ≠ k := by rintro rfl; omega
      exact A.mul_mem (ih m (by omega)) (Algebra.subset_adjoin ⟨i,hi,rfl⟩)
    · exact A.zero_mem

lemma product_component (hw : ∀ i, 0 < w i) (hh : ∀ i, (f i).IsHomogeneous (w i))
    (k i : ι) {p : MvPolynomial σ ℂ} (hp : p ∈ Algebra.adjoin ℂ (Set.range f))
    (hz : constantCoeff p = 0) :
    homogeneousComponent (w k) (p * f i) ∈ Algebra.adjoin ℂ (f '' {j | j ≠ k}) := by
  let A := Algebra.adjoin ℂ (f '' {j | j ≠ k})
  rw [← sum_homogeneousComponent p, Finset.sum_mul, map_sum]
  apply A.sum_mem
  intro m _
  rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous _ _).mul (hh i))]
  split
  · by_cases hm : m = 0
    · subst m
      rw [homogeneousComponent_zero,← constantCoeff_eq,hz,map_zero,zero_mul]
      exact A.zero_mem
    have hi : i ≠ k := by rintro rfl; omega
    have hiw := hw i
    exact A.mul_mem (small_component hh k hp m (by omega))
      (Algebra.subset_adjoin ⟨i,hi,rfl⟩)
  · exact A.zero_mem

end Degrees

noncomputable section
namespace Degrees
open MvPolynomial

abbrev PolyAut (σ : Type) := MvPolynomial σ ℂ ≃ₐ[ℂ] MvPolynomial σ ℂ

variable {ι σ : Type}

structure Reflects (s : PolyAut σ) : Prop where
  linear : ∀ i, (s (X i)).IsHomogeneous 1
  factor : ∃ a : MvPolynomial σ ℂ, a ≠ 0 ∧ a.IsHomogeneous 1 ∧
    ∀ i, a ∣ s (X i) - X i

lemma Reflects.divide {s : PolyAut σ} (hs : Reflects s) :
    ∃ a : MvPolynomial σ ℂ, a ≠ 0 ∧ ∀ p, ∃ u,
      s p - p = a * u ∧ (u = 0 ∨ u.totalDegree < p.totalDegree) := by
  obtain ⟨a,ha,hd,hf⟩ := hs.factor
  refine ⟨a,ha,fun p => ?_⟩
  have hdiv : a ∣ s p - p := by
    induction p using MvPolynomial.induction_on with
    | C r => rw [show s (C r) = C r from s.commutes r, sub_self]; exact dvd_zero _
    | add p q hp hq => rw [map_add,add_sub_add_comm]; exact dvd_add hp hq
    | mul_X p i hp =>
      rw [map_mul, show s p * s (X i) - p * X i =
        s p * (s (X i) - X i) + (s p - p) * X i by ring]
      exact dvd_add (dvd_mul_of_dvd_right (hf i) _) (dvd_mul_of_dvd_left hp _)
  obtain ⟨u,hu⟩ := hdiv
  refine ⟨u,hu,or_iff_not_imp_left.mpr fun hn => ?_⟩
  have hsp : (s p).totalDegree ≤ p.totalDegree := by
    have he : s.toAlgHom = aeval (fun i => s (X i)) := by ext; simp
    change (s.toAlgHom p).totalDegree ≤ _
    rw [he]
    conv_lhs => rw [← sum_homogeneousComponent p, map_sum]
    apply degree_sum_bound
    intro i hi
    have hh := (homogeneousComponent_isHomogeneous i p).aeval _ hs.linear
    simp only [one_mul] at hh
    exact hh.totalDegree_le.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hb := (totalDegree_sub (s p) p).trans (max_le hsp le_rfl)
  rw [hu,totalDegree_mul_of_isDomain ha hn,hd.totalDegree ha] at hb
  omega

lemma linear_const {s : PolyAut σ} (hs : Reflects s) (p : MvPolynomial σ ℂ) :
    constantCoeff (s p) = constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [show s (C r) = C r from s.commutes r]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    have he := homogeneousComponent_of_mem (m := 0) (hs.linear i)
    rw [homogeneousComponent_zero, if_neg (by decide), C_eq_zero] at he
    simp only [map_mul, constantCoeff_X, constantCoeff_eq, he, mul_zero]

structure ReflectionSystem (σ : Type) where
  gens : Set (PolyAut σ)
  refl : ∀ s ∈ gens, Reflects s
  fin : Finite (Subgroup.closure gens)

namespace ReflectionSystem
variable (D : ReflectionSystem σ)

def W := Subgroup.closure D.gens

instance : Fintype D.W := @Fintype.ofFinite _ D.fin

lemma all_fixed {p : MvPolynomial σ ℂ} (h : ∀ s ∈ D.gens, s p = p) :
    ∀ s ∈ D.W, s p = p := by
  intro s hs
  induction hs using Subgroup.closure_induction with
  | mem s hs => exact h s hs
  | one => rfl
  | mul s t _ _ hs ht => rw [AlgEquiv.mul_apply,ht,hs]
  | inv s _ hs => exact s.injective (by rw [hs]; simp)

def orbitSum (p : MvPolynomial σ ℂ) := ∑ s : D.W, s.val p

lemma orbitSum_fixed (p : MvPolynomial σ ℂ) (s : PolyAut σ) (hs : s ∈ D.gens) :
    s (D.orbitSum p) = D.orbitSum p := by
  unfold orbitSum
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft (⟨s,Subgroup.subset_closure hs⟩ : D.W))
    _ _ fun _ => rfl

lemma orbitSum_zero {p : MvPolynomial σ ℂ} (hp : constantCoeff p = 0) :
    constantCoeff (D.orbitSum p) = 0 := by
  have he (s : PolyAut σ) (hs : s ∈ D.W) : ∀ q, constantCoeff (s q) = constantCoeff q := by
    induction hs using Subgroup.closure_induction with
    | mem s hs => exact linear_const (D.refl s hs)
    | one => exact fun _ => rfl
    | mul s t _ _ hs ht => exact fun q => (hs (t q)).trans (ht q)
    | inv s _ hs =>
      intro q
      simpa using (hs (s⁻¹ q)).symm
  rw [orbitSum, map_sum]
  exact Finset.sum_eq_zero fun s _ => (he s s.property p).trans hp

end ReflectionSystem
end Degrees
end

namespace Degrees
open MvPolynomial
variable {σ ι : Type} {f : ι → MvPolynomial σ ℂ}

lemma augmented_span (hf0 : ∀ i, constantCoeff (f i) = 0) {p : MvPolynomial σ ℂ} (hp : p ∈ Algebra.adjoin ℂ (Set.range f))
    (hz : constantCoeff p = 0) : p ∈ Ideal.span (Set.range f) := by
  let I := Ideal.span (Set.range f)
  suffices p - C (constantCoeff p) ∈ I by simpa [hz] using this
  clear hz
  rw [Algebra.adjoin_range_eq_range_aeval] at hp
  obtain ⟨r,hr⟩ := hp
  change aeval f r = p at hr
  subst p
  induction r using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add,map_add,map_add,add_sub_add_comm]
    exact I.add_mem hp hq
  | mul_X p i _ =>
    rw [map_mul,aeval_X]
    have hm : aeval f p * f i ∈ I :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _))
    simpa [hf0] using hm

namespace ReflectionSystem
variable (D : ReflectionSystem σ)

def Presents (f : ι → MvPolynomial σ ℂ) : Prop :=
  ∀ p, p ∈ Algebra.adjoin ℂ (Set.range f) ↔ ∀ s ∈ D.gens, s p = p

variable {D} (hf : D.Presents f)
include hf

lemma fix_gen (s : PolyAut σ) (hs : s ∈ D.W) (i : ι) : s (f i) = f i :=
  D.all_fixed ((hf _).mp (Algebra.subset_adjoin (Set.mem_range_self i))) s hs

variable (hf0 : ∀ i, constantCoeff (f i) = 0)
include hf0

lemma orbit_diff [Fintype ι] (p : MvPolynomial σ ℂ)
    (hp : ∀ s ∈ D.gens, s p - p ∈ Ideal.span (Set.range f))
    (hz : constantCoeff p = 0) : p ∈ Ideal.span (Set.range f) := by
  let I := Ideal.span (Set.range f)
  have stable (s : PolyAut σ) (hs : s ∈ D.W) (q : MvPolynomial σ ℂ)
      (hq : q ∈ I) : s q ∈ I := by
    obtain ⟨g,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hq
    rw [map_sum]
    exact I.sum_mem fun i _ => by
      rw [map_mul,fix_gen hf s hs]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _))
  have diff (s : PolyAut σ) (hs : s ∈ D.W) : s p - p ∈ I := by
    induction hs using Subgroup.closure_induction with
    | mem s hs => exact hp s hs
    | one => simp
    | mul s t hs _ ha hb =>
      have h := I.add_mem (stable s hs _ hb) ha
      rwa [map_sub, sub_add_sub_cancel] at h
    | inv s hs ha =>
      have h := I.neg_mem (stable s⁻¹ (D.W.inv_mem hs) _ ha)
      simpa using h
  have hs : D.orbitSum p ∈ I :=
    augmented_span hf0 ((hf _).mpr (D.orbitSum_fixed p)) (D.orbitSum_zero hz)
  have hd := I.sub_mem hs (I.sum_mem (t := Finset.univ)
    (fun s _ => diff s.val s.property : ∀ s : D.W, s ∈ Finset.univ → _))
  rw [Finset.sum_sub_distrib,orbitSum,sub_sub_cancel,Finset.sum_const,Finset.card_univ] at hd
  have hn : (Fintype.card D.W : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he := (I.restrictScalars ℂ).smul_mem (Fintype.card D.W : ℂ)⁻¹ hd
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hn] at he
  exact he

lemma syzygy [Fintype ι] (h : ι → MvPolynomial σ ℂ)
    (hh : ∀ i, h i ∈ Algebra.adjoin ℂ (Set.range f)) (c : ι → ℂ)
    (hc : ∀ g : ι → MvPolynomial σ ℂ, ∑ i, g i * h i = 0 →
      constantCoeff (∑ i, C (c i) * g i) = 0)
    (g : ι → MvPolynomial σ ℂ) (hg : ∑ i, g i * h i = 0) :
    ∑ i, C (c i) * g i ∈ Ideal.span (Set.range f) := by
  let F (u : ι → MvPolynomial σ ℂ) := ∑ i, C (c i) * u i
  change F g ∈ _
  generalize hn : (F g).totalDegree = n
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
    apply orbit_diff hf hf0 _ _ (hc g hg)
    intro s hs
    obtain ⟨a,ha,hd⟩ := (D.refl s hs).divide
    choose u hu using fun i => hd (g i)
    have key (b : ι → MvPolynomial σ ℂ) (hb : ∀ i, s (b i) = b i) :
        s (∑ i, g i * b i) - ∑ i, g i * b i = a * ∑ i, u i * b i := by
      rw [map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul,hb,← sub_mul,(hu i).1,mul_assoc]
    have hrel : ∑ i, u i * h i = 0 := by
      have he := key h (fun i => (hf _).mp (hh i) s hs)
      rw [hg,map_zero,sub_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left ha
    have he : s (F g) - F g = a * F u := by
      simpa only [F,mul_comm] using key (fun i => C (c i)) (fun i => s.commutes _)
    obtain ⟨v,hv,hlt⟩ := hd (F g)
    have ev := mul_left_cancel₀ ha (hv.symm.trans he)
    subst v
    rw [he]
    apply Ideal.mul_mem_left
    rcases hlt with hz | hlt
    · rw [hz]; exact Submodule.zero_mem _
    exact ih _ (hlt.trans_eq hn) u hrel rfl

end ReflectionSystem
end Degrees

namespace Degrees.ReflectionSystem
open MvPolynomial

variable {σ ι : Type} [Fintype ι] {D : ReflectionSystem σ}
    {f : ι → MvPolynomial σ ℂ} {w : ι → ℕ}
    (hf : D.Presents f) (hw : ∀ i, 0 < w i) (hh : ∀ i, (f i).IsHomogeneous (w i))

include hf hw hh

lemma averaged_product (k : ι) {p q : MvPolynomial σ ℂ}
    (hp : constantCoeff p = 0) (hq : q ∈ Ideal.span (Set.range f)) :
    homogeneousComponent (w k) (D.orbitSum (p * q)) ∈
      Algebra.adjoin ℂ (f '' {j | j ≠ k}) := by
  obtain ⟨u,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hq
  have he : D.orbitSum (p * ∑ i, u i * f i) =
      ∑ i, D.orbitSum (p * u i) * f i := by
    simp only [orbitSum,Finset.mul_sum, map_sum, map_mul,
      fun (s : D.W) i => fix_gen hf s s.property i, ← mul_assoc,Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [he,map_sum]
  exact Subalgebra.sum_mem _ fun i _ =>
    product_component hw hh k i ((hf _).mpr (D.orbitSum_fixed _))
      (D.orbitSum_zero (by rw [map_mul,hp,zero_mul]))

lemma euler_component [Fintype σ] (k : ι) (c : ι → ℂ)
    (hc : ∀ j, ∑ i, C (c i) * pderiv j (f i) ∈ Ideal.span (Set.range f)) :
    homogeneousComponent (w k) (∑ i, C (c i) * w i • f i) ∈
      Algebra.adjoin ℂ (f '' {j | j ≠ k}) := by
  let A := Algebra.adjoin ℂ (f '' {j | j ≠ k})
  let p := ∑ i, C (c i) * w i • f i
  have he : p = ∑ j, X j * ∑ i, C (c i) * pderiv j (f i) := by
    simp only [p, ← fun i => (hh i).sum_X_mul_pderiv,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hp : homogeneousComponent (w k) (D.orbitSum p) ∈ A := by
    rw [he,orbitSum]
    simp only [map_sum]
    rw [Finset.sum_comm]
    apply A.sum_mem
    intro j _
    simpa only [orbitSum,map_sum] using
      averaged_product hf hw hh k (constantCoeff_X ℂ j) (hc j)
  have hfixed (s : D.W) : s.val p = p := by
    simp only [p,map_sum,map_mul,map_nsmul,fun i => fix_gen hf s s.property i,
      show ∀ a : ℂ, s.val (C a) = C a from fun a => s.val.commutes a]
  simp only [orbitSum,hfixed,Finset.sum_const,Finset.card_univ,map_nsmul] at hp
  have hn : (Fintype.card D.W : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm := A.toSubmodule.smul_mem (Fintype.card D.W : ℂ)⁻¹ hp
  rw [← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hn] at hm
  exact hm

theorem independent [Fintype σ] (hi : Irredundant f) :
    AlgebraicIndependent ℂ f := by
  classical
  by_contra hn
  obtain ⟨h,hex,hh',hrel⟩ := partial_relation f hn
  obtain ⟨c,⟨k,hk⟩,hc⟩ := lowest_coeff h hex
  have hd := euler_component hf hw hh k c (fun j =>
    syzygy hf (fun i => pos_const (hh i) (hw i)) h hh' c hc _ (hrel j))
  let A := Algebra.adjoin ℂ (f '' {j | j ≠ k})
  rw [map_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hd
  have hrest : (∑ i ∈ Finset.univ.erase k,
      homogeneousComponent (w k) (C (c i) * w i • f i)) ∈ A := by
    apply A.sum_mem
    intro i hi'
    rw [homogeneousComponent_C_mul,map_nsmul,homogeneousComponent_of_mem (hh i)]
    apply A.mul_mem (A.algebraMap_mem _)
    apply A.toSubmodule.toAddSubmonoid.nsmul_mem
    split
    · exact Algebra.subset_adjoin ⟨i,(Finset.mem_erase.mp hi').1,rfl⟩
    · exact A.zero_mem
  have ht := A.sub_mem hd hrest
  rw [add_sub_cancel_right,homogeneousComponent_C_mul,map_nsmul,
    homogeneousComponent_eq_self (hh k),C_mul', ← Nat.cast_smul_eq_nsmul ℂ,smul_smul] at ht
  have hne : c k * (w k : ℂ) ≠ 0 := mul_ne_zero hk (by exact_mod_cast (hw k).ne')
  have hm := A.toSubmodule.smul_mem (c k * (w k : ℂ))⁻¹ ht
  rw [inv_smul_smul₀ hne] at hm
  exact hi k hm

end Degrees.ReflectionSystem

namespace Degrees
open OMA.S_mo_496296 Module LieAlgebra Polynomial

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {d : ℕ} {p : Poly L}

lemma parabolic_step (hp : p ∈ invariantsDeg L d)
    (y x u v : L) (hx : ⁅y,x⁆ = u) (hu : ⁅y,u⁆ = v + v) (hv : ⁅y,v⁆ = 0) :
    atPt (x + u + v) p = atPt x p := by
  let b := Free.chooseBasis ℂ L
  let z (t : ℂ) := x + t • u + (t * t) • v
  let q (i : Free.ChooseBasisIndex ℂ L) :=
    C (b.repr x i) + X * C (b.repr u i) + X * X * C (b.repr v i)
  let F : Poly L →ₐ[ℂ] ℂ[X] := MvPolynomial.aeval q
  have he (t : ℂ) (r : Poly L) : eval t (F r) = atPt (z t) r := by
    induction r using MvPolynomial.induction_on with
    | C c => simp [F, atPt, algebraMap_eq]
    | add r s hr hs => rw [map_add,eval_add,hr,hs,map_add]
    | mul_X r i hr =>
      rw [map_mul,eval_mul,hr,map_mul]
      simp [F,q,z,atPt,b]
      exact Or.inl (mul_comm _ _)
  have hd (t : ℂ) (r : Poly L) :
      eval t (derivative (F r)) = adDeriv L y (z t) r := by
    induction r using MvPolynomial.induction_on with
    | C c => simp [F, algebraMap_eq, deriv_C]
    | add r s hr hs => rw [map_add,map_add,eval_add,hr,hs,map_add]
    | mul_X r i hr =>
      rw [map_mul,derivative_mul,eval_add,eval_mul,eval_mul,hr,he,he,deriv_mul,deriv_X]
      simp [F,q,z,b,derivative_mul,lie_add,lie_smul,hx,hu,hv]
      left; ring
  have hz : derivative (F p) = 0 := by
    apply Polynomial.funext
    intro t
    rw [hd, (invariant_iff.mp hp).2,eval_zero]
  have ht : eval 1 (F p) = eval 0 (F p) := by rw [eq_C_of_derivative_eq_zero hz]; simp
  simpa [he,z] using ht

structure RootPair (H : LieSubalgebra ℂ L) where
  a : Dual ℂ H
  h : H
  e : L
  f : L
  two : a h = 2
  bracket : ⁅e,f⁆ = (h : L)
  pos : ∀ x : H, ⁅(x : L), e⁆ = a x • e
  neg : ∀ x : H, ⁅(x : L), f⁆ = -(a x) • f

variable {H : LieSubalgebra ℂ L}

lemma RootPair.step (r : RootPair H) (hp : p ∈ invariantsDeg L d) (x : H) :
    atPt ((x : L) - r.a x • (r.h : L)) p = atPt (x : L) p := by
  let a := r.a x
  let z := (x : L) - a • r.e
  have h₁ : atPt z p = atPt (x : L) p := by
    have he := parabolic_step hp r.e x (-(a • r.e)) 0
      (by rw [← lie_skew,r.pos]) (by simp [lie_smul]) (by simp)
    simpa [z,sub_eq_add_neg] using he
  have h₂ : atPt (z - a • (r.h : L)) p = atPt z p := by
    have he := parabolic_step hp (-r.f) z (-(a • r.f) - a • (r.h : L)) (a • r.f)
      (by rw [neg_lie,lie_sub,lie_smul,← lie_skew r.f (x : L),← lie_skew r.f r.e,r.neg,r.bracket]
          simp [a,sub_eq_add_neg,add_comm])
      (by rw [neg_lie,lie_sub,lie_neg,lie_smul,lie_smul,lie_self,← lie_skew r.f (r.h : L),
            r.neg,r.two]
          simp [two_smul,smul_add])
      (by simp [lie_smul])
    rwa [show z + (-(a • r.f) - a • (r.h : L)) + a • r.f =
      z - a • (r.h : L) by abel] at he
  have h₃ := parabolic_step hp r.e (z - a • (r.h : L)) (a • r.e) 0
    (by rw [lie_sub,lie_smul,← lie_skew r.e (r.h : L),r.pos,r.two]
        unfold z
        rw [lie_sub,lie_smul,lie_self,← lie_skew r.e (x : L),r.pos]
        simp [two_smul,smul_add,a]
        )
    (by simp [lie_smul]) (by simp)
  rw [add_zero,show z - a • (r.h : L) + a • r.e = (x : L) - a • (r.h : L) by
    unfold z; abel] at h₃
  exact h₃.trans (h₂.trans h₁)

end Degrees

namespace Degrees
open MvPolynomial

variable {σ ι : Type}

lemma fixes_adjoin {S : Set (PolyAut σ)} {f : ι → MvPolynomial σ ℂ}
    (hf : ∀ s ∈ S, ∀ i, s (f i) = f i)
    (s : PolyAut σ) (hs : s ∈ Subgroup.closure S)
    (p : MvPolynomial σ ℂ) (hp : p ∈ Algebra.adjoin ℂ (Set.range f)) : s p = p := by
  induction hs using Subgroup.closure_induction with
  | mem s hs =>
    induction hp using Algebra.adjoin_induction with
    | mem p h => obtain ⟨i,rfl⟩ := h; exact hf s hs i
    | algebraMap r => exact s.commutes _
    | add p q _ _ ha hb => rw [map_add,ha,hb]
    | mul p q _ _ ha hb => rw [map_mul,ha,hb]
  | one => rfl
  | mul s t _ _ ha hb => rw [AlgEquiv.mul_apply,hb,ha]
  | inv s _ ha => exact s.injective (by rw [ha]; simp)

lemma finite_stabilizer [Finite σ] {f : ι → MvPolynomial σ ℂ}
    (hi : Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range f)) (MvPolynomial σ ℂ))
    {S : Set (PolyAut σ)} (hf : ∀ s ∈ S, ∀ i, s (f i) = f i) :
    Finite (Subgroup.closure S) := by
  let A := Algebra.adjoin ℂ (Set.range f)
  let W := Subgroup.closure S
  have hfin (i : σ) : (Set.range (fun s : W => s.val (X i))).Finite := by
    obtain ⟨p,hp,he⟩ := hi.isIntegral (X i)
    refine (Polynomial.finite_setOfPred_isRoot
      (hp.map (algebraMap A (MvPolynomial σ ℂ))).ne_zero).subset ?_
    rintro _ ⟨s,rfl⟩
    let g : MvPolynomial σ ℂ →ₐ[A] MvPolynomial σ ℂ :=
      { s.val.toRingEquiv.toRingHom with
        commutes' := fun a => fixes_adjoin hf s.val s.property a.val a.property }
    change Polynomial.eval (g (X i)) _ = 0
    rw [Polynomial.eval_map_algebraMap,Polynomial.aeval_algHom_apply,Polynomial.aeval_def,he,map_zero]
  let T (i : σ) := Set.range (fun s : W => s.val (X i))
  have (i : σ) : Finite (T i) := hfin i
  refine Finite.of_injective (fun s : W => (fun i => (⟨_,Set.mem_range_self s⟩ : T i))) ?_
  intro s t he
  apply Subtype.ext
  have hv : s.val.toAlgHom = t.val.toAlgHom :=
    MvPolynomial.algHom_ext fun i => congrArg Subtype.val (congrFun he i)
  exact AlgEquiv.ext fun p => DFunLike.congr_fun hv p

end Degrees

noncomputable section
namespace Degrees
open OMA.S_mo_496296 MvPolynomial Module LieAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

lemma poly_ext {p q : Poly L} (he : ∀ x : L, atPt x p = atPt x q) : p = q := by
  apply MvPolynomial.funext
  intro y
  obtain ⟨x,rfl⟩ := (Free.chooseBasis ℂ L).equivFun.surjective y
  exact he x

namespace RootPair
variable {H : LieSubalgebra ℂ L} (r : RootPair H)

def flip (x : H) := x - r.a x • r.h

omit [FiniteDimensional ℂ L] in
lemma flip_twice (x : H) : r.flip (r.flip x) = x := by
  simp only [flip,map_sub,map_smul,smul_eq_mul,r.two,show r.a x - r.a x * 2 = -r.a x by ring,
    neg_smul,sub_neg_eq_add, sub_add_cancel]

def pull : Poly H →ₐ[ℂ] Poly H :=
  aeval fun i => X i - linearPoly r.a * C ((Free.chooseBasis ℂ H).repr r.h i)

lemma pull_at (p : Poly H) (x : H) : atPt x (r.pull p) = atPt (r.flip x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [pull,atPt]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul]
    congr 1
    rw [pull,aeval_X,map_sub,map_mul,linear_val]
    simp [atPt,flip]

lemma pull_twice : r.pull.comp r.pull = AlgHom.id ℂ (Poly H) := by
  apply AlgHom.ext
  intro p
  apply poly_ext
  intro x
  rw [AlgHom.comp_apply, pull_at,pull_at,flip_twice]
  rfl

def action : PolyAut (Free.ChooseBasisIndex ℂ H) :=
  AlgEquiv.ofAlgHom r.pull r.pull r.pull_twice r.pull_twice

lemma reflects : Reflects r.action := by
  have hne : linearPoly r.a ≠ 0 := by
    intro hz
    have h := linear_val r.a r.h
    rw [hz,map_zero,r.two] at h
    norm_num at h
  refine ⟨fun i => ?_, linearPoly r.a,hne,linear_hom _,fun i => ?_⟩
  · change (r.pull (X i)).IsHomogeneous 1
    rw [pull, aeval_X]
    exact (isHomogeneous_X _ _).sub ((linear_hom _).mul (isHomogeneous_C _ _))
  · change linearPoly r.a ∣ r.pull (X i) - X i
    rw [pull, aeval_X, sub_right_comm, sub_self, zero_sub]
    exact dvd_neg.mpr (dvd_mul_right _ _)

lemma fixes {d : ℕ} {p : Poly L} (hp : p ∈ invariantsDeg L d) :
    r.action (restriction H p) = restriction H p := by
  apply poly_ext
  intro x
  change atPt x (r.pull _) = _
  rw [pull_at,restrict_value,restrict_value]
  exact r.step hp x

end RootPair
end Degrees
end

namespace Degrees
open OMA.S_mo_496296 MvPolynomial Module LieAlgebra LieSubalgebra

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L)

def WeylFixed (p : Poly H) : Prop :=
  ∀ r : RootPair H, ∀ x : H, atPt (r.flip x) p = atPt x p

def ChevalleySurjective : Prop :=
  ∀ (n : ℕ) (p : Poly H), p.IsHomogeneous n → WeylFixed H p →
    ∃ q ∈ invariantsDeg L n, restriction H q = p

lemma fixed_iff (p : Poly H) :
    WeylFixed H p ↔ ∀ s ∈ Set.range (@RootPair.action L _ _ _ H), s p = p := by
  constructor
  · rintro hp _ ⟨r,rfl⟩
    exact poly_ext fun x => (r.pull_at p x).trans (hp r x)
  intro hp r x
  exact (r.pull_at p x).symm.trans (congrArg (atPt x) (hp _ (Set.mem_range_self r)))

lemma fixed_component {p : Poly H} (hp : WeylFixed H p) (n : ℕ) :
    WeylFixed H (homogeneousComponent n p) := by
  rw [fixed_iff] at hp ⊢
  rintro s ⟨r,rfl⟩
  have h (q : Poly H) : homogeneousComponent n (r.pull q) =
      r.pull (homogeneousComponent n q) := by
    conv_lhs => rw [← sum_homogeneousComponent q,map_sum,map_sum]
    conv_rhs => rw [← sum_homogeneousComponent q,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hh : (r.pull (homogeneousComponent i q)).IsHomogeneous i := by
      let F := fun j => X j - linearPoly r.a * C ((Free.chooseBasis ℂ H).repr r.h j)
      have hF (j) : (F j).IsHomogeneous 1 :=
        (isHomogeneous_X _ _).sub ((linear_hom _).mul (isHomogeneous_C _ _))
      simpa only [one_mul, RootPair.pull, F] using
        (homogeneousComponent_isHomogeneous i q).aeval F hF
    rw [homogeneousComponent_of_mem hh,
      homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous _ _)]
    split <;> simp
  have he : r.pull p = p := hp _ (Set.mem_range_self r)
  exact (h p).symm.trans (congrArg _ he)

variable [H.IsCartanSubalgebra] [HasCentralRadical ℂ L]

lemma independent_restriction (hc : ChevalleySurjective H) {ι : Type} [Finite ι]
    {q : ι → Poly L} {w : ι → ℕ} (hg : Generates q w)
    (hm : Irredundant (restriction H ∘ q)) :
    AlgebraicIndependent ℂ (restriction H ∘ q) := by
  classical
  let := Fintype.ofFinite ι
  let f := restriction H ∘ q
  have hh (i : ι) : (f i).IsHomogeneous (w i) :=
    (invariant_iff.mp (restrict_invariant H (hg.inv i))).1
  have hf : Module.Finite (Algebra.adjoin ℂ (Set.range f)) (Poly H) :=
    finite_homogeneous f w hg.pos hh (cartan_zero H hg)
  let S := Set.range (@RootPair.action L _ _ _ H)
  have hs : ∀ s ∈ S, ∀ i, s (f i) = f i := by
    rintro _ ⟨r,rfl⟩ i
    exact r.fixes (hg.inv i)
  let D : ReflectionSystem (Free.ChooseBasisIndex ℂ H) :=
    ⟨S,by rintro _ ⟨r,rfl⟩; exact r.reflects,
      finite_stabilizer (Algebra.IsIntegral.of_finite _ _) hs⟩
  apply ReflectionSystem.independent (D := D) _ hg.pos hh hm
  intro p
  constructor
  · exact fun h s hs' => fixes_adjoin hs s (Subgroup.subset_closure hs') p h
  intro h
  rw [← sum_homogeneousComponent p]
  apply Subalgebra.sum_mem
  intro n _
  obtain ⟨u,hu,he⟩ := hc n _ (homogeneousComponent_isHomogeneous n p)
    (fixed_component H ((fixed_iff H p).mpr h) n)
  rw [← he]
  have hle : Algebra.adjoin ℂ (Set.range q) ≤
      (Algebra.adjoin ℂ (Set.range f)).comap (restriction H) := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact Algebra.subset_adjoin (Set.mem_range_self (f := f) i)
  exact hle (hg.gen n hu)

theorem chevalley_reduction (hc : ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [HasCentralRadical ℂ L] (x : L)
    [(engel ℂ x).IsCartanSubalgebra], ChevalleySurjective (engel ℂ x)) :
    type_of% @OMA.S_mo_496296.main := by
  apply minimal_reduction
  intro L _ _ _ _ x _ ι _ q w hg hm
  exact independent_restriction _ (hc L x) hg hm

end Degrees

noncomputable section
namespace Degrees
open OMA.S_mo_496296 Module LieAlgebra LinearMap

structure CentralLine (L : Type) [LieRing L] [LieAlgebra ℂ L] where
  z : L
  c : Dual ℂ L
  central : ∀ y : L, ⁅y,z⁆ = 0
  char : ∀ u v : L, c ⁅u,v⁆ = 0
  unit : c z = 1

def Separates (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] : Prop :=
  ∀ z : L, (∀ y, killingForm ℂ L y z = 0) → z ≠ 0 →
    ∃ r : CentralLine L, r.z = z

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

lemma separates_of_reductive [HasCentralRadical ℂ L] : Separates L := by
  intro z hz hne
  have hc := central_of_orthogonal hz
  have he : ad ℂ L z = 0 := by
    ext y
    rw [ad_apply,← lie_skew,hc,neg_zero]
    rfl
  have hx : ∃ f : Dual ℂ L, (∀ u v : L, f ⁅u,v⁆ = 0) ∧ f z ≠ 0 := by
    by_contra! h
    obtain ⟨y,hy⟩ := nil_scaling z (by rw [he]; exact ⟨1,pow_one _⟩) h
    exact hne (hy.symm.trans (hc y))
  obtain ⟨f,hf,hz'⟩ := hx
  exact ⟨⟨z,(f z)⁻¹ • f,hc,fun u v => by simp [hf],by simp [hz']⟩,rfl⟩

lemma line_of_degenerate (hs : Separates L) (hk : ¬ IsKilling ℂ L) :
    Nonempty (CentralLine L) := by
  by_contra hn
  apply hk
  refine ⟨bot_unique fun z hz => (LieSubmodule.mem_bot _).mpr ?_⟩
  by_contra h
  obtain ⟨r,_⟩ := hs z (fun y => (LieIdeal.mem_killingCompl _ _ _).mp hz y
    (LieSubmodule.mem_top y)) h
  exact hn ⟨r⟩

namespace CentralLine
variable (r : CentralLine L)

def ideal : LieIdeal ℂ L := ⟨r.c.ker,fun {_ _} _ => r.char _ _⟩

def K : LieSubalgebra ℂ L := LieIdeal.toLieSubalgebra ℂ L r.ideal

omit [FiniteDimensional ℂ L] in
lemma zero (x : r.K) : r.c x.val = 0 := x.property

def proj : L →ₗ[ℂ] r.K :=
  (LinearMap.id - r.c.smulRight r.z : L →ₗ[ℂ] L).codRestrict r.K.toSubmodule
    (fun x => show r.c (x - r.c x • r.z) = 0 by simp [r.unit])

omit [FiniteDimensional ℂ L] in
lemma proj_val (x : L) : (r.proj x).val = x - r.c x • r.z := rfl

omit [FiniteDimensional ℂ L] in
lemma proj_bracket (x y : L) : r.proj ⁅x,y⁆ = ⁅r.proj x,r.proj y⁆ := by
  apply Subtype.ext
  have hh (v : L) : ⁅r.z,v⁆ = 0 := by rw [← lie_skew,r.central,neg_zero]
  simp [LieSubalgebra.coe_bracket,proj_val,lie_sub,sub_lie,lie_smul,smul_lie,r.char,r.central,hh]

lemma smaller : finrank ℂ r.K < finrank ℂ L := by
  apply Submodule.finrank_lt (s := r.c.ker)
  intro he
  have h : r.z ∈ r.c.ker := by rw [he]; exact Submodule.mem_top
  exact one_ne_zero (r.unit.symm.trans h)

lemma inherit_separation (hs : Separates L) : Separates r.K := by
  intro z hz hne
  have h (y : L) : killingForm ℂ L y z.val = 0 := by
    have ht : killingForm ℂ r.ideal (r.proj y) z = 0 := hz (r.proj y)
    rw [LieIdeal.killingForm_eq] at ht
    change killingForm ℂ L (y - r.c y • r.z) z.val = 0 at ht
    have he : ad ℂ L r.z = 0 := by
      ext u
      rw [ad_apply,← lie_skew,r.central,neg_zero]
      rfl
    have hk : killingForm ℂ L r.z z.val = 0 := by simp [killingForm_apply_apply,he]
    simpa only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,hk,smul_zero,sub_zero] using ht
  obtain ⟨s,he⟩ := hs z.val h (fun h => hne (Subtype.ext h))
  refine ⟨⟨z,s.c.comp r.K.incl.toLinearMap,?_,fun u v => s.char u.val v.val,?_⟩,rfl⟩
  · intro y
    exact Subtype.ext (show ⁅y.val,z.val⁆ = 0 by rw [← he,s.central])
  · change s.c z.val = 1
    rw [← he,s.unit]

end CentralLine
end Degrees
end

noncomputable section
namespace Degrees.CentralLine
open OMA.S_mo_496296 Module LieAlgebra MvPolynomial

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (r : CentralLine L)

def lift : Poly r.K →ₐ[ℂ] Poly L :=
  aeval fun i => linearPoly (((Free.chooseBasis ℂ r.K).coord i).comp r.proj)

lemma lift_value (p : Poly r.K) (x : L) :
    atPt x (r.lift p) = atPt (r.proj x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [lift,atPt]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul]
    congr 1
    rw [lift,aeval_X,linear_val,atPt,aeval_X]
    rfl

lemma lift_deriv (p : Poly r.K) (x y : L) :
    adDeriv L x y (r.lift p) = adDeriv r.K (r.proj x) (r.proj y) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [lift,deriv_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,deriv_mul,deriv_mul,hp,lift_value,lift_value,lift,aeval_X,aeval_X,
      linear_deriv,deriv_X,← proj_bracket]
    rfl

lemma lift_inv {p : Poly r.K} {n : ℕ} (hp : p ∈ invariantsDeg r.K n) :
    r.lift p ∈ invariantsDeg L n := by
  obtain ⟨hh,hi⟩ := invariant_iff.mp hp
  refine invariant_iff.mpr ⟨?_, fun x y => (r.lift_deriv p x y).trans (hi _ _)⟩
  simpa only [one_mul,lift] using hh.aeval
    (fun i => linearPoly (((Free.chooseBasis ℂ r.K).coord i).comp r.proj))
    (fun _ => linear_hom _)

lemma coord_inv : linearPoly r.c ∈ invariantsDeg L 1 :=
  invariant_iff.mpr ⟨linear_hom _,fun x y => (linear_deriv _ x y).trans (r.char x y)⟩

lemma coord_ne : linearPoly r.c ≠ 0 := by
  intro h
  have he := linear_val r.c r.z
  rw [h,map_zero,r.unit] at he
  exact zero_ne_one he

lemma lift_dvd (p : Poly L) : linearPoly r.c ∣ p - r.lift (restriction r.K p) := by
  let F := r.lift.comp (restriction r.K)
  change linearPoly r.c ∣ p - F p
  induction p using MvPolynomial.induction_on with
  | C c => rw [show F (C c) = C c from F.commutes c, sub_self]; exact dvd_zero _
  | add p q hp hq => rw [map_add,add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    have hx : linearPoly r.c ∣ X i - F (X i) := by
      refine ⟨C ((Free.chooseBasis ℂ L).repr r.z i), poly_ext fun x => ?_⟩
      rw [map_sub, AlgHom.comp_apply, lift_value,restrict_value,map_mul,linear_val]
      simp [atPt,proj_val]
    rw [map_mul,show p * X i - F p * F (X i) =
      p * (X i - F (X i)) + (p - F p) * F (X i) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_left hp _)

lemma factor_inv {p : Poly L} {n : ℕ} (hp : p ∈ invariantsDeg L (n+1))
    (hd : linearPoly r.c ∣ p) :
    ∃ q ∈ invariantsDeg L n, p = linearPoly r.c * q := by
  obtain ⟨q,rfl⟩ := hd
  have he : linearPoly r.c * homogeneousComponent n q = linearPoly r.c * q := by
    conv_rhs => rw [← homogeneousComponent_eq_self (invariant_iff.mp hp).1]
    conv_rhs => rw [← sum_homogeneousComponent q,Finset.mul_sum,map_sum]
    by_cases hn : n ∈ Finset.range (q.totalDegree + 1)
    · rw [Finset.sum_eq_single_of_mem n hn]
      · exact (homogeneousComponent_eq_self (by
          rw [add_comm]; exact (linear_hom _).mul (homogeneousComponent_isHomogeneous _ _))).symm
      intro j _ hj
      rw [homogeneousComponent_of_mem ((linear_hom _).mul
        (homogeneousComponent_isHomogeneous _ _)),if_neg (by omega)]
    · simp only [Finset.mem_range] at hn
      rw [homogeneousComponent_eq_zero _ _ (by omega),mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      rw [homogeneousComponent_of_mem ((linear_hom _).mul
        (homogeneousComponent_isHomogeneous _ _)),if_neg (by omega)]
  refine ⟨q,invariant_iff.mpr ⟨?_,fun x y => ?_⟩,rfl⟩
  · exact (mul_left_cancel₀ r.coord_ne he) ▸ homogeneousComponent_isHomogeneous n q
  have ht := infAct_zero hp x
  rw [Derivation.leibniz, infAct_zero r.coord_inv, smul_zero,add_zero,smul_eq_mul] at ht
  rw [← infAct_value, (mul_eq_zero.mp ht).resolve_left r.coord_ne,map_zero]

end Degrees.CentralLine
end

namespace Degrees
open OMA.S_mo_496296 MvPolynomial Module LieAlgebra LieSubalgebra

def FreeValues (L : Type) [LieRing L] [LieAlgebra ℂ L] : Prop :=
  ∃ (ι : Type) (q : ι → Poly L) (w : ι → ℕ), Generates q w ∧
    ∀ y : ι → ℂ, ∃ x : L, ∀ i, atPt x (q i) = y i

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

omit [FiniteDimensional ℂ L] in
lemma FreeValues.polynomial (h : FreeValues L) : PolynomialInvariants L := by
  obtain ⟨ι,q,w,hg,hs⟩ := h
  refine ⟨ι,q,w,hg,algebraicIndependent_iff.mpr fun p hp => ?_⟩
  apply MvPolynomial.funext
  intro y
  obtain ⟨x,hx⟩ := hs y
  have he : (atPt x).comp (aeval q) = aeval y := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X,hx]
  change aeval y p = aeval y 0
  rw [← he,AlgHom.comp_apply,hp,map_zero,map_zero]

lemma CentralLine.extend (r : CentralLine L) (h : FreeValues r.K) : FreeValues L := by
  obtain ⟨ι,q,w,hg,hs⟩ := h
  let f : Option ι → Poly L := fun i => i.elim (linearPoly r.c) (r.lift ∘ q)
  let A := Algebra.adjoin ℂ (Set.range f)
  refine ⟨Option ι, f, fun i => i.elim 1 w, ⟨?_,?_,?_⟩,?_⟩
  · rintro (_ | i)
    · exact Nat.zero_lt_one
    exact hg.pos i
  · rintro (_ | i)
    · exact r.coord_inv
    exact r.lift_inv (hg.inv i)
  · have hle : Algebra.adjoin ℂ (Set.range q) ≤ A.comap r.lift := by
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact Algebra.subset_adjoin (Set.mem_range_self (f := f) (some i))
    intro n
    induction n with
    | zero =>
      intro p hp
      have he := homogeneousComponent_eq_self (invariant_iff.mp hp).1
      rw [homogeneousComponent_zero] at he
      rw [← he]
      exact A.algebraMap_mem _
    | succ n ih =>
      intro p hp
      have hr := restrict_invariant r.K hp
      have hm : r.lift (restriction r.K p) ∈ A := hle (hg.gen _ hr)
      obtain ⟨u,hu,he⟩ := r.factor_inv
        (Submodule.sub_mem _ hp (r.lift_inv hr)) (r.lift_dvd p)
      rw [sub_eq_iff_eq_add.mp he]
      exact A.add_mem (A.mul_mem (Algebra.subset_adjoin
        (Set.mem_range_self (f := f) none)) (ih hu)) hm
  intro y
  obtain ⟨x,hx⟩ := hs (fun i => y (some i))
  let t := x.val + y none • r.z
  have ht : r.c t = y none := by simp [t,r.zero,r.unit]
  have he : r.proj t = x := Subtype.ext (by rw [r.proj_val,ht]; exact add_sub_cancel_right _ _)
  refine ⟨t,?_⟩
  rintro (_ | i)
  · exact (linear_val _ _).trans ht
  · change atPt t (r.lift (q i)) = _
    rw [r.lift_value,he,hx]

lemma semisimple_values [IsKilling ℂ L] (x : L) [(engel ℂ x).IsCartanSubalgebra]
    (hc : ChevalleySurjective (engel ℂ x)) : FreeValues L := by
  have : HasCentralRadical ℂ L := hasCentralRadical_of_radical_le ℂ L (by rw [radical_eq_bot]; exact bot_le)
  obtain ⟨ι,hι,q,w,hg,hm⟩ := minimal_generators L
  let H := engel ℂ x
  have hi := independent_restriction H hc hg (irredundant_restriction hg hm x)
  have hf := finite_homogeneous (restriction H ∘ q) w hg.pos
    (fun i => (invariant_iff.mp (restrict_invariant H (hg.inv i))).1) (cartan_zero H hg)
  exact ⟨ι,q,w,hg,surj_of_slice q (restriction H) hi (Algebra.IsIntegral.of_finite _ _)⟩

end Degrees

namespace Degrees
open OMA.S_mo_496296 MvPolynomial Module LieAlgebra LieSubalgebra IsKilling

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [IsKilling ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]

lemma root_fixed {p : Poly H} (hp : WeylFixed H p)
    (a : LieModule.Weight ℂ H L) (ha : a.IsNonZero) (x : H) :
    atPt (x - a x • coroot a) p = atPt x p := by
  obtain ⟨h,e,f,ht,he,hf⟩ := exists_isSl2Triple_of_weight_isNonZero ha
  have hh := ht.h_eq_coroot ha he hf
  let r : RootPair H := ⟨a,coroot a,e,f,root_apply_coroot ha,ht.lie_e_f.trans hh,
    fun y => lie_eq_smul_of_mem_rootSpace he y,fun y => lie_eq_smul_of_mem_rootSpace hf y⟩
  exact hp r x

def RootExtension : Prop :=
  ∀ (n : ℕ) (p : Poly H), p.IsHomogeneous n →
    (∀ a : LieModule.Weight ℂ H L, a.IsNonZero → ∀ x : H,
      atPt (x - a x • coroot a) p = atPt x p) →
    ∃ q ∈ invariantsDeg L n, restriction H q = p

def SemisimpleExtension : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (x : L) [(engel ℂ x).IsCartanSubalgebra], RootExtension (engel ℂ x)

lemma values_by_dimension (hc : SemisimpleExtension) (n : ℕ) :
    ∀ (M : Type) [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M],
      finrank ℂ M = n → Separates M → FreeValues M := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ he hs
    by_cases hk : IsKilling ℂ M
    · obtain ⟨x,hx⟩ := exists_isCartanSubalgebra_engel ℂ M
      apply semisimple_values x
      exact fun d p hh hp => hc M x d p hh (root_fixed _ hp)
    obtain ⟨r⟩ := line_of_degenerate hs hk
    exact r.extend (ih _ (r.smaller.trans_eq he) r.K rfl (r.inherit_separation hs))

theorem polynomial_of_extension (hc : SemisimpleExtension)
    (M : Type) [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M]
    [HasCentralRadical ℂ M] : PolynomialInvariants M :=
  (values_by_dimension hc _ M rfl separates_of_reductive).polynomial

theorem semisimple_reduction (hc : SemisimpleExtension) :
    type_of% @OMA.S_mo_496296.main :=
  polynomial_reduction (polynomial_of_extension hc)

end Degrees

namespace Degrees.RootPair
open OMA.S_mo_496296 MvPolynomial Module LieAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {H : LieSubalgebra ℂ L} (r : RootPair H)

lemma nonzero : linearPoly r.a ≠ 0 := by
  intro hz
  have h := linear_val r.a r.h
  rw [hz,map_zero,r.two] at h
  norm_num at h

lemma negates : r.pull (linearPoly r.a) = -linearPoly r.a := by
  apply poly_ext
  intro x
  rw [pull_at,map_neg,linear_val,linear_val,flip,map_sub,map_smul,smul_eq_mul,r.two]
  ring

lemma pull_dir (p : Poly H) :
    dir r.h (r.pull p) = -r.pull (dir r.h p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [pull]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add,neg_add]
  | mul_X p i hp =>
    have he : dir r.h (r.pull (X i)) = -r.pull (dir r.h (X i)) := by
      rw [pull,aeval_X,map_sub,dir_X,Derivation.leibniz,dir_linear,diff_C,
        smul_zero,zero_add,smul_eq_mul,r.two,aeval_C,algebraMap_eq]
      rw [← map_mul,← map_sub,← map_neg]
      congr 1
      ring
    rw [map_mul,Derivation.leibniz,hp,he,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
    ring

lemma specific_divisor (p : Poly H) : linearPoly r.a ∣ r.pull p - p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [pull]
  | add p q hp hq => rw [map_add,add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    have hx : linearPoly r.a ∣ r.pull (X i) - X i := by
      rw [pull,aeval_X,sub_right_comm,sub_self,zero_sub]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    rw [map_mul,show r.pull p * r.pull (X i) - p * X i =
      r.pull p * (r.pull (X i) - X i) + (r.pull p - p) * X i by ring]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_left hp _)

lemma radial_divide {p : Poly H} (hp : r.pull p = p) :
    ∃ q : Poly H, dir r.h p = linearPoly r.a * q ∧ r.pull q = q := by
  have he : r.pull (dir r.h p) = -dir r.h p := by
    have hh := r.pull_dir p
    rw [hp] at hh
    exact (neg_neg _).symm.trans (congrArg Neg.neg hh.symm)
  obtain ⟨u,hu⟩ := r.specific_divisor (dir r.h p)
  rw [he] at hu
  let q := C (-(2 : ℂ)⁻¹) * u
  have hd : dir r.h p = linearPoly r.a * q := by
    unfold q
    rw [mul_left_comm,← hu,sub_eq_add_neg,← neg_add,← two_mul]
    have hm : C (-(2 : ℂ)⁻¹) * (-2) = (1 : Poly H) := by
      rw [show (-2 : Poly H) = C (-2) by rw [map_neg,show (2 : ℂ) = 1+1 by norm_num,map_add,map_one,one_add_one_eq_two],← map_mul]
      norm_num
    rw [← neg_mul,← mul_assoc,hm,one_mul]
  refine ⟨_,hd,?_⟩
  apply mul_left_cancel₀ r.nonzero
  rw [hd,map_mul,r.negates,neg_mul,neg_inj] at he
  exact he

end Degrees.RootPair

namespace Degrees
open MvPolynomial Module LieAlgebra LieModule IsKilling

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [IsKilling ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
    (a b : Weight ℂ H L)

lemma root_poly_ne (ha : a.IsNonZero) : linearPoly (a : Dual ℂ H) ≠ 0 := by
  intro hz
  have he := linear_val (a : Dual ℂ H) (coroot a)
  rw [hz,map_zero,Weight.toLinear_apply,root_apply_coroot ha] at he
  norm_num at he

lemma root_prime (ha : a.IsNonZero) : Prime (linearPoly (a : Dual ℂ H)) := by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one ((linear_hom _).totalDegree (root_poly_ne a ha))
  intro x hx
  apply isUnit_iff_ne_zero.mpr
  rintro rfl
  apply root_poly_ne a ha
  ext i
  rw [coeff_zero]
  exact zero_dvd_iff.mp (hx i)

lemma root_dvd (ha : a.IsNonZero) (hb : b.IsNonZero)
    (hd : linearPoly (a : Dual ℂ H) ∣ linearPoly (b : Dual ℂ H)) :
    b = -a ∨ b = a := by
  obtain ⟨u,hu⟩ := hd
  have hn : u ≠ 0 := fun hz => root_poly_ne b hb (by rw [hu,hz,mul_zero])
  have hdg := (linear_hom _).totalDegree (root_poly_ne b hb)
  rw [hu,totalDegree_mul_of_isDomain (root_poly_ne a ha) hn,
    (linear_hom _).totalDegree (root_poly_ne a ha)] at hdg
  rw [totalDegree_eq_zero_iff_eq_C.mp (show u.totalDegree = 0 by omega)] at hu
  apply eq_neg_or_eq_of_eq_smul a b hb (coeff 0 u)
  funext x
  have he := congrArg (atPt x) hu
  rw [map_mul,linear_val,linear_val,mul_comm] at he
  simpa [atPt,Weight.toLinear_apply] using he

omit [IsKilling ℂ L] in
lemma root_induction (U : Submodule ℂ L) (h₀ : ∀ h : H, h.val ∈ U)
    (h₁ : ∀ c : Weight ℂ H L, c.IsNonZero → ∀ y ∈ rootSpace H c, y ∈ U) :
    U = ⊤ := by
  apply top_unique
  rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top' ℂ H L)]
  refine iSup_le fun c y hy => ?_
  by_cases hc : c.IsZero
  · change y ∈ rootSpace H c at hy
    rw [hc.eq,rootSpace_zero_eq] at hy
    exact h₀ ⟨y,hy⟩
  exact h₁ c hc y hy

lemma root_multiple (ha : a.IsNonZero) {e y : L} (he : e ∈ rootSpace H a)
    (hn : e ≠ 0) (hy : y ∈ rootSpace H a) : ∃ t : ℂ, t • e = y := by
  let v : rootSpace H a := ⟨e,he⟩
  have hv : v ≠ 0 := fun h => hn (congrArg Subtype.val h)
  have h := (finrank_eq_one_iff_of_nonzero v hv).mp (finrank_rootSpace_eq_one a ha)
  have hm : (⟨y,hy⟩ : rootSpace H a) ∈ Submodule.span ℂ {v} := by
    rw [h]; exact Submodule.mem_top
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨t,congrArg Subtype.val ht⟩

lemma root_directions (ha : a.IsNonZero) :
    ∃ r : RootPair H, r.a = (a : Dual ℂ H) ∧ r.h = coroot a ∧
      ∀ U : Submodule ℂ L, (∀ h : H, h.val ∈ U) → r.e ∈ U → r.f ∈ U →
        (∀ c : Weight ℂ H L, c.IsNonZero →
          ¬ linearPoly r.a ∣ linearPoly (c : Dual ℂ H) →
          ∀ y ∈ rootSpace H c, y ∈ U) → U = ⊤ := by
  obtain ⟨h,e,f,ht,he,hf⟩ := exists_isSl2Triple_of_weight_isNonZero ha
  let r : RootPair H := ⟨a,coroot a,e,f,root_apply_coroot ha,
    ht.lie_e_f.trans (ht.h_eq_coroot ha he hf),
    fun y => lie_eq_smul_of_mem_rootSpace he y,fun y => lie_eq_smul_of_mem_rootSpace hf y⟩
  refine ⟨r,rfl,rfl,fun U h₀ h₁ h₂ h₃ => root_induction (H := H) U h₀ ?_⟩
  intro c hc y hy
  by_cases hd : linearPoly r.a ∣ linearPoly (c : Dual ℂ H)
  · rcases root_dvd a c ha hc hd with rfl | rfl
    · obtain ⟨t,rfl⟩ := root_multiple _ hc hf ht.f_ne_zero hy
      exact U.smul_mem t h₂
    · obtain ⟨t,rfl⟩ := root_multiple _ hc he ht.e_ne_zero hy
      exact U.smul_mem t h₁
  exact h₃ c hc hd y hy

end Degrees

noncomputable section
namespace Degrees.Jet
open OMA.S_mo_496296 Module LieAlgebra LieModule IsKilling MvPolynomial

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

abbrev Form (H : LieSubalgebra ℂ L) := List L → Poly H

def ins (x : L) (T : Form H) : Form H := fun l => T (x :: l)

def act (x : L) (T : Form H) : Form H
  | [] => 0
  | v :: l => T (⁅x,v⁆ :: l) + act x (ins v T) l

structure Good (T : Form H) : Prop where
  sym : ∀ {l m : List L}, l.Perm m → T l = T m
  add : ∀ x y l, T ((x+y) :: l) = T (x :: l) + T (y :: l)
  sm : ∀ (c : ℂ) x l, T ((c • x) :: l) = c • T (x :: l)

variable {T U : Form H}

lemma Good.ins (g : Good T) (v : L) : Good (ins v T) where
  sym h := g.sym (h.cons v)
  add x y l := by
    unfold Jet.ins
    rw [g.sym (.swap _ _ _), g.add,g.sym (.swap v x l),g.sym (.swap v y l)]
  sm c x l := by
    unfold Jet.ins
    rw [g.sym (.swap _ _ _),g.sm,g.sym (.swap v x l)]

def Good.lin (g : Good T) (l : List L) : L →ₗ[ℂ] Poly H :=
  ⟨⟨fun x => T (x :: l), fun x y => g.add x y l⟩,fun c x => g.sm c x l⟩

lemma Good.zero (g : Good T) (l) : T (0 :: l) = 0 := map_zero (g.lin l)

lemma Good.neg (g : Good T) (v l) : T (-v :: l) = -T (v :: l) := map_neg (g.lin l) v

lemma act_add (x : L) (T U : Form H) (l) :
    act x (T+U) l = act x T l + act x U l := by
  induction l generalizing T U with
  | nil => simp [act]
  | cons v l ih =>
    rw [act,act,act,show ins v (T+U) = ins v T + ins v U from rfl, ih,Pi.add_apply]
    abel

lemma act_map (x : L) (T U : Form H) (f : Poly H →ₗ[ℂ] Poly H)
    (he : ∀ l, T l = f (U l)) (l) : act x T l = f (act x U l) := by
  induction l generalizing T U with
  | nil => simp [act]
  | cons v l ih =>
    rw [act,act,map_add,he,ih (ins v T) (ins v U) (fun m => he (v :: m))]

lemma act_mul (x : L) (T U : Form H) (p : Poly H)
    (he : ∀ l, p * T l = U l) (l) : p * act x T l = act x U l :=
  (act_map x U T (LinearMap.mul ℂ _ p) (fun m => (he m).symm) l).symm

lemma Good.action (g : Good T) (x : L) : Good (act x T) where
  sym {l m} h := by
    induction h generalizing T with
    | nil => rfl
    | cons v h ih => rw [act,act,g.sym (h.cons _),ih (g.ins v)]
    | swap v w l =>
      have he : Jet.ins v (Jet.ins w T) = Jet.ins w (Jet.ins v T) :=
        funext fun _ => g.sym (.swap _ _ _)
      simp only [act, he]
      unfold Jet.ins
      rw [g.sym (.swap _ _ _),g.sym (.swap ⁅x,v⁆ w l)]
      abel
    | trans _ _ ih jh => exact (ih g).trans (jh g)
  add v w l := by
    rw [act,act,act,lie_add,g.add,
      show Jet.ins (v+w) T = Jet.ins v T + Jet.ins w T from funext (g.add v w),act_add]
    abel
  sm c v l := by
    rw [act,act,lie_smul,g.sm,smul_add]
    exact congrArg (_ + ·) (act_map x _ (Jet.ins v T) (c • LinearMap.id)
      (fun m => g.sm c v m) l)

def Good.byX (g : Good T) (l : List L) : L →ₗ[ℂ] Poly H where
  toFun x := act x T l
  map_add' x y := by
    induction l generalizing T with
    | nil => simp [act]
    | cons v l ih =>
      rw [act,act,act,add_lie,g.add,ih (g.ins v)]
      abel
  map_smul' c x := by
    induction l generalizing T with
    | nil => simp [act]
    | cons v l ih => rw [act,act,smul_lie,g.sm,ih (g.ins v),RingHom.id_apply,smul_add]

lemma comm (g : Good T) (x y : L) (l) :
    act x (act y T) l + act ⁅x,y⁆ T l = act y (act x T) l := by
  induction l generalizing T with
  | nil => simp [act]
  | cons v l ih =>
    have h (a : L) : ins v (act a T) = ins ⁅a,v⁆ T + act a (ins v T) := by
      funext m; rw [ins,act]; rfl
    simp only [act,h,act_add]
    rw [lie_lie,sub_eq_add_neg,g.add,g.neg,← ih (g.ins v)]
    abel

end Degrees.Jet
end

noncomputable section
namespace Degrees.Jet
open OMA.S_mo_496296 Module LieAlgebra LieModule IsKilling MvPolynomial

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

lemma glue {ι V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (B : ι → Submodule ℂ V) (hi : iSupIndep B) (hs : iSup B = ⊤)
    (f : ∀ i, B i →ₗ[ℂ] W) :
    ∃ F : V →ₗ[ℂ] W, ∀ i (v : B i), F v = f i v := by
  classical
  have h := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi hs
  have hb : Function.Bijective (DirectSum.coeLinearMap B) := h
  refine ⟨(DirectSum.toModule ℂ ι W f).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap B) hb).symm.toLinearMap, ?_⟩
  intro i v
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,← DirectSum.coeLinearMap_of B i v,
    LinearEquiv.ofBijective_symm_apply_apply]
  exact DirectSum.toModule_lof ℂ (M := fun i => ↥(B i)) (φ := f) i v

def direction (p : Poly L) : L →ₗ[ℂ] Poly L where
  toFun v := dir v p
  map_add' x y := by rw [dir_add, Derivation.add_apply]
  map_smul' c v := by
    have he : dir (c • v) = c • dir v := by
      apply derivation_ext
      intro i
      rw [dir_X,Derivation.smul_apply,dir_X,map_smul,Finsupp.smul_apply,smul_eq_mul,
        map_mul,C_mul']
    rw [he,Derivation.smul_apply,RingHom.id_apply]

variable [FiniteDimensional ℂ L]

lemma linear_inj (a b : Dual ℂ L) (h : ∀ x, a x = b x) :
    linearPoly a = linearPoly b := by
  apply poly_ext
  intro x
  rw [linear_val,linear_val,h]

lemma linear_zero : linearPoly (0 : Dual ℂ L) = 0 := by
  apply poly_ext
  intro x
  rw [linear_val,map_zero]; rfl

lemma linear_sum (a b : Dual ℂ L) :
    linearPoly (a+b) = linearPoly a + linearPoly b := by
  apply poly_ext
  intro x
  rw [linear_val,map_add,linear_val,linear_val]; rfl

lemma linear_minus (a : Dual ℂ L) :
    linearPoly (-a) = -linearPoly a := by
  apply poly_ext
  intro x
  rw [linear_val,map_neg,linear_val]; rfl

variable [IsKilling ℂ L] [H.IsCartanSubalgebra]

omit [FiniteDimensional ℂ L] [IsKilling ℂ L] in
lemma mem_of_eigen (a : Dual ℂ H) (v : L)
    (h : ∀ x : H, ⁅(x : L),v⁆ = a x • v) : v ∈ rootSpace H a := by
  apply (mem_genWeightSpace L (a : H → ℂ) v).mpr
  intro x
  refine ⟨1,?_⟩
  rw [pow_one,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply]
  exact sub_eq_zero.mpr (h x)

lemma cartan_comm (h k : H) : ⁅(h : L),(k : L)⁆ = 0 :=
  congrArg Subtype.val (trivial_lie_zero H H h k)

omit [IsKilling ℂ L] in
lemma roots_ind {P : L → Prop}
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (c : ℂ) x, P x → P (c • x))
    (hh : ∀ h : H, P h.val)
    (hr : ∀ a : Weight ℂ H L, a.IsNonZero → ∀ x ∈ rootSpace H a, P x)
    (v : L) : P v := by
  let U : Submodule ℂ L :=
    { carrier := {x | P x}
      zero_mem' := hz
      add_mem' := fun {x y} => ha x y
      smul_mem' := fun c x => hs c x }
  have he := root_induction (H := H) U hh hr
  change v ∈ U
  rw [he]
  exact Submodule.mem_top

end Degrees.Jet
end

noncomputable section
namespace Degrees.Jet
open OMA.S_mo_496296 Module LieAlgebra LieModule IsKilling MvPolynomial

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

variable [FiniteDimensional ℂ L] [IsKilling ℂ L] [H.IsCartanSubalgebra]
    {R T S : Form H}

def Balanced (T : Form H) := ∀ (h : H) l, act (h : L) T l = 0

structure Step (R T : Form H) : Prop where
  hor : ∀ (h : H) l, T (h.val :: l) = dir h (R l)
  root : ∀ a : Weight ℂ H L, a.IsNonZero → ∀ e ∈ rootSpace H a, ∀ l,
    linearPoly (a : Dual ℂ H) * T (e :: l) = act e R l

structure Pair (R T : Form H) : Prop where
  prev : Good R
  curr : Good T
  before : Balanced R
  bal : Balanced T
  link : Step R T

omit [IsKilling ℂ L] in
lemma Step.eigen (s : Step R T) (g : Good R) (t : Good T) (b : Balanced R)
    (a : Dual ℂ H) {e : L} (he : e ∈ rootSpace H a) (l) :
    linearPoly a * T (e :: l) = act e R l := by
  by_cases hz : e = 0
  · subst e
    rw [t.zero,mul_zero]
    exact (map_zero (g.byX l)).symm
  by_cases ha : (a : H → ℂ) = 0
  · rw [ha,rootSpace_zero_eq] at he
    rw [show a = 0 from LinearMap.ext (fun x => congrFun ha x),linear_zero,zero_mul]
    exact (b ⟨e,he⟩ l).symm
  have hn : genWeightSpace L (a : H → ℂ) ≠ ⊥ := by
    intro h
    change e ∈ genWeightSpace L (a : H → ℂ) at he
    rw [h] at he
    exact hz he
  let w : Weight ℂ H L := ⟨a,hn⟩
  rw [linear_inj a (w : Dual ℂ H) (fun _ => rfl)]
  exact s.root w ha e he l

lemma Pair.mixed (s : Pair R T) (a : Weight ℂ H L) (ha : a.IsNonZero)
    {e : L} (he : e ∈ rootSpace H a) (h : H) (l) :
    act e T (h.val :: l) = linearPoly (a : Dual ℂ H) * dir h (T (e :: l)) := by
  have hd := congrArg (dir h) (s.link.root a ha e he l)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dir_linear,mul_comm _ (C _),
    C_mul',Weight.toLinear_apply] at hd
  rw [act,← lie_skew e h.val,show ⁅h.val,e⁆ = a h • e from lie_eq_smul_of_mem_rootSpace he h,s.curr.neg,s.curr.sm,
    act_map e (ins h.val T) R (dir h).toLinearMap (s.link.hor h)]
  change -(a h • T (e :: l)) + dir h (act e R l) = _
  rw [← hd]
  abel

end Degrees.Jet
end

noncomputable section
namespace Degrees.Jet
open OMA.S_mo_496296 Module LieAlgebra LieModule IsKilling MvPolynomial

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

variable [FiniteDimensional ℂ L] [IsKilling ℂ L] [H.IsCartanSubalgebra]
    {R T S : Form H}

omit [IsKilling ℂ L] in
lemma Pair.cross (s : Pair R T) (a b : Weight ℂ H L)
    (ha : a.IsNonZero) (hb : b.IsNonZero)
    {e v : L} (he : e ∈ rootSpace H a) (hv : v ∈ rootSpace H b) (l) :
    linearPoly (b : Dual ℂ H) * act e T (v :: l) =
    linearPoly (a : Dual ℂ H) * act v T (e :: l) := by
  let A : Dual ℂ H := a
  let B : Dual ℂ H := b
  have hm := lie_mem_genWeightSpace_of_mem_genWeightSpace (M := L)
    (χ₁ := (a : H → ℂ)) (χ₂ := (b : H → ℂ)) (x := e) (m := v) he hv
  have h := s.link.eigen s.prev s.curr s.before (A+B) (e := ⁅e,v⁆) hm l
  rw [linear_sum,add_mul] at h
  have hv' := act_mul e (ins v T) (act v R) (linearPoly B) (s.link.root b hb v hv) l
  have he' := act_mul v (ins e T) (act e R) (linearPoly A) (s.link.root a ha e he) l
  change linearPoly B * act e T (v :: l) = linearPoly A * act v T (e :: l)
  rw [act,act,mul_add,mul_add,← lie_skew v e,s.curr.neg,mul_neg,hv',he',
    ← comm s.prev e v l,← h]
  abel

end Degrees.Jet
end

noncomputable section
namespace Degrees.Jet
open OMA.S_mo_496296 Module LieAlgebra LieModule IsKilling MvPolynomial

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

variable [FiniteDimensional ℂ L] [IsKilling ℂ L] [H.IsCartanSubalgebra]
    {R T S : Form H}

def Pure (r : RootPair H) (l : List L) := ∀ v ∈ l, v = r.e ∨ v = r.f

def Fixed (p : Poly H) (T : Form H) :=
  ∀ r : RootPair H, r.pull p = p → ∀ l, Pure r l → r.pull (T l) = T l

def Factor (r : RootPair H) (u : Poly H) :=
  ∃ q, u = linearPoly r.a * q ∧ r.pull q = q

omit [IsKilling ℂ L] [H.IsCartanSubalgebra] in
lemma Factor.plus {r : RootPair H} {u v} (hu : Factor r u) (hv : Factor r v) :
    Factor r (u+v) := by
  obtain ⟨q,rfl,hq⟩ := hu
  obtain ⟨w,rfl,hw⟩ := hv
  exact ⟨q+w,(mul_add _ _ _).symm,by rw [map_add,hq,hw]⟩

omit [IsKilling ℂ L] [H.IsCartanSubalgebra] in
lemma Factor.minus {r : RootPair H} {u} (hu : Factor r u) : Factor r (-u) := by
  obtain ⟨q,rfl,hq⟩ := hu
  exact ⟨-q,(mul_neg _ _).symm,by rw [map_neg,hq]⟩

omit [IsKilling ℂ L] [H.IsCartanSubalgebra] in
lemma Factor.fixed {r : RootPair H} {u} (hu : Factor r u) {q}
    (he : linearPoly r.a * q = u) : r.pull q = q := by
  obtain ⟨w,hw,hw'⟩ := hu
  rwa [mul_left_cancel₀ r.nonzero (he.trans hw)]

omit [IsKilling ℂ L] in
lemma Pair.radial (s : Pair R T) {p} (f : Fixed p R)
    (r : RootPair H) (hp : r.pull p = p) (x : L) (hx : x = r.e ∨ x = r.f)
    (l : List L) (hl : Pure r l) : Factor r (act x T l) := by
  have hz : Factor r 0 := ⟨0,by rw [mul_zero],map_zero _⟩
  suffices ∀ m : List L, Pure r m → Factor r (act x (fun k => T (m ++ k)) l) from
    this [] (by simp [Pure])
  induction l with
  | nil => exact fun _ _ => hz
  | cons v l ih =>
    intro m hm
    have hv := hl v (.head _)
    have ht : Pure r l := fun y hy => hl y (.tail _ hy)
    rw [act]
    apply Factor.plus
    · rw [s.curr.sym List.perm_middle]
      have hu : Pure r (m ++ l) := by
        intro y hy
        exact (List.mem_append.mp hy).elim (hm y) (ht y)
      have hh : Factor r (T (r.h.val :: (m ++ l))) := by
        rw [s.link.hor]
        exact r.radial_divide (f r hp _ hu)
      rcases hx with rfl | rfl <;> rcases hv with rfl | rfl
      · rw [lie_self,s.curr.zero]; exact hz
      · rw [r.bracket]; exact hh
      · rw [← lie_skew r.f r.e,r.bracket,s.curr.neg]; exact hh.minus
      · rw [lie_self,s.curr.zero]; exact hz
    · have hm' : Pure r (m ++ [v]) := by
        intro y hy
        rcases List.mem_append.mp hy with h | h
        · exact hm y h
        · rw [List.mem_singleton.mp h]; exact hv
      change Factor r (act x (fun k => T (m ++ v :: k)) l)
      simpa only [List.append_assoc,List.singleton_append] using ih ht _ hm'

omit [IsKilling ℂ L] in
lemma Pair.fixed_next (s : Pair R T) {p} (f : Fixed p R)
    (gs : Good S) (link : Step T S) (hn : S [] = 0) : Fixed p S := by
  intro r hp l hl
  cases l with
  | nil => rw [hn,map_zero]
  | cons v l =>
    have hv := hl v (.head _)
    have hf := s.radial f r hp v hv l (fun _ h => hl _ (.tail _ h))
    rcases hv with rfl | rfl
    · exact hf.fixed (link.eigen s.curr gs s.bal r.a (mem_of_eigen _ _ r.pos) l)
    · have he := link.eigen s.curr gs s.bal (-r.a) (mem_of_eigen _ _ r.neg) l
      rw [linear_minus,neg_mul,neg_eq_iff_eq_neg] at he
      exact hf.minus.fixed he

end Degrees.Jet
end

noncomputable section
namespace Degrees.Jet
open OMA.S_mo_496296 Module LieAlgebra LieModule IsKilling MvPolynomial

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

variable [FiniteDimensional ℂ L] [IsKilling ℂ L] [H.IsCartanSubalgebra]
    {R T S : Form H}

set_option maxHeartbeats 600000 in
lemma Pair.divide (s : Pair R T) {p} (f : Fixed p R)
    (inv : ∀ a : Weight ℂ H L, a.IsNonZero → ∀ x : H,
      atPt (x - a x • coroot a) p = atPt x p)
    (a : Weight ℂ H L) (ha : a.IsNonZero) (x : L) (hx : x ∈ rootSpace H a) (l) :
    linearPoly (a : Dual ℂ H) ∣ act x T l := by
  obtain ⟨r,hr,hh,ind⟩ := root_directions a ha
  have hp : r.pull p = p := by
    apply poly_ext
    intro y
    rw [r.pull_at,RootPair.flip,hr,hh,Weight.toLinear_apply,inv a ha]
  have he : r.e ∈ rootSpace H a := by
    have h := mem_of_eigen r.a _ r.pos
    rw [hr] at h
    exact h
  have hn : r.e ≠ 0 := by
    intro hz
    have hz' := r.bracket
    rw [hz,zero_lie] at hz'
    have h : r.h = 0 := Subtype.ext hz'.symm
    have h' := r.two
    rw [h,map_zero] at h'
    norm_num at h'
  obtain ⟨c,rfl⟩ := root_multiple a ha he hn hx
  rw [show act (c • r.e) T l = c • act r.e T l from map_smul (s.curr.byX l) c r.e,← C_mul']
  apply dvd_mul_of_dvd_right
  let F := act r.e T
  have g : Good F := s.curr.action r.e
  let A := linearPoly (a : Dual ℂ H)
  suffices ∀ m : List L, Pure r m → A ∣ F (m ++ l) from this [] (by simp [Pure])
  induction l with
  | nil =>
    intro m hm
    rw [List.append_nil]
    obtain ⟨u,hu,_⟩ := s.radial f r hp r.e (.inl rfl) m hm
    rw [hr] at hu
    exact ⟨u,hu⟩
  | cons v l ih =>
    intro m hm
    let U := (Ideal.span {A}).restrictScalars ℂ
    let W := U.comap (g.lin (m ++ l))
    have pureMem (y : L) (hy : y = r.e ∨ y = r.f) : y ∈ W := by
      change F (y :: (m ++ l)) ∈ Ideal.span {A}
      rw [Ideal.mem_span_singleton,g.sym List.perm_middle.symm]
      have hm' : Pure r (m ++ [y]) := by
        intro z hz
        rcases List.mem_append.mp hz with h | h
        · exact hm z h
        rw [List.mem_singleton.mp h]; exact hy
      simpa only [List.append_assoc,List.singleton_append] using ih _ hm'
    have hw : W = ⊤ := by
      refine ind W ?_ (pureMem _ (.inl rfl)) (pureMem _ (.inr rfl)) ?_
      · intro h
        change act r.e T (h.val :: (m ++ l)) ∈ Ideal.span {A}
        rw [Ideal.mem_span_singleton,s.mixed a ha he]
        exact dvd_mul_right _ _
      · intro b hb hab y hy
        rw [hr] at hab
        change act r.e T (y :: (m ++ l)) ∈ Ideal.span {A}
        rw [Ideal.mem_span_singleton]
        apply ((root_prime a ha).dvd_or_dvd ?_).resolve_left hab
        rw [s.cross a b ha hb he hy]
        exact dvd_mul_right _ _
    have hv : v ∈ W := hw.symm ▸ Submodule.mem_top
    change F (v :: (m ++ l)) ∈ Ideal.span {A} at hv
    rw [Ideal.mem_span_singleton] at hv
    rw [g.sym List.perm_middle]
    exact hv

end Degrees.Jet
end

noncomputable section
namespace Degrees.Jet
open OMA.S_mo_496296 Module LieAlgebra LieModule IsKilling MvPolynomial

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

variable [FiniteDimensional ℂ L] [IsKilling ℂ L] [H.IsCartanSubalgebra]
    {R T S : Form H}

set_option maxHeartbeats 600000 in
lemma linear_step (g : Good T)
    (dvd : ∀ a : Weight ℂ H L, a.IsNonZero → ∀ x ∈ rootSpace H a, ∀ l,
      linearPoly (a : Dual ℂ H) ∣ act x T l) (l : List L) :
    ∃ F : L →ₗ[ℂ] Poly H, (∀ h : H, F h.val = dir h (T l)) ∧
      ∀ a : Weight ℂ H L, a.IsNonZero → ∀ x ∈ rootSpace H a,
        linearPoly (a : Dual ℂ H) * F x = act x T l := by
  classical
  let B := fun a : H → ℂ => (rootSpace H a).toSubmodule
  have localMap (a : H → ℂ) :
      ∃ f : B a →ₗ[ℂ] Poly H,
        (∀ (y : B a) (h : H), a = 0 → y.val = h.val → f y = dir h (T l)) ∧
        ∀ (w : Weight ℂ H L), w.IsNonZero → (w : H → ℂ) = a → ∀ y : B a,
          linearPoly (w : Dual ℂ H) * f y = act y.val T l := by
    by_cases hz : a = 0
    · subst a
      have hm (y : B 0) : y.val ∈ H := by
        have h : y.val ∈ rootSpace H 0 := y.property
        rwa [rootSpace_zero_eq] at h
      let j : B 0 →ₗ[ℂ] H := ⟨⟨fun y => ⟨y.val,hm y⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩
      refine ⟨(direction (T l)).comp j,fun y h _ he => ?_,fun w hw he => (hw he).elim⟩
      rw [LinearMap.comp_apply, show j y = h from Subtype.ext he]
      rfl
    by_cases hb : genWeightSpace L a = ⊥
    · refine ⟨0,fun _ _ he => (hz he).elim,?_⟩
      intro w _ hw
      have h : genWeightSpace L (w : H → ℂ) ≠ ⊥ := w.genWeightSpace_ne_bot'
      exact (h (by rw [hw,hb])).elim
    let w : Weight ℂ H L := ⟨a,hb⟩
    let A := linearPoly (w : Dual ℂ H)
    have hn : A ≠ 0 := root_poly_ne w hz
    choose f hf using fun y : B a => dvd w hz y.val y.property l
    let G := (g.byX l).comp (B a).subtype
    have h (y : B a) : A * f y = G y := (hf y).symm
    let F : B a →ₗ[ℂ] Poly H :=
      { toFun := f
        map_add' := fun x y => mul_left_cancel₀ hn (by rw [mul_add,h,h,h,map_add])
        map_smul' := fun c x => mul_left_cancel₀ hn (by
          rw [RingHom.id_apply,mul_smul_comm,h,h,map_smul]) }
    refine ⟨F,fun _ _ he => (hz he).elim,?_⟩
    intro b _ he y
    have he' : b = w := Weight.ext_iff'.mp he
    subst b
    exact h y
  choose f hf using localMap
  obtain ⟨F,hF⟩ := glue B
    (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace ℂ H L))
    (LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top ℂ H L)) f
  refine ⟨F,fun h => ?_,fun a ha x hx => ?_⟩
  · have hm : h.val ∈ rootSpace H 0 := by rw [rootSpace_zero_eq]; exact h.property
    exact (hF 0 ⟨h.val,hm⟩).trans ((hf 0).1 _ h rfl rfl)
  · rw [show F x = f a ⟨x,hx⟩ from hF a ⟨x,hx⟩]
    exact (hf a).2 a ha rfl _

end Degrees.Jet
end

noncomputable section
namespace Degrees.Jet
open OMA.S_mo_496296 Module LieAlgebra LieModule IsKilling MvPolynomial

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

variable [FiniteDimensional ℂ L] [IsKilling ℂ L] [H.IsCartanSubalgebra]
    {R T S : Form H}

structure Head (S : Form H) : Prop where
  add : ∀ x y l, S ((x+y) :: l) = S (x :: l) + S (y :: l)
  sm : ∀ (c : ℂ) x l, S ((c • x) :: l) = c • S (x :: l)

omit [FiniteDimensional ℂ L] [IsKilling ℂ L] [H.IsCartanSubalgebra] in
lemma Head.zero (f : Head S) (l) : S (0 :: l) = 0 := by
  simpa using f.sm 0 0 l

omit [IsKilling ℂ L] in
lemma Head.ext (f : Head S) {U : Form H} (g : Head U)
    (hh : ∀ h : H, ins h.val S = ins h.val U)
    (hr : ∀ a : Weight ℂ H L, a.IsNonZero → ∀ x ∈ rootSpace H a, ins x S = ins x U)
    (v : L) : ins v S = ins v U := by
  refine roots_ind (H := H) (P := fun x => ins x S = ins x U) ?_ ?_ ?_ hh hr v
  · funext l; rw [ins,ins,f.zero,g.zero]
  · intro x y hx hy
    funext l
    rw [ins,ins,f.add,g.add]
    exact congrArg₂ (· + ·) (congrFun hx l) (congrFun hy l)
  · intro c x hx
    funext l
    rw [ins,ins,f.sm,g.sm]
    exact congrArg (c • ·) (congrFun hx l)

lemma Step.tail (s : Step T S) (g : Good T) (f : Head S) (v : L) : Good (ins v S) := by
  refine roots_ind (H := H) (P := fun x => Good (ins x S)) ?_ ?_ ?_ ?_ ?_ v
  · exact ⟨fun _ => by simp only [ins,f.zero], fun _ _ _ => by simp [ins,f.zero],
      fun _ _ _ => by simp [ins,f.zero]⟩
  · intro x y hx hy
    rw [show ins (x+y) S = ins x S + ins y S from funext (f.add x y)]
    refine ⟨fun h => ?_,fun a b l => ?_,fun c a l => ?_⟩
    · simp only [Pi.add_apply,hx.sym h,hy.sym h]
    · simp only [Pi.add_apply,hx.add,hy.add]; abel
    · simp only [Pi.add_apply,hx.sm,hy.sm,smul_add]
  · intro c x hx
    rw [show ins (c • x) S = c • ins x S from funext (f.sm c x)]
    refine ⟨fun h => ?_,fun a b l => ?_,fun d a l => ?_⟩
    · simp only [Pi.smul_apply,hx.sym h]
    · simp only [Pi.smul_apply,hx.add,smul_add]
    · simp only [Pi.smul_apply,hx.sm]; exact smul_comm _ _ _
  · intro h
    exact ⟨fun h' => by rw [ins,ins,s.hor,s.hor,g.sym h'],
      fun _ _ _ => by simp only [ins,s.hor,g.add,map_add],
      fun c x l => by simp only [ins,s.hor,g.sm]; exact map_smul (dir h).toLinearMap c _⟩
  · intro a ha x hx
    have h := s.root a ha x hx
    have gc := g.action x
    refine ⟨fun h' => ?_,fun u v l => ?_,fun c u l => ?_⟩
    · apply mul_left_cancel₀ (root_poly_ne a ha)
      rw [ins,ins,h,h,gc.sym h']
    · apply mul_left_cancel₀ (root_poly_ne a ha)
      simp only [ins,mul_add,h,gc.add]
    · apply mul_left_cancel₀ (root_poly_ne a ha)
      simp only [ins,mul_smul_comm,h,gc.sm]

end Degrees.Jet
end

noncomputable section
namespace Degrees.Jet
open OMA.S_mo_496296 Module LieAlgebra LieModule IsKilling MvPolynomial

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

variable [FiniteDimensional ℂ L] [IsKilling ℂ L] [H.IsCartanSubalgebra]
    {R T S : Form H}

omit [IsKilling ℂ L] in
lemma Head.swap (f : Head S) (x : L) (gx : Good (ins x S)) (l : List L)
    (hh : ∀ h : H, S (x :: h.val :: l) = S (h.val :: x :: l))
    (hr : ∀ a : Weight ℂ H L, a.IsNonZero → ∀ y ∈ rootSpace H a,
      S (x :: y :: l) = S (y :: x :: l)) (y : L) :
    S (x :: y :: l) = S (y :: x :: l) := by
  refine roots_ind (H := H) (P := fun z => ins x S (z :: l) = S (z :: x :: l))
    ?_ ?_ ?_ hh hr y
  · rw [gx.zero,f.zero]
  · intro u v hu hv
    rw [gx.add,f.add,hu,hv]
  · intro c u hu
    rw [gx.sm,f.sm,hu]

lemma Pair.good_next (s : Pair R T) (t : Step T S) (f : Head S) : Good S := by
  have tail := t.tail s.curr f
  have mix (h : H) (a : Weight ℂ H L) (ha : a.IsNonZero) (e : L)
      (he : e ∈ rootSpace H a) (l) : S (h.val :: e :: l) = S (e :: h.val :: l) := by
    apply mul_left_cancel₀ (root_poly_ne a ha)
    rw [t.hor,t.root a ha e he,s.mixed a ha he]
  have hswap (h : H) (y : L) (l) : S (h.val :: y :: l) = S (y :: h.val :: l) := by
    refine f.swap _ (tail _) l ?_ (fun a ha e he => mix h a ha e he l) y
    intro k
    rw [t.hor,t.hor,s.link.hor,s.link.hor,dir_comm]
  have rswap (a : Weight ℂ H L) (ha : a.IsNonZero) (e : L) (he : e ∈ rootSpace H a)
      (y : L) (l) : S (e :: y :: l) = S (y :: e :: l) := by
    refine f.swap _ (tail _) l (fun h => (mix h a ha e he l).symm) ?_ y
    intro b hb v hv
    apply mul_left_cancel₀ (root_poly_ne b hb)
    apply mul_left_cancel₀ (root_poly_ne a ha)
    rw [mul_left_comm,t.root a ha e he,t.root b hb v hv,s.cross a b ha hb he hv]
  refine ⟨?_,f.add,f.sm⟩
  intro l m h
  induction h with
  | nil => rfl
  | cons v h _ => exact (tail v).sym h
  | swap x y l =>
    exact f.swap y (tail y) l (fun h => (hswap h y l).symm)
      (fun a ha e he => (rswap a ha e he y l).symm) x
  | trans _ _ ih jh => exact ih.trans jh

omit [FiniteDimensional ℂ L] [H.IsCartanSubalgebra] [IsKilling ℂ L] in
lemma act_vanish (x : L) (h : ∀ l, T l = 0) (l) : act x T l = 0 := by
  induction l generalizing T with
  | nil => rfl
  | cons v l ih => rw [act,h,ih (T := ins v T) (fun m => h (v :: m)),zero_add]

lemma Step.next_bal (s : Step T S) (g : Good T) (u : Good S) (b : Balanced T) :
    Balanced S := by
  intro h l
  cases l with
  | nil => rfl
  | cons v l =>
    have z := u.action h.val
    refine roots_ind (H := H) (P := fun y => act h.val S (y :: l) = 0) (z.zero l)
      (fun x y hx hy => by rw [z.add,hx,hy,zero_add])
      (fun c x hx => by rw [z.sm,hx,smul_zero]) ?_ ?_ v
    · intro k
      rw [act,cartan_comm,u.zero,zero_add,
        act_map h.val (ins k.val S) T (dir k).toLinearMap (s.hor k),b,map_zero]
    intro a ha e he
    have hm : ⁅h.val,e⁆ ∈ rootSpace H a := by
      rw [show ⁅h.val,e⁆ = a h • e from lie_eq_smul_of_mem_rootSpace he h]
      exact (rootSpace H a).smul_mem _ he
    apply mul_left_cancel₀ (root_poly_ne a ha)
    rw [act,mul_add,s.root a ha _ hm,
      act_mul h.val (ins e S) (act e T) (linearPoly (a : Dual ℂ H)) (s.root a ha e he),
      add_comm,comm g,act_vanish e (b h),mul_zero]

end Degrees.Jet
end

noncomputable section
namespace Degrees.Jet
open OMA.S_mo_496296 Module LieAlgebra LieModule IsKilling MvPolynomial

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

variable [FiniteDimensional ℂ L] [IsKilling ℂ L] [H.IsCartanSubalgebra]
    {R T S : Form H}

def Invar (p : Poly H) :=
  ∀ a : Weight ℂ H L, a.IsNonZero → ∀ x : H,
    atPt (x - a x • coroot a) p = atPt x p

lemma advance {p} (inv : Invar p) (s : Pair R T) (fr : Fixed p R) :
    ∃ S, Pair T S ∧ Fixed p S := by
  choose F hF using linear_step s.curr (s.divide fr inv)
  let S : Form H := fun l => match l with
    | [] => 0
    | v :: m => F m v
  have f : Head S := ⟨fun x y l => map_add (F l) x y,fun c x l => map_smul (F l) c x⟩
  have t : Step T S :=
    ⟨fun h l => (hF l).1 h,fun a ha x hx l => (hF l).2 a ha x hx⟩
  have g := s.good_next t f
  exact ⟨S,⟨s.curr,g,s.bal,t.next_bal s.curr g s.bal,t⟩,s.fixed_next fr g t rfl⟩

lemma tower {p} (inv : Invar p) (n : ℕ) :
    ∃ R T : Form H, Pair R T ∧ Fixed p R ∧ Fixed p T ∧
      ∀ h : H, T (List.replicate n h.val) = (dir h)^[n] p := by
  induction n with
  | zero =>
    let T : Form H := fun l => match l with
      | [] => p
      | _ :: _ => 0
    have g : Good T := by
      refine ⟨?_,fun _ _ _ => (zero_add _).symm,fun _ _ _ => (smul_zero _).symm⟩
      intro l m h
      have he := h.length_eq
      cases l <;> cases m <;> first | rfl | simp at he
    have gz : Good (0 : Form H) :=
      ⟨fun _ => rfl,fun _ _ _ => (zero_add _).symm,fun _ _ _ => (smul_zero _).symm⟩
    have z (x : L) (l) : act x (0 : Form H) l = 0 := act_vanish x (fun _ => rfl) l
    have b : Balanced T := by
      intro h l
      cases l with
      | nil => rfl
      | cons v l =>
        rw [act,show ins v T = 0 from rfl,z,add_zero]
    have t : Step 0 T := by
      refine ⟨fun h l => (map_zero (dir h)).symm,?_⟩
      intro a ha x hx l
      rw [z,show T (x :: l) = 0 from rfl,mul_zero]
    refine ⟨0,T,⟨gz,g,fun h => z h.val,b,t⟩,fun r _ _ _ => map_zero _,?_,fun _ => rfl⟩
    intro r hp l _
    cases l
    · exact hp
    · exact map_zero _
  | succ n ih =>
    obtain ⟨R,T,s,fr,ft,h⟩ := ih
    obtain ⟨S,t,fs⟩ := advance inv s fr
    refine ⟨T,S,t,ft,fs,fun y => ?_⟩
    rw [List.replicate_succ,t.link.hor,h,Function.iterate_succ_apply']

omit [IsKilling ℂ L] in
lemma Pair.at_zero (s : Pair T S) (x : L) (l) : atPt 0 (act x T l) = 0 := by
  let F := (atPt (0 : H)).toLinearMap.comp (s.prev.byX l)
  change F x = 0
  refine roots_ind (H := H) (P := fun y => F y = 0) (map_zero F)
    (fun y z hy hz => by rw [map_add,hy,hz,zero_add])
    (fun c y hy => by rw [map_smul,hy,smul_zero]) ?_ ?_ x
  · intro h
    change atPt 0 (act h.val T l) = 0
    rw [s.before,map_zero]
  intro a ha v hv
  change atPt 0 (act v T l) = 0
  rw [← s.link.root a ha v hv,map_mul,linear_val,map_zero,zero_mul]

end Degrees.Jet
end

noncomputable section
namespace Degrees.Jet
open OMA.S_mo_496296 Module LieAlgebra LieModule IsKilling MvPolynomial

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

variable [FiniteDimensional ℂ L] {T : Form H}

def diag (T : Form H) : ℕ → Poly L
  | 0 => C (atPt 0 (T []))
  | n+1 => ∑ i, X i * diag (ins (Free.chooseBasis ℂ L i) T) n

lemma diag_hom (T : Form H) (n) : (diag T n).IsHomogeneous n := by
  induction n generalizing T with
  | zero => exact isHomogeneous_C _ _
  | succ n ih =>
    rw [diag]
    apply IsHomogeneous.sum
    intro i _
    rw [add_comm]
    exact (isHomogeneous_X _ _).mul (ih _)

lemma basis_eval (f : L →ₗ[ℂ] Poly H) (v : L) :
    (∑ i, (Free.chooseBasis ℂ L).repr v i * atPt 0 (f (Free.chooseBasis ℂ L i))) =
      atPt 0 (f v) := by
  conv_rhs => rw [← (Free.chooseBasis ℂ L).sum_repr v,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul]

lemma diag_eval (g : Good T) (y : L) (n) :
    atPt y (diag T n) = atPt 0 (T (List.replicate n y)) := by
  induction n generalizing T with
  | zero => simp [diag,atPt]
  | succ n ih =>
    rw [diag,map_sum,List.replicate_succ]
    refine Eq.trans ?_ (basis_eval (g.lin (List.replicate n y)) y)
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,ih (g.ins _)]
    simp only [atPt,aeval_X]
    rfl

lemma diag_deriv (g : Good T) (x y : L) (n) :
    adDeriv L x y (diag T n) = atPt 0 (act x T (List.replicate n y)) := by
  induction n generalizing T with
  | zero => rw [diag,deriv_C,List.replicate_zero,act,map_zero]
  | succ n ih =>
    let l := List.replicate n y
    let d := (g.action x).lin l - (g.lin l).comp (ad ℂ L x)
    have hd (v) : d v = act x (ins v T) l := by
      change act x T (v :: l) - T (⁅x,v⁆ :: l) = _
      rw [act,add_sub_cancel_left]
    rw [diag,map_sum,List.replicate_succ,act,map_add]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (basis_eval (g.lin l) ⁅x,y⁆)
      ((basis_eval d y).trans (congrArg (atPt 0) (hd y))))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [deriv_mul,deriv_X,diag_eval (g.ins _),ih (g.ins _),hd]
    simp only [atPt,aeval_X]
    rfl

end Degrees.Jet
end

noncomputable section
namespace Degrees.Jet
open OMA.S_mo_496296 Module LieAlgebra LieModule IsKilling MvPolynomial

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

variable [FiniteDimensional ℂ L] {n : ℕ} {p : Poly L}

lemma dir_expand (p : Poly L) (h : L) :
    dir h p = ∑ i, (Free.chooseBasis ℂ L).repr h i • pderiv i p := by
  change direction p h = _
  conv_lhs => rw [← (Free.chooseBasis ℂ L).sum_repr h,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,← dir_basis]
  rfl

lemma dir_hom (g : p.IsHomogeneous (n+1)) (h : L) :
    (dir h p).IsHomogeneous n := by
  rw [dir_expand]
  apply IsHomogeneous.sum
  intro i _
  rw [← mem_homogeneousSubmodule]
  apply Submodule.smul_mem
  rw [mem_homogeneousSubmodule]
  exact g.pderiv

lemma dir_euler (g : p.IsHomogeneous n) (h : L) :
    atPt h (dir h p) = (n : ℂ) * atPt h p := by
  have he := congrArg (atPt h) g.sum_X_mul_pderiv
  rw [dir_expand]
  simp only [map_sum,map_smul,smul_eq_mul,map_natCast,nsmul_eq_mul,map_mul,atPt,aeval_X] at he ⊢
  exact he

lemma iter_euler (g : p.IsHomogeneous n) (h : L) :
    atPt 0 ((dir h)^[n] p) = (n.factorial : ℂ) * atPt h p := by
  induction n generalizing p with
  | zero =>
    have he := homogeneousComponent_eq_self g
    rw [homogeneousComponent_zero] at he
    rw [← he]
    simp [atPt]
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih (dir_hom g h),dir_euler g,Nat.factorial_succ,
      Nat.cast_mul]
    ring

end Degrees.Jet
end

namespace Degrees.Jet
open OMA.S_mo_496296 LieAlgebra LieSubalgebra MvPolynomial

lemma extend (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [IsKilling ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] :
    RootExtension H := by
  intro n p hp inv
  obtain ⟨R,T,s,fr,_,h⟩ := tower (H := H) (p := p) inv n
  obtain ⟨S,t,_⟩ := advance inv s fr
  have hi : diag T n ∈ invariantsDeg L n := by
    refine invariant_iff.mpr ⟨diag_hom T n, fun x y => ?_⟩
    rw [diag_deriv s.curr,t.at_zero]
  refine ⟨_,(invariantsDeg L n).smul_mem (n.factorial : ℂ)⁻¹ hi,?_⟩
  apply poly_ext
  intro y
  rw [restrict_value,map_smul,diag_eval s.curr,h,iter_euler hp,smul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast n.factorial_ne_zero) _

theorem extension : SemisimpleExtension := by
  intro L _ _ _ _ x _
  exact extend L (engel ℂ x)

end Degrees.Jet

theorem OMA.P45proj_mo_496296.mainProof : type_of% @OMA.S_mo_496296.main :=
  Degrees.semisimple_reduction Degrees.Jet.extension

theorem OMA.solution : OMA.R_mo_496296_R1.H2 := by
  intro G _ _ _ _ K _ hK hz
  exact OMA.P45proj_mo_496296.mainProof G K hK hz
