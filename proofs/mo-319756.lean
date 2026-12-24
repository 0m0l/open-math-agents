import OMAStatements.S_mo_319756
import Mathlib

-- Problem: mo-319756
-- Upstream: https://mathoverflow.net/questions/319756
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_319756
namespace OMA.Aux_mo_319756

lemma validSteps : ∀ st ∈ resolutionSteps, st.valid := by
  simp only [resolutionSteps, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, StellarStep.valid]
  decide +kernel

lemma smooth (c : Cone3) (hc : c ∈ sigmaFan) : c.isSmoothInN := by
  change c ∈ [⟨rayE1, rayE2, rayV3⟩,
    ⟨rayE1, rayE3, rayV4⟩, ⟨rayE1, rayV3, rayV4⟩,
    ⟨rayE3, rayV3, rayV6⟩, ⟨rayE3, rayV4, rayV6⟩, ⟨rayV3, rayV4, rayV6⟩,
    chart1Cone, ⟨rayE2, rayV3, rayV7⟩, ⟨rayE2, rayV5, rayV7⟩,
    ⟨rayV3, rayV5, rayV7⟩, ⟨rayE2, rayV2, rayV5⟩, ⟨rayV3, rayV2, rayV5⟩,
    tauCone] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold Cone3.isSmoothInN inLattice9N inOctant <;> decide +kernel

lemma bounds (m : InvariantMonomial) :
    1 ≤ tauVal2 m ∧ 1 ≤ tauVal3 m ∧
    (tauStrictExp m).1 + (tauStrictExp m).2.1 + (tauStrictExp m).2.2 ≥ 2 := by
  have h := m.inv
  have g := m.nonzero
  simp only [tauStrictExp, tauVal1, tauVal2, tauVal3]
  omega

lemma transRatio {a b c p q s : Int} (hb : 0 < b)
    (ha : 0 < a) (hc : 0 < c) (h : p*b ≤ q*a) (g : q*c ≤ s*b) : p*c ≤ s*a := by
  apply le_of_mul_le_mul_right _ hb
  linarith [mul_le_mul_of_nonneg_right h hc.le, mul_le_mul_of_nonneg_right g ha.le]

lemma subdivide (t : StellarStep) (ht : t.valid) (cs : List Cone3)
    (h : FanCoversOctant cs) : FanCoversOctant (applyStellarStep t cs) := by
  intro x hx
  obtain ⟨c, hc, he⟩ := h x hx
  by_cases eq : c = t.target
  · subst c
    obtain ⟨D,p,q,s,hD,hp,hq,hs,e⟩ := he
    obtain ⟨a,b,d,f,r⟩ := ht
    have choices :
        (p*t.beta ≤ q*t.alpha ∧ p*t.gamma ≤ s*t.alpha) ∨
        (q*t.alpha ≤ p*t.beta ∧ q*t.gamma ≤ s*t.beta) ∨
        (s*t.alpha ≤ p*t.gamma ∧ s*t.beta ≤ q*t.gamma) := by
      rcases le_total (p*t.beta) (q*t.alpha) with u|u
      · rcases le_total (p*t.gamma) (s*t.alpha) with v|v
        · exact .inl ⟨u,v⟩
        · exact .inr (.inr ⟨v,transRatio a d b v u⟩)
      · rcases le_total (q*t.gamma) (s*t.beta) with v|v
        · exact .inr (.inl ⟨u,v⟩)
        · exact .inr (.inr ⟨transRatio b d a v u,v⟩)
    have mem (w : Cone3) (hw : w ∈ [⟨t.target.r1,t.target.r2,t.ray⟩,
        ⟨t.target.r1,t.target.r3,t.ray⟩,⟨t.target.r2,t.target.r3,t.ray⟩]) :
        w ∈ applyStellarStep t cs :=
      List.mem_flatMap.mpr ⟨_,hc,by simpa using hw⟩
    rcases choices with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
    · refine ⟨⟨t.target.r2,t.target.r3,t.ray⟩,mem _ (by simp),D*t.alpha,
        q*t.alpha-p*t.beta,s*t.alpha-p*t.gamma,p*t.denom,
        by positivity,sub_nonneg.mpr u,sub_nonneg.mpr v,by positivity,?_⟩
      rw [show ∀ w z : Vec3, w = z ↔ w.x = z.x ∧ w.y = z.y ∧ w.z = z.z from
        by intro w z; cases w; cases z; simp]
      refine ⟨?_,?_,?_⟩
      · have E := congrArg Vec3.x e
        have F := congrArg Vec3.x r
        simp only [Vec3.smul, Vec3.add] at E F ⊢
        linear_combination t.alpha * E - p * F
      · have E := congrArg Vec3.y e
        have F := congrArg Vec3.y r
        simp only [Vec3.smul, Vec3.add] at E F ⊢
        linear_combination t.alpha * E - p * F
      · have E := congrArg Vec3.z e
        have F := congrArg Vec3.z r
        simp only [Vec3.smul, Vec3.add] at E F ⊢
        linear_combination t.alpha * E - p * F
    · refine ⟨⟨t.target.r1,t.target.r3,t.ray⟩,mem _ (by simp),D*t.beta,
        p*t.beta-q*t.alpha,s*t.beta-q*t.gamma,q*t.denom,
        by positivity,sub_nonneg.mpr u,sub_nonneg.mpr v,by positivity,?_⟩
      rw [show ∀ w z : Vec3, w = z ↔ w.x = z.x ∧ w.y = z.y ∧ w.z = z.z from
        by intro w z; cases w; cases z; simp]
      refine ⟨?_,?_,?_⟩
      · have E := congrArg Vec3.x e
        have F := congrArg Vec3.x r
        simp only [Vec3.smul, Vec3.add] at E F ⊢
        linear_combination t.beta * E - q * F
      · have E := congrArg Vec3.y e
        have F := congrArg Vec3.y r
        simp only [Vec3.smul, Vec3.add] at E F ⊢
        linear_combination t.beta * E - q * F
      · have E := congrArg Vec3.z e
        have F := congrArg Vec3.z r
        simp only [Vec3.smul, Vec3.add] at E F ⊢
        linear_combination t.beta * E - q * F
    · refine ⟨⟨t.target.r1,t.target.r2,t.ray⟩,mem _ (by simp),D*t.gamma,
        p*t.gamma-s*t.alpha,q*t.gamma-s*t.beta,s*t.denom,
        by positivity,sub_nonneg.mpr u,sub_nonneg.mpr v,by positivity,?_⟩
      rw [show ∀ w z : Vec3, w = z ↔ w.x = z.x ∧ w.y = z.y ∧ w.z = z.z from
        by intro w z; cases w; cases z; simp]
      refine ⟨?_,?_,?_⟩
      · have E := congrArg Vec3.x e
        have F := congrArg Vec3.x r
        simp only [Vec3.smul, Vec3.add] at E F ⊢
        linear_combination t.gamma * E - s * F
      · have E := congrArg Vec3.y e
        have F := congrArg Vec3.y r
        simp only [Vec3.smul, Vec3.add] at E F ⊢
        linear_combination t.gamma * E - s * F
      · have E := congrArg Vec3.z e
        have F := congrArg Vec3.z r
        simp only [Vec3.smul, Vec3.add] at E F ⊢
        linear_combination t.gamma * E - s * F
  · exact ⟨c,List.mem_flatMap.mpr ⟨c,hc,by simp [eq]⟩,he⟩

lemma cover (ts : List StellarStep) (hv : ∀ t ∈ ts, t.valid)
    (cs : List Cone3) (hc : FanCoversOctant cs) :
    FanCoversOctant (applyStellarSteps ts cs) := by
  induction ts generalizing cs with
  | nil => exact hc
  | cons t ts ih =>
    exact ih (fun u hu => hv u (List.mem_cons_of_mem _ hu)) _
      (subdivide t (hv t (by simp)) cs hc)

variable (R : CommRingData)

lemma az (x : R.carrier) : R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

lemma cancel (x y : R.carrier) (h : R.add x y = R.zero) : x = R.neg y := by
  calc
    x = R.add x (R.add y (R.neg y)) := by rw [R.add_neg, az]
    _ = R.neg y := by rw [← R.add_assoc, h, R.zero_add]

lemma mz (x : R.carrier) : R.mul x R.zero = R.zero := by
  have h := R.left_distrib x R.zero R.zero
  rw [R.zero_add] at h
  have g := congrArg (fun y => R.add y (R.neg (R.mul x R.zero))) h
  simpa only [R.add_assoc, R.add_neg, az] using g.symm

lemma zm (x : R.carrier) : R.mul R.zero x = R.zero := by
  rw [R.mul_comm, mz]

lemma vanish (a : R.carrier) (i j k : Nat) (p : Poly3 R)
    (h : i+j+k ≥ 1) (g : evalPoly3 R p R.zero R.zero R.zero = R.zero) :
    evalPoly3 R ((a,i,j,k)::p) R.zero R.zero R.zero = R.zero := by
  cases i <;> cases j <;> cases k <;>
    simp only [evalPoly3, List.foldr_cons, powR, zm, mz, R.zero_add] at g ⊢ <;>
    first | exact g | omega

lemma jac (p : Poly3 R) (hp : ∀ t ∈ p, t.2.1+t.2.2.1+t.2.2.2 ≥ 2) :
    evalPoly3 R p R.zero R.zero R.zero = R.zero ∧
    evalPoly3 R (partial1 R p) R.zero R.zero R.zero = R.zero ∧
    evalPoly3 R (partial2 R p) R.zero R.zero R.zero = R.zero ∧
    evalPoly3 R (partial3 R p) R.zero R.zero R.zero = R.zero := by
  induction p with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons t p ih =>
    obtain ⟨a,i,j,k⟩ := t
    obtain ⟨u,v,w,z⟩ := ih (fun t ht => hp t (List.mem_cons_of_mem _ ht))
    have h : i+j+k ≥ 2 := hp _ (List.mem_cons_self ..)
    refine ⟨vanish R a i j k p (by omega) u,?_,?_,?_⟩
    · cases i <;> exact vanish R _ _ _ _ _ (by omega) v
    · cases j <;> exact vanish R _ _ _ _ _ (by omega) w
    · cases k <;> exact vanish R _ _ _ _ _ (by omega) z

lemma pairing (m u : Vec3) (hm : inDualLatticeM m) (hu : inLattice9N u) :
    dot3 m u = 9 * latticePairing m u := by
  apply (Int.mul_ediv_cancel' _).symm
  obtain ⟨a,ha⟩ := hm
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := hu
  refine ⟨a*u.x+b*m.y+c*m.z,?_⟩
  unfold dot3
  linear_combination u.x * ha + m.y * hb + m.z * hc

end OMA.Aux_mo_319756
open OMA.Aux_mo_319756

theorem OMA.solution : type_of% @OMA.S_mo_319756.main := by
  refine ⟨?_,pairing,?_,by decide,validSteps,by decide +kernel,?_,smooth,?_,
    by decide +kernel,by decide,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k m hk _ h
    obtain ⟨a,b,c⟩ := h
    have pos : 0 < (k : Int) := by exact_mod_cast hk
    exact ⟨nonneg_of_mul_nonneg_right a pos,nonneg_of_mul_nonneg_right b pos,
      nonneg_of_mul_nonneg_right c pos⟩
  · unfold Cone3.isSmoothInN inLattice9N inOctant
    decide +kernel
  · apply cover resolutionSteps validSteps
    intro x hx
    refine ⟨sigmaCone,by simp,9,x.x,x.y,x.z,by decide,hx.1,hx.2.1,hx.2.2,?_⟩
    simp [Vec3.smul,Vec3.add,sigmaCone,rayE1,rayE2,rayE3,mul_comm]
  · simp only [interiorRays,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true,inStrictInterior]
    decide
  · intro m
    refine ⟨?_,?_,?_,bounds m⟩ <;>
      simp only [tauVal1,tauVal2,tauVal3,latticePairing,dot3,InvariantMonomial.toVec3,
        tauCone,rayE3,rayV3,rayV2] <;> omega
  · intro R h
    unfold tauPullback timesExceptional residualOnTau
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨a,m⟩ _
    simp only [Function.comp_apply,tauStrictExp,Nat.sub_add_cancel (bounds m).1,
      Nat.sub_add_cancel (bounds m).2.1]
  · intro R h t
    have e : tauTest R ((t,mon102)::h) = R.add t (tauTest R h) := by
      change R.add (R.mul t (R.mul (powR R R.one 2) (R.mul R.one R.one))) (tauTest R h) = _
      simp only [powR,R.one_mul,R.mul_comm t R.one]
    rw [e]
    exact ⟨rfl,cancel R _ _,fun h' => by rw [h',R.add_comm,R.add_neg]⟩
  · intro R h hn
    constructor <;> rintro ⟨q,hq⟩ <;> apply hn <;>
      exact (hq R.one R.zero R.zero).trans (zm R _)
  · intro R h
    apply jac
    intro t ht
    obtain ⟨⟨a,m⟩,_,rfl⟩ := List.mem_map.mp ht
    exact (bounds m).2.2
  · intro R
    change R.add (R.mul R.one (R.mul (powR R R.one 2) (R.mul R.one R.one))) R.zero = _
    simp only [powR,R.one_mul,az]
  · intro R
    change R.add (R.mul R.one (R.mul R.one (R.mul R.one R.one))) R.zero = _
    simp only [R.one_mul,az]
