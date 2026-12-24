import OMAStatements.S_mo_97058
import Mathlib

-- Problem: mo-97058
-- Upstream: https://mathoverflow.net/questions/97058
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_97058
namespace OMA.Aux_mo_97058

variable (K : KField)

lemma mz (a : K.α) : K.mul a K.zero = K.zero := by
  have h := K.left_distrib a K.zero K.zero
  rw [K.zero_add] at h
  have e := congrArg (K.add (K.neg (K.mul a K.zero))) h.symm
  rw [← K.add_assoc, K.add_left_neg, K.zero_add] at e
  exact e

lemma zm (a : K.α) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, mz]

lemma cancel {a b c : K.α} (hc : c ≠ K.zero)
    (h : K.mul a c = K.mul b c) : a = b := by
  have e := congrArg (fun x => K.mul x (K.inv c)) h
  simpa only [K.mul_assoc, K.mul_inv_cancel c hc, K.mul_comm _ K.one, K.one_mul] using e

lemma nz {a b : K.α} (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero :=
  fun h => ha (cancel K hb (h.trans (zm K b).symm))

lemma negUniq {a b : K.α} (h : K.add a b = K.zero) : a = K.neg b := by
  have e := congrArg (K.add (K.neg b)) h
  rw [K.add_comm a, ← K.add_assoc, K.add_left_neg, K.zero_add,
    K.add_comm _ K.zero, K.zero_add] at e
  exact e

lemma jac (a b c : K.α) (hc : c ≠ K.zero) :
    flopTransitionJacDet K a b c = K.neg K.one := by
  have n : K.neg K.zero = K.zero := (negUniq K (K.zero_add K.zero)).symm
  simp only [flopTransitionJacDet, det3x3, ksub, mz, zm, n,
    K.add_comm _ K.zero, K.zero_add, ← K.mul_assoc]
  apply negUniq
  conv_lhs =>
    rhs
    rw [← K.mul_inv_cancel _ (nz K hc hc)]
  rw [← K.left_distrib, K.add_left_neg, mz]

lemma same (u v : K.α) : ProjEq K u v u v :=
  ⟨K.one, K.one_ne_zero, (K.one_mul _).symm, (K.one_mul _).symm⟩

lemma scale {a b u v : K.α} (ha : a ≠ K.zero) (hu : u ≠ K.zero ∨ v ≠ K.zero)
    (h : K.mul a v = K.mul b u) : ProjEq K a b u v := by
  let d := K.mul u (K.inv a)
  have e : K.mul d a = u := by
    unfold d
    rw [K.mul_assoc, K.mul_comm (K.inv a), K.mul_inv_cancel a ha, K.mul_comm, K.one_mul]
  have f : K.mul d b = v := by
    apply cancel K ha
    rw [K.mul_assoc, K.mul_comm b a, ← K.mul_assoc, e, K.mul_comm u,
      ← h, K.mul_comm a]
  refine ⟨d, ?_, e.symm, f.symm⟩
  intro hd
  rw [hd, zm] at e f
  exact hu.elim (fun t => t e.symm) (fun t => t f.symm)

lemma proj {a b u v : K.α} (hab : a ≠ K.zero ∨ b ≠ K.zero)
    (hu : u ≠ K.zero ∨ v ≠ K.zero) (h : K.mul a v = K.mul b u) :
    ProjEq K a b u v := by
  rcases hab with ha | hb
  · exact scale K ha hu h
  obtain ⟨d, hd, e, f⟩ := scale K hb hu.symm h.symm
  exact ⟨d, hd, f, e⟩

lemma line {a b c d : K.α} (h : K.mul a d = K.mul b c)
    (hne : a ≠ K.zero ∨ d ≠ K.zero ∨ b ≠ K.zero ∨ c ≠ K.zero) :
    ∃ u v, (u ≠ K.zero ∨ v ≠ K.zero) ∧ K.mul a v = K.mul b u ∧
      K.mul c v = K.mul d u ∧ ∀ x y, (x ≠ K.zero ∨ y ≠ K.zero) →
      K.mul a y = K.mul b x → K.mul c y = K.mul d x → ProjEq K u v x y := by
  by_cases e : a ≠ K.zero ∨ b ≠ K.zero
  · exact ⟨a, b, e, K.mul_comm _ _, by rw [K.mul_comm c, ← h, K.mul_comm a],
      fun _ _ g i _ => proj K e g i⟩
  have f : c ≠ K.zero ∨ d ≠ K.zero := by tauto
  exact ⟨c, d, f, h, K.mul_comm _ _, fun _ _ g _ i => proj K f g i⟩

lemma forced {l x : K.α} (hl : l ≠ K.one) (h : K.mul l x = x) : x = K.zero := by
  by_contra hx
  exact hl (cancel K hx (h.trans (K.one_mul x).symm))

lemma fixedX {l : K.α} (hl : l ≠ K.one) {p : ConifoldPt K} (h : actX K l p = p) :
    p.x = K.zero ∧ p.z = K.zero :=
  ⟨forced K hl (congrArg ConifoldPt.x h), forced K hl (congrArg ConifoldPt.z h)⟩

lemma trivialX (l : K.α) (p : ConifoldPt K) (x : p.x = K.zero) (z : p.z = K.zero) :
    actX K l p = p := by
  cases p
  simp_all only [actX, mz]

def exceptional (u v : K.α) (h : u ≠ K.zero ∨ v ≠ K.zero) : Y1Pt K :=
  ⟨conifoldOrigin K, u, v, h, by simp only [conifoldOrigin, zm],
    by simp only [conifoldOrigin, zm]⟩

lemma connected (χ : Y1Pt K → Bool) (h : IsLocallyConstF1 K χ)
    (q : Y1Pt K) (hq : isFixedY1 K q) :
    χ q = χ (exceptional K K.one K.one (.inl K.one_ne_zero)) := by
  rw [h.2.1 q hq (exceptional K q.u q.v q.uv_ne) rfl (same K _ _)]
  rcases q.uv_ne with hu | hv
  · exact h.2.2.1 _ _ rfl rfl hu K.one_ne_zero
  · exact h.2.2.2 _ _ rfl rfl hv K.one_ne_zero

lemma splitF (unit : HasNonTrivialUnit K) (q : Y2Pt K) :
    isFixedY2 K q ↔ isF2Comp0 K q ∨ isF2Comp1 K q := by
  constructor
  · intro hf
    obtain ⟨l, hl, hn⟩ := unit
    obtain ⟨hp, d, _, hs, ht⟩ := hf l hl
    have ⟨x,z⟩ := fixedX K hn hp
    change q.t = K.mul d q.t at ht
    change q.s = K.mul d (K.mul l q.s) at hs
    by_cases t : q.t = K.zero
    · have s := q.st_ne.resolve_right (fun g => g t)
      have i := q.eq1
      have j := q.eq2
      rw [t, mz] at i j
      have w := cancel K s (i.symm.trans (zm K q.s).symm)
      have y := cancel K s (j.symm.trans (zm K q.s).symm)
      left
      refine ⟨?_, t⟩
      change ConifoldPt.mk q.pt.x q.pt.y q.pt.z q.pt.w q.pt.eq_cone = _
      simp only [x,y,z,w,conifoldOrigin]
    · have e := cancel K t (ht.symm.trans (K.one_mul _).symm)
      rw [e, K.one_mul] at hs
      exact .inr ⟨x,z,forced K hn hs.symm⟩
  · rintro (⟨p,t⟩ | ⟨x,z,s⟩) l hl
    · refine ⟨trivialX K l q.pt (by rw [p]; rfl) (by rw [p]; rfl), ?_⟩
      apply proj K (actY2 K l hl q).st_ne q.st_ne
      simp only [actY2, t, mz, zm]
    · refine ⟨trivialX K l q.pt x z, ?_⟩
      change ProjEq K (K.mul l q.s) q.t q.s q.t
      rw [s, mz]
      exact same K _ _

lemma evalAdd (p q : Poly) :
    polyEvalNegOne (polyAdd p q) = polyEvalNegOne p + polyEvalNegOne q := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEvalNegOne]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyEvalNegOne]
    | cons b q =>
      rw [polyAdd, polyEvalNegOne, ih, polyEvalNegOne, polyEvalNegOne]
      omega

lemma evalShift (n : Nat) (p : Poly) :
    polyEvalNegOne (polyShift (2*n) p) = polyEvalNegOne p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, polyShift, polyShift, polyEvalNegOne, polyEvalNegOne, ih]
    omega

lemma ambient (ds : List BBComponent) :
    polyEvalNegOne (bbPoincare ds) = fixedEuler ds := by
  unfold fixedEuler
  induction ds with
  | nil => rfl
  | cons c ds ih => rw [bbPoincare, fixedBetti, evalAdd, evalAdd, evalShift, ih]

lemma zeroEval (p : Poly) (h : ∀ k, polyCoeff p k = 0) : polyEvalNegOne p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have e : a = 0 := h 0
    rw [polyEvalNegOne, e, ih (fun k => h (k+1)), sub_zero]

lemma evalEq (p q : Poly) (h : polyEq p q) : polyEvalNegOne p = polyEvalNegOne q := by
  induction p generalizing q with
  | nil => exact (zeroEval q (fun k => (h k).symm)).symm
  | cons a p ih =>
    cases q with
    | nil => exact zeroEval _ h
    | cons b q =>
      have e : a = b := h 0
      rw [polyEvalNegOne, polyEvalNegOne, e, ih q (fun k => h (k+1))]

lemma iso (ds : List BBComponent) (h : AllIsolated ds) :
    fixedEuler ds = ds.length ∧ fixedBetti ds = if ds.length = 0 then [] else [↑ds.length] := by
  unfold fixedEuler
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons c ds ih =>
    have e := h c (by simp)
    have f := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    constructor
    · rw [fixedBetti, e, evalAdd, f.1, List.length_cons]
      simp [polyEvalNegOne, add_comm]
    · rw [fixedBetti, e, f.2, List.length_cons]
      split <;> simp_all [polyAdd, add_comm]

end OMA.Aux_mo_97058

open OMA.Aux_mo_97058

theorem OMA.solution : type_of% @OMA.S_mo_97058.main := by
  refine ⟨?_, ?_, ⟨fun _ => rfl, by decide, by decide, by decide⟩, ?_⟩
  · let Q : KField := ⟨ℚ, 0, 1, (· + ·), Neg.neg, (· * ·), Inv.inv,
      add_assoc, add_comm, zero_add, neg_add_cancel, mul_assoc, mul_comm, one_mul,
      mul_add, fun _ h => mul_inv_cancel₀ h, one_ne_zero⟩
    exact ⟨Q, (2 : ℚ), by change (2 : ℚ) ≠ 0; norm_num, by change (2 : ℚ) ≠ 1; norm_num⟩
  · intro K unit
    refine ⟨jac K, ?_, ?_, ?_, splitF K unit, ?_, ?_, ?_, ?_⟩
    · intro p hp
      constructor
      · obtain ⟨u,v,n,i,j,g⟩ := line K p.eq_cone hp
        refine ⟨⟨p,u,v,n,i,j⟩, rfl, fun q e => ⟨e.symm, g q.u q.v q.uv_ne ?_ ?_⟩⟩
        · rw [← e]; exact q.eq1
        · rw [← e]; exact q.eq2
      · have h := p.eq_cone.trans (K.mul_comm p.z p.w)
        obtain ⟨s,t,n,i,j,g⟩ := line K h (by unfold isSmoothPt at hp; tauto)
        refine ⟨⟨p,s,t,n,i,j⟩, rfl, fun q e => ⟨e.symm, g q.s q.t q.st_ne ?_ ?_⟩⟩
        · rw [← e]; exact q.eq1
        · rw [← e]; exact q.eq2
    · intro q
      obtain ⟨l,hl,hn⟩ := unit
      exact ⟨fun h => fixedX K hn (h l hl).1,
        fun h d _ => ⟨trivialX K d q.pt h.1 h.2, same K _ _⟩⟩
    · intro χ h p q i j
      exact (connected K χ h p i).trans (connected K χ h q j).symm
    · rintro q ⟨⟨_,t⟩,_,_,s⟩
      exact q.st_ne.elim (fun h => h s) (fun h => h t)
    · let o : Y2Pt K := ⟨conifoldOrigin K, K.one, K.zero, .inl K.one_ne_zero,
        by simp only [conifoldOrigin, zm], by simp only [conifoldOrigin, zm]⟩
      refine ⟨o, ⟨rfl,rfl⟩, ?_⟩
      rintro q ⟨p,t⟩
      refine ⟨p.symm, proj K o.st_ne q.st_ne ?_⟩
      change K.mul K.one q.t = K.mul K.zero q.s
      rw [t, mz, zm]
    · intro y w
      let p : ConifoldPt K := ⟨K.zero,y,K.zero,w, by rw [zm, zm]⟩
      exact ⟨⟨p,K.zero,K.one,.inr K.one_ne_zero,
        by simp only [p, zm, mz], by simp only [p, zm, mz]⟩, ⟨rfl,rfl,rfl⟩,rfl,rfl⟩
    · rintro a b ⟨p,d,hd,s,t⟩
      have e (x : K.α) : K.mul d x = K.zero ↔ x = K.zero :=
        ⟨fun h => Classical.byContradiction fun hx => nz K hd hx h, fun h => by rw [h, mz]⟩
      simp only [isF2Comp0, isF2Comp1, p,s,t,e,iff_self,and_self]
  · intro a b h
    have e := evalEq _ _ h
    rw [ambient, ambient] at e
    refine ⟨e, ?_⟩
    intro i j
    obtain ⟨u,v⟩ := iso a i
    obtain ⟨w,z⟩ := iso b j
    have l : a.length = b.length := by omega
    rw [v,z,l]
    exact ⟨rfl, fun _ => rfl⟩
