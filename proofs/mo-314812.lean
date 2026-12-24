import OMAStatements.S_mo_314812
import Mathlib

-- Problem: mo-314812
-- Upstream: https://mathoverflow.net/questions/314812
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_314812
namespace OMA.Aux_mo_314812
abbrev Q := ℤ × ℤ × ℤ × ℤ
def S (p : Q) := p.1^2 + p.2.1^2 + p.2.2.1^2 + p.2.2.2^2
def M (p q : Q) : Q :=
  let (a,b,c,d) := p
  let (e,f,g,h) := q
  (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def C (v : Q) : Q := (v.1,-v.2.1,-v.2.2.1,-v.2.2.2)
lemma sm (p q : Q) : S (M p q) = S p * S q := by
  simp [S,M]
  ring
lemma rep (p : Q) (hp : isHurwitz p) :
    ∃ a b c d : ℤ, p = (a,a+2*b,a+2*c,a+2*d) := by
  unfold isHurwitz at hp
  refine ⟨p.1,(p.2.1-p.1)/2,(p.2.2.1-p.1)/2,(p.2.2.2-p.1)/2,?_⟩
  ext <;> simp <;> omega
lemma exactS (p : Q) (hp : isHurwitz p) : S p = 4*hNorm p := by
  obtain ⟨a,b,c,d,rfl⟩ := rep p hp
  simp [S,hNorm]
  ring_nf
  omega
lemma prod (p q : Q) (hp : isHurwitz p) (hq : isHurwitz q) :
    isHurwitz (hMul p q) ∧ M p q = hAdd (hMul p q) (hMul p q) := by
  obtain ⟨a,b,c,d,rfl⟩ := rep p hp
  obtain ⟨e,f,g,h,rfl⟩ := rep q hq
  simp [isHurwitz,hMul,M,hAdd]
  ring_nf
  omega
lemma mult (p q : Q) (hp : isHurwitz p) (hq : isHurwitz q) :
    isHurwitz (hMul p q) ∧ hNorm (hMul p q) = hNorm p * hNorm q := by
  obtain ⟨h,k⟩ := prod p q hp hq
  refine ⟨h,?_⟩
  have t := sm p q
  have double (x : Q) : S (hAdd x x) = 4*S x := by simp [S,hAdd]; ring
  rw [k,double,exactS _ h,exactS _ hp,exactS _ hq] at t
  linarith
lemma pos (q : Q) (hq : isHurwitz q) :
    0 ≤ hNorm q ∧ (hNorm q = 0 ↔ q = (0,0,0,0)) := by
  have h := exactS q hq
  unfold S at h
  constructor
  · nlinarith [sq_nonneg q.1,sq_nonneg q.2.1,sq_nonneg q.2.2.1,sq_nonneg q.2.2.2]
  constructor
  · intro z
    ext <;> simp <;> nlinarith [sq_nonneg q.1,sq_nonneg q.2.1,sq_nonneg q.2.2.1,sq_nonneg q.2.2.2]
  · rintro rfl
    decide
lemma rnd (x n : ℤ) (hn : 0 < n) :
    ∃ a : ℤ, a%2 = 0 ∧ (x-a*n)^2 ≤ n^2 ∧ ((x-a*n)^2 = n^2 → x-a*n = -n) := by
  let k := (x+n)/(2*n)
  refine ⟨2*k,by omega,?_⟩
  have h : x-2*k*n = (x+n)%(2*n)-n := by
    unfold k
    rw [Int.emod_def]
    ring
  have l := Int.emod_nonneg (x+n) (show 2*n ≠ 0 by omega)
  have u := Int.emod_lt_of_pos (x+n) (show 0 < 2*n by omega)
  have a : -n ≤ x-2*k*n := by omega
  have b : x-2*k*n < n := by omega
  constructor
  · nlinarith
  · intro e
    by_contra ne
    nlinarith [lt_of_le_of_ne a (Ne.symm ne)]
lemma approxQ (x : Q) (n : ℤ) (hn : 0 < n) :
    ∃ q : Q, isHurwitz q ∧
      (x.1-q.1*n)^2+(x.2.1-q.2.1*n)^2+(x.2.2.1-q.2.2.1*n)^2+
      (x.2.2.2-q.2.2.2*n)^2 < (2*n)^2 := by
  obtain ⟨a,ha,la,ea⟩ := rnd x.1 n hn
  obtain ⟨b,hb,lb,eb⟩ := rnd x.2.1 n hn
  obtain ⟨c,hc,lc,ec⟩ := rnd x.2.2.1 n hn
  obtain ⟨d,hd,ld,ed⟩ := rnd x.2.2.2 n hn
  by_cases h : (x.1-a*n)^2+(x.2.1-b*n)^2+(x.2.2.1-c*n)^2+(x.2.2.2-d*n)^2 < (2*n)^2
  · exact ⟨(a,b,c,d),by simp [isHurwitz,ha,hb,hc,hd],h⟩
  specialize ea (by linarith)
  specialize eb (by linarith)
  specialize ec (by linarith)
  specialize ed (by linarith)
  refine ⟨(a-1,b-1,c-1,d-1),by simp [isHurwitz]; omega,?_⟩
  dsimp
  have aux (x y : ℤ) : x - (y - n) = x-y+n := by ring
  simp only [sub_mul,one_mul,aux,ea,eb,ec,ed]
  nlinarith
lemma division (u v : Q) (hu : isHurwitz u) (hv : isHurwitz v)
    (nz : v ≠ (0,0,0,0)) :
    ∃ q r, isHurwitz q ∧ isHurwitz r ∧ u = hAdd (hMul q v) r ∧
      0 ≤ hNorm r ∧ hNorm r < hNorm v := by
  have vp := pos v hv
  have vs := exactS v hv
  have pv : 0 < hNorm v := lt_of_le_of_ne vp.1 (Ne.symm (mt vp.2.mp nz))
  let n := 2*hNorm v
  have sn : S v = 2*n := by unfold n; omega
  obtain ⟨q,hq,h⟩ := approxQ (M u (C v)) n (by unfold n; omega)
  obtain ⟨hw,eq⟩ := prod q v hq hv
  let w := hMul q v
  let r := hSub u w
  have hr : isHurwitz r := by
    change isHurwitz w at hw
    simp [r,hSub,isHurwitz] at hw hu ⊢
    omega
  refine ⟨q,r,hq,hr,by simp [r,w,hAdd,hSub],(pos r hr).1,?_⟩
  have mw : M w (C v) = (q.1*n,q.2.1*n,q.2.2.1*n,q.2.2.2*n) := by
    have t : M (M q v) (C v) = (q.1*S v,q.2.1*S v,q.2.2.1*S v,q.2.2.2*S v) := by
      simp [M,C,S]
      constructor <;> first | ring1 | skip
      constructor <;> first | ring1 | skip
      constructor <;> ring
    rw [eq,sn] at t
    change M (hAdd w w) (C v) = _ at t
    simp [M,hAdd] at t ⊢
    rcases t with ⟨t1,t2,t3,t4⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have mr : M r (C v) = hSub (M u (C v)) (M w (C v)) := by
    simp [r,M,hSub,sub_mul]
    and_intros <;> ring
  have sc : S (C v) = S v := by simp [S,C]
  have lt : S r * S v < S v * S v := by
    rw [← sc,← sm,mr,mw,sc,sn,← sq]
    exact h
  have := lt_of_mul_lt_mul_right lt (show 0 ≤ S v by omega)
  have := exactS r hr
  omega
lemma lipH (q : Q) (h : isLipschitz q) : isHurwitz q := by
  unfold isLipschitz at h
  unfold isHurwitz
  omega
lemma lower (x : ℤ) (h : x%4 = 2) : 4 ≤ x^2 := by
  rcases (show x ≤ -2 ∨ 2 ≤ x by omega) with l|l <;> nlinarith
lemma lowerS (x : Q) (h : x.1%4 = 2 ∧ x.2.1%4 = 2 ∧ x.2.2.1%4 = 2 ∧ x.2.2.2%4 = 2) :
    4 ≤ hNorm x := by
  have t := lower _ h.1
  have u := lower _ h.2.1
  have v := lower _ h.2.2.1
  have w := lower _ h.2.2.2
  simp only [sq] at t u v w
  unfold hNorm
  omega
lemma residue (q d : Q) (hq : isLipschitz q)
    (hd : d.1%4 = d.2.1%4 ∧ d.1%4 = d.2.2.1%4 ∧ d.1%4 = d.2.2.2%4) :
    (hMul q d).1%4 = ((q.1/2-q.2.1/2-q.2.2.1/2-q.2.2.2/2)*d.1)%4 := by
  unfold isLipschitz at hq
  have t : (hMul q d).1 = q.1/2*d.1-q.2.1/2*d.2.1-q.2.2.1/2*d.2.2.1-q.2.2.2/2*d.2.2.2 := by
    have e (x y : ℤ) (h : x%2 = 0) : x*y = 2*(x/2*y) := by
      rw [← mul_assoc,show 2*(x/2) = x by omega]
    simp only [hMul]
    rw [e _ _ hq.1,e _ _ hq.2.1,e _ _ hq.2.2.1,e _ _ hq.2.2.2]
    rw [← mul_sub,← mul_sub,← mul_sub,Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  rw [t,sub_mul,sub_mul,sub_mul]
  exact (((Int.ModEq.refl _).sub ((Int.ModEq.refl _).mul (show Int.ModEq 4 d.2.1 d.1 from hd.1.symm))).sub ((Int.ModEq.refl _).mul (show Int.ModEq 4 d.2.2.1 d.1 from hd.2.1.symm))).sub ((Int.ModEq.refl _).mul (show Int.ModEq 4 d.2.2.2 d.1 from hd.2.2.symm))
lemma oddQ (q : Q) (hq : isLipschitz q) (e : hNorm q = 1) :
    (q.1/2-q.2.1/2-q.2.2.1/2-q.2.2.2/2)%2 = 1 := by
  have t := exactS q (lipH q hq)
  rw [e] at t
  unfold S at t
  unfold isLipschitz at hq
  have aux (x : ℤ) (hx : x%2 = 0) : x^2 = 4*((x/2)^2) := by
    have := congrArg (fun y : ℤ => y^2) (show x = 2*(x/2) by omega)
    linarith
  rw [aux _ hq.1,aux _ hq.2.1,aux _ hq.2.2.1,aux _ hq.2.2.2] at t
  have par (x : ℤ) : x^2%2 = x%2 := by
    rw [sq,Int.mul_emod]
    rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with h|h <;> rw [h] <;> decide
  have := par (q.1/2)
  have := par (q.2.1/2)
  have := par (q.2.2.1/2)
  have := par (q.2.2.2/2)
  omega
end OMA.Aux_mo_314812

open OMA.Aux_mo_314812

theorem OMA.solution : type_of% @OMA.S_mo_314812.main := by
  refine ⟨?_,⟨mult,pos,division,?_⟩,?_,?_,by unfold isHurwitz; decide⟩
  · intro R inst I J ia im ja jm h
    obtain ⟨a,b,ha,hb,e⟩ := h
    have si (x y : R) (hx : I x) (hy : I y) : I (x-y) := by
      simpa [sub_eq_add_neg] using ia _ _ hx (im (-1) _ hy)
    have sj (x y : R) (hx : J x) (hy : J y) : J (x-y) := by
      simpa [sub_eq_add_neg] using ja _ _ hx (jm (-1) _ hy)
    have eq (x y : R) : x - (x+y)*a = (x+y)*b-y := by
      have t := congrArg (fun z => (x+y)*z) e
      simp only [mul_add,mul_one] at t
      rw [sub_eq_iff_eq_add]
      calc
        x = (x+y)-y := by abel
        _ = _ := by nth_rw 1 [← t]; abel
    refine ⟨fun p => (p.1.val+p.2.val,⟨p.1.val-(p.1.val+p.2.val)*a,
      si _ _ p.1.property (im _ _ ha),by rw [eq]; exact sj _ _ (jm _ _ hb) p.2.property⟩),?_,?_,?_⟩
    · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ ⟨⟨u,hu⟩,⟨v,hv⟩⟩ h
      simp only [Prod.mk.injEq,Subtype.mk.injEq] at h ⊢
      obtain ⟨l,r⟩ := h
      rw [l] at r
      have xu := sub_left_inj.mp r
      grind
    · rintro ⟨s,⟨z,hz,kz⟩⟩
      refine ⟨(⟨z+s*a,ia _ _ hz (im _ _ ha)⟩,⟨s*b-z,sj _ _ (jm _ _ hb) kz⟩),?_⟩
      have t : z+s*a+(s*b-z) = s := by
        calc
          _ = s*a+s*b := by abel
          _ = s := by rw [← mul_add,e,mul_one]
      simp [t]
    · intro r p
      simp [mul_sub,mul_add,mul_assoc,add_mul]
  · intro I hi hz hs hm
    classical
    by_cases h : ∃ n : ℕ, ∃ d, I d ∧ d ≠ (0,0,0,0) ∧ (hNorm d).toNat = n
    · obtain ⟨d,hd,nd,ed⟩ := Nat.find_spec h
      refine ⟨d,hd,?_⟩
      intro x hx
      obtain ⟨q,r,hq,hr,eq,_,lt⟩ := division x d (hi _ hx) (hi _ hd) nd
      have ir : I r := by
        have k := hs _ _ hx (hm q d hq hd)
        rw [eq] at k
        simpa [hSub,hAdd] using k
      have z : r = (0,0,0,0) := by
        by_contra ne
        have := Nat.find_min' h (show ∃ y, I y ∧ y ≠ (0,0,0,0) ∧ (hNorm y).toNat = (hNorm r).toNat from ⟨r,ir,ne,rfl⟩)
        omega
      exact ⟨q,hq,by simpa [z,hAdd] using eq⟩
    · refine ⟨_,hz,?_⟩
      intro x hx
      have z : x = (0,0,0,0) := by
        by_contra ne
        exact h ⟨_,x,hx,ne,rfl⟩
      exact ⟨(0,0,0,0),by unfold isHurwitz; decide,by rw [z]; decide⟩
  · intro q hq
    change 4 ≤ _
    apply lowerS
    simp only [isLipschitz,hSub,hMul,mul_zero,sub_zero,add_zero,zero_add] at hq ⊢
    have aux (x : ℤ) (hx : x%2 = 0) : (2-x*4/2)%4 = 2 := by
      rw [show 2-x*4/2 = 2+(-(x/2))*4 by omega,Int.add_mul_emod_self_right]
      decide
    exact ⟨aux _ hq.1,aux _ hq.2.1,aux _ hq.2.2.1,aux _ hq.2.2.2⟩
  · dsimp only
    rintro ⟨d,⟨a,b,ha,hb,ed⟩,⟨q,hq,eq⟩,p,hp,ep⟩
    have hd : d.1%4 = d.2.1%4 ∧ d.1%4 = d.2.2.1%4 ∧ d.1%4 = d.2.2.2%4 ∧ d.1%2 = 0 := by
      rw [ed]
      simp only [isLipschitz,hAdd,hMul,mul_zero,sub_zero,add_zero,zero_add,← add_mul,← sub_mul,Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)] at ha hb ⊢
      have aux (x y k : ℤ) (e : y = x+k*4) : x%4 = y%4 := by
        rw [e,Int.add_mul_emod_self_right]
      obtain ⟨a0,a1,a2,a3⟩ := ha
      obtain ⟨b0,b1,b2,b3⟩ := hb
      have half (x : ℤ) (h : x%2 = 0) : x = 2*(x/2) := by omega
      have ha0 := half _ a0
      have ha1 := half _ a1
      have ha2 := half _ a2
      have ha3 := half _ a3
      have hb0 := half _ b0
      have hb1 := half _ b1
      have hb2 := half _ b2
      have hb3 := half _ b3
      have twice (x : ℤ) : x*4/2 = 2*x := by omega
      simp only [twice]
      refine ⟨aux _ _ (a.2.1/2-a.1/2+b.2.1/2+b.2.2.1/2) ?_,
        aux _ _ (a.2.2.1/2-a.1/2+b.2.2.1/2+b.2.2.2/2) ?_,
        aux _ _ (a.2.2.2/2-a.1/2+b.2.1/2+b.2.2.2/2) ?_,?_⟩
      · linarith
      · linarith
      · linarith
      rw [hb0,hb1,hb2,hb3]
      omega
    have k := And.intro hd.1 (And.intro hd.2.1 hd.2.2.1)
    have t := residue p d hp k
    rw [← ep,Int.mul_emod] at t
    have dd : d.1%4 = 2 := by
      by_contra ne
      rw [show d.1%4 = 0 by omega] at t
      norm_num at t
    have dh : isHurwitz d := by unfold isHurwitz; omega
    have l := lowerS d (by omega)
    have m := (mult q d (lipH _ hq) dh).2
    rw [← eq] at m
    change 4 = _ at m
    have z := (pos q (lipH _ hq)).1
    have one : hNorm q = 1 := by
      by_contra ne
      rcases (show hNorm q = 0 ∨ 2 ≤ hNorm q by omega) with hz|hz
      · rw [hz] at m; omega
      · nlinarith
    have o := oddQ q hq one
    have r := residue q d hq k
    rw [← eq,Int.mul_emod,dd] at r
    norm_num at r
    omega
