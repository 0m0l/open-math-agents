import OMAStatements.S_mo_162183
import Mathlib
open OMA.S_mo_162183

namespace OMA_Helpers

theorem extO {x y : OctQ} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2)
    (h3 : x.c3 = y.c3) (h4 : x.c4 = y.c4) (h5 : x.c5 = y.c5) (h6 : x.c6 = y.c6)
    (h7 : x.c7 = y.c7) : x = y := by
  cases x; cases y; simp_all

theorem nz (x : OctQ) (hx : x ≠ octZero) : octNorm x ≠ 0 := by
  intro h
  apply hx
  unfold octNorm at h
  have := mul_self_nonneg x.c0
  have := mul_self_nonneg x.c1
  have := mul_self_nonneg x.c2
  have := mul_self_nonneg x.c3
  have := mul_self_nonneg x.c4
  have := mul_self_nonneg x.c5
  have := mul_self_nonneg x.c6
  have := mul_self_nonneg x.c7
  apply extO <;> simp only [octZero] <;> nlinarith

set_option maxHeartbeats 8000000 in
theorem alt : IsAltDivAlg octOps := by
  have invs (x : OctQ) (hx : x ≠ octZero) :
      octMul x (octInv x) = octOne ∧ octMul (octInv x) x = octOne ∧
      (∀ y, octMul x (octMul (octInv x) y) = y) ∧
      (∀ y, octMul (octMul y x) (octInv x) = y) := by
    have ht := mul_inv_cancel₀ (nz x hx)
    refine ⟨?_, ?_, fun y => ?_, fun y => ?_⟩
    all_goals
      simp only [octMul, octInv, div_eq_mul_inv]
      generalize (octNorm x)⁻¹ = t at ht ⊢
      unfold octNorm at ht
      apply extO <;> simp only [octOne]
    all_goals try ring1
    · linear_combination ht
    · linear_combination ht
    · linear_combination y.c0 * ht
    · linear_combination y.c1 * ht
    · linear_combination y.c2 * ht
    · linear_combination y.c3 * ht
    · linear_combination y.c4 * ht
    · linear_combination y.c5 * ht
    · linear_combination y.c6 * ht
    · linear_combination y.c7 * ht
    · linear_combination y.c0 * ht
    · linear_combination y.c1 * ht
    · linear_combination y.c2 * ht
    · linear_combination y.c3 * ht
    · linear_combination y.c4 * ht
    · linear_combination y.c5 * ht
    · linear_combination y.c6 * ht
    · linear_combination y.c7 * ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x h => (invs x h).1,
    fun x h => (invs x h).2.1, fun x y h => (invs x h).2.2.1 y,
    fun x y h => (invs x h).2.2.2 y⟩
  · simp [octOps, octZero, octOne]
  all_goals
    intros
    apply extO <;> simp [octOps, octZero, octOne, octAdd, octNeg, octMul] <;> ring

set_option maxHeartbeats 8000000 in
theorem normO (x y : OctQ) : octNorm (octMul x y) = octNorm x * octNorm y := by
  simp only [octNorm, octMul]
  ring

def I : OctQ := ⟨0,1,0,0,0,0,0,0⟩
def J : OctQ := ⟨0,0,1,0,0,0,0,0⟩
def K : OctQ := ⟨0,0,0,0,1,0,0,0⟩

theorem nassoc : ¬ IsAssoc octOps := by
  intro h
  have := congrArg OctQ.c7 (h I J K)
  simp only [octOps, octMul, I,J,K] at this
  norm_num at this

open AffLine

set_option maxHeartbeats 2000000 in
theorem bad : ¬ SatisfiesAffineDesargues (affPlane octOps) := by
  intro h
  let z := octZero
  let u := octOne
  let a : OctQ := ⟨0,0,0,0,0,1,0,0⟩
  let c : OctQ := ⟨0,0,0,0,0,0,1,0⟩
  have H := h (z,z) (z,I) (u,z) (J,⟨-1,0,1,0,0,0,0,0⟩)
    (z,a) (K,z) (c,⟨0,0,0,0,-1,0,1,0⟩)
    (vert z) (nonvert z z) (nonvert ⟨1,0,1,0,0,0,0,0⟩ z)
    (nonvert (octNeg I) I) (nonvert (octNeg I) a)
    (nonvert u (octNeg u)) (nonvert u (octNeg K))
    (nonvert ⟨1,0,1,1,0,0,0,0⟩ I) (nonvert ⟨1,0,1,-1,0,0,0,0⟩ a)
  simp only [affPlane, octOps, z,u,a,c,I,J,K,octOne,octZero,octAdd,octNeg,octMul] at H
  norm_num at H
  cases H (by intro h; cases h)

section

variable {F : Type} [Ring F] [Inv F]

abbrev alg (F : Type) [Ring F] [Inv F] : AlgOps :=
  ⟨F,0,1,(· + ·),Neg.neg,(· * ·),Inv.inv⟩

def ev (l : AffLine F) (p : F × F) : F :=
  match l with
  | vert _ => p.1
  | nonvert m _ => p.2 - m * p.1

theorem same {l : AffLine F} {p q : F × F}
    (a : (affPlane (alg F)).onLine p l) (b : (affPlane (alg F)).onLine q l) :
    ev l (p-q) = 0 := by
  cases l <;> simp [affPlane, alg, ev] at * <;> simp [a,b,mul_sub]

theorem parEv {l r : AffLine F} (h : (affPlane (alg F)).parallel l r) :
    ev l = ev r := by
  cases l <;> cases r <;> simp [affPlane] at h <;> simp [funext_iff,ev,h]

def scale (p : F × F) (t : F) := (p.1*t,p.2*t)

omit [Inv F] in
theorem evS (l : AffLine F) (p : F × F) (t : F) :
    ev l (scale p t) = ev l p * t := by
  cases l <;> simp [scale, ev, sub_mul, mul_assoc]

omit [Inv F] in
theorem evD (l : AffLine F) (p q : F × F) :
    ev l (p-q) = ev l p - ev l q := by
  cases l <;> simp [ev,mul_sub]; abel

variable [NoZeroDivisors F]

theorem parOf {l r : AffLine F} {p : F × F} (hp : p ≠ 0)
    (a : ev l p = 0) (b : ev r p = 0) : (affPlane (alg F)).parallel l r := by
  have hn : p.1 = 0 → p.2 ≠ 0 := fun h k => hp (Prod.ext h k)
  cases l <;> cases r <;> simp [affPlane,ev,sub_eq_zero] at *
  · exact (hn a (by rw [b,a,mul_zero])).elim
  · exact (hn b (by rw [a,b,mul_zero])).elim
  · exact mul_right_cancel₀ (fun h => hn h (by rw [a,h,mul_zero])) (a.symm.trans b)

theorem sep {l r : AffLine F} {o p : F × F}
    (lo : (affPlane (alg F)).onLine o l) (ro : (affPlane (alg F)).onLine o r)
    (lr : l ≠ r) (hp : p ≠ 0) (a : ev l p = 0) : ev r p ≠ 0 := by
  intro b
  have h := parOf hp a b
  apply lr
  cases l <;> cases r <;> simp [affPlane,alg] at * <;> grind

omit [Inv F] [NoZeroDivisors F] in
theorem scaleRay (sol : ∀ x y : F, x ≠ 0 → ∃ t, x*t = y)
    {l : AffLine F} {p q : F × F} (hp : p ≠ 0)
    (a : ev l p = 0) (b : ev l q = 0) : ∃ t, q = scale p t := by
  cases l <;> simp [ev,sub_eq_zero] at a b
  · obtain ⟨t,ht⟩ := sol p.2 q.2 (fun h => hp (Prod.ext a h))
    exact ⟨t,Prod.ext (by simp [scale,a,b]) ht.symm⟩
  · obtain ⟨t,ht⟩ := sol p.1 q.1 (fun h => hp (Prod.ext h (by simp [a,h])))
    exact ⟨t,Prod.ext ht.symm (by simp [scale,a,b,mul_assoc,ht])⟩

theorem transfer (sol : ∀ x y : F, x ≠ 0 → ∃ t, x*t = y)
    {l r s : AffLine F} {o p q p' q' : F × F} {t : F}
    (lo : (affPlane (alg F)).onLine o l) (ro : (affPlane (alg F)).onLine o r)
    (lr : l ≠ r) (hp : p ≠ 0) (hq : q ≠ 0)
    (a : ev l p = 0) (b : ev r q = 0) (a' : ev l p' = 0)
    (e : ev s p = ev s q) (e' : ev s p' = ev s q') (ht : q' = scale q t) :
    p' = scale p t := by
  obtain ⟨u,rfl⟩ := scaleRay sol hp a a'
  rw [ht, evS, evS, ← e] at e'
  have hn : ev s p ≠ 0 := by
    intro h
    exact sep ro lo lr.symm hq b (by rw [parEv (parOf hp a h), ← e, h])
  rw [mul_left_cancel₀ hn e']

theorem des (sol : ∀ x y : F, x ≠ 0 → ∃ t, x*t = y) :
    SatisfiesAffineDesargues (affPlane (alg F)) := by
  intro o a b c d e f l r s u v w x y z ol orr os lr rs ls al dl br er cs fs
    ha hd hb he hc hf au bu dv evv bw cw ex fx ay cy dz fz uv wx
  change F × F at o a b c d e f
  change AffLine F at l r s u v w x y z
  have side {i j : AffLine F} {p q : F × F} (ij : (affPlane (alg F)).parallel i j)
      (pj : (affPlane (alg F)).onLine p j) (qj : (affPlane (alg F)).onLine q j) :
      ev i (p-o) = ev i (q-o) := by
    rw [parEv ij, ← sub_eq_zero, ← evD, sub_sub_sub_cancel_right]
    exact same pj qj
  obtain ⟨t, ht⟩ := scaleRay sol (sub_ne_zero.mpr hb) (same br orr) (same er orr)
  have D := transfer sol ol orr lr (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)
    (same al ol) (same br orr) (same dl ol)
    (side (i := u) (j := u) (by cases u <;> simp [affPlane]) au bu)
    (side uv dv evv) ht
  have G := transfer sol os orr rs.symm (sub_ne_zero.mpr hc) (sub_ne_zero.mpr hb)
    (same cs os) (same br orr) (same fs os)
    (side (i := w) (j := w) (by cases w <;> simp [affPlane]) cw bw)
    (side wx fx ex) ht
  have ne : d ≠ f := by
    intro h
    subst f
    exact sep ol os ls (sub_ne_zero.mpr hd) (same dl ol) (same fs os)
  refine parOf (sub_ne_zero.mpr ne) ?_ (same dz fz)
  rw [← sub_sub_sub_cancel_right d f o, evD, D, G, evS, evS,
    side (i := y) (j := y) (by cases y <;> simp [affPlane]) ay cy, sub_self]

end

theorem assocDes (D : AlgOps) (h : IsAltDivAlg D) (as : IsAssoc D) :
    SatisfiesAffineDesargues (affPlane D) := by
  obtain ⟨_,aa,ac,az,an,mu,um,ld,rd,_,_,_,li,iv,_⟩ := h
  let : Zero D.Carrier := ⟨D.zero⟩
  let : One D.Carrier := ⟨D.one⟩
  let : Add D.Carrier := ⟨D.add⟩
  let : Neg D.Carrier := ⟨D.neg⟩
  let : Mul D.Carrier := ⟨D.mul⟩
  let : Ring D.Carrier := {
    zero := D.zero
    one := D.one
    add := D.add
    neg := D.neg
    mul := D.mul
    add_assoc := aa
    add_comm := ac
    add_zero := az
    zero_add := fun x => (ac _ _).trans (az x)
    neg_add_cancel := fun x => (ac _ _).trans (an x)
    nsmul := nsmulRec
    zsmul := zsmulRec
    mul_assoc := as
    mul_one := mu
    one_mul := um
    left_distrib := ld
    right_distrib := rd
    zero_mul := by
      intro x
      have e := rd D.zero D.zero x
      rw [az] at e
      change D.mul D.zero x = D.zero
      generalize D.mul D.zero x = y at e ⊢
      exact ((az y).symm.trans (congrArg (D.add y) (an y).symm)).trans
        ((aa _ _ _).symm.trans ((congrArg (fun t => D.add t (D.neg y)) e.symm).trans (an y)))
    mul_zero := by
      intro x
      have e := ld x D.zero D.zero
      rw [az] at e
      change D.mul x D.zero = D.zero
      generalize D.mul x D.zero = y at e ⊢
      exact ((az y).symm.trans (congrArg (D.add y) (an y).symm)).trans
        ((aa _ _ _).symm.trans ((congrArg (fun t => D.add t (D.neg y)) e.symm).trans (an y))) }
  let : NoZeroDivisors D.Carrier := ⟨by
    intro x y he
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    have hh := congrArg (fun z => D.inv x * z) he
    simp only [← mul_assoc, mul_zero] at hh
    have hi : D.inv x * x = 1 := li x hx
    rwa [hi, one_mul] at hh⟩
  let : Inv D.Carrier := ⟨D.inv⟩
  exact des (F := D.Carrier) (fun x y hx => ⟨_, iv x y hx⟩)

theorem fs {m : ℕ} (f : Fin m → ℚ) : finSum f = ∑ i, f i := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

theorem dim {n k : ℕ} {v : Fin k → Fin n → ℚ} (h : IsLinIndepFin n k v) : k ≤ n := by
  have H : LinearIndependent ℚ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply h
    intro j
    simpa [fs, Finset.sum_apply] using congrFun hc j
  simpa using H.fintype_card_le_finrank

theorem dot (x y : List ℚ) (m : ℕ) (h : x.length ≤ m) :
    listDot x y = ∑ i : Fin m, listGet x i.val * listGet y i.val := by
  induction m generalizing x y with
  | zero => simp at h; simp [h,listDot]
  | succ m ih =>
    cases x with
    | nil => simp [listDot,listGet,List.getD]
    | cons a x =>
      cases y with
      | nil => simp [listDot,listGet,List.getD]
      | cons b y =>
        simp at h
        rw [listDot, ih x y h, Fin.sum_univ_succ]
        simp [listGet,List.getD]

def ix {n : ℕ} (i : Fin n) : Fin (2*n) := ⟨2*i.val,by omega⟩
def iy {n : ℕ} (i : Fin n) : Fin (2*n) := ⟨2*i.val+1,by omega⟩

theorem expand {k m : ℕ} (c : Fin k → ℚ) (x y : Fin k → Fin m → ℚ) :
    (∑ i, ∑ j, c i * c j * (∑ t, x i t * y j t)) =
      ∑ t, (∑ i, c i * x i t) * (∑ j, c j * y j t) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun t j => (∑ i, c i * x i t) * (c j * y j t))]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

theorem bound {n k : ℕ} {v : Fin k → BnVec n} (h : IsTotallyIsotropicB n k v) : k ≤ n := by
  let x := fun i j => (v i).hyp (ix j)
  let y := fun i j => (v i).hyp (iy j)
  apply dim (v := fun i j => x i j - y i j)
  intro c hc
  simp only [fs,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] at hc
  have H (t : ℕ) : (∀ j, (∑ i, c i * x i j) = 0) ∧
      (∑ i, c i * listGet (v i).aniso t) = 0 := by
    let m := (Finset.univ.sup fun i => (v i).aniso.length) + t + 1
    let z := fun i (j : Fin m) => listGet (v i).aniso j.val
    have eq (i j : Fin k) :
        (∑ l, x i l * y j l) + (∑ l, y i l * x j l) +
          2 * (∑ l, z i l * z j l) = 0 := by
      have hh := h.2 i j
      unfold bFormB bFormD at hh
      rw [fs, Finset.sum_add_distrib, dot _ _ m (by
        have := Finset.le_sup (f := fun i => (v i).aniso.length) (Finset.mem_univ i)
        unfold m
        omega)] at hh
      exact hh
    have E := Finset.sum_eq_zero (s := Finset.univ) (fun i _ =>
      Finset.sum_eq_zero (s := Finset.univ) (fun j _ =>
        (congrArg (fun a => c i * c j * a) (eq i j)).trans (mul_zero _)))
    simp only [mul_add,mul_zero,Finset.sum_add_distrib,Finset.sum_const_zero,
      mul_left_comm (c _ * c _) (2 : ℚ), ← Finset.mul_sum, expand, ← hc] at E
    let X := fun j => ∑ i, c i * x i j
    let Z := fun j => ∑ i, c i * z i j
    change (∑ j, X j * X j) + (∑ j, X j * X j) + 2 * (∑ j, Z j * Z j) = 0 at E
    have u := Finset.sum_nonneg (s := Finset.univ) (fun j _ => mul_self_nonneg (X j))
    have w := Finset.sum_nonneg (s := Finset.univ) (fun j _ => mul_self_nonneg (Z j))
    have zero {r : ℕ} (f : Fin r → ℚ) (hf : (∑ j, f j * f j) = 0) (j : Fin r) :
        f j = 0 :=
      mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_self_nonneg (f i))).mp hf j (Finset.mem_univ j))
    exact ⟨zero X (by linarith), zero Z (by linarith) ⟨t,by unfold m; omega⟩⟩
  apply h.1 c
  · intro j
    rw [fs]
    let i : Fin n := ⟨j.val/2, by omega⟩
    have e : j = ix i ∨ j = iy i := by simp [Fin.ext_iff,i,ix,iy]; omega
    rcases e with e | e <;> rw [e]
    · exact (H 0).1 i
    · exact (hc i).symm.trans ((H 0).1 i)
  · intro t
    rw [fs]
    exact (H t).2

def liftV {n : ℕ} (p : Fin (2*n) → ℚ) : BnVec n := ⟨p,[]⟩

theorem liftIso {n k : ℕ} {v : Fin k → Fin (2*n) → ℚ} (h : IsTotallyIsotropicD n k v) :
    IsTotallyIsotropicB n k (fun i => liftV (n := n) (v i)) := by
  refine ⟨fun c hc _ => h.1 c hc, fun i j => ?_⟩
  simp [bFormB,liftV,listDot,h.2]

theorem frame (n : ℕ) : ∃ v, IsTotallyIsotropicD n n v := by
  refine ⟨fun i j => if j = ix i then 1 else 0, ?_, ?_⟩
  · intro c h i
    have e (j : Fin n) : ix i = ix j ↔ i = j := by simp [ix,Fin.ext_iff]
    simpa [fs,e] using h (ix i)
  · intro i j
    have e (a b : Fin n) : iy a ≠ ix b := by simp [iy,ix,Fin.ext_iff]; omega
    change finSum (fun l : Fin n =>
      (if ix l = ix i then 1 else 0) * (if iy l = ix j then 1 else 0)
      + (if iy l = ix i then 1 else 0) * (if ix l = ix j then 1 else 0)) = 0
    simp [fs,e]

def unitL (i : ℕ) : List ℚ := List.replicate i 0 ++ [1]

theorem unitGet (i j : ℕ) : listGet (unitL i) j = if j = i then 1 else 0 := by
  induction i generalizing j with
  | zero => cases j <;> simp [listGet,unitL,List.getD]
  | succ i ih =>
    cases j with
    | zero => simp [unitL,List.replicate_succ,listGet,List.getD]
    | succ j => simpa [unitL,List.replicate_succ,listGet,List.getD] using ih j

theorem many (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    ∃ p, IsLinIndepB n k p ∧ ∀ i, bFormB n (p i) (p i) = 0 := by
  let v : Fin (2*n) → ℚ := fun j =>
    if j.val = 0 then 1 else if j.val = 1 then -1 else 0
  refine ⟨fun i => ⟨v,unitL i.val⟩, ?_, ?_⟩
  · intro c _ h i
    simpa [fs,unitGet,Fin.val_inj] using h i.val
  · intro i
    have d : listDot (unitL i.val) (unitL i.val) = 1 := by
      rw [dot _ _ (i.val+1) (by simp [unitL]), Finset.sum_eq_single (Fin.last i.val)]
      · simp [unitGet]
      · intro j _ hj
        have : j.val ≠ i.val := fun h => hj (Fin.ext h)
        simp [unitGet,this]
      · simp
    have b : bFormD n v v = -2 := by
      unfold bFormD
      rw [fs, Finset.sum_eq_single (⟨0,hn⟩ : Fin n)]
      · norm_num [v]
      · intro j _ hj
        have : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp [v,show 2*j.val ≠ 1 by omega,this]
      · simp
    norm_num [bFormB,b,d]

theorem pull {P Q : IncPlane} (e : PlaneEmbed P Q) (h : SatisfiesAffineDesargues Q) :
    SatisfiesAffineDesargues P := by
  intro o a b c d f g l r s u v w x y z ol orr os lr rs ls al dl br fr cs gs
    ha hd hb hf hc hg au bu dv fv bw cw fx gx ay cy dz gz uv wx
  have il : Function.Injective e.mapLine := fun _ _ => e.injLine _ _
  have ip : Function.Injective e.mapPt := fun _ _ => e.injPt _ _
  exact e.reflPar _ _ (h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (e.presOn _ _ ol) (e.presOn _ _ orr) (e.presOn _ _ os)
    (il.ne lr) (il.ne rs) (il.ne ls)
    (e.presOn _ _ al) (e.presOn _ _ dl) (e.presOn _ _ br) (e.presOn _ _ fr)
    (e.presOn _ _ cs) (e.presOn _ _ gs)
    (ip.ne ha) (ip.ne hd) (ip.ne hb) (ip.ne hf) (ip.ne hc) (ip.ne hg)
    (e.presOn _ _ au) (e.presOn _ _ bu) (e.presOn _ _ dv) (e.presOn _ _ fv)
    (e.presOn _ _ bw) (e.presOn _ _ cw) (e.presOn _ _ fx) (e.presOn _ _ gx)
    (e.presOn _ _ ay) (e.presOn _ _ cy) (e.presOn _ _ dz) (e.presOn _ _ gz)
    (e.presPar _ _ uv) (e.presPar _ _ wx))

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_162183.main := by
  refine ⟨⟨alt,normO,nassoc,assocDes,bad,fun D h a e => bad (pull e (assocDes D h a))⟩, ?_, ?_⟩
  · intro n hn
    refine ⟨fun k v hk h => ⟨by omega,h.1⟩, frame n, fun v h => ?_⟩
    have := bound (liftIso h)
    omega
  · intro n hn
    obtain ⟨v,h⟩ := frame n
    refine ⟨⟨_,liftIso h⟩, fun w hw => ?_, fun N => ⟨many n hn _, fun w hw => ?_⟩⟩
    · have := bound hw
      omega
    · have := dim hw
      omega
