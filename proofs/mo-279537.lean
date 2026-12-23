import OMAStatements.S_mo_279537
import Mathlib

open OMA.S_mo_279537
namespace Tilt
variable {k : Type} [Field k] {n : ℕ} {A B : Kupisch n} {I J : Interval A}


def H (I J : Interval A) := J.a.val ≤ I.a.val ∧ I.a.val ≤ J.b.val ∧ J.b.val ≤ I.b.val
instance (I J : Interval A) : Decidable (H I J) := by unfold H; infer_instance

lemma hext {f g : IntervalHom k I J} (h : ∀ v, f.val v = g.val v) : f = g := by
  cases f; cases g; congr; exact funext h

lemma inside (f : IntervalHom k I J) (v : Fin n)
    (ha : I.a.val ≤ v.val) (hb : v.val ≤ I.b.val) (hc : v.val ≤ J.b.val) :
    f.val v = f.val I.a := by
  cases n with
  | zero => exact Fin.elim0 v
  | succ n =>
   induction v using Fin.induction with
   | zero => rw [show I.a = 0 by apply Fin.ext; exact Nat.eq_zero_of_le_zero ha]
   | succ v ih =>
    by_cases t : I.a = v.succ
    · rw [t]
    have vc : v.castSucc.val = v.val := rfl
    have tv : I.a.val ≠ v.val + 1 := fun h => t (Fin.ext h)
    have e := f.comm_arrow v.castSucc (Nat.succ_lt_succ v.isLt)
    unfold arrowScalar at e
    change f.val v.succ * _ = _ at e
    simp only [Fin.val_castSucc, Fin.val_succ] at e ha hb hc
    rw [if_pos ⟨by omega, hb⟩, mul_one, ih (by omega) (by omega) (by omega)] at e
    split at e
    · simpa using e
    · rw [zero_mul] at e
      rw [e, f.zero_outside_dst I.a (by omega)]

lemma allowed (f : IntervalHom k I J) (h : f.val I.a ≠ 0) : H I J := by
  have t := not_not.mp (mt (f.zero_outside_dst I.a) h)
  refine ⟨t.1,t.2,?_⟩
  by_contra hn
  have u := I.valid.1
  have e := f.comm_arrow I.b (by omega)
  unfold arrowScalar at e
  rw [if_neg (by omega), mul_zero, if_pos ⟨by omega, by omega⟩, one_mul,
    inside f _ u le_rfl (by omega)] at e
  exact h e.symm

lemma formula (f : IntervalHom k I J) (v : Fin n) :
    f.val v = if I.a.val ≤ v.val ∧ v.val ≤ J.b.val then f.val I.a else 0 := by
  split
  · rename_i h
    by_cases t : v.val ≤ I.b.val
    · exact inside f v h.1 t h.2
    rw [f.zero_outside_src v (by omega)]
    by_contra e
    have := (allowed f (Ne.symm e)).2.2
    omega
  · rename_i h
    by_cases t : I.a.val ≤ v.val
    · exact f.zero_outside_dst _ (by omega)
    · exact f.zero_outside_src _ (by omega)

def mk (h : H I J) (r : k) : IntervalHom k I J where
  val v := if I.a.val ≤ v.val ∧ v.val ≤ J.b.val then r else 0
  zero_outside_src v hv := by unfold H at h; split <;> first | rfl | omega
  zero_outside_dst v hv := by unfold H at h; split <;> first | rfl | omega
  comm_arrow v hv := by
    unfold H at h
    unfold arrowScalar
    dsimp only
    split_ifs <;> simp <;> omega

lemma sumF {m : ℕ} (f : Fin m → k) : finSum f = ∑ i, f i := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => rw [finSum, ih, Fin.sum_univ_succ]

lemma sumH {m : ℕ} (f : Fin m → IntervalHom k I J) (v : Fin n) :
    (homFinSum f).val v = ∑ i, (f i).val v := by
  induction m with
  | zero => simp [homFinSum,homZero]
  | succ m ih => rw [homFinSum, Fin.sum_univ_succ]; exact congrArg (_ + ·) (ih _)

variable {T : Fin n → Interval A}

def iso (k : Type) [Field k] (T : Fin n → Interval A) (B : Kupisch n)
    (w : ∀ i j, IsPath B i j ↔ H (T j) (T i)) : EndAlgIso k A T B where
  toFun F i j _ := (F i j).val (T j).a
  invFun x i j := if h : IsPath B i j then mk ((w i j).mp h) (x i j h) else homZero _ _
  left_inv F := by
    funext i j
    apply hext
    intro v
    dsimp only
    rw [formula (F i j) v]
    split
    · rfl
    · rename_i h
      have z : (F i j).val (T j).a = 0 := by
        by_contra e
        exact h ((w i j).mpr (allowed _ e))
      simp [homZero,z]
  right_inv x := by
    funext i j h
    dsimp only; rw [dif_pos h]; unfold mk; dsimp only; exact if_pos ⟨le_rfl,((w i j).mp h).2.1⟩
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mul F G := by
    funext i l h
    dsimp only [endMul,nakMul]
    rw [sumH,sumF]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [homComp]
    have u := (w i l).mp h
    split
    · rename_i a
      split
      · rename_i b
        rw [formula (F i j), if_pos ⟨((w j l).mp b).1,u.2.1⟩]
      · rename_i b
        have z : (G j l).val (T l).a = 0 := by
          by_contra e
          exact b ((w j l).mpr (allowed _ e))
        rw [z,mul_zero]
    · rename_i a
      have z : (F i j).val (T j).a = 0 := by
        by_contra e
        exact a ((w i j).mpr (allowed _ e))
      rw [formula (F i j),z,ite_self,zero_mul]
  map_one := by
    funext i j h
    by_cases e : i = j
    · subst j
      simp [endOne,nakOne,homId]; exact (T i).valid.1
    · simp [endOne,nakOne,e,homZero]

lemma reg (A : Kupisch n) (i j : Fin n) :
    IsPath A i j ↔ H (projInterval A j) (projInterval A i) := by
  have t := (simpleInterval A i).valid.2
  change i.val < i.val + A.c i at t
  constructor
  · intro h
    apply allowed (projDiffHom ℚ A i j h)
    simp [projDiffHom,projInterval,h.2]
  · unfold H IsPath
    dsimp only [projInterval]
    omega

lemma alg (x y z : NakElem k A) :
    nakMul (nakMul x y) z = nakMul x (nakMul y z) ∧
    nakMul nakOne x = x ∧ nakMul x nakOne = x ∧ nakAdd x nakZero = x := by
  let e := iso k (projInterval A) A (reg A)
  obtain ⟨f,rfl⟩ : ∃ f, e.toFun f = x := ⟨_,e.right_inv x⟩
  obtain ⟨g,rfl⟩ : ∃ g, e.toFun g = y := ⟨_,e.right_inv y⟩
  obtain ⟨u,rfl⟩ : ∃ u, e.toFun u = z := ⟨_,e.right_inv z⟩
  refine ⟨?_,?_,?_,?_⟩
  · simp only [← e.map_mul]
    apply congrArg e.toFun
    funext i j
    apply hext
    intro v
    simp only [endMul,sumH,homComp,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  · rw [← e.map_one,← e.map_mul]
    apply congrArg e.toFun
    funext i j
    apply hext
    intro v
    unfold endMul
    rw [sumH,Finset.sum_eq_single i]
    · simp [homComp,endOne,homId]
      intro h
      exact ((f i j).zero_outside_dst v (by simpa using h)).symm
    · intro b _ h
      simp [homComp,endOne,Ne.symm h,homZero]
    · simp
  · rw [← e.map_one,← e.map_mul]
    apply congrArg e.toFun
    funext i j
    apply hext
    intro v
    unfold endMul
    rw [sumH,Finset.sum_eq_single j]
    · simp [homComp,endOne,homId]
      intro h
      exact ((f i j).zero_outside_src v (by simpa using h)).symm
    · intro b _ h
      simp [homComp,endOne,h,homZero]
    · simp
  · funext i j h
    exact add_zero _

def next (s : Option (Interval A)) := match s with | none => none | some K => syzygy A K
def C (k : Type) [Field k] (J : Interval A) (s : Option (Interval A)) :=
  match s.map Interval.a with
  | none => PUnit
  | some p => IntervalHom k (projInterval A p) J

def D (k : Type) [Field k] (J : Interval A) (s : Option (Interval A)) :
    C k J s → C k J (next s) := coboundaryAux k A J s

def ExactAt (k : Type) [Field k] (J : Interval A) (s : Option (Interval A)) :=
  ∀ x : C k J (next s), D k J (next s) x = cochainZeroAux k A J ((next (next s)).map Interval.a) →
    ∃ y : C k J s, D k J s y = x

lemma shift (d : ℕ) : syzygyIter A I (d+1) = next (syzygyIter A I d) := by
  rw [syzygyIter]; cases syzygyIter A I d <;> rfl

lemma iffE (d : ℕ) : ExtVanishes k A I J (d+1) ↔ ExactAt k J (syzygyIter A I d) := by
  rw [ExtVanishes]
  rfl

lemma trivialE (s : Option (Interval A)) (h : next s = none) : ExactAt k J s := by
  intro x _
  refine ⟨cochainZeroAux k A J (s.map Interval.a), ?_⟩
  have t : Subsingleton (C k J (next s)) := by rw [h]; exact inferInstanceAs (Subsingleton PUnit)
  exact Subsingleton.elim _ _

def ev (s : Option (Interval A)) : C k J s → k := by
  cases s with
  | none => exact fun _ => 0
  | some I => exact fun f : IntervalHom k (projInterval A I.a) J => f.val I.a

lemma evCast (s : Option (Interval A)) (q : Fin n) (e : s.map Interval.a = some q)
    (f : IntervalHom k (projInterval A q) J)
    (p : IntervalHom k (projInterval A q) J = C k J s) :
    ev (J := J) (k := k) s (cast p f) = f.val q := by
  cases s <;> simp at e
  subst q; rfl

lemma evD (h : I.b.val + 1 < I.a.val + A.c I.a) (f : IntervalHom k (projInterval A I.a) J) :
    ev (J := J) (k := k) (next (some I)) (D k J (some I) f) =
    f.val ⟨I.b.val+1,lt_of_lt_of_le h (A.bound _)⟩ := by
  unfold D
  rw [coboundaryAux,dif_pos h]
  let q : Fin n := ⟨I.b.val+1,lt_of_lt_of_le h (A.bound _)⟩
  have t : (next (some I)).map Interval.a = some q := by
    simp only [next,syzygy,dif_pos h]; rfl
  refine (evCast _ q t (homComp f (projDiffHom k A I.a q ⟨by
    dsimp [q]; have := I.valid.1; omega,h⟩)) (by unfold C; rw [t])).trans ?_
  dsimp only [homComp,projDiffHom]; rw [if_pos ⟨le_rfl,h⟩,mul_one]

def live (J : Interval A) (s : Option (Interval A)) : Prop :=
  match s with | none => False | some K => H (projInterval A K.a) J

instance (s : Option (Interval A)) : Decidable (live J s) := by
  cases s <;> unfold live <;> dsimp only <;> infer_instance

variable {s : Option (Interval A)}
lemma evZero (s : Option (Interval A)) :
    ev (k := k) (J := J) s (cochainZeroAux k A J (s.map Interval.a)) = 0 := by
  cases s <;> rfl

lemma inj (s : Option (Interval A)) : Function.Injective (ev (k := k) (J := J) s) := by
  cases s with
  | none => intro x y _; rfl
  | some K =>
    intro x y e
    change IntervalHom k (projInterval A K.a) J at x y
    change x.val (projInterval A K.a).a = y.val (projInterval A K.a).a at e
    apply hext
    intro v
    rw [formula x v,formula y v,e]

lemma dead (h : ¬ live J s) (x : C k J s) : ev (k := k) (J := J) s x = 0 := by
  cases s with
  | none => rfl
  | some K =>
    by_contra e
    exact h (allowed (I := projInterval A K.a) (J := J) (k := k) x e)

lemma onto (h : live J s) (r : k) : ∃ x : C k J s, ev (k := k) (J := J) s x = r := by
  cases s with
  | none => contradiction
  | some K =>
    change H (projInterval A K.a) J at h
    refine ⟨mk h r,?_⟩
    exact if_pos ⟨le_rfl,h.2.1⟩

lemma pass (h : live J (next s)) (x : C k J s) :
    ev (k := k) (J := J) (next s) (D k J s x) = ev (k := k) (J := J) s x := by
  cases s with
  | none => contradiction
  | some K =>
    simp only [next,syzygy] at h
    split at h
    · rename_i e
      change IntervalHom k (projInterval A K.a) J at x
      rw [evD e x,formula x ⟨K.b.val+1,_⟩,if_pos ⟨by
        dsimp only [projInterval]; have := K.valid.1; omega,h.2.1⟩]
      rfl
    · contradiction

def good (J : Interval A) (s : Option (Interval A)) :=
  live J (next s) → live J s ∨ live J (next (next s))
instance (s : Option (Interval A)) : Decidable (good J s) := by unfold good; infer_instance

lemma criterion : ExactAt k J s ↔ good J s := by
  constructor
  · intro e h
    by_contra! b
    obtain ⟨x,hx⟩ := onto h (1 : k)
    obtain ⟨y,rfl⟩ := e x (by
      apply inj
      rw [evZero,dead b.2])
    rw [pass h,dead b.1] at hx
    exact zero_ne_one hx
  · intro g x hx
    by_cases h : live J (next s)
    · rcases g h with a|a
      · obtain ⟨y,hy⟩ := onto a (ev (k := k) (J := J) (next s) x)
        exact ⟨y,inj _ ((pass h y).trans hy)⟩
      · refine ⟨cochainZeroAux k A J (s.map Interval.a),inj _ ?_⟩
        exact (pass h _).trans ((evZero _).trans ((pass a x).symm.trans (by rw [hx,evZero])).symm)
    · refine ⟨cochainZeroAux k A J (s.map Interval.a),inj _ ?_⟩
      rw [dead h,dead h x]

lemma tailE {d : ℕ} (h : syzygyIter A I d = none) (m : ℕ) (hm : d ≤ m) :
    syzygyIter A I m = none := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => rw [shift,ih]; rfl

lemma selfTilt (k : Type) [Field k] (A : Kupisch n) : SingleTilted k A A := by
  refine ⟨projInterval A,⟨fun i j e => congrArg Interval.a e,?_⟩,⟨iso k _ A (reg A)⟩⟩
  intro i j d hd
  cases d with
  | zero => omega
  | succ m =>
    rw [iffE]
    apply trivialE
    rw [← shift]
    apply tailE (d := 1) _ _ (by omega)
    change syzygy A (projInterval A i) = none
    unfold syzygy
    rw [dif_neg (by dsimp only [projInterval]; omega)]

lemma small (k : Type) [Field k] (T : Fin n → Interval A) (B : Kupisch n)
    (w : ∀ i j, IsPath B i j ↔ H (T j) (T i))
    (p : ∀ i j, good (T j) (some (T i)) ∧ good (T j) (next (some (T i))) ∧
      (next (next (next (some (T i))))).isNone = true) : SingleTilted k A B := by
  refine ⟨T,⟨?_,?_⟩,⟨iso k T B w⟩⟩
  · intro i j e
    have t : H (T i) (T i) := ⟨le_rfl,(T i).valid.1,le_rfl⟩
    have a := ((w i j).mpr (by rw [← e]; exact t)).1
    have b := ((w j i).mpr (by rw [← e]; exact t)).1
    omega
  intro i j d hd
  obtain ⟨a,b,c⟩ := p i j
  cases d with
  | zero => omega
  | succ m =>
    rw [iffE]
    match m with
    | 0 => exact criterion.mpr a
    | 1 => exact criterion.mpr b
    | l+2 =>
      apply trivialE
      rw [← shift]
      apply tailE (d := 3) _ _ (by omega)
      exact Option.isNone_iff_eq_none.mp c

set_option maxHeartbeats 2000000 in
lemma t0 (k : Type) [Field k] : SingleTilted k κ3Hereditary κ3RadSqZero :=
  small k (![⟨0,0,by decide⟩,⟨0,2,by decide⟩,⟨2,2,by decide⟩] : Fin 3 → Interval κ3Hereditary)
    κ3RadSqZero (by decide) (by decide)

set_option maxHeartbeats 2000000 in
lemma t1 (k : Type) [Field k] : SingleTilted k κ3RadSqZero κ3Hereditary :=
  small k (![⟨0,1,by decide⟩,⟨1,1,by decide⟩,⟨1,2,by decide⟩] : Fin 3 → Interval κ3RadSqZero)
    κ3Hereditary (by decide) (by decide)

set_option maxHeartbeats 2000000 in
lemma t2 (k : Type) [Field k] : SingleTilted k κ4Hereditary κ4Mid :=
  small k (![⟨0,0,by decide⟩,⟨0,1,by decide⟩,⟨0,3,by decide⟩,⟨3,3,by decide⟩] : Fin 4 → Interval κ4Hereditary)
    κ4Mid (by decide) (by decide)

set_option maxHeartbeats 2000000 in
lemma t3 (k : Type) [Field k] : SingleTilted k κ4Mid κ4RadSqZero :=
  small k (![⟨0,0,by decide⟩,⟨0,2,by decide⟩,⟨2,3,by decide⟩,⟨3,3,by decide⟩] : Fin 4 → Interval κ4Mid)
    κ4RadSqZero (by decide) (by decide)

set_option maxHeartbeats 2000000 in
lemma t4 (k : Type) [Field k] : SingleTilted k κ4RadSqZero κ4Mid :=
  small k (![⟨0,1,by decide⟩,⟨1,1,by decide⟩,⟨1,2,by decide⟩,⟨2,3,by decide⟩] : Fin 4 → Interval κ4RadSqZero)
    κ4Mid (by decide) (by decide)

set_option maxHeartbeats 2000000 in
lemma t5 (k : Type) [Field k] : SingleTilted k κ4Mid κ4Hereditary :=
  small k (![⟨0,2,by decide⟩,⟨1,2,by decide⟩,⟨2,2,by decide⟩,⟨2,3,by decide⟩] : Fin 4 → Interval κ4Mid)
    κ4Hereditary (by decide) (by decide)

def diag (x : NakElem k B) (i : Fin n) := x i i (simpleInterval B i).valid

lemma term {x y : NakElem k B} {i j : Fin n} {h : IsPath B i j}
    (e : nakMul x y i j h ≠ 0) :
    ∃ m, ∃ a : IsPath B i m, ∃ b : IsPath B m j, x i m a ≠ 0 ∧ y m j b ≠ 0 := by
  unfold nakMul at e
  rw [sumF] at e
  obtain ⟨m,_,u⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
  split at u <;> [skip; contradiction]
  split at u <;> [skip; contradiction]
  exact ⟨m,_,_,(mul_ne_zero_iff.mp u)⟩

lemma fixed {x l r : NakElem k B} (z : x ≠ nakZero)
    (a : nakMul l x = x) (b : nakMul x r = x) :
    ∃ i j, IsPath B i j ∧ diag l i ≠ 0 ∧ diag r j ≠ 0 := by
  classical
  have t : ∃ d : ℕ, ∃ i j, ∃ h : IsPath B i j, x i j h ≠ 0 ∧ j.val - i.val = d := by
    by_contra! e
    apply z
    funext i j h
    by_contra u
    exact e _ i j h u rfl
  obtain ⟨i,j,h,u,d⟩ := Nat.find_spec t
  refine ⟨i,j,h,?_,?_⟩
  · obtain ⟨m,p,q,v,w⟩ := term (x := l) (y := x) (h := h) (by rwa [a])
    have := Nat.find_min' t ⟨m,j,q,w,rfl⟩
    have := p.1
    have := q.1
    obtain rfl : i = m := by omega
    exact v
  · obtain ⟨m,p,q,v,w⟩ := term (x := x) (y := r) (h := h) (by rwa [b])
    have := Nat.find_min' t ⟨i,m,p,v,rfl⟩
    have := p.1
    have := q.1
    obtain rfl : j = m := by omega
    exact w

def Z (k : Type) [Field k] (T : Fin n → Interval A) : EndAlg k A T :=
  fun _ _ => homZero _ _

def E (k : Type) [Field k] (T : Fin n → Interval A) (a : Fin n) : EndAlg k A T :=
  fun i j => if i = a then endOne i j else homZero _ _

lemma leftE (a i j v : Fin n) (F : EndAlg k A T) :
    (endMul (E k T a) F i j).val v = if i = a then (F i j).val v else 0 := by
  unfold endMul
  rw [sumH,Finset.sum_eq_single i]
  · by_cases t : i = a
    · subst a; simp [E,endOne,homComp,homId]
      intro h
      exact ((F i j).zero_outside_dst v (by simpa using h)).symm
    · simp [E,t,homZero,homComp]
  · intro b _ h
    simp [homComp,E,endOne,Ne.symm h,homZero]
  · simp

lemma rightE (a i j v : Fin n) (F : EndAlg k A T) :
    (endMul F (E k T a) i j).val v = if j = a then (F i j).val v else 0 := by
  unfold endMul
  rw [sumH,Finset.sum_eq_single j]
  · by_cases t : j = a
    · subst a; simp [E,endOne,homComp,homId]
      intro h
      exact ((F i j).zero_outside_src v (by simpa using h)).symm
    · simp [E,t,homZero,homComp]
  · intro b _ h
    simp [homComp,E,endOne,h,homZero]
  · simp

lemma mapZ (e : EndAlgIso k A T B) : e.toFun (Z k T) = nakZero := by
  have t : endSmul (0 : k) (Z k T) = Z k T := by
    funext i j; apply hext; intro v; exact zero_mul _
  rw [← t,e.map_smul]
  funext i j h; exact zero_mul _

lemma nz (e : EndAlgIso k A T B) (F : EndAlg k A T) :
    e.toFun F ≠ nakZero ↔ F ≠ Z k T := by
  rw [← mapZ e]
  exact (Function.LeftInverse.injective e.left_inv).ne_iff

lemma orth (a b : Fin n) : endMul (E k T a) (E k T b) =
    if a = b then E k T a else Z k T := by
  funext i j
  apply hext
  intro v
  rw [leftE]
  by_cases t : a = b
  · subst b; by_cases u : i = a <;> simp [E,u,homZero]
  · by_cases u : i = a <;> simp [t,u,E,Z,homZero]

lemma vertices (e : EndAlgIso k A T B) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧
      ∀ a i, diag (e.toFun (E k T a)) i ≠ 0 ↔ i = f a := by
  let L := fun a => e.toFun (E k T a)
  have ex (a : Fin n) : ∃ i, diag (L a) i ≠ 0 := by
    have z : L a ≠ nakZero := by
      apply (nz e _).mpr
      intro h
      have u := congrArg (fun F : EndAlg k A T => (F a a).val (T a).a) h
      have v : (T a).a ≤ (T a).b := (T a).valid.1
      simp [E,Z,endOne,homId,homZero,v] at u
    have p : nakMul (L a) (L a) = L a := by simp [L,← e.map_mul,orth]
    obtain ⟨i,_,_,u,_⟩ := fixed z p p
    exact ⟨i,u⟩
  have unique (a b i : Fin n) (x : diag (L a) i ≠ 0) (y : diag (L b) i ≠ 0) : a = b := by
    by_contra t
    have p : nakMul (L a) (L b) = nakZero := by simp [L,← e.map_mul,orth,t,mapZ]
    have u := congrArg (fun F : NakElem k B => diag F i) p
    dsimp only [diag,nakMul,nakZero] at u
    rw [sumF,Finset.sum_eq_single i] at u
    · have h : IsPath B i i := (simpleInterval B i).valid
      rw [dif_pos h,dif_pos h] at u
      exact mul_ne_zero x y u
    · intro j _ hj
      split_ifs <;> first | rfl | (unfold IsPath at *; omega)
    · simp
  choose f hf using ex
  have injf : Function.Injective f := by
    intro a b h
    exact unique a b _ (hf a) (h.symm ▸ hf b : diag (L b) (f a) ≠ 0)
  refine ⟨f,injf,fun a i => ⟨fun h => ?_,fun h => h.symm ▸ hf a⟩⟩
  obtain ⟨b,rfl⟩ := Finite.surjective_of_injective injf i
  rw [unique a b _ h (hf b)]

lemma sandwich {l r : NakElem k B} {i j : Fin n} (p : IsPath B i j)
    (a : diag l i ≠ 0) (b : diag r j ≠ 0) :
    ∃ x : NakElem k B, nakMul (nakMul l x) r ≠ nakZero := by
  let x : NakElem k B := fun u v _ => if u = i ∧ v = j then 1 else 0
  refine ⟨x,fun h => ?_⟩
  have t := congrArg (fun F : NakElem k B => F i j p) h
  dsimp only [nakMul,nakZero] at t
  rw [sumF,Finset.sum_eq_single j] at t
  · have d : IsPath B j j := (simpleInterval B j).valid
    rw [dif_pos p,dif_pos d,sumF,Finset.sum_eq_single i] at t
    · have c : IsPath B i i := (simpleInterval B i).valid
      rw [dif_pos c,dif_pos p] at t
      exact mul_ne_zero (mul_ne_zero a (show x i j p ≠ 0 by simp [x])) b t
    · intro m _ h
      split_ifs <;> simp [x,h]
    · simp
  · intro m _ h
    split_ifs <;> simp [sumF,x,h]
  · simp

lemma block (a b : Fin n) (F : EndAlg k A T) :
    endMul (endMul (E k T a) F) (E k T b) ≠ Z k T ↔ (F a b).val (T b).a ≠ 0 := by
  constructor
  · intro z t
    apply z
    funext i j
    apply hext
    intro v
    rw [rightE,leftE]
    split_ifs <;> try rfl
    subst i; subst j
    rw [formula (F a b) v,t,ite_self]
    rfl
  · intro h t
    have e := congrArg (fun G : EndAlg k A T => (G a b).val (T b).a) t
    rw [rightE,leftE,if_pos rfl,if_pos rfl] at e
    exact h e

lemma recover (e : EndAlgIso k A T B) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧
      ∀ a b, IsPath B (f a) (f b) ↔ H (T b) (T a) := by
  obtain ⟨f,injf,hf⟩ := vertices e
  refine ⟨f,injf,fun a b => ⟨?_,?_⟩⟩
  · intro p
    obtain ⟨x,h⟩ := sandwich p ((hf a _).mpr rfl) ((hf b _).mpr rfl)
    rw [← e.right_inv x,← e.map_mul,← e.map_mul,nz,block] at h
    exact allowed _ h
  · intro h
    let F : EndAlg k A T := fun i j =>
      if t : H (T j) (T i) then mk t 1 else homZero _ _
    let G := endMul (endMul (E k T a) F) (E k T b)
    have z : e.toFun G ≠ nakZero := by
      rw [nz,block]
      dsimp only [F]
      rw [dif_pos h]
      unfold mk
      dsimp only
      rw [if_pos ⟨le_rfl,h.2.1⟩]
      exact one_ne_zero
    have x : nakMul (e.toFun (E k T a)) (e.toFun G) = e.toFun G := by
      rw [← e.map_mul]
      apply congrArg e.toFun
      funext i j; apply hext; intro v
      rw [leftE]
      unfold G
      rw [rightE,leftE]
      split_ifs <;> rfl
    have y : nakMul (e.toFun G) (e.toFun (E k T b)) = e.toFun G := by
      rw [← e.map_mul]
      apply congrArg e.toFun
      funext i j; apply hext; intro v
      rw [rightE]
      unfold G
      rw [rightE]
      split_ifs <;> rfl
    obtain ⟨i,j,p,u,v⟩ := fixed z x y
    rwa [← (hf a i).mp u,← (hf b j).mp v]

lemma ordered (h : SingleTilted k A B) :
    ∃ U : Fin n → Interval A, (∀ i j, IsPath B i j ↔ H (U j) (U i)) ∧
      ∀ i j, good (U j) (some (U i)) := by
  obtain ⟨T,ht,⟨e⟩⟩ := h
  obtain ⟨f,injf,hf⟩ := recover e
  choose g hg using Finite.surjective_of_injective injf
  refine ⟨fun i => T (g i),fun i j => ?_,fun i j => ?_⟩
  · simpa only [hg] using hf (g i) (g j)
  · exact criterion.mp ((iffE 0).mp (ht.2 (g i) (g j) 1 le_rfl))

lemma her (I : Interval κ4Hereditary) :
    I.a.val + κ4Hereditary.c I.a = 4 := by dsimp [κ4Hereditary]; omega

lemma noCross (I J : Interval κ4Hereditary) (h : H J I) (g : good J (some I)) :
    J.a.val = I.a.val ∨ I.b.val = J.b.val := by
  by_contra! e
  unfold H at h
  have t := her I
  have d : I.b.val + 1 < I.a.val + κ4Hereditary.c I.a := by omega
  have z : next (next (some I)) = none := by
    simp only [next,syzygy,dif_pos d]
    rw [dif_neg (by dsimp only [κ4Hereditary]; omega)]
  have l : live J (next (some I)) := by
    simp only [next,syzygy,dif_pos d]
    simp only [live,H,projInterval,κ4Hereditary]
    omega
  rcases g l with u|u
  · have a : J.a.val ≤ I.a.val := u.1
    omega
  · rw [z] at u
    contradiction

lemma negAB (k : Type) [Field k] : ¬ SingleTilted k κ4Hereditary κ4RadSqZero := by
  intro t
  obtain ⟨U,w,g⟩ := ordered t
  have a := (w 0 1).mp (by decide)
  have b := (w 1 2).mp (by decide)
  have c := (w 2 3).mp (by decide)
  have d := mt (w 0 2).mpr (by decide)
  have e := mt (w 1 3).mpr (by decide)
  have := noCross _ _ b (g 1 2)
  unfold H at *
  omega

lemma shortB (I : Interval κ4RadSqZero) : I.b.val ≤ I.a.val + 1 := by
  have h := I.valid.2
  dsimp only [κ4RadSqZero] at h
  split at h <;> omega

lemma negBA (k : Type) [Field k] : ¬ SingleTilted k κ4RadSqZero κ4Hereditary := by
  intro t
  obtain ⟨U,w,_⟩ := ordered t
  have a := (w 0 1).mp (by decide)
  have b := (w 1 2).mp (by decide)
  have c := (w 2 3).mp (by decide)
  have d := mt (w 1 0).mpr (by decide)
  have e := mt (w 2 1).mpr (by decide)
  have f := mt (w 3 2).mpr (by decide)
  have u := (w 0 3).mp (by decide)
  have := shortB (U 0)
  have := shortB (U 3)
  unfold H at *
  omega

lemma gl (k : Type) [Field k] (I J : Interval κ4Hereditary) (d : ℕ) (hd : 2 ≤ d) :
    ExtVanishes k κ4Hereditary I J d := by
  cases d with
  | zero => omega
  | succ m =>
    rw [iffE]
    apply trivialE
    rw [← shift]
    apply tailE (d := 2) _ _ hd
    change next (syzygy κ4Hereditary I) = none
    unfold syzygy
    split
    · simp only [next,syzygy]
      rw [dif_neg (by dsimp only [κ4Hereditary]; omega)]
    · rfl

lemma high (k : Type) [Field k] :
    ¬ ExtVanishes k κ4RadSqZero (simpleInterval κ4RadSqZero 0)
      (simpleInterval κ4RadSqZero 3) 3 := by
  rw [iffE 2,criterion]
  decide

end Tilt
open Tilt

theorem OMA.solution : type_of% @OMA.S_mo_279537.main := by
  intro k _
  have ab := negAB k
  have ba := negBA k
  have s : ¬ SymSingleTilted k κ4Hereditary κ4RadSqZero := fun h => h.elim ab ba
  exact ⟨fun _ x y z => alg x y z,fun A => selfTilt k A,⟨t0 k,t1 k⟩,
    ⟨t2 k,t3 k,t4 k,t5 k⟩,
    ⟨.step (t2 k) (.step (t3 k) (.refl _)),.step (t4 k) (.step (t5 k) (.refl _))⟩,
    ⟨ab,ba,s⟩,⟨fun h => ab (h _ _ _ (t2 k) (t3 k)),
      fun h => s (h _ _ _ (.inl (t2 k)) (.inl (t3 k)))⟩,⟨gl k,high k⟩⟩
