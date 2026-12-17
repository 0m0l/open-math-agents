import OMAStatements.S_mo_277050
import Mathlib

open OMA.S_mo_277050 Finset
namespace Residue

lemma sf (m) (f : Fin m → ℤ) : sumFin m f = ∑ i, f i := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

lemma sn (m) (f : Fin m → ℕ) : sumFinNat m f = ∑ i, f i := by
  induction m with
  | zero => simp [sumFinNat]
  | succ m ih => rw [sumFinNat, ih, Fin.sum_univ_castSucc]; rfl

lemma eqb (m) (a b : Fin m → ℕ) : beqFinNat m a b = true ↔ a = b := by
  induction m with
  | zero => simp [beqFinNat, Subsingleton.elim a b]
  | succ m ih =>
    rw [beqFinNat, Bool.and_eq_true, ih, beq_iff_eq]
    constructor
    · rintro ⟨h,g⟩
      funext i
      exact Fin.lastCases g (fun j => congrFun h j) i
    · rintro rfl; exact ⟨rfl,rfl⟩

lemma sr (m) (f : ℕ → ℤ) : sumNatRange m f = ∑ i ∈ range (m+1), f i := by
  induction m <;> simp [sumNatRange, sum_range_succ, *]

def joinLast {m} (p : ℕ × (Fin m → ℕ)) (i : Fin (m+1)) :=
  if h : i.val < m then p.2 ⟨i.val,h⟩ else p.1

lemma box (m) (a : Fin m → ℕ) (f : (Fin m → ℕ) → ℤ) :
    sumBox m a f = ∑ b ∈ Iic a, f b := by
  induction m with
  | zero =>
    have e : Iic a = {Fin.elim0} := by ext b; simp [Subsingleton.elim b a, Subsingleton.elim (α := Fin 0 → ℕ) Fin.elim0 a]
    rw [e, sum_singleton, sumBox]
  | succ m ih =>
    rw [sumBox, sr]
    simp_rw [ih]
    refine (sum_product (range (a (Fin.last m)+1)) (Iic (fun i : Fin m => a i.castSucc)) (fun p => f (joinLast p))).symm.trans ?_
    let splitLast := fun b : Fin (m+1) → ℕ => (b (Fin.last m), fun i : Fin m => b i.castSucc)
    have inv (b) : joinLast (splitLast b) = b := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [joinLast, splitLast]
      · simp [joinLast, splitLast, j.isLt]
    apply sum_nbij' joinLast splitLast
    · intro p hp
      simp only [mem_product, mem_range, Nat.lt_succ_iff, mem_Iic] at hp
      apply mem_Iic.mpr
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [joinLast, Fin.last] using hp.1
      · simpa [joinLast, j.isLt] using hp.2 j
    · intro b hb
      replace hb := mem_Iic.mp hb
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hb _)), mem_Iic.mpr (fun i => hb _)⟩
    · intro p _
      simp [splitLast, joinLast]
    · exact fun b _ => inv b
    · intros; rfl

variable {n : ℕ}

lemma conv (P Q : Poly n) (a) :
    polyMul P Q a = ∑ b ∈ Iic a, P b * Q (a-b) := box _ _ _

lemma comm (P Q : Poly n) : polyMul P Q = polyMul Q P := by
  funext a
  rw [conv, conv]
  apply sum_nbij' (a - ·) (a - ·)
  · intro b _; exact mem_Iic.mpr (tsub_le_self)
  · intro b _; exact mem_Iic.mpr (tsub_le_self)
  · intro b h; exact tsub_tsub_cancel_of_le (mem_Iic.mp h)
  · intro b h; exact tsub_tsub_cancel_of_le (mem_Iic.mp h)
  · intro b h; rw [tsub_tsub_cancel_of_le (mem_Iic.mp h), mul_comm]

variable (i j : Fin (n+1)) (P Q R : Poly n)

lemma shift : polyMul P (mulVar i Q) = mulVar i (polyMul P Q) := by
  funext a
  rw [conv, mulVar]
  split_ifs with h
  · apply sum_eq_zero
    intro b _
    simp [mulVar, h]
  · rw [conv]
    symm
    have le : decIdx i a ≤ a := by intro l; simp only [decIdx]; split <;> omega
    refine (sum_congr rfl ?_).trans (sum_subset (Iic_subset_Iic.mpr le) ?_)
    · intro b hb
      have t := mem_Iic.mp hb i
      simp [decIdx] at t
      have e : decIdx i (a-b) = decIdx i a - b := by
        funext l; simp only [decIdx, Pi.sub_apply]; split <;> omega
      have u : (a-b) i ≠ 0 := by simp only [Pi.sub_apply]; omega
      simp only [mulVar, if_neg u, e]
    · intro b hb hn
      have t : a i - b i = 0 := by
        by_contra g
        apply hn
        apply mem_Iic.mpr
        intro l
        unfold decIdx
        split
        · subst l; exact Nat.le_sub_one_of_lt (Nat.lt_of_sub_ne_zero g)
        · exact mem_Iic.mp hb l
      simp [mulVar, t]

lemma shiftL : polyMul (mulVar i P) Q = mulVar i (polyMul P Q) := by
  rw [comm, shift, comm Q]

lemma mono (a b : MultiIdx n) : polyMul (polyMono a) (polyMono b) = polyMono (a+b) := by
  funext c
  rw [conv]
  simp only [polyMono, eqb, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_Iic]
  by_cases h : a ≤ c
  · simp only [if_pos (mem_Iic.mpr h), tsub_eq_iff_eq_add_of_le h, add_comm b]
  · have g : c ≠ a+b := by rintro rfl; exact h le_self_add
    simp [h,g]

lemma unitR : polyMul P polyOne = P := by
  rw [comm]
  funext a
  simp [conv, polyOne, eqb, show (zeroIdx : MultiIdx n) = 0 from rfl]

lemma dvar : pderiv i (mulVar j P) =
    polyAdd (mulVar j (pderiv i P)) (if i = j then P else polyZero) := by
  funext a
  by_cases h : i = j
  · subst j
    have e : decIdx i (incIdx i a) = a := by funext l; unfold decIdx incIdx; split_ifs <;> simp
    have g : a i ≠ 0 → incIdx i (decIdx i a) = a := by
      intro t; funext l; unfold incIdx decIdx; split_ifs <;> grind
    simp only [polyAdd, pderiv, mulVar, if_true, e]
    by_cases t : a i = 0
    · simp [incIdx,t,decIdx]
    · rw [if_neg t,g t]
      simp [decIdx, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr t), incIdx, add_mul]
  · have e : decIdx j (incIdx i a) = incIdx i (decIdx j a) := by
      funext l; unfold decIdx incIdx; split_ifs <;> grind
    simp only [polyAdd, mulVar, pderiv, if_neg h, polyZero, add_zero, e]
    simp [incIdx, decIdx, h, Ne.symm h, mul_ite]

lemma wt (a : MultiIdx n) : mulVar i (pderiv i P) a = (a i : ℤ) * P a := by
  by_cases h : a i = 0
  · simp [mulVar,h]
  have e : incIdx i (decIdx i a) = a := by
    funext l; unfold incIdx decIdx; split_ifs <;> grind
  simp only [mulVar, if_neg h, pderiv, e]
  simp [decIdx, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]

lemma eu (m) (h : isHomog m P) : eulerOp P = polySmul m P := by
  funext a
  simp only [eulerOp,sf,wt,← sum_mul,polySmul]
  by_cases t : P a = 0
  · simp [t]
  · rw [← h a t, mdeg,sn,Nat.cast_sum]

lemma skew (B : NM1Form n) (h : isSkewNM1 B) :
    extDerivN (extDerivNM1 B) = polyZero := by
  funext a
  simp only [extDerivN, extDerivNM1, sf, pderiv, mul_sum, polyZero]
  suffices hh : (∑ i, ∑ j, ((a i + 1 : ℕ) : ℤ) *
      (((incIdx i a j + 1 : ℕ) : ℤ) * B j i (incIdx j (incIdx i a)))) =
      -(∑ i, ∑ j, ((a i + 1 : ℕ) : ℤ) *
      (((incIdx i a j + 1 : ℕ) : ℤ) * B j i (incIdx j (incIdx i a)))) by omega
  conv_lhs => rw [sum_comm]
  simp only [← sum_neg_distrib]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  by_cases t : s = r
  · subst s; simp [h.1,polyZero]
  have e : incIdx s (incIdx r a) = incIdx r (incIdx s a) := by
    funext l; unfold incIdx; split_ifs <;> grind
  rw [h.2 s r, e]
  simp [polyNeg,incIdx,t,Ne.symm t]
  <;> ring

lemma cartan (A : NForm n) :
    extDerivNM1 (iotaEuler A) i =
      polySub (polyAdd (eulerOp (A i)) (polySmul n (A i))) (mulVar i (extDerivN A)) := by
  funext a
  have ds (r) : pderiv r (iotaEuler A r i) =
      polySub (pderiv r (mulVar r (A i))) (pderiv r (mulVar i (A r))) := by
    funext b; simp [pderiv,iotaEuler,polySub,mul_sub]
  simp only [extDerivNM1,sf,ds,dvar,if_true,polySub,polyAdd,sum_sub_distrib,
    sum_add_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,eulerOp,polySmul]
  have e : (∑ r, (if r = i then A r else polyZero) a) = A i a := by
    simp [ite_apply,polyZero]
  rw [e]
  have g : (∑ r, mulVar i (pderiv r (A r)) a) = mulVar i (extDerivN A) a := by
    by_cases t : a i = 0 <;> simp [mulVar,t,extDerivN,sf]
  rw [g]; push_cast; ring

lemma dm (a : MultiIdx n) :
    pderiv i (polyMono a) = polySmul (a i) (polyMono (decIdx i a)) := by
  funext b
  simp only [pderiv,polySmul,polyMono,eqb]
  by_cases e : incIdx i b = a
  · subst a
    have g : decIdx i (incIdx i b) = b := by funext l; unfold decIdx incIdx; split_ifs <;> simp
    rw [g]; simp [incIdx]
  · rw [if_neg e,mul_zero]
    split
    · next t =>
        by_cases z : a i = 0
        · simp [z]
        · exfalso; apply e; rw [t]; funext l; unfold incIdx decIdx; split_ifs <;> grind
    · simp

lemma df (d : ℕ) (hd : 1 ≤ d) :
    pderiv i (fermatPoly n d) = polySmul d (polyMono (singleIdx i (d-1))) := by
  funext a
  change _ * fermatPoly n d _ = _
  unfold fermatPoly
  rw [sf,mul_sum]
  change (∑ r, pderiv i (polyMono (singleIdx r d)) a) = _
  rw [sum_eq_single i]
  · rw [dm]
    have e : decIdx i (singleIdx i d) = singleIdx i (d-1) := by
      funext l; unfold decIdx singleIdx; split_ifs <;> simp
    rw [e]; simp [singleIdx]
  · intro r _ h; simp [dm,polySmul,singleIdx,Ne.symm h]
  · simp

lemma subR : polyMul P (polySub Q R) = polySub (polyMul P Q) (polyMul P R) := by
  funext a; simp [conv,polySub,mul_sub,sum_sub_distrib]

lemma smR (c : ℤ) : polyMul P (polySmul c Q) = polySmul c (polyMul P Q) := by
  funext a; simp only [conv,polySmul,mul_sum]; apply sum_congr rfl; intros; ring

lemma collect (A : NForm n) (a : MultiIdx n) :
    (∑ r, polyMul P (A r) a) = polyMul P (fun b => sumFin _ (fun r => A r b)) a := by
  simp only [conv,sf,mul_sum]; rw [sum_comm]

lemma collectV (A : NForm n) (a : MultiIdx n) :
    (∑ r, mulVar i (A r) a) = mulVar i (fun b => sumFin _ (fun r => A r b)) a := by
  by_cases t : a i = 0 <;> simp [mulVar,t,sf]

lemma rat (d k : ℕ) (F : Poly n) (A : NForm n) (hn : n ≤ (k-1)*d)
    (hf : isHomog d F) (ha : ∀ r, isHomog ((k-1)*d-n) (A r)) :
    ratExtDerivNM1 F k (iotaEuler A) =
      scaleNForm (polySub (polySmul ((k-1 : ℕ) : ℤ) (jacComb F A))
        (polyMul F (extDerivN A))) eulerForm := by
  funext m a
  have t (r) : polyMul (pderiv r F) (iotaEuler A r m) =
      polySub (polyMul (A m) (mulVar r (pderiv r F)))
        (mulVar m (polyMul (A r) (pderiv r F))) := by
    unfold iotaEuler
    rw [subR, shift, shift, shift, comm (A m), comm (A r)]
  have g : extDerivNM1 (iotaEuler A) m =
      polySub (polySmul (((k-1)*d : ℕ) : ℤ) (A m)) (mulVar m (extDerivN A)) := by
    rw [cartan,eu _ _ (ha m)]
    funext b; simp only [polySub,polyAdd,polySmul,Nat.cast_sub hn]; ring
  unfold ratExtDerivNM1 scaleNForm eulerForm
  rw [shift,unitR,sf]
  simp only [t,polySub,polySmul,sum_sub_distrib,← mul_sum]
  rw [collect F (fun r => pderiv r (iotaEuler A r m)),
      collect (A m) (fun r => mulVar r (pderiv r F)),
      collectV m (fun r => polyMul (A r) (pderiv r F))]
  change polyMul F (extDerivNM1 (iotaEuler A) m) a -
    _ * (polyMul (A m) (eulerOp F) a - mulVar m (jacComb F A) a) = _
  rw [g,eu F d hf,subR,smR,shift,smR,comm (A m)]
  simp only [polySub,polySmul,mulVar,Nat.cast_mul]
  split <;> ring

lemma degree (a b : MultiIdx n) : mdeg (a+b) = mdeg a + mdeg b := by
  simp [mdeg,sn,sum_add_distrib]

lemma oneDeg (d : ℕ) : mdeg (singleIdx i d) = d := by
  simp [mdeg,sn,singleIdx]

lemma back (a : MultiIdx n) (d) (h : d ≤ a i) :
    subAtIdx i d a + singleIdx i d = a := by
  funext l; simp only [Pi.add_apply,subAtIdx,singleIdx]; split <;> grind

lemma ferm (d k : ℕ) (a : MultiIdx n) (hd : d ≥ 1)
    (h : mdeg a + (n+1) = k*d) (hi : a i ≥ d-1) :
    ratExtDerivNM1 (fermatPoly n d) k (iotaEuler (fermatStepForm d i a)) =
      scaleNForm (polySub (polySmul (((k-1)*d : ℕ) : ℤ) (polyMono a))
        (polyMul (fermatPoly n d) (polySmul ((a i - (d-1) : ℕ) : ℤ)
          (polyMono (subAtIdx i d a))))) eulerForm := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (by intro e; simp [e] at h)
  have he := congrArg mdeg (back i a _ hi)
  rw [degree,oneDeg] at he
  have hc : (k-1)*d + d = k*d := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  have hf : isHomog d (fermatPoly n d) := by
    intro b hb
    by_contra g
    apply hb
    unfold fermatPoly; rw [sf]
    apply sum_eq_zero
    intro r _
    have t : b ≠ singleIdx r d := by rintro rfl; exact g (oneDeg _ _)
    simp [polyMono,eqb,t]
  have ha : ∀ r, isHomog ((k-1)*d-n) (fermatStepForm d i a r) := by
    intro r b hb
    by_cases t : r = i
    · simp [fermatStepForm,t,polyMono,eqb] at hb
      subst b; omega
    · simp [fermatStepForm,t,polyZero] at hb
  have je : jacComb (fermatPoly n d) (fermatStepForm d i a) = polySmul d (polyMono a) := by
    funext b
    unfold jacComb
    rw [sf,sum_eq_single i]
    · simp only [fermatStepForm,if_true,df i d hd,smR,mono,back i a _ hi]
    · intro r _ t; simp [fermatStepForm,t,conv,polyZero]
    · simp
  have de : extDerivN (fermatStepForm d i a) =
      polySmul ((a i - (d-1) : ℕ) : ℤ) (polyMono (subAtIdx i d a)) := by
    funext b
    unfold extDerivN
    rw [sf,sum_eq_single i]
    · have e : decIdx i (subAtIdx i (d-1) a) = subAtIdx i d a := by
        funext l; unfold decIdx subAtIdx; split_ifs <;> omega
      simp only [fermatStepForm,if_true,dm,e]
      simp [subAtIdx]
    · intro r _ t; simp [fermatStepForm,t,pderiv,polyZero]
    · simp
  rw [rat d k _ _ (by omega) hf ha,je,de]
  have sm : polySmul ((k-1 : ℕ) : ℤ) (polySmul d (polyMono a)) = polySmul (((k-1)*d : ℕ) : ℤ) (polyMono a) := by funext b; simp [polySmul,mul_assoc]
  rw [sm]

def den (d K q : ℕ) := d^q * fallingFact (K-1) q
def pc (d x : ℕ) := pochhammer (x%d) d (x/d)

lemma coord (d K : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n) (fuel : ℕ)
    (a : MultiIdx n) (u : ℤ) (k q : ℕ) (hu : u ≠ 0) (hk : k+q = K)
    (hp : 0 < den d K q) (h : mdeg a + (n+1) = k*d) (hf : a i ≤ fuel) :
    let r := reduceOneCoord d i fuel u (den d K q) k a
    0 < r.1.2 ∧ (r.1.1 = 0 ↔ a i % d = d-1) ∧
    (a i % d ≠ d-1 →
      (∀ l, r.2.2 l = if l = i then a i % d else a l) ∧
      r.2.1 + (q + a i / d) = K ∧ 1 ≤ r.2.1 ∧
      mdeg r.2.2 + (n+1) = r.2.1*d ∧
      r.1.1 = u * pc d (a i) ∧ r.1.2 = den d K (q + a i / d)) := by
  induction fuel generalizing a u k q with
  | zero =>
    have t : a i = 0 := by omega
    have g : 1 ≤ k := Nat.pos_of_ne_zero (by intro e; simp [e] at h)
    simp [reduceOneCoord,t,hu,show d-1 ≠ 0 by omega,show 0 ≠ d-1 by omega,
      hp,hk,h,g,pc,pochhammer]
    <;> grind
  | succ fuel ih =>
    have bound : a i ≤ mdeg a := by
      rw [mdeg,sn]; exact single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have g : 1 ≤ k := Nat.pos_of_ne_zero (by intro e; simp [e] at h)
    by_cases t : a i < d-1
    · have lt : a i < d := by omega
      simp [reduceOneCoord,t,Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt,hu,
        t.ne,hp,hk,h,g,pc,pochhammer]
      <;> grind
    have kg : 2 ≤ k := by
      by_contra! e
      rw [show k = 1 by omega,one_mul] at h
      omega
    have stop : ¬ k < 2 := by omega
    by_cases z : a i = d-1
    · simp [reduceOneCoord,stop,z,Nat.mod_eq_of_lt (show d-1 < d by omega)]
    have le : d ≤ a i := by omega
    let b := subAtIdx i d a
    have bi : b i = a i - d := by simp [b,subAtIdx]
    have hb := congrArg mdeg (back i a d le)
    rw [degree,oneDeg] at hb
    have h' : mdeg b + (n+1) = (k-1)*d := by
      change mdeg b + d = mdeg a at hb
      rw [Nat.sub_mul,one_mul]; omega
    have ed : den d K (q+1) = den d K q * (d*(k-1)) := by
      unfold den
      rw [pow_succ,fallingFact,show K-1-q = k-1 by omega]; ring
    have pp : 0 < den d K (q+1) := by rw [ed]; exact Nat.mul_pos hp (Nat.mul_pos (by omega) (by omega))
    have uu : u * ((a i-d+1 : ℕ) : ℤ) ≠ 0 := mul_ne_zero hu (by positivity)
    have recH := ih b _ (k-1) (q+1) uu (by omega) pp h' (by omega)
    have rem : a i % d = b i % d := by
      conv_lhs => rw [show a i = b i + d by omega,Nat.add_mod_right]
    have div : a i / d = b i / d + 1 := by
      conv_lhs => rw [show a i = b i + d by omega,Nat.add_div_right _ (by omega)]
    have pe : pc d (a i) = pc d (b i) * ((a i-d+1 : ℕ) : ℤ) := by
      unfold pc
      rw [rem,div,pochhammer, Nat.mul_comm (b i / d), Nat.mod_add_div,bi]
    simp only [reduceOneCoord,decide_eq_false stop,decide_eq_false t,Bool.false_or,
      Bool.false_eq_true,if_false,z,← ed]
    dsimp only at recH
    rw [rem,div,pe,show q+(b i/d+1) = q+1+b i/d by omega]
    refine ⟨recH.1,recH.2.1,fun ok => ?_⟩
    obtain ⟨lft,rgt,pos,deg,num,dn⟩ := recH.2.2 ok
    refine ⟨?_,rgt,pos,deg,?_,dn⟩
    · intro l; rw [lft]; by_cases w : l = i <;> simp [w,b,subAtIdx]
    · rw [num]; ring

def pre (a : MultiIdx n) (m) (hm : m ≤ n+1) (l : Fin m) := a (Fin.castLE hm l)

def steps (a : MultiIdx n) (m) (hm : m ≤ n+1) (d : ℕ) :=
  sumFinNat m (fun l => pre a m hm l / d)

def good (a : MultiIdx n) (d m : ℕ) := ∀ l, l.val < m → a l % d ≠ d-1

lemma loop (d K : ℕ) (a : MultiIdx n) (hn : 1 ≤ n) (hd : 2 ≤ d)
    (h : mdeg a + (n+1) = K*d) (m) (hm : m ≤ n+1) :
    let r := reduceUpTo d m hm 1 1 K a
    let q := steps a m hm d
    0 < r.1.2 ∧ (r.1.1 ≠ 0 ↔ good a d m) ∧
    (good a d m →
      (∀ l, r.2.2 l = if l.val < m then a l % d else a l) ∧
      r.2.1 + q = K ∧ 1 ≤ r.2.1 ∧
      mdeg r.2.2 + (n+1) = r.2.1*d ∧
      r.1.1 = prodPochhammer m d (pre a m hm) ∧ r.1.2 = den d K q) := by
  induction m with
  | zero =>
    have g : 1 ≤ K := Nat.pos_of_ne_zero (by intro e; simp [e] at h)
    simp [reduceUpTo,steps,sumFinNat,prodPochhammer,good,den,fallingFact,g,h]
  | succ m ih =>
    let hm' := Nat.le_of_succ_le hm
    let l : Fin (n+1) := ⟨m,hm⟩
    let r := reduceUpTo d m hm' 1 1 K a
    let q := steps a m hm' d
    have gg : good a d (m+1) ↔ good a d m ∧ a l % d ≠ d-1 := by
      constructor
      · intro w; exact ⟨fun j hj => w j (by omega), w l (Nat.lt_succ_self m)⟩
      · rintro ⟨w,v⟩ j hj
        by_cases e : j.val < m
        · exact w j e
        · have eq : j = l := Fin.ext (by change j.val = m; omega)
          exact eq.symm ▸ v
    have qs : steps a (m+1) hm d = q + a l / d := by rw [steps,sumFinNat]; rfl
    have ps : prodPochhammer (m+1) d (pre a (m+1) hm) =
        prodPochhammer m d (pre a m hm') * pc d (a l) := by rw [prodPochhammer]; rfl
    specialize ih hm'
    dsimp only at ih ⊢
    rw [reduceUpTo, gg,qs,ps]
    by_cases z : r.1.1 = 0
    · have bad : ¬good a d m := fun w => ih.2.1.mpr w z
      simp only [show (reduceUpTo d m hm' 1 1 K a).1.1 = 0 from z, if_true,bad]
      simp
    have ok := ih.2.1.mp z
    obtain ⟨coordEq,hk,_,deg,num,dn⟩ := ih.2.2 ok
    have same : r.2.2 l = a l := by simpa [l] using coordEq l
    have hp : 0 < den d K q := dn ▸ ih.1
    have ch := coord l d K hd hn (r.2.2 l) r.2.2 r.1.1 r.2.1 q z hk hp deg le_rfl
    dsimp only at ch
    simp only [show (reduceUpTo d m hm' 1 1 K a).1.1 ≠ 0 from z,if_false,dn,ok,true_and]
    rw [← same]
    refine ⟨ch.1,not_congr ch.2.1,fun v => ?_⟩
    obtain ⟨ce,ck,cp,cd,cn,cc⟩ := ch.2.2 v
    refine ⟨?_,ck,cp,cd,?_,cc⟩
    · intro j
      rw [ce,same]
      by_cases e : j = l
      · subst j; simp [l]
      · have ne : j.val ≠ m := fun u => e (Fin.ext u)
        rw [if_neg e]
        exact (coordEq j).trans (by split_ifs <;> omega)
    · exact cn.trans (congrArg (· * pc d (r.2.2 l)) num)

lemma fixed (d m : ℕ) (hm : m ≤ n+1) :
    reduceUpTo d m hm 1 1 1 (zeroIdx (n := n)) = ((1,1),1,zeroIdx) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [reduceUpTo,ih]; rfl

lemma addL : polyMul (polyAdd P Q) R = polyAdd (polyMul P R) (polyMul Q R) := by
  funext a; simp [conv,polyAdd,add_mul,sum_add_distrib]

lemma doneOne : pderiv i (mulVar i (polyOne (n := n))) = polyOne := by
  rw [dvar, if_pos rfl]
  funext a
  rw [polyAdd,wt]
  by_cases e : a = zeroIdx
  · subst a; simp [zeroIdx]
  · simp [polyOne,eqb,e]

end Residue
open Residue

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_277050.main := by
  refine ⟨fun _ m P => eu P m, fun _ B => skew B, fun _ A i => cartan i A,
    ?_, ?_, ?_, fun _ d k F A => rat d k F A, fun _ d k a i => ferm i d k a, ?_, ?_, ?_⟩
  · intro n A B h
    funext a
    have e := congrFun h a
    by_cases t : a 0 = 0
    · simpa [polyAdd,mulVar,t,polyZero,restrict0] using e
    · simp [restrict0,t,polyZero]
  · intro n U A
    dsimp only
    rw [shift,unitR,dvar,if_pos rfl,addL,shiftL]
    funext a; exact add_comm _ _
  · intro n k R
    dsimp only
    rw [doneOne,shiftL,comm polyOne R,unitR,comm polyOne,unitR]
  · intro n d k a hn hd h
    have w := loop d k a hn hd h (n+1) le_rfl
    dsimp only at w ⊢
    refine ⟨w.1,?_,fun ok => ?_⟩
    · simpa [fermatReduce,good,show ∀ j : Fin (n+1), j.val ≤ n from fun j => Nat.le_of_lt_succ j.isLt] using not_congr w.2.1
    · obtain ⟨co,rest⟩ := w.2.2 (fun j _ => ok j)
      refine ⟨fun j => ?_,rest⟩
      have e := co j
      rw [if_pos j.isLt] at e
      refine ⟨e,?_⟩
      unfold fermatReduce
      rw [e]
      have := Nat.mod_lt (a j) (by omega : d > 0)
      specialize ok j
      omega
  · intro n _
    unfold fermatReduce
    rw [fixed]
    refine ⟨?_,rfl,rfl,fun _ => rfl,fun r => df r (n+1) (by omega)⟩
    simp [mdeg,sn,zeroIdx]
  · decide
