import OMAStatements.S_mo_65742
import Mathlib

open OMA.S_mo_65742 PowerSeries Finset
noncomputable section
namespace Sol

abbrev S := PowerSeries ℚ
abbrev der := PowerSeries.derivative ℚ

lemma qs (n : ℕ) (f : ℕ → ℚ) : qSum n f = ∑ i ∈ range n, f i := by
  induction n <;> simp [qSum, sum_range_succ, *]

lemma fac (n : ℕ) : natFact n = n.factorial := by
  induction n <;> simp [natFact, Nat.factorial, *]

lemma qp (a : ℚ) (n : ℕ) : qPow a n = a ^ n := by
  induction n <;> simp [qPow, pow_succ, *]

lemma sign (n : ℕ) : (if n % 2 = 0 then (1 : ℚ) else -1) = (-1 : ℚ)^n := by
  split
  next h => exact (Even.neg_one_pow (Nat.even_iff.mpr h)).symm
  next h => exact (Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))).symm

lemma conv (f g : S) (n : ℕ) : coeff n (f*g) =
    ∑ i ∈ range (n+1), coeff i f * coeff (n-i) g := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g) n

lemma shift (f : S) (n : ℕ) : coeff (n+1) (X*f) = coeff n f := by
  simpa using coeff_X_pow_mul f 1 n

def cut (n : ℕ) (f : S) : TPoly n := fun i => coeff i.val f
variable (n : ℕ) (f g : S)

lemma cm : tpolyMul (cut n f) (cut n g) = cut n (f*g) := by
  funext k
  unfold tpolyMul cut
  rw [qs, conv]
  apply sum_congr rfl
  intro i hi
  rw [dif_pos (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma ca : tpolyAdd (cut n f) (cut n g) = cut n (f+g) := by
  funext i
  simp [tpolyAdd, cut]

lemma co : tpolyOne n = cut n 1 := by
  funext i
  simp [cut, coeff_one, tpolyOne]

lemma cz : tpolyZero n = cut n 0 := by
  funext i
  simp [cut, tpolyZero]

lemma cp (m : ℕ) : tpolyPow (cut n f) m = cut n (f^m) := by
  induction m <;> simp only [tpolyPow, pow_zero, pow_succ, co, *, cm]

lemma cd : tpolyDeriv (cut (n+1) f) = cut n (der f) := by
  funext i
  simp [cut, tpolyDeriv, der, coeff_derivative, mul_comm]

lemma ct : tpolyTrunc (cut (n+1) f) = cut n f := rfl

lemma uniq (a b : S) (h0 : coeff 0 f = coeff 0 g)
    (hf : der f = f*a) (hg : der g = g*b)
    (h : ∀ i < n, coeff i a = coeff i b) : cut n f = cut n g := by
  induction n with
  | zero =>
    funext i
    simpa [cut, show i.val = 0 by omega] using h0
  | succ n ih =>
    have e := ih (fun i hi => h i (by omega))
    have ea : cut n a = cut n b := funext fun i => h i.val i.isLt
    have d : cut n (der f) = cut n (der g) := by rw [hf,hg,← cm,← cm,e,ea]
    rw [← cd, ← cd] at d
    funext i
    rcases i with ⟨_|k,hk⟩
    · exact h0
    · exact mul_left_cancel₀ (by positivity : ((k+1 : ℕ) : ℚ) ≠ 0)
        (congrFun d ⟨k,by omega⟩)

def ex (x : ℚ) : S := mk fun i => x^i / i.factorial

lemma ce (x : ℚ) : tpolyExp n x = cut n (ex x) := by
  funext i
  simp [cut, tpolyExp, ex, qp, fac]

lemma e0 (x : ℚ) : coeff 0 (ex x) = 1 := by simp [ex, coeff_mk]

lemma de (x : ℚ) : der (ex x) = ex x * C x := by
  ext i
  rw [der, coeff_derivative, coeff_mul_C]
  simp only [ex, coeff_mk, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hi : (i.factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma ea (x y : ℚ) : ex (x+y) = ex x * ex y := by
  ext i
  have h : der (ex x * ex y) = ex x * ex y * C (x+y) := by
    rw [Derivation.leibniz, de, de, map_add, smul_eq_mul, smul_eq_mul]
    ring
  exact congrFun (uniq i _ _ _ _ (by rw [e0, conv]; simp [e0]) (de _) h
    (fun _ _ => rfl)) ⟨i, by omega⟩

def T : S := mk (seriesInvCoeff toddDenomCoeff)
def B : S := mk toddDenomCoeff

lemma tb : T*B = 1 := by
  ext i
  cases i with
  | zero => rw [conv]; simp [T,B,seriesInvCoeff,toddDenomCoeff,natFact,coeff_one]
  | succ i =>
    rw [conv, sum_range_succ, coeff_one, if_neg (by omega)]
    simp only [T,B,coeff_mk,Nat.sub_self,
      show toddDenomCoeff 0 = 1 by simp [toddDenomCoeff,natFact],mul_one]
    rw [seriesInvCoeff, qs, ← sub_eq_add_neg, sub_eq_zero]
    apply sum_congr rfl
    intro j hj
    rw [dif_pos (mem_range.mp hj)]

lemma xb : X*B = 1 - ex (-1) := by
  ext i
  cases i with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,ex]
  | succ i =>
    rw [shift,map_sub,coeff_one,if_neg (by omega)]
    simp only [B,ex,coeff_mk,toddDenomCoeff,fac,sign,pow_succ]
    ring

lemma dt : X * der T = T - T^2 + X*T := by
  have h : T * (1 - ex (-1)) = X := by rw [← xb, mul_left_comm, tb, mul_one]
  have e := congrArg der h
  rw [Derivation.leibniz, map_sub, de, map_neg, Derivation.map_one_eq_zero, map_one,
    smul_eq_mul, smul_eq_mul] at e
  have dx : der X = 1 := derivative_X
  rw [dx] at e
  linear_combination T * e + (T - der T) * h

lemma recE (x : ℚ) (m : ℕ) :
    X * der (ex x * T^(m+1)) =
    C (↑(m+1 : ℕ) : ℚ) * (ex x * T^(m+1)) +
    C (x + ↑(m+1 : ℕ) : ℚ) * (X * (ex x * T^(m+1))) -
    C (↑(m+1 : ℕ) : ℚ) * (ex x * T^(m+2)) := by
  rw [Derivation.leibniz, de, smul_eq_mul, smul_eq_mul]
  simp only [der, derivative_pow, Nat.add_sub_cancel, map_add, map_natCast]
  simp only [pow_succ]
  have dt := dt
  unfold der at dt
  linear_combination (↑(m+1 : ℕ) : S) * ex x * T^m * dt

lemma rr (x : ℚ) : qBinomShift x n = coeff n (ex x * T^(n+1)) := by
  induction n with
  | zero => rw [conv]; simp [qBinomShift,qProd,natFact,e0,T,seriesInvCoeff]
  | succ n ih =>
    have h := congrArg (coeff (n+1)) (recE x n)
    rw [shift, der, coeff_derivative, map_sub, map_add, coeff_C_mul, coeff_C_mul,
      coeff_C_mul, shift, ← ih, Nat.cast_add, Nat.cast_one] at h
    have e : qBinomShift x (n+1) * (↑n + 1) = (x + (↑n + 1)) * qBinomShift x n := by
      simp only [qBinomShift, qProd, fac, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add,Nat.cast_one]
      field_simp
    apply mul_right_cancel₀ (by positivity : (↑n + 1 : ℚ) ≠ 0)
    linear_combination e - h

def ch : VirtualBundle → S
  | [] => 0
  | (a,m)::r => C a * ex m + ch r

lemma cch (E : VirtualBundle) : chernChar n E = cut n (ch E) := by
  induction E with
  | nil => exact cz n
  | cons p r ih =>
    rcases p with ⟨a,m⟩
    rw [chernChar,ih,ce,ch,← ca]
    congr 1
    funext k
    simp [cut,tpolySmul,coeff_C_mul]

lemma hr (E : VirtualBundle) (t : ℚ) :
    hilbertPoly n E t = coeff n (ch E * ex t * T^(n+1)) := by
  induction E with
  | nil => simp [hilbertPoly,ch]
  | cons p r ih =>
    rcases p with ⟨a,m⟩
    rw [hilbertPoly,ih,rr,ea,ch,add_mul,add_mul,map_add,← coeff_C_mul]
    congr 2
    ring

lemma todd : toddProj n = cut n (T^(n+1)) := by
  have h : toddLine n = cut n T := by funext i; simp [cut,T,toddLine]
  rw [toddProj,h,cp]

lemma toddI : toddProjInv n = cut n (B^(n+1)) := by
  have h : toddDenom n = cut n B := by funext i; simp [cut,B,toddDenom]
  rw [toddProjInv,h,cp]

lemma append (E F : VirtualBundle) : ch (E ++ F) = ch E + ch F := by
  induction E with
  | nil => simp [ch]
  | cons p r ih => cases p; simp [ch, ih, add_assoc]

lemma tensor (E F : VirtualBundle) : ch (vbTensor E F) = ch E * ch F := by
  induction E with
  | nil => simp [vbTensor,ch]
  | cons p r ih =>
    rcases p with ⟨a,m⟩
    unfold vbTensor at *
    rw [List.flatMap_cons,append,ih,ch,add_mul]
    congr 1
    clear ih
    induction F with
    | nil => simp [ch]
    | cons p s hs =>
      rcases p with ⟨b,k⟩
      rw [List.map_cons,ch,ch,hs,map_mul,Int.cast_add,ea]
      ring

lemma choose (m k : ℕ) : natChoose m k = m.choose k := by
  induction m generalizing k with
  | zero => cases k <;> simp [natChoose]
  | succ m ih => cases k <;> simp [natChoose,Nat.choose,ih]

lemma ranged (p : ℕ → ℚ × ℤ) (k : ℕ) : ch ((List.range k).map p) =
    ∑ i ∈ range k, C (p i).1 * ex (p i).2 := by
  induction k with
  | zero => simp [ch]
  | succ k ih =>
    rw [List.range_succ,List.map_append,append,ih,sum_range_succ]
    simp [ch]

lemma em (m : ℤ) (j : ℕ) : ex ((m - (j : ℤ) : ℤ) : ℚ) = ex m * ex (-1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,← mul_assoc,← ih,← ea]
    congr 1
    push_cast
    ring

lemma kos (m : ℤ) : ch (koszulRelation n m) = X^(n+1) * (B^(n+1) * ex m) := by
  rw [← mul_assoc,← mul_pow,xb,sub_eq_neg_add,add_pow,sum_mul,koszulRelation,ranged]
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [sign,choose,map_mul,map_pow,map_neg,map_one,map_natCast,em,neg_pow,one_pow]
  ring

lemma kz (m : ℤ) : chernChar n (koszulRelation n m) = tpolyZero n := by
  rw [cch,kos,cz]
  funext i
  simp [cut,coeff_X_pow_mul', Nat.not_le.mpr i.isLt]

def lin (a : ℚ) : S := 1 + C a * X

lemma cl (a : ℚ) : tpolyLinear n a = cut n (lin a) := by
  funext i
  simp only [tpolyLinear,cut,lin,map_add,coeff_one,coeff_C_mul,coeff_X]
  split_ifs <;> first | omega | simp_all

def tot : List ℚ → S
  | [] => 1
  | a::r => lin a * tot r

def roots : List ℚ → S
  | [] => 0
  | a::r => ex a + roots r

lemma tc (r : List ℚ) : totalChern n r = cut n (tot r) := by
  induction r <;> simp only [totalChern,tot,co,cl, *,cm]

lemma rc (r : List ℚ) : chernCharOfRoots n r = cut n (roots r) := by
  induction r <;> simp only [chernCharOfRoots,roots,cz,ce, *,ca]

lemma ta (r s : List ℚ) : tot (r++s) = tot r * tot s := by
  induction r <;> simp [tot, *,mul_assoc]

lemma ra (r s : List ℚ) : roots (r++s) = roots r + roots s := by
  induction r <;> simp [roots, *,add_assoc]

lemma tz (r : List ℚ) : coeff 0 (tot r) = 1 := by
  simp only [coeff_zero_eq_constantCoeff_apply]
  induction r <;> simp [tot,lin, *]

lemma rz (r : List ℚ) : coeff 0 (roots r) = r.length := by
  induction r <;> simp only [roots,map_add,e0, *,List.length_cons,List.length_nil,
    Nat.cast_zero,Nat.cast_add,Nat.cast_one,map_zero,add_comm]

def logD (f : S) : S := mk fun i => (-1 : ℚ)^i * (↑(i+1).factorial : ℚ) * coeff (i+1) f

lemma lc : newtonLogDeriv (cut (n+1) f) = cut n (logD f) := by
  funext i
  simp [newtonLogDeriv,cut,logD,sign,fac]

lemma le (a : ℚ) (i : ℕ) : coeff i (logD (ex a)) = (-1 : ℚ)^i * a^(i+1) := by
  simp only [logD,ex,coeff_mk]
  field_simp

lemma dl (a : ℚ) : der (lin a) = lin a * logD (ex a) := by
  have h : der (lin a) = C a := by
    simp [der,lin,Derivation.leibniz,derivative_X]
  rw [h,lin,add_mul,one_mul,mul_assoc]
  ext i
  rw [map_add,coeff_C_mul]
  cases i with
  | zero =>
    simp [le,show coeff 0 (X * logD (ex a)) = 0 by simp [coeff_zero_eq_constantCoeff_apply]]
  | succ i =>
    rw [shift,le,le,coeff_C]
    simp [pow_succ]
    ring

lemma newton (r : List ℚ) : der (tot r) = tot r * logD (roots r) := by
  have add (p q : S) : logD (p+q) = logD p + logD q := by
    ext i
    simp [logD,mul_add]
  induction r with
  | nil =>
    rw [tot,roots,Derivation.map_one_eq_zero,one_mul]
    ext i
    simp [logD]
  | cons a r ih =>
    rw [tot,roots,Derivation.leibniz,ih,dl,add,smul_eq_mul,smul_eq_mul]
    ring

lemma reverseN (r s : List ℚ) (hl : r.length = s.length)
    (h : cut n (tot r) = cut n (tot s)) : cut n (roots r) = cut n (roots s) := by
  funext k
  rcases k with ⟨_|i,hi⟩
  · exact (rz r).trans (by rw [hl,← rz]; rfl)
  cases n with
  | zero => omega
  | succ n =>
    have hd := congrArg tpolyDeriv h
    rw [cd,cd,newton,newton,← cm,← cm] at hd
    have e := congrArg tpolyTrunc h
    rw [ct,ct] at e
    rw [e,cm,cm] at hd
    have u : IsUnit (tot s) := by
      rw [isUnit_iff_constantCoeff,← coeff_zero_eq_constantCoeff_apply,tz]
      exact isUnit_one
    obtain ⟨v,hv⟩ := u.exists_left_inv
    have l := congrArg (tpolyMul (cut n v)) hd
    rw [cm,cm,← mul_assoc,← mul_assoc,hv,one_mul,one_mul] at l
    have z := congrFun l ⟨i,by omega⟩
    simp only [cut,logD,coeff_mk] at z
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero i (by norm_num : (-1 : ℚ) ≠ 0))
      (by positivity : ((i+1).factorial : ℚ) ≠ 0)) z

def pol (a : ℕ → ℚ) : Polynomial ℚ :=
  ∑ i ∈ range (n+1), Polynomial.monomial i (a i)

lemma uniqueP (a b : ℕ → ℚ)
    (h : ∀ t : ℚ, ∑ i ∈ range (n+1), a i * t^i = ∑ i ∈ range (n+1), b i * t^i)
    (i : ℕ) (hi : i ≤ n) : a i = b i := by
  have he : pol n a = pol n b := by
    apply Polynomial.funext
    intro t
    simpa [pol,Polynomial.eval_finsetSum,Polynomial.eval_monomial] using h t
  have e := congrArg (fun p : Polynomial ℚ => p.coeff i) he
  simpa [pol,Polynomial.coeff_monomial,hi] using e

def seq (E : VirtualBundle) (i : ℕ) : ℚ :=
  coeff (n-i) (ch E * T^(n+1)) / i.factorial

lemma expandH (E : VirtualBundle) (t : ℚ) :
    hilbertPoly n E t = ∑ i ∈ range (n+1), seq n E i * t^i := by
  rw [hr,mul_right_comm,mul_comm,conv]
  apply sum_congr rfl
  intro i _
  simp only [seq,ex,coeff_mk]
  ring

lemma recover (E : VirtualBundle) (a : ℕ → ℚ)
    (h : ∀ i ≤ n, seq n E i = a i) :
    chernChar n E = chernCharFromHilbert (fun i => a i.val) := by
  have e : (fun k : Fin (n+1) => (↑(natFact (n-k.val)) : ℚ) * a (n-k.val)) =
      cut n (ch E * T^(n+1)) := by
    funext k
    rw [← h _ (Nat.sub_le _ _),seq,fac,Nat.sub_sub_self (by omega : k.val ≤ n)]
    unfold cut
    field_simp
  unfold chernCharFromHilbert
  dsimp only
  rw [e,toddI,cm,mul_assoc,← mul_pow,tb,one_pow,mul_one,cch]

lemma inv (E : VirtualBundle) (p : TPoly n)
    (h : ∀ t, hilbertPoly n E t = tpolyEval p t) :
    chernChar n E = chernCharFromHilbert p := by
  let a := fun i => if hi : i < n+1 then p ⟨i,hi⟩ else 0
  have e : (fun i : Fin (n+1) => a i.val) = p := by funext i; simp only [a,dif_pos i.isLt]
  rw [← e]
  apply recover
  apply uniqueP
  intro t
  rw [← expandH,h,tpolyEval,qs]
  apply sum_congr rfl
  intro i hi
  simp only [a,dif_pos (mem_range.mp hi),qp]

def H (m : ℕ) : S := mk fun i => qBinomShift i m

lemma hcut (D : ℕ) : hilbertSeries n D = cut D (H n) := by
  funext i
  simp [hilbertSeries,hilbertPoly,H,cut]

lemma hz : qBinomShift 0 n = 1 := by
  have e : qProd n (fun j => (0 : ℚ) + ↑(j+1 : ℕ)) = (n.factorial : ℚ) := by
    induction n with
    | zero => simp [qProd]
    | succ n ih => rw [qProd,ih,Nat.factorial_succ,Nat.cast_mul,zero_add,mul_comm]
  rw [qBinomShift,e,fac,div_self (by positivity)]

lemma diff (x : ℚ) : qBinomShift (x+1) (n+1) - qBinomShift x (n+1) = qBinomShift (x+1) n := by
  have e : ex (x+1) * T^(n+1+1) - ex x * T^(n+1+1) =
      X * (ex (x+1) * T^(n+1)) := by
    rw [← sub_mul,show ex (x+1) - ex x = ex (x+1) * (1-ex (-1)) by
      rw [mul_sub,mul_one,← ea]; ring_nf,← xb,pow_succ]
    have h := tb
    linear_combination X * ex (x+1) * T^(n+1) * h
  rw [rr,rr,rr,← map_sub,e,shift]

lemma hs : lin (-1)^(n+1) * H n = 1 := by
  have l : lin (-1) = 1 - X := by simp [lin,sub_eq_add_neg]
  rw [l]
  induction n with
  | zero =>
    rw [pow_one,sub_mul,one_mul]
    ext i
    cases i with
    | zero => simp [H,qBinomShift,qProd,natFact,coeff_zero_eq_constantCoeff_apply]
    | succ i => rw [map_sub,shift]; simp [H,qBinomShift,qProd,natFact,coeff_one]
  | succ n ih =>
    have e : (1-X) * H (n+1) = H n := by
      rw [sub_mul,one_mul]
      ext i
      cases i with
      | zero =>
        rw [map_sub,show coeff 0 (X * H (n+1)) = 0 by simp [coeff_zero_eq_constantCoeff_apply]]
        simp only [H,coeff_mk,Nat.cast_zero,hz,sub_zero]
      | succ i =>
        rw [map_sub,shift]
        simp only [H,coeff_mk,Nat.cast_add,Nat.cast_one,diff]
    rw [pow_succ,mul_assoc,e,ih]

lemma hrr (E : VirtualBundle) (t : ℚ) :
    hilbertPoly n E t =
      tpolyMul (tpolyMul (chernChar n E) (tpolyExp n t)) (toddProj n)
        ⟨n, Nat.lt_succ_self n⟩ := by
  rw [hr,cch,ce,todd,cm,cm]
  rfl

end Sol
open Sol

theorem OMA.solution : type_of% @OMA.S_mo_65742.main := by
  refine ⟨hrr, ?_, ?_, ?_, ?_, ?_, ?_, inv, ?_⟩
  · intro n m t
    refine ⟨?_, kz n m⟩
    rw [hrr,kz,cz,ce,todd,cm,cm,zero_mul,zero_mul]
    simp [cut]
  · intro n E F
    simp only [cch,Sol.append,tensor,ca,cm,and_self]
  · intro n r s
    simp only [tc,rc,ta,ra,ca,cm,and_self]
  · intro n r
    rw [tc,rc,cd,ct,lc,cm,newton]
  · intro n r s
    rw [tc,tc,rc,rc]
    refine ⟨fun h => uniq n _ _ _ _ (by rw [tz,tz]) (newton r) (newton s) ?_,
      reverseN n r s⟩
    intro i hi
    have e : coeff (i+1) (roots r) = coeff (i+1) (roots s) :=
      congrFun h ⟨i+1,by omega⟩
    simp only [logD,coeff_mk,e]
  · intro n E F
    constructor
    · intro h
      have e := uniqueP n (seq n E) (seq n F) (fun t => by rw [← expandH,← expandH,h])
      exact (recover n E _ e).trans (recover n F (seq n F) (fun _ _ => rfl)).symm
    · intro h t
      rw [hrr,hrr,h]
  · intro n D
    rw [cl,cp,hcut,cm,hs,co]
