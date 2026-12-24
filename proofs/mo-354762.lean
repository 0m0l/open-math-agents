import OMAStatements.S_mo_354762
import Mathlib

open OMA.S_mo_354762

noncomputable section
namespace ShiftProof

abbrev E := ℕ → ℤ
abbrev R := AddMonoidAlgebra ℤ E

def ex : List ℕ → E
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: xs, i+1 => ex xs i

lemma ex_norm (m : List ℕ) : ex (normExp m) = ex m := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    simp only [normExp]
    split
    · rename_i h
      rw [h.2] at ih
      funext i
      cases i with
      | zero => simp [ex,h.1]
      | succ i => exact congrFun ih i
    · funext i
      cases i with
      | zero => rfl
      | succ i => exact congrFun ih i

lemma norm_zero (m : List ℕ) (h : ex m = 0) : normExp m = [] := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    have ha := congrFun h 0
    have hm : ex m = 0 := funext fun i => congrFun h (i+1)
    simp [ex] at ha
    simp [normExp,ha,ih hm]

lemma ex_iff (m n : List ℕ) : ex m = ex n ↔ normExp m = normExp n := by
  refine ⟨?_, fun h => by rw [← ex_norm m, h, ex_norm]⟩
  induction m generalizing n with
  | nil => exact fun h => (norm_zero n h.symm).symm
  | cons a m ih =>
    cases n with
    | nil => exact norm_zero _
    | cons b n =>
      intro h
      have ha := congrFun h 0
      have hm : ex m = ex n := funext fun i => congrFun h (i+1)
      simp [ex] at ha
      simp only [normExp,ha,ih n hm]

lemma ex_add (m n : List ℕ) : ex (expAdd m n) = ex m + ex n := by
  unfold expAdd
  rw [ex_norm]
  induction m generalizing n with
  | nil => simp [expAddRaw, show ex [] = 0 from rfl]
  | cons a m ih =>
    cases n with
    | nil => simp [expAddRaw, show ex [] = 0 from rfl]
    | cons b n =>
      funext i
      cases i with
      | zero => simp [expAddRaw,ex]
      | succ i => exact congrFun (ih n) i

def unitE (i : ℕ) : E := fun j => if i = j then 1 else 0

lemma ex_inc (m : List ℕ) (i : ℕ) :
    ex (incExpRaw m i) = ex m + unitE i := by
  funext j
  induction i generalizing m j with
  | zero => cases m <;> cases j <;> simp [incExpRaw,ex,unitE]
  | succ i ih =>
    cases m <;> cases j <;> simp [incExpRaw,ex,unitE]
    · rename_i j; simpa [ex,unitE] using ih [] j
    · simpa [ex,unitE] using ih _ _

lemma ex_dec (m : List ℕ) (i : ℕ) (h : ex m i ≠ 0) :
    ex (decExpRaw m i) = ex m - unitE i := by
  funext j
  induction i generalizing m j with
  | zero =>
    cases m <;> cases j <;> simp [ex,decExpRaw,unitE] at *; omega
  | succ i ih =>
    cases m with
    | nil => simp [ex] at h
    | cons a m =>
      cases j with
      | zero => simp [decExpRaw,ex,unitE]
      | succ j => simpa [unitE,ex,decExpRaw] using ih m h j

def X (e : E) : R := AddMonoidAlgebra.single e 1

lemma X_add (e f : E) : X (e+f) = X e * X f := by
  simp [X, AddMonoidAlgebra.single_mul_single]

def V : Poly → R
  | [] => 0
  | (a,m) :: f => (a : R) * X (ex m) + V f

lemma V_append (f g : Poly) : V (f ++ g) = V f + V g := by
  induction f with
  | nil => simp [V]
  | cons t f ih => cases t; simp [V,ih,add_assoc]

lemma V_scale (a : ℤ) (f : Poly) : V (polyScale a f) = (a : R) * V f := by
  induction f with
  | nil => simp [polyScale,V]
  | cons t f ih =>
    rcases t with ⟨b,m⟩
    change V ((a*b,m) :: polyScale a f) = _
    rw [V,ih,V,Int.cast_mul]
    ring

lemma cX (a : ℤ) (e x : E) [Decidable (e = x)] :
    ((a : R) * X e).coeff x = if e = x then a else 0 := by
  rw [← zsmul_eq_mul]
  simp [X, Finsupp.single_apply]

lemma foldV (f : Poly) (m : List ℕ) (b : ℤ) :
    f.foldl (fun acc t => if normExp t.2 = normExp m then acc + t.1 else acc) b =
      b + (V f).coeff (ex m) := by
  classical
  induction f generalizing b with
  | nil => simp [V]
  | cons t f ih =>
    rcases t with ⟨a,n⟩
    simp only [List.foldl_cons,ih,V,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,cX,ex_iff]
    split <;> simp [add_assoc]

lemma coeffV (f : Poly) (m : List ℕ) : coeffInt f m = (V f).coeff (ex m) := by
  simpa [coeffInt] using foldV f m 0

lemma eqMod {f g : Poly} {p : ℕ} (h : V f = V g) : PolyModEq p f g := by
  intro m
  simp [coeffV,h]

def Good (p : ℕ) (v : R) := ∀ x, (p : ℤ) ∣ v.coeff x

lemma mod_zero (p : ℕ) (f : Poly) : PolyModEq p f [] ↔ Good p (V f) := by
  classical
  simp only [PolyModEq,coeffV,V,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,sub_zero]
  refine ⟨fun h x => ?_, fun h m => h _⟩
  by_cases hx : ∃ m, ex m = x
  · obtain ⟨m,rfl⟩ := hx
    exact h m
  · suffices (V f).coeff x = 0 by simp [this]
    clear h
    induction f with
    | nil => rfl
    | cons t f ih =>
      rcases t with ⟨a,m⟩
      simp [V,AddMonoidAlgebra.coeff_add,cX,ih,show ex m ≠ x from fun h => hx ⟨m,h⟩]

lemma Good.add {p : ℕ} {a b : R} (ha : Good p a) (hb : Good p b) : Good p (a+b) :=
  fun x => dvd_add (ha x) (hb x)

lemma Good.mul {p : ℕ} {a : R} (ha : Good p a) (b : R) : Good p (a*b) := by
  classical
  intro x
  rw [AddMonoidAlgebra.coeff_mul]
  apply Finset.dvd_sum
  intro u _
  apply Finset.dvd_sum
  intro v _
  dsimp only
  split
  · exact dvd_mul_of_dvd_left (ha u) _
  · exact dvd_zero _

def delta : ℕ → E
  | 0 => -unitE 0
  | i+1 => -unitE (i+1) + unitE i

def parts : ℕ → List ℕ → R
  | _, [] => 0
  | i, a :: m => (a : R) * X (delta i) + parts (i+1) m

lemma parts_norm (i : ℕ) (m : List ℕ) : parts i (normExp m) = parts i m := by
  induction m generalizing i with
  | nil => rfl
  | cons a m ih =>
    simp only [normExp]
    split
    · rename_i h
      have hh := ih (i+1)
      rw [h.2,parts] at hh
      simp [parts,h.1,← hh]
    · rw [parts,parts,ih]

lemma parts_add (i : ℕ) (m n : List ℕ) :
    parts i (expAdd m n) = parts i m + parts i n := by
  unfold expAdd
  rw [parts_norm]
  induction m generalizing i n with
  | nil => simp [expAddRaw,parts]
  | cons a m ih =>
    cases n with
    | nil => simp [expAddRaw,parts]
    | cons b n =>
      simp only [expAddRaw,parts,ih,Nat.cast_add]
      ring

lemma auxD (m : List ℕ) (i : ℕ) (l : List ℕ)
    (h : ∀ j, ex m (i+j) = ex l j) :
    V (derivMonomAux m i l) = X (ex m) * parts i l := by
  induction l generalizing i with
  | nil => simp [derivMonomAux,V,parts]
  | cons a l ih =>
    have ha : ex m i = (a : ℤ) := h 0
    have ht := ih (i+1) (fun j => by rw [Nat.add_right_comm, Nat.add_assoc]; exact h (j+1))
    by_cases hz : a = 0
    · subst a
      cases i <;> simp [derivMonomAux,parts,ht]
    have hd := ex_dec m i (by rw [ha]; exact_mod_cast hz)
    cases i with
    | zero =>
      simp only [derivMonomAux,if_neg hz,V_append,V,ex_norm,hd,sub_eq_add_neg,
        X_add,ht,parts,delta,Int.ofNat_eq_natCast,Int.cast_natCast]
      ring
    | succ i =>
      simp only [derivMonomAux,if_neg hz,V_append,V,ex_norm,ex_inc,hd,sub_eq_add_neg,
        X_add,ht,parts,delta,Int.ofNat_eq_natCast,Int.cast_natCast]
      ring

lemma monoD (m : List ℕ) : V (derivMonom m) = X (ex m) * parts 0 m := by
  unfold derivMonom
  rw [auxD _ _ _ (by simp),ex_norm,parts_norm]

def D (f : Poly) := V (derivD f)

lemma D_cons (a : ℤ) (m : List ℕ) (f : Poly) :
    D ((a,m)::f) = (a : R) * X (ex m) * parts 0 m + D f := by
  change V (polyScale a (derivMonom m) ++ derivD f) = _
  rw [V_append,V_scale,monoD,← mul_assoc]
  rfl

lemma D_append (f g : Poly) : D (f ++ g) = D f + D g := by
  simp [D,derivD,V_append]

lemma D_scale (a : ℤ) (f : Poly) : D (polyScale a f) = (a : R) * D f := by
  induction f with
  | nil => exact (mul_zero _).symm
  | cons t f ih =>
    rcases t with ⟨b,m⟩
    change D ((a*b,m) :: polyScale a f) = _
    rw [D_cons,ih,D_cons,Int.cast_mul]
    ring

lemma pairMul (f g : Poly) :
    V (polyMul f g) = V f * V g ∧
    D (polyMul f g) = D f * V g + V f * D g := by
  have oneTerm (a : ℤ) (m : List ℕ) (l : Poly) :
      V (polyMul [(a,m)] l) = a * X (ex m) * V l ∧
      D (polyMul [(a,m)] l) = a * X (ex m) * (parts 0 m * V l + D l) := by
    induction l with
    | nil =>
      change (0 : R) = _ * 0 ∧ (0 : R) = _ * (_ * 0 + 0)
      simp
    | cons t l ih =>
      rcases t with ⟨b,n⟩
      simp only [polyMul,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.map_cons] at ih ⊢
      rw [V,D_cons,ih.1,ih.2,ex_add,X_add,parts_add,V,D_cons,Int.cast_mul]
      constructor <;> ring
  induction f with
  | nil =>
    change (0 : R) = 0 * _ ∧ (0 : R) = 0 * _ + 0 * _
    simp
  | cons t f ih =>
    rcases t with ⟨a,m⟩
    have hh : polyMul ((a,m)::f) g = polyMul [(a,m)] g ++ polyMul f g := by
      simp [polyMul]
    rw [hh,V_append,D_append,(oneTerm a m g).1,(oneTerm a m g).2,ih.1,ih.2,V,D_cons]
    constructor <;> ring

lemma vm (f g : Poly) : V (polyMul f g) = V f * V g := (pairMul f g).1

lemma dm (f g : Poly) : D (polyMul f g) = D f * V g + V f * D g := (pairMul f g).2

lemma vvar (n : ℕ) : V (polyVar n) = X (ex (varExp n)) := by
  simp [polyVar,V]

lemma ex_var (n : ℕ) : ex (varExp (n+1)) = unitE n := by
  have h : incExpRaw [] n = varExp (n+1) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [incExpRaw,ih,varExp,List.replicate_succ]
  rw [← h,ex_inc,show ex [] = 0 from rfl,zero_add]

lemma dvar (n : ℕ) : D (polyVar (n+1)) = V (polyVar n) := by
  have hp (k i : ℕ) : parts i (List.replicate k 0 ++ [1]) = X (delta (i+k)) := by
    induction k generalizing i with
    | zero => simp [parts]
    | succ k ih => simp [List.replicate_succ,parts,ih,Nat.add_right_comm i 1 k, Nat.add_assoc]
  have hx : unitE n + delta n = ex (varExp n) := by
    cases n with
    | zero => simp [delta,varExp,show ex [] = 0 from rfl]
    | succ n => rw [delta,← add_assoc,add_neg_cancel,zero_add,ex_var]
  rw [vvar,← hx,X_add]
  unfold polyVar
  rw [D_cons,ex_var,varExp,hp]
  simp [show D [] = 0 from rfl]

lemma vc : V (polyConst 1) = 1 := by
  simp [polyConst,V,show X (ex []) = 1 from rfl]

lemma dc : D (polyConst 1) = 0 := rfl

lemma d1 : D (polyVar 1) = 1 := (dvar 0).trans vc

lemma vp (f : Poly) (k : ℕ) : V (polyPow f k) = V f ^ k := by
  induction k with
  | zero => rw [polyPow,vc,pow_zero]
  | succ k ih => rw [polyPow,vm,ih,pow_succ']

lemma dp (f : Poly) (k : ℕ) :
    D (polyPow f (k+1)) = ((k+1 : ℕ) : R) * (V f ^ k * D f) := by
  induction k with
  | zero => simp [polyPow,dm,vc,dc]
  | succ k ih =>
    rw [polyPow,dm,ih,vp,pow_succ]
    push_cast
    ring

lemma xp (k : ℕ) : V (polyVar 1) ^ k = X (k • unitE 0) := by
  induction k with
  | zero => rw [pow_zero,zero_smul]; rfl
  | succ k ih => rw [pow_succ,ih,succ_nsmul,X_add,vvar,ex_var]

lemma inD (p : ℕ) (f : Poly) : InMSU p f ↔ Good p (D f) := mod_zero _ _

lemma Dzero {p : ℕ} {f : Poly} (h : D f = 0) : InMSU p f :=
  eqMod (show V (derivD f) = V [] from h)

lemma pPower (p : ℕ) (hp : 2 ≤ p) (f : Poly) : InMSU p (polyPow f p) := by
  cases p with
  | zero => omega
  | succ k =>
    rw [inD,dp]
    intro x
    rw [← nsmul_eq_mul,AddMonoidAlgebra.coeff_smul_apply,nsmul_eq_mul]
    exact dvd_mul_right _ _

lemma detect {p : ℕ} {c : ℤ} {e : E} (h : Good p (c * X e)) : (p : ℤ) ∣ c := by
  classical
  simpa only [cX,if_true] using h e

lemma smallPower (p k : ℕ) (hk : 1 ≤ k) (hkp : k < p) :
    ¬ InMSU p (polyPow (polyVar 1) k) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [inD,dp,d1,mul_one,xp,← Int.cast_natCast]
    intro h
    have hh : p ∣ k+1 := by exact_mod_cast detect h
    exact (Nat.not_le_of_lt hkp) (Nat.le_of_dvd hk hh)

def sgn (k : ℕ) : ℤ := if k % 2 = 0 then 1 else -1

def factor (n k : ℕ) : ℤ := sgn k * (fallFact n k : ℤ)

lemma ff (n k : ℕ) (h : k < n) :
    fallFact n k = (k+1) * fallFact n (k+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fallFact, if_neg (by omega)]
    conv => rhs; arg 2; rw [fallFact]
    by_cases hn : k = n
    · subst k
      have hh : fallFact n n = 1 := by cases n <;> simp [fallFact]
      simp [hh]
    · rw [if_neg (by omega),ih (by omega)]
      ring

lemma factor_next (n k : ℕ) (h : k < n) :
    (factor n k : R) = -(factor n (k+1) : R) * ((k+1 : ℕ) : R) := by
  have hs : sgn (k+1) = -sgn k := by unfold sgn; split_ifs <;> omega
  unfold factor
  rw [ff n k h,hs]
  push_cast
  ring

lemma shift_step (n k : ℕ) :
    shiftInvAux n (k+1) = shiftInvAux n k ++
      polyScale (factor n (k+1))
        (polyMul (polyPow (polyVar 1) (k+1)) (polyVar (n-(k+1)))) := rfl

lemma shiftD (n k : ℕ) (h : k ≤ n) :
    D (shiftInvAux n k) =
      (factor n k : R) * V (polyVar 1) ^ k * D (polyVar (n-k)) := by
  induction k with
  | zero => simp [shiftInvAux,D_scale,factor,sgn]
  | succ k ih =>
    rw [shift_step,D_append,ih (by omega),D_scale,dm,dp,d1,vp,
      show n-k = n-(k+1)+1 by omega,dvar,factor_next n k h]
    ring

lemma genD (n : ℕ) : D (shiftInvGen n) = 0 := by
  unfold shiftInvGen
  rw [shiftD _ _ le_rfl,Nat.sub_self,show D (polyVar 0) = 0 from dc,mul_zero]

lemma lead (n k : ℕ) (hn : 2 ≤ n) :
    (V (shiftInvAux n k)).coeff (ex (varExp n)) = (fallFact n 0 : ℤ) := by
  classical
  induction k with
  | zero =>
    rw [shiftInvAux,V_scale,vvar,cX,if_pos rfl]
    rfl
  | succ k ih =>
    have hz : ex (varExp n) 0 = 0 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Nat.add_comm,ex_var]
      simp [unitE]
    have hne : (k+1) • unitE 0 + ex (varExp (n-(k+1))) ≠ ex (varExp n) := by
      intro he
      have hh := congrFun he 0
      have pos (m : List ℕ) : 0 ≤ ex m 0 := by cases m <;> simp [ex]
      have := pos (varExp (n-(k+1)))
      simp [hz,unitE] at hh
      omega
    rw [shift_step,V_append,V_scale,vm,vp,xp,vvar,← X_add,
      AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ih,cX,if_neg hne,add_zero]

lemma nonzeroGen {p n : ℕ} (hp : IsPrimeNat p) (hn : 2 ≤ n) (hlt : n < p) :
    ¬ PolyModEq p (shiftInvGen n) [] := by
  rw [mod_zero]
  intro h
  have hh := h (ex (varExp n))
  have fact (j : ℕ) : fallFact j 0 = Nat.factorial j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [fallFact,if_neg (by omega),ih,Nat.factorial_succ]
  rw [shiftInvGen,lead n n hn,fact] at hh
  have pr : Nat.Prime p := Nat.prime_def.mpr hp
  exact (not_le_of_gt hlt) (pr.dvd_factorial.mp (by exact_mod_cast hh))

lemma idem (m : List ℕ) : normExp (normExp m) = normExp m :=
  (ex_iff _ _).mp (ex_norm m)

lemma tail_zero (i : ℕ) (m : List ℕ) (h : expWeightAux i m < i) : normExp m = [] := by
  induction m generalizing i with
  | nil => rfl
  | cons a m ih =>
    rw [expWeightAux] at h
    have ha : a = 0 := by
      by_contra hn
      have := Nat.le_mul_of_pos_right i (show 0 < a by omega)
      omega
    simp [normExp,ha,ih (i+1) (by omega)]

lemma zeroWeight (i : ℕ) (l : List ℕ) (hl : normExp l = []) : expWeightAux i l = 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    simp only [normExp] at hl
    split at hl
    · rename_i h
      simp [expWeightAux,h.1,ih _ h.2]
    · contradiction

lemma weight1 (m : List ℕ) (h : expWeight m = 1) : normExp m = [1] := by
  cases m with
  | nil => contradiction
  | cons a m =>
    norm_num [expWeight,expWeightAux] at h
    have ht := tail_zero 2 m (by omega)
    have hw := zeroWeight 2 m ht
    simp [normExp,ht,show a = 1 by omega]

lemma weight2 (m : List ℕ) (h : expWeight m = 2) :
    normExp m = [2] ∨ normExp m = [0,1] := by
  cases m with
  | nil => contradiction
  | cons a m =>
    cases m with
    | nil =>
      simp [expWeight,expWeightAux] at h
      simp [normExp,h]
    | cons b m =>
      norm_num [expWeight,expWeightAux] at h
      have ht := tail_zero 3 m (by omega)
      have hw := zeroWeight 3 m ht
      rcases (show a = 2 ∧ b = 0 ∨ a = 0 ∧ b = 1 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp [normExp,ht]

lemma step (a : ℤ) (m : List ℕ) (f : Poly) :
    V ((a,m)::f) = a * X (ex (normExp m)) + V f ∧
    D ((a,m)::f) = a * V (derivMonom (normExp m)) + D f := by
  rw [V,D_cons,monoD,parts_norm,ex_norm,mul_assoc]
  exact ⟨rfl,rfl⟩

lemma low1 (f : Poly) (h : IsHomog 1 f) : V f = D f * X (ex [1]) := by
  induction f with
  | nil => exact (zero_mul _).symm
  | cons t f ih =>
    rcases t with ⟨a,m⟩
    have hm := (idem m).symm.trans (weight1 _ (h (a,m) (by simp)))
    rw [(step a m f).1,(step a m f).2,hm,ih (fun t ht => h t (List.mem_cons_of_mem _ ht)),
      show derivMonom [1] = polyConst 1 from rfl,vc]
    ring

lemma low2 (f : Poly) (h : IsHomog 2 f) :
    ∃ a b : ℤ, V f = a * X (ex [2]) + b * X (ex [0,1]) ∧
      D f = ((2*a+b : ℤ) : R) * X (ex [1]) := by
  induction f with
  | nil =>
    refine ⟨0,0,?_⟩
    simp [V,show D [] = 0 from rfl]
  | cons t f ih =>
    rcases t with ⟨c,m⟩
    obtain ⟨a,b,hv,hd⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have hm := weight2 _ (h (c,m) (by simp))
    change normExp (normExp m) = _ ∨ normExp (normExp m) = _ at hm
    rw [idem] at hm
    rw [(step c m f).1,(step c m f).2,hv,hd]
    rcases hm with hm|hm
    · refine ⟨c+a,b,?_⟩
      rw [hm,show derivMonom [2] = [(2,[1])] from rfl,V,V]
      push_cast
      constructor <;> ring
    · refine ⟨a,c+b,?_⟩
      rw [hm,show derivMonom [0,1] = [(1,[1])] from rfl,V,V]
      push_cast
      constructor <;> ring

lemma mod2 (f : Poly) (h : IsHomog 2 f) (hf : InMSU 2 f) :
    PolyModEq 2 f (polyScale (coeffInt f [2]) (polyPow (polyVar 1) 2)) := by
  classical
  obtain ⟨a,b,hv,hd⟩ := low2 f h
  rw [inD,hd] at hf
  have hb : (2 : ℤ) ∣ b := by
    have := detect hf
    norm_num at this
    omega
  have hc : coeffInt f [2] = a := by
    rw [coeffV,hv,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,cX,cX,
      if_pos rfl,if_neg (by rw [ex_iff]; decide),add_zero]
  have hv2 : V (polyPow (polyVar 1) 2) = X (ex [2]) := by
    change V [(1,[2])] = _
    simp [V]
  intro m
  rw [coeffV,coeffV,V_scale,hc,hv2,hv,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
    add_sub_cancel_left,cX]
  split
  · exact hb
  · exact dvd_zero _

def u : Poly :=
  polyAdd (polyVar 3) (polyAdd (polyMul (polyVar 2) (polyVar 1)) (polyPow (polyVar 1) 3))

lemma uFacts : IsHomog 3 u ∧ InMSU 2 u ∧ coeffInt u (varExp 3) = 1 ∧ ¬ PolyModEq 2 u [] := by
  refine ⟨?_,?_,rfl,?_⟩
  · change IsHomog 3 [(1,[0,0,1]),(1,[1,1]),(1,[3])]
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl <;> rfl
  · intro m
    change (2 : ℤ) ∣ coeffInt [(1,[0,1]),(1,[0,1]),(1,[2]),(3,[2])] m - 0
    simp only [coeffInt,List.foldl_cons,List.foldl_nil]
    split_ifs <;> norm_num
  · intro h
    have hh := h (varExp 3)
    change (2 : ℤ) ∣ 1 - 0 at hh
    norm_num at hh

lemma updKeep (p : ℕ) (hp : 3 ≤ p) : updMap p (polyVar 1) = polyVar 1 := by
  have hn : isPowOf p 2 = false := by
    unfold isPowOf
    rw [isPowOfAux]
    simp [Nat.mod_eq_of_lt (show 2 < p by omega),show ¬ p ≤ 1 by omega]
  simp [updMap,polyVar,varExp,normExp,hasSteenrodVarAux,hn]

lemma updDrop (p : ℕ) (hp : 2 ≤ p) : updMap p (polyVar (p-1)) = [] := by
  have hn : isPowOf p p = true := by
    have one (k : ℕ) : isPowOfAux p k 1 = true := by cases k <;> simp [isPowOfAux]
    unfold isPowOf
    conv => lhs; arg 2; rw [show p = (p-1)+1 by omega]
    rw [isPowOfAux]
    simp [show p ≠ 1 by omega,show p ≠ 0 by omega,show ¬p ≤ 1 by omega,
      Nat.div_self (show 0 < p by omega),one]
  have aux (k i : ℕ) (hi : i+k+2 = p) :
      hasSteenrodVarAux p i (normExp (List.replicate k 0 ++ [1])) = true := by
    induction k generalizing i with
    | zero =>
      simp only [Nat.add_zero] at hi
      simp [normExp,hasSteenrodVarAux,hi,hn]
    | succ k ih =>
      have h := ih (i+1) (by omega)
      have ne : normExp (List.replicate k 0 ++ [1]) ≠ [] := by
        intro he
        rw [he,hasSteenrodVarAux] at h
        contradiction
      simp [List.replicate_succ,normExp,ne,hasSteenrodVarAux,h]
  rw [show p-1 = p-2+1 by omega]
  simp [updMap,polyVar,varExp,aux (p-2) 0 (by omega)]

lemma milnor (p : ℕ) (hp : 3 ≤ p) (t : ℕ) (ht : 1 ≤ t) :
    4 ≤ milnorDeg p t := by
  have hh : p ^ 1 ≤ p ^ t := Nat.pow_le_pow_right (by omega) ht
  rw [pow_one] at hh
  unfold milnorDeg
  omega

lemma constNZ (p : ℕ) (hp : 2 ≤ p) : ¬ PolyModEq p (polyConst 1) [] := by
  intro h
  have hh := h []
  change (p : ℤ) ∣ 1 - 0 at hh
  rw [sub_zero] at hh
  have hd : p ∣ 1 := by exact_mod_cast hh
  have := Nat.le_of_dvd (by decide : 0 < 1) hd
  omega

lemma mulClosed {p : ℕ} (f g : Poly) (hf : InMSU p f) (hg : InMSU p g) :
    InMSU p (polyMul f g) := by
  rw [inD] at hf hg ⊢
  rw [dm,mul_comm (V f)]
  exact (hf.mul _).add (hg.mul _)

lemma addClosed {p : ℕ} (f g : Poly) (hf : InMSU p f) (hg : InMSU p g) :
    InMSU p (polyAdd f g) := by
  rw [inD] at hf hg ⊢
  rw [polyAdd,D_append]
  exact hf.add hg

end ShiftProof
end

open ShiftProof

theorem OMA.solution : type_of% @OMA.S_mo_354762.main := by
  refine ⟨?_,⟨?_,?_⟩,⟨?_,⟨rfl,?_⟩,mod2,uFacts⟩,⟨?_,?_⟩⟩
  · intro p hp
    refine ⟨?_,?_,eqMod (dvar 0),fun n => eqMod (dvar (n+1)),Dzero dc,
      addClosed,mulClosed,pPower p hp,smallPower p⟩
    · intro f g
      apply eqMod
      rw [polyAdd,polyAdd,V_append]
      exact D_append f g
    · intro f g
      apply eqMod
      rw [polyAdd,V_append,vm,vm]
      exact dm f g
  · intro n _ m
    rw [coeffV]
    change (D (shiftInvGen n)).coeff (ex m) = 0
    rw [genD]
    rfl
  · intro p n hp hn hlt
    exact ⟨Dzero (genD n),nonzeroGen hp hn hlt⟩
  · intro p hp
    refine ⟨constNZ p hp,?_⟩
    intro f h hf
    rw [mod_zero,low1 f h]
    exact ((inD p f).mp hf).mul _
  · intro A S ha hs
    have hh := Nat.mul_le_mul ha hs
    change 1 ≤ A.dim 2 * S.dim 0 + tensorDimAux A S 2 1
    exact le_trans hh (Nat.le_add_right _ _)
  · intro p hp ho
    have h := hp.1
    have h3 : 3 ≤ p := by omega
    refine ⟨milnor p h3,Dzero (genD 2),nonzeroGen hp le_rfl h3,?_,?_⟩
    · rw [updKeep p h3]
      exact eqMod rfl
    · rw [updDrop p h]
      exact eqMod rfl
  · apply eqMod
    rfl
