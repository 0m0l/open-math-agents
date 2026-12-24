import OMAStatements.S_mo_309387
import Mathlib

open OMA.S_mo_309387
namespace K
variable {A : Type*} [CommRing A] {n : ℕ}

abbrev M (n : ℕ) := Fin n → Bool
abbrev E (n : ℕ) (A : Type*) := M n → A
def sn (s : M n) (b : Bool) : M (n+1) := Fin.snoc s b
def R (f : E (n+1) A) (b : Bool) : E n A := fun s => f (sn s b)
def X (x : Fin (n+1) → A) : Fin n → A := fun i => x i.castSucc
def P (f : E n A) : E n A := fun s => koszulSign (extDeg s) * f s

omit [CommRing A] in
lemma extR {f g : E (n+1) A} (h : R f false = R g false) (k : R f true = R g true) :
    f = g := by
  funext s
  cases s using Fin.snocCases with
  | snoc s b => cases b
                · exact congrFun h s
                · exact congrFun k s

@[simp] lemma sc (s : M n) (b : Bool) (i : Fin n) : sn s b i.castSucc = s i :=
  Fin.snoc_castSucc _ _ _

@[simp] lemma sl (s : M n) (b : Bool) : sn s b (Fin.last n) = b :=
  Fin.snoc_last _ _

@[simp] lemma deg (s : M n) (b : Bool) :
    extDeg (sn s b) = extDeg s + if b then 1 else 0 := by
  unfold extDeg
  rw [Fin.sum_univ_castSucc]
  simp

lemma sg (i : ℕ) : koszulSign (A := A) (i+1) = -koszulSign i := by
  unfold koszulSign
  split_ifs <;> first | omega | simp

lemma tc (s : M n) (b : Bool) (i : Fin n) :
    toggleMask (sn s b) i.castSucc true = sn (toggleMask s i true) b := by
  funext j
  cases j using Fin.lastCases <;> simp [toggleMask, Ne.symm (Fin.castSucc_ne_last i)]

lemma tl (s : M n) (b : Bool) : toggleMask (sn s b) (Fin.last n) true = sn s true := by
  funext j
  cases j using Fin.lastCases <;> simp [toggleMask]

lemma pc (s : M n) (b : Bool) (i : Fin n) :
    signPos (sn s b) i.castSucc = signPos s i := by
  unfold signPos
  rw [Fin.sum_univ_castSucc]
  simp [not_lt.mpr (Fin.castSucc_lt_last i).le]

lemma pl (s : M n) (b : Bool) : signPos (sn s b) (Fin.last n) = extDeg s := by
  unfold signPos
  rw [Fin.sum_univ_castSucc]
  simp [extDeg]

lemma d0 (x : Fin (n+1) → A) (f : E (n+1) A) :
    R (koszulDiff x f) false = koszulDiff (X x) (R f false) + x (Fin.last n) • P (R f true) := by
  funext s
  simp only [R, koszulDiff, Fin.sum_univ_castSucc, sc, sl, tc, tl, pc, pl, X, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, P, if_true]
  ring

lemma d1 (x : Fin (n+1) → A) (f : E (n+1) A) :
    R (koszulDiff x f) true = koszulDiff (X x) (R f true) := by
  funext s
  simp [R, koszulDiff, Fin.sum_univ_castSucc, tc, pc, X]

lemma sub (s t : M n) (b c : Bool) :
    (∀ i, sn s b i = true → sn t c i = true) ↔
    (∀ i, s i = true → t i = true) ∧ (b = true → c = true) := by
  simp [Fin.forall_fin_succ', and_comm]

lemma dif (s t : M n) (b c : Bool) :
    diffMask (sn s b) (sn t c) = sn (diffMask s t) (b && !c) := by
  funext j
  cases j using Fin.lastCases <;> simp [diffMask]

lemma inv (s t : M n) (b c : Bool) :
    invCount (sn s b) (sn t c) = invCount s t + if b then extDeg t else 0 := by
  have h (i : Fin n) : ¬Fin.last n < i.castSucc := not_lt.mpr (Fin.castSucc_lt_last i).le
  unfold invCount
  simp only [Fin.sum_univ_castSucc, sc, sl, h, Fin.castSucc_lt_last, Fin.castSucc_lt_castSucc_iff]
  cases b <;> simp [extDeg]

lemma sgm (i j : ℕ) : koszulSign (A := A) (i+j) = koszulSign i * koszulSign j := by
  induction j with
  | zero => simp [koszulSign]
  | succ j ih => rw [← Nat.add_assoc, sg, sg j, ih, mul_neg]

lemma smulSum (a : A) (F : M n → A) :
    sumMasks (fun s => a * F s) = a * sumMasks F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumMasks, sumMasks, mul_add]
    exact congrArg₂ (· + ·) (ih (R F false)) (ih (R F true))

lemma sz : sumMasks (m := n) (fun _ => (0 : A)) = 0 := by
  induction n <;> simp_all [sumMasks]

lemma w0 (f g : E (n+1) A) :
    R (wedge f g) false = wedge (R f false) (R g false) := by
  funext s
  unfold R wedge
  rw [sumMasks]
  simp only [← show ∀ (s : M n) b, sn s b = Fin.snoc s b from fun _ _ => rfl,
    sub, dif, inv]
  simp [sz]

lemma w1 (f g : E (n+1) A) :
    R (wedge f g) true = wedge (R f false) (R g true) + wedge (R f true) (P (R g false)) := by
  funext s
  unfold R wedge
  rw [sumMasks]
  simp only [← show ∀ (s : M n) b, sn s b = Fin.snoc s b from fun _ _ => rfl,
    sub, dif, inv]
  simp [P, sgm, mul_assoc, mul_left_comm, mul_comm]

lemma da (x : Fin n → A) (f g : E n A) :
    koszulDiff x (f + g) = koszulDiff x f + koszulDiff x g := by
  funext s
  simp [koszulDiff, mul_add, ite_add_ite, ← Finset.sum_add_distrib]

lemma ds (x : Fin n → A) (a : A) (f : E n A) :
    koszulDiff x (a • f) = a • koszulDiff x f := by
  funext s
  simp [koszulDiff, Finset.mul_sum, mul_ite, mul_left_comm, mul_assoc]

lemma wa (f g h : E n A) : wedge (f+g) h = wedge f h + wedge g h ∧
    wedge f (g+h) = wedge f g + wedge f h := by
  have add (F G : M n → A) : sumMasks (fun s => F s + G s) = sumMasks F + sumMasks G := by
    clear f g h
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [sumMasks]
      erw [ih (fun s => F (sn s false)) (fun s => G (sn s false)),
          ih (fun s => F (sn s true)) (fun s => G (sn s true))]
      exact add_add_add_comm _ _ _ _
  constructor <;> funext s <;> simp [wedge, ← add, ite_add_ite, mul_add, add_mul]

lemma ws (a : A) (f g : E n A) : wedge (a • f) g = a • wedge f g ∧
    wedge f (a • g) = a • wedge f g := by
  constructor <;> funext s <;> simp [wedge, ← smulSum, mul_ite, mul_assoc, mul_left_comm, mul_comm]

lemma pp (f : E n A) : P (P f) = f := by
  funext s
  unfold P koszulSign
  split <;> simp

lemma pa (f g : E n A) : P (f + g) = P f + P g := by
  funext s
  simp [P, mul_add]

lemma ps (a : A) (f : E n A) : P (a • f) = a • P f := by
  funext s
  simp [P, mul_left_comm]

lemma p0 (f : E (n+1) A) : R (P f) false = P (R f false) := by
  funext s
  simp [R,P]

lemma p1 (f : E (n+1) A) : R (P f) true = (-1 : A) • P (R f true) := by
  funext s
  simp [R,P,sg]

lemma ra (f g : E (n+1) A) (b : Bool) : R (f+g) b = R f b + R g b := rfl

lemma rs (a : A) (f : E (n+1) A) (b : Bool) : R (a • f) b = a • R f b := rfl

lemma pw (f g : E n A) : P (wedge f g) = wedge (P f) (P g) := by
  induction n with
  | zero =>
    have e (h : E 0 A) : P h = h := by funext s; simp [P,extDeg,koszulSign]
    simp [e]
  | succ n ih =>
    apply extR
    · rw [p0,w0,w0,p0,p0,ih]
    · simp only [p1,w1,p0,pa,ih,(ws _ _ _).1,(ws _ _ _).2,smul_add]

lemma pd (x : Fin n → A) (f : E n A) :
    koszulDiff x (P f) = (-1 : A) • P (koszulDiff x f) := by
  induction n with
  | zero => funext s; simp [P,koszulDiff]
  | succ n ih =>
    apply extR <;> simp only [d0,d1,p0,p1,rs,ds,ih,ps,pp,pa,smul_add]
    module

lemma dd (x : Fin n → A) (f : E n A) : koszulDiff x (koszulDiff x f) = 0 := by
  induction n with
  | zero => funext s; simp [koszulDiff]
  | succ n ih =>
    apply extR
    · rw [d0,d0,d1,da,ds,ih,pd]
      change _ = (0 : E n A)
      module
    · rw [d1,d1,ih]; rfl

lemma dw (x : Fin n → A) (f g : E n A) :
    koszulDiff x (wedge f g) = wedge (koszulDiff x f) g + wedge (P f) (koszulDiff x g) := by
  induction n with
  | zero => funext s; simp [koszulDiff,wedge,sumMasks]
  | succ n ih =>
    apply extR <;>
      simp only [d0,d1,w0,w1,ra,p0,p1,da,pa,pw,ih,pd,pp,ps,
        (wa _ _ _).1,(wa _ _ _).2,(ws _ _ _).1,(ws _ _ _).2] <;> module

lemma ph {q : ℕ} {f : E n A} (h : isHomog q f) : P f = koszulSign (A := A) q • f := by
  funext s
  by_cases e : extDeg s = q
  · simp [P,e]
  · simp [P,h s e]

lemma rule (x : Fin n → A) (q : ℕ) (f g : E n A) (h : isHomog q f) :
    koszulDiff x (wedge f g) =
      fun s => wedge (koszulDiff x f) g s + koszulSign q * wedge f (koszulDiff x g) s := by
  rw [dw, ph h, (ws _ _ _).1]
  rfl

lemma dt (s : M n) (i : Fin n) (h : s i = false) :
    extDeg (toggleMask s i true) = extDeg s + 1 := by
  unfold extDeg
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j => if s j then 1 else 0) (Finset.mem_univ i)]
  simp [toggleMask,h]
  congr 1
  apply Finset.filter_congr
  intro j hj
  simp [(Finset.mem_erase.mp hj).1]

lemma de : extDeg (emptyMask (m := n)) = 0 := by simp [extDeg, emptyMask]

lemma dj (j : Fin n) : extDeg (singletonMask j) = 1 := by simp [extDeg,singletonMask]

lemma dz {s : M n} (h : extDeg s = 0) : s = emptyMask := by
  funext i
  have e := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun j => if s j then 1 else (0 : ℕ)) (fun _ _ => Nat.zero_le _)
  simpa [emptyMask] using (e.mp h i (Finset.mem_univ i))

lemma dh (x : Fin n → A) {q : ℕ} {f : E n A} (h : isHomog q f)
    (s : M n) (hs : extDeg s + 1 ≠ q) : koszulDiff x f s = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  split
  next e => rw [h _ (by rwa [dt s i e]), mul_zero]
  · rfl

lemma scalar {f : E n A} (h : isHomog 0 f) : f = scalarElem (f emptyMask) := by
  funext s
  by_cases e : s = emptyMask
  · simp [e,scalarElem]
  · simp [scalarElem,e,h s (mt dz e)]

lemma hb (s : M n) : isHomog (extDeg s) (basisElem (A := A) s) := by
  intro t h
  simp [basisElem, show t ≠ s from fun e => h (e ▸ rfl)]

lemma hs (a : A) : isHomog (m := n) 0 (scalarElem a) := by
  intro s h
  simp [scalarElem, show s ≠ emptyMask from fun e => h (e ▸ de)]

lemma atE (x : Fin n → A) (f : E n A) :
    koszulDiff x f emptyMask = ∑ i, f (singletonMask i) * x i := by
  have t (i : Fin n) : toggleMask emptyMask i true = singletonMask i := by
    funext j
    simp [toggleMask,emptyMask,singletonMask]
  simp [koszulDiff,t,signPos,emptyMask,koszulSign,mul_comm]

lemma injS {i j : Fin n} : singletonMask i = singletonMask j ↔ i = j := by
  constructor
  · intro h
    simpa [singletonMask] using (congrFun h i).symm
  · exact congrArg _

lemma boundary (x : Fin n → A) {f : E n A} (h : isHomog 1 f) :
    koszulDiff x f = scalarElem (∑ i, f (singletonMask i) * x i) := by
  rw [← atE]
  exact scalar (fun s e => dh x h s (by omega))

lemma gen (x : Fin n → A) (i : Fin n) :
    koszulDiff x (basisElem (singletonMask i)) = scalarElem (x i) := by
  rw [boundary x (dj i ▸ hb (singletonMask i))]
  simp [basisElem,injS]

lemma ideal (x : Fin n → A) (a : A) :
    (∃ f, isHomog 1 f ∧ koszulDiff x f = scalarElem a) ↔ inIdeal x a := by
  constructor
  · rintro ⟨f,_,e⟩
    exact ⟨fun i => f (singletonMask i), by rw [← atE, e]; simp [scalarElem]⟩
  · rintro ⟨c,rfl⟩
    let f : E n A := fun s => ∑ i, if s = singletonMask i then c i else 0
    have h : isHomog 1 f := by
      intro s e
      exact Finset.sum_eq_zero fun i _ =>
        if_neg (fun (eq : s = singletonMask i) => e (eq ▸ dj i))
    exact ⟨f,h,by rw [boundary x h]; simp [f,injS]⟩

lemma sne (s t : M n) (b c : Bool) : sn s b = sn t c ↔ s = t ∧ b = c := by
  constructor
  · intro h
    exact ⟨funext fun i => by simpa using congrFun h i.castSucc,
      by simpa using congrFun h (Fin.last n)⟩
  · rintro ⟨rfl,rfl⟩; rfl

lemma delta (t : M n) (F : M n → A) :
    sumMasks (fun s => if s = t then F s else 0) = F t := by
  induction n with
  | zero =>
    rw [sumMasks]
    simp [Subsingleton.elim (fun i : Fin 0 => Fin.elim0 i : M 0) t]
  | succ n ih =>
    cases t using Fin.snocCases with
    | snoc t b =>
      rw [sumMasks]
      cases b <;> simp only [← show ∀ (s : M n) b, sn s b = Fin.snoc s b from fun _ _ => rfl,
        sne] <;> simp [sz] <;> exact ih t (R F _)

lemma wb (s t : M n) (i : Fin n) (h : s i = true) (e : t = toggleMask s i false) :
    wedge (basisElem (A := A) (singletonMask i)) (basisElem t) =
      koszulSign (A := A) (invCount (singletonMask i) t) • basisElem s := by
  funext u
  let F : M n → A := fun v =>
    if ∀ j, v j = true → u j = true then
      koszulSign (invCount v (diffMask u v)) * basisElem t (diffMask u v) else 0
  have eq : wedge (basisElem (A := A) (singletonMask i)) (basisElem t) u = F (singletonMask i) := by
    rw [← delta (singletonMask i) F]
    unfold wedge
    congr 1
    funext v
    by_cases hv : v = singletonMask i <;> simp [F,basisElem,hv]
  rw [eq]
  have subu : (∀ j, singletonMask i j = true → u j = true) ↔ u i = true := by
    simp [singletonMask]
  have di (v : M n) : diffMask v (singletonMask i) = toggleMask v i false := by
    funext j
    by_cases hj : j = i <;> simp [diffMask,singletonMask,toggleMask,hj]
  by_cases hu : u = s
  · subst u
    simp [F,subu,h,di,← e,basisElem]
  · have ne (hi : u i = true) : diffMask u (singletonMask i) ≠ t := by
      rw [di,e]
      intro he
      apply hu
      funext j
      by_cases hj : j = i
      · simp [hj,h,hi]
      · simpa [toggleMask,hj] using congrFun he j
    by_cases hi : u i = true
    · simp [F,subu,hi,basisElem,ne hi,hu]
    · simp [F,subu,hi,basisElem,hu]

lemma linear_ext {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    {ι : Type*} [Fintype ι] (D : B → C) (h : ∀ a b, D (a+b) = D a + D b)
    (f : ι → B) : D (∑ i, f i) = ∑ i, D (f i) := by
  let L : B →+ C := AddMonoidHom.mk' D h
  exact map_sum L f _

lemma unique (x : Fin n → A) (D : E n A → E n A)
    (add : ∀ f g, D (f+g) = D f + D g)
    (sm : ∀ (a : A) f, D (a • f) = a • D f)
    (z : D (basisElem emptyMask) = 0)
    (one : ∀ i, D (basisElem (singletonMask i)) = scalarElem (x i))
    (leib : ∀ (q : ℕ) (f g : E n A), isHomog q f →
      D (wedge f g) = fun u => wedge (D f) g u + koszulSign q * wedge f (D g) u)
    (f : E n A) : D f = koszulDiff x f := by
  have B (s : M n) : D (basisElem s) = koszulDiff x (basisElem s) := by
    induction s using WellFounded.induction (measure (extDeg (m := n))).wf with
    | h s ih =>
      by_cases ex : ∃ i, s i = true
      · obtain ⟨i,hi⟩ := ex
        let t := toggleMask s i false
        have ht : t i = false := by simp [t,toggleMask]
        have et : toggleMask t i true = s := by
          funext j
          by_cases hj : j = i <;> simp [toggleMask,t,hj,hi]
        have lt := dt t i ht
        rw [et] at lt
        have it := ih t (show extDeg t < extDeg s by omega)
        have eq := leib _ _ (basisElem t) (hb (singletonMask i))
        have eq' := rule x _ _ (basisElem t) (hb (singletonMask i))
        rw [one,it,wb s t i hi rfl,sm] at eq
        rw [gen,wb s t i hi rfl,ds] at eq'
        have he := eq.trans eq'.symm
        unfold koszulSign at he
        split at he <;> simpa using he
      · have es : s = emptyMask := by
          push Not at ex
          funext i
          simpa [emptyMask] using ex i
        rw [es,z]
        funext u
        exact (dh x (hb emptyMask) u (by rw [de]; omega)).symm
  have exp : f = ∑ s : M n, f s • basisElem s := by
    funext u
    simp [Finset.sum_apply,basisElem]
  rw [exp,linear_ext D add,linear_ext _ (da x)]
  exact Finset.sum_congr rfl fun s _ => by rw [sm,ds,B]

lemma chars {r : ℕ} (Q : (Fin n → ℤ) → (Fin r → ℤ)) (t : Fin r → A)
    (add : ∀ v w, Q (v+w) = Q v + Q w)
    (sm : ∀ (c : ℤ) v, Q (fun j => c * v j) = fun a => c * Q v a)
    (v : Fin n → ℤ) : inIdeal (transgressionImages Q t) (evalChar t (Q v)) := by
  refine ⟨fun i => (v i : A), ?_⟩
  have h : Q v = ∑ i, Q (fun j => v i * charBasis i j) := by
    rw [← linear_ext Q add]
    congr 1
    funext j
    simp [Finset.sum_apply,charBasis]
  unfold transgressionImages evalChar
  rw [h]
  simp only [sm,Finset.sum_apply,Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

def pair (f g : E n A) : E (n+1) A :=
  fun s => if s (Fin.last n) then g (X s) else f (X s)

omit [CommRing A] in
lemma rpair (f g : E n A) : R (pair f g) false = f ∧ R (pair f g) true = g := by
  have e (s : M n) (b : Bool) : X (sn s b) = s := by funext i; simp [X]
  constructor <;> funext s <;> simp [R,pair,e]

lemma hp {q : ℕ} {f g : E n A} (h : isHomog (q+1) f) (k : isHomog q g) :
    isHomog (q+1) (pair f g) := by
  intro s
  cases s using Fin.snocCases with
  | snoc s b =>
    change extDeg (sn s b) ≠ q+1 → R (pair f g) b s = 0
    cases b
    · rw [(rpair f g).1,deg]; simp; exact h s
    · rw [(rpair f g).2,deg]; simp; exact k s

lemma ac (x : Fin n → A) (reg : isRegularSeq x) (q : ℕ) (f : E n A)
    (h : isHomog (q+1) f) (c : koszulDiff x f = 0) :
    ∃ g, isHomog (q+2) g ∧ koszulDiff x g = f := by
  induction n generalizing q with
  | zero =>
    refine ⟨0,fun _ _ => rfl,?_⟩
    funext s
    rw [h s (by simp [extDeg])]
    simp [koszulDiff]
  | succ n ih =>
    let a := x (Fin.last n)
    let u := R f false
    let v := R f true
    have hu : isHomog (q+1) u := fun s e => h (sn s false) (by simpa using e)
    have hv : isHomog q v := fun s e => h (sn s true) (by simpa using e)
    have r : isRegularSeq (X x) := fun i b => reg i.castSucc b
    have cu : koszulDiff (X x) u + a • P v = 0 :=
      (d0 x f).symm.trans (congrArg (fun w => R w false) c)
    have cv : koszulDiff (X x) v = 0 :=
      (d1 x f).symm.trans (congrArg (fun w => R w true) c)
    have liftV : ∃ w, isHomog (q+1) w ∧ koszulDiff (X x) w = v := by
      cases q with
      | succ q => exact ih (X x) r q v hv cv
      | zero =>
        have mem : inIdeal (X x) (a * v emptyMask) := by
          refine ⟨fun i => -u (singletonMask i), ?_⟩
          have eq := congrFun cu emptyMask
          simp only [Pi.add_apply,atE,Pi.smul_apply,smul_eq_mul,P,de,koszulSign,
            Nat.zero_mod,if_true,one_mul,Pi.zero_apply] at eq
          simp only [neg_mul,Finset.sum_neg_distrib]
          exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans eq)
        have mv : inIdeal (X x) (v emptyMask) := reg (Fin.last n) _ mem
        obtain ⟨w,hw,ew⟩ := (ideal _ _).mpr mv
        exact ⟨w,hw,ew.trans (scalar hv).symm⟩
    obtain ⟨w,hw,ew⟩ := liftV
    let b := u + (-a) • P w
    have hb' : isHomog (q+1) b := by
      intro s e
      simp [b,P,hu s e,hw s e]
    have cb : koszulDiff (X x) b = 0 := by
      unfold b
      rw [da,ds,pd,ew,← cu]
      module
    obtain ⟨z,hz,ez⟩ := ih (X x) r q b hb' cb
    refine ⟨pair z w,hp hz hw,extR ?_ ?_⟩
    · rw [d0,(rpair z w).1,(rpair z w).2,ez]
      change u + (-a) • P w + a • P w = u
      module
    · rw [d1,(rpair z w).2,ew]

end K

theorem OMA.solution : type_of% @OMA.S_mo_309387.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro A inst m r k Q I t add sm ker
    refine ⟨K.gen _,?_,?_,fun j => (ker _).mpr ⟨charBasis j,rfl⟩⟩
    · intro a
      funext s
      exact K.dh _ (K.hs a) s (by omega)
    · intro χ h
      obtain ⟨v,rfl⟩ := (ker χ).mp h
      exact K.chars Q t add sm v
  · intro A inst n x f
    exact ⟨fun h => funext fun s => K.dh x h s (by omega),
      fun q h s e => K.dh x h s (by omega), K.dd x f⟩
  · intro A inst n x
    exact ⟨K.rule x, K.unique x⟩
  · intro A inst n x a
    exact K.ideal x a
  · intro A inst n x
    exact K.ac x
