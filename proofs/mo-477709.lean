import OMAStatements.S_mo_477709
import Mathlib

open OMA.S_mo_477709 Finset
namespace BK
variable {r : ℕ}

lemma sf (f : Fin r → ℤ) : sumFin r f = ∑ i, f i := by
  induction r with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

lemma kc (S : ExtIdx r) (b : ℕ) :
    koszulCount r S b = ∑ i : Fin r, if i.val < b ∧ S i then 1 else 0 := by
  induction r with
  | zero => simp [koszulCount]
  | succ n ih =>
    rw [koszulCount, ih, Fin.sum_univ_castSucc]
    simp [Fin.last]

lemma change (S : ExtIdx r) (i j : Fin r) (u : Bool) :
    koszulCount r (setExt i u S) j.val + (if i < j ∧ S i then 1 else 0) =
    koszulCount r S j.val + (if i < j ∧ u then 1 else 0) := by
  rw [kc, kc, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ
    (fun k : Fin r => if k.val < j.val ∧ S k then 1 else 0) (mem_univ i)]
  have e : (∑ k ∈ univ.erase i, if k.val < j.val ∧ setExt i u S k then 1 else 0) =
      ∑ k ∈ univ.erase i, if k.val < j.val ∧ S k then 1 else 0 := by
    exact sum_congr rfl fun k hk => by simp [setExt, (mem_erase.mp hk).1]
  rw [e]
  simp only [setExt, if_true, Fin.lt_def]
  omega

lemma flip (S : ExtIdx r) {i j : Fin r} (h : i < j) (s : S i = false) :
    koszulSign j (setExt i true S) = -koszulSign j S := by
  have a := change S i j true
  simp [h,s] at a
  unfold koszulSign
  split_ifs <;> omega

lemma keep (S : ExtIdx r) {i j : Fin r} (h : j < i) :
    koszulSign j (setExt i true S) = koszulSign j S := by
  have a := change S i j true
  simp [not_lt.mpr h.le] at a
  simp [koszulSign,a]

def term (c : BKChain r) (a : PolyIdx r) (S : ExtIdx r) (i : Fin r) :=
  if S i = false ∧ 1 ≤ a i then koszulSign i S * c (decPoly i a) (setExt i true S) else 0

lemma diff (c : BKChain r) (a S) : borelDiff c a S = ∑ i, term c a S i := by
  simp [borelDiff, sf, term]

def pair (c : BKChain r) (a : PolyIdx r) (S : ExtIdx r) (i j : Fin r) :=
  term (fun b T => term c b T j) a S i

lemma anti (c : BKChain r) (a S) {i j : Fin r} (h : i < j) :
    pair c a S i j = -pair c a S j i := by
  have e : decPoly j (decPoly i a) = decPoly i (decPoly j a) := by
    funext k
    simp only [decPoly]
    split_ifs <;> rfl
  have t : setExt j true (setExt i true S) = setExt i true (setExt j true S) := by
    funext k
    simp only [setExt]
    split_ifs <;> rfl
  by_cases s : S i = false
  · simp only [pair, term, e, t, flip S h s, keep S h,
      show setExt i true S j = S j by simp [setExt,h.ne'],
      show setExt j true S i = S i by simp [setExt,h.ne],
      show decPoly i a j = a j by simp [decPoly,h.ne'],
      show decPoly j a i = a i by simp [decPoly,h.ne]]
    split_ifs <;> ring
  · simp [pair,term,s,setExt,h.ne]

lemma square (r) (c : BKChain r) : borelDiff (borelDiff c) = bkZero := by
  funext a S
  have e : borelDiff (borelDiff c) a S = ∑ i, ∑ j, pair c a S i j := by
    rw [diff]
    apply sum_congr rfl
    intro i _
    simp only [pair, term, diff]
    split <;> simp [mul_sum]
  have z : (∑ i, ∑ j, pair c a S i j) = -(∑ i, ∑ j, pair c a S i j) := by
    conv_rhs => rw [sum_comm, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h|h|h
    · exact anti c a S h
    · subst j; simp [pair,term,setExt]
    · rw [anti c a S h, neg_neg]
  rw [e]
  unfold bkZero
  omega

def active (a : PolyIdx r) (S : ExtIdx r) (i : Fin r) :=
  decide (a i > 0) || S i

lemma spec (a : PolyIdx r) (S : ExtIdx r) (m) (hm : m ≤ r) :
    match firstActiveAux a S m hm with
    | none => ∀ j : Fin r, j.val < m → active a S j = false
    | some i => i.val < m ∧ active a S i = true ∧ ∀ j < i, active a S j = false := by
  induction m with
  | zero => simp [firstActiveAux]
  | succ n ih =>
    specialize ih (by omega)
    rw [firstActiveAux]
    cases h : firstActiveAux a S n (by omega) with
    | some i =>
      rw [h] at ih
      exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩
    | none =>
      rw [h] at ih
      change ∀ j : Fin r, j.val < n → active a S j = false at ih
      dsimp only
      split_ifs
      · rename_i h'
        exact ⟨Nat.lt_succ_self n,h',fun j hj => ih j hj⟩
      · rename_i h'
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l|l
        · exact ih j l
        · have eq : j = ⟨n,hm⟩ := Fin.ext l
          subst j
          exact Bool.eq_false_iff.mpr h'

lemma same (a : PolyIdx r) (S : ExtIdx r) (i : Fin r) (p : 1 ≤ a i) :
    firstActive r (decPoly i a) (setExt i true S) = firstActive r a S := by
  have E (j : Fin r) : active (decPoly i a) (setExt i true S) j = active a S j := by
    by_cases h : j = i
    · subst j; simp [active,setExt,show a i > 0 from p]
    · simp [active,setExt,decPoly,h]
  suffices ∀ m (hm : m ≤ r), firstActiveAux (decPoly i a) (setExt i true S) m hm =
      firstActiveAux a S m hm from this r le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [firstActiveAux,firstActiveAux,ih]
    unfold active at E
    simp only [E]

lemma signOne (S : ExtIdx r) (i : Fin r) (h : ∀ j < i, S j = false) :
    koszulSign i S = 1 := by
  have z : koszulCount r S i.val = 0 := by
    rw [kc]
    apply sum_eq_zero
    intro j _
    split
    · rename_i b
      exact absurd b.2 (by simp [h j b.1])
    · rfl
  simp [koszulSign,z]

lemma hom (r) (c : BKChain r) (a S) :
    (isZeroBasis a S → bkAdd (borelDiff (borelHomotopy c)) (borelHomotopy (borelDiff c)) a S = 0) ∧
    (¬ isZeroBasis a S → bkAdd (borelDiff (borelHomotopy c)) (borelHomotopy (borelDiff c)) a S = c a S) := by
  have H := spec a S r le_rfl
  cases F : firstActiveAux a S r le_rfl with
  | none =>
    rw [F] at H
    have z (j : Fin r) : a j = 0 ∧ S j = false := by
      simpa [active] using H j j.isLt
    have Z : isZeroBasis a S := ⟨fun j => (z j).1,fun j => (z j).2⟩
    simp [Z,bkAdd,diff,term,borelHomotopy,firstActive,F,fun j => (z j).1]
  | some i =>
    rw [F] at H
    have f : firstActive r a S = some i := F
    have small (j) (hj : j < i) : a j = 0 ∧ S j = false := by
      simpa [active] using H.2.2 j hj
    have u := signOne S i fun j hj => (small j hj).2
    have A : 0 < a i ∨ S i = true := by simpa [active] using H.2.1
    have Z : ¬ isZeroBasis a S := by
      intro z
      simp [z.1 i,z.2 i] at A
    refine ⟨fun z => (Z z).elim, fun _ => ?_⟩
    unfold bkAdd
    rw [diff]
    conv_lhs => rhs; unfold borelHomotopy; rw [f]
    cases s : S i with
    | false =>
      have p : 1 ≤ a i := A.resolve_right (by simp [s])
      have e : incPoly i (decPoly i a) = a := by
        funext j
        by_cases h : j = i
        · subst j; simp [incPoly,decPoly,Nat.sub_add_cancel p]
        · simp [incPoly,decPoly,h]
      have t : setExt i false (setExt i true S) = S := by
        funext j
        by_cases h : j = i <;> simp [setExt,h,s]
      rw [sum_eq_single i]
      · simp only [term,s,p,and_self,if_true,u,one_mul,borelHomotopy,same a S i p,f]
        simp [e,t,show setExt i true S i = true by simp [setExt]]
      · intro j _ hj
        unfold term
        split
        · rename_i b
          simp only [borelHomotopy,same a S j b.2,f]
          simp [setExt,hj.symm,s]
        · rfl
      · simp
    | true =>
      simp only [s, ↓reduceIte, diff, ← sum_add_distrib]
      rw [sum_eq_single i]
      · have e : decPoly i (incPoly i a) = a := by
          funext j; by_cases h : j = i <;> simp [incPoly,decPoly,h]
        have t : setExt i true (setExt i false S) = S := by
          funext j
          by_cases h : j = i <;> simp [setExt,h,s]
        have v := signOne (setExt i false S) i fun j hj => by
          simp [setExt,hj.ne,(small j hj).2]
        simp only [term,e,t,v]
        simp [setExt,incPoly,s]
      · intro j _ hj
        have d : decPoly j (incPoly i a) = incPoly i (decPoly j a) := by
          funext k
          by_cases h : k = j
          · subst k; simp [incPoly,decPoly,hj]
          · simp [incPoly,decPoly,h]
        have t : setExt j true (setExt i false S) = setExt i false (setExt j true S) := by
          funext k
          by_cases h : k = j
          · subst k; simp [setExt,hj]
          · simp [setExt,h]
        simp only [term,d,t,show incPoly i a j = a j by simp [incPoly,hj],
          show setExt i false S j = S j by simp [setExt,hj]]
        split
        · rename_i b
          have l : i < j := lt_of_not_ge fun g => by
            have := (small j (lt_of_le_of_ne g hj)).1
            omega
          have E : setExt i true (setExt i false S) = S := by
            funext k
            by_cases h : k = i <;> simp [setExt,h,s]
          have v := flip (setExt i false S) l (by simp [setExt])
          rw [E] at v
          simp only [borelHomotopy,same a S j b.2,f,v]
          simp [setExt,hj.symm,s]
        · simp
      · simp

def cv (f g : ℕ → ℤ) (w : ℕ) := ∑ a ∈ range (w+1), f a * g (w-a)
def sh (d : ℕ) (f : ℕ → ℤ) (a : ℕ) := if d ≤ a then f (a-d) else 0

lemma rev (f g : ℕ → ℤ) (w) : cv f g w = cv g f w := by
  unfold cv
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  rw [Nat.add_sub_cancel, show w - (w-i) = i by omega,mul_comm]

lemma shift (d) (f g : ℕ → ℤ) (w) :
    cv (sh d f) g w = if d ≤ w then cv f g (w-d) else 0 := by
  unfold cv
  split
  · rename_i h
    conv_lhs => arg 1; rw [show w+1 = d + (w-d+1) by omega]
    rw [sum_range_add]
    have z : (∑ a ∈ range d, sh d f a * g (w-a)) = 0 := by
      apply sum_eq_zero
      intro i hi
      simp [sh,not_le.mpr (mem_range.mp hi)]
    rw [z,zero_add]
    apply sum_congr rfl
    intro i _
    simp [sh,Nat.sub_sub]
  · rename_i h
    apply sum_eq_zero
    intro i hi
    simp only [mem_range] at hi
    simp [sh,show ¬d ≤ i by omega]

lemma step (d) (p : ℕ → ℕ) (a) :
    (polyBettiStep d p a : ℤ) =
    p a + sh (d+1) (fun n => (polyBettiStep d p n : ℤ)) a := by
  cases a with
  | zero => simp [polyBettiStep,sh]
  | succ a =>
    rw [polyBettiStep]
    simp only [sh,ge_iff_le,Nat.succ_sub_succ_eq_sub]
    split <;> simp

lemma conv (m) (D : Fin m → ℕ) (w : ℕ) :
    borelConv m D w = if w = 0 then 1 else 0 := by
  have E (n) (f : ℕ → ℤ) : sumNatRange n f = ∑ i ∈ range (n+1), f i := by
    induction n with
    | zero => simp [sumNatRange]
    | succ n ih => rw [sumNatRange,ih,sum_range_succ _ (n+1)]
  unfold borelConv
  simp_rw [E]
  change cv (fun a => (polyBetti m D a : ℤ)) (extEulerCoeff m D) w = _
  induction m with
  | zero =>
    unfold cv
    rw [sum_eq_single 0]
    · simp [polyBetti,extEulerCoeff]
    · intro i _ h; simp [polyBetti,h]
    · simp
  | succ m ih =>
    let B := fun i : Fin m => D i.castSucc
    let d := D (Fin.last m)
    let f := fun a => (polyBettiStep d (polyBetti m B) a : ℤ)
    let g := extEulerCoeff m B
    change cv f (fun a => g a - sh (d+1) g a) w = _
    have L : cv f g w = cv (fun a => (polyBetti m B a : ℤ)) g w +
        cv (sh (d+1) f) g w := by
      unfold cv
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [← add_mul]
      exact congrArg (· * g (w-i)) (step d (polyBetti m B) i)
    have R : cv f (fun a => g a - sh (d+1) g a) w =
        cv f g w - cv f (sh (d+1) g) w := by simp [cv,mul_sub,sum_sub_distrib]
    rw [R,L,rev f (sh _ g),shift,shift,rev g f,add_sub_cancel_right]
    exact ih B

variable {R N : ℕ}

lemma padSum (hr : r ≤ R) (f : Fin R → ℕ) (g : Fin r → ℕ)
    (e : ∀ i : Fin r, f (i.castLE hr) = g i)
    (z : ∀ j : Fin R, r ≤ j.val → f j = 0) :
    sumFinNat R f = sumFinNat r g := by
  induction R, hr using Nat.le_induction with
  | base =>
    have : f = g := funext fun i => e i
    rw [this]
  | succ n h ih =>
    rw [sumFinNat,z _ h,add_zero]
    exact ih _ e (fun j hj => z j.castSucc hj)

lemma bound (f : Fin R → ℕ) (j : Fin R) : f j ≤ sumFinNat R f := by
  have E : sumFinNat R f = ∑ i, f i := by
    clear j
    induction R with
    | zero => simp [sumFinNat]
    | succ n ih => rw [sumFinNat,ih,Fin.sum_univ_castSucc]; rfl
  rw [E]
  exact single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ j)

lemma rates (hr : r ≤ R) (D : Fin r → ℕ) (E : Fin R → ℕ)
    (e : ∀ i : Fin r, E (i.castLE hr) = D i)
    (z : ∀ j : Fin R, r ≤ j.val → E j > N) :
    (∀ q, extBetti r D q ≤ extBetti R E q) ∧
    (∀ q, q ≤ N → extBetti R E q = extBetti r D q) ∧
    (∀ p, polyBetti r D p ≤ polyBetti R E p) ∧
    (∀ p, p ≤ N+1 → polyBetti R E p = polyBetti r D p) := by
  induction R, hr using Nat.le_induction with
  | base =>
    have : E = D := funext fun i => e i
    simp [this]
  | succ n h ih =>
    let B := fun i : Fin n => E i.castSucc
    obtain ⟨a,b,c,d⟩ := ih B e (fun j hj => z j.castSucc hj)
    have l := z (Fin.last n) h
    refine ⟨fun q => (a q).trans ?_,fun q hq => ?_,fun p => (c p).trans ?_,fun p hp => ?_⟩
    · rw [extBetti]
      exact Nat.le_add_right _ _
    · rw [extBetti]
      have t : ¬ q ≥ E (Fin.last n) := by omega
      change extBetti n B q + (if q ≥ E (Fin.last n) then _ else 0) = _
      rw [if_neg t,add_zero,b q hq]
    · rw [polyBetti]
      cases p with
      | zero => rw [polyBettiStep]
      | succ p => rw [polyBettiStep]; split
                  · exact Nat.le_add_right _ _
                  · exact le_rfl
    · rw [polyBetti]
      change polyBettiStep (E (Fin.last n)) (polyBetti n B) p = _
      cases p with
      | zero => rw [polyBettiStep,d _ hp]
      | succ p => rw [polyBettiStep,if_neg (by omega),d _ hp]

lemma stable (hr : r ≤ R) (D : Fin r → ℕ) (E : Fin R → ℕ)
    (e : ∀ i : Fin r, E (i.castLE hr) = D i)
    (z : ∀ j : Fin R, r ≤ j.val → E j > N) :
    (∀ q, q ≤ N → extBetti R E q = extBetti r D q) ∧
    (∀ p, p ≤ N+1 → polyBetti R E p = polyBetti r D p) :=
  ⟨(rates hr D E e z).2.1,(rates hr D E e z).2.2.2⟩

end BK

open BK

theorem OMA.solution : type_of% @OMA.S_mo_477709.main := by
  refine ⟨square, hom, ?_, conv, ?_, ?_, ?_, ?_, ?_⟩
  · intro r c h a S z
    have H := (hom r c a S).2 z
    have E : borelHomotopy (borelDiff c) a S = 0 := by
      rw [h]
      unfold borelHomotopy
      split <;> simp [bkZero]
    simpa only [bkAdd,E,add_zero] using H
  · intro r R N hr D E e z
    refine ⟨?_,?_,?_,?_,?_,?_,rates hr D E e z⟩
    · intro S T h
      funext i
      simpa [inclExt,Fin.castLE,i.isLt] using congrFun h (i.castLE hr)
    · intro S
      apply padSum hr
      · intro i
        simp [inclExt,Fin.castLE,i.isLt,e]
      · intro j hj
        simp [inclExt,not_lt.mpr hj]
    · intro S h
      refine ⟨fun i => S (i.castLE hr), ?_⟩
      funext j
      unfold inclExt
      split
      · rfl
      · rename_i hj
        have l := z j (le_of_not_gt hj)
        have b := (bound (fun i => if S i then E i else 0) j).trans h
        cases s : S j with
        | false => rfl
        | true => simp [s] at b; omega
    · intro a b h
      funext i
      simpa [inclPoly,Fin.castLE,i.isLt] using congrFun h (i.castLE hr)
    · intro a
      apply padSum hr
      · intro i
        simp [inclPoly,Fin.castLE,i.isLt,e]
      · intro j hj
        simp [inclPoly,not_lt.mpr hj]
    · intro a h
      refine ⟨fun i => a (i.castLE hr), ?_⟩
      funext j
      unfold inclPoly
      split
      · rfl
      · rename_i hj
        have l := z j (le_of_not_gt hj)
        have b := (bound (fun i => a i * (E i + 1)) j).trans h
        by_contra hn
        have t := Nat.mul_le_mul_right (E j + 1) (show 1 ≤ a j by omega)
        omega
  · intro r R N hr hn
    apply stable hr _ _ (fun _ => rfl)
    intro j hj
    unfold unitaryDeg
    omega
  · intro r R N hr hn
    apply stable hr _ _ (fun _ => rfl)
    intro j hj
    unfold symplecticDeg
    omega
  · intro r R N hr m m' e z
    exact stable hr _ _ (fun i => congrArg (fun x => 2*x+1) (e i)) z
  · decide +kernel
