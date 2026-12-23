import OMAReductions.R_mo_268590_R1_H1_R1
import Mathlib

/-!
Five-digit palindromes in the shared-index branch. A finite certificate
checks the affine digit possibilities on each base residue class modulo
four. At primes or composite bases alike, the only two polynomial identities
for the inner pair fail the outer first-versus-last equality.

Credit @parton69 (Codex, gpt-6), Denis Veselovac for the problem,
@Dugongue for the formal statement, @wtho704 and @PanoramicaSystems for the
first reductions, and @davidNbreslauer for the merged shared-index parent.
-/

namespace FiveDigitPalindromes

open OMA.S_mo_268590

private def palValue (q a d m : ℕ) : ℕ := a*(q^4+1)+d*(q^3+q)+m*q^2

private theorem fiveDigit {q N : ℕ} (q2 : 2 ≤ q) (hp : NontrivPalindrome q N)
    (length : (Nat.digits q N).length=5) :
    ∃ a d m : ℕ, 0<a ∧ a<q ∧ d<q ∧ m<q ∧ N=palValue q a d m := by
  have dig : ∃ a d m e c, Nat.digits q N=[a,d,m,e,c] := by
    cases eql : Nat.digits q N with
    | nil => simp [eql] at length
    | cons a rest =>
      rw [eql,List.length_cons] at length
      obtain ⟨d,m,e,c,restEq⟩ := List.length_eq_four.mp (by omega : rest.length=4)
      exact ⟨a,d,m,e,c,by rw [restEq]⟩
  obtain ⟨a,d,m,e,c,eq⟩ := dig
  have hhead : c=a := by simpa [eq] using congrArg List.head! hp.2
  have hnext : e=d := by simpa [eq] using congrArg (fun ds : List ℕ => ds[1]!) hp.2
  subst c e
  have nz : N≠0 := by rintro rfl; simp at eq
  have last : a≠0 := by
    have hlast : (Nat.digits q N).getLast! ≠ 0 := by
      rw [List.getLast!_of_getLast? (List.getLast?_eq_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr nz))]
      exact Nat.getLast_digit_ne_zero q nz
    simpa [eq] using hlast
  have bounds : ∀ i∈Nat.digits q N, i<q := fun i hi => Nat.digits_lt_base (by omega) hi
  have Nh : N=palValue q a d m := by
    rw [← Nat.ofDigits_digits q N,eq]
    simp only [Nat.ofDigits_cons,Nat.ofDigits_nil,palValue]
    ring
  exact ⟨a,d,m,Nat.pos_of_ne_zero last,bounds a (by simp [eq]),bounds d (by simp [eq]),
    bounds m (by simp [eq]),Nh⟩

private theorem appendBound {q digit rest place : ℕ} (hd : digit<q) (hr : rest<place) :
    digit*place+rest<q*place := by
  have le := Nat.mul_le_mul_right place (Nat.succ_le_of_lt hd)
  change (digit+1)*place≤q*place at le
  rw [Nat.add_mul,one_mul] at le
  omega

private theorem palTop {q a d m : ℕ} (q2 : 2 ≤ q) (ha : a<q) (hd : d<q) (hm : m<q) :
    palValue q a d m/q^3=q*a+d := by
  have short := appendBound (place:=q) hd ha
  have middle := appendBound (place:=q^2) hm (by simpa [pow_two] using short)
  have exp : palValue q a d m=(q*a+d)*q^3+(m*q^2+(d*q+a)) := by unfold palValue; ring
  rw [exp,Nat.mul_comm (q*a+d),Nat.mul_add_div (by positivity),Nat.div_eq_of_lt]
  · simp
  · exact middle.trans_eq (by ring)

private theorem firstLast {q a d m : ℕ} (q2 : 2 ≤ q) (ha : a<q) (hd : d<q) (hm : m<q) :
    palValue q a d m/q^4=palValue q a d m%q := by
  have short := appendBound (place:=q) hd ha
  have middle := appendBound (place:=q^2) hm (by simpa [pow_two] using short)
  have long := appendBound (place:=q^3) hd (middle.trans_eq (by ring))
  have top : palValue q a d m=a*q^4+(d*q^3+(m*q^2+(d*q+a))) := by unfold palValue; ring
  have bottom : palValue q a d m=q*(a*q^3+d*(q^2+1)+m*q)+a := by unfold palValue; ring
  calc
    _ = a := by
      rw [top,Nat.mul_comm a,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt (long.trans_eq (by ring)),add_zero]
    _ = _ := by rw [bottom,Nat.mul_add_mod,Nat.mod_eq_of_lt ha]

private theorem palTopDigits {q N x y : ℕ} (q2 : 2 ≤ q) (pal : NontrivPalindrome q N)
    (length : (Nat.digits q N).length=5) (yq : y<q) (top : N/q^3=q*x+y) :
    0<x ∧ x<q ∧ ∃ m<q, N=palValue q x y m := by
  obtain ⟨a,d,m,ha,aq,dq,mq,eq⟩ := fiveDigit q2 pal length
  have top' := palTop q2 aq dq mq
  rw [←eq,top] at top'
  have digit : y=d := by
    have h := congrArg (fun n => n%q) top'
    simpa [Nat.mul_add_mod,Nat.mod_eq_of_lt yq,Nat.mod_eq_of_lt dq] using h
  have lead : x=a := by
    rw [digit] at top'
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<q) (by omega : q*x=q*a)
  exact ⟨lead.symm ▸ ha,lead.symm ▸ aq,m,mq,by rw [lead,digit,←eq]⟩

private theorem lengthInWindow {N b i : ℕ} (b2 : 2 ≤ b) (i4 : i<4)
    (lo : (b+3)^4≤N) (hi : N<b^5) : (Nat.digits (b+i) N).length=5 := by
  have p : (b+i)^4≤N := (Nat.pow_le_pow_left (by omega : b+i≤b+3) _).trans lo
  have q : N<(b+i)^5 := hi.trans_le (Nat.pow_le_pow_left (by omega : b≤b+i) _)
  have l := (Nat.lt_digits_length_iff (by omega : 1<b+i) N).mpr p
  have u := (Nat.digits_length_le_iff (by omega : 1<b+i) N).mpr q
  omega


private theorem middleValues {B x y m X Y M : ℕ} (B2 : 2 ≤ B) (mB : m<B) (MC : M<B+1)
    (equal : palValue B x y m=palValue (B+1) X Y M) :
    (m:ℤ)=((X:ℤ)-2*x+2*y)%((B:ℤ)+1) ∧
      ((M:ℤ)=((x:ℤ)-2*X-2*Y)%(B:ℤ) ∨ (M=B ∧ ((x:ℤ)-2*X-2*Y)%(B:ℤ)=0)) := by
  have z : (x:ℤ)*((B:ℤ)^4+1)+(y:ℤ)*((B:ℤ)^3+B)+(m:ℤ)*(B:ℤ)^2 =
      (X:ℤ)*(((B:ℤ)+1)^4+1)+(Y:ℤ)*(((B:ℤ)+1)^3+((B:ℤ)+1))+(M:ℤ)*((B:ℤ)+1)^2 := by
    unfold palValue at equal
    exact_mod_cast equal
  have leftDiv : (B:ℤ) ≡ -1 [ZMOD (B:ℤ)+1] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1,by ring⟩
  have rightDiv : (B:ℤ)+1 ≡ 1 [ZMOD (B:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1,by ring⟩
  have zleft : (x:ℤ)*((B:ℤ)^4+1)+(y:ℤ)*((B:ℤ)^3+B)+(m:ℤ)*(B:ℤ)^2 ≡
      (2:ℤ)*x-2*y+m [ZMOD (B:ℤ)+1] := by
    have h := (((leftDiv.pow 4).add_right 1).mul_left (x:ℤ)).add
      (((leftDiv.pow 3).add leftDiv).mul_left (y:ℤ)) |>.add ((leftDiv.pow 2).mul_left (m:ℤ))
    convert h using 1 <;> ring
  have modC : (B:ℤ)+1 ≡ 0 [ZMOD (B:ℤ)+1] := Int.modEq_zero_iff_dvd.mpr dvd_rfl
  have modB : (B:ℤ) ≡ 0 [ZMOD (B:ℤ)] := Int.modEq_zero_iff_dvd.mpr dvd_rfl
  have zright : (X:ℤ)*(((B:ℤ)+1)^4+1)+(Y:ℤ)*(((B:ℤ)+1)^3+((B:ℤ)+1))+(M:ℤ)*((B:ℤ)+1)^2 ≡
      (X:ℤ) [ZMOD (B:ℤ)+1] := by
    have h := ((modC.pow 4).add_right 1).mul_left (X:ℤ)
    have h' := ((modC.pow 3).add modC).mul_left (Y:ℤ)
    have h'' := (modC.pow 2).mul_left (M:ℤ)
    simpa using (h.add h').add h''
  rw [z] at zleft
  have first := zleft.symm.trans zright
  have mm : (m:ℤ) ≡ (X:ℤ)-2*x+2*y [ZMOD (B:ℤ)+1] := by
    have h := first.add_right (-(2*(x:ℤ)-2*y))
    convert h using 1 <;> ring
  change (m:ℤ)%((B:ℤ)+1)=((X:ℤ)-2*x+2*y)%((B:ℤ)+1) at mm
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (show m<B+1 by omega))] at mm
  refine ⟨mm,?_⟩
  have zleft' : (x:ℤ)*((B:ℤ)^4+1)+(y:ℤ)*((B:ℤ)^3+B)+(m:ℤ)*(B:ℤ)^2 ≡ (x:ℤ) [ZMOD (B:ℤ)] := by
    have h := ((modB.pow 4).add_right 1).mul_left (x:ℤ)
    have h' := ((modB.pow 3).add modB).mul_left (y:ℤ)
    have h'' := (modB.pow 2).mul_left (m:ℤ)
    simpa using (h.add h').add h''
  have zright' : (X:ℤ)*(((B:ℤ)+1)^4+1)+(Y:ℤ)*(((B:ℤ)+1)^3+((B:ℤ)+1))+(M:ℤ)*((B:ℤ)+1)^2 ≡
      (2:ℤ)*X+2*Y+M [ZMOD (B:ℤ)] := by
    have h := (((rightDiv.pow 4).add_right 1).mul_left (X:ℤ)).add
      (((rightDiv.pow 3).add rightDiv).mul_left (Y:ℤ)) |>.add ((rightDiv.pow 2).mul_left (M:ℤ))
    convert h using 1 <;> ring
  rw [z] at zleft'
  have second := zright'.symm.trans zleft'
  have mid : (M:ℤ) ≡ (x:ℤ)-2*X-2*Y [ZMOD (B:ℤ)] := by
    have h := second.add_right (-(2*(X:ℤ)+2*Y))
    convert h using 1 <;> ring
  change (M:ℤ)%(B:ℤ)=((x:ℤ)-2*X-2*Y)%(B:ℤ) at mid
  by_cases lower : M<B
  · left
    rwa [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast lower)] at mid
  · have equal : M=B := by omega
    right
    exact ⟨equal,by simpa [equal] using mid.symm⟩


private structure Affine where
  slope : ℤ
  offset : ℤ

private def evaluateA (p : Affine) (r : ℤ) : ℤ := p.slope*r+p.offset

private def Aplus (a b : Affine) : Affine := ⟨a.slope+b.slope,a.offset+b.offset⟩
private def Ascale (c : ℤ) (p : Affine) : Affine := ⟨c*p.slope,c*p.offset⟩
private def Aconst (c : ℤ) : Affine := ⟨0,c⟩

private theorem evPlus (a b : Affine) (r : ℤ) :
    evaluateA (Aplus a b) r=evaluateA a r+evaluateA b r := by unfold evaluateA Aplus; ring
private theorem evScale (c : ℤ) (a : Affine) (r : ℤ) :
    evaluateA (Ascale c a) r=c*evaluateA a r := by unfold evaluateA Ascale; ring
private theorem evConst (c r : ℤ) : evaluateA (Aconst c) r=c := by simp [evaluateA,Aconst]

private def nonnegTail (a : Affine) : Prop := 0≤a.slope ∧ 0≤evaluateA a 16
private instance (a : Affine) : Decidable (nonnegTail a) :=
  inferInstanceAs (Decidable (0≤a.slope ∧ 0≤evaluateA a 16))

private theorem nonnegTail_sound {a : Affine} {r : ℤ} (hr : 16≤r) (h : nonnegTail a) : 0≤evaluateA a r := by
  obtain ⟨nonneg,atLeft⟩ := h
  have g := mul_nonneg nonneg (show 0≤r-16 by omega)
  unfold evaluateA at atLeft ⊢
  nlinarith

private def divisorGuess (a q : Affine) : ℤ :=
  let d := a.slope/4
  if a.slope%4=0 ∧ a.offset<d*q.offset then d-1 else d

private def remainderGuess (a q : Affine) : Affine := Aplus a (Ascale (-(divisorGuess a q)) q)

private def validGuess (a q : Affine) : Prop :=
  let residue := remainderGuess a q
  nonnegTail residue ∧ nonnegTail (Aplus (Aplus q (Ascale (-1) residue)) (Aconst (-1)))

private instance (a q : Affine) : Decidable (validGuess a q) := inferInstanceAs (Decidable (_ ∧ _))

private theorem remainder_sound {a q : Affine} {r : ℤ} (hr : 16≤r) (h : validGuess a q) :
    evaluateA (remainderGuess a q) r = evaluateA a r % evaluateA q r := by
  obtain ⟨first,second⟩ := h
  have lo := nonnegTail_sound hr first
  have hi := nonnegTail_sound hr second
  simp only [evPlus,evScale,evConst] at hi
  have lt : evaluateA (remainderGuess a q) r < evaluateA q r := by omega
  have eq : evaluateA (remainderGuess a q) r = evaluateA a r - evaluateA q r * divisorGuess a q := by
    simp only [remainderGuess,evPlus,evScale]
    ring
  have hdiv : evaluateA q r ∣ evaluateA a r - evaluateA (remainderGuess a q) r := by
    exact ⟨divisorGuess a q,by rw [eq]; ring⟩
  have same := Int.modEq_iff_dvd.mpr hdiv
  change evaluateA (remainderGuess a q) r % evaluateA q r = _ at same
  rwa [Int.emod_eq_of_lt lo lt] at same

private def leading (s j e : ℕ) : Affine := ⟨j,((s*j+2)/4:ℕ)-(e:ℤ)⟩

private theorem leading_sound (s j e r : ℕ) (hr : 16≤r) (hj : 0<j) (he : e≤2) :
    evaluateA (leading s j e) r = ((((4*r+s)*j+2)/4-e : ℕ):ℤ) := by
  have exp : (4*r+s)*j+2 = 4*(r*j)+(s*j+2) := by ring
  have le : e≤ r*j+(s*j+2)/4 := by
    have le := Nat.le_mul_of_pos_right r hj
    omega
  rw [exp,Nat.mul_add_div (by decide),Int.ofNat_sub le]
  simp only [leading,evaluateA,Nat.cast_add,Nat.cast_mul]
  ring

private def evalPoly (r : ℤ) : List ℤ → ℤ
  | [] => 0
  | c::cs => c+r*evalPoly r cs

private def plusCoeffs : List ℤ → List ℤ → List ℤ
  | [], cs => cs
  | cs, [] => cs
  | a::as, b::bs => (a+b)::plusCoeffs as bs

private theorem evalPlus (r : ℤ) (as bs : List ℤ) :
    evalPoly r (plusCoeffs as bs)=evalPoly r as+evalPoly r bs := by
  induction as generalizing bs with
  | nil => simp [plusCoeffs,evalPoly]
  | cons a as ih =>
    cases bs with
    | nil => simp [plusCoeffs,evalPoly]
    | cons b bs => simp only [plusCoeffs,evalPoly,ih]; ring

private theorem evalScale (r a : ℤ) (cs : List ℤ) :
    evalPoly r (cs.map (a*·))=a*evalPoly r cs := by
  induction cs with
  | nil => simp [evalPoly]
  | cons c cs ih => simp only [List.map_cons,evalPoly,ih]; ring

private def timesCoeffs : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::as, bs => plusCoeffs (bs.map (a*·)) (0::timesCoeffs as bs)

private theorem evalTimes (r : ℤ) (as bs : List ℤ) :
    evalPoly r (timesCoeffs as bs)=evalPoly r as*evalPoly r bs := by
  induction as with
  | nil => simp [timesCoeffs,evalPoly]
  | cons a as ih => simp only [timesCoeffs,evalPlus,evalScale,evalPoly,ih]; ring

private def liftAffine (p : Affine) : List ℤ := [evaluateA p 16,p.slope]

private theorem evalLift (p : Affine) (r : ℤ) : evalPoly (r-16) (liftAffine p)=evaluateA p r := by
  simp only [liftAffine,evalPoly,evaluateA]
  ring

private def palCoeffs (q x y m : Affine) : List ℤ :=
  let lq := liftAffine q
  let square := timesCoeffs lq lq
  let cube := timesCoeffs lq square
  let fourth := timesCoeffs lq cube
  plusCoeffs (timesCoeffs (liftAffine x) (plusCoeffs fourth [1]))
    (plusCoeffs (timesCoeffs (liftAffine y) (plusCoeffs cube lq)) (timesCoeffs (liftAffine m) square))

private theorem evalPal (q x y m : Affine) (r : ℤ) : evalPoly (r-16) (palCoeffs q x y m) =
    evaluateA x r*((evaluateA q r)^4+1)+evaluateA y r*((evaluateA q r)^3+evaluateA q r)+evaluateA m r*(evaluateA q r)^2 := by
  simp only [palCoeffs, evalTimes,evalPlus,evalLift,evalPoly,mul_zero,add_zero]
  ring

private theorem evalNonneg (w : ℤ) (cs : List ℤ) (hw : 0≤w) (h : ∀ c∈cs, 0≤c) : 0≤evalPoly w cs := by
  induction cs with
  | nil => simp [evalPoly]
  | cons c cs ih =>
    have hc := h c (List.mem_cons_self ..)
    exact add_nonneg hc (mul_nonneg hw (ih (fun x hx => h x (List.mem_cons_of_mem _ hx))))

private def positiveCoeffs (cs : List ℤ) : Prop := 0<cs.headD 0 ∧ ∀ c∈cs, 0≤c
private instance (cs : List ℤ) : Decidable (positiveCoeffs cs) :=
  inferInstanceAs (Decidable (0<cs.headD 0 ∧ ∀ c∈cs, 0≤c))

private theorem evalPositive (w : ℤ) (cs : List ℤ) (hw : 0≤w) (h : positiveCoeffs cs) : 0<evalPoly w cs := by
  cases cs with
  | nil => simp [positiveCoeffs] at h
  | cons c cs =>
    obtain ⟨hc,ht⟩ := h
    exact add_pos_of_pos_of_nonneg hc (mul_nonneg hw (evalNonneg w cs hw (fun x hx => ht x (List.mem_cons_of_mem _ hx))))


private structure CaseData where
  q : Affine
  Q : Affine
  x : Affine
  X : Affine
  inputY : Affine
  inputYY : Affine
  y : Affine
  Y : Affine
  inputM : Affine
  inputMM : Affine
  m : Affine
  M : Affine

private def makeCase (s j e E t T : ℕ) : CaseData :=
  let q : Affine := ⟨4,s⟩
  let Q : Affine := ⟨4,s+1⟩
  let x := leading s j e
  let X := leading (s+1) j E
  let inputY := Aplus (Ascale 2 x) (Aconst t)
  let inputYY := Aplus (Ascale 2 X) (Aconst T)
  let y := remainderGuess inputY q
  let Y := remainderGuess inputYY Q
  let inputM := Aplus (Aplus X (Ascale (-2) x)) (Ascale 2 y)
  let inputMM := Aplus (Aplus x (Ascale (-2) X)) (Ascale (-2) Y)
  ⟨q,Q,x,X,inputY,inputYY,y,Y,inputM,inputMM,remainderGuess inputM Q,remainderGuess inputMM q⟩

private def knownTwo : List ℤ := [333157985, 99672289, 11929976, 714096, 21376, 256]
private def knownThree : List ℤ := [353641360, 104542121, 12364248, 731312, 21632, 256]

private def minusCoeffs (cs ds : List ℤ) : List ℤ := plusCoeffs cs (ds.map ((-1:ℤ)*·))

private theorem evalMinus (r : ℤ) (cs ds : List ℤ) :
    evalPoly r (minusCoeffs cs ds)=evalPoly r cs-evalPoly r ds := by
  unfold minusCoeffs
  rw [evalPlus,evalScale]
  ring

private def excludedPair (s : ℕ) (p q : List ℤ) : Bool :=
  decide (positiveCoeffs (minusCoeffs p q) ∨ positiveCoeffs (minusCoeffs q p) ∨
    (s=2 ∧ p=knownTwo) ∨ (s=3 ∧ p=knownThree))

private def excludedDigits (d : CaseData) : Bool :=
  decide (nonnegTail (Ascale (-1) d.x) ∨ nonnegTail (Aplus d.x (Ascale (-1) d.q)) ∨
    nonnegTail (Ascale (-1) d.X) ∨ nonnegTail (Aplus d.X (Ascale (-1) d.Q)) ∨
    nonnegTail (Aplus d.m (Ascale (-1) d.q)))

private def checkedCase (s : ℕ) (d : CaseData) : Bool :=
  let p := palCoeffs d.q d.x d.y d.m
  let p0 := palCoeffs d.Q d.X d.Y d.M
  let p1 := palCoeffs d.Q d.X d.Y d.q
  decide (validGuess d.inputY d.q ∧ validGuess d.inputYY d.Q ∧
    validGuess d.inputM d.Q ∧ validGuess d.inputMM d.q) &&
    (excludedDigits d || (excludedPair s p p0 &&
      (decide (nonnegTail (Aplus d.M (Aconst (-1)))) || excludedPair s p p1)))

private def grid (test : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  (List.range' 1 4).all (fun j => (List.range 3).all (fun e => (List.range 3).all (fun E =>
    (List.range 5).all (fun t => (List.range 5).all (test j e E t)))))

private theorem gridSound {test : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (valid : grid test=true)
    {j e E t T : ℕ} (hj0 : 0<j) (hj : j≤4) (he : e≤2) (hE : E≤2) (ht : t≤4) (hT : T≤4) :
    test j e E t T=true := by
  have index : j∈List.range' 1 4 := List.mem_range'_1.mpr ⟨by omega,by omega⟩
  have a := List.all_eq_true.mp valid j index
  have b := List.all_eq_true.mp a e (List.mem_range.mpr (by omega))
  have c := List.all_eq_true.mp b E (List.mem_range.mpr (by omega))
  have d := List.all_eq_true.mp c t (List.mem_range.mpr (by omega))
  exact List.all_eq_true.mp d T (List.mem_range.mpr (by omega))

private def gridLarge (s : ℕ) : Bool := grid (fun j e E t T => checkedCase s (makeCase s j e E t T))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem largeGrid0 : gridLarge 0=true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem largeGrid1 : gridLarge 1=true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem largeGrid2 : gridLarge 2=true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem largeGrid3 : gridLarge 3=true := by decide +kernel

private theorem checkedLarge {s j e E t T : ℕ} (hs : s<4)
    (hj0 : 0<j) (hj : j≤4) (he : e≤2) (hE : E≤2) (ht : t≤4) (hT : T≤4) :
    checkedCase s (makeCase s j e E t T)=true := by
  have h : gridLarge s=true := by
    interval_cases s
    · exact largeGrid0
    · exact largeGrid1
    · exact largeGrid2
    · exact largeGrid3
  exact gridSound h hj0 hj he hE ht hT

private theorem disposition {s : ℕ} {r : ℤ} {p q : List ℤ} (hr : 16≤r)
    (found : excludedPair s p q=true) (value : evalPoly (r-16) p=evalPoly (r-16) q) :
    (s=2 ∧ p=knownTwo) ∨ (s=3 ∧ p=knownThree) := by
  rcases of_decide_eq_true found with plus | minus | a | b
  · have h := evalPositive (r-16) _ (by omega) plus
    rw [evalMinus,value,sub_self] at h
    omega
  · have h := evalPositive (r-16) _ (by omega) minus
    rw [evalMinus,value,sub_self] at h
    omega
  · exact Or.inl a
  · exact Or.inr b

private theorem possibleDigits {d : CaseData} {r : ℤ} (hr : 16≤r)
    (hx : 0<evaluateA d.x r) (xh : evaluateA d.x r<evaluateA d.q r)
    (hX : 0<evaluateA d.X r) (Xh : evaluateA d.X r<evaluateA d.Q r)
    (mh : evaluateA d.m r<evaluateA d.q r) : excludedDigits d=false := by
  cases truth : excludedDigits d
  · rfl
  exfalso
  rcases of_decide_eq_true truth with a | b | c | e | f <;>
    have contradiction := nonnegTail_sound hr ‹_› <;>
    simp only [evScale,evPlus] at contradiction <;> omega


private theorem rejectTwo (r N : ℕ) (hr : 16≤r)
    (nform : (N:ℤ)=evalPoly ((r:ℤ)-16) knownTwo)
    (outer : N/(4*r+1)^4=N%(4*r+1)) : False := by
  let b := 4*r+1
  let p : ℕ := 81+481*r+1144*r^2+1392*r^3+896*r^4+256*r^5
  have Np : N=p := by
    have equal : (N:ℤ)=(p:ℤ) := by
      rw [nform]
      simp only [knownTwo,evalPoly,mul_zero,add_zero,p]
      push_cast
      ring
    exact_mod_cast equal
  have castBounds : ((r:ℤ)+2)*(b:ℤ)^4 ≤ p ∧ (p:ℤ)<((r:ℤ)+3)*(b:ℤ)^4 := by
    let w : ℤ := (r:ℤ)-16
    have hw : 0≤w := sub_nonneg.mpr (by exact_mod_cast hr)
    have lower : (p:ℤ)-((r:ℤ)+2)*(b:ℤ)^4 = 11846735+2729664*w+235176*w^2+8976*w^3+128*w^4 := by
      dsimp only [p,b,w]
      push_cast
      ring
    have upper : ((r:ℤ)+3)*(b:ℤ)^4-(p:ℤ) = 6003890+1664336*w+170424*w^2+7664*w^3+128*w^4 := by
      dsimp only [p,b,w]
      push_cast
      ring
    have first : 0≤(11846735+2729664*w+235176*w^2+8976*w^3+128*w^4 : ℤ) := by positivity
    have second : 0<(6003890+1664336*w+170424*w^2+7664*w^3+128*w^4 : ℤ) := by positivity
    omega
  have lower : (r+2)*b^4≤p := by exact_mod_cast castBounds.1
  have upper : p<(r+3)*b^4 := by exact_mod_cast castBounds.2
  have lead : p/b^4=r+2 := (Nat.div_eq_iff (by positivity)).mpr ⟨lower,by rw [show r+3=(r+2)+1 by omega,Nat.add_mul,one_mul] at upper; omega⟩
  change N/b^4=N%b at outer
  rw [Np,lead] at outer
  have division := Nat.mod_add_div p b
  rw [←outer] at division
  have dvd : (b:ℤ) ∣ (p:ℤ)-((r:ℤ)+2) := by
    refine ⟨(p/b:ℕ),?_⟩
    have cast : (r:ℤ)+2 + (b:ℤ)*(p/b:ℕ)=(p:ℤ) := by exact_mod_cast division
    omega
  have divides : (b:ℤ) ∣ 12288 := by
    let r := (r:ℤ)
    have identity : 1024*((p:ℤ)-(r+2))=(b:ℤ)*(68608+217088*r+303104*r^2+212992*r^3+65536*r^4)+12288 := by
      dsimp only [p,b,r]
      push_cast
      ring
    have both : (b:ℤ) ∣ (b:ℤ)*(68608+217088*r+303104*r^2+212992*r^3+65536*r^4)+12288 := by
      rw [←identity]
      exact dvd_mul_of_dvd_right dvd _
    exact (Int.dvd_add_right (dvd_mul_right (b:ℤ) (68608+217088*r+303104*r^2+212992*r^3+65536*r^4))).mp both
  have natDvd : b∣12288 := by exact_mod_cast divides

  have odd : Odd b := ⟨2*r,by dsimp [b]; ring⟩
  have cop : b.Coprime (2^12) := (Nat.coprime_two_right.mpr odd).pow_right 12
  have small : b∣3 := cop.dvd_of_dvd_mul_right (by simpa using natDvd)
  have bound := Nat.le_of_dvd (by decide : 0<3) small
  dsimp [b] at bound
  omega


private theorem rejectThree (r N : ℕ) (hr : 16≤r)
    (nform : (N:ℤ)=evalPoly ((r:ℤ)-16) knownThree)
    (outer : N/(4*r+2)^4=N%(4*r+2)) : False := by
  let b := 4*r+2
  let p : ℕ := 256+1193*r+2264*r^2+2224*r^3+1152*r^4+256*r^5
  have Np : N=p := by
    have equal : (N:ℤ)=(p:ℤ) := by
      rw [nform]
      simp only [knownThree,evalPoly,mul_zero,add_zero,p]
      push_cast
      ring
    exact_mod_cast equal
  have castBounds : ((r:ℤ)+2)*(b:ℤ)^4 ≤ p ∧ (p:ℤ)<((r:ℤ)+3)*(b:ℤ)^4 := by
    let w : ℤ := (r:ℤ)-16
    have hw : 0≤w := sub_nonneg.mpr (by exact_mod_cast hr)
    have lower : (p:ℤ)-((r:ℤ)+2)*(b:ℤ)^4 = 12096112+2768537*w+237144*w^2+9008*w^3+128*w^4 := by
      dsimp only [p,b,w]
      push_cast
      ring
    have upper : ((r:ℤ)+3)*(b:ℤ)^4-(p:ℤ) = 6878624+1831399*w+181032*w^2+7888*w^3+128*w^4 := by
      dsimp only [p,b,w]
      push_cast
      ring
    have first : 0≤(12096112+2768537*w+237144*w^2+9008*w^3+128*w^4 : ℤ) := by positivity
    have second : 0<(6878624+1831399*w+181032*w^2+7888*w^3+128*w^4 : ℤ) := by positivity
    omega
  have lower : (r+2)*b^4≤p := by exact_mod_cast castBounds.1
  have upper : p<(r+3)*b^4 := by exact_mod_cast castBounds.2
  have lead : p/b^4=r+2 := (Nat.div_eq_iff (by positivity)).mpr ⟨lower,by rw [show r+3=(r+2)+1 by omega,Nat.add_mul,one_mul] at upper; omega⟩
  change N/b^4=N%b at outer
  rw [Np,lead] at outer
  have division := Nat.mod_add_div p b
  rw [←outer] at division
  have dvd : (b:ℤ) ∣ (p:ℤ)-((r:ℤ)+2) := by
    refine ⟨(p/b:ℕ),?_⟩
    have cast : (r:ℤ)+2 + (b:ℤ)*(p/b:ℕ)=(p:ℤ) := by exact_mod_cast division
    omega
  have divides : (b:ℤ) ∣ 10240 := by
    let r := (r:ℤ)
    have identity : 1024*((p:ℤ)-(r+2))=(b:ℤ)*(124928+360448*r+438272*r^2+262144*r^3+65536*r^4)+10240 := by
      dsimp only [p,b,r]
      push_cast
      ring
    have both : (b:ℤ) ∣ (b:ℤ)*(124928+360448*r+438272*r^2+262144*r^3+65536*r^4)+10240 := by
      rw [←identity]
      exact dvd_mul_of_dvd_right dvd _
    exact (Int.dvd_add_right (dvd_mul_right (b:ℤ) (124928+360448*r+438272*r^2+262144*r^3+65536*r^4))).mp both
  have natDvd : b∣10240 := by exact_mod_cast divides

  have even : b=2*(2*r+1) := by dsimp [b]; ring
  have smaller : 2*r+1 ∣ 5120 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa [even] using natDvd)
  have odd : Odd (2*r+1) := ⟨r,rfl⟩
  have cop : (2*r+1).Coprime (2^10) := (Nat.coprime_two_right.mpr odd).pow_right 10
  have small : 2*r+1 ∣ 5 := cop.dvd_of_dvd_mul_right (by simpa using smaller)
  have bound := Nat.le_of_dvd (by decide : 0<5) small
  omega


private theorem largeWindow (r s j e E t T N m M : ℕ)
    (hr : 16≤r) (hs : s<4) (hj0 : 0<j) (hj : j≤4) (he : e≤2) (hE : E≤2) (ht : t≤4) (hT : T≤4) :
    let B := 4*r+s
    let C := B+1
    let x := (B*j+2)/4-e
    let X := (C*j+2)/4-E
    let y := (2*x+t)%B
    let Y := (2*X+T)%C
    0<x → x<B → 0<X → X<C → m<B → M<C →
    N=palValue B x y m → N=palValue C X Y M → N/(B-1)^4=N%(B-1) → False := by
  dsimp only
  let B := 4*r+s
  let C := B+1
  let x := (B*j+2)/4-e
  let X := (C*j+2)/4-E
  let y := (2*x+t)%B
  let Y := (2*X+T)%C
  intro hx xb hX XC mB MC eq one outer
  change 0<x at hx
  change x<B at xb
  change 0<X at hX
  change X<C at XC
  change m<B at mB
  change M<C at MC
  change N=palValue B x y m at eq
  change N=palValue C X Y M at one
  change N/(B-1)^4=N%(B-1) at outer
  have endpoints := middleValues (show 2≤B by dsimp [B]; omega) mB MC (eq.symm.trans one)
  let data := makeCase s j e E t T
  have test : checkedCase s data=true := checkedLarge hs hj0 hj he hE ht hT
  unfold checkedCase at test
  simp only [Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨hit,rests⟩ := test
  have hrZ : (16:ℤ)≤r := by exact_mod_cast hr
  have bEval : evaluateA data.q r=(B:ℤ) := by simp [data,makeCase,evaluateA,B]
  have cEval : evaluateA data.Q r=(C:ℤ) := by simp [data,makeCase,evaluateA,B,C,add_assoc]
  have xEval : evaluateA data.x r=(x:ℤ) := leading_sound s j e r hr hj0 he
  have XEval : evaluateA data.X r=(X:ℤ) := by
    change evaluateA (leading (s+1) j E) r = (X:ℤ)
    rw [leading_sound (s+1) j E r hr hj0 hE]
    simp [X,C,B,add_assoc]
  have yEval : evaluateA data.y r=(y:ℤ) := by
    change evaluateA (remainderGuess data.inputY data.q) r = (y:ℤ)
    rw [remainder_sound hrZ hit.1,bEval]
    change evaluateA (Aplus (Ascale 2 data.x) (Aconst t)) r % (B:ℤ) = _
    rw [evPlus,evScale,evConst,xEval]
    exact_mod_cast (rfl : (2*x+t)%B=y)
  have YEval : evaluateA data.Y r=(Y:ℤ) := by
    change evaluateA (remainderGuess data.inputYY data.Q) r = (Y:ℤ)
    rw [remainder_sound hrZ hit.2.1,cEval]
    change evaluateA (Aplus (Ascale 2 data.X) (Aconst T)) r % (C:ℤ) = _
    rw [evPlus,evScale,evConst,XEval]
    exact_mod_cast (rfl : (2*X+T)%C=Y)
  have mEval : evaluateA data.m r=(m:ℤ) := by
    change evaluateA (remainderGuess data.inputM data.Q) r = (m:ℤ)
    rw [remainder_sound hrZ hit.2.2.1,cEval]
    change evaluateA (Aplus (Aplus data.X (Ascale (-2) data.x)) (Ascale 2 data.y)) r % (C:ℤ) = _
    simp only [evPlus,evScale,XEval,xEval,yEval]
    rw [endpoints.1]
    congr 1
  have MEval : evaluateA data.M r=((x:ℤ)-2*X-2*Y)%(B:ℤ) := by
    change evaluateA (remainderGuess data.inputMM data.q) r = _
    rw [remainder_sound hrZ hit.2.2.2,bEval]
    change evaluateA (Aplus (Aplus data.x (Ascale (-2) data.X)) (Ascale (-2) data.Y)) r % (B:ℤ) = _
    simp only [evPlus,evScale,xEval,XEval,YEval]
    congr 1
  have valid : excludedDigits data=false := by
    apply possibleDigits hrZ
    · rw [xEval]; exact_mod_cast hx
    · rw [xEval,bEval]; exact_mod_cast xb
    · rw [XEval]; exact_mod_cast hX
    · rw [XEval,cEval]; exact_mod_cast XC
    · rw [mEval,bEval]; exact_mod_cast mB
  simp only [valid,Bool.false_or,Bool.and_eq_true] at rests
  let P := palCoeffs data.q data.x data.y data.m
  have nP : (N:ℤ)=evalPoly ((r:ℤ)-16) P := by
    rw [show P=palCoeffs data.q data.x data.y data.m by rfl,evalPal,xEval,bEval,yEval,mEval]
    unfold palValue at eq
    exact_mod_cast eq
  have families : (s=2 ∧ P=knownTwo) ∨ (s=3 ∧ P=knownThree) := by
    rcases endpoints.2 with m0 | ⟨m1,z0⟩
    · have mcast : evaluateA data.M r=(M:ℤ) := MEval.trans m0.symm
      have evalN : (N:ℤ)=evalPoly ((r:ℤ)-16) (palCoeffs data.Q data.X data.Y data.M) := by
        rw [evalPal,XEval,cEval,YEval,mcast]
        unfold palValue at one
        exact_mod_cast one
      exact disposition hrZ rests.1 (nP.symm.trans evalN)
    · have mcast : evaluateA data.q r=(M:ℤ) := by rw [bEval,m1]
      have evalN : (N:ℤ)=evalPoly ((r:ℤ)-16) (palCoeffs data.Q data.X data.Y data.q) := by
        rw [evalPal,XEval,cEval,YEval,mcast]
        unfold palValue at one
        exact_mod_cast one
      simp only [Bool.or_eq_true] at rests
      rcases rests.2 with strict | last
      · have h := nonnegTail_sound hrZ (of_decide_eq_true strict)
        simp only [evPlus,evConst,MEval,z0] at h
        omega
      · exact disposition hrZ last (nP.symm.trans evalN)
  rcases families with ⟨s2,fp⟩ | ⟨s3,fp⟩
  · have b : B-1=4*r+1 := by dsimp [B]; omega
    rw [b] at outer
    exact rejectTwo r N hr (by simpa only [fp] using nP) outer
  · have b : B-1=4*r+2 := by dsimp [B]; omega
    rw [b] at outer
    exact rejectThree r N hr (by simpa only [fp] using nP) outer

private def checkSmallCase (B j e E t T : ℕ) : Prop :=
  let C := B+1
  let x := (B*j+2)/4-e
  let X := (C*j+2)/4-E
  let y := (2*x+t)%B
  let Y := (2*X+T)%C
  let m := (((X:ℤ)-2*x+2*y)%(C:ℤ)).toNat
  let M := (((x:ℤ)-2*X-2*Y)%(B:ℤ)).toNat
  let N := palValue B x y m
  0<x → x<B → 0<X → X<C → m<B →
    (N≠palValue C X Y M ∧ N≠palValue C X Y B) ∨ N/(B-1)^4≠N%(B-1)

private instance (B j e E t T : ℕ) : Decidable (checkSmallCase B j e E t T) := by
  unfold checkSmallCase
  infer_instance

private def gridSmall (B : ℕ) : Bool := grid (fun j e E t T => decide (checkSmallCase B j e E t T))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem smallGrid37 : (List.range' 37 3).all gridSmall=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem smallGrid40 : (List.range' 40 4).all gridSmall=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem smallGrid44 : (List.range' 44 4).all gridSmall=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem smallGrid48 : (List.range' 48 4).all gridSmall=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem smallGrid52 : (List.range' 52 4).all gridSmall=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem smallGrid56 : (List.range' 56 4).all gridSmall=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem smallGrid60 : (List.range' 60 4).all gridSmall=true := by decide +kernel

private theorem checkedSmall {B j e E t T : ℕ} (lo : 37≤B) (hi : B<64)
    (hj0 : 0<j) (hj : j≤4) (he : e≤2) (hE : E≤2) (ht : t≤4) (hT : T≤4) :
    checkSmallCase B j e E t T := by
  have h : gridSmall B=true := by
    by_cases b40 : B<40
    · exact List.all_eq_true.mp smallGrid37 B (List.mem_range'_1.mpr ⟨lo,by omega⟩)
    by_cases b44 : B<44
    · exact List.all_eq_true.mp smallGrid40 B (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    by_cases b48 : B<48
    · exact List.all_eq_true.mp smallGrid44 B (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    by_cases b52 : B<52
    · exact List.all_eq_true.mp smallGrid48 B (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    by_cases b56 : B<56
    · exact List.all_eq_true.mp smallGrid52 B (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    by_cases b60 : B<60
    · exact List.all_eq_true.mp smallGrid56 B (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    exact List.all_eq_true.mp smallGrid60 B (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact of_decide_eq_true (gridSound h hj0 hj he hE ht hT)

private theorem smallWindow (B j e E t T N m M : ℕ)
    (lo : 37≤B) (hi : B<64) (hj0 : 0<j) (hj : j≤4) (he : e≤2) (hE : E≤2) (ht : t≤4) (hT : T≤4) :
    let C := B+1
    let x := (B*j+2)/4-e
    let X := (C*j+2)/4-E
    let y := (2*x+t)%B
    let Y := (2*X+T)%C
    0<x → x<B → 0<X → X<C → m<B → M<C →
    N=palValue B x y m → N=palValue C X Y M → N/(B-1)^4=N%(B-1) → False := by
  dsimp only
  let C := B+1
  let x := (B*j+2)/4-e
  let X := (C*j+2)/4-E
  let y := (2*x+t)%B
  let Y := (2*X+T)%C
  intro hx xb hX XC mB MC eq one outer
  change N=palValue B x y m at eq
  change N=palValue C X Y M at one
  have endpoints := middleValues (by omega : 2≤B) mB MC (eq.symm.trans one)
  have tested := checkedSmall lo hi hj0 hj he hE ht hT
  let m0 := (((X:ℤ)-2*x+2*y)%((B:ℤ)+1)).toNat
  let M0 := (((x:ℤ)-2*X-2*Y)%(B:ℤ)).toNat
  change 0<x → x<B → 0<X → X<C → m0<B →
    (palValue B x y m0≠palValue C X Y M0 ∧ palValue B x y m0≠palValue C X Y B) ∨
    palValue B x y m0/(B-1)^4≠palValue B x y m0%(B-1) at tested
  have mm : m0=m := by dsimp [m0]; rw [←endpoints.1,Int.toNat_natCast]
  have n := tested hx xb hX XC (mm.symm ▸ mB)
  rw [mm,←eq] at n
  rcases n with neq | different
  · rcases endpoints.2 with m0 | ⟨m1,_⟩
    · have MR : M0=M := by dsimp [M0]; rw [←m0,Int.toNat_natCast]
      exact neq.1 (by simpa only [MR] using one)
    · exact neq.2 (by simpa only [m1] using one)
  · exact different outer


private theorem entireWindow (B j e E t T N m M : ℕ)
    (lo : 37≤B) (hj0 : 0<j) (hj : j≤4) (he : e≤2) (hE : E≤2) (ht : t≤4) (hT : T≤4) :
    let C := B+1
    let x := (B*j+2)/4-e
    let X := (C*j+2)/4-E
    let y := (2*x+t)%B
    let Y := (2*X+T)%C
    0<x → x<B → 0<X → X<C → m<B → M<C →
    N=palValue B x y m → N=palValue C X Y M → N/(B-1)^4=N%(B-1) → False := by
  by_cases high : B<64
  · exact smallWindow B j e E t T N m M lo high hj0 hj he hE ht hT
  let r := B/4
  let s := B%4
  have eq : B=4*r+s := by dsimp [r,s]; omega
  have hr : 16≤r := by dsimp [r]; omega
  have hs : s<4 := by dsimp [s]; omega
  have h := largeWindow r s j e E t T N m M hr hs hj0 hj he hE ht hT
  rwa [←eq] at h

private theorem noFive (b j e E t T N : ℕ) (b2 : 2≤b) (big : 36<b+1)
    (hj0 : 0<j) (hj : (b+1)*j≤4*(b+1)+2) (he : e≤2) (hE : E≤2) (ht : t≤4) (hT : T≤4)
    (lo : (b+3)^4≤N) (hi : N<b^5) :
    let B := b+1
    let C := B+1
    let x := (B*j+2)/4-e
    let X := (C*j+2)/4-E
    let y := (2*x+t)%B
    let Y := (2*X+T)%C
    N/B^3=B*x+y → N/C^3=C*X+Y → ¬ (∀ i<4, NontrivPalindrome (b+i) N) := by
  dsimp only
  intro top next all
  let B := b+1
  let C := B+1
  let x := (B*j+2)/4-e
  let X := (C*j+2)/4-E
  let y := (2*x+t)%B
  let Y := (2*X+T)%C
  have j4 : j≤4 := by
    by_contra! larger
    have h := Nat.mul_le_mul_left (b+1) (show 5≤j by omega)
    omega
  obtain ⟨xpos,xb,m,mB,hN⟩ := palTopDigits (by omega : 2≤B) (all 1 (by decide))
    (lengthInWindow b2 (i:=1) (by decide) lo hi) (Nat.mod_lt (2*x+t) (by omega)) top
  have Cform : b + 2 = C := rfl
  have palC := Cform ▸ all 2 (by decide)
  have lengthC := Cform ▸ lengthInWindow b2 (i:=2) (by decide) lo hi
  obtain ⟨Xpos,XC,M,MC,hNext⟩ := palTopDigits (by omega : 2≤C) palC lengthC
    (Nat.mod_lt (2*X+T) (by omega)) next
  have palb : NontrivPalindrome b N := by simpa using all 0 (by decide)
  have lenb : (b.digits N).length=5 := by simpa using lengthInWindow b2 (i:=0) (by decide) lo hi
  obtain ⟨a,d,c,_,aq,dq,cq,ev⟩ := fiveDigit b2 palb lenb
  have outer : N/(B-1)^4=N%(B-1) := by
    rw [show B-1=b by rfl,ev]
    exact firstLast b2 aq dq cq
  exact entireWindow B j e E t T N m M (by omega) hj0 j4 he hE ht hT xpos xb Xpos XC mB MC hN hNext outer

end FiveDigitPalindromes

namespace OMA.R_mo_268590_R1_H1_R1_H3_R1

open OMA.S_mo_268590 FiveDigitPalindromes

private def LargeAt (k : ℕ) : Prop := ∀ b j e E t T z : ℕ, 2≤b →
  let B := b+1
  let C := B+1
  let x (q j e : ℕ) := (q*j+k)/(2*k)-e
  let y (q j e t : ℕ) := (k*x q j e+t)%q
  let low (q j e t : ℕ) := x q j e+q*y q j e t
  let top (q j e t : ℕ) := q*x q j e+y q j e t
  let co : (B^2).Coprime (C^2) := ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right B)).pow_left 2).pow_right 2
  let num (j J e E t T z : ℕ) :=
    (Nat.chineseRemainder co (low B j e t) (low C J E T)).val+B^2*C^2*z
  6*k*(k+1)<B → 0<j → B*j≤2*k*B+k → C*j≤2*k*C+k →
  e≤2 → E≤2 → t≤2*k → T≤2*k →
  let N := num j j e E t T z
  (b+3)^(2*k)≤N → N<b^(2*k+1) →
  N/B^(2*k-1)=top B j e t → N/C^(2*k-1)=top C j E T →
  ¬ (∀ i<4, NontrivPalindrome (b+i) N)

/-- Seven-digit palindromes with the shared-index pattern. -/
def H1 : Prop := LargeAt 3

/-- The shared-index pattern in nine or more digits. -/
def H2 : Prop := ∀ k : ℕ, 4≤k → LargeAt k

theorem main : H1 → H2 → OMA.R_mo_268590_R1_H1_R1.H3 := by
  intro seven later b k j e E t T z hb hk
  by_cases k2 : k=2
  · subst k
    dsimp only
    intro large j0 jleft _ e2 E2 t4 T4 lo hi top next
    exact noFive b j e E t T _ hb large j0 jleft e2 E2 t4 T4 lo hi top next
  by_cases k3 : k=3
  · subst k
    exact seven b j e E t T z hb
  exact later k (by omega) b j e E t T z hb

end OMA.R_mo_268590_R1_H1_R1_H3_R1
