import OMAStatements.S_mo_314172
import Mathlib

open OMA.S_mo_314172

namespace OMA.P_mo_314172

lemma q0 (n : Nat) (f : Fin n → Int) : sumFinInt n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => rw [sumFinInt, Fin.sum_univ_castSucc, ih]; rfl

lemma q1 {n : Nat} (A B : Matrix (Fin n) (Fin n) Int) : matMul A B = A * B := by
  ext i j
  simp [matMul, Matrix.mul_apply, q0]

lemma q2 (n : Nat) : matId n = (1 : Matrix (Fin n) (Fin n) Int) := by
  ext i j
  simp [matId, Matrix.one_apply]

lemma q3 {M N : FinMat} (h : FinMatIso M N) : M.rank = N.rank := h.choose

lemma q4 {M N : FinMat} (hh : FinMatIso M N) :
    matTrace M.rank M.mat = matTrace N.rank N.mat := by
  rcases M with ⟨m,A⟩
  rcases N with ⟨n,B⟩
  obtain ⟨h,P,Q,hPQ,hQP,hm⟩ := hh
  change m = n at h
  subst n
  change matMul P Q = matId m at hPQ
  change matMul Q P = matId m at hQP
  change matMul P A = matMul B P at hm
  let p : Matrix (Fin m) (Fin m) Int := P
  let q : Matrix (Fin m) (Fin m) Int := Q
  let a : Matrix (Fin m) (Fin m) Int := A
  let b : Matrix (Fin m) (Fin m) Int := B
  have hpq : p * q = 1 := (q1 p q).symm.trans (hPQ.trans (q2 m))
  have hqp : q * p = 1 := (q1 q p).symm.trans (hQP.trans (q2 m))
  have hab : p * a = b * p := (q1 p a).symm.trans (hm.trans (q1 b p))
  simp only [matTrace, q0]
  change Matrix.trace a = Matrix.trace b
  calc
    _ = Matrix.trace (q * (p * a)) := by rw [← Matrix.mul_assoc, hqp, one_mul]
    _ = Matrix.trace (q * (b * p)) := by rw [hab]
    _ = _ := by rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc, hpq, one_mul]

lemma q5 {n m : Nat} (A : Fin n → Fin n → Int) (U : Fin n → Fin m → Int)
    (B : Fin m → Fin m → Int) :
    matTrace (n+m) (matBlockTri A U B) = matTrace n A + matTrace m B := by
  simp only [matTrace, q0, Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [matBlockTri, i.isLt]
  · apply Finset.sum_congr rfl
    intro i _
    have h : ¬(Fin.natAdd n i).val < n := by simp
    simp [matBlockTri, h]

lemma q6 (X Y : AutoCW) (h : AutoCWIso X Y) (k : Nat) :
    eulerCharAux k X = eulerCharAux k Y ∧ lefschetzAux k X = lefschetzAux k Y := by
  induction X generalizing Y k with
  | nil => cases Y <;> simp_all [AutoCWIso]
  | cons M X ih =>
    cases Y with
    | nil => exact False.elim h
    | cons N Y =>
      obtain ⟨hi,ht⟩ := h
      obtain ⟨hr,hs⟩ := ih Y ht (k+1)
      simp [eulerCharAux, lefschetzAux, q3 hi, q4 hi, hr, hs]

lemma q7 (X Y : AutoCW) (k : Nat) :
    eulerCharAux k (autoCWAdd X Y) = eulerCharAux k X + eulerCharAux k Y ∧
    lefschetzAux k (autoCWAdd X Y) = lefschetzAux k X + lefschetzAux k Y := by
  induction X generalizing Y k with
  | nil => simp [autoCWAdd, eulerCharAux, lefschetzAux]
  | cons M X ih =>
    cases Y with
    | nil => simp [autoCWAdd, eulerCharAux, lefschetzAux]
    | cons N Y =>
      obtain ⟨hr,hs⟩ := ih Y (k+1)
      simp [autoCWAdd, eulerCharAux, lefschetzAux, finMatAdd, matBlockDiag, q5, hr, hs] <;> constructor <;> ring

lemma q8 (X Y Z : AutoCW) (h : AutoCWCofiber X Y Z) (k : Nat) :
    eulerCharAux k Y = eulerCharAux k X + eulerCharAux k Z ∧
    lefschetzAux k Y = lefschetzAux k X + lefschetzAux k Z := by
  induction X generalizing Y Z k with
  | nil => cases Y <;> cases Z <;> simp_all [AutoCWCofiber, eulerCharAux, lefschetzAux]
  | cons M X ih =>
    cases Y with
    | nil => exact False.elim h
    | cons E Y =>
      cases Z with
      | nil => exact False.elim h
      | cons N Z =>
        obtain ⟨⟨U,hi⟩,ht⟩ := h
        obtain ⟨hr,hs⟩ := ih Y Z ht (k+1)
        have hi' := q4 hi
        have hr' := q3 hi
        change E.rank = M.rank + N.rank at hr'
        constructor <;> simp only [eulerCharAux, lefschetzAux, hr, hs, hi', hr', Int.ofNat_eq_natCast, Int.natCast_add, q5] <;> ring

def q9 (f : AutoCW → Int) (xs : List (Bool × AutoCW)) : Int :=
  (xs.map (fun x => if x.1 then f x.2 else -f x.2)).sum

lemma q10 (f : AutoCW → Int) (x y : List (Bool × AutoCW)) :
    q9 f (x ++ y) = q9 f x + q9 f y := by
  simp [q9]

lemma q11 (f : AutoCW → Int)
    (hi : ∀ X Y, AutoCWIso X Y → f X = f Y)
    (ha : ∀ X Y, f (autoCWAdd X Y) = f X + f Y)
    (hc : ∀ X Y Z, AutoCWCofiber X Y Z → f Y = f X + f Z)
    {x y} (h : K0Rel x y) : q9 f x = q9 f y := by
  induction h with
  | cancel_tf X => simp [q9]
  | cancel_ft X => simp [q9]
  | comm a b => simp [q10, add_comm]
  | congr_left c a b h ih => simp [q10, ih]
  | congr_right a b c h ih => simp [q10, ih]
  | iso X Y h => simp [q9, hi X Y h]
  | coprod X Y => simp [q9, ha]
  | cofiber A B C h => simp [q9, hc A B C h]

def q12 (f : AutoCW → Int)
    (hi : ∀ X Y, AutoCWIso X Y → f X = f Y)
    (ha : ∀ X Y, f (autoCWAdd X Y) = f X + f Y)
    (hc : ∀ X Y Z, AutoCWCofiber X Y Z → f Y = f X + f Z) : K0AutoCW → Int :=
  Quot.lift (q9 f) (fun _ _ h => q11 f hi ha hc h)

def q13 : K0AutoCW → Int :=
  q12 eulerChar (fun X Y h => (q6 X Y h 0).1)
    (fun X Y => (q7 X Y 0).1) (fun X Y Z h => (q8 X Y Z h 0).1)

def q14 : K0AutoCW → Int :=
  q12 lefschetzNum (fun X Y h => (q6 X Y h 0).2)
    (fun X Y => (q7 X Y 0).2) (fun X Y Z h => (q8 X Y Z h 0).2)

def q15 (x y : K0AutoCW) : K0AutoCW :=
  Quot.liftOn₂ x y (fun a b => Quot.mk K0Rel (a ++ b))
    (fun a b c h => Quot.sound (K0Rel.congr_left a b c h))
    (fun a b c h => Quot.sound (K0Rel.congr_right a b c h))

lemma q16 (a b : K0AutoCW) : q13 (q15 a b) = q13 a + q13 b := by
  unfold K0AutoCW at a b
  induction a, b using Quot.induction_on₂
  exact q10 _ _ _

lemma q17 (a b : K0AutoCW) : q14 (q15 a b) = q14 a + q14 b := by
  unfold K0AutoCW at a b
  induction a, b using Quot.induction_on₂
  exact q10 _ _ _

lemma q18 (n : Nat) : IsAutoCW [⟨n, matId n⟩] := by
  intro M h
  simp at h
  subst M
  let M : Matrix (Fin n) (Fin n) Int := matId n
  have hm : M = 1 := q2 n
  have hmul : M * M = M := by rw [hm, one_mul]
  have hh := (q1 M M).trans hmul
  exact ⟨matId n, hh, hh⟩

lemma q19 : matMul swapMat2 swapMat2 = matId 2 := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide

def q20 (z : Int) (X : AutoCW) : List (Bool × AutoCW) :=
  match z with
  | .ofNat n => List.replicate n (true,X)
  | .negSucc n => List.replicate (n+1) (false,X)

lemma q21 (f : AutoCW → Int) (z : Int) (X : AutoCW) :
    q9 f (q20 z X) = z * f X := by
  cases z <;> simp [q9, q20, nsmul_eq_mul, Int.negSucc_eq] <;> ring

lemma q22 (φ : K0AutoCW → Int) (h : ∀ a b, φ (q15 a b) = φ a + φ b)
    (xs : List (Bool × AutoCW)) :
    φ (Quot.mk K0Rel xs) = q9 (fun X => φ (k0Class X)) xs := by
  have hz : φ (Quot.mk K0Rel []) = 0 := by
    have := h (Quot.mk K0Rel []) (Quot.mk K0Rel [])
    change φ (Quot.mk K0Rel []) = φ (Quot.mk K0Rel []) + φ (Quot.mk K0Rel []) at this
    omega
  have hn (X : AutoCW) : φ (Quot.mk K0Rel [(false,X)]) = -φ (k0Class X) := by
    have hh := h (k0Class X) (Quot.mk K0Rel [(false,X)])
    change φ (Quot.mk K0Rel [(true,X),(false,X)]) = _ at hh
    rw [Quot.sound (K0Rel.cancel_tf X), hz] at hh
    omega
  induction xs with
  | nil => exact hz
  | cons x xs ih =>
    have hh := h (Quot.mk K0Rel [x]) (Quot.mk K0Rel xs)
    change φ (Quot.mk K0Rel (x::xs)) = _ at hh
    rw [hh, ih]
    rcases x with ⟨b,X⟩
    cases b <;> simp [q9, hn, k0Class]

lemma q23 : ¬ ∃ φ : K0AutoCW → Int,
    (∀ a b, φ (q15 a b) = φ a + φ b) ∧ (∀ a b, φ a = φ b → a = b) := by
  rintro ⟨φ,ha,hi⟩
  let a := φ (k0Class cwPt)
  let b := φ (k0Class cwTwoSwap)
  have heq : Quot.mk K0Rel (q20 b cwPt) = Quot.mk K0Rel (q20 a cwTwoSwap) := by
    apply hi
    rw [q22 φ ha, q22 φ ha, q21, q21]
    exact mul_comm b a
  have hL := congrArg q14 heq
  have hE := congrArg q13 heq
  change q9 lefschetzNum (q20 b cwPt) = q9 lefschetzNum (q20 a cwTwoSwap) at hL
  change q9 eulerChar (q20 b cwPt) = q9 eulerChar (q20 a cwTwoSwap) at hE
  rw [q21, q21] at hL hE
  have h1 : lefschetzNum cwPt = 1 := by decide
  have h2 : lefschetzNum cwTwoSwap = 0 := by decide
  have h3 : eulerChar cwPt = 1 := by decide
  have h4 : eulerChar cwTwoSwap = 2 := by decide
  rw [h1,h2] at hL
  rw [h3,h4] at hE
  have az : a = 0 := by omega
  have hz := q22 φ ha []
  change φ (Quot.mk K0Rel []) = 0 at hz
  have hp : k0Class cwPt = Quot.mk K0Rel [] := hi _ _ (az.trans hz.symm)
  have hh := congrArg q13 hp
  change q9 eulerChar [(true,cwPt)] = 0 at hh
  simp [q9, h3] at hh

lemma q24 (n : Nat) (le : Fin n → Fin n → Bool)
    (hd : ∀ i, le i i = true) (hu : ∀ i j, le i j = true → i.val ≤ j.val) :
    Function.Injective (posetIncidenceEval n le) ∧ Function.Surjective (posetIncidenceEval n le) := by
  induction n with
  | zero =>
    constructor
    · intro a b _
      funext i
      exact Fin.elim0 i
    · intro v
      exact ⟨v, funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    let l (i j : Fin n) := le i.castSucc j.castSucc
    have ⟨hinj,hsur⟩ := ih l (fun i => hd i.castSucc) (fun i j h => hu _ _ h)
    have hn (j : Fin n) : le (Fin.last n) j.castSucc = false := by
      cases h : le (Fin.last n) j.castSucc
      · rfl
      · have := hu _ _ h
        simp at this
        omega
    have hrest (c : Fin (n+1) → Int) (j : Fin n) :
        posetIncidenceEval (n+1) le c j.castSucc = posetIncidenceEval n l (fun i => c i.castSucc) j := by
      simp [posetIncidenceEval, q0, Fin.sum_univ_castSucc, l, hn]
    have hlast (c : Fin (n+1) → Int) :
        posetIncidenceEval (n+1) le c (Fin.last n) =
          (∑ i : Fin n, if le i.castSucc (Fin.last n) then c i.castSucc else 0) + c (Fin.last n) := by
      simp [posetIncidenceEval, q0, Fin.sum_univ_castSucc, hd]
    constructor
    · intro a b h
      have hr : (fun i : Fin n => a i.castSucc) = (fun i : Fin n => b i.castSucc) := by
        apply hinj
        funext j
        rw [← hrest, ← hrest, h]
      have he := congrFun h (Fin.last n)
      rw [hlast, hlast] at he
      have hh (i : Fin n) := congrFun hr i
      simp_rw [hh] at he
      funext j
      refine Fin.lastCases ?_ (fun i => hh i) j
      omega
    · intro v
      obtain ⟨c,hc⟩ := hsur (fun i => v i.castSucc)
      let z := v (Fin.last n) - ∑ i : Fin n, if le i.castSucc (Fin.last n) then c i else 0
      refine ⟨Fin.snoc c z, ?_⟩
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [hlast]
        simp [z]
      · rw [hrest]
        simpa using congrFun hc i

end OMA.P_mo_314172

open OMA.P_mo_314172

theorem OMA.solution : type_of% @OMA.S_mo_314172.main := by
  refine ⟨⟨q18 1, q18 2, ?_, q19⟩, ?_, ?_⟩
  · intro M h
    simp [cwTwoSwap] at h
    subst M
    exact ⟨swapMat2, q19, q19⟩
  · have hne : k0Class cwTwoId ≠ k0Class cwTwoSwap := by
      intro h
      have hh := congrArg q14 h
      change (2 : Int) = 0 at hh
      omega
    refine ⟨q13, q14, q15, fun x y => rfl, ?_, ?_, q16, q17, ?_, hne, ?_, q23⟩
    · intro X
      simp [q13, q12, k0Class, q9]
    · intro X
      simp [q14, q12, k0Class, q9]
    · rfl
    · exact fun h => hne (h _ _ rfl)
  · exact q24
