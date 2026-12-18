import OMAStatements.S_mo_143511
import Mathlib
-- Credit: @pankajarm

namespace X222w3D
open OMA.S_mo_143511

section basic
variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]

theorem prodAdd_eq (x y : A0 × A1) : prodAdd x y = x + y := rfl
theorem prodNeg_eq (x : A0 × A1) : prodNeg x = -x := rfl
theorem prodSub_eq (x y : A0 × A1) : prodSub x y = x - y := rfl
theorem prodSgn_false (x : A0 × A1) : prodSgn false x = x := rfl
theorem prodSgn_true (x : A0 × A1) : prodSgn true x = -x := rfl

end basic

section S1
variable {R : Type} [CommRing R]

/-- every element of Abar of the circle model -/
theorem s1_inl (x : {x : R // (deRhamS1 R).eps x = 0}) : x.1 = 0 := x.2

theorem s1_zero_slot (q : Bool) (F : HochCochain (deRhamS1 R) q) (pre suf : List (Abar (deRhamS1 R)))
    (u : Abar (deRhamS1 R)) (hu : abarVal u = (0, 0)) : F.eval (pre ++ u :: suf) = (0, 0) := by
  have h := F.eval_smul_slot pre suf 0 u
  have e : abarSmul (A := deRhamS1 R) 0 u = u := by
    cases u with
    | inl x => simp [abarVal] at hu; simp [abarSmul]; apply Subtype.ext; simp [deRhamS1, hu]
    | inr y => simp [abarVal] at hu; simp [abarSmul, deRhamS1, hu]
  rw [e] at h
  rw [h]; simp [prodSmul, deRhamS1]

end S1

section S1b
variable {R : Type} [CommRing R]

abbrev SA (R : Type) [CommRing R] := Abar (deRhamS1 R)

theorem pS (r : R) (x : R × R) : prodSmul (deRhamS1 R) r x = (r * x.1, r * x.2) := rfl
theorem mP (x y : R × R) : mProd (deRhamS1 R) x y = (x.1 * y.1 - 0, x.1 * y.2 - y.1 * x.2) := rfl
theorem dP (x : R × R) : dsProd (deRhamS1 R) x = (-0, -0) := rfl

def yv : SA R → R
  | Sum.inl _ => 0
  | Sum.inr y => y

theorem val_eq (u : SA R) : abarVal u = (0, yv u) := by
  cases u with
  | inl x => simp [abarVal, yv]; exact x.2
  | inr y => rfl

theorem s1ListProd_cons (u : SA R) (us : List (SA R)) :
    s1ListProd (u :: us) = yv u * s1ListProd us := by
  cases u <;> simp [s1ListProd, yv]

theorem s1ListProd_append (xs ys : List (SA R)) :
    s1ListProd (xs ++ ys) = s1ListProd xs * s1ListProd ys := by
  induction xs with
  | nil => simp [s1ListProd]
  | cons u us ih => rw [List.cons_append, s1ListProd_cons, s1ListProd_cons, ih, mul_assoc]

def ones (R : Type) [CommRing R] (n : Nat) : List (SA R) := List.replicate n (Sum.inr 1)

theorem norm_eval (q : Bool) (F : HochCochain (deRhamS1 R) q) :
    ∀ (xs pre : List (SA R)), F.eval (pre ++ xs) =
      prodSmul (deRhamS1 R) (s1ListProd xs) (F.eval (pre ++ ones R xs.length)) := by
  intro xs
  induction xs with
  | nil => intro pre; rw [pS]; simp [ones, s1ListProd]
  | cons x xs ih =>
    intro pre
    have h1 := ih (pre ++ [x])
    simp only [List.append_assoc, List.singleton_append] at h1
    rw [h1]
    have hx : F.eval (pre ++ x :: ones R xs.length) =
        prodSmul (deRhamS1 R) (yv x) (F.eval (pre ++ Sum.inr 1 :: ones R xs.length)) := by
      have e : x = abarSmul (yv x) (Sum.inr 1) ∨ abarVal x = (0, 0) := by
        cases x with
        | inl a => right; rw [val_eq]; rfl
        | inr y => left; show Sum.inr y = Sum.inr (y * 1); rw [mul_one]
      rcases e with e | e
      · conv_lhs => rw [e]
        exact F.eval_smul_slot _ _ _ _
      · have h0 : yv x = 0 := by rw [val_eq] at e; simpa using e
        rw [s1_zero_slot q F pre _ x e, h0, pS]
        simp
    rw [hx]
    have e2 : ones R (x :: xs).length = Sum.inr 1 :: ones R xs.length := rfl
    rw [e2, s1ListProd_cons]
    rw [pS, pS, pS]
    congr 1 <;> ring

theorem zero_slot_fun (q : Bool) (F : HochCochain (deRhamS1 R) q) (pre : List (SA R)) :
    ∀ (pre' suf : List (SA R)) (u : SA R), abarVal u = (0, 0) →
      (fun ws => F.eval (pre ++ ws)) (pre' ++ u :: suf) = (0, 0) := by
  intro pre' suf u hu
  simp only
  rw [← List.append_assoc]
  exact s1_zero_slot q F _ _ u hu

def ZProp (G : List (SA R) → R × R) : Prop :=
  ∀ (pre suf : List (SA R)) (u : SA R), abarVal u = (0, 0) → G (pre ++ u :: suf) = (0, 0)

theorem ZProp_cons {G : List (SA R) → R × R} (h : ZProp G) (u : SA R) :
    ZProp (fun ws => G (u :: ws)) := by
  intro pre suf v hv
  have := h (u :: pre) suf v hv
  simpa using this

theorem ds_zero (u : SA R) : abarVal (dsBar u) = (0, 0) := by
  cases u <;> simp [dsBar, abarVal, deRhamS1]

theorem m_zero (u v : SA R) : abarVal (mBar u v) = (0, 0) := by
  cases u with
  | inl x =>
    cases v with
    | inl y => simp [mBar, abarVal, deRhamS1, s1_inl x]
    | inr y => simp [mBar, abarVal, deRhamS1, s1_inl x]
  | inr x =>
    cases v with
    | inl y => simp [mBar, abarVal, deRhamS1, s1_inl y]
    | inr y => simp [mBar, abarVal, deRhamS1]

theorem d1Rec_zero : ∀ (xs : List (SA R)) (G : List (SA R) → R × R), ZProp G → d1Rec G xs = (0, 0) := by
  intro xs
  induction xs with
  | nil => intro G _; rfl
  | cons u us ih =>
    intro G hG
    simp only [d1Rec]
    have h0 := hG [] us _ (ds_zero u)
    simp only [List.nil_append] at h0
    rw [ih _ (ZProp_cons hG u), h0]
    cases sPar u <;> simp [prodAdd, prodSgn, prodNeg]

theorem d2Rec_zero : ∀ (xs : List (SA R)) (G : List (SA R) → R × R), ZProp G → d2Rec G xs = (0, 0) := by
  intro xs
  induction xs with
  | nil => intro G _; rfl
  | cons u us ih =>
    intro G hG
    match us, ih with
    | [], _ => rfl
    | v :: ws, ih =>
      simp only [d2Rec]
      have h0 := hG [] ws _ (m_zero u v)
      simp only [List.nil_append] at h0
      rw [ih _ (ZProp_cons hG u), h0]
      cases sPar u <;> simp [prodAdd, prodSgn, prodNeg]

theorem rightOuter_snoc : ∀ (xs : List (SA R)) (G : List (SA R) → R × R) (v : SA R),
    rightOuter G (xs ++ [v]) = mProd (deRhamS1 R) (G xs) (abarVal v) := by
  intro xs
  induction xs with
  | nil => intro G v; rfl
  | cons a rest ih =>
    intro G v
    cases rest with
    | nil => rfl
    | cons b r =>
      have := ih (fun ws => G (a :: ws)) v
      simpa [rightOuter] using this

theorem total_zero (q : Bool) (F : HochCochain (deRhamS1 R) q) (xs : List (SA R)) :
    totalDiffEval (q := q) F.eval xs = (0, 0) := by
  have hZ : ZProp F.eval := fun pre suf u hu => s1_zero_slot q F pre suf u hu
  have hd : dIntEval (q := q) F.eval xs = (0, 0) := by
    simp only [dIntEval]
    rw [d1Rec_zero xs _ hZ]
    rw [dP]
    cases q <;> simp [prodSub, prodSgn, prodNeg]
  simp only [totalDiffEval]
  rw [hd]
  cases xs with
  | nil => simp [bHochEval, prodAdd]
  | cons u us =>
    simp only [bHochEval]
    rw [d2Rec_zero _ _ hZ]
    obtain ⟨init, last, hil⟩ : ∃ init last, u :: us = init ++ [last] :=
      ⟨(u :: us).dropLast, (u :: us).getLast (by simp), (List.dropLast_append_getLast _).symm⟩
    rw [hil, rightOuter_snoc]
    have hlen : us.length = init.length := by
      have := congrArg List.length hil; simp at this; omega
    have n1 := norm_eval q F us []
    have n2 := norm_eval q F init []
    simp only [List.nil_append] at n1 n2
    rw [n1, n2, ← hlen]
    have hs : s1ListProd (u :: us) = s1ListProd (init ++ [last]) := by rw [hil]
    rw [s1ListProd_cons, s1ListProd_append] at hs
    simp only [s1ListProd_cons] at hs
    simp only [s1ListProd] at hs
    have t1 : prodSgn (q && sPar u) (mProd (deRhamS1 R) (abarVal u)
        (prodSmul (deRhamS1 R) (s1ListProd us) (F.eval (ones R us.length)))) =
        (0, -((s1ListProd us * (F.eval (ones R us.length)).1) * yv u)) := by
      rw [val_eq]
      cases u with
      | inl x =>
        rw [mP, pS]
        cases q && sPar (Sum.inl x) <;> simp [prodSgn, prodNeg, yv]
      | inr y =>
        have : sPar (A := deRhamS1 R) (Sum.inr y) = false := rfl
        rw [this, Bool.and_false, mP, pS]
        simp [yv, prodSgn]
    rw [t1, val_eq]
    rw [mP, pS]
    cases q <;> simp [prodSub, prodAdd, prodSgn, prodNeg] <;>
      linear_combination (-(F.eval (ones R us.length)).1) * hs

end S1b

section S1c
variable {R : Type} [CommRing R]

theorem s1ListProd_ones (n : Nat) : s1ListProd (ones R n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => show (1 : R) * s1ListProd (ones R n) = 1; rw [ih, one_mul]

theorem ones_length (n : Nat) : (ones R n).length = n := by simp [ones]

theorem ones_ne_nil (n : Nat) (h : 1 ≤ n) : ones R n ≠ [] := by
  intro h'; have := congrArg List.length h'; rw [ones_length] at this; simp at this; omega

theorem embedEven_ones (a : R) (n : Nat) (h : 1 ≤ n) :
    (embed0Even (A := deRhamS1 R) a).eval (ones R n) = (0, 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rfl

theorem thetaPow_ones (p n : Nat) :
    (thetaPow R p).eval (ones R n) = if n = p then (1, 0) else (0, 0) := by
  simp only [thetaPow, ones_length]
  split_ifs <;> simp [s1ListProd_ones]

theorem linComb_ones (n k : Nat) (c : Nat → R) :
    thetaLinComb n c (ones R k) = if k < n then (c k, 0) else (0, 0) := by
  induction n with
  | zero => simp [thetaLinComb]
  | succ m ih =>
    simp only [thetaLinComb]
    rw [ih, thetaPow_ones, pS]
    by_cases hk : k = m
    · subst hk; simp [prodAdd]
    · rw [if_neg hk]
      by_cases hkm : k < m
      · rw [if_pos hkm, if_pos (by omega)]; simp [prodAdd]
      · rw [if_neg hkm, if_neg (by omega)]; simp [prodAdd]

theorem part3 :
      (∀ (q : Bool) (F : HochCochain (deRhamS1 R) q) (xs : List (Abar (deRhamS1 R))),
        totalDiffEval (q := q) F.eval xs = (0, 0)) ∧
      (∀ a : R, IsTotalCoboundary (q := true) (embed0Even (A := deRhamS1 R) a).eval ↔ a = 0) ∧
      (∀ b : R, IsTotalCoboundary (q := false) (embed0Odd (A := deRhamS1 R) b).eval ↔ b = 0) ∧
      (∀ p : Nat, IsTotalCocycle (thetaPow R p)) ∧
      (∀ (n : Nat) (c : Nat → R),
        IsTotalCoboundary (q := true) (thetaLinComb n c) → ∀ k : Nat, k < n → c k = 0) ∧
      ((1 : R) ≠ 0 → ∀ (p : Nat), 1 ≤ p → ∀ a : R,
        ¬ IsTotalCoboundary (q := true)
            (fun xs => prodSub ((thetaPow R p).eval xs)
                               ((embed0Even (A := deRhamS1 R) a).eval xs))) := by
  refine ⟨fun q F xs => total_zero q F xs, ?_, ?_, fun p xs => total_zero true _ xs, ?_, ?_⟩
  · intro a
    constructor
    · rintro ⟨G, hG⟩
      have := hG []
      rw [total_zero] at this
      have h2 := congrArg Prod.fst this
      exact h2.symm
    · rintro rfl
      refine ⟨embed0Odd 0, fun xs => ?_⟩
      rw [total_zero]
      cases xs <;> rfl
  · intro b
    constructor
    · rintro ⟨G, hG⟩
      have := hG []
      rw [total_zero] at this
      have h2 := congrArg Prod.snd this
      exact h2.symm
    · rintro rfl
      refine ⟨embed0Even 0, fun xs => ?_⟩
      rw [total_zero]
      cases xs <;> rfl
  · rintro n c ⟨G, hG⟩ k hk
    have := hG (ones R k)
    rw [total_zero, linComb_ones, if_pos hk] at this
    exact (congrArg Prod.fst this).symm
  · rintro h1 p hp a ⟨G, hG⟩
    have := hG (ones R p)
    rw [total_zero] at this
    simp only at this
    rw [thetaPow_ones, if_pos rfl, embedEven_ones a p hp] at this
    apply h1
    have h2 := congrArg Prod.fst this
    simp [prodSub] at h2
    exact h2.symm

end S1c

section Alg
variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable (A : AugSuperDGA R A0 A1)

theorem mul00_add_right' (x y z : A0) : A.mul00 x (y + z) = A.mul00 x y + A.mul00 x z := by
  rw [A.mul00_comm, A.mul00_add_left, A.mul00_comm y, A.mul00_comm z]
theorem mul11_add_right' (x y z : A1) : A.mul11 x (y + z) = A.mul11 x y + A.mul11 x z := by
  rw [A.mul11_anticomm, A.mul11_add_left, neg_add, ← A.mul11_anticomm, ← A.mul11_anticomm]

theorem mul00_zero_left (x : A0) : A.mul00 0 x = 0 := by
  have h := A.mul00_add_left 0 0 x; rw [add_zero] at h; exact (left_eq_add.mp h)
theorem mul00_zero_right (x : A0) : A.mul00 x 0 = 0 := by
  rw [A.mul00_comm]; exact mul00_zero_left A x
theorem mul01_zero_left (y : A1) : A.mul01 0 y = 0 := by
  have h := A.mul01_add_left 0 0 y; rw [add_zero] at h; exact (left_eq_add.mp h)
theorem mul01_zero_right (x : A0) : A.mul01 x 0 = 0 := by
  have h := A.mul01_add_right x 0 0; rw [add_zero] at h; exact (left_eq_add.mp h)
theorem mul11_zero_left (y : A1) : A.mul11 0 y = 0 := by
  have h := A.mul11_add_left 0 0 y; rw [add_zero] at h; exact (left_eq_add.mp h)
theorem mul11_zero_right (y : A1) : A.mul11 y 0 = 0 := by
  rw [A.mul11_anticomm, mul11_zero_left, neg_zero]
theorem d0_zero : A.d0 0 = 0 := by
  have h := A.d0_add 0 0; rw [add_zero] at h; exact (left_eq_add.mp h)
theorem d1_zero : A.d1 0 = 0 := by
  have h := A.d1_add 0 0; rw [add_zero] at h; exact (left_eq_add.mp h)

theorem dsProd_zero : dsProd A (0, 0) = (0, 0) := by
  simp [dsProd, d0_zero, d1_zero]

theorem mProd_zero_right (x : A0 × A1) : mProd A x (0, 0) = (0, 0) := by
  simp [mProd, mul00_zero_right, mul11_zero_right, mul01_zero_right, mul01_zero_left]
theorem mProd_zero_left (x : A0 × A1) : mProd A (0, 0) x = (0, 0) := by
  simp [mProd, mul00_zero_left, mul11_zero_left, mul01_zero_right, mul01_zero_left]

end Alg

section Embed
variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}

theorem d1Rec_zf : ∀ xs : List (Abar A), d1Rec (fun _ => ((0 : A0), (0 : A1))) xs = (0, 0) := by
  intro xs
  induction xs with
  | nil => rfl
  | cons u us ih =>
    simp only [d1Rec]; rw [ih]; cases sPar u <;> simp [prodAdd, prodSgn, prodNeg]

theorem d2Rec_zf : ∀ xs : List (Abar A), d2Rec (fun _ => ((0 : A0), (0 : A1))) xs = (0, 0) := by
  intro xs
  induction xs with
  | nil => rfl
  | cons u us ih =>
    match us, ih with
    | [], _ => rfl
    | v :: ws, ih =>
      simp only [d2Rec]; rw [ih]; cases sPar u <;> simp [prodAdd, prodSgn, prodNeg]

theorem rightOuter_zf : ∀ xs : List (Abar A),
    rightOuter (fun _ => ((0 : A0), (0 : A1))) xs = (0, 0) := by
  intro xs
  induction xs with
  | nil => rfl
  | cons u us ih =>
    match us, ih with
    | [], _ => exact mProd_zero_left A _
    | v :: ws, ih => exact ih

/-- functions concentrated in bar degree zero -/
def conc (x : A0 × A1) : List (Abar A) → A0 × A1
  | [] => x
  | _ :: _ => (0, 0)

theorem d1Rec_conc (x : A0 × A1) (xs : List (Abar A)) : d1Rec (conc x) xs = (0, 0) := by
  cases xs with
  | nil => rfl
  | cons u us =>
    simp only [d1Rec]
    have : (fun ws => conc (A := A) x (u :: ws)) = fun _ => (0, 0) := rfl
    rw [this, d1Rec_zf]; cases sPar u <;> simp [prodAdd, prodSgn, prodNeg, conc]

theorem d2Rec_conc (x : A0 × A1) (xs : List (Abar A)) : d2Rec (conc x) xs = (0, 0) := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | u :: v :: ws =>
    simp only [d2Rec]
    have : (fun ws => conc (A := A) x (u :: ws)) = fun _ => (0, 0) := rfl
    rw [this, d2Rec_zf]; cases sPar u <;> simp [prodAdd, prodSgn, prodNeg, conc]

theorem dInt_conc (q : Bool) (x : A0 × A1) (xs : List (Abar A)) :
    dIntEval (q := q) (conc x) xs = match xs with | [] => dsProd A x | _ :: _ => (0, 0) := by
  simp only [dIntEval]; rw [d1Rec_conc]
  cases xs <;> cases q <;> simp [prodSub, prodSgn, prodNeg, conc, dsProd_zero]

theorem bHoch_conc (q : Bool) (x : A0 × A1)
    (hx : ∀ u : Abar A, prodAdd (prodSgn (q && sPar u) (mProd A (abarVal u) x)) (mProd A x (abarVal u))
      = (0, 0))
    (xs : List (Abar A)) : bHochEval (q := q) (conc x) xs = (0, 0) := by
  match xs with
  | [] => rfl
  | [u] =>
    simp only [bHochEval]; rw [d2Rec_conc]
    have := hx u
    simp only [rightOuter, conc]
    rw [this]; cases q <;> simp [prodSub, prodSgn, prodNeg]
  | u :: v :: ws =>
    simp only [bHochEval]; rw [d2Rec_conc]
    simp only [rightOuter]
    have : (fun ws => conc (A := A) x (u :: ws)) = fun _ => (0, 0) := rfl
    rw [this, rightOuter_zf]
    simp only [conc]; rw [mProd_zero_right]
    cases q <;> cases sPar u <;> simp [prodSub, prodSgn, prodNeg, prodAdd]

theorem embedEven_conc (a : A0) : (embed0Even (A := A) a).eval = conc (a, 0) := by
  funext xs; cases xs <;> rfl
theorem embedOdd_conc (b : A1) : (embed0Odd (A := A) b).eval = conc (0, b) := by
  funext xs; cases xs <;> rfl

theorem part1b :
      (∀ (a : A0) (xs : List (Abar A)),
        bHochEval (q := true) (embed0Even (A := A) a).eval xs = (0, 0) ∧
        totalDiffEval (q := true) (embed0Even (A := A) a).eval xs =
          (embed0Odd (A := A) (-(A.d0 a))).eval xs) ∧
      (∀ (b : A1) (xs : List (Abar A)),
        bHochEval (q := false) (embed0Odd (A := A) b).eval xs = (0, 0) ∧
        totalDiffEval (q := false) (embed0Odd (A := A) b).eval xs =
          (embed0Even (A := A) (-(A.d1 b))).eval xs) := by
  constructor
  · intro a xs
    have hb : ∀ xs, bHochEval (q := true) (embed0Even (A := A) a).eval xs = (0, 0) := by
      intro xs
      rw [embedEven_conc]
      apply bHoch_conc
      intro u
      cases u with
      | inl x =>
        simp [prodAdd, prodSgn, prodNeg, mProd, abarVal, sPar, abarPar, mul11_zero_left,
          mul01_zero_right, A.mul00_comm a]
      | inr y =>
        simp [prodAdd, prodSgn, prodNeg, mProd, abarVal, sPar, abarPar, mul11_zero_left,
          mul11_zero_right, mul00_zero_left, mul00_zero_right, mul01_zero_left]
    refine ⟨hb xs, ?_⟩
    simp only [totalDiffEval]; rw [hb, embedEven_conc, embedOdd_conc, dInt_conc]
    cases xs <;> simp [prodAdd, conc, dsProd, d1_zero]
  · intro b xs
    have hb : ∀ xs, bHochEval (q := false) (embed0Odd (A := A) b).eval xs = (0, 0) := by
      intro xs
      rw [embedOdd_conc]
      apply bHoch_conc
      intro u
      cases u with
      | inl x =>
        simp [prodAdd, prodSgn, prodNeg, mProd, abarVal, mul11_zero_left, mul11_zero_right,
          mul00_zero_left, mul00_zero_right, mul01_zero_left]
      | inr y =>
        simp [prodAdd, prodSgn, prodNeg, mProd, abarVal, mul00_zero_left, mul01_zero_left]
        rw [A.mul11_anticomm y b]; abel
    refine ⟨hb xs, ?_⟩
    simp only [totalDiffEval]; rw [hb, embedEven_conc, embedOdd_conc, dInt_conc]
    cases xs <;> simp [prodAdd, conc, dsProd, d0_zero]

end Embed

section D1
variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}

abbrev PP (A0 A1 : Type) [AddCommGroup A0] [AddCommGroup A1] := A0 × A1

theorem prodSgn_eq (b : Bool) (x : A0 × A1) : prodSgn b x = if b then -x else x := rfl

theorem prodSgn_map (φ : (A0 × A1) →+ (A0 × A1)) (b : Bool) (x : A0 × A1) :
    φ (prodSgn b x) = prodSgn b (φ x) := by
  cases b <;> simp [prodSgn_eq]

theorem prodSgn_add (b : Bool) (x y : A0 × A1) : prodSgn b (x + y) = prodSgn b x + prodSgn b y := by
  cases b <;> simp [prodSgn_eq, add_comm]

theorem prodSgn_not (b : Bool) (x : A0 × A1) : prodSgn (!b) x = - prodSgn b x := by
  cases b <;> simp [prodSgn_eq]

theorem prodSgn_sgn (b c : Bool) (x : A0 × A1) : prodSgn b (prodSgn c x) = prodSgn (b ^^ c) x := by
  cases b <;> cases c <;> simp [prodSgn_eq]

theorem d1Rec_add : ∀ (xs : List (Abar A)) (G H : List (Abar A) → A0 × A1),
    d1Rec (fun ws => G ws + H ws) xs = d1Rec G xs + d1Rec H xs := by
  intro xs
  induction xs with
  | nil => intro G H; show ((0:A0), (0:A1)) = (0, 0) + (0, 0); simp
  | cons u us ih =>
    intro G H
    simp only [d1Rec, prodAdd_eq]
    rw [ih (fun ws => G (u :: ws)) (fun ws => H (u :: ws)), prodSgn_add]
    abel

theorem d1Rec_map (φ : (A0 × A1) →+ (A0 × A1)) : ∀ (xs : List (Abar A)) (G : List (Abar A) → A0 × A1),
    d1Rec (fun ws => φ (G ws)) xs = φ (d1Rec G xs) := by
  intro xs
  induction xs with
  | nil => intro G; show ((0:A0), (0:A1)) = φ (0, 0); rw [Prod.zero_eq_mk.symm, map_zero]
  | cons u us ih =>
    intro G
    simp only [d1Rec, prodAdd_eq]
    rw [ih (fun ws => G (u :: ws)), map_add, prodSgn_map]

def sgnHom (b : Bool) : (A0 × A1) →+ (A0 × A1) := if b then -AddMonoidHom.id _ else AddMonoidHom.id _

theorem sgnHom_apply (b : Bool) (x : A0 × A1) : sgnHom b x = prodSgn b x := by
  cases b <;> simp [sgnHom, prodSgn_eq]

theorem d1Rec_sgn (b : Bool) (xs : List (Abar A)) (G : List (Abar A) → A0 × A1) :
    d1Rec (fun ws => prodSgn b (G ws)) xs = prodSgn b (d1Rec G xs) := by
  have := d1Rec_map (sgnHom b) xs G
  simpa only [sgnHom_apply] using this

theorem d1Rec_neg (xs : List (Abar A)) (G : List (Abar A) → A0 × A1) :
    d1Rec (fun ws => -(G ws)) xs = -(d1Rec G xs) := by
  have := d1Rec_sgn true xs G
  simpa only [prodSgn_eq, if_true] using this

theorem d1Rec_sub (xs : List (Abar A)) (G H : List (Abar A) → A0 × A1) :
    d1Rec (fun ws => G ws - H ws) xs = d1Rec G xs - d1Rec H xs := by
  have := d1Rec_add xs G (fun ws => -(H ws))
  simp only [← sub_eq_add_neg] at this
  rw [this, d1Rec_neg, sub_eq_add_neg]

def SlotZero (G : List (Abar A) → A0 × A1) : Prop :=
  ∀ (pre suf : List (Abar A)) (u : Abar A), abarVal u = (0, 0) → G (pre ++ u :: suf) = (0, 0)

theorem SlotZero_cons {G : List (Abar A) → A0 × A1} (h : SlotZero G) (u : Abar A) :
    SlotZero (fun ws => G (u :: ws)) := by
  intro pre suf v hv
  have := h (u :: pre) suf v hv
  simpa using this

theorem dsds_val (u : Abar A) : abarVal (dsBar (dsBar u)) = (0, 0) := by
  cases u with
  | inl x =>
    simp only [dsBar, abarVal]
    have : A.d1 (-(A.d0 x.1)) = 0 := by
      have h := A.d1_add (A.d0 x.1) (-(A.d0 x.1))
      rw [add_neg_cancel, d1_zero, A.d1_d0, zero_add] at h; exact h.symm
    simp [this]
  | inr y =>
    simp only [dsBar, abarVal]
    have : A.d0 (-(A.d1 y)) = 0 := by
      have h := A.d0_add (A.d1 y) (-(A.d1 y))
      rw [add_neg_cancel, d0_zero, A.d0_d1, zero_add] at h; exact h.symm
    simp [this]

theorem sPar_ds (u : Abar A) : sPar (dsBar u) = !sPar u := by
  cases u <;> rfl

theorem d1Rec_d1Rec : ∀ (xs : List (Abar A)) (G : List (Abar A) → A0 × A1), SlotZero G →
    d1Rec (d1Rec G) xs = (0, 0) := by
  intro xs
  induction xs with
  | nil => intro G _; rfl
  | cons u us ih =>
    intro G hG
    simp only [d1Rec, prodAdd_eq]
    rw [d1Rec_add us (fun ws => G (dsBar u :: ws)), d1Rec_sgn, ih _ (SlotZero_cons hG u)]
    have h0 := hG [] us _ (dsds_val u)
    simp only [List.nil_append] at h0
    rw [h0, sPar_ds]
    cases sPar u <;> simp [prodSgn_eq, Prod.mk_zero_zero]

def dsHom (A : AugSuperDGA R A0 A1) : (A0 × A1) →+ (A0 × A1) where
  toFun := dsProd A
  map_zero' := dsProd_zero A
  map_add' x y := by
    simp only [dsProd, Prod.fst_add, Prod.snd_add, A.d0_add, A.d1_add, neg_add, Prod.mk_add_mk]

theorem d1Rec_ds (xs : List (Abar A)) (G : List (Abar A) → A0 × A1) :
    d1Rec (fun ws => dsProd A (G ws)) xs = dsProd A (d1Rec G xs) :=
  d1Rec_map (dsHom A) xs G

theorem dsds (x : A0 × A1) : dsProd A (dsProd A x) = (0, 0) := by
  have a : A.d1 (-(A.d0 x.1)) = 0 := by
    have h := A.d1_add (A.d0 x.1) (-(A.d0 x.1))
    rw [add_neg_cancel, d1_zero, A.d1_d0, zero_add] at h; exact h.symm
  have b : A.d0 (-(A.d1 x.2)) = 0 := by
    have h := A.d0_add (A.d1 x.2) (-(A.d1 x.2))
    rw [add_neg_cancel, d0_zero, A.d0_d1, zero_add] at h; exact h.symm
  simp [dsProd, a, b]

theorem ds_sub (x y : A0 × A1) : dsProd A (x - y) = dsProd A x - dsProd A y := map_sub (dsHom A) x y
theorem ds_sgn (b : Bool) (x : A0 × A1) : dsProd A (prodSgn b x) = prodSgn b (dsProd A x) :=
  prodSgn_map (dsHom A) b x

theorem dIntEval_eq (q : Bool) (F : List (Abar A) → A0 × A1) :
    dIntEval (q := q) F = fun ws => dsProd A (F ws) - prodSgn q (d1Rec F ws) := rfl

theorem dInt_sq (q : Bool) (F : List (Abar A) → A0 × A1) (hF : SlotZero F) (xs : List (Abar A)) :
    dIntEval (q := !q) (dIntEval (q := q) F) xs = (0, 0) := by
  rw [dIntEval_eq (!q), dIntEval_eq q]
  simp only [prodSub_eq]
  rw [d1Rec_sub, d1Rec_ds, d1Rec_sgn, d1Rec_d1Rec xs F hF, ds_sub, dsds, ds_sgn]
  cases q <;> simp [prodSgn_eq, Prod.mk_zero_zero]

end D1

section D2
variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}

theorem d2Rec_add : ∀ (xs : List (Abar A)) (G H : List (Abar A) → A0 × A1),
    d2Rec (fun ws => G ws + H ws) xs = d2Rec G xs + d2Rec H xs := by
  intro xs
  induction xs with
  | nil => intro G H; show ((0:A0), (0:A1)) = (0, 0) + (0, 0); simp
  | cons u us ih =>
    intro G H
    match us, ih with
    | [], _ => show ((0:A0), (0:A1)) = (0, 0) + (0, 0); simp
    | v :: ws, ih =>
      simp only [d2Rec, prodAdd_eq]
      rw [ih (fun ws => G (u :: ws)) (fun ws => H (u :: ws)), prodSgn_add]
      abel

theorem d2Rec_map (φ : (A0 × A1) →+ (A0 × A1)) : ∀ (xs : List (Abar A)) (G : List (Abar A) → A0 × A1),
    d2Rec (fun ws => φ (G ws)) xs = φ (d2Rec G xs) := by
  intro xs
  induction xs with
  | nil => intro G; show ((0:A0), (0:A1)) = φ (0, 0); rw [Prod.zero_eq_mk.symm, map_zero]
  | cons u us ih =>
    intro G
    match us, ih with
    | [], _ => show ((0:A0), (0:A1)) = φ (0, 0); rw [Prod.zero_eq_mk.symm, map_zero]
    | v :: ws, ih =>
      simp only [d2Rec, prodAdd_eq]
      rw [ih (fun ws => G (u :: ws)), map_add, prodSgn_map]

theorem d2Rec_sgn (b : Bool) (xs : List (Abar A)) (G : List (Abar A) → A0 × A1) :
    d2Rec (fun ws => prodSgn b (G ws)) xs = prodSgn b (d2Rec G xs) := by
  have := d2Rec_map (sgnHom b) xs G
  simpa only [sgnHom_apply] using this

theorem d2Rec_neg (xs : List (Abar A)) (G : List (Abar A) → A0 × A1) :
    d2Rec (fun ws => -(G ws)) xs = -(d2Rec G xs) := by
  have := d2Rec_sgn true xs G
  simpa only [prodSgn_eq, if_true] using this

theorem d2Rec_sub (xs : List (Abar A)) (G H : List (Abar A) → A0 × A1) :
    d2Rec (fun ws => G ws - H ws) xs = d2Rec G xs - d2Rec H xs := by
  have := d2Rec_add xs G (fun ws => -(H ws))
  simp only [← sub_eq_add_neg] at this
  rw [this, d2Rec_neg, sub_eq_add_neg]

theorem d2Rec_ext {G H : List (Abar A) → A0 × A1} (h : ∀ ws, G ws = H ws) (xs : List (Abar A)) :
    d2Rec G xs = d2Rec H xs := by
  rw [show G = H from funext h]

def abarNeg (u : Abar A) : Abar A := abarSmul (-1) u

def SlotNeg (G : List (Abar A) → A0 × A1) : Prop :=
  ∀ (pre suf : List (Abar A)) (u : Abar A), G (pre ++ abarNeg u :: suf) = -(G (pre ++ u :: suf))

theorem SlotNeg_cons {G : List (Abar A) → A0 × A1} (h : SlotNeg G) (u : Abar A) :
    SlotNeg (fun ws => G (u :: ws)) := by
  intro pre suf v
  have := h (u :: pre) suf v
  simpa using this

theorem smul0_neg_one (x : A0) : A.smul0 (-1) x = -x := by
  have h := A.smul0_add_left 1 (-1) x
  rw [add_neg_cancel, A.smul0_zero, A.smul0_one] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem smul1_neg_one (y : A1) : A.smul1 (-1) y = -y := by
  have h := A.smul1_add_left 1 (-1) y
  rw [add_neg_cancel, A.smul1_zero, A.smul1_one] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem abarNeg_inl (x : {x : A0 // A.eps x = 0}) (h : A.eps (-x.1) = 0) :
    abarNeg (A := A) (Sum.inl x) = Sum.inl ⟨-x.1, h⟩ := by
  simp only [abarNeg, abarSmul]; congr 1; apply Subtype.ext; exact smul0_neg_one x.1

theorem abarNeg_inr (y : A1) : abarNeg (A := A) (Sum.inr y) = Sum.inr (-y) := by
  simp only [abarNeg, abarSmul]; rw [smul1_neg_one]

theorem mul01_neg_right (x : A0) (y : A1) : A.mul01 x (-y) = -(A.mul01 x y) := by
  have h := A.mul01_add_right x y (-y)
  rw [add_neg_cancel, mul01_zero_right] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm
theorem mul01_neg_left (x : A0) (y : A1) : A.mul01 (-x) y = -(A.mul01 x y) := by
  have h := A.mul01_add_left x (-x) y
  rw [add_neg_cancel, mul01_zero_left] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm
theorem mul00_neg_left (x y : A0) : A.mul00 (-x) y = -(A.mul00 x y) := by
  have h := A.mul00_add_left x (-x) y
  rw [add_neg_cancel, mul00_zero_left] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm
theorem mul00_neg_right (x y : A0) : A.mul00 x (-y) = -(A.mul00 x y) := by
  rw [A.mul00_comm, mul00_neg_left, A.mul00_comm]
theorem mul11_neg_left (x y : A1) : A.mul11 (-x) y = -(A.mul11 x y) := by
  have h := A.mul11_add_left x (-x) y
  rw [add_neg_cancel, mul11_zero_left] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm
theorem mul11_neg_right (x y : A1) : A.mul11 x (-y) = -(A.mul11 x y) := by
  rw [A.mul11_anticomm, mul11_neg_left, ← A.mul11_anticomm]

theorem eps_zero' : A.eps 0 = 0 := by
  have hz := A.eps_smul 0 0
  rw [A.smul0_zero, zero_mul] at hz
  exact hz

theorem eps_neg (x : A0) : A.eps (-x) = -(A.eps x) := by
  have h := A.eps_add x (-x)
  rw [add_neg_cancel, eps_zero'] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem eps_neg_sub (s : {x : A0 // A.eps x = 0}) : A.eps (-s.1) = 0 := by
  rw [eps_neg, s.2, neg_zero]

theorem mBar_assoc (u v w : Abar A) :
    mBar (mBar u v) w = if abarPar u then abarNeg (mBar u (mBar v w)) else mBar u (mBar v w) := by
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      cases w with
      | inl z => simp only [mBar, abarPar]; simp [A.mul00_assoc]
      | inr z => simp only [mBar, abarPar]; simp [A.mul001_assoc]
    | inr y =>
      cases w with
      | inl z =>
        simp only [mBar, abarPar]
        simp only [Bool.false_eq_true, if_false, mul01_neg_right, ← A.mul001_assoc, A.mul00_comm]
      | inr z =>
        simp only [mBar, abarPar]
        simp only [Bool.false_eq_true, if_false, mul00_neg_right, A.mul011_assoc]
  | inr x =>
    cases v with
    | inl y =>
      cases w with
      | inl z =>
        simp only [mBar, abarPar, if_true, abarNeg_inr, mul01_neg_right, neg_neg, ← A.mul001_assoc,
          A.mul00_comm]
      | inr z =>
        simp only [mBar, abarPar, if_true]
        rw [abarNeg_inl]
        · congr 2
          simp only [mul11_neg_left, neg_neg]
          rw [A.mul011_assoc, A.mul11_anticomm x (A.mul01 _ z), A.mul011_assoc, A.mul11_anticomm z x,
            mul00_neg_right, neg_neg]
        · exact eps_neg_sub _
    | inr y =>
      cases w with
      | inl z =>
        simp only [mBar, abarPar, if_true]
        rw [abarNeg_inl]
        · congr 2
          simp only [mul11_neg_right, mul00_neg_left, neg_neg]
          rw [A.mul11_anticomm x (A.mul01 _ y), A.mul011_assoc, A.mul00_comm, A.mul11_anticomm y x,
            mul00_neg_right, neg_neg]
        · exact eps_neg_sub _
      | inr z =>
        simp only [mBar, abarPar, if_true, abarNeg_inr]
        rw [mul01_neg_left, mul01_neg_left, neg_neg, A.mul111_assoc]

end D2

section D2b
variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}

theorem sPar_m (u v : Abar A) : sPar (mBar u v) = !(sPar u ^^ sPar v) := by
  cases u <;> cases v <;> rfl

theorem sPar_eq (u : Abar A) : sPar u = !abarPar u := rfl

/-- merging `u` into the head -/
def mergeHead (G : List (Abar A) → A0 × A1) (u : Abar A) : List (Abar A) → A0 × A1
  | [] => (0, 0)
  | v :: ws => G (mBar u v :: ws)

theorem d2Rec_cons_fun (G : List (Abar A) → A0 × A1) (u : Abar A) (xs : List (Abar A)) :
    d2Rec G (u :: xs) = mergeHead G u xs + prodSgn (sPar u) (d2Rec (fun ws => G (u :: ws)) xs) := by
  cases xs with
  | nil => show ((0:A0), (0:A1)) = (0, 0) + prodSgn (sPar u) (0, 0); cases sPar u <;> simp [prodSgn_eq]
  | cons v ws => rfl

theorem SlotNeg_head {G : List (Abar A) → A0 × A1} (h : SlotNeg G) (x : Abar A) (ws : List (Abar A)) :
    G (abarNeg x :: ws) = -(G (x :: ws)) := by
  have := h [] ws x; simpa using this

theorem d2Rec_d2Rec : ∀ (xs : List (Abar A)) (G : List (Abar A) → A0 × A1), SlotNeg G →
    d2Rec (d2Rec G) xs = (0, 0) := by
  intro xs
  induction xs with
  | nil => intro G _; rfl
  | cons u us ih =>
    intro G hG
    match us, ih with
    | [], _ => rfl
    | v :: ws, ih =>
      show d2Rec G (mBar u v :: ws) + prodSgn (sPar u) (d2Rec (fun xs => d2Rec G (u :: xs)) (v :: ws)) = _
      have e : (fun xs => d2Rec G (u :: xs)) =
          fun xs => mergeHead G u xs + prodSgn (sPar u) (d2Rec (fun ws => G (u :: ws)) xs) := by
        funext xs; exact d2Rec_cons_fun G u xs
      rw [e, d2Rec_add, d2Rec_sgn, ih _ (SlotNeg_cons hG u)]
      cases ws with
      | nil =>
        show ((0:A0), (0:A1)) + prodSgn (sPar u) ((0, 0) + prodSgn (sPar u) (0, 0)) = (0, 0)
        cases sPar u <;> simp [prodSgn_eq]
      | cons w ws2 =>
        show G (mBar (mBar u v) w :: ws2) +
          prodSgn (sPar (mBar u v)) (d2Rec (fun xs => G (mBar u v :: xs)) (w :: ws2)) +
          prodSgn (sPar u) ((G (mBar u (mBar v w) :: ws2) +
            prodSgn (sPar v) (d2Rec (fun xs => G (mBar u v :: xs)) (w :: ws2))) +
            prodSgn (sPar u) (0, 0)) = (0, 0)
        rw [mBar_assoc, sPar_m]
        rw [sPar_eq u, sPar_eq v]
        cases hu : abarPar u <;> cases hv : abarPar v <;>
          simp [prodSgn_eq, SlotNeg_head hG, Prod.mk_zero_zero] <;> abel

end D2b

section MP
variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}

theorem mul01_add_left' (x y : A0) (z : A1) : A.mul01 (x + y) z = A.mul01 x z + A.mul01 y z :=
  A.mul01_add_left x y z

theorem mProd_add_right (a b c : A0 × A1) : mProd A a (b + c) = mProd A a b + mProd A a c := by
  simp only [mProd, Prod.fst_add, Prod.snd_add, mul00_add_right', mul11_add_right', A.mul01_add_right,
    A.mul01_add_left, Prod.mk_add_mk]
  congr 1 <;> abel

theorem mProd_add_left (a b c : A0 × A1) : mProd A (a + b) c = mProd A a c + mProd A b c := by
  simp only [mProd, Prod.fst_add, Prod.snd_add, A.mul00_add_left, A.mul11_add_left, A.mul01_add_right,
    A.mul01_add_left, Prod.mk_add_mk]
  congr 1 <;> abel

def mR (A : AugSuperDGA R A0 A1) (a : A0 × A1) : (A0 × A1) →+ (A0 × A1) where
  toFun := mProd A a
  map_zero' := mProd_zero_right A a
  map_add' := mProd_add_right a

def mL (A : AugSuperDGA R A0 A1) (c : A0 × A1) : (A0 × A1) →+ (A0 × A1) where
  toFun := fun a => mProd A a c
  map_zero' := mProd_zero_left A c
  map_add' a b := mProd_add_left a b c

theorem mProd_sgn_right (b : Bool) (a x : A0 × A1) : mProd A a (prodSgn b x) = prodSgn b (mProd A a x) :=
  prodSgn_map (mR A a) b x
theorem mProd_sgn_left (b : Bool) (a x : A0 × A1) : mProd A (prodSgn b x) a = prodSgn b (mProd A x a) :=
  prodSgn_map (mL A a) b x
theorem mProd_neg_right (a x : A0 × A1) : mProd A a (-x) = -(mProd A a x) := map_neg (mR A a) x
theorem mProd_neg_left (a x : A0 × A1) : mProd A (-x) a = -(mProd A x a) := map_neg (mL A a) x

theorem mul01_comm_assoc (x z : A0) (y : A1) : A.mul01 z (A.mul01 x y) = A.mul01 x (A.mul01 z y) := by
  rw [← A.mul001_assoc, ← A.mul001_assoc, A.mul00_comm]

theorem mProd_assoc_even (a0 : A0) (b c : A0 × A1) :
    mProd A (mProd A (a0, 0) b) c = mProd A (a0, 0) (mProd A b c) := by
  obtain ⟨b0, b1⟩ := b; obtain ⟨c0, c1⟩ := c
  have h1 : A.mul01 c0 (A.mul01 a0 b1) = A.mul01 a0 (A.mul01 c0 b1) := mul01_comm_assoc a0 c0 b1
  simp only [mProd, mul11_zero_left, mul01_zero_right, mul01_zero_left, sub_zero, A.mul00_assoc,
    A.mul011_assoc, A.mul001_assoc, h1, Prod.mk.injEq]
  constructor
  · rw [sub_eq_add_neg (A.mul00 b0 c0), mul00_add_right', mul00_neg_right, sub_eq_add_neg]
  · rw [sub_eq_add_neg (A.mul01 b0 c1), A.mul01_add_right, mul01_neg_right, sub_eq_add_neg]

theorem mProd_assoc_odd (a1 : A1) (b c : A0 × A1) :
    mProd A (mProd A (0, a1) b) c = -(mProd A (0, a1) (mProd A b c)) := by
  obtain ⟨b0, b1⟩ := b; obtain ⟨c0, c1⟩ := c
  have h1 : A.mul11 a1 (A.mul01 b0 c1) = A.mul00 b0 (A.mul11 a1 c1) := by
    rw [A.mul11_anticomm, A.mul011_assoc, A.mul11_anticomm c1, mul00_neg_right, neg_neg]
  have h2 : A.mul11 a1 (A.mul01 c0 b1) = A.mul00 c0 (A.mul11 a1 b1) := by
    rw [A.mul11_anticomm, A.mul011_assoc, A.mul11_anticomm b1, mul00_neg_right, neg_neg]
  have h3 : A.mul01 (A.mul11 a1 b1) c1 = A.mul01 (A.mul11 b1 c1) a1 := A.mul111_assoc a1 b1 c1
  have h5 : A.mul11 (A.mul01 b0 a1) c1 = A.mul00 b0 (A.mul11 a1 c1) := A.mul011_assoc b0 a1 c1
  have h4 : A.mul01 c0 (A.mul01 b0 a1) = A.mul01 (A.mul00 b0 c0) a1 := by
    rw [A.mul001_assoc, mul01_comm_assoc]
  simp only [mProd, mul00_zero_left, mul01_zero_left, zero_sub, Prod.neg_mk, Prod.mk.injEq]
  constructor
  · simp only [sub_eq_add_neg, mul00_neg_left, mul11_neg_left, mul11_add_right', mul11_neg_right, h1, h2,
      neg_add, neg_neg, A.mul00_comm (A.mul11 a1 b1) c0, h5]
    abel
  · simp only [sub_eq_add_neg, mul01_neg_left, mul01_neg_right, A.mul01_add_left, h3, h4, neg_add, neg_neg]
    abel

end MP

section BH
variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}

theorem val_m (u v : Abar A) : abarVal (mBar u v) = mProd A (abarVal u) (abarVal v) := by
  cases u <;> cases v <;>
    simp [mBar, abarVal, mProd, mul11_zero_left, mul11_zero_right, mul00_zero_left, mul00_zero_right,
      mul01_zero_left, mul01_zero_right]

theorem mProd_assoc_hom (x b c : A0 × A1) (p : Bool)
    (hx : if p then x.1 = 0 else x.2 = 0) :
    mProd A (mProd A x b) c = prodSgn p (mProd A x (mProd A b c)) := by
  obtain ⟨x0, x1⟩ := x
  cases p
  · simp only [Bool.false_eq_true, if_false] at hx; subst hx
    rw [mProd_assoc_even]; rfl
  · simp only [if_true] at hx; subst hx
    rw [mProd_assoc_odd]; rfl

theorem val_hom (u : Abar A) : if abarPar u then (abarVal u).1 = 0 else (abarVal u).2 = 0 := by
  cases u <;> rfl

theorem rightOuter_snoc' : ∀ (xs : List (Abar A)) (G : List (Abar A) → A0 × A1) (v : Abar A),
    rightOuter G (xs ++ [v]) = mProd A (G xs) (abarVal v) := by
  intro xs
  induction xs with
  | nil => intro G v; rfl
  | cons a rest ih =>
    intro G v
    cases rest with
    | nil => rfl
    | cons b r =>
      have := ih (fun ws => G (a :: ws)) v
      simpa [rightOuter] using this

theorem d2Rec_congr_ne : ∀ (xs : List (Abar A)) (G H : List (Abar A) → A0 × A1),
    (∀ ys, ys ≠ [] → G ys = H ys) → d2Rec G xs = d2Rec H xs := by
  intro xs
  induction xs with
  | nil => intro G H _; rfl
  | cons u us ih =>
    intro G H h
    match us, ih with
    | [], _ => rfl
    | v :: ws, ih =>
      simp only [d2Rec]
      rw [h _ (List.cons_ne_nil _ _), ih (fun ys => G (u :: ys)) (fun ys => H (u :: ys))
        (fun ys _ => h _ (List.cons_ne_nil _ _))]

theorem mergeHead_RO (G : List (Abar A) → A0 × A1) (a : Abar A) (ys : List (Abar A)) (hy : ys ≠ [])
    (w : Abar A) : mergeHead (rightOuter G) a (ys ++ [w]) = mProd A (mergeHead G a ys) (abarVal w) := by
  obtain ⟨b, rest, rfl⟩ : ∃ b rest, ys = b :: rest := by
    cases ys with
    | nil => exact absurd rfl hy
    | cons b rest => exact ⟨b, rest, rfl⟩
  show rightOuter G ((mBar a b :: rest) ++ [w]) = _
  rw [rightOuter_snoc']; rfl

theorem listSPar_cons (u : Abar A) (us : List (Abar A)) : listSPar (u :: us) = (sPar u ^^ listSPar us) :=
  rfl

theorem d2Rec_RO : ∀ (I : List (Abar A)) (G : List (Abar A) → A0 × A1) (x w : Abar A),
    d2Rec (rightOuter G) (I ++ [x, w]) = mProd A (d2Rec G (I ++ [x])) (abarVal w) +
      prodSgn (listSPar I) (mProd A (G I) (mProd A (abarVal x) (abarVal w))) := by
  intro I
  induction I with
  | nil =>
    intro G x w
    show rightOuter G [mBar x w] + prodSgn (sPar x) ((0, 0)) = mProd A ((0, 0)) (abarVal w) +
      prodSgn false (mProd A (G []) (mProd A (abarVal x) (abarVal w)))
    rw [mProd_zero_left, show rightOuter G [mBar x w] = mProd A (G []) (abarVal (mBar x w)) from rfl,
      val_m]
    cases sPar x <;> simp [prodSgn_eq, Prod.mk_zero_zero]
  | cons a I ih =>
    intro G x w
    have e1 : (a :: I) ++ [x, w] = a :: ((I ++ [x]) ++ [w]) := by simp
    rw [e1, d2Rec_cons_fun]
    rw [d2Rec_congr_ne _ (fun ws => rightOuter G (a :: ws)) (rightOuter (fun ws => G (a :: ws)))]
    · have e2 : (I ++ [x]) ++ [w] = I ++ [x, w] := by simp
      rw [mergeHead_RO _ _ _ (by simp), e2, ih]
      have e3 : (a :: I) ++ [x] = a :: (I ++ [x]) := by simp
      rw [e3, d2Rec_cons_fun, listSPar_cons, mProd_add_left, prodSgn_add, mProd_sgn_left,
        ← prodSgn_sgn]
      abel
    · intro ys hys
      obtain ⟨b, rest, rfl⟩ : ∃ b rest, ys = b :: rest := by
        cases ys with
        | nil => exact absurd rfl hys
        | cons b rest => exact ⟨b, rest, rfl⟩
      rfl

end BH

section BH2
variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}

def Lop (q : Bool) (G : List (Abar A) → A0 × A1) : List (Abar A) → A0 × A1
  | [] => (0, 0)
  | u :: us => prodSgn (q && sPar u) (mProd A (abarVal u) (G us))

theorem bHoch_eq (q : Bool) (G : List (Abar A) → A0 × A1) :
    bHochEval (q := q) G = fun xs => Lop q G xs + rightOuter G xs - prodSgn q (d2Rec G xs) := by
  funext xs
  cases xs with
  | nil => show ((0 : A0), (0 : A1)) = (0, 0) + (0, 0) - prodSgn q (0, 0); cases q <;> simp [prodSgn_eq]
  | cons u us => rfl

theorem Lop_lin (q s : Bool) (a b c : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    Lop q (fun ws => a ws + b ws - prodSgn s (c ws)) xs = Lop q a xs + Lop q b xs - prodSgn s (Lop q c xs) := by
  cases xs with
  | nil => show ((0 : A0), (0 : A1)) = (0, 0) + (0, 0) - prodSgn s (0, 0); cases s <;> simp [prodSgn_eq]
  | cons u us =>
    simp only [Lop]
    cases s <;> cases (q && sPar u) <;>
      simp [prodSgn_eq, mProd_add_right, mProd_neg_right, sub_eq_add_neg] <;> abel

end BH2

section BH3
variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}

theorem exists_snoc (xs : List (Abar A)) (h : xs ≠ []) : ∃ I x, xs = I ++ [x] :=
  ⟨xs.dropLast, xs.getLast h, (List.dropLast_append_getLast h).symm⟩

theorem RO_lin (s : Bool) (a b c : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    rightOuter (fun ws => a ws + b ws - prodSgn s (c ws)) xs =
      rightOuter a xs + rightOuter b xs - prodSgn s (rightOuter c xs) := by
  by_cases h : xs = []
  · subst h; show ((0 : A0), (0 : A1)) = (0, 0) + (0, 0) - prodSgn s (0, 0); cases s <;> simp [prodSgn_eq]
  · obtain ⟨I, x, rfl⟩ := exists_snoc xs h
    simp only [rightOuter_snoc']
    cases s <;> simp [prodSgn_eq, mProd_add_left, mProd_neg_left, sub_eq_add_neg]

theorem D2_lin (s : Bool) (a b c : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    d2Rec (fun ws => a ws + b ws - prodSgn s (c ws)) xs =
      d2Rec a xs + d2Rec b xs - prodSgn s (d2Rec c xs) := by
  rw [d2Rec_sub xs (fun ws => a ws + b ws), d2Rec_add, d2Rec_sgn]

theorem Lop_cons (q : Bool) (G : List (Abar A) → A0 × A1) (u : Abar A) (us : List (Abar A)) :
    Lop q G (u :: us) = prodSgn (q && sPar u) (mProd A (abarVal u) (G us)) := rfl

theorem T7 (q : Bool) (F : List (Abar A) → A0 × A1) (u v : Abar A) (ws : List (Abar A)) :
    d2Rec (Lop q F) (u :: v :: ws) = prodSgn (q && sPar (mBar u v)) (mProd A (abarVal (mBar u v)) (F ws))
      + prodSgn (sPar u) (prodSgn (q && sPar u) (mProd A (abarVal u) (d2Rec F (v :: ws)))) := by
  rw [d2Rec_cons_fun]
  have e : (fun ys => Lop q F (u :: ys)) = fun ys => (sgnHom (q && sPar u)) ((mR A (abarVal u)) (F ys)) := by
    funext ys; rw [sgnHom_apply]; rfl
  rw [e, d2Rec_map, d2Rec_map, sgnHom_apply]
  rfl

theorem bHoch_sq (q : Bool) (F : HochCochain A q) (xs : List (Abar A)) :
    bHochEval (q := !q) (bHochEval (q := q) F.eval) xs = (0, 0) := by
  have hN : SlotNeg F.eval := by
    intro pre suf u
    have := F.eval_smul_slot pre suf (-1) u
    rw [show abarSmul (-1) u = abarNeg u from rfl] at this
    rw [this]
    simp [prodSmul, smul0_neg_one, smul1_neg_one]
    rfl
  rw [bHoch_eq, bHoch_eq]
  simp only
  rw [Lop_lin, RO_lin, D2_lin]
  match xs with
  | [] => cases q <;> simp [Lop, rightOuter, d2Rec, prodSgn_eq, Prod.mk_zero_zero]
  | [u] =>
    simp only [Lop_cons]
    simp only [Lop, rightOuter, d2Rec, mProd_zero_left, mProd_zero_right]
    cases q <;> cases sPar u <;> simp [prodSgn_eq, Prod.mk_zero_zero]
  | u :: v :: ws =>
    obtain ⟨J, w, hJ⟩ := exists_snoc (v :: ws) (List.cons_ne_nil _ _)
    obtain ⟨I, x, hI⟩ := exists_snoc (u :: J) (List.cons_ne_nil _ _)
    have h1 : Lop (!q) (Lop q F.eval) (u :: v :: ws) = prodSgn (!q && sPar u) (prodSgn (q && sPar v)
        (mProd A (abarVal u) (mProd A (abarVal v) (F.eval ws)))) := by
      rw [Lop_cons, Lop_cons, mProd_sgn_right]
    have h2 : Lop (!q) (rightOuter F.eval) (u :: v :: ws) = prodSgn (!q && sPar u)
        (mProd A (abarVal u) (mProd A (F.eval J) (abarVal w))) := by
      rw [hJ, Lop_cons, rightOuter_snoc']
    have h3 : Lop (!q) (d2Rec F.eval) (u :: v :: ws) = prodSgn (!q && sPar u)
        (mProd A (abarVal u) (d2Rec F.eval (v :: ws))) := rfl
    have h4 : rightOuter (Lop q F.eval) (u :: v :: ws) = prodSgn (q && sPar u) (prodSgn (abarPar u)
        (mProd A (abarVal u) (mProd A (F.eval J) (abarVal w)))) := by
      rw [hJ, ← List.cons_append, rightOuter_snoc', Lop_cons, mProd_sgn_left,
        mProd_assoc_hom _ _ _ _ (val_hom u)]
    have hxs : u :: v :: ws = I ++ [x, w] := by rw [hJ, ← List.cons_append, hI]; simp
    have hpar : if !(q ^^ listSPar I) then (F.eval I).1 = 0 else (F.eval I).2 = 0 := by
      have := F.eval_parity I
      cases h : (q ^^ listSPar I) <;> simp only [h] at this <;> simpa using this
    have h5 : rightOuter (rightOuter F.eval) (u :: v :: ws) = prodSgn (!(q ^^ listSPar I))
        (mProd A (F.eval I) (mProd A (abarVal x) (abarVal w))) := by
      rw [hxs, show I ++ [x, w] = (I ++ [x]) ++ [w] by simp, rightOuter_snoc', rightOuter_snoc',
        mProd_assoc_hom _ _ _ _ hpar]
    have h6 : rightOuter (d2Rec F.eval) (u :: v :: ws) =
        mProd A (d2Rec F.eval (I ++ [x])) (abarVal w) := by
      rw [hxs, show I ++ [x, w] = (I ++ [x]) ++ [w] by simp, rightOuter_snoc']
    have h7 := T7 q F.eval u v ws
    rw [val_m, mProd_assoc_hom _ _ _ _ (val_hom u), sPar_m] at h7
    have h8 : d2Rec (rightOuter F.eval) (u :: v :: ws) = mProd A (d2Rec F.eval (I ++ [x])) (abarVal w) +
      prodSgn (listSPar I) (mProd A (F.eval I) (mProd A (abarVal x) (abarVal w))) := by
      rw [hxs, d2Rec_RO]
    have h9 : d2Rec (d2Rec F.eval) (u :: v :: ws) = (0, 0) := d2Rec_d2Rec _ _ hN
    have h10 : mProd A (abarVal u) (mProd A (F.eval J) (abarVal w)) =
        mProd A (abarVal u) (mProd A (F.eval J) (abarVal w)) := rfl
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rw [show abarPar u = !sPar u by cases u <;> rfl]
    generalize mProd A (abarVal u) (mProd A (abarVal v) (F.eval ws)) = X1
    generalize mProd A (abarVal u) (mProd A (F.eval J) (abarVal w)) = X2
    generalize mProd A (abarVal u) (d2Rec F.eval (v :: ws)) = X3
    generalize mProd A (d2Rec F.eval (I ++ [x])) (abarVal w) = X4
    generalize mProd A (F.eval I) (mProd A (abarVal x) (abarVal w)) = X5
    cases q <;> cases sPar u <;> cases sPar v <;> cases listSPar I <;>
      simp [prodSgn_eq, Prod.mk_zero_zero] <;> abel

end BH3

section Leib
variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}

theorem d0_neg (x : A0) : A.d0 (-x) = -(A.d0 x) := map_neg (⟨⟨A.d0, d0_zero A⟩, A.d0_add⟩ : A0 →+ A1) x
theorem d1_neg (y : A1) : A.d1 (-y) = -(A.d1 y) := map_neg (⟨⟨A.d1, d1_zero A⟩, A.d1_add⟩ : A1 →+ A0) y
theorem d0_sub (x y : A0) : A.d0 (x - y) = A.d0 x - A.d0 y :=
  map_sub (⟨⟨A.d0, d0_zero A⟩, A.d0_add⟩ : A0 →+ A1) x y
theorem d1_sub (x y : A1) : A.d1 (x - y) = A.d1 x - A.d1 y :=
  map_sub (⟨⟨A.d1, d1_zero A⟩, A.d1_add⟩ : A1 →+ A0) x y

theorem leibniz (a b : A0 × A1) (p : Bool) (ha : if p then a.1 = 0 else a.2 = 0) :
    dsProd A (mProd A a b) = -(mProd A (dsProd A a) b) + prodSgn p (mProd A a (dsProd A b)) := by
  obtain ⟨a0, a1⟩ := a; obtain ⟨b0, b1⟩ := b
  cases p
  · simp only [Bool.false_eq_true, if_false] at ha; subst ha
    simp only [dsProd, mProd, prodSgn_eq, Bool.false_eq_true, if_false, mul11_zero_left, sub_zero,
      mul01_zero_right, d1_zero, neg_zero, mul00_zero_left, zero_sub, mul11_neg_left, neg_neg,
      mul01_zero_left, mul01_neg_right, sub_neg_eq_add, zero_add, A.d1_mul01, A.d0_mul00,
      mul00_neg_right, Prod.neg_mk, Prod.mk_add_mk, Prod.mk.injEq, neg_add]
  · simp only [if_true] at ha; subst ha
    simp only [dsProd, mProd, prodSgn_eq, if_true, mul00_zero_left, zero_sub, mul01_zero_left, d0_zero,
      neg_zero, d1_neg, d0_neg, neg_neg, A.d1_mul01, A.d0_mul11, mul00_neg_left, mul11_zero_right,
      sub_zero, mul01_zero_right, mul01_neg_left, mul11_neg_right, mul01_neg_right, mul00_neg_right,
      Prod.neg_mk, Prod.mk_add_mk, Prod.mk.injEq, neg_add, sub_neg_eq_add]
    constructor
    · rw [A.mul11_anticomm a1 (A.d0 b0), A.mul00_comm (A.d1 a1) b0, mul11_zero_left]; abel
    · abel

end Leib

section AC
variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}

theorem d1Rec_congr_ne : ∀ (xs : List (Abar A)) (G H : List (Abar A) → A0 × A1),
    (∀ ys, ys ≠ [] → G ys = H ys) → d1Rec G xs = d1Rec H xs := by
  intro xs
  induction xs with
  | nil => intro G H _; rfl
  | cons u us ih =>
    intro G H h
    simp only [d1Rec]
    rw [h _ (List.cons_ne_nil _ _), ih (fun ys => G (u :: ys)) (fun ys => H (u :: ys))
      (fun ys _ => h _ (List.cons_ne_nil _ _))]

theorem val_ds (u : Abar A) : abarVal (dsBar u) = dsProd A (abarVal u) := by
  cases u <;> simp [dsBar, abarVal, dsProd, d0_zero, d1_zero]

theorem d1Rec_RO : ∀ (I : List (Abar A)) (G : List (Abar A) → A0 × A1) (w : Abar A),
    d1Rec (rightOuter G) (I ++ [w]) = mProd A (d1Rec G I) (abarVal w) +
      prodSgn (listSPar I) (mProd A (G I) (dsProd A (abarVal w))) := by
  intro I
  induction I with
  | nil =>
    intro G w
    show rightOuter G [dsBar w] + prodSgn (sPar w) ((0, 0)) = mProd A ((0, 0)) (abarVal w) +
      prodSgn false (mProd A (G []) (dsProd A (abarVal w)))
    rw [mProd_zero_left, show rightOuter G [dsBar w] = mProd A (G []) (abarVal (dsBar w)) from rfl, val_ds]
    cases sPar w <;> simp [prodSgn_eq, Prod.mk_zero_zero]
  | cons a I ih =>
    intro G w
    rw [List.cons_append]
    show rightOuter G (dsBar a :: (I ++ [w])) + prodSgn (sPar a) (d1Rec (fun ws => rightOuter G (a :: ws)) (I ++ [w])) = _
    rw [d1Rec_congr_ne _ (fun ws => rightOuter G (a :: ws)) (rightOuter (fun ws => G (a :: ws)))]
    · rw [ih, ← List.cons_append, rightOuter_snoc']
      show _ = mProd A (G (dsBar a :: I) + prodSgn (sPar a) (d1Rec (fun ws => G (a :: ws)) I)) (abarVal w) + _
      rw [listSPar_cons, mProd_add_left, prodSgn_add, mProd_sgn_left, ← prodSgn_sgn]
      abel
    · intro ys hys
      obtain ⟨b, rest, rfl⟩ : ∃ b rest, ys = b :: rest := by
        cases ys with
        | nil => exact absurd rfl hys
        | cons b rest => exact ⟨b, rest, rfl⟩
      rfl

theorem d1Rec_Lop (q : Bool) (F : List (Abar A) → A0 × A1) (u : Abar A) (us : List (Abar A)) :
    d1Rec (Lop q F) (u :: us) = prodSgn (q && sPar (dsBar u)) (mProd A (abarVal (dsBar u)) (F us))
      + prodSgn (sPar u) (prodSgn (q && sPar u) (mProd A (abarVal u) (d1Rec F us))) := by
  show Lop q F (dsBar u :: us) + prodSgn (sPar u) (d1Rec (fun ys => Lop q F (u :: ys)) us) = _
  have e : (fun ys => Lop q F (u :: ys)) = fun ys => (sgnHom (q && sPar u)) ((mR A (abarVal u)) (F ys)) := by
    funext ys; rw [sgnHom_apply]; rfl
  rw [e, d1Rec_map, d1Rec_map, sgnHom_apply]
  rfl

def SlotLin (G : List (Abar A) → A0 × A1) : Prop :=
  ∀ (pre suf : List (Abar A)) (a b c : Abar A), abarPar a = abarPar b → abarPar a = abarPar c →
    abarVal a = abarVal b + abarVal c → G (pre ++ a :: suf) = G (pre ++ b :: suf) + G (pre ++ c :: suf)

theorem SlotLin_cons {G : List (Abar A) → A0 × A1} (h : SlotLin G) (u : Abar A) :
    SlotLin (fun ws => G (u :: ws)) := by
  intro pre suf a b c h1 h2 h3
  have := h (u :: pre) suf a b c h1 h2 h3
  simpa using this

theorem abar_ext (a b : Abar A) (hp : abarPar a = abarPar b) (hv : abarVal a = abarVal b) : a = b := by
  cases a with
  | inl x =>
    cases b with
    | inl y => simp [abarVal] at hv; exact congrArg Sum.inl (Subtype.ext hv)
    | inr y => exact absurd hp (by simp [abarPar])
  | inr x =>
    cases b with
    | inl y => exact absurd hp (by simp [abarPar])
    | inr y => simp [abarVal] at hv; rw [hv]

theorem abarAdd_val (a b : Abar A) (h : abarPar a = abarPar b) :
    abarVal (abarAdd a b h) = abarVal a + abarVal b := by
  cases a with
  | inl x => cases b with
    | inl y => simp [abarAdd, abarVal]
    | inr y => exact absurd h (by simp [abarPar])
  | inr x => cases b with
    | inl y => exact absurd h (by simp [abarPar])
    | inr y => simp [abarAdd, abarVal]

theorem abarAdd_par (a b : Abar A) (h : abarPar a = abarPar b) :
    abarPar (abarAdd a b h) = abarPar a := by
  cases a with
  | inl x => cases b with
    | inl y => rfl
    | inr y => exact absurd h (by simp [abarPar])
  | inr x => cases b with
    | inl y => exact absurd h (by simp [abarPar])
    | inr y => rfl

theorem slotLin_of (q : Bool) (F : HochCochain A q) : SlotLin F.eval := by
  intro pre suf a b c h1 h2 h3
  have e : a = abarAdd b c (h1.symm.trans h2) := by
    apply abar_ext
    · rw [abarAdd_par]; exact h1
    · rw [abarAdd_val]; exact h3
  rw [e, F.eval_add_slot]; rfl

end AC

section AC2
variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}

theorem par_ds (z : Abar A) : abarPar (dsBar z) = !abarPar z := by cases z <;> rfl
theorem par_m (a b : Abar A) : abarPar (mBar a b) = (abarPar a ^^ abarPar b) := by
  cases a <;> cases b <;> rfl
theorem par_neg (z : Abar A) : abarPar (abarNeg z) = abarPar z := by cases z <;> rfl
theorem val_neg (z : Abar A) : abarVal (abarNeg z) = -abarVal z := by
  cases z with
  | inl x => simp [abarNeg, abarSmul, abarVal, smul0_neg_one]
  | inr y => simp [abarNeg, abarSmul, abarVal, smul1_neg_one]

theorem leibF {G : List (Abar A) → A0 × A1} (hL : SlotLin G) (hN : SlotNeg G) (u v : Abar A)
    (ws : List (Abar A)) :
    G (dsBar (mBar u v) :: ws) = -G (mBar (dsBar u) v :: ws) +
      prodSgn (abarPar u) (G (mBar u (dsBar v) :: ws)) := by
  have hv : abarVal (dsBar (mBar u v)) = -(abarVal (mBar (dsBar u) v)) +
      prodSgn (abarPar u) (abarVal (mBar u (dsBar v))) := by
    rw [val_ds, val_m, val_m, val_m, val_ds, val_ds, leibniz _ _ _ (val_hom u)]
  cases hpu : abarPar u
  · have := hL [] ws (dsBar (mBar u v)) (abarNeg (mBar (dsBar u) v)) (mBar u (dsBar v))
      (by rw [par_ds, par_neg, par_m, par_m, par_ds, hpu]; cases abarPar v <;> rfl)
      (by rw [par_ds, par_m, par_m, par_ds, hpu]; cases abarPar v <;> rfl)
      (by rw [hv, val_neg, hpu]; rfl)
    simp only [List.nil_append] at this
    rw [this, SlotNeg_head hN]; rfl
  · have := hL [] ws (dsBar (mBar u v)) (abarNeg (mBar (dsBar u) v)) (abarNeg (mBar u (dsBar v)))
      (by rw [par_ds, par_neg, par_m, par_m, par_ds, hpu]; cases abarPar v <;> rfl)
      (by rw [par_ds, par_neg, par_m, par_m, par_ds, hpu]; cases abarPar v <;> rfl)
      (by rw [hv, val_neg, val_neg, hpu]; rfl)
    simp only [List.nil_append] at this
    rw [this, SlotNeg_head hN, SlotNeg_head hN]; rfl

theorem D12 : ∀ (xs : List (Abar A)) (G : List (Abar A) → A0 × A1), SlotLin G → SlotNeg G →
    d1Rec (d2Rec G) xs + d2Rec (d1Rec G) xs = (0, 0) := by
  intro xs
  induction xs with
  | nil => intro G _ _; show ((0 : A0), (0 : A1)) + (0, 0) = (0, 0); simp
  | cons u us ih =>
    intro G hL hN
    show d2Rec G (dsBar u :: us) + prodSgn (sPar u) (d1Rec (fun ws => d2Rec G (u :: ws)) us) +
      d2Rec (d1Rec G) (u :: us) = (0, 0)
    have e1 : (fun ws => d2Rec G (u :: ws)) =
        fun ws => mergeHead G u ws + prodSgn (sPar u) (d2Rec (fun ws => G (u :: ws)) ws) := by
      funext ws; exact d2Rec_cons_fun G u ws
    rw [e1, d1Rec_add, d1Rec_sgn, d2Rec_cons_fun, d2Rec_cons_fun]
    have e2 : (fun ws => d1Rec G (u :: ws)) =
        fun ws => G (dsBar u :: ws) + prodSgn (sPar u) (d1Rec (fun ws => G (u :: ws)) ws) := rfl
    rw [e2, d2Rec_add, d2Rec_sgn, sPar_ds]
    have hih := ih (fun ws => G (u :: ws)) (SlotLin_cons hL u) (SlotNeg_cons hN u)
    cases us with
    | nil =>
      simp only [mergeHead, d1Rec, d2Rec]
      cases sPar u <;> simp [prodSgn_eq, Prod.mk_zero_zero]
    | cons v ws =>
      show G (mBar (dsBar u) v :: ws) + prodSgn (!sPar u) (d2Rec (fun ws => G (dsBar u :: ws)) (v :: ws)) +
        prodSgn (sPar u) (G (mBar u (dsBar v) :: ws) +
          prodSgn (sPar v) (d1Rec (fun ys => G (mBar u v :: ys)) ws) +
          prodSgn (sPar u) (d1Rec (d2Rec fun ws => G (u :: ws)) (v :: ws))) +
        (G (dsBar (mBar u v) :: ws) + prodSgn (sPar (mBar u v)) (d1Rec (fun ys => G (mBar u v :: ys)) ws) +
          prodSgn (sPar u) (d2Rec (fun ws => G (dsBar u :: ws)) (v :: ws) +
            prodSgn (sPar u) (d2Rec (d1Rec fun ws => G (u :: ws)) (v :: ws)))) = (0, 0)
      rw [leibF hL hN, sPar_m, show abarPar u = !sPar u by cases u <;> rfl]
      generalize d1Rec (d2Rec fun ws => G (u :: ws)) (v :: ws) = Y1 at hih ⊢
      generalize d2Rec (d1Rec fun ws => G (u :: ws)) (v :: ws) = Y2 at hih ⊢
      have hY : Y2 = -Y1 := by rw [Prod.mk_zero_zero] at hih; exact eq_neg_of_add_eq_zero_right hih
      rw [hY]
      cases sPar u <;> cases sPar v <;> simp [prodSgn_eq, Prod.mk_zero_zero] <;> abel

end AC2

section AC3
variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}

theorem Lop_lin2 (q s : Bool) (a c : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    Lop q (fun ws => a ws - prodSgn s (c ws)) xs = Lop q a xs - prodSgn s (Lop q c xs) := by
  cases xs with
  | nil => show ((0 : A0), (0 : A1)) = (0, 0) - prodSgn s (0, 0); cases s <;> simp [prodSgn_eq]
  | cons u us =>
    simp only [Lop]
    cases s <;> cases (q && sPar u) <;>
      simp [prodSgn_eq, mProd_add_right, mProd_neg_right, sub_eq_add_neg] <;> abel

theorem RO_lin2 (s : Bool) (a c : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    rightOuter (fun ws => a ws - prodSgn s (c ws)) xs = rightOuter a xs - prodSgn s (rightOuter c xs) := by
  by_cases h : xs = []
  · subst h; show ((0 : A0), (0 : A1)) = (0, 0) - prodSgn s (0, 0); cases s <;> simp [prodSgn_eq]
  · obtain ⟨I, x, rfl⟩ := exists_snoc xs h
    simp only [rightOuter_snoc']
    cases s <;> simp [prodSgn_eq, mProd_add_left, mProd_neg_left, sub_eq_add_neg]

theorem anticomm (q : Bool) (F : HochCochain A q) (xs : List (Abar A)) :
    prodAdd (dIntEval (q := !q) (bHochEval (q := q) F.eval) xs)
      (bHochEval (q := !q) (dIntEval (q := q) F.eval) xs) = (0, 0) := by
  have hN : SlotNeg F.eval := by
    intro pre suf u
    have := F.eval_smul_slot pre suf (-1) u
    rw [show abarSmul (-1) u = abarNeg u from rfl] at this
    rw [this]
    simp [prodSmul, smul0_neg_one, smul1_neg_one]
    rfl
  have hL := slotLin_of q F
  rw [bHoch_eq q, bHoch_eq (!q), dIntEval_eq (!q), dIntEval_eq q]
  simp only [prodAdd_eq]
  have hds : d2Rec (fun ws => dsProd A (F.eval ws)) xs = dsProd A (d2Rec F.eval xs) :=
    d2Rec_map (dsHom A) xs F.eval
  rw [d1Rec_sub, d1Rec_add, d1Rec_sgn, Lop_lin2, RO_lin2, d2Rec_sub, d2Rec_sgn, hds]
  have hD := D12 xs F.eval hL hN
  have dadd : ∀ a b : A0 × A1, dsProd A (a + b) = dsProd A a + dsProd A b := map_add (dsHom A)
  match xs with
  | [] =>
    simp only [Lop, rightOuter, d2Rec, d1Rec]
    show dsProd A ((0, 0) + (0, 0) - prodSgn q (0, 0)) - prodSgn (!q) ((0, 0) + (0, 0) - prodSgn q (0, 0))
      + ((0, 0) - prodSgn q (0, 0) + ((0, 0) - prodSgn q (0, 0)) - prodSgn (!q) (dsHom A (0, 0) -
        prodSgn q (0, 0))) = (0, 0)
    have : dsHom A (0, 0) = (0, 0) := dsProd_zero A
    rw [this]
    cases q <;> simp [prodSgn_eq, Prod.mk_zero_zero] <;> exact map_zero (dsHom A)
  | u :: us =>
    obtain ⟨I, w, hI⟩ := exists_snoc (u :: us) (List.cons_ne_nil _ _)
    have hpar : if !(q ^^ listSPar I) then (F.eval I).1 = 0 else (F.eval I).2 = 0 := by
      have := F.eval_parity I
      cases h : (q ^^ listSPar I) <;> simp only [h] at this <;> simpa using this
    have t1 : dsProd A (Lop q F.eval (u :: us)) = prodSgn (q && sPar u) (-(mProd A (dsProd A (abarVal u))
        (F.eval us)) + prodSgn (abarPar u) (mProd A (abarVal u) (dsProd A (F.eval us)))) := by
      rw [Lop_cons, ds_sgn, leibniz _ _ _ (val_hom u)]
    have t2 : d1Rec (Lop q F.eval) (u :: us) = prodSgn (q && !sPar u) (mProd A (dsProd A (abarVal u))
        (F.eval us)) + prodSgn (sPar u) (prodSgn (q && sPar u) (mProd A (abarVal u) (d1Rec F.eval us))) := by
      rw [d1Rec_Lop, sPar_ds, val_ds]
    have t3 : Lop (!q) (fun ws => dsProd A (F.eval ws)) (u :: us) =
        prodSgn (!q && sPar u) (mProd A (abarVal u) (dsProd A (F.eval us))) := rfl
    have t4 : Lop (!q) (d1Rec F.eval) (u :: us) =
        prodSgn (!q && sPar u) (mProd A (abarVal u) (d1Rec F.eval us)) := rfl
    have r1 : dsProd A (rightOuter F.eval (u :: us)) = -(mProd A (dsProd A (F.eval I)) (abarVal w)) +
        prodSgn (!(q ^^ listSPar I)) (mProd A (F.eval I) (dsProd A (abarVal w))) := by
      rw [hI, rightOuter_snoc', leibniz _ _ _ hpar]
    have r2 : d1Rec (rightOuter F.eval) (u :: us) = mProd A (d1Rec F.eval I) (abarVal w) +
        prodSgn (listSPar I) (mProd A (F.eval I) (dsProd A (abarVal w))) := by
      rw [hI, d1Rec_RO]
    have r3 : rightOuter (fun ws => dsProd A (F.eval ws)) (u :: us) =
        mProd A (dsProd A (F.eval I)) (abarVal w) := by rw [hI, rightOuter_snoc']
    have r4 : rightOuter (d1Rec F.eval) (u :: us) = mProd A (d1Rec F.eval I) (abarVal w) := by
      rw [hI, rightOuter_snoc']
    rw [ds_sub, dadd, ds_sgn, t1, t2, t3, t4, r1, r2, r3, r4]
    have hY : d2Rec (d1Rec F.eval) (u :: us) = -(d1Rec (d2Rec F.eval) (u :: us)) := by
      rw [Prod.mk_zero_zero] at hD; exact eq_neg_of_add_eq_zero_right hD
    rw [hY, show abarPar u = !sPar u by cases u <;> rfl]
    generalize mProd A (dsProd A (abarVal u)) (F.eval us) = Z1
    generalize mProd A (abarVal u) (dsProd A (F.eval us)) = Z2
    generalize mProd A (abarVal u) (d1Rec F.eval us) = Z3
    generalize mProd A (dsProd A (F.eval I)) (abarVal w) = Z4
    generalize mProd A (d1Rec F.eval I) (abarVal w) = Z5
    generalize mProd A (F.eval I) (dsProd A (abarVal w)) = Z6
    generalize dsProd A (d2Rec F.eval (u :: us)) = Z7
    generalize d1Rec (d2Rec F.eval) (u :: us) = Z8
    cases q <;> cases sPar u <;> cases listSPar I <;>
      simp [prodSgn_eq, Prod.mk_zero_zero] <;> abel

end AC3

section P1
variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}

theorem Lop_add (q : Bool) (a b : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    Lop q (fun ws => a ws + b ws) xs = Lop q a xs + Lop q b xs := by
  cases xs with
  | nil => show ((0 : A0), (0 : A1)) = (0, 0) + (0, 0); simp
  | cons u us =>
    simp only [Lop]
    cases (q && sPar u) <;> simp [prodSgn_eq, mProd_add_right] <;> abel

theorem RO_add (a b : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    rightOuter (fun ws => a ws + b ws) xs = rightOuter a xs + rightOuter b xs := by
  by_cases h : xs = []
  · subst h; show ((0 : A0), (0 : A1)) = (0, 0) + (0, 0); simp
  · obtain ⟨I, x, rfl⟩ := exists_snoc xs h
    simp only [rightOuter_snoc', mProd_add_left]

theorem slotZero_of (q : Bool) (F : HochCochain A q) : SlotZero F.eval := by
  intro pre suf u hu
  have e : u = abarSmul 0 u := by
    apply abar_ext
    · cases u <;> rfl
    · rw [hu]; cases u with
      | inl x => simp [abarSmul, abarVal, A.smul0_zero]
      | inr y => simp [abarSmul, abarVal, A.smul1_zero]
  rw [e, F.eval_smul_slot]
  simp [prodSmul, A.smul0_zero, A.smul1_zero]

theorem slotNeg_of (q : Bool) (F : HochCochain A q) : SlotNeg F.eval := by
  intro pre suf u
  have := F.eval_smul_slot pre suf (-1) u
  rw [show abarSmul (-1) u = abarNeg u from rfl] at this
  rw [this]
  simp [prodSmul, smul0_neg_one, smul1_neg_one]
  rfl

theorem part1a (q : Bool) (F : HochCochain A q) (xs : List (Abar A)) :
      dIntEval (q := !q) (dIntEval (q := q) F.eval) xs = (0, 0) ∧
      bHochEval (q := !q) (bHochEval (q := q) F.eval) xs = (0, 0) ∧
      prodAdd (dIntEval (q := !q) (bHochEval (q := q) F.eval) xs)
              (bHochEval (q := !q) (dIntEval (q := q) F.eval) xs) = (0, 0) ∧
      totalDiffEval (q := !q) (totalDiffEval (q := q) F.eval) xs = (0, 0) := by
  refine ⟨dInt_sq q F.eval (slotZero_of q F) xs, bHoch_sq q F xs, anticomm q F xs, ?_⟩
  have hdi : ∀ (a b : List (Abar A) → A0 × A1) (ys : List (Abar A)),
      dIntEval (q := !q) (fun ws => a ws + b ws) ys = dIntEval (q := !q) a ys + dIntEval (q := !q) b ys := by
    intro a b ys
    rw [dIntEval_eq, dIntEval_eq, dIntEval_eq]
    simp only
    rw [d1Rec_add, show dsProd A (a ys + b ys) = dsProd A (a ys) + dsProd A (b ys) from
      map_add (dsHom A) (a ys) (b ys)]
    rw [prodSgn_add]; abel
  have hbh : ∀ (a b : List (Abar A) → A0 × A1) (ys : List (Abar A)),
      bHochEval (q := !q) (fun ws => a ws + b ws) ys =
        bHochEval (q := !q) a ys + bHochEval (q := !q) b ys := by
    intro a b ys
    rw [bHoch_eq, bHoch_eq, bHoch_eq]
    simp only
    rw [Lop_add, RO_add, d2Rec_add, prodSgn_add]; abel
  have e : totalDiffEval (q := q) F.eval = fun ws => dIntEval (q := q) F.eval ws +
      bHochEval (q := q) F.eval ws := rfl
  show prodAdd (dIntEval (q := !q) (totalDiffEval (q := q) F.eval) xs)
    (bHochEval (q := !q) (totalDiffEval (q := q) F.eval) xs) = (0, 0)
  rw [e, hdi, hbh, prodAdd_eq, dInt_sq q F.eval (slotZero_of q F) xs, bHoch_sq q F xs]
  have h3 := anticomm q F xs
  rw [prodAdd_eq] at h3
  rw [Prod.mk_zero_zero] at h3 ⊢
  simp only [zero_add, add_zero]; exact h3

end P1
end X222w3D

namespace X222w3D
open OMA.S_mo_143511 Polynomial

section PolyModel
variable {R : Type} [CommRing R]

theorem poly_ext {p q : OMA.S_mo_143511.Poly R} (h : ∀ n, p.coeff n = q.coeff n) : p = q := by
  cases p; cases q; simp only [Poly.mk.injEq]; funext n; exact h n

noncomputable def toPol (p : OMA.S_mo_143511.Poly R) : R[X] :=
  ∑ i ∈ Finset.range (Classical.choose p.fin_supp), C (p.coeff i) * X ^ i

theorem toPol_coeff (p : OMA.S_mo_143511.Poly R) (n : Nat) : (toPol p).coeff n = p.coeff n := by
  unfold toPol
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  have h := Classical.choose_spec p.fin_supp
  split_ifs with hn
  · rfl
  · simp only [Finset.mem_range, not_lt] at hn
    exact (h n hn).symm

theorem toPol_inj {p q : OMA.S_mo_143511.Poly R} (h : toPol p = toPol q) : p = q := by
  apply poly_ext; intro n; rw [← toPol_coeff, ← toPol_coeff, h]

theorem natSum_eq (f : Nat → R) (n : Nat) : natSum f n = ∑ i ∈ Finset.range (n + 1), f i := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem toPol_mul (p q : OMA.S_mo_143511.Poly R) : toPol (polyMul p q) = toPol p * toPol q := by
  ext n
  rw [toPol_coeff, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  show natSum _ n = _
  rw [natSum_eq]
  simp only [toPol_coeff]

theorem toPol_add (p q : OMA.S_mo_143511.Poly R) : toPol (p + q) = toPol p + toPol q := by
  ext n; rw [Polynomial.coeff_add, toPol_coeff, toPol_coeff, toPol_coeff]; rfl

theorem toPol_neg (p : OMA.S_mo_143511.Poly R) : toPol (-p) = -toPol p := by
  ext n; rw [Polynomial.coeff_neg, toPol_coeff, toPol_coeff]; rfl

theorem toPol_zero : toPol (0 : OMA.S_mo_143511.Poly R) = 0 := by
  ext n; rw [Polynomial.coeff_zero, toPol_coeff]; cases n <;> rfl

theorem toPol_sub (p q : OMA.S_mo_143511.Poly R) : toPol (p - q) = toPol p - toPol q := by
  rw [sub_eq_add_neg, toPol_add, toPol_neg, sub_eq_add_neg]

theorem toPol_const (r : R) : toPol (polyConst r) = C r := by
  ext n; rw [toPol_coeff, Polynomial.coeff_C]; cases n <;> rfl

theorem toPol_deriv (p : OMA.S_mo_143511.Poly R) : toPol (polyDeriv p) = derivative (toPol p) := by
  ext n; rw [toPol_coeff, Polynomial.coeff_derivative, toPol_coeff]
  show ((n + 1 : Nat) : R) * p.coeff (n + 1) = _
  push_cast; ring

def polySmul (r : R) (p : OMA.S_mo_143511.Poly R) : OMA.S_mo_143511.Poly R where
  coeff n := r * p.coeff n
  fin_supp := let ⟨N, hN⟩ := p.fin_supp; ⟨N, fun k hk => by rw [hN k hk, mul_zero]⟩

theorem toPol_smul (r : R) (p : OMA.S_mo_143511.Poly R) : toPol (polySmul r p) = C r * toPol p := by
  ext n; rw [toPol_coeff, Polynomial.coeff_C_mul, toPol_coeff]; rfl

theorem coeff0_eq (p : OMA.S_mo_143511.Poly R) : p.coeff 0 = (toPol p).coeff 0 := (toPol_coeff p 0).symm

def polyA1 (R : Type) [CommRing R] : AugSuperDGA R (OMA.S_mo_143511.Poly R) (OMA.S_mo_143511.Poly R) where
  smul0 := polySmul
  smul1 := polySmul
  smul0_zero x := toPol_inj (by rw [toPol_smul, toPol_zero]; simp)
  smul0_one x := toPol_inj (by rw [toPol_smul]; simp)
  smul0_add r x y := toPol_inj (by simp only [toPol_smul, toPol_add]; ring)
  smul0_add_left r s x := toPol_inj (by simp only [toPol_smul, toPol_add, C_add]; ring)
  smul0_mul r s x := toPol_inj (by simp only [toPol_smul, C_mul]; ring)
  smul1_zero x := toPol_inj (by rw [toPol_smul, toPol_zero]; simp)
  smul1_one x := toPol_inj (by rw [toPol_smul]; simp)
  smul1_add r x y := toPol_inj (by simp only [toPol_smul, toPol_add]; ring)
  smul1_add_left r s x := toPol_inj (by simp only [toPol_smul, toPol_add, C_add]; ring)
  smul1_mul r s x := toPol_inj (by simp only [toPol_smul, C_mul]; ring)
  one := polyConst 1
  mul00 := polyMul
  mul01 := polyMul
  mul11 _ _ := 0
  mul00_comm x y := toPol_inj (by simp only [toPol_mul]; ring)
  mul11_anticomm _ _ := neg_zero.symm
  mul00_assoc x y z := toPol_inj (by simp only [toPol_mul]; ring)
  mul001_assoc x y z := toPol_inj (by simp only [toPol_mul]; ring)
  mul011_assoc x y z := toPol_inj (by simp only [toPol_mul, toPol_zero]; ring)
  mul111_assoc x y z := toPol_inj (by simp only [toPol_mul, toPol_zero]; ring)
  one_mul00 x := toPol_inj (by simp only [toPol_mul, toPol_const]; simp)
  one_mul01 x := toPol_inj (by simp only [toPol_mul, toPol_const]; simp)
  mul00_add_left x y z := toPol_inj (by simp only [toPol_mul, toPol_add]; ring)
  mul01_add_left x y z := toPol_inj (by simp only [toPol_mul, toPol_add]; ring)
  mul01_add_right x y z := toPol_inj (by simp only [toPol_mul, toPol_add]; ring)
  mul11_add_left x y z := (add_zero 0).symm
  mul00_smul_left r x y := toPol_inj (by simp only [toPol_mul, toPol_smul]; ring)
  mul01_smul_left r x y := toPol_inj (by simp only [toPol_mul, toPol_smul]; ring)
  mul01_smul_right r x y := toPol_inj (by simp only [toPol_mul, toPol_smul]; ring)
  mul11_smul_left r x y := toPol_inj (by simp only [toPol_smul, toPol_zero]; ring)
  d0 := polyDeriv
  d1 _ := 0
  d0_add x y := toPol_inj (by simp only [toPol_deriv, toPol_add, derivative_add])
  d0_smul r x := toPol_inj (by simp only [toPol_deriv, toPol_smul, derivative_C_mul])
  d1_add x y := (add_zero 0).symm
  d1_smul r y := toPol_inj (by simp only [toPol_smul, toPol_zero]; ring)
  d1_d0 x := rfl
  d0_d1 y := toPol_inj (by simp only [toPol_deriv, toPol_zero, derivative_zero])
  d0_mul00 x y := toPol_inj (by simp only [toPol_deriv, toPol_mul, toPol_add, derivative_mul]; ring)
  d1_mul01 x y := toPol_inj (by simp only [toPol_mul, toPol_add, toPol_zero]; ring)
  d0_mul11 x y := toPol_inj (by simp [toPol_mul, toPol_sub, toPol_deriv, toPol_zero])
  eps p := p.coeff 0
  eps_one := rfl
  eps_add x y := rfl
  eps_smul r x := rfl
  eps_mul x y := by
    show (polyMul x y).coeff 0 = _
    rw [coeff0_eq, coeff0_eq x, coeff0_eq y, toPol_mul, Polynomial.mul_coeff_zero]
  eps_mul11 x y := rfl
  eps_d1 y := rfl

theorem pA_d1 (w : OMA.S_mo_143511.Poly R) : (polyA1 R).d1 w = 0 := by rfl
theorem pA_d0 (w : OMA.S_mo_143511.Poly R) : (polyA1 R).d0 w = polyDeriv w := by rfl
theorem pA_eps (w : OMA.S_mo_143511.Poly R) : (polyA1 R).eps w = w.coeff 0 := by rfl
theorem pA_one : (polyA1 R).one = polyConst 1 := by rfl
theorem pA_smul0 (r : R) (w : OMA.S_mo_143511.Poly R) : (polyA1 R).smul0 r w = polySmul r w := by rfl
theorem pA_smul1 (r : R) (w : OMA.S_mo_143511.Poly R) : (polyA1 R).smul1 r w = polySmul r w := by rfl

theorem polyA1_isDeRham : IsDeRhamA1 (polyA1 R) :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, pA_d1⟩

variable (invNat : Nat → R)

def polyInt (w : OMA.S_mo_143511.Poly R) : OMA.S_mo_143511.Poly R where
  coeff
    | 0 => 0
    | n + 1 => invNat n * w.coeff n
  fin_supp := let ⟨N, hN⟩ := w.fin_supp; ⟨N + 1, fun k hk => by
    cases k with
    | zero => rfl
    | succ k => show invNat k * w.coeff k = 0; rw [hN k (by omega), mul_zero]⟩

variable {invNat}

theorem deriv_int (hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1) (w : OMA.S_mo_143511.Poly R) :
    polyDeriv (polyInt invNat w) = w := by
  apply poly_ext; intro n
  show ((n + 1 : Nat) : R) * (invNat n * w.coeff n) = w.coeff n
  rw [← mul_assoc, hinv, one_mul]

theorem int_deriv (hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1) (f : OMA.S_mo_143511.Poly R)
    (h0 : f.coeff 0 = 0) : polyInt invNat (polyDeriv f) = f := by
  apply poly_ext; intro n
  cases n with
  | zero => exact h0.symm
  | succ n =>
    show invNat n * (((n + 1 : Nat) : R) * f.coeff (n + 1)) = f.coeff (n + 1)
    rw [← mul_assoc, mul_comm (invNat n), hinv, one_mul]

theorem int_add (w v : OMA.S_mo_143511.Poly R) : polyInt invNat (w + v) = polyInt invNat w + polyInt invNat v := by
  apply poly_ext; intro n
  cases n with
  | zero => show (0 : R) = 0 + 0; rw [add_zero]
  | succ n => show invNat n * (w.coeff n + v.coeff n) = invNat n * w.coeff n + invNat n * v.coeff n
              rw [mul_add]

theorem int_smul (r : R) (w : OMA.S_mo_143511.Poly R) : polyInt invNat (polySmul r w) = polySmul r (polyInt invNat w) := by
  apply poly_ext; intro n
  cases n with
  | zero => show (0 : R) = r * 0; rw [mul_zero]
  | succ n => show invNat n * (r * w.coeff n) = r * (invNat n * w.coeff n); ring

theorem int_coeff0 (w : OMA.S_mo_143511.Poly R) : (polyInt invNat w).coeff 0 = 0 := rfl

theorem poincare0 (hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1) (f : OMA.S_mo_143511.Poly R) :
    (polyA1 R).d0 f = 0 ↔ f = (polyA1 R).smul0 ((polyA1 R).eps f) (polyA1 R).one := by
  rw [pA_d0, pA_smul0, pA_eps, pA_one]
  constructor
  · intro h
    apply poly_ext; intro n
    cases n with
    | zero => show f.coeff 0 = f.coeff 0 * 1; rw [mul_one]
    | succ n =>
      show f.coeff (n + 1) = f.coeff 0 * 0
      have h1 : ((n + 1 : Nat) : R) * f.coeff (n + 1) = 0 := by
        have := congrArg (fun p : OMA.S_mo_143511.Poly R => p.coeff n) h
        rw [show (0 : OMA.S_mo_143511.Poly R).coeff n = 0 by cases n <;> rfl] at this
        exact this.trans rfl |>.symm.symm
      rw [mul_zero]
      calc f.coeff (n + 1) = (((n + 1 : Nat) : R) * invNat n) * f.coeff (n + 1) := by rw [hinv, one_mul]
        _ = invNat n * (((n + 1 : Nat) : R) * f.coeff (n + 1)) := by ring
        _ = 0 := by rw [h1, mul_zero]
  · intro h
    rw [h]
    apply toPol_inj
    rw [toPol_deriv, toPol_smul, toPol_const, toPol_zero]; simp

end PolyModel
end X222w3D

namespace X222w3D
open OMA.S_mo_143511

section Lin
variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}

theorem smul0_zero_right (r : R) : A.smul0 r 0 = 0 := by
  have h := A.smul0_add r 0 0; rw [add_zero] at h; exact (left_eq_add.mp h)
theorem smul1_zero_right (r : R) : A.smul1 r 0 = 0 := by
  have h := A.smul1_add r 0 0; rw [add_zero] at h; exact (left_eq_add.mp h)

def s0Hom (A : AugSuperDGA R A0 A1) (r : R) : A0 →+ A0 := ⟨⟨A.smul0 r, smul0_zero_right r⟩, A.smul0_add r⟩
def s1Hom (A : AugSuperDGA R A0 A1) (r : R) : A1 →+ A1 := ⟨⟨A.smul1 r, smul1_zero_right r⟩, A.smul1_add r⟩

theorem smul0_neg (r : R) (x : A0) : A.smul0 r (-x) = -(A.smul0 r x) := map_neg (s0Hom A r) x
theorem smul1_neg (r : R) (x : A1) : A.smul1 r (-x) = -(A.smul1 r x) := map_neg (s1Hom A r) x
theorem smul0_sub (r : R) (x y : A0) : A.smul0 r (x - y) = A.smul0 r x - A.smul0 r y :=
  map_sub (s0Hom A r) x y
theorem smul1_sub (r : R) (x y : A1) : A.smul1 r (x - y) = A.smul1 r x - A.smul1 r y :=
  map_sub (s1Hom A r) x y

def psHom (A : AugSuperDGA R A0 A1) (r : R) : (A0 × A1) →+ (A0 × A1) where
  toFun := prodSmul A r
  map_zero' := by simp [prodSmul, smul0_zero_right, smul1_zero_right]
  map_add' x y := by simp [prodSmul, A.smul0_add, A.smul1_add]

theorem ps_add (r : R) (x y : A0 × A1) : prodSmul A r (x + y) = prodSmul A r x + prodSmul A r y :=
  map_add (psHom A r) x y
theorem ps_zero (r : R) : prodSmul A r (0 : A0 × A1) = 0 := map_zero (psHom A r)
theorem ps_zz (r : R) : prodSmul A r ((0 : A0), (0 : A1)) = (0, 0) := map_zero (psHom A r)
theorem ps_sub (r : R) (x y : A0 × A1) : prodSmul A r (x - y) = prodSmul A r x - prodSmul A r y :=
  map_sub (psHom A r) x y
theorem ps_sgn (r : R) (b : Bool) (x : A0 × A1) : prodSmul A r (prodSgn b x) = prodSgn b (prodSmul A r x) :=
  prodSgn_map (psHom A r) b x
theorem ps_one (x : A0 × A1) : prodSmul A 1 x = x := by simp [prodSmul, A.smul0_one, A.smul1_one]
theorem ps_zero_left (x : A0 × A1) : prodSmul A 0 x = 0 := by
  simp [prodSmul, A.smul0_zero, A.smul1_zero]

theorem mProd_ps_left (r : R) (x y : A0 × A1) : mProd A (prodSmul A r x) y = prodSmul A r (mProd A x y) := by
  simp only [mProd, prodSmul, A.mul00_smul_left, A.mul11_smul_left, A.mul01_smul_left,
    A.mul01_smul_right, smul0_sub, smul1_sub]

theorem mProd_ps_right (r : R) (x y : A0 × A1) : mProd A x (prodSmul A r y) = prodSmul A r (mProd A x y) := by
  simp only [mProd, prodSmul, A.mul01_smul_left, A.mul01_smul_right, smul0_sub, smul1_sub]
  have e1 : A.mul00 x.1 (A.smul0 r y.1) = A.smul0 r (A.mul00 x.1 y.1) := by
    rw [A.mul00_comm, A.mul00_smul_left, A.mul00_comm]
  have e2 : A.mul11 x.2 (A.smul1 r y.2) = A.smul0 r (A.mul11 x.2 y.2) := by
    rw [A.mul11_anticomm, A.mul11_smul_left, ← smul0_neg, ← A.mul11_anticomm]
  rw [e1, e2]

theorem ds_ps (r : R) (x : A0 × A1) : dsProd A (prodSmul A r x) = prodSmul A r (dsProd A x) := by
  simp only [dsProd, prodSmul, A.d0_smul, A.d1_smul, smul0_neg, smul1_neg]

def SlotLC (G : List (Abar A) → A0 × A1) : Prop :=
  ∀ (pre suf : List (Abar A)) (a b c : Abar A) (r s : R), abarPar a = abarPar b → abarPar a = abarPar c →
    abarVal a = prodSmul A r (abarVal b) + prodSmul A s (abarVal c) →
    G (pre ++ a :: suf) = prodSmul A r (G (pre ++ b :: suf)) + prodSmul A s (G (pre ++ c :: suf))

theorem SlotLC_cons {G : List (Abar A) → A0 × A1} (h : SlotLC G) (u : Abar A) :
    SlotLC (fun ws => G (u :: ws)) := by
  intro pre suf a b c r s h1 h2 h3
  have := h (u :: pre) suf a b c r s h1 h2 h3
  simpa using this

theorem SlotLC_head {G : List (Abar A) → A0 × A1} (h : SlotLC G) (suf : List (Abar A)) (a b c : Abar A) (r s : R)
    (h1 : abarPar a = abarPar b) (h2 : abarPar a = abarPar c)
    (h3 : abarVal a = prodSmul A r (abarVal b) + prodSmul A s (abarVal c)) :
    G (a :: suf) = prodSmul A r (G (b :: suf)) + prodSmul A s (G (c :: suf)) := by
  have := h [] suf a b c r s h1 h2 h3; simpa using this

theorem lc_add (r s : R) (x y z x' y' z' : A0 × A1)
    (h : x = prodSmul A r y + prodSmul A s z) (h' : x' = prodSmul A r y' + prodSmul A s z') :
    x + x' = prodSmul A r (y + y') + prodSmul A s (z + z') := by
  rw [h, h', ps_add, ps_add]; abel

theorem lc_sub (r s : R) (x y z x' y' z' : A0 × A1)
    (h : x = prodSmul A r y + prodSmul A s z) (h' : x' = prodSmul A r y' + prodSmul A s z') :
    x - x' = prodSmul A r (y - y') + prodSmul A s (z - z') := by
  rw [h, h', ps_sub, ps_sub]; abel

theorem lc_sgn (r s : R) (b : Bool) (x y z : A0 × A1)
    (h : x = prodSmul A r y + prodSmul A s z) :
    prodSgn b x = prodSmul A r (prodSgn b y) + prodSmul A s (prodSgn b z) := by
  rw [h, prodSgn_add, ps_sgn, ps_sgn]

theorem SlotLC_add {G H : List (Abar A) → A0 × A1} (hG : SlotLC G) (hH : SlotLC H) :
    SlotLC (fun ws => G ws + H ws) := by
  intro pre suf a b c r s h1 h2 h3
  exact lc_add r s _ _ _ _ _ _ (hG pre suf a b c r s h1 h2 h3) (hH pre suf a b c r s h1 h2 h3)

theorem SlotLC_sub {G H : List (Abar A) → A0 × A1} (hG : SlotLC G) (hH : SlotLC H) :
    SlotLC (fun ws => G ws - H ws) := by
  intro pre suf a b c r s h1 h2 h3
  exact lc_sub r s _ _ _ _ _ _ (hG pre suf a b c r s h1 h2 h3) (hH pre suf a b c r s h1 h2 h3)

theorem SlotLC_sgn {G : List (Abar A) → A0 × A1} (b0 : Bool) (hG : SlotLC G) :
    SlotLC (fun ws => prodSgn b0 (G ws)) := by
  intro pre suf a b c r s h1 h2 h3
  exact lc_sgn r s b0 _ _ _ (hG pre suf a b c r s h1 h2 h3)

theorem SlotLC_ite {G H : List (Abar A) → A0 × A1} (n : Nat) (hG : SlotLC G) (hH : SlotLC H) :
    SlotLC (fun ws => if ws.length = n then G ws else H ws) := by
  intro pre suf a b c r s h1 h2 h3
  simp only [List.length_append, List.length_cons]
  split_ifs
  · exact hG pre suf a b c r s h1 h2 h3
  · exact hH pre suf a b c r s h1 h2 h3

theorem sPar_eq_of (a b : Abar A) (h : abarPar a = abarPar b) : sPar a = sPar b := by
  simp only [sPar, h]

theorem SlotLC_Lop (q : Bool) {G : List (Abar A) → A0 × A1} (hG : SlotLC G) : SlotLC (Lop q G) := by
  intro pre suf a b c r s h1 h2 h3
  cases pre with
  | nil =>
    simp only [List.nil_append, Lop]
    rw [← sPar_eq_of a b h1, ← sPar_eq_of a c h2, h3, mProd_add_left, mProd_ps_left, mProd_ps_left,
      prodSgn_add, ps_sgn, ps_sgn]
  | cons p pre =>
    simp only [List.cons_append, Lop]
    rw [hG pre suf a b c r s h1 h2 h3, mProd_add_right, mProd_ps_right, mProd_ps_right,
      prodSgn_add, ps_sgn, ps_sgn]

theorem SlotLC_RO {G : List (Abar A) → A0 × A1} (hG : SlotLC G) : SlotLC (rightOuter G) := by
  intro pre suf a b c r s h1 h2 h3
  by_cases hs : suf = []
  · subst hs
    rw [rightOuter_snoc', rightOuter_snoc', rightOuter_snoc', h3, mProd_add_right, mProd_ps_right,
      mProd_ps_right]
  · obtain ⟨S, w, rfl⟩ := exists_snoc suf hs
    have e : ∀ x : Abar A, pre ++ x :: (S ++ [w]) = (pre ++ x :: S) ++ [w] := by intro x; simp
    rw [e, e, e, rightOuter_snoc', rightOuter_snoc', rightOuter_snoc', hG pre S a b c r s h1 h2 h3,
      mProd_add_left, mProd_ps_left, mProd_ps_left]

theorem d2Rec_two (G : List (Abar A) → A0 × A1) (u v : Abar A) (ws : List (Abar A)) :
    d2Rec G (u :: v :: ws) = G (mBar u v :: ws) + prodSgn (sPar u) (d2Rec (fun xs => G (u :: xs)) (v :: ws)) :=
  rfl

theorem d2Rec_ps (r : R) (xs : List (Abar A)) (G : List (Abar A) → A0 × A1) :
    d2Rec (fun ws => prodSmul A r (G ws)) xs = prodSmul A r (d2Rec G xs) :=
  d2Rec_map (psHom A r) xs G

theorem SlotLC_d2 : ∀ (pre : List (Abar A)) (G : List (Abar A) → A0 × A1), SlotLC G →
    ∀ (suf : List (Abar A)) (a b c : Abar A) (r s : R), abarPar a = abarPar b → abarPar a = abarPar c →
    abarVal a = prodSmul A r (abarVal b) + prodSmul A s (abarVal c) →
    d2Rec G (pre ++ a :: suf) = prodSmul A r (d2Rec G (pre ++ b :: suf)) +
      prodSmul A s (d2Rec G (pre ++ c :: suf)) := by
  intro pre
  induction pre with
  | nil =>
    intro G hG suf a b c r s h1 h2 h3
    simp only [List.nil_append]
    cases suf with
    | nil =>
      show ((0 : A0), (0 : A1)) = prodSmul A r (0, 0) + prodSmul A s (0, 0)
      rw [ps_zz, ps_zz]; simp
    | cons v ws =>
      rw [d2Rec_two, d2Rec_two, d2Rec_two]
      have m1 : G (mBar a v :: ws) = prodSmul A r (G (mBar b v :: ws)) + prodSmul A s (G (mBar c v :: ws)) := by
        apply SlotLC_head hG
        · rw [par_m, par_m, h1]
        · rw [par_m, par_m, h2]
        · rw [val_m, val_m, val_m, h3, mProd_add_left, mProd_ps_left, mProd_ps_left]
      have fe : (fun xs => G (a :: xs)) = fun xs => prodSmul A r (G (b :: xs)) + prodSmul A s (G (c :: xs)) := by
        funext xs; exact SlotLC_head hG xs a b c r s h1 h2 h3
      rw [fe, d2Rec_add, d2Rec_ps, d2Rec_ps, m1, ← sPar_eq_of a b h1, ← sPar_eq_of a c h2,
        prodSgn_add, ps_add, ps_add, ps_sgn, ps_sgn]
      abel
  | cons p pre ih =>
    intro G hG suf a b c r s h1 h2 h3
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons_append]
      rw [d2Rec_two, d2Rec_two, d2Rec_two]
      have m1 : G (mBar p a :: suf) = prodSmul A r (G (mBar p b :: suf)) + prodSmul A s (G (mBar p c :: suf)) := by
        apply SlotLC_head hG
        · rw [par_m, par_m, h1]
        · rw [par_m, par_m, h2]
        · rw [val_m, val_m, val_m, h3, mProd_add_right, mProd_ps_right, mProd_ps_right]
      have i := ih (fun xs => G (p :: xs)) (SlotLC_cons hG p) suf a b c r s h1 h2 h3
      simp only [List.nil_append] at i
      rw [m1, i, prodSgn_add, ps_add, ps_add, ps_sgn, ps_sgn]
      abel
    | cons p' pre' =>
      simp only [List.cons_append]
      rw [d2Rec_two, d2Rec_two, d2Rec_two]
      have m1 := hG (mBar p p' :: pre') suf a b c r s h1 h2 h3
      simp only [List.cons_append] at m1
      have i := ih (fun xs => G (p :: xs)) (SlotLC_cons hG p) suf a b c r s h1 h2 h3
      simp only [List.cons_append] at i
      rw [m1, i, prodSgn_add, ps_add, ps_add, ps_sgn, ps_sgn]
      abel

theorem SlotLC_d2Rec {G : List (Abar A) → A0 × A1} (hG : SlotLC G) : SlotLC (d2Rec G) := by
  intro pre suf a b c r s h1 h2 h3
  exact SlotLC_d2 pre G hG suf a b c r s h1 h2 h3

theorem SlotLC_bHoch (q : Bool) {G : List (Abar A) → A0 × A1} (hG : SlotLC G) :
    SlotLC (bHochEval (q := q) G) := by
  rw [bHoch_eq]
  exact SlotLC_sub (SlotLC_add (SlotLC_Lop q hG) (SlotLC_RO hG)) (SlotLC_sgn q (SlotLC_d2Rec hG))

/-! parity -/

def Hm (p : Bool) (x : A0 × A1) : Prop := if p then x.1 = 0 else x.2 = 0

theorem Hm_zero (p : Bool) : Hm p ((0 : A0), (0 : A1)) := by cases p <;> simp [Hm]
theorem Hm_add {p : Bool} {x y : A0 × A1} (hx : Hm p x) (hy : Hm p y) : Hm p (x + y) := by
  cases p <;> simp_all [Hm]
theorem Hm_sub {p : Bool} {x y : A0 × A1} (hx : Hm p x) (hy : Hm p y) : Hm p (x - y) := by
  cases p <;> simp_all [Hm]
theorem Hm_sgn {p : Bool} (b : Bool) {x : A0 × A1} (hx : Hm p x) : Hm p (prodSgn b x) := by
  cases p <;> cases b <;> simp_all [Hm, prodSgn_eq]
theorem Hm_mProd {p r : Bool} {x y : A0 × A1} (hx : Hm p x) (hy : Hm r y) : Hm (p ^^ r) (mProd A x y) := by
  obtain ⟨x0, x1⟩ := x; obtain ⟨y0, y1⟩ := y
  cases p <;> cases r <;> simp only [Hm] at hx hy <;> simp only [Hm, mProd, Bool.xor_false, Bool.xor_true,
    Bool.not_false, Bool.not_true] <;> simp at hx hy <;> subst hx hy <;>
    simp [mul00_zero_left, mul00_zero_right, mul01_zero_left, mul01_zero_right, mul11_zero_left,
      mul11_zero_right]
theorem Hm_val (u : Abar A) : Hm (abarPar u) (abarVal u) := val_hom u
theorem Hm_congr {p p' : Bool} {x : A0 × A1} (h : Hm p x) (e : p = p') : Hm p' x := e ▸ h

def ParP (q : Bool) (G : List (Abar A) → A0 × A1) : Prop := ∀ xs, Hm (!(q ^^ listSPar xs)) (G xs)

theorem ParP_of (q : Bool) (F : HochCochain A q) : ParP q F.eval := by
  intro xs
  have := F.eval_parity xs
  cases h : (q ^^ listSPar xs) <;> simp only [h] at this <;> simp_all [Hm]

theorem listSPar_append (I J : List (Abar A)) : listSPar (I ++ J) = (listSPar I ^^ listSPar J) := by
  induction I with
  | nil => simp [listSPar]
  | cons u us ih => rw [List.cons_append, listSPar_cons, listSPar_cons, ih, Bool.xor_assoc]

theorem ParP_sub {q : Bool} {G H : List (Abar A) → A0 × A1} (hG : ParP q G) (hH : ParP q H) :
    ParP q (fun ws => G ws - H ws) := fun xs => Hm_sub (hG xs) (hH xs)

theorem ParP_ite {q : Bool} {G H : List (Abar A) → A0 × A1} (n : Nat) (hG : ParP q G) (hH : ParP q H) :
    ParP q (fun ws => if ws.length = n then G ws else H ws) := by
  intro xs; simp only; split_ifs
  · exact hG xs
  · exact hH xs

theorem ParP_Lop (q : Bool) {G : List (Abar A) → A0 × A1} (hG : ParP q G) :
    ∀ xs, Hm (q ^^ listSPar xs) (Lop q G xs) := by
  intro xs
  cases xs with
  | nil => exact Hm_zero _
  | cons u us =>
    apply Hm_sgn
    apply Hm_congr (Hm_mProd (Hm_val u) (hG us))
    rw [listSPar_cons, sPar_eq]
    cases q <;> cases abarPar u <;> cases listSPar us <;> rfl

theorem ParP_RO (q : Bool) {G : List (Abar A) → A0 × A1} (hG : ParP q G) :
    ∀ xs, Hm (q ^^ listSPar xs) (rightOuter G xs) := by
  intro xs
  by_cases h : xs = []
  · subst h; exact Hm_zero _
  · obtain ⟨I, w, rfl⟩ := exists_snoc xs h
    rw [rightOuter_snoc']
    apply Hm_congr (Hm_mProd (hG I) (Hm_val w))
    rw [listSPar_append, listSPar_cons, sPar_eq]
    simp only [listSPar]
    cases q <;> cases abarPar w <;> cases listSPar I <;> rfl

theorem ParP_d2 : ∀ (xs : List (Abar A)) (q : Bool) (G : List (Abar A) → A0 × A1), ParP q G →
    Hm (q ^^ listSPar xs) (d2Rec G xs) := by
  intro xs
  induction xs with
  | nil => intro q G _; exact Hm_zero _
  | cons u us ih =>
    intro q G hG
    cases us with
    | nil => exact Hm_zero _
    | cons v ws =>
      rw [d2Rec_two]
      apply Hm_add
      · apply Hm_congr (hG (mBar u v :: ws))
        rw [listSPar_cons, listSPar_cons, listSPar_cons, sPar_m]
        cases q <;> cases sPar u <;> cases sPar v <;> cases listSPar ws <;> rfl
      · apply Hm_sgn
        have hG' : ParP (q ^^ sPar u) (fun ys => G (u :: ys)) := by
          intro ys; apply Hm_congr (hG (u :: ys)); rw [listSPar_cons, Bool.xor_assoc]
        apply Hm_congr (ih _ _ hG')
        rw [listSPar_cons (u := u), Bool.xor_assoc]

theorem ParP_bHoch (q : Bool) {G : List (Abar A) → A0 × A1} (hG : ParP q G) :
    ParP (!q) (bHochEval (q := q) G) := by
  rw [bHoch_eq]
  intro xs
  have e : (!(!q ^^ listSPar xs)) = (q ^^ listSPar xs) := by cases q <;> cases listSPar xs <;> rfl
  rw [e]
  exact Hm_sub (Hm_add (ParP_Lop q hG xs) (ParP_RO q hG xs)) (Hm_sgn _ (ParP_d2 xs q G hG))

/-! building cochains -/

theorem par_smul (r : R) (u : Abar A) : abarPar (abarSmul r u) = abarPar u := by cases u <;> rfl
theorem val_smul (r : R) (u : Abar A) : abarVal (abarSmul r u) = prodSmul A r (abarVal u) := by
  cases u <;> simp [abarSmul, abarVal, prodSmul, smul0_zero_right, smul1_zero_right]

def mkHC (q : Bool) (G : List (Abar A) → A0 × A1) (hL : SlotLC G) (hP : ParP q G) : HochCochain A q where
  eval := G
  eval_parity xs := by
    have := hP xs
    cases h : (q ^^ listSPar xs) <;> simp only [h] at this <;> simp_all [Hm]
  eval_add_slot pre suf u v h := by
    have := hL pre suf (abarAdd u v h) u v 1 1 (abarAdd_par u v h) ((abarAdd_par u v h).trans h)
      (by rw [abarAdd_val, ps_one, ps_one])
    rw [this, ps_one, ps_one]; rfl
  eval_smul_slot pre suf r u := by
    have := hL pre suf (abarSmul r u) u u r 0 (par_smul r u) (par_smul r u)
      (by rw [val_smul, ps_zero_left, add_zero])
    rw [this, ps_zero_left, add_zero]

theorem SlotLC_of (q : Bool) (F : HochCochain A q) : SlotLC F.eval := by
  intro pre suf a b c r s h1 h2 h3
  have e : a = abarAdd (abarSmul r b) (abarSmul s c) (by rw [par_smul, par_smul, ← h1, h2]) := by
    apply abar_ext
    · rw [abarAdd_par, par_smul, h1]
    · rw [abarAdd_val, val_smul, val_smul, h3]
  rw [e, F.eval_add_slot, F.eval_smul_slot, F.eval_smul_slot]; rfl

end Lin
end X222w3D

namespace X222w3D
open OMA.S_mo_143511

section Contr
variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}

def Agree (k : Nat) (G H : List (Abar A) → A0 × A1) : Prop :=
  ∀ ys : List (Abar A), ys.length = k → G ys = H ys

theorem d1Rec_loc : ∀ (xs : List (Abar A)) (G H : List (Abar A) → A0 × A1),
    Agree xs.length G H → d1Rec G xs = d1Rec H xs := by
  intro xs
  induction xs with
  | nil => intro G H _; rfl
  | cons u us ih =>
    intro G H h
    show prodAdd (G (dsBar u :: us)) (prodSgn (sPar u) (d1Rec (fun ws => G (u :: ws)) us)) =
      prodAdd (H (dsBar u :: us)) (prodSgn (sPar u) (d1Rec (fun ws => H (u :: ws)) us))
    rw [h (dsBar u :: us) (by simp),
      ih (fun ws => G (u :: ws)) (fun ws => H (u :: ws)) (fun ys hy => h (u :: ys) (by simp [hy]))]

theorem d2Rec_loc : ∀ (xs : List (Abar A)) (G H : List (Abar A) → A0 × A1),
    Agree (xs.length - 1) G H → d2Rec G xs = d2Rec H xs := by
  intro xs
  induction xs with
  | nil => intro G H _; rfl
  | cons u us ih =>
    intro G H h
    cases us with
    | nil => rfl
    | cons v ws =>
      rw [d2Rec_two, d2Rec_two, h (mBar u v :: ws) (by simp),
        ih (fun ys => G (u :: ys)) (fun ys => H (u :: ys)) (fun ys hy => h (u :: ys) (by simp at hy ⊢; omega))]

theorem RO_loc (xs : List (Abar A)) (G H : List (Abar A) → A0 × A1)
    (h : Agree (xs.length - 1) G H) : rightOuter G xs = rightOuter H xs := by
  by_cases hx : xs = []
  · subst hx; rfl
  · obtain ⟨I, w, rfl⟩ := exists_snoc xs hx
    rw [rightOuter_snoc', rightOuter_snoc', h I (by simp)]

theorem Lop_loc (q : Bool) (xs : List (Abar A)) (G H : List (Abar A) → A0 × A1)
    (h : Agree (xs.length - 1) G H) : Lop q G xs = Lop q H xs := by
  cases xs with
  | nil => rfl
  | cons u us => simp only [Lop]; rw [h us (by simp)]

theorem bHoch_loc (q : Bool) (xs : List (Abar A)) (G H : List (Abar A) → A0 × A1)
    (h : Agree (xs.length - 1) G H) : bHochEval (q := q) G xs = bHochEval (q := q) H xs := by
  rw [bHoch_eq, bHoch_eq]
  simp only
  rw [Lop_loc q xs G H h, RO_loc xs G H h, d2Rec_loc xs G H h]

theorem dInt_loc (q : Bool) (xs : List (Abar A)) (G H : List (Abar A) → A0 × A1)
    (h : Agree xs.length G H) : dIntEval (q := q) G xs = dIntEval (q := q) H xs := by
  rw [dIntEval_eq, dIntEval_eq]
  simp only
  rw [h xs rfl, d1Rec_loc xs G H h]

theorem prodSgn_sub (b : Bool) (x y : A0 × A1) : prodSgn b (x - y) = prodSgn b x - prodSgn b y := by
  rw [← sgnHom_apply, ← sgnHom_apply, ← sgnHom_apply, map_sub]

theorem dInt_sub (q : Bool) (a b : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    dIntEval (q := q) (fun ws => a ws - b ws) xs = dIntEval (q := q) a xs - dIntEval (q := q) b xs := by
  rw [dIntEval_eq, dIntEval_eq, dIntEval_eq]
  simp only
  rw [d1Rec_sub, ds_sub, prodSgn_sub]; abel

theorem Lop_sub (q : Bool) (a c : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    Lop q (fun ws => a ws - c ws) xs = Lop q a xs - Lop q c xs :=
  Lop_lin2 q false a c xs

theorem RO_sub (a c : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    rightOuter (fun ws => a ws - c ws) xs = rightOuter a xs - rightOuter c xs :=
  RO_lin2 false a c xs

theorem bHoch_sub (q : Bool) (a b : List (Abar A) → A0 × A1) (xs : List (Abar A)) :
    bHochEval (q := q) (fun ws => a ws - b ws) xs = bHochEval (q := q) a xs - bHochEval (q := q) b xs := by
  rw [bHoch_eq, bHoch_eq, bHoch_eq]
  simp only
  rw [Lop_sub, RO_sub, d2Rec_sub, prodSgn_sub]; abel

structure HData (A : AugSuperDGA R A0 A1) where
  h : Abar A → Abar A
  Hv : (A0 × A1) →+ (A0 × A1)
  hpar : ∀ u, abarPar (h u) = !abarPar u
  hval : ∀ u, abarVal (h u) = Hv (abarVal u)
  hHv : ∀ (r : R) (x : A0 × A1), Hv (prodSmul A r x) = prodSmul A r (Hv x)
  hdh : ∀ u, abarVal u = abarVal (h (dsBar u)) + abarVal (dsBar (h u))

def Kop (D : HData A) (q : Bool) (E : List (Abar A) → A0 × A1) : List (Abar A) → A0 × A1
  | [] => (0, 0)
  | u :: us => prodSgn q (E (D.h u :: us))

theorem SlotLC_Kop (D : HData A) (q : Bool) {E : List (Abar A) → A0 × A1} (hE : SlotLC E) :
    SlotLC (Kop D q E) := by
  intro pre suf a b c r s h1 h2 h3
  cases pre with
  | nil =>
    simp only [List.nil_append, Kop]
    apply lc_sgn
    apply SlotLC_head hE
    · rw [D.hpar, D.hpar, h1]
    · rw [D.hpar, D.hpar, h2]
    · rw [D.hval, D.hval, D.hval, h3, map_add, D.hHv, D.hHv]
  | cons p pre =>
    simp only [List.cons_append, Kop]
    apply lc_sgn
    have := hE (D.h p :: pre) suf a b c r s h1 h2 h3
    simpa using this

theorem ParP_Kop (D : HData A) (q : Bool) {E : List (Abar A) → A0 × A1} (hE : ParP q E) :
    ParP (!q) (Kop D q E) := by
  intro xs
  cases xs with
  | nil => exact Hm_zero _
  | cons u us =>
    apply Hm_sgn
    apply Hm_congr (hE (D.h u :: us))
    rw [listSPar_cons, listSPar_cons, sPar_eq, sPar_eq, D.hpar]
    cases q <;> cases abarPar u <;> cases listSPar us <;> rfl

theorem contr_lemma (D : HData A) (q : Bool) (E : List (Abar A) → A0 × A1) (hE : SlotLC E)
    (u : Abar A) (us : List (Abar A)) :
    dIntEval (q := !q) (Kop D q E) (u :: us) + Kop D (!q) (dIntEval (q := q) E) (u :: us) = E (u :: us) := by
  have hsplit : E (u :: us) = E (D.h (dsBar u) :: us) + E (dsBar (D.h u) :: us) := by
    have := SlotLC_head hE us u (D.h (dsBar u)) (dsBar (D.h u)) 1 1
      (by rw [D.hpar, par_ds, Bool.not_not]) (by rw [par_ds, D.hpar, Bool.not_not])
      (by rw [ps_one, ps_one]; exact D.hdh u)
    rwa [ps_one, ps_one] at this
  have e1 : d1Rec (Kop D q E) (u :: us) = prodAdd (prodSgn q (E (D.h (dsBar u) :: us)))
      (prodSgn (sPar u) (prodSgn q (d1Rec (fun ws => E (D.h u :: ws)) us))) := by
    rw [← d1Rec_sgn]; rfl
  have e2 : d1Rec E (D.h u :: us) = prodAdd (E (dsBar (D.h u) :: us))
      (prodSgn (sPar (D.h u)) (d1Rec (fun ws => E (D.h u :: ws)) us)) := rfl
  have e3 : Kop D q E (u :: us) = prodSgn q (E (D.h u :: us)) := rfl
  have hs : sPar (D.h u) = !sPar u := by rw [sPar_eq, sPar_eq, D.hpar]
  show dsProd A (Kop D q E (u :: us)) - prodSgn (!q) (d1Rec (Kop D q E) (u :: us)) +
      prodSgn (!q) (dsProd A (E (D.h u :: us)) - prodSgn q (d1Rec E (D.h u :: us))) = E (u :: us)
  rw [e1, e2, e3, hsplit, hs, ds_sgn]
  simp only [prodAdd_eq]
  cases q <;> cases sPar u <;> simp only [prodSgn_false, prodSgn_true, Bool.not_true, Bool.not_false] <;> abel

variable (D : HData A) (q : Bool) (F : HochCochain A q) (g0 : A0 × A1)

def Gt : Nat → List (Abar A) → A0 × A1
  | 0 => conc g0
  | n + 1 => fun xs => if xs.length = n + 1 then
      Kop D q (fun ys => F.eval ys - bHochEval (q := !q) (Gt n) ys) xs else Gt n xs

theorem conc_slotLC (x : A0 × A1) : SlotLC (conc (A := A) x) := by
  intro pre suf a b c r s _ _ _
  cases pre <;> (show ((0 : A0), (0 : A1)) = prodSmul A r (0, 0) + prodSmul A s (0, 0); rw [ps_zz, ps_zz]; simp)

theorem Gt_props (hg0 : Hm (!(!q ^^ listSPar ([] : List (Abar A)))) g0) :
    ∀ n, SlotLC (Gt D q F g0 n) ∧ ParP (!q) (Gt D q F g0 n) := by
  intro n
  induction n with
  | zero =>
    refine ⟨conc_slotLC g0, ?_⟩
    intro xs
    cases xs with
    | nil => exact hg0
    | cons u us => exact Hm_zero _
  | succ n ih =>
    have hb : ParP q (bHochEval (q := !q) (Gt D q F g0 n)) := by
      have := ParP_bHoch (!q) ih.2; rwa [Bool.not_not] at this
    exact ⟨SlotLC_ite (n + 1) (SlotLC_Kop D q (SlotLC_sub (SlotLC_of q F) (SlotLC_bHoch (!q) ih.1))) ih.1,
      ParP_ite (n + 1) (ParP_Kop D q (ParP_sub (ParP_of q F) hb)) ih.2⟩

theorem Gt_le (n : Nat) : ∀ m, n ≤ m → ∀ xs : List (Abar A), xs.length ≤ n →
    Gt D q F g0 m xs = Gt D q F g0 n xs := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro xs _; rfl
  | succ m hnm ih =>
    intro xs hx
    show (if xs.length = m + 1 then _ else Gt D q F g0 m xs) = _
    rw [if_neg (by omega), ih xs hx]

end Contr
end X222w3D

namespace X222w3D
open OMA.S_mo_143511

section Contr2
variable {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
variable {A : AugSuperDGA R A0 A1}
variable (D : HData A) (q : Bool) (F : HochCochain A q) (g0 c : A0 × A1)

def HT (hg0 : Hm (!(!q ^^ listSPar ([] : List (Abar A)))) g0) (n : Nat) : HochCochain A (!q) :=
  mkHC (!q) (Gt D q F g0 n) (Gt_props D q F g0 hg0 n).1 (Gt_props D q F g0 hg0 n).2

theorem closed_step (hg0 : Hm (!(!q ^^ listSPar ([] : List (Abar A)))) g0)
    (hF : IsTotalCocycle F) (hc : ∀ xs, bHochEval (q := q) (conc (A := A) c) xs = (0, 0)) (n : Nat)
    (hinv : ∀ ys : List (Abar A), ys.length ≤ n →
      dIntEval (q := !q) (Gt D q F g0 n) ys + bHochEval (q := !q) (Gt D q F g0 n) ys = F.eval ys - conc c ys)
    (zs : List (Abar A)) (hz : zs.length = n + 1) :
    dIntEval (q := q) (fun ys => F.eval ys - bHochEval (q := !q) (Gt D q F g0 n) ys) zs = 0 := by
  rw [dInt_sub]
  have h1 := hF zs
  simp only [totalDiffEval, prodAdd_eq] at h1
  have h2 := anticomm (!q) (HT D q F g0 hg0 n) zs
  simp only [Bool.not_not, prodAdd_eq] at h2
  change dIntEval (q := q) (bHochEval (q := !q) (Gt D q F g0 n)) zs +
    bHochEval (q := q) (dIntEval (q := !q) (Gt D q F g0 n)) zs = (0, 0) at h2
  have h3 : bHochEval (q := q) (dIntEval (q := !q) (Gt D q F g0 n)) zs =
      bHochEval (q := q) (fun ys => (fun ys => F.eval ys - conc c ys) ys - bHochEval (q := !q) (Gt D q F g0 n) ys) zs := by
    apply bHoch_loc
    intro ys hy
    have := hinv ys (by omega)
    simp only
    rw [← this]; abel
  rw [bHoch_sub, bHoch_sub, hc] at h3
  have h4 := bHoch_sq (!q) (HT D q F g0 hg0 n) zs
  simp only [Bool.not_not] at h4
  change bHochEval (q := q) (bHochEval (q := !q) (Gt D q F g0 n)) zs = (0, 0) at h4
  rw [h4] at h3
  rw [Prod.mk_zero_zero] at h1 h2 h3 h4
  have a1 : dIntEval (q := q) F.eval zs = -bHochEval (q := q) F.eval zs := eq_neg_of_add_eq_zero_left h1
  have a2 : dIntEval (q := q) (bHochEval (q := !q) (Gt D q F g0 n)) zs =
      -bHochEval (q := q) (dIntEval (q := !q) (Gt D q F g0 n)) zs := eq_neg_of_add_eq_zero_left h2
  rw [a1, a2, h3]; abel

theorem inv_all (hg0 : Hm (!(!q ^^ listSPar ([] : List (Abar A)))) g0)
    (hF : IsTotalCocycle F) (hc : ∀ xs, bHochEval (q := q) (conc (A := A) c) xs = (0, 0))
    (hg : dsProd A g0 = F.eval [] - c) :
    ∀ n, ∀ ys : List (Abar A), ys.length ≤ n →
      dIntEval (q := !q) (Gt D q F g0 n) ys + bHochEval (q := !q) (Gt D q F g0 n) ys = F.eval ys - conc c ys := by
  intro n
  induction n with
  | zero =>
    intro ys hy
    have : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    show dsProd A g0 - prodSgn (!q) ((0 : A0), (0 : A1)) + ((0 : A0), (0 : A1)) = F.eval [] - c
    rw [hg]; cases q <;> simp [prodSgn_eq]
  | succ n ih =>
    intro ys hy
    have hb : bHochEval (q := !q) (Gt D q F g0 (n + 1)) ys = bHochEval (q := !q) (Gt D q F g0 n) ys := by
      apply bHoch_loc
      intro zs hz
      exact Gt_le D q F g0 n (n + 1) (Nat.le_succ n) zs (by omega)
    rcases Nat.lt_or_ge ys.length (n + 1) with hl | hl
    · have hd : dIntEval (q := !q) (Gt D q F g0 (n + 1)) ys = dIntEval (q := !q) (Gt D q F g0 n) ys := by
        apply dInt_loc
        intro zs hz
        exact Gt_le D q F g0 n (n + 1) (Nat.le_succ n) zs (by omega)
      rw [hd, hb]; exact ih ys (by omega)
    · have hl' : ys.length = n + 1 := by omega
      have hd : dIntEval (q := !q) (Gt D q F g0 (n + 1)) ys =
          dIntEval (q := !q) (Kop D q (fun ys => F.eval ys - bHochEval (q := !q) (Gt D q F g0 n) ys)) ys := by
        apply dInt_loc
        intro zs hz
        show (if zs.length = n + 1 then _ else _) = _
        rw [if_pos (by omega)]
      rw [hd, hb]
      obtain ⟨u, us, rfl⟩ : ∃ u us, ys = u :: us := by
        cases ys with
        | nil => simp at hl'
        | cons u us => exact ⟨u, us, rfl⟩
      have hE : SlotLC (fun ys => F.eval ys - bHochEval (q := !q) (Gt D q F g0 n) ys) :=
        SlotLC_sub (SlotLC_of q F) (SlotLC_bHoch (!q) (Gt_props D q F g0 hg0 n).1)
      have cl := contr_lemma D q _ hE u us
      have k0 : Kop D (!q) (dIntEval (q := q) (fun ys => F.eval ys - bHochEval (q := !q) (Gt D q F g0 n) ys))
          (u :: us) = 0 := by
        show prodSgn (!q) (dIntEval (q := q) _ (D.h u :: us)) = 0
        rw [closed_step D q F g0 c hg0 hF hc n ih (D.h u :: us) (by simpa using hl')]
        cases q <;> simp [prodSgn_eq]
      rw [k0, add_zero] at cl
      rw [cl]
      show F.eval (u :: us) - _ + _ = F.eval (u :: us) - ((0 : A0), (0 : A1))
      rw [Prod.mk_zero_zero]; abel

theorem contract (D0 : HData A) (hg0 : Hm (!(!q ^^ listSPar ([] : List (Abar A)))) g0)
    (hF : IsTotalCocycle F) (hc : ∀ xs, bHochEval (q := q) (conc (A := A) c) xs = (0, 0))
    (hg : dsProd A g0 = F.eval [] - c) :
    ∃ G : HochCochain A (!q), ∀ xs, totalDiffEval (q := !q) G.eval xs = F.eval xs - conc c xs := by
  let Gf : List (Abar A) → A0 × A1 := fun xs => Gt D0 q F g0 xs.length xs
  have hL : SlotLC Gf := by
    intro pre suf a b c' r s h1 h2 h3
    have hb : (pre ++ b :: suf).length = (pre ++ a :: suf).length := by simp
    have hc' : (pre ++ c' :: suf).length = (pre ++ a :: suf).length := by simp
    show Gt D0 q F g0 (pre ++ a :: suf).length (pre ++ a :: suf) =
      prodSmul A r (Gt D0 q F g0 (pre ++ b :: suf).length (pre ++ b :: suf)) +
      prodSmul A s (Gt D0 q F g0 (pre ++ c' :: suf).length (pre ++ c' :: suf))
    rw [hb, hc']
    exact (Gt_props D0 q F g0 hg0 _).1 pre suf a b c' r s h1 h2 h3
  have hP : ParP (!q) Gf := fun xs => (Gt_props D0 q F g0 hg0 xs.length).2 xs
  refine ⟨mkHC (!q) Gf hL hP, fun xs => ?_⟩
  show dIntEval (q := !q) Gf xs + bHochEval (q := !q) Gf xs = _
  have hd : dIntEval (q := !q) Gf xs = dIntEval (q := !q) (Gt D0 q F g0 xs.length) xs := by
    apply dInt_loc; intro ys hy; show Gt D0 q F g0 ys.length ys = _; rw [hy]
  have hb : bHochEval (q := !q) Gf xs = bHochEval (q := !q) (Gt D0 q F g0 xs.length) xs := by
    apply bHoch_loc; intro ys hy
    show Gt D0 q F g0 ys.length ys = _
    exact (Gt_le D0 q F g0 ys.length xs.length (by omega) ys le_rfl).symm
  rw [hd, hb]
  exact inv_all D0 q F g0 c hg0 hF hc hg xs.length xs le_rfl

end Contr2
end X222w3D

namespace X222w3D
open OMA.S_mo_143511

section Part2
variable {R : Type} [CommRing R]

abbrev PR (R : Type) [CommRing R] := OMA.S_mo_143511.Poly R

theorem int_zero (invNat : Nat → R) : polyInt invNat (0 : PR R) = 0 := by
  apply poly_ext; intro n; cases n with
  | zero => rfl
  | succ n => show invNat n * (0 : PR R).coeff n = (0 : PR R).coeff (n + 1)
              rw [show (0 : PR R).coeff n = 0 by cases n <;> rfl]; rw [mul_zero]; rfl

theorem int_neg (invNat : Nat → R) (w : PR R) : polyInt invNat (-w) = -(polyInt invNat w) := by
  apply poly_ext; intro n; cases n with
  | zero => show (0 : R) = -0; rw [neg_zero]
  | succ n => show invNat n * (-(w.coeff n)) = -(invNat n * w.coeff n); rw [mul_neg]

theorem deriv_neg (p : PR R) : polyDeriv (-p) = -(polyDeriv p) := by
  apply poly_ext; intro n
  show ((n + 1 : Nat) : R) * (-(p.coeff (n + 1))) = -(((n + 1 : Nat) : R) * p.coeff (n + 1))
  rw [mul_neg]

def hMap (invNat : Nat → R) : Abar (polyA1 R) → Abar (polyA1 R)
  | Sum.inl _ => Sum.inr 0
  | Sum.inr w => Sum.inl ⟨-(polyInt invNat w), by show -((polyInt invNat w).coeff 0) = 0; exact neg_zero⟩

def HvMap (invNat : Nat → R) : (PR R × PR R) →+ (PR R × PR R) :=
  AddMonoidHom.mk' (fun x => (-(polyInt invNat x.2), 0)) (by
    intro x y
    simp only [Prod.snd_add, int_add, neg_add, Prod.mk_add_mk, add_zero])

def polyHData (invNat : Nat → R) (hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1) :
    HData (polyA1 R) where
  h := hMap invNat
  Hv := HvMap invNat
  hpar u := by cases u <;> rfl
  hval u := by
    cases u with
    | inl x =>
      show ((0 : PR R), (0 : PR R)) = (-(polyInt invNat 0), 0)
      rw [int_zero, neg_zero]
    | inr w => rfl
  hHv r x := by
    show ((-(polyInt invNat (polySmul r x.2))), (0 : PR R)) =
      ((polyA1 R).smul0 r (-(polyInt invNat x.2)), (polyA1 R).smul1 r 0)
    rw [smul1_zero_right, smul0_neg, int_smul]; rfl
  hdh u := by
    cases u with
    | inl x =>
      show (x.1, (0 : PR R)) = (-(polyInt invNat (-(polyDeriv x.1))), 0) + (-((polyA1 R).d1 0), 0)
      rw [pA_d1, int_neg, int_deriv hinv x.1 x.2, neg_neg, neg_zero]; simp
    | inr w =>
      show ((0 : PR R), w) = ((0 : PR R), (0 : PR R)) + (0, -(polyDeriv (-(polyInt invNat w))))
      rw [deriv_neg, deriv_int hinv, neg_neg]; simp

theorem conc_zero (xs : List (Abar (polyA1 R))) : conc (A := polyA1 R) ((0 : PR R), (0 : PR R)) xs = (0, 0) := by
  cases xs <;> rfl

theorem part2 (invNat : Nat → R) (hinv : ∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1) :
    ∃ A : AugSuperDGA R (PR R) (PR R), IsDeRhamA1 A ∧
        (∀ f : PR R, A.d0 f = 0 ↔ f = A.smul0 (A.eps f) A.one) ∧
        (∀ ω : PR R, ∃ f : PR R, A.d0 f = ω) ∧
        (∀ F : HochCochain A true, IsTotalCocycle F →
          IsTotalCoboundary (q := true) (fun xs =>
            prodSub (F.eval xs)
                    ((embed0Even (A := A) (A.smul0 (A.eps (F.eval []).1) A.one)).eval xs))) ∧
        (∀ r : R, IsTotalCoboundary (q := true)
            (embed0Even (A := A) (A.smul0 r A.one)).eval ↔ r = 0) ∧
        (∀ F : HochCochain A false, IsTotalCocycle F → IsTotalCoboundary (q := false) F.eval) := by
  refine ⟨polyA1 R, polyA1_isDeRham, poincare0 hinv, fun ω => ⟨polyInt invNat ω, deriv_int hinv ω⟩,
    ?_, ?_, ?_⟩
  · intro F hF
    have hpar := F.eval_parity []
    simp only [listSPar, Bool.xor_false, if_true] at hpar
    have h0 := hF []
    have hd : (polyA1 R).d0 (F.eval []).1 = 0 := by
      have h1 := congrArg Prod.snd h0
      change -((polyA1 R).d0 (F.eval []).1) - (-(0 : PR R)) + 0 = 0 at h1
      rw [neg_zero, sub_zero, add_zero, neg_eq_zero] at h1
      exact h1
    have hf := (poincare0 hinv _).mp hd
    obtain ⟨G, hG⟩ := contract true F ((0 : PR R), (0 : PR R))
      ((polyA1 R).smul0 ((polyA1 R).eps (F.eval []).1) (polyA1 R).one, 0) (polyHData invNat hinv)
      (Hm_zero _) hF
      (fun xs => by
        have := ((part1b (A := polyA1 R)).1 ((polyA1 R).smul0 ((polyA1 R).eps (F.eval []).1)
          (polyA1 R).one) xs).1
        rwa [embedEven_conc] at this)
      (by
        rw [show (((0 : PR R), (0 : PR R)) : PR R × PR R) = 0 from rfl, show dsProd (polyA1 R) 0 = 0 from
          dsProd_zero (polyA1 R)]
        rw [← hf, ← hpar]; simp)
    refine ⟨G, fun xs => ?_⟩
    rw [hG xs, embedEven_conc]; rfl
  · intro r
    constructor
    · rintro ⟨G, hG⟩
      have h := congrArg Prod.fst (hG [])
      change -((polyA1 R).d1 (G.eval []).2) - (0 : PR R) + 0 = polySmul r (polyConst 1) at h
      rw [pA_d1, neg_zero, sub_zero, add_zero] at h
      have := congrArg (fun p : PR R => p.coeff 0) h
      change (0 : R) = r * 1 at this
      rw [mul_one] at this; exact this.symm
    · intro hr
      subst hr
      refine ⟨embed0Odd (A := polyA1 R) 0, fun xs => ?_⟩
      have := ((part1b (A := polyA1 R)).2 0 xs).2
      rw [this, pA_d1, neg_zero, (polyA1 R).smul0_zero]
  · intro F hF
    have hpar := F.eval_parity []
    simp only [listSPar, Bool.xor_false] at hpar
    simp only [Bool.false_eq_true, if_false] at hpar
    obtain ⟨G, hG⟩ := contract false F
      (-(polyInt invNat (F.eval []).2), (0 : PR R)) ((0 : PR R), (0 : PR R)) (polyHData invNat hinv)
      (by simp [Hm, listSPar]) hF
      (fun xs => by
        have := ((part1b (A := polyA1 R)).2 (0 : PR R) xs).1
        rwa [embedOdd_conc] at this)
      (by
        show ((-((polyA1 R).d1 0)), -(polyDeriv (-(polyInt invNat (F.eval []).2)))) = F.eval [] - (0, 0)
        rw [pA_d1, deriv_neg, deriv_int hinv, neg_neg, neg_zero, Prod.mk_zero_zero, sub_zero]
        ext
        · exact hpar.symm
        · rfl)
    refine ⟨G, fun xs => ?_⟩
    rw [hG xs, conc_zero, Prod.mk_zero_zero, sub_zero]

end Part2
end X222w3D

theorem OMA.solution : type_of% @OMA.S_mo_143511.main := by
  refine ⟨fun R A0 A1 _ _ _ A q F xs => X222w3D.part1a q F xs,
    fun R A0 A1 _ _ _ A => X222w3D.part1b,
    fun R _ invNat hinv => X222w3D.part2 invNat hinv,
    fun R _ => X222w3D.part3⟩
