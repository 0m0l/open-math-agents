import OMAStatements.S_mo_365760
import Mathlib

/-!
# Proof of MO 365760

We prove `OMA.S_mo_365760.main` (Sanov's theorem): the group homomorphism
`FreeGroup.lift ![A, B] : FreeGroup (Fin 2) →* Matrix.SpecialLinearGroup (Fin 2) ℤ`
is injective, where `A = !![1, 2; 0, 1]` and `B = !![1, 0; 2, 1]`.

Using a ping-pong representation on `AltWord` (alternating reduced lists of nonzero integer powers
of `A` and `B`) and the `SL(2, ℤ)` linear action on `ℤ × ℤ`, every nonempty alternating product
maps `(0, 1)` into `{(x, y) | |y| < |x|}` (when leftmost factor is `A^k`) or `(1, 0)` into
`{(x, y) | |x| < |y|}` (when leftmost factor is `B^k`), hence cannot be the identity matrix.
-/

namespace OMA.P_mo_365760

open OMA.S_mo_365760

private def stepVal (s : Bool) : ℤ := if s then 1 else -1

private def ValidAlt : List (Bool × ℤ) → Prop
  | [] => True
  | (_, k) :: [] => k ≠ 0
  | (g, k) :: (g', k') :: rest => k ≠ 0 ∧ g ≠ g' ∧ ValidAlt ((g', k') :: rest)

private abbrev AltWord := { L : List (Bool × ℤ) // ValidAlt L }

private def pushRaw (g s : Bool) : List (Bool × ℤ) → List (Bool × ℤ)
  | [] => [(g, stepVal s)]
  | (g', k) :: rest =>
    if g = g' then
      if k + stepVal s = 0 then rest else (g', k + stepVal s) :: rest
    else
      (g, stepVal s) :: (g', k) :: rest

private lemma validAlt_tail {g : Bool} {k : ℤ} {rest : List (Bool × ℤ)}
    (h : ValidAlt ((g, k) :: rest)) : ValidAlt rest := by
  cases rest with
  | nil => trivial
  | cons hd tl => exact h.2.2

private lemma validAlt_replace_head {g : Bool} {k k' : ℤ} {rest : List (Bool × ℤ)}
    (h : ValidAlt ((g, k) :: rest)) (hk' : k' ≠ 0) : ValidAlt ((g, k') :: rest) := by
  cases rest with
  | nil => exact hk'
  | cons hd tl => exact ⟨hk', h.2.1, h.2.2⟩

private lemma validAlt_pushRaw (g s : Bool) {L : List (Bool × ℤ)} (hL : ValidAlt L) :
    ValidAlt (pushRaw g s L) := by
  cases L with
  | nil =>
    cases s <;> simp [pushRaw, ValidAlt, stepVal]
  | cons hd tl =>
    rcases hd with ⟨g', k⟩
    dsimp only [pushRaw]
    split_ifs with hgg hzero
    · exact validAlt_tail hL
    · exact validAlt_replace_head hL hzero
    · exact ⟨by cases s <;> decide, hgg, hL⟩

private lemma pushRaw_inv (g s : Bool) {L : List (Bool × ℤ)} (hL : ValidAlt L) :
    pushRaw g (!s) (pushRaw g s L) = L := by
  cases L with
  | nil =>
    cases g <;> cases s <;> rfl
  | cons hd tl =>
    rcases hd with ⟨g', k⟩
    dsimp only [pushRaw]
    by_cases hgg : g = g'
    · rw [if_pos hgg]
      subst hgg
      by_cases hzero : k + stepVal s = 0
      · rw [if_pos hzero]
        have hkeq : k = stepVal (!s) := by
          cases s <;> simp [stepVal] at hzero ⊢ <;> omega
        cases tl with
        | nil =>
          dsimp only [pushRaw]
          rw [← hkeq]
        | cons hd2 tl2 =>
          rcases hd2 with ⟨g2, k2⟩
          have hne : g ≠ g2 := hL.2.1
          dsimp only [pushRaw]
          rw [if_neg hne, ← hkeq]
      · rw [if_neg hzero]
        have hsum : k + stepVal s + stepVal (!s) = k := by
          cases s <;> simp [stepVal] <;> ring
        have hne0 : k + stepVal s + stepVal (!s) ≠ 0 := by
          rw [hsum]
          cases tl <;> [exact hL; exact hL.1]
        dsimp only [pushRaw]
        rw [if_pos rfl, if_neg hne0, hsum]
    · rw [if_neg hgg]
      have hsum0 : stepVal s + stepVal (!s) = 0 := by
        cases s <;> simp [stepVal]
      dsimp only [pushRaw]
      rw [if_pos rfl, if_pos hsum0]

private def pushPerm (g : Bool) : Equiv.Perm AltWord where
  toFun L := ⟨pushRaw g true L.1, validAlt_pushRaw g true L.2⟩
  invFun L := ⟨pushRaw g false L.1, validAlt_pushRaw g false L.2⟩
  left_inv L := Subtype.ext (pushRaw_inv g true L.2)
  right_inv L := Subtype.ext (pushRaw_inv g false L.2)

private def genFG (g : Bool) : FreeGroup (Fin 2) :=
  if g then FreeGroup.of 0 else FreeGroup.of 1

private def ofAlt : List (Bool × ℤ) → FreeGroup (Fin 2)
  | [] => 1
  | (g, k) :: rest => (genFG g) ^ k * ofAlt rest

private lemma ofAlt_pushRaw (g s : Bool) (L : List (Bool × ℤ)) :
    ofAlt (pushRaw g s L) = (if s then genFG g else (genFG g)⁻¹) * ofAlt L := by
  have hs : (genFG g) ^ (stepVal s) = if s then genFG g else (genFG g)⁻¹ := by
    cases s <;> simp [stepVal]
  cases L with
  | nil =>
    dsimp only [pushRaw, ofAlt]
    rw [mul_one, hs, mul_one]
  | cons hd tl =>
    rcases hd with ⟨g', k⟩
    dsimp only [pushRaw]
    by_cases hgg : g = g'
    · rw [if_pos hgg]
      subst hgg
      by_cases hzero : k + stepVal s = 0
      · rw [if_pos hzero]
        calc
          ofAlt tl = (genFG g) ^ (0 : ℤ) * ofAlt tl := by simp
          _ = (genFG g) ^ (stepVal s + k) * ofAlt tl := by
                rw [show stepVal s + k = 0 by linarith]
          _ = ((genFG g) ^ (stepVal s) * (genFG g) ^ k) * ofAlt tl := by
                rw [zpow_add]
          _ = (if s then genFG g else (genFG g)⁻¹) * ofAlt ((g, k) :: tl) := by
                rw [hs, mul_assoc]; rfl
      · rw [if_neg hzero]
        calc
          ofAlt ((g, k + stepVal s) :: tl)
              = (genFG g) ^ (k + stepVal s) * ofAlt tl := rfl
          _ = ((genFG g) ^ (stepVal s) * (genFG g) ^ k) * ofAlt tl := by
                rw [add_comm k (stepVal s), zpow_add]
          _ = (if s then genFG g else (genFG g)⁻¹) * ofAlt ((g, k) :: tl) := by
                rw [hs, mul_assoc]; rfl
    · rw [if_neg hgg]
      calc
        ofAlt ((g, stepVal s) :: (g', k) :: tl)
            = (genFG g) ^ (stepVal s) * ((genFG g') ^ k * ofAlt tl) := rfl
        _ = (if s then genFG g else (genFG g)⁻¹) * ofAlt ((g', k) :: tl) := by
              rw [hs]; rfl

private def ρ : FreeGroup (Fin 2) →* Equiv.Perm AltWord :=
  FreeGroup.lift (fun i : Fin 2 => if i = 0 then pushPerm true else pushPerm false)

private lemma ofAlt_ρ (w : FreeGroup (Fin 2)) (L : AltWord) :
    ofAlt (ρ w L).1 = w * ofAlt L.1 := by
  revert L
  refine FreeGroup.induction_on (C := fun x => ∀ L : AltWord, ofAlt (ρ x L).1 = x * ofAlt L.1) w
    ?_ ?_ ?_ ?_
  · intro L
    simp
  · intro i L
    fin_cases i
    · change ofAlt (pushRaw true true L.1) = FreeGroup.of 0 * ofAlt L.1
      rw [ofAlt_pushRaw]
      rfl
    · change ofAlt (pushRaw false true L.1) = FreeGroup.of 1 * ofAlt L.1
      rw [ofAlt_pushRaw]
      rfl
  · intro i _ L
    have hinv : ρ (FreeGroup.of i)⁻¹ = (ρ (FreeGroup.of i))⁻¹ := map_inv ρ (FreeGroup.of i)
    rw [hinv]
    fin_cases i
    · change ofAlt (pushRaw true false L.1) = (FreeGroup.of 0)⁻¹ * ofAlt L.1
      rw [ofAlt_pushRaw]
      rfl
    · change ofAlt (pushRaw false false L.1) = (FreeGroup.of 1)⁻¹ * ofAlt L.1
      rw [ofAlt_pushRaw]
      rfl
  · intro x y ihx ihy L
    rw [map_mul]
    calc
      ofAlt ((ρ x * ρ y) L).1 = ofAlt (ρ x (ρ y L)).1 := rfl
      _ = x * ofAlt (ρ y L).1 := ihx (ρ y L)
      _ = x * (y * ofAlt L.1) := by rw [ihy L]
      _ = (x * y) * ofAlt L.1 := (mul_assoc x y (ofAlt L.1)).symm

private def evalSL : List (Bool × ℤ) → Matrix.SpecialLinearGroup (Fin 2) ℤ
  | [] => 1
  | (g, k) :: rest => (if g then A else B) ^ k * evalSL rest

private lemma lift_ofAlt (L : List (Bool × ℤ)) :
    FreeGroup.lift ![A, B] (ofAlt L) = evalSL L := by
  induction L with
  | nil =>
    simp [ofAlt, evalSL]
  | cons hd tl ih =>
    rcases hd with ⟨g, k⟩
    simp only [ofAlt, evalSL, map_mul, map_zpow, ih]
    congr 1
    cases g <;> simp [genFG]

private def powA (k : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 2 * k; 0, 1], by simp [Matrix.det_fin_two]⟩

private def powB (k : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; 2 * k, 1], by simp [Matrix.det_fin_two]⟩

private lemma powA_zero : powA 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [powA]

private lemma powA_one : powA 1 = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [powA, A]

private lemma powA_add (a b : ℤ) : powA (a + b) = powA a * powA b := by
  apply Subtype.ext
  ext i j
  change (powA (a + b)).1 i j = ((powA a).1 * (powA b).1) i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> (simp [powA]; try ring)

private lemma powB_zero : powB 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [powB]

private lemma powB_one : powB 1 = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [powB, B]

private lemma powB_add (a b : ℤ) : powB (a + b) = powB a * powB b := by
  apply Subtype.ext
  ext i j
  change (powB (a + b)).1 i j = ((powB a).1 * (powB b).1) i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> (simp [powB]; try ring)

private lemma A_zpow (k : ℤ) : A ^ k = powA k := by
  have hnat : ∀ n : ℕ, A ^ n = powA n := by
    intro n
    induction n with
    | zero => simpa using powA_zero.symm
    | succ n ih =>
      rw [pow_succ, ih, ← powA_one, ← powA_add]
      rfl
  cases k with
  | ofNat n =>
    simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, hnat (n + 1)]
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← powA_add, Int.negSucc_eq]
    have h0 : -((n : ℤ) + 1) + ((n + 1 : ℕ) : ℤ) = 0 := by push_cast; ring
    rw [h0, powA_zero]

private lemma B_zpow (k : ℤ) : B ^ k = powB k := by
  have hnat : ∀ n : ℕ, B ^ n = powB n := by
    intro n
    induction n with
    | zero => simpa using powB_zero.symm
    | succ n ih =>
      rw [pow_succ, ih, ← powB_one, ← powB_add]
      rfl
  cases k with
  | ofNat n =>
    simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, hnat (n + 1)]
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← powB_add, Int.negSucc_eq]
    have h0 : -((n : ℤ) + 1) + ((n + 1 : ℕ) : ℤ) = 0 := by push_cast; ring
    rw [h0, powB_zero]

private def actVec (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

private lemma actVec_one (v : ℤ × ℤ) : actVec 1 v = v := by
  rcases v with ⟨x, y⟩
  simp [actVec]

private lemma actVec_mul (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : ℤ × ℤ) :
    actVec (M₁ * M₂) v = actVec M₁ (actVec M₂ v) := by
  rcases v with ⟨x, y⟩
  ext <;> simp [actVec, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma actVec_powA (k x y : ℤ) :
    actVec (powA k) (x, y) = (x + 2 * k * y, y) := by
  ext <;> simp [actVec, powA]

private lemma actVec_powB (k x y : ℤ) :
    actVec (powB k) (x, y) = (x, 2 * k * x + y) := by
  ext <;> simp [actVec, powB]

private lemma pingA {k x y : ℤ} (hk : k ≠ 0) (hxy : |x| < |y|) :
    |(actVec (A ^ k) (x, y)).2| < |(actVec (A ^ k) (x, y)).1| := by
  rw [A_zpow, actVec_powA]
  dsimp only
  have hk1 : 1 ≤ |k| := Int.one_le_abs hk
  have hmul : 2 * |y| ≤ |2 * k * y| := by
    rw [abs_mul, abs_mul, show |(2 : ℤ)| = 2 by decide]
    nlinarith [abs_nonneg y]
  have htri : |2 * k * y| ≤ |x + 2 * k * y| + |x| := by
    have h1 := abs_add_le (x + 2 * k * y) (-x)
    simpa [abs_neg] using h1
  linarith

private lemma pingB {k x y : ℤ} (hk : k ≠ 0) (hyx : |y| < |x|) :
    |(actVec (B ^ k) (x, y)).1| < |(actVec (B ^ k) (x, y)).2| := by
  rw [B_zpow, actVec_powB]
  dsimp only
  have hk1 : 1 ≤ |k| := Int.one_le_abs hk
  have hmul : 2 * |x| ≤ |2 * k * x| := by
    rw [abs_mul, abs_mul, show |(2 : ℤ)| = 2 by decide]
    nlinarith [abs_nonneg x]
  have htri : |2 * k * x| ≤ |2 * k * x + y| + |y| := by
    have h1 := abs_add_le (2 * k * x + y) (-y)
    simpa [abs_neg] using h1
  linarith

private lemma pingpong_eval :
    ∀ n : ℕ, ∀ L : List (Bool × ℤ), L.length = n → ValidAlt L →
      ∀ (g : Bool) (k : ℤ) (rest : List (Bool × ℤ)), L = (g, k) :: rest →
        if g then
          |(actVec (evalSL L) (0, 1)).2| < |(actVec (evalSL L) (0, 1)).1|
        else
          |(actVec (evalSL L) (1, 0)).1| < |(actVec (evalSL L) (1, 0)).2| := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hlen hV g k rest heq
    subst heq
    cases rest with
    | nil =>
      cases g
      · rw [if_neg Bool.false_ne_true]
        change |(actVec ((if false = true then A else B) ^ k * 1) (1, 0)).1| <
          |(actVec ((if false = true then A else B) ^ k * 1) (1, 0)).2|
        rw [if_neg Bool.false_ne_true, mul_one]
        exact pingB hV (by decide)
      · rw [if_pos rfl]
        change |(actVec ((if true = true then A else B) ^ k * 1) (0, 1)).2| <
          |(actVec ((if true = true then A else B) ^ k * 1) (0, 1)).1|
        rw [if_pos rfl, mul_one]
        exact pingA hV (by decide)
    | cons hd tl =>
      rcases hd with ⟨g', k'⟩
      have hk : k ≠ 0 := hV.1
      have hgg' : g ≠ g' := hV.2.1
      have hV' : ValidAlt ((g', k') :: tl) := hV.2.2
      cases tl with
      | nil =>
        cases g
        · have hg' : g' = true := by
            cases g'
            · exact (hgg' rfl).elim
            · rfl
          subst hg'
          rw [if_neg Bool.false_ne_true]
          change |(actVec ((if false = true then A else B) ^ k *
            ((if true = true then A else B) ^ k' * 1)) (1, 0)).1| <
            |(actVec ((if false = true then A else B) ^ k *
              ((if true = true then A else B) ^ k' * 1)) (1, 0)).2|
          rw [if_neg Bool.false_ne_true, if_pos rfl, mul_one, actVec_mul]
          have hfix : actVec (A ^ k') (1, 0) = (1, 0) := by
            rw [A_zpow, actVec_powA]; simp
          rw [hfix]
          exact pingB hk (by decide)
        · have hg' : g' = false := by
            cases g'
            · rfl
            · exact (hgg' rfl).elim
          subst hg'
          rw [if_pos rfl]
          change |(actVec ((if true = true then A else B) ^ k *
            ((if false = true then A else B) ^ k' * 1)) (0, 1)).2| <
            |(actVec ((if true = true then A else B) ^ k *
              ((if false = true then A else B) ^ k' * 1)) (0, 1)).1|
          rw [if_pos rfl, if_neg Bool.false_ne_true, mul_one, actVec_mul]
          have hfix : actVec (B ^ k') (0, 1) = (0, 1) := by
            rw [B_zpow, actVec_powB]; simp
          rw [hfix]
          exact pingA hk (by decide)
      | cons hd2 tl2 =>
        rcases hd2 with ⟨g'', k''⟩
        have hg'g'' : g' ≠ g'' := hV'.2.1
        have hV'' : ValidAlt ((g'', k'') :: tl2) := hV'.2.2
        have hlen'' : ((g'', k'') :: tl2).length < n := by
          rw [← hlen]
          simp
        have hrec := ih ((g'', k'') :: tl2).length hlen'' ((g'', k'') :: tl2) rfl hV''
          g'' k'' tl2 rfl
        cases g
        · have hg' : g' = true := by
            cases g'
            · exact (hgg' rfl).elim
            · rfl
          have hg'' : g'' = false := by
            cases g''
            · rfl
            · exact (hg'g'' (hg'.trans rfl)).elim
          subst hg' hg''
          rw [if_neg Bool.false_ne_true] at hrec ⊢
          change |(actVec (B ^ k * (A ^ k' * evalSL ((false, k'') :: tl2))) (1, 0)).1| <
            |(actVec (B ^ k * (A ^ k' * evalSL ((false, k'') :: tl2))) (1, 0)).2|
          rw [actVec_mul, actVec_mul]
          exact pingB hk (pingA hV'.1 hrec)
        · have hg' : g' = false := by
            cases g'
            · rfl
            · exact (hgg' rfl).elim
          have hg'' : g'' = true := by
            cases g''
            · exact (hg'g'' (hg'.trans rfl)).elim
            · rfl
          subst hg' hg''
          rw [if_pos rfl] at hrec ⊢
          change |(actVec (A ^ k * (B ^ k' * evalSL ((true, k'') :: tl2))) (0, 1)).2| <
            |(actVec (A ^ k * (B ^ k' * evalSL ((true, k'') :: tl2))) (0, 1)).1|
          rw [actVec_mul, actVec_mul]
          exact pingA hk (pingB hV'.1 hrec)

private lemma evalSL_ne_one {L : List (Bool × ℤ)} (hV : ValidAlt L) (hne : L ≠ []) :
    evalSL L ≠ 1 := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons hd rest =>
    rcases hd with ⟨g, k⟩
    have hpp := pingpong_eval ((g, k) :: rest).length ((g, k) :: rest) rfl hV g k rest rfl
    intro heq
    cases g
    · rw [if_neg Bool.false_ne_true, heq, actVec_one] at hpp
      norm_num at hpp
    · rw [if_pos rfl, heq, actVec_one] at hpp
      norm_num at hpp

private lemma main_aux : Function.Injective (FreeGroup.lift ![A, B]) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  let e0 : AltWord := ⟨[], trivial⟩
  let L := ρ w e0
  have hw_eq : ofAlt L.1 = w := by
    have h := ofAlt_ρ w e0
    simpa [e0, ofAlt] using h
  have heval : evalSL L.1 = 1 := by
    rw [← lift_ofAlt, hw_eq, hw]
  have hnil : L.1 = [] := by
    by_contra hne
    exact evalSL_ne_one L.2 hne heval
  rw [← hw_eq, hnil, ofAlt]

end OMA.P_mo_365760

theorem OMA.solution : type_of% @OMA.S_mo_365760.main := OMA.P_mo_365760.main_aux
