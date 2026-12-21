import OMAStatements.S_mo_398517
import Mathlib

open OMA.S_mo_398517

namespace SurfaceProof

variable {K : Type} [CommRing K]
private abbrev Mat (K : Type) := Fin 2 → Fin 2 → K

private lemma entries {X Y : Mat K} (h : X = Y) (i j : Fin 2) :
    X i j = Y i j := by rw [h]

private lemma assoc (X Y Z : Mat K) :
    mat2Mul (mat2Mul X Y) Z = mat2Mul X (mat2Mul Y Z) := by
  funext i j
  unfold mat2Mul
  ring

private lemma leftId (X : Mat K) : mat2Mul mat2One X = X := by
  funext i j
  fin_cases i <;> simp [mat2Mul, mat2One, mat2]

private lemma rightId (X : Mat K) : mat2Mul X mat2One = X := by
  funext i j
  fin_cases j <;> simp [mat2Mul, mat2One, mat2]

private lemma detMul (X Y : Mat K) :
    mat2Det (mat2Mul X Y) = mat2Det X * mat2Det Y := by
  unfold mat2Det mat2Mul
  ring

private lemma cyclic (X Y : Mat K) :
    mat2Tr (mat2Mul X Y) = mat2Tr (mat2Mul Y X) := by
  unfold mat2Tr mat2Mul
  ring

variable {P Q : Mat K}

private lemma conjId (h : isInvPair P Q) :
    mat2Conj P Q mat2One = mat2One := by
  rw [mat2Conj, rightId, h.1]

private lemma conjMul (h : isInvPair P Q) (X Y : Mat K) :
    mat2Mul (mat2Conj P Q X) (mat2Conj P Q Y) = mat2Conj P Q (mat2Mul X Y) := by
  unfold mat2Conj
  simp only [assoc]
  rw [← assoc Q P, h.2, leftId]

private lemma conjInv (h : isInvPair P Q) {X Y : Mat K} (e : isInvPair X Y) :
    isInvPair (mat2Conj P Q X) (mat2Conj P Q Y) := by
  simp only [isInvPair, conjMul h, e.1, e.2, conjId h, and_self]

private lemma conjProd (h : isInvPair P Q) (g : ℕ) (f : ℕ → Mat K) :
    mat2Prod g (fun k => mat2Conj P Q (f k)) = mat2Conj P Q (mat2Prod g f) := by
  induction g with
  | zero => exact (conjId h).symm
  | succ g ih => rw [mat2Prod, mat2Prod, ih, conjMul h]

private lemma conjTr (h : isInvPair P Q) (X : Mat K) :
    mat2Tr (mat2Conj P Q X) = mat2Tr X := by
  rw [mat2Conj, cyclic, ← assoc, h.2, leftId]

private lemma conjDet (h : isInvPair P Q) (X : Mat K) :
    mat2Det (mat2Conj P Q X) = mat2Det X := by
  rw [mat2Conj, detMul, detMul, mul_right_comm, ← detMul, h.1]
  simp [mat2Det, mat2One, mat2]

private lemma surface {g : ℕ} {A B : ℕ → Mat K}
    (h : ∀ k, k < g → isInvPair (A k) (B k)) :
    isSurfaceRep g A B (fun _ => mat2One) (fun _ => mat2One) := by
  refine ⟨fun k hk => ⟨h k hk, leftId _, leftId _⟩, ?_⟩
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [mat2Prod, ih (fun k hk => h k (by omega)), leftId, mat2Comm,
      rightId, rightId, (h g (by omega)).1]

private lemma shear (X : Mat K) :
    mat2Mul X (unipShear 1) = mat2Mul (unipShear 1) X ↔
      X 1 0 = 0 ∧ X 0 0 = X 1 1 := by
  constructor
  · intro h
    have e := entries h 0 0
    have f := entries h 0 1
    simp [mat2Mul, unipShear, mat2, add_comm] at e f
    rw [add_comm (X 0 1)] at f
    exact ⟨e, add_right_cancel f⟩
  · rintro ⟨e, f⟩
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mat2Mul, unipShear, mat2, e, f] <;> ring

private lemma central (a d : K) (reg : ∀ x : K, (a - d) * x = 0 → x = 0)
    (X : Mat K) :
    (mat2Mul X (diag2 a d) = mat2Mul (diag2 a d) X ∧
     mat2Mul X swapMat = mat2Mul swapMat X) ↔ ∃ c : K, X = diag2 c c := by
  constructor
  · rintro ⟨h, s⟩
    have b := entries h 0 1
    have c := entries s 0 0
    have e := entries s 0 1
    simp [mat2Mul, diag2, swapMat, mat2] at b c e
    have z : X 0 1 = 0 := reg _ (by rw [sub_mul, ← b, mul_comm d, sub_self])
    have w := c.symm.trans z
    refine ⟨X 1 1, ?_⟩
    funext i j
    fin_cases i <;> fin_cases j <;> simp [diag2, mat2, z, w, e]
  · rintro ⟨c, rfl⟩
    constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
      simp [mat2Mul, diag2, swapMat, mat2, mul_comm]

private lemma difference (q : K) :
    ePolyGitGL2G1 q - (q - 1) * ePolyStackGL2G1 q = q * powNat (q - 1) 3 := by
  simp only [ePolyGitGL2G1, ePolyStackGL2G1, powNat]
  ring

end SurfaceProof

open SurfaceProof

theorem OMA.solution : type_of% @OMA.S_mo_398517.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ P Q h
    constructor
    · intro g A Ai B Bi r
      refine ⟨fun k hk => ⟨conjInv h (r.1 k hk).1, conjInv h (r.1 k hk).2⟩, ?_⟩
      simp only [mat2Comm, conjMul h]
      rw [conjProd h]
      exact (congrArg (mat2Conj P Q) r.2).trans (conjId h)
    · intro X Y
      exact ⟨conjTr h X, conjDet h X, by rw [conjMul h, conjTr h]⟩
  · intro K _ h10
    refine ⟨surface (fun _ _ => ⟨leftId _, leftId _⟩), surface ?_, rfl, ?_, ?_, ?_, shear, ?_⟩
    · intro k hk
      constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
        simp [mat2Mul, mat2One, unipShear, mat2]
    · simp [mat2Det, unipShear, mat2One, mat2]
    · intro t u hu
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat2Conj, mat2Mul, diag2, unipShear, mat2, hu]
    · intro P Q h e
      rw [conjId h] at e
      exact h10 (entries e 0 1).symm
    · intro a d ne
      exact ⟨(rightId _).trans (leftId _).symm, fun h => ne ((shear _).mp h).2⟩
  · intro K _ a b d e ha hd reg
    dsimp only
    refine ⟨surface ?_, central a d reg⟩
    intro k hk
    have hb : b * a = 1 := (mul_comm _ _).trans ha
    have he : e * d = 1 := (mul_comm _ _).trans hd
    by_cases h : k = 0 <;> simp only [h, if_true, if_false] <;>
      constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
      simp [mat2Mul, diag2, swapMat, mat2One, mat2, ha, hd, hb, he]
  · intro K _ q g hg
    unfold ePolyStackGL1 ePolyGitGL1
    rw [mul_comm]
    exact congrArg (powNat (q - 1)) (show 2 * g - 1 + 1 = 2 * g by omega)
  · intro K _ q
    refine ⟨?_, ?_, difference q⟩
    · unfold ePolyGL2 ePolyPGL2
      ring
    · unfold ePolyStackGL2G1
      ring
  · intro K _ dom q h0 h1 eq
    have nz : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → x * y ≠ 0 :=
      fun {x y} hx hy h => (dom x y h).elim hx hy
    have s := sub_ne_zero.mpr h1
    have z := difference q
    rw [eq, sub_self] at z
    apply nz h0 _ z.symm
    simp only [powNat, one_mul]
    exact nz (nz s s) s
