import OMAStatements.S_mo_166201
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Credit: @evstki

/-!
The matrix M embeds the given lattice into the integral Lorentz lattice with form J.
Every isometry extends across this embedding. In the basis given by frame, the
extension acts by diagonal signs modulo seven.

A descent on the last coordinate of a timelike unit vector factors the extension
into integral reflections. Each generator permutes the eight isotropic lines
modulo seven with sign equal to its real spinor sign. All eight diagonal sign
changes in the frame induce even permutations.
-/

namespace MO166201

open Matrix OMA.S_mo_166201

abbrev Mat (R : Type) := Matrix (Fin 3) (Fin 3) R
abbrev Vec (R : Type) := Fin 3 → R

def B : Mat ℤ := !![-2, 0, 0; 0, 490, 4802; 0, 4802, 48020]
def M : Mat ℤ := !![0, 14, 147; 0, 7, 49; 1, 0, 0]
def N : Mat ℤ := !![0, 0, 49; -7, 21, 0; 1, -2, 0]
def J : Mat ℤ := !![1, 0, 0; 0, 1, 0; 0, 0, -1]

-- The first four reflections change coordinate signs or exchange the spatial axes.
-- The last four have normals of the form (±1, ±1, 1).
def gen : Fin 8 → Mat ℤ :=
  ![!![-1, 0, 0; 0, 1, 0; 0, 0, 1], !![1, 0, 0; 0, -1, 0; 0, 0, 1],
    !![1, 0, 0; 0, 1, 0; 0, 0, -1], !![0, 1, 0; 1, 0, 0; 0, 0, 1],
    !![-1, -2, 2; -2, -1, 2; -2, -2, 3], !![-1, 2, -2; 2, -1, 2; 2, -2, 3],
    !![-1, 2, 2; 2, -1, -2; -2, 2, 3], !![-1, -2, -2; -2, -1, -2; 2, 2, 3]]

def word (l : List (Fin 8)) : Mat ℤ := (l.map gen).prod

theorem gen_inv : ∀ i, gen i * gen i = 1 := by decide
theorem gen_iso : ∀ i, (gen i)ᵀ * J * gen i = J := by decide

def Generated (C : Mat ℤ) := ∃ l, word l = C

theorem gen_step {C : Mat ℤ} (i : Fin 8) (h : Generated (gen i * C)) : Generated C := by
  obtain ⟨l, hl⟩ := h
  refine ⟨i :: l, ?_⟩
  change gen i * word l = C
  rw [hl, ← mul_assoc, gen_inv, one_mul]

theorem diagonal_generated (a b c : ℤ) (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    Generated (!![a, 0, 0; 0, b, 0; 0, 0, c]) := by
  refine ⟨(if a = 1 then [] else [0]) ++ (if b = 1 then [] else [1]) ++
    (if c = 1 then [] else [2]), ?_⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide

theorem iso_step {C : Mat ℤ} (h : Cᵀ * J * C = J) (i : Fin 8) :
    (gen i * C)ᵀ * J * (gen i * C) = J := by
  rw [transpose_mul, mul_assoc, mul_assoc, ← mul_assoc (gen i)ᵀ, ← mul_assoc _ _ C, gen_iso,
    ← mul_assoc, h]

theorem column_pair {C : Mat ℤ} (h : Cᵀ * J * C = J) (i j : Fin 3) :
    C 0 i * C 0 j + C 1 i * C 1 j - C 2 i * C 2 j = J i j := by
  have e := congrArg (fun T : Mat ℤ => T i j) h
  simpa [J, Matrix.mul_apply, Fin.sum_univ_three, sub_eq_add_neg, add_assoc] using e

-- Once the time axis is fixed up to sign, the spatial block is a signed permutation.
theorem small_iso (C : Mat ℤ) (h : Cᵀ * J * C = J)
    (hx : C 0 2 = 0) (hy : C 1 2 = 0) (ht : C 2 2 = 1 ∨ C 2 2 = -1) : Generated C := by
  have orth (i : Fin 3) (hi : i = 0 ∨ i = 1) : C 2 i = 0 := by
    have e := column_pair h i 2
    rcases hi with rfl | rfl <;> rcases ht with ht | ht <;> simp [hx, hy, ht, J] at e <;> omega
  have h20 := orth 0 (Or.inl rfl)
  have h21 := orth 1 (Or.inr rfl)
  have a := column_pair h 0 0
  have b := column_pair h 1 1
  have d := column_pair h 0 1
  simp [J, h20, h21] at a b d
  have axes (x y : ℤ) (e : x * x + y * y = 1) :
      (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ ((x = 1 ∨ x = -1) ∧ y = 0) := by
    have h₁ : -1 ≤ x := by nlinarith [sq_nonneg y]
    have h₂ : x ≤ 1 := by nlinarith [sq_nonneg y]
    interval_cases x <;> simp_all
    exact mul_self_eq_one_iff.mp e
  rcases axes _ _ a with ⟨h00, h10⟩ | ⟨h00, h10⟩
  · have h11 : C 1 1 = 0 := by rcases h10 with e | e <;> simp_all
    have h01 : C 0 1 = 1 ∨ C 0 1 = -1 := mul_self_eq_one_iff.mp (by simpa [h11] using b)
    apply gen_step 3
    have e : gen 3 * C = !![C 1 0, 0, 0; 0, C 0 1, 0; 0, 0, C 2 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [gen, Matrix.mul_apply, Fin.sum_univ_three, *]
    rw [e]
    exact diagonal_generated _ _ _ h10 h01 ht
  · have h01 : C 0 1 = 0 := by rcases h00 with e | e <;> simp_all
    have h11 : C 1 1 = 1 ∨ C 1 1 = -1 := mul_self_eq_one_iff.mp (by simpa [h01] using b)
    have e : C = !![C 0 0, 0, 0; 0, C 1 1, 0; 0, 0, C 2 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [*]
    rw [e]
    exact diagonal_generated _ _ _ h00 h11 ht

-- For a unit timelike vector of height s > 1, the absolute spatial coordinates
-- u and v satisfy s < u + v < 2s. A reflection gives new height |3s - 2(u + v)|.
theorem height_drop (x y t : ℤ) (e : x * x + y * y + 1 = t * t) (ht : 1 < t.natAbs) :
    ∃ i : Fin 8, ((gen i *ᵥ ![x, y, t]) 2).natAbs < t.natAbs := by
  have absEq : |x| * |x| + |y| * |y| + 1 = |t| * |t| := by simpa [abs_mul_abs_self] using e
  have big : 1 < |t| := by
    simpa only [Int.natCast_natAbs] using (show (1 : ℤ) < (t.natAbs : ℤ) by exact_mod_cast ht)
  have bound (u v s : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 1 < s)
      (he : u * u + v * v + 1 = s * s) : s < u + v ∧ u + v < 2 * s := by
    have small (a b : ℤ) (h₁ : 0 ≤ a) (h₂ : a * a + b * b + 1 = s * s) : a < s := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a + s by omega), sq_nonneg b]
    have u' := small u v hu he
    have v' := small v u hv (by linarith)
    have positive (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b < s)
        (eqn : a * a + b * b + 1 = s * s) : 0 < a := by
      by_contra! hz
      have az : a = 0 := by omega
      rw [az] at eqn
      nlinarith [mul_nonneg (show 0 ≤ s - b - 1 by omega) (show 0 ≤ s + b by omega)]
    have up := positive u v hu hv v' he
    have vp := positive v u hv hu u' (by linarith)
    constructor
    · by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ s - u - v by omega) (show 0 ≤ s + u + v by omega),
        mul_pos up vp]
    · omega
  obtain ⟨lo, hi⟩ := bound _ _ _ (abs_nonneg x) (abs_nonneg y) big absEq
  have conv (z : ℤ) : z.natAbs < t.natAbs ↔ |z| < |t| := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]; exact_mod_cast Iff.rfl
  let sameSide (a : ℤ) := decide (0 ≤ a) == decide (0 ≤ t)
  refine ⟨if sameSide x then (if sameSide y then 4 else 6) else (if sameSide y then 5 else 7),
    (conv _).mpr ?_⟩
  by_cases a : 0 ≤ x <;> by_cases b : 0 ≤ y <;> by_cases c : 0 ≤ t <;>
    simp [sameSide, gen, mulVec, dotProduct, Fin.sum_univ_three, abs_lt, abs_of_nonneg,
      abs_of_neg, *, lt_of_not_ge] at lo hi ⊢ <;> omega

theorem generate (C : Mat ℤ) (h : Cᵀ * J * C = J) : Generated C := by
  generalize eh : (C 2 2).natAbs = k
  induction k using Nat.strong_induction_on generalizing C with
  | h k ih =>
    have e := column_pair h 2 2
    change _ = -1 at e
    by_cases large : 1 < (C 2 2).natAbs
    · obtain ⟨i, hi⟩ := height_drop (C 0 2) (C 1 2) (C 2 2) (by linarith) large
      apply gen_step i
      apply ih _ _ _ (iso_step h i) rfl
      rw [← eh]
      simpa [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three] using hi
    · have ht : C 2 2 = 1 ∨ C 2 2 = -1 := by
        have hn : C 2 2 ≠ 0 := by
          intro hz
          rw [hz] at e
          nlinarith [sq_nonneg (C 0 2), sq_nonneg (C 1 2)]
        omega
      apply small_iso C h _ _ ht <;> rcases ht with ht | ht <;> rw [ht] at e <;>
        nlinarith [sq_nonneg (C 0 2), sq_nonneg (C 1 2)]

abbrev F := ZMod 7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev Perm := Equiv.Perm (Fin 8)

def red : Mat ℤ →+* Mat F := (Int.castRingHom F).mapMatrix
def frame : Mat ℤ := !![0, 2, 3; 0, 1, 1; 1, 0, 0]
def frameInv : Mat ℤ := !![0, 0, 1; -1, 3, 0; 1, -2, 0]
def scaled (a b c : F) : Mat F := red frame * !![a, 0, 0; 0, b, 0; 0, 0, c] * red frameInv

-- Each isotropic line has a unique representative with last coordinate one.
def point : Fin 8 → Vec F :=
  ![![0, 1, 1], ![0, 6, 1], ![1, 0, 1], ![2, 2, 1], ![2, 5, 1], ![5, 2, 1], ![5, 5, 1], ![6, 0, 1]]

def Tracks (C : Mat F) (p : Perm) : Prop :=
  ∀ i, ∃ s : F, s ≠ 0 ∧ C *ᵥ point i = s • point (p i)

theorem tracks_mul {C D : Mat F} {p q : Perm} (h : Tracks C p) (k : Tracks D q) :
    Tracks (C * D) (p * q) := by
  intro i
  obtain ⟨s, hs, e⟩ := k i
  obtain ⟨t, ht, f⟩ := h (q i)
  exact ⟨s * t, mul_ne_zero hs ht, by rw [← mulVec_mulVec, e, mulVec_smul, f, smul_smul]; rfl⟩

theorem tracks_unique {C : Mat F} {p q : Perm} (h : Tracks C p) (k : Tracks C q) : p = q := by
  apply Equiv.ext
  intro i
  obtain ⟨s, hs, e⟩ := h i
  obtain ⟨t, _, f⟩ := k i
  have E := e.symm.trans f
  have last : ∀ i, point i 2 = 1 := by decide
  have st := congrFun E 2
  simp [last] at st
  subst t
  have inject : Function.Injective point := by decide
  apply inject
  simpa [hs] using congrArg (fun v : Vec F => s⁻¹ • v) E

def swap (i j : Fin 8) : Perm := Equiv.swap i j

-- Disjoint transpositions give the action on the eight representatives above.
def genPerm : Fin 8 → Perm :=
  ![swap 2 7 * swap 3 5 * swap 4 6,
    swap 0 1 * swap 3 4 * swap 5 6,
    swap 0 1 * swap 2 7 * swap 3 6 * swap 4 5,
    swap 0 2 * swap 1 7 * swap 4 5,
    swap 1 5 * swap 3 6 * swap 4 7,
    swap 1 3 * swap 2 6 * swap 4 5,
    swap 0 6 * swap 3 7 * swap 4 5,
    swap 0 4 * swap 2 5 * swap 3 6]

def framePerm : Fin 8 → Perm :=
  ![1,
    swap 0 6 * swap 1 3 * swap 2 4 * swap 5 7,
    swap 0 3 * swap 1 6 * swap 2 5 * swap 4 7,
    swap 0 1 * swap 2 7 * swap 3 6 * swap 4 5,
    swap 0 1 * swap 2 7 * swap 3 6 * swap 4 5,
    swap 0 3 * swap 1 6 * swap 2 5 * swap 4 7,
    swap 0 6 * swap 1 3 * swap 2 4 * swap 5 7,
    1]

def signs : Fin 8 → Vec F :=
  ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1],
    ![-1, 1, 1], ![-1, 1, -1], ![-1, -1, 1], ![-1, -1, -1]]

theorem gen_tracks (i : Fin 8) : Tracks (red (gen i)) (genPerm i) := by
  fin_cases i <;> unfold Tracks <;> decide

theorem frame_tracks (i : Fin 8) :
    Tracks (scaled (signs i 0) (signs i 1) (signs i 2)) (framePerm i) := by
  fin_cases i <;> unfold Tracks <;> decide

theorem gen_sign (i : Fin 8) : Equiv.Perm.sign (genPerm i) = if i = 2 then 1 else -1 := by
  fin_cases i <;> norm_num [genPerm, swap, Equiv.Perm.sign_swap'] <;> decide

theorem frame_sign (i : Fin 8) : Equiv.Perm.sign (framePerm i) = 1 := by
  fin_cases i <;> norm_num [framePerm, swap, Equiv.Perm.sign_swap'] <;> decide

def permWord (l : List (Fin 8)) : Perm := (l.map genPerm).prod

theorem word_tracks (l : List (Fin 8)) : Tracks (red (word l)) (permWord l) := by
  induction l with
  | nil => intro i; exact ⟨1, one_ne_zero, by simp [word, permWord]⟩
  | cons i l ih =>
    simpa [word, permWord] using tracks_mul (gen_tracks i) ih

def pull {R : Type} [CommRing R] (S G : Mat R) := Sᵀ * G * S

theorem pull_mul {R : Type} [CommRing R] (U V G : Mat R) :
    pull (U * V) G = pull V (pull U G) := by simp [pull, transpose_mul, mul_assoc]

theorem cancel_scalar {X Y : Mat ℤ} {k : ℤ} (hk : k ≠ 0) (e : k • X = k • Y) : X = Y := by
  ext i j
  exact mul_left_cancel₀ hk (congrArg (fun T : Mat ℤ => T i j) e)

theorem pull_cancel {X Y : Mat ℤ} (h : pull M X = pull M Y) : X = Y := by
  have e := congrArg (pull N) h
  simp only [← pull_mul, show M * N = (49 : ℤ) • (1 : Mat ℤ) by decide] at e
  simp only [pull, transpose_smul, transpose_one, Matrix.smul_mul, one_mul, Matrix.mul_smul,
    mul_one] at e
  exact cancel_scalar (by decide : (49 : ℤ) ≠ 0) (cancel_scalar (by decide : (49 : ℤ) ≠ 0) e)

def dilation : Mat ℤ := !![1, 0, 0; 0, 7, 0; 0, 0, 49]

theorem lift_isometry (A : (Mat ℤ)ˣ) (h : (A : Mat ℤ)ᵀ * B * A = B) :
    ∃ C : Mat ℤ, C * M = M * A ∧ Cᵀ * J * C = J ∧
      ∃ i : Fin 8, red C = scaled (signs i 0) (signs i 1) (signs i 2) := by
  let U : Mat ℤ := ↑A⁻¹
  -- The dual action forces divisibility of the three upper triangular entries.
  have dual : B * (A : Mat ℤ) = Uᵀ * B := by
    calc
      _ = (Uᵀ * (A : Mat ℤ)ᵀ) * (B * A) := by simp [← transpose_mul, U]
      _ = Uᵀ * B := by rw [mul_assoc, ← mul_assoc (A : Mat ℤ)ᵀ, h]
  have entry (i j : Fin 3) := congrArg (fun X : Mat ℤ => X i j) dual
  have p := entry 0 1
  have q := entry 0 2
  have r := entry 1 2
  simp [B, Matrix.mul_apply, Fin.sum_univ_three] at p q r
  have d₁ : 49 ∣ (A : Mat ℤ) 0 1 := ⟨-5 * U 1 0 - 49 * U 2 0, by linarith⟩
  have d₂ : 2401 ∣ (A : Mat ℤ) 0 2 := ⟨-U 1 0 - 10 * U 2 0, by linarith⟩
  have d₃ : 49 ∣ (A : Mat ℤ) 1 2 :=
    ⟨10 * (U 1 1 + 10 * U 2 1 - (A : Mat ℤ) 2 2) - (A : Mat ℤ) 1 2, by linarith⟩
  obtain ⟨x, hx⟩ := d₁
  obtain ⟨y, hy⟩ := d₂
  obtain ⟨z, hz⟩ := d₃
  -- Conjugating by diag(1, 7, 49) now gives an integral matrix, diagonal modulo seven.
  let T : Mat ℤ := !![A.val 0 0, 7 * x, 49 * y; 7 * A.val 1 0, A.val 1 1, 7 * z;
    49 * A.val 2 0, 7 * A.val 2 1, A.val 2 2]
  have td : T * dilation = dilation * A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, dilation, Matrix.mul_apply, Fin.sum_univ_three, *] <;> ring
  let C := frame * T * frameInv
  have fc : C * frame = frame * T := by
    simp [C, mul_assoc, show frameInv * frame = 1 by decide]
  have cm : C * M = M * A := by
    rw [show M = frame * dilation by decide, ← mul_assoc, fc, mul_assoc, td, mul_assoc]
  have iso : pull C J = J := by
    apply pull_cancel
    rw [← pull_mul, cm, pull_mul]
    apply cancel_scalar (by decide : (2 : ℤ) ≠ 0)
    have gram : B = (2 : ℤ) • pull M J := by decide
    rwa [gram, Matrix.mul_smul, Matrix.smul_mul] at h
  have ti : pull T (pull frame J) = pull frame J := by
    rw [← pull_mul, ← fc, pull_mul, iso]
  refine ⟨C, cm, iso, ?_⟩
  let a : F := A.val 0 0
  let b : F := A.val 1 1
  let c : F := A.val 2 2
  have rt : red T = !![a, 0, 0; 0, b, 0; 0, 0, c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [red, T, a, b, c, show (7 : F) = 0 by decide,
      show (49 : F) = 0 by decide]
  have gram : red (pull frame J) = !![-1, 0, 0; 0, 5, 0; 0, 0, 3] := by decide
  have it : pull (red T) (red (pull frame J)) = red (pull frame J) := by
    have tr (X : Mat ℤ) : red Xᵀ = (red X)ᵀ := by ext i j; rfl
    simpa only [pull, map_mul, tr] using congrArg red ti
  rw [rt, gram] at it
  have diag (i : Fin 3) := congrArg (fun H : Mat F => H i i) it
  have ea := diag 0
  have eb := diag 1
  have ec := diag 2
  simp [pull, Matrix.mul_apply, Fin.sum_univ_three] at ea eb ec
  have classify : ∀ a b c : F, a * a = 1 → b * 5 * b = 5 → c * 3 * c = 3 →
      ∃ i : Fin 8, a = signs i 0 ∧ b = signs i 1 ∧ c = signs i 2 := by decide
  obtain ⟨i, ha, hb, hc⟩ := classify a b c ea eb ec
  exact ⟨i, by simp only [C, map_mul, rt, ha, hb, hc, scaled]⟩

def roots : Fin 8 → Vec ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, -1, 0],
    ![1, 1, 1], ![-1, 1, 1], ![1, -1, 1], ![-1, -1, 1]]

-- Since M N is 49 times the identity, N transports each normal back to the lattice.
def normal (i : Fin 8) := N *ᵥ roots i
def lengthZ (i : Fin 8) := normal i ⬝ᵥ (B *ᵥ normal i)
def outer (i : Fin 8) := vecMulVec (normal i) (B *ᵥ normal i)

theorem length_sign : ∀ i, if i = 2 then lengthZ i < 0 else 0 < lengthZ i := by decide
theorem intertwineZ (i : Fin 8) :
    lengthZ i • (M - gen i * M) = (2 : ℤ) • (M * outer i) := by
  fin_cases i <;> decide

noncomputable def incl : Mat ℤ →+* Mat ℝ := (Int.castRingHom ℝ).mapMatrix

theorem incl_smul (k : ℤ) (X : Mat ℤ) : incl (k • X) = (k : ℝ) • incl X := by
  ext i j
  change ((k * X i j : ℤ) : ℝ) = _ * (X i j : ℝ)
  exact Int.cast_mul _ _
def realNormal (i : Fin 8) : Vec ℝ := fun j => (normal i j : ℝ)

theorem length_cast (i : Fin 8) : squaredLength (realMatrix B) (realNormal i) = (lengthZ i : ℝ) := by
  simp [squaredLength, lengthZ, dotProduct, mulVec, realMatrix, realNormal, Int.cast_sum]

theorem outer_cast (i : Fin 8) :
    vecMulVec (realNormal i) (realMatrix B *ᵥ realNormal i) = incl (outer i) := by
  ext j k
  simp [incl, outer, vecMulVec, realNormal, realMatrix, mulVec, dotProduct, Int.cast_sum]

theorem length_ne (i : Fin 8) : (lengthZ i : ℝ) ≠ 0 := by
  have h := length_sign i
  split at h
  · exact_mod_cast h.ne
  · exact_mod_cast h.ne'

theorem intertwine (i : Fin 8) :
    incl M * reflection (realMatrix B) (realNormal i) = incl (gen i) * incl M := by
  rw [reflection, length_cast, outer_cast, Matrix.mul_sub, mul_one, Matrix.mul_smul]
  ext j k
  have h := congrArg (fun T : Mat ℤ => T j k) (intertwineZ i)
  change lengthZ i * (M j k - (gen i * M) j k) = 2 * (M * outer i) j k at h
  have hr : (lengthZ i : ℝ) * (incl M j k - incl (gen i * M) j k) =
      2 * incl (M * outer i) j k := by
    change (lengthZ i : ℝ) * ((M j k : ℝ) - ((gen i * M) j k : ℝ)) = 2 * ((M * outer i) j k : ℝ)
    exact_mod_cast h
  rw [map_mul, map_mul] at hr
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [length_ne i]
  linarith

theorem intertwine_list (l : List (Fin 8)) :
    incl M * ((l.map realNormal).map (reflection (realMatrix B))).prod = incl (word l) * incl M := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, intertwine, mul_assoc, ih, ← mul_assoc, ← map_mul]
    rfl

theorem cancel_incl {X Y : Mat ℝ} (h : incl M * X = incl M * Y) : X = Y := by
  have e : incl N * incl M = (49 : ℝ) • (1 : Mat ℝ) := by
    rw [← map_mul, show N * M = (49 : ℤ) • (1 : Mat ℤ) by decide, incl_smul, map_one]
    norm_num
  have k := congrArg (incl N * ·) h
  simp only [← mul_assoc, e, Matrix.smul_mul, one_mul] at k
  ext i j
  have z := congrArg (fun T : Mat ℝ => T i j) k
  change 49 * X i j = 49 * Y i j at z
  linarith

theorem signature : ∃ P : (Mat ℝ)ˣ, (P : Mat ℝ)ᵀ * realMatrix B * (P : Mat ℝ) =
    signatureMatrix 1 := by
  let r := Real.sqrt 2
  have hr : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : r ≠ 0 := by intro h; rw [h] at hr; norm_num at hr
  have ident (U V : Mat ℤ) (h : U * V = (49 : ℤ) • (1 : Mat ℤ)) :
      incl U * incl V = (49 : ℝ) • (1 : Mat ℝ) := by
    rw [← map_mul, h, incl_smul, map_one]
    norm_num
  let P : (Mat ℝ)ˣ :=
    ⟨(49 * r)⁻¹ • incl N, r • incl M,
      by rw [Matrix.smul_mul, Matrix.mul_smul, ident N M (by decide), smul_smul, smul_smul]
         field_simp [hn]; simp,
      by rw [Matrix.smul_mul, Matrix.mul_smul, ident M N (by decide), smul_smul, smul_smul]
         field_simp [hn]; simp⟩
  refine ⟨P, ?_⟩
  change ((49 * r)⁻¹ • incl N)ᵀ * incl B * ((49 * r)⁻¹ • incl N) = _
  rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  change _ • (_ • (incl Nᵀ * incl B * incl N)) = _
  rw [← map_mul, ← map_mul, show Nᵀ * B * N = (4802 : ℤ) • J by decide]
  have ec : incl ((4802 : ℤ) • J) = (4802 : ℝ) • incl J := by rw [incl_smul]; norm_num
  rw [ec, smul_smul, smul_smul]
  have factor : (49 * r)⁻¹ * (49 * r)⁻¹ * 4802 = 1 := by field_simp; nlinarith
  rw [factor, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [incl, J, signatureMatrix, diagonal_apply]

theorem signed_positive (l : List (Fin 8)) :
    0 < (Equiv.Perm.sign (permWord l) : ℤ) * (l.map (fun i => -lengthZ i)).prod := by
  induction l with
  | nil => simp [permWord]
  | cons i l ih =>
    have step : 0 < (Equiv.Perm.sign (genPerm i) : ℤ) * -lengthZ i := by
      have h := length_sign i
      rw [gen_sign]
      split at h <;> simp_all
    change 0 < (Equiv.Perm.sign (genPerm i * permWord l) : ℤ) *
      (-lengthZ i * (l.map (fun j => -lengthZ j)).prod)
    rw [Equiv.Perm.sign_mul, Units.val_mul, mul_mul_mul_comm]
    exact mul_pos step ih

theorem spinor (A : (Mat ℤ)ˣ) (h : (A : Mat ℤ)ᵀ * B * A = B) :
    TrivialSpinorNorm (realMatrix B) (realMatrix A) := by
  obtain ⟨C, cm, iso, i, residue⟩ := lift_isometry A h
  obtain ⟨l, hl⟩ := generate C iso
  have tr := word_tracks l
  rw [hl, residue] at tr
  have sign := signed_positive l
  rw [tracks_unique tr (frame_tracks i), frame_sign] at sign
  simp only [Units.val_one, one_mul] at sign
  refine ⟨l.map realNormal, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    rw [length_cast]
    exact length_ne j
  · apply cancel_incl
    change _ = incl M * incl A.val
    rw [intertwine_list, hl, ← map_mul, cm, map_mul]
  · have cast_prod : ∀ l : List (Fin 8),
        ((l.map realNormal).map (fun v => -squaredLength (realMatrix B) v)).prod =
          ((l.map (fun j => -lengthZ j)).prod : ℤ) := by
      intro xs
      induction xs with
      | nil => simp
      | cons j xs ih => simp only [List.map_cons, List.prod_cons, length_cast, ih, Int.cast_mul,
          Int.cast_neg]
    rw [cast_prod]
    exact_mod_cast sign

end MO166201

open MO166201 in
theorem OMA.solution : type_of% @OMA.S_mo_166201.main := by
  refine ⟨1, B, by decide, by decide, by decide, ?_, signature, ?_, spinor⟩
  · intro i
    exact ⟨(![-1, 245, 24010] : Vec ℤ) i, by fin_cases i <;> decide⟩
  · exact ⟨![49, -7, 1], by decide, by decide⟩
