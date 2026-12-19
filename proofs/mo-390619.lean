/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @jwr404 (upstream commit 86f953e10b2abeeb27242b9a8a5d5689619c3d5a).
Proof from @apullin (PR #186015, commit 3d60d8cc6d4ac42015dbb6beda60bfb55f771421).
Source: https://github.com/apullin/open-math-agents/blob/3d60d8cc6d4ac42015dbb6beda60bfb55f771421/proofs/mo-390619.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_390619

-- Problem: mo-390619
-- Credit: @apullin
-- The test algebra follows Tomasz Kania, There is no universal separable
-- Banach algebra, https://arxiv.org/abs/2511.04314.
-- The trace argument follows Johnson and Szankowski, Complementably universal
-- Banach spaces, II, sections 3–5, https://people.tamu.edu/~w-johnson/JoSz14.pdf.
-- The finite Walsh phase construction supplies the decay estimate directly.

noncomputable section
namespace Pairing390619

open TopologicalSpace

section Algebra
variable {B X : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
variable (p : X →ₗ[ℂ] B →L[ℂ] ℂ)

/-- The three non-scalar coordinates of the test algebra. -/
def N (_p : X →ₗ[ℂ] B →L[ℂ] ℂ) := B × X × ℂ

instance : NormedAddCommGroup (N p) := inferInstanceAs (NormedAddCommGroup (B × X × ℂ))
instance : NormedSpace ℂ (N p) := inferInstanceAs (NormedSpace ℂ (B × X × ℂ))
instance [CompleteSpace B] [CompleteSpace X] : CompleteSpace (N p) :=
  inferInstanceAs (CompleteSpace (B × X × ℂ))
instance [SeparableSpace B] [SeparableSpace X] : SeparableSpace (N p) :=
  inferInstanceAs (SeparableSpace (B × X × ℂ))

abbrev mulN (x y : N p) : N p :=
  let x : B × X × ℂ := x
  let y : B × X × ℂ := y
  (0, 0, p y.2.1 x.1)

instance ringN : NonUnitalRing (N p) where
  __ := (inferInstance : NormedAddCommGroup (N p)).toAddCommGroup
  mul := mulN p
  mul_assoc x y z := by
    change ((0, 0, p _ 0) : B × X × ℂ) = (0, 0, (p 0) _)
    simp
  zero_mul x := by change ((0, 0, p _ 0) : B × X × ℂ) = (0, 0, 0); simp
  mul_zero x := by change ((0, 0, (p 0) _) : B × X × ℂ) = (0, 0, 0); simp
  left_distrib x y z := by
    change ((0, 0, p (_ + _) _) : B × X × ℂ) = (0 + 0, 0 + 0, (p _) _ + (p _) _)
    simp
  right_distrib x y z := by
    change ((0, 0, p _ (_ + _)) : B × X × ℂ) = (0 + 0, 0 + 0, (p _) _ + (p _) _)
    simp

instance : IsScalarTower ℂ (N p) (N p) := by
  refine ⟨fun c x y => ?_⟩
  change ((0, 0, p _ (c • _)) : B × X × ℂ) = (c • 0, c • 0, c • p _ _)
  simp

instance : SMulCommClass ℂ (N p) (N p) := by
  refine ⟨fun c x y => ?_⟩
  change ((c • 0, c • 0, c • p _ _) : B × X × ℂ) = (0, 0, p (c • _) _)
  simp

abbrev A (p : X →ₗ[ℂ] B →L[ℂ] ℂ) := Unitization ℂ (N p)

def prodEquiv : A p ≃ WithLp 1 (ℂ × N p) :=
  (Unitization.addEquiv ℂ (N p)).toEquiv.trans (WithLp.equiv _ _).symm

theorem size_mulN (hp : ∀ x, ‖p x‖ ≤ ‖x‖) (x y : N p) :
    ‖mulN p x y‖ ≤ ‖x‖ * ‖y‖ := by
  let x' : B × X × ℂ := x
  let y' : B × X × ℂ := y
  change ‖((0, 0, p y'.2.1 x'.1) : B × X × ℂ)‖ ≤ ‖x'‖ * ‖y'‖
  simp only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  exact ((p y'.2.1).le_opNorm x'.1).trans <|
    mul_le_mul (hp _) le_rfl (norm_nonneg _) (norm_nonneg _) |>.trans <| by
      rw [mul_comm]
      gcongr
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)

-- The nilpotent ideal is not regular, so we equip the unitization with the sum norm.
instance [Fact (∀ x, ‖p x‖ ≤ ‖x‖)] : NormedRing (A p) where
  __ := (inferInstance : Ring (A p))
  norm z := ‖z.fst‖ + ‖z.snd‖
  toMetricSpace := MetricSpace.induced (prodEquiv p) (prodEquiv p).injective inferInstance
  dist_eq x y := by
    change dist (prodEquiv p x) (prodEquiv p y) = _
    rw [dist_eq_norm_neg_add]
    change ‖WithLp.toLp 1 (-x.fst + y.fst, -x.snd + y.snd)‖ = _
    rw [WithLp.prod_norm_eq_add (by simp : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp
  norm_mul_le x y := by
    change ‖x.fst * y.fst‖ + ‖x.fst • y.snd + y.fst • x.snd + mulN p x.snd y.snd‖ ≤
      (‖x.fst‖ + ‖x.snd‖) * (‖y.fst‖ + ‖y.snd‖)
    calc
      _ ≤ ‖x.fst * y.fst‖ + (‖x.fst • y.snd‖ + ‖y.fst • x.snd‖ + ‖mulN p x.snd y.snd‖) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ _ := by
        rw [norm_mul, norm_smul, norm_smul]
        nlinarith [size_mulN p Fact.out x.snd y.snd]

variable [Fact (∀ x, ‖p x‖ ≤ ‖x‖)]

instance : NormedAlgebra ℂ (A p) where
  __ := (inferInstance : Algebra ℂ (A p))
  norm_smul_le c z := by
    change ‖c • z.fst‖ + ‖c • z.snd‖ ≤ ‖c‖ * (‖z.fst‖ + ‖z.snd‖)
    rw [norm_smul, norm_smul, mul_add]

theorem isom : Isometry (prodEquiv p) := Isometry.of_dist_eq fun _ _ => rfl

instance [CompleteSpace B] [CompleteSpace X] : CompleteSpace (A p) :=
  (isom p).isUniformInducing.completeSpace (by simpa using isComplete_univ)

instance [SeparableSpace B] [SeparableSpace X] : SeparableSpace (A p) := by
  let e := Equiv.toHomeomorphOfIsInducing (prodEquiv p) (isom p).isEmbedding.isInducing
  exact e.symm.surjective.denseRange.separableSpace e.symm.continuous

def src (b : B) : A p := ⟨0, ((b, 0, 0) : B × X × ℂ)⟩
def dst (x : X) : A p := ⟨0, ((0, x, 0) : B × X × ℂ)⟩
def mark : A p := ⟨0, ((0, 0, 1) : B × X × ℂ)⟩

omit [Fact (∀ x, ‖p x‖ ≤ ‖x‖)] in
theorem mul_src_dst (b : B) (x : X) : src p b * dst p x = p x b • mark p := by
  rw [show src p b * dst p x = Unitization.inr (mulN p (b, 0, 0) (0, x, 0)) by
    exact (Unitization.inr_mul _ _ _).symm]
  apply Unitization.ext
  · change (0 : ℂ) = p x b * 0
    simp
  · show ((0, 0, p x b) : B × X × ℂ) = (p x b) • ((0, 0, 1) : B × X × ℂ)
    exact (show ((0, 0, p x b) : B × X × ℂ) = (p x b) • (0, 0, 1) by simp)

theorem norm_src (b : B) : ‖src p b‖ = ‖b‖ := by
  change ‖(0 : ℂ)‖ + ‖((b, 0, 0) : B × X × ℂ)‖ = _
  simp [Prod.norm_def, norm_nonneg]

theorem norm_dst (x : X) : ‖dst p x‖ = ‖x‖ := by
  change ‖(0 : ℂ)‖ + ‖((0, x, 0) : B × X × ℂ)‖ = _
  simp [Prod.norm_def, norm_nonneg]

theorem norm_mark : ‖mark p‖ = 1 := by
  change ‖(0 : ℂ)‖ + ‖((0, 0, 1) : B × X × ℂ)‖ = _
  simp [Prod.norm_def]

def srcLin : B →ₗ[ℂ] A p :=
  (Unitization.inrHom ℂ ℂ (N p)).comp
    (show B →ₗ[ℂ] N p from LinearMap.inl ℂ B (X × ℂ))

def dstLin : X →ₗ[ℂ] A p :=
  (Unitization.inrHom ℂ ℂ (N p)).comp
    (show X →ₗ[ℂ] N p from (LinearMap.inr ℂ B (X × ℂ)).comp (LinearMap.inl ℂ X ℂ))

omit [Fact (∀ x, ‖p x‖ ≤ ‖x‖)] in
@[simp] theorem srcLin_apply (b : B) : srcLin p b = src p b := rfl
omit [Fact (∀ x, ‖p x‖ ≤ ‖x‖)] in
@[simp] theorem dstLin_apply (x : X) : dstLin p x = dst p x := rfl
end Algebra
end Pairing390619

noncomputable section
namespace Rows390619
open scoped BigOperators
open Finset

def avg {I E : Type} [Fintype I] [AddCommMonoid E] [Module ℂ E] (f : I → E) : E :=
  (Fintype.card I : ℂ)⁻¹ • ∑ i, f i

theorem avg_congr {I E : Type} [Fintype I] [AddCommMonoid E] [Module ℂ E]
    {f g : I → E} (h : ∀ i, f i = g i) : avg f = avg g := congrArg avg (funext h)

@[simp] theorem avg_const {I E : Type} [Fintype I] [Nonempty I] [AddCommMonoid E]
    [Module ℂ E] (a : E) : avg (fun _ : I => a) = a := by
  have h : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, h]

@[simp] theorem avg_add {I E : Type} [Fintype I] [AddCommMonoid E] [Module ℂ E]
    (f g : I → E) : avg (fun i => f i + g i) = avg f + avg g := by
  simp [avg, sum_add_distrib, smul_add]

@[simp] theorem avg_sub {I E : Type} [Fintype I] [AddCommGroup E] [Module ℂ E]
    (f g : I → E) : avg (fun i => f i - g i) = avg f - avg g := by
  simp [avg, sum_sub_distrib, smul_sub]

theorem avg_smul {I E : Type} [Fintype I] [AddCommMonoid E] [Module ℂ E]
    (z : ℂ) (f : I → E) : avg (fun i => z • f i) = z • avg f := by
  simp only [avg, ← Finset.smul_sum, smul_comm z]

theorem avg_map {I E F : Type} [Fintype I] [AddCommMonoid E] [Module ℂ E]
    [AddCommMonoid F] [Module ℂ F] (T : E →ₗ[ℂ] F) (f : I → E) :
    T (avg f) = avg (fun i => T (f i)) := by simp [avg]

theorem avg_prod {I J E : Type} [Fintype I] [Fintype J] [AddCommMonoid E] [Module ℂ E]
    (f : I × J → E) : avg f = avg (fun i => avg (fun j => f (i, j))) := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul, mul_inv_rev, Fintype.sum_prod_type,
    ← Finset.smul_sum, smul_smul, mul_comm]

theorem avg_swap {I J E : Type} [Fintype I] [Fintype J] [AddCommMonoid E] [Module ℂ E]
    (f : I → J → E) : avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  simp only [avg, ← Finset.smul_sum, smul_smul]
  rw [mul_comm, Finset.sum_comm]

theorem avg_mul_prod {I J : Type} [Fintype I] [Fintype J] (f : I → ℂ) (g : J → ℂ) :
    avg (fun p : I × J => f p.1 * g p.2) = avg f * avg g := by
  rw [avg_prod]
  simp only [← smul_eq_mul, avg_smul]
  change avg (fun i => f i * avg g) = avg f * avg g
  rw [mul_comm (avg f), ← smul_eq_mul (avg g), ← avg_smul (avg g) f]
  apply avg_congr
  intro i
  exact mul_comm _ _

theorem avg_norm_le {I E : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : I → E} {R : ℝ} (h : ∀ i, ‖f i‖ ≤ R) : ‖avg f‖ ≤ R := by
  have hc : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [avg, norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i, ‖f i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ _ : I, R :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)
    _ = R := by simp [hc.ne']

def sign (b : Bool) : ℂ := if b then -1 else 1

theorem sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

@[simp] theorem sign_norm (b : Bool) : ‖sign b‖ = 1 := by cases b <;> simp [sign]

def cell (p q : Bool × Bool) : ℂ :=
  sign (p.1 && q.1) * sign (p.2 && q.2)

theorem cell_sq (p q : Bool × Bool) : cell p q * cell p q = 1 := by
  unfold cell
  rw [mul_mul_mul_comm, sign_sq, sign_sq, mul_one]

@[simp] theorem cell_norm (p q : Bool × Bool) : ‖cell p q‖ = 1 := by simp [cell]

theorem avg_cell (q r : Bool × Bool) :
    avg (fun p => cell p q * cell p r) = if q = r then 1 else 0 := by
  rw [avg_prod]
  rcases q with ⟨a,b⟩
  rcases r with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [avg, Fintype.sum_bool, cell, sign, Prod.mk.injEq]

abbrev bits : ℕ → Type
  | 0 => Unit
  | k + 1 => (Bool × Bool) × bits k

instance bitsFinite : (k : ℕ) → Fintype (bits k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => @instFintypeProd _ _ inferInstance (bitsFinite k)

instance bitsNonempty : (k : ℕ) → Nonempty (bits k)
  | 0 => inferInstanceAs (Nonempty Unit)
  | k+1 => ⟨((false, false), Classical.choice (bitsNonempty k))⟩

instance bitsDecidable : (k : ℕ) → DecidableEq (bits k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k+1 => by
    letI := bitsDecidable k
    exact inferInstanceAs (DecidableEq ((Bool × Bool) × bits k))

def pairBits (k : ℕ) : bits (k+1) ≃ (Bool × Bool) × bits k := Equiv.refl _

instance : Countable (Σ k, bits k) := inferInstance

theorem avg_bits_succ {E : Type} [AddCommMonoid E] [Module ℂ E]
    (k : ℕ) (f : bits (k+1) → E) :
    avg f = avg (fun p : Bool × Bool => avg (fun i : bits k => f ((pairBits k).symm (p, i)))) := by
  exact avg_prod (I := Bool × Bool) (J := bits k) f

def char : (k : ℕ) → bits k → bits k → ℂ
  | 0, _, _ => 1
  | k+1, p, q => cell p.1 q.1 * char k p.2 q.2

@[simp] theorem char_norm (k : ℕ) (i j : bits k) : ‖char k i j‖ = 1 := by
  induction k with
  | zero => simp [char]
  | succ k ih => simp [char, ih]

theorem avg_char (k : ℕ) (i j : bits k) :
    avg (fun x => char k x i * char k x j) = if i = j then 1 else 0 := by
  classical
  induction k with
  | zero =>
    have : i = j := Unit.ext _ _
    simp [char, this]
  | succ k ih =>
    obtain ⟨a, i⟩ := (show (Bool × Bool) × bits k from i)
    obtain ⟨b, j⟩ := (show (Bool × Bool) × bits k from j)
    change avg (fun x : (Bool × Bool) × bits k =>
      (cell x.1 a * char k x.2 i) * (cell x.1 b * char k x.2 j)) =
      if ((a,i) : (Bool × Bool) × bits k) = (b,j) then 1 else 0
    rw [show (fun x : (Bool × Bool) × bits k =>
      (cell x.1 a * char k x.2 i) * (cell x.1 b * char k x.2 j)) =
        (fun x => (cell x.1 a * cell x.1 b) * (char k x.2 i * char k x.2 j)) by
          funext x; ring]
    rw [avg_mul_prod (fun p => cell p a * cell p b)
      (fun x => char k x i * char k x j), avg_cell, ih]
    by_cases h₁ : a = b <;> by_cases h₂ : i = j <;> simp [h₁, h₂]

theorem char_symm (k : ℕ) (i j : bits k) : char k i j = char k j i := by
  induction k with
  | zero => rfl
  | succ k ih => simp [char, ih, cell, Bool.and_comm]

abbrev Tag := Fin 5 → Bool

def slot (k : ℕ) : Fin 5 := ⟨k % 5, by omega⟩

-- One of the five phase bits is used at each successive pair of coordinates.
def phase : (k : ℕ) → Tag → bits k → ℂ
  | 0, _, _ => 1
  | k+1, t, p => sign (t (slot k) && p.1.1 && p.1.2) * phase k t p.2

@[simp] theorem phase_norm (k : ℕ) (t : Tag) (i : bits k) : ‖phase k t i‖ = 1 := by
  induction k with
  | zero => simp [phase]
  | succ k ih => simp [phase, ih]

theorem phase_sq (k : ℕ) (t : Tag) (i : bits k) : phase k t i * phase k t i = 1 := by
  induction k with
  | zero => simp [phase]
  | succ k ih => rw [phase, mul_mul_mul_comm, sign_sq, ih, mul_one]

theorem quadratic_cell (a b : Bool) (r s : Bool × Bool) :
    ‖avg (fun p => (cell p r * cell p s) *
        (sign (a && p.1 && p.2) * sign (b && p.1 && p.2)))‖
      ≤ if a = b then 1 else (1/2 : ℝ) := by
  by_cases hab : a = b
  · rw [if_pos hab]
    exact avg_norm_le (by intro p; simp)
  · rw [if_neg hab, avg_prod]
    rcases r with ⟨r₁,r₂⟩
    rcases s with ⟨s₁,s₂⟩
    cases a <;> cases b <;> simp at hab
    all_goals cases r₁ <;> cases r₂ <;> cases s₁ <;> cases s₂ <;>
      norm_num [avg, Fintype.sum_bool, cell, sign, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_mul,
        ← Complex.ofReal_inv, Complex.norm_real]

theorem quadratic_aux (k : ℕ) (t u : Tag) (r s : bits k) (q : Fin 5)
    (hq : t q ≠ u q) :
    ‖avg (fun i => (char k i r * char k i s) * (phase k t i * phase k u i))‖
      ≤ (1/2 : ℝ) ^ ((k + (4-q.val)) / 5) := by
  induction k with
  | zero =>
    have he : (4-q.val) / 5 = 0 := by omega
    simp [char, phase, he]
  | succ k ih =>
    let R : (Bool × Bool) × bits k := r
    let S : (Bool × Bool) × bits k := s
    have e : (fun i : bits (k+1) =>
        (char (k+1) i r * char (k+1) i s) * (phase (k+1) t i * phase (k+1) u i)) =
        (fun p : (Bool × Bool) × bits k =>
          ((cell p.1 R.1 * cell p.1 S.1) *
            (sign (t (slot k) && p.1.1 && p.1.2) * sign (u (slot k) && p.1.1 && p.1.2))) *
          ((char k p.2 R.2 * char k p.2 S.2) * (phase k t p.2 * phase k u p.2))) := by
      funext p
      simp only [R, S, char, phase]
      ring
    rw [e, avg_mul_prod
      (fun p => (cell p R.1 * cell p S.1) *
        (sign (t (slot k) && p.1 && p.2) * sign (u (slot k) && p.1 && p.2)))
      (fun i => (char k i R.2 * char k i S.2) * (phase k t i * phase k u i)), norm_mul]
    apply (mul_le_mul_of_nonneg_right (quadratic_cell _ _ _ _) (norm_nonneg _)).trans
    apply (mul_le_mul_of_nonneg_left (ih R.2 S.2) (by split <;> norm_num)).trans
    by_cases h : slot k = q
    · have he : (k+1+(4-q.val))/5 = (k+(4-q.val))/5 + 1 := by
        have hh : k % 5 = q.val := congrArg Fin.val h
        omega
      rw [h, if_neg hq, he, pow_succ, mul_comm]
    · have he : (k+1+(4-q.val))/5 = (k+(4-q.val))/5 := by
        have hh : k % 5 ≠ q.val := fun h' => h (Fin.ext h')
        omega
      rw [he]
      apply mul_le_of_le_one_left (by positivity)
      split <;> norm_num

def decay (k : ℕ) : ℝ := (1/2) ^ (k / 5)

theorem quadratic (k : ℕ) (t u : Tag) (r s : bits k) (h : t ≠ u) :
    ‖avg (fun i => (char k i r * char k i s) * (phase k t i * phase k u i))‖
      ≤ decay k := by
  obtain ⟨q, hq⟩ := Function.ne_iff.mp h
  refine (quadratic_aux k t u r s q hq).trans ?_
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

end Rows390619

noncomputable section
namespace Rows390619
open scoped BigOperators

abbrev Label := (Bool × Bool) × (Bool × Bool)
abbrev Col (k : ℕ) := Label × bits k

def labChar (l r : Label) : ℂ := cell l.1 r.1 * cell l.2 r.2

@[simp] theorem labChar_norm (l r : Label) : ‖labChar l r‖ = 1 := by simp [labChar]

theorem labChar_sq (l r : Label) : labChar l r * labChar l r = 1 := by
  rw [labChar, mul_mul_mul_comm, cell_sq, cell_sq, mul_one]

theorem cell_symm (p q : Bool × Bool) : cell p q = cell q p := by simp [cell, Bool.and_comm]

theorem avg_lab (l m : Label) :
    avg (fun r => labChar l r * labChar m r) = if l = m then 1 else 0 := by
  simp only [labChar, cell_symm l.1, cell_symm l.2, cell_symm m.1, cell_symm m.2,
    mul_mul_mul_comm (cell _ l.1)]
  rw [avg_mul_prod (fun p => cell p l.1 * cell p m.1)
    (fun p => cell p l.2 * cell p m.2), avg_cell, avg_cell]
  rcases l with ⟨l, l'⟩
  rcases m with ⟨m, m'⟩
  by_cases h : l = m <;> by_cases h' : l' = m' <;> simp [h, h']

def tag (e : Bool) (r : Label) : Tag := ![r.1.1, r.1.2, r.2.1, r.2.2, e]

theorem tag_extra (e : Bool) (r : Label) : tag e r 4 = e := rfl

theorem tag_label {e f : Bool} {r s : Label} (h : tag e r = tag f s) : r = s := by
  have h₀ : r.1.1 = s.1.1 := congrFun h 0
  have h₁ : r.1.2 = s.1.2 := congrFun h 1
  have h₂ : r.2.1 = s.2.1 := congrFun h 2
  have h₃ : r.2.2 = s.2.2 := congrFun h 3
  exact Prod.ext (Prod.ext h₀ h₁) (Prod.ext h₂ h₃)

theorem sign_xor (a b : Bool) : sign a * sign b = sign (xor a b) := by
  cases a <;> cases b <;> norm_num [sign]

theorem phase_xor (k : ℕ) (a b : Tag) (i : bits k) :
    phase k a i * phase k b i = phase k (fun j => xor (a j) (b j)) i := by
  induction k with
  | zero => simp [phase]
  | succ k ih =>
    rw [phase, phase, phase, mul_mul_mul_comm, ih, sign_xor]
    congr 2
    generalize a (slot k) = t
    generalize b (slot k) = u
    generalize i.1.1 = x
    generalize i.1.2 = y
    cases t <;> cases u <;> cases x <;> cases y <;> rfl

theorem phase_tag_prod (k : ℕ) (e f : Bool) (r : Label) (i : bits k) :
    phase k (tag e r) i * phase k (tag f r) i =
      phase k (![false, false, false, false, xor e f]) i := by
  rw [phase_xor]
  congr 2
  funext j
  fin_cases j <;> simp [tag]

def row (k : ℕ) (l : Label) (e : Bool) (i : bits k) (c : Col k) : ℂ :=
  labChar l c.1 * (char k i c.2 * phase k (tag e c.1) i)

@[simp] theorem row_norm (k : ℕ) (l : Label) (e : Bool) (i : bits k) (c : Col k) :
    ‖row k l e i c‖ = 1 := by simp [row]

theorem row_gram (k : ℕ) (l m : Label) (e f : Bool) (i h : bits k)
    (hf : e = f ∨ l ≠ m) :
    avg (fun c => row k l e i c * row k m f h c) = if l = m ∧ i = h then 1 else 0 := by
  rw [avg_prod]
  have fac (r : Label) :
      avg (fun j => row k l e i (r,j) * row k m f h (r,j)) =
        (labChar l r * labChar m r * (phase k (tag e r) i * phase k (tag f r) h)) *
          avg (fun j => char k i j * char k h j) := by
    rw [← smul_eq_mul, ← avg_smul]
    apply avg_congr
    intro j
    simp only [smul_eq_mul, row]
    ring
  simp_rw [fac, char_symm k i, char_symm k h, avg_char]
  by_cases hi : i = h
  · subst h
    simp only [if_true, and_true, mul_one]
    rcases hf with h | h
    · subst f
      simp only [phase_sq, mul_one, avg_lab]
    · simp only [phase_tag_prod, if_neg h]
      let z := phase k (![false, false, false, false, xor e f]) i
      calc
        _ = z • avg (fun r => labChar l r * labChar m r) := by
          rw [← avg_smul]
          apply avg_congr
          intro r
          exact mul_comm _ _
        _ = 0 := by simp [avg_lab, h]
  · simp [hi]

theorem row_kernel_eq (k : ℕ) (l : Label) (e : Bool) (i : bits k)
    (r : Label) (j h : bits k) :
    row k l e i (r,j) * row k l e i (r,h) = char k i j * char k i h := by
  rw [row, row, mul_mul_mul_comm, labChar_sq, one_mul, mul_mul_mul_comm, phase_sq, mul_one]

theorem norm_avg_row_kernel (k : ℕ) (l : Label) (e : Bool) (c d : Col k) (h : c.1 ≠ d.1) :
    ‖avg (fun i => row k l e i c * row k l e i d)‖ ≤ decay k := by
  calc
    _ = ‖(labChar l c.1 * labChar l d.1) *
        avg (fun i => (char k i c.2 * char k i d.2) *
          (phase k (tag e c.1) i * phase k (tag e d.1) i))‖ := by
      congr 1
      rw [← smul_eq_mul, ← avg_smul]
      apply avg_congr
      intro i
      simp only [smul_eq_mul, row]
      ring
    _ ≤ _ := by
      simp only [norm_mul, labChar_norm, one_mul]
      apply quadratic
      exact fun he => h (tag_label he)

def uLab (b : Bool) : Label := ((false,b),(false,false))
def vLab (b : Bool) (q : Bool × Bool) : Label := ((true,b),q)

def upper (k : ℕ) (b : Bool) (i : bits k) (c : Col k) : ℂ :=
  row k (uLab b) true i c

def lower (k : ℕ) (b : Bool) (i : bits (k+1)) (c : Col k) : ℂ :=
  row k (vLab b i.1) false i.2 c

@[simp] theorem upper_norm (k : ℕ) (b : Bool) (i : bits k) (c : Col k) :
    ‖upper k b i c‖ = 1 := row_norm ..
@[simp] theorem lower_norm (k : ℕ) (b : Bool) (i : bits (k+1)) (c : Col k) :
    ‖lower k b i c‖ = 1 := row_norm ..

theorem upper_gram (k : ℕ) (a b : Bool) (i j : bits k) :
    avg (fun c => upper k a i c * upper k b j c) = if a = b ∧ i = j then 1 else 0 := by
  simpa [upper, uLab] using row_gram k (uLab a) (uLab b) true true i j (Or.inl rfl)

theorem lower_gram (k : ℕ) (a b : Bool) (i j : bits (k+1)) :
    avg (fun c => lower k a i c * lower k b j c) = if a = b ∧ i = j then 1 else 0 := by
  simpa [lower, vLab, Prod.mk.injEq, Prod.ext_iff, and_assoc] using
    row_gram k (vLab a i.1) (vLab b j.1) false false i.2 j.2 (Or.inl rfl)

@[simp] theorem upper_lower_gram (k : ℕ) (a b : Bool) (i : bits k) (j : bits (k+1)) :
    avg (fun c => upper k a i c * lower k b j c) = 0 := by
  have hn : uLab a ≠ vLab b j.1 := by simp [uLab, vLab]
  simpa [upper, lower, hn] using
    row_gram k (uLab a) (vLab b j.1) true false i j.2 (Or.inr hn)

@[simp] theorem lower_upper_gram (k : ℕ) (a b : Bool) (i : bits (k+1)) (j : bits k) :
    avg (fun c => lower k a i c * upper k b j c) = 0 := by
  simpa only [mul_comm (lower k a i _)] using upper_lower_gram k b a j i

-- The two row families have the same normalized diagonal kernel.
theorem kernel_gap (k : ℕ) (a b : Bool) (c d : Col k) :
    ‖avg (fun i => upper k a i c * upper k a i d) -
        avg (fun i => lower k b i c * lower k b i d)‖ ≤ 2 * decay k := by
  rw [avg_bits_succ k (fun i => lower k b i c * lower k b i d)]
  rcases c with ⟨r,j⟩
  rcases d with ⟨s,h⟩
  by_cases h₁ : r = s
  · subst s
    simp only [upper, lower, pairBits, row_kernel_eq, Equiv.refl_symm, Equiv.refl_apply, avg_const,
      sub_self, norm_zero]
    unfold decay
    positivity
  · refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (norm_avg_row_kernel k _ _ _ _ h₁)
      (avg_norm_le fun q => norm_avg_row_kernel k (vLab b q) false _ _ h₁)

theorem adjacent_kernel (k : ℕ) (a : Bool) (c : Col k) (d : Col (k+1)) :
    ‖avg (fun i => lower k a i c * upper (k+1) a i d)‖ ≤ decay k := by
  rw [avg_bits_succ]
  apply avg_norm_le
  intro q
  have he :
      (fun i : bits k => lower k a ((pairBits k).symm (q,i)) c *
          upper (k+1) a ((pairBits k).symm (q,i)) d) =
        fun i =>
          (labChar (vLab a q) c.1 * labChar (uLab a) d.1 *
            (cell q d.2.1 * sign (tag true d.1 (slot k) && q.1 && q.2))) *
          ((char k i c.2 * char k i d.2.2) *
            (phase k (tag false c.1) i * phase k (tag true d.1) i)) := by
    funext i
    have hp : (pairBits k).symm (q,i) = (q,i) := rfl
    rw [hp]
    simp only [lower, upper, row]
    change (_ * (char k i c.2 * _)) * (_ * (char (k+1) (q,i) d.2 * _)) = _
    rw [char, phase]
    ring
  rw [he]
  change ‖avg (fun i : bits k =>
    (labChar (vLab a q) c.1 * labChar (uLab a) d.1 *
      (cell q d.2.1 * sign (tag true d.1 (slot k) && q.1 && q.2))) •
    ((char k i c.2 * char k i d.2.2) *
      (phase k (tag false c.1) i * phase k (tag true d.1) i)))‖ ≤ _
  rw [avg_smul, norm_smul]
  simp only [norm_mul, labChar_norm, cell_norm, sign_norm, mul_one, one_mul]
  apply quadratic
  intro ht
  have h : false = true := congrFun ht 4
  cases h

end Rows390619

noncomputable section
namespace Rows390619
open scoped ENNReal
open TopologicalSpace

abbrev Coord := Σ n, Col n
abbrev Z := lp (fun _ : Coord => ℂ) ∞
abbrev Branch := ℕ → Bool

-- Each vector uses the lower rows of one block and the upper rows of the next.
def valY (k : ℕ) (a : Bool) (i : bits (k+1)) (j : Coord) : ℂ :=
  if h : j.1 = k then lower k a i (h ▸ j.2)
  else if h : j.1 = k+1 then upper (k+1) a i (h ▸ j.2)
  else 0

@[simp] theorem valY_low (k : ℕ) (a : Bool) (i : bits (k+1)) (c : Col k) :
    valY k a i ⟨k,c⟩ = lower k a i c := by simp [valY]

@[simp] theorem valY_high (k : ℕ) (a : Bool) (i : bits (k+1)) (c : Col (k+1)) :
    valY k a i ⟨k+1,c⟩ = upper (k+1) a i c := by simp [valY]

theorem valY_off (k n : ℕ) (a : Bool) (i : bits (k+1)) (c : Col n)
    (h₁ : n ≠ k) (h₂ : n ≠ k+1) :
    valY k a i ⟨n,c⟩ = 0 := by simp [valY, h₁, h₂]

theorem valY_bound (k : ℕ) (a : Bool) (i : bits (k+1)) (j : Coord) :
    ‖valY k a i j‖ ≤ 1 := by
  unfold valY
  split
  · simp
  · split <;> simp

def y (k : ℕ) (a : Bool) (i : bits (k+1)) : Z :=
  ⟨valY k a i, memℓp_infty ⟨1, by rintro _ ⟨j,rfl⟩; exact valY_bound k a i j⟩⟩

theorem norm_y (k : ℕ) (a : Bool) (i : bits (k+1)) : ‖y k a i‖ ≤ 1 :=
  lp.norm_le_of_forall_le (by norm_num) (valY_bound k a i)

def leftSpan (s : Branch) : Submodule ℂ Z :=
  Submodule.span ℂ (Set.range (fun j : Σ n, bits (n+1) => y j.1 (s j.1) j.2))

def Left (s : Branch) : Submodule ℂ Z := (leftSpan s).topologicalClosure

instance (s : Branch) : NormedAddCommGroup (Left s) := Submodule.normedAddCommGroup (Left s)
instance (s : Branch) : NormedSpace ℂ (Left s) := Submodule.normedSpace (Left s)

def ly (s : Branch) (k : ℕ) (i : bits (k+1)) : Left s :=
  ⟨y k (s k) i, (leftSpan s).le_topologicalClosure (Submodule.subset_span ⟨⟨k,i⟩,rfl⟩)⟩

theorem norm_ly (s : Branch) (k : ℕ) (i : bits (k+1)) : ‖ly s k i‖ ≤ 1 :=
  norm_y ..

instance (s : Branch) : CompleteSpace (Left s) :=
  (leftSpan s).isClosed_topologicalClosure.isComplete.completeSpace_coe

instance (s : Branch) : SeparableSpace (Left s) := by
  have h : (Set.range (fun j : Σ n, bits (n+1) => y j.1 (s j.1) j.2)).Countable :=
    Set.countable_range _
  exact h.isSeparable.span.closure.separableSpace

def zEval (j : Coord) : Z →L[ℂ] ℂ := lp.evalCLM ℂ _ ∞ j

theorem zEval_apply (j : Coord) (z : Z) : zEval j z = z j := rfl

def lEval (s : Branch) (j : Coord) : Left s →L[ℂ] ℂ :=
  (zEval j).comp (Left s).subtypeL

def rightSpan (s : Branch) : Submodule ℂ (Left s →L[ℂ] ℂ) :=
  Submodule.span ℂ (Set.range (lEval s))

def Right (s : Branch) : Submodule ℂ (Left s →L[ℂ] ℂ) := (rightSpan s).topologicalClosure

instance (s : Branch) : NormedAddCommGroup (Right s) := Submodule.normedAddCommGroup (Right s)

instance (s : Branch) : NormedSpace ℂ (Right s) where
  __ := (Right s).module
  norm_smul_le c x := ContinuousLinearMap.opNorm_smul_le c (x : Left s →L[ℂ] ℂ)

instance (s : Branch) : CompleteSpace (Right s) :=
  (rightSpan s).isClosed_topologicalClosure.isComplete.completeSpace_coe

theorem sepSpan {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
    (h : S.Countable) : SeparableSpace (Submodule.span ℂ S).topologicalClosure :=
  h.isSeparable.span.closure.separableSpace

set_option maxHeartbeats 1200000 in
instance (s : Branch) : SeparableSpace (Right s) := by
  change SeparableSpace (Submodule.span ℂ (Set.range (lEval s))).topologicalClosure
  exact sepSpan (E := Left s →L[ℂ] ℂ) (Set.countable_range (lEval s))

def q (s : Branch) (j : Coord) : Right s :=
  ⟨lEval s j, (rightSpan s).le_topologicalClosure (Submodule.subset_span ⟨j,rfl⟩)⟩

theorem norm_q (s : Branch) (j : Coord) : ‖q s j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun b => by
    rw [one_mul]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (b : Z) j

def obs (s : Branch) (k : ℕ) (f : Col k → ℂ) : Right s :=
  avg (fun c => f c • q s ⟨k,c⟩)

theorem norm_obs (s : Branch) (k : ℕ) (f : Col k → ℂ) (h : ∀ c, ‖f c‖ ≤ 1) :
    ‖obs s k f‖ ≤ 1 := by
  unfold obs
  apply avg_norm_le (E := Right s) (I := Col k)
  intro c
  rw [norm_smul]
  exact mul_le_one₀ (h c) (norm_nonneg _) (norm_q ..)

def zObs (k : ℕ) (f : Col k → ℂ) : Z →L[ℂ] ℂ :=
  avg (fun c => f c • zEval ⟨k,c⟩)

theorem zObs_apply (k : ℕ) (f : Col k → ℂ) (z : Z) :
    zObs k f z = avg (fun c => f c * z ⟨k,c⟩) := by
  change (ContinuousLinearMap.apply ℂ ℂ z).toLinearMap (avg _) = _
  rw [avg_map]
  rfl

theorem obs_apply (s : Branch) (k : ℕ) (f : Col k → ℂ) (b : Left s) :
    ((obs s k f : Right s) : Left s →L[ℂ] ℂ) b = zObs k f b := by
  change ((ContinuousLinearMap.apply ℂ ℂ b).toLinearMap.comp (Right s).subtype)
    (avg _) = _
  rw [avg_map, zObs_apply]
  rfl

def hi (s : Branch) (k : ℕ) (a : Bool) (i : bits (k+1)) : Right s :=
  obs s (k+1) (upper (k+1) a i)
def lo (s : Branch) (k : ℕ) (a : Bool) (i : bits (k+1)) : Right s :=
  obs s k (lower k a i)

theorem norm_hi (s : Branch) (k : ℕ) (a : Bool) (i : bits (k+1)) : ‖hi s k a i‖ ≤ 1 :=
  norm_obs _ _ _ (fun c => (upper_norm _ _ _ c).le)

theorem hi_diag (k : ℕ) (a b : Bool) (i j : bits (k+1)) :
    zObs (k+1) (upper (k+1) a i) (y k b j) = if a = b ∧ i = j then 1 else 0 := by
  rw [zObs_apply]
  simp only [show ∀ c : Col (k+1), y k b j ⟨k+1,c⟩ = _ from valY_high k b j]
  exact upper_gram ..

theorem lo_diag (k : ℕ) (a b : Bool) (i j : bits (k+1)) :
    zObs k (lower k a i) (y k b j) = if a = b ∧ i = j then 1 else 0 := by
  rw [zObs_apply]
  simp only [show ∀ c : Col k, y k b j ⟨k,c⟩ = _ from valY_low k b j]
  exact lower_gram ..

theorem hi_off (k n : ℕ) (a b : Bool) (i : bits (k+1)) (j : bits (n+1)) (h : k ≠ n) :
    zObs (k+1) (upper (k+1) a i) (y n b j) = 0 := by
  rw [zObs_apply]
  by_cases hn : k+1 = n
  · subst n
    simp only [show ∀ c : Col (k+1), y (k+1) b j ⟨k+1,c⟩ = _ from valY_low (k+1) b j]
    exact upper_lower_gram ..
  · have hn' : k+1 ≠ n+1 := by omega
    simp [show ∀ c : Col (k+1), y n b j ⟨k+1,c⟩ = 0 from
      fun c => valY_off n (k+1) b j c hn hn']

theorem lo_off (k n : ℕ) (a b : Bool) (i : bits (k+1)) (j : bits (n+1)) (h : k ≠ n) :
    zObs k (lower k a i) (y n b j) = 0 := by
  rw [zObs_apply]
  by_cases hn : k = n+1
  · subst k
    simp only [show ∀ c : Col (n+1), y n b j ⟨n+1,c⟩ = _ from valY_high n b j]
    exact lower_upper_gram ..
  · simp [show ∀ c : Col k, y n b j ⟨k,c⟩ = 0 from
      fun c => valY_off n k b j c h hn]

theorem left_le_ker (s : Branch) (f : Z →L[ℂ] ℂ)
    (h : ∀ n i, f (y n (s n) i) = 0) : Left s ≤ LinearMap.ker f.toLinearMap := by
  unfold Left leftSpan
  apply Submodule.topologicalClosure_minimal _ _ f.isClosed_ker
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨n,i⟩,rfl⟩
  exact h n i

-- Either block recovers the same functional on the span and hence on its closure.
theorem hi_eq_lo (s : Branch) (k : ℕ) (a : Bool) (i : bits (k+1)) : hi s k a i = lo s k a i := by
  have h := left_le_ker s (zObs (k+1) (upper (k+1) a i) - zObs k (lower k a i)) (by
    intro n j
    change zObs (k+1) (upper (k+1) a i) (y n (s n) j) -
      zObs k (lower k a i) (y n (s n) j) = 0
    by_cases hn : k = n
    · subst n
      rw [hi_diag, lo_diag, sub_self]
    · rw [hi_off _ _ _ _ _ _ hn, lo_off _ _ _ _ _ _ hn, sub_zero])
  apply Subtype.val_injective
  ext b
  rw [hi, lo, obs_apply, obs_apply]
  exact sub_eq_zero.mp (h b.property)

theorem hi_zero (s : Branch) (k : ℕ) (a : Bool) (i : bits (k+1)) (hn : a ≠ s k) :
    hi s k a i = 0 := by
  have h := left_le_ker s (zObs (k+1) (upper (k+1) a i)) (by
    intro n j
    by_cases he : k = n
    · subst n
      simp only [hi_diag, hn, false_and, if_false]
    · exact hi_off _ _ _ _ _ _ he)
  apply Subtype.val_injective
  ext b
  rw [hi, obs_apply]
  exact h b.property

theorem hi_ly (s : Branch) (k : ℕ) (i : bits (k+1)) :
    ((hi s k (s k) i : Right s) : Left s →L[ℂ] ℂ) (ly s k i) = 1 := by
  rw [hi, obs_apply]
  change zObs (k+1) (upper (k+1) (s k) i) (y k (s k) i) = 1
  simp [hi_diag]

def delta (s : Branch) (k : ℕ) (c : Col (k+1)) : Left s :=
  avg (fun i => upper (k+1) (s k) i c • ly s k i) -
    avg (fun i => lower (k+1) (s (k+1)) i c • ly s (k+1) i)

theorem delta_apply (s : Branch) (k : ℕ) (c : Col (k+1)) (j : Coord) :
    ((delta s k c : Left s) : Z) j =
      avg (fun i => upper (k+1) (s k) i c * valY k (s k) i j) -
      avg (fun i => lower (k+1) (s (k+1)) i c * valY (k+1) (s (k+1)) i j) := by
  change (lEval s j).toLinearMap (_ - _) = _
  rw [map_sub, avg_map, avg_map]
  rfl

theorem decay_nonneg (k : ℕ) : 0 ≤ decay k := by unfold decay; positivity

theorem decay_mono {k n : ℕ} (h : k ≤ n) : decay n ≤ decay k := by
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  omega

theorem norm_delta (s : Branch) (k : ℕ) (c : Col (k+1)) : ‖delta s k c‖ ≤ 2 * decay k := by
  change ‖((delta s k c : Left s) : Z)‖ ≤ _
  apply lp.norm_le_of_forall_le (mul_nonneg (by norm_num) (decay_nonneg _))
  rintro ⟨n,j⟩
  rw [delta_apply]
  by_cases h₀ : n = k
  · subst n
    simp only [valY_low, valY_off (k+1) k _ _ _ (by omega) (by omega),
      mul_zero, avg_const, sub_zero]
    calc
      _ = ‖avg (fun i => lower k (s k) i j * upper (k+1) (s k) i c)‖ := by
        congr 1; apply avg_congr; intro i; exact mul_comm _ _
      _ ≤ decay k := adjacent_kernel ..
      _ ≤ _ := by linarith [decay_nonneg k]
  by_cases h₁ : n = k+1
  · subst n
    simp only [valY_high, valY_low]
    exact (kernel_gap (k+1) _ _ _ _).trans (by gcongr; exact decay_mono (by omega))
  by_cases h₂ : n = (k+1)+1
  · subst n
    simp only [valY_off k (k+1+1) _ _ _ (by omega) (by omega), mul_zero,
      avg_const, valY_high, zero_sub, norm_neg]
    exact (adjacent_kernel (k+1) _ _ _).trans
      ((decay_mono (Nat.le_succ k)).trans (by linarith [decay_nonneg k]))
  simp [valY_off _ _ _ _ _ h₀ h₁, valY_off _ _ _ _ _ h₁ h₂, decay_nonneg]

end Rows390619

noncomputable section
namespace Rows390619
open TopologicalSpace
open Pairing390619

section Obstruction
variable {U : Type} [NormedRing U] [NormedAlgebra ℂ U]

/-- Images of the two coordinates and of the distinguished scalar in a test algebra. -/
structure Model (U : Type) [NormedRing U] [NormedAlgebra ℂ U] (s : Branch) where
  l : Left s →L[ℂ] U
  r : Right s →L[ℂ] U
  e : U
  ne_zero : e ≠ 0
  law : ∀ (b : Left s) (x : Right s), l b * r x = (x.val b) • e

-- Use the vector from the first algebra and the functional from the second.
def traceMix {s t : Branch} (p : Model U s) (q' : Model U t) (k : ℕ) : U :=
  avg (fun i => p.l (ly s k i) * q'.r (hi t k (s k) i))

theorem trace_same {s : Branch} (p : Model U s) (k : ℕ) : traceMix p p k = p.e := by
  unfold traceMix
  trans avg (fun _ : bits (k+1) => p.e)
  · apply avg_congr
    intro i
    rw [p.law, hi_ly, one_smul]
  · exact avg_const _

theorem trace_zero {s t : Branch} (p : Model U s) (q' : Model U t) (k : ℕ) (h : s k ≠ t k) :
    traceMix p q' k = 0 := by
  unfold traceMix
  simp [fun i => hi_zero t k (s k) i h]

theorem trace_near {s t : Branch} (p : Model U s) (q' : Model U t)
    (k : ℕ) (h : s k = t k) (ε : ℝ)
    (hc : ∀ i, ‖p.l (ly s k i) - q'.l (ly t k i)‖ ≤ ε) :
    ‖traceMix p q' k - q'.e‖ ≤ ε * ‖q'.r‖ := by
  rw [← trace_same q' k]
  unfold traceMix
  rw [← avg_sub]
  apply avg_norm_le
  intro i
  rw [h, ← sub_mul]
  have hr : ‖q'.r (hi t k (t k) i)‖ ≤ ‖q'.r‖ := by
    exact ((q'.r).le_opNorm _).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_hi ..) (norm_nonneg q'.r))
  exact (norm_mul_le _ _).trans (mul_le_mul (hc i) hr (norm_nonneg _) ((norm_nonneg _).trans (hc i)))

def mulL (x : U) : U →ₗ[ℂ] U := (ContinuousLinearMap.mul ℂ U x).toLinearMap
def mulR (y : U) : U →ₗ[ℂ] U := ((ContinuousLinearMap.mul ℂ U).flip y).toLinearMap

theorem obs_swap {s t : Branch} (p : Model U s) (q' : Model U t)
    {I : Type} [Fintype I] (k : ℕ) (v : I → Left s) (f : I → Col k → ℂ) :
    avg (fun i => p.l (v i) * q'.r (obs t k (f i))) =
      avg (fun c => p.l (avg (fun i => f i c • v i)) * q'.r (q t ⟨k,c⟩)) := by
  calc
    _ = avg (fun i => avg (fun c => f i c • (p.l (v i) * q'.r (q t ⟨k,c⟩)))) := by
      apply avg_congr
      intro i
      change ((mulL (p.l (v i))).comp q'.r.toLinearMap)
        (avg (fun c => f i c • q t ⟨k,c⟩)) = _
      rw [avg_map]
      apply avg_congr
      intro c
      rw [map_smul]
      rfl
    _ = avg (fun c => avg (fun i => f i c • (p.l (v i) * q'.r (q t ⟨k,c⟩)))) :=
      avg_swap _
    _ = _ := by
      apply avg_congr
      intro c
      symm
      change ((mulR (q'.r (q t ⟨k,c⟩))).comp p.l.toLinearMap)
        (avg (fun i => f i c • v i)) = _
      rw [avg_map]
      apply avg_congr
      intro i
      rw [map_smul]
      rfl

theorem trace_step {s t : Branch} (p : Model U s) (q' : Model U t) (k : ℕ) :
    ‖traceMix p q' k - traceMix p q' (k+1)‖ ≤
      (2 * decay k) * (‖p.l‖ * ‖q'.r‖) := by
  have hs : traceMix p q' (k+1) =
      avg (fun i => p.l (ly s (k+1) i) * q'.r (lo t (k+1) (s (k+1)) i)) := by
    simp only [traceMix, hi_eq_lo]
  rw [hs, traceMix]
  unfold hi lo
  rw [obs_swap, obs_swap, ← avg_sub]
  apply avg_norm_le
  intro c
  rw [← sub_mul]
  have hmap : p.l (delta s k c) =
      p.l (avg (fun i => upper (k+1) (s k) i c • ly s k i)) -
      p.l (avg (fun i => lower (k+1) (s (k+1)) i c • ly s (k+1) i)) :=
    map_sub p.l _ _
  rw [← hmap]
  calc
    _ ≤ (‖p.l‖ * ‖delta s k c‖) * (‖q'.r‖ * ‖q t ⟨k+1,c⟩‖) :=
      (norm_mul_le _ _).trans (mul_le_mul (p.l.le_opNorm _) (q'.r.le_opNorm _)
        (norm_nonneg _) (by positivity))
    _ ≤ (‖p.l‖ * (2*decay k)) * (‖q'.r‖ * 1) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (norm_delta ..) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_q ..) (norm_nonneg _))
        (by positivity) (mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (decay_nonneg _)))
    _ = _ := by ring

def rate : ℝ := 15 / 16

theorem rate_nonneg : 0 ≤ rate := by norm_num [rate]
theorem rate_lt_one : rate < 1 := by norm_num [rate]

theorem decay_le_rate (k : ℕ) : decay k ≤ 2 * rate^k := by
  have hk : k = 5 * (k/5) + k%5 := by omega
  have hp : rate^k = rate^(5 * (k/5)) * rate^(k%5) := by
    conv_lhs => rw [hk, pow_add]
  have h : rate^(k%5) ≥ (1/2 : ℝ) :=
    (by norm_num [rate] : (1/2 : ℝ) ≤ rate^4).trans
      (pow_le_pow_of_le_one rate_nonneg rate_lt_one.le (by omega))
  calc
    decay k ≤ (rate^5)^(k/5) := pow_le_pow_left₀ (by norm_num) (by norm_num [rate]) _
    _ ≤ (rate^5)^(k/5) * (2 * rate^(k%5)) :=
      le_mul_of_one_le_right (pow_nonneg (pow_nonneg rate_nonneg _) _) (by linarith)
    _ = 2 * rate^k := by rw [← pow_mul, hp]; ring

theorem trace_telescope {s t : Branch} (p : Model U s) (q' : Model U t)
    (k m : ℕ) (h : k ≤ m) :
    ‖traceMix p q' k - traceMix p q' m‖ ≤
      (64 * (rate^k - rate^m)) * (‖p.l‖ * ‖q'.r‖) := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    have hstep := trace_step p q' m
    calc
      _ = ‖(traceMix p q' k - traceMix p q' m) +
          (traceMix p q' m - traceMix p q' (m+1))‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ (64 * (rate^k - rate^m)) * (‖p.l‖ * ‖q'.r‖) +
          (2 * decay m) * (‖p.l‖ * ‖q'.r‖) := add_le_add ih hstep
      _ ≤ (64 * (rate^k - rate^m)) * (‖p.l‖ * ‖q'.r‖) +
          (2 * (2*rate^m)) * (‖p.l‖ * ‖q'.r‖) := by
        gcongr
        exact decay_le_rate m
      _ = _ := by rw [pow_succ]; unfold rate; ring

theorem controls {s : Branch} (p : Model U s) :
    ∃ n : ℕ, ‖p.l‖ ≤ (n : ℝ)+1 ∧ ‖p.r‖ ≤ (n : ℝ)+1 ∧
      1 / ((n : ℝ)+1) ≤ ‖p.e‖ := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max ‖p.l‖ (max ‖p.r‖ ‖p.e‖⁻¹))
  have hl : ‖p.l‖ ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hr : ‖p.r‖ ≤ (n : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have he : ‖p.e‖⁻¹ ≤ (n : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  refine ⟨n, by linarith, by linarith, ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)]
  calc
    1 = ‖p.e‖⁻¹ * ‖p.e‖ := (inv_mul_cancel₀ (norm_ne_zero_iff.mpr p.ne_zero)).symm
    _ ≤ _ := by
      rw [mul_comm ‖p.e‖]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

instance : Uncountable Branch := by
  apply uncountable_iff_forall_not_surjective.mpr
  intro f h
  obtain ⟨n, hn⟩ := h (fun j => !(f j j))
  have hn' := congrFun hn n
  cases he : f n n <;> simp [he] at hn'

theorem no_models [SeparableSpace U] (p : ∀ s, Model U s) : False := by
  classical
  -- Work in one uncountable fiber so the comparison bounds are uniform.
  choose N hNl hNr hNe using fun s => controls (p s)
  have hunc : ∃ n, ¬ ( {s : Branch | N s = n}).Countable := by
    by_contra! h
    apply Set.not_countable_univ (α := Branch)
    apply (Set.countable_iUnion h).mono
    intro s _
    exact Set.mem_iUnion.mpr ⟨N s, rfl⟩
  obtain ⟨n, hn⟩ := hunc
  let S := {s : Branch | N s = n}
  let _ : Uncountable S := not_countable_iff.mp hn
  let C : ℝ := (n : ℝ)+1
  have hC : 0 < C := by dsimp [C]; positivity
  let ε : ℝ := 1 / (4 * C^2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1 / (128*C^3)) rate_lt_one
  have htail : 64 * rate^k * (C*C) < 1 / (2*C) := by
    calc
      _ < 64 * (1 / (128*C^3)) * (C*C) := by gcongr
      _ = _ := by field_simp; ring
  have htolerance : (2*ε) * C = 1 / (2*C) := by dsimp [ε]; field_simp; ring
  let d : ℕ → U := denseSeq U
  have hd : DenseRange d := denseRange_denseSeq U
  choose codePoint hcodePoint using fun (s : S) (i : bits (k+1)) =>
    hd.exists_dist_lt ((p s.val).l (ly s.val k i)) hε
  let code : S → (Fin (k+1) → Bool) × (bits (k+1) → ℕ) :=
    fun s => (fun j => s.val j, codePoint s)
  apply not_injective_uncountable_countable code
  intro s t hst
  by_contra hne
  have hval : s.val ≠ t.val := fun h => hne (Subtype.val_injective h)
  have hpre : ∀ j : Fin (k+1), s.val j = t.val j := fun j =>
    congrFun (congrArg Prod.fst hst) j
  have hpoint : ∀ i, codePoint s i = codePoint t i := fun i =>
    congrFun (congrArg Prod.snd hst) i
  have hdist : ∀ i, ‖(p s.val).l (ly s.val k i) - (p t.val).l (ly t.val k i)‖ ≤ 2*ε := by
    intro i
    rw [← dist_eq_norm]
    refine (dist_triangle _ (d (codePoint s i)) _).trans ?_
    have h₁ := hcodePoint s i
    have h₂ := hcodePoint t i
    rw [hpoint i] at h₁
    rw [hpoint i, dist_comm (d (codePoint t i))]
    linarith
  have hsN : N s.val = n := s.property
  have htN : N t.val = n := t.property
  have hl : ‖(p s.val).l‖ ≤ C := by simpa only [hsN] using hNl s.val
  have hr : ‖(p t.val).r‖ ≤ C := by simpa only [htN] using hNr t.val
  have he : 1 / C ≤ ‖(p t.val).e‖ := by simpa only [htN] using hNe t.val
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hval
  have hkm : k ≤ m := by
    by_contra! h
    exact hm (hpre ⟨m, by omega⟩)
  have hzero := trace_zero (p s.val) (p t.val) m hm
  have htel := trace_telescope (p s.val) (p t.val) k m hkm
  rw [hzero, sub_zero] at htel
  have hsmall : ‖traceMix (p s.val) (p t.val) k‖ < 1 / (2*C) := by
    refine (htel.trans ?_).trans_lt htail
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg rate_nonneg m)) (by norm_num))
      (mul_le_mul hl hr (norm_nonneg _) hC.le) (by positivity)
      (mul_nonneg (by norm_num) (pow_nonneg rate_nonneg _))
  have hnear := trace_near (p s.val) (p t.val) k (hpre ⟨k, by omega⟩) (2*ε) hdist
  have hclose : ‖traceMix (p s.val) (p t.val) k - (p t.val).e‖ ≤ 1/(2*C) := by
    rw [← htolerance]
    exact hnear.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  have hlarge := norm_le_insert (traceMix (p s.val) (p t.val) k) (p t.val).e
  have heq : 1 / C = 1 / (2*C) + 1 / (2*C) := by field_simp; ring
  linarith

abbrev form (s : Branch) : Right s →ₗ[ℂ] Left s →L[ℂ] ℂ := (Right s).subtype

instance (s : Branch) : Fact (∀ x, ‖form s x‖ ≤ ‖x‖) := ⟨fun _ => le_rfl⟩

set_option maxHeartbeats 1500000 in
def make_model (s : Branch)
    (φ : A (B := Left s) (X := Right s) (form s) →ₙₐ[ℂ] U) (hc : Continuous φ) (he : φ (mark (B := Left s) (X := Right s) (form s)) ≠ 0) : Model U s := by
  let T : A (B := Left s) (X := Right s) (form s) →L[ℂ] U :=
    ⟨{ toFun := φ, map_add' := map_add φ, map_smul' := map_smul φ }, hc⟩
  let L := (srcLin (B := Left s) (X := Right s) (form s)).mkContinuous 1 (by intro b; rw [srcLin_apply, one_mul, norm_src])
  let R := (dstLin (B := Left s) (X := Right s) (form s)).mkContinuous 1 (by intro x; rw [dstLin_apply, one_mul, norm_dst])
  refine ⟨T.comp L, T.comp R, φ (mark (B := Left s) (X := Right s) (form s)), he, fun b x => ?_⟩
  change φ (src (B := Left s) (X := Right s) (form s) b) * φ (dst (B := Left s) (X := Right s) (form s) x) = _
  rw [← map_mul φ, mul_src_dst, map_smul φ]
  rfl

end Obstruction
end Rows390619

open Rows390619 Pairing390619 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390619.main) := by
  classical
  rintro ⟨U, rU, aU, cU, sU, h⟩
  let _ : NormedRing U := rU
  let _ : NormedAlgebra ℂ U := aU
  let _ : TopologicalSpace.SeparableSpace U := sU
  have hh (s : Branch) : Nonempty (Model U s) := by
    obtain ⟨φ, c, hφ, hc, hb⟩ := h (A (B := Left s) (X := Right s) (form s))
    refine ⟨make_model s φ hφ ?_⟩
    intro he
    have hm := hb (mark (B := Left s) (X := Right s) (form s))
    rw [norm_mark, he, norm_zero, mul_one] at hm
    exact hc.not_ge hm
  exact no_models (fun s => Classical.choice (hh s))
