import OMAStatements.S_mo_239965

/-!
# Proof of `mo-239965`: Künneth Decomposition of the Relative Diagonal of a Projective Bundle

Purely constructive proof (zero `Classical.choice`) over any commutative ring `R` and rank `r ≥ 1`:
- Section 0: Basic `CommRing` helper lemmas (using only `Mathlib.Algebra.Ring.Defs`).
- Section 1: `finSum` algebra lemmas.
- Section 2: Constructive projective bundle algebra `ModPoly R r c ≅ R[h]/(f(h))` via linear
  companion-shift `mulH`, and iterated construction `ModPoly (ModPoly R r c) r (π* c) ≅ A ⊗_R A`.
- Section 3: Universal proof of parts (a)–(f) for any realization of `A`, `A_2`, and Gysin pushforwards.
-/

namespace OMA.P_mo_239965

open OMA.S_mo_239965

/-! ### Section 0: Elementary `CommRing` Helpers -/

private theorem r_add_neg_cancel {R : Type} [CommRing R] (a : R) : a + -a = 0 := by
  rw [add_comm, neg_add_cancel]

private theorem r_eq_neg_left {R : Type} [CommRing R] {a b : R} (h : a + b = 0) : a = -b := by
  have h1 := congrArg (fun x => x + -b) h
  rw [add_assoc, r_add_neg_cancel, add_zero, zero_add] at h1
  exact h1

private theorem r_eq_neg_right {R : Type} [CommRing R] {a b : R} (h : a + b = 0) : b = -a := by
  rw [add_comm] at h; exact r_eq_neg_left h

private theorem r_neg_zero {R : Type} [CommRing R] : -(0 : R) = 0 :=
  (r_eq_neg_left (zero_add (0 : R))).symm

private theorem r_neg_neg {R : Type} [CommRing R] (a : R) : - -a = a :=
  (r_eq_neg_right (neg_add_cancel a)).symm

private theorem r_neg_add {R : Type} [CommRing R] (a b : R) : -(a + b) = -a + -b := by
  symm; apply r_eq_neg_left
  rw [add_assoc, ← add_assoc (-b), add_comm (-b) a, add_assoc a (-b), neg_add_cancel, add_zero, neg_add_cancel]

private theorem r_sub_zero {R : Type} [CommRing R] (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, r_neg_zero, add_zero]

private theorem r_zero_sub {R : Type} [CommRing R] (a : R) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private theorem r_sub_self {R : Type} [CommRing R] (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, r_add_neg_cancel]

private theorem r_sub_add_cancel {R : Type} [CommRing R] (a b : R) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

private theorem r_add_sub_cancel_right {R : Type} [CommRing R] (a b : R) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, r_add_neg_cancel, add_zero]

private theorem r_eq_sub_of_add_eq {R : Type} [CommRing R] {a b c : R} (h : a + c = b) : a = b - c := by
  rw [← h, r_add_sub_cancel_right]

private theorem r_sub_eq_zero_mp {R : Type} [CommRing R] {a b : R} (h : a - b = 0) : a = b := by
  have h1 := congrArg (fun x => x + b) h
  rw [r_sub_add_cancel, zero_add] at h1
  exact h1

private theorem r_sub_eq_zero_mpr {R : Type} [CommRing R] {a b : R} (h : a = b) : a - b = 0 := by
  rw [h, r_sub_self]

private theorem r_mul_neg {R : Type} [CommRing R] (a b : R) : a * -b = -(a * b) := by
  apply r_eq_neg_left
  rw [← mul_add, neg_add_cancel, mul_zero]

private theorem r_neg_mul {R : Type} [CommRing R] (a b : R) : -a * b = -(a * b) := by
  rw [mul_comm, r_mul_neg, mul_comm]

private theorem r_mul_sub {R : Type} [CommRing R] (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, r_mul_neg, ← sub_eq_add_neg]

private theorem r_sub_mul {R : Type} [CommRing R] (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, add_mul, r_neg_mul, ← sub_eq_add_neg]

private theorem r_pow_add {R : Type} [CommRing R] (a : R) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

/-! ### Section 1: Finite Sums over `Fin n` -/

private theorem finSum_congr {R : Type} [CommRing R] {n : Nat} {f g : Fin n → R}
    (h : ∀ i, f i = g i) : finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private theorem finSum_zero {R : Type} [CommRing R] (n : Nat) :
    finSum (fun _ : Fin n => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [finSum, ih, add_zero]

private theorem finSum_add {R : Type} [CommRing R] {n : Nat} (f g : Fin n → R) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp only [finSum, add_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [add_assoc, ← add_assoc (finSum (fun i => g i.castSucc)),
        add_comm (finSum (fun i => g i.castSucc)) (f (Fin.last m)),
        add_assoc (f (Fin.last m)), ← add_assoc]

private theorem finSum_neg {R : Type} [CommRing R] {n : Nat} (f : Fin n → R) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => simp only [finSum, r_neg_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), r_neg_add]

private theorem finSum_mul_left {R : Type} [CommRing R] {n : Nat} (a : R) (f : Fin n → R) :
    finSum (fun i => a * f i) = a * finSum f := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), mul_add]

private theorem finSum_mul_right {R : Type} [CommRing R] {n : Nat} (f : Fin n → R) (a : R) :
    finSum (fun i => f i * a) = finSum f * a := by
  induction n with
  | zero => simp only [finSum, zero_mul]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), add_mul]

private theorem finSum_comm {R : Type} [CommRing R] {m n : Nat} (f : Fin m → Fin n → R) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero n
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

private theorem finSum_ite_eq {R : Type} [CommRing R] {n : Nat} (j : Fin n) (f : Fin n → R) :
    finSum (fun i : Fin n => if i = j then f i else 0) = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    simp only [finSum]
    by_cases h : j.val < m
    · have hne : Fin.last m ≠ j := by
        intro heq; have hv := congrArg Fin.val heq; simp only [Fin.val_last] at hv; omega
      have hcast : ∀ i : Fin m, (i.castSucc = j) ↔ (i = ⟨j.val, h⟩) := by
        intro i; constructor
        · intro heq; apply Fin.ext; have hv := congrArg Fin.val heq; simpa only [Fin.val_castSucc] using hv
        · intro heq; apply Fin.ext; have hv := congrArg Fin.val heq; simpa only [Fin.val_castSucc] using hv
      have h1 : finSum (fun i : Fin m => if i.castSucc = j then f i.castSucc else 0) =
          finSum (fun i : Fin m => if i = ⟨j.val, h⟩ then f i.castSucc else 0) :=
        finSum_congr (fun i => by simp only [hcast i])
      rw [h1, ih ⟨j.val, h⟩ (fun i => f i.castSucc)]
      simp only [hne, ↓reduceIte, add_zero]
      congr 1
    · have hj : j = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
      subst hj
      have h0 : finSum (fun i : Fin m => if i.castSucc = Fin.last m then f i.castSucc else 0) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : R))]
        · exact finSum_zero m
        · intro i
          have hne : i.castSucc ≠ Fin.last m := by
            intro heq; have hv := congrArg Fin.val heq
            simp only [Fin.val_castSucc, Fin.val_last] at hv; omega
          simp only [hne, ↓reduceIte]
      rw [h0, zero_add]
      simp only [↓reduceIte]

private theorem finSum_ite_val_eq {R : Type} [CommRing R] {n : Nat} (k : Nat) (hk : k < n)
    (f : Fin n → R) :
    finSum (fun i : Fin n => if i.val = k then f i else 0) = f ⟨k, hk⟩ := by
  have h := finSum_ite_eq ⟨k, hk⟩ f
  rw [← h]
  apply finSum_congr
  intro i
  by_cases he : i = ⟨k, hk⟩
  · subst he; simp
  · have hne : i.val ≠ k := fun hv => he (Fin.ext hv)
    simp [he, hne]

private theorem finSum_succ_first {R : Type} [CommRing R] {n : Nat} (f : Fin (n + 1) → R) :
    finSum f = f ⟨0, Nat.zero_lt_succ n⟩ + finSum (fun i : Fin n => f i.succ) := by
  induction n with
  | zero =>
    simp only [finSum, zero_add, add_zero]
    rfl
  | succ m ih =>
    change finSum (fun i : Fin (m + 1) => f i.castSucc) + f (Fin.last (m + 1)) =
      f ⟨0, Nat.zero_lt_succ (m + 1)⟩ +
      (finSum (fun i : Fin m => f i.castSucc.succ) + f (Fin.last m).succ)
    rw [ih (fun i => f i.castSucc), add_assoc]
    rfl

private theorem finSum_cast {R : Type} [CommRing R] {m n : Nat} (h : m = n) (f : Fin n → R) :
    finSum (fun i : Fin m => f ⟨i.val, h ▸ i.isLt⟩) = finSum f := by
  subst h
  exact finSum_congr (fun _ => rfl)

private theorem finSum_split_lt {R : Type} [CommRing R] {n : Nat} (k : Nat) (hk : k ≤ n)
    (f : Fin n → R) :
    finSum f =
      finSum (fun i : Fin k => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) +
      finSum (fun j : Fin (n - k) => f ⟨k + j.val, by omega⟩) := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [finSum, add_zero]
  | succ m ih =>
    by_cases hkm : k ≤ m
    · change finSum (fun i : Fin m => f i.castSucc) + f (Fin.last m) = _
      rw [ih hkm (fun i => f i.castSucc)]
      have hsub : (m - k) + 1 = m + 1 - k := by omega
      have htail := finSum_cast hsub (fun j : Fin (m + 1 - k) => f ⟨k + j.val, by omega⟩)
      rw [← htail]
      change _ + f (Fin.last m) = _ + (finSum (fun j : Fin (m - k) => f ⟨k + j.val, by omega⟩) +
        f ⟨k + (Fin.last (m - k)).val, by omega⟩)
      rw [add_assoc]
      congr 1; congr 1
      congr 1; apply Fin.ext; simp only [Fin.val_last]; omega
    · have hke : k = m + 1 := by omega
      subst hke
      have h0 : finSum (fun j : Fin (m + 1 - (m + 1)) => f ⟨m + 1 + j.val, by omega⟩) = 0 := by
        have hz : m + 1 - (m + 1) = 0 := Nat.sub_self _
        rw [← finSum_cast hz.symm]; rfl
      rw [h0, add_zero]

private theorem finSum_pad_zero {R : Type} [CommRing R] {k n : Nat} (hk : k ≤ n) (f : Fin k → R) :
    finSum (fun i : Fin n => if h : i.val < k then f ⟨i.val, h⟩ else 0) = finSum f := by
  rw [finSum_split_lt k hk]
  have h1 : finSum (fun i : Fin k => if h : i.val < k then f ⟨i.val, h⟩ else 0) = finSum f :=
    finSum_congr (fun i => by simp only [i.isLt, ↓reduceDIte])
  have h2 : finSum (fun j : Fin (n - k) => if h : k + j.val < k then f ⟨k + j.val, h⟩ else 0) = 0 := by
    rw [finSum_congr (g := fun _ => (0 : R))]
    · exact finSum_zero _
    · intro j; have hnot : ¬ (k + j.val < k) := by omega
      simp only [hnot, ↓reduceDIte]
  rw [h1, h2, add_zero]

private theorem finSum_const_nat {R : Type} [CommRing R] (n : Nat) (a : R) :
    finSum (fun _ : Fin n => a) = (n : R) * a := by
  induction n with
  | zero => simp only [finSum, Nat.cast_zero, zero_mul]
  | succ m ih =>
    simp only [finSum, ih, Nat.cast_succ, add_mul, one_mul]

private theorem rAlgHom_map_zero {R : Type} [CommRing R] {A B : CommRAlg R} (φ : RAlgHom A B) :
    φ.toFun 0 = 0 := by
  rw [← A.map_zero, φ.commutes, B.map_zero]

private theorem rAlgHom_map_pow {R : Type} [CommRing R] {A B : CommRAlg R} (φ : RAlgHom A B)
    (x : A.carrier) (n : Nat) : φ.toFun (x ^ n) = (φ.toFun x) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, φ.map_one]
  | succ k ih => rw [pow_succ, pow_succ, φ.map_mul, ih]

private theorem finSum_map_add {R S : Type} [CommRing R] [CommRing S] (g : R → S)
    (h0 : g 0 = 0) (hadd : ∀ x y, g (x + y) = g x + g y) {n : Nat} (f : Fin n → R) :
    g (finSum f) = finSum (fun i => g (f i)) := by
  induction n with
  | zero => exact h0
  | succ m ih =>
    simp only [finSum]
    rw [hadd, ih (fun i => f i.castSucc)]

private theorem rAlgHom_map_finSum {R : Type} [CommRing R] {A B : CommRAlg R} (φ : RAlgHom A B)
    {n : Nat} (f : Fin n → A.carrier) :
    φ.toFun (finSum f) = finSum (fun i => φ.toFun (f i)) :=
  finSum_map_add φ.toFun (rAlgHom_map_zero φ) φ.map_add f

private theorem rAlgHom_map_evalChernPoly {R : Type} [CommRing R] {r : Nat}
    (c : Fin (r + 1) → R) {A B : CommRAlg R} (φ : RAlgHom A B) (x : A.carrier) :
    φ.toFun (evalChernPoly c A x) = evalChernPoly c B (φ.toFun x) := by
  unfold evalChernPoly
  rw [rAlgHom_map_finSum]
  apply finSum_congr
  intro k
  rw [φ.map_mul, φ.commutes, rAlgHom_map_pow]

private theorem alg_map_natCast {R : Type} [CommRing R] (A : CommRAlg R) (n : Nat) :
    A.algebraMap (n : R) = (n : A.carrier) := by
  induction n with
  | zero => simp only [Nat.cast_zero, A.map_zero]
  | succ k ih => simp only [Nat.cast_succ, A.map_add, ih, A.map_one]

/-! ### Section 2: Constructive Quotient Algebra `ModPoly R r c ≅ R[h]/(f(h))` -/

private def ModPoly (R : Type) (r : Nat) : Type := Fin r → R

namespace ModPoly

private def zero {R : Type} [CommRing R] {r : Nat} : ModPoly R r := fun _ => 0

private def add {R : Type} [CommRing R] {r : Nat} (a b : ModPoly R r) : ModPoly R r :=
  fun i => a i + b i

private def neg {R : Type} [CommRing R] {r : Nat} (a : ModPoly R r) : ModPoly R r :=
  fun i => -a i

private def smul {R : Type} [CommRing R] {r : Nat} (s : R) (a : ModPoly R r) : ModPoly R r :=
  fun i => s * a i

private def basis {R : Type} [CommRing R] {r : Nat} (k : Fin r) : ModPoly R r :=
  fun i => if i = k then 1 else 0

private def one {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r) : ModPoly R r :=
  basis ⟨0, by omega⟩

private def mulH {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (a : ModPoly R r) : ModPoly R r :=
  fun i =>
    (if h : 0 < i.val then a ⟨i.val - 1, by omega⟩ else 0) -
    a ⟨r - 1, by omega⟩ * c ⟨r - i.val, by omega⟩

private def mulHPow {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) : Nat → ModPoly R r → ModPoly R r
  | 0, a => a
  | k + 1, a => mulH hr c (mulHPow hr c k a)

private def sumVec {R : Type} [CommRing R] {r n : Nat} (f : Fin n → ModPoly R r) : ModPoly R r :=
  fun i => finSum (fun j => f j i)

private def mul {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (a b : ModPoly R r) : ModPoly R r :=
  sumVec (fun i : Fin r => smul (a i) (mulHPow hr c i.val b))

private theorem mulH_zero {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) : mulH hr c zero = zero := by
  funext i; unfold mulH zero
  by_cases h : 0 < i.val <;> simp [h]

private theorem mulH_add {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (a b : ModPoly R r) :
    mulH hr c (add a b) = add (mulH hr c a) (mulH hr c b) := by
  funext i; unfold mulH add
  by_cases h : 0 < i.val
  · simp only [h, ↓reduceDIte, add_mul, sub_eq_add_neg, r_neg_add]
    rw [add_assoc, ← add_assoc (b ⟨i.val - 1, by omega⟩),
        add_comm (b ⟨i.val - 1, by omega⟩) (-(a ⟨r - 1, by omega⟩ * c ⟨r - i.val, by omega⟩)),
        add_assoc (-(a ⟨r - 1, by omega⟩ * c ⟨r - i.val, by omega⟩)), ← add_assoc]
  · simp only [h, ↓reduceDIte, zero_add, add_mul, sub_eq_add_neg, r_neg_add]

private theorem mulH_smul {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (s : R) (a : ModPoly R r) :
    mulH hr c (smul s a) = smul s (mulH hr c a) := by
  funext i; unfold mulH smul
  by_cases h : 0 < i.val
  · simp only [h, ↓reduceDIte, r_mul_sub, mul_assoc]
  · simp only [h, ↓reduceDIte, r_mul_sub, mul_zero, mul_assoc]

private theorem mulH_sumVec {R : Type} [CommRing R] {r n : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (f : Fin n → ModPoly R r) :
    mulH hr c (sumVec f) = sumVec (fun j => mulH hr c (f j)) := by
  induction n with
  | zero => exact mulH_zero hr c
  | succ m ih =>
    have hstep : sumVec f = add (sumVec (fun j : Fin m => f j.castSucc)) (f (Fin.last m)) := by
      funext i; rfl
    rw [hstep, mulH_add, ih (fun j => f j.castSucc)]
    funext i; rfl

private theorem mulHPow_add_step {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (k : Nat) (a b : ModPoly R r) :
    mulHPow hr c k (add a b) = add (mulHPow hr c k a) (mulHPow hr c k b) := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [mulHPow, ih, mulH_add]

private theorem mulHPow_smul {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (k : Nat) (s : R) (a : ModPoly R r) :
    mulHPow hr c k (smul s a) = smul s (mulHPow hr c k a) := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [mulHPow, ih, mulH_smul]

private theorem mulHPow_sumVec {R : Type} [CommRing R] {r n : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (k : Nat) (f : Fin n → ModPoly R r) :
    mulHPow hr c k (sumVec f) = sumVec (fun j => mulHPow hr c k (f j)) := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [mulHPow, ih, mulH_sumVec]

private theorem mulHPow_add_exp {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (m n : Nat) (a : ModPoly R r) :
    mulHPow hr c (m + n) a = mulHPow hr c m (mulHPow hr c n a) := by
  induction m with
  | zero => simp only [Nat.zero_add, mulHPow]
  | succ k ih => rw [Nat.succ_add, mulHPow, ih, mulHPow]

private theorem mulHPow_one_eq_basis {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (k : Nat) (hk : k < r) :
    mulHPow hr c k (one hr) = basis ⟨k, hk⟩ := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [mulHPow, ih (by omega)]
    funext i; unfold mulH basis
    have hne : (⟨r - 1, by omega⟩ : Fin r) ≠ ⟨m, by omega⟩ := by
      intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
    simp only [hne, ↓reduceIte, zero_mul, r_sub_zero]
    by_cases hi : 0 < i.val
    · simp only [hi, ↓reduceDIte]
      by_cases he : i = ⟨m + 1, hk⟩
      · subst he
        simp
      · have hne2 : (⟨i.val - 1, by omega⟩ : Fin r) ≠ ⟨m, by omega⟩ := by
          intro h2; apply he; apply Fin.ext
          have hv := congrArg Fin.val h2; dsimp only at hv ⊢; omega
        simp [he, hne2]
    · have hne2 : i ≠ ⟨m + 1, hk⟩ := by
        intro h2; have hv := congrArg Fin.val h2; dsimp only at hv; omega
      simp [hi, hne2]

private theorem expand_basis {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (a : ModPoly R r) :
    a = sumVec (fun i : Fin r => smul (a i) (mulHPow hr c i.val (one hr))) := by
  funext j; unfold sumVec smul; dsimp only
  have h1 : finSum (fun i : Fin r => a i * mulHPow hr c i.val (one hr) j) =
      finSum (fun i : Fin r => if i = j then a i else 0) := by
    apply finSum_congr; intro i
    rw [mulHPow_one_eq_basis hr c i.val i.isLt]
    unfold basis
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := Ne.symm hij
      simp [hij, hji]
  rw [h1, finSum_ite_eq j a]

private theorem mulHPow_r_one {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) :
    mulHPow hr c r (one hr) =
      neg (sumVec (fun k : Fin r => smul (c ⟨r - k.val, by omega⟩) (mulHPow hr c k.val (one hr)))) := by
  have hstep : mulHPow hr c r (one hr) = mulH hr c (mulHPow hr c (r - 1) (one hr)) := by
    have hgen : ∀ n, n = (r - 1) + 1 → mulHPow hr c n (one hr) = mulH hr c (mulHPow hr c (r - 1) (one hr)) := by
      intro n hn; subst hn; rfl
    exact hgen r (by omega)
  rw [hstep, mulHPow_one_eq_basis hr c (r - 1) (by omega)]
  funext i; unfold mulH basis neg sumVec smul
  have h1 : (if h : 0 < i.val then
      (if (⟨i.val - 1, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ then (1 : R) else 0) else 0) = 0 := by
    by_cases h : 0 < i.val
    · simp only [h, ↓reduceDIte]
      have hne : (⟨i.val - 1, by omega⟩ : Fin r) ≠ ⟨r - 1, by omega⟩ := by
        intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; have := i.isLt; omega
      simp [hne]
    · simp [h]
  rw [h1]
  simp only [↓reduceIte, one_mul, r_zero_sub]
  congr 1
  have h2 : finSum (fun k : Fin r => c ⟨r - k.val, by omega⟩ * mulHPow hr c k.val (one hr) i) =
      finSum (fun k : Fin r => if k = i then c ⟨r - k.val, by omega⟩ else 0) := by
    apply finSum_congr; intro k
    rw [mulHPow_one_eq_basis hr c k.val k.isLt]
    unfold basis
    by_cases hki : i = k
    · subst hki; simp
    · have hik : k ≠ i := Ne.symm hki
      simp [hki, hik]
  rw [h2, finSum_ite_eq]

private theorem mulHPow_r_all {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (b : ModPoly R r) :
    mulHPow hr c r b =
      neg (sumVec (fun k : Fin r => smul (c ⟨r - k.val, by omega⟩) (mulHPow hr c k.val b))) := by
  conv => lhs; rw [expand_basis hr c b]
  rw [mulHPow_sumVec]
  have hterm : ∀ j : Fin r,
      mulHPow hr c r (smul (b j) (mulHPow hr c j.val (one hr))) =
      neg (sumVec (fun k : Fin r =>
        smul (c ⟨r - k.val, by omega⟩) (mulHPow hr c k.val (smul (b j) (mulHPow hr c j.val (one hr)))))) := by
    intro j
    rw [mulHPow_smul, ← mulHPow_add_exp, Nat.add_comm r j.val, mulHPow_add_exp, mulHPow_r_one hr c]
    have hneg : ∀ (m : Nat) (x : ModPoly R r), mulHPow hr c m (neg x) = neg (mulHPow hr c m x) := by
      intro m x; induction m with
      | zero => rfl
      | succ d ih =>
        simp only [mulHPow, ih]
        funext i; unfold mulH neg
        by_cases h : 0 < i.val
        · simp only [h, ↓reduceDIte, sub_eq_add_neg, r_neg_add, r_neg_mul, r_neg_neg]
        · simp only [h, ↓reduceDIte, r_zero_sub, r_neg_mul, r_neg_neg]
    rw [hneg, mulHPow_sumVec]
    funext i; unfold smul neg sumVec; dsimp only
    rw [r_mul_neg, ← finSum_mul_left]
    congr 1; apply finSum_congr; intro k
    change b j * mulHPow hr c j.val (smul (c ⟨r - k.val, by omega⟩) (mulHPow hr c k.val (one hr))) i =
      c ⟨r - k.val, by omega⟩ * mulHPow hr c k.val (smul (b j) (mulHPow hr c j.val (one hr))) i
    rw [mulHPow_smul, mulHPow_smul, ← mulHPow_add_exp, Nat.add_comm j.val k.val, mulHPow_add_exp]
    change b j * (c ⟨r - k.val, by omega⟩ * mulHPow hr c k.val (mulHPow hr c j.val (one hr)) i) = c ⟨r - k.val, by omega⟩ * (b j * mulHPow hr c k.val (mulHPow hr c j.val (one hr)) i)
    rw [← mul_assoc, mul_comm (b j), mul_assoc]
  funext i; unfold sumVec neg smul; dsimp only
  change finSum (fun j : Fin r => mulHPow hr c r (smul (b j) (mulHPow hr c j.val (one hr))) i) = _
  rw [finSum_congr (fun j => congrFun (hterm j) i)]
  simp only [neg, sumVec, smul]
  rw [finSum_neg, finSum_comm]
  congr 1; apply finSum_congr; intro k
  rw [finSum_mul_left]
  congr 1
  have hb := congrFun (congrArg (mulHPow hr c k.val) (expand_basis hr c b)) i
  rw [mulHPow_sumVec] at hb
  exact hb.symm

private theorem mulH_mul_left {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (a b : ModPoly R r) :
    mulH hr c (mul hr c a b) = mul hr c (mulH hr c a) b := by
  unfold mul
  rw [mulH_sumVec]
  funext i; unfold sumVec smul
  have hlhs : finSum (fun k : Fin r => mulH hr c (smul (a k) (mulHPow hr c k.val b)) i) =
      finSum (fun k : Fin (r - 1) => a ⟨k.val, by omega⟩ * mulHPow hr c (k.val + 1) b i) +
      a ⟨r - 1, by omega⟩ * mulHPow hr c r b i := by
    have hsplit := finSum_split_lt (r - 1) (by omega)
      (fun k : Fin r => mulH hr c (smul (a k) (mulHPow hr c k.val b)) i)
    rw [hsplit]
    congr 1
    · apply finSum_congr; intro k; rw [mulH_smul]; rfl
    · have h1 : 1 = r - (r - 1) := by omega
      rw [← finSum_cast h1]; simp only [finSum, zero_add]
      rw [mulH_smul]; unfold smul
      have hr1 : (r - 1) + 0 = r - 1 := by omega
      have hr2 : (r - 1) + 1 = r := by omega
      change a ⟨(r - 1) + 0, _⟩ * mulHPow hr c (((r - 1) + 0) + 1) b i = _
      simp only [hr1, hr2]
  have hrhs : finSum (fun k : Fin r => mulH hr c a k * mulHPow hr c k.val b i) =
      finSum (fun k : Fin (r - 1) => a ⟨k.val, by omega⟩ * mulHPow hr c (k.val + 1) b i) -
      a ⟨r - 1, by omega⟩ * finSum (fun k : Fin r => c ⟨r - k.val, by omega⟩ * mulHPow hr c k.val b i) := by
    have h0 : finSum (fun k : Fin r => mulH hr c a k * mulHPow hr c k.val b i) =
        finSum (fun k : Fin r => (if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0) * mulHPow hr c k.val b i) +
        finSum (fun k : Fin r => -(a ⟨r - 1, by omega⟩ * c ⟨r - k.val, by omega⟩) * mulHPow hr c k.val b i) := by
      rw [← finSum_add]
      apply finSum_congr; intro k; unfold mulH; rw [sub_eq_add_neg, add_mul]
    rw [h0]
    have hpart1 : finSum (fun k : Fin r => (if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0) * mulHPow hr c k.val b i) =
        finSum (fun k : Fin (r - 1) => a ⟨k.val, by omega⟩ * mulHPow hr c (k.val + 1) b i) := by
      have hr1 : (r - 1) + 1 = r := by omega
      rw [← finSum_cast hr1, finSum_succ_first]
      simp only [Nat.lt_irrefl, ↓reduceDIte, zero_mul, zero_add]
      apply finSum_congr; intro k
      have hpos : 0 < k.val + 1 := Nat.succ_pos _
      simp only [Fin.succ, hpos, ↓reduceDIte, Nat.add_sub_cancel]
    have hpart2 : finSum (fun k : Fin r => -(a ⟨r - 1, by omega⟩ * c ⟨r - k.val, by omega⟩) * mulHPow hr c k.val b i) =
        -(a ⟨r - 1, by omega⟩ * finSum (fun k : Fin r => c ⟨r - k.val, by omega⟩ * mulHPow hr c k.val b i)) := by
      rw [← finSum_mul_left, ← finSum_neg]
      apply finSum_congr; intro k; rw [r_neg_mul, mul_assoc]
    rw [hpart1, hpart2, sub_eq_add_neg]
  change finSum (fun k : Fin r => mulH hr c (smul (a k) (mulHPow hr c k.val b)) i) =
    finSum (fun k : Fin r => mulH hr c a k * mulHPow hr c k.val b i)
  rw [hlhs, hrhs, mulHPow_r_all hr c b]
  unfold neg sumVec smul; dsimp only
  rw [r_mul_neg, sub_eq_add_neg]

private theorem mulHPow_mul_left {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (k : Nat) (a b : ModPoly R r) :
    mulHPow hr c k (mul hr c a b) = mul hr c (mulHPow hr c k a) b := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [mulHPow, ih, mulH_mul_left]

private theorem add_mul_mp {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (a b d : ModPoly R r) :
    mul hr c (add a b) d = add (mul hr c a d) (mul hr c b d) := by
  funext i; unfold mul add sumVec smul; dsimp only
  rw [← finSum_add]
  apply finSum_congr; intro k; rw [add_mul]

private theorem mul_add_mp {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (a b d : ModPoly R r) :
    mul hr c a (add b d) = add (mul hr c a b) (mul hr c a d) := by
  funext i; unfold mul add sumVec smul; dsimp only
  rw [← finSum_add]
  apply finSum_congr; intro k; change a k * mulHPow hr c k.val (add b d) i = _; rw [mulHPow_add_step]; exact mul_add _ _ _

private theorem smul_mul_mp {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (s : R) (a b : ModPoly R r) :
    mul hr c (smul s a) b = smul s (mul hr c a b) := by
  funext i; unfold mul smul sumVec; dsimp only
  rw [← finSum_mul_left]
  apply finSum_congr; intro k; rw [mul_assoc]

private theorem sumVec_mul_mp {R : Type} [CommRing R] {r n : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (f : Fin n → ModPoly R r) (b : ModPoly R r) :
    mul hr c (sumVec f) b = sumVec (fun j => mul hr c (f j) b) := by
  induction n with
  | zero =>
    funext i; unfold mul sumVec smul
    rw [finSum_congr (g := fun _ => (0 : R))]
    · exact finSum_zero r
    · intro k; change (0 : R) * _ = 0; exact zero_mul _
  | succ m ih =>
    have hstep : sumVec f = add (sumVec (fun j : Fin m => f j.castSucc)) (f (Fin.last m)) := by
      funext i; rfl
    rw [hstep, add_mul_mp, ih (fun j => f j.castSucc)]
    funext i; rfl

private theorem one_mul_mp {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (a : ModPoly R r) :
    mul hr c (one hr) a = a := by
  funext i; unfold mul one basis sumVec smul
  have h1 : finSum (fun k : Fin r => (if k = ⟨0, by omega⟩ then (1 : R) else 0) * mulHPow hr c k.val a i) =
      finSum (fun k : Fin r => if k = ⟨0, by omega⟩ then mulHPow hr c k.val a i else 0) :=
    finSum_congr (fun k => by by_cases hk : k = ⟨0, by omega⟩ <;> simp [hk])
  rw [h1, finSum_ite_eq]; rfl

private theorem mul_assoc_mp {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (a b d : ModPoly R r) :
    mul hr c (mul hr c a b) d = mul hr c a (mul hr c b d) := by
  change mul hr c (sumVec (fun i : Fin r => smul (a i) (mulHPow hr c i.val b))) d = _
  rw [sumVec_mul_mp]
  change sumVec (fun k : Fin r => mul hr c (smul (a k) (mulHPow hr c k.val b)) d) =
    sumVec (fun k : Fin r => smul (a k) (mulHPow hr c k.val (mul hr c b d)))
  congr 1; funext k
  rw [smul_mul_mp, mulHPow_mul_left]

private theorem mul_comm_mp {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (a b : ModPoly R r) :
    mul hr c a b = mul hr c b a := by
  conv => lhs; rw [expand_basis hr c b]
  conv => rhs; rw [expand_basis hr c a]
  funext i; unfold mul sumVec smul; dsimp only
  have hstep : ∀ (x y : ModPoly R r),
      finSum (fun k : Fin r => x k * mulHPow hr c k.val (sumVec (fun j : Fin r => smul (y j) (mulHPow hr c j.val (one hr)))) i) =
      finSum (fun k : Fin r => finSum (fun j : Fin r => (x k * y j) * mulHPow hr c (k.val + j.val) (one hr) i)) := by
    intro x y; apply finSum_congr; intro k
    rw [mulHPow_sumVec]; unfold sumVec; dsimp only
    rw [← finSum_mul_left]
    apply finSum_congr; intro j
    rw [mulHPow_smul, ← mulHPow_add_exp]; change x k * (y j * mulHPow hr c (k.val + j.val) (one hr) i) = _; rw [mul_assoc]
  change finSum (fun k : Fin r => a k * mulHPow hr c k.val (sumVec (fun j : Fin r => smul (b j) (mulHPow hr c j.val (one hr)))) i) =
    finSum (fun k : Fin r => b k * mulHPow hr c k.val (sumVec (fun j : Fin r => smul (a j) (mulHPow hr c j.val (one hr)))) i)
  rw [hstep a b, hstep b a, finSum_comm]
  apply finSum_congr; intro j; apply finSum_congr; intro k
  rw [mul_comm (a k) (b j), Nat.add_comm k.val j.val]

private theorem zero_mul_mp {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (a : ModPoly R r) :
    mul hr c zero a = zero := by
  funext i; unfold mul zero sumVec smul
  rw [finSum_congr (g := fun _ => (0 : R))]
  · exact finSum_zero r
  · intro k; exact zero_mul _

private abbrev instCommRing (R : Type) [CommRing R] (r : Nat) (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) : CommRing (ModPoly R r) where
  add := add
  add_assoc a b d := by funext i; exact add_assoc (a i) (b i) (d i)
  zero := zero
  zero_add a := by funext i; exact zero_add (a i)
  add_zero a := by funext i; exact add_zero (a i)
  nsmul n a i := n • a i
  nsmul_zero a := by funext i; exact AddMonoid.nsmul_zero (a i)
  nsmul_succ n a := by funext i; exact AddMonoid.nsmul_succ n (a i)
  neg := neg
  zsmul z a i := z • a i
  zsmul_zero' a := by funext i; exact SubNegMonoid.zsmul_zero' (a i)
  zsmul_succ' n a := by funext i; exact SubNegMonoid.zsmul_succ' n (a i)
  zsmul_neg' n a := by funext i; exact SubNegMonoid.zsmul_neg' n (a i)
  neg_add_cancel a := by funext i; exact neg_add_cancel (a i)
  add_comm a b := by funext i; exact add_comm (a i) (b i)
  mul := mul hr c
  left_distrib := mul_add_mp hr c
  right_distrib := add_mul_mp hr c
  zero_mul := zero_mul_mp hr c
  mul_zero a := by change mul hr c a zero = zero; rw [mul_comm_mp, zero_mul_mp]
  mul_assoc := mul_assoc_mp hr c
  one := one hr
  one_mul := one_mul_mp hr c
  mul_one a := by change mul hr c a (one hr) = a; rw [mul_comm_mp, one_mul_mp]
  mul_comm := mul_comm_mp hr c

private def alg (R : Type) [CommRing R] (r : Nat) (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) : CommRAlg R where
  carrier := ModPoly R r
  instCommRing := instCommRing R r hr c
  algebraMap s := smul s (one hr)
  map_zero := by funext i; exact zero_mul _
  map_one := by funext i; exact one_mul _
  map_add s t := by funext i; exact add_mul _ _ _
  map_mul s t := by
    change smul (s * t) (one hr) = mul hr c (smul s (one hr)) (smul t (one hr))
    rw [smul_mul_mp, one_mul_mp]
    funext i; exact mul_assoc _ _ _

private def hGen {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) : (alg R r hr c).carrier :=
  mulH hr c (one hr)

private theorem alg_finSum_apply {R : Type} [CommRing R] {r n : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (f : Fin n → (alg R r hr c).carrier) (i : Fin r) :
    finSum f i = finSum (fun j => f j i) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change (finSum (fun j : Fin m => f j.castSucc) + f (Fin.last m)) i = _
    change finSum (fun j : Fin m => f j.castSucc) i + f (Fin.last m) i = _
    rw [ih (fun j => f j.castSucc)]; rfl

private theorem alg_smul_eq {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (s : R) (a : (alg R r hr c).carrier) :
    (alg R r hr c).algebraMap s * a = smul s a := by
  let a' : ModPoly R r := a
  change mul hr c (smul s (one hr)) a' = smul s a'
  rw [smul_mul_mp, one_mul_mp]

private theorem hGen_pow {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (k : Nat) :
    (hGen hr c) ^ k = mulHPow hr c k (one hr) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, ih]
    change mul hr c (mulHPow hr c m (one hr)) (mulH hr c (one hr)) = mulH hr c (mulHPow hr c m (one hr))
    rw [mul_comm_mp, ← mulH_mul_left, one_mul_mp]

private theorem isProjBundleRing {R : Type} [CommRing R] (r : Nat) (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (hc0 : c ⟨0, by omega⟩ = 1) :
    IsProjBundleRing R r c (alg R r hr c) (hGen hr c) := by
  let A := alg R r hr c
  let h := hGen hr c
  have hbasis_eq : ∀ x : A.carrier,
      x = finSum (fun i : Fin r => A.algebraMap (x i) * h ^ i.val) := by
    intro x
    funext j
    rw [alg_finSum_apply]
    have h1 := congrFun (expand_basis hr c x) j
    rw [h1]; unfold sumVec
    apply finSum_congr; intro i
    rw [alg_smul_eq, hGen_pow]
  have hbasis_uniq : ∀ (a b : Fin r → R),
      finSum (fun i : Fin r => A.algebraMap (a i) * h ^ i.val) =
      finSum (fun i : Fin r => A.algebraMap (b i) * h ^ i.val) → ∀ i, b i = a i := by
    intro a b heq j
    have hj := congrFun heq j
    rw [alg_finSum_apply, alg_finSum_apply] at hj
    have heval : ∀ (u : Fin r → R),
        finSum (fun i : Fin r => (A.algebraMap (u i) * h ^ i.val) j) = u j := by
      intro u
      have h1 : finSum (fun i : Fin r => (A.algebraMap (u i) * h ^ i.val) j) =
          finSum (fun i : Fin r => if i = j then u i else 0) := by
        apply finSum_congr; intro i
        rw [alg_smul_eq, hGen_pow, mulHPow_one_eq_basis hr c i.val i.isLt]
        unfold smul basis
        by_cases hij : j = i
        · subst hij; simp
        · have hji : i ≠ j := Ne.symm hij
          simp [hij, hji]
      rw [h1, finSum_ite_eq]
    rw [heval a, heval b] at hj
    exact hj.symm
  refine ⟨?_, ?_, ?_⟩
  · -- chern_rel
    unfold evalChernPoly
    simp only [finSum, Fin.val_last, Fin.val_castSucc, Nat.sub_self, hc0]
    rw [A.map_one, one_mul, hGen_pow, mulHPow_r_one hr c]
    funext i
    change finSum (fun k : Fin r => A.algebraMap (c ⟨r - k.val, by omega⟩) * h ^ k.val) i +
      -(sumVec (fun k : Fin r => smul (c ⟨r - k.val, by omega⟩) (mulHPow hr c k.val (one hr))) i) = 0
    rw [alg_finSum_apply]
    have hEq : finSum (fun k : Fin r => (A.algebraMap (c ⟨r - k.val, by omega⟩) * h ^ k.val) i) =
        sumVec (fun k : Fin r => smul (c ⟨r - k.val, by omega⟩) (mulHPow hr c k.val (one hr))) i := by
      unfold sumVec; apply finSum_congr; intro k; rw [alg_smul_eq, hGen_pow]
    rw [hEq, r_add_neg_cancel]
  · -- univ
    intro S s hs
    have hsr : s ^ r = -finSum (fun k : Fin r => S.algebraMap (c ⟨r - k.val, by omega⟩) * s ^ k.val) := by
      unfold evalChernPoly at hs
      simp only [finSum, Fin.val_last, Fin.val_castSucc, Nat.sub_self, hc0, S.map_one, one_mul] at hs
      exact r_eq_neg_right hs
    let φfun : A.carrier → S.carrier := fun a =>
      finSum (fun i : Fin r => S.algebraMap (a i) * s ^ i.val)
    have hφ_add : ∀ x y, φfun (x + y) = φfun x + φfun y := by
      intro x y; unfold φfun; rw [← finSum_add]
      apply finSum_congr; intro i; change S.algebraMap (x i + y i) * s ^ i.val = _
      rw [S.map_add, add_mul]
    have hφ_smul : ∀ (a : R) (x : A.carrier), φfun (smul a x) = S.algebraMap a * φfun x := by
      intro a x; unfold φfun smul; rw [← finSum_mul_left]
      apply finSum_congr; intro i; rw [S.map_mul, mul_assoc]
    have hφ_one : φfun 1 = 1 := by
      unfold φfun
      have h1 : finSum (fun i : Fin r => S.algebraMap ((one hr) i) * s ^ i.val) =
          finSum (fun i : Fin r => if i = ⟨0, by omega⟩ then (1 : S.carrier) else 0) := by
        apply finSum_congr; intro i; unfold one basis
        by_cases hi : i = ⟨0, by omega⟩
        · subst hi; simp [S.map_one]
        · simp [hi, S.map_zero]
      change finSum (fun i : Fin r => S.algebraMap (one hr i) * s ^ i.val) = 1
      rw [h1, finSum_ite_eq]
    have hφ_mulH : ∀ x : A.carrier, φfun (mulH hr c x) = s * φfun x := by
      intro x; unfold φfun
      have h0 : finSum (fun i : Fin r => S.algebraMap (mulH hr c x i) * s ^ i.val) =
          finSum (fun i : Fin r => S.algebraMap (if h : 0 < i.val then x ⟨i.val - 1, by omega⟩ else 0) * s ^ i.val) +
          finSum (fun i : Fin r => -(S.algebraMap (x ⟨r - 1, by omega⟩ * c ⟨r - i.val, by omega⟩) * s ^ i.val)) := by
        rw [← finSum_add]; apply finSum_congr; intro i; unfold mulH
        have hsub : ∀ u v : R, S.algebraMap (u - v) = S.algebraMap u + -S.algebraMap v := by
          intro u v; rw [sub_eq_add_neg, S.map_add]
          congr 1; apply r_eq_neg_left
          rw [← S.map_add, neg_add_cancel, S.map_zero]
        rw [hsub, add_mul, r_neg_mul]
      rw [h0]
      have hp1 : finSum (fun i : Fin r => S.algebraMap (if h : 0 < i.val then x ⟨i.val - 1, by omega⟩ else 0) * s ^ i.val) =
          finSum (fun k : Fin (r - 1) => S.algebraMap (x ⟨k.val, by omega⟩) * s ^ (k.val + 1)) := by
        have hr1 : (r - 1) + 1 = r := by omega
        rw [← finSum_cast hr1, finSum_succ_first]
        simp only [Nat.lt_irrefl, ↓reduceDIte, S.map_zero, zero_mul, zero_add]
        apply finSum_congr; intro k
        have hpos : 0 < k.val + 1 := Nat.succ_pos _
        simp only [Fin.succ, hpos, ↓reduceDIte, Nat.add_sub_cancel]
      have hp2 : finSum (fun i : Fin r => -(S.algebraMap (x ⟨r - 1, by omega⟩ * c ⟨r - i.val, by omega⟩) * s ^ i.val)) =
          S.algebraMap (x ⟨r - 1, by omega⟩) * s ^ r := by
        rw [hsr, r_mul_neg, ← finSum_mul_left, ← finSum_neg]
        apply finSum_congr; intro i; rw [S.map_mul, mul_assoc]
      rw [hp1, hp2]
      have hrhs : s * finSum (fun i : Fin r => S.algebraMap (x i) * s ^ i.val) =
          finSum (fun k : Fin (r - 1) => S.algebraMap (x ⟨k.val, by omega⟩) * s ^ (k.val + 1)) +
          S.algebraMap (x ⟨r - 1, by omega⟩) * s ^ r := by
        rw [← finSum_mul_left, finSum_split_lt (r - 1) (by omega)]
        congr 1
        · apply finSum_congr; intro k
          dsimp only
          rw [pow_succ, ← mul_assoc, mul_comm s, mul_assoc, mul_comm s (s ^ k.val)]
        · have h1 : 1 = r - (r - 1) := by omega
          rw [← finSum_cast h1]; simp only [finSum, zero_add]
          have h2 : (r - 1) + 0 = r - 1 := by omega
          have h3 : (r - 1) + 1 = r := by omega
          change s * (S.algebraMap (x ⟨(r - 1) + 0, _⟩) * s ^ ((r - 1) + 0)) = _
          simp only [h2]
          rw [← mul_assoc, mul_comm s, mul_assoc, mul_comm s (s ^ (r - 1)), ← pow_succ, h3]
      exact hrhs.symm
    have hφ_mulHPow : ∀ (k : Nat) (x : A.carrier), φfun (mulHPow hr c k x) = s ^ k * φfun x := by
      intro k x; induction k with
      | zero => change φfun x = s ^ 0 * φfun x; rw [pow_zero, one_mul]
      | succ m ih =>
        let xm : A.carrier := mulHPow hr c m x
        change φfun (mulH hr c xm) = _
        rw [hφ_mulH xm, ih, pow_succ, mul_comm (s ^ m) s, mul_assoc]
    have hφ_mul : ∀ x y : A.carrier, φfun (x * y) = φfun x * φfun y := by
      intro x y
      have h1 : ∀ (n : Nat) (f : Fin n → A.carrier), φfun (sumVec f) = finSum (fun i => φfun (f i)) := by
        intro n f; induction n with
        | zero =>
          unfold φfun sumVec
          rw [finSum_congr (g := fun _ => (0 : S.carrier))]
          · exact finSum_zero r
          · intro i; change S.algebraMap 0 * _ = 0; rw [S.map_zero, zero_mul]
        | succ m ih =>
          let s1 : A.carrier := sumVec (fun j : Fin m => f j.castSucc)
          have hstep : (sumVec f : A.carrier) = s1 + f (Fin.last m) := by funext i; rfl
          rw [hstep, hφ_add, ih (fun j => f j.castSucc)]; rfl
      let g : Fin r → A.carrier := fun i => smul (x i) (mulHPow hr c i.val y)
      change φfun (sumVec g) = _
      rw [h1 r g]
      change finSum (fun i : Fin r => φfun (smul (x i) (mulHPow hr c i.val y))) = _
      rw [show φfun x * φfun y = finSum (fun i : Fin r => S.algebraMap (x i) * s ^ i.val * φfun y) from by unfold φfun; rw [← finSum_mul_right]]
      apply finSum_congr; intro i
      let yi : A.carrier := mulHPow hr c i.val y
      change φfun (smul (x i) yi) = _
      rw [hφ_smul (x i) yi, hφ_mulHPow, mul_assoc]
    refine ⟨{
      toFun := φfun
      map_one := hφ_one
      map_add := hφ_add
      map_mul := hφ_mul
      commutes := fun a => by
        have h1' : A.algebraMap a = smul a (1 : A.carrier) := rfl
        rw [h1', hφ_smul, hφ_one, mul_one]
    }, ?_, ?_⟩
    · change φfun (mulH hr c (1 : A.carrier)) = s
      rw [hφ_mulH (1 : A.carrier), hφ_one, mul_one]
    · intro ψ hψ x
      conv => lhs; rw [hbasis_eq x]
      rw [rAlgHom_map_finSum]
      unfold φfun
      apply finSum_congr; intro i
      rw [ψ.map_mul, ψ.commutes, rAlgHom_map_pow, hψ]
  · -- basis_repr
    intro x
    exact ⟨x, hbasis_eq x, fun b hb => hbasis_uniq x b ((hbasis_eq x).symm.trans hb)⟩

private def push {R : Type} [CommRing R] {r : Nat} (hr : 1 ≤ r) (x : ModPoly R r) : R :=
  x ⟨r - 1, by omega⟩

private theorem isFiberPushforward {R : Type} [CommRing R] (r : Nat) (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) :
    IsFiberPushforward R r (alg R r hr c) (hGen hr c) (push hr) where
  map_add _ _ := rfl
  map_smul a x := by rw [alg_smul_eq]; rfl
  push_pow k := by
    rw [hGen_pow, mulHPow_one_eq_basis hr c k.val k.isLt]
    unfold push basis
    by_cases hk : k.val = r - 1
    · have heq : (⟨r - 1, by omega⟩ : Fin r) = k := Fin.ext hk.symm
      simp [hk, heq]
    · have hne : (⟨r - 1, by omega⟩ : Fin r) ≠ k := fun heq => hk (congrArg Fin.val heq).symm
      simp [hk, hne]

end ModPoly

/-! ### Section 3: Iterated Construction for `A_2 = R[h_1, h_2]/(f(h_1), f(h_2))` -/

private theorem part1_existence (R : Type) [CommRing R] (r : Nat) (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (hc0 : c ⟨0, by omega⟩ = 1) :
    ∃ (A : CommRAlg R) (h : A.carrier)
      (A2 : CommRAlg R) (h1 h2 : A2.carrier)
      (pr1 pr2 : RAlgHom A A2)
      (push : A.carrier → R)
      (push1 push2 : A2.carrier → A.carrier),
      IsProjBundleRing R r c A h ∧
      IsRelProdRing R r c A h A2 h1 h2 pr1 pr2 ∧
      IsFiberPushforward R r A h push ∧
      IsRelPushforward1 R r A A2 h2 pr1 push1 ∧
      IsRelPushforward2 R r A A2 h1 pr2 push2 := by
  let A : CommRAlg R := ModPoly.alg R r hr c
  let h : A.carrier := ModPoly.hGen hr c
  have hA : IsProjBundleRing R r c A h := ModPoly.isProjBundleRing r hr c hc0
  let cA : Fin (r + 1) → A.carrier := fun k => A.algebraMap (c k)
  have hcA0 : cA ⟨0, by omega⟩ = 1 := by simp only [cA, hc0, A.map_one]
  let A2overA : CommRAlg A.carrier := ModPoly.alg A.carrier r hr cA
  have hA2overA : IsProjBundleRing A.carrier r cA A2overA (ModPoly.hGen hr cA) :=
    ModPoly.isProjBundleRing r hr cA hcA0
  let A2 : CommRAlg R := {
    carrier := A2overA.carrier
    instCommRing := A2overA.instCommRing
    algebraMap := fun a => A2overA.algebraMap (A.algebraMap a)
    map_zero := by rw [A.map_zero, A2overA.map_zero]
    map_one := by rw [A.map_one, A2overA.map_one]
    map_add := fun a b => by rw [A.map_add, A2overA.map_add]
    map_mul := fun a b => by rw [A.map_mul, A2overA.map_mul]
  }
  let pr1 : RAlgHom A A2 := {
    toFun := A2overA.algebraMap
    map_one := A2overA.map_one
    map_add := A2overA.map_add
    map_mul := A2overA.map_mul
    commutes := fun _ => rfl
  }
  let h1 : A2.carrier := pr1.toFun h
  let h2 : A2.carrier := ModPoly.hGen hr cA
  have hrel1 : evalChernPoly c A2 h1 = 0 := by
    rw [← rAlgHom_map_evalChernPoly c pr1 h, hA.chern_rel, rAlgHom_map_zero]
  have hrel2 : evalChernPoly c A2 h2 = 0 := hA2overA.chern_rel
  -- Obtain pr2 directly from hA.univ (in Prop, so existential elimination is constructive!)
  rcases hA.univ A2 h2 hrel2 with ⟨pr2, hpr2_h, _⟩
  let push : A.carrier → R := ModPoly.push hr
  let push1 : A2.carrier → A.carrier := ModPoly.push hr
  let push2 : A2.carrier → A.carrier := fun x j => push (x j)
  refine ⟨A, h, A2, h1, h2, pr1, pr2, push, push1, push2, hA, ?_, ModPoly.isFiberPushforward r hr c, ?_, ?_⟩
  · -- IsRelProdRing
    refine ⟨rfl, hpr2_h, hrel1, hrel2, ?_, ?_⟩
    · -- univ
      intro S s1 s2 hs1 hs2
      rcases hA.univ S s1 hs1 with ⟨φ1, hφ1_h, hφ1_uniq⟩
      let SoverA : CommRAlg A.carrier := {
        carrier := S.carrier
        instCommRing := S.instCommRing
        algebraMap := φ1.toFun
        map_zero := rAlgHom_map_zero φ1
        map_one := φ1.map_one
        map_add := φ1.map_add
        map_mul := φ1.map_mul
      }
      have hs2A : evalChernPoly cA SoverA s2 = 0 := by
        unfold evalChernPoly
        have hEq : finSum (fun k : Fin (r + 1) => SoverA.algebraMap (cA ⟨r - k.val, by omega⟩) * s2 ^ k.val) =
            evalChernPoly c S s2 := by
          unfold evalChernPoly; apply finSum_congr; intro k
          change φ1.toFun (A.algebraMap (c ⟨r - k.val, by omega⟩)) * s2 ^ k.val = _
          rw [φ1.commutes]
        rw [hEq, hs2]
      rcases hA2overA.univ SoverA s2 hs2A with ⟨φ2, hφ2_h2, hφ2_uniq⟩
      let φ : RAlgHom A2 S := {
        toFun := φ2.toFun
        map_one := φ2.map_one
        map_add := φ2.map_add
        map_mul := φ2.map_mul
        commutes := fun a => by
          change φ2.toFun (A2overA.algebraMap (A.algebraMap a)) = S.algebraMap a
          rw [φ2.commutes]; exact φ1.commutes a
      }
      refine ⟨φ, ?_, hφ2_h2, ?_⟩
      · change φ2.toFun (A2overA.algebraMap h) = s1
        rw [φ2.commutes]; exact hφ1_h
      · intro ψ hψ1 hψ2 x
        let ψ1 : RAlgHom A S := {
          toFun := fun u => ψ.toFun (pr1.toFun u)
          map_one := by rw [pr1.map_one, ψ.map_one]
          map_add := fun u v => by rw [pr1.map_add, ψ.map_add]
          map_mul := fun u v => by rw [pr1.map_mul, ψ.map_mul]
          commutes := fun a => by rw [pr1.commutes, ψ.commutes]
        }
        have hψ1_eq : ∀ u, ψ1.toFun u = φ1.toFun u := hφ1_uniq ψ1 hψ1
        let ψ2 : RAlgHom A2overA SoverA := {
          toFun := ψ.toFun
          map_one := ψ.map_one
          map_add := ψ.map_add
          map_mul := ψ.map_mul
          commutes := fun u => hψ1_eq u
        }
        exact hφ2_uniq ψ2 hψ2 x
    · -- kunneth_basis
      intro x
      rcases hA2overA.basis_repr x with ⟨xA, hxA_eq, hxA_uniq⟩
      refine ⟨fun i j => xA j i, ?_, ?_⟩
      · rw [hxA_eq, finSum_comm]
        apply finSum_congr; intro j
        have hxAj : xA j = finSum (fun i : Fin r => A.algebraMap (xA j i) * h ^ i.val) := by
          funext t; rw [ModPoly.alg_finSum_apply]
          have h1' := congrFun (ModPoly.expand_basis hr c (xA j)) t
          rw [h1']; unfold ModPoly.sumVec
          apply finSum_congr; intro k; rw [ModPoly.alg_smul_eq, ModPoly.hGen_pow]
        conv => lhs; rw [hxAj]
        change pr1.toFun (finSum (fun i : Fin r => A.algebraMap (xA j i) * h ^ i.val)) * h2 ^ j.val = _
        rw [rAlgHom_map_finSum, ← finSum_mul_right]
        apply finSum_congr; intro i
        rw [pr1.map_mul, pr1.commutes, rAlgHom_map_pow]
      · intro b hb i j
        let bA : Fin r → A.carrier := fun j' =>
          finSum (fun i' : Fin r => A.algebraMap (b i' j') * h ^ i'.val)
        have hbA_eq : x = finSum (fun j' : Fin r => A2overA.algebraMap (bA j') * h2 ^ j'.val) := by
          rw [hb, finSum_comm]
          apply finSum_congr; intro j'
          change _ = pr1.toFun (bA j') * h2 ^ j'.val
          unfold bA
          rw [rAlgHom_map_finSum, ← finSum_mul_right]
          apply finSum_congr; intro i'
          rw [pr1.map_mul, pr1.commutes, rAlgHom_map_pow]
        have hj_eq : bA j = xA j := hxA_uniq bA hbA_eq j
        rcases hA.basis_repr (xA j) with ⟨_, _, hcj_uniq⟩
        have hself : xA j = finSum (fun t : Fin r => A.algebraMap (xA j t) * h ^ t.val) := by
          funext t; rw [ModPoly.alg_finSum_apply]
          have h1' := congrFun (ModPoly.expand_basis hr c (xA j)) t
          rw [h1']; unfold ModPoly.sumVec
          apply finSum_congr; intro k; rw [ModPoly.alg_smul_eq, ModPoly.hGen_pow]
        have h1' := hcj_uniq (fun i' => b i' j) hj_eq.symm i
        have h2' := hcj_uniq (xA j) hself i
        exact h1'.trans h2'.symm
  · -- IsRelPushforward1
    have hp1 := ModPoly.isFiberPushforward r hr cA
    exact ⟨hp1.map_add, hp1.map_smul, hp1.push_pow⟩
  · -- IsRelPushforward2
    have hpush := ModPoly.isFiberPushforward r hr c
    refine ⟨?_, ?_, ?_⟩
    · intro x y; funext j; exact hpush.map_add (x j) (y j)
    · intro y x
      have hpush2_add : ∀ u v : A2.carrier, push2 (u + v) = push2 u + push2 v := by
        intro u v; funext j; exact hpush.map_add (u j) (v j)
      have hpush2_smulR : ∀ (a : R) (u : A2.carrier), push2 (A2.algebraMap a * u) = A.algebraMap a * push2 u := by
        intro a u
        have hL : A2.algebraMap a * u = ModPoly.smul (A.algebraMap a) u := ModPoly.alg_smul_eq hr cA (A.algebraMap a) u
        have hR : A.algebraMap a * push2 u = ModPoly.smul a (push2 u) := ModPoly.alg_smul_eq hr c a (push2 u)
        rw [hL, hR]; funext j; unfold push2 ModPoly.smul; exact hpush.map_smul a (u j)
      have hpush2_mulH2 : ∀ u : A2.carrier, push2 (ModPoly.mulH hr cA u) = ModPoly.mulH hr c (push2 u) := by
        intro u; funext j; unfold push2 ModPoly.mulH
        have hsub : ∀ p q : A.carrier, push (p - q) = push p - push q := by
          intro p q; rw [sub_eq_add_neg]; change ModPoly.push hr (p + -q) = _; rw [hpush.map_add, sub_eq_add_neg]; rfl
        rw [hsub]
        congr 1
        · by_cases hj : 0 < j.val
          · simp only [hj, ↓reduceDIte]
          · simp only [hj, ↓reduceDIte]; rfl
        · change ModPoly.push hr (u ⟨r - 1, by omega⟩ * A.algebraMap (c ⟨r - j.val, by omega⟩)) = _
          rw [mul_comm, hpush.map_smul, mul_comm]
      have hpush2_h2 : ∀ u : A2.carrier, push2 (h2 * u) = h * push2 u := by
        intro u
        have hmul_eq : h2 * u = ModPoly.mulH hr cA u := by
          let u' : ModPoly A.carrier r := u
          change ModPoly.mul hr cA (ModPoly.mulH hr cA (ModPoly.one hr)) u' = ModPoly.mulH hr cA u'
          rw [← ModPoly.mulH_mul_left, ModPoly.one_mul_mp]
        have hmul_eqA : h * push2 u = ModPoly.mulH hr c (push2 u) := by
          let v' : ModPoly R r := push2 u
          change ModPoly.mul hr c (ModPoly.mulH hr c (ModPoly.one hr)) v' = ModPoly.mulH hr c v'
          rw [← ModPoly.mulH_mul_left, ModPoly.one_mul_mp]
        rw [hmul_eq, hmul_eqA, hpush2_mulH2]
      have hpush2_h2pow : ∀ (k : Nat) (u : A2.carrier), push2 (h2 ^ k * u) = h ^ k * push2 u := by
        intro k u; induction k with
        | zero => simp only [pow_zero, one_mul]
        | succ m ih => rw [pow_succ, pow_succ, mul_comm (h2 ^ m) h2, mul_assoc, hpush2_h2, ih,
                           mul_comm (h ^ m) h, mul_assoc]
      have hpush2_finSum : ∀ {n : Nat} (f : Fin n → A2.carrier),
          push2 (finSum f) = finSum (fun i => push2 (f i)) :=
        finSum_map_add push2 (by funext j; rfl) hpush2_add
      rcases hA.basis_repr y with ⟨ay, hay_eq, _⟩
      conv => lhs; rw [hay_eq]
      conv => rhs; rw [hay_eq]
      rw [rAlgHom_map_finSum, ← finSum_mul_right, hpush2_finSum, ← finSum_mul_right]
      apply finSum_congr; intro i
      rw [pr2.map_mul, pr2.commutes, rAlgHom_map_pow, hpr2_h, mul_assoc, hpush2_smulR,
          hpush2_h2pow, mul_assoc]
    · intro k
      have hh1 : h1 ^ k.val = A2overA.algebraMap (h ^ k.val) := (rAlgHom_map_pow pr1 h k.val).symm
      rw [hh1]
      funext j; unfold push2
      change push (ModPoly.smul (h ^ k.val) (ModPoly.one hr) j) = _
      unfold ModPoly.smul ModPoly.one ModPoly.basis
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj
        simp only [↓reduceIte, mul_one]
        have hpk := hpush.push_pow k
        by_cases hk : k.val = r - 1
        · simp only [hk, ↓reduceIte] at hpk ⊢; exact hpk
        · simp only [hk, ↓reduceIte] at hpk ⊢; exact hpk
      · simp only [hj, ↓reduceIte, mul_zero]
        have h0 : push (0 : A.carrier) = 0 := rfl
        rw [h0]
        by_cases hk : k.val = r - 1
        · simp [hk]; change (0 : R) = ModPoly.basis ⟨0, by omega⟩ j; unfold ModPoly.basis; simp [hj]
        · simp [hk]; rfl

/-! ### Section 4: Universal Characterization & Properties of `Δ_χ` (Part 2) -/

private theorem part2_universal (R : Type) [CommRing R] (r : Nat) (hr : 1 ≤ r)
    (c : Fin (r + 1) → R) (hc0 : c ⟨0, by omega⟩ = 1)
    (A : CommRAlg R) (h : A.carrier)
    (A2 : CommRAlg R) (h1 h2 : A2.carrier)
    (pr1 pr2 : RAlgHom A A2)
    (push : A.carrier → R)
    (push1 push2 : A2.carrier → A.carrier)
    (hA : IsProjBundleRing R r c A h)
    (hA2 : IsRelProdRing R r c A h A2 h1 h2 pr1 pr2)
    (hpush : IsFiberPushforward R r A h push)
    (hpush1 : IsRelPushforward1 R r A A2 h2 pr1 push1)
    (hpush2 : IsRelPushforward2 R r A A2 h1 pr2 push2) :
    let Δ := relDiagClass c A2 h1 h2
    (∀ x : A.carrier, (pr1.toFun x - pr2.toFun x) * Δ = 0) ∧
    (∀ x : A.carrier, push2 (pr1.toFun x * Δ) = x ∧ push1 (pr2.toFun x * Δ) = x) ∧
    (∀ Δ' : A2.carrier,
      ((∀ x : A.carrier, push2 (pr1.toFun x * Δ') = x) ∨
       ((h1 - h2) * Δ' = 0 ∧ push2 Δ' = 1)) → Δ' = Δ) ∧
    (quotChernClass c A h ⟨0, by omega⟩ = 1 ∧
     (∀ m : Fin r, (hm : 1 ≤ m.val) →
       quotChernClass c A h m - h * quotChernClass c A h ⟨m.val - 1, by omega⟩ =
         A.algebraMap (c ⟨m.val, by omega⟩)) ∧
     h * quotChernClass c A h ⟨r - 1, by omega⟩ + A.algebraMap (c ⟨r, by omega⟩) = 0 ∧
     Δ = finSum (fun i : Fin r =>
           h1 ^ i.val * pr2.toFun (quotChernClass c A h ⟨r - 1 - i.val, by omega⟩)) ∧
     Δ = finSum (fun i : Fin r =>
           pr1.toFun (quotChernClass c A h ⟨r - 1 - i.val, by omega⟩) * h2 ^ i.val)) ∧
    (∀ i j : Fin r,
      push (h ^ i.val * quotChernClass c A h ⟨r - 1 - j.val, by omega⟩) =
        if i = j then 1 else 0) ∧
    (∀ δ : RAlgHom A2 A, δ.toFun h1 = h → δ.toFun h2 = h →
      δ.toFun Δ = chernPolyDeriv c A h ∧ push (δ.toFun Δ) = (r : R)) := by
  intro Δ
  have hpush_zero : push 0 = 0 := by
    have h0 := hpush.map_smul 0 0
    rw [A.map_zero, zero_mul, zero_mul] at h0; exact h0
  have hpush1_zero : push1 0 = 0 := by
    have h0 := hpush1.proj_formula 0 0
    rw [rAlgHom_map_zero, zero_mul, zero_mul] at h0; exact h0
  have hpush2_zero : push2 0 = 0 := by
    have h0 := hpush2.proj_formula 0 0
    rw [rAlgHom_map_zero, zero_mul, zero_mul] at h0; exact h0
  have hpush_finSum : ∀ {n : Nat} (f : Fin n → A.carrier),
      push (finSum f) = finSum (fun i => push (f i)) :=
    finSum_map_add push hpush_zero hpush.map_add
  have hpush1_finSum : ∀ {n : Nat} (f : Fin n → A2.carrier),
      push1 (finSum f) = finSum (fun i => push1 (f i)) :=
    finSum_map_add push1 hpush1_zero hpush1.map_add
  have hpush2_finSum : ∀ {n : Nat} (f : Fin n → A2.carrier),
      push2 (finSum f) = finSum (fun i => push2 (f i)) :=
    finSum_map_add push2 hpush2_zero hpush2.map_add
  have hpush_neg : ∀ x, push (-x) = -push x := by
    intro x; apply r_eq_neg_left
    rw [← hpush.map_add, neg_add_cancel, hpush_zero]
  have hpush2_neg : ∀ x, push2 (-x) = -push2 x := by
    intro x; apply r_eq_neg_left
    rw [← hpush2.map_add, neg_add_cancel, hpush2_zero]

  -- (d1) q_0 = 1
  have hq0 : quotChernClass c A h ⟨0, by omega⟩ = 1 := by
    unfold quotChernClass
    simp only [finSum, zero_add, Fin.val_last, Nat.sub_zero, hc0, A.map_one, pow_zero, mul_one]

  -- (d2) Whitney relation: q_m - h * q_{m-1} = c_m for 1 ≤ m < r
  have hq_rec : ∀ m : Fin r, (hm : 1 ≤ m.val) →
      quotChernClass c A h m - h * quotChernClass c A h ⟨m.val - 1, by omega⟩ =
        A.algebraMap (c ⟨m.val, by omega⟩) := by
    intro m hm
    unfold quotChernClass
    have hm_eq : (m.val - 1 + 1) + 1 = m.val + 1 := by omega
    rw [← finSum_cast hm_eq, finSum_succ_first]
    simp only [Nat.sub_zero, pow_zero, mul_one]
    have hrest : finSum (fun i : Fin (m.val - 1 + 1) =>
          A.algebraMap (c ⟨m.val - i.succ.val, by omega⟩) * h ^ i.succ.val) =
        h * finSum (fun j : Fin (m.val - 1 + 1) =>
          A.algebraMap (c ⟨m.val - 1 - j.val, by omega⟩) * h ^ j.val) := by
      rw [← finSum_mul_left]
      apply finSum_congr; intro j
      have hfin : (⟨m.val - j.succ.val, by omega⟩ : Fin (r + 1)) = ⟨m.val - 1 - j.val, by omega⟩ := by
        apply Fin.ext; simp only [Fin.val_succ]; omega
      have hpow : h ^ j.succ.val = h * h ^ j.val := by
        simp only [Fin.val_succ, pow_succ, mul_comm (h ^ j.val) h]
      rw [hpow, mul_comm h (h ^ j.val), ← mul_assoc, mul_comm (A.algebraMap (c ⟨m.val - j.succ.val, by omega⟩) * h ^ j.val) h, hfin]
    rw [hrest, r_add_sub_cancel_right]

  -- (d3) Top relation: h * q_{r-1} + c_r = 0
  have hq_top : h * quotChernClass c A h ⟨r - 1, by omega⟩ + A.algebraMap (c ⟨r, by omega⟩) = 0 := by
    have hrel := hA.chern_rel
    unfold evalChernPoly at hrel
    rw [finSum_succ_first] at hrel
    simp only [Nat.sub_zero, pow_zero, mul_one] at hrel
    have hrest : finSum (fun i : Fin r =>
          A.algebraMap (c ⟨r - i.succ.val, by omega⟩) * h ^ i.succ.val) =
        h * quotChernClass c A h ⟨r - 1, by omega⟩ := by
      unfold quotChernClass
      have hr1 : r = (r - 1) + 1 := by omega
      rw [← finSum_cast hr1, ← finSum_mul_left]
      apply finSum_congr; intro j
      have hfin : (⟨r - j.succ.val, by omega⟩ : Fin (r + 1)) = ⟨r - 1 - j.val, by omega⟩ := by
        apply Fin.ext; simp only [Fin.val_succ]; omega
      have hpow : h ^ j.succ.val = h * h ^ j.val := by
        simp only [Fin.val_succ, pow_succ, mul_comm (h ^ j.val) h]
      dsimp only
      rw [hpow, mul_comm h (h ^ j.val), ← mul_assoc, mul_comm (A.algebraMap (c ⟨r - j.succ.val, by omega⟩) * h ^ j.val) h, hfin]
    rw [hrest, add_comm] at hrel
    exact hrel

  -- (d4) Δ = ∑_i h1^i * pr2(q_{r-1-i})
  have hΔ_pr2 : Δ = finSum (fun i : Fin r =>
      h1 ^ i.val * pr2.toFun (quotChernClass c A h ⟨r - 1 - i.val, by omega⟩)) := by
    unfold Δ relDiagClass
    apply finSum_congr; intro i
    unfold quotChernClass
    rw [rAlgHom_map_finSum, ← finSum_mul_left]
    have hle : (r - 1 - i.val) + 1 ≤ r := by omega
    rw [← finSum_pad_zero hle]
    apply finSum_congr; intro j
    unfold relDiagCoeff
    by_cases hij : i.val + j.val ≤ r - 1
    · have hlt : j.val < (r - 1 - i.val) + 1 := by omega
      simp only [hij, hlt, ↓reduceDIte]
      rw [pr2.map_mul, pr2.commutes, rAlgHom_map_pow, hA2.pr2_h]
      have hfin : (⟨r - 1 - (i.val + j.val), by omega⟩ : Fin (r + 1)) = ⟨r - 1 - i.val - j.val, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [← mul_assoc, mul_comm (h1 ^ i.val), mul_assoc, ← mul_assoc, hfin]
    · have hnot : ¬ (j.val < (r - 1 - i.val) + 1) := by omega
      simp only [hij, hnot, ↓reduceDIte, A2.map_zero, zero_mul]

  -- (d5) Δ = ∑_i pr1(q_{r-1-i}) * h2^i
  have hΔ_pr1 : Δ = finSum (fun j : Fin r =>
      pr1.toFun (quotChernClass c A h ⟨r - 1 - j.val, by omega⟩) * h2 ^ j.val) := by
    unfold Δ relDiagClass
    rw [finSum_comm]
    apply finSum_congr; intro j
    unfold quotChernClass
    rw [rAlgHom_map_finSum, ← finSum_mul_right]
    have hle : (r - 1 - j.val) + 1 ≤ r := by omega
    rw [← finSum_pad_zero hle]
    apply finSum_congr; intro i
    unfold relDiagCoeff
    by_cases hij : i.val + j.val ≤ r - 1
    · have hlt : i.val < (r - 1 - j.val) + 1 := by omega
      simp only [hij, hlt, ↓reduceDIte]
      rw [pr1.map_mul, pr1.commutes, rAlgHom_map_pow, hA2.pr1_h]
      have hfin : (⟨r - 1 - (i.val + j.val), by omega⟩ : Fin (r + 1)) = ⟨r - 1 - j.val - i.val, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]
    · have hnot : ¬ (i.val < (r - 1 - j.val) + 1) := by omega
      simp only [hij, hnot, ↓reduceDIte, A2.map_zero, zero_mul]

  -- (a) Diagonal annihilation: first (h1 - h2) * Δ = 0
  have hh12_Δ : (h1 - h2) * Δ = 0 := by
    rw [r_sub_mul, hΔ_pr2, ← finSum_mul_left, ← finSum_mul_left]
    have hr1 : (r - 1) + 1 = r := by omega
    have hLHS : finSum (fun i : Fin r => h1 * (h1 ^ i.val * pr2.toFun (quotChernClass c A h ⟨r - 1 - i.val, by omega⟩))) =
        finSum (fun k : Fin (r - 1) => h1 ^ (k.val + 1) * pr2.toFun (quotChernClass c A h ⟨r - 1 - k.val, by omega⟩)) +
        h1 ^ r := by
      rw [finSum_split_lt (r - 1) (by omega)]
      congr 1
      · apply finSum_congr; intro k
        rw [← mul_assoc, mul_comm h1 (h1 ^ k.val), ← pow_succ]
      · have h1' : 1 = r - (r - 1) := by omega
        rw [← finSum_cast h1']; simp only [finSum, zero_add]
        have hsub : r - 1 - ((r - 1) + 0) = 0 := by omega
        have hq0' : quotChernClass c A h ⟨r - 1 - ((r - 1) + 0), by omega⟩ = 1 := by
          have he : (⟨r - 1 - ((r - 1) + 0), by omega⟩ : Fin r) = ⟨0, by omega⟩ := Fin.ext hsub
          rw [he]; exact hq0
        change h1 * (h1 ^ ((r - 1) + 0) * pr2.toFun (quotChernClass c A h ⟨r - 1 - ((r - 1) + 0), by omega⟩)) = h1 ^ r
        rw [hq0', pr2.map_one, mul_one, mul_comm h1, ← pow_succ]
        congr 1
    have hRHS : finSum (fun i : Fin r => h2 * (h1 ^ i.val * pr2.toFun (quotChernClass c A h ⟨r - 1 - i.val, by omega⟩))) =
        pr2.toFun (h * quotChernClass c A h ⟨r - 1, by omega⟩) +
        finSum (fun k : Fin (r - 1) => h1 ^ (k.val + 1) * pr2.toFun (h * quotChernClass c A h ⟨r - 1 - (k.val + 1), by omega⟩)) := by
      rw [← finSum_cast hr1, finSum_succ_first]
      congr 1
      · simp only [pow_zero, one_mul, Nat.sub_zero, pr2.map_mul, hA2.pr2_h]
      · apply finSum_congr; intro k
        simp only [Fin.val_succ]
        rw [pr2.map_mul, hA2.pr2_h, ← mul_assoc, mul_comm h2 (h1 ^ (k.val + 1)), mul_assoc]
    rw [hLHS, hRHS]
    have hdiff :
        finSum (fun k : Fin (r - 1) => h1 ^ (k.val + 1) * pr2.toFun (quotChernClass c A h ⟨r - 1 - k.val, by omega⟩)) -
        finSum (fun k : Fin (r - 1) => h1 ^ (k.val + 1) * pr2.toFun (h * quotChernClass c A h ⟨r - 1 - (k.val + 1), by omega⟩)) =
        finSum (fun k : Fin (r - 1) => A2.algebraMap (c ⟨r - 1 - k.val, by omega⟩) * h1 ^ (k.val + 1)) := by
      rw [sub_eq_add_neg, ← finSum_neg, ← finSum_add]
      apply finSum_congr; intro k
      have hrec := hq_rec ⟨r - 1 - k.val, by omega⟩ (by dsimp only; omega)
      have hpr2_sub : pr2.toFun (quotChernClass c A h ⟨r - 1 - k.val, by omega⟩) -
          pr2.toFun (h * quotChernClass c A h ⟨r - 1 - (k.val + 1), by omega⟩) =
          A2.algebraMap (c ⟨r - 1 - k.val, by omega⟩) := by
        have hsub_eq : (⟨r - 1 - k.val - 1, by omega⟩ : Fin r) = ⟨r - 1 - (k.val + 1), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hsub_eq] at hrec
        have h1' := congrArg pr2.toFun hrec
        rw [pr2.commutes] at h1'
        rw [← h1']
        have hmap_sub : ∀ u v : A.carrier, pr2.toFun (u - v) = pr2.toFun u - pr2.toFun v := by
          intro u v; apply r_eq_sub_of_add_eq; rw [← pr2.map_add, r_sub_add_cancel]
        exact (hmap_sub _ _).symm
      rw [← r_mul_neg, ← mul_add, ← sub_eq_add_neg, hpr2_sub, mul_comm]
    have htop2 : pr2.toFun (h * quotChernClass c A h ⟨r - 1, by omega⟩) = -A2.algebraMap (c ⟨r, by omega⟩) := by
      apply r_eq_neg_left
      rw [← pr2.commutes, ← pr2.map_add, hq_top, rAlgHom_map_zero]
    have hrearr : ∀ a b d e : A2.carrier, (a + b) - (d + e) = (a - e) + b + (-d) := by
      intro a b d e
      rw [sub_eq_add_neg, sub_eq_add_neg, r_neg_add, add_assoc a b, add_comm b (-d + -e),
          add_comm (-d) (-e), ← add_assoc a (-e + -d), ← add_assoc a (-e),
          add_assoc (a + -e), add_comm (-d) b, ← add_assoc]
    rw [hrearr, hdiff, htop2, r_neg_neg]
    have heval1 : evalChernPoly c A2 h1 =
        finSum (fun k : Fin (r - 1) => A2.algebraMap (c ⟨r - 1 - k.val, by omega⟩) * h1 ^ (k.val + 1)) +
        h1 ^ r + A2.algebraMap (c ⟨r, by omega⟩) := by
      unfold evalChernPoly
      rw [finSum_succ_first]
      simp only [Nat.sub_zero, pow_zero, mul_one]
      rw [add_comm (A2.algebraMap (c ⟨r, by omega⟩))]
      congr 1
      rw [finSum_split_lt (r - 1) (by omega)]
      congr 1
      · apply finSum_congr; intro k
        have hfin : (⟨r - k.val.succ, by omega⟩ : Fin (r + 1)) = ⟨r - 1 - k.val, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        simp only [Fin.val_succ]
        rw [hfin]
      · have h1' : 1 = r - (r - 1) := by omega
        rw [← finSum_cast h1']; simp only [finSum, zero_add]
        have hsub : r - (((r - 1) + 0) + 1) = 0 := by omega
        have hpow : ((r - 1) + 0) + 1 = r := by omega
        have hc0' : c ⟨r - (((r - 1) + 0) + 1), by omega⟩ = 1 := by
          have he : (⟨r - (((r - 1) + 0) + 1), by omega⟩ : Fin (r + 1)) = ⟨0, by omega⟩ := Fin.ext hsub
          rw [he]; exact hc0
        change A2.algebraMap (c ⟨r - (((r - 1) + 0) + 1), by omega⟩) * h1 ^ (((r - 1) + 0) + 1) = h1 ^ r
        rw [hc0', hpow, A2.map_one, one_mul]
    rw [← heval1, hA2.chern_rel1]

  have hdiag_ann_of : ∀ Δ' : A2.carrier, (h1 - h2) * Δ' = 0 →
      ∀ x : A.carrier, (pr1.toFun x - pr2.toFun x) * Δ' = 0 := by
    intro Δ' h12 x
    have hpow : ∀ k : Nat, h1 ^ k * Δ' = h2 ^ k * Δ' := by
      intro k; induction k with
      | zero => simp only [pow_zero]
      | succ m ih =>
        have hstep : h1 * Δ' = h2 * Δ' := r_sub_eq_zero_mp (by rw [← r_sub_mul]; exact h12)
        rw [pow_succ, mul_assoc, hstep, ← mul_assoc, mul_comm (h1 ^ m) h2, mul_assoc, ih,
            ← mul_assoc, mul_comm h2, ← pow_succ]
    rcases hA.basis_repr x with ⟨ax, hax, _⟩
    rw [hax, rAlgHom_map_finSum, rAlgHom_map_finSum, r_sub_mul, ← finSum_mul_right, ← finSum_mul_right]
    apply r_sub_eq_zero_mpr
    apply finSum_congr; intro i
    rw [pr1.map_mul, pr2.map_mul, pr1.commutes, pr2.commutes, rAlgHom_map_pow, rAlgHom_map_pow,
        hA2.pr1_h, hA2.pr2_h, mul_assoc, mul_assoc, hpow i.val]

  have hpart_a : ∀ x : A.carrier, (pr1.toFun x - pr2.toFun x) * Δ = 0 :=
    hdiag_ann_of Δ hh12_Δ

  -- (b) Reproducing kernel on both factors
  have hpush2_Δ : push2 Δ = 1 := by
    rw [hΔ_pr2, hpush2_finSum]
    have h1' : finSum (fun i : Fin r => push2 (h1 ^ i.val * pr2.toFun (quotChernClass c A h ⟨r - 1 - i.val, by omega⟩))) =
        finSum (fun i : Fin r => if i.val = r - 1 then (1 : A.carrier) else 0) := by
      apply finSum_congr; intro i
      rw [mul_comm, hpush2.proj_formula, hpush2.push_pow i]
      by_cases hi : i.val = r - 1
      · have he : (⟨r - 1 - i.val, by omega⟩ : Fin r) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [he, hq0]; simp [hi]
      · simp only [hi, ↓reduceIte, mul_zero]
    rw [h1', finSum_ite_val_eq (r - 1) (by omega)]

  have hpush1_Δ : push1 Δ = 1 := by
    rw [hΔ_pr1, hpush1_finSum]
    have h1' : finSum (fun j : Fin r => push1 (pr1.toFun (quotChernClass c A h ⟨r - 1 - j.val, by omega⟩) * h2 ^ j.val)) =
        finSum (fun j : Fin r => if j.val = r - 1 then (1 : A.carrier) else 0) := by
      apply finSum_congr; intro j
      rw [hpush1.proj_formula, hpush1.push_pow j]
      by_cases hj : j.val = r - 1
      · have he : (⟨r - 1 - j.val, by omega⟩ : Fin r) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [he, hq0]; simp [hj]
      · simp only [hj, ↓reduceIte, mul_zero]
    rw [h1', finSum_ite_val_eq (r - 1) (by omega)]

  have hpart_b : ∀ x : A.carrier, push2 (pr1.toFun x * Δ) = x ∧ push1 (pr2.toFun x * Δ) = x := by
    intro x
    have heq : pr1.toFun x * Δ = pr2.toFun x * Δ :=
      r_sub_eq_zero_mp (by rw [← r_sub_mul]; exact hpart_a x)
    constructor
    · rw [heq, hpush2.proj_formula, hpush2_Δ, mul_one]
    · rw [← heq, hpush1.proj_formula, hpush1_Δ, mul_one]

  -- (e) Fiberwise Poincaré / Frobenius dual-basis orthogonality
  have hpart_e : ∀ i j : Fin r,
      push (h ^ i.val * quotChernClass c A h ⟨r - 1 - j.val, by omega⟩) =
        if i = j then 1 else 0 := by
    intro i j
    by_cases hlt : i.val < j.val
    · have hne : i ≠ j := fun heq => by rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
      simp only [hne, ↓reduceIte]
      unfold quotChernClass
      rw [← finSum_mul_left, hpush_finSum]
      rw [finSum_congr (g := fun _ => (0 : R))]
      · exact finSum_zero _
      · intro t
        rw [← mul_assoc, mul_comm (h ^ i.val), mul_assoc, ← r_pow_add, hpush.map_smul]
        have htlt : t.val < r - 1 - j.val + 1 := t.isLt
        have hp := hpush.push_pow ⟨i.val + t.val, by omega⟩
        have hne2 : i.val + t.val ≠ r - 1 := by omega
        simp only [hne2, ↓reduceIte] at hp
        rw [hp, mul_zero]
    · by_cases heq_val : i.val = j.val
      · have hij : i = j := Fin.ext heq_val
        subst hij
        simp only [↓reduceIte]
        unfold quotChernClass
        rw [← finSum_mul_left, hpush_finSum]
        have h1' : finSum (fun t : Fin (r - 1 - i.val + 1) =>
              push (h ^ i.val * (A.algebraMap (c ⟨r - 1 - i.val - t.val, by omega⟩) * h ^ t.val))) =
            finSum (fun t : Fin (r - 1 - i.val + 1) =>
              if t.val = r - 1 - i.val then (1 : R) else 0) := by
          apply finSum_congr; intro t
          rw [← mul_assoc, mul_comm (h ^ i.val), mul_assoc, ← r_pow_add, hpush.map_smul]
          have hlt_r : i.val + t.val < r := by omega
          have hp := hpush.push_pow ⟨i.val + t.val, hlt_r⟩
          by_cases ht : t.val = r - 1 - i.val
          · have hdeg : i.val + t.val = r - 1 := by omega
            have he : (⟨r - 1 - i.val - t.val, by omega⟩ : Fin (r + 1)) = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [he, hc0, one_mul]
            simp only [hdeg, ↓reduceIte] at hp
            rw [hdeg]
            simp only [ht, ↓reduceIte]; exact hp
          · have hdeg : i.val + t.val ≠ r - 1 := by omega
            simp only [hdeg, ht, ↓reduceIte] at hp ⊢
            rw [hp, mul_zero]
        rw [h1', finSum_ite_val_eq (r - 1 - i.val) (by omega)]
      · have hgt : j.val < i.val := by omega
        have hne : i ≠ j := fun heq => by rw [heq] at hgt; exact Nat.lt_irrefl _ hgt
        simp only [hne, ↓reduceIte]
        have hsplit := hA.chern_rel
        unfold evalChernPoly at hsplit
        rw [finSum_split_lt (j.val + 1) (by omega)] at hsplit
        have htail : finSum (fun t : Fin (r + 1 - (j.val + 1)) =>
              A.algebraMap (c ⟨r - (j.val + 1 + t.val), by omega⟩) * h ^ (j.val + 1 + t.val)) =
            h ^ (j.val + 1) * quotChernClass c A h ⟨r - 1 - j.val, by omega⟩ := by
          unfold quotChernClass
          have heq_n : (r - 1 - j.val) + 1 = r + 1 - (j.val + 1) := by omega
          rw [← finSum_cast heq_n, ← finSum_mul_left]
          apply finSum_congr; intro t
          have hfin : (⟨r - (j.val + 1 + t.val), by omega⟩ : Fin (r + 1)) = ⟨r - 1 - j.val - t.val, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          dsimp only
          rw [r_pow_add, mul_comm (h ^ (j.val + 1)) (h ^ t.val), ← mul_assoc, mul_comm (A.algebraMap (c ⟨r - (j.val + 1 + t.val), by omega⟩) * h ^ t.val) (h ^ (j.val + 1)), hfin]
        rw [htail] at hsplit
        have hneg_eq : h ^ (j.val + 1) * quotChernClass c A h ⟨r - 1 - j.val, by omega⟩ =
            -finSum (fun m : Fin (j.val + 1) => A.algebraMap (c ⟨r - m.val, by omega⟩) * h ^ m.val) :=
          r_eq_neg_right hsplit
        have hpow_split : h ^ i.val = h ^ (i.val - (j.val + 1)) * h ^ (j.val + 1) := by
          rw [← r_pow_add]; congr 1; omega
        rw [hpow_split, mul_assoc, hneg_eq, r_mul_neg, hpush_neg, ← finSum_mul_left, hpush_finSum]
        rw [finSum_congr (g := fun _ => (0 : R))]
        · rw [finSum_zero, r_neg_zero]
        · intro m
          rw [← mul_assoc, mul_comm (h ^ (i.val - (j.val + 1))), mul_assoc, ← r_pow_add, hpush.map_smul]
          have hp := hpush.push_pow ⟨i.val - (j.val + 1) + m.val, by omega⟩
          have hne2 : i.val - (j.val + 1) + m.val ≠ r - 1 := by omega
          simp only [hne2, ↓reduceIte] at hp
          rw [hp, mul_zero]

  have hpush2_pr1 : ∀ y : A.carrier, push2 (pr1.toFun y) = A.algebraMap (push y) := by
    intro y
    rcases hA.basis_repr y with ⟨ay, hay, _⟩
    rw [hay, rAlgHom_map_finSum, hpush2_finSum, hpush_finSum]
    rw [finSum_map_add A.algebraMap A.map_zero A.map_add]
    apply finSum_congr; intro i
    rw [pr1.map_mul, pr1.commutes, rAlgHom_map_pow, hA2.pr1_h]
    have hsmul : A2.algebraMap (ay i) * h1 ^ i.val = pr2.toFun (A.algebraMap (ay i)) * h1 ^ i.val := by
      rw [pr2.commutes]
    rw [hsmul, hpush2.proj_formula, hpush2.push_pow i, hpush.map_smul, hpush.push_pow i]
    by_cases hi : i.val = r - 1
    · simp only [hi, ↓reduceIte, mul_one]
    · simp only [hi, ↓reduceIte, mul_zero, A.map_zero]

  -- (c) Uniqueness
  have hpart_c : ∀ Δ' : A2.carrier,
      ((∀ x : A.carrier, push2 (pr1.toFun x * Δ') = x) ∨
       ((h1 - h2) * Δ' = 0 ∧ push2 Δ' = 1)) → Δ' = Δ := by
    intro Δ' hcond
    have hrep : ∀ x : A.carrier, push2 (pr1.toFun x * Δ') = x := by
      rcases hcond with h1' | ⟨h12, hnorm⟩
      · exact h1'
      · intro x
        have heq : pr1.toFun x * Δ' = pr2.toFun x * Δ' :=
          r_sub_eq_zero_mp (by rw [← r_sub_mul]; exact hdiag_ann_of Δ' h12 x)
        rw [heq, hpush2.proj_formula, hnorm, mul_one]
    apply r_sub_eq_zero_mp
    rcases hA2.kunneth_basis (Δ' - Δ) with ⟨d, hd_eq, _⟩
    rw [hd_eq]
    have hd_zero : ∀ k j : Fin r, d k j = 0 := by
      intro k
      have hzero_k : push2 (pr1.toFun (quotChernClass c A h ⟨r - 1 - k.val, by omega⟩) * (Δ' - Δ)) = 0 := by
        rw [r_mul_sub, sub_eq_add_neg, hpush2.map_add, hpush2_neg, hrep, (hpart_b _).1, r_add_neg_cancel]
      rw [hd_eq] at hzero_k
      have hexpand : push2 (pr1.toFun (quotChernClass c A h ⟨r - 1 - k.val, by omega⟩) *
            finSum (fun i : Fin r => finSum (fun j : Fin r => A2.algebraMap (d i j) * h1 ^ i.val * h2 ^ j.val))) =
          finSum (fun j : Fin r => A.algebraMap (d k j) * h ^ j.val) := by
        rw [finSum_comm, ← finSum_mul_left, hpush2_finSum]
        apply finSum_congr; intro j
        rw [← finSum_mul_left, hpush2_finSum]
        have hinner : finSum (fun i : Fin r =>
              push2 (pr1.toFun (quotChernClass c A h ⟨r - 1 - k.val, by omega⟩) *
                (A2.algebraMap (d i j) * h1 ^ i.val * h2 ^ j.val))) =
            finSum (fun i : Fin r => if i = k then A.algebraMap (d i j) * h ^ j.val else 0) := by
          apply finSum_congr; intro i
          have hrew : pr1.toFun (quotChernClass c A h ⟨r - 1 - k.val, by omega⟩) *
                (A2.algebraMap (d i j) * h1 ^ i.val * h2 ^ j.val) =
              pr2.toFun (A.algebraMap (d i j) * h ^ j.val) *
                pr1.toFun (h ^ i.val * quotChernClass c A h ⟨r - 1 - k.val, by omega⟩) := by
            rw [pr2.map_mul, pr2.commutes, rAlgHom_map_pow, hA2.pr2_h,
                pr1.map_mul, rAlgHom_map_pow, hA2.pr1_h]
            rw [mul_comm (h1 ^ i.val) (pr1.toFun (quotChernClass c A h ⟨r - 1 - k.val, by omega⟩))]
            rw [mul_comm (A2.algebraMap (d i j) * h2 ^ j.val), mul_assoc, mul_assoc]
            congr 1
            rw [← mul_assoc, mul_comm (A2.algebraMap (d i j)) (h1 ^ i.val), mul_assoc]
          rw [hrew, hpush2.proj_formula, hpush2_pr1, hpart_e i k]
          by_cases hik : i = k
          · simp only [hik, ↓reduceIte, A.map_one, mul_one]
          · simp only [hik, ↓reduceIte, A.map_zero, mul_zero]
        rw [hinner, finSum_ite_eq]
      rw [hexpand] at hzero_k
      rcases hA.basis_repr (0 : A.carrier) with ⟨_, _, hz0_uniq⟩
      have hz_all : (0 : A.carrier) = finSum (fun j : Fin r => A.algebraMap (0 : R) * h ^ j.val) := by
        symm; rw [finSum_congr (g := fun _ => (0 : A.carrier))]
        · exact finSum_zero r
        · intro j; rw [A.map_zero, zero_mul]
      intro j
      have h1' := hz0_uniq (fun j' => d k j') hzero_k.symm j
      have h2' := hz0_uniq (fun _ => (0 : R)) hz_all j
      rw [h1', h2']
    rw [finSum_congr (g := fun _ => (0 : A2.carrier))]
    · exact finSum_zero r
    · intro i
      rw [finSum_congr (g := fun _ => (0 : A2.carrier))]
      · exact finSum_zero r
      · intro j; rw [hd_zero i j, A2.map_zero, zero_mul, zero_mul]

  -- (f) Diagonal pullback δ*(Δ) = f'(h) and π_*(δ*(Δ)) = r
  have hpart_f : ∀ δ : RAlgHom A2 A, δ.toFun h1 = h → δ.toFun h2 = h →
      δ.toFun Δ = chernPolyDeriv c A h ∧ push (δ.toFun Δ) = (r : R) := by
    intro δ hδ1 hδ2
    have hpull : δ.toFun Δ = chernPolyDeriv c A h := by
      unfold Δ relDiagClass chernPolyDeriv
      rw [rAlgHom_map_finSum]
      have h1' : finSum (fun i : Fin r => δ.toFun (finSum (fun j : Fin r =>
            A2.algebraMap (relDiagCoeff c i j) * h1 ^ i.val * h2 ^ j.val))) =
          finSum (fun i : Fin r => finSum (fun j : Fin r =>
            if hij : i.val + j.val ≤ r - 1 then
              A.algebraMap (c ⟨r - 1 - (i.val + j.val), by omega⟩) * h ^ (i.val + j.val)
            else 0)) := by
        apply finSum_congr; intro i
        rw [rAlgHom_map_finSum]
        apply finSum_congr; intro j
        rw [δ.map_mul, δ.map_mul, δ.commutes, rAlgHom_map_pow, rAlgHom_map_pow, hδ1, hδ2]
        unfold relDiagCoeff
        by_cases hij : i.val + j.val ≤ r - 1
        · simp only [hij, ↓reduceDIte, mul_assoc, ← r_pow_add]
        · simp only [hij, ↓reduceDIte, A.map_zero, zero_mul]
      rw [h1']
      have h2' : ∀ i : Fin r,
          finSum (fun j : Fin r =>
            if hij : i.val + j.val ≤ r - 1 then
              A.algebraMap (c ⟨r - 1 - (i.val + j.val), by omega⟩) * h ^ (i.val + j.val)
            else 0) =
          finSum (fun k : Fin r =>
            if k.val ≤ r - 1 - i.val then
              A.algebraMap (c ⟨k.val, by omega⟩) * h ^ (r - 1 - k.val)
            else 0) := by
        intro i
        have hle : r - i.val ≤ r := by omega
        have hL : finSum (fun j : Fin r =>
            if hij : i.val + j.val ≤ r - 1 then
              A.algebraMap (c ⟨r - 1 - (i.val + j.val), by omega⟩) * h ^ (i.val + j.val)
            else 0) =
            finSum (fun j : Fin (r - i.val) =>
              A.algebraMap (c ⟨r - 1 - i.val - j.val, by omega⟩) * h ^ (i.val + j.val)) := by
          rw [← finSum_pad_zero hle]
          apply finSum_congr; intro j
          by_cases hij : i.val + j.val ≤ r - 1
          · have hlt : j.val < r - i.val := by omega
            simp only [hij, hlt, ↓reduceDIte]
            have hfin : (⟨r - 1 - (i.val + j.val), by omega⟩ : Fin (r + 1)) = ⟨r - 1 - i.val - j.val, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin]
          · have hnot : ¬ (j.val < r - i.val) := by omega
            simp only [hij, hnot, ↓reduceDIte]
        have hR : finSum (fun k : Fin r =>
            if k.val ≤ r - 1 - i.val then
              A.algebraMap (c ⟨k.val, by omega⟩) * h ^ (r - 1 - k.val)
            else 0) =
            finSum (fun k : Fin (r - i.val) =>
              A.algebraMap (c ⟨k.val, by omega⟩) * h ^ (r - 1 - k.val)) := by
          rw [← finSum_pad_zero hle]
          apply finSum_congr; intro k
          by_cases hk : k.val ≤ r - 1 - i.val
          · have hlt : k.val < r - i.val := by omega
            simp only [hk, hlt, ↓reduceIte, ↓reduceDIte]
          · have hnot : ¬ (k.val < r - i.val) := by omega
            simp only [hk, hnot, ↓reduceIte, ↓reduceDIte]
        rw [hL, hR]
        have hrev : ∀ (m : Nat) (g : Fin m → A.carrier),
            finSum (fun j : Fin m => g ⟨m - 1 - j.val, by omega⟩) = finSum g := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ d ih =>
            intro g
            rw [finSum_succ_first]
            simp only [finSum]
            rw [add_comm]
            congr 1
            · have hsub : ∀ j : Fin d, d + 1 - 1 - j.succ.val = d - 1 - j.val := by
                intro j; simp only [Fin.val_succ]; omega
              rw [finSum_congr (fun j : Fin d => by
                change g ⟨d + 1 - 1 - j.succ.val, by omega⟩ = g (Fin.castSucc ⟨d - 1 - j.val, by omega⟩)
                exact congrArg g (Fin.ext (hsub j)))]
              exact ih (fun j => g j.castSucc)
        have h3 := hrev (r - i.val) (fun k : Fin (r - i.val) =>
          A.algebraMap (c ⟨k.val, by omega⟩) * h ^ (r - 1 - k.val))
        rw [← h3]
        apply finSum_congr; intro j
        have hfin : (⟨r - 1 - i.val - j.val, by omega⟩ : Fin (r + 1)) = ⟨r - i.val - 1 - j.val, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have he2 : i.val + j.val = r - 1 - (r - i.val - 1 - j.val) := by omega
        dsimp only; rw [he2, hfin]
      rw [finSum_congr h2', finSum_comm]
      apply finSum_congr; intro k
      have hle : r - k.val ≤ r := by omega
      have hpad : finSum (fun i : Fin r =>
          if k.val ≤ r - 1 - i.val then
            A.algebraMap (c ⟨k.val, by omega⟩) * h ^ (r - 1 - k.val)
          else 0) =
          finSum (fun _ : Fin (r - k.val) =>
            A.algebraMap (c ⟨k.val, by omega⟩) * h ^ (r - 1 - k.val)) := by
        rw [← finSum_pad_zero hle]
        apply finSum_congr; intro i
        by_cases hi : i.val < r - k.val
        · have hk : k.val ≤ r - 1 - i.val := by omega
          simp only [hi, hk, ↓reduceIte, ↓reduceDIte]
        · have hnot : ¬ (k.val ≤ r - 1 - i.val) := by omega
          simp only [hi, hnot, ↓reduceIte, ↓reduceDIte]
      rw [hpad, finSum_const_nat, ← mul_assoc, ← alg_map_natCast, ← A.map_mul]
    refine ⟨hpull, ?_⟩
    rw [hpull]
    unfold chernPolyDeriv
    rw [hpush_finSum]
    have h1' : finSum (fun k : Fin r =>
          push (A.algebraMap ((r - k.val : Nat) * c ⟨k.val, by omega⟩) * h ^ (r - 1 - k.val))) =
        finSum (fun k : Fin r => if k.val = 0 then (r : R) else 0) := by
      apply finSum_congr; intro k
      rw [hpush.map_smul, hpush.push_pow ⟨r - 1 - k.val, by omega⟩]
      by_cases hk : k.val = 0
      · have he : (⟨k.val, by omega⟩ : Fin (r + 1)) = ⟨0, by omega⟩ := Fin.ext hk
        rw [he, hc0]
        simp only [hk, Nat.sub_zero, ↓reduceIte, mul_one]
      · have hdeg : r - 1 - k.val ≠ r - 1 := by omega
        simp only [hk, hdeg, ↓reduceIte, mul_zero]
    rw [h1', finSum_ite_val_eq 0 (by omega)]

  exact ⟨hpart_a, hpart_b, hpart_c, ⟨hq0, hq_rec, hq_top, hΔ_pr2, hΔ_pr1⟩, hpart_e, hpart_f⟩

end OMA.P_mo_239965

theorem OMA.solution : type_of% @OMA.S_mo_239965.main :=
  fun R _ r hr c hc0 =>
    ⟨OMA.P_mo_239965.part1_existence R r hr c hc0,
     OMA.P_mo_239965.part2_universal R r hr c hc0⟩
