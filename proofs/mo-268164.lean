import OMAStatements.S_mo_268164
import Mathlib
-- Credit: @pankajarm
/-!
Biswas's orbifold bundle of a rank 2 parabolic bundle, by direct bookkeeping of coefficients.
1. A Laurent polynomial is determined by its coefficients, and all operations are read off there.
2. The specified graded modules are transported once to concrete coordinates
   (`Fin m2 → R` for the quotient, pairs of Laurent polynomials for `W2`).
3. The map `W2 → K` reads the coefficients of the first entry at `-m2, ..., -1`.
4. Obstruction: replace a preimage of `e_0` by its homogeneous part of degree `s`. If `-m2` is not
   congruent to `s`, this part is divisible by `u` in `W2`, so its image has no `e_0` coordinate.
   If `2 * m2 ≤ N`, the part of degree `j < m2` is divisible by `u ^ (j + 1)`, so every
   coordinate of the image vanishes.
-/

open OMA.S_mo_268164

namespace X268164

/-! ### The ground ring -/

section ring
variable {R : CommRingData}

lemma add_zero' (a : R.Carrier) : R.add a R.zero = a := by rw [R.add_comm, R.zero_add]

lemma add_eq_self {a b : R.Carrier} (h : R.add a b = b) : a = R.zero := by
  have h1 : R.add (R.add a b) (R.neg b) = R.add b (R.neg b) := by rw [h]
  have h2 : R.add b (R.neg b) = R.zero := by rw [R.add_comm, R.add_left_neg]
  rwa [R.add_assoc, h2, add_zero'] at h1

lemma mul_zero' (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply add_eq_self (b := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add]

lemma mul_one' (a : R.Carrier) : R.mul a R.one = a := by rw [R.mul_comm, R.one_mul]

end ring

/-! ### Laurent polynomials through coefficients -/

section laurent
variable {R : CommRingData}

lemma lext {f g : LaurentPoly R} (h : ∀ n, lCoeff f n = lCoeff g n) : f = g := by
  induction f using Quotient.ind
  induction g using Quotient.ind
  exact Quotient.sound h

@[simp] lemma coeff_zero (n : ℤ) : lCoeff (lZero R) n = R.zero := rfl

@[simp] lemma coeff_add (f g : LaurentPoly R) (n : ℤ) :
    lCoeff (lAdd f g) n = R.add (lCoeff f n) (lCoeff g n) := by
  induction f using Quotient.ind
  induction g using Quotient.ind
  rfl

@[simp] lemma coeff_shift (k : ℤ) (f : LaurentPoly R) (n : ℤ) :
    lCoeff (lShift k f) n = lCoeff f (n - k) := by
  induction f using Quotient.ind
  rfl

/-- Apply a zero-preserving map to each coefficient, the map may depend on the degree. -/
def lMap (φ : ℤ → R.Carrier → R.Carrier) (hφ : ∀ n, φ n R.zero = R.zero) (f : LaurentPoly R) :
    LaurentPoly R :=
  Quotient.lift
    (fun a : RawLaurent R => Quotient.mk (laurentSetoid R)
      ⟨fun n => φ n (a.coeff n), a.lo, a.hi,
       fun n hn => by rw [a.zero_below n hn, hφ],
       fun n hn => by rw [a.zero_above n hn, hφ]⟩)
    (fun _ _ (hf : ∀ m, _) => Quotient.sound fun n => congrArg (φ n) (hf n))
    f

@[simp] lemma coeff_map (φ : ℤ → R.Carrier → R.Carrier) (hφ : ∀ n, φ n R.zero = R.zero)
    (f : LaurentPoly R) (n : ℤ) : lCoeff (lMap φ hφ f) n = φ n (lCoeff f n) := by
  induction f using Quotient.ind
  rfl

/-- Negation. -/
def lNeg (f : LaurentPoly R) : LaurentPoly R :=
  lMap (fun _ x => R.neg x) (fun _ => by rw [← add_zero' (R.neg R.zero), R.add_left_neg]) f

/-- Multiplication by a scalar. -/
def lSmul (c : R.Carrier) (f : LaurentPoly R) : LaurentPoly R :=
  lMap (fun _ x => R.mul c x) (fun _ => mul_zero' c) f

/-- The homogeneous part of degree `i`. -/
def lProj {N : ℕ} (hN : 0 < N) (i : Fin N) (f : LaurentPoly R) : LaurentPoly R :=
  lMap (fun n x => if intModFin N hN n = i then x else R.zero) (fun _ => by simp) f

@[simp] lemma coeff_neg (f : LaurentPoly R) (n : ℤ) :
    lCoeff (lNeg f) n = R.neg (lCoeff f n) := by simp [lNeg]

@[simp] lemma coeff_smul (c : R.Carrier) (f : LaurentPoly R) (n : ℤ) :
    lCoeff (lSmul c f) n = R.mul c (lCoeff f n) := by simp [lSmul]

@[simp] lemma coeff_proj {N : ℕ} (hN : 0 < N) (i : Fin N) (f : LaurentPoly R) (n : ℤ) :
    lCoeff (lProj hN i f) n = if intModFin N hN n = i then lCoeff f n else R.zero := by
  simp [lProj]

/-- The Laurent polynomial with coefficients `y` in degrees `-m, ..., -1`. -/
def lOfFin {m : ℕ} (y : Fin m → R.Carrier) : LaurentPoly R :=
  Quotient.mk (laurentSetoid R)
    ⟨fun n => if h : 0 ≤ n + m ∧ n < 0 then y ⟨(n + m).toNat, by omega⟩ else R.zero, -m, 0,
     fun n hn => dif_neg (by omega), fun n hn => dif_neg (by omega)⟩

lemma coeff_ofFin {m : ℕ} (y : Fin m → R.Carrier) (n : ℤ) :
    lCoeff (lOfFin y) n = if h : 0 ≤ n + m ∧ n < 0 then y ⟨(n + m).toNat, by omega⟩ else R.zero :=
  rfl

lemma coeff_ofFin' {m : ℕ} (y : Fin m → R.Carrier) (j : Fin m) :
    lCoeff (lOfFin y) (-(m : ℤ) + (j.val : ℤ)) = y j := by
  rw [coeff_ofFin, dif_pos (by omega)]
  congr 1
  ext
  simp

end laurent

/-! ### Residues -/

lemma intMod_eq_iff {N : ℕ} (hN : 0 < N) (a : ℤ) (i : Fin N) :
    intModFin N hN a = i ↔ a % (N : ℤ) = (i.val : ℤ) := by
  have := Int.emod_nonneg a (by omega : (N : ℤ) ≠ 0)
  rw [Fin.ext_iff]
  simp only [intModFin]
  omega

lemma intMod_eq_intMod_iff {N : ℕ} (hN : 0 < N) (a b : ℤ) :
    intModFin N hN a = intModFin N hN b ↔ (N : ℤ) ∣ a - b := by
  have hb := Int.emod_nonneg b (by omega : (N : ℤ) ≠ 0)
  rw [intMod_eq_iff]
  simp only [intModFin, Int.toNat_of_nonneg hb]
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]

lemma intMod_succ {N : ℕ} (hN : 0 < N) (a : ℤ) (i : Fin N) :
    intModFin N hN a = ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩ ↔ intModFin N hN (a - 1) = i := by
  have h1 : (⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) = intModFin N hN ((i.val : ℤ) + 1) := by
    symm
    rw [intMod_eq_iff]
    push_cast
    rfl
  have h2 : i = intModFin N hN (i.val : ℤ) := by
    symm
    rw [intMod_eq_iff]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1, intMod_eq_intMod_iff]
  conv_rhs => rw [h2, intMod_eq_intMod_iff]
  rw [show a - ((i.val : ℤ) + 1) = a - 1 - i.val by ring]

/-- A nonzero multiple of `N` is at least `N` away from zero. -/
lemma dvd_cases {N : ℕ} {a : ℤ} (h : (N : ℤ) ∣ a) : a = 0 ∨ (N : ℤ) ≤ a ∨ a ≤ -(N : ℤ) := by
  obtain ⟨k, rfl⟩ := h
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · right; right; nlinarith
  · left; simp
  · right; left; nlinarith

/-! ### Finite sums -/

section sums
variable {R : CommRingData} {N : ℕ} {hN : 0 < N} (M : GradedSMod R N hN)

lemma sum_zero (φ : M.Carrier → R.Carrier) (h0 : φ M.zero = R.zero)
    (ha : ∀ x y, φ (M.add x y) = R.add (φ x) (φ y)) :
    ∀ (k : ℕ) (g : Fin k → M.Carrier), (∀ i, φ (g i) = R.zero) → φ (modFinSum M k g) = R.zero
  | 0, _, _ => h0
  | k + 1, g, hg => by
    rw [modFinSum, ha, hg, sum_zero φ h0 ha k _ (fun i => hg _), R.zero_add]

lemma sum_single (φ : M.Carrier → R.Carrier) (h0 : φ M.zero = R.zero)
    (ha : ∀ x y, φ (M.add x y) = R.add (φ x) (φ y)) :
    ∀ (k : ℕ) (g : Fin k → M.Carrier) (i0 : Fin k), (∀ i, i ≠ i0 → φ (g i) = R.zero) →
      φ (modFinSum M k g) = φ (g i0)
  | 0, _, i0, _ => i0.elim0
  | k + 1, g, i0, hg => by
    rw [modFinSum, ha]
    by_cases h : i0.val = k
    · have : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = i0 := Fin.ext h.symm
      rw [this, sum_zero M φ h0 ha k _ (fun i => hg _ ?_), R.zero_add]
      intro hi
      have := congrArg Fin.val hi
      simp only at this
      omega
    · rw [hg ⟨k, _⟩ (fun hi => h (congrArg Fin.val hi).symm), add_zero',
        sum_single φ h0 ha k _ ⟨i0.val, by omega⟩ (fun i hi => hg _ ?_)]
      intro hi'
      exact hi (Fin.ext (congrArg Fin.val hi' :))

end sums

/-! ### Coordinates on the specified modules -/

section coords
variable {R : CommRingData} {N : ℕ} {hN : 0 < N}

/-- `e` identifies `K` with the shifted quotient module. -/
structure KCoord (m2 : ℕ) (s : ℤ) (K : GradedSMod R N hN) (e : K.Carrier → Fin m2 → R.Carrier) :
    Prop where
  inj : Function.Injective e
  surj : Function.Surjective e
  zero : ∀ j, e K.zero j = R.zero
  add : ∀ x y j, e (K.add x y) j = R.add (e x j) (e y j)
  smul : ∀ c x j, e (K.smul c x) j = R.mul c (e x j)
  actU : ∀ x j, e (K.actU x) j = if h : 0 < j.val then e x ⟨j.val - 1, by omega⟩ else R.zero
  proj : ∀ i x j, e (K.proj i x) j =
    if intModFin N hN (-(N : ℤ) + s + (j.val : ℤ)) = i then e x j else R.zero

lemma exists_kCoord {m2 : ℕ} {s : ℤ} {K : GradedSMod R N hN} (h : IsKShiftMod R N hN m2 s K) :
    ∃ e, KCoord m2 s K e := by
  obtain ⟨Carrier, zero, add, neg, smul, actU, proj, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
    a11, a12, a13⟩ := K
  obtain ⟨hC, h1, h2, h3, h4, h5⟩ := h
  dsimp only at hC
  subst hC
  exact ⟨fun x => x, fun _ _ h => h, fun y => ⟨y, rfl⟩, h1, h2, h3, h4, h5⟩

/-- `e` identifies `W` with the module of pairs of Laurent polynomials in degrees `≥ -m2`. -/
structure WCoord (m2 : ℕ) (W : GradedSMod R N hN)
    (e : W.Carrier → LaurentPoly R × LaurentPoly R) : Prop where
  inj : Function.Injective e
  mem : ∀ x, InW2 m2 (e x)
  surj : ∀ p, InW2 m2 p → ∃ x, e x = p
  zero1 : ∀ n, lCoeff (e W.zero).1 n = R.zero
  add1 : ∀ x y n, lCoeff (e (W.add x y)).1 n = R.add (lCoeff (e x).1 n) (lCoeff (e y).1 n)
  smul1 : ∀ c x n, lCoeff (e (W.smul c x)).1 n = R.mul c (lCoeff (e x).1 n)
  actU1 : ∀ x n, lCoeff (e (W.actU x)).1 n = lCoeff (e x).1 (n - 1)
  proj1 : ∀ i x n, lCoeff (e (W.proj i x)).1 n =
    if intModFin N hN n = i then lCoeff (e x).1 n else R.zero
  zero2 : ∀ n, lCoeff (e W.zero).2 n = R.zero
  add2 : ∀ x y n, lCoeff (e (W.add x y)).2 n = R.add (lCoeff (e x).2 n) (lCoeff (e y).2 n)
  smul2 : ∀ c x n, lCoeff (e (W.smul c x)).2 n = R.mul c (lCoeff (e x).2 n)
  actU2 : ∀ x n, lCoeff (e (W.actU x)).2 n = lCoeff (e x).2 (n - 1)
  proj2 : ∀ i x n, lCoeff (e (W.proj i x)).2 n =
    if intModFin N hN n = i then lCoeff (e x).2 n else R.zero

lemma wCoord_of {m2 : ℕ} {W : GradedSMod R N hN}
    (hC : W.Carrier = { p : LaurentPoly R × LaurentPoly R // InW2 m2 p })
    (h : IsW2ModWith R N hN m2 W hC) :
    WCoord m2 W (fun x => (hC ▸ x : { p : LaurentPoly R × LaurentPoly R // InW2 m2 p }).val) := by
  obtain ⟨Carrier, zero, add, neg, smul, actU, proj, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
    a11, a12, a13⟩ := W
  dsimp only at hC
  subst hC
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  refine ⟨fun _ _ h => Subtype.ext h, fun x => x.2, fun p hp => ⟨⟨p, hp⟩, rfl⟩,
    ?_, ?_, fun c x n => (h3 c x n).1, ?_, fun i x n => (h5 i x n).1,
    ?_, ?_, fun c x n => (h3 c x n).2, ?_, fun i x n => (h5 i x n).2⟩
  · intro n; dsimp only; rw [h1]; simp
  · intro x y n; dsimp only; rw [h2]; simp
  · intro x n; dsimp only; rw [h4]; simp
  · intro n; dsimp only; rw [h1]; simp
  · intro x y n; dsimp only; rw [h2]; simp
  · intro x n; dsimp only; rw [h4]; simp

lemma KCoord.decomposed {m2 : ℕ} {s : ℤ} {K : GradedSMod R N hN} {e}
    (he : KCoord m2 s K e) : IsGradedDecomposed K := by
  intro x
  apply he.inj
  funext j
  rw [sum_single K (fun y => e y j) (he.zero j) (fun x y => he.add x y j) N _
    (intModFin N hN (-(N : ℤ) + s + (j.val : ℤ)))]
  · rw [he.proj, if_pos rfl]
  · intro i hi
    rw [he.proj, if_neg (Ne.symm hi)]

lemma WCoord.decomposed {m2 : ℕ} {W : GradedSMod R N hN} {e}
    (he : WCoord m2 W e) : IsGradedDecomposed W := by
  intro x
  apply he.inj
  refine Prod.ext (lext fun n => ?_) (lext fun n => ?_)
  · rw [sum_single W (fun y => lCoeff (e y).1 n) (he.zero1 n) (fun x y => he.add1 x y n) N _
      (intModFin N hN n)]
    · rw [he.proj1, if_pos rfl]
    · intro i hi
      rw [he.proj1, if_neg (Ne.symm hi)]
  · rw [sum_single W (fun y => lCoeff (e y).2 n) (he.zero2 n) (fun x y => he.add2 x y n) N _
      (intModFin N hN n)]
    · rw [he.proj2, if_pos rfl]
    · intro i hi
      rw [he.proj2, if_neg (Ne.symm hi)]

/-- The map `W2 → K` reading the coefficients of the first entry in degrees `-m2, ..., -1`. -/
lemma exists_hom {m2 : ℕ} {s : ℤ} (hs : (N : ℤ) ∣ s + m2) {W K : GradedSMod R N hN} {e f}
    (he : WCoord m2 W e) (hf : KCoord m2 s K f) :
    ∃ φ : GradedSHom W K, ∀ x j, f (φ.toFun x) j = lCoeff (e x).1 (-(m2 : ℤ) + (j.val : ℤ)) := by
  choose g hg using hf.surj
  have key : ∀ x j, f (g fun j => lCoeff (e x).1 (-(m2 : ℤ) + (j.val : ℤ))) j =
      lCoeff (e x).1 (-(m2 : ℤ) + (j.val : ℤ)) := fun x j => by rw [hg]
  refine ⟨⟨fun x => g fun j => lCoeff (e x).1 (-(m2 : ℤ) + (j.val : ℤ)), ?_, ?_, ?_, ?_, ?_⟩, key⟩
  · apply hf.inj; funext j
    rw [key, he.zero1, hf.zero]
  · intro x y; apply hf.inj; funext j
    rw [key, he.add1, hf.add, key, key]
  · intro c x; apply hf.inj; funext j
    rw [key, he.smul1, hf.smul, key]
  · intro x; apply hf.inj; funext j
    rw [key, he.actU1, hf.actU]
    split_ifs with h
    · rw [key]
      congr 1
      push_cast [Nat.cast_sub (show 1 ≤ j.val from h)]
      ring
    · exact (he.mem x).1 _ (by omega)
  · intro i x; apply hf.inj; funext j
    rw [key, he.proj1, hf.proj, key]
    have : intModFin N hN (-(N : ℤ) + s + (j.val : ℤ)) =
        intModFin N hN (-(m2 : ℤ) + (j.val : ℤ)) := by
      rw [intMod_eq_intMod_iff]
      have h2 : -(N : ℤ) + s + (j.val : ℤ) - (-(m2 : ℤ) + (j.val : ℤ)) = (s + m2) - N := by ring
      rw [h2]
      exact dvd_sub hs (dvd_refl _)
    rw [this]

lemma inW2_ofFin {m2 : ℕ} (y : Fin m2 → R.Carrier) : InW2 m2 (lOfFin y, lZero R) :=
  ⟨fun n hn => by rw [coeff_ofFin, dif_neg (by omega)], fun n _ => coeff_zero n⟩

lemma hom_surj {m2 : ℕ} {s : ℤ} {W K : GradedSMod R N hN} {e f}
    (he : WCoord m2 W e) (hf : KCoord m2 s K f) (φ : GradedSHom W K)
    (hφ : ∀ x j, f (φ.toFun x) j = lCoeff (e x).1 (-(m2 : ℤ) + (j.val : ℤ))) :
    ∀ y, ∃ x, φ.toFun x = y := by
  intro y
  obtain ⟨x, hx⟩ := he.surj _ (inW2_ofFin (f y))
  refine ⟨x, hf.inj (funext fun j => ?_)⟩
  rw [hφ, hx]
  exact coeff_ofFin' _ j

/-- `u ^ k` shifts coordinates by `k`. -/
lemma KCoord.actUPow {m2 : ℕ} {s : ℤ} {K : GradedSMod R N hN} {f} (hf : KCoord m2 s K f)
    (x : K.Carrier) : ∀ (k : ℕ) (j : Fin m2), f (actUPow K k x) j =
      if h : k ≤ j.val then f x ⟨j.val - k, by omega⟩ else R.zero
  | 0, j => by simp [OMA.S_mo_268164.actUPow]
  | k + 1, j => by
    rw [OMA.S_mo_268164.actUPow, hf.actU]
    split_ifs with h1 h2 h2
    · rw [KCoord.actUPow hf x k, dif_pos (by simp only; omega)]
      congr 1
      ext
      simp only
      omega
    · rw [KCoord.actUPow hf x k, dif_neg (by simp only; omega)]
    · omega
    · rfl

/-- An element of `W2` starting in degree `-m2 + k` is divisible by `u ^ k`. -/
lemma WCoord.exists_pow {m2 : ℕ} {W : GradedSMod R N hN} {e} (he : WCoord m2 W e) :
    ∀ (k : ℕ) (x : W.Carrier), InShiftedS (-(m2 : ℤ) + k) (e x).1 →
      InShiftedS (-(m2 : ℤ) + k) (e x).2 → ∃ y, OMA.S_mo_268164.actUPow W k y = x
  | 0, x, _, _ => ⟨x, rfl⟩
  | k + 1, x, h1, h2 => by
    push_cast at h1 h2
    obtain ⟨z, hz⟩ := he.surj (lShift (-1) (e x).1, lShift (-1) (e x).2)
      ⟨fun n hn => by rw [coeff_shift]; exact h1 _ (by omega),
        fun n hn => by rw [coeff_shift]; exact h2 _ (by omega)⟩
    have hzx : W.actU z = x := by
      apply he.inj
      refine Prod.ext (lext fun n => ?_) (lext fun n => ?_)
      · rw [he.actU1, hz, coeff_shift]; congr 1; ring
      · rw [he.actU2, hz, coeff_shift]; congr 1; ring
    obtain ⟨y, hy⟩ := WCoord.exists_pow he k z
      (fun n hn => by rw [hz, coeff_shift]; exact h1 _ (by omega))
      (fun n hn => by rw [hz, coeff_shift]; exact h2 _ (by omega))
    exact ⟨y, by rw [OMA.S_mo_268164.actUPow, hy, hzx]⟩

lemma hom_actUPow {W K : GradedSMod R N hN} (φ : GradedSHom W K) (x : W.Carrier) :
    ∀ k, φ.toFun (OMA.S_mo_268164.actUPow W k x) = OMA.S_mo_268164.actUPow K k (φ.toFun x)
  | 0 => rfl
  | k + 1 => by
    rw [OMA.S_mo_268164.actUPow, OMA.S_mo_268164.actUPow, φ.map_actU, hom_actUPow φ x k]

/-- If all degrees `n ≥ -m2` in the residue class of the `j`-th coordinate satisfy
`n > -m2 + j`, then the `j`-th coordinate of every equivariant image vanishes. -/
lemma hom_coord_zero {m2 : ℕ} {s : ℤ} {W K : GradedSMod R N hN} {e f}
    (he : WCoord m2 W e) (hf : KCoord m2 s K f) (φ : GradedSHom W K) (j : Fin m2)
    (h : ∀ n : ℤ, (N : ℤ) ∣ n - (s + j.val) → -(m2 : ℤ) ≤ n → -(m2 : ℤ) + j.val < n)
    (x : W.Carrier) : f (φ.toFun x) j = R.zero := by
  set i := intModFin N hN (-(N : ℤ) + s + (j.val : ℤ)) with hi
  have h1 : f (φ.toFun x) j = f (φ.toFun (W.proj i x)) j := by
    rw [φ.map_proj, hf.proj, if_pos rfl]
  have h3 : ∀ n : ℤ, n < -(m2 : ℤ) + ((j.val + 1 : ℕ) : ℤ) → -(m2 : ℤ) ≤ n →
      intModFin N hN n ≠ i := by
    intro n hn hn' hni
    rw [hi, intMod_eq_intMod_iff] at hni
    have h4 : (N : ℤ) ∣ n - (s + j.val) := by
      have := dvd_sub hni (dvd_refl (N : ℤ))
      rwa [show n - (-(N : ℤ) + s + j.val) - N = n - (s + j.val) by ring] at this
    have := h n h4 hn'
    push_cast at hn
    omega
  obtain ⟨y, hy⟩ := he.exists_pow (j.val + 1) (W.proj i x)
    (fun n hn => by
      rw [he.proj1]
      split_ifs with hni
      · by_cases hn' : -(m2 : ℤ) ≤ n
        · exact absurd hni (h3 n hn hn')
        · exact (he.mem x).1 n (by omega)
      · rfl)
    (fun n hn => by
      rw [he.proj2]
      split_ifs with hni
      · by_cases hn' : -(m2 : ℤ) ≤ n
        · exact absurd hni (h3 n hn hn')
        · exact (he.mem x).2 n (by omega)
      · rfl)
  rw [h1, ← hy, hom_actUPow, hf.actUPow, dif_neg (by omega)]

end coords

/-! ### The explicit modules -/

section models
variable (R : CommRingData) (N : ℕ) (hN : 0 < N) (m2 : ℕ)

/-- The module `W2`. -/
def modW : GradedSMod R N hN where
  Carrier := { p : LaurentPoly R × LaurentPoly R // InW2 m2 p }
  zero := ⟨(lZero R, lZero R), fun n _ => coeff_zero n, fun n _ => coeff_zero n⟩
  add x y := ⟨(lAdd x.1.1 y.1.1, lAdd x.1.2 y.1.2),
    fun n hn => by rw [coeff_add, x.2.1 n hn, y.2.1 n hn, R.zero_add],
    fun n hn => by rw [coeff_add, x.2.2 n hn, y.2.2 n hn, R.zero_add]⟩
  neg x := ⟨(lNeg x.1.1, lNeg x.1.2),
    fun n hn => by rw [coeff_neg, x.2.1 n hn, ← add_zero' (R.neg R.zero), R.add_left_neg],
    fun n hn => by rw [coeff_neg, x.2.2 n hn, ← add_zero' (R.neg R.zero), R.add_left_neg]⟩
  smul c x := ⟨(lSmul c x.1.1, lSmul c x.1.2),
    fun n hn => by rw [coeff_smul, x.2.1 n hn, mul_zero'],
    fun n hn => by rw [coeff_smul, x.2.2 n hn, mul_zero']⟩
  actU x := ⟨(lShift 1 x.1.1, lShift 1 x.1.2),
    fun n hn => by rw [coeff_shift, x.2.1 _ (by omega)],
    fun n hn => by rw [coeff_shift, x.2.2 _ (by omega)]⟩
  proj i x := ⟨(lProj hN i x.1.1, lProj hN i x.1.2),
    fun n hn => by rw [coeff_proj, x.2.1 n hn, ite_self],
    fun n hn => by rw [coeff_proj, x.2.2 n hn, ite_self]⟩
  add_assoc x y z := Subtype.ext (Prod.ext (lext fun n => by simp [R.add_assoc])
    (lext fun n => by simp [R.add_assoc]))
  zero_add x := Subtype.ext (Prod.ext (lext fun n => by simp [R.zero_add])
    (lext fun n => by simp [R.zero_add]))
  add_comm x y := Subtype.ext (Prod.ext (lext fun n => by simp [R.add_comm])
    (lext fun n => by simp [R.add_comm]))
  add_left_neg x := Subtype.ext (Prod.ext (lext fun n => by simp [R.add_left_neg])
    (lext fun n => by simp [R.add_left_neg]))
  smul_add c x y := Subtype.ext (Prod.ext (lext fun n => by simp [R.left_distrib])
    (lext fun n => by simp [R.left_distrib]))
  smul_one x := Subtype.ext (Prod.ext (lext fun n => by simp [R.one_mul])
    (lext fun n => by simp [R.one_mul]))
  smul_mul a b x := Subtype.ext (Prod.ext (lext fun n => by simp [R.mul_assoc])
    (lext fun n => by simp [R.mul_assoc]))
  actU_add x y := Subtype.ext (Prod.ext (lext fun n => by simp) (lext fun n => by simp))
  actU_smul c x := Subtype.ext (Prod.ext (lext fun n => by simp) (lext fun n => by simp))
  proj_add i x y := Subtype.ext (Prod.ext
    (lext fun n => by simp only [coeff_proj, coeff_add]; split_ifs <;> simp [R.zero_add])
    (lext fun n => by simp only [coeff_proj, coeff_add]; split_ifs <;> simp [R.zero_add]))
  proj_smul i c x := Subtype.ext (Prod.ext
    (lext fun n => by simp only [coeff_proj, coeff_smul]; split_ifs <;> simp [mul_zero'])
    (lext fun n => by simp only [coeff_proj, coeff_smul]; split_ifs <;> simp [mul_zero']))
  proj_idem i j x := by
    split_ifs with h
    · subst h
      exact Subtype.ext (Prod.ext
        (lext fun n => by simp only [coeff_proj]; split_ifs <;> rfl)
        (lext fun n => by simp only [coeff_proj]; split_ifs <;> rfl))
    · refine Subtype.ext (Prod.ext (lext fun n => ?_) (lext fun n => ?_)) <;>
      · simp only [coeff_proj, coeff_zero]
        split_ifs with h1 h2
        · exact absurd (h2.symm.trans h1) h
        · rfl
        · rfl
  proj_actU i x := Subtype.ext (Prod.ext
    (lext fun n => by simp only [coeff_proj, coeff_shift, intMod_succ])
    (lext fun n => by simp only [coeff_proj, coeff_shift, intMod_succ]))

lemma modW_spec : IsW2ModWith R N hN m2 (modW R N hN m2) rfl :=
  ⟨rfl, fun _ _ => rfl, fun c x n => ⟨coeff_smul c x.1.1 n, coeff_smul c x.1.2 n⟩, fun _ => rfl,
    fun i x n => ⟨coeff_proj hN i x.1.1 n, coeff_proj hN i x.1.2 n⟩⟩

/-- The shifted quotient module. -/
def modK (s : ℤ) : GradedSMod R N hN where
  Carrier := kShiftCarrier R m2
  zero := fun _ => R.zero
  add x y := fun j => R.add (x j) (y j)
  neg x := fun j => R.neg (x j)
  smul c x := fun j => R.mul c (x j)
  actU x := fun j => if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else R.zero
  proj i x := fun j =>
    if intModFin N hN (-(N : ℤ) + s + (j.val : ℤ)) = i then x j else R.zero
  add_assoc x y z := funext fun j => R.add_assoc _ _ _
  zero_add x := funext fun j => R.zero_add _
  add_comm x y := funext fun j => R.add_comm _ _
  add_left_neg x := funext fun j => R.add_left_neg _
  smul_add c x y := funext fun j => R.left_distrib _ _ _
  smul_one x := funext fun j => R.one_mul _
  smul_mul a b x := funext fun j => R.mul_assoc _ _ _
  actU_add x y := funext fun j => by dsimp only; split_ifs <;> simp [R.zero_add]
  actU_smul c x := funext fun j => by dsimp only; split_ifs <;> simp [mul_zero']
  proj_add i x y := funext fun j => by dsimp only; split_ifs <;> simp [R.zero_add]
  proj_smul i c x := funext fun j => by dsimp only; split_ifs <;> simp [mul_zero']
  proj_idem i j x := by
    by_cases h : i = j
    · refine Eq.trans ?_ (if_pos h).symm
      subst h
      funext k
      dsimp only
      split_ifs <;> rfl
    · refine Eq.trans ?_ (if_neg h).symm
      funext k
      dsimp only
      split_ifs with h1 h2
      · exact absurd (h2.symm.trans h1) h
      · rfl
      · rfl
  proj_actU i x := funext fun j => by
    simp only [intMod_succ]
    split_ifs with h1 h2 h3 h4 h5
    · rfl
    · exfalso
      apply h3
      rw [← h1]
      congr 1
      push_cast [Nat.cast_sub (show 1 ≤ j.val from h2)]
      ring
    · rfl
    · exfalso
      apply h1
      rw [← h5]
      congr 1
      push_cast [Nat.cast_sub (show 1 ≤ j.val from h4)]
      ring
    · rfl
    · rfl

lemma modK_spec (s : ℤ) : IsKShiftMod R N hN m2 s (modK R N hN m2 s) :=
  ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

end models

/-! ### The four pillars -/

lemma inW_iff_pullback {R : CommRingData} {N m2 : ℕ} (hlt : m2 < N)
    (p : LaurentPoly R × LaurentPoly R) :
    InW m2 p ↔ ∃ a b : LaurentPoly R × LaurentPoly R, InPullbackE a ∧ InPullbackEPrime N b ∧
      p = (lAdd a.1 (lShift (-(m2 : ℤ)) b.1), lAdd a.2 (lShift (-(m2 : ℤ)) b.2)) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(p.1, lZero R), (lZero R, lShift m2 p.2), ⟨h1, fun n _ => coeff_zero n⟩,
      ⟨fun n _ => coeff_zero n, fun n hn => ?_⟩, Prod.ext (lext fun n => ?_) (lext fun n => ?_)⟩
    · rw [coeff_shift]; exact h2 _ (by omega)
    · simp [add_zero']
    · simp [R.zero_add]
  · rintro ⟨a, b, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, rfl⟩
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · rw [coeff_add, coeff_shift, ha1 n hn, hb1 _ (by omega), R.zero_add]
    · rw [coeff_add, coeff_shift, ha2 n (by omega), hb2 _ (by omega), R.zero_add]

lemma pillar1 : Pillar1ExactSurjectionAndKernelW := by
  intro R N m2 hN h0 hlt
  have hW := modW_spec R N hN m2
  have hK := modK_spec R N hN m2 ((N : ℤ) - (m2 : ℤ))
  have he := wCoord_of rfl hW
  obtain ⟨f, hf⟩ := exists_kCoord hK
  obtain ⟨φ, hφ⟩ := exists_hom (by simp) he hf
  refine ⟨_, _, φ, rfl, he.decomposed, hf.decomposed, hW, hK, hom_surj he hf φ hφ, ?_, ?_, ?_,
    inW_iff_pullback hlt⟩
  · intro x
    constructor
    · intro hx
      refine ⟨fun n hn => ?_, (he.mem x).2⟩
      by_cases hn' : n < -(m2 : ℤ)
      · exact (he.mem x).1 n hn'
      · have h := hφ x ⟨(n + m2).toNat, by omega⟩
        rw [hx, hf.zero] at h
        rw [h]
        congr 1
        simp only
        omega
    · intro hx
      apply hf.inj
      funext j
      rw [hφ, hf.zero]
      exact hx.1 _ (by omega)
  · rintro p ⟨h1, h2⟩
    exact ⟨h1, fun n hn => h2 n (by omega)⟩
  · rintro p ⟨h1, h2⟩
    exact ⟨fun n hn => h1 n (by omega), h2⟩

lemma gamma_up {R : CommRingData} {N : ℕ} {f : LaurentPoly R} (hf : IsGammaInvariant N f)
    {b c : ℤ} (h : InShiftedS b f) (hb : ∀ n : ℤ, (N : ℤ) ∣ n → b ≤ n → c ≤ n) :
    InShiftedS c f := by
  intro n hn
  by_cases hd : (N : ℤ) ∣ n
  · by_cases hbn : b ≤ n
    · have := hb n hd hbn
      omega
    · exact h n (by omega)
  · exact hf n fun h' => hd (Int.dvd_of_emod_eq_zero h')

lemma shift_iff {R : CommRingData} (m2 : ℕ) (a : ℤ) (p : LaurentPoly R × LaurentPoly R) :
    (∃ w : LaurentPoly R × LaurentPoly R, InW m2 w ∧ p = (lShift a w.1, lShift a w.2)) ↔
      InShiftedS a p.1 ∧ InShiftedS (a - m2) p.2 := by
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · rw [coeff_shift]; exact h1 _ (by omega)
    · rw [coeff_shift]; exact h2 _ (by omega)
  · rintro ⟨h1, h2⟩
    refine ⟨(lShift (-a) p.1, lShift (-a) p.2), ⟨fun n hn => ?_, fun n hn => ?_⟩,
      Prod.ext (lext fun n => ?_) (lext fun n => ?_)⟩
    · rw [coeff_shift]; exact h1 _ (by omega)
    · rw [coeff_shift]; exact h2 _ (by omega)
    · simp
    · simp

lemma shifted_mono {R : CommRingData} {f : LaurentPoly R} {b c : ℤ} (h : InShiftedS c f)
    (hbc : b ≤ c) : InShiftedS b f := fun n hn => h n (by omega)

lemma pillar2 : Pillar2BiswasParabolicCorrespondence := by
  intro R N m2 h0 hlt
  refine ⟨fun p => ⟨?_, ?_⟩, fun a p h1 h2 => ?_, fun a p h1 h2 => ?_⟩
  · rintro ⟨⟨h1, h2⟩, g1, g2⟩
    refine ⟨h1, g1, gamma_up g2 h2 fun n hd hn => ?_, g2⟩
    rcases dvd_cases hd with h | h | h <;> omega
  · rintro ⟨h1, g1, h2, g2⟩
    exact ⟨⟨h1, shifted_mono h2 (by omega)⟩, g1, g2⟩
  · rw [shift_iff]
    constructor
    · rintro ⟨⟨k1, k2⟩, g1, g2⟩
      refine ⟨gamma_up g1 k1 fun n hd hn => ?_, g1, gamma_up g2 k2 fun n hd hn => ?_, g2⟩
      · rcases dvd_cases hd with h | h | h <;> omega
      · rcases dvd_cases hd with h | h | h <;> omega
    · rintro ⟨k1, g1, k2, g2⟩
      exact ⟨⟨shifted_mono k1 (by omega), shifted_mono k2 (by omega)⟩, g1, g2⟩
  · rw [shift_iff]
    constructor
    · rintro ⟨⟨k1, k2⟩, g1, g2⟩
      refine ⟨gamma_up g1 k1 fun n hd hn => ?_, g1, gamma_up g2 k2 fun n hd hn => ?_, g2⟩
      · rcases dvd_cases hd with h | h | h <;> omega
      · rcases dvd_cases hd with h | h | h <;> omega
    · rintro ⟨k1, g1, k2, g2⟩
      exact ⟨⟨shifted_mono k1 (by omega), shifted_mono k2 (by omega)⟩, g1, g2⟩

/-- A surjective equivariant map forces the twist. -/
lemma twist_of_surj {R : CommRingData} {N m2 : ℕ} {hN : 0 < N} (h0 : 0 < m2) (hlt : m2 < N)
    {s : ℕ} (hs : s < N) {W K : GradedSMod R N hN} {e f} (he : WCoord m2 W e)
    (hf : KCoord m2 (s : ℤ) K f) (φ : GradedSHom W K) (hφ : ∀ y, ∃ x, φ.toFun x = y) :
    s = N - m2 := by
  by_contra hne
  obtain ⟨y, hy⟩ := hf.surj fun _ => R.one
  obtain ⟨x, hx⟩ := hφ y
  have h := hom_coord_zero he hf φ ⟨0, h0⟩ (fun n hd hn => ?_) x
  · rw [hx, hy] at h
    exact R.one_ne_zero h
  · simp only [Nat.cast_zero, add_zero] at hd ⊢
    by_contra hn'
    rcases dvd_cases (dvd_add hd (dvd_refl (N : ℤ))) with h | h | h <;> omega

lemma pillar3 : Pillar3EquivariantObstructionToK1 := by
  intro R N m2 hN h0 hlt W hC hW
  have he := wCoord_of hC hW
  refine ⟨fun s K hs hK => ⟨?_, ?_⟩, fun K hK φ hφ => ?_, fun h2 K hK φ x => ?_⟩
  · rintro ⟨φ, hφ⟩
    obtain ⟨f, hf⟩ := exists_kCoord hK
    exact twist_of_surj h0 hlt hs he hf φ hφ
  · intro hsN
    obtain ⟨f, hf⟩ := exists_kCoord hK
    obtain ⟨φ, hφ⟩ := exists_hom (by rw [show (s : ℤ) + m2 = N by omega]) he hf
    exact ⟨φ, hom_surj he hf φ hφ⟩
  · obtain ⟨f, hf⟩ := exists_kCoord hK
    have := twist_of_surj (s := 0) h0 hlt hN he hf φ hφ
    omega
  · obtain ⟨f, hf⟩ := exists_kCoord hK
    apply hf.inj
    funext j
    rw [hf.zero]
    refine hom_coord_zero he hf φ j (fun n hd hn => ?_) x
    rcases dvd_cases hd with h | h | h <;> omega

lemma pillar4 : Pillar4QuotientLengthSupportAndDeterminant := by
  intro R N m2 hN h0 hlt K hK
  obtain ⟨f, hf⟩ := exists_kCoord hK
  choose g hg using hf.surj
  have key : ∀ (c : Fin m2 → R.Carrier) (j : Fin m2),
      f (modFinSum K m2 fun i => K.smul (c i) (g fun k => if k = i then R.one else R.zero)) j =
        c j := by
    intro c j
    rw [sum_single K (fun y => f y j) (hf.zero j) (fun x y => hf.add x y j) m2 _ j]
    · rw [hf.smul, hg, if_pos rfl, mul_one']
    · intro i hi
      rw [hf.smul, hg, if_neg (Ne.symm hi), mul_zero']
  refine ⟨⟨fun i => g fun k => if k = i then R.one else R.zero, f,
    fun x => hf.inj (funext fun j => key (f x) j), key⟩, fun x => ?_, ?_, fun f1 f2 => ⟨?_, ?_⟩⟩
  · apply hf.inj
    funext j
    rw [hf.actUPow, dif_neg (by omega), hf.zero]
  · refine ⟨g fun _ => R.one, fun h => ?_⟩
    have h1 := congrArg (fun y => f y ⟨m2 - 1, by omega⟩) h
    simp only [hf.actUPow, hf.zero, hg, le_refl, dite_true] at h1
    exact R.one_ne_zero h1
  · rintro ⟨h1, h2⟩
    refine ⟨lShift (-(m2 : ℤ)) f1, f2, ⟨fun n hn => ?_, h2⟩, lext fun n => ?_, rfl⟩
    · rw [coeff_shift]; exact h1 _ (by omega)
    · simp
  · rintro ⟨g1, g2, ⟨h1, h2⟩, rfl, rfl⟩
    exact ⟨fun n hn => by rw [coeff_shift]; exact h1 _ (by omega), h2⟩

end X268164

theorem OMA.solution : type_of% @OMA.S_mo_268164.main :=
  ⟨X268164.pillar1, X268164.pillar2, X268164.pillar3, X268164.pillar4⟩
