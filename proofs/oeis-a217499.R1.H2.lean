import OMAReductions.R_oeis_a217499_R1

namespace SeedTwoThirdsOctic

/-- The ring obtained by adjoining a root of X^4 + 1. -/
structure Z8R (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  deriving DecidableEq

namespace Z8R

lemma eq_of_coeffs {R : Type*} {x y : Z8R R}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x
  cases y
  simp_all

lemma eq_iff_coeffs {R : Type*} {x y : Z8R R} :
    x = y ↔ x.c0 = y.c0 ∧ x.c1 = y.c1 ∧ x.c2 = y.c2 ∧ x.c3 = y.c3 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact eq_of_coeffs h0 h1 h2 h3

variable {R : Type*} [CommRing R]

def add (x y : Z8R R) : Z8R R := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩
def neg (x : Z8R R) : Z8R R := ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩
def mul (x y : Z8R R) : Z8R R :=
  ⟨x.c0 * y.c0 - x.c1 * y.c3 - x.c2 * y.c2 - x.c3 * y.c1,
   x.c0 * y.c1 + x.c1 * y.c0 - x.c2 * y.c3 - x.c3 * y.c2,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - x.c3 * y.c3,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0⟩

instance : Zero (Z8R R) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (Z8R R) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (Z8R R) := ⟨add⟩
instance : Neg (Z8R R) := ⟨neg⟩
instance : Mul (Z8R R) := ⟨mul⟩
instance : Sub (Z8R R) := ⟨fun x y => add x (neg y)⟩

@[simp] lemma zero_c0 : (0 : Z8R R).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : Z8R R).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : Z8R R).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : Z8R R).c3 = 0 := rfl
@[simp] lemma one_c0 : (1 : Z8R R).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : Z8R R).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : Z8R R).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : Z8R R).c3 = 0 := rfl
@[simp] lemma add_c0 (x y : Z8R R) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : Z8R R) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : Z8R R) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma add_c3 (x y : Z8R R) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] lemma neg_c0 (x : Z8R R) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : Z8R R) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : Z8R R) : (-x).c2 = -x.c2 := rfl
@[simp] lemma neg_c3 (x : Z8R R) : (-x).c3 = -x.c3 := rfl
@[simp] lemma sub_c0 (x y : Z8R R) : (x - y).c0 = x.c0 - y.c0 := (sub_eq_add_neg _ _).symm
@[simp] lemma sub_c1 (x y : Z8R R) : (x - y).c1 = x.c1 - y.c1 := (sub_eq_add_neg _ _).symm
@[simp] lemma sub_c2 (x y : Z8R R) : (x - y).c2 = x.c2 - y.c2 := (sub_eq_add_neg _ _).symm
@[simp] lemma sub_c3 (x y : Z8R R) : (x - y).c3 = x.c3 - y.c3 := (sub_eq_add_neg _ _).symm
@[simp] lemma mul_c0 (x y : Z8R R) :
    (x * y).c0 = x.c0 * y.c0 - x.c1 * y.c3 - x.c2 * y.c2 - x.c3 * y.c1 := rfl
@[simp] lemma mul_c1 (x y : Z8R R) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 - x.c2 * y.c3 - x.c3 * y.c2 := rfl
@[simp] lemma mul_c2 (x y : Z8R R) :
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - x.c3 * y.c3 := rfl
@[simp] lemma mul_c3 (x y : Z8R R) :
    (x * y).c3 = x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 := rfl

instance : CommRing (Z8R R) where
  add := (· + ·)
  add_assoc a b c := by apply Z8R.eq_of_coeffs <;> simp <;> ring
  zero := 0
  zero_add a := by apply Z8R.eq_of_coeffs <;> simp
  add_zero a := by apply Z8R.eq_of_coeffs <;> simp
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := rfl
  zsmul := zsmulRec
  neg_add_cancel a := by apply Z8R.eq_of_coeffs <;> simp
  add_comm a b := by apply Z8R.eq_of_coeffs <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by apply Z8R.eq_of_coeffs <;> simp <;> ring
  right_distrib a b c := by apply Z8R.eq_of_coeffs <;> simp <;> ring
  zero_mul a := by apply Z8R.eq_of_coeffs <;> simp
  mul_zero a := by apply Z8R.eq_of_coeffs <;> simp
  mul_assoc a b c := by apply Z8R.eq_of_coeffs <;> simp <;> ring
  one := 1
  one_mul a := by apply Z8R.eq_of_coeffs <;> simp
  mul_one a := by apply Z8R.eq_of_coeffs <;> simp
  mul_comm a b := by apply Z8R.eq_of_coeffs <;> simp <;> ring

@[simp] lemma natCast_c0 (n : ℕ) : (n : Z8R R).c0 = (n : R) := by
  induction n with | zero => simp | succ n ih => simp [ih]
@[simp] lemma natCast_c1 (n : ℕ) : (n : Z8R R).c1 = 0 := by
  induction n with | zero => simp | succ n ih => simp [ih]
@[simp] lemma natCast_c2 (n : ℕ) : (n : Z8R R).c2 = 0 := by
  induction n with | zero => simp | succ n ih => simp [ih]
@[simp] lemma natCast_c3 (n : ℕ) : (n : Z8R R).c3 = 0 := by
  induction n with | zero => simp | succ n ih => simp [ih]

@[simp] lemma intCast_c0 (n : ℤ) : (n : Z8R R).c0 = (n : R) := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp
@[simp] lemma intCast_c1 (n : ℤ) : (n : Z8R R).c1 = 0 := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp
@[simp] lemma intCast_c2 (n : ℤ) : (n : Z8R R).c2 = 0 := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp
@[simp] lemma intCast_c3 (n : ℤ) : (n : Z8R R).c3 = 0 := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp

def z : Z8R R := ⟨0, 1, 0, 0⟩
def i : Z8R R := ⟨0, 0, 1, 0⟩

lemma z_sq : (z : Z8R R) ^ 2 = i := by apply Z8R.eq_of_coeffs <;> simp [pow_two, z, i]
lemma z_cube : (z : Z8R R) ^ 3 = ⟨0, 0, 0, 1⟩ := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, z_sq, pow_one]; apply Z8R.eq_of_coeffs <;> simp [z, i]
lemma z_pow_four : (z : Z8R R) ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, z_sq]; apply Z8R.eq_of_coeffs <;> simp [i]
lemma z_pow_eight : (z : Z8R R) ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, z_pow_four]; ring

def conj : Z8R R →+* Z8R R where
  toFun x := ⟨x.c0, -x.c3, -x.c2, -x.c1⟩
  map_one' := by apply Z8R.eq_of_coeffs <;> simp
  map_mul' x y := by apply Z8R.eq_of_coeffs <;> simp <;> ring
  map_zero' := by apply Z8R.eq_of_coeffs <;> simp
  map_add' x y := by apply Z8R.eq_of_coeffs <;> simp <;> ring

def sig3 : Z8R R →+* Z8R R where
  toFun x := ⟨x.c0, x.c3, -x.c2, x.c1⟩
  map_one' := by apply Z8R.eq_of_coeffs <;> simp
  map_mul' x y := by apply Z8R.eq_of_coeffs <;> simp <;> ring
  map_zero' := by apply Z8R.eq_of_coeffs <;> simp
  map_add' x y := by apply Z8R.eq_of_coeffs <;> simp <;> ring

lemma conj_z : conj (z : Z8R R) = z ^ 7 := by
  rw [show (7 : ℕ) = 4 + 3 by rfl, pow_add, z_pow_four, z_cube]; apply Z8R.eq_of_coeffs <;> simp [conj, z]
lemma sig3_z : sig3 (z : Z8R R) = z ^ 3 := by
  rw [z_cube]; apply Z8R.eq_of_coeffs <;> simp [sig3, z]

def evalHom {S : Type*} [CommRing S] (ζ : S) (hζ : ζ ^ 4 = -1) : Z8R ℤ →+* S where
  toFun x := (x.c0 : S) + (x.c1 : S) * ζ + (x.c2 : S) * ζ ^ 2 + (x.c3 : S) * ζ ^ 3
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [mul_c0, mul_c1, mul_c2, mul_c3, Int.cast_add, Int.cast_sub, Int.cast_mul]
    have h4 : ζ ^ 4 = -1 := hζ
    have h5 : ζ ^ 5 = -ζ := by rw [pow_succ, h4]; ring
    have h6 : ζ ^ 6 = -(ζ ^ 2) := by rw [pow_succ, h5]; ring
    linear_combination
      (-(x.c1 : S) * (y.c3 : S) - (x.c2 : S) * (y.c2 : S) - (x.c3 : S) * (y.c1 : S)) * h4 +
      (-(x.c2 : S) * (y.c3 : S) - (x.c3 : S) * (y.c2 : S)) * h5 +
      (-(x.c3 : S) * (y.c3 : S)) * h6

lemma evalHom_z {S : Type*} [CommRing S] (ζ : S) (hζ : ζ ^ 4 = -1) :
    evalHom ζ hζ z = ζ := by simp [evalHom, z]

lemma z_pow_mod8 (k : ℕ) : (z : Z8R R) ^ k = z ^ (k % 8) := by
  conv_lhs => rw [← Nat.div_add_mod k 8, pow_add, pow_mul, z_pow_eight, one_pow, one_mul]

/-- In Z8R ℤ, z^k - 1 is not a zero divisor for 1 ≤ k ≤ 7. -/
lemma z_pow_sub_one_mul_eq_zero {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) {x : Z8R ℤ}
    (h : ((z : Z8R ℤ) ^ k - 1) * x = 0) : x = 0 := by
  have h1 : (z : Z8R ℤ) ^ 1 = ⟨0, 1, 0, 0⟩ := by rw [pow_one]; rfl
  have h2 : (z : Z8R ℤ) ^ 2 = ⟨0, 0, 1, 0⟩ := z_sq
  have h3 : (z : Z8R ℤ) ^ 3 = ⟨0, 0, 0, 1⟩ := z_cube
  have h4 : (z : Z8R ℤ) ^ 4 = ⟨-1, 0, 0, 0⟩ := z_pow_four
  have h5 : (z : Z8R ℤ) ^ 5 = ⟨0, -1, 0, 0⟩ := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, z_pow_four, pow_one]; apply Z8R.eq_of_coeffs <;> simp [z]
  have h6 : (z : Z8R ℤ) ^ 6 = ⟨0, 0, -1, 0⟩ := by
    rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, z_pow_four, z_sq]; apply Z8R.eq_of_coeffs <;> simp [i]
  have h7 : (z : Z8R ℤ) ^ 7 = ⟨0, 0, 0, -1⟩ := by
    rw [show (7 : ℕ) = 4 + 3 by rfl, pow_add, z_pow_four, z_cube]; apply Z8R.eq_of_coeffs <;> simp
  interval_cases k
  · rw [h1] at h; rw [Z8R.eq_iff_coeffs] at h ⊢; simp at h ⊢; omega
  · rw [h2] at h; rw [Z8R.eq_iff_coeffs] at h ⊢; simp at h ⊢; omega
  · rw [h3] at h; rw [Z8R.eq_iff_coeffs] at h ⊢; simp at h ⊢; omega
  · rw [h4] at h; rw [Z8R.eq_iff_coeffs] at h ⊢; simp at h ⊢; omega
  · rw [h5] at h; rw [Z8R.eq_iff_coeffs] at h ⊢; simp at h ⊢; omega
  · rw [h6] at h; rw [Z8R.eq_iff_coeffs] at h ⊢; simp at h ⊢; omega
  · rw [h7] at h; rw [Z8R.eq_iff_coeffs] at h ⊢; simp at h ⊢; omega

end Z8R

section OcticChar

variable {q : ℕ} [Fact q.Prime]

lemma neg_one_ne_one_zmod (hq8 : q % 8 = 1) : (-1 : ZMod q) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod q) = 0 := by linear_combination -h
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 h2
  have := Nat.le_of_dvd (by norm_num) hdvd
  have hp := (Fact.out : q.Prime).two_le
  omega

lemma zq_pow_inj (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1) :
    Function.Injective (fun k : Fin 8 => zq ^ (k : ℕ)) := by
  have hneg : (-1 : ZMod q) ≠ 1 := neg_one_ne_one_zmod hq8
  have hzq0 : zq ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at hzq; exact hneg (by simpa using hzq.symm)
  have hpow_ne : ∀ d : ℕ, 1 ≤ d → d ≤ 7 → zq ^ d ≠ 1 := by
    intro d hd1 hd7 h1
    have h4 : zq ^ 4 ≠ 1 := by rw [hzq]; exact hneg
    have h2 : zq ^ 2 ≠ 1 := fun h => h4 (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h, one_pow])
    have h6 : zq ^ 6 ≠ 1 := fun h => by
      have : zq ^ 2 = -1 := by
        have h' : zq ^ 4 * zq ^ 2 = 1 := by rw [← pow_add]; exact h
        rw [hzq] at h'; linear_combination -h'
      exact h4 (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, this]; ring)
    interval_cases d
    · exact h2 (by rw [pow_one] at h1; rw [pow_two, h1, mul_one])
    · exact h2 h1
    · exact h6 (by rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, h1, one_pow])
    · exact h4 h1
    · exact h2 (by
        have h10 : zq ^ 10 = 1 := by rw [show (10 : ℕ) = 5 * 2 by rfl, pow_mul, h1, one_pow]
        have h8 : zq ^ 8 = 1 := by rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, hzq]; ring
        have : zq ^ 8 * zq ^ 2 = 1 := by rw [← pow_add]; exact h10
        rwa [h8, one_mul] at this)
    · exact h6 h1
    · exact h6 (by
        have h14 : zq ^ 14 = 1 := by rw [show (14 : ℕ) = 7 * 2 by rfl, pow_mul, h1, one_pow]
        have h8 : zq ^ 8 = 1 := by rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, hzq]; ring
        have : zq ^ 8 * zq ^ 6 = 1 := by rw [← pow_add]; exact h14
        rwa [h8, one_mul] at this)
  intro a b hab
  dsimp only at hab
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hsub : zq ^ ((b : ℕ) - (a : ℕ)) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero (a : ℕ) hzq0)
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, hab]
    exact hpow_ne ((b : ℕ) - (a : ℕ)) (by omega) (by omega) hsub
  · have hsub : zq ^ ((a : ℕ) - (b : ℕ)) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero (b : ℕ) hzq0)
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, hab.symm]
    exact hpow_ne ((a : ℕ) - (b : ℕ)) (by omega) (by omega) hsub

lemma exists_unique_octic_exp (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    {x : ZMod q} (hx : x ≠ 0) :
    ∃! k : Fin 8, x ^ ((q - 1) / 8) = zq ^ (k : ℕ) := by
  have hinj := zq_pow_inj hq8 hzq
  let S : Finset (ZMod q) := Finset.univ.image (fun k : Fin 8 => zq ^ (k : ℕ))
  have hScard : S.card = 8 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hzq8 : zq ^ 8 = 1 := by rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, hzq]; ring
  let P : Polynomial (ZMod q) := Polynomial.X ^ 8 - 1
  have hPne : P ≠ 0 := by
    intro h
    have h0 := congrArg (fun f : Polynomial (ZMod q) => f.eval 0) h
    simp [P] at h0
  have hPdeg : P.natDegree ≤ 8 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp
  have hSsub : S ⊆ P.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [← pow_mul, mul_comm (k : ℕ) 8, pow_mul, hzq8, one_pow, sub_self]
  have hroot_card : P.roots.toFinset.card ≤ 8 :=
    le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' P) hPdeg)
  have hSeq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hSsub (by omega)
  have hxroot : x ^ ((q - 1) / 8) ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [← pow_mul, show (q - 1) / 8 * 8 = q - 1 by omega, ZMod.pow_card_sub_one_eq_one hx, sub_self]
  rw [← hSeq, Finset.mem_image] at hxroot
  rcases hxroot with ⟨k, _, hk⟩
  exact ⟨k, hk.symm, fun k' hk' => hinj (hk'.symm.trans hk.symm)⟩

noncomputable def chi (hq8 : q % 8 = 1) (zq : ZMod q) (hzq : zq ^ 4 = -1) (x : ZMod q) : Z8R ℤ :=
  if hx : x = 0 then 0
  else (Z8R.z : Z8R ℤ) ^ ((exists_unique_octic_exp hq8 hzq hx).choose : ℕ)

lemma chi_zero (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1) :
    chi hq8 zq hzq 0 = 0 := dif_pos rfl

lemma evalHom_chi (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1) (x : ZMod q) :
    Z8R.evalHom zq hzq (chi hq8 zq hzq x) = x ^ ((q - 1) / 8) := by
  by_cases hx : x = 0
  · subst hx
    rw [chi_zero, map_zero, zero_pow (by
      have hp := (Fact.out : q.Prime).two_le; omega)]
  · rw [chi, dif_neg hx, map_pow, Z8R.evalHom_z]
    exact (exists_unique_octic_exp hq8 hzq hx).choose_spec.1.symm

lemma chi_eq_z_pow_iff (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    {x : ZMod q} (hx : x ≠ 0) (k : ℕ) :
    chi hq8 zq hzq x = (Z8R.z : Z8R ℤ) ^ k ↔ x ^ ((q - 1) / 8) = zq ^ k := by
  have hzq8 : zq ^ 8 = 1 := by rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, hzq]; ring
  have hmod_zq : zq ^ k = zq ^ (k % 8) := by
    conv_lhs => rw [← Nat.div_add_mod k 8, pow_add, pow_mul, hzq8, one_pow, one_mul]
  rw [Z8R.z_pow_mod8 k, hmod_zq]
  constructor
  · intro h
    have := congrArg (Z8R.evalHom zq hzq) h
    rw [evalHom_chi, map_pow, Z8R.evalHom_z] at this
    exact this
  · intro h
    rw [chi, dif_neg hx]
    have huniq := (exists_unique_octic_exp hq8 hzq hx).choose_spec.2
      ⟨k % 8, Nat.mod_lt k (by decide)⟩ h
    have hval : ((exists_unique_octic_exp hq8 hzq hx).choose : ℕ) = k % 8 :=
      congrArg Fin.val huniq.symm
    rw [hval]

lemma chi_one (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1) :
    chi hq8 zq hzq 1 = 1 := by
  have h := (chi_eq_z_pow_iff hq8 hzq one_ne_zero 0).2 (by simp)
  simpa using h

lemma chi_mul (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1) (x y : ZMod q) :
    chi hq8 zq hzq (x * y) = chi hq8 zq hzq x * chi hq8 zq hzq y := by
  by_cases hx : x = 0
  · subst hx; simp [chi_zero]
  by_cases hy : y = 0
  · subst hy; simp [chi_zero]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  obtain ⟨kx, hkx, _⟩ := exists_unique_octic_exp hq8 hzq hx
  obtain ⟨ky, hky, _⟩ := exists_unique_octic_exp hq8 hzq hy
  have hcx : chi hq8 zq hzq x = Z8R.z ^ (kx : ℕ) := (chi_eq_z_pow_iff hq8 hzq hx _).2 hkx
  have hcy : chi hq8 zq hzq y = Z8R.z ^ (ky : ℕ) := (chi_eq_z_pow_iff hq8 hzq hy _).2 hky
  rw [hcx, hcy, ← pow_add]
  apply (chi_eq_z_pow_iff hq8 hzq hxy _).2
  rw [mul_pow, hkx, hky, pow_add]

lemma chi_pow_eight (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    {x : ZMod q} (hx : x ≠ 0) :
    chi hq8 zq hzq x ^ 8 = 1 := by
  rw [chi, dif_neg hx, ← pow_mul, mul_comm, pow_mul, Z8R.z_pow_eight, one_pow]

lemma chi_pow_mod8 (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    {x : ZMod q} (hx : x ≠ 0) (k : ℕ) :
    chi hq8 zq hzq x ^ k = chi hq8 zq hzq x ^ (k % 8) := by
  conv_lhs => rw [← Nat.div_add_mod k 8, pow_add, pow_mul, chi_pow_eight hq8 hzq hx, one_pow, one_mul]

/-- Jacobi sum J(χ^a, χ^b) in Z8R ℤ. -/
noncomputable def J (hq8 : q % 8 = 1) (zq : ZMod q) (hzq : zq ^ 4 = -1) (a b : ℕ) : Z8R ℤ :=
  ∑ x : ZMod q, chi hq8 zq hzq x ^ a * chi hq8 zq hzq (1 - x) ^ b

noncomputable def octic (hq8 : q % 8 = 1) (zq : ZMod q) (hzq : zq ^ 4 = -1) :
    MulChar (ZMod q) (Z8R ℤ) where
  toFun := chi hq8 zq hzq
  map_one' := chi_one hq8 hzq
  map_mul' := chi_mul hq8 hzq
  map_nonunit' x hx := by
    rw [show x = 0 from not_ne_iff.mp (fun h => hx (isUnit_iff_ne_zero.mpr h)), chi_zero]

lemma octic_apply (hq8 : q % 8 = 1) (zq : ZMod q) (hzq : zq ^ 4 = -1) (x : ZMod q) :
    octic hq8 zq hzq x = chi hq8 zq hzq x := rfl

lemma octic_order {K : Type*} [Field K] (hq8 : q % 8 = 1) (zq : ZMod q)
    (hzq : zq ^ 4 = -1) (ζ : K) (hζ : ζ ^ 4 = -1) (hodd : (-1 : K) ≠ 1) :
    orderOf ((octic hq8 zq hzq).ringHomComp (Z8R.evalHom ζ hζ)) = 8 := by
  let χ := (octic hq8 zq hzq).ringHomComp (Z8R.evalHom ζ hζ)
  have he : χ ^ 8 = 1 := by
    ext u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, MulChar.ringHomComp_apply, octic_apply,
      ← map_pow, chi_pow_eight hq8 hzq u.ne_zero, map_one]
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf u = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, ZMod.card_units]
  have h4 : χ ^ 4 ≠ 1 := by
    intro hh
    have hu4 : (u : ZMod q) ^ ((q - 1) / 8 * 4) ≠ 1 := by
      intro heq
      have heq' : u ^ ((q - 1) / 8 * 4) = 1 := Units.ext (by simpa using heq)
      have hd := orderOf_dvd_of_pow_eq_one heq'
      rw [hord, show (q - 1) / 8 * 4 = (q - 1) / 2 by omega] at hd
      have hq2 := (Fact.out : q.Prime).two_le
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
    obtain ⟨e, heq, _⟩ := exists_unique_octic_exp hq8 hzq u.ne_zero
    have hqr : q ≥ 2 := (Fact.out : q.Prime).two_le
    have heodd : Odd (e : ℕ) := by
      rcases Nat.even_or_odd (e : ℕ) with ⟨k, hk⟩ | ho
      · exfalso
        apply hu4
        rw [pow_mul, heq, ← pow_mul, hk, show (k + k) * 4 = 8 * k by omega, pow_mul,
          show zq ^ 8 = 1 by rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, hzq]; ring, one_pow]
      · exact ho
    have hh' := DFunLike.congr_fun hh (u : ZMod q)
    rw [MulChar.pow_apply' χ (by decide), MulChar.one_apply_coe u,
      MulChar.ringHomComp_apply, octic_apply,
      (chi_eq_z_pow_iff hq8 hzq u.ne_zero (e : ℕ)).mpr heq, map_pow, Z8R.evalHom_z,
      ← pow_mul, mul_comm (e : ℕ) 4, pow_mul, hζ, heodd.neg_one_pow] at hh'
    exact hodd hh'
  have hd := orderOf_dvd_of_pow_eq_one he
  have hnd : ¬ orderOf χ ∣ 4 := by
    intro h
    exact h4 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hd' : orderOf χ ∣ 2 ^ 3 := hd
  obtain ⟨k, hk, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd'
  rw [heq] at hnd ⊢
  interval_cases k
  all_goals first | rfl | exact (hnd (by decide)).elim

lemma jacobi_cast {K : Type*} [Field K] (hq8 : q % 8 = 1) (zq : ZMod q) (hzq : zq ^ 4 = -1)
    (φ : Z8R ℤ →+* K) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    φ (J hq8 zq hzq a b) =
      jacobiSum ((octic hq8 zq hzq).ringHomComp φ ^ a) ((octic hq8 zq hzq).ringHomComp φ ^ b) := by
  simp only [J, jacobiSum, map_sum, map_mul, map_pow, MulChar.pow_apply' _ ha, MulChar.pow_apply' _ hb,
    MulChar.ringHomComp_apply, octic_apply]


open MulChar

lemma chi_apply_inv (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    (x : ZMod q) : chi hq8 zq hzq x⁻¹ = chi hq8 zq hzq x ^ 7 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [chi_zero]
  · have h1 : chi hq8 zq hzq x * chi hq8 zq hzq x⁻¹ = 1 := by
      rw [← chi_mul, mul_inv_cancel₀ hx, chi_one]
    have h2 : chi hq8 zq hzq x * chi hq8 zq hzq x ^ 7 = 1 := by
      rw [← pow_succ', chi_pow_eight hq8 hzq hx]
    calc chi hq8 zq hzq x⁻¹
        = 1 * chi hq8 zq hzq x⁻¹ := (one_mul _).symm
      _ = (chi hq8 zq hzq x ^ 7 * chi hq8 zq hzq x) * chi hq8 zq hzq x⁻¹ := by
          rw [mul_comm (chi hq8 zq hzq x ^ 7), h2]
      _ = chi hq8 zq hzq x ^ 7 := by rw [mul_assoc, h1, mul_one]

lemma chi_conjugate (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    (x : ZMod q) : Z8R.conj (chi hq8 zq hzq x) = chi hq8 zq hzq x ^ 7 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [chi_zero]
  · obtain ⟨e, he, _⟩ := exists_unique_octic_exp hq8 hzq hx
    rw [(chi_eq_z_pow_iff hq8 hzq hx _).2 he, map_pow, Z8R.conj_z, ← pow_mul, ← pow_mul, mul_comm]

lemma chi_sig3 (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    (x : ZMod q) : Z8R.sig3 (chi hq8 zq hzq x) = chi hq8 zq hzq x ^ 3 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [chi_zero]
  · obtain ⟨e, he, _⟩ := exists_unique_octic_exp hq8 hzq hx
    rw [(chi_eq_z_pow_iff hq8 hzq hx _).2 he, map_pow, Z8R.sig3_z, ← pow_mul, ← pow_mul, mul_comm]

def Z8R.sig5 {R : Type*} [CommRing R] : Z8R R →+* Z8R R where
  toFun x := ⟨x.c0, -x.c1, x.c2, -x.c3⟩
  map_one' := by apply Z8R.eq_of_coeffs <;> simp
  map_mul' x y := by apply Z8R.eq_of_coeffs <;> simp <;> ring
  map_zero' := by apply Z8R.eq_of_coeffs <;> simp
  map_add' x y := by apply Z8R.eq_of_coeffs <;> simp <;> ring

lemma Z8R.sig5_z {R : Type*} [CommRing R] : Z8R.sig5 (Z8R.z : Z8R R) = Z8R.z ^ 5 := by
  rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, Z8R.z_pow_four, pow_one, neg_one_mul]
  apply Z8R.eq_of_coeffs <;> simp [Z8R.sig5, Z8R.z]

lemma chi_sig5 (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    (x : ZMod q) : Z8R.sig5 (chi hq8 zq hzq x) = chi hq8 zq hzq x ^ 5 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [chi_zero]
  · obtain ⟨e, he, _⟩ := exists_unique_octic_exp hq8 hzq hx
    rw [(chi_eq_z_pow_iff hq8 hzq hx _).2 he, map_pow, Z8R.sig5_z, ← pow_mul, ← pow_mul, mul_comm]

lemma chi_neg_sq (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1) :
    chi hq8 zq hzq (-1) ^ 2 = 1 := by
  rw [pow_two, ← chi_mul]
  simp [chi_one]

lemma J_symm (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1) (a b : ℕ) :
    J hq8 zq hzq a b = J hq8 zq hzq b a := by
  let f : ZMod q ≃ ZMod q := (show Function.Involutive (fun x : ZMod q => 1 - x) from fun x => by ring).toPerm
  apply Fintype.sum_equiv f
  intro x
  change chi hq8 zq hzq x ^ a * chi hq8 zq hzq (1 - x) ^ b =
    chi hq8 zq hzq (1 - x) ^ b * chi hq8 zq hzq (1 - (1 - x)) ^ a
  rw [sub_sub_cancel, mul_comm]

lemma J12_apply_inversion (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    (x : ZMod q) :
    chi hq8 zq hzq x⁻¹ * chi hq8 zq hzq (1 - x⁻¹) ^ 2 =
      Z8R.sig5 (chi hq8 zq hzq x * chi hq8 zq hzq (1 - x) ^ 2) := by
  let c := chi hq8 zq hzq
  change c x⁻¹ * c (1 - x⁻¹) ^ 2 = Z8R.sig5 (c x * c (1 - x) ^ 2)
  obtain rfl | hx := eq_or_ne x 0
  · simp [c, chi_zero]
  have he : 1 - x⁻¹ = -(1 - x) * x⁻¹ := by field_simp; ring
  rw [he, map_mul, map_pow]
  dsimp [c]
  rw [chi_mul hq8 hzq (-(1 - x)), neg_eq_neg_one_mul, chi_mul hq8 hzq (-1),
    mul_pow, mul_pow, chi_neg_sq, one_mul,
    chi_apply_inv hq8 hzq x, chi_sig5, chi_sig5, ← pow_mul (chi hq8 zq hzq (1 - x))]
  have hp : chi hq8 zq hzq x ^ 7 * (chi hq8 zq hzq x ^ 7) ^ 2 =
      chi hq8 zq hzq x ^ 5 := by
    rw [← pow_mul, ← pow_add, chi_pow_mod8 hq8 hzq hx]
  have hp' : chi hq8 zq hzq (1 - x) ^ 10 = chi hq8 zq hzq (1 - x) ^ 2 := by
    obtain he | he := eq_or_ne (1 - x) 0
    · simp [he, chi_zero]
    · rw [chi_pow_mod8 hq8 hzq he]
  rw [show 5 * 2 = 10 by decide, hp', mul_comm (chi hq8 zq hzq (1 - x) ^ 2),
    ← mul_assoc, hp]

lemma J12_sig5 (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1) :
    Z8R.sig5 (J hq8 zq hzq 1 2) = J hq8 zq hzq 1 2 := by
  simp only [J, pow_one, map_sum, ← J12_apply_inversion hq8 hzq]
  exact Equiv.sum_comp (Equiv.inv (ZMod q))
    (fun x => chi hq8 zq hzq x * chi hq8 zq hzq (1 - x) ^ 2)
 

lemma chi_reduce (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    (x : ZMod q) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a % 8 = b % 8) :
    chi hq8 zq hzq x ^ a = chi hq8 zq hzq x ^ b := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [chi_zero, zero_pow ha, zero_pow hb]
  · rw [chi_pow_mod8 hq8 hzq hx a, chi_pow_mod8 hq8 hzq hx b, hab]

lemma J_inversion (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b < 8) :
    J hq8 zq hzq a b = chi hq8 zq hzq (-1) ^ b * J hq8 zq hzq (8 - (a+b)) b := by
  rw [J, J, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.inv (ZMod q)) _ _ (fun x => ?_)
  change chi hq8 zq hzq x ^ a * chi hq8 zq hzq (1 - x) ^ b =
    chi hq8 zq hzq (-1) ^ b *
      (chi hq8 zq hzq x⁻¹ ^ (8 - (a + b)) * chi hq8 zq hzq (1 - x⁻¹) ^ b)
  obtain rfl | hx := eq_or_ne x 0
  · simp [chi_zero, zero_pow ha, zero_pow (show 8 - (a + b) ≠ 0 by omega)]
  have he : 1 - x⁻¹ = (-1) * (1 - x) * x⁻¹ := by field_simp; ring
  rw [he, chi_mul hq8 hzq ((-1) * (1-x)), chi_mul hq8 hzq (-1),
    mul_pow, mul_pow, chi_apply_inv hq8 hzq x, ← pow_mul, ← pow_mul]
  symm
  calc
    _ = chi hq8 zq hzq (1 - x) ^ b *
      (chi hq8 zq hzq (-1) ^ (2 * b) *
        chi hq8 zq hzq x ^ (7 * (8 - (a+b)) + 7 * b)) := by
        rw [pow_mul, pow_add]
        ring
    _ = _ := by
      rw [pow_mul, chi_neg_sq hq8 hzq, one_pow, one_mul,
        chi_reduce hq8 hzq x (by omega) ha (by omega), mul_comm]

lemma chi_sum_zero (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    {k : ℕ} (hk : 0 < k) (hk' : k < 8) :
    ∑ x : ZMod q, chi hq8 zq hzq x ^ k = 0 := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf u = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, ZMod.card_units]
  have hpos : 0 < (q - 1) / 8 := by
    have := (Fact.out : q.Prime).two_le
    omega
  have hless : (q - 1) / 8 * k < q - 1 := by
    have hh := Nat.mul_lt_mul_of_pos_left hk' hpos
    omega
  have hne : chi hq8 zq hzq (u : ZMod q) ^ k ≠ 1 := by
    intro h
    have hev := congrArg (Z8R.evalHom zq hzq) h
    rw [map_pow, evalHom_chi, map_one, ← pow_mul] at hev
    have hu_pow : u ^ ((q - 1) / 8 * k) = 1 := Units.ext (by simpa using hev)
    have hdvd := orderOf_dvd_of_pow_eq_one hu_pow
    rw [hord] at hdvd
    exact Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hpos hk) hless hdvd
  set S := ∑ x : ZMod q, chi hq8 zq hzq x ^ k
  have hmul : chi hq8 zq hzq (u : ZMod q) ^ k * S = S := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft₀ (u : ZMod q) u.ne_zero) _ _ (fun x => by
      change _ = chi hq8 zq hzq ((u : ZMod q) * x) ^ k
      rw [chi_mul, mul_pow])
  have hsub : (chi hq8 zq hzq (u : ZMod q) ^ k - 1) * S = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  obtain ⟨e, he, _⟩ := exists_unique_octic_exp hq8 hzq u.ne_zero
  rw [(chi_eq_z_pow_iff hq8 hzq u.ne_zero _).2 he, ← pow_mul, Z8R.z_pow_mod8] at hsub hne
  have hmne : (e : ℕ) * k % 8 ≠ 0 := by intro h; simp [h] at hne
  exact Z8R.z_pow_sub_one_mul_eq_zero (by omega) (by omega) hsub

lemma chi_quad (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1) (x : ZMod q) :
    chi hq8 zq hzq x ^ 4 = (quadraticChar (ZMod q) x : Z8R ℤ) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [chi_zero]
  have he : chi hq8 zq hzq x ^ 4 = (1 : Z8R ℤ) ∨
      chi hq8 zq hzq x ^ 4 = -1 := by
    obtain ⟨e, he, _⟩ := exists_unique_octic_exp hq8 hzq hx
    rw [(chi_eq_z_pow_iff hq8 hzq hx _).2 he, ← pow_mul, Z8R.z_pow_mod8]
    have h : (e : ℕ) * 4 % 8 = 0 ∨ (e : ℕ) * 4 % 8 = 4 := by omega
    rcases h with h | h <;> simp [h, Z8R.z_pow_four]
  have hpow : (Z8R.evalHom zq hzq (chi hq8 zq hzq x ^ 4)) =
      (quadraticChar (ZMod q) x : ZMod q) := by
    rw [map_pow, evalHom_chi, ← pow_mul,
      show (q - 1) / 8 * 4 = Fintype.card (ZMod q) / 2 by rw [ZMod.card]; omega]
    exact (quadraticChar_eq_pow_of_char_ne_two' (by rw [ZMod.ringChar_zmod_n]; omega) x).symm
  rcases he with he | he <;> rcases quadraticChar_dichotomy hx with hq | hq
  · simp [he, hq]
  · exfalso
    rw [he, hq, map_one, Int.cast_neg, Int.cast_one] at hpow
    exact neg_one_ne_one_zmod hq8 hpow.symm
  · exfalso
    rw [he, hq, map_neg, map_one, Int.cast_one] at hpow
    exact neg_one_ne_one_zmod hq8 hpow
  · simp [he, hq]

-- The substitution t = 1 − 2x turns the diagonal sum into a quadratic-character sum.
lemma J_duplicate (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    {k : ℕ} (hk : 0 < k) (hk' : k < 8) :
    chi hq8 zq hzq 4 ^ k * J hq8 zq hzq k k = J hq8 zq hzq 4 k := by
  let c := chi hq8 zq hzq
  have hqn : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp h
    have hle := Nat.le_of_dvd (by decide) hd
    have h2 := (Fact.out : q.Prime).two_le
    omega
  have hsum : c 4 ^ k * J hq8 zq hzq k k = ∑ t : ZMod q, c (1 - t ^ 2) ^ k := by
    rw [J, Finset.mul_sum]
    refine Fintype.sum_equiv ((Equiv.mulLeft₀ (2 : ZMod q) hqn).trans
        ((show Function.Involutive (fun x : ZMod q => 1 - x) from fun x => by ring).toPerm))
      _ _ (fun x => ?_)
    change c 4 ^ k * (c x ^ k * c (1 - x) ^ k) = c (1 - (1 - 2 * x) ^ 2) ^ k
    rw [← mul_pow, ← mul_pow, ← chi_mul, ← chi_mul]
    congr 2
    ring
  rw [hsum]
  classical
  let f := fun t : ZMod q => t ^ 2
  let g := fun t : ZMod q => c (1 - t) ^ k
  change (∑ t : ZMod q, g (f t)) = _
  rw [← Finset.sum_fiberwise Finset.univ f (fun t => g (f t))]
  have hcq : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hs : ∀ t : ZMod q, (∑ i ∈ Finset.univ.filter (fun i => f i = t), g (f i)) =
      ((quadraticChar (ZMod q) t + 1 : ℤ) : Z8R ℤ) * g t := by
    intro t
    let T := Finset.univ.filter (fun i => f i = t)
    change (∑ i ∈ T, g (f i)) = _
    calc
      _ = ∑ _i ∈ T, g t := Finset.sum_congr rfl (fun i hi => by
        rw [(Finset.mem_filter.mp hi).2])
      _ = _ := by
        have hT : (T.card : ℤ) = quadraticChar (ZMod q) t + 1 := by
          simpa [T, f, Set.toFinset_setOf] using quadraticChar_card_sqrts hcq t
        rw [Finset.sum_const, nsmul_eq_mul, ← hT, Int.cast_natCast]
  simp_rw [hs, Int.cast_add, Int.cast_one, add_mul, one_mul, Finset.sum_add_distrib]
  have hz : ∑ t : ZMod q, g t = 0 := by
    rw [← chi_sum_zero hq8 hzq hk hk']
    exact Equiv.sum_comp ((show Function.Involutive (fun x : ZMod q => 1 - x) from
      fun x => by ring).toPerm) (fun x => c x ^ k)
  rw [hz, add_zero]
  simp only [J, g, c, chi_quad hq8 hzq]


lemma J_evaluates_zero (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    {j k : ℕ} (hjk : j + k < 8) : Z8R.evalHom zq hzq (J hq8 zq hzq j k) = 0 := by
  open Polynomial in
  let P : (ZMod q)[X] := X ^ (((q - 1) / 8) * j) * (1 - X) ^ (((q - 1) / 8) * k)
  open Polynomial in
  have hP : P.natDegree < q - 1 := by
    have h : P.natDegree ≤ ((q - 1) / 8) * (j + k) := by
      dsimp [P]
      rw [Nat.mul_add]
      apply Polynomial.natDegree_mul_le.trans
      have hl : (X ^ (((q - 1) / 8) * j) : (ZMod q)[X]).natDegree ≤ ((q - 1) / 8) * j := by simp
      have hr : ((1 - X) ^ (((q - 1) / 8) * k) : (ZMod q)[X]).natDegree ≤ ((q - 1) / 8) * k := by
        apply Polynomial.natDegree_pow_le.trans
        have hX : (1 - X : (ZMod q)[X]).natDegree ≤ 1 := by compute_degree
        simpa using Nat.mul_le_mul_left (((q - 1) / 8) * k) hX
      omega
    have hp : 0 < (q - 1) / 8 := by
      have hh := (Fact.out : q.Prime).two_le
      omega
    have hlt := Nat.mul_lt_mul_of_pos_left hjk hp
    omega
  simp only [J, map_sum, map_mul, map_pow, evalHom_chi, ← pow_mul]
  open Polynomial in
  have hterm (x : ZMod q) :
      x ^ (((q - 1) / 8) * j) * (1 - x) ^ (((q - 1) / 8) * k) = P.eval x := by simp [P]
  simp_rw [hterm, Polynomial.eval_eq_sum_range' hP]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t ht
  have htl := Finset.mem_range.mp ht
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one _ _ (by rwa [ZMod.card]), mul_zero]

lemma chi_four_sq (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1) :
    chi hq8 zq hzq 4 ^ 2 = 1 := by
  rw [pow_two, ← chi_mul, show (4 : ZMod q) * 4 = 2 ^ 4 by ring]
  have hq2 : q ≠ 2 := by omega
  obtain ⟨v, hv⟩ := (ZMod.exists_sq_eq_two_iff hq2).2 (Or.inl hq8)
  have hv2 : v ^ 2 = (2 : ZMod q) := by rw [pow_two, ← hv]
  have hnon : v ≠ 0 := by
    intro he
    subst v
    simp only [zero_pow (by decide : 2 ≠ 0)] at hv2
    have hb := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 q).mp hv2.symm)
    have hqge := (Fact.out : q.Prime).two_le
    omega
  rw [← hv2, ← pow_mul, show 2 * 4 = 8 by rfl]
  change octic hq8 zq hzq (v ^ 8) = 1
  rw [map_pow, octic_apply]
  exact chi_pow_eight hq8 hzq hnon

lemma J13_multiple (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1) :
    J hq8 zq hzq 1 3 = (chi hq8 zq hzq (-1) * chi hq8 zq hzq 4) * J hq8 zq hzq 1 1 := by
  have hj := J_inversion hq8 hzq (a := 3) (b := 1) (by decide) (by decide) (by decide)
  have hd := J_duplicate hq8 hzq (k := 1) (by decide) (by decide)
  rw [pow_one] at hd hj
  change J hq8 zq hzq 3 1 = chi hq8 zq hzq (-1) * J hq8 zq hzq 4 1 at hj
  rw [J_symm hq8 hzq 1 3, hj, ← hd, mul_assoc]

lemma J11_sig3 (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1) :
    Z8R.sig3 (J hq8 zq hzq 1 1) = J hq8 zq hzq 1 1 := by
  have hc := chi_four_sq hq8 hzq
  have h31 := J_inversion hq8 hzq (a := 3) (b := 4) (by decide) (by decide) (by decide)
  have h4 : chi hq8 zq hzq (-1) ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, chi_neg_sq, one_pow]
  rw [h4, one_mul] at h31
  have h1 := J_duplicate hq8 hzq (k := 1) (by decide) (by decide)
  have h3 := J_duplicate hq8 hzq (k := 3) (by decide) (by decide)
  rw [pow_one] at h1
  have hw : chi hq8 zq hzq 4 ^ 3 = chi hq8 zq hzq 4 := by
    change chi hq8 zq hzq 4 ^ (2+1) = _
    rw [pow_succ, hc, one_mul]
  rw [hw] at h3
  have hh : chi hq8 zq hzq 4 * J hq8 zq hzq 3 3 =
      chi hq8 zq hzq 4 * J hq8 zq hzq 1 1 := by
    rw [h1, h3, J_symm hq8 hzq 4 3, h31, J_symm hq8 hzq 1 4]
  have hh' := congrArg (fun x : Z8R ℤ => chi hq8 zq hzq 4 * x) hh
  simp only [← mul_assoc, ← pow_two, hc, one_mul] at hh'
  simpa only [J, map_sum, map_mul, pow_one, chi_sig3 hq8 hzq] using hh'

lemma J11_shape (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1) :
    ∃ a b : ℤ, J hq8 zq hzq 1 1 = ⟨a,b,0,b⟩ := by
  let J₁ := J hq8 zq hzq 1 1
  have h := J11_sig3 hq8 hzq
  change Z8R.sig3 J₁ = J₁ at h
  have h2 := congrArg Z8R.c2 h
  have h3 := congrArg Z8R.c3 h
  change -J₁.c2 = J₁.c2 at h2
  change J₁.c1 = J₁.c3 at h3
  refine ⟨J₁.c0, J₁.c1, ?_⟩
  apply Z8R.eq_of_coeffs
  · rfl
  · rfl
  · exact (show J₁.c2 = 0 by omega)
  · exact h3.symm

lemma J12_shape (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1) :
    ∃ a b : ℤ, J hq8 zq hzq 1 2 = ⟨a,0,b,0⟩ := by
  let J₂ := J hq8 zq hzq 1 2
  have h := J12_sig5 hq8 hzq
  change Z8R.sig5 J₂ = J₂ at h
  have h1 := congrArg Z8R.c1 h
  have h3 := congrArg Z8R.c3 h
  change -J₂.c1 = J₂.c1 at h1
  change -J₂.c3 = J₂.c3 at h3
  refine ⟨J₂.c0, J₂.c2, ?_⟩
  apply Z8R.eq_of_coeffs
  · rfl
  · exact (show J₂.c1 = 0 by omega)
  · rfl
  · exact (show J₂.c3 = 0 by omega)


lemma J_conj_identity (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    {a b : ℕ} :
    Z8R.conj (J hq8 zq hzq a b) = J hq8 zq hzq (7*a) (7*b) := by
  simp only [J, map_sum, map_mul, map_pow, chi_conjugate hq8 hzq, ← pow_mul]

lemma J_norm_eval (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    {K : Type*} [Field K] (ζ : K) (hζ : ζ ^ 4 = -1) (hodd : (-1 : K) ≠ 1)
    (hchar : ringChar K ≠ q) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 8) :
    (Z8R.evalHom ζ hζ) (J hq8 zq hzq a b * Z8R.conj (J hq8 zq hzq a b)) = (q : K) := by
  let χ : MulChar (ZMod q) K := (octic hq8 zq hzq).ringHomComp (Z8R.evalHom ζ hζ)
  have hχ : orderOf χ = 8 := octic_order hq8 zq hzq ζ hζ hodd
  have hq3 : ringChar K ≠ ringChar (ZMod q) := by rwa [ZMod.ringChar_zmod_n]
  have h8 : χ ^ 8 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have h7 : χ ^ 7 = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rwa [← pow_succ]
  have notone : ∀ {k : ℕ}, 0 < k → k < 8 → χ ^ k ≠ 1 := by
    intro k hk hk8 he
    have hd := orderOf_dvd_of_pow_eq_one he
    rw [hχ] at hd
    omega
  have hp := jacobiSum_mul_jacobiSum_inv hq3 (notone (k := a) ha (by omega))
    (notone (k := b) hb (by omega)) (show χ ^ a * χ ^ b ≠ 1 by
      rw [← pow_add]
      exact notone (by omega) hab)
  rw [map_mul, J_conj_identity,
    jacobi_cast _ _ _ _ (by omega : a ≠ 0) (by omega : b ≠ 0),
    jacobi_cast _ _ _ _ (by omega : 7 * a ≠ 0) (by omega : 7 * b ≠ 0)]
  change jacobiSum (χ ^ a) (χ ^ b) * jacobiSum (χ ^ (7 * a)) (χ ^ (7 * b)) = _
  rw [pow_mul, pow_mul, h7, inv_pow, inv_pow]
  simpa only [ZMod.card] using hp

lemma J11_norm (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    {a b : ℤ} (hJ : J hq8 zq hzq 1 1 = ⟨a,b,0,b⟩) :
    a ^ 2 + 2 * b ^ 2 = q := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by decide : 0 < 4)
  have h := J_norm_eval hq8 hzq ζ hζ (by norm_num) (by simpa only [ringChar.eq_zero] using (Ne.symm (Fact.out : q.Prime).ne_zero))
    (a := 1) (b := 1) (by omega) (by omega) (by omega)
  have hnorm : J hq8 zq hzq 1 1 * Z8R.conj (J hq8 zq hzq 1 1) =
      ((a ^ 2 + 2 * b ^ 2 : ℤ) : Z8R ℤ) := by
    rw [hJ]
    apply Z8R.eq_of_coeffs
    · rw [Z8R.intCast_c0]; simp [Z8R.conj] <;> ring
    · rw [Z8R.intCast_c1]; simp [Z8R.conj] <;> ring
    · rw [Z8R.intCast_c2]; simp [Z8R.conj] <;> ring
    · rw [Z8R.intCast_c3]; simp [Z8R.conj] <;> ring
  rw [hnorm, map_intCast, ← Int.cast_natCast] at h
  exact_mod_cast h

lemma J12_norm (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    {a b : ℤ} (hJ : J hq8 zq hzq 1 2 = ⟨a,0,b,0⟩) :
    a ^ 2 + b ^ 2 = q := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by decide : 0 < 4)
  have h := J_norm_eval hq8 hzq ζ hζ (by norm_num) (by simpa only [ringChar.eq_zero] using (Ne.symm (Fact.out : q.Prime).ne_zero))
    (a := 1) (b := 2) (by omega) (by omega) (by omega)
  have hnorm : J hq8 zq hzq 1 2 * Z8R.conj (J hq8 zq hzq 1 2) =
      ((a ^ 2 + b ^ 2 : ℤ) : Z8R ℤ) := by
    rw [hJ]
    apply Z8R.eq_of_coeffs
    · rw [Z8R.intCast_c0]; simp [Z8R.conj] <;> ring
    · rw [Z8R.intCast_c1]; simp [Z8R.conj] <;> ring
    · rw [Z8R.intCast_c2]; simp [Z8R.conj] <;> ring
    · rw [Z8R.intCast_c3]; simp [Z8R.conj] <;> ring
  rw [hnorm, map_intCast, ← Int.cast_natCast] at h
  exact_mod_cast h

open AddChar MulChar

lemma gauss_scale {K : Type*} [Field K] {s : ℕ} [Fact s.Prime] [CharP K s]
    (χ : MulChar (ZMod q) K) (ψ : AddChar (ZMod q) K) (hsq : (s : ZMod q) ≠ 0) :
    χ (s : ZMod q) ^ s * gaussSum χ ψ ^ s = gaussSum (χ ^ s) ψ := by
  rw [gaussSum_frob, AddChar.pow_mulShift]
  let u := Units.mk0 (s : ZMod q) hsq
  change χ (u : ZMod q) ^ s * gaussSum (χ ^ s) (ψ.mulShift (u : ZMod q)) = _
  rw [← MulChar.pow_apply_coe]
  exact gaussSum_mulShift (χ ^ s) ψ u

lemma gauss_mul_step {K : Type*} [Field K] {χ : MulChar (ZMod q) K}
    (hχ : orderOf χ = 8) (ψ : AddChar (ZMod q) K) {k : ℕ} (hk : k + 1 < 8) :
    gaussSum χ ψ * gaussSum (χ ^ k) ψ =
      jacobiSum χ (χ ^ k) * gaussSum (χ ^ (k + 1)) ψ := by
  have hne : χ * χ ^ k ≠ 1 := by
    rw [← pow_succ']
    intro h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at hd
    omega
  rw [pow_succ', mul_comm (jacobiSum _ _), jacobiSum_mul_nontrivial hne, mul_comm]

lemma gauss_cube {K : Type*} [Field K] {χ : MulChar (ZMod q) K}
    (hχ : orderOf χ = 8) (ψ : AddChar (ZMod q) K) :
    gaussSum χ ψ ^ 3 = jacobiSum χ χ * jacobiSum χ (χ ^ 2) * gaussSum (χ ^ 3) ψ := by
  have h2 := gauss_mul_step hχ ψ (k := 1) (by decide)
  have h3 := gauss_mul_step hχ ψ (k := 2) (by decide)
  simp only [pow_one] at h2
  calc
    gaussSum χ ψ ^ 3 = gaussSum χ ψ * (gaussSum χ ψ * gaussSum χ ψ) := by ring
    _ = jacobiSum χ χ * (gaussSum χ ψ * gaussSum (χ ^ 2) ψ) := by rw [h2]; ring
    _ = _ := by rw [h3]; ring

lemma gauss_four {K : Type*} [Field K] {χ : MulChar (ZMod q) K}
    (hχ : orderOf χ = 8) (ψ : AddChar (ZMod q) K) :
    gaussSum χ ψ ^ 4 =
      (jacobiSum χ χ * jacobiSum χ (χ ^ 2) * jacobiSum χ (χ ^ 3)) *
        gaussSum (χ ^ 4) ψ := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ', gauss_cube hχ ψ]
  calc
    _ = (jacobiSum χ χ * jacobiSum χ (χ ^ 2)) *
      (gaussSum χ ψ * gaussSum (χ ^ 3) ψ) := by ring
    _ = _ := by rw [gauss_mul_step hχ ψ (by decide)]; ring

lemma gauss_four_sq {K : Type*} [Field K] {χ : MulChar (ZMod q) K}
    (hχ : orderOf χ = 8) (ψ : AddChar (ZMod q) K) (hp : ψ.IsPrimitive) :
    gaussSum (χ ^ 4) ψ ^ 2 = (q : K) := by
  have hq := (Fact.out : q.Prime).two_le
  have hn : χ ^ 4 ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at this
    norm_num at this
  have hinv : (χ ^ 4)⁻¹ = χ ^ 4 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, show 4 + 4 = 8 by decide, ← hχ, pow_orderOf_eq_one]
  have hmul := gaussSum_mul_gaussSum_eq_card hn hp
  have hm := mul_gaussSum_inv_eq_gaussSum (χ ^ 4) ψ
  have hneg : (χ ^ 4) (-1) = 1 := by
    rw [MulChar.pow_apply' χ (by decide), ← map_pow]
    norm_num
  rw [hneg, one_mul] at hm
  rw [hinv, hm, ← pow_two, ZMod.card] at hmul
  exact hmul

-- Comparing Frobenius with the product of three Gauss sums in characteristic three.
lemma gauss_mod_three {K : Type*} [Field K] [CharP K 3] {χ : MulChar (ZMod q) K}
    (hχ : orderOf χ = 8) (ψ : AddChar (ZMod q) K) (hp : ψ.IsPrimitive)
    (hqK : (q : K) ≠ 0) (h3q : (3 : ZMod q) ≠ 0) :
    χ (3 : ZMod q) ^ 5 = jacobiSum χ χ * jacobiSum χ (χ ^ 2) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hs := gauss_scale (s := 3) χ ψ h3q
  have hn : χ ^ 3 ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at this
    norm_num at this
  have hg : gaussSum (χ ^ 3) ψ ≠ 0 := gaussSum_ne_zero_of_nontrivial
    (by simpa only [ZMod.card] using hqK) hn hp
  have hpow : χ (3 : ZMod q) ^ 8 = 1 := by
    rw [← MulChar.pow_apply' χ (by decide), ← hχ, pow_orderOf_eq_one, MulChar.one_apply (isUnit_iff_ne_zero.mpr h3q)]
  norm_num at hs
  rw [gauss_cube hχ ψ, mul_assoc] at hs
  have hs' : (χ (3 : ZMod q) ^ 3 * (jacobiSum χ χ * jacobiSum χ (χ ^ 2))) *
      gaussSum (χ ^ 3) ψ = 1 * gaussSum (χ ^ 3) ψ := by simpa only [mul_assoc, one_mul] using hs
  have hcancel := mul_right_cancel₀ hg hs'
  have h := congrArg (fun x : K => χ (3 : ZMod q) ^ 5 * x) hcancel
  rwa [← mul_assoc, ← pow_add, show 5 + 3 = 8 by decide, hpow, one_mul, mul_one, eq_comm] at h

-- Comparing Frobenius with the eighth Gauss-sum power in characteristic M.
lemma gauss_mod_M {K : Type*} [Field K] {M : ℕ} [Fact M.Prime] [CharP K M]
    {χ : MulChar (ZMod q) K} (hχ : orderOf χ = 8) (ψ : AddChar (ZMod q) K)
    (hp : ψ.IsPrimitive) (hqK : (q : K) ≠ 0) (hMq : (M : ZMod q) ≠ 0) (hM8 : M % 8 = 7) :
    χ (-(M : ZMod q)) =
      (jacobiSum χ χ * jacobiSum χ (χ ^ 2) * jacobiSum χ (χ ^ 3)) ^ ((M + 1) / 4) *
        (q : K) ^ ((M + 1) / 8 - 1) := by
  have hχ1 : χ ≠ 1 := by
    intro h
    simp [h] at hχ
  have h8 : χ ^ 8 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have hMpow : χ ^ M = χ ^ 7 := by
    conv_lhs => rw [← Nat.div_add_mod M 8, pow_add, pow_mul, h8, one_pow, one_mul, hM8]
  have h7inv : χ ^ 7 = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, h8]
  have hs := gauss_scale χ ψ hMq
  rw [← MulChar.pow_apply' χ (Fact.out : M.Prime).ne_zero, hMpow, h7inv] at hs
  have hg := gaussSum_mul_gaussSum_pow_orderOf_sub_one hχ1 hp
  rw [hχ, show 8 - 1 = 7 by decide, h7inv, ZMod.card] at hg
  have hL : gaussSum χ ψ ^ (M + 1) = χ (-(M : ZMod q)) * (q : K) := by
    have hnonzero : χ (M : ZMod q) ≠ 0 := (isUnit_iff_ne_zero.mp ((isUnit_iff_ne_zero.mpr hMq).map χ))
    rw [MulChar.inv_apply_eq_inv'] at hs
    have hs' := congrArg (fun x : K => χ (M : ZMod q) * x) hs
    change χ (M : ZMod q) * ((χ (M : ZMod q))⁻¹ * gaussSum χ ψ ^ M) =
      χ (M : ZMod q) * gaussSum χ⁻¹ ψ at hs'
    rw [← mul_assoc, mul_inv_cancel₀ hnonzero, one_mul] at hs'
    rw [pow_succ, hs', mul_right_comm, mul_assoc, hg, ← mul_assoc, ← map_mul]
    congr 2
    ring
  have hg8 := calc
    gaussSum χ ψ ^ 8 = (gaussSum χ ψ ^ 4) ^ 2 := by rw [← pow_mul]
    _ = (jacobiSum χ χ * jacobiSum χ (χ ^ 2) * jacobiSum χ (χ ^ 3)) ^ 2 * (q : K) := by
      rw [gauss_four hχ ψ, mul_pow, gauss_four_sq hχ ψ hp]
  have hR : gaussSum χ ψ ^ (M + 1) =
      (jacobiSum χ χ * jacobiSum χ (χ ^ 2) * jacobiSum χ (χ ^ 3)) ^ ((M + 1) / 4) *
        (q : K) ^ ((M + 1) / 8 - 1) * (q : K) := by
    conv_lhs => rw [show M + 1 = 8 * ((M + 1) / 8) by omega, pow_mul, hg8, mul_pow,
      ← pow_mul, show 2 * ((M + 1) / 8) = (M + 1) / 4 by omega]
    rw [mul_assoc ( (jacobiSum χ χ * jacobiSum χ (χ ^ 2) * jacobiSum χ (χ ^ 3)) ^ ((M + 1) / 4) ), ← pow_succ, show (M + 1) / 8 - 1 + 1 = (M + 1) / 8 by omega]
  exact mul_right_cancel₀ hqK (hL.symm.trans hR)


lemma evalHom_comp {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (ζ : K) (hζ : ζ ^ 4 = -1) :
    f.comp (Z8R.evalHom ζ hζ) = Z8R.evalHom (f ζ) (by rw [← map_pow, hζ, map_neg, map_one]) := by
  ext x
  change f ((x.c0 : K) + (x.c1 : K) * ζ + (x.c2 : K) * ζ ^ 2 + (x.c3 : K) * ζ ^ 3) = _
  simp only [map_add, map_mul, map_pow, map_intCast]
  rfl

lemma gauss_three_eval {K : Type*} [Field K] [CharP K 3]
    (hq8 : q % 8 = 1) (zq : ZMod q) (hzq : zq ^ 4 = -1) (ζ : K)
    (hζ : ζ ^ 4 = -1) (hodd : (-1 : K) ≠ 1)
    (hqK : (q : K) ≠ 0) (h3q : (3 : ZMod q) ≠ 0) :
    Z8R.evalHom ζ hζ (chi hq8 zq hzq 3 ^ 5) =
      Z8R.evalHom ζ hζ (J hq8 zq hzq 1 1 * J hq8 zq hzq 1 2) := by
  let q' : ℕ+ := ⟨q, (Fact.out : q.Prime).pos⟩
  let ψ := AddChar.primitiveZModChar q' K hqK
  let L := CyclotomicField ψ.n K
  let f : K →+* L := algebraMap K L
  have : CharP L 3 := charP_of_injective_algebraMap f.injective 3
  have hζ' : (f ζ) ^ 4 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  let φ := Z8R.evalHom (f ζ) hζ'
  have hcast : f.comp (Z8R.evalHom ζ hζ) = φ := evalHom_comp f ζ hζ
  have hodd' : (-1 : L) ≠ 1 := by simpa using f.injective.ne hodd
  let χ := (octic hq8 zq hzq).ringHomComp φ
  have hχ : orderOf χ = 8 := octic_order hq8 zq hzq _ _ hodd'
  have hqL : (q : L) ≠ 0 := by simpa using f.injective.ne hqK
  have h := gauss_mod_three hχ ψ.char ψ.prim hqL h3q
  apply f.injective
  change (f.comp (Z8R.evalHom ζ hζ)) _ = (f.comp (Z8R.evalHom ζ hζ)) _
  rw [hcast, map_pow, map_mul, jacobi_cast _ _ _ _ one_ne_zero one_ne_zero,
    jacobi_cast _ _ _ _ one_ne_zero two_ne_zero, pow_one]
  exact h

lemma gauss_M_eval {K : Type*} [Field K] {M : ℕ} [Fact M.Prime] [CharP K M]
    (hq8 : q % 8 = 1) (zq : ZMod q) (hzq : zq ^ 4 = -1) (ζ : K)
    (hζ : ζ ^ 4 = -1) (hodd : (-1 : K) ≠ 1)
    (hqK : (q : K) ≠ 0) (hMq : (M : ZMod q) ≠ 0) (hM8 : M % 8 = 7) :
    Z8R.evalHom ζ hζ (chi hq8 zq hzq (-(M : ZMod q))) =
      Z8R.evalHom ζ hζ ((J hq8 zq hzq 1 1 * J hq8 zq hzq 1 2 * J hq8 zq hzq 1 3)^((M+1)/4)) *
        (q : K)^((M+1)/8-1) := by
  let q' : ℕ+ := ⟨q, (Fact.out : q.Prime).pos⟩
  let ψ := AddChar.primitiveZModChar q' K hqK
  let L := CyclotomicField ψ.n K
  let f : K →+* L := algebraMap K L
  have : CharP L M := charP_of_injective_algebraMap f.injective M
  have hζ' : (f ζ) ^ 4 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  let φ := Z8R.evalHom (f ζ) hζ'
  have hcast : f.comp (Z8R.evalHom ζ hζ) = φ := evalHom_comp f ζ hζ
  have hodd' : (-1 : L) ≠ 1 := by simpa using f.injective.ne hodd
  let χ := (octic hq8 zq hzq).ringHomComp φ
  have hχ : orderOf χ = 8 := octic_order hq8 zq hzq _ _ hodd'
  have hqL : (q : L) ≠ 0 := by simpa using f.injective.ne hqK
  have h := gauss_mod_M hχ ψ.char ψ.prim hqL hMq hM8
  apply f.injective
  rw [map_mul f, map_pow f (q : K), map_natCast f]
  change (f.comp (Z8R.evalHom ζ hζ)) _ =
    (f.comp (Z8R.evalHom ζ hζ)) _ * (q : L) ^ _
  rw [hcast, map_pow, map_mul, map_mul, jacobi_cast _ _ _ _ one_ne_zero one_ne_zero,
    jacobi_cast _ _ _ _ one_ne_zero two_ne_zero, jacobi_cast _ _ _ _ one_ne_zero (by norm_num : 3 ≠ 0), pow_one]
  exact h


open scoped BigOperators

def scalar (x : Z8R ℤ) : ZMod 4 := x.c0

lemma scalar_map_sum {α : Type*} (s : Finset α) (x : α → Z8R ℤ) :
    scalar (∑ a ∈ s, x a) = ∑ a ∈ s, scalar (x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scalar]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [scalar]

lemma scalar_sig5 (x : Z8R ℤ) : scalar (Z8R.sig5 x) = scalar x := rfl

lemma root_c0_square (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1) (x : ZMod q) :
    (scalar (chi hq8 zq hzq x)) ^ 2 =
      if chi hq8 zq hzq x ^ 2 = 1 then 1 else 0 := by
  classical
  obtain rfl | hx := eq_or_ne x 0
  · simp only [chi_zero, scalar, Z8R.zero_c0, Int.cast_zero, zero_pow (by decide : 2 ≠ 0)]
    rw [if_neg]
    intro h
    have := congrArg Z8R.c0 h
    norm_num at this
  · obtain ⟨j, hj, _⟩ := exists_unique_octic_exp hq8 hzq hx
    rw [(chi_eq_z_pow_iff hq8 hzq hx _).2 hj, ← pow_mul, Z8R.z_pow_mod8]
    have h : (j : ℕ) < 8 := j.isLt
    interval_cases hj : (j : ℕ) <;> norm_num [hj, scalar, Z8R.z, Z8R.i, Z8R.z_pow_four,
      Z8R.z_cube, Z8R.z_sq, pow_succ, Z8R.eq_iff_coeffs]

lemma scalar_root_cases (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1)
    (x : ZMod q) : scalar (chi hq8 zq hzq x) = 0 ∨ scalar (chi hq8 zq hzq x) = 1 ∨
      scalar (chi hq8 zq hzq x) = -1 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [chi_zero, scalar]
  · obtain ⟨j, hj, _⟩ := exists_unique_octic_exp hq8 hzq hx
    rw [(chi_eq_z_pow_iff hq8 hzq hx _).2 hj]
    have h : (j : ℕ) < 8 := j.isLt
    interval_cases hj : (j : ℕ) <;> norm_num [hj, scalar, Z8R.z, pow_succ]

lemma sum_fixed_difference {α : Type*} [Fintype α] (f : α → ZMod 4) (g : α → α)
    (hg : Function.Involutive g) (hfg : ∀ x, f (g x) = f x) (c : α) (hgc : g c = c)
    (hf : ∀ x, f x = 0 ∨ f x = 1 ∨ f x = -1)
    (hfix : ∀ x, g x = x → x ≠ c → f x - (f x)^2 = 0) :
    (∑ x, (f x - (f x)^2)) = f c - (f c)^2 := by
  classical
  have hh : ∑ x ∈ Finset.univ.erase c, (f x - (f x)^2) = 0 := by
    apply Finset.sum_involution (fun x _ => g x)
    · intro x _
      rw [hfg]
      rcases hf x with h | h | h <;> rw [h] <;> decide
    · intro x hx hne heq
      exact hne (hfix x heq (Finset.mem_erase.mp hx).1)
    · intro x hx
      apply Finset.mem_erase.mpr
      exact ⟨fun h => (Finset.mem_erase.mp hx).1 (hg.injective (h.trans hgc.symm)),
        Finset.mem_univ _⟩
    · intro x _
      exact hg x
  have hs := Finset.add_sum_erase Finset.univ (fun x => f x - (f x)^2) (Finset.mem_univ c)
  rw [hh, add_zero] at hs
  exact hs.symm

lemma chi_neg_value (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1) :
    chi hq8 zq hzq (-1) = (-1 : Z8R ℤ) ^ ((q-1)/8) := by
  have h1 : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [← Z8R.z_pow_four, ← pow_mul]
  apply (chi_eq_z_pow_iff hq8 hzq h1 _).2
  rw [pow_mul, hzq]

-- The fourth-power conditions agree under a fractional linear substitution.
-- Modulo four the only remaining terms come from fixed points of two involutions.
lemma differs_by_fixed_terms (hq8 : q % 8 = 1) {zq : ZMod q} (hzq : zq ^ 4 = -1) :
    scalar (J hq8 zq hzq 1 1) - scalar (J hq8 zq hzq 1 2) =
      (1 - (-1 : ZMod 4) ^ ((q-1)/8)) * scalar (chi hq8 zq hzq 4) := by
  classical
  let f := fun x : ZMod q => scalar (chi hq8 zq hzq (x * (1 - x)))
  let g := fun x : ZMod q => scalar (chi hq8 zq hzq (x * (1 - x) ^ 2))
  let L : ZMod 4 := (-1) ^ ((q-1)/8)
  have hqge := (Fact.out : q.Prime).two_le
  have hq2 : (2 : ZMod q) ≠ 0 := by
    intro he
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 q).mp he)
    omega
  have h4 : (4 : ZMod q) ≠ 0 := by
    rw [show (4 : ZMod q) = 2^2 by ring]
    exact pow_ne_zero _ hq2
  have hL : L ^ 2 = 1 := by dsimp [L]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h12 : (1 / 2 : ZMod q) * (1 - 1 / 2) = 4⁻¹ := by field_simp; ring
  have hc : chi hq8 zq hzq (4 : ZMod q)⁻¹ = chi hq8 zq hzq 4 := by
    rw [chi_apply_inv, show (7 : ℕ) = 2 * 3 + 1 by rfl, pow_succ, pow_mul, chi_four_sq,
      one_pow, one_mul]
  have hd : scalar (chi hq8 zq hzq 4) ^ 2 = 1 := by
    rw [root_c0_square hq8 hzq, if_pos (chi_four_sq hq8 hzq)]
  have hF0 : f (1/2) = scalar (chi hq8 zq hzq 4) := by dsimp [f]; rw [h12, hc]
  have hG0 : g (-1) = L * scalar (chi hq8 zq hzq 4) := by
    dsimp [g]
    rw [show (1 : ZMod q) - -1 = 2 by ring, show (2 : ZMod q)^2 = 4 by ring, chi_mul,
      chi_neg_value hq8 hzq]
    change (↑(((-1 : Z8R ℤ)^((q-1)/8) * chi hq8 zq hzq 4).c0) : ZMod 4) = _
    suffices ∀ n : ℕ, ((-1 : Z8R ℤ)^n * chi hq8 zq hzq 4).c0 =
        (-1)^n * (chi hq8 zq hzq 4).c0 by
      rw [this, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rfl
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, neg_one_mul, Z8R.neg_c0, ih, pow_succ']; ring
  have hF := sum_fixed_difference f (1 - ·) (fun x => by ring)
    (fun x => by dsimp [f]; rw [sub_sub_cancel, mul_comm]) (1/2)
    (by field_simp; ring) (fun _ => scalar_root_cases hq8 hzq _) (fun x h hx => by
      exfalso
      apply hx
      apply (eq_div_iff hq2).2
      linear_combination -h)
  have hoctic_pow (x : ZMod q) (j : ℕ) :
      chi hq8 zq hzq (x ^ j) = chi hq8 zq hzq x ^ j :=
    map_pow (octic hq8 zq hzq) x j
  have hG := sum_fixed_difference g (·⁻¹) inv_inv
    (fun x => by
      dsimp [g]
      rw [chi_mul hq8 hzq x⁻¹, chi_mul hq8 hzq x,
        hoctic_pow, hoctic_pow]
      simpa only [scalar_sig5] using congrArg scalar (J12_apply_inversion hq8 hzq x))
    (-1) (by simp) (fun _ => scalar_root_cases hq8 hzq _) (fun x h hx => by
      by_cases hx0 : x = 0
      · simp [g, hx0, chi_zero, scalar]
      have hs : x^2 = 1 := by rw [pow_two, ← inv_mul_cancel₀ hx0, h]
      rcases sq_eq_one_iff.mp hs with hh | hh
      · simp [g, hh, chi_zero, scalar]
      · contradiction)
  have hsquare : (∑ x, f x ^ 2) = ∑ x, g x ^ 2 := by
    let t : ZMod q → ZMod q := fun x => if x = 1 then 1 else x / (x - 1)
    have ht : Function.Involutive t := by
      intro x
      obtain rfl | hx := eq_or_ne x 1
      · simp [t]
      have hn : x - 1 ≠ 0 := sub_ne_zero.mpr hx
      have hn' : x / (x - 1) ≠ 1 := by
        intro h
        have := (div_eq_iff hn).mp h
        have hh := congrArg (fun y : ZMod q => y - x) this
        have h01 : (0 : ZMod q) = -1 := by linear_combination this
        exact (neg_ne_zero.mpr one_ne_zero) h01.symm
      dsimp [t]
      rw [if_neg hx, if_neg hn']
      field_simp
      ring
    refine (Fintype.sum_equiv ht.toPerm _ _ (fun x => ?_)).symm
    change g x ^ 2 = f (t x) ^ 2
    obtain rfl | hx := eq_or_ne x 1
    · simp [t, f, g, chi_zero, scalar]
    obtain rfl | hx0 := eq_or_ne x 0
    · simp [t, f, g, chi_zero, scalar, zero_ne_one]
    have hX : t x * (1 - t x) = (-1) * (x * (1 - x)^2) / ((1-x)^4) := by
      dsimp [t]
      rw [if_neg hx]
      have hn := sub_ne_zero.mpr hx
      have hn' := sub_ne_zero.mpr (Ne.symm hx)
      field_simp
      ring
    dsimp only [f, g]
    rw [root_c0_square, root_c0_square, hX]
    have hn := sub_ne_zero.mpr (Ne.symm hx)
    have hh : chi hq8 zq hzq ((-1) * (x * (1 - x)^2) / ((1-x)^4)) ^ 2 =
        chi hq8 zq hzq (x * (1 - x)^2) ^ 2 := by
      rw [div_eq_mul_inv, chi_mul, chi_mul, mul_pow, mul_pow, chi_neg_sq, one_mul, chi_apply_inv]
      change _ * ((octic hq8 zq hzq) ((1-x)^4) ^ 7)^2 = _
      rw [map_pow, octic_apply, ← pow_mul, ← pow_mul,
        chi_reduce hq8 hzq (1 - x) (by decide) (by decide) (show (4*7*2)%8=(8:ℕ)%8 by decide),
        chi_pow_eight hq8 hzq hn, mul_one]
    rw [hh]
  rw [Finset.sum_sub_distrib, hF0, hd] at hF
  rw [Finset.sum_sub_distrib, hG0, mul_pow, hL, hd, mul_one] at hG
  have hJ1 : scalar (J hq8 zq hzq 1 1) = ∑ x, f x := by
    simp only [J, pow_one, scalar_map_sum, f, chi_mul]
  have hJ2 : scalar (J hq8 zq hzq 1 2) = ∑ x, g x := by
    simp only [J, pow_one, scalar_map_sum, g, chi_mul]
    apply Finset.sum_congr rfl
    intro x _
    congr 3
    exact ((octic hq8 zq hzq).map_pow (1 - x) 2).symm
  rw [← hsquare] at hG
  rw [hJ1, hJ2]
  change _ = (1 - L) * _
  linear_combination hF - hG


end OcticChar
end SeedTwoThirdsOctic

namespace SeedSign

open Zsqrtd

def reductionHom {d : ℤ} {q : ℕ} (r : ZMod q) (hr : r * r = d) : Zsqrtd d →+* ZMod q :=
  Zsqrtd.lift ⟨r, hr⟩

lemma reductionHom_apply {d : ℤ} {q : ℕ} (r : ZMod q) (hr : r * r = d) (x : Zsqrtd d) :
    reductionHom r hr x = (x.re : ZMod q) + r * (x.im : ZMod q) := by rw [mul_comm r]; rfl

lemma lift_conj {d : ℤ} {q : ℕ} (r : ZMod q) (hr : r * r = d) (x : Zsqrtd d) :
    reductionHom r hr (star x) = reductionHom (-r) (by simpa using hr) x := by
  simp only [reductionHom_apply, Zsqrtd.re_star, Zsqrtd.im_star, Int.cast_neg]
  ring

lemma dvd_of_vanish {d : ℤ} {q : ℕ} [Fact q.Prime] (r : ZMod q) (hr : r * r = d)
    (hrt : 2 * r ≠ 0) {x : Zsqrtd d}
    (hpos : reductionHom r hr x = 0)
    (hneg : reductionHom (-r) (by simpa using hr) x = 0) :
    (q : Zsqrtd d) ∣ x := by
  rw [← Int.cast_natCast, intCast_dvd]
  simp only [reductionHom_apply] at hpos hneg
  have him : (x.im : ZMod q) = 0 := by
    apply (mul_eq_zero.mp (show (2 * r) * (x.im : ZMod q) = 0 by
      linear_combination hpos - hneg)).resolve_left hrt
  have hre : (x.re : ZMod q) = 0 := by simpa [him] using hpos
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩

-- Vanishing at the two conjugate roots implies divisibility of both coefficients.
lemma divide_norm {d : ℤ} (hd : d < 0) {q : ℕ} [Fact q.Prime] (r : ZMod q)
    (hr : r * r = d) (hrt : 2 * r ≠ 0) {x y : Zsqrtd d}
    (hyN : y.norm = q)
    (hxN : (q : ℤ) ∣ x.norm)
    (hy : reductionHom r hr y = 0)
    (hx : reductionHom (-r) (by simpa using hr) x ≠ 0) :
    ∃ z, x = y * z ∧ z.norm * q = x.norm := by
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hxplus : reductionHom r hr x = 0 := by
    have h0 := congrArg (reductionHom r hr) (norm_eq_mul_conj x)
    rw [map_intCast, map_mul, lift_conj] at h0
    exact (mul_eq_zero.mp (h0.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hxN))).resolve_right hx
  have hqdiv : (q : Zsqrtd d) ∣ x * star y := by
    apply dvd_of_vanish r hr hrt
    · rw [map_mul, hxplus, zero_mul]
    · rw [map_mul, lift_conj]
      simpa [hy]
  obtain ⟨z, hz⟩ := hqdiv
  have hyn : (q : Zsqrtd d) = y * star y := by
    rw [← norm_eq_mul_conj, hyN, Int.cast_natCast]
  have he : (x - y * z) * star y = 0 := by
    rw [sub_mul, hz, hyn]
    ring
  have hnorm := congrArg Zsqrtd.norm he
  rw [Zsqrtd.norm_mul, norm_conj, hyN, norm_zero] at hnorm
  have hzero := (mul_eq_zero.mp hnorm).resolve_right hq
  have hxy : x = y * z := sub_eq_zero.mp ((norm_eq_zero_iff hd _).mp hzero)
  exact ⟨z, hxy, by rw [hxy, Zsqrtd.norm_mul, hyN, mul_comm]⟩


lemma norm_list_factor {d : ℤ} (hd : d < 0) {D : ℕ}
    (roots : ∀ q : ℕ, q.Prime → q ∣ D → ZMod q)
    (root_sq : ∀ q (hq : q.Prime) (hqD : q ∣ D),
      roots q hq hqD * roots q hq hqD = d)
    (root_ne : ∀ q (hq : q.Prime) (hqD : q ∣ D), 2 * roots q hq hqD ≠ 0)
    (f : ℕ → Zsqrtd d)
    (f_norm : ∀ q, q.Prime → q ∣ D → (f q).norm = q)
    (f_vanish : ∀ q (hq : q.Prime) (hqD : q ∣ D),
      reductionHom (roots q hq hqD) (root_sq q hq hqD) (f q) = 0)
    (l : List ℕ) (hl : ∀ q ∈ l, q.Prime ∧ q ∣ D) (x : Zsqrtd d)
    (hxN : x.norm = l.prod)
    (hx : ∀ q (hq : q.Prime) (hqD : q ∣ D),
      reductionHom (-(roots q hq hqD)) (by simpa using root_sq q hq hqD) x ≠ 0) :
    ∃ u : Zsqrtd d, u.norm = 1 ∧ x = (l.map f).prod * u := by
  induction l generalizing x with
  | nil =>
    exact ⟨x, by simpa using hxN, by simp⟩
  | cons q l ih =>
    have hq := hl q (List.mem_cons_self ..)
    have : Fact q.Prime := ⟨hq.1⟩
    obtain ⟨z, hz, hzN⟩ := divide_norm hd (roots q hq.1 hq.2) (root_sq q hq.1 hq.2)
      (root_ne q hq.1 hq.2) (f_norm q hq.1 hq.2)
      (by rw [hxN, List.prod_cons, Nat.cast_mul]; exact dvd_mul_right _ _)
      (f_vanish q hq.1 hq.2) (hx q hq.1 hq.2)
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.1.ne_zero
    have hzNorm : z.norm = l.prod := by
      apply mul_right_cancel₀ hq0
      simpa only [hxN, List.prod_cons, Nat.cast_mul, mul_comm (q : ℤ)] using hzN
    obtain ⟨u, huN, hu⟩ := ih (fun r hr => hl r (List.mem_cons_of_mem q hr)) z hzNorm
      (fun r hr hrD hzero => hx r hr hrD (by rw [hz, map_mul, hzero, mul_zero]))
    exact ⟨u, huN, by rw [hz, hu, List.map_cons, List.prod_cons, mul_assoc]⟩


lemma re_prod_mod4 {d : ℤ} (xs : List (Zsqrtd d))
    (he : ∀ x ∈ xs, Even x.im) :
    Even xs.prod.im ∧ ((xs.prod.re : ℤ) : ZMod 4) = (xs.map fun x => (x.re : ZMod 4)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hpi, hpr⟩ := ih (fun y hy => he y (List.mem_cons_of_mem x hy))
    obtain ⟨a, ha⟩ := he x (List.mem_cons_self ..)
    obtain ⟨b, hb⟩ := hpi
    simp only [List.prod_cons, Zsqrtd.im_mul, Zsqrtd.re_mul, List.map_cons,
      Int.cast_add, Int.cast_mul, hpr]
    constructor
    · exact ⟨x.re * b + a * xs.prod.re, by rw [ha, hb]; ring⟩
    · have hterm : ((x.im : ZMod 4) * (xs.prod.im : ZMod 4)) = 0 := by
        rw [ha, hb]
        push_cast
        ring_nf
        simp [show (4 : ZMod 4) = 0 by decide]
      rw [mul_assoc, hterm, mul_zero, add_zero]

lemma signed_norm_unit {d : ℤ} (hd : d ≤ -1) {x : Zsqrtd d}
    (hn : x.norm = 1) (ho : Odd x.re) : x = 1 ∨ x = -1 := by
  obtain ⟨k,hk⟩ := ho
  have hrn : x.re ≠ 0 := by omega
  have hr : 1 ≤ x.re * x.re := by
    rcases lt_or_gt_of_ne hrn with h | h <;> nlinarith
  have hi : x.im = 0 := by
    by_contra h
    have hh : 1 ≤ x.im * x.im := by
      rcases lt_or_gt_of_ne h with h | h <;> nlinarith
    have hm := mul_le_mul_of_nonpos_left hh (show d ≤ 0 by omega)
    rw [Zsqrtd.norm_def] at hn
    nlinarith
  rw [Zsqrtd.norm_def, hi, mul_zero, sub_zero, ← pow_two] at hn
  rcases sq_eq_one_iff.mp hn with h | h
  · left
    ext <;> simp [h,hi]
  · right
    ext <;> simp [h,hi]

lemma norm_unit_neg_two {x : Zsqrtd (-2)} (hn : x.norm = 1) : x = 1 ∨ x = -1 := by
  rw [Zsqrtd.norm_def] at hn
  have hio : x.im = 0 := by
    by_contra h
    have hi : 1 ≤ x.im * x.im := by
      rcases lt_or_gt_of_ne h with h | h <;> nlinarith
    nlinarith [sq_nonneg x.re]
  rw [hio, mul_zero, sub_zero, ← pow_two] at hn
  rcases sq_eq_one_iff.mp hn with h | h
  · left
    ext <;> simp [h,hio]
  · right
    ext <;> simp [h,hio]

lemma square_mod_eight_of_odd {a : ℤ} (h : Odd a) : a ^ 2 % 8 = 1 := by
  obtain ⟨k,rfl⟩ := h
  rcases Int.even_or_odd k with ⟨j,hj⟩ | ⟨j,hj⟩
  · rw [hj, show (2 * (j + j) + 1) ^ 2 = 8 * (2 * j ^ 2 + j) + 1 by ring]
    omega
  · rw [hj, show (2 * (2 * j + 1) + 1) ^ 2 = 8 * (2 * j ^ 2 + 3 * j + 1) + 1 by ring]
    omega

lemma norm_neg_two_parity {q : ℕ} (hq : q % 8 = 1) {a b : ℤ} (hn : a ^ 2 + 2*b^2 = q) :
    Odd a ∧ Even b := by
  have ha : Odd a := by
    rcases Int.even_or_odd a with ⟨k,hk⟩ | ho
    · subst a
      ring_nf at hn
      omega
    · exact ho
  refine ⟨ha, ?_⟩
  rcases Int.even_or_odd b with he | ho
  · exact he
  have ha8 := square_mod_eight_of_odd ha
  have hb8 := square_mod_eight_of_odd ho
  omega

lemma norm_neg_one_parity {q : ℕ} (hq : q % 8 = 1) {a b : ℤ} (ha : Odd a)
    (hn : a ^ 2 + b^2 = q) : Even b := by
  rcases Int.even_or_odd b with he | ho
  · exact he
  have ha8 := square_mod_eight_of_odd ha
  have hb8 := square_mod_eight_of_odd ho
  omega

lemma cast_odd_mod4 {a : ℤ} (ha : Odd a) : (a : ZMod 4) = 1 ∨ (a : ZMod 4) = -1 := by
  obtain ⟨k,rfl⟩ := ha
  rcases Int.even_or_odd k with ⟨j,hj⟩ | ⟨j,hj⟩
  · left
    rw [hj, show 2 * (j+j) + 1 = 4*j+1 by ring]
    push_cast
    rw [show (4 : ZMod 4) = 0 by decide, zero_mul]
    simp
  · right
    rw [hj, show 2 * (2*j + 1) + 1 = 4*(j+1)-1 by ring]
    push_cast
    rw [show (4 : ZMod 4) = 0 by decide, zero_mul]
    simp

lemma odd_of_cast_odd_mod4 {a : ℤ} (ha : (a : ZMod 4) = 1 ∨ (a : ZMod 4) = -1) : Odd a := by
  rcases Int.even_or_odd a with ⟨j,hj⟩ | ho
  · let f := ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)
    rcases ha with hh | hh <;> have hmap := congrArg f hh
    · rw [map_intCast, map_one, hj, Int.cast_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul] at hmap
      exact (zero_ne_one hmap).elim
    · rw [map_intCast, map_neg, map_one, hj, Int.cast_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul] at hmap
      exact (neg_ne_zero.mpr one_ne_zero hmap.symm).elim
  · exact ho


lemma epsilon_jacobi (m : ℕ) (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hm3 : ¬ 3 ∣ m)
    (hm7 : m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 4) :
    jacobiSym (5 - 2 * (m : ℤ) ^ 2 + 2 * m) (2 * m ^ 4 - 1) =
      if m % 3 = 1 then 1 else -1 := by
  let M := 2 * m ^ 4 - 1
  let k := 2 * m ^ 2 - (2 * m + 5)
  let l := 8 * m + 11
  change jacobiSym _ M = _
  have hm2 : 16 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
  have hm' : 2 * m + 5 ≤ 2 * m ^ 2 := by nlinarith
  have hpow : 0 < m ^ 4 := pow_pos (by omega) _
  have hM' : 1 ≤ 2 * m ^ 4 := by omega
  have hM : (M : ℤ) = 2 * (m : ℤ) ^ 4 - 1 := by
    simp [M, Nat.cast_sub hM']
  have hk : (k : ℤ) = 2 * (m : ℤ) ^ 2 - 2 * m - 5 := by
    dsimp [k]
    rw [Nat.cast_sub hm']
    push_cast
    ring
  have hl : (l : ℤ) = 8 * (m : ℤ) + 11 := by simp [l]
  have hmEven : 2 ∣ m := dvd_trans (by decide : 2 ∣ 4) hm4
  have hM8 : M % 8 = 7 := by
    obtain ⟨s, rfl⟩ := hmEven
    dsimp [M]
    rw [show 2 * (2 * s) ^ 4 = 32 * s ^ 4 by ring]
    have hs : 0 < s ^ 4 := pow_pos (by omega) _
    omega
  have hk8 : k % 8 = 3 := by
    obtain ⟨s, rfl⟩ := hm4
    dsimp [k]
    rw [show 2 * (4 * s) ^ 2 = 32 * s ^ 2 by ring]
    have hs : 1 ≤ s := by omega
    have : s ≤ s ^ 2 := by nlinarith
    omega
  have hl8 : l % 8 = 3 := by dsimp [l]; omega
  have hMo : Odd M := ⟨M / 2, by omega⟩
  have hko : Odd k := ⟨k / 2, by omega⟩
  have hlo : Odd l := ⟨l / 2, by omega⟩
  have hM4 : M % 4 = 3 := by omega
  have hk4 : k % 4 = 3 := by omega
  have hl4 : l % 4 = 3 := by omega
  have hk2 : jacobiSym 2 k = -1 := by
    rw [jacobiSym.at_two hko]
    have hh : (k : ZMod 8) = 3 := by rw [← ZMod.natCast_mod, hk8]; rfl
    rw [hh]
    decide
  have hl2 : jacobiSym 2 l = -1 := by
    rw [jacobiSym.at_two hlo]
    have hh : (l : ZMod 8) = 3 := by rw [← ZMod.natCast_mod, hl8]; rfl
    rw [hh]
    decide
  have hneg : jacobiSym (-1) M = -1 := by
    rw [jacobiSym.at_neg_one hMo]
    have hh : (M : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, hM4]; rfl
    rw [hh]
    decide
  have h7l : (7 : ℤ).gcd l = 1 := by
    have hln : ¬ 7 ∣ l := by dsimp [l]; omega
    have hg := (show Nat.Prime 7 by decide).eq_one_or_self_of_dvd (Nat.gcd 7 l)
      (Nat.gcd_dvd_left 7 l)
    change Nat.gcd 7 l = 1
    rcases hg with h | h
    · exact h
    · exact False.elim (hln (h ▸ Nat.gcd_dvd_right 7 l))
  have hlcalc : jacobiSym (32 * (k : ℤ)) l = 1 := by
    have hidentity : 32 * (k : ℤ) = (8 * (m : ℤ) - 19) * l + 49 := by rw [hk, hl]; ring
    rw [hidentity, jacobiSym.mod_left, Int.mul_add_emod_self_right, ← jacobiSym.mod_left,
      show (49 : ℤ) = 7 ^ 2 by norm_num, jacobiSym.sq_one' h7l]
  have hkl : jacobiSym (k : ℤ) l = -1 := by
    rw [jacobiSym.mul_left, show (32 : ℤ) = 2 ^ 5 by norm_num, jacobiSym.pow_left, hl2] at hlcalc
    linarith
  have hlk : jacobiSym (l : ℤ) k = 1 := by
    rw [jacobiSym.quadratic_reciprocity_three_mod_four hl4 hk4, hkl]
    norm_num
  have hMcalc : jacobiSym (2 * (M : ℤ)) k = jacobiSym 3 k := by
    have hidentity : 2 * (M : ℤ) = (2 * (m : ℤ) ^ 2 + 2 * m + 7) * k + 3 * l := by
      rw [hM, hk, hl]
      ring
    rw [hidentity, jacobiSym.mod_left, Int.mul_add_emod_self_right, ← jacobiSym.mod_left,
      jacobiSym.mul_left, hlk, mul_one]
  have hkM : jacobiSym (k : ℤ) M = jacobiSym 3 k := by
    rw [jacobiSym.quadratic_reciprocity_three_mod_four hk4 hM4]
    rw [jacobiSym.mul_left, hk2, neg_one_mul] at hMcalc
    exact hMcalc
  rw [show 5 - 2 * (m : ℤ) ^ 2 + 2 * m = (-1) * (k : ℤ) by rw [hk]; ring,
    jacobiSym.mul_left, hneg, hkM, neg_one_mul]
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,
    jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 3 % 4 = 3) hk4, neg_neg]
  have hmod : (k : ℤ) % 3 = if m % 3 = 1 then 1 else 2 := by
    rw [hk]
    have hmcases : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmcases with h | h
    · have he : (m : ℤ) = 3 * (m / 3 : ℕ) + 1 := by omega
      rw [show (if m % 3 = 1 then (1 : ℤ) else 2) = 1 by simp [h], he]
      rw [show 2 * (3 * ((m / 3 : ℕ) : ℤ) + 1) ^ 2 - 2 * (3 * ((m / 3 : ℕ) : ℤ) + 1) - 5 =
        (6 * ((m / 3 : ℕ) : ℤ) ^ 2 + 2 * (m / 3 : ℕ) - 2) * 3 + 1 by ring]
      omega
    · have he : (m : ℤ) = 3 * (m / 3 : ℕ) + 2 := by omega
      rw [show (if m % 3 = 1 then (1 : ℤ) else 2) = 2 by simp [h], he]
      rw [show 2 * (3 * ((m / 3 : ℕ) : ℤ) + 2) ^ 2 - 2 * (3 * ((m / 3 : ℕ) : ℤ) + 2) - 5 =
        (6 * ((m / 3 : ℕ) : ℤ) ^ 2 + 6 * (m / 3 : ℕ) - 1) * 3 + 2 by ring]
      omega
  rw [jacobiSym.mod_left, Nat.cast_ofNat, hmod]
  split
  · exact jacobiSym.one_left 3
  · rw [jacobiSym.at_two (by decide : Odd 3)]
    decide


lemma norm_one_exponent {K : Type*} [Field K] {M : ℕ} [Fact M.Prime] [CharP K M]
    (hMo : M % 2 = 1) {u v : K} (huv : u * v = 1) (huM : u ^ M = v)
    (hc : 2 + u + v ≠ 0) :
    u ^ ((M + 1) / 2) = (2 + u + v) ^ (M / 2) := by
  have : ExpChar K M := .prime (Fact.out : M.Prime)
  have hsq : (u + 1) ^ 2 = (2 + u + v) * u := by linear_combination -huv
  have hn : u + 1 ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at hsq
    have hu : u ≠ 0 := by intro he; simp [he] at huv
    exact (mul_ne_zero hc hu) hsq.symm
  have hfr : (u + 1) ^ M = v * (u + 1) := by
    rw [add_pow_expChar, one_pow, huM]
    linear_combination -huv
  have hp : (u + 1) ^ (M / 2 * 2) = v := by
    apply mul_right_cancel₀ hn
    rw [← pow_succ, show M / 2 * 2 + 1 = M by omega, hfr]
  have he := congrArg (fun x : K => x ^ (M / 2)) hsq
  change ((u + 1) ^ 2) ^ (M / 2) = ((2 + u + v) * u) ^ (M / 2) at he
  rw [← pow_mul, mul_comm 2 (M / 2), hp, mul_pow] at he
  have hfinal := congrArg (fun x : K => x * u ^ ((M + 1) / 2)) he
  change v * u ^ ((M + 1) / 2) = ((2 + u + v) ^ (M / 2) * u ^ (M / 2)) * u ^ ((M + 1) / 2) at hfinal
  have hv : v ≠ 0 := by intro h; simp [h] at huv
  rw [mul_assoc ((2 + u + v) ^ (M / 2)), ← pow_add,
    show M / 2 + (M + 1) / 2 = M by omega, huM] at hfinal
  exact mul_right_cancel₀ hv (by
    calc
      u ^ ((M + 1) / 2) * v = v * u ^ ((M + 1) / 2) := mul_comm _ _
      _ = (2 + u + v) ^ (M / 2) * v := hfinal)


-- The remaining sign is a quadratic character of the trace of a norm-one element.
lemma positive_trace {K : Type*} [Field K] {M : ℕ} [Fact M.Prime] [CharP K M]
    (m : K) (hm : 2 * m ^ 4 = 1) (hM : M % 8 = 7) (i : K) (hi : i ^ 2 = -1)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hmM : m ^ M = m)
    (h2p : (2 : K) ^ (M / 2) = 1) (h3p : (3 : K) ^ (M / 2) = -1)
    (e : K) (he : e ^ 2 = 1)
    (hP : (5 - 2 * m ^ 2 + 2 * m) ^ (M / 2) = e)
    (hR :
      e * ((2 * m ^ 2 + i * (2 * m ^ 2)) / 2) ^ 3 =
        ((1 - m ^ 2 + m * (i * (2 * m ^ 2))) ^ 2 * (1 + m ^ 2 * i)) ^
          ((M + 1) / 4) * (3 / 2 : K) ^ ((M + 1) / 8 - 1)) :
    ((1 + 2 * (i * (2 * m ^ 2))) / 3) ^ ((M + 1) / 8) +
      ((1 - 2 * (i * (2 * m ^ 2))) / 3) ^ ((M + 1) / 8) = 2 * m ^ 2 := by
  let n := (M + 1) / 8
  let r := 2 * m ^ 2
  let a := i * r
  let z := (r + a) / 2
  let z' := (r - a) / 2
  let A := 1 - m ^ 2 + m * a
  let A' := 1 - m ^ 2 - m * a
  let B := 1 + m ^ 2 * i
  let B' := 1 - m ^ 2 * i
  let D : K := 3 / 2
  let y := (1 + 2 * a) / 3
  let x := (1 - 2 * a) / 3
  let u := A / B
  let v := A' / B'
  have hD : D ≠ 0 := div_ne_zero h3 h2
  have hr : r ^ 2 = 2 := by dsimp [r]; linear_combination 2 * hm
  have ha : a ^ 2 = -2 := by dsimp [a]; rw [mul_pow, hi, hr]; ring
  have hz : z ^ 2 = i := by
    dsimp [z]
    field_simp
    dsimp [a]
    linear_combination (1 + i ^ 2 + 2 * i) * hr + 2 * hi
  have hz4 : z ^ 4 = -1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hz, hi]
  have hz8 : z ^ 8 = 1 := by rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, hz4]; norm_num
  have hzz : z * z' = 1 := by
    dsimp [z, z']
    field_simp
    linear_combination hr - ha
  have hzr : z + z' = r := by dsimp [z, z']; field_simp; ring
  have hAn : A * A' = D := by
    dsimp [A, A', D]
    field_simp
    linear_combination hm - 2 * m ^ 2 * ha
  have hBn : B * B' = D := by
    dsimp [B, B', D]
    field_simp
    linear_combination hm - 2 * m ^ 4 * hi
  have hB : B ≠ 0 := fun h => hD (by simpa [h] using hBn.symm)
  have hB' : B' ≠ 0 := fun h => hD (by simpa [h] using hBn.symm)
  have hy : B ^ 2 = y * D := by
    dsimp [B, y, D, a, r]
    field_simp
    linear_combination 2 * m ^ 4 * hi - hm
  have hxy : x * y = 1 := by
    dsimp [x, y]
    field_simp
    linear_combination -4 * ha
  have huv : u * v = 1 := by
    dsimp [u, v]
    rw [div_mul_div_comm, hAn, hBn, div_self hD]
  have hPow : n * 8 = M + 1 := by dsimp [n]; omega
  have hPow4 : (M + 1) / 4 = n * 2 := by dsimp [n]; omega
  have hPow2 : (M + 1) / 2 = n * 4 := by dsimp [n]; omega
  have hiM : i ^ M = -i := by
    have hi8 : i ^ 8 = 1 := by
      rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, hi]
      norm_num
    conv_lhs => rw [← Nat.div_add_mod M 8, pow_add, pow_mul, hi8, one_pow, one_mul, hM]
    rw [show (7 : ℕ) = 2 * 3 + 1 by decide, pow_succ, pow_mul, hi]
    norm_num
  have huM : u ^ M = v := by
    have : ExpChar K M := .prime (Fact.out : M.Prime)
    dsimp [u, v, A, A', B, B', a, r]
    simp only [div_pow, add_pow_expChar, sub_pow_expChar, mul_pow, one_pow, ← pow_mul m,
      mul_comm 2 M, pow_mul m M, hmM, hiM, neg_mul]
    have hbase : (2 : K) ^ M = 2 := by
      rw [show M = M / 2 * 2 + 1 by omega, pow_succ, pow_mul, h2p, one_pow, one_mul]
    rw [hbase]
    ring
  have hPuv : 2 + u + v = (2 / 3) * (5 - 2 * m ^ 2 + 2 * m) := by
    dsimp [u, v]
    have hD' : (D : K) = 3 / 2 := rfl
    have hsum : A * B' + A' * B = 2 - 2 * m ^ 2 + 2 * m := by
      dsimp [A, A', B, B', a, r]
      linear_combination -(4 * m ^ 5) * hi + 2 * m * hm
    calc
      2 + A / B + A' / B' = 2 + (A * B' + A' * B) / D := by
        rw [← hBn]
        field_simp
        ring
      _ = _ := by
        rw [hsum, hD']
        field_simp
        ring
  have h2uv : (2 + u + v) ^ (M / 2) = -e := by
    rw [hPuv, mul_pow, div_pow, h2p, h3p, hP]
    ring
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  have hc : 2 + u + v ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at h2uv
    exact (neg_ne_zero.mpr he0) h2uv.symm
  have hun : u ^ (n * 4) = -e := by
    rw [← hPow2, norm_one_exponent (by omega) huv huM hc, h2uv]
  have hDn : D ^ (n * 4) = -D := by
    rw [← hPow2, show (M + 1) / 2 = M / 2 + 1 by omega, pow_succ]
    have hh : D ^ (M / 2) = -1 := by dsimp [D]; rw [div_pow, h3p, h2p, div_one]
    rw [hh, neg_one_mul]
  change e * z ^ 3 = (A ^ 2 * B) ^ ((M + 1) / 4) * D ^ (n - 1) at hR
  have hcore : (A ^ 2 * B) ^ 2 = u ^ 4 * y ^ 3 * D ^ 3 := by
    have hh : A = u * B := (div_mul_cancel₀ _ hB).symm
    rw [hh]
    calc
      _ = u ^ 4 * (B ^ 2) ^ 3 := by ring
      _ = _ := by rw [hy, mul_pow, mul_assoc]
  have h1n : 1 ≤ n := by omega
  have hnR := congrArg (fun t : K => t * D) hR
  change e * z ^ 3 * D =
    ((A ^ 2 * B) ^ ((M + 1) / 4) * D ^ (n - 1)) * D at hnR
  rw [hPow4, mul_comm n 2, pow_mul, hcore, mul_pow, mul_pow, ← pow_mul,
    mul_comm 4 n, hun, ← pow_mul, mul_comm 3 n] at hnR
  have hDn' : (D^3)^n * D^(n-1) * D = -D := by
    rw [mul_assoc, ← pow_succ, show n-1+1=n by omega, ← pow_mul, ← pow_add,
      show 3*n+n=n*4 by omega, hDn]
  rw [mul_assoc ((-e) * y^(n*3)), mul_assoc ((-e) * y^(n*3)), hDn'] at hnR
  have hy3 : (y ^ n) ^ 3 = z ^ 3 := by
    have hh : e * z ^ 3 * D = e * y ^ (n * 3) * D := by
      calc
        _ = _ := hnR
        _ = _ := by ring
    rw [← pow_mul]
    exact (mul_left_cancel₀ he0 (mul_right_cancel₀ hD hh)).symm
  have hyM : y ^ M = x := by
    have : ExpChar K M := .prime (Fact.out : M.Prime)
    have h2M : (2 : K) ^ M = 2 := by
      rw [show M = M / 2 * 2 + 1 by omega, pow_succ, pow_mul, h2p, one_pow, one_mul]
    have h3M : (3 : K) ^ M = 3 := by
      rw [show M = M / 2 * 2 + 1 by omega, pow_succ, pow_mul, h3p]
      ring
    dsimp [y, x, a, r]
    simp only [div_pow, add_pow_expChar, one_pow, mul_pow, ← pow_mul m, mul_comm 2 M,
      pow_mul m M, hmM, hiM, h2M, h3M, neg_mul]
    ring
  have hy8 : (y ^ n) ^ 8 = 1 := by
    rw [← pow_mul, hPow, pow_succ, hyM, hxy]
  have hy1 : y ^ n = z := by
    calc
      y ^ n = (y ^ n) ^ 8 * y ^ n := by rw [hy8, one_mul]
      _ = ((y ^ n) ^ 3) ^ 3 := by ring
      _ = (z ^ 3) ^ 3 := by rw [hy3]
      _ = z ^ 8 * z := by ring
      _ = z := by rw [hz8, one_mul]
  have hx1 : x ^ n = z' := by
    apply mul_right_cancel₀ (show z ≠ 0 by intro h; simp [h] at hzz)
    rw [mul_comm z' z, hzz, ← hy1, ← mul_pow, hxy, one_pow]
  change y ^ n + x ^ n = r
  rw [hy1, hx1, hzr]

open SeedTwoThirdsOctic

def embedA : Zsqrtd (-2) →+* Z8R ℤ :=
  Zsqrtd.lift ⟨⟨0,1,0,1⟩, by apply Z8R.eq_of_coeffs <;> rfl⟩

def embedB : Zsqrtd (-1) →+* Z8R ℤ :=
  Zsqrtd.lift ⟨⟨0,0,1,0⟩, by apply Z8R.eq_of_coeffs <;> rfl⟩

lemma embedA_value (x : Zsqrtd (-2)) : embedA x = ⟨x.re, x.im, 0, x.im⟩ := by
  unfold embedA
  simp only [Zsqrtd.lift_apply_apply]
  apply Z8R.eq_of_coeffs <;> simp

lemma embedB_value (x : Zsqrtd (-1)) : embedB x = ⟨x.re, 0, x.im, 0⟩ := by
  unfold embedB
  simp only [Zsqrtd.lift_apply_apply]
  apply Z8R.eq_of_coeffs <;> simp

lemma order_eight {K : Type*} [Field K] {z : K} (hz : z ^ 4 = -1) (hn : (-1 : K) ≠ 1) :
    IsPrimitiveRoot z 8 := by
  have hz8 : z ^ 8 = 1 := by rw [show (8 : ℕ) = 4*2 by rfl, pow_mul, hz]; ring
  have hd := orderOf_dvd_of_pow_eq_one hz8
  have hnd : ¬ orderOf z ∣ 4 := by
    intro h
    exact hn (hz.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  obtain ⟨k, hk, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf z ∣ 2^3 from hd)
  rw [heq] at hnd
  have hord : orderOf z = 8 := by
    rw [heq]
    interval_cases k
    all_goals first | rfl | exact (hnd (by decide)).elim
  exact hord ▸ IsPrimitiveRoot.orderOf z

lemma aux_root {m q : ℕ} [Fact q.Prime] (hm : Even m) (hq : q ∣ m^4+1) :
    (m : ZMod q)^4 = -1 ∧ q % 8 = 1 := by
  have hzero := (ZMod.natCast_eq_zero_iff (m^4+1) q).mpr hq
  push_cast at hzero
  have hr : (m : ZMod q)^4 = -1 := eq_neg_of_add_eq_zero_left hzero
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod q) = 0 := by linear_combination (norm := ring_nf) -h <;> decide
    have hq2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    have hqle := Nat.le_of_dvd (by decide) hq2
    have hqge := (Fact.out : q.Prime).two_le
    have he : q = 2 := by omega
    rw [he] at hq
    obtain ⟨k, rfl⟩ := hm
    rw [show (k+k)^4+1=16*k^4+1 by ring] at hq
    omega
  have hs : (m : ZMod q) ≠ 0 := by
    intro h
    simp [h] at hr
  have hd := (order_eight hr hne).pow_eq_one_iff_dvd (q-1)
  exact ⟨hr, by
    have hh := hd.mp (ZMod.pow_card_sub_one_eq_one hs)
    have hqge := (Fact.out : q.Prime).two_le
    omega⟩

lemma aux_modq {m q : ℕ} [Fact q.Prime] (hm : Even m) (hq : q ∣ m^4+1) :
    (m : ZMod q)^2 * (m : ZMod q)^2 = (-1 : ℤ) ∧
      ((m : ZMod q) + (m : ZMod q)^3)^2 = (-2 : ℤ) ∧ (2 : ZMod q) ≠ 0 := by
  obtain ⟨hn, hq8⟩ := aux_root hm hq
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    linear_combination hn
  · push_cast
    linear_combination (2 + (m : ZMod q)^2) * hn
  · intro h
    have hh := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp h)
    have hge := (Fact.out : q.Prime).two_le
    omega

lemma eval_embedA {K : Type*} [Field K] {z : K} (hz : z^4 = -1) (x : Zsqrtd (-2)) :
    Z8R.evalHom z hz (embedA x) = (x.re : K) + (z + z^3) * (x.im : K) := by
  rw [embedA_value]
  simp [Z8R.evalHom]
  ring

lemma eval_embedB {K : Type*} [Field K] {z : K} (hz : z^4 = -1) (x : Zsqrtd (-1)) :
    Z8R.evalHom z hz (embedB x) = (x.re : K) + z^2 * (x.im : K) := by
  rw [embedB_value]
  simp [Z8R.evalHom]
  ring

lemma local_coefficient_sign {q : ℕ} [Fact q.Prime] (hq8 : q%8=1) (zq : ZMod q) (hzq : zq^4 = -1)
    {a b : ℤ} (ha : (a : ZMod 4) = scalar (J hq8 zq hzq 1 1))
    (hb : (b : ZMod 4) = scalar (J hq8 zq hzq 1 2)) (hoa : Odd a) :
    (b : ZMod 4) = (-1 : ZMod 4)^((q-1)/8) * (a : ZMod 4) := by
  have h := differs_by_fixed_terms hq8 hzq
  rw [← ha, ← hb] at h
  have hL : (-1 : ZMod 4)^((q-1)/8) = 1 ∨ (-1 : ZMod 4)^((q-1)/8) = -1 := by
    rcases Nat.even_or_odd ((q-1)/8) with he | ho
    · exact Or.inl (he.neg_one_pow)
    · exact Or.inr (ho.neg_one_pow)
  have hd' := scalar_root_cases hq8 hzq (4 : ZMod q)
  have hs := root_c0_square hq8 hzq (4 : ZMod q)
  rw [if_pos (chi_four_sq hq8 hzq)] at hs
  have hd : scalar (chi hq8 zq hzq 4) = 1 ∨ scalar (chi hq8 zq hzq 4) = -1 := by
    rcases hd' with hi | hj
    · rw [hi] at hs
      have hn : ¬ (0 : ZMod 4) = 1 := by decide
      exact (hn (by simpa using hs)).elim
    · exact hj
  rcases hL with hL | hL
  · rw [hL, sub_self, zero_mul] at h
    rw [hL, one_mul, sub_eq_zero.mp h]
  · rw [hL] at h ⊢
    rcases cast_odd_mod4 hoa with hA|hA <;> rcases hd with hB|hB <;>
      rw [hA, hB] at h <;> rw [hA] <;> linear_combination (norm := ring_nf) -h <;> decide

lemma factor_aux_inputs {m q : ℕ} (hm : Even m) (h : q.Prime ∧ q ∣ m^4+1) :
    ∃ (a : Zsqrtd (-2)) (b : Zsqrtd (-1)),
      a.norm = q ∧ b.norm = q ∧ Even a.im ∧ Even b.im ∧
      (b.re : ZMod 4) = (-1 : ZMod 4)^((q-1)/8) * (a.re : ZMod 4) ∧
      Odd a.re ∧
      (letI : Fact q.Prime := ⟨h.1⟩
       let rs := aux_root hm h.2
       embedA a = J rs.2 (m : ZMod q) rs.1 1 1 ∧
        embedB b = J rs.2 (m : ZMod q) rs.1 1 2) := by
  have : Fact q.Prime := ⟨h.1⟩
  let rs := aux_root hm h.2
  obtain ⟨a0,a1,ha⟩ := J11_shape rs.2 rs.1
  obtain ⟨b0,b1,hb⟩ := J12_shape rs.2 rs.1
  have han := J11_norm rs.2 rs.1 ha
  have hbn := J12_norm rs.2 rs.1 hb
  obtain ⟨hoa,hea⟩ := norm_neg_two_parity rs.2 han
  have hc := local_coefficient_sign rs.2 (m : ZMod q) rs.1
    (a := a0) (b := b0) (by rw [ha]; rfl) (by rw [hb]; rfl) hoa
  have hb0 : Odd b0 := by
    apply odd_of_cast_odd_mod4
    rw [hc]
    rcases Nat.even_or_odd ((q-1)/8) with he | ho
    · rw [he.neg_one_pow,one_mul]
      exact cast_odd_mod4 hoa
    · rw [ho.neg_one_pow]
      rcases cast_odd_mod4 hoa with hi|hi <;> simp [hi]
  have heb := norm_neg_one_parity rs.2 hb0 hbn
  refine ⟨⟨a0,a1⟩,⟨b0,b1⟩,?_,?_,hea,heb,hc,hoa,?_⟩
  · rw [← han, Zsqrtd.norm_def]
    dsimp
    ring
  · rw [← hbn, Zsqrtd.norm_def]
    dsimp
    ring
  · exact ⟨by rw [embedA_value, ha], by rw [embedB_value, hb]⟩

lemma prod_mul_list {α R : Type*} [CommMonoid R] (l : List α) (f g : α → R) :
    (l.map (fun x => f x * g x)).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_mul_mul_comm]

lemma prod_pow_list {α R : Type*} [CommMonoid R] (l : List α) (f : α → R) (n : ℕ) :
    (l.map (fun x => f x ^ n)).prod = (l.map f).prod ^ n := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_pow]

lemma map_list_prod {α R S : Type*} [Monoid R] [Monoid S] (f : R →* S) (g : α → R) (l : List α) :
    f (l.map g).prod = (l.map fun x => f (g x)).prod := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

lemma prod_aux_sign (l : List ℕ) (h : ∀ q ∈ l, q%8=1) (hd : l.prod%16=1) :
    (l.map fun q => (-1 : ZMod 4)^((q-1)/8)).prod = 1 := by
  have hP : (l.map fun q => (-1 : ZMod 4)^((q-1)/8)).prod =
      (-1 : ZMod 4)^((l.prod-1)/8) := by
    clear hd
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := h a (List.mem_cons_self ..)
      have hl : ∀ q ∈ l, q%8=1 := fun q hq => h q (List.mem_cons_of_mem a hq)
      have hL : l.prod%8=1 := by
        clear h ih ha a
        induction l with
        | nil => simp
        | cons q l ih =>
          rw [List.prod_cons, Nat.mul_mod, hl q (List.mem_cons_self ..),
            ih (fun r hr => hl r (List.mem_cons_of_mem q hr))]
      have h1 : a = 8*((a-1)/8)+1 := by omega
      have h2 : l.prod = 8*((l.prod-1)/8)+1 := by omega
      simp only [List.map_cons, List.prod_cons, ih hl]
      rw [← pow_add]
      have hh : (a*l.prod-1)/8 =
          8*((a-1)/8)*((l.prod-1)/8) + (a-1)/8 + (l.prod-1)/8 := by
        have hmul : a*l.prod =
            8*(8*((a-1)/8)*((l.prod-1)/8)+(a-1)/8+(l.prod-1)/8) + 1 := by
          conv_lhs => rw [h1,h2]
          ring
        omega
      have hpar : Even (8*((a-1)/8)*((l.prod-1)/8)) :=
          ⟨4*((a-1)/8)*((l.prod-1)/8), by ring⟩
      simp only [hh, pow_add, hpar.neg_one_pow, one_mul]
  rw [hP]
  exact (show Even ((l.prod-1)/8) from ⟨l.prod/16, by omega⟩).neg_one_pow

-- Match the prime factors in the two quadratic integer rings and compare signs modulo four.
lemma factorization_products {m : ℕ} (hm : 4 ∣ m)
    (f : ℕ → Zsqrtd (-2)) (g : ℕ → Zsqrtd (-1))
    (hf : ∀ q, q.Prime → q ∣ m^4+1 → (f q).norm = q)
    (hg : ∀ q, q.Prime → q ∣ m^4+1 → (g q).norm = q)
    (hef : ∀ q, q.Prime → q ∣ m^4+1 → Even (f q).im)
    (heg : ∀ q, q.Prime → q ∣ m^4+1 → Even (g q).im)
    (hmod : ∀ q, q.Prime → q ∣ m^4+1 →
      ((g q).re : ZMod 4) = (-1 : ZMod 4)^((q-1)/8) * ((f q).re : ZMod 4))
    (hvanish : ∀ (q : ℕ) (hq : q.Prime) (hqD : q ∣ m^4+1),
      letI : Fact q.Prime := ⟨hq⟩
      let h := aux_modq (even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) hm)) hqD
      reductionHom (d := -2) ((m : ZMod q)+(m : ZMod q)^3) (by rw [← pow_two]; exact h.2.1) (f q) = 0 ∧
      reductionHom (d := -1) ((m : ZMod q)^2) h.1 (g q) = 0) :
    let l := (m^4+1).primeFactorsList
    let A : Zsqrtd (-2) := ⟨1-(m:ℤ)^2,m⟩
    let B : Zsqrtd (-1) := ⟨1,(m:ℤ)^2⟩
    (((l.map f).prod = A ∧ (l.map g).prod = B) ∨
      ((l.map f).prod = -A ∧ (l.map g).prod = -B)) := by
  dsimp only
  let D := m^4+1
  let l := D.primeFactorsList
  let A : Zsqrtd (-2) := ⟨1-(m:ℤ)^2,m⟩
  let B : Zsqrtd (-1) := ⟨1,(m:ℤ)^2⟩
  change (_ = A ∧ _ = B) ∨ (_ = -A ∧ _ = -B)
  have heven : Even m := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) hm)
  have hD : 0 < D := by positivity
  have hprod : l.prod = D := Nat.prod_primeFactorsList hD.ne'
  have hL : ∀ q ∈ l, q.Prime ∧ q ∣ D := by
    intro q hq
    exact ⟨Nat.prime_of_mem_primeFactorsList hq, Nat.dvd_of_mem_primeFactorsList hq⟩
  have han : A.norm = (l.prod : ℤ) := by
    rw [hprod, Zsqrtd.norm_def]
    dsimp [A,D]
    push_cast
    ring
  have hbn : B.norm = (l.prod : ℤ) := by
    rw [hprod, Zsqrtd.norm_def]
    dsimp [B,D]
    push_cast
    ring
  have hAR : ∀ (q : ℕ) (hq : q.Prime) (hqD : q ∣ D), (m : ZMod q)+(m : ZMod q)^3 ≠ 0 := by
    intro q hq hqD ha
    have : Fact q.Prime := ⟨hq⟩
    have hh := (aux_modq heven hqD).2
    rw [ha, zero_pow (by decide)] at hh
    exact hh.2 (by linear_combination hh.1)
  have hBR : ∀ (q : ℕ) (hq : q.Prime) (hqD : q ∣ D), (m : ZMod q)^2 ≠ 0 := by
    intro q hq hqD ha
    have : Fact q.Prime := ⟨hq⟩
    have hh := (aux_modq heven hqD).1
    simp [ha] at hh
  obtain ⟨u,hu,huA⟩ := norm_list_factor (d := -2) (by decide)
    (fun q _ _ => (m : ZMod q)+(m : ZMod q)^3)
    (fun q hq hqD => by
      have : Fact q.Prime := ⟨hq⟩
      rw [← pow_two]
      exact (aux_modq heven hqD).2.1)
    (fun q hq hqD => by
      have : Fact q.Prime := ⟨hq⟩
      exact mul_ne_zero (aux_modq heven hqD).2.2 (hAR q hq hqD))
    f hf (fun q hq hqD => (hvanish q hq hqD).1) l hL A han (fun q hq hqD => by
      have : Fact q.Prime := ⟨hq⟩
      have hh := (aux_root heven hqD).1
      intro ha
      simp only [reductionHom_apply, A, Int.cast_sub, Int.cast_one, Int.cast_pow, Int.cast_natCast] at ha
      have h2 := (aux_modq heven hqD).2.2
      have heq : 2*(1-(m : ZMod q)^2) = 0 := by linear_combination ha + hh
      have hs := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left h2)
      have hh' : (m : ZMod q)^4=1 := by rw [show (4 : ℕ)=2*2 by rfl, pow_mul, ← hs, one_pow]
      exact neg_one_ne_one_zmod (aux_root heven hqD).2 (hh.symm.trans hh'))
  obtain ⟨v,hv,hvB⟩ := norm_list_factor (d := -1) (by decide)
    (fun q _ _ => (m : ZMod q)^2)
    (fun q hq hqD => by
      have : Fact q.Prime := ⟨hq⟩
      exact (aux_modq heven hqD).1)
    (fun q hq hqD => by
      have : Fact q.Prime := ⟨hq⟩
      exact mul_ne_zero (aux_modq heven hqD).2.2 (hBR q hq hqD))
    g hg (fun q hq hqD => (hvanish q hq hqD).2) l hL B hbn (fun q hq hqD => by
      have : Fact q.Prime := ⟨hq⟩
      have hh := (aux_root heven hqD).1
      intro ha
      simp only [reductionHom_apply, B, Int.cast_one, Int.cast_pow, Int.cast_natCast] at ha
      have h2 := (aux_modq heven hqD).2.2
      exact h2 (by linear_combination ha + hh))
  obtain ⟨hea,hcastA⟩ := re_prod_mod4 (l.map f) (by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact hef q (hL q hq).1 (hL q hq).2)
  obtain ⟨heb,hcastB⟩ := re_prod_mod4 (l.map g) (by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact heg q (hL q hq).1 (hL q hq).2)
  simp only [List.map_map, Function.comp_apply] at hcastA hcastB
  have hnormSign : (((l.map g).prod.re : ℤ) : ZMod 4) = (((l.map f).prod.re : ℤ) : ZMod 4) := by
    rw [hcastB, hcastA]
    change (l.map (fun q => ((g q).re : ZMod 4))).prod = (l.map (fun q => ((f q).re : ZMod 4))).prod
    have hmap : (l.map fun q => ((g q).re : ZMod 4)) =
        (l.map fun q => (-1 : ZMod 4)^((q-1)/8) * ((f q).re : ZMod 4)) := by
      exact List.map_congr_left fun q hq => hmod q (hL q hq).1 (hL q hq).2
    rw [hmap, prod_mul_list, prod_aux_sign l (fun q hq => by
      have : Fact q.Prime := ⟨(hL q hq).1⟩
      exact (aux_root heven (hL q hq).2).2) (by
      rw [hprod]
      dsimp [D]
      obtain ⟨k,rfl⟩ := hm
      rw [show (4*k)^4+1=256*k^4+1 by ring]
      omega), one_mul]
  have hvO : Odd v.re := by
    rcases Int.even_or_odd v.re with ⟨k,hk⟩ | ho
    · obtain ⟨j,hj⟩ := heb
      have he := congrArg Zsqrtd.re hvB
      change (1 : ℤ) = _ at he
      rw [Zsqrtd.re_mul, hk, hj] at he
      ring_nf at he
      omega
    · exact ho
  have hAm : (A.re : ZMod 4)=1 := by
    dsimp [A]
    obtain ⟨k,rfl⟩ := hm
    push_cast
    rw [show (4 : ZMod 4)=0 by decide, zero_mul, zero_pow (by decide : 2≠0), sub_zero]
  have hBm : (B.re : ZMod 4)=1 := by simp [B]
  have haS : (l.map f).prod = A ∨ (l.map f).prod = -A := by
    rcases norm_unit_neg_two hu with hu1 | hu1
    · left
      rwa [hu1, mul_one, eq_comm] at huA
    · right
      rw [hu1,mul_neg,mul_one] at huA
      exact neg_eq_iff_eq_neg.mp huA.symm
  have hbS : (l.map g).prod = B ∨ (l.map g).prod = -B := by
    rcases signed_norm_unit (by decide : (-1 : ℤ) ≤ -1) hv hvO with hv1 | hv1
    · left
      rwa [hv1, mul_one, eq_comm] at hvB
    · right
      rw [hv1,mul_neg,mul_one] at hvB
      exact neg_eq_iff_eq_neg.mp hvB.symm
  rcases haS with ha|ha <;> rcases hbS with hb|hb
  · exact Or.inl ⟨ha,hb⟩
  · rw [ha,hb,Zsqrtd.re_neg,Int.cast_neg,hAm,hBm] at hnormSign
    exact False.elim ((by decide : (-1 : ZMod 4) ≠ 1) hnormSign)
  · rw [ha,hb,Zsqrtd.re_neg,Int.cast_neg,hAm,hBm] at hnormSign
    exact False.elim ((by decide : (1 : ZMod 4) ≠ -1) hnormSign)
  · exact Or.inr ⟨ha,hb⟩

lemma prod_is_z_power (l : List ℕ) (E : ℕ → Z8R ℤ)
    (hall : ∀ q ∈ l, ∃ k, E q = (Z8R.z : Z8R ℤ)^k) :
    ∃ k < 8, (l.map E).prod = (Z8R.z : Z8R ℤ)^k := by
  induction l with
  | nil => exact ⟨0,by decide,by simp⟩
  | cons q l ih =>
    obtain ⟨u,hu⟩ := hall q (List.mem_cons_self ..)
    obtain ⟨v,hv,hvv⟩ := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    refine ⟨(u+v)%8,Nat.mod_lt _ (by decide),?_⟩
    rw [List.map_cons,List.prod_cons,hu,hvv,← pow_add,Z8R.z_pow_mod8]

-- Multiply the local identities over the prime divisors of m^4 + 1, with multiplicity.
lemma octic_exchange {K : Type*} [Field K] {M m : ℕ} [Fact M.Prime] [CharP K M]
    (hM : M = 2*m^4-1) (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hm3 : ¬ 3 ∣ m)
    (hM8 : M%8=7) (z : K) (hz : z^4 = -1) (hodd : (-1 : K) ≠ 1) :
    (if m%3=1 then (1 : K) else -1) * z^3 =
      ((1-(m:K)^2+(m:K)*(z+z^3))^2*(1+(m:K)^2*z^2)) ^ ((M+1)/4) *
        ((m:K)^4+1)^((M+1)/8-1) := by
  classical
  let D := m^4+1
  let l := D.primeFactorsList
  let A : Zsqrtd (-2) := ⟨1-(m:ℤ)^2,m⟩
  let B : Zsqrtd (-1) := ⟨1,(m:ℤ)^2⟩
  have heven : Even m := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) hm4)
  have hD : 0 < D := by positivity
  have hprod : l.prod = D := Nat.prod_primeFactorsList hD.ne'
  have hL : ∀ q ∈ l, q.Prime ∧ q ∣ D := by
    intro q hq
    exact ⟨Nat.prime_of_mem_primeFactorsList hq, Nat.dvd_of_mem_primeFactorsList hq⟩
  let f : ℕ → Zsqrtd (-2) := fun q =>
    if h : q.Prime ∧ q ∣ D then (factor_aux_inputs heven h).choose else 1
  let g : ℕ → Zsqrtd (-1) := fun q =>
    if h : q.Prime ∧ q ∣ D then (factor_aux_inputs heven h).choose_spec.choose else 1
  let E : ℕ → Z8R ℤ := fun q =>
    if h : q.Prime ∧ q ∣ D then
      letI : Fact q.Prime := ⟨h.1⟩
      let hr := aux_root heven h.2
      chi hr.2 (m : ZMod q) hr.1 (3 : ZMod q)
    else 1
  have hFG q (h : q.Prime ∧ q ∣ D) :
      (f q).norm = q ∧ (g q).norm = q ∧ Even (f q).im ∧ Even (g q).im ∧
      ((g q).re : ZMod 4) = (-1 : ZMod 4)^((q-1)/8)*((f q).re : ZMod 4) ∧ Odd (f q).re ∧
      (letI : Fact q.Prime := ⟨h.1⟩
       let rs := aux_root heven h.2
       embedA (f q) = J rs.2 (m : ZMod q) rs.1 1 1 ∧
        embedB (g q) = J rs.2 (m : ZMod q) rs.1 1 2) := by
    simpa only [f,g,dif_pos h] using (factor_aux_inputs heven h).choose_spec.choose_spec
  have hvan q (hq : q.Prime) (hd : q ∣ D) :
      letI : Fact q.Prime := ⟨hq⟩
      let h := aux_modq heven hd
      reductionHom (d := -2) ((m : ZMod q)+(m : ZMod q)^3) (by rw [← pow_two]; exact h.2.1) (f q) = 0 ∧
      reductionHom (d := -1) ((m : ZMod q)^2) h.1 (g q) = 0 := by
    have : Fact q.Prime := ⟨hq⟩
    let h := aux_root heven hd
    obtain ⟨ha,hb⟩ := (hFG q ⟨hq,hd⟩).2.2.2.2.2.2
    have hav := J_evaluates_zero h.2 h.1 (j:=1) (k:=1) (by decide)
    have hbv := J_evaluates_zero h.2 h.1 (j:=1) (k:=2) (by decide)
    rw [← ha,eval_embedA] at hav
    rw [← hb,eval_embedB] at hbv
    exact ⟨by simpa only [reductionHom_apply] using hav, by simpa only [reductionHom_apply] using hbv⟩
  have hfact := factorization_products hm4 f g
    (fun q hq hd => (hFG q ⟨hq,hd⟩).1) (fun q hq hd => (hFG q ⟨hq,hd⟩).2.1)
    (fun q hq hd => (hFG q ⟨hq,hd⟩).2.2.1) (fun q hq hd => (hFG q ⟨hq,hd⟩).2.2.2.1)
    (fun q hq hd => (hFG q ⟨hq,hd⟩).2.2.2.2.1) hvan
  change (((l.map f).prod = A ∧ (l.map g).prod = B) ∨
      ((l.map f).prod = -A ∧ (l.map g).prod = -B)) at hfact
  have hMD : D < M := by
    have hp : 4 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
    dsimp [D]
    omega
  have hM3 : M+3 = 2*D := by omega
  let K3 := AlgebraicClosure (ZMod 3)
  obtain ⟨j,hj⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K3) (by decide : 0<4)
  have hodd3 : (-1 : K3) ≠ 1 := by
    intro h
    have h2 : (2 : K3) = 0 := by linear_combination -h
    have hd := (CharP.cast_eq_zero_iff K3 3 2).mp h2
    omega
  let eval3 := Z8R.evalHom j hj
  let evalM := Z8R.evalHom z hz
  let t := (M+1)/4
  let n := (M+1)/8-1
  have ht_even : Even t := ⟨(M+1)/8, by dsimp [t]; omega⟩
  have hlocal (q : ℕ) (hq : q ∈ l) :
      eval3 (E q)^5 = eval3 (embedA (f q) * embedB (g q)) ∧
      evalM (E q) = evalM (embedA (f q)^2*embedB (g q))^t*(q : K)^n ∧
      ∃ k : ℕ, E q = (Z8R.z : Z8R ℤ)^k := by
    have h := hL q hq
    have : Fact q.Prime := ⟨h.1⟩
    let hr := aux_root heven h.2
    have hq3 : (q : K3) ≠ 0 := by
      intro h0
      have hdvd := (CharP.cast_eq_zero_iff K3 3 q).mp h0
      rcases h.1.eq_one_or_self_of_dvd 3 hdvd with he|he
      · omega
      · have := hr.2
        omega
    have h3q : (3 : ZMod q) ≠ 0 := by
      intro h0
      have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 q).mp h0)
      have hge := h.1.two_le
      have := hr.2
      omega
    have hMq : -(M : ZMod q) = 3 := by
      have he := congrArg (fun x : ℕ => (x : ZMod q)) hM3
      have hd0 := (ZMod.natCast_eq_zero_iff D q).mpr h.2
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hd0,mul_zero] at he
      linear_combination -he
    have hqM : (q : K) ≠ 0 := by
      intro h0
      have hqle := Nat.le_of_dvd h.1.pos ((CharP.cast_eq_zero_iff K M q).mp h0)
      have hqD := Nat.le_of_dvd hD h.2
      omega
    have hE : E q = chi hr.2 (m : ZMod q) hr.1 (3 : ZMod q) := by simp only [E,dif_pos h]
    obtain ⟨hA,hB⟩ := (hFG q h).2.2.2.2.2.2
    refine ⟨?_,?_,?_⟩
    · rw [← map_pow,hE,hA,hB]
      exact gauss_three_eval hr.2 _ hr.1 j hj hodd3 hq3 h3q
    · rw [hE,hA,hB]
      have hm0 : (M : ZMod q) ≠ 0 := by
        apply neg_ne_zero.mp
        simpa only [hMq] using h3q
      have hh := gauss_M_eval hr.2 _ hr.1 z hz hodd hqM hm0 hM8
      rw [hMq] at hh
      dsimp [evalM,t,n]
      rw [hh, J13_multiple hr.2 hr.1]
      let C := chi hr.2 (m : ZMod q) hr.1 (-1) * chi hr.2 (m : ZMod q) hr.1 4
      have hC : C^2=1 := by dsimp [C]; rw [mul_pow,chi_neg_sq,chi_four_sq,one_mul]
      have hCt : C^t=1 := by
        obtain ⟨u,hu⟩ := ht_even
        rw [hu, ← two_mul, pow_mul,hC,one_pow]
      have hm_eq : J hr.2 (m : ZMod q) hr.1 1 1 * J hr.2 (m : ZMod q) hr.1 1 2 *
          (C*J hr.2 (m : ZMod q) hr.1 1 1) =
          C*(J hr.2 (m : ZMod q) hr.1 1 1^2*J hr.2 (m : ZMod q) hr.1 1 2) := by ring
      rw [hm_eq,mul_pow,hCt,one_mul,map_pow]
    · obtain ⟨c,hc,_⟩ := exists_unique_octic_exp hr.2 hr.1 h3q
      exact ⟨c, hE.trans ((chi_eq_z_pow_iff hr.2 hr.1 h3q _).2 hc)⟩
  have hEpow := prod_is_z_power l E (fun q hq => (hlocal q hq).2.2)
  have h3prod : eval3 (l.map E).prod ^5 = eval3 (embedA A * embedB B) := by
    have hmap : (l.map fun q => eval3 (E q)^5) =
        l.map (fun q => eval3 (embedA (f q)*embedB (g q))) :=
      List.map_congr_left (fun q hq => (hlocal q hq).1)
    have h := congrArg List.prod hmap
    simp only [prod_pow_list, map_mul, prod_mul_list] at h
    have hE : eval3 (l.map E).prod = (l.map fun q => eval3 (E q)).prod :=
      map_list_prod eval3.toMonoidHom E l
    have hA : eval3 (embedA (l.map f).prod) = (l.map fun q => eval3 (embedA (f q))).prod :=
      map_list_prod (eval3.comp embedA).toMonoidHom f l
    have hB : eval3 (embedB (l.map g).prod) = (l.map fun q => eval3 (embedB (g q))).prod :=
      map_list_prod (eval3.comp embedB).toMonoidHom g l
    rw [← hE, ← hA, ← hB] at h
    rw [map_mul]
    rcases hfact with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rwa [ha,hb] at h
    · rw [ha,hb,map_neg embedA,map_neg embedB,map_neg eval3,map_neg eval3] at h
      exact h.trans (neg_mul_neg _ _)
  have hMprod : evalM (l.map E).prod =
      evalM (embedA A ^2 * embedB B)^t * (D : K)^n := by
    have hmap : (l.map fun q => evalM (E q)) =
        (l.map fun q => evalM (embedA (f q)^2*embedB (g q))^t*(q : K)^n) :=
      List.map_congr_left (fun q hq => (hlocal q hq).2.1)
    have h := congrArg List.prod hmap
    simp only [prod_mul_list,prod_pow_list,map_mul,map_pow] at h
    have hE : evalM (l.map E).prod = (l.map fun q => evalM (E q)).prod :=
      map_list_prod evalM.toMonoidHom E l
    have hA : evalM (embedA (l.map f).prod) = (l.map fun q => evalM (embedA (f q))).prod :=
      map_list_prod (evalM.comp embedA).toMonoidHom f l
    have hB : evalM (embedB (l.map g).prod) = (l.map fun q => evalM (embedB (g q))).prod :=
      map_list_prod (evalM.comp embedB).toMonoidHom g l
    have hDcast : (l.prod : K) = (l.map fun q : ℕ => (q : K)).prod := by
      exact Nat.cast_list_prod l
    rw [← hE, ← hA, ← hB, ← hDcast, hprod] at h
    rw [← map_pow evalM, ← map_mul evalM] at h
    rcases hfact with ⟨ha,hb⟩|⟨ha,hb⟩
    · simpa [ha,hb,neg_mul_neg] using h
    · rw [ha,hb,map_neg,map_neg,even_two.neg_pow,mul_neg,map_neg,ht_even.neg_pow] at h
      exact h
  obtain ⟨v,hv,hEv⟩ := hEpow
  let s : ℤ := if m%3=1 then 1 else -1
  have hs3 : (m : K3) = (s : K3) := by
    have hr : m%3=1 ∨ m%3=2 := by omega
    have hmod : (m : K3) = (m%3 : ℕ) := by
      simpa only [map_natCast] using congrArg (algebraMap (ZMod 3) K3) (ZMod.natCast_mod m 3).symm
    rcases hr with hr | hr
    · simp [hmod,s,hr]
    · rw [hmod,hr]
      simp [s,show m%3≠1 by omega]
      have hmol : (3 : K3)=0 := CharP.cast_eq_zero K3 3
      linear_combination hmol
  have hss : (s : K3)^2=1 := by
    dsimp [s]
    split <;> simp
  have hj8 := (order_eight hj hodd3).pow_eq_one
  have hmod3 : eval3 (embedA A * embedB B) = -(s : K3)*j^3 := by
    dsimp [eval3]
    rw [map_mul,eval_embedA,eval_embedB]
    simp only [A,B,Int.cast_sub,Int.cast_one,Int.cast_pow,Int.cast_natCast,hs3]
    rw [hss,sub_self,zero_add,mul_one]
    have h3z : (3 : K3)=0 := CharP.cast_eq_zero K3 3
    linear_combination (s : K3)*j*hj+(s : K3)*j^3*h3z
  rw [hEv,map_pow,Z8R.evalHom_z,hmod3] at h3prod
  have hej : j^v = (s : K3)*j^3 := by
    have h1 : (j^v)^8=1 := by rw [← pow_mul,mul_comm,pow_mul,hj8,one_pow]
    have hs2 : (-(s:K3))^2=1 := by rw [even_two.neg_pow,hss]
    have hs5 : (-(s:K3))^5=-(s:K3) := by
      calc
        _ = ((-(s:K3))^2)^2 * (-(s:K3)) := by ring
        _ = _ := by rw [hs2,one_pow,one_mul]
    have hj15 : (j^3)^5 = -j^3 := by
      calc
        _ = j^8 * j^4 * j^3 := by ring
        _ = _ := by rw [hj8,hj,one_mul,neg_one_mul]
    calc
      j^v = (j^v)^8 * (j^v)^8 * (j^v)^8 * j^v := by rw [h1]; ring
      _ = ((j^v)^5)^5 := by ring
      _ = _ := by rw [h3prod,mul_pow,hs5,hj15,neg_mul_neg]
  have hEint : (l.map E).prod = (s : Z8R ℤ)*Z8R.z^3 := by
    rw [hEv]
    have hcases : s=1 ∨ s=-1 := by dsimp [s]; split <;> simp
    rcases hcases with hs | hs
    · rw [hs,Int.cast_one,one_mul] at hej ⊢
      have hv3 := (order_eight hj hodd3).pow_inj hv (by decide : 3<8) hej
      rw [hv3]
    · rw [hs,Int.cast_neg,Int.cast_one] at hej ⊢
      have hj7 : j^7=(-1)*j^3 := by rw [show (7:ℕ)=4+3 by rfl,pow_add,hj]
      have hv7 := (order_eight hj hodd3).pow_inj hv (by decide : 7<8) (hej.trans hj7.symm)
      rw [hv7,show (7:ℕ)=4+3 by rfl,pow_add,Z8R.z_pow_four]
  rw [hEint,map_mul,map_intCast,map_pow,Z8R.evalHom_z,map_mul,map_pow,eval_embedA,eval_embedB] at hMprod
  simpa [s,A,B,D,t,n,mul_comm (m:K) (z+z^3),mul_comm ((m:K)^2) (z^2)] using hMprod

lemma iterate_trace {R : Type*} [CommRing R] (x y : R) (hxy : x*y=1) (n : ℕ) :
    Nat.iterate (fun u : R => u^2-2) n (x+y) = x^(2^n)+y^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    have hprod : x^(2^n)*y^(2^n)=1 := by rw [← mul_pow,hxy,one_pow]
    calc
      (x^(2^n)+y^(2^n))^2-2 =
          (x^(2^n))^2+(y^(2^n))^2+2*(x^(2^n)*y^(2^n))-2 := by ring
      _ = _ := by rw [hprod,mul_one,add_sub_cancel_right,← pow_mul,← pow_mul,← pow_succ]

end SeedSign

open SeedSign

-- Step H2 of reduction oeis-a217499.R1 (reductions/oeis-a217499.R1.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_oeis_a217499_R1.H2 := by
  intro p hp hp7 hp4 hM
  let q := 2^p-1
  have : Fact q.Prime := ⟨hM⟩
  let K := AlgebraicClosure (ZMod q)
  let φ : ZMod q →+* K := algebraMap (ZMod q) K
  let k := p/4
  let m : ℕ := 2^k
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hpEq : p = 4*k+1 := by dsimp [k]; omega
  have hm : 4 ≤ m := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  have hm4 : 4 ∣ m := ⟨2^(k-2),by
    dsimp [m]
    conv_lhs => rw [show k=(k-2)+2 by omega,pow_add]
    ring⟩
  have hm3 : ¬ 3 ∣ m := by
    intro h
    have hd := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h
    norm_num at hd
  have hm7 : m%7=1 ∨ m%7=2 ∨ m%7=4 := by
    have hcast : (m : ZMod 7) = (2 : ZMod 7)^(k%3) := by
      simp only [m,Nat.cast_pow,Nat.cast_ofNat]
      conv_lhs => rw [← Nat.div_add_mod k 3,pow_add,pow_mul,show (2 : ZMod 7)^3=1 by decide,one_pow,one_mul]
    have hkr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hkr with h|h|h <;> rw [h] at hcast
    · exact Or.inl (congrArg ZMod.val hcast)
    · exact Or.inr (Or.inl (congrArg ZMod.val hcast))
    · exact Or.inr (Or.inr (congrArg ZMod.val hcast))
  have hqp : q=2*m^4-1 := by
    dsimp [q,m]
    rw [hpEq,pow_succ,mul_comm 4 k,pow_mul,mul_comm ((2^k)^4) 2]
  have hq8 : q%8=7 := by
    have hr : p=(p-3)+3 := by omega
    dsimp [q]
    conv_lhs => rw [hr,pow_add]
    have hh : 0 < (2 : ℕ)^(p-3) := by positivity
    norm_num
    omega
  have hqAdd : q+1=2^p := succ_mersenne p
  have hqLg : 3<q := by
    have hh : 8 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 3 ≤ p)
    omega
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hq3 : q%3=1 := mersenne_mod_three hpOdd (by omega)
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff K q 2).mp h)
    omega
  have h3F : (3 : ZMod q) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 q).mp h)
    omega
  have h3 : (3 : K) ≠ 0 := by simpa only [map_ofNat,map_zero] using φ.injective.ne h3F
  have hodd : (-1 : K) ≠ 1 := by
    intro h
    exact h2 (by linear_combination -h)
  have hseed : (((2^p+1)/3 : ℕ) : ZMod q) = 2/3 := by
    apply (eq_div_iff h3F).2
    have hquot : (2^p+1)/3*3=q+2 := by omega
    change ((((2^p+1)/3 : ℕ) : ZMod q) * ((3 : ℕ) : ZMod q)) = 2
    rw [← Nat.cast_mul,hquot,Nat.cast_add,ZMod.natCast_self,zero_add]
    rfl
  have h2base : (2 : ZMod q)^(q/2)=1 := by
    have hleg : legendreSym q 2 = 1 := @legendreSym_mersenne_two p ⟨hM⟩ (by omega)
    simpa only [hleg,Int.cast_one,Int.cast_ofNat] using (legendreSym.eq_pow q 2).symm
  have h3base : (3 : ZMod q)^(q/2)=-1 := by
    have hleg : legendreSym q 3 = -1 := @legendreSym_mersenne_three p ⟨hM⟩ (by omega) hpOdd
    simpa only [hleg,Int.cast_neg,Int.cast_one,Int.cast_ofNat] using (legendreSym.eq_pow q 3).symm
  have h2p : (2 : K)^(q/2)=1 := by
    simpa only [map_pow,map_ofNat,map_one] using congrArg φ h2base
  have h3p : (3 : K)^(q/2)=-1 := by
    simpa only [map_pow,map_ofNat,map_one,map_neg] using congrArg φ h3base
  have hmpow : 0 < m ^ 4 := pow_pos (by omega) _
  have hmN : (2*m^4 : ℕ)=q+1 := by omega
  have hmK : (2 : K)*(m:K)^4=1 := by
    have hZ : (2 : ZMod q) * (m : ZMod q)^4 = 1 := by
      calc
        _ = ((2 * m^4 : ℕ) : ZMod q) := by rw [Nat.cast_mul,Nat.cast_pow m 4,Nat.cast_ofNat]
        _ = _ := by rw [hmN,Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add]
    simpa only [map_mul,map_pow,map_ofNat,map_natCast,map_one] using congrArg φ hZ
  have hmF : (m : K)^q=(m:K) := by
    simpa only [map_pow,map_natCast] using congrArg φ (ZMod.pow_card (m:ZMod q))
  let e : K := if m%3=1 then 1 else -1
  have he : e^2=1 := by dsimp [e]; split <;> simp
  have hP : (5-2*(m:K)^2+2*(m:K))^(q/2)=e := by
    have hJ := epsilon_jacobi m hm hm4 hm3 hm7
    rw [← hqp,← jacobiSym.legendreSym.to_jacobiSym] at hJ
    have hh := (legendreSym.eq_pow q (5-2*(m:ℤ)^2+2*(m:ℤ))).symm
    rw [hJ] at hh
    have hh' := congrArg φ hh
    simp only [map_pow,map_intCast,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat,Int.cast_natCast] at hh'
    simpa [e,map_ofNat] using hh'
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) zero_lt_two
  let r : K := 2*(m:K)^2
  let a := i*r
  let z := (r+a)/2
  have hr : r^2=2 := by dsimp [r]; linear_combination 2*hmK
  have ha : a^2= -2 := by dsimp [a]; rw [mul_pow,hi,hr]; ring
  have hz₂ : z^2=i := by
    dsimp [z]
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero _ h2)).2
    dsimp [a]
    linear_combination (1+i^2+2*i)*hr+2*hi
  have hz₄ : z^4= -1 := by rw [show (4:ℕ)=2*2 by rfl,pow_mul,hz₂,hi]
  have hz' : z+z^3=a := by
    rw [show (3:ℕ)=2+1 by rfl,pow_succ,hz₂]
    dsimp only [z]
    calc
      _ = ((r+a)+i*(r+a))/2 := by ring
      _ = _ := (div_eq_iff h2).2 (by dsimp [a]; linear_combination r*hi)
  have hD : (m:K)^4+1=3/2 := (eq_div_iff h2).2 (by linear_combination hmK)
  have hoct := octic_exchange hqp hm hm4 hm3 hq8 z hz₄ hodd
  rw [hz',hz₂,hD] at hoct
  have hh := positive_trace (m:K) hmK hq8 i hi h2 h3 hmF h2p h3p e he hP hoct
  let x := (1+2*a)/3
  let y := (1-2*a)/3
  have hxy : x*y=1 := by
    dsimp [x,y]
    rw [div_mul_div_comm]
    apply (div_eq_iff (mul_ne_zero h3 h3)).2
    rw [one_mul]
    linear_combination -4*ha
  have hsum : x+y=2/3 := by
    dsimp [x,y]
    ring
  have hqPow : (q+1)/8=2^(p-3) := by
    rw [hqAdd]
    conv_lhs => rw [show p=(p-3)+3 by omega,pow_add]
    omega
  have hCast : φ ((2 : ZMod q)^((p+1)/2))=r := by
    rw [map_pow,map_ofNat,show (p+1)/2=k*2+1 by omega,pow_succ',pow_mul]
    simp [r,m]
  have hmap : Function.Semiconj φ (fun x : ZMod q => x^2-2) (fun x : K => x^2-2) := by
    intro z
    simp only [map_sub,map_pow,map_ofNat]
  have hresult : Nat.iterate (fun x : ZMod q => x^2-2) (p-3)
      (((2^p+1)/3 : ℕ) : ZMod q) = (2 : ZMod q)^((p+1)/2) := by
    apply φ.injective
    rw [(hmap.iterate_right (p-3)) _,hseed,map_div₀,map_ofNat,map_ofNat,←hsum,iterate_trace x y hxy,hCast]
    change x^(2^(p-3))+y^(2^(p-3))=r
    rw [← hqPow]
    exact hh
  intro hneg
  have hsame := hresult.symm.trans hneg
  have hK := congrArg φ hsame
  rw [map_neg,hCast] at hK
  have hzero : 2*r=0 := by linear_combination hK
  have hrzero := (mul_eq_zero.mp hzero).resolve_left h2
  exact h2 (by simpa [hrzero] using hr.symm)

