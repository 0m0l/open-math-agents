import OMAReductions.R_oeis_a006077_R2
import Mathlib

/-!
# Normalization of the sparse A006077 Hankel determinants

The residue decomposition, coefficient parity, and beta moment factorization
follow the TrureTuring proof of Sun's Conjecture 3.16
(the-omega-institute/trureturing#29023).
-/

namespace OMA.A006077Normalization

open Finset Matrix

private def coeff (n : ℕ) : ℕ := (2*n).choose n * (3*n).choose n

private def sparse (n : ℕ) : ℤ :=
  if n % 3 = 0 then (-1 : ℤ)^(n/3) * (coeff (n/3) : ℤ) else 0

private def hankel {R : Type*} (f : ℕ → R) (n t : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => f (i.val+j.val+t)

private theorem coeff_ne_zero (n : ℕ) : coeff n ≠ 0 :=
  mul_ne_zero (Nat.choose_ne_zero (by omega)) (Nat.choose_ne_zero (by omega))

private theorem coeff_factorial (n : ℕ) : coeff n * n.factorial^3 = (3*n).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  have g := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3*n by omega)
  rw [show 2*n-n=n by omega] at h
  rw [show 3*n-n=2*n by omega] at g
  unfold coeff
  calc
    _ = (3*n).choose n * n.factorial * ((2*n).choose n * n.factorial * n.factorial) := by ring
    _ = _ := by rw [h,g]

private theorem valuation_factorial (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicValNat p (coeff n) + 3 * padicValNat p n.factorial = padicValNat p (3*n).factorial := by
  have h := congrArg (padicValNat p) (coeff_factorial n)
  rw [padicValNat.mul (coeff_ne_zero n) (pow_ne_zero _ (Nat.factorial_ne_zero n)),
    padicValNat.pow] at h
  simpa [mul_comm] using h

private theorem valuation_central (n : ℕ) [Fact (Nat.Prime 2)] :
    padicValNat 2 ((2*n).choose n) + padicValNat 2 n.factorial = n := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n=n by omega] at h
  have h' := congrArg (padicValNat 2) h
  rw [padicValNat.mul (mul_ne_zero (Nat.choose_ne_zero (by omega)) (Nat.factorial_ne_zero n))
    (Nat.factorial_ne_zero n), padicValNat.mul (Nat.choose_ne_zero (by omega)) (Nat.factorial_ne_zero n),
    padicValNat_factorial_mul] at h'
  omega

private theorem factorial_deficit_one (n : ℕ) [Fact (Nat.Prime 2)] (hn : n ≠ 0)
    (h : n ≤ padicValNat 2 n.factorial + 1) : ∃ k : ℕ, n = 2^k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · exact ⟨0, rfl⟩
    let m := n / 2
    have hm : 0 < m := by dsimp [m]; omega
    have hmn : m < n := by dsimp [m]; omega
    have step : padicValNat 2 n.factorial = padicValNat 2 m.factorial + m := by
      rw [← padicValNat_mul_div_factorial n, padicValNat_factorial_mul]
    have bound := padicValNat_factorial_lt_of_ne_zero 2 hm.ne'
    have neven : n = 2*m := by dsimp [m] at *; omega
    obtain ⟨k,hk⟩ := ih m hmn hm.ne' (by omega)
    exact ⟨k+1, by rw [neven, hk, pow_succ']⟩

private theorem valuation_at_power (n k : ℕ) [Fact (Nat.Prime 2)] :
    padicValNat 2 (n*2^k).factorial + n = padicValNat 2 n.factorial + n*2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n*2^(k+1) = 2*(n*2^k) by rw [pow_succ]; ring, padicValNat_factorial_mul]
    omega

private theorem six_dvd_coeff {n : ℕ} (hn : n ≠ 0) : 6 ∣ coeff n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
  · have h := valuation_central n
    have bound := padicValNat_factorial_lt_of_ne_zero 2 hn
    exact dvd_mul_of_dvd_left ((dvd_iff_padicValNat_ne_zero
      (Nat.choose_ne_zero (by omega))).mpr (by omega)) _
  · apply (dvd_iff_padicValNat_ne_zero (coeff_ne_zero n)).mpr
    have h := valuation_factorial 3 n
    rw [padicValNat_factorial_mul] at h
    have bound := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 3 hn
    omega

private theorem valuation_six [Fact (Nat.Prime 2)] : padicValNat 2 6 = 1 := by
  change padicValNat 2 (2*3) = 1
  rw [padicValNat.mul (by decide : (2:ℕ) ≠ 0) (by decide : (3:ℕ) ≠ 0),
    padicValNat_self, padicValNat.eq_zero_of_not_dvd (show ¬(2:ℕ) ∣ 3 by decide)]

private theorem valuation_one_iff {n : ℕ} (hn : n ≠ 0) :
    padicValNat 2 (coeff n) = 1 ↔ ∃ k : ℕ, n = 2^k := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro h
    have hc := valuation_central n
    unfold coeff at h
    rw [padicValNat.mul (Nat.choose_ne_zero (by omega)) (Nat.choose_ne_zero (by omega))] at h
    exact factorial_deficit_one n hn (by omega)
  · rintro ⟨k,rfl⟩
    have h := valuation_factorial 2 (2^k)
    have h₁ := valuation_at_power 1 k
    have h₃ := valuation_at_power 3 k
    norm_num [valuation_six] at h₁ h₃
    omega

private noncomputable def binary (n : ℕ) : ZMod 2 := by
  classical
  exact if ∃ k : ℕ, n = 2^k then 1 else 0

private def scaled (n : ℕ) : ℤ := (coeff n / 6 : ℕ)

private theorem coeff_eq_scaled {n : ℕ} (hn : n ≠ 0) : (coeff n : ℤ) = 6 * scaled n := by
  unfold scaled
  exact_mod_cast (Nat.mul_div_cancel' (six_dvd_coeff hn)).symm

private theorem cast_scaled {n : ℕ} (hn : n ≠ 0) : (scaled n : ZMod 2) = binary n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc := Nat.mul_div_cancel' (six_dvd_coeff hn)
  have hq : coeff n / 6 ≠ 0 := by
    intro hz
    exact coeff_ne_zero n (by simpa [hz] using hc.symm)
  have hv := congrArg (padicValNat 2) hc
  rw [padicValNat.mul (by decide : (6:ℕ) ≠ 0) hq, valuation_six] at hv
  have he : ¬2 ∣ coeff n / 6 ↔ ∃ k : ℕ, n = 2^k := by
    rw [dvd_iff_padicValNat_ne_zero hq, not_not, ← valuation_one_iff hn, ←hv]
    omega
  rw [binary]
  simp only [scaled, Int.cast_natCast]
  split_ifs with h
  · have hne : (↑(coeff n / 6) : ZMod 2) ≠ 0 := fun hz =>
      (he.mpr h) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    exact ZMod.natCast_eq_one_iff_odd.mpr (ZMod.natCast_ne_zero_iff_odd.mp hne)
  · exact (ZMod.natCast_eq_zero_iff _ _).mpr (not_not.mp (mt he.mp h))

/-- Within the indicated interval only the middle power of two can contribute. -/
private theorem binary_window {k x : ℕ} (lo : 2^k / 2 < x) (hi : x < 2 * 2^k) :
    binary x = if x = 2^k then 1 else 0 := by
  classical
  by_cases hx : x = 2^k
  · simp [binary, hx]
  · rw [if_neg hx, binary]
    apply if_neg
    rintro ⟨j, rfl⟩
    rcases lt_or_gt_of_ne hx with hj | hj
    · have h : j < k := by
        by_contra! h
        exact (not_le_of_gt hj) (pow_le_pow_right' (by decide : (1:ℕ) ≤ 2) h)
      have hh := pow_le_pow_right' (by decide : (1:ℕ) ≤ 2) (show j+1 ≤ k by omega)
      rw [pow_succ'] at hh
      omega
    · have h : k < j := by
        by_contra! h
        exact (not_le_of_gt hj) (pow_le_pow_right' (by decide : (1:ℕ) ≤ 2) h)
      have hh := pow_le_pow_right' (by decide : (1:ℕ) ≤ 2) (show k+1 ≤ j by omega)
      rw [pow_succ'] at hh
      omega

/-- The last power of two in the matrix determines the surviving antidiagonal
in the bottom rows. Removing its forced entries reduces to a smaller Hankel matrix. -/
private theorem binary_kernel (t : ℕ) (ht : t = 1 ∨ t = 2) (n : ℕ) (v : ℕ → ZMod 2)
    (row : ∀ i < n, ∑ j ∈ range n, binary (i+j+t)*v j = 0) :
    ∀ j < n, v j = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    let bound := 2*(n-1)+t
    have hb : bound ≠ 0 := by dsimp [bound]; omega
    let k := Nat.log 2 bound
    let P := 2^k
    have hP : P ≤ 2*(n-1)+t := Nat.pow_log_le_self 2 hb
    have hP' : 2*(n-1)+t < 2*P := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) bound
      rwa [Nat.succ_eq_add_one, pow_succ'] at h
    let mid := P/2
    let cut := P-(n-1)-t
    have hmid : 2*mid ≤ P ∧ P < 2*mid+2 := by dsimp [mid]; omega
    have hcut : cut+(n-1)+t = P := by dsimp [cut]; omega
    have hcn : cut < n := by omega
    have hcm : cut ≤ mid := by omega
    have hmn : mid ≤ n := by omega
    have isolate (j : ℕ) (hj : j < n) (hjlo : cut ≤ j)
        (others : ∀ l < n, l ≠ j → P/2 < (P-t-j)+l+t ∨ v l = 0) : v j = 0 := by
      let i := P-t-j
      have hi : i < n := by dsimp [i]; omega
      have hij : i+j+t = P := by dsimp [i]; omega
      have sum : (∑ l ∈ range n, binary (i+l+t)*v l) = v j := by
        rw [sum_eq_single j]
        · rw [hij, show binary P = 1 by classical simp [binary, P], one_mul]
        · intro l hl hne
          have hln := mem_range.mp hl
          rcases others l hln hne with h | h
          · have he : i+l+t ≠ P := by omega
            rw [binary_window (k:=k) h (by change i+l+t < 2*P; omega), if_neg he, zero_mul]
          · rw [h, mul_zero]
        · intro h
          exact (h (mem_range.mpr hj)).elim
      exact sum.symm.trans (row i hi)
    have low (j : ℕ) (hjlo : cut ≤ j) (hjhi : j < mid) : v j = 0 := by
      apply isolate j (by omega) hjlo
      intro l _ _
      left
      change mid < P-t-j+l+t
      omega
    have small : ∀ j < cut, v j = 0 := by
      apply ih cut hcn
      intro i hi
      rw [← row i (by omega)]
      apply sum_subset (range_mono (by omega))
      intro j hj hnot
      have hjn := mem_range.mp hj
      have hjlo : cut ≤ j := by simpa [not_lt] using hnot
      by_cases hjhi : j < mid
      · rw [low j hjlo hjhi, mul_zero]
      · rw [binary_window (k:=k) (by change mid < i+j+t; omega)
          (by change i+j+t < 2*P; omega), if_neg (show i+j+t ≠ P by omega), zero_mul]
    intro j hj
    by_cases hjhi : j < mid
    · by_cases hjlo : j < cut
      · exact small j hjlo
      · exact low j (by omega) hjhi
    · apply isolate j hj (by omega)
      intro l _ _
      by_cases hl : l < mid
      · right
        by_cases hl' : l < cut
        · exact small l hl'
        · exact low l (by omega) hl
      · left
        change mid < P-t-j+l+t
        omega

private theorem binary_det_ne_zero (n t : ℕ) (ht : t = 1 ∨ t = 2) :
    (hankel binary n t).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let w (j : ℕ) : ZMod 2 := if hj : j<n then v ⟨j,hj⟩ else 0
  have row (i : ℕ) (hi : i<n) : ∑ j ∈ range n, binary (i+j+t)*w j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [w, hankel, Matrix.mulVec, dotProduct] using congrFun hMv ⟨i,hi⟩
  apply hv
  funext j
  simpa [w, j.isLt] using binary_kernel t ht n w row j.val j.isLt

private abbrev coeffHankel (n t : ℕ) := hankel (fun k => (coeff k : ℤ)) n t

private theorem odd_det_of_cast {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (h : (M.map (Int.castRingHom (ZMod 2))).det ≠ 0) : Odd M.det := by
  rcases Int.even_or_odd M.det with he | ho
  · apply (h ?_).elim
    change (M.map (fun x : ℤ => (x : ZMod 2))).det = 0
    rw [← Int.cast_det]
    exact he.intCast_zmod_two
  · exact ho

private theorem shifted_factor (n : ℕ) :
    ∃ z : ℤ, Odd z ∧ (coeffHankel n 1).det = 6^n*z := by
  let B := hankel scaled n 1
  have factor : coeffHankel n 1 = (6:ℤ) • B := by
    ext i j
    exact coeff_eq_scaled (by omega)
  have red : B.map (Int.castRingHom (ZMod 2)) = hankel binary n 1 := by
    ext i j
    exact cast_scaled (by omega)
  refine ⟨B.det, odd_det_of_cast B (by rw [red]; exact binary_det_ne_zero n 1 (Or.inl rfl)), ?_⟩
  rw [factor, Matrix.det_smul, Fintype.card_fin]

/-- Factoring six from the noninitial rows leaves a first row of `(1, 0, …, 0)`
modulo two, so its cofactor is the twice-shifted binary Hankel determinant. -/
private theorem unshifted_factor (m : ℕ) :
    ∃ z : ℤ, Odd z ∧ (coeffHankel (m+1) 0).det = 6^m*z := by
  let B : Matrix (Fin (m+1)) (Fin (m+1)) ℤ :=
    Matrix.of fun i j => if i.val=0 then (coeff j.val:ℤ) else scaled (i.val+j.val)
  let d (i : Fin (m+1)) : ℤ := if i.val=0 then 1 else 6
  have factor : coeffHankel (m+1) 0 = diagonal d * B := by
    ext i j
    rw [Matrix.diagonal_mul]
    change (coeff (i.val+j.val+0):ℤ) = d i * B i j
    by_cases h : i.val=0
    · simp only [B, d, of_apply, h, if_true, zero_add, add_zero, one_mul]
    · simp only [add_zero, d, h, ↓reduceIte, B, of_apply]
      exact coeff_eq_scaled (by omega)
  have detd : (diagonal d).det = 6^m := by
    rw [det_diagonal, Fin.prod_univ_succ]
    simp [d]
  let C := B.map (Int.castRingHom (ZMod 2))
  have first : C 0 0 = 1 := by
    change ((coeff 0 : ℤ) : ZMod 2) = 1
    simp [coeff]
  have rest (j : Fin m) : C 0 j.succ = 0 := by
    change ((coeff j.succ.val : ℤ) : ZMod 2) = 0
    rw [coeff_eq_scaled (by simp), Int.cast_mul]
    change (6:ZMod 2) * (scaled j.succ.val : ZMod 2) = 0
    rw [show (6:ZMod 2)=0 by decide, zero_mul]
  have minor : C.submatrix Fin.succ Fin.succ = hankel binary m 2 := by
    ext i j
    change ((scaled (i.succ.val+j.succ.val) : ℤ) : ZMod 2) = binary (i.val+j.val+2)
    rw [cast_scaled (by simp)]
    congr 1
    simp only [Fin.val_succ]
    omega
  have reduce : C.det = (hankel binary m 2).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp [first, rest, minor]
  refine ⟨B.det, odd_det_of_cast B (reduce ▸ ?_), ?_⟩
  · exact binary_det_ne_zero m 2 (Or.inr rfl)
  · rw [factor, Matrix.det_mul, detd]

private abbrev signedHankel (n t : ℕ) :=
  hankel (fun k => (-1:ℤ)^k * (coeff k : ℤ)) n t

private theorem det_signed (n t : ℕ) :
    (signedHankel n t).det = (-1:ℤ)^(t*n)*(coeffHankel n t).det := by
  let d (i : Fin n) : ℤ := (-1)^i.val
  let D := diagonal d
  have same : signedHankel n t = (-1:ℤ)^t • (D * coeffHankel n t * D) := by
    ext i j
    simp only [D, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal,
      Matrix.diagonal_mul, hankel, Matrix.of_apply, d, pow_add]
    ring
  have sq : D.det * D.det = 1 := by
    rw [← Matrix.det_mul]
    have h : D*D = 1 := by
      rw [show D*D = diagonal (fun i => d i*d i) from diagonal_mul_diagonal _ _]
      simp [d, ← mul_pow]
    rw [h, det_one]
  rw [same, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Fintype.card_fin, ← pow_mul]
  calc
    _ = (-1:ℤ)^(t*n)*(coeffHankel n t).det*(D.det*D.det) := by ring
    _ = _ := by rw [sq, mul_one]

private noncomputable def residueEquiv (m b n : ℕ) (hmb : m ≤ b) (hbm : b ≤ m+1)
    (hn : n = m+2*b) : Fin (m+1) ⊕ (Fin b ⊕ Fin b) ≃ Fin (n+1) := by
  let index : Fin (m+1) ⊕ (Fin b ⊕ Fin b) → Fin (n+1) := Sum.elim
    (fun i => ⟨3*i.val, by have := i.isLt; omega⟩)
    (Sum.elim (fun i => ⟨3*i.val+1, by have := i.isLt; omega⟩)
      (fun i => ⟨3*i.val+2, by have := i.isLt; omega⟩))
  refine Equiv.ofBijective index ⟨?_,?_⟩
  · intro x y he
    have e := congrArg Fin.val he
    rcases x with (i | i | i) <;> rcases y with (j | j | j)
    all_goals
      simp only [index, Sum.elim_inl, Sum.elim_inr] at e
      try simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff]
      omega
  · intro i
    have hi := i.isLt
    by_cases h0 : i.val%3=0
    · refine ⟨Sum.inl ⟨i.val/3, by omega⟩, Fin.ext ?_⟩
      change 3*(i.val/3) = i.val
      omega
    by_cases h1 : i.val%3=1
    · refine ⟨Sum.inr (Sum.inl ⟨i.val/3, by omega⟩), Fin.ext ?_⟩
      change 3*(i.val/3)+1 = i.val
      omega
    · refine ⟨Sum.inr (Sum.inr ⟨i.val/3, by omega⟩), Fin.ext ?_⟩
      change 3*(i.val/3)+2 = i.val
      omega

private theorem cross_det {b : ℕ} (V : Matrix (Fin b) (Fin b) ℤ) :
    (fromBlocks 0 V V 0).det = (-1:ℤ)^b * V.det^2 := by
  let s : Equiv.Perm (Fin b ⊕ Fin b) := Equiv.sumComm _ _
  have hs : s^2=1 := by
    ext i
    cases i <;> rfl
  have : IsEmpty (Function.fixedPoints s) := ⟨fun ⟨i,hi⟩ => by
    cases i <;> cases hi⟩
  have sign : Equiv.Perm.sign s = (-1:ℤˣ)^b := by
    have hfix : Fintype.card (Function.fixedPoints s) = 0 := Fintype.card_eq_zero
    rw [Equiv.Perm.sign_of_pow_two_eq_one hs, hfix, Nat.sub_zero, Fintype.card_sum]
    simp only [Fintype.card_fin]
    rw [show (b+b)/2=b by omega]
  have eq : fromBlocks 0 V V 0 = (fromBlocks V 0 0 V).submatrix id s := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [eq, Matrix.det_permute', sign, Matrix.det_fromBlocks_zero₂₁]
  simp [pow_two]

private theorem sparse_multiple (j : ℕ) : sparse (3*j) = (-1:ℤ)^j*(coeff j:ℤ) := by
  simp [sparse]

/-- Grouping rows and columns by residue modulo three leaves one diagonal
block and two equal cross blocks. -/
private theorem sparse_det (m b n : ℕ) (hmb : m ≤ b) (hbm : b ≤ m+1)
    (hn : n = m+2*b) :
    (hankel sparse (n+1) 0).det =
      (-1:ℤ)^b * (coeffHankel (m+1) 0).det * (coeffHankel b 1).det^2 := by
  let e := residueEquiv m b n hmb hbm hn
  have e₀ (i : Fin (m+1)) : (e (Sum.inl i)).val = 3*i.val := rfl
  have e₁ (i : Fin b) : (e (Sum.inr (Sum.inl i))).val = 3*i.val+1 := rfl
  have e₂ (i : Fin b) : (e (Sum.inr (Sum.inr i))).val = 3*i.val+2 := rfl
  let U := signedHankel (m+1) 0
  let V := signedHankel b 1
  have decomp : (hankel sparse (n+1) 0).submatrix e e =
      fromBlocks U 0 0 (fromBlocks 0 V V 0) := by
    ext i j
    rcases i with (i | i | i) <;> rcases j with (j | j | j)
    all_goals simp only [submatrix_apply, e₀, e₁, e₂, hankel, Matrix.of_apply,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, U, V, add_zero]
    all_goals first
      | rw [show 3*i.val+3*j.val=3*(i.val+j.val) by omega, sparse_multiple]
      | rw [show 3*i.val+1+(3*j.val+2)=3*(i.val+j.val+1) by omega, sparse_multiple]
      | rw [show 3*i.val+2+(3*j.val+1)=3*(i.val+j.val+1) by omega, sparse_multiple]
      | exact if_neg (by omega)
  rw [← Matrix.det_submatrix_equiv_self e (hankel sparse (n+1) 0), decomp,
    Matrix.det_fromBlocks_zero₂₁, cross_det]
  dsimp only [U,V]
  rw [det_signed,det_signed]
  simp only [zero_mul, pow_zero, one_mul]
  have hs : ((-1:ℤ)^b)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm b 2, pow_mul]
    norm_num
  rw [mul_pow, hs, one_mul]
  ring

open MeasureTheory Set

private noncomputable def betaMoment (a : ℝ) (n : ℕ) : ℝ :=
  ProbabilityTheory.beta (a+n) (1-a) / ProbabilityTheory.beta a (1-a)

private noncomputable def betaWeight (a x : ℝ) : ℝ :=
  x^(a-1) * (1-x)^(-a) / ProbabilityTheory.beta a (1-a)

private theorem beta_moment_integral {a : ℝ} (ha : 0 < a) (ha' : a < 1) (n : ℕ) :
    IntegrableOn (fun x : ℝ => betaWeight a x * x^n) (Ioc 0 1) ∧
      (∫ x in Ioc (0:ℝ) 1, betaWeight a x * x^n) = betaMoment a n := by
  let f (x : ℝ) : ℂ := (x:ℂ)^(((a+n:ℝ):ℂ)-1)*(1-(x:ℂ))^(((1-a:ℝ):ℂ)-1)
  have hap : 0 < a+(n:ℝ) := by positivity
  have haq : 0 < 1-a := sub_pos.mpr ha'
  have hf : IntegrableOn f (Ioc 0 1) :=
    (Complex.betaIntegral_convergent (u:=((a+n:ℝ):ℂ)) (v:=((1-a:ℝ):ℂ))
      (by simpa using hap) (by simpa using haq)).1
  have he : (fun x => (f x).re / ProbabilityTheory.beta a (1-a))
      =ᵐ[volume.restrict (Ioc 0 1)] (fun x => betaWeight a x * x^n) := by
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro x hx
    have hreal : (f x).re = x^(a-1+(n:ℝ))*(1-x)^(-a) := by
      dsimp [f]
      rw [show ((a+n:ℝ):ℂ)-1 = ((a-1+(n:ℝ):ℝ):ℂ) by push_cast; ring,
        show ((1-a:ℝ):ℂ)-1 = ((-a:ℝ):ℂ) by push_cast; ring,
        show 1-(x:ℂ) = ((1-x:ℝ):ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hx.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2),
        ← Complex.ofReal_mul, Complex.ofReal_re]
    change (f x).re / ProbabilityTheory.beta a (1-a) = betaWeight a x * x^n
    rw [hreal, Real.rpow_add hx.1, Real.rpow_natCast, betaWeight]
    ring
  refine ⟨(integrable_congr he).mp (hf.re.div_const _), ?_⟩
  have hre : (∫ x in Ioc (0:ℝ) 1, (f x).re) = (∫ x in Ioc (0:ℝ) 1, f x).re :=
    integral_re hf
  rw [← integral_congr_ae he, integral_div, hre, betaMoment,
    ProbabilityTheory.beta_eq_betaIntegralReal _ _ hap haq, Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one]

private theorem beta_moment_succ {a : ℝ} (ha : 0 < a) (ha' : a < 1) (n : ℕ) :
    betaMoment a (n+1) = (a+(n:ℝ))/((n:ℝ)+1) * betaMoment a n := by
  have hb (j : ℕ) : ProbabilityTheory.beta (a+j) (1-a) =
      Real.Gamma (a+j) * Real.Gamma (1-a) / Real.Gamma ((j:ℝ)+1) := by
    unfold ProbabilityTheory.beta
    rw [show a+(j:ℝ)+(1-a)=(j:ℝ)+1 by ring]
  rw [betaMoment, betaMoment, hb, hb]
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc]
  rw [Real.Gamma_add_one (s:=a+(n:ℝ)) (by positivity),
    Real.Gamma_add_one (s:=(n:ℝ)+1) (by positivity)]
  have hg := (Real.Gamma_pos_of_pos (show (0:ℝ)<(n:ℝ)+1 by positivity)).ne'
  have hc := (ProbabilityTheory.beta_pos ha (sub_pos.mpr ha')).ne'
  field_simp

private theorem coeff_factorial_real (n : ℕ) :
    (coeff n:ℝ) = ((3*n).factorial:ℝ)/(n.factorial:ℝ)^3 := by
  apply (eq_div_iff (by positivity)).2
  exact_mod_cast coeff_factorial n

private theorem coeff_succ_real (n : ℕ) :
    (coeff (n+1):ℝ) = 27*((n:ℝ)+1/3)*((n:ℝ)+2/3)/((n:ℝ)+1)^2 * (coeff n:ℝ) := by
  rw [coeff_factorial_real, coeff_factorial_real, show 3*(n+1)=3*n+1+1+1 by omega,
    Nat.factorial_succ (3*n+1+1), Nat.factorial_succ (3*n+1), Nat.factorial_succ (3*n),
    Nat.factorial_succ n]
  push_cast
  have hn : (n.factorial:ℝ) ≠ 0 := by positivity
  have hp : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

private theorem coeff_beta (n : ℕ) :
    (coeff n : ℝ) = (27:ℝ)^n * betaMoment (1/3) n * betaMoment (2/3) n := by
  have h0 {a : ℝ} (ha : 0<a) (ha' : a<1) : betaMoment a 0 = 1 := by
    simp only [betaMoment, Nat.cast_zero, add_zero,
      div_self (ProbabilityTheory.beta_pos ha (sub_pos.mpr ha')).ne']
  induction n with
  | zero =>
    rw [h0 (by norm_num : (0:ℝ)<1/3) (by norm_num),
      h0 (by norm_num : (0:ℝ)<2/3) (by norm_num)]
    simp [coeff]
  | succ n ih =>
    rw [coeff_succ_real, ih, beta_moment_succ (by norm_num : (0:ℝ)<1/3) (by norm_num),
      beta_moment_succ (by norm_num : (0:ℝ)<2/3) (by norm_num), pow_succ]
    have hp : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring

/-- A beta moment matrix is a Gram matrix of monomials. -/
private theorem beta_hankel_psd {a : ℝ} (ha : 0 < a) (ha' : a < 1) (n : ℕ) :
    (hankel (betaMoment a) n 0).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp [hankel, add_comm i.val j.val]
  · intro v
    let f (k : ℕ) (x : ℝ) := betaWeight a x * x^k
    let μ := volume.restrict (Ioc (0:ℝ) 1)
    have hf (k : ℕ) : Integrable (f k) μ := (beta_moment_integral ha ha' k).1
    have rep (k : ℕ) : (∫ x, f k x ∂μ) = betaMoment a k := (beta_moment_integral ha ha' k).2
    let g (i j : Fin n) (x : ℝ) := v i * f (i.val+j.val) x * v j
    have hg (i j : Fin n) : Integrable (g i j) μ := ((hf _).const_mul _).mul_const _
    have hs (x : ℝ) : ∑ i, ∑ j, g i j x = betaWeight a x * (∑ i : Fin n, v i * x^i.val)^2 := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      dsimp [g,f]
      rw [pow_add]
      ring
    have hnonneg : 0 ≤ ∫ x, ∑ i, ∑ j, g i j x ∂μ := by
      apply integral_nonneg_of_ae
      apply ae_restrict_of_forall_mem measurableSet_Ioc
      intro x hx
      change 0 ≤ ∑ i, ∑ j, g i j x
      rw [hs]
      have hw : 0 ≤ betaWeight a x := div_nonneg
        (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _))
        (ProbabilityTheory.beta_pos ha (sub_pos.mpr ha')).le
      exact mul_nonneg hw (sq_nonneg _)
    have eq : (∫ x, ∑ i, ∑ j, g i j x ∂μ) =
        ∑ i : Fin n, v i * ∑ j : Fin n, betaMoment a (i.val+j.val) * v j := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hg i j))]
      apply sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hg i j), Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [g, integral_mul_const, integral_const_mul, rep, mul_assoc]
    simpa [dotProduct, mulVec, hankel] using eq ▸ hnonneg

private theorem coeff_det_nonneg (n : ℕ) : 0 ≤ (coeffHankel n 0).det := by
  let P := hankel (fun k => (27:ℝ)^k) n 0
  let A := hankel (betaMoment (1/3)) n 0
  let B := hankel (betaMoment (2/3)) n 0
  have ppsd : P.PosSemidef := by
    have h := Matrix.posSemidef_vecMulVec_self_star (fun i : Fin n => (27:ℝ)^i.val)
    convert h using 1
    ext i j
    simp [P, hankel, vecMulVec_apply, pow_add]
  have apsd : A.PosSemidef := beta_hankel_psd (by norm_num) (by norm_num) n
  have bpsd : B.PosSemidef := beta_hankel_psd (by norm_num) (by norm_num) n
  have eq : (coeffHankel n 0).map (fun x : ℤ => (x:ℝ)) = (P ⊙ A) ⊙ B := by
    ext i j
    simpa [hankel, P, A, B, Matrix.hadamard_apply] using coeff_beta (i.val+j.val)
  have hp := ((ppsd.hadamard apsd).hadamard bpsd).det_nonneg
  rw [← eq, ← Int.cast_det] at hp
  exact_mod_cast hp

private theorem normalization (n : ℕ) (h : n % 3 = 0 ∨ n % 3 = 2) :
    ∃ k : ℕ, (hankel sparse (n+1) 0).det * (-1:ℤ)^((n+1)/3) = (2*(k:ℤ)+1)*6^n := by
  let m := n/3
  let b := (n+1)/3
  have hmb : m ≤ b := by dsimp [m,b]; omega
  have hbm : b ≤ m+1 := by dsimp [m,b]; omega
  have hn : n=m+2*b := by dsimp [m,b]; omega
  obtain ⟨d,hd,d_eq⟩ := unshifted_factor m
  obtain ⟨e,he,e_eq⟩ := shifted_factor b
  have hd_nonneg : 0 ≤ d := by
    have hp := coeff_det_nonneg (m+1)
    rw [d_eq] at hp
    exact nonneg_of_mul_nonneg_right hp (by positivity)
  have hz_nonneg : 0 ≤ d*e^2 := mul_nonneg hd_nonneg (sq_nonneg e)
  have hodd : Odd (d*e^2) := hd.mul (by simpa only [pow_two] using he.mul he)
  obtain ⟨z,hz⟩ := odd_iff_exists_bit1.mp hodd
  refine ⟨z.toNat,?_⟩
  have hzNat : (z.toNat:ℤ) = z := Int.toNat_of_nonneg (by rw [hz] at hz_nonneg; omega)
  change (hankel sparse (n+1) 0).det * (-1:ℤ)^b = _
  have hs : (-1:ℤ)^b * (-1:ℤ)^b = 1 := by rw [← mul_pow]; simp
  have h6 : (6:ℤ)^m*((6:ℤ)^b)^2 = (6:ℤ)^n := by
    rw [← pow_mul, ← pow_add, show m+b*2=n by omega]
  calc
    _ = ((-1:ℤ)^b * (-1:ℤ)^b) * ((6:ℤ)^m*((6:ℤ)^b)^2) * (d*e^2) := by
      rw [sparse_det m b n hmb hbm hn, d_eq, e_eq, mul_pow]
      ring
    _ = _ := by rw [hs,h6,one_mul,hz,hzNat]; ring

end OMA.A006077Normalization

theorem OMA.solution : OMA.R_oeis_a006077_R2.H1 := by
  unfold OMA.R_oeis_a006077_R2.H1
  dsimp only
  intro n hn
  simpa [OMA.A006077Normalization.hankel, OMA.A006077Normalization.sparse,
    OMA.A006077Normalization.coeff, mul_assoc] using OMA.A006077Normalization.normalization n hn
