import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H2_R1

/-! Core reusable kernel-verified Kronecker + ZMod 7 lifting machinery for rectangular tangent certificates. -/

namespace ExactPairCore

open Finset Matrix

lemma sum_range_lt_pow {n B : ℕ} (f : ℕ → ℕ) (hB : 0 < B) (hf : ∀ i < n, f i < B) :
    ∑ i ∈ Finset.range n, f i * B ^ i < B ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 := hf k (Nat.lt_succ_self k)
    nlinarith [pow_pos hB k]

lemma digit_read_pow {B : ℕ} (hB : 0 < B) {n : ℕ} (f : ℕ → ℕ)
    (hf : ∀ i < n, f i < B) {k : ℕ} (hk : k < n) :
    (∑ i ∈ Finset.range n, f i * B ^ i) / B ^ k % B = f k := by
  have hk_le : k ≤ n := hk.le
  rw [← Finset.sum_range_add_sum_Ico _ hk_le]
  have hlo : ∑ i ∈ Finset.range k, f i * B ^ i < B ^ k :=
    sum_range_lt_pow f hB (fun i hi => hf i (hi.trans hk))
  have hsplit : ∑ i ∈ Finset.Ico k n, f i * B ^ i =
      f k * B ^ k + ∑ i ∈ Finset.Ico (k + 1) n, f i * B ^ i :=
    Finset.sum_eq_sum_Ico_succ_bot hk _
  have hdvd2 : B ^ (k + 1) ∣ ∑ i ∈ Finset.Ico (k + 1) n, f i * B ^ i := by
    apply Finset.dvd_sum
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact dvd_mul_of_dvd_right (pow_dvd_pow B hi.1) _
  obtain ⟨q, hq⟩ := hdvd2
  rw [hsplit, hq, pow_succ]
  have hcomb : (∑ i ∈ Finset.range k, f i * B ^ i) + (f k * B ^ k + B ^ k * B * q) =
      (∑ i ∈ Finset.range k, f i * B ^ i) + B ^ k * (f k + B * q) := by ring
  rw [hcomb, Nat.add_mul_div_left _ _ (pow_pos hB k), Nat.div_eq_of_lt hlo, zero_add]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf k hk)]

lemma sum_double_range (A B : ℕ) (g : ℕ → ℕ) :
    ∑ j ∈ Finset.range A, ∑ d ∈ Finset.range B, g (d + B * j) =
      ∑ p ∈ Finset.range (A * B), g p := by
  induction A with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul, Finset.sum_range_add, ih]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    rw [add_comm (m * B) d, mul_comm B m]

lemma sum_cols_eq {r : ℕ} {R : Type*} [AddCommMonoid R] (f : Fin r → Fin r → R)
    (hf : ∀ s : Fin r, f s s = 0) :
    (∑ p : { p : Fin r × Fin r // p.1 ≠ p.2 }, f p.1.1 p.1.2) =
      ∑ s : Fin r, ∑ t : Fin r, f s t := by
  have hprod : ∑ s : Fin r, ∑ t : Fin r, f s t = ∑ p : Fin r × Fin r, f p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : Fin r × Fin r => f p.1 p.2)).symm
  rw [hprod]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin r × Fin r => p.1 ≠ p.2)]
  have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => ¬ p.1 ≠ p.2), f p.1 p.2 = 0 := by
    apply Finset.sum_eq_zero; intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
    rw [hp, hf p.2]
  rw [hdiag, add_zero]
  symm
  refine Finset.sum_bij (fun p _ => p.1) (fun p _ => by simp [p.2])
    (fun _ _ _ _ hab => Subtype.ext hab)
    (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

def nib (w k : ℕ) : ℕ := (w >>> (4 * k)) &&& 15

def byteAt (w k : ℕ) : ℕ := (w >>> (8 * k)) &&& 255

def packColNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => packColNat f k + (f k <<< (16 * k))

def packRowRevNat (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => packRowRevNat f n k + (f k <<< (16 * (n - 1 - k)))

def packColsTree (colFn : ℕ → ℕ) (colBits : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | lo, 1 => colFn lo
  | lo, len + 2 =>
    let half := (len + 2) / 2
    let left := packColsTree colFn colBits lo half
    let right := packColsTree colFn colBits (lo + half) (len + 2 - half)
    left + (right <<< (colBits * half))

lemma packColNat_eq (f : ℕ → ℕ) (n : ℕ) :
    packColNat f n = ∑ k ∈ Finset.range n, f k * 65536 ^ k := by
  induction n with
  | zero => simp [packColNat]
  | succ k ih =>
    rw [packColNat, ih, Finset.sum_range_succ, Nat.shiftLeft_eq_mul_pow, pow_mul]
    norm_num

lemma packRowRevNat_eq (f : ℕ → ℕ) (n m : ℕ) :
    packRowRevNat f n m = ∑ k ∈ Finset.range m, f k * 65536 ^ (n - 1 - k) := by
  induction m with
  | zero => simp [packRowRevNat]
  | succ k ih =>
    rw [packRowRevNat, ih, Finset.sum_range_succ, Nat.shiftLeft_eq_mul_pow, pow_mul]
    norm_num

lemma packColsTree_eq (colFn : ℕ → ℕ) (step : ℕ) :
    ∀ len lo : ℕ, packColsTree colFn (16 * step) lo len =
      ∑ j ∈ Finset.range len, colFn (lo + j) * 65536 ^ (step * j) := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro lo
    match len with
    | 0 => simp [packColsTree]
    | 1 => simp [packColsTree]
    | len + 2 =>
      let half := (len + 2) / 2
      have h1 : half < len + 2 := Nat.div_lt_self (by omega) (by decide)
      have h2 : len + 2 - half < len + 2 := by omega
      have hsum : half + (len + 2 - half) = len + 2 := by omega
      conv_lhs => unfold packColsTree
      dsimp only
      rw [ih half h1 lo, ih (len + 2 - half) h2 (lo + half)]
      rw [Nat.shiftLeft_eq_mul_pow]
      have hpow : (2 : ℕ) ^ (16 * step * half) = 65536 ^ (step * half) := by
        rw [show 16 * step * half = 16 * (step * half) by ring, pow_mul]
        norm_num
      rw [hpow, Finset.sum_mul]
      conv_rhs => rw [← hsum, Finset.sum_range_add]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [add_assoc, mul_assoc, ← pow_add, ← mul_add, add_comm half j]

lemma kron_dot_eq {N : ℕ} (hN : N * 36 < 65536) (w : ℕ → ℕ) (a : ℕ → ℕ → ℕ)
    (hw : ∀ k < N, w k < 7) (ha : ∀ k < N, ∀ j < N, a k j < 7) {j : ℕ} (hj : j < N) :
    let wPack := ∑ k ∈ Finset.range N, w k * 65536 ^ (N - 1 - k)
    let aPack := ∑ j' ∈ Finset.range N,
      (∑ k' ∈ Finset.range N, a k' j' * 65536 ^ k') * 65536 ^ (2 * N * j')
    ((wPack * aPack) / 65536 ^ (N - 1 + 2 * N * j)) % 65536 =
      ∑ k ∈ Finset.range N, w k * a k j := by
  intro wPack aPack
  let coeff (j' d : ℕ) : ℕ :=
    ∑ k ∈ Finset.range N, ∑ k' ∈ Finset.range N,
      if N - 1 - k + k' = d then w k * a k' j' else 0
  have hcoeff_lt (j' d : ℕ) (hj' : j' < N) : coeff j' d < 65536 := by
    have hle : coeff j' d ≤ ∑ _k ∈ Finset.range N, 36 := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.mem_range] at hk
      by_cases hex : ∃ k' ∈ Finset.range N, N - 1 - k + k' = d
      · obtain ⟨k0, hk0, h0⟩ := hex
        have huniq : ∀ k' ∈ Finset.range N,
            (if N - 1 - k + k' = d then w k * a k' j' else 0) =
              if k' = k0 then w k * a k0 j' else 0 := by
          intro k' hk'
          by_cases he : k' = k0
          · subst he; simp [h0]
          · have hne : N - 1 - k + k' ≠ d := by omega
            simp [he, hne]
        rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq', if_pos hk0]
        have hw0 : w k ≤ 6 := Nat.lt_succ_iff.mp (hw k hk)
        have ha0 : a k0 j' ≤ 6 := Nat.lt_succ_iff.mp (ha k0 (Finset.mem_range.mp hk0) j' hj')
        nlinarith
      · have hzero : ∀ k' ∈ Finset.range N,
            (if N - 1 - k + k' = d then w k * a k' j' else 0) = 0 := by
          intro k' hk'
          have hne : N - 1 - k + k' ≠ d := fun h => hex ⟨k', hk', h⟩
          simp [hne]
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
        omega
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    omega
  have hsplit : ∀ j' ∈ Finset.range N,
      wPack * ((∑ k' ∈ Finset.range N, a k' j' * 65536 ^ k') * 65536 ^ (2 * N * j')) =
      ∑ d ∈ Finset.range (2 * N), coeff j' d * 65536 ^ (d + 2 * N * j') := by
    intro j' _
    simp only [wPack, coeff, Finset.sum_mul, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range N, ∀ k' ∈ Finset.range N,
        w k * 65536 ^ (N - 1 - k) * (a k' j' * 65536 ^ k' * 65536 ^ (2 * N * j')) =
        ∑ d ∈ Finset.range (2 * N),
          (if d = N - 1 - k + k' then w k * a k' j' * 65536 ^ (d + 2 * N * j') else 0) := by
      intro k hk k' hk'
      rw [Finset.mem_range] at hk hk'
      have hd : N - 1 - k + k' < 2 * N := by omega
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hd), pow_add, pow_add]
      ring
    have h2 : (∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N,
        w x * 65536 ^ (N - 1 - x) * (a y j' * 65536 ^ y * 65536 ^ (2 * N * j'))) =
      ∑ d ∈ Finset.range (2 * N), ∑ k ∈ Finset.range N, ∑ k' ∈ Finset.range N,
        (if N - 1 - k + k' = d then w k * a k' j' * 65536 ^ (d + 2 * N * j') else 0) := by
      calc
        _ = ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, ∑ d ∈ Finset.range (2 * N),
              (if d = N - 1 - x + y then w x * a y j' * 65536 ^ (d + 2 * N * j') else 0) := by
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro y hy
          exact hterm x hx y hy
        _ = ∑ x ∈ Finset.range N, ∑ d ∈ Finset.range (2 * N), ∑ y ∈ Finset.range N,
              (if d = N - 1 - x + y then w x * a y j' * 65536 ^ (d + 2 * N * j') else 0) := by
          apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
        _ = ∑ d ∈ Finset.range (2 * N), ∑ k ∈ Finset.range N, ∑ k' ∈ Finset.range N,
              (if d = N - 1 - k + k' then w k * a k' j' * 65536 ^ (d + 2 * N * j') else 0) :=
          Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl; intro d _
          apply Finset.sum_congr rfl; intro k _
          apply Finset.sum_congr rfl; intro k' _
          simp [eq_comm]
    rw [Finset.sum_comm, h2]
    apply Finset.sum_congr rfl; intro d _
    simp only [ite_mul, zero_mul]
  have hprod : wPack * aPack = ∑ p ∈ Finset.range (N * (2 * N)),
      coeff (p / (2 * N)) (p % (2 * N)) * 65536 ^ p := by
    dsimp only [aPack]
    rw [Finset.mul_sum, Finset.sum_congr rfl hsplit]
    rw [← sum_double_range N (2 * N) (fun p => coeff (p / (2 * N)) (p % (2 * N)) * 65536 ^ p)]
    apply Finset.sum_congr rfl; intro j' _
    apply Finset.sum_congr rfl; intro d hd
    rw [Finset.mem_range] at hd
    have hdiv : (d + 2 * N * j') / (2 * N) = j' := by
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2 * N), Nat.div_eq_of_lt hd, zero_add]
    have hmod : (d + 2 * N * j') % (2 * N) = d := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    rw [hdiv, hmod]
  have hlt : ∀ p < N * (2 * N), coeff (p / (2 * N)) (p % (2 * N)) < 65536 := by
    intro p hp
    apply hcoeff_lt
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * N)).mpr hp
  have hp0 : N - 1 + 2 * N * j < N * (2 * N) := by
    have hN0 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hj
    have hj1 : j + 1 ≤ N := hj
    have hd : N - 1 < 2 * N := by omega
    calc
      N - 1 + 2 * N * j < 2 * N + 2 * N * j := Nat.add_lt_add_right hd _
      _ = (j + 1) * (2 * N) := by ring
      _ ≤ N * (2 * N) := Nat.mul_le_mul_right _ hj1
  rw [hprod, digit_read_pow (by decide : 0 < 65536) _ hlt hp0]
  have hp_div : (N - 1 + 2 * N * j) / (2 * N) = j := by
    have hd : N - 1 < 2 * N := by omega
    rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2 * N), Nat.div_eq_of_lt hd, zero_add]
  have hp_mod : (N - 1 + 2 * N * j) % (2 * N) = N - 1 := by
    have hd : N - 1 < 2 * N := by omega
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
  rw [hp_div, hp_mod]
  dsimp only [coeff]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have heq : ∀ k' ∈ Finset.range N,
      (if N - 1 - k + k' = N - 1 then w k * a k' j else 0) =
        if k' = k then w k * a k j else 0 := by
    intro k' hk'
    rw [Finset.mem_range] at hk'
    by_cases hkk : k' = k
    · rw [if_pos (by omega), if_pos hkk, hkk]
    · rw [if_neg (by omega), if_neg hkk]
  rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hk)]

def checkSlideAux (i stride : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, j, x =>
    (((x &&& 65535) % 7) == (if j == i then 1 else 0)) &&
      checkSlideAux i stride rem (j + 1) (x >>> stride)

lemma checkSlideAux_eq (i stride : ℕ) :
    ∀ (rem j x : ℕ), checkSlideAux i stride rem j x = true →
      ∀ t < rem, ((x / 2 ^ (stride * t)) % 65536) % 7 = if j + t = i then 1 else 0 := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ ht; omega
  | succ rem ih =>
    intro j x h t ht
    simp only [checkSlideAux, Bool.and_eq_true, beq_iff_eq] at h
    rcases t with _ | t
    · simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.add_zero]
      have hand : x &&& 65535 = x % 65536 := by
        simpa using Nat.and_two_pow_sub_one_eq_mod x 16
      simpa [hand] using h.1
    · have ht' : t < rem := Nat.lt_of_succ_lt_succ ht
      have hsub := ih (j + 1) (x >>> stride) h.2 t ht'
      rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add] at hsub
      rw [show stride * (t + 1) = stride + stride * t by ring,
          show j + (t + 1) = j + 1 + t by ring]
      exact hsub

def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allLt k f

lemma allLt_iff (n : ℕ) (f : ℕ → Bool) :
    allLt n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allLt]
  | succ k ih =>
    simp only [allLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hi⟩ i hi_lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with h | h
      · exact hi i h
      · subst h; exact hk
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

def existsLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | k + 1, f => f k || existsLt k f

lemma existsLt_iff (n : ℕ) (f : ℕ → Bool) :
    existsLt n f = true ↔ ∃ i < n, f i = true := by
  induction n with
  | zero => simp [existsLt]
  | succ k ih =>
    simp only [existsLt, Bool.or_eq_true, ih]
    constructor
    · rintro (hk | ⟨i, hi, hfi⟩)
      · exact ⟨k, Nat.lt_succ_self k, hk⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
    · rintro ⟨i, hi, hfi⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact Or.inr ⟨i, h, hfi⟩
      · subst h; exact Or.inl hfi

def sumLt : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => sumLt k f + f k

lemma sumLt_eq (n : ℕ) (f : ℕ → ℕ) :
    sumLt n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumLt]
  | succ k ih => rw [sumLt, ih, Finset.sum_range_succ]

def checkMatMulIdKron (N : ℕ) (wEntry aEntry : ℕ → ℕ → ℕ) : Bool :=
  let aPack := packColsTree (fun j => packColNat (fun k => aEntry k j) N) (32 * N) 0 N
  allLt N fun i =>
    let wPack := packRowRevNat (fun k => wEntry i k) N N
    checkSlideAux i (32 * N) N 0 ((wPack * aPack) >>> (16 * (N - 1)))

theorem checkMatMulIdKron_sound {N : ℕ} (hN : N * 36 < 65536)
    (wEntry aEntry : ℕ → ℕ → ℕ)
    (hw : ∀ i < N, ∀ k < N, wEntry i k < 7)
    (ha : ∀ k < N, ∀ j < N, aEntry k j < 7)
    (hok : checkMatMulIdKron N wEntry aEntry = true) :
    (Matrix.of (fun i k : Fin N => (wEntry i.val k.val : ZMod 7))) *
      (Matrix.of (fun k j : Fin N => (aEntry k.val j.val : ZMod 7))) = 1 := by
  dsimp only [checkMatMulIdKron] at hok
  rw [allLt_iff] at hok
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hslide := checkSlideAux_eq i.val (32 * N) N 0 _ (hok i.val i.isLt) j.val j.isLt
  rw [Nat.zero_add, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add] at hslide
  have hpow1 : (2 : ℕ) ^ (16 * (N - 1) + 32 * N * j.val) = 65536 ^ (N - 1 + 2 * N * j.val) := by
    rw [show 16 * (N - 1) + 32 * N * j.val = 16 * (N - 1 + 2 * N * j.val) by ring, pow_mul]
    norm_num
  have hpackA : packColsTree (fun j' => packColNat (fun k' => aEntry k' j') N) (32 * N) 0 N =
      ∑ j' ∈ Finset.range N, (∑ k' ∈ Finset.range N, aEntry k' j' * 65536 ^ k') * 65536 ^ (2 * N * j') := by
    rw [show 32 * N = 16 * (2 * N) by ring, packColsTree_eq]
    apply Finset.sum_congr rfl; intro j' _
    rw [Nat.zero_add, packColNat_eq]
  have hpackW : packRowRevNat (fun k => wEntry i.val k) N N =
      ∑ k ∈ Finset.range N, wEntry i.val k * 65536 ^ (N - 1 - k) :=
    packRowRevNat_eq _ N N
  rw [hpow1, hpackA, hpackW] at hslide
  rw [kron_dot_eq hN (wEntry i.val) aEntry (hw i.val i.isLt) ha j.isLt] at hslide
  have hmod := congrArg (fun x : ℕ => (x : ZMod 7)) hslide
  simp only [ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul] at hmod ⊢
  rw [Fin.sum_univ_eq_sum_range (fun x => (wEntry i.val x : ZMod 7) * (aEntry x j.val : ZMod 7)), hmod]
  by_cases hij : i = j
  · subst hij; simp
  · have hij' : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
    simp [hij, hij']

def KEntry (P : Array ℕ) (t i s : ℕ) : ℕ :=
  let u := i / 2
  let diff := if i % 2 == 0 then (s % 7 + 7 - t % 7) % 7 else (s / 7 + 7 - t / 7) % 7
  (nib P[u]! s * diff) % 7

def AQEntry (Q : Array ℕ) (B : Array (Array ℕ)) (sel : Array ℕ) (r dCol q col : ℕ) : ℕ :=
  let info := sel[q]!
  let v := (info / 2) / r
  let s := (info / 2) % r
  let isD := info % 2 == 1
  let t := col / dCol
  let a := col % dCol
  let diff := if isD then (s / 7 + 7 - t / 7) % 7 else (s % 7 + 7 - t % 7) % 7
  (nib Q[v]! t * diff * nib ((B[t]!)[a]!) s) % 7

def checkBounds (r rb rn mP dCol nQ : ℕ)
    (P Q J R : Array ℕ) (B : Array (Array ℕ)) (U : Array (Array ℕ))
    (sel WQ : Array ℕ) : Bool :=
  allLt rb (fun u => allLt r (fun s => nib P[u]! s < 7)) &&
  allLt rn (fun v => allLt r (fun t => nib Q[v]! t < 7)) &&
  allLt r (fun t => allLt dCol (fun a => byteAt J[t]! a < r)) &&
  allLt r (fun t => allLt mP (fun j => byteAt R[t]! j < r)) &&
  allLt r (fun t => allLt dCol (fun a => allLt r (fun s => nib ((B[t]!)[a]!) s < 7))) &&
  allLt r (fun t => allLt mP (fun i => allLt mP (fun k => nib ((U[t]!)[i]!) k < 7))) &&
  allLt nQ (fun q => ((sel[q]! / 2) / r < rn) && ((sel[q]! / 2) % r < r)) &&
  allLt nQ (fun i => allLt nQ (fun k => nib WQ[i]! k < 7))

def checkGeomAndKB (r mP dCol : ℕ) (P J R : Array ℕ) (B : Array (Array ℕ)) : Bool :=
  allLt r fun t =>
    allLt mP (fun j => byteAt R[t]! j != t) &&
    allLt mP (fun j => allLt dCol (fun a => byteAt R[t]! j != byteAt J[t]! a)) &&
    allLt mP (fun j1 => allLt mP (fun j2 => (j1 == j2) || (byteAt R[t]! j1 != byteAt R[t]! j2))) &&
    allLt r (fun s =>
      (s == t) || existsLt dCol (fun a => byteAt J[t]! a == s) || existsLt mP (fun j => byteAt R[t]! j == s)) &&
    allLt dCol (fun a => allLt dCol (fun b' =>
      nib ((B[t]!)[b']!) (byteAt J[t]! a) == (if a == b' then 1 else 0))) &&
    allLt dCol (fun a => nib ((B[t]!)[a]!) t == 0) &&
    allLt mP (fun i => allLt dCol (fun a =>
      (sumLt r (fun s => KEntry P t i s * nib ((B[t]!)[a]!) s) % 7) == 0))

def checkAllU (r mP : ℕ) (P R : Array ℕ) (U : Array (Array ℕ)) : Bool :=
  allLt r fun t =>
    checkMatMulIdKron mP (fun i k => nib ((U[t]!)[i]!) k) (fun k j => KEntry P t k (byteAt R[t]! j))

def checkWQ (r dCol nQ : ℕ) (Q : Array ℕ) (B : Array (Array ℕ)) (sel WQ : Array ℕ) : Bool :=
  checkMatMulIdKron nQ (fun i k => nib WQ[i]! k) (fun q col => AQEntry Q B sel r dCol q col)

lemma diff_mod7_l (s t : ℕ) :
    (((s : ℤ) - (t : ℤ) : ℤ) : ZMod 7) = (((s % 7 + 7 - t % 7 : ℕ) : ℕ) : ZMod 7) := by
  have ht : t % 7 ≤ s % 7 + 7 := by omega
  have h7 : ((7 : ℕ) : ZMod 7) = 0 := by decide
  push_cast
  rw [Nat.cast_sub ht, Nat.cast_add, h7, add_zero]
  simp [ZMod.natCast_mod]

lemma diff_mod7_d' (s t : ℕ) (h1 : t / 7 < 7) :
    ((((s / 7 : ℕ) : ℤ) - ((t / 7 : ℕ) : ℤ) : ℤ) : ZMod 7) =
      (((s / 7 + 7 - t / 7 : ℕ) : ℕ) : ZMod 7) := by
  have ht : t / 7 ≤ s / 7 + 7 := by omega
  have h7 : ((7 : ℕ) : ZMod 7) = 0 := by decide
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_sub ht, Nat.cast_add, h7, add_zero]

lemma KEntry_lt (P : Array ℕ) (t i s : ℕ) : KEntry P t i s < 7 :=
  Nat.mod_lt _ (by decide)

lemma AQEntry_lt (Q : Array ℕ) (B : Array (Array ℕ)) (sel : Array ℕ) (r dCol q col : ℕ) :
    AQEntry Q B sel r dCol q col < 7 :=
  Nat.mod_lt _ (by decide)

def prodIdxEquiv (r dCol : ℕ) (hdPos : 0 < dCol) : Fin r × Fin dCol ≃ Fin (r * dCol) where
  toFun p := ⟨dCol * p.1.val + p.2.val, by
    have h1 : p.1.val + 1 ≤ r := p.1.isLt
    calc dCol * p.1.val + p.2.val < dCol * p.1.val + dCol := Nat.add_lt_add_left p.2.isLt _
      _ = dCol * (p.1.val + 1) := by ring
      _ ≤ dCol * r := Nat.mul_le_mul_left _ h1
      _ = r * dCol := mul_comm _ _⟩
  invFun c := (⟨c.val / dCol, (Nat.div_lt_iff_lt_mul hdPos).mpr c.isLt⟩, ⟨c.val % dCol, Nat.mod_lt _ hdPos⟩)
  left_inv p := by
    ext
    · dsimp; rw [Nat.mul_add_div hdPos, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv c := by
    ext
    dsimp; exact Nat.div_add_mod c.val dCol

theorem solve_format_of_cert
    (b n r rb rn mP dCol nQ : ℕ)
    (hb3 : 3 ≤ b) (hbn : b ≤ n) (hbr : b ≤ r) (hnr : n ≤ r)
    (hcount : r = 3 * b * n ⌈/⌉ (3 + b + n - 2))
    (hrb : rb = r - b) (hrn : rn = r - n)
    (hmP : mP = 2 * rb) (hmP_lt : mP * 36 < 65536)
    (hdCol : mP + dCol = r - 1) (hdPos : 0 < dCol) (hrpos : 0 < r) (hr49 : r ≤ 49)
    (hnQ : nQ = r * dCol) (hnQ_lt : nQ * 36 < 65536)
    (P Q J R : Array ℕ) (B : Array (Array ℕ)) (U : Array (Array ℕ))
    (sel WQ : Array ℕ)
    (hbnd : checkBounds r rb rn mP dCol nQ P Q J R B U sel WQ = true)
    (hgeom : checkGeomAndKB r mP dCol P J R B = true)
    (hU : checkAllU r mP P R U = true)
    (hWQ : checkWQ r dCol nQ Q B sel WQ = true) :
    Arxiv.«0805.3777».IsGenericRank [3, b, n] r := by
  subst hrb; subst hrn; subst hmP; subst hnQ
  dsimp only [checkBounds] at hbnd
  simp only [Bool.and_eq_true] at hbnd
  rcases hbnd with ⟨⟨⟨⟨⟨⟨⟨hP_lt, hQ_lt⟩, hJ_lt⟩, hR_lt⟩, hB_lt⟩, hU_lt⟩, hsel_lt⟩, hWQ_lt⟩
  simp only [allLt_iff, Bool.and_eq_true, decide_eq_true_eq] at hP_lt hQ_lt hJ_lt hR_lt hB_lt hU_lt hsel_lt hWQ_lt
  dsimp only [checkGeomAndKB] at hgeom
  rw [allLt_iff] at hgeom
  dsimp only [checkAllU] at hU
  rw [allLt_iff] at hU
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let lℤ : Fin r → ℤ := fun s => s.val
  let dℤ : Fin r → ℤ := fun s => (s.val / 7 : ℕ)
  let Pℤ : Fin (r - b) → Fin r → ℤ := fun u s => (nib P[u.val]! s.val : ℤ)
  let Qℤ : Fin (r - n) → Fin r → ℤ := fun v t => (nib Q[v.val]! t.val : ℤ)
  let lℂ : Fin r → ℂ := fun s => (lℤ s : ℂ)
  let dℂ : Fin r → ℂ := fun s => (dℤ s : ℂ)
  let Pℂ : Matrix (Fin (r - b)) (Fin r) ℂ := fun u s => (Pℤ u s : ℂ)
  let Qℂ : Matrix (Fin (r - n)) (Fin r) ℂ := fun v t => (Qℤ v t : ℂ)
  have l_inj : Function.Injective lℂ := by
    intro x y hxy
    have h1 : lℤ x = lℤ y := Int.cast_injective hxy
    exact Fin.ext (Int.ofNat.inj h1)
  let Cols := { p : Fin r × Fin r // p.1 ≠ p.2 }
  let Rows := (Fin (r - b) × Bool × Fin r) ⊕ Fin (r * dCol)
  have hcard : Fintype.card Rows = Fintype.card Cols := by
    let Diag := { p : Fin r × Fin r // p.1 = p.2 }
    let eDiag : Diag ≃ Fin r :=
      { toFun := fun p => p.1.1
        invFun := fun s => ⟨(s, s), rfl⟩
        left_inv := fun ⟨⟨a, b'⟩, hab⟩ => by simp at hab; subst hab; rfl
        right_inv := fun _ => rfl }
    have hdiag : Fintype.card Diag = r := (Fintype.card_congr eDiag).trans (Fintype.card_fin r)
    have hcols : Fintype.card Cols = r * r - r := by
      have hc := Fintype.card_subtype_compl (fun p : Fin r × Fin r => p.1 = p.2)
      simp only [Cols, Diag, hdiag, Fintype.card_prod, Fintype.card_fin] at hc ⊢
      exact hc
    have hrows : Fintype.card Rows = 2 * (r - b) * r + r * dCol := by
      simp [Rows, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    rw [hrows, hcols]
    have hm1 : r * r - r = r * (r - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [hm1, ← hdCol, mul_add]
    ring
  let eRC : Rows ≃ Cols := Fintype.equivOfCardEq hcard
  let Mℤ : Rows → Cols → ℤ := fun row p =>
    match row with
    | .inl (u, isD, t0) =>
      if p.1.2 = t0 then
        Pℤ u p.1.1 * (if isD then dℤ p.1.1 - dℤ p.1.2 else lℤ p.1.1 - lℤ p.1.2)
      else 0
    | .inr q =>
      let info := sel[q.val]!
      let v : ℕ := (info / 2) / r
      let s0 : ℕ := (info / 2) % r
      let isD : Bool := info % 2 == 1
      if p.1.1.val = s0 then
        (if isD then dℤ p.1.1 - dℤ p.1.2 else lℤ p.1.1 - lℤ p.1.2) *
          (nib Q[v]! p.1.2.val : ℤ)
      else 0
  let M7 : Matrix Rows Cols (ZMod 7) := fun row p => (Mℤ row p : ZMod 7)
  have hinj7 : ∀ x : Cols → ZMod 7, M7.mulVec x = 0 → x = 0 := by
    intro x hx
    let E : Fin r → Fin r → ZMod 7 := fun s t => if h : s ≠ t then x ⟨(s, t), h⟩ else 0
    have hPeq : ∀ (t : Fin r) (i : Fin (2 * (r - b))),
        ∑ s : Fin r, (KEntry P t.val i.val s.val : ZMod 7) * E s t = 0 := by
      intro t i
      have hu : i.val / 2 < r - b := Nat.div_lt_of_lt_mul (by omega)
      let u : Fin (r - b) := ⟨i.val / 2, hu⟩
      let isD : Bool := !(i.val % 2 == 0)
      have hrow := congrFun hx (.inl (u, isD, t))
      simp only [M7, Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      let g7 : Fin r → Fin r → ZMod 7 := fun s t' =>
        if t' = t then
          (Pℤ u s : ZMod 7) * (if isD then (dℤ s - dℤ t' : ZMod 7) else (lℤ s - lℤ t' : ZMod 7)) * E s t'
        else 0
      have hgdiag : ∀ s : Fin r, g7 s s = 0 := fun s => by simp [g7, E]
      have hm_eq : (∑ p : Cols, (Mℤ (.inl (u, isD, t)) p : ZMod 7) * x p) =
          ∑ s : Fin r, ∑ t' : Fin r, g7 s t' := by
        rw [← sum_cols_eq g7 hgdiag]
        apply Finset.sum_congr rfl; intro p _
        rcases p with ⟨⟨s, t'⟩, hne⟩
        by_cases hp : t' = t
        · subst hp
          simp only [Mℤ, g7, E, dif_pos hne, if_true]
          push_cast; ring
        · simp [Mℤ, g7, hp]
      rw [hm_eq, Finset.sum_comm] at hrow
      have hinner : ∀ t' : Fin r, (∑ s : Fin r, g7 s t') =
          if t' = t then ∑ s : Fin r, (KEntry P t.val i.val s.val : ZMod 7) * E s t else 0 := by
        intro t'
        by_cases ht' : t' = t
        · subst ht'; rw [if_pos rfl]
          apply Finset.sum_congr rfl; intro s _
          simp only [g7, if_true, Pℤ, KEntry, ZMod.natCast_mod, Nat.cast_mul, u, isD]
          by_cases hpar : i.val % 2 == 0
          · simp only [hpar, Bool.not_true, Bool.false_eq_true, if_false, if_true]
            have hd := diff_mod7_l s.val t'.val
            simp only [lℤ] at hd ⊢
            rw [ZMod.natCast_mod, ← hd]
            push_cast; ring
          · simp only [hpar, Bool.not_false, if_true, Bool.false_eq_true, if_false]
            have hd := diff_mod7_d' s.val t'.val (by omega)
            simp only [dℤ] at hd ⊢
            rw [ZMod.natCast_mod, ← hd]
            push_cast; ring
        · rw [if_neg ht']; apply Finset.sum_eq_zero; intro s _; simp [g7, ht']
      simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hrow
      exact hrow
    have hQeq : ∀ q : Fin (r * dCol),
        let info := sel[q.val]!
        let v := (info / 2) / r
        let s0 := (info / 2) % r
        let isD := info % 2 == 1
        ∑ t : Fin r,
          (nib Q[v]! t.val : ZMod 7) *
          ((if isD then (s0 / 7 + 7 - t.val / 7 : ℕ) else (s0 % 7 + 7 - t.val % 7 : ℕ) : ℕ) : ZMod 7) *
          E ⟨s0, (hsel_lt q.val q.isLt).2⟩ t = 0 := by
      intro q
      dsimp only
      have hs0 : (sel[q.val]! / 2) % r < r := (hsel_lt q.val q.isLt).2
      let s0Fin : Fin r := ⟨(sel[q.val]! / 2) % r, hs0⟩
      have hrow := congrFun hx (.inr q)
      simp only [M7, Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      let g7 : Fin r → Fin r → ZMod 7 := fun s t =>
        if s = s0Fin then
          ((if sel[q.val]! % 2 == 1 then (dℤ s - dℤ t : ZMod 7) else (lℤ s - lℤ t : ZMod 7)) *
            (nib Q[(sel[q.val]! / 2) / r]! t.val : ZMod 7)) * E s t
        else 0
      have hgdiag : ∀ s : Fin r, g7 s s = 0 := fun s => by simp [g7, E]
      have hm_eq : (∑ p : Cols, (Mℤ (.inr q) p : ZMod 7) * x p) =
          ∑ s : Fin r, ∑ t : Fin r, g7 s t := by
        rw [← sum_cols_eq g7 hgdiag]
        apply Finset.sum_congr rfl; intro p _
        rcases p with ⟨⟨s, t⟩, hne⟩
        by_cases hp : s.val = (sel[q.val]! / 2) % r
        · have hs : s = s0Fin := Fin.ext hp
          subst hs
          simp only [Mℤ, g7, E, dif_pos hne, if_true, hp]
          push_cast; ring
        · have hs : s ≠ s0Fin := fun h => hp (congrArg Fin.val h)
          simp [Mℤ, g7, hp, hs]
      rw [hm_eq] at hrow
      have houter : ∀ s : Fin r, (∑ t : Fin r, g7 s t) =
          if s = s0Fin then
            ∑ t : Fin r, (nib Q[(sel[q.val]! / 2) / r]! t.val : ZMod 7) *
              ((if sel[q.val]! % 2 == 1 then (s0Fin.val / 7 + 7 - t.val / 7 : ℕ)
                else (s0Fin.val % 7 + 7 - t.val % 7 : ℕ) : ℕ) : ZMod 7) * E s0Fin t
          else 0 := by
        intro s
        by_cases hs : s = s0Fin
        · subst hs; rw [if_pos rfl]
          apply Finset.sum_congr rfl; intro t _
          simp only [g7, if_true]
          by_cases hisd : sel[q.val]! % 2 == 1
          · simp only [hisd, if_true]
            have hd := diff_mod7_d' s0Fin.val t.val (by omega)
            simp only [dℤ] at hd ⊢
            rw [← hd]; push_cast; ring
          · simp only [hisd, Bool.false_eq_true, if_false]
            have hd := diff_mod7_l s0Fin.val t.val
            simp only [lℤ] at hd ⊢
            rw [← hd]; push_cast; ring
        · rw [if_neg hs]; apply Finset.sum_eq_zero; intro t _; simp [g7, hs]
      simp_rw [houter, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hrow
      exact hrow
    let c : Fin r → Fin dCol → ZMod 7 := fun t a =>
      E ⟨byteAt J[t.val]! a.val, hJ_lt t.val t.isLt a.val a.isLt⟩ t
    have hrepr : ∀ t s : Fin r,
        E s t = ∑ a : Fin dCol, (nib ((B[t.val]!)[a.val]!) s.val : ZMod 7) * c t a := by
      intro t
      have hg := hgeom t.val t.isLt
      simp only [Bool.and_eq_true, allLt_iff, existsLt_iff, beq_iff_eq, bne_iff_ne,
        Bool.or_eq_true] at hg
      rcases hg with ⟨⟨⟨⟨⟨⟨_, _⟩, hR_inj⟩, hcover⟩, hB_anchor⟩, hB_t⟩, hKB⟩
      let y : Fin r → ZMod 7 := fun s =>
        E s t - ∑ a : Fin dCol, (nib ((B[t.val]!)[a.val]!) s.val : ZMod 7) * c t a
      have hy_t : y t = 0 := by
        have hEt : E t t = 0 := dif_neg (not_not.mpr rfl)
        simp only [y, hEt, zero_sub, neg_eq_zero]
        apply Finset.sum_eq_zero; intro a _
        rw [hB_t a.val a.isLt, Nat.cast_zero, zero_mul]
      have hy_J : ∀ a : Fin dCol,
          y ⟨byteAt J[t.val]! a.val, hJ_lt t.val t.isLt a.val a.isLt⟩ = 0 := by
        intro a
        simp only [y, c]
        have hsum : (∑ b' : Fin dCol,
            (nib ((B[t.val]!)[b'.val]!) (byteAt J[t.val]! a.val) : ZMod 7) *
              E ⟨byteAt J[t.val]! b'.val, hJ_lt t.val t.isLt b'.val b'.isLt⟩ t) =
            E ⟨byteAt J[t.val]! a.val, hJ_lt t.val t.isLt a.val a.isLt⟩ t := by
          have hterm : ∀ b' : Fin dCol,
              (nib ((B[t.val]!)[b'.val]!) (byteAt J[t.val]! a.val) : ZMod 7) *
                E ⟨byteAt J[t.val]! b'.val, hJ_lt t.val t.isLt b'.val b'.isLt⟩ t =
              if b' = a then E ⟨byteAt J[t.val]! a.val, hJ_lt t.val t.isLt a.val a.isLt⟩ t else 0 := by
            intro b'
            rw [hB_anchor a.val a.isLt b'.val b'.isLt]
            by_cases hba : b' = a
            · subst hba; simp
            · have hab : a.val ≠ b'.val := fun h => hba (Fin.ext h.symm)
              simp [hab, hba]
          simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [hsum, sub_self]
      let R_fin : Fin (2 * (r - b)) → Fin r :=
        fun j => ⟨byteAt R[t.val]! j.val, hR_lt t.val t.isLt j.val j.isLt⟩
      have hR_fin_inj : Function.Injective R_fin := by
        intro j1 j2 hj12
        by_contra hne
        have hne_val : j1.val ≠ j2.val := fun h => hne (Fin.ext h)
        have h12 := (hR_inj j1.val j1.isLt j2.val j2.isLt).resolve_left hne_val
        exact h12 (congrArg Fin.val hj12)
      have hKy : ∀ i : Fin (2 * (r - b)),
          ∑ j : Fin (2 * (r - b)),
            (KEntry P t.val i.val (R_fin j).val : ZMod 7) * y (R_fin j) = 0 := by
        intro i
        have hfull : ∑ s : Fin r, (KEntry P t.val i.val s.val : ZMod 7) * y s = 0 := by
          simp only [y, mul_sub, Finset.sum_sub_distrib]
          rw [hPeq t i, zero_sub, neg_eq_zero]
          have hswap : (∑ s : Fin r, (KEntry P t.val i.val s.val : ZMod 7) *
              ∑ a : Fin dCol, (nib ((B[t.val]!)[a.val]!) s.val : ZMod 7) * c t a) =
              ∑ a : Fin dCol, (∑ s : Fin r,
                (KEntry P t.val i.val s.val : ZMod 7) * (nib ((B[t.val]!)[a.val]!) s.val : ZMod 7)) * c t a := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro s _
            ring
          rw [hswap]
          apply Finset.sum_eq_zero; intro a _
          have hzero := hKB i.val i.isLt a.val a.isLt
          rw [sumLt_eq] at hzero
          have hz7 := congrArg (fun z : ℕ => (z : ZMod 7)) hzero
          rw [ZMod.natCast_mod, Nat.cast_sum] at hz7
          simp only [Nat.cast_mul, Nat.cast_zero] at hz7
          rw [Fin.sum_univ_eq_sum_range (fun s => (KEntry P t.val i.val s : ZMod 7) *
              (nib ((B[t.val]!)[a.val]!) s : ZMod 7)), hz7, zero_mul]
        have hsub : ∑ s ∈ (Finset.univ : Finset (Fin (2 * (r - b)))).image R_fin,
            (KEntry P t.val i.val s.val : ZMod 7) * y s =
            ∑ s : Fin r, (KEntry P t.val i.val s.val : ZMod 7) * y s := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro s _ hs_not
          have hcov := hcover s.val s.isLt
          rcases hcov with (hst | ⟨a, ha, has⟩) | ⟨j, hj, hjs⟩
          · have : s = t := Fin.ext hst
            subst this; simp [hy_t]
          · have : s = ⟨byteAt J[t.val]! a, hJ_lt t.val t.isLt a ha⟩ := Fin.ext has.symm
            rw [this, hy_J ⟨a, ha⟩, mul_zero]
          · exfalso
            apply hs_not
            exact Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, Fin.ext hjs⟩
        rw [← hfull, ← hsub, Finset.sum_image]
        intro x _ y' _ hxy
        exact hR_fin_inj hxy
      have hUK := checkMatMulIdKron_sound hmP_lt
        (fun i k => nib ((U[t.val]!)[i]!) k)
        (fun k j => KEntry P t.val k (byteAt R[t.val]! j))
        (fun i hi k hk => hU_lt t.val t.isLt i hi k hk)
        (fun k _ j _ => KEntry_lt P t.val k (byteAt R[t.val]! j))
        (hU t.val t.isLt)
      let yR : Fin (2 * (r - b)) → ZMod 7 := fun j => y (R_fin j)
      have hKy_vec : (Matrix.of (fun k j : Fin (2 * (r - b)) =>
          (KEntry P t.val k.val (byteAt R[t.val]! j.val) : ZMod 7))).mulVec yR = 0 := by
        ext i
        simpa [Matrix.mulVec, dotProduct, R_fin, yR] using hKy i
      have hyR_zero : yR = 0 := by
        calc yR = (1 : Matrix (Fin (2 * (r - b))) (Fin (2 * (r - b))) (ZMod 7)).mulVec yR := by
              rw [Matrix.one_mulVec]
          _ = ((Matrix.of fun i k : Fin (2 * (r - b)) => (nib ((U[t.val]!)[i.val]!) k.val : ZMod 7)) *
              (Matrix.of fun k j : Fin (2 * (r - b)) => (KEntry P t.val k.val (byteAt R[t.val]! j.val) : ZMod 7))).mulVec yR := by
              rw [hUK]
          _ = _ := by rw [← Matrix.mulVec_mulVec, hKy_vec, Matrix.mulVec_zero]
      intro s
      have hy_s : y s = 0 := by
        rcases hcover s.val s.isLt with (hst | ⟨a, ha, has⟩) | ⟨j, hj, hjs⟩
        · have : s = t := Fin.ext hst
          subst this; exact hy_t
        · have : s = ⟨byteAt J[t.val]! a, hJ_lt t.val t.isLt a ha⟩ := Fin.ext has.symm
          rw [this]; exact hy_J ⟨a, ha⟩
        · have : s = R_fin ⟨j, hj⟩ := Fin.ext hjs.symm
          rw [this]; exact congrFun hyR_zero ⟨j, hj⟩
      exact sub_eq_zero.mp hy_s
    let eqv := prodIdxEquiv r dCol hdPos
    let cFlat : Fin (r * dCol) → ZMod 7 := fun col =>
      let p := eqv.symm col
      c p.1 p.2
    have hAQ_zero : (Matrix.of (fun q col : Fin (r * dCol) =>
        (AQEntry Q B sel r dCol q.val col.val : ZMod 7))).mulVec cFlat = 0 := by
      ext q
      have hq := hQeq q
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      have hsum_eq : (∑ col : Fin (r * dCol),
          (AQEntry Q B sel r dCol q.val col.val : ZMod 7) * cFlat col) =
          ∑ t : Fin r, (nib Q[(sel[q.val]! / 2) / r]! t.val : ZMod 7) *
            ((if sel[q.val]! % 2 == 1 then ((sel[q.val]! / 2) % r / 7 + 7 - t.val / 7 : ℕ)
              else ((sel[q.val]! / 2) % r % 7 + 7 - t.val % 7 : ℕ) : ℕ) : ZMod 7) *
            E ⟨(sel[q.val]! / 2) % r, (hsel_lt q.val q.isLt).2⟩ t := by
        rw [← Equiv.sum_comp eqv]
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro t _
        rw [hrepr t ⟨(sel[q.val]! / 2) % r, (hsel_lt q.val q.isLt).2⟩, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        have hcol_div : (eqv (t, a)).val / dCol = t.val := by
          change (dCol * t.val + a.val) / dCol = t.val
          rw [Nat.mul_add_div hdPos, Nat.div_eq_of_lt a.isLt, add_zero]
        have hcol_mod : (eqv (t, a)).val % dCol = a.val := by
          change (dCol * t.val + a.val) % dCol = a.val
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
        simp only [AQEntry, cFlat, Equiv.symm_apply_apply, hcol_div, hcol_mod]
        by_cases hisd : sel[q.val]! % 2 == 1
        · simp only [hisd, if_true, ZMod.natCast_mod, Nat.cast_mul]; ring
        · simp only [hisd, Bool.false_eq_true, if_false, ZMod.natCast_mod, Nat.cast_mul]; ring
      rw [hsum_eq, hq]
    have hWAQ := checkMatMulIdKron_sound hnQ_lt
      (fun i k => nib WQ[i]! k)
      (fun q col => AQEntry Q B sel r dCol q col)
      (fun i hi k hk => hWQ_lt i hi k hk)
      (fun q _ col _ => AQEntry_lt Q B sel r dCol q col)
      hWQ
    have hcFlat_zero : cFlat = 0 := by
      calc cFlat = (1 : Matrix (Fin (r * dCol)) (Fin (r * dCol)) (ZMod 7)).mulVec cFlat := by
            rw [Matrix.one_mulVec]
        _ = ((Matrix.of fun i k : Fin (r * dCol) => (nib WQ[i.val]! k.val : ZMod 7)) *
            (Matrix.of fun q col : Fin (r * dCol) => (AQEntry Q B sel r dCol q.val col.val : ZMod 7))).mulVec cFlat := by
            rw [hWAQ]
        _ = _ := by rw [← Matrix.mulVec_mulVec, hAQ_zero, Matrix.mulVec_zero]
    have hE_zero : ∀ s t : Fin r, E s t = 0 := by
      intro s t
      rw [hrepr t s]
      apply Finset.sum_eq_zero; intro a _
      have hc0 : c t a = 0 := by
        have := congrFun hcFlat_zero (eqv (t, a))
        simpa [cFlat] using this
      rw [hc0, mul_zero]
    funext ⟨⟨s, t⟩, hst⟩
    exact (dif_pos hst).symm.trans (hE_zero s t)
  let Sℤ : Matrix Cols Cols ℤ := fun p1 p2 => Mℤ (eRC.symm p1) p2
  let S7 : Matrix Cols Cols (ZMod 7) := Sℤ.map Int.cast
  have hS7_inj : ∀ v : Cols → ZMod 7, S7.mulVec v = 0 → v = 0 := by
    intro v hv
    apply hinj7 v
    ext row
    have h := congrFun hv (eRC row)
    dsimp only [S7, Sℤ, M7, Matrix.map, Matrix.mulVec, dotProduct, Pi.zero_apply] at h ⊢
    simpa [Equiv.symm_apply_apply] using h
  have hS7_det : S7.det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_ne (hS7_inj v hv_zero)
  have hSℤ_det : Sℤ.det ≠ 0 := by
    intro hdet
    apply hS7_det
    change (Sℤ.map (Int.cast : ℤ → ZMod 7)).det = 0
    rw [← Int.cast_det, hdet, Int.cast_zero]
  let Sℂ : Matrix Cols Cols ℂ := Sℤ.map Int.cast
  have hSℂ_det : Sℂ.det ≠ 0 := by
    change (Sℤ.map (Int.cast : ℤ → ℂ)).det ≠ 0
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.mpr hSℤ_det
  have hexact : ∀ E : Fin r → Fin r → ℂ,
      (∀ u t, ∑ s, Pℂ u s * ((lℂ s - lℂ t) * E s t) = 0) →
      (∀ u t, ∑ s, Pℂ u s * ((dℂ s - dℂ t) * E s t) = 0) →
      (∀ v s, ∑ t, ((lℂ s - lℂ t) * E s t) * Qℂ v t = 0) →
      (∀ v s, ∑ t, ((dℂ s - dℂ t) * E s t) * Qℂ v t = 0) →
      ∀ s t, s ≠ t → E s t = 0 := by
    intro E h1 h2 h3 h4 s t hst
    let vℂ : Cols → ℂ := fun p => E p.1.1 p.1.2
    let Mℂ : Matrix Rows Cols ℂ := fun row p => (Mℤ row p : ℂ)
    have hMv : Mℂ.mulVec vℂ = 0 := by
      ext row
      simp only [Mℂ, Matrix.mulVec, dotProduct, Pi.zero_apply]
      rcases row with ⟨u, isD, t0⟩ | q
      · let gℂ : Fin r → Fin r → ℂ := fun s' t' =>
          if t' = t0 then (Pℂ u s' * (if isD then dℂ s' - dℂ t' else lℂ s' - lℂ t')) * E s' t' else 0
        have hgdiag : ∀ s' : Fin r, gℂ s' s' = 0 := fun s' => by simp [gℂ]
        have hm_eq : (∑ p : Cols, (Mℤ (.inl (u, isD, t0)) p : ℂ) * vℂ p) =
            ∑ s' : Fin r, ∑ t' : Fin r, gℂ s' t' := by
          rw [← sum_cols_eq gℂ hgdiag]
          apply Finset.sum_congr rfl; intro p _
          rcases p with ⟨⟨s', t'⟩, _⟩
          by_cases hp : t' = t0
          · subst hp
            simp only [Mℤ, gℂ, vℂ, if_true]
            simp only [Pℂ, dℂ, lℂ]
            push_cast; ring
          · simp [Mℤ, gℂ, hp]
        rw [hm_eq, Finset.sum_comm]
        have hinner : ∀ t' : Fin r, (∑ s' : Fin r, gℂ s' t') =
            if t' = t0 then ∑ s' : Fin r, Pℂ u s' * ((if isD then dℂ s' - dℂ t' else lℂ s' - lℂ t') * E s' t') else 0 := by
          intro t'
          by_cases ht' : t' = t0
          · subst ht'; rw [if_pos rfl]
            apply Finset.sum_congr rfl; intro s' _
            simp [gℂ, mul_assoc]
          · rw [if_neg ht']; apply Finset.sum_eq_zero; intro s' _; simp [gℂ, ht']
        rw [Finset.sum_congr rfl (fun t' _ => hinner t'), Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
        cases isD
        · simpa using h1 u t0
        · simpa using h2 u t0
      · have hs0 : (sel[q.val]! / 2) % r < r := (hsel_lt q.val q.isLt).2
        have hv0 : (sel[q.val]! / 2) / r < r - n := (hsel_lt q.val q.isLt).1
        let s0Fin : Fin r := ⟨(sel[q.val]! / 2) % r, hs0⟩
        let vFin : Fin (r - n) := ⟨(sel[q.val]! / 2) / r, hv0⟩
        let gℂ : Fin r → Fin r → ℂ := fun s' t' =>
          if s' = s0Fin then ((if sel[q.val]! % 2 == 1 then dℂ s' - dℂ t' else lℂ s' - lℂ t') * E s' t') * Qℂ vFin t' else 0
        have hgdiag : ∀ s' : Fin r, gℂ s' s' = 0 := fun s' => by simp [gℂ]
        have hm_eq : (∑ p : Cols, (Mℤ (.inr q) p : ℂ) * vℂ p) =
            ∑ s' : Fin r, ∑ t' : Fin r, gℂ s' t' := by
          rw [← sum_cols_eq gℂ hgdiag]
          apply Finset.sum_congr rfl; intro p _
          rcases p with ⟨⟨s', t'⟩, _⟩
          by_cases hp : s'.val = (sel[q.val]! / 2) % r
          · have hs' : s' = s0Fin := Fin.ext hp
            subst hs'
            simp only [Mℤ, gℂ, vℂ, if_true, hp]
            simp only [Qℂ, Qℤ, dℂ, lℂ, vFin, s0Fin]
            push_cast; ring
          · have hs' : s' ≠ s0Fin := fun h => hp (congrArg Fin.val h)
            simp [Mℤ, gℂ, hp, hs']
        rw [hm_eq]
        have houter : ∀ s' : Fin r, (∑ t' : Fin r, gℂ s' t') =
            if s' = s0Fin then
              ∑ t' : Fin r, ((if sel[q.val]! % 2 == 1 then dℂ s' - dℂ t' else lℂ s' - lℂ t') * E s' t') * Qℂ vFin t'
            else 0 := by
          intro s'
          by_cases hs : s' = s0Fin
          · subst hs; rw [if_pos rfl]
            apply Finset.sum_congr rfl; intro t' _
            simp [gℂ]
          · rw [if_neg hs]; apply Finset.sum_eq_zero; intro t' _; simp [gℂ, hs]
        rw [Finset.sum_congr rfl (fun s' _ => houter s'), Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
        by_cases hisd : sel[q.val]! % 2 == 1
        · simp only [hisd, if_true]; exact h4 vFin s0Fin
        · simp only [hisd, Bool.false_eq_true, if_false]; exact h3 vFin s0Fin
    have hSv : Sℂ.mulVec vℂ = 0 := by
      ext col
      have h := congrFun hMv (eRC.symm col)
      dsimp only [Sℂ, Sℤ, Mℂ, Matrix.map, Matrix.mulVec, dotProduct, Pi.zero_apply] at h ⊢
      exact h
    have hv0 : vℂ = 0 := by
      by_contra hne
      exact hSℂ_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨vℂ, hne, hSv⟩)
    simpa [vℂ] using congrFun hv0 ⟨(s, t), hst⟩
  obtain ⟨Y, Z, f, hT⟩ :=
    CriticalThreeQuotient.rectangular_tangent_of_kernel_commutators
      hbr hnr (Function.Embedding.refl (Fin r)) lℂ dℂ l_inj Pℂ Qℂ hexact
  refine CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) hb3 hbn hcount ?_
  refine ⟨fun s => ![1, lℂ s, dℂ s], Y, Z, fun T => ?_⟩
  obtain ⟨u, v, w, w', hEq⟩ := hT T
  refine ⟨u, v, w, fun i j k => ?_⟩
  have hzero : ∑ t : Fin (r - r), ![1, lℂ (f t), dℂ (f t)] i * (Y (f t) j * w' t k) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    exact absurd x.isLt (by omega)
  simpa [hzero] using hEq i j k

end ExactPairCore

namespace Seed14_18_23

private def P : Array ℕ := #[
  0x41320663355365346242011,
  0x25531403304041411434236,
  0x5565363456130035501613,
  0x56441301122405645121606,
  0x2342562013615520612416,
  0x23354230442646664564534,
  0x35154642646111514512201,
  0x36433622054252222531346,
  0x52430460303321563654544
]

private def Q : Array ℕ := #[
  0x6130145665031516516423,
  0x40033233434136064353103,
  0x26655222150560066542332,
  0x65251006536003614023135,
  0x13450220135012462332136
]

private def J : Array ℕ := #[
  0x16151413,
  0x16151413,
  0x16151413,
  0x16151413,
  0x16151412,
  0x16151413,
  0x16151413,
  0x16151413,
  0x16151413,
  0x16151412,
  0x16151413,
  0x16151413,
  0x16151413,
  0x16151413,
  0x16151413,
  0x16151413,
  0x16151413,
  0x16151413,
  0x16151311,
  0x16141210,
  0x1615130f,
  0x16141312,
  0x1514120f
]

private def R : Array ℕ := #[
  0x1211100f0e0d0c0b0a090807060504030201,
  0x1211100f0e0d0c0b0a090807060504030200,
  0x1211100f0e0d0c0b0a090807060504030100,
  0x1211100f0e0d0c0b0a090807060504020100,
  0x1311100f0e0d0c0b0a090807060503020100,
  0x1211100f0e0d0c0b0a090807060403020100,
  0x1211100f0e0d0c0b0a090807050403020100,
  0x1211100f0e0d0c0b0a090806050403020100,
  0x1211100f0e0d0c0b0a090706050403020100,
  0x1311100f0e0d0c0b0a080706050403020100,
  0x1211100f0e0d0c0b09080706050403020100,
  0x1211100f0e0d0c0a09080706050403020100,
  0x1211100f0e0d0b0a09080706050403020100,
  0x1211100f0e0c0b0a09080706050403020100,
  0x1211100f0d0c0b0a09080706050403020100,
  0x1211100e0d0c0b0a09080706050403020100,
  0x12110f0e0d0c0b0a09080706050403020100,
  0x12100f0e0d0c0b0a09080706050403020100,
  0x14100f0e0d0c0b0a09080706050403020100,
  0x15110f0e0d0c0b0a09080706050403020100,
  0x1211100e0d0c0b0a09080706050403020100,
  0x11100f0e0d0c0b0a09080706050403020100,
  0x1311100e0d0c0b0a09080706050403020100
]

private def B : Array (Array ℕ) := #[
  #[0x11566352051535031430, 0x102126634461246106350, 0x1003451450235304664330, 0x10006404031520300160060],
  #[0x10230622200551031301, 0x104333226455304106602, 0x1003632060660320262605, 0x10000246245301513203203],
  #[0x12244026351032614042, 0x102600561304434143014, 0x1001012433060151354033, 0x10006461442433022665012],
  #[0x12444214264612060232, 0x102626446555365340356, 0x1003045415322263400402, 0x10001624612601011440552],
  #[0x1504451126426205044, 0x120634600623120504524, 0x1010464552322143006015, 0x10050662126333122505531],
  #[0x15236114213654045245, 0x103542134423234005132, 0x1003664234235530054551, 0x10006604226433253031112],
  #[0x12344155626320566120, 0x106402626442350625435, 0x1004042354354560365112, 0x10005545054565150361453],
  #[0x16501352415000205402, 0x102101553351202415234, 0x1002300540165402160356, 0x10003231003366104323231],
  #[0x14235200644036510121, 0x100035654244031014162, 0x1003000561262010131544, 0x10004531624220002332353],
  #[0x1252203040026521523, 0x140123610430544052344, 0x1050114030540106544553, 0x10010350316210210023131],
  #[0x13362110100143163035, 0x105462500300340326511, 0x1002152045401653640614, 0x10003413665602165154214],
  #[0x12501545052641245552, 0x104653614045006245102, 0x1002325112001551323512, 0x10000365062054665626535],
  #[0x16335200334242522504, 0x104444610400133103515, 0x1004600000343165166241, 0x10006104050244523020634],
  #[0x12526103352200401015, 0x104435100513000025430, 0x1005300001055063130436, 0x10002204300264114022150],
  #[0x10402004640434154501, 0x104225014324061236614, 0x1002126056514115626024, 0x10002441010240204104643],
  #[0x16430414323140161520, 0x106410010536341144154, 0x1002230566425463055142, 0x10005640060423506403226],
  #[0x12202423565351223236, 0x105606431614136436635, 0x1001503520241360100132, 0x10005106623621454122102],
  #[0x13026631421452050044, 0x103023011160431035211, 0x1003020236630453526562, 0x10002012033605521621364],
  #[0x100516652540105321, 0x10021554450430366631, 0x1200025640205264056154, 0x10600035050511300206014],
  #[0x10604323102631015, 0x1005364321362265022, 0x100302222406516563624, 0x10000502456650400661501],
  #[0x1160045613564041, 0x14030454123036453154, 0x1004240342204500506533, 0x10005260531002351311025],
  #[0x1130065236032552430, 0x10145061020163262531, 0x100440145423610324115, 0x10000523260656440001066],
  #[0x1422255455441033, 0x1050203424016255202, 0x120440456043206101113, 0x1000240564363643033441]
]

private def U : Array (Array ℕ) := #[
  #[0x325266121050366500, 0x452325306324605402, 0x303214230552025225, 0x531614525253312426, 0x415310016566466440, 0x222356530333601445, 0x124441643535142426, 0x564426203206643234, 0x630611044326003102, 0x313235666162103503, 0x422624412041122236, 0x655105005425610441, 0x150152223563303231, 0x215053560142301323, 0x223535026420256066, 0x242220432401601035, 0x441646644130533325, 0x12503501541532023],
  #[0x422636664043615254, 0x145106440435055504, 0x402055366415522052, 0x323260361201543043, 0x205005063325311542, 0x330611050050613250, 0x54513544651561451, 0x220021311431413245, 0x236406451245663165, 0x415652545324323524, 0x600026123625533224, 0x44002221112220463, 0x150054230162655203, 0x514443211360543351, 0x140654215603622036, 0x541414104524000000, 0x613123636545616356, 0x152235621323040005],
  #[0x360334024435646163, 0x166630555511541503, 0x361035010212333512, 0x460130423311230615, 0x506162322002004131, 0x336364350610512321, 0x321610464623230426, 0x351154311346460026, 0x122205030543452462, 0x636354610421045623, 0x513530410331200122, 0x236261221635251025, 0x545243111303012225, 0x165431441106466600, 0x531223525016161204, 0x205150166055114363, 0x255610032111026432, 0x661516533003562004],
  #[0x252360041634460154, 0x535654333110503555, 0x534135233142665150, 0x362306122300136001, 0x26602202065060054, 0x666016444160105226, 0x356555043602665652, 0x403110660315541344, 0x551056420502305620, 0x541022530433206230, 0x135016043361002644, 0x403250156643413661, 0x360645421324235244, 0x346614441156535154, 0x465516032033266034, 0x23430016000622515, 0x654112613165045532, 0x200045104066503516],
  #[0x266162634015264451, 0x4241662221063532, 0x614354245100026466, 0x33612324251015553, 0x654532242036565206, 0x246520401544324056, 0x453250640602164513, 0x433103143301306466, 0x40224454560360200, 0x163316546450222300, 0x616135431341050522, 0x465004514605301444, 0x663046324356234421, 0x130334305111025145, 0x132562150023136505, 0x413352442026110230, 0x402411626103465143, 0x5232001024405461],
  #[0x225362150254102226, 0x325063142655223514, 0x65414253155014314, 0x361345164254011113, 0x345032305324156426, 0x114000242323320516, 0x226241011656421520, 0x653356125346305423, 0x64222466530510134, 0x122313522440552516, 0x460560366343514406, 0x133665542635004126, 0x4031132320025452, 0x266243121110530506, 0x535505523064310204, 0x64245511030204653, 0x2103341121355451, 0x451531251011320364],
  #[0x225332546246020344, 0x350610226642662400, 0x601204560643152450, 0x206351240225156322, 0x610563451521306025, 0x421146003424152566, 0x531463514400326266, 0x252530324040661630, 0x605423236544625140, 0x300611212426336560, 0x613516245455361341, 0x31320240030653540, 0x144525461143063052, 0x240231220640613112, 0x435222200323213, 0x255514505136363166, 0x15043564102202363, 0x356660343536435525],
  #[0x50522142102432663, 0x405343411146430245, 0x452542463265034300, 0x210402034604656051, 0x625420353514065543, 0x502626234603160615, 0x611250442566435261, 0x626131420122466615, 0x162440642210203155, 0x206656036413321161, 0x210511221534663405, 0x622303565322456413, 0x633031354164241246, 0x161631463600050426, 0x403131344124614162, 0x406656133623263645, 0x346100313225551612, 0x330152063355240160],
  #[0x130450223460353034, 0x330515101022223305, 0x600242005523524032, 0x665602422031643346, 0x545520665611663265, 0x15254461452062632, 0x153115052221165111, 0x121336252616150542, 0x550043541133124105, 0x124340532523555460, 0x163050332504135666, 0x155463426662452046, 0x515014665220364463, 0x64524542446102025, 0x260503110345012145, 0x612214360402165662, 0x41535006456415465, 0x560610532546263516],
  #[0x515024046554643111, 0x553510246464522400, 0x602661014255102434, 0x254660505604662262, 0x165636654514140061, 0x423436154325021465, 0x30050066201466031, 0x240266013435052450, 0x165053006065024422, 0x222532426210260645, 0x624462114266322110, 0x120066400536563524, 0x306540544624146405, 0x433222662064411013, 0x400466013432352402, 0x636115516325620155, 0x364601561610151446, 0x234564122010102520],
  #[0x310311521151402051, 0x16230660342340236, 0x652562606233524201, 0x551125311162116632, 0x201222636404545553, 0x44554544335520535, 0x536620403130505425, 0x342625160116260456, 0x245014043431333352, 0x243054366616156633, 0x106016451324644416, 0x555303025415555312, 0x14065352615531305, 0x451256240641340404, 0x231203034462254242, 0x641514443355623565, 0x335243415016361126, 0x314146166444430245],
  #[0x644560506256425260, 0x522160456253533333, 0x330606326503323323, 0x54455225011623412, 0x362114504611506304, 0x623343201164304, 0x142323350030006426, 0x204460224522443254, 0x41011415430532313, 0x61040314602424325, 0x266244232460261641, 0x622561260614302322, 0x31000214342160321, 0x405135343054614366, 0x205134235526610403, 0x604653242221260334, 0x466162556265500555, 0x550433206335422633],
  #[0x613114206443620623, 0x136364336330460203, 0x300451122440441150, 0x340533104163225306, 0x554316116542414624, 0x625403501622263511, 0x202266025634422135, 0x133415251311400601, 0x216013415656326231, 0x133050365522452061, 0x520663115454202241, 0x526025203164520022, 0x320055612623313366, 0x423333042246554046, 0x350354000105511266, 0x522433400642366541, 0x142331300300400324, 0x334555364661016046],
  #[0x213654306215232353, 0x410422410541050304, 0x645352155641644516, 0x134233344541526225, 0x441413044450015564, 0x506343311520400016, 0x566530441544335456, 0x441645644016410622, 0x426065030124215436, 0x253050520065661011, 0x141160445640261166, 0x450011003214242456, 0x146646534653243054, 0x236445231255100224, 0x406414260200304061, 0x403303210540503046, 0x655401230464411135, 0x40221536525020536],
  #[0x14404005443225013, 0x502504515224463420, 0x462106335006106431, 0x233442223541642423, 0x23412545233640006, 0x621130342113032321, 0x532120516631361634, 0x360441114546402664, 0x224362323545604266, 0x506651364566515340, 0x64335366260162402, 0x121503134331152660, 0x122020144320630514, 0x314105103516411521, 0x366063222350122600, 0x211606315550125406, 0x623615443012633604, 0x315022005151252141],
  #[0x32043415224421131, 0x531004152625126046, 0x120452051363554360, 0x52312225521560444, 0x265156033400262035, 0x110225644651036055, 0x60231626325524313, 0x155643425051264115, 0x64664455623246236, 0x152501363425150334, 0x12630063031440064, 0x562613043316600556, 0x3200235504350623, 0x665420325260015645, 0x34521215552316211, 0x264114613125534413, 0x104403605043356461, 0x451145422315432453],
  #[0x603206044011262020, 0x11514063051423424, 0x1502503436131400, 0x421102130351334435, 0x351350142654512325, 0x226520346542152212, 0x512350240023010241, 0x203355123102514351, 0x363310265603442201, 0x36040613105232202, 0x136000245225401361, 0x604643653120034336, 0x461042543103222346, 0x322252545425236536, 0x516043004161346000, 0x344316032651266326, 0x522650514024625613, 0x633200463361555515],
  #[0x160651326151151543, 0x162035624663515116, 0x451424531516332646, 0x63042043206341201, 0x42003250464665306, 0x430325552006265624, 0x141214162055413035, 0x544642505615143046, 0x416364230514560345, 0x664342361543316456, 0x163542524251410121, 0x440011433266642353, 0x560130024003146125, 0x242645111515304665, 0x602650335465436530, 0x55550255564233655, 0x532341402611451524, 0x125450533645326640],
  #[0x513602340214130545, 0x62020243263051316, 0x362445116200454004, 0x64535543412266045, 0x664502453264034521, 0x262101422002606666, 0x52151352513110243, 0x545110455341344126, 0x46401636263352553, 0x650315041325531366, 0x315225445625256523, 0x215313250305352333, 0x42033340124144551, 0x4056250426365321, 0x451442040535655126, 0x261235100014263045, 0x564166403310513566, 0x131452656205235202],
  #[0x503142022422216330, 0x336640436336041316, 0x452424543612414013, 0x345103336230254550, 0x25553126505010005, 0x623436666120253645, 0x446015056415355115, 0x311536446566255150, 0x332101110204432413, 0x136560344065162515, 0x565464216144400633, 0x656260246415425034, 0x544154235326333254, 0x340563524434105146, 0x421523132363042506, 0x366532106561136544, 0x56620025105453550, 0x434000615410424631],
  #[0x166223610555056113, 0x260361442351044052, 0x340643256303124102, 0x65336425222542353, 0x63603635312103613, 0x616645333420154103, 0x15213656045622330, 0x326425145311145263, 0x303323055060153450, 0x665510124034446206, 0x561000250531425122, 0x66003655612444424, 0x244145531652653332, 0x102620463001456214, 0x423266356644562231, 0x300561626644531556, 0x435162626336440506, 0x166536354000340154],
  #[0x451250432230012612, 0x66550011635325413, 0x130143236544224066, 0x143110340663404253, 0x151530540262310461, 0x161101251555103025, 0x144144341036365655, 0x65264542415661506, 0x323540144643655466, 0x33431035652652114, 0x632360334213241025, 0x332622343403406316, 0x232610023542022024, 0x401165554411641633, 0x416031146440540464, 0x254222206560456462, 0x101665160315544252, 0x144334621552432142],
  #[0x334441141140130224, 0x466626546445011116, 0x151223454053254543, 0x340644150560454340, 0x545211636240560314, 0x665402343062123241, 0x351560613245201105, 0x4244501210655335, 0x631654211641650013, 0x203222032613620002, 0x235012263065031520, 0x363412461010014602, 0x662036126265126033, 0x430023110132153066, 0x600453525453216365, 0x60146002200421653, 0x146312450631145303, 0x125004244455022224]
]

private def sel : Array ℕ := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 157, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199]

private def WQ : Array ℕ := #[
  0x24113040623532302643644405625351240540012350420661621310164661105101526606441660535150112032,
  0x30264135603463223503422355660050226546025421046635405001625063344156560042612233444464551331,
  0x12504026441312231660455411200414364154431165363563041164110455036326142106525232133501500503,
  0x35640130413032325145656163421235404221216243241344503116341353421460635362036604626063016051,
  0x55354502053134351303611554666023103121150034341355355455331066433152100545636315054163602524,
  0x20253615245200211360200151554522456003511546604116663603501251055103551602160233355615401464,
  0x33222666525314013136406214224225564162450103432122354364231641554345361623566533400616011240,
  0x55611355402040552413235400562553245003213241016033554510453342312341555643333656426405660363,
  0x44312622216516546101535006155055523614126634551152432062506362262626051323031410244655340160,
  0x50344645554036130111016311351222025065432615623166651462643262046466020056410210245446424431,
  0x15551612010003206205524150533256406256151251616205610155514563322416513432451264334005130316,
  0x35066404365356551123450424032525363164120161063154600020244060413026162240564414020255665023,
  0x61400665216400455242124365630611503161506465143334120355246511246455123456321346410232001011,
  0x12025032362364140130415634031036335632253521662565254351163033163105544654152643213366352206,
  0x14514606223262066230000461356250042541114512130043611021633316244522455540631523515666314506,
  0x35320656310052460415034046326501100525250231365215563524612544514244002506651553213222606446,
  0x51426224355636126663564515066344215045466305034052311422656256604623522031660423355114021632,
  0x3262236132420565346030231244054026253665616404015052026343623233000063232012361364361156132,
  0x20133532414053355012201221410236412201314015111525416445210501254223411153112010645622414142,
  0x2243661226324461231404622223334211242543441432131541360143404354550462462601443540525152302,
  0x11621642350033635444130623224431213110232106354432151460262325555243336200304361506200422305,
  0x63560124155126515341143432056201551103306534430413106536042000455050106246046220553636611546,
  0x31063310312441333523061265046651342344220333606362512354633156344342340360464540440430060545,
  0x3132405632435240612353321003524546563451213126264313351422150515160221223412033001002200351,
  0x16461201530115611002065515321562533254054550400436306432326224404251543063604341516424531240,
  0x33321025065433163321041636032432232460440512504202263522531002142005640225100454541205100463,
  0x24603160645536260612534353054105042252116036214102536511163641623021645600303650326605436621,
  0x62224253661164416034514512625131050531111221065300545204554035123204512600434150641130435553,
  0x45144004345313423325033431334641622534154265624562110555144353145100006620620603464522523566,
  0x30165001406455535655622503360523650163120211535353265020546101304336445362334654140164624163,
  0x60525445022535046302611313425231506326322443666513342311010604162225341312341313046260165603,
  0x46040365356540066013405500456012045135430316011132363226644155125202146116221535322452112010,
  0x53056650343256263602361565232235465231661645212021254104051436162126642121360606012324133241,
  0x25104645242551356242323333133522465641214612051210134410542444426420516022220206561216615203,
  0x12321344150643402443261235611005062441624453530366565313164155316353260000134011642061352411,
  0x33453134652132240050030344401414123325455145506651165324235201035111536651252312060131001254,
  0x24142216244014542023400243351655540150351344325651505612112104416255426533350435464423026606,
  0x63416421250145312605146614206461163343650146513120343524141043210513412364245254325115626262,
  0x63544644333341406564315326052014262613165512355664131613661056632624211564621226043135423202,
  0x41103224010135663602412426620601301215331505424526634630223235613521340412665020024316646311,
  0x3332155664636605363431204365541042541046542015644404316613404366121506134201614222241305515,
  0x15444110112664031032410655260115240313211250265051641106344015336013625204166301162266304161,
  0x510122661055665241260303060254460002454604106624065261106005142536106102201025243541441545,
  0x33000652044504216324045315433425106002540225520511123540223001202231153123663141016633224034,
  0x33266432355420052603210331526265513161426530604325241054420636212160422063464615226411151106,
  0x43122564135115132242106515531414011336430010141604013212422362065324400662113344426315251334,
  0x60351640556135362335360200035231462624423645202564154362052456336524154323345465141315001442,
  0x41012516116052453642452453125266422323036120304306100425301256111035152366232366532226013301,
  0x50466236350161252435350633355640554201465333406462121443115314332543003622110133614464143040,
  0x20105632226312554001135562345016224443554136634611022364434146021326120401460040602635133302,
  0x32225124055216466613133362622452155512602662456201654010146126255015535606546423362315531115,
  0x34136231101606241605304563464524324522536365601121645112313314640033640362031666612435455614,
  0x3313106654100502253541401102123005244023630033520511221342132421340353566331143656655044260,
  0x20324623316526130136036463553505433165142013323662441630143662130554061162053121564262411351,
  0x42142322311155646203251326434564436011060015106263401521346066066335602321653215166222650340,
  0x43344353111125302533533314640652010645261126214046323051456332431444410646304655244126121153,
  0x40453220323534334643500021441205226242045351534500640022302325331024452666332323642334063330,
  0x30644356155320661242402356153142345641212506006035342512325100064200152053316043201510433056,
  0x32440366452554101365236211364040115013125013153425215316410423603616412126011214520563505260,
  0x40416310025052200010210025511654456466563440131063614403463626352246233462116631241244062302,
  0x21446164544263621252601050365565355614260403450514553661251515331150362105145331462266364541,
  0x2565311463054333613020300261133302015636333262136045211032513405621232356545605460433565660,
  0x30051104610013254164265622046410156605552552313636125603501663201313000523231265664331413243,
  0x34206054311652366505624431652163405026224555032553456003223661646454536636512620045300330441,
  0x14526323226154150005205463150641640215504221146563553663003526433322355424335213134164605641,
  0x40443314455554521021251224311440012365263434354640215511332233423213556205215363363260660062,
  0x15516444051600103304511304455455566035045645616456454526142313146346425504615501552122501041,
  0x15464256214156515414022461024613430042221514626010551116606433514604322034112345623651266324,
  0x45320540430004243621521630325364124061464614313233653655614125245451333323325356333405065322,
  0x46633052356543256003051564222502455556426552462035540252610163624351000301511023143323566534,
  0x61301335255145522506131442112525621250403264065210561332353415032250253443524430043203051635,
  0x63620055364340041633314100240404402160026545444545643462644300253603423323015104113231022344,
  0x33434512635544020623644164303666531644034203565202625634400623635400252521522333414125126104,
  0x42332545105311042036630322611345314310552405054001115564412235610555566106022123016405545520,
  0x53231314201001023134634406004300040262360552353245004441305553424044123105012515052062345165,
  0x216112265633065055652324622106456254261452446100022010225300513552036256341602243360650522,
  0x32312634521040023453001015421040650363532150242151011411446034643622036042332564602402503115,
  0x40560646662552035533350610660234563212612300110241030006130502506310463346533056100662350521,
  0x50603162231011446446212342426602305523663142456345542141160054153040502412605066622120310404,
  0x44643264535412343246263310321564141022434516521401132135412255506001123163254100426543334665,
  0x146115450452226620412615053132545613014623313362211251113566600456235143431500341205334343,
  0x1134643001160110215465261016226463143252026521030044216516535634251614205556050366261253350,
  0x26626362225531425202041324466633650116214611024010213100131160452240160654121641603025613046,
  0x46143022002510341400212252301643616230333413250603005340103534532636660234655404561160253413,
  0x65030331516334324526614502033360324134612064442346606625313535641626551146634140240104155115,
  0x63401006034323100640551204552231225340433506221343356523331202100431454230335343254223114052,
  0x61362146315454234646446233204464541514406441612023430615414044011646436006405206006351412560,
  0x65502563620210352505442616405014260524166503636042436464332443201501430235053216663625552361,
  0x52235250230553006350656151226646551206445430514333405652545211354146442665430501605452262616,
  0x10150044143510336132612643360004463445234011354033104022151633103561123464066355660035126302,
  0x22255525130000316334231014123304125104464012053304103062566235306243611562616016063214563261,
  0x4634423553310624652053624152453260441213235430642650003304023434453431512561416146103546246
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem hbnd : ExactPairCore.checkBounds 23 9 5 18 4 92 P Q J R B U sel WQ = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem hgeom : ExactPairCore.checkGeomAndKB 23 18 4 P J R B = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem hU : ExactPairCore.checkAllU 23 18 P R U = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem hWQ : ExactPairCore.checkWQ 23 4 92 Q B sel WQ = true := by decide +kernel

theorem rank : Arxiv.«0805.3777».IsGenericRank [3, 14, 18] 23 :=
  ExactPairCore.solve_format_of_cert 14 18 23 9 5 18 4 92
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl (by decide) rfl (by decide) (by decide) (by decide) rfl (by decide)
    P Q J R B U sel WQ hbnd hgeom hU hWQ

end Seed14_18_23

namespace Seed24_37_43

private def P : Array ℕ := #[
  0x2454510643020002454202465346440340242122545,
  0x5406154206324021320404123566402120244164013,
  0x6035300365422555455206226064163054516456463,
  0x1414364434610133644356002240410466005620363,
  0x2231504656501443612443030165461016426225603,
  0x2355533435211400134243245105023004066216311,
  0x4644400544326326554526240021302255263335550,
  0x6341556266364211505426161336433534600346225,
  0x5306346633210400236314633200455543435153465,
  0x4325221454506232004261445231131001522532116,
  0x1164543204355342524531326342321151116216453,
  0x4362265522233411544461005613122153166503320,
  0x6323216663324030052162340301002325653454625,
  0x1322253412034115501650100660656335410352303,
  0x4121326060250133310653530540361333451136266,
  0x5312604140333342162263662226633060626163610,
  0x2451514262325415301052260333163334301266532,
  0x2364451335646026160261516020013342131555124,
  0x4104255235042445305260305213466125664232333
]

private def Q : Array ℕ := #[
  0x4543450662320453043666310405121360263001632,
  0x2360150365065614205254256541512532235252611,
  0x600213554131235135205553041141305545614213,
  0x460516105046331411124004564412361155124640,
  0x154006211230460164254016260144014256405452,
  0x6043124602546300256403241213404331002516131
]

private def J : Array ℕ := #[
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292824,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292826,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292826,
  0x2a292825,
  0x2a292826,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292827,
  0x2a292824,
  0x2a292827,
  0x2a292826,
  0x2a292726,
  0x2a282726,
  0x29282726
]

private def R : Array ℕ := #[
  0x262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201,
  0x262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030200,
  0x262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030100,
  0x262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504020100,
  0x262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060503020100,
  0x262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060403020100,
  0x262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807050403020100,
  0x262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090806050403020100,
  0x262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090706050403020100,
  0x262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a080706050403020100,
  0x272625232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b09080706050403020100,
  0x262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0a09080706050403020100,
  0x262524232221201f1e1d1c1b1a191817161514131211100f0e0d0b0a09080706050403020100,
  0x262524232221201f1e1d1c1b1a191817161514131211100f0e0c0b0a09080706050403020100,
  0x262524232221201f1e1d1c1b1a191817161514131211100f0d0c0b0a09080706050403020100,
  0x262524232221201f1e1d1c1b1a191817161514131211100e0d0c0b0a09080706050403020100,
  0x262524232221201f1e1d1c1b1a1918171615141312110f0e0d0c0b0a09080706050403020100,
  0x262524232221201f1e1d1c1b1a1918171615141312100f0e0d0c0b0a09080706050403020100,
  0x262524232221201f1e1d1c1b1a1918171615141311100f0e0d0c0b0a09080706050403020100,
  0x262524232221201f1e1d1c1b1a1918171615141211100f0e0d0c0b0a09080706050403020100,
  0x272524232221201f1e1d1c1b1a1918171615131211100f0e0d0c0b0a09080706050403020100,
  0x262524232221201f1e1d1c1b1a1918171614131211100f0e0d0c0b0a09080706050403020100,
  0x262524232221201f1e1d1c1b1a1918171514131211100f0e0d0c0b0a09080706050403020100,
  0x262524232221201f1e1d1c1b1a1918161514131211100f0e0d0c0b0a09080706050403020100,
  0x262524232221201f1e1d1c1b1a1917161514131211100f0e0d0c0b0a09080706050403020100,
  0x262524232221201f1e1d1c1b1a1817161514131211100f0e0d0c0b0a09080706050403020100,
  0x262524232221201f1e1d1c1b191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x262524232221201f1e1d1c1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x262524232221201f1e1d1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x262524232221201f1e1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x272524232221201f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x272624232221201e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2725242322211f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2625242322201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2625242321201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2625242221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2625232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2726232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100
]

private def B : Array (Array ℕ) := #[
  #[0x1122655230055316334260341356416212262330, 0x10225122020106001110412215544655010241000, 0x100645332201445332611026102623066226066360, 0x1000354353202412411462340305635642534432600],
  #[0x1200653365546306026020606266306615360501, 0x10153266604614430241366651244323140204603, 0x100152345224623434103563101626642101013104, 0x1000102024250405601433563002010445134656603],
  #[0x1613106562131516545635206102503410053004, 0x10550443103520312011410155415230242163002, 0x100430452603665510643662140106530013663041, 0x1000534111264620110310456555000150664223030],
  #[0x1436213541352034514543211111141334620631, 0x10236024513505153025402544330046053110634, 0x100434451553225520015552610603015126310321, 0x1000045404242624556350430430130415462420264],
  #[0x1450214621256053461414011504323514104362, 0x10103343324616511465430643641031225206060, 0x100500104360130344443103644022365434303134, 0x1000545041050263663541626660611362452105625],
  #[0x1654544024644414251543143252402611023210, 0x10610004102461641151353304165246052050416, 0x100605134364432613605221543422363520012350, 0x1000343216605156342165256020346562151002254],
  #[0x1522616352030623134464444552011230410262, 0x10012345115653541631666213626624150446611, 0x100542630514613132413153155556332620313665, 0x1000550505656120502520313506541445110053134],
  #[0x1303440253315262156360214411512202223620, 0x10314260561461110546014432244666405060536, 0x100526654342651542654210056053155102400315, 0x1000611004105245414144611425330550202344662],
  #[0x1630554321135240644465120361023026515060, 0x10622222144323460443104534310341032104050, 0x100542160253166162462452131414446023040654, 0x1000665303012514410614165611411235054240304],
  #[0x1246013365126163136016214145000523316330, 0x10120020550040165626050310602550114161551, 0x100206025014134352264414440101110366235536, 0x1000106214333034132251240343646040212160415],
  #[0x1335052204202454603646252102253552240, 0x13160360211512034631145216214601554226012, 0x104410446236444316356335224301402353410310, 0x1001660625645663504514263162516404450045553],
  #[0x1053046252355353556252402626013252332620, 0x10502506152511621032163341440003510545522, 0x100646212530406554435061236152010661352231, 0x1000502413364136326324233451311036422316054],
  #[0x1533101250125666615502552000046163430060, 0x10355032040025311341265655260143252164561, 0x100531233153040461305562401120424224416464, 0x1000155650245511543445041144500412553152200],
  #[0x1633504652342304611302032200436532224123, 0x10365421532251305000032430303531661034101, 0x100100142422524453404524621202654506411456, 0x1000524002232253620106231065103563625261434],
  #[0x1634663455240256566665033026534664541640, 0x10625414463060433614644215012323663602520, 0x100063353306461441050065616043525351625050, 0x1000163040205561260161461001002441246425131],
  #[0x1334216061243055133421160154320316525611, 0x10264221031320146343626560056023512555114, 0x100631204621636002151335030421241566625313, 0x1000010634402113432262563540350452023233430],
  #[0x1604520053146600311616503113042230430241, 0x10402556056333001010344005410333355030060, 0x100354341340252050161653205405220306032341, 0x1000640022345062215543361006140044565305040],
  #[0x1361353065420563161151014461541014301211, 0x10602403561364411534045031333021314344525, 0x100022054221165454021264004361103430623334, 0x1000331253121550052346056006645612602633230],
  #[0x1431556613043642101010044230023511353335, 0x10303150505223041153230323001041025441613, 0x100065432250562362314020336510461152105203, 0x1000254536660103422210040216664404304141225],
  #[0x1444025350015205035401522202230632323532, 0x10540344365521433404402102141325534450015, 0x100613166641221316604200102530601353225023, 0x1000665505550122603002503633406162105564506],
  #[0x132114663566366054026502004212221225210, 0x15023150502015504345010105104556440316503, 0x102023434553601434361045524043240424224145, 0x1005012151403040153063032503004441145414665],
  #[0x1141160665253060060623450142063225665263, 0x10052032540203512350310423512241133533155, 0x100114213454432113150066244425044012011455, 0x1000461342556654315610231636655105152120251],
  #[0x1245666635440563002350202135633503502501, 0x10445112510223164104330000410411605423360, 0x100514534530415022004565206531446201122430, 0x1000004360323540236506315124312365631413430],
  #[0x1166306136020512063355235304653256044263, 0x10165524265603550052226326146011331005044, 0x100160342235525134002300312063150032353522, 0x1000344304114225362042010504552600623615434],
  #[0x1604453610010300061536343526244010463404, 0x10020426025541130014340345411364332633425, 0x100014656410410610451235443315124102402064, 0x1000113612053464650033051034152033430300600],
  #[0x1552235151124204533110441303631535002342, 0x10314342410030306506044622044246040215061, 0x100430263325005303465053622313121323336630, 0x1000344504436122300302632645120626233013152],
  #[0x1166423116601053331162500236312064526432, 0x10545104442322041343212636240524335511233, 0x100420340151424056012430164440663340154513, 0x1000613650452003002145361133401461443362151],
  #[0x1611460335450616443353025012036045606423, 0x10310412511630316200666514106252266326364, 0x100305214246250506361603202003202306234104, 0x1000100602316210362201215631463566110364030],
  #[0x1636153356003421642125243333016066255003, 0x10534422320600543564312065531215023634355, 0x100013033110002441406120566406444506263622, 0x1000520340521605514262102603203402631144130],
  #[0x1460154226060446353342266354343162134320, 0x10320463231040255444001410326442611460632, 0x100136533115010464010012405666424645425211, 0x1000056251353026661615266422564166135033646],
  #[0x103363200354051623316356605101140510652, 0x12055653660540051313331430161555562331050, 0x106016564430223146020205663536261462564554, 0x1006051440120125020503503602023655412333200],
  #[0x11302002526651015421646562603563642155, 0x12602005101032621315353323066600421652105, 0x106004125201221532422551602104242230620005, 0x1000100510305242551311545512016142345434053],
  #[0x120065062306314020650213646324465004122, 0x14041315023235643001431560565360232152343, 0x105030545042112113164312422160654615423463, 0x1001043500052361021361113065344310400015001],
  #[0x1523020452032501520420066220156003133436, 0x10344530121515144352004161103553542323630, 0x100553340612532301362222516652510031411255, 0x1000316120200225400013351466154026656036163],
  #[0x1061600011155646551134452421050224441561, 0x10332001141525101164200606445625145133006, 0x100366102355125560530536520205310661403261, 0x1000321001343225400335152525261330442411312],
  #[0x1150003200330551502441412244625105536325, 0x10133040251004243455024154601116312404451, 0x100342055613241146530513462033112042562240, 0x1000225025121413205603443460430534161505624],
  #[0x1220056243223611654303460065660104261223, 0x10000322544414441524061461321332502621363, 0x100610540606400304001642031455245320400343, 0x1000430066033456135115141431053215602046540],
  #[0x1541635100435566033432400405156312160, 0x15400632351631541066405206450322301303346, 0x105500264131035362326555026301443103663543, 0x1001300623633641532533125544646131501610631],
  #[0x1054006501212255314304143331563505220142, 0x10010261132033234525036054230161602054420, 0x100014606453646640353532451356551002161124, 0x1000063032434660434420506633151542252440306],
  #[0x114535150432212154453540441423256103206, 0x10045210050630500655441523521245564240236, 0x100034116335100203260414115413662314645066, 0x1000013610065135531250021320522214361045415],
  #[0x153323444046046416662312254054311204554, 0x1044565505354323560221265540451155635056, 0x100055151040631145513420012262403331512110, 0x1000021625500036661415622050625330021611042],
  #[0x110430526021053536612046243630031230166, 0x1030642346205102253113356056346136162042, 0x10002646666010061124464051342423536244521, 0x1000025533165112325334644021643064604406352],
  #[0x101365300011625130046225315566634364611, 0x1032522140116456166305230030041663115514, 0x10014605230663213503405132031504524446664, 0x100061116450046332440351366540235600200262]
]

private def U : Array (Array ℕ) := #[
  #[0x3312026612203313041151166544102225043, 0x30565633346634101060340612125606042102, 0x41443433552642000415434020214246534631, 0x32336201540160236244443315324456506226, 0x56405061341405455625030052634204311531, 0x1345562231330313633601110665211143010, 0x60444442066552566325530201402503045402, 0x63304013546255660356133155211543640624, 0x30233355001612133044502515635224424663, 0x24354535113610325120242300155666325406, 0x4106641115662465543105502121550344522, 0x46364256315015125166414145560542020214, 0x50634203116005012112602105406435010541, 0x61520364406643653465203105541303415242, 0x22640432244216104004201365551124245004, 0x56503625240256165305631021105142265433, 0x14345410055363636505313565665134563025, 0x13024242263112665341346020502633500656, 0x46214613552525510533654353330150355140, 0x22066015525655535302425261163550466315, 0x32132021310505256615230636645541463626, 0x63162606045601110002411052041034352304, 0x25234322316363064250550056626304621156, 0x466541030163463105635460361203255341, 0x2525203241653356635322221504526123324, 0x21423105533166240644550423552342463360, 0x51651315346112505442300535226423564135, 0x41132040305151346023026011200640166666, 0x4636035226153153440124520003053061436, 0x6656106204250025116601003060245312435, 0x45313264531301106354242212602512460531, 0x22122300141136511332054605232404411022, 0x44110603041012063556654031226513110235, 0x55034052066603022166024346433403261254, 0x3025510235165455266040000316326051112, 0x4102623402061125332353032162324401135, 0x26404324306324505606414136300330625100, 0x26664125154034320435453516064311666546],
  #[0x56615664026133063141103511251266010415, 0x3246623301115124234251311231643442041, 0x26321016362056513521045605561531356540, 0x45443223431666665126203340454115432350, 0x5516353426215613545436436101400106151, 0x61604042036041606355504360626562041005, 0x24352466405356033242200636062324565303, 0x63642563611013102446236562602446115264, 0x55244000256046441630256052025366254562, 0x21444123652114633216015450100105234321, 0x30630411463013242413005041135434562645, 0x21306206555452400650052321440241033101, 0x13056300413166116262523556001050041550, 0x65444340650012406615341355010306251301, 0x20320564413055142015042651605325643140, 0x65100626351005155405422310650655000523, 0x65356531650206504200454210005064401620, 0x45403231325412120062116231046314320442, 0x23416524515310242653503323525332011225, 0x45222316614135416626423120563151024143, 0x2153256116164544361264231505123634535, 0x30621400510033200650133333130413050330, 0x41541616164634420632051245523254564405, 0x54322150665255420531045245230253302664, 0x22162426414565116353156311051104414266, 0x13665666653106055433244221053021542003, 0x23464103334431044155530123226256260402, 0x3156441560165556142105226055623565240, 0x62012161666445361325204363526230333332, 0x31453210522653632261332611630342246340, 0x25321234540262425366302424060225132602, 0x21224626146560521162033322446441136515, 0x61353123036400300020142561264202143313, 0x2023250652013062041322323426123401015, 0x5030606145433366566020606141415404234, 0x40565265366614001045323256460224361455, 0x24356541064133646553133055452413513621, 0x62106243663240216124222301621056264322],
  #[0x66316560640423646023231666661053603052, 0x3405621330206600443203103463066056264, 0x53401104563354302315004346321643030040, 0x66436245044020665254053532324462355222, 0x62644566062202320553535201506331303213, 0x34613311061631210662044145113565642353, 0x66461221044433610102062530260602013160, 0x54106023056410010112545625635431532510, 0x20212360232351026003630536611351005162, 0x32524422105314611066253216024152533440, 0x60162343243541214311025204250410021111, 0x13424345241425026212261204100066354622, 0x14152614522633541222050651051542324523, 0x45562333121643111350316256363331266251, 0x56211253242544404240062164510244154442, 0x25444500263631566111625413615423440350, 0x556446544525002664023555514153341465, 0x41034005321502200205362153066531462110, 0x43020203013431316650520220031043202336, 0x41526320132440143464005061133650411214, 0x2520214426645262443401060553611256411, 0x36260405316263264410645135221021155004, 0x66543066426155334064235544255356056261, 0x2054033245530043255314020333153634150, 0x14363232364346503312665333134142015050, 0x41221522404613524050310526040025564011, 0x15634165204126155165121420321560053336, 0x32324421243321354313525264011516463242, 0x64224550262254254053142022440461656630, 0x1162411216463613311436506026524065623, 0x13132251353566413116124453611613602551, 0x1266201163603225643425666612154024302, 0x14223323016014145354505025650533316601, 0x5034054063624512206550061540055262460, 0x26601622304040103050224140112643002542, 0x21011506562414263231122246556440233336, 0x63654111344243114606611225123564553105, 0x2336326652235643142255460112650642541],
  #[0x14563235221125556534463132552463160662, 0x23563406044412001616514403066331660043, 0x60264602552210610036006346261624431263, 0x25456251226000234552412265624555213106, 0x56301201241321634034243233051204045643, 0x60236012114201555242210205132136620521, 0x44321052255014550611466243364452352144, 0x14456463352604234666246536345331204412, 0x16250124621205256426021510633645234511, 0x60261401134662060555632201511410162664, 0x25346354362420534015263231204105606415, 0x26513305326011462020154213042340663605, 0x13525564444601414422411655264631515106, 0x4152013143062541305404432146116664534, 0x51014634646546310452265616535144666435, 0x11046632460521022305361535400660511314, 0x66665240216136264600415104532205026346, 0x64666641301243224444655333105210156601, 0x22456155315464650036462565241602601434, 0x20343631260132313146502153124234336113, 0x541610222544005410131531521160144624, 0x61461130336151400666121553464506643013, 0x54532043555654236521615333241511222642, 0x42415220605645140434530506515435263536, 0x13433332122301546426024666355104553443, 0x26241445312452641516013353222552330046, 0x43201035425642316212115203435613634410, 0x33151300632361312300613566350544353402, 0x22216161623355332050003321201355116623, 0x62605055141532333135110522655340200053, 0x3463643242652304665510446435664346360, 0x10065401460152464435063033511144064310, 0x24634600324306514343121315540031661404, 0x41404613550106503264601610130230425033, 0x16432216142404000305343130312223026315, 0x54335341452150015533144210546645601352, 0x44522056412361241256210631322456101214, 0x13501233661013263331346634313236234001],
  #[0x21601463612510622621133632340464520062, 0x34535441364203564420260434655266146610, 0x42061313115250135242054441653603301434, 0x16316051430610043036141010351524235626, 0x54335200656142435534135332255140240334, 0x22330421350463352056213043216212504205, 0x6452604306425250015201550066433532221, 0x16636506410015301400650136603460041536, 0x23236103314103245156566516645441455050, 0x23306102453105664310360203601553424220, 0x66463010322044460261166554320064032241, 0x53021550116065444541460221245121434503, 0x65534664541463461035630245321231412405, 0x6622141011123135333236101042204205400, 0x2653142346623423525214450465615366136, 0x3014361420465221036311004306356311043, 0x605013033042103231034305314250116251, 0x22113435545230430562223544535326513660, 0x41545233322105314233100156353644540364, 0x31013625543033636053456260501664145324, 0x31036522220402435526162116010236035002, 0x14642005165251315521141506445300461604, 0x6305615136445421406644406451065143051, 0x61502425543465534404440443345335535512, 0x25632544462114654060635311113150232462, 0x65263442514005016013424550135423212644, 0x55000015533056633060230143633020103234, 0x35440254343521413122061352156104165663, 0x23146430333214656046660524514616553552, 0x12426511152361345432136643554423232002, 0x34500152604014342451063400114632442520, 0x24142642635633342506301032215463662436, 0x40420366563352035525205361502664302202, 0x21442240320214011220661431161420350630, 0x32253114236306110112160615043055416155, 0x25331510220100525101422441233650411336, 0x2204553123151032114443246011601564263, 0x2440401535200141324364302662035320405],
  #[0x64636652153150221141141515156216561066, 0x56244444504134062460154333510040043526, 0x62142660230015053023515156112251362341, 0x64205503352311066303230160102453634552, 0x35556510412234324040066042224064244642, 0x62400542531215663062611505251065352136, 0x62321126161051115524620240350225250600, 0x41320515030063013154544241461602355322, 0x40154161301004046115161142301242043666, 0x55050626041336611565460331341655300043, 0x6631251406040324630125312616413114546, 0x45154066544333404226562215321062464156, 0x33135356534150446221226450340462261100, 0x23213261131116521614651650220205226445, 0x15516055126606444152446056425044462530, 0x14026106235404560013263033513112061210, 0x21652606144454512613314314645161164223, 0x54103024145100252506002661343132311650, 0x32140253442202414124251106016016424531, 0x66250243164106551630442665033104260360, 0x30343665404065562332101260053006602061, 0x64622035313141562110344302302052213140, 0x45463241655445104230505114442665245031, 0x12030544663102041403553444140304252201, 0x2243546300604005230026532640210216621, 0x51014263020205435012632524432605253241, 0x56253514003600033115554153305222564006, 0x36151116050251353002223163512226104040, 0x32656343222613146645236053631613501525, 0x12600066313056220611554121536354264046, 0x10324632253246436256140552513345633110, 0x64226265142164136121161425333034613325, 0x26005555446666412016131341244346534065, 0x10236014325145362235616206516603615335, 0x43512103065526244223453233544204433235, 0x43012306404356404312510162536522333552, 0x1503033551034051046145051424142301305, 0x44530266121666131226044516124335100553],
  #[0x16516231015235353500516212321366604450, 0x10150641016054043235223031206333364361, 0x45666516664040206043632623254413235521, 0x50065366231016504106534250356353610135, 0x14304532013533320365550661164601634605, 0x21323423410365520525011016053553445211, 0x34106054224522134561302020341431502405, 0x32416036662260020521251626360062014065, 0x24604433446644300203346660125241516505, 0x63624636615204244354413122413423353403, 0x25232310502663020433302605311106635201, 0x34144004623116132416326153155544065265, 0x41635340646144644311466065340436400301, 0x50254616233014036202521366402211062000, 0x60350410631423324110244532030351612334, 0x63524030403150305362204456435403200335, 0x26652124220322300104265254622641211600, 0x23665322245300163644455464032414334530, 0x21304215505252504631051234510135206640, 0x41561026552655642023666452006400352334, 0x52252404363662330205506625205415150326, 0x32203230214161232550542562446005130456, 0x60603565213222264222406650455251036455, 0x52531042034265343021345313026421520300, 0x61010050441005141001040450630001223214, 0x15550223036600641124462202646645306032, 0x21066636540313506416341200063332513321, 0x34040063526565256303362015651440233525, 0x20404316566510541240232406063653666322, 0x13003536145005646202233602155351022466, 0x12555062655532103023305452631035514642, 0x15133126102421410211426210253440125434, 0x34624634313304064234065435006344551511, 0x42425321314313351416323122063130135212, 0x26305433322362106153132134156011464415, 0x21431543102246243626356135033343053236, 0x15444663465051206361412362504461111461, 0x64066612635605012533623545434645130425],
  #[0x45100263004645346610604261323002321402, 0x1336445036430506446301321343020056144, 0x14504532132654560111003212143340611333, 0x2035326005324211200425224304146166661, 0x52132214256526054125422436350343523416, 0x10400112256465361251136621512233116336, 0x4003226461141422155251020231512061254, 0x2036243460120202522012534541345601056, 0x41443414046655163550402604203105325633, 0x63313633132666521242563026435250011604, 0x2256501304213521501321512264640143122, 0x36512105013123246505563150215021252260, 0x14110412443056605430043033366631132160, 0x63114543041633640451502451406560556120, 0x20456325333255554140120023401034352321, 0x55203651440550210433235414156645016466, 0x46010433530554043426126606550104112224, 0x15124225105651131365123554513314225023, 0x24151630013452400345411562610200565360, 0x60620453133624453561620431463632416363, 0x5550112010621610043265604661022523210, 0x123164664410460221450422316065233011, 0x50502005500342540141423320616462421616, 0x32541643316343114442412601555610164310, 0x34366114646613216642412242256543266153, 0x4623046423500444122261223052556056042, 0x13125320125524110566121361150415660521, 0x610360623202251306264436111020326034, 0x53352426621562244444251254445436466436, 0x66000256021206362041344561450424441436, 0x51243205531145040032533042020564251331, 0x3545632305525564252110662556555541340, 0x46152216525505006215332554035660645062, 0x64300431344003222665153115561540115630, 0x40323132162662364253633004216231604343, 0x1244153243022020113155630304130213650, 0x61104301024563264233446536524444252126, 0x30364650660552601410132002163053001115],
  #[0x63422044425664401600042104635166012400, 0x13440024663610233461232204622232205453, 0x44415165564456522234222054354015201520, 0x10110515055612214063243600145542133021, 0x46403466023566666145413445255443221100, 0x5043164446533203401660606122622243533, 0x34505616625650630343301562044505556, 0x1010563245564151335322101340235343322, 0x64514162415000436634414450004436200535, 0x45441354245620246601363203331555133364, 0x12020145554056525303336354664361610044, 0x41044253011613364144432426544363414305, 0x46026130345324055643611660154003222124, 0x3625254365534335132244651035312115240, 0x33311622245234155251501456331445516256, 0x32645566646102430343431025351225154066, 0x36340003310332254252456061614416356233, 0x30140234030015304334605552054466523214, 0x33332331101640110301154623111634422164, 0x53511343330026363005141301352266421402, 0x13133613043606105056514550530511541543, 0x26234604104131436224346053432323326454, 0x15110163266244324644521430022460135052, 0x13233110334211053302316332564336166023, 0x20166606041102001243544232603412350223, 0x34023335312125532536563302246354046505, 0x32440164010065435201224112154552060646, 0x14600154200605013204325366465265023251, 0x10434155263623120116633555312453360562, 0x21533362611022060134553544203642454634, 0x52330010065345546232353022402153326166, 0x52000615454434162445325213531144242045, 0x60605444451433216554355236104626505025, 0x15135362165161341303061511551334245164, 0x14036645166422221121051250032000554030, 0x13520030026062405605356330623030563330, 0x14464100244525464420432421514532202664, 0x1613160056612035443055462203043353044],
  #[0x60606634224655511201443402315341325161, 0x50350550052446403222124021105021425632, 0x215555563265565555260355054454502501, 0x21511500434355352035404254536403161243, 0x54031663264552343640524412351525260206, 0x24226045235266514141106154045025124012, 0x1204164341362210621432040210331026463, 0x33045636240454204132543520126023003453, 0x15346613114356604101165101130225101300, 0x42456512433656505520005501501361501114, 0x26354303426336246550354030433614011245, 0x65310212033632323545311245154413336441, 0x21015633306623436032420053512222032511, 0x21400155341221411552112004054403514645, 0x61314453216400366261634464121544264336, 0x2346600640160364520463523000506351066, 0x2056626615541061026116215065145100064, 0x62311202166635134026401235113205115254, 0x6251613610565233350125546054556562014, 0x46421060123255462002506402054662510316, 0x21244441302113124145002435655440225563, 0x10413403446303513601303326244103155122, 0x10210445426553010326334656034325211411, 0x26026465045121654604330066552003541361, 0x11225010226652623433135056123650232346, 0x551615556406253650015624421035041013, 0x31301010650053610305032415035331336351, 0x32425310215132105516034405202063152234, 0x32045616505314462344400350564522011032, 0x20252330252654023534535333033264314510, 0x24420151626166522622510305356313205120, 0x31161203420030546116111334413401444444, 0x55014121130354516401434623165435013464, 0x26060045265625240464015333610415122624, 0x20031110633010535135440455156330520611, 0x6516421641635254605441143006252514143, 0x2416453256412516513106260614215360221, 0x6221221444445514113435351112641305554],
  #[0x33652653636336120213205046133125412345, 0x21626330466642231365130433345626303430, 0x25241103031154503364164515541405254202, 0x55633165651025661320235026530500330501, 0x53443005500604161431046652050230425265, 0x56331354332525153406331503560316233415, 0x31354236414361465636360441416311312234, 0x40415523102561324056042142351265241460, 0x65132565325341546450031324503614344462, 0x13441312312412344661255424522260645046, 0x54645023160113632222526416344266221340, 0x1426334625524430343613631445343312140, 0x64026660564044265525451466455042666164, 0x36155430325146035646242246400063063225, 0x23032260436541040625515626640130530534, 0x41655440300326600540313621641022655306, 0x32130516432403440300332256612462604161, 0x32521150066454134556505353015026132144, 0x10332463431166432014353142525156263451, 0x14405440561645235506511433130334404046, 0x61524251202365615152215025252055352360, 0x5646115563033411042144016341024213516, 0x51414165665451346132226432646446336651, 0x62225201221661253354145154030536510463, 0x1134324430154131242506201231644653262, 0x54533006660116410616453254410024066603, 0x22133041316263632011466230605615523052, 0x33263341205164143461213562303064344434, 0x46132554614221044014000151423202544155, 0x2666504330661263436331630602302630510, 0x32135613514555061525602242220602321402, 0x31406453660023564312445300124425636426, 0x51312432265254532021101444542346546652, 0x2253622326215415345332165332631425323, 0x10553356400113643664126024564524205335, 0x13260413543502456233040035350542521150, 0x11245625102221122041026340666561665535, 0x60404205335113504051635626135204331520],
  #[0x32153024214333132360156122366535316161, 0x54133056115224243243465166136624461615, 0x50301114450462553606220554534326223620, 0x52643100666636305536512065025522306451, 0x56233643445100002060652132341536323545, 0x10264045066441233135143615235213146365, 0x5365446516013443002310605540110240404, 0x14642266533525352410133446111263400033, 0x64253450223246500125461015524134365356, 0x46662535442511535626624011565004420410, 0x15311044264541520644065601062225455065, 0x32100423464053623455261160365233214352, 0x51562014366456464502414011530233124663, 0x13555164035501425003625226121320003363, 0x10131212356153256013325120652501203051, 0x23445416532432613321203613342003164551, 0x65144253535026442534013041066541250322, 0x33504555536025601260134335444464522031, 0x63612541440530052601130402532055046612, 0x20251146214426612463631430054635626231, 0x64524160525340306165351463220164323212, 0x53522106423430251104630023510354025036, 0x63146540065024301623240612360311130030, 0x56543260326603006043501260266354323325, 0x23135054325264453660142010516040010130, 0x34211645412640226324435336046065300661, 0x42151162536443023612026244326533262341, 0x32045543663266132241441262653045021112, 0x35023065024450031645452322425411013102, 0x12313264050651052442145262630612624240, 0x3164532553362024041001603441530663315, 0x36131534012625566262225260045113652562, 0x16306344265151356302515143153320211601, 0x41400452463026413206244131636546262525, 0x33043450220653060440226536566325136366, 0x6401110205662151413626322514503350625, 0x46351310342455205066622215202515461444, 0x63121410621146303040223404022202016433],
  #[0x52350455412643214333310040436421340465, 0x51166023350030405413220416021401614152, 0x51001104454054631232640210051252533524, 0x63001566663124056365306112214120422230, 0x32534544114106354316140161363241300631, 0x22650200615433243206412405622534010252, 0x50051614462006653350165453062036120263, 0x33230260421240350112663451045510554255, 0x44216264116020044160312220342332544303, 0x50460144222360626146346265024032154026, 0x23442612160555451062626410622131524226, 0x46201513345543405544156055110435223456, 0x40345013010225034512661130025513300645, 0x54062566223510311522112163314324005516, 0x3205500246536150650212620250106634050, 0x25611165651265665214263036035660442262, 0x66212620614022321240146140266521524416, 0x13050264155012160513144353304323446350, 0x6244622050236153404120326541305204032, 0x15654000613464146502556145654642625364, 0x44343536636036344653514556254436011630, 0x44032662256433466110464463033451504311, 0x13553235156310523603502025342351112112, 0x54406205545513542551502354411412330415, 0x65160616365151664611500063634063341153, 0x42314434202651352321043213403232356110, 0x36665442126562610040115313102620205130, 0x53353643412565423320142524646130111331, 0x56262155112400125665061504602645503401, 0x13263153415321555645426653524230340566, 0x13220323543521503350616415203426045414, 0x61236621211215220653510404514612161450, 0x10664436213042341342262112413560443423, 0x12051032044661641623456642455500543411, 0x5525364313214560304553454600466605610, 0x23252165104562321004062262012620110646, 0x6264010006444450100130206235513331454, 0x60265123412143141243102451450343004324],
  #[0x45212341466052666653331263441411565554, 0x3332410515051024611122403621246466655, 0x43342204343310131350252545130042106133, 0x36156510061540643556600425514425356510, 0x441242340235300260632624133223126120, 0x10213655154630501413041352124435122003, 0x61235022360635426342514251545053041031, 0x12053665405403510303404453411201056212, 0x40002514332432401460400320542566216062, 0x46305543116551321565216511416433605241, 0x20621100616551033111150502165153242465, 0x16446110104146604662125114364515016163, 0x22041326255643653166136515445425542630, 0x51666200623306005231444332405032625455, 0x45225402243022232626300142613105434612, 0x21606441043123642625444254020366313534, 0x22600664656662614634124634560122444121, 0x12611424421254144134404142362252511421, 0x45610423165244402664601353142152251020, 0x22112240440256601412555214146111630543, 0x30055532141522053635046042521031625123, 0x40126652020453216561636350064562561666, 0x24505635551464423004156345456345146356, 0x31225602233141011535323443122016521321, 0x26546600514533335341050446025523260641, 0x5450043216422432641114052504521000122, 0x41125444060443054320103405023502044541, 0x33324122455323235523353236112611236561, 0x30131250610140010133664023252202656143, 0x6055512400035411305614406610303012561, 0x56500125662645306225362651553346263256, 0x11361054205166513415512604566262340661, 0x54166334065264565265632412544151642252, 0x64634433161511650336612513405114502156, 0x65101143656404010524340263401062014436, 0x40615163562410352636065634146033222351, 0x16134545630660631400542323642651230514, 0x55652015030112500043611212462064640604],
  #[0x26155060052031524262522613636421015064, 0x6152630133145344042366566203523365423, 0x4524110566055204261506410631655620645, 0x34460422425024263044526121000042013142, 0x45342345242330531020212233233325050240, 0x10132115425632442524310155651421165160, 0x44311232253015604010525125005343366031, 0x23452026666306640323215603254121213144, 0x36213443333224423266420150365621543261, 0x36616335416641041644013212133321441165, 0x2610254241034462102512060106301505621, 0x1603355061521526503521536624406305405, 0x21366244133512355542340303306543442144, 0x33322630620152666045263241162542061506, 0x24465062226452540221024255211655065204, 0x12244563036035662233356065115010446014, 0x24323264655355440412542245422646452432, 0x6612651145321411452006656215032361632, 0x3500442352033100412465622330066636630, 0x14064666425334136661303353531641412464, 0x45513405401453450202252112501542250553, 0x42146365063546402133134055056603214216, 0x16642606114122615156001532366301556314, 0x20401452520540424521123332026621052643, 0x25652246555501200210516151452146336006, 0x64615636623346234625360455616052142345, 0x12621630352320341051264355112404115025, 0x45450414621664104400336622405305325144, 0x63535015613004366460133232340220314646, 0x40305541655631125060234420351500202054, 0x62066512141141026404434662032262553524, 0x63615226315300004305054050453002636563, 0x36055225253111360655423555341061105164, 0x65153525122613445121110436332534565034, 0x53251433436646235302123646324056660015, 0x20412346005365150153351014141043114364, 0x11304641531112266453350636325326305125, 0x24626640665015532464142010155364420561],
  #[0x61541211100356356263032222146351663124, 0x22425031525331240502323443032312532563, 0x24220655156130533464055501502554104454, 0x54315053316622030420664441520625454123, 0x16610105264061126654614646501161212123, 0x66251545265324652146211403460605320132, 0x21041140256465560622351536231305041216, 0x43540242320415142265562123312065236262, 0x23336435365024152362026163322262462442, 0x43335533344134352220323422461424406661, 0x61024444443036626654646144336033141264, 0x14363560112214113640440151150436640414, 0x2536454326235023535551663246405152406, 0x23431013664302400651565432636153540125, 0x26211240130063232012343602463445062325, 0x6251505142113441363320521126256662045, 0x51313443021066310505046634664144520124, 0x22051031165414531563213552304022161350, 0x42510601442230562263346042660220515022, 0x45005401102633046021414521033006641314, 0x25203324004011406260606263325504452022, 0x63022521052522226504002421156066605032, 0x43430100210061411116115544441364006405, 0x54366555142344541355353104331320663534, 0x33641542464304510100410315433465242245, 0x45542126401313202220315233353262161103, 0x53216501034660135346410124101502030115, 0x640016553116340040344633530534331241, 0x5511016121560545662342054252066066415, 0x31652310456510211222242431642546035041, 0x23511360400523052340433362466424240455, 0x36000433440256563413450502100534155001, 0x66601625043355325353405066600311563254, 0x14353021252665351563026100434461654423, 0x54620126656303663235240561530024313103, 0x12421300313546454626641060102443425512, 0x54344465325126252634340222631650001414, 0x1232021236602300136643500514523524005],
  #[0x31606000353022120531521155324256405400, 0x15654052664343330540633250165026311410, 0x44335122423433350143534443022026564046, 0x1253545313650066544254421256216153501, 0x30625255633426244404015460400656062054, 0x52240623046426655305436345210406364016, 0x62461521435545142235454415314046655316, 0x26510206166504413553451554625162543302, 0x34111153530361063665604655163445426364, 0x43132161554013630161646534062023553421, 0x44130013540561265213435344405241422666, 0x32115062032155260330303244654260125041, 0x14154544162344042015222650064025522442, 0x50030506211525324135014316011243566046, 0x10512521400050410226226162305261304162, 0x53465144614234501265245146130223500634, 0x62200201436406234633441160622422531401, 0x34665211635346466512041460064645534663, 0x40152100045335422342612455156336561162, 0x54053305554302332251152352102265505531, 0x33533615663031623336503330150266354336, 0x56264646005233540155265116444104520422, 0x44202640623600234214664121063063223355, 0x41526160240120004103302001255000134255, 0x54521402343506166625305261651466122231, 0x44263131301501252534543331250564023062, 0x51104151023056421561353334003255612001, 0x61116502211160156432210445646162003361, 0x55251345553542334664205206314350402532, 0x26544162061341011515560403540630616631, 0x65514432616166532336166504205301301604, 0x40215051610664553304231012416245443223, 0x44136225340542020112120421265166342261, 0x33025336003202555225620661153603331250, 0x12666610536062035063033236510534150110, 0x42131144633165301041445260661601256144, 0x6255631116051146124114212110543444220, 0x53335121426616245142665554440144266566],
  #[0x20331113160206601222130504626415301640, 0x5003452053601025412540364602232306034, 0x51164556461315265014612642410541160646, 0x60341352566624550506426664502653503651, 0x54324511003352054323233623210123544362, 0x10406501043452131023154664442366613514, 0x40201511611165303614563205063436135425, 0x1356651134503435162040023453220604351, 0x36513010400526655314665055055314514116, 0x362310215524354044150632305131212405, 0x42625162606043104112131251366434115605, 0x53411656611460443413024445046653645066, 0x44312341526650650302341325041441261311, 0x1462155331261136133163026153304431440, 0x14634605530126504423046054306130421033, 0x22605142100025351146505224465236536012, 0x1106416163521053132560645520030140411, 0x32656536206145262513231243162023505134, 0x45066201666663000123204513165624414165, 0x55146342120641524204654566352642036423, 0x43460334561063153615022321422644050151, 0x15143364034626041466512203436040526264, 0x61333542531200012536506303163611262126, 0x41456543636311136102145516254411240050, 0x24136436413066521103452151024501550452, 0x22210201246444536636665263151140364026, 0x50263642110220600561046245005140126464, 0x62303350120623235302101545635236360136, 0x45121504062401205640531330313406510012, 0x5613164256053266611515103034165203314, 0x34115226442434123104461215010431536223, 0x3436444236636601251342063505103614164, 0x60344312621460563400403422256461264603, 0x11256034250362654600334143243232126005, 0x41411541200405065522303262033454421024, 0x55121423634124645546344536040106246060, 0x45162530112066135635122324224300440046, 0x6153425015333050116426451624155311635],
  #[0x63353330046555524502140206663342323156, 0x26546013353221433021252366154010260011, 0x51313435350653030560054506533165341620, 0x55135413036502046562310435531463235651, 0x53246246361042232364422222111322015656, 0x26622616045354514355533011261322211215, 0x36464626610053601451235400205301342452, 0x35253031440031646320520330301366402063, 0x2554014411461005636656322263463046230, 0x42123666111263065045201602111211140424, 0x2466304013666360265243103520326154453, 0x23066134563210013251064440162424261613, 0x11350410524310341242264315226351321055, 0x50010033525520506440512024101123502562, 0x30650515065440014226416255611566442633, 0x2365024613615100441001116036415624303, 0x55433262020605012000000124341125226010, 0x40326052205103206611606300442541262436, 0x55305162125510231343241426044032042141, 0x116516433204232605201441306464655006, 0x64644444502004442100553136222154145123, 0x30665440363332450013061043344001015221, 0x45231312231240532242463564436306362353, 0x30312660314022034532232430233655643106, 0x50106355355461644403462364546510304341, 0x60522244226403140124344350341405302420, 0x63350040434045340042113116453434033402, 0x22140162336420235353035602414566144506, 0x55546410023216156046105336355403425203, 0x33444000406502625521546543644446266452, 0x65620564461606515556343031411101320324, 0x44135131250326423510342433550351262365, 0x15321005233623533545166412004033124612, 0x3645662561446215205362120305363503602, 0x20133054161130442125132251142335260043, 0x12352445441341505440401050133545323443, 0x3434304663436355336113652413400165434, 0x56233006231643322206251445603160400240],
  #[0x24541412654014564352162411446036124205, 0x53052003140631411641613312504100222542, 0x65030266600252203242536603066300262411, 0x24415666550063330315135665625653164362, 0x14226310521401642003122115062612423064, 0x42423431502221464504015406620514023024, 0x35546612025664163452023241234201665610, 0x55335550065062510200600211636455016126, 0x33405110326022050222264101130224333306, 0x432533650144166425342012551546612441, 0x11301313151006431561661353126510035114, 0x14125445135425340326064603052602066065, 0x660360316466145325445366201553633543, 0x34145226321026163066461011504531061110, 0x54520361114505232554356021665143462654, 0x40541032654433314556042455023636400651, 0x36500534642560021530003412612101410120, 0x31355053224634640413311140334132302506, 0x10143210021410542231105036556112326242, 0x1101230140313354452611463421163162451, 0x21302152332144341111552556635201130461, 0x50301061415101026111400323144324024201, 0x10054354450034060435132626003236125663, 0x10501415106162651513022360254551642514, 0x46221012255560246640044455156603465424, 0x53102162165600552256542556301400532332, 0x6604600144635213005655322221020616600, 0x56223063540621021064125626401520551355, 0x23503306264105160624641043020025233244, 0x22552463213563160436301003134455322500, 0x43402524455535602455216203443550216212, 0x52336233045013065046310032625353344062, 0x3426242554141235164065100431623600426, 0x52546055235466340221140526152635663561, 0x51555055112240435342164140535244232210, 0x22132140501060560664021103155260024526, 0x5564126300203660056130445464411300600, 0x12241235346644640303532215426556526011],
  #[0x30214350611543216066131332463240655142, 0x50401233503050030550260554140445460632, 0x32100623024235320453035641525621134016, 0x15152155356643042614536424600226565256, 0x15411511514251545544400620542302532343, 0x23640361622263120234452206503056300436, 0x5506110014526652250003444326604462230, 0x11113330031363564460563020113431164145, 0x36520260656444344006224004016332466211, 0x31201425362244236602540646412165212326, 0x24452550232001642312033341641544564043, 0x26323000621401642155535121423465024234, 0x24463213062200362345154441632136531211, 0x16205531552043061053305463225230405203, 0x50316640345114362551502456334265552255, 0x40260346551222622503416310110535023620, 0x2234652211022466156111432443534045163, 0x30445562354444160324254361521053036240, 0x21110132150426253514160441000604006360, 0x16254556524213300352064302462242032104, 0x2255551121652324155256200160120216346, 0x65064560000415255206414555421151502646, 0x20665106563515310244260604006111110016, 0x14013346662166353114362344440025436441, 0x5362523060613124343511343444460344053, 0x5562255316455243105600130452120311426, 0x12510164323321164531541301142620111644, 0x54101026606021336512643634246403066422, 0x3211431166210546334101131103032603166, 0x26123352116646310463256220646003623553, 0x63332615550505253166403633346412220605, 0x43265420060015435542603561243353206130, 0x4145052543133613245110416334161530013, 0x21635601461034113002066325444435444251, 0x16463300530226603063241054024321535235, 0x12522556363165103224242056633522605655, 0x61644666552031603235166546235056406224, 0x14026003260540212356656511544026260140],
  #[0x60001543345515060152200062360054046436, 0x2134204010642022165215552665332543114, 0x65535401022244144024650412306652620400, 0x4534645314236630245246212306554405026, 0x11643055433633544651651051516122515204, 0x60660626325464163253102301320116634433, 0x1013643136443010444330136143210426130, 0x65563026034344022604313260610452043114, 0x64510462430211354200431206213305565066, 0x10252460444355253403615015552446316445, 0x42465315565263505606035423421003442555, 0x22524243064226402630315062164421133023, 0x23325220305363160554431431364511335332, 0x56465666026312221066554342523211213360, 0x13326003124053500412632243601251600125, 0x53626342126034145340331015404311642250, 0x11621313145061252511051602450500640401, 0x33514431005221522411261220542262243600, 0x26542252311260211360040555560515363, 0x1425210661245043164056620036304363206, 0x43454132550605602653126026023355016020, 0x5634222133162100610146005446041163150, 0x34362404324150322251551644022014345224, 0x42160300162126566305124516551333444450, 0x2613024253255111233540205066164526512, 0x21556162635122235222141444130526531001, 0x21104340502303223014504521404301432246, 0x32200360245146316232453042460253630122, 0x60264443362355164136416624533400611514, 0x4353026311422346023460155324506215115, 0x64106234331346233024441605626032255302, 0x43152331621003535556112521136524336253, 0x66516613203125300215261623420301020244, 0x36064034255201532236011535413644225506, 0x46251245202645430002330500164031006253, 0x11642404202642264653400431061006301034, 0x2521025326534553115002240166323640043, 0x62334504230346010240264450163003350152],
  #[0x55531005240314643014020650405213423622, 0x65263053146123022120555545145253305031, 0x3455510050664515366320412665420652031, 0x1425151221460451365461461523241465013, 0x56045132213256403523615623300602106163, 0x14305233123660040165605002302121012233, 0x15516651224001410110554123005514503366, 0x55440652421540225436224600405503110211, 0x23300151414444232515615456104222350645, 0x5154656146314360133520040126310632043, 0x46506344565220531456311203521236540216, 0x35026641362343044632042613513465212666, 0x60514432226111542456164603134054205364, 0x12616000414623100106345242554343145261, 0x51556156003360055405022131556066012600, 0x63064341523622263104162433625221040261, 0x34223265555464620424014442350122156524, 0x42163410313456232124050036342501051611, 0x4134315362336442345263666562653034556, 0x31452311124141406102644600561301345550, 0x36646404565641332234150126526361206313, 0x22240503231434135321034056042466416033, 0x15023422442626241601412023345214053312, 0x25242063050124226540614530412066361302, 0x34220125335524254564146350405366660261, 0x46054032324340500645313422200100544366, 0x24666464232210145461024012605252640121, 0x2355565120346215322351246231406314313, 0x21645500656232036626032046066405551552, 0x54054466045021506061602354024105053363, 0x65063533654322014006146160206200013216, 0x26660403132642006102315412514133120644, 0x62520201602166411320412131225521134066, 0x11162442022620356426346542023321661533, 0x53313653461310206022434213326014354065, 0x54021140564460102515362346545563601151, 0x4205243413033650546554363504635131122, 0x2560063363202625605060451263453642043],
  #[0x45242261434526636660333252440043563255, 0x32063335034141213166263514005023013354, 0x36441111565213514615553201255620562362, 0x36562244522313220440256654452550626530, 0x15426421261601065240116665363546062024, 0x56562113400424010465125665302303500205, 0x45115135162352443112163323263631641204, 0x66511646531212654150151446041330011526, 0x51110552144116205442614414516054211122, 0x2500644150354601200110335235124140145, 0x21106401415146241305123315432416062156, 0x33401140350422414506222231300634351166, 0x11526032430536241066542332103305251361, 0x1410036164234452040542366443213122544, 0x56455435516365640643445446215554626350, 0x21621460214106643532610166302436436635, 0x31303654212102335610551144412042512433, 0x53105021204355341025265231362532661362, 0x32534231144556460603206463225505120311, 0x44433541626245305424140104135521404153, 0x15206406510600013130543366342224046152, 0x25154656021606616005616633121601443253, 0x33413204354303143622265055116626065324, 0x56002045332266463411302404163236540133, 0x40456234250222000454432404612524513006, 0x16103633135265633564424543215034426602, 0x35630400363661214203464430216336062452, 0x63422410011412245304030544353055022414, 0x66516440415460443414312614366501023656, 0x22131216533265430524514152434525316061, 0x46042524556332560422360325105634501235, 0x34636462040320512315254332602303466660, 0x25603665564220564211352662116204644103, 0x22330211525544463404106201666246263156, 0x40462064221122562335433006003113245124, 0x10111111000652356544521546654206311155, 0x60515102402662204355633135621166031112, 0x61515240403654126134625560260002665565],
  #[0x46315515311412100353215003603214662101, 0x50561440366034320352454201620201131601, 0x23652452142135242024251466415310353566, 0x61006544021410545456521150522146623033, 0x10306626536445242220000660314646536460, 0x52544120010034613252023442155001330504, 0x24433344525412352330435200615644306556, 0x46335016144152126420631356402052632531, 0x13344535431536003514340021052306552205, 0x63261302611631363536124620350016003222, 0x31463344301344016210325540210425653053, 0x65321250002462321120250051200500211306, 0x1136152310264232001660423610265331543, 0x42623463345043226612621213523363130353, 0x36363120665005130522336551266246266334, 0x22260044121336034653031213125604202565, 0x64062342315525054613221335202461120643, 0x25024400102552506101034054503523235653, 0x66333665605533542503255230532104241321, 0x35326143053451600633146514360646226600, 0x10443212441610153151026034431344152562, 0x62331556033246152345502121532155351524, 0x5122323246204500131055112246261403441, 0x60420366420103156611400654151445322201, 0x64502544456550522363034441034614312532, 0x25234304251452462144032540211326045610, 0x4604360356653364324420032006253164605, 0x43145020314503135551166343342265562312, 0x33653235052432613442012200643306124114, 0x44043146336631553134633031602250350625, 0x23463302550643040304444030160405666063, 0x15102412323142550364554021265323345224, 0x45060052125301343242036202443643026613, 0x51123024524215015630364424225444434540, 0x161466055221005400524325432224522365, 0x2651250442016516636542500633664001012, 0x45062366511216646361326664635160616403, 0x12564262136435431212653205104261126330],
  #[0x44303005451156151550033456365504542114, 0x30065545661240031262016215033634306413, 0x51614166160625461203646221614645633252, 0x41105103322145620660226655564151605110, 0x44662050654056601550032640436061220560, 0x50666136502053600563505440233405660025, 0x56234653405224055502213665100250225413, 0x50013432106650640442402524213552655463, 0x1032365452602601442200535134324350453, 0x54415264155040362221563213203210616300, 0x41143352546644061326400311152564561512, 0x61156020230543656652035056064505566214, 0x45614100413461242301203404110644650551, 0x61240245236343163362525605105252542231, 0x35045503666403652166126650365013626630, 0x15001601325143360302240531124664626235, 0x24214335031156322211640240161365361324, 0x31121226145405340500360033665043335640, 0x41436426413463263523014046165420533331, 0x54003056653416500633500254604336513324, 0x34264303123322362403423255421466442065, 0x40434152252565104144131502203562126130, 0x25203650353342620216266015162510441342, 0x62306553016131242161434233060333434104, 0x24266314005540505344232110550020230146, 0x40025565304235546502303646160364540463, 0x32165362066550634136444464301610560421, 0x10160503051330660241141440530215413233, 0x23353334135610612364346402132314316155, 0x15033505656451203244464202364355013266, 0x65614323546230162325226350655250126062, 0x56613514121442166415645543244524666022, 0x63513644053266134311310256306436643013, 0x4162001134056465560112250653144034440, 0x64312030055655130420051454644040661405, 0x64136004613526610433313042051650531554, 0x40643404436504326206432663062553633346, 0x53531432365510045514103600062522025615],
  #[0x2615264206401603005260206143536250223, 0x31413132242350512360654150632431302206, 0x41323131456334345156446444565535551212, 0x21166632352361230142005041403236660555, 0x552514546404352533341502012433215353, 0x31440050004613130012464533004301160061, 0x55666611302313250036433550334031051423, 0x26556042222420035036111610003461153350, 0x24321416226434422262366164640056311212, 0x52625316316226215524355661464555164631, 0x452121311415530103232112550202362624, 0x50610261653232201141132555600653232635, 0x53244055353114312305642043016603661541, 0x64646332020260361663640046610502352533, 0x46625663225364532132445144203212150464, 0x46653314650354301326003402354241660662, 0x25530101612336251603201404262620356640, 0x21344523415001033262515230511613334100, 0x22440015326362040042035236625213162361, 0x2134330224443450105621544366164535323, 0x36522124325554645624045225403150135346, 0x35665523223634251504042063600356051045, 0x25342123446145500544041311600521540633, 0x20121330151300105622331131561330044161, 0x63006400632530544144321022455530512440, 0x4042503456452105664134034064106452612, 0x1204330230030343551415641133304336126, 0x24431550236645363542601402644606654533, 0x56352564002110352136564125222101663235, 0x62160131260246402531306220243612646044, 0x14424306154624411244664065115450063010, 0x34425312363556045442525625202143234260, 0x63020435163535511104633100652342523453, 0x66365123455650055660241362432543405450, 0x33013121641461616603561536253406500344, 0x63214604062465541311122544646143411063, 0x20355630533042510550356532235526115255, 0x12420644064022230051664021336603263661],
  #[0x10241623646042141330050415055141334265, 0x12203201316445611140400215604313354006, 0x43443005446626321032264651214202063320, 0x66113412463561144505365630522651605463, 0x66331325421121301655034013262131344643, 0x1020066406035162516210401056661216544, 0x60522545631614616616355451503313453421, 0x25436044035225504436614364643160132065, 0x35423533053120535142510554203063313322, 0x23421065631500420522445530066504124160, 0x66531511153154014625525350151650312336, 0x616566112650453634363463534511500323, 0x43365063165246635014661461306232152642, 0x36566222311615160134130204636515453326, 0x42432136046013002624224646021551144233, 0x41265051610606030161261102436245603346, 0x26020565152641214426556011340140344635, 0x366525604632625425016460455322000041, 0x26230565212633354626225152335655603454, 0x54546114031565365165265320512520463264, 0x31062533122264066655342101200630353531, 0x45533012300224243033251030535230223456, 0x60620040143113312665151222311354206301, 0x4250012323356164356511056056150405336, 0x66646434146151031434333020216503001034, 0x65541652153400253634645042214560264560, 0x56331145412600654223241435150065525054, 0x55224431264140216350621042124260264234, 0x1524124506120260010262166200561162555, 0x10563563155160216106124533665316130225, 0x42443664113152346443246624404323414344, 0x56540655101620630156631264543401434346, 0x53256256451133251666004103346542533403, 0x22111302165664511432666066150251526031, 0x4236140435540265153433361204303321304, 0x13620430134312124154263252400410365622, 0x53412124610005521123343255334311161021, 0x62350366216551021012554620324065065234],
  #[0x65331404343510062210155242504435565655, 0x35344536303526440523630412454506022526, 0x2523025120045562551312002405250606340, 0x6223445245013351230420622550333330261, 0x2254264102035131506643540512124306013, 0x463500311105002023556460046356536202, 0x41665132631160510656344065005446104363, 0x66331442022341353521160103430514465231, 0x36432355031502544500352436535031214020, 0x51635055302424304433321363614242246260, 0x55146131313543625245640253400102146524, 0x32520266511214031523632042243111320561, 0x5040635615245245130423611400046264464, 0x15041060431013154114144044216450622633, 0x26531424635025353663116303305424362361, 0x5555103411562503015006354565411553024, 0x121413246231501120224600212443006145, 0x35031514240522662534241214065266452020, 0x21264244553263002430554010200024225204, 0x54332042304162616104436622350060122306, 0x63621344555441664402515621322104642344, 0x5545322650620322025066023404301542605, 0x22644324113313430530354455022565633644, 0x11100324211233056200041411412416362525, 0x66551631163620625501622445512351552035, 0x26065522366463564662152633561054303423, 0x53311165041240152206106315551044541366, 0x64520626124613050146500450604150041136, 0x56012135601035003645521012104322401016, 0x63134552605143142516654540633252146426, 0x66122323456506423401320405526133026312, 0x35046421342111006521634152264421354251, 0x36052431160056231115540211624132432321, 0x50100621050230460111320323550415046426, 0x53031156236005515515303534565206401304, 0x51061203465431333243266432161502330454, 0x31006612142424421301001145050360360646, 0x14324306406361150224663110014552414603],
  #[0x33665643333026064603323221266536516360, 0x13556254163146562040063511665002103161, 0x24246206212405301504301450054406450451, 0x43605650540564141062254244542645236661, 0x32460600261321124423564636061050361446, 0x34404630265603261334054232110063515066, 0x51250135452226314023355231165663623354, 0x36464064040602520603100065534311312304, 0x62162500615136305240652332105562552311, 0x42050324324644452532045301601631360051, 0x31331043525144052663416034400316032423, 0x20612211224456024101266432056365515332, 0x3311561503251625120364312444231234534, 0x35062015135135646646306124240363442114, 0x2623116101624322336340504624550332621, 0x45533262662422164112235154341216651063, 0x30200155651403226524240323166251256603, 0x30040624134166561236330114100323356135, 0x54322316401132325255403322142502444432, 0x64010304206230415644151602454350533354, 0x13032262634040414441511261660666212220, 0x66604011135224525411416535440261213124, 0x30111411245301425366625131656533213445, 0x26006464251333640660543452501525262562, 0x62063363630630414306553626153434361243, 0x53046521134110432153065100331303065602, 0x62165655124041016046616113246215541143, 0x65614264315626613030310616305105230345, 0x36416124251133546014543051511632466005, 0x61030152166240260265253426022226522300, 0x30045541621062064424444400305351352656, 0x26260414041623636233056145546345234665, 0x40151655150634564362401225064250011463, 0x2234663312424564116506445416042111462, 0x51514234602504643206020100032315666262, 0x34340405463341144226625030421531534022, 0x50430620006613352000561421554561024364, 0x5065050133210355235416134613141206204],
  #[0x31121264332320255055432425162064523202, 0x56014505646524211641542626002136441044, 0x64134552405103643301123022212621341266, 0x34463431543254421566663346203422512501, 0x43400024041165254641342406030265650123, 0x46205145665263064135235251056655114066, 0x31313646524431524101301511023403405404, 0x50364541460315054555324346562345252213, 0x36452601466053161456502004623353203034, 0x66413110304626353101065120112223110631, 0x32125551405046400510656651326412613230, 0x41143263233412540410315056016406433012, 0x12022646353041200010045163565300132220, 0x30526150500663434664023446405455063234, 0x65663353402123360115114212103600364644, 0x32366235142451266501422636264002520152, 0x14352613001460535641122322426554220303, 0x66406551635463415524460605264630260522, 0x52630056011450603425660601454136451166, 0x61306412546032306241015442040001650563, 0x6441561601626521136215350305613345110, 0x25352441201463641626536332351003656106, 0x63113661544636204265405664424155645250, 0x46523136353231050034146344362324246152, 0x51406502031412063120540442561016262520, 0x21506434155141143516222124041344213553, 0x66644260000413521514663543113232364210, 0x22404651522036143430424126240611343236, 0x45522021216306122003313056106641024560, 0x23635100061203020333026146406062046146, 0x11160365131622154562345213111316620461, 0x2353343213630203662364611250201301004, 0x4616131466654316215135006046314360633, 0x14400460412162201210201044536111632112, 0x53545310566551542365424546501222124656, 0x21425164555116161030202642251524105661, 0x42615241552340050331233054540506360540, 0x44411343403621362163646550415420554616],
  #[0x51503151425160235616101622522546551311, 0x46140005254142024420105142341144232616, 0x60135610361030530562464060560430432441, 0x64331551060326414314444065320255213036, 0x53300553031166366604304553125632046405, 0x40464345616121052516352314663162625531, 0x34022654632110215040345245556021012, 0x56153326656256610262323126350555142526, 0x34041030011324036442453501502533536422, 0x43255243624034302423544461021235632502, 0x60645451540140134620561505061452063543, 0x50460565240440640536300344121322203122, 0x60164113115324055044164242623465450254, 0x31164114554110035603130511521201634460, 0x5355546131146535015001516435343330523, 0x12332415114200220602110161335324320043, 0x5152423631030623002135524424422141422, 0x26533131320630360653416062143244635434, 0x64053620203304134426636554663450535642, 0x66352032464411255502366420504116614251, 0x41166024615234046620156054404256441162, 0x32300266363000516123130463451551220522, 0x30200421031501421152053044024536153262, 0x21465161655103640515632503441536661241, 0x256051325230154633166460115264645423, 0x41454505105504251250625626426255455631, 0x14010324203345635622203242114464335541, 0x60334016643006531651235653362626645242, 0x40304460034512326603252526016635623556, 0x55320103304332505664065212646101412634, 0x2404122430323626142114104555042514042, 0x13323222353146352323320610616355552505, 0x54361433520065453044365626450342466335, 0x33023330155510446640425663223351432562, 0x45204004542141220202652243216434101451, 0x65616645532520166133146601256225352555, 0x61316152034261346124600665244353434243, 0x20360434462416606340432630564521023542],
  #[0x24402300624005311064011552123631321336, 0x34144044635052443051561245233341360020, 0x35154601634453642360144004544051463005, 0x1332234116230615442615536305564565655, 0x40244112634663621533010501104015600212, 0x15346464441106652510133522356316204253, 0x61366263366051206432521205232325644453, 0x63601111665533221513500064110524042003, 0x46156346206136413511612405100411044221, 0x5425216321530563265223346044343014114, 0x64200243206050605425522666140023502505, 0x36433656153345650341024300025353516605, 0x31046305030210614100442131441152411400, 0x10161112603202156133031425111201563515, 0x63566466306040341000115343213634544661, 0x51636524215114140102601223132061555424, 0x45532151416444432441323005164634506446, 0x34503326051425603331430624106013502236, 0x56662565361516460645251154236166654064, 0x14225620253530025461513443302341646046, 0x25610025466564545125442150303166266421, 0x14050465321642306035655361563256235201, 0x32114032325614120326123645561430001366, 0x22111451335513024600631516632214134004, 0x43521604355646625316002031231542536146, 0x64510654064203612363311066513605242335, 0x22046526012264155536121421332466210210, 0x45450462611616306061522002506653440251, 0x40214651621632033564444102333506030412, 0x44213316063505436664663645044464464000, 0x41136341500304220110466021444554410013, 0x43200416520060136425230550444542610542, 0x52230525206236256215653332551535620465, 0x33440443042341653364016410400054633654, 0x60400160015551560251102406601044312445, 0x6362453563446646143035461535614201500, 0x52010363006233361333262456102455440545, 0x45231530146452634452611550645402366630],
  #[0x41315316212120321362003103461445146241, 0x622206105501430452134403645045423022, 0x32206056110315406422602410403055650055, 0x52616666625133150630644435256616066222, 0x60125153044052405064523664240006116052, 0x43504625134012201263426544512305160050, 0x46526416616022163322200106403235153205, 0x65366633162643013550322556332064256523, 0x50265541360513046360130066620031002060, 0x41562420105602223000434410256555345616, 0x24642335103231324240410000015030521625, 0x10513636553454441456631226236210365440, 0x64216242523446166464560026241324005056, 0x5665231626433450453134250524001016466, 0x64145655333066343544544330614344031323, 0x14511066326526310116452214012221226462, 0x34454633651361066561423332262421364253, 0x14161214325626225414065510250435003611, 0x63435103325223462153511424040421102054, 0x36522350516252660133511660346400142143, 0x30256342066343600266344462531151246021, 0x21165462521514404521235065450502606162, 0x55413560666332320623111334401142123341, 0x41550226132155646043105611431526024362, 0x21230052103045613366215023220420212011, 0x24642125021652422222226121112662233362, 0x52200244416324223631656301201554042502, 0x21116354101425556315453623153243154514, 0x31635162014354533250161354462142652435, 0x30464066251145256645661144050300422651, 0x52336131456240656040536334425430064056, 0x10405263624646663024455043604153216641, 0x30250643115024066663333141441441532021, 0x21236656106445634311420166251161001410, 0x20316215340245235401224620363566131332, 0x25563020453551251432563466111660221443, 0x20605330144356535462645505426643021062, 0x24613135443502140010510530336326431565],
  #[0x55505434010141624121242504436526534212, 0x44165464053040035251245612414024332652, 0x53246202332204150632162142244033663413, 0x32604242034011443502452624065665553165, 0x3342121040015526546445101365065252664, 0x54254361060221540446651324562310331431, 0x16112605652520131450045036016332611021, 0x44540205052102214424212643430361601163, 0x54215216400524422020445450241510155043, 0x5321112546530445236522443014501522533, 0x51462320210414063044461000240441360046, 0x54026040451444441326106655264451625546, 0x5341462633266612136513105044411040650, 0x2661524055503100531664324503206623064, 0x60223300030554446350631305412061235252, 0x61101011636451035135253365241131551060, 0x33105322265646142502110635226141016503, 0x45266533412424236155425310650210310326, 0x44154363634553250350551521330265332060, 0x51330465412342555161225053031452432256, 0x5021340123502246315525566660510304010, 0x42525213552631060313012421462540241505, 0x1411636131216530034405125102434256553, 0x2605360253542416303643654236662241530, 0x34642150245436330501215156426213610365, 0x30513346040241652610261526330315543411, 0x6450600640656136531201310165210436600, 0x52301256065025331365054413024105030353, 0x23113353205262143254660041063265452132, 0x1431635162011420252514364203155454621, 0x51046231241452252242326362550131005262, 0x23004416301302400416546042124125203334, 0x16110230325641444550053120300023660615, 0x30331045405263346530661632510216553202, 0x53462550014622661110656422046546313053, 0x26636163466315013221301154324250621415, 0x32255265534430406156204361633031163366, 0x65636223451262031455362005350153424560],
  #[0x26230141260610133344612122022026132613, 0x35121232553441116512206666412060052423, 0x26041260354215125400115001523062424121, 0x34352416633111141056114445312500321104, 0x26056132263414224663130613246010112255, 0x60625366403250665366104552335441234556, 0x13524423153056424261622345352230313234, 0x66240564411465165300361212014435125253, 0x346026525306355613315316460513206300, 0x41014466012012024656541036562033125442, 0x56636561231311232345316103110230553361, 0x10244130553160226110111434554102505246, 0x41156333334660020432530150412105254464, 0x44664625422440244543636302546330120141, 0x44563231152602166122545662420605163435, 0x53655162416641454502426410163334404633, 0x14450622165461233063355143010536504312, 0x46062525025341143442561150454315060306, 0x32103246110622022145551433566151466510, 0x64351216450132646362404614316662041521, 0x23642156006054215604262616313003062123, 0x63051166535420336260124136036453215060, 0x26323660665130204341116541655403523350, 0x20635360321316431026050410045431056620, 0x50461526364163251052332623344332551121, 0x626060513454145541540266531155125316, 0x25044513604103236313423104443161362031, 0x36434141302624452011036533403066332241, 0x61330212606503446552221165152634431251, 0x13041315103562362132624544541614066632, 0x62511225525204040546521455353316062232, 0x42401022622561163030234000025166635043, 0x33525004356633506032611061104021630216, 0x24345552460044346341216116064552124600, 0x23225040316656062102156411310261236252, 0x64531512131012004405432020145055223015, 0x11606310165146204145260425526400431050, 0x35103660325355416406504444036163610662],
  #[0x15233043554533351266036452602105225006, 0x16235140053055541600553155620042641301, 0x46232032550106615422156126422122540603, 0x30133204102263510003552101053145566635, 0x60444513146162624655614112530661513301, 0x35551263123006451134021533363020133502, 0x34421616635501502223163661404425525463, 0x25244564602304130621430022252343164342, 0x42142160145440516365244561656021011551, 0x13666216546302634122105205203604244225, 0x4206422053005534142401622642011211203, 0x20525304502624420242421211310306423242, 0x33621163366401426326465252365065305222, 0x33200465454511126351504051613240341346, 0x21213615455023063112401566403315553130, 0x65522661204040303412346332326022526413, 0x60422606002041514204262232405264553225, 0x66266352422114321566605110614501612355, 0x43161664512614122611262564420153532541, 0x13611254632021334243166220032360415163, 0x34556343240352201156326541424521435365, 0x61322104246550241063426210462152241253, 0x25004111516561201665246111500251242303, 0x62360256445301440003411243011256643055, 0x56211453624604022410364314516103636043, 0x54241431253355502260453343033564134652, 0x5643335033405335243132320660035106516, 0x56324140606102131250460502431465001111, 0x16655220144450024624464136446336415106, 0x15332511630506213341644556560362466443, 0x34415053335010264165650416325061650204, 0x42133226534636530665300662233320454422, 0x41603516312302254256616255510164566502, 0x60544451253221323451044366441266526441, 0x24331520050422122301626350233202422551, 0x60355363611526163565661320652461536515, 0x66113422655454060550511314000322305206, 0x16141056652340532533111016346651414006],
  #[0x30246023414230531132025601453166113201, 0x34346160205616305655465323034651040510, 0x44316366065624452431121444435543142642, 0x41024606250421612365565526535501431336, 0x66222005134114243500626652563505301234, 0x50535252416554364146552262366042430004, 0x22523446506654432402625653505246545564, 0x36121264465224011346211643135123302505, 0x36153053465425512426405562040465610553, 0x43354253511236115322004334240503364044, 0x51116363661043521616221440443330651152, 0x14330044535154413253122611516424415325, 0x20020665445622202245163306431515003605, 0x31104606460563360334466444330253121345, 0x4243603550141145233655350642440103601, 0x41503154232423401650465023623664152150, 0x36566104255140624004504030254003651544, 0x61634536630664005355646442415402031512, 0x55300256212556010535522225554422165130, 0x56023141636343315131232112632515530104, 0x23603141522634266221004544610265344025, 0x62230260520655410040163021600043335334, 0x16550564265665264225536630343030505614, 0x46005652043313521203530030226321535243, 0x53431050623510134552201535362122502215, 0x44205253561651623522516011644005506564, 0x2510165153162044050103434355121623104, 0x12550463135542406002212222656456231355, 0x11465145302445500456202234035456222355, 0x14310153552565523606135314540453534615, 0x42315360254611022305251662420052633545, 0x14456556453654260665646501000342204201, 0x11230666200644133355611466643110263253, 0x45411650356352230521234652262105104142, 0x13121266665250262615205565030456212330, 0x66205360530561150365104325300265153002, 0x24233033636511356251611516031405264434, 0x61545424265431112324023253612143034343],
  #[0x22313132665432550654303200225004551124, 0x31123316454255330203650155163446123102, 0x35632040120331521420410403231004131266, 0x12512213534663145054140214230445251554, 0x11303563036035010440116432403335605123, 0x55433251143520333306236421444646226552, 0x60553645033230211026541514665142060044, 0x53601630360261024122350053126250414255, 0x25230566535520416243220016135561362132, 0x1333213026003465364204616261346320355, 0x31430455321055351140052512214161005110, 0x51145530231251641664623350500300265162, 0x46416000046036216554151364002426314040, 0x61643015611633463644220332114446511036, 0x1240613461404561436662122521621202105, 0x13450640640612563550166024122266613042, 0x61362320301213404224666665643260431346, 0x21511161403135311024006215563434131201, 0x46052365440263216630034005410105200513, 0x41221360245205323162255123634015162462, 0x31566066605602415022416023631416640553, 0x45660613030563054515130252434064005533, 0x63314654263261465522052001662153403424, 0x14546502651131100056425545240436440306, 0x56226150032366542223233425322643642315, 0x11434202466336512256542006326040013433, 0x35035503625216020531056634362625531365, 0x61253201563255545324260614154203433131, 0x14063602423234030106104216433235234405, 0x46203640155516260353056225041066440113, 0x52243036230315016605242020650664531230, 0x30426045142234414441255036045445611656, 0x53264043215135153025161004305035510631, 0x56533102001314251561415410652464012062, 0x61420522666343224124102060262025650231, 0x32423635125206522502440123243416366312, 0x5331126644430545363626661033043140502, 0x65421640004063630030522013546013406530],
  #[0x62663621346146146103235463263032105461, 0x63052550335165056561341102022240056513, 0x31263513105062515450455610204416413156, 0x5612245016666314123105512254031012225, 0x46041020044540016406013430005460422305, 0x14146553335104005465005426542145345161, 0x44056525215534311626304652405400006340, 0x4454610206526360326533240051132353222, 0x54646020636142645413546601325512513623, 0x6026533154554042064640404564541230335, 0x15410200322060310625024300551546241343, 0x26664250444231643226621364140054406344, 0x63611151504552454155400665314032316424, 0x62026412304401601263551020023650100624, 0x10253235405203031633621325650551363524, 0x53333521202056514221044103150544534124, 0x2460622206464342555251120524352446656, 0x61620214255605400141136235025141633115, 0x60234302463315515300213364116146161204, 0x41635126405444430343345550652623151552, 0x60404441266324023041634412460054450546, 0x30545026206036612301445156154233664633, 0x30154316646556561610006634234140032164, 0x35512003465664266161515653162503440616, 0x1313232135151202432061056203342250044, 0x53112634435421012362511510504336135401, 0x12206515260363063455305241525163465460, 0x53053202650255445630055342613234146446, 0x41210512034556241135064466135003162316, 0x105323424640431516620002212222403341, 0x15314663206231610240650512162445425142, 0x16151222402645100405626222616532131165, 0x36112030462041302651666200462116555614, 0x52012352522400260536566346300321524512, 0x31420652143304025443152116623135533425, 0x66626340565662431034606061346050625564, 0x6220244514665612513461130544430625443, 0x12603134444345560631460026653222366242],
  #[0x66341124334265002045330444133102121541, 0x46320512050436505012462252122250230225, 0x22510014236561506605102103435363462365, 0x54416014253525005214540110401440050003, 0x50450155634505543226104005243152111526, 0x20066535425043254462445141110052516324, 0x12152433214416631430452505604164130551, 0x35045625104063665640233031646144201046, 0x25431513201164264325266416250120245044, 0x40633034065543002540116332544564646033, 0x61663431214451603536546524530013465614, 0x6206232000545333440542655413540041403, 0x34424232665232022343023511210441363653, 0x25322325435012203133505444652624244231, 0x60344311461031165334344112053632642010, 0x24263252012565265522026412502415400350, 0x22355243266431546322662034462510626413, 0x66530215342340124422561445336023134134, 0x42621122256250630016102520302053123653, 0x2313360505511301635125256114154601332, 0x43606456160103366163626663233433420343, 0x5036112162330565150635352325235012241, 0x44636032151551163203043264526015204562, 0x51462626505110305005364664213435555146, 0x61432521636266025215612640114052114421, 0x33442330113641553555341265554121156632, 0x45506031151423363502651260210033212604, 0x40351502560346324103006255451426355564, 0x34633520264014434106320523313636535101, 0x54151221634302123013463650404533142656, 0x46344636612661123412546513435602422066, 0x14365306555050251536600041500625535026, 0x54024131434210654441025464325223624010, 0x5021030553464645214140246354244030310, 0x43542524613233550121335451001611043323, 0x21110253153453661266464046232600431522, 0x25053654646465363211603433601553154032, 0x12563245414461626604602341142406502344],
  #[0x53432226300014302354530454466436646406, 0x63455402325624400200131456055415153544, 0x43661306041503025054001604044665543111, 0x42635225605115113150240252141235233652, 0x54305066123630350003464601433133504116, 0x55054506223052126444661242206163264232, 0x3320332533105551526146425140525102110, 0x25341534364026532513361653060601450552, 0x22016220154036500551503415666356040612, 0x10363251266261036033325135010201002435, 0x54451103063113100446235535315261220655, 0x62133141406366036052064246350630444360, 0x20301126503635532256054046416210534626, 0x44163543420505642422006546503500360125, 0x41360143650120514043231136305611031551, 0x4423602362455241615251316340235300650, 0x40606633525066012164602126325642032066, 0x15011346445130335144430344464415260444, 0x54632001461231216562414444341413060232, 0x3262402530634061440243246120135446152, 0x33066020364201461251003544650363651063, 0x56455465225603134316130110300243623650, 0x11313512561416425460320130615534153521, 0x21644042622063636332004220064541224511, 0x40412562166464611211526641142163545053, 0x3331124346643506155644444560445410446, 0x44054656431662054033325540155065522366, 0x34015426035600620316106105352446131540, 0x24616021546601042040210356666256264254, 0x41054621400415544604231554050102544524, 0x6064414621336025620203453230432141062, 0x61201324064042424110304434252534366524, 0x60204001504356343461310055605004141234, 0x66003413110051325366001612600002614251, 0x14511225523625145623642233016156046034, 0x11651024125366065103664663320360535234, 0x42102345022100621663300426420564404160, 0x65114335466140513436443326134106402161],
  #[0x313235424226520211050236405654306423, 0x1156634105613320625465330306664251105, 0x52121563555146506203565216312032310133, 0x32636146445602620466434652162216313333, 0x21525204401214014233406136316310223365, 0x54101136306441003150252540030413604242, 0x21115652515134432315661225354431412646, 0x65423332000256655255065060132151416661, 0x5264311310431611540125024212443614213, 0x23300225101220515340030610526266114631, 0x22156543423336156422203115100211146550, 0x66300151622360344061654343636614214100, 0x5550332211663154614130560332630031620, 0x51464333160310526166323534600056036466, 0x65254241012121134023401403604423210155, 0x14335332535521243153453550403122430255, 0x14260301260601405526022040414444650343, 0x51400240251143402156235330114463302343, 0x32511613255102215010036621552014141250, 0x42504315214144254132026065031043263531, 0x2204603412224010400342464422441014154, 0x21034656531244446232321111232456260661, 0x61360310400405013143361645522233640266, 0x44656556211102161354222511333436013533, 0x12325240660163063130205244251324064142, 0x61402606615560610032606241251425201004, 0x46546016252300424035126111565455553623, 0x3610612033342131420454334220515310256, 0x22114610533013322146524424404020630411, 0x62453431400534350401355615604051402215, 0x25442125122225150661340022146441233065, 0x66111324556245265432521522204262405120, 0x30266162112434653340035234001213002305, 0x24313645136043110653422646121404505341, 0x15405331656556631210432354032512105131, 0x12225246153046510005204660540100556665, 0x44544455440203620526350125560043623414, 0x25542136640323545423120655601125504150]
]

private def sel : Array ℕ := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 201, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 287, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 373, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456]

private def WQ : Array ℕ := #[
  0x6451365165064134522304561610444112044312543304113655506616003154116636352340020564164662310362052213412345601005436346024324514611246454132221366126613646201002332362454214,
  0x5356133451660363154465411130240240405641030423243433026643614120045543636661331045243440135105640126656123146261105330215552034450110344036435361512501061226623000131435531,
  0x623530520526564356255314065422130333635034211245114255225324054620056340023064300616460024423045616110335454360344065561014331531502653166040544404355514240444231531054612,
  0x1345242266031363362053131415012620635066246016254023560014261563444405133622662305514301560565522106515231423012055330032301554121530330342044534131500542136341513331541622,
  0x6150606642655001050535410106652450440623665644631523105404346316164620321250031440654615023135630651523206323342261343364055502336413424333304360156654503436660146222013315,
  0x4334113345610556332053035302642364012005645446103162161512435366344626612510561300663336064153353406402241151050065044503253115221206443646530240452556412312655062515421014,
  0x650160363234453215103234136601561150563365116132066552365663305166120354013044455142536524011364301236465220036665035405353113246104034534420466523614222320210544613632316,
  0x1163654356500215653146440665632525024030421112626063300405202064255324236644506626641226216640630200263213231035014002110500500145150246413552526051025203022511353504256550,
  0x5631652442463521211536613440110301362401403204131340222664342421543234342142305105014413013626345352254642026643651165520353506164135513160512026631336462225430044420506461,
  0x220411110122505202261062513025621161303562610621015406550002344414335360555104535512122662451553350232202140013230263003020543453501240114634040566362634526535610154612223,
  0x2446101155320353311250251155315622555635550143234331462413503400303402563314641530202664006054165504111516054443316032652106553642136205052660654404203115631134362134603003,
  0x1631626065452013060652215530026655460452121440616344005042665222124562443620002661646363100306112110233314600264240530610221262012336605600112413611603620005125042611144043,
  0x6044561162465405560221314661230011026151354266015315233562116141231030555314435312226144406241423330425641023103634562214342553565246215520624336050205003501336202110063114,
  0x5636400140222412365411400061120534123042302326236033425551552522536030036126614601004435526124522212144233545233066165525256163563604142411334640203222615643234230260436222,
  0x4463113461624135043412126226441420016036502042302442553544000451614113360566206632436521631566051503600652315566053234562524655506404453334060534130005661453653100310565350,
  0x4536511214364463513664601625600335444161123634062524254522545145143123363502142263435603440214622466305021032535310360605524444566134635504454646325622220400503003502154555,
  0x3566236646544213203054655656664043413346356523010043135531306215345264336600042225533165154026505642250266551246351361500555434641343310563063164312434115331665005462336132,
  0x2004510646656263425104311666343245331122466560304315061640566152120553203303061620204023106133315443263636250256060346123351340065221345260112241025024416023634133022525130,
  0x2543141620342362131233213016041162020063544462550502200564526605200361330532500231610520242426600263300622365254431001615431015530034655322153610145562524111005565126662441,
  0x5000141163405623211200405423635134512650021220201165626523300412334636435541114521044053463254055442533366033213123246130256361316451166111624534015231643021366503653063411,
  0x2246465336605030630441100633324201533655323062465612565044625550556442433466642633333261624145142125525650545565431154336152631441541301324516004215466615241554640302631446,
  0x4040204412212534225013605226420161632640144600113023603310016613024503204300113502115100533522614200126344354100610503542101356460125561510425562043246566252551146202332630,
  0x2452602326011542524633355500101155430640552526201444064531441313151045502606616120614630311120115445556121323201314554440430220014654230262001406440445065334156360661234622,
  0x6346514230104055011224106333540620266035402522521362613164561423204606515160355661212642504160264035412121150426311043113003162366324514361352102561566551613314666464114121,
  0x1025645142220663305053636633651221265212162614165102623616325345102523563624442155035655111453323212031226431006246302600333631455413033154340156513550255526121463146456165,
  0x61011243254343645130043321564362505242105353606364110451535501234653020535160523624336465455115044606120624410562000520021436636043262646212241043043351436310251436103012,
  0x4102002354105645401212540314212610533026420464360002142343022123261446232120252051440623122653533601256643033202360456061250010055503063205426212005216163241145621010012510,
  0x650213350146323300533356000010564304603430336253560514430632666103500254415266450342302244161453541033312434222403130551116331551033002044561656211233214005105346505446244,
  0x2613313114243531342250032205136166450225033542455310314433201231050612555361541223415404332320014103440550606511511165412641444546324101053432560151236013330311624201225056,
  0x4262545604650262142632243025064521324260241651154066054665152500231651315246222602603244615520256302423260412550201361202015425306115605405025562510032153234226051261633150,
  0x132541222230412511112166050023360121341142354013402021526000043106401256300043306211200161154423633553500336105354252650361506302554301613624061420100406561653251635125145,
  0x141063366364232564162416120106310420334645163603044646510152440031636611355563300215220152462002006040535235035311331061205614002241511224125261314415321125356650026316651,
  0x1534566521440301001112351114121560663312654663322266542516565566560415025160164440411363501241116030664234666643433354041216036251615100015411152132214610231002550111512515,
  0x1645556336316211142353401102526434561326062464054536042411564614020560365640051042144636355462622235243625010232000515322024560452444450612654303415120321163660404424050226,
  0x1233055450000532661661130320123540263512320604512014616320365456634023036360634221320455241633360116351246363231551062633243004221450354302215554654265325610155135041663243,
  0x3162655042145445125306455234500253353426512523012342432063043202126361404430151300010520326441641045210641403402214332344223304453136351565525054135560110666615146005245451,
  0x2406043350332506243004030264214604662554242664506234414021510400540262044432242623044146514245420165033030010424401314415056065533426365611241202644352255655520425544632255,
  0x4033325366643355132334505601014613065531530651064543053223022452541655515026165126213262632044366015330045404155615346366026014353464065310002062261123326135565531565233666,
  0x6152124441342030403402204660050613525254250163542034665236165643055436125455306351033312503356044654064336460163000114131055011352410251022515246614525045024146253136035205,
  0x350416150641531555151213256613304013530623535632132363540043451002445412404430553130143562516546636144452646166513461442525301164624021242006114153224503454212505132062064,
  0x636220626256120353504656256566341454232345643123166615341204106402141412150552030045250110132352445052605424610654032120235260605010121545256446640131026601510313162636441,
  0x5313306142556551036111246455143020516454210312134121614666312002000440236500310600563201102561333553225435045215053215303402253115651552263104315664511053532154025613611110,
  0x216456135144023160232435522120223010301515456452033204011210356003125611643264122565330201536352155005605422532163152465340412061266002062601450524000022103011611343646405,
  0x3635010054153651343364153505430612225055154254353425615260040434324323623625144243425540352625413436604624061524340536206652011630525552505000215625051516235522326053324652,
  0x3362231656344005135633524245003541151514125626232560466253530125665652650465121355143230414156415554531345335564130564442052344352105204266131215124355246201305504424202144,
  0x1636251115654536500163616423356461201243622636045403652252332121145125214221026250034525424515350121316233320352452413142303602400150061660403313615461366525030525215140460,
  0x1514161120642565306604445151025015266400103550143346635003622332625331015462262463133005421254442502002642462432643055043212355001613300163241240300532302360133046331136251,
  0x146334511556362026402462501133045266624035223052540315060252511352551152450203104015302523626102300005636516335306552050611136315510255653463635652462034245605504000462164,
  0x2644446225600203160105164621050656660456100552554420066304052464516626045422405260352102061320334422015135004333416216245520643464236113022660304520624164664344151616360134,
  0x4612636010021562325532042121340156331010010663231412115343163506060640165424051360200516041521214344005346045315653346341252341645311510604404436565363562303111441653206044,
  0x1605032603054403366223450321412501654016053500606621262143116615552413656653104463550311304650656644602163416225056453422622312541554431110515155540543505443321513465325055,
  0x3552166136536256340133551114643211535256443135115533236405644353360451146122321521623441562052115463413664551510452451566150423165525551414124336112530546653606543054543032,
  0x211300001415104130100344664620213436104035054351512154605114025600153341306312023604212105054464434406525622642516233646151323110321133636236365545240033440206654350613300,
  0x3045626461003020440430502501412151356025303436363645521210211105122344624315663314341061166403042036546646501002260662320333150002443052265320004212621122221421415530214621,
  0x3213600656334142611532614526130366261534363022524245266415116444430125610311432225053566255136636045151013560201352166056264433501236444141042341040632553616515145511414406,
  0x5220410533206632225435264046654116324522100303111201533662204522005221505161504633520550161314112130301662643431206522510664432421005425130125514633660261164463240366321111,
  0x5223523260330426645354643450354333531426110262045230464511110010313553342152616021460112032524332131223645563412566451422606021062241646266450352612314006465630256534066456,
  0x3460342450155045305236643622056415520606135112215463002364202122524253405103553206456430333533513046042102156254125116605020543044454254435011243262503233162455365600226033,
  0x5660221263362663346613526555064643444054656162010206114645064324430300653556163122440366064444052462063133220251130015545231602332136616063153462341123206404406633006233052,
  0x6143441626512652613306026652405462656420024641413030154135310116511222135004640446144006653122526050353610654413433320615524132423450641004641603015614640046103401264044604,
  0x645641554200105564030232652265302344564345024054021213612443302425166503462236465243544244530462114261242061234332436166130511500333154051233445316512065202065303116426065,
  0x243540232123133241113612623156624302146035440650464513151300006424252213640223553662656035126362112660232405534042250126064052435335400326515513032261246122634653315463616,
  0x333506421000146466010132015632043102630642323311455250562044430304101211611606115236042550535314510314334515540201106552450355262106253551443450323141362033226350204206351,
  0x360421003601404065110436545062462012666625012455121036051655240322206312253641146113241102254643114466154254233210342442241432100222445340522430513035644303241342605123031,
  0x5333502115050505315064231034011652425250520632052623243034624034334451443543442022521113203105224145221435015251203230355164434602516261531425051435333203013352025464150425,
  0x3310462005300621241052103233121364430455224200250321013516001202406660663646064622564343442200230233055332005625402644032363254455622603005165123423613353216056334303024541,
  0x4512132010063044352643416361224332656624135411102566366540014233062014300153122205664202425125360345555401465431563641301553024035643314052305564535523355042164333524212531,
  0x2063442331451421333215455154113444626456162454156263320146641151162005020363015000114044635002212251424551331602120315032560555410152105206355533155460405626342153030422125,
  0x5300434536321160351215425245402053400641500134235653534256101262234211043102424061643251241505546566302116644412045350315432000206131555516650420040555352630132345131622005,
  0x2125421512141330066101101006354360215664350563243123136203530201126013553424444600526442365265013403626633153203242115463145502223366346532636623311543405630150415605506625,
  0x4344640056124116331525351400155006400150421336545165215062432353345355443226550304666053266041540266333232254626000301643166661555022460550030365331243211500606541005366024,
  0x2515243413111654413604626262532266205120053160631443505226550036603011612634014340235462654362554450044631144622051261116516655550531633455213121546442115502504402540525421,
  0x5665653365103361431026436604250142336322265262462530526060261422301635132035036601334664015233016503550531225210315042354146312644055044003530264360254103020504316225425044,
  0x4303656564240640134102210305246310151544413011002526230264444316121346016623163531055160535435215356241250640456203531220235615416152266406120561113015341126540400255405336,
  0x3161010442635204116441260054551500612330622105430310315045266513066166636432331516012521542200120226555213511242222642461353533530036316504152550505060105404462451336150360,
  0x156612032522016533115245165220554145141332222105315115025441650235055164410311632306221540435130116136200411324516144164442321551113561200666640200122106255145632303311641,
  0x252153621415365546440162123006612562025151220125136012053101164135354202666023153163223515112001343010220410011061404212252226543341650241204306463065410531502541465030340,
  0x6115152123303516566004314315003562204463624424141344066443524562062645550321312465316154413456054504410452646620230025055341055513500133635042362131310315160563336161023262,
  0x2525232334041405511513263100266164011266314260225321061156540410456451364222121005663433036240424235252414020322613311465163255113265233402016445100410636435431364222540411,
  0x3036545660325503160014222626243632642640364264660335551443656601450643360114225612515401542341041125234235560210356614543543251350330255041551364151066221131256006040201521,
  0x5563360356124333560212306061114203512145406202132415253335635300211101531462414055502150663454313520532612613110164316563640003001541643605302634106434646654220340333415643,
  0x5211141050305345130422204522031265216650066604401236125516265443311112211466604265130663320323053011332656512554500054441604425305531505232331265332153136404343240211422601,
  0x5015616254432352543644661630511061025404124555143650644152345012533352030660346604112015561032302252260242162163542401320064334423642533164660504656401620511010303300435454,
  0x2534143651240426006562436126601225350405110634045010422460331545152132022556630420321216212603605322154332312654415341216160636503661114615634533320165205526325344530600143,
  0x4542633301646605625300310500465061022020251566100641515031510141460624552201625105366034363605030203405016645022050052615602261526151526116460553360463522604406545654342556,
  0x3265245162621400556100635550025633422164543340636233616454002510563136066240243462241164650540241650445053265653054164246314035136161622665050426006464541624316434132635503,
  0x2435441655360220504222131211630160641410645354164665011465551526631163056564035250641352262204545040034156620332415540640645214200312603252063065050060451040356110006121122,
  0x5561406052552320604552144506661416264646600410240120516151342356064511614421321522066023560155032352250514000516350555203255511000232013532153313052426231431402502234235340,
  0x6010611623234300443604501430011225065135302532406330514664065504136612011244166462416562640455363451554310111434365211366022525161416123060530030623250243266061302351026644,
  0x1214563331150434521134621042205603441015660154225134350506202436042235352355200652404532454231565161513423445430053325545164152255545201102204462303201614100056001401025232,
  0x1213110165264600246060334505423345432606246401415650055663015252642623534542156414100243334234654601130523640531026444325204624440104160464342420044211022334124163225666012,
  0x6052342634423163364506131632224235022666634002160162061543344023004245553023343325522654355024545034425363411151124546324511105644325634314133311002240666164310011022122543,
  0x6560336340042424566404361324006406514066200005031124441342441505245340600165501611505626616310152120503464233233152664511460345541103524433040530640522351352362415132136352,
  0x3132644261443602226032305640056232052366121315530253352321504422325621053414105500403341502213444106442452635020410344050366634556035161141205464401640134505453401555520532,
  0x5062255021021113114503354431630435006220102042451642031264663541042551016602253132055502664523354653336023360026501253262361104430024535144056404035034524633223420663100504,
  0x2046654065345453322612143515615031611042043103613562366210500556053414640115406363566634101654023666323360564665606303456330323411313402525336153400444166664206406215355165,
  0x4311130264304546550216130104042015115644635601612525303104340016161364514304401220213106431406531334144102522303610503003325612220060661632235224105443412652362410105061342,
  0x1134663563022210265615106202453211134446132424005121610635643223113651144342221216402443501553013550333030552653055064016433164513216045044162444164650526350334631215553210,
  0x1423310415003060030446452302211421621166314422231660023512034645323105466306266330043525662110565223606556334332566346223110141414342000206335424101315132132513603103113013,
  0x200200252036242345261662553563302626405366542253402136346453555412212241430145443065033463245333641365546062434205462246422531361015621311556522011624200320401523033116054,
  0x5256043154231340430201544521602150030215605622441354066634304451120505514253541033351663415043626253260256016606010264406162203455361160201005103406261141261325512062335136,
  0x6330242335063144635331655213302215415652633423514445041364200431305633636553463543514102633552153113410553251444464133425204416465454351630255113651563005031540614163566066,
  0x2036536342033246236530336136051332540435122233550052522542404436641352511150005534305064332460412163540213260521164354523462443251404424111066514304645042426232501214514652,
  0x3133564564214416535123144005516431515264113545205334403256320556240040361030220161304163136503653406614324550134664100124253151064162103261503140205232105136012250133144104,
  0x3410326612244052604266542002652423302612552106252114226323324552536236406016513432332352325453633216135642012430064104363230114533156304441165040532446160515301635160066364,
  0x3310551564553164163405236022330660456105136200206230404302305144044344436624011141225204523533561122001216311661203122161641230362165234164331203060116621554225643213323333,
  0x556556105064433326145454135262541421334001466031553300202122353361460164516065341236526141535216150414305066532102256105364124234213652564031103330260113603353611416504613,
  0x551603244502432451566533164063416440142666520632562505305604630401101541132514204463311224426530664013652051132533415350624364420330440515534205211666621414136544212261426,
  0x6216212662602035113545116322402042205431551223656604626412541463353310353533116002124366331322115115056146365043466130514546422541031653334516510231342524543141112031142633,
  0x1632423244624444200166314512326316265202022646532055126102204235466166544264566333355356221235424124266052016616341322543253301250630445426444263455414334653455333352011135,
  0x5451453435602603455112116246142362425135343506000541124040625244203402250124251446341332354360014003266016416502532614304025535201222303134456432040046451450305510561355210,
  0x4355222516024541605346446164515054124666051602304631103146161306314306526400353004165362526121146460326451110054622520221236263226613243213513036666261415530026522655203600,
  0x2456531422601201010005125624235440445245663156003251010664354422556213622353665614430610612165336044245250501200412161643024303562641604455211643412550144521236101463143210,
  0x3261611313555101346143201165434502453152155504221254432304436605612461611545362130531056035611033355344413643351356601016623331622236612534423554531105504263112200323303056,
  0x2464636315335624366001420501420633134022630550050210561551423544331533626536602113353515062102064410316310603353313152450055246125132454326151242301256011415623313131124465,
  0x1161201336235161006441404620633601552605401461010665304653313462643524152030033225402160321015304654226420245155462102323206433001064026216461405044164516461153405401243102,
  0x3342663342502542045311204521133042421101130560546102206300316416451431635565350234453356152521302004123203340105030633203610231515646531145464040362533252502051332261121435,
  0x5245503135132144602363215032465232240253250416543243241046332005650141255501562233445141121104656335640325105066444136350443162666231024343116165243636043510251215020351661,
  0x6633346142641356326314636504326012260260641165116524322456244513346534652650231623242462623110134553124165236656136222522112524562154111062535314263631325550304144360254104,
  0x242024220446660146625156604453051523420453012353164042256231255256406410051434334041142136526450426130564416453234455432444516335606216405245264555554363043645500125616026,
  0x2645325555664140205540046061534436553436213104441166555503503562411426655610400566011013536265533423252010416216200461055246020236202643215362513524406110231131325556060356,
  0x6231260430420616406644161462151361055233416455325214036601223640443226136011030250614424242335416333060502141514001632026463126212055236023455043245542515205104444366306262,
  0x4224520642151542612621310041032604105030044050253206565032531066364443645432214445546440120312602033553610231621425204565512313635265542632335212135211132443612214146354522,
  0x2150601333312656123613622651142051415353511165320646662656524163210543526032532642166233334134442161162643201412045300333561546331434201163114441121035141121031152104412220,
  0x4054303532310430531514520643436414604051052110423115366121321420356360200256250223315264312040603041046046334304015465633105603524236111420116650134353034450320532655340464,
  0x1621624236524635354625144111125033644564330214164233053606616452041543455156006606030114245525100650225205440433262500562635424615151624356043122663355100342540501021221322,
  0x5616144452451321120304435612512313605314145312202444333441542016032610566033262460035023335534523436652012464210326616650231524463304636632034225302414425454046243166242400,
  0x6001510015100232650032361510530320550324053246214353042100513452602654322460344631305231656655116641454555440502265145352122545552121220234262301400122432104613025432540053,
  0x3134330446256246455051131365202355332622421523660040326353045226161253543406660335056005121051015342554421126655650540342144614041162413406026633130430003264401364105662302,
  0x2361553642345001241232145135512221531023205046566530616465412661114230654323424052420420243252116555000645325340526265643042024446066464501342444160353003003155525233454362,
  0x1243513531011564420241023064611632246651651620133546405021466505566501343450413145214165324244302154632030344224626435616121503602061405421614502502011205423604660421121545,
  0x5562663006163163545520402645216646420005545565622366561243012663240203503413411566556456425254452606166016341551343126321405204132350112614320446530340030002252633053463431,
  0x1250436466241240665100614653145444411602125032226202543634110045153612145305466020653611005532544611552114646545213514043600154022263461426441433414550204216304440555025112,
  0x2044265406224135441414013211232461430144645502353665355020442641520633345523041101456443461053155435636454563014023153606653665013665066322544322013122340662450601602424336,
  0x306510526104660640451100445564625620462252133151412556223650214032560510266110432460261102632456230604031243115053030255124054012245466552242306166562041213440240246605420,
  0x1131246031032426201653410216521054112106566452503356414655216034166060423066500632215555013650554302105563436156450601443140611454525241534345313561510364231025200363042345,
  0x6526425164610321160013614061314563246064511523315142510323602103141136625061434131042615352213636605045154016240002632556332046412501350141525465434626540445243205430546005,
  0x4221634435063225213140351555126625113505612206031505244431613111621644403450121355223406646314636303135551241100255010156665242330424005330650550204305544046452014245216420,
  0x136566320540133530301615630460412353536533114033212110463333354350546025356006430305000631530435114343225015362214201126601653212056451566424461022340143310251120142012206,
  0x2206044230612241611432623205015543615464414301230323312605523621506423114626356105614222425531030666212340031166040410032345466011026362501251600654050406505553114145356652,
  0x2300066623615326533300533650526436214131566602056111524246344326522653152422142022666222262201640510641601345411632036534426336363362053021626263111351541116414565561320343,
  0x3565215141144250001340564101620020262245021163535506340163061566300414550024133004045343632652155331432336630315504415544154023223266043301140210303516605054403111345201536,
  0x4021065220633624666161400061526462043063025011631130404030532612250300320121461032026662021445545504335146305333021036656601306154345655035026665033412415646464313641341434,
  0x2313261216314534410666126034363521566233222600653345512664455320625234401654662614024646615100263010545010032614625213002204632240312405366306035043041012266644405354201640,
  0x4634510165326554446303162045162262226104246341416053120465633052262225512452645142306063064566244630035334351044543641566562226504232122541065551231501451322415141450321650,
  0x220521163656164425356151342250012034340665161420032435432010120342135344601110300405324250151661220543531542034342212530536311520026302331413333002355653325253412055263165,
  0x6440210223464326634243115503012224515122613311212556315360133525242455311045463320414460044436314044253511066216322252336650025500013560251463043355165242460423654636202213,
  0x2400325031215652355225246462242364520406430502546430435356666016600641152032042566154060124151666360335604610216404300400256465251251302143430645656005650155356600011542511,
  0x3000463000445456050003133115421043504010410425244225534032101004662521020511151106111440502515516536042220365435625112264104050051154552011115443561606236020322255453621323,
  0x150320103026553103141565013116363005533144555032443154642105622305200361052316026361504605022162611440530145561301344643645601445613210223436216354626256640612114315132032,
  0x3355551254204430113536203511532514231042110611342200045515441246122052445201004426455024156511552415312406214013262523343150115616546335534346203222024142445101646043043203,
  0x4061314545340505544335214540355661526411226061566132252166461022505345110621040522360453202426056411542122501111311561064606411215652165664252636624045203315300156453321255,
  0x31001023306103216353161120160036043433154240543006340613515302313651323450100010215020626241233206566301222056301433200453020362424130546600342620111664665330622514145655,
  0x3111200512513345624654242165623435402246016160326513435024025563204640115354506510625635545315360305236236022530256025145435014462440316611310100542035236015562554536033265,
  0x1360662502022426002346344545343622065442461330531100262453304613512153202552325130630141135410525203043522421110326253145541063063055642336654224251641335214126144121411021,
  0x5620365551204324522330526206001323631616210235162432053005341233455051654501622531512143220614442204556646521122163561166565263235622203456011542620060033352021153300405232,
  0x2661041662035660465055645152143131020440464623155456340560163230222604525223160130604213201310214351042121601114556333462455256601235305160552452566452001225320256164251366,
  0x2455000040246532222413460666531442646011313410632555252423302356054435655162503030255332410045354160120362325456344336051154542403614124334330666561232500356122655133430150,
  0x2226042545164124606051116304133210660146654366324322360642524651141101132405145451405256533625021001510546510632061141151030465030351161411023204554163056154462301042622401,
  0x6545616461466663314300204035363153140104225220650252013554245660625353550025452024534424503241152046622366424566433045323363120163246316430336054440533635506626346064360221,
  0x656165345146604565330431060041033535610200563335201651414010400323256252025451100630001265516425434451153320563231045244030114415421164306060144203620606253614610163656624,
  0x5254051223462141112505535533220046005203566264254444124561016111524600102632100265640306146360166153354125352600434624443654446320423412441635003266341126465021252463243636,
  0x5225354420342021602614641546615054122462436356415013200463162604144053516066422306503525446130145121645603635326461535204660360256012101253542255236221001410311423241463514,
  0x5302556621366224363430625513253565501444256012235442436214412120066611241033644131060161636210633066121525052413442600412452214464346333064310412525324530354141220555215163,
  0x635331061604612400464452446110001063112325222604324235456254506224321264031654061504000503605301465252332210320020604411355040314550164015666111403135345002344111251125523,
  0x4516065550610563124315551361205002035643422621315130163165504551054636014611031646053466134254634341245365146330016063030364426250452625166635161160244623052621622360350405,
  0x426343041223232625426361023640316054622535365350403040214260366251164300311031335354064634162340255616606631426402650402506166353101503305552025201143662653434150636135454,
  0x4150260236554332242634662016510254524065035603562545640661300201613136222446216414200505603010454502516020514645250652050555220416146041452020042020042104120621214610530413,
  0x6653333433605161131435332106012313103206200546336141125154210060542510306662603310613662665111250642464662640150435435545133202465015224433602565450341305113534253346456613,
  0x325133650063256543101406351161426605465124214503661344043625653336624232406001335315110301642023355213426462136520624154613604022244602566036321041503332422102234015125444,
  0x2414502415340053503113303443523262463441505011020102560015531364131226132006313535643025165006023021125413210611213661254113612201143053551021452204032054324200021322502201,
  0x622052116523055011246636531553332415455223204466121663336353051532344154615663623320132235532400653644205255033456662636660115253301543426126245310024304521151305556203350
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem hbnd : ExactPairCore.checkBounds 43 19 6 38 4 172 P Q J R B U sel WQ = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem hgeom : ExactPairCore.checkGeomAndKB 43 38 4 P J R B = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem hU : ExactPairCore.checkAllU 43 38 P R U = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem hWQ : ExactPairCore.checkWQ 43 4 172 Q B sel WQ = true := by decide +kernel

theorem rank : Arxiv.«0805.3777».IsGenericRank [3, 24, 37] 43 :=
  ExactPairCore.solve_format_of_cert 24 37 43 19 6 38 4 172
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl (by decide) rfl (by decide) (by decide) (by decide) rfl (by decide)
    P Q J R B U sel WQ hbnd hgeom hU hWQ

end Seed24_37_43

namespace Seed16_20_26

private def P : Array ℕ := #[
  0x6135652223641360034342456,
  0x20450343534600145320032140,
  0x62504156621234110542562501,
  0x55146335015623430430604361,
  0x60365133115024063032064146,
  0x46122541650044424112611015,
  0x46502110413543644404605305,
  0x20062424022240656114661340,
  0x14526144045332113416162106,
  0x22414422661445101102012014
]

private def Q : Array ℕ := #[
  0x14561132413540403430340254,
  0x2043040136026320131154136,
  0x2125602561526431131333436,
  0x53225111666522002301340402,
  0x40203121453442322502523262,
  0x66253012344214300264201021
]

private def J : Array ℕ := #[
  0x1918171615,
  0x1918171615,
  0x1918171615,
  0x1918171615,
  0x1918171615,
  0x1918171615,
  0x1918171615,
  0x1918171615,
  0x1918171615,
  0x1918171612,
  0x1918171615,
  0x1918171615,
  0x1918171615,
  0x1918171615,
  0x1918171615,
  0x1918171615,
  0x1918171615,
  0x1918171615,
  0x1918171615,
  0x1918171615,
  0x1918171613,
  0x1918171614,
  0x1918171514,
  0x1918161514,
  0x1917161513,
  0x1817161514
]

private def R : Array ℕ := #[
  0x14131211100f0e0d0c0b0a090807060504030201,
  0x14131211100f0e0d0c0b0a090807060504030200,
  0x14131211100f0e0d0c0b0a090807060504030100,
  0x14131211100f0e0d0c0b0a090807060504020100,
  0x14131211100f0e0d0c0b0a090807060503020100,
  0x14131211100f0e0d0c0b0a090807060403020100,
  0x14131211100f0e0d0c0b0a090807050403020100,
  0x14131211100f0e0d0c0b0a090806050403020100,
  0x14131211100f0e0d0c0b0a090706050403020100,
  0x15141311100f0e0d0c0b0a080706050403020100,
  0x14131211100f0e0d0c0b09080706050403020100,
  0x14131211100f0e0d0c0a09080706050403020100,
  0x14131211100f0e0d0b0a09080706050403020100,
  0x14131211100f0e0c0b0a09080706050403020100,
  0x14131211100f0d0c0b0a09080706050403020100,
  0x14131211100e0d0c0b0a09080706050403020100,
  0x141312110f0e0d0c0b0a09080706050403020100,
  0x141312100f0e0d0c0b0a09080706050403020100,
  0x141311100f0e0d0c0b0a09080706050403020100,
  0x141211100f0e0d0c0b0a09080706050403020100,
  0x151211100f0e0d0c0b0a09080706050403020100,
  0x131211100f0e0d0c0b0a09080706050403020100,
  0x131211100f0e0d0c0b0a09080706050403020100,
  0x131211100f0e0d0c0b0a09080706050403020100,
  0x141211100f0e0d0c0b0a09080706050403020100,
  0x131211100f0e0d0c0b0a09080706050403020100
]

private def B : Array (Array ℕ) := #[
  #[0x1542630455046612010150, 0x10003345355142151002130, 0x100221255621001021005660, 0x1000631563236034326151020, 0x10000533266521404653445220],
  #[0x1421033211636505121402, 0x10233303044414464452100, 0x100625343115342434361505, 0x1000132131456344221134605, 0x10000513461465141622525602],
  #[0x1012102002410252231052, 0x10601540152530450330066, 0x100540231226621523365001, 0x1000644035343440551013033, 0x10000110541453142525112054],
  #[0x1650131605250555160513, 0x10515403152431425210126, 0x100143066462222143410514, 0x1000135320545144432000123, 0x10000641152561364545420213],
  #[0x1630333542624520501334, 0x10306642611250462304014, 0x100234266125221243301442, 0x1000344235356453432400212, 0x10000626641001124661304546],
  #[0x1544112202460524054425, 0x10553363614413566065350, 0x100440223020351011046150, 0x1000002034626214453055343, 0x10000352111254106030000304],
  #[0x1204163366642450124036, 0x10540660660514320412061, 0x100332253410333150606430, 0x1000010451550341520601623, 0x10000333551303115310643342],
  #[0x1640263636250205612266, 0x10326102225603603556104, 0x100145334445330501603125, 0x1000105456466636304101100, 0x10000405404113304106056011],
  #[0x1531332132111020554066, 0x10650163231303020456504, 0x100350461525333020541400, 0x1000324154544101056222100, 0x10000322630253465036634031],
  #[0x1163622060043260153, 0x10340014206510012215240, 0x103050062654560152665446, 0x1002330140633340016051253, 0x10005530431332650115125226],
  #[0x1561244033206015401562, 0x10111403410101132041210, 0x100305551050304310005455, 0x1000654322466602016045165, 0x10000553060342205524664661],
  #[0x1645104511043551013625, 0x10155406252056556516655, 0x100141426001060326211654, 0x1000662146031014560262554, 0x10000312454063024302405330],
  #[0x1052126360503516504330, 0x10456215520622636456111, 0x100101061160036525022016, 0x1000211655110213565515100, 0x10000521066300214302141524],
  #[0x1523605202411101111265, 0x10053366506543051266656, 0x100536001503054240516203, 0x1000222404306432262566430, 0x10000625535606565633403535],
  #[0x1566125053513243405135, 0x10661021035645561113431, 0x100650615063563334036014, 0x1000245111005125355050555, 0x10000310165022144202533062],
  #[0x1461200231664056462403, 0x10615350134042155325661, 0x100233650442103640335013, 0x1000504230001016350211150, 0x10000262550453111265054363],
  #[0x1022401455623155504443, 0x10535000061500121345604, 0x100533200641155611114460, 0x1000201003255505243233653, 0x10000220404353233511410146],
  #[0x1356041310252061060516, 0x10114032606400624245440, 0x100302063642551350515450, 0x1000060022115002643326525, 0x10000641022456502223121115],
  #[0x1300501665544345145262, 0x10210406614055130325650, 0x100040011161031110455253, 0x1000400550410512566606463, 0x10000530266364302004366061],
  #[0x1101553444043132015043, 0x10305401520212634302224, 0x100200243035054234560234, 0x1000101621043444126131636, 0x10000506606161200231044351],
  #[0x10335021345141045225, 0x14002004511563311646311, 0x102002120100130436466434, 0x1002005513653035343452062, 0x10004002452014265242235515],
  #[0x121136251415052661461, 0x10061152242044500440555, 0x100031014605135002226641, 0x1000001540014114401433220, 0x10000065412101255530245066],
  #[0x136210111460015242261, 0x1051312545232066022111, 0x100030644222562421145116, 0x1000032226106406024605321, 0x10000022210235265131522235],
  #[0x132613331464136602005, 0x1041365163043316112125, 0x10050451105361551100336, 0x1000055345451660000200061, 0x10000064411461224232006415],
  #[0x14526253253001324523, 0x1600114316156335662110, 0x10205345556301156050051, 0x100005550243104546103064, 0x10000400005432313342241121],
  #[0x110552302511435666051, 0x1031640240310422510141, 0x10023355314613230615244, 0x100015353322464163621222, 0x1000035355056635531055315]
]

private def U : Array (Array ℕ) := #[
  #[0x150615152312366406, 0x25022204442540663432, 0x1006644305106313606, 0x6055322326636165202, 0x53316433346306543602, 0x25010555542526101044, 0x61462224551540503444, 0x15210230261452546131, 0x25333123612164340150, 0x56411155233531263610, 0x62450650363513640326, 0x32152406466613254541, 0x44562100652246662166, 0x42560161501464314443, 0x1266320431605124553, 0x1003556501152142350, 0x61361454036255454432, 0x63345244332532431042, 0x61643625414143514342, 0x52426246556222562306],
  #[0x63141234431562432052, 0x44433242415635330522, 0x65105134655226254154, 0x62651556115250641425, 0x15460105253332520502, 0x30440534166052321561, 0x50006652262535444502, 0x34222003606342433253, 0x52615644536610225443, 0x51045654023101233465, 0x13054661311010115244, 0x63115652265255032261, 0x40265655636143510162, 0x2160212556665356316, 0x15061364440000243162, 0x613023224540031141, 0x35610300151631033140, 0x62220042235253016515, 0x50446442433244332615, 0x41621025511520304356],
  #[0x41664163212143400563, 0x25625415354244324252, 0x42314662025104603142, 0x35605651154606315222, 0x4424544356244366604, 0x66504665162346611316, 0x46551162443652522415, 0x6501563621260321550, 0x35300225110024041202, 0x11331233152310055151, 0x55662455203403041260, 0x24302555552666153101, 0x23146035462365566021, 0x44236306425423620045, 0x36330226001235521100, 0x4343431464310612653, 0x23463566211150252523, 0x26614032664464444364, 0x1323404033265564504, 0x36054115412566652226],
  #[0x52644541000616013111, 0x11333524423210552356, 0x64031262254251265334, 0x34635460252500254653, 0x32460263103255641033, 0x23650523250413360033, 0x41521205164422026231, 0x51040645663365316202, 0x24201036155526540666, 0x44201566214020662311, 0x3332451450623005541, 0x40261244560454146036, 0x20100241304630660565, 0x33263013554664504132, 0x45550224163345503664, 0x3036310304626106542, 0x33500336426441251525, 0x15046323424361506554, 0x5662350361333006042, 0x60444542101366436335],
  #[0x25161541211300524324, 0x35652502261002301631, 0x44020445553446123635, 0x31304613310022345222, 0x23320346661220562034, 0x21344043252456132103, 0x44503553020355454026, 0x65403545041545561011, 0x13555433323215623242, 0x40225125450640420502, 0x6363042543524033131, 0x35401044514164354414, 0x42051512561220646303, 0x51624342654504226003, 0x43534051521642552424, 0x12666056204153664055, 0x461020500102140626, 0x31325630552024346400, 0x36546101005612604640, 0x56331321226110035623],
  #[0x33450056120215602014, 0x12234045023544326166, 0x51235664324361143015, 0x5331115011215365200, 0x14312233324466640314, 0x46333554510530634542, 0x12115063626535032420, 0x43554501465333115551, 0x54634532650241543632, 0x34612413204556116444, 0x31214563133521644415, 0x45312445210020355405, 0x64503304355036064333, 0x30504101252203365132, 0x24141665351644126216, 0x14226652640053534211, 0x62045344662521054246, 0x43502333106324311061, 0x46165062512510555105, 0x43213244143351216121],
  #[0x6145032350625430300, 0x12462056010213621555, 0x26221604552256225133, 0x32553415206604601065, 0x15233432510141000124, 0x20200054252135160226, 0x64602335010626031010, 0x61544366633650132410, 0x36342143005004264043, 0x61565221163651446354, 0x22345010325645166265, 0x52613265354520425645, 0x60552065026046656416, 0x11264031325651321233, 0x51525000412356230106, 0x11252313544344521012, 0x11302651432045556606, 0x31340143645210430551, 0x23654055111330344123, 0x51640065416060036265],
  #[0x40164550262221615415, 0x24263212012606661414, 0x2354046455304523021, 0x26046543151663205055, 0x62522231260043046364, 0x14104536125452234444, 0x61024302510313224231, 0x42165106032202214610, 0x2603222303533106664, 0x30443054201334616121, 0x52043431641122001632, 0x21242360235614543653, 0x23513442436304025523, 0x25132216302031355435, 0x14460305236556611514, 0x32604525132120246226, 0x42256431354316515240, 0x22300154311222610335, 0x1005216016626126520, 0x2363103541213564263],
  #[0x12620532051060204542, 0x1635635311630033214, 0x34441020242241625560, 0x42106356054514305104, 0x1165246010231433141, 0x56152516106462314530, 0x30004005356322611036, 0x12024210601113611114, 0x44235602661563355230, 0x15211133561021456441, 0x31666541245542043046, 0x65312414364312634230, 0x22425436554032036340, 0x66200662444044415502, 0x40230503215541264054, 0x42553442164555246254, 0x54066255265162412226, 0x33504062010535201133, 0x23650346225540503326, 0x13526320166350166235],
  #[0x52055153056331000416, 0x34133410036643434221, 0x64541460220515326035, 0x14254661535151400534, 0x35264403601446335046, 0x34231216560512611300, 0x150261642634513431, 0x66643204442641422434, 0x52202511312434126143, 0x52541341353135642051, 0x36665263104464306145, 0x46241241461262161400, 0x44663404201355314652, 0x24550333425643315430, 0x46660205221202564252, 0x23522454060354246653, 0x41201341353422013352, 0x24261132635244600040, 0x30336526551635165345, 0x6215600256301101153],
  #[0x31026643431132151003, 0x56304200320653420165, 0x60025536655523421245, 0x24156114410001061524, 0x45366652055421445400, 0x44120214646451225565, 0x21624236236531405001, 0x66162355121355142164, 0x14440104601020103532, 0x13616604556240622455, 0x21610642342166420264, 0x1446631060623413264, 0x24243266212266056322, 0x2446146662541435313, 0x13615014202016252453, 0x1415106340510612135, 0x63542116045113612443, 0x50626602352014040035, 0x35110302635631624424, 0x32065156144345414634],
  #[0x51236553122521164602, 0x33654564132544301023, 0x6620162000533311354, 0x26420114004631646522, 0x56131426366024133533, 0x23524420164151655220, 0x35011263631261602404, 0x66350120153645230121, 0x20216360502515315431, 0x16350506431142623563, 0x32361004144416263414, 0x41403566110016305515, 0x61563663210051024441, 0x33010625405463513222, 0x42010141624612612326, 0x2541426165326364225, 0x13226325562222433050, 0x10012335662610504315, 0x31330214523154203032, 0x46635032665654512136],
  #[0x53025005306616251620, 0x42544506145530505422, 0x50202413550101562530, 0x14024441326120046025, 0x44344655515212356665, 0x23450264216121150206, 0x14322166035446235420, 0x20641655264550316123, 0x64544120334232652646, 0x4503460531354553611, 0x4201535501226456211, 0x53611040550032650644, 0x12153666250603205501, 0x2601124616244550311, 0x55413151342112042153, 0x20345315332346144443, 0x22452631100211345032, 0x66654211252144152204, 0x60326513642236120052, 0x21615133556620043236],
  #[0x66222640300143401122, 0x13013531000416333564, 0x16112235612206225126, 0x63242430534665033325, 0x24555151161013425233, 0x6303211515131044443, 0x32014460302306605520, 0x31353046652510065641, 0x13041360325414205254, 0x33632214035514366304, 0x13325136243453511232, 0x54012224246030065103, 0x10236401131602314220, 0x1316505333102141303, 0x61444466532416201410, 0x14613112350151242156, 0x60656035451145564123, 0x20024014161060342220, 0x42036065652151566642, 0x2536430352143555131],
  #[0x1512630230501315565, 0x33306661421460426356, 0x63013143543411465611, 0x35166221020462043166, 0x32550150643222564533, 0x14002502332435452030, 0x66332053664524514220, 0x61036106516114125636, 0x22142200154662314334, 0x42306150503042332342, 0x24125656335240114156, 0x2421412560253564214, 0x65334524500540413316, 0x53644624431325315061, 0x15020505303426416614, 0x32531110414413200632, 0x44613336045132425466, 0x54553421660432333150, 0x13316351231552626642, 0x36566650422153051564],
  #[0x30250635605660240410, 0x36226240442266524321, 0x43104012513221563666, 0x36523633503662645225, 0x4214541564442020365, 0x1611366240405452402, 0x62135160656556253101, 0x21233336646302351335, 0x6415310012502013065, 0x41252046164565214222, 0x4450232363361300316, 0x24603515554003331124, 0x53243250165220102010, 0x5050133346433463144, 0x55054466421050533545, 0x26646440325045061101, 0x55433625055632555262, 0x32103045566335646513, 0x45135060410055514626, 0x66440562052406416555],
  #[0x4110306315103421126, 0x51212613054111322405, 0x40661050023131334012, 0x42630666104422133403, 0x11112564221633361034, 0x41215363114625435206, 0x55342000452651133121, 0x61635454066140654465, 0x41644333026362613200, 0x21303240320143401253, 0x66502566121541614623, 0x50302566064032043252, 0x14640220060342043426, 0x33556246340624266254, 0x54201316431226516664, 0x40212234064553512606, 0x46254416026443440124, 0x53202056340224553353, 0x16342306332424526022, 0x32323034534321322425],
  #[0x35104265513016420636, 0x41614556636113630355, 0x26564425020265232452, 0x43121150212056411425, 0x65615100434535105422, 0x31640646555152523430, 0x60000606150343466504, 0x10642534623164335111, 0x24604135462201300651, 0x22305001053502010442, 0x1416245556525546064, 0x63231536222364324025, 0x25333005521530540264, 0x233205465113610210, 0x51155254556016005532, 0x56060455154052033230, 0x60044314040232560234, 0x66634361250605323160, 0x40444020551652100112, 0x54243035304531403604],
  #[0x1034652342351532540, 0x14044144455446050411, 0x32040250600354403501, 0x42551413104164503126, 0x21660062262003651163, 0x2215305406254301340, 0x2356322555400462603, 0x21542620424546313053, 0x33330445603036202204, 0x31222623425565556463, 0x6224514601312251104, 0x1524303315221326264, 0x26203640656440432126, 0x62504301466344222025, 0x20300146601310654316, 0x50303151146136451103, 0x5231145066612122613, 0x6045352615156523602, 0x22610510015335111004, 0x45226662114211603015],
  #[0x20636603045405606142, 0x41332236204454165363, 0x3052225513013532320, 0x13214144602662523103, 0x25500241003131214623, 0x43434501643336064245, 0x26024130556130435033, 0x62643641343305525206, 0x21520660415364341015, 0x56333415111642132453, 0x60006413150604524260, 0x45133320041245456332, 0x32461004612160400212, 0x60116033204342263463, 0x64314205664212125113, 0x42613121344515501224, 0x66243205315656336554, 0x63365632362504000551, 0x66053524634625415102, 0x12300102233225562165],
  #[0x6364031162166245601, 0x26335406024313335605, 0x51363201053026216452, 0x5121352152040020153, 0x45551633000540624416, 0x53265102455514053363, 0x61320434065031252065, 0x52131356255641231633, 0x10540423642331224261, 0x63140164064311300406, 0x64410205242603340252, 0x25335403151535430341, 0x2152464134213602165, 0x50412205405622343013, 0x33056024155460105516, 0x46316114242055123452, 0x44230311401062636065, 0x43164665246514341021, 0x3423240616134111254, 0x60422244302521402454],
  #[0x3615223422152324305, 0x62325621125332456634, 0x42164553345004601102, 0x13445162205213055214, 0x46540535662054144244, 0x10155420650455042165, 0x26645260050661122642, 0x35363211313500026451, 0x34312613022341063122, 0x31626553145342101215, 0x61303420531421226236, 0x43501653313246315664, 0x53111536360260464232, 0x33210161230666343230, 0x25402461122506461660, 0x33243361045652163264, 0x1362125363103145262, 0x56104115052044352011, 0x6503104310055263030, 0x66264503651220431516],
  #[0x31250663151260436363, 0x23025301266546446354, 0x50210433123553552601, 0x36650150304642006106, 0x61336425365631411663, 0x60554563446420331151, 0x63553251021225324545, 0x20242335511644623130, 0x2036641635563332155, 0x46232653522363060360, 0x12141621544435066363, 0x63251264611261463065, 0x45406135401655005415, 0x50651256602654622563, 0x12513416130646162023, 0x34651156064144616546, 0x33631123360410543604, 0x31004612630025456365, 0x66316301045425635561, 0x56562441351222514535],
  #[0x13153223055645415334, 0x1140161326206164520, 0x31121616321533035322, 0x23561636353460030314, 0x36060345163161052505, 0x22120002631261502340, 0x61120510313020563420, 0x63502152335512205204, 0x42150361436060321613, 0x34152232356152214435, 0x30134664064635465423, 0x26250135442336400403, 0x51406642462535300066, 0x43036220055212020064, 0x31360004662442330561, 0x54560215106026642110, 0x63332305331445510346, 0x14631314200650431124, 0x24512644133613401554, 0x63133614414362405660],
  #[0x24210454254253450466, 0x33522632463665033060, 0x11634354606624560302, 0x46656256536623264106, 0x10060605546231116530, 0x62043213625321156214, 0x21555015311235422143, 0x46441366420322331455, 0x54500203553345423552, 0x30652635316022531613, 0x61161533440323054134, 0x21220456404660233625, 0x50125524440464515110, 0x33363053263656101134, 0x40246106543111152023, 0x33305455111143201340, 0x62522166650453502020, 0x61432543150300310303, 0x51504220566315303261, 0x33305543031155165420],
  #[0x25110265422444036400, 0x43604410206402261446, 0x45635645601203043202, 0x60401211615626560060, 0x41515025042256504561, 0x24241245233343500203, 0x45065042616043412255, 0x55216653513511204135, 0x32131331245145055626, 0x22004413352626413562, 0x35023631202044140020, 0x22411534004641165601, 0x55133260052100551660, 0x6142054600301510245, 0x55551062015534363403, 0x46664043026124134023, 0x10015400416355264360, 0x40051620302215650143, 0x10356514406102251343, 0x10256334265135636133]
]

private def sel : Array ℕ := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 280]

private def WQ : Array ℕ := #[
  0x4456423466205315433260224201040240345214320566342432021636161216536265161403201225314623560252446663415545135316561441044000442624,
  0x564340312613503450015306162154411010665553343035401314614442525035530636503013131264145640415044561401012155106565663111456160025,
  0x515045243561362463025204311045544323151643352263152323223253445261146351613620612226405504032415006121236135245510554304234332245,
  0x5223413461010362551164652626056444501536244104551256106062511124043325524444324434510532350124112051501330012540442431636251140006,
  0x1045162632332151460533454524320242432233440613021420156532126645425550421236335135633355525335014236146025503113022255652122102152,
  0x4645245121224533653453463526331231405402300520233103051443066566403440166431420613602322622455145660533002204311245013531116135355,
  0x521664100061514361366004561002300043506332513066161411302403222512336611063060163325031614523125260325063406650021245304266351143,
  0x4203104520650061313012425205014541121466216613156143255356664416104633141463432362254135533464220400232414561330626023060520212532,
  0x5346552252041155235636322542006542031430146135543013040511021004436341423313515302415446335561502506315025334451530033130403350145,
  0x2006063521152262134134100203434111501226440543626060165343663553652240620653026143420264344442625262002030365530664654256126133463,
  0x3643413412655662116343534162600143320541505603031313621054111116335336444034526115125555120506105215312301162041051023240546300636,
  0x163546050236334303040026300045620241434266022643434311031560653231546224035352253366165266124200241621603430356006635625661061210,
  0x2332043401646421515414502220153062553615022142015051266550622346513505135146615016605636646040131041554631055214045134342036530360,
  0x5055646111644600421616165515240310404245040546164662310422154106213650664324211644166612432505513015246415165543453406535311520214,
  0x5353201165214062044005545404463361432406001521261023063105123006235315435116560465030531005431321041344054310132422165560041361602,
  0x1625113405310630122343236211616532004246133161065326663220054030533025053150506412356025460624525301650400022230500410562262603642,
  0x6400416543130104434050415240150033536143444115416451011114004510545614411631502031146403545004034320046432200366251402113263612155,
  0x1412233153561506506200116646623413434156545104456520616346314111656103506200414201315622050115435000336405411661001461051615240336,
  0x2663405614463130365632011543206533002540556510210361165144436610535036615000122514556066502261562011565325454663313532435522416016,
  0x2112526062341044366223414616100240430211613144622103361520366636015510214325345312045413242310412440060651221544343235405361425136,
  0x4333362612340311310326253421314315642225445361613314601112054154206504504320501626301313526551450344453612362232262326634565521405,
  0x1545604350344051100246461041513441154200214604605045030001260006552024334103406013443103526241232256455236640122063420215565336443,
  0x20411533450040055566411320644154254160363561530420430131636100142605153011402126030221361414660166555250320466500434656124022561,
  0x5352632060235654331445545105146145510661432025256200424416304526364403050543160555354123326243126120262235504445501442424660633340,
  0x4356423004362555450360425316002323555245043115365436164553431443124361364442661445051252326444521446012636021400254511240614264642,
  0x611504304345226220613610322110152662466253020314203235236304303125603602606156260020566626551326226223426625624465321366006444411,
  0x3556035265232311235461543234303625524005511145036511531653352415130313043326164054622650043503652362416615535600412532141650141503,
  0x2664542201446205634442001216016134260250163363354215605655463043431446630146314455122266313256642200451301460606053555020553262365,
  0x6146530423365400335622432413003354143605144514135462154220361330150503146664366323642210300602541210465316212302663026166240344600,
  0x6310520632501056530354514005465111035011431435213456253330351115440664526063320145163412032344225231066540166341246561520155533360,
  0x6333254612044510533263643540561341545322426640466512520353502346500452630601154520215021616155655145561256024120636231033044121546,
  0x1550023361432303544321243225326511430232512346213152531600514635164641216220060203350264160030113001323424032426250411421252215050,
  0x3316221151421166613336262450005231621041630602233643420212155210624215534564503453642463634422554154223252030141212443454531112411,
  0x6014325554423456606205535630351205113332666162300166660216545063433604546234033521166234121614632300430344142655544400266162521134,
  0x3105655304031435203250036151632152422305520663253113066042244014565600121503335323562115241402254202464523062344425604344561003541,
  0x4625533535110141414231503161533206561110660023245055620001334206450163236460533201206501415556313055600051453615605344440443160422,
  0x3142540620004006016244436442166414535552622554103040531451312211240540624100313312431563054323042154443241026456066643446422045215,
  0x1420103424641266113506556433130102354321564150135132400454233065506413024212532300643426462554450134121343016116502145323051606555,
  0x5144263340645555623640631544056624541520364040425303446525343314524265424626510665205515451040615341113513144040012016562024351036,
  0x3465545020210536513521102263431600562013523102236626403161352443460655420243654341543305544134323654534225554321204043514133353314,
  0x1020440526504346612253123315664265004550144331261005662054640445131305531532066562131326654162010646201645465445010121023322656352,
  0x4145430565546016641365113362055654050663353531252040540036521353035213562142352416006460254314466350062614306034006314404200503650,
  0x3155602611650424134142260600125364334412044660146333120223206302565614414601645106634201061416642131466665366300414416521311323304,
  0x5015322364343641242011406032065421320214251225251432242454020104020256360666230134252222264342341515114011455121121303213201103521,
  0x423501032420105565426506462350005242365514155526324244231405333366441605045612404330162510610100205402166361531060324240251550663,
  0x2515445642350004252303563506121011105050416631635422011601034053013213126202460242132522633410460525002206066602103545665561551261,
  0x2324110246355306224163343436506650621642562202666550405562050022522336622145666510303050563101552020321425055045533065435053035432,
  0x4305021336412324234255021525430452300001434222012455340365041061304155335465226140262044452336626245044041555213165321624010620633,
  0x3422460515135114533423234564656115653365033134221614422265430524606544144663204326620166642260362362162125251620601364602403431023,
  0x1315551203525410130504031435303133025462252615046455600360612352513263523664416502034220306346246121406161034542135610052265512206,
  0x145155154434043116540140005500225112002030045425056364434605125613522640332442201014302220243462551514015505260451534402432336232,
  0x3641612541122633500206124500351361002365240423413006100512050245045434103103663236334514403333062442043045223455262211254566660406,
  0x1313134661314122105146441316332066466366043465616345632123055014003661136034445150450031532315060110321242454241555405362304015035,
  0x2046045331605100501162142311313335612331456604420560425064030631150553405644510665010056632311142231152503531160500354504513504653,
  0x1310662315504132356035644132364626636300246100350545355622314046554054263036046024304254115265651146026532525312526010625326105545,
  0x4062634612304015256414632641300600531204300655441652533155506624550216424502156613104652012006321612444123606610461363216265635151,
  0x6620430410160415442502100533514065450155011352426421345060413143365050331516645414243611015642244325625555166103032326534513153663,
  0x266601555661124651210512150124150542044110046440106562223044664064016220011504230000515334561233426041122012405142144005003522052,
  0x2140016514322203610321440544061301405665003602415314134332466561544643215644022113102243420322650315654135023552504544525054410206,
  0x2215446323444500214622452261426641544252043544150325453360405135651244313001241050453130345505623356505232201632510534455350012254,
  0x1361513111350043236151534060165654551543305416265513104514112345123123431536324044616653416052166310046006361055114062126445530430,
  0x1524036062130023341531463524442455100446520626566161644255410436120262563306551311426105505105434142631103445130044263111123543321,
  0x1060444525103450215133403454526225123061331662440645334234035550304060001400343134050041226412153465426026531106436015324161016262,
  0x6032216254511262012346333233204234243162405255156446200661534262011144222402216310125004640516656341465404151210102054031533243152,
  0x2061440645001111642445464552016303132614155366660656045540364025660213352311356325013343256505165543112301025553425154611411446535,
  0x4153003620313120304022234425053332030600504060103236136542106214334625250200130042600620003625411000556051555002211656213563261146,
  0x2031405141045034211651133661350450336643133615162301446064636154330525013154312611151132052655612140636522542406121163252106235200,
  0x4152144464430036533203510305346265665261001641265636263655321415665641240441154262601615044600132231221526245550660462216334326524,
  0x4613241404132220355356051314536565656043521612243402522266242054425531123332334561333104103165344461656143410652342143020061544501,
  0x3541365414144050525512553151246045442234355332255362233440614012456300504002565354266615042261310611643640206646121305634510160630,
  0x2066626322333311650501653432135604466605113445253116014425330363416365364616331540432135351501001142230011622410363530465243116442,
  0x1365255214101435103231114246652261010431230365446465554362326111310544255331114265341021111335526104533505254516226635550034366214,
  0x4501643540421436351352303103625124066664245451255650620233242536216516111055465504061663065201322356545441025325454553523114152411,
  0x30463642565422131061211310515313156646313346110440046206506264460456522253260621413331312516001412006561236641116623160235315622,
  0x2313613143350364140016241050166550604250514316525206245365131540345430046262001343654343421263112443360455145243233516542616266433,
  0x155200251030153323156516046514600354035534021556406146635211656602031662115011560551363543135412600311512042020244520423601130162,
  0x4421340310560462311516365562364303632603551420044400103663121106426625003351163212566300133165426005066654126105046613015203301501,
  0x2221324036133523401211552161662215252323226630162142202503306166531405545514332233121111402045304256511636402265643560153612641541,
  0x6536034413014313336531416645365156151551035343212160102535544341223246566222640000444514362552321365115440145015165252260036205430,
  0x2030565410100233654260265526150262301430311445425542355406215543432630463204044602634150414024046645112045024620453112524551551422,
  0x3546260420643526233111113460365004534264241456123316023525526166150323146433322121430045153024030652522653532113316646051630333200,
  0x5640111200625145323603226131035560655000660334462516664612120555166306305335561412416240536122404130440655426652463232611643041052,
  0x5552230402223463166434332055654361002444450520151216055354606314545411650125005633615443124312655220443360513003242635461263002555,
  0x1126054621323005205505113615231161416452153636002124243300262353643450461320641630355004231104424523423125413026344366034320651513,
  0x5566062065365231542442003503232431666220652151515315566534145141050543403255205430142542150360026505600600336313650653034303212530,
  0x3313113366102052040532452103650234233363122512200213463634615031555106440244416465123234005155343102042321231634600266631540261652,
  0x4316203434335335210033550316133365166553123224101622066266221321145225046236364121522100432135230411620602261516264514556024403136,
  0x4603415531654350662332031460140055156411613351350064451552061132425604143550110024460323316045042161564341240245545260343314004264,
  0x355645002623325624243646325655222541003034626204601455420256132235166461543301042631060525321562443423016332365305525604401504565,
  0x1451213434601502223265141065551264562162434622260613102356651552033663260123420424660445562603264113100326320512004205113455562013,
  0x2615631301242544523560022534006653420556063534512023155520113060215541602555121441231342110613664004664650401332064106550505465200,
  0x54314310142551002164660645325625462005616222054440124402524164012460526523615125020363533255230400620432623106131542463160112516,
  0x5306603100511034224042102401350511253645060660623561443652213461626143250063030451535212154234131141462525524252204600313041400622,
  0x1523011656246322242641402011064325564346251443505200050124620423146200306265506066060524150153452001465105014025523433332260015110,
  0x25060203031302630036304063436630203351536125662203133365043550364224241126655152400421463566444263425445301515660455404250416442,
  0x1031501341215451602246612103365264164102210206504362353034155504201160661566662422033622056143420254411634114531526623664021651235,
  0x4340505621252005212001261024403554101515340412306004345201641340511561466343615065125464523526304113404114512213602323330400050516,
  0x6242021565061200215143346536132411403115664125243503306354431654602643112062006611003040053314223445000132001654336524621453363224,
  0x1125114620030124344005100612022316340650552544455455245461542323535216360320563426652243544156160600442565655335121036530510546062,
  0x5424036064333020523503040022624000531665612450066603542011036430513555121461141002052463224611460012653532352524464116603030316445,
  0x5532046340312241226244242666335103254611225011336004350235112404514240362603165634422530305146344224111441005605022455055124150024,
  0x2514414004201220012526344340655033115363330662260012365120324211133006461336054626362304233121111414635245645541531541004533245045,
  0x1022004520162563436312463261245306462264241325612341202101625552020462320205633225245005343210532566000614231005651243044352221533,
  0x2400046114445301116452326254120463434526516403012314561611542120332642411033036422353045315100330320043611136515152602305431103133,
  0x2061303341336631623615660424352545450464242166055545542605055360250226133020261632552606230441060054152500601131451513355434315235,
  0x3200444255243151544311650502656214363640105446421231316323354050405663552606341142021313655550301416010223223310303246024633310002,
  0x6630060614553465655256365443236264062123522134302260236332364056333323231523505260620331464265015236154042352215326312155426551032,
  0x1212533420022322534054261525110644535234550126163661463154330303363340054521311054564144604002414163052315456004243552504440632432,
  0x3166416626012344266321650214523524150306522060232666111123216453363213336134525462652332660220642144256206360234203360060301426034,
  0x652012023550244135612514306031564241300550263323465516513210251420333540511234022504125464254033004040165404303144465445321345334,
  0x2021564446660406614614642114231411601131405435101101122400535441254333422143212455022213422615343240360534050060051361422034153254,
  0x2650616611104234156152264025302354104203403041211362352233544513223243264133324056464301630450466540443210064630115651105602404501,
  0x3250000525622014423231412312044432322104260463122141334545025544316420413440404262243320461536443226526261464565041141443026613363,
  0x2656226135041561153411621114055300420514206245561203413403053034346544513643563451364455252300510455445305452425055214365602232411,
  0x3010056600352010130054635415511456461165556414252066446232602531526036340130566136461343250465151445150534111305425430451134324243,
  0x3313251410626034655523055155023346254061552124163122203136464531335544262100064461543325553515550531540300412114403534034516320534,
  0x3356420021160061363122653315252133144530031530002031540543611251064350514621011123306650011424660560032351614265060364103653500253,
  0x5653016144664030362366214406026045051100011140135236403261214624554334514206133034435201224433305653162105543116315101015231465251,
  0x5106035053563462130263505452013156305013162435445655256430110320056142615411436403662256453526556253061301311361202264301013254665,
  0x4324616253365345335016240526163250620663542542504003455155141303404325454311043204022310662534226020613244110211403255164624315305,
  0x5146462362350553032053106133613451513414500363256015361666115223652105423501044246361556323216522411550236600341056412324265101055,
  0x6201246535421254504112002052112165244464656365661044502254416140143233430122315452456302311320605351342351331230636012664305612236,
  0x4524532222232322123232461351520016424203025245212541154534133102630154525433525254625525332354303022051435041565030532161424511216,
  0x3026531110361631634212041636445610021444342653623264653656112425046405335546004545550554324035512114644146166515100152556200304616,
  0x1366410311364662525466253134420224262636336452255610646200251546020650211044644646614406223630642536124666351634153252353426525662,
  0x6114603604214065601506630030062624500451252630355346424004312612236660344221424350603262310204666062605121645065162663143344600601,
  0x1036624134134316631036004363512116036103144240556343603505642061206354332312361420101041255452304600401552425440233335365035220161,
  0x1316445433554113025134604100046013200543651116511063042125134346455254633512214421111643065353634512553262011323500366000221041355,
  0x551265326221320452450260006010026305546230445250331546230103034434544101204163661616623456336026346150565324146512164050543132025,
  0x1143111315442356452225331263262304143266121261600423336626146633501556625362255335360104440042624231416332205622420346251312561160
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem hbnd : ExactPairCore.checkBounds 26 10 6 20 5 130 P Q J R B U sel WQ = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem hgeom : ExactPairCore.checkGeomAndKB 26 20 5 P J R B = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem hU : ExactPairCore.checkAllU 26 20 P R U = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem hWQ : ExactPairCore.checkWQ 26 5 130 Q B sel WQ = true := by decide +kernel

theorem rank : Arxiv.«0805.3777».IsGenericRank [3, 16, 20] 26 :=
  ExactPairCore.solve_format_of_cert 16 20 26 10 6 20 5 130
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl (by decide) rfl (by decide) (by decide) (by decide) rfl (by decide)
    P Q J R B U sel WQ hbnd hgeom hU hWQ

end Seed16_20_26

namespace Seed23_33_40

private def P : Array ℕ := #[
  0x1043032346560341105160436115232014531366,
  0x1110562553135261030634021311325343432216,
  0x3350144434306364026220256342006211205612,
  0x4364522254033115644216361241006220434114,
  0x362625035121660200242023451121653354333,
  0x2204361554343331254603525400463153635661,
  0x2625536634636304231621136231033461461262,
  0x3232233005404662623566406606610344255115,
  0x2546254240451505123610440454306360141632,
  0x6221120022643155634631343043412553203422,
  0x420026315320523124565621061135436065530,
  0x1640254663624134226200342456010533632010,
  0x6520012412160201565662160315351035335144,
  0x5053262426034330344452112225640063535444,
  0x4122146014003422413135122316216516254510,
  0x553503226061435615366441001330605511560,
  0x3653520151523041352641634053350141060
]

private def Q : Array ℕ := #[
  0x6210254544431150234536120142246634014564,
  0x2531416600055613513333663203600463662633,
  0x3100532415656121260313225632642463136135,
  0x516123440030643442545454045210412421015,
  0x4545662000043615544340513213001641504110,
  0x5566252646066563114036510434060665233214,
  0x1522650663616634515414146333462532454054
]

private def J : Array ℕ := #[
  0x2726252423,
  0x2726252423,
  0x2726252423,
  0x2726252423,
  0x2726252423,
  0x2726252423,
  0x2726252423,
  0x2726252423,
  0x2726252423,
  0x2726252423,
  0x2726252423,
  0x2726252422,
  0x2726252423,
  0x2726252423,
  0x2726252423,
  0x2726252322,
  0x2726252423,
  0x2726252423,
  0x2726252423,
  0x2726252423,
  0x2726252423,
  0x2726252422,
  0x2726252422,
  0x2726252423,
  0x2726252421,
  0x2726252422,
  0x2726252423,
  0x272625231f,
  0x2726252423,
  0x2726252423,
  0x2726252423,
  0x2726252423,
  0x2726252423,
  0x2726252423,
  0x2726252421,
  0x2726252422,
  0x2726252322,
  0x2726242321,
  0x2725242322,
  0x2625242322
]

private def R : Array ℕ := #[
  0x2221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201,
  0x2221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030200,
  0x2221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030100,
  0x2221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504020100,
  0x2221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060503020100,
  0x2221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060403020100,
  0x2221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807050403020100,
  0x2221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090806050403020100,
  0x2221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090706050403020100,
  0x2221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a080706050403020100,
  0x2221201f1e1d1c1b1a191817161514131211100f0e0d0c0b09080706050403020100,
  0x2321201f1e1d1c1b1a191817161514131211100f0e0d0c0a09080706050403020100,
  0x2221201f1e1d1c1b1a191817161514131211100f0e0d0b0a09080706050403020100,
  0x2221201f1e1d1c1b1a191817161514131211100f0e0c0b0a09080706050403020100,
  0x2221201f1e1d1c1b1a191817161514131211100f0d0c0b0a09080706050403020100,
  0x2421201f1e1d1c1b1a191817161514131211100e0d0c0b0a09080706050403020100,
  0x2221201f1e1d1c1b1a1918171615141312110f0e0d0c0b0a09080706050403020100,
  0x2221201f1e1d1c1b1a1918171615141312100f0e0d0c0b0a09080706050403020100,
  0x2221201f1e1d1c1b1a1918171615141311100f0e0d0c0b0a09080706050403020100,
  0x2221201f1e1d1c1b1a1918171615141211100f0e0d0c0b0a09080706050403020100,
  0x2221201f1e1d1c1b1a1918171615131211100f0e0d0c0b0a09080706050403020100,
  0x2321201f1e1d1c1b1a1918171614131211100f0e0d0c0b0a09080706050403020100,
  0x2321201f1e1d1c1b1a1918171514131211100f0e0d0c0b0a09080706050403020100,
  0x2221201f1e1d1c1b1a1918161514131211100f0e0d0c0b0a09080706050403020100,
  0x2322201f1e1d1c1b1a1917161514131211100f0e0d0c0b0a09080706050403020100,
  0x2321201f1e1d1c1b1a1817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2221201f1e1d1c1b191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x242221201e1d1c1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2221201f1e1d1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2221201f1e1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2221201f1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x2221201e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x22211f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x22201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x23201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x21201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x21201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x22201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x21201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
  0x21201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100
]

private def B : Array (Array ℕ) := #[
  #[0x110133306604011660653233110416605530, 0x1063213461211321410101412331010336500, 0x10022535415331042136146440336236600530, 0x100066166361631106234140634243555465550, 0x1000062404343462146402632005150526521060],
  #[0x122650201525356232110162143442500206, 0x1042426510100242544136406362260001401, 0x10012215643330465632442220042244450502, 0x100000553652302461012112560326603543406, 0x1000006511225621421336102002641135034403],
  #[0x125120333532062514162011504352453064, 0x1026116112043316262044662542344646021, 0x10024303260561140464545213560665461042, 0x100032206530521505212501320322056322061, 0x1000021014435230552620025151315504355032],
  #[0x144011640601611652435604363126310156, 0x1046444402100320046051535344230360300, 0x10006406501611304340562112623542200633, 0x100000234606511362044330446661524140125, 0x1000045102314121332032426542522636440655],
  #[0x141132013654364134341021252600304660, 0x1000550004153430343633333446052506054, 0x10022030155100623514616021110530200226, 0x100043546403655356340010543141136505054, 0x1000036130545542330530512314066545006642],
  #[0x123022652405234025410106530344036260, 0x1052633103364653120566511565224032534, 0x10041021332223565665566132425634030403, 0x100024643444500033535200543605115043064, 0x1000065123042140106420444666544006052336],
  #[0x146660253046123450050566134160630534, 0x1002350052130025321661341624160123400, 0x10030425535310502655623006343510145542, 0x100006615661001646020223115546430534261, 0x1000035502533566160435344620431200354624],
  #[0x143255623545030605253334321602505443, 0x1015346665151561506651013511404165506, 0x10012310321334414646126300420605325015, 0x100000616354542115062023123503602535025, 0x1000065145416556264114336042310204436211],
  #[0x142421366542601626161454321011433306, 0x1064112515055460022560032456060503201, 0x10055314041155624011222646550025224533, 0x100015613421012236635610100000012524652, 0x1000005455066241600350325330311006012311],
  #[0x106356600455422163443244620266411555, 0x1013331135225063440321414300523015330, 0x10061515560236051613503636200336003203, 0x100050004016450351261522644600131636306, 0x1000060222511623523551553536410043134054],
  #[0x120201333360225046024220000631121633, 0x1066226315651626560230663602465255230, 0x10002546243321334365052151102106424632, 0x100015611015601016055410516405124466231, 0x1000061316414606022610432566303223443121],
  #[0x11441663234261134054125026543155566, 0x1201562114226146003456145050456635244, 0x10506146223230316310154635036520242442, 0x100301035130012341043343062065404426636, 0x1000605123022153421030620425031612152220],
  #[0x120526313100464013032220662313433644, 0x1015204451500314345224320664160653265, 0x10013131004331513256563100511036254663, 0x100030304426563123550123130253523151226, 0x1000013116354120043211543040522640636635],
  #[0x140513644101553656150103426353005341, 0x1031523525154526321535606121334332112, 0x10043221611016316044351306200026040416, 0x100001660544353044253035602036621604602, 0x1000001446510034450665060505235211006036],
  #[0x144545325164304342450035366321452132, 0x1036456024262505106462041301320646101, 0x10052230604432201321665021562302045351, 0x100014032644412365622355042035063504113, 0x1000051451015202625022211040121040220154],
  #[0x15560101223221134550264522354342162, 0x106061023453410121060644245522613562, 0x15006654530266205302010222036261306212, 0x105000065603111166105230256314401001314, 0x1004005330105022136100300226416354161554],
  #[0x165321300360204005404031566062302610, 0x1021435612541051140006044335543102240, 0x10053404636054352161606323104544450526, 0x100011542326340655446002636546204620336, 0x1000055302603635662120105100153635140426],
  #[0x122115502425142355034621005404650264, 0x1024665545456433125062211420461453664, 0x10043423301365241130044465534166560661, 0x100013233501136542146044060354613355611, 0x1000020214020410360514000556440024331160],
  #[0x100014505432353210546001042005334026, 0x1032663563204466400521311603211610520, 0x10016255623420554150534153431313626603, 0x100035000426066564540512032443520455462, 0x1000006456620050411460616306303530606406],
  #[0x141003126214360303430450001500115122, 0x1026550020525562106316042110253453223, 0x10000323514640353203451452661642460032, 0x100055133415356652206050230016062542210, 0x1000021233062115334404501662346661560262],
  #[0x101122215655114014146362006552351345, 0x1015352346124141004521426065132303105, 0x10026023314563302033404522141026134463, 0x100004206030052112045131512126033314446, 0x1000053356425116216020403325156201221515],
  #[0x14601311556640431050356566133600233, 0x1306261225215250526153425441226430125, 0x10402015420402310125454153130362426225, 0x100601610000516220360410064316541055635, 0x1000104664031215010323645142261055235113],
  #[0x12611535666604251450403101615526516, 0x1502144502234305632030343564654216506, 0x10304324421621304603013332405125336330, 0x100300464650116104536436115246632646661, 0x1000303162153111100320054115134414431320],
  #[0x150204504643054304143110062024135250, 0x1025002665611046222451140244011125363, 0x10024020541035000422655326141565652442, 0x100002051654062015563010340150510061341, 0x1000030002002541026064043535656540232240],
  #[0x1035631550036220564021433255014332, 0x1230222126330142465505536651411402460, 0x10500544552000526350620153566046551044, 0x100050041131410433062016554116136202023, 0x1000660261435020665315656056612552021210],
  #[0x11211406203606456342063364234234606, 0x1204235650104402542322252556650001251, 0x10201250024603421241201220346321603635, 0x100506531121402526004356115133645102046, 0x1000504233215504346642460122232503250621],
  #[0x156442240035651423643313666135531432, 0x1024332634054120112300001210101056225, 0x10065430131000046255322366524452033335, 0x100015251360060533613656106652153224355, 0x1000066466520013320124256615066105214615],
  #[0x10160002256332364314045134645166, 0x123405000566200022423125143244141215, 0x12055604330015236060145540334311402225, 0x101046601100313464350443406432036024502, 0x1006044102400262112521612505364253632132],
  #[0x156554405245136350052024212462531012, 0x1046335100336111531251545130314052535, 0x10036512004236121365561305154510523632, 0x100032626305105245551632222401300254543, 0x1000052011600340350124502156322154405534],
  #[0x146151000604346126412264450432450300, 0x1063430015110422502240653340425356113, 0x10024164001253113655336306422114632256, 0x100063430046141535223504015222255550454, 0x1000015106024253433464656666216134532611],
  #[0x135020122122232163110150245053641212, 0x1033540225422160156005614645032223324, 0x10006510004216541251613500032245134666, 0x100021360635412066531315405131464611343, 0x1000046610353535420006416135636524141516],
  #[0x125106146104421322505624453505123654, 0x1054506646031302444554136233236534500, 0x10005305615415041205306234240221360453, 0x100063301524362454511360663222251543201, 0x1000064402125451501366210405515425522530],
  #[0x165066310603430133534344310332511131, 0x1064051161242166665443164653440110630, 0x10004040632055204565064125506340062601, 0x100060054404450412223533601133136366431, 0x1000036030235240434210234662625636115630],
  #[0x110423314264224055062114131612221661, 0x1060355644660406333015000333314030442, 0x10040403643354166313315032650502044542, 0x100000415065033643035664165126160415515, 0x1000040350044164361563023540340616550663],
  #[0x1311354425632564606232451000421363, 0x1600320025003635042222160120441302142, 0x10300004144020026024655312563453154352, 0x100100202311064514643162261363346505641, 0x1000300030506156532125564565022551241452],
  #[0x14242240143226651640601535403225426, 0x1003641543462652541660631336523256541, 0x10003545633253005126566356421521245436, 0x100003201006330636063400041055243403532, 0x1000005301315544546202665453062444342011],
  #[0x10052313254661523220343415323045103, 0x103644504363314062230460336052564061, 0x10005224631443652100160011526222242244, 0x100000012230232240053266140532410006563, 0x1000003404643305065032106015046235316201],
  #[0x1123065610343666453361500216634433, 0x100244411321034626152515410303160503, 0x1030651164532603541141632156640051601, 0x100000621201100335461206446246415006643, 0x1000000523332632513446326430310016163105],
  #[0x12011015002344225050630645042620335, 0x102350604036624235000506423644355135, 0x1000206544464332626651343361045506143, 0x10003640045364053644045132512361660613, 0x1000000355321125465606163514562535603411],
  #[0x13566031624561001365002036346002621, 0x104555365122361156330115121401662636, 0x1000650344330120164211343504611404425, 0x10002404056605620010422406556633336462, 0x100002656101103443620531224544400034135]
]

private def U : Array (Array ℕ) := #[
  #[0x2053210061144546603642104611602645, 0x4333052534342625160402214616230162, 0x3061442464421146626334054516414663, 0x2451222354356152153145301414501344, 0x5166456206624331031552211556240244, 0x4311602445631535121336054410215132, 0x551120144041043162462020603234624, 0x5401646335515323456543511545425223, 0x2535361240416320633555130446236413, 0x3063652535400604502222503560105554, 0x4513050461642224463024646211645, 0x3432062552461360061456215445353134, 0x5156510322521531236504450052634445, 0x5650654406351242011223154106153062, 0x5464222143051332212003162634350363, 0x1456533444203545265435022433644454, 0x2045101403425100141411121250445416, 0x2362511043532351001536003202034411, 0x4230225050334145325301055121326613, 0x6526661150361341031065223123640343, 0x3502633004310143604540125622154213, 0x5232430160442400101555043226545053, 0x3002416442651044612640236130544424, 0x331053225434351631325601556030256, 0x5031110460145143123340512601135622, 0x2262425601153344236621016626304152, 0x3051304635151253213315363462645225, 0x5464014031010333664232162124652365, 0x4415464543431566204654441246341003, 0x503252321054334621325554042005233, 0x3100321663510304621026025605133204, 0x1010041616604020440450312323353020, 0x5060011654246340145434634236050366, 0x4453005244341334450500152603162033],
  #[0x6164140660440454551256133522463646, 0x1013153110135533543132212252131561, 0x3002156206551650252355423443550510, 0x2462353342234202200534402663133633, 0x4005601265360551144311350303313105, 0x114413654221200665404411315320210, 0x1432054464611532541421123651631035, 0x6010161251120603641100642545304344, 0x6231233046146663636365420156051230, 0x4336010040621602365064162546536441, 0x6126341636260360365650500566353333, 0x5443260230351022202306421301064320, 0x3532503223261152055466136334204132, 0x4345516423644446560651562443636642, 0x6034034240414033513241663440204625, 0x5121010220303540613146654241300116, 0x5450642160551502012600623332402350, 0x6120325554462641546313212634652552, 0x5650012432105634563056501365415614, 0x2160034202242210304136264540400253, 0x6062636156426564241112006006061114, 0x4003002264516065616221611034025650, 0x5065221506204330020126360120532644, 0x34244330001035166604613164410340, 0x1424002126012315442164021532341011, 0x2162224453534006323155441500531334, 0x6665603041544152325651141520255466, 0x3040503211060030233160213325056116, 0x2640164045022120020133313233424161, 0x3332523503040032051316402452225006, 0x2166425100311510620002234653000003, 0x4043432326362632121514642241664431, 0x606421601665012564302251206254162, 0x3312654211216641023601133060651621],
  #[0x5252241261423245231541423130621401, 0x3326066323005632460115434662633650, 0x4054424540422612363554216134342620, 0x2234562461365304253450330366256244, 0x5612121655056135521366032635302651, 0x5134451350232213646331601444222114, 0x622546226362315606041666510204200, 0x5153060561645126631536330235206624, 0x1263212105554216532520214131351355, 0x2554240516030612365250023203233104, 0x4165203152621116110014433300133053, 0x2113235624013450043201021131235626, 0x3124524206255435122064106556614400, 0x2201626066360160545361623403615532, 0x4253365432316111432003222553332535, 0x2306322621551005351124621452423221, 0x4330406044362321062356343150114053, 0x3010503143253616104202315223135655, 0x40260143451341454140245465545344, 0x2651512414616034661250605343502135, 0x4264041041315616246103111612325122, 0x2216100546051243235254663302422340, 0x6000053516216340410134513451025063, 0x3515344153604550220224066546554141, 0x4366650241543230236563345254451533, 0x3512324005614250300212021060526203, 0x4640136255431211036316153662613500, 0x6442151341202404560463624066121236, 0x1650422342230545632514445424065345, 0x4362421623321301561053410522265160, 0x2400122201453364662630400441013565, 0x3355400441605111466002000323521166, 0x1013435315240462103555245546253451, 0x2314550631345234616460413352054306],
  #[0x2300114422011063421436614263223122, 0x6623440303415022402003532446026010, 0x5326662323312561562501434035316610, 0x5136413034100460126136060004056422, 0x1141124314535613656004635615336533, 0x642101523141531403325451344555444, 0x5053124516223644312053200232253000, 0x2622113354612402331510244232121325, 0x2214141326000220634422546165164156, 0x4335623326004265545251216530414502, 0x5621624244500232645106055431241302, 0x5020313621056656414122312246346115, 0x125646600264653021606551131105506, 0x5560513650240631423440106103560215, 0x3104464236451332265606103314446133, 0x6543116463642361645626401210325323, 0x3025364101123264422123423605345250, 0x226123453365413313236343546452135, 0x1102644166322231543645063156243235, 0x2422646311650465232026032305456663, 0x4222542351416361342440153605061624, 0x2624504100224310026035350045001160, 0x2042306123041530454564600441325405, 0x521624023226606566356630426161534, 0x1046461054152066113655124404134533, 0x2000152621326463662410143362410362, 0x5330523320416164006561646450253654, 0x5625021214243220400066612465450250, 0x4406634116564115323052114146603430, 0x5362535463520644230242352625001266, 0x4554232013643431421464262313454056, 0x6043164032363205316446432512442366, 0x30124201063164310601255302140000, 0x1454664410635202314064454036263543],
  #[0x1505616563251036020300212566644622, 0x5431463563602502015406636600301245, 0x430662315016100433633565453442010, 0x2224642314404446015640140402465654, 0x661425611015512246424361251624163, 0x6660004055616112320613634404244352, 0x6453633625255346620533026540241232, 0x6331105033334364203614314225022616, 0x3502625631501121456412446060253246, 0x6025514134660114214364355552111016, 0x2111215614661631532635616453511201, 0x150436044430255122515116145625316, 0x5213153053314504115164043266233025, 0x3322624235136521545460453116420320, 0x2224616465442114625105165023331211, 0x1652512544024226236264644124201430, 0x2011612011162443104304221361303363, 0x2033645014003263254413563053361655, 0x6010230335524205064252244634161125, 0x5212535416602420406556105545111455, 0x641152651521214261502164034240022, 0x6642135661363255611046420442001361, 0x6110203614213025401502204524655404, 0x2551614404545405220064503312206612, 0x523552113453414010350624012004032, 0x5361343600201640530633050501043443, 0x6651316216563413313061236566426103, 0x4661040432606520315531553355564325, 0x6612410221315662353614220611542124, 0x125334164404204424060013066312112, 0x1412363402342135126413110645045135, 0x1200411554204426114412022135664016, 0x63515642353315503142551350661030, 0x5360544603262154545234430541153351],
  #[0x500251623560116464112503623366336, 0x3204450311033135025560526515163452, 0x5403640614216230145055436433632255, 0x4521253636164065123515346304664606, 0x2220646063251563642512106004545131, 0x4605634024232642365225241550321025, 0x6546404001065265633063334423664623, 0x5166105331531530303456553304110261, 0x6201560635145526424645042524566354, 0x5456052121020315462205024602143240, 0x4601514151320103154260651245555312, 0x2156343465230422130631046156534330, 0x1404145114323214431544344554064161, 0x2345041501322225566236662163010562, 0x1314411023116023505504645125251163, 0x3413641403362243312421011443523426, 0x301650013433520146112223415466606, 0x5022245245661233114441024265402111, 0x6501241205056604131041545006065245, 0x3141343242410416356612252030115052, 0x3465010531104445610406301400432230, 0x242330232124465166103651311455641, 0x540513046445165205633036130511110, 0x4542250012644314022063561345643333, 0x5151601640030616004446223331356316, 0x1554564561163505146612642123363564, 0x2146411634114266053401343546033000, 0x4316366333661514501452516554422325, 0x5316663425540230210450356316342610, 0x646422213304001262536504110434505, 0x5230010033324233651622532631664652, 0x1055125452510132305141140424241154, 0x4024140145612624110203410221146323, 0x4646232136016305156156115122316240],
  #[0x2422041335016054202206202443533502, 0x3534451051150252540252064300652521, 0x4050520652620140165325001243130613, 0x6555426436561503455566342255650314, 0x5212164012021315554032303026651221, 0x4452160166433413504260232203663060, 0x2640653030233413410456256010454353, 0x2026462314303325164215023636236602, 0x1553233353141415223315523042354402, 0x5502356045143665021420113634521554, 0x6561325350043411635214666103426040, 0x5252666563543311645060443223646121, 0x1421425222511253310016611602405060, 0x2252253041205560612002415525364603, 0x2460114102456143625652236163130360, 0x5366223061266452562431114544201113, 0x6003060606264066502056500343165562, 0x5140262464662420604506051252113214, 0x5514023162205332035410652116634023, 0x1041615225246130220406540013065305, 0x2152146231135104531364041003322600, 0x2300100141166565240231463434004306, 0x2646435400123252331235120531556611, 0x4230520452054465210360310005065522, 0x4452566244103440656016230323541365, 0x5331662012353324515456463605443361, 0x6615563663065332502154065552055414, 0x320321300221406210502454062055642, 0x1461621241444421450560320641445351, 0x2252321122065111663025505146140553, 0x2121646426643006331041615000152414, 0x3415564001651024345125146464515323, 0x112214046026624614365235305050320, 0x6201603434430651540650323222140104],
  #[0x5262161451512461565203234004105466, 0x41411654226546101651564053252644, 0x2101623654516326514664320126023222, 0x4346211243621646261313341526123036, 0x6331156426326451560353520164660351, 0x1543643622536610543305006255611652, 0x4623215311661200625112200563063121, 0x6300532022040451551102055226232533, 0x5626316144644221516444440140555653, 0x2526111135153621616036540064642625, 0x5063032462065550204433211014305156, 0x2333652056132240611551045066641416, 0x6506426656646406563600633466431333, 0x152150214623514116411563135010033, 0x2431422110450063640422566151130213, 0x2422302412600514135543124535506416, 0x2424131426606655636116132115136036, 0x5513110515026110002361651651541134, 0x4114465252252156426343055231203250, 0x621263656035305036623442062141034, 0x2114313256505456563312144102662510, 0x1346435342332336210406645334303151, 0x6465460046510550312062524053164452, 0x6642242104500666533131354431465443, 0x2063163650224152611536461645000341, 0x1423523352345514632300516336020506, 0x2530165261345246465621540415511220, 0x3034456023452625103566516142645566, 0x5532606346504263534040143021522541, 0x6424346303434260632361200535006212, 0x4352344015531266335346422116521533, 0x1160452012132113564115345564025466, 0x1456334505366144056414636353030122, 0x3014625526661665526501334126511004],
  #[0x5541052524464605526564502361600621, 0x2605144104414620612134433315562230, 0x6055036462225422425322453055542263, 0x1045545421226551632251200424514655, 0x2152242601240034352503534632363435, 0x41425622561153246025666534321452, 0x3626433316521161130106355200025160, 0x2623530653541616604405156443602656, 0x6065656621023521012154660615560513, 0x6132242306626325113124126334144121, 0x4526602065614152354224653426613613, 0x1630545421511220153165640026365232, 0x6225232124023123414121642624203024, 0x3433365460040446440662411005216261, 0x236232526135222311633436026413122, 0x4346163326650631246502656156102116, 0x6462203440644565402052425300102216, 0x5645416416154556066062251026264060, 0x222211531516513416502060426215356, 0x5265202112405550244012665335132105, 0x505141364611125432400052330062045, 0x5521640116300222130456634053644014, 0x3664134033065615636144206101040333, 0x544111453364035635161532035410443, 0x4102424503544014246546254014531145, 0x2143140413500005234144650362456361, 0x5121064420165546305336051232132154, 0x6444110353360665254041501163600602, 0x2444110521506642521263312300514006, 0x2636510412262036310563003654564424, 0x2532136033213561163260402360234366, 0x3626434234013365331150225203125524, 0x3451000660446323161052123651423151, 0x4466064422640354434134461222644556],
  #[0x1165443524406210025454015210605606, 0x146651215466406623125350421501132, 0x1124305456363262151502151244335133, 0x1136335444305665416340654104503223, 0x2624555011645550126630564255056264, 0x540626625352423432023036010221165, 0x4640641305244221622326314543022124, 0x3023464352352102553401420452626366, 0x1312245626633605140002421030345614, 0x2403430145255621644444320466165032, 0x5540203612630611264060001165164005, 0x2255213550663422125634466232315013, 0x1330410453526541235442205116346526, 0x5015656360203660531122653536506534, 0x6021265504352256435414524213460000, 0x2255522404106660550203112424313330, 0x4354244660564465260364050333650662, 0x641040200503135305536116630403401, 0x1050045343224411102365304436105141, 0x1340210534260404206536230403203360, 0x1560562651364025126504223646302325, 0x2252050544365520062445331562444535, 0x3563066363233421220512100236434134, 0x3612222032333052241030603561426251, 0x6430322003031512050660646213503663, 0x5542446114115454544264414434255102, 0x2652321003632621604502002631606335, 0x14623226514334300514115012261013, 0x500156526114061524142052046323114, 0x4664344321656314212343243421254226, 0x1254534252351441041045052533165202, 0x514211644355445634533146631641000, 0x5025611652265252653300424023462265, 0x646351032264416063301632402160335],
  #[0x4264126104404541365523660506160454, 0x1262150246126320600526342144161235, 0x630465031451400006510013130656462, 0x1001030161052236241144244124504046, 0x5516455031630360430231310022652154, 0x5643660360461254223554224436551543, 0x2516435340262313234334634013004340, 0x1163503434215241014446405144335006, 0x4654435361566305643035010355025110, 0x6262003226451611221010045053661402, 0x4040524160644532010361436300334345, 0x4144260641225463143040405362061164, 0x3323060211606401050550606066133011, 0x3222426435520054401553252500545434, 0x3120316254556255020002612314626564, 0x4161343202552362103500601523223350, 0x4535222252035163444300565256630556, 0x5065051511001244350135455530352341, 0x3312155030462003252422013624051533, 0x3316162400302544666010164155032054, 0x5542012553560432231161404312044224, 0x3622543256001663451511562453136101, 0x6415412001223020040664550246455455, 0x2343304251306551314116345461631520, 0x3666550514161214046641504202645524, 0x3441103410032104213010132455412234, 0x420601602541043615242531130060265, 0x3112015665504423355211136166216246, 0x345330444502460640531445534213330, 0x2353460652113360414135236103402603, 0x2601206203103405225122335632432342, 0x6360545015400363110515336441343321, 0x6163351345610310101011114543566125, 0x6632566542605315242441552551401205],
  #[0x5034042004236564411262502340016620, 0x4632116420406513132323500303533150, 0x4334646603104510331304112541060366, 0x3506016244064360542011102511155406, 0x533036646304016304510355561602141, 0x1612602153046442234032102152151222, 0x5213534145022125540653102350242532, 0x3311166033310452115512412146342662, 0x3601331135160341123342315450052400, 0x366030366116005303422252141452060, 0x2164260052411562450155345110001066, 0x1151441531540044355564420153663216, 0x343203432236504226520055400014200, 0x6666434132325666532611626543554421, 0x3153541665066363145550554631164313, 0x1042506132662250542451152331420415, 0x2163453232604464221323411262563341, 0x5001221360421313333001306641306510, 0x1215641413615120213014551515552500, 0x3342141026604541061344122143645322, 0x5431351035211450561513555402663045, 0x6065263612606320411310312230321663, 0x3104324265025122422640661654415126, 0x255435612522543524640120425410163, 0x2013405134156110341421414065235214, 0x2131022346044366324366541404433264, 0x5511666634044460320111041426350634, 0x2416260442333606215021151515413315, 0x1032151101223360164254336354523544, 0x3654003356252044541065014056336332, 0x61114544516200461006411646044123, 0x5405561322200531364163256160353141, 0x2026234541253324233165022042432320, 0x5212655243324524015310314055101105],
  #[0x6330331233301434313156643523324244, 0x6606113652231645462661143166624051, 0x1212311452160414035025250305016550, 0x5140306212205230234365033626252365, 0x3553032165010442411305200663301524, 0x1326143451500553661254002502203543, 0x4225105554522460466463562045425342, 0x6210321633435536323554064660622633, 0x4565022612301503124222611514300162, 0x4360663442101542651526115535142130, 0x4016645045650033440150332002066126, 0x2343651350122435222025664423266452, 0x2433356455524202610360423004003064, 0x2004305405036642143130153101654560, 0x3414153244050406210020235612626015, 0x6450506621100464142301204365653526, 0x460252164261605103506406642564126, 0x2250213145655425021043045236464434, 0x3360522104620650164455163116230025, 0x5656524436140660241506342022025654, 0x5201412623311452532413246541503364, 0x4536241450343646403312410634123206, 0x5400616340505005066154543133634623, 0x6354114100653210514524226263354430, 0x2155036342612662004305035510011144, 0x5546032233434366040014221413046442, 0x253141426005525155626562321260424, 0x3433360425255433155343064302143555, 0x1012404303012006206042034116254411, 0x3466531355560426533535042556256235, 0x4404564154152211401166026334222450, 0x5323221436026311263410254654363222, 0x1336605262212641063256505155152553, 0x5403635113516023334002310001062520],
  #[0x3123025212202554160333365644363166, 0x6104624112043105252601551614023254, 0x3551105136615111511036245143101266, 0x425060312343423460223103451651555, 0x5265244526504051563656531233216144, 0x5656335130510106531450602406610556, 0x1350645236135415565116123605460263, 0x401663665523652235036144025003533, 0x3462425662033202464323535332656105, 0x4136444616222560404223232665332246, 0x2134346205245240506446326642301525, 0x2046433330304052264514234151044630, 0x4416406146413240414111322260112655, 0x340056404351423456632142604411562, 0x2040162535631225464451603025540161, 0x1636554666134342046335344565434150, 0x1605506501626513251521145603436166, 0x652604112210613663520160511134145, 0x3405562050635310013625260322102021, 0x642513465560262354420606122105211, 0x4205510024664365636521234510543463, 0x322653063430212433042401046042161, 0x6514542534565026036032241232303454, 0x6314112532416514060101614430255666, 0x641223653041504335104424363522352, 0x4100504124034154241605540541242622, 0x6560034102261564425606431402662405, 0x460506631503415214466401415361361, 0x2534140423450045206434516062435256, 0x6341464334153141226151366626444053, 0x3130415626343064363504325434253231, 0x3263212560001251043450045645564451, 0x3355204513114323041036536113436433, 0x4436103134261246324032061226260134],
  #[0x4625336530222665600624430446002220, 0x140645110305345606510122606506335, 0x6263245153135201262215600130354164, 0x6035440320143166063550160440650640, 0x4623231320162055203053523543203356, 0x1365324615462633460555613216240644, 0x252152216133264014306650350420614, 0x5245040524604322646615166450053310, 0x3425425355406050455162446532616521, 0x5334653426056120016554045246352412, 0x511011403262065544342515002424415, 0x5000411452455666054120563321566424, 0x415245104314154246031515541242233, 0x1623410334445063152310104523435064, 0x464601160004011366351046616454341, 0x2242610225615142463363035332345222, 0x463661202613314543611451205056566, 0x3625356422126421501012420200644425, 0x50003450245536631064051053251224, 0x1453315466631154243513011546200301, 0x3102433215106433602046414422614602, 0x5440661626513612334465604152545645, 0x5316430145141530314442445451150265, 0x6662000623233455356365503616552414, 0x1242211102304561664360362530320535, 0x2525666553440533014230624440034011, 0x4204456223606123655464552124355000, 0x3323461260260534321536551325536211, 0x1535251055560433261601354005064413, 0x2105456411366510262031403033326251, 0x6001064244643162544012230632623212, 0x3324352144136130540566414202245245, 0x5116340421055601605540344214334546, 0x1006556423064053166060363546636315],
  #[0x5516051630266152360401316264653223, 0x165505002603160026504066451022344, 0x3650066352343305315224450061406621, 0x6031521223223251043260410006311656, 0x1564444162011036645350333211010411, 0x4361301335410245426310013313354662, 0x5035266543132653631224342253322444, 0x2621243102301105122445156163456215, 0x1202501601426026244155020135300531, 0x3165423362626424626244162621630315, 0x5504143363064603252114013351133460, 0x4643333154644003122006125436006330, 0x3461221236056261342261416064463011, 0x5403220246053116550140441503514610, 0x6035220042410201465451012354446541, 0x2365543620656430250302302230533045, 0x6265342065415205162552564465520245, 0x1513153216451204254106515132226342, 0x4604134530155045533063042136205001, 0x4101031032344321346064350462365422, 0x5544314612252562405620156505544451, 0x1460633243553136244612021216031350, 0x5134160243120145642643011064235310, 0x4641413064400540403401544044050405, 0x5506250164036116116024151633435564, 0x2022521604541045303603052426154445, 0x250325646604224653244505020062431, 0x4254415153450300126101035544032560, 0x3354315205104234600520521225405032, 0x6204056041423436141011305063320300, 0x623061450643136321446564123155014, 0x5026156162665544425401322246100254, 0x56010144040422354216222353626361, 0x4056142111412444212623433345626005],
  #[0x1465155443344360231416656564440156, 0x2664211302405310416560114323525602, 0x6243556251203152300331634134534342, 0x463514441231054512045143320042403, 0x5215163322301445225534365244024622, 0x3535546150514126242022100343425535, 0x5135210356260062151454442036413020, 0x3315620004436064430511630455032155, 0x3431646556036342604033423011535640, 0x3565502556530426016545322343011225, 0x343062626036632616625042514665565, 0x4231202552615254102122424643344, 0x4525640216052424624646236056346411, 0x220425533214500144032331264140161, 0x512534634206321030043150636262223, 0x1462261002641141665440110401233131, 0x6346542552250530304336155623545301, 0x1414562355140560306414426135626614, 0x6601601411036652222045054526003024, 0x245554363331210461501661630211365, 0x5066126403320335621364230236340656, 0x4450161620565613360045434311144640, 0x3604326434343511543001033651312616, 0x304365361343102515361612436003501, 0x5144332415310522224645216660314334, 0x2336024360646256061040054531551066, 0x1036400463436521263560515314260262, 0x2551150416463114025316002625624116, 0x2443414331333266446342332443240423, 0x6652001162311205315124654243123535, 0x1352656044352621316364361153636320, 0x1603141632526416545134436356555250, 0x142045432111320421650354464450614, 0x4614464526635564442505501352121361],
  #[0x2615630531116210454601106542616412, 0x6504513202026014412002546036346163, 0x5015226150410205655360535104645440, 0x6225036062424463316666443101344450, 0x136021231361112553406226625320251, 0x4361430302112311650625104063510001, 0x440140424503213561154441321312006, 0x6245100405055541553143140100061125, 0x4426450555404042504633325453314530, 0x4455640620101121365525233115152453, 0x5116620350314333516622114553532566, 0x363525554000336343665356651651036, 0x4651622065213203106440202421313411, 0x6311214300406656543115623665456234, 0x6014504123652544056025060500310123, 0x5563322245351625134042442304034426, 0x446460515156653253344002036063102, 0x1335116106615410604335266554602316, 0x5633413402033123144630425021630466, 0x5336556604113465342623035500416315, 0x4145243016656632503466334246666015, 0x546121124035003165012432404612034, 0x3106161630022460231512020403142155, 0x5434255152512540164516506035634054, 0x510563263256015056261503651412341, 0x345015316344500443226610122153035, 0x3352362126144152540610066111036430, 0x2625450611036506543651412605222441, 0x2222633360066150634666104023600615, 0x5204153264610300550122301001035130, 0x5466643062441414454030054626506555, 0x343366513124663656560422435551334, 0x2533432145342353530312041223140505, 0x3413505365240163541236362215121564],
  #[0x1231562132062514632433106631242035, 0x2563604606626002642152262550204002, 0x3532102144144215225633141602141126, 0x6436116462262165510140531431540233, 0x4515232522014030466121331602310451, 0x1355322631113251026251143406255156, 0x6656205224656546130043232644150142, 0x6565611631363133211330315543255644, 0x5143340525111503351452315162543124, 0x6435362054004516365043344456262346, 0x336606032510233204162212666042510, 0x200540323323256263212050452114542, 0x6630635401134614430432113523121053, 0x3244540364530430201530240156125225, 0x6510540256465613523052161310035546, 0x3504103612033165461004234144310325, 0x326415662502034564231235130306142, 0x215634116252003103112533320510452, 0x4411364560342331231004051541162103, 0x4563632254105462553651402046642224, 0x2300120610241140403600256650245351, 0x3514350432512634455325140601312303, 0x4436653042660500565405220262223530, 0x2216630160512352112401656551465223, 0x6120204200146161643341134060453012, 0x5430466606365432213443034111326653, 0x156040510031160004062564000540101, 0x2526465550666561264403546033052253, 0x1664401612364036501155221064220254, 0x4465622252461423431253253534261604, 0x1061432032433125241465633366051460, 0x614465123636053212266011344303121, 0x2314463206116620505232155612323232, 0x3022311455515161235244420431504606],
  #[0x2245605631324356335620252515004241, 0x2313535604331361014044104541330652, 0x3032214541034432230001056400640443, 0x4464264510462631551552142100216326, 0x3510434136043304446004310150024652, 0x2145105026116203660242412325350465, 0x2213322524114550202501234404660053, 0x4106250200613323405560421132146322, 0x2621522235164025565440135165624043, 0x10062505500032543341315206260353, 0x3230324262163366350466012005321524, 0x1112401140016035512655022226633133, 0x1652301123616061432531316543043606, 0x3443241501302456215152266332450316, 0x5605213360624615221336155224024543, 0x4404666031625361015661623314151253, 0x6600425401151240342524501352151140, 0x4140046133330246622206552141600113, 0x4660664455021064566416066234353542, 0x2603005355246442000002161661120536, 0x3665622513122011162045226441134126, 0x3401366521036354103616210125563455, 0x6304613565624252320112101314103066, 0x4265323140230015145645402323420604, 0x2344656024535620450541350643423552, 0x5561363444320540352562405551410354, 0x5302446320653063615500163261011016, 0x6440101642441631552101531044116666, 0x3635421631060100210160043056420262, 0x461561503645036035564045400021502, 0x440656200535322161032640626422652, 0x2534132141652565342244010553236634, 0x3035404166152524116241315200113352, 0x2152525126103252136416615423326643],
  #[0x5425215345061320153205224501315546, 0x4251660321412024145523443506013125, 0x4223656621463046462353344611064252, 0x3435434053620652014165326541341412, 0x6530052245465261202615135643141021, 0x3055311000551042325123362344640113, 0x6405555351111416620402133264326205, 0x4201644240055400163002400635446064, 0x5125614515565125450003533013326245, 0x1023114425453664602153111013134020, 0x5515424455362613630044010301416561, 0x4511352005342403126650164004663460, 0x4205201336365264303005445243666011, 0x5624616520105462544200600553421542, 0x1404062456053403256152522202215365, 0x5543632001632204135331522544326216, 0x6352123660242560560015013546462000, 0x2663034540321123143042121412250030, 0x2604252113513140061164606233363406, 0x4506205661413433031651105620112261, 0x6101546461065035636555515621256503, 0x2234530420235232416551655561403201, 0x2236513501141020243463565006521423, 0x6453320240512146426503345220655313, 0x2453564105633211131451664655145100, 0x2253506551635044464634622214055023, 0x2310634463525106062221063420110556, 0x6004501235532321003434136243410535, 0x440324563152251264503111013622561, 0x3522544442133133522644315235440231, 0x5360415640223545262123035422102013, 0x5435563360422426422434600344361632, 0x2323025333621435364114640451360321, 0x2304005453321201004626523355251265],
  #[0x5050342246102421121014034301255541, 0x4032232262462215243022025545240614, 0x4366051415041262645346143623031652, 0x1445106564562100544616423340152140, 0x1500230562026560152256064211541661, 0x4250215560233204340344644526025525, 0x6611416642632465566653132464321354, 0x2103110265405365162324202015025436, 0x3231553056445212510215213656163163, 0x4140432205165200162612012451615160, 0x1645222311063211610412553523041601, 0x3324204455564665440131045500664511, 0x4235656441341111130555323445143641, 0x1026320411120550125433151415511014, 0x430146232322224245031664143141455, 0x5142244413524651523450402145626264, 0x5544351066164331424255010360260026, 0x6505306662404364242544264150466166, 0x6214152024223354044053104046346016, 0x6611403050244445525556503135411362, 0x4165061150640304345655253441542322, 0x3356013101262042420536142514336233, 0x3156523606562550303225363226145013, 0x3460326653366323011136655520361526, 0x5331460320000162265302016541455320, 0x1665413021144454532216624163136260, 0x616153422630324346516611512620031, 0x4222603516215225132336512413345452, 0x3664461256523556042415301510144455, 0x4314603313454261240266536351106060, 0x11331320662145655245201046155660, 0x363331630324506210134613312611005, 0x3050013400110213412366211513140566, 0x4524024005030005316313151520216412],
  #[0x2360400414210643133265551333435362, 0x1255345311464023124024246333104151, 0x4003451156102520666264462523255515, 0x6336016540350421056206115165565642, 0x2034250160534043651563224336125013, 0x5124502435363026516540406155303163, 0x450255144364666123363526000411216, 0x2106144006305240550256212532620513, 0x5036266463010335640536355426314402, 0x6355462366303354221435554603436350, 0x1064406136013014213622260262511152, 0x6165541564005042456102033424461011, 0x5134342434215050102525512543100323, 0x4335040430003504352013366421410232, 0x3456054440565321560163204601033201, 0x2130400361405241354532366650242506, 0x6106400112144135660540205045166030, 0x334633242310512314266210453564662, 0x3010312334123355615411643006546556, 0x5321042316400410216313552356111525, 0x53664230366603240500510602264213, 0x5264646463301215516325333340345140, 0x4025432242623654030535125103000323, 0x6350456635126452404422451605006405, 0x314632462014443513334243111105021, 0x4446642521602050633045640650430300, 0x2316541621231215601042423354303233, 0x35302324446300162444515034622446, 0x2144153235053626266304602225130553, 0x640320241625564604256635335032521, 0x5054022432552122446241255100140645, 0x4103336266644464320331622201332042, 0x1321135003240300522300350645651233, 0x2611535154556561453163231031124540],
  #[0x4566530436231214405350663233241306, 0x2055006366403413452053465216160244, 0x6054243566252606433663663565102505, 0x1064602126642206111144060414116346, 0x6255232343142011503323344230655141, 0x6234653056110251304204310463326212, 0x6663665526661545236260640126554256, 0x3455666622415445052001226640036342, 0x5565662520133254550511046263335206, 0x4456122203334640611201262642634442, 0x264334414545045264320504540110002, 0x6122110611312035312343341425255455, 0x5620543634115400306332004641506144, 0x6532001450653564366665212232116331, 0x3235631635624305013240602012235625, 0x6640643010210125261114566051104455, 0x4154652162163655053362603026621525, 0x4454106463600225242544400130662665, 0x6665540111146504423131662306253512, 0x542635202115042644300660352004012, 0x4136163405265362533114605363430325, 0x4065215230006154035454623161360620, 0x1504550215356152450254245622305055, 0x4513400652204643246464153443514051, 0x204344126045201216522315500500661, 0x3563521532526064604110356016543504, 0x3416145352422253043044231401661560, 0x6405363003141513536202663412466300, 0x366602145444564251041024613121411, 0x2020461420012026115343412225512452, 0x2420660336603056341266664055001061, 0x202104666455311223012402641565603, 0x4333331212662426103136105552344024, 0x2413431625345422454514331302304522],
  #[0x2060260202306150514021330320306530, 0x4036135515104045465461643646264534, 0x5606560366314313266343321430420444, 0x6601442014312622430131325620402622, 0x2560063515154662166061406342115621, 0x2611231524163260643062310363204024, 0x4310145111521234654541443354632534, 0x6445115364661214560213553426305533, 0x1633062330014045255243112300340065, 0x5023210656015344161355156336565644, 0x3565251650214004161450111640024542, 0x6533334051134461434550023322422636, 0x2311036535031403024533003102434032, 0x1102365125554546453235651064101056, 0x3425206455654143652154540431656553, 0x4524632464241052220345055032030310, 0x1025265405566235652404561141236104, 0x4522241063534405455631002611022263, 0x113622552255443324251634034035164, 0x5024520655305540616462600066565652, 0x1115106603351054020314050422260036, 0x1505005561210055653365410242313420, 0x42036113065354625123654122621250, 0x253553530031003533005451633254062, 0x5600113514330546425211162246240230, 0x5254565403613342314405122511332510, 0x1306326451512136115364112011531225, 0x4213264040164260244022504640003321, 0x1166251054110261633342163402121654, 0x3404645062363330165221006432110510, 0x2302050642334523264532611036056031, 0x3356604350305122222416552065116624, 0x4621662662314412243462435045251663, 0x656511304623245521453565036246354],
  #[0x5132545234026263140215435004333166, 0x1643031150234641250405202102563631, 0x6516005232423236600562061014361564, 0x4215520463140202162006246161354365, 0x6050166003100546150225260125012063, 0x1236622344025026003443215553101632, 0x2613300040042152510226515134233636, 0x1636354145665063554204133102511222, 0x2242344431025430465662320051652163, 0x6226465226402062035602545624615541, 0x5620521614063366456143626310465512, 0x3011346240401323300402346561652514, 0x6531201313222550256111154324100426, 0x5114341403355214103462053000604556, 0x5455105325614216116615144631602065, 0x4046606214650634460612304313344623, 0x532402304631500464326450134234622, 0x2164464443222040502414035454641525, 0x2446523106641654653210405620066623, 0x1101453142216064652231543650524101, 0x6414154156043206236616240523312110, 0x3440320511504202026564010245620111, 0x4315026301110152364520565553140314, 0x6500052064543161155400052304562005, 0x1044410220055564204145301503515532, 0x2132035564202141042000315443055400, 0x5463324355211545316253332022520546, 0x5354422344664051524266332016212650, 0x2516460656002044351355003255331064, 0x6202452202565122000315653352412524, 0x314343436224521433101246346431653, 0x5364654034534254125000305250124363, 0x3400024532601556344105065254261056, 0x2235663136262025206134561260310562],
  #[0x2034024040515055224366250142252616, 0x1556255034454326000365631342064365, 0x1643153323303014243652562325506614, 0x6001364164250623513534511445216362, 0x4565064661532053525334602435344061, 0x2232303415615125433650222133105602, 0x6042415206662432056565405055605426, 0x211424636516361064430606004541026, 0x6411624422305145046322024153566502, 0x5341312412063436603102261306400446, 0x3522205366543400303625316022601033, 0x4361610662153030234154002462235636, 0x563653032116016050043402556146564, 0x265563554500315325514346323356322, 0x2044253652513533623352311256325615, 0x4553424012006132045056564064401334, 0x2425435652040133256264423666564161, 0x3351444602325322314162000331121666, 0x5000240421104544045564134322651505, 0x2364033400046405023535600111555110, 0x26142513400316302034062230145662, 0x6116505134152344442021540336340602, 0x1522011615256302231654252513000006, 0x2246562154120422566033206260011302, 0x6436516305301640310132050141154053, 0x1062106424360214335150243366265216, 0x1130363603304265544002114605303326, 0x3220060354506451034322645533544062, 0x5215243100216224326504456316040646, 0x4464142614435013335551410113205132, 0x4024635262342531523130464126046114, 0x6333145554541511363130002354225563, 0x626201041330363465641440104231021, 0x6052536444463600464142406164614463],
  #[0x3654312214124446644065132651411444, 0x5105214413605532530011121435450121, 0x5322154044411463643215013351520123, 0x1422012015633622441235132524561612, 0x4110113135615523435556645526656215, 0x1136030515161255006203052053406144, 0x6043006332651433553366505645133431, 0x1244323602630026130032215034264065, 0x5064104540542253034266502342216540, 0x615316244516032332025462034553033, 0x1050616331122412554632551513010535, 0x6545511512441565216256526330645033, 0x5252346303012015560012511100436540, 0x3245346060463643550411241621030641, 0x1050435640364012406100130150440062, 0x5654434420201656565626551534305531, 0x206424045525314454106465462203666, 0x6054215415254526263105605346521522, 0x201653115522642101142451224563302, 0x5651230322445535262166635304100220, 0x4645336052464521331211652441341063, 0x5430461154236014554312400513436631, 0x3223321464462015441266303663054433, 0x4514625503414325632224264614463525, 0x3502532642214060363401225145135624, 0x6511125414102636114451111443252024, 0x1301005320026162531450536232222213, 0x6241550402346414332350641206465361, 0x434202262050402524313154013413616, 0x6002353036460352563510461000215433, 0x2354423660552433632602202153015442, 0x5064522002435561155332665101411106, 0x2116026633363223436411614441610420, 0x1052220551364100514050256414646112],
  #[0x2431625023104100334224614444124615, 0x2223300555613555664434541531336342, 0x245424210346526523051514215445162, 0x6112032656644011646122464364046052, 0x2330211031122150506443654365004205, 0x4536256201654131115553412452143553, 0x2456130233065104035252236461315512, 0x3554405510540510253046501652544532, 0x2643424043335631205401343150062666, 0x1151121633254012406333611452415433, 0x1146213116052040565546533545542102, 0x5434023115134541264505422344216024, 0x2062351531600651535116152352315402, 0x6420242606634554235461135001332422, 0x6200414026113162364036366363666001, 0x2356605056362513326041525122265016, 0x1563003014532616532412455055253233, 0x2541646652502405353111450156403156, 0x6531304034245406313200332543230, 0x364331661501342044434514333066211, 0x5400064150653120235163633146416020, 0x401451346322045611542066334202414, 0x3426113201456306630303606204261423, 0x603035323033024332322436454044462, 0x4324365646236215611543501460326343, 0x4661304641624160134363650364241460, 0x3256015412245464326245046433402442, 0x5222561211256063024516625640142321, 0x6644015215626044443645631604253033, 0x455022465651242323652644545235161, 0x3210114242510340604015233420240665, 0x3651026632251345515325406665332304, 0x2512033025366134255642510035360621, 0x4560423044031604314204430203022005],
  #[0x252163506654060436542113631623422, 0x4424405252104024644204520166250652, 0x364236154123430354215240133554015, 0x654346411636132124531534031320130, 0x2343044251365002540152144206564212, 0x6650462444145346255424161401610220, 0x6241110465340306402614003615631364, 0x4536514365064503624640660662533160, 0x643541251626505216300560546244034, 0x604011130031434643326625554362001, 0x1542613456244155505015123245655013, 0x5415602205440646016052110040150045, 0x3540554505164312335433603526434343, 0x6035131443156103020164032621264143, 0x6432216610212155162132531233116002, 0x5554033601105561423322023220222325, 0x1201565414064330443651125054243436, 0x4002541534560314413221414404234423, 0x6362012553053156114066613600506211, 0x625531405535011021044012406450315, 0x1661034146412150516154013100503412, 0x4245422153224355453460401501454212, 0x1203312603544424415510100504642651, 0x6414540333231214432404001114314204, 0x6366042353660002160010415132311103, 0x3166141013305042350011163656030656, 0x1460654444144450566554016016113524, 0x2224503126465121353244415665234055, 0x6232602252026211102165361561044455, 0x1400204611212305123322005453154322, 0x4035306556141541353633041125416261, 0x6413010503623332332063360100423321, 0x6123034200551121526343152420362303, 0x3225525652643240110224051524066051],
  #[0x4506355202604601523351524030146505, 0x5101611546504455136460045636053505, 0x6344225311362634522341040050435601, 0x2142454642061310504450206430366222, 0x3441444335123022103322631616660361, 0x210005426141161140102355543303316, 0x6436656236445514200251446014616012, 0x4225300406133053030050310664245211, 0x2535102551151542226440366432611566, 0x5126446362643031634310143556152133, 0x6240301150550356636624223653221064, 0x4355223614215643424462444653020340, 0x4205263556231516403205261016241046, 0x5344336221605341053406030625146053, 0x4063413466241515513346526636412326, 0x5165400023040234640241016460060054, 0x2026342564006044340234315026405463, 0x2604166004656630664663221105200461, 0x2246632346450056646123501246615220, 0x4342514422604022226446021602036154, 0x343665335236663636250561400443012, 0x4011641166306614454465514133301646, 0x3236222613614051422316143453215513, 0x6516511524114215001066140445001220, 0x1415153530415354124554312510460550, 0x463123240442231036055653452261556, 0x6115340644145254456162054265636644, 0x1612515064263026210531203135535303, 0x635161116614233051331544411531154, 0x1545513031311211442510122054360255, 0x120520251553565104104032602413655, 0x5641330342364010401303644520004653, 0x2605613514245446620131154561666441, 0x51403363252124232213515631511046],
  #[0x1421641445563302414346242636362201, 0x2334143155552203011102006461561552, 0x5506623336103324401304621300263664, 0x1126440554211161211614132020224065, 0x14203062444120340240630630300026, 0x654665501466605432034351620441033, 0x2105112032316530326542413102050023, 0x5421530645000313242216144641351226, 0x6123203416001611020525342555260066, 0x3601445164155613451363631230510060, 0x5345004031410261220314005210353013, 0x3040621634451141032333460616653451, 0x3103101351641356156532055645046634, 0x4306162454553623053052261615156541, 0x6015026053530230515566060233444643, 0x631652165556633223215045641500111, 0x520432613316122540463511630305424, 0x641031551160325325326133025000315, 0x63366366352305456203602462150010, 0x132102010115546222401156644465161, 0x4414023606140344615325424002665645, 0x1032560204200243455305523366510263, 0x2336510520202542120310353334442102, 0x5406554624515552246615050430224102, 0x6651611131015110051124032110323430, 0x5616541605222461664000615311160662, 0x5540233452313240656434563621434516, 0x4021342435336640610225212312656150, 0x1636356454345462041103356035502351, 0x5136160404536014143560005424414102, 0x3345425261646053655036513634066313, 0x4526662055542062156036036311640315, 0x6201430323201646554231556202324213, 0x2015455125256134654202053011444015],
  #[0x131525062552632222622034243014222, 0x3151014045601004604266105022410412, 0x5216212225352441106415431116450432, 0x2314531055601530060006204441633612, 0x544404456622201500010331135646161, 0x4331216641110304242634641503330345, 0x6363521131416026404322436552156004, 0x6302606220425600652264610420344445, 0x5533111613522251635535545564362065, 0x6246132032551642420163214315463331, 0x2022520410640533255431663614236100, 0x2564426436612663344556563045600651, 0x453334365550641320343650651053166, 0x5535024155456143160644145251505241, 0x1643312500411130165163343006042342, 0x6601414625345213023335431125054426, 0x5465461560665361530222356534524610, 0x4223232000604344162616003255623141, 0x2565003410361250600151034030043302, 0x1315360666031561645243665166206106, 0x3502265364256204523114423034046062, 0x445130053025320004356261634023004, 0x3226321525105346343442014603020140, 0x1526421405425311014063322241311603, 0x5666316325623253522534644613146430, 0x4205056044211603436261026213043504, 0x6542044266432006065246523130532520, 0x142114340655602005015516060361566, 0x2662451261310150133343341315562211, 0x3165105446265041605331451355211252, 0x244004553425024135620210155606253, 0x2554045421205341244431200141365342, 0x5651020501052440050305234113406403, 0x6445662114314102022530412234135352],
  #[0x2610603056122332451046562152431025, 0x2353340002655532512025314042162642, 0x2104142645555525021533041412235602, 0x1260665135400534004450352526012101, 0x6610225250512621310433025611113123, 0x1210011240104000613443250666606461, 0x2261121312224062500606215550526263, 0x2110600420436333416220226445404113, 0x5536066106664055560230353044101642, 0x6354133526520461661565130661242315, 0x6253453416565423646540224130461463, 0x4541001043534543615364523545134154, 0x2540062134104342004513151431064134, 0x1412143222460060442156313251340132, 0x3615545154105266402452015146345602, 0x1364506122662263135264656331135055, 0x1131550020425115605451105132254603, 0x3250035016114113021101422533064565, 0x6610103044560244025654526351422653, 0x1130150022340154113016636142244032, 0x3335316150160414240413556061124063, 0x204201513325536153355165135350621, 0x5231535240230301411661241020533301, 0x6336302100064133432250265200325064, 0x6165033563440402353223014223340554, 0x6156522143554020512063005151154644, 0x5355435406123504566234512652243310, 0x2611045416555360011546203146034242, 0x4104605602430460256033166405141305, 0x3641121650442600026151244303244464, 0x262462301004303112543001606660200, 0x4321342136462246223033211065224055, 0x322163410244315106233160213264541, 0x3146112500214036604452341565612365],
  #[0x5656350230004623010055226634630562, 0x1301211203245564003456666202404141, 0x4245355104144630653340504144430415, 0x51214412025654406466106302055164, 0x6601166241114203146310611513013100, 0x3606004132605556664503402166010341, 0x5262633604066656105063631145221146, 0x6056522304444656623055113546520523, 0x1306244030105562210531223351550355, 0x3615110004201246410503236553406564, 0x4206341400500252320650240465450415, 0x133103314262313100412115520422250, 0x2622165541555051650300264256615114, 0x621024302234450226335263446253351, 0x623045326113405311324616310665401, 0x6110133156243214013164263553415643, 0x4245424554415114342450060314621050, 0x2443201116222111604060016334313555, 0x6465562200345443424544163215551314, 0x4434626145202203230016004231565206, 0x2133246360344503146111136646651031, 0x5605265511246661023133012335634145, 0x6445442061404553555516425440240621, 0x4062600452611335444400126464622541, 0x1366526512461661635344122631410135, 0x2132624416413554102041564325303011, 0x2601635600651500205330455400645621, 0x3205165621633265414304016306606016, 0x1504556122455342442612410451140450, 0x1216630526530441643613653110456005, 0x214216226541061666521631664641504, 0x4513344141044425246436163113653425, 0x4053655242160545135101140112461353, 0x3603564115121336416026032406235635],
  #[0x4044023202451423431602413243015104, 0x2213546023306441545061532462420342, 0x4466540625024135205052151521066033, 0x4341201463521501552465035033355645, 0x6444234414406305402543350150131402, 0x3230213030362133343600355305363321, 0x1125104215541544565550053435463515, 0x5156226336512540400502166333444330, 0x5440116356614225663401164452314556, 0x4423213434414103622441500000564025, 0x2543365265651624564503100110335000, 0x2136322341232356641155140344404155, 0x545545105620321263035424230454541, 0x4513166525103550406632523063302323, 0x5644353050603141226305030016631250, 0x6102414632400111214205125621433563, 0x6511051260364230035523446023541045, 0x311220621334444353511256420354263, 0x1303053315310252632223220524521215, 0x5221640265666212624446553136214315, 0x3214536163141162302466213164125316, 0x521613313644354152550000304421465, 0x2620451215046035210612033602510645, 0x6243065404410016432622162322551556, 0x640632122225064351552223041515141, 0x2231550636411626003632125345110210, 0x6240015411260652440002516264316050, 0x2314664233554053420351624340202513, 0x2441602211006325514020360246401461, 0x6654322341354232445200411506633321, 0x1330600460522464265511214502624352, 0x2530326160311611115015053266422362, 0x2415221504605566412302340665436604, 0x2451632650432161203300443362540314],
  #[0x1261110004323522110544213226130656, 0x5141052463133300200610430112024006, 0x3450531526225126013335561455430521, 0x5602424203442521336636340543664034, 0x2216036466220324524351026155005121, 0x6346535423610255520434344042054456, 0x4205602031534251241536134522614066, 0x245506631434431031450254625601440, 0x5305525602512655303034446232350201, 0x145310606615024221150303146622224, 0x2035546624326066136321452412524, 0x3542561650230205121404302622640445, 0x4410006005044302411415466121065311, 0x402425264324225053351152221131446, 0x2653063420362526116156033526025140, 0x2215025034030603520122623643530651, 0x636353305102225516453464541321664, 0x3254500400213614512504236605250231, 0x5351305323140065241356425113035141, 0x3620106211202122261420452552246503, 0x2161015456622540015665623531253262, 0x246313204563406061541060324136034, 0x5161642614653522136354466303500103, 0x6435433104010044200623214036652554, 0x5212230112510661160051621555666316, 0x6465524005466545010616002550541061, 0x2255415634522641602546252612624424, 0x15105652301324120201450046256154, 0x134343552231620011650604056625433, 0x4041412606163541633031412001414212, 0x4433625141543212601203044156103204, 0x464634245514426303605156215621365, 0x6132365160204055133111513333060440, 0x145502404614442346003424430062400],
  #[0x6134221641610161325353053436662646, 0x1523026145510061146135164161641442, 0x5535245502223341560164031156554651, 0x2322161560431116463331242405421153, 0x260613120054561534613611516265355, 0x6632316564212432052343166156160421, 0x4160355610511325542316045306660164, 0x224160152612611115260561522515553, 0x3310124101206645212666364105502521, 0x3506542312665553412141516266304312, 0x532003222452654312062122434103251, 0x304261261451565643316514425652454, 0x3146364035041554022621102002003134, 0x4436616604654150350006044556400506, 0x101512116540025443264114624105035, 0x6505633152023244452565260504120026, 0x2232461520230363156211622403136550, 0x5433521540320211024106526442063446, 0x6356620562155252256262046532431425, 0x6305641414446346123320431554452101, 0x4240000122601462530346464414126016, 0x3206235564653126414403124335311245, 0x2465646430666363154660212664060233, 0x530662451025646531456515200106403, 0x6601054045565523612121026126136304, 0x1333236213300063102051124441054565, 0x1666160063443552513214552660003034, 0x1163211031615114526156310352114435, 0x6521361040424344464235620022403261, 0x2234223435455566241201523034053363, 0x326626162064115516110446121262163, 0x4556565253654503635640315556663003, 0x4062221655561650460260624145526322, 0x1216134444443235213132143345333645],
  #[0x3456441035263055134303162654325346, 0x5431430501622012503442012323600505, 0x503664446631404446423450554516022, 0x2044142650423522305035560260556025, 0x6364342055245434000130035515222320, 0x3611463544032025302260231111144255, 0x6601633313044061622225400205324353, 0x4214254510205533624411621442152464, 0x1332343655112645335653014353523422, 0x3236453200662323545644632121266612, 0x2000551652416235342322135543431255, 0x2060566564410225106442152631532551, 0x1301430320421606246513516462330405, 0x1465364501322242050111513666160163, 0x333046006324663040325010244356043, 0x2046431135460320402213436022310125, 0x5142444640634034003511540356254546, 0x1541152563055216433321400163451243, 0x3006516325342066463130421552563423, 0x1432615236222146443461641255251246, 0x2142202634225433114411636115401536, 0x6143605146121424663655523466242633, 0x1455004556051551431340035346402535, 0x1164443333603052346235410430034646, 0x6554645412325453223134412643231523, 0x3536436204260230320064164134221401, 0x4330024532251140521403062520415201, 0x3432666131356126044651236614506105, 0x2020246261443351315211406434244346, 0x1601333030664102552140305205220114, 0x6215411432412343356512423566412422, 0x3222233302244562042555021301523362, 0x4104526452412042553154024432454266, 0x2322420236300142406305206013206100],
  #[0x5540555614522566453544144110220001, 0x5663611033611452356221464204334525, 0x456346166642430324101434611022033, 0x2656450154256005115252301003130346, 0x3113340263134032664256352351535064, 0x6406044455505453304155043063624401, 0x1210516124361130533554405554612066, 0x6646305113643504126214360402204314, 0x5251326163546260022354056325103240, 0x2365150643512661650430422230345555, 0x2236666352566506045666023312204655, 0x1302151254652006552566216063221130, 0x5043601103362606404502163436455544, 0x2605160513400543346532054266660404, 0x3414465445242164161224136225021620, 0x3013554003363406323141242035154013, 0x1136461311151655631654361666200203, 0x2240310644650553644100631635122153, 0x3430250345240051003651461514466204, 0x5521113005535516152045122215136055, 0x4264524353262151452545150651206664, 0x2636035202355632245446344466640525, 0x2620552000220020235350604333110161, 0x2131430464320331305315065261665135, 0x3011012036224646540433605550303543, 0x4155150515325402600261236444122003, 0x6230505350441626354265366525564420, 0x2150241023440665452235123020165420, 0x5341555514132345430144412241101431, 0x5160104616013602254013622353012204, 0x1455452233204243362553456244636640, 0x460465000542050003262604406264226, 0x1305301630633032434326605565340020, 0x3225632421423646235430343405406316]
]

private def sel : Array ℕ := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 189, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 269, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 349, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 429, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 506]

private def WQ : Array ℕ := #[
  0x13245606630023545366500343526406235222401634604626401531641155233645246106551615311266621404631232213160001654430255412403464363116214160531531214200216506554264451124115664204556326012265320125052306,
  0x15365604252666450443341056443634530036455110105465313650303214214646212264623125542625433315226015213122164524554356024266230503046422432026366260155641644563536246105446450612550545460623534355605336,
  0x55052136131605133513000461133452614063313400034162364135000163252165310612651412536163361552635155310343122500231416022506563331616321051212013320001514301216363222042245141321220106014512333344121064,
  0x10050152540532641213235015321621514512264432341533023424162613265036004612066165452422315254451031411014131621146430360323241324043300206036440602630411305664500540031506660015526511620211330343535023,
  0x3531005341663003422642635501233306255345162123500101152461405303522636062162604612156661235062501511122651145333163364154023432004031633321534333041010054564215640525665324211324026403000144420416651,
  0x25216354064663533641355525100425203330050015012652661516321413014561621622646411446264115132422430561333453030233250664316343110255524361154663324424101265400111354152313312164463314665501526151123501,
  0x12360202545040554134242531100610134663255153465551314562440266634655054246066141643250245132644033461352406430322441322152532552546613252142345440662021254166356555014431611625513202033443110522506301,
  0x14411303633322354122642224431030134101326300132221666526363416651031122315533203262565043251410342560646310603565553420563365652464134341031456340046304363654444463134645646415422661303441553052232410,
  0x2434466114026624226661504504203402215122162661416124364365400604303510202230256466650326015461134514561210601354521305010142463142341111630306462333306620416554205116414262453230653552015160333441162,
  0x11011302140245066640011610035402213255421044532346440666315543240363643515261135244643335324550046434433556246204523033141221434055544142660001161134613004421141224343541303630551256351023611261143153,
  0x10113300000162122633223033105566133522363264056461055142565432060055442640615212355032360556323332543634001310246133540664036451110534403116616462663512425064531652334261063014213302561342125636355033,
  0x21030113642142214505020156131411142120042126646620061625215000316542416223231030115156524202005104404330212526660201411466511264361331265060111644401240052512300524633622010313325314004646450003602346,
  0x35341643325340064026632134363545510600066161602524565552624415052143116635332561551400526352115055165053453202361046134020362106361135110500565333402640001132004323025625333233665256415604364306412340,
  0x62465216316450423321631403042104403120650061065136062036604616401000301145150615661443444402406450534031031613413602132215154306040106513526322124230146565654063602062063064120203541361143655515600032,
  0x30630316514602125042622523361301400536616333661066605144102606556343646646512246614122521411631352640651132444142064614362653264554300341126445526413621333613451012553204552143450533221662610603625546,
  0x36402112622033446532635101654222616513005663301155341360325446016463065441034433534234111213666005530253535652150061142516410453163662523222324065545505035161354116043431422452212206066612365356240510,
  0x66651350102065242423002640234660366031045606244106165415263361646302515216615403162205000502525042302116325466363055611303121621666141023125301305331534552515662522656443255543136550521145453200136522,
  0x50564260545515656230236460322220131333433262622622462001020206335650015331026161046350544440021231314602066405235605326526030226403506103614551563541656362443430612044532151260200120533002211113423406,
  0x15260312406353211656655400416053631414210126531110326103230660040215216654342214300142044110060311621501265511025443630053605045145100564340113205261335565663124533234211231151454465421636401102561353,
  0x33455242310242125255022060210511461244345616512516122402601651323644104123151041546646226206551665456025223111242062153511022014463046242430220502355230251226513441044514150664133556022256424603514223,
  0x51300261121550313656040114255634416324125240653464425154211620023203010315545361116132421162454142451036351063531610332253420536316250600621242442526551500256205235562011654253300140503544510450632514,
  0x4502036341215344402031640416103124453466251113514341155554101436023236612001325353464005440365223512210114135326013246515014060015143364343342050315503151165550106520606424142616032341023142562320604,
  0x40523602140245015512135350561306402156113254500432554331635362452032426362254414143055134005062522210521230145133254030513032433015504232400330620422100123110005342653265621135642513334512135514262302,
  0x2110122040123652006553022320411661640120603212360454161350124205131100360114522416120506643522302140056464132300650226241243100133626402230043510043455023046320200303302142202133533435330523606062411,
  0x50151362225321126453204136006355613460202340426560236406334532445443543364241444141401534536455251152650355551551342441042624155415613212650013164523105066141114103331323613013020034615014225305020541,
  0x34024432333136136152605030533554012222065420012303244420116154656504301643142323562551240145560342005256633112336050020643104265045250545133363036434013511501106521624223343144146305145641214220265344,
  0x61465041524650412636134245662505225253665141412001402011454302115211564555066264013443300016640002233112626352454020516042403130352161464251416442115654132226164152112656545113443403240455306353652624,
  0x62153561352433242300326335020160625535565662110166016166661354534556451052015643100442326241404512604054613645356415143126213616130252103414134336243152364332344245306163113615306544153366211660216210,
  0x53401645252224231005660363260405041033112013165660665112665054615662445556225245465505222254446336016623164246024202623552306034455655044652265163414515461312056654103614222623520053545301011026516546,
  0x36663154034352601212102440355620426306261625614025545612126025312446111543645004632024523644450011551032636161003205541210532524540420446406533422224315332521135201415046225520646331602645566243402525,
  0x52450230361223240500524560452336354521062131116363445566533642164202231666225342511354653640130444201411555060033060013630624533531530152461433202633600030120340461406432255005602054613363414450661511,
  0x12442554042335004151160243640456650243503012450612306502532034230052620026344323322042250111546443220244413144232414534041544562003362445032306306525403260436351604102256510241352145134463355566164151,
  0x20215520640160652316116445243256324232004510415654325613562526553134250016664134660335333560255022126260322335365056046356002553021056430511461053040046205622133652143616340454215444202563635641040434,
  0x62600362623644166440002303366032463232231464240656122550633543264063610302200323543366205164106341163443043343524506363540435110121043463352405226503641662525130251305122422241366313203205264055053303,
  0x22544464421433066232244051601216200154402051434321055551565262351624510062512411230526260023504606142225044204403323544460052126000422635141406246365466642616031355203566500353446340032665465664213000,
  0x42563552463014250444261531555045510444030311456466533104041530222500011554342456324423163361251646234362636403061421655164541001346141241054643026521223104011521040403334534522544352242344361143636002,
  0x40444303635503036100464615606631212516563216515430402426226011236162345525414534215505635145404300664503061244030103240624504525056640313113664050545356561314163251156041541356540201642425553233534543,
  0x51124011551223232550525336232204010534104616146343152544640023442235236220365060211450500036131243401145612611331553011350240543036420165544240442210320601563431650000644010301122250612105405452333640,
  0x14444610154022610451213066463216204600210144413414440565200224202165150565365365562031205023345343110625455263254554521350510201415111602533136215364105335461115131426045542365122424240411556216430106,
  0x11043465126412355344355646352134412304313264030515542530406645242116216432542234002021026011000562612062302441242024103640326650664214141430363102344043366305522562132230526320131241631333266010421460,
  0x65341041436202104454511303546444310233034061324145536605632226640210254164541166266155145041631612012240216232500133336015546226322322035233052101424211316222113224023034211241434652002115505234524660,
  0x14136403532510154136210523123550111002553016462625114302132262104131512021435252431544465624326140630622152320343531254463365625162315011652430002501526320562343402521515140650245461424443010052240431,
  0x30120235150341305204426532602025521611310654611136452012420220200025326362300230355300303154036566351055610006446434315205311436445014056305066441054354015406251333313455216442511134200104242656050112,
  0x51323346263302623016514612413235455100165012350010146361432163350051453361636435544024664341126122503105032044061252424425503253563204253365435614351143364222324035421243204545144352533636606515610525,
  0x45305302443514623665316350151422415341223543364146254424665335623532152653455561034323446543515625122545662150013225030643426223241444134464063142453160033523201000641023202360315525441000632016510324,
  0x2664432550242461256166051031561304426505216320154023616502051615562421205264303560421434355633453235463625640430436165333052150601066302021132405520612305220615641151316412500304224332112160356150053,
  0x32026413562265632346565336553146155230636165212111415036560223345566410313440321016353250540365350214410461445511246413126650221101602523666515660463112220243116411015630402401263125531100665635220106,
  0x46455466004362001054315014011333520163210562203145444240441513221405166240341153334305345415636233513423114565201216014202214355033542215153233550553403440422123163626346315163152220322055645304041443,
  0x52034020642460243411502055645521213445131562342424366514010644126560625165325261262321603133401653413352010552665601103555003120113652216014003261133131002304501613666050131115361656014364302120036636,
  0x34666405521061631201106530264160060163325051356342453461353124152305626365203414013063625436151544500613450644023202543551111506030023602450104445401130333263014253554405642232433254225332044601634144,
  0x33256065660043252302214140232410652441453135055025440144233230126504404052131534003256611354216431313613300100062431340536640044601146102216543326112642355055032226363140506111156351152260654144541346,
  0x13541415441023515353402350042644221023202310222161644434263411512650626626302604123101606150015663311434405220364156630055120564136663060561062000605602105323462262145116333603410243000136123244455306,
  0x45325322013434665361163011111464264030622420204360310140322242642524232630224650644204653252454606665353161610000264101560162345431652152216221620352340446005431222403260264505414611235152512304523225,
  0x46342054062255352245416222155350555626102221023600330660242260510636106100240326131514426403152446230660300215060640163544006445321351216321011261516114203360622544026535124123346614045656253544531035,
  0x36563621541114523426264236133242612610443163422536100664132454525251554310532363564234445441520535416135053513144342502262111056135065303224540431352641441221006100265403554451306355420063563440253615,
  0x35135666063653300322010312062014630231562663402111561225625512410154544201322405652110122154265101166531046361215516600660502663104364456541315464423021343231350444005413410260526524326031402564100011,
  0x61430432401445204005534656356616101335245650624353343503221255563511313010332625313064443632015130432614023461106045415023143442653022301156035203040022300363345210402310305115456030136310640252125155,
  0x26060433111610143454625656160506266044150634226326005043221236521512440142525446531444510026156623435256236645562421442316624636602541533321424264543652441035206656214525302414345344564125424501621421,
  0x26264646031501510463510653411633405411246434132502305544601552246062465443262306050322522143503422622454013531166566150555411122124645106165242432066462332156246403623612422625653431625645605420645205,
  0x24315611241315321652663434003351166454555202613361116365466151221614506202406546252523166253641455634251615265353201403550225345112134054004505312560664533444024521163544451026435352603503135031651536,
  0x42156150615611233024303532353065401125003501236432342212405462141411353212336053636616350156423461250410512031432346251066302424230442664131501402344662025606624136614156646525031551565660664451001554,
  0x14042204453240110064345031365605651556412432544646545446462462040466214030114316300611042625601463406363546352510201150633345254554202104604025301406656646254465200201250632352501542255265332061620234,
  0x25654263212242511662226443500605453334514106031223353224063106446366065414661626104554334465546200134120360554124464564212625564046016603364501602462321615515420262555352021556544550112265333642011523,
  0x33426014222234005560104162132102663154240144335016456551533413465231003511521546034512530400501261326006163213303354246064331450355203216355410040261051412414020232136011005223545403204103613550322622,
  0x35461144450651415216655321061024341250644460551413001610101340106141016543553035324510505206514022622531056102362530126352522412063334316145312442251403200152506503612210032644266406032521055253533545,
  0x52626434310611621630243325222262505504625433525436116064311035311426355235611101445600043650501126544301031416154332622404316160305414034652634442414452540436403011546341400156250163015151326021064323,
  0x24052154404260110443025436226056451261205606550635436403651346055315031451315104302200562145016201132212432365221004441646614334230026361640216600252234211304331415316331464555311006224264604105350350,
  0x2140341040332064541135661611344036554515236336515404132224466211303642541535003321501046621066333203365442045465664046125426342020255122511236366403233220505166552060132125104656005552602355426626230,
  0x33235656452546432613616235156406050211340514361531144312466344003364663563011542464031611631560056252415230553555415463306136460145452546025322651060410560001132565201301405640142321330166400245356220,
  0x10136442223030342522155305340023361442550125031233333553404643012066565066114612450663553402023036355552126401642150353231600233164432152163011625046161610045041611662526530260444105515326122254401634,
  0x12040164036333324131042645651254204544330105325612203563546522064123011460013624522006451225334435141044223045354124311040603215563455062543531441216040313562606106420141556236505211151602652655533116,
  0x33350665441604066556620555556551315040445610221666656433411010442014125225066402504312421660656045342524105350410565231005146441264115546625222564641265405625602326556336060436536514115056100163445343,
  0x4546032563651061115160500214040603445461122414256042022013466146064562304456561215044442141443620060362325411402311656626306252336150663241243222465615146265466320315206442100462124321021350421500326,
  0x2125112612513561250143253566646123613023256334225500426600531230552314216623260126422010142134052101512332215543222306564041614663441215012550516524044364051144421423104542545533033160532326652361215,
  0x61115544640536605405015426415402355535060214041134253454324455423113214413503335045164510135503513330443263442256343536135244216151523040410401102241352215122020611633330236333516523214315254101210550,
  0x63532005405410250641300343114530536025262604333505055146125015553254434343633131126244335411263154332552024255002635341103212116456015311342060406543245301603043316302663060123360632251160462625561201,
  0x65665060244623554120416310314602353105310044621026651234301301342421212344112052562222566440124412162520426301161461242510015421351066213353411252425016651533654256562145606010313262636054243560131244,
  0x66224555311251024651004522560233042253320340330301540324063532213240165645315540064133311064253341525524502263264120216133611130464612521114632564520150302214340263442144365462225335456010153311144334,
  0x64103110614023534412531056401051360554053242361323525503202440600534300026200424324502123103012101431215223144341206124301452436002013415462243461411124026030502000034002340566004340312035510642305240,
  0x21106054500644051652236651244425444004350050351161156352426556605150442063165521452345116331333515123511005016504536461400046240652153354424242324305161516436133002453523612435660663424342614131632620,
  0x6156405521605661626116014362134462464433622633413225252210526135030410541056640256630226551656450254063141336226360062243644362566242343154012651165601136250562414514344323541065610356350442665115463,
  0x16266304014545263230224123134352506655053352650115303132206055442441213165364205510255430651214165525624642021223240546520146015044400252134165421310260516111454263025215362621165261333555466014626462,
  0x5441440121335642550263033466554043026462021106453220212134245221631634133254620661521220500205515040215665450664233266221226453632335035102056633314316004014510500423206040241402266126101530631316165,
  0x36463302411462252015320160234614001011365140040600662234211003625106625540530312410051260416061432322502010604645331246634134441151246122556665106252333200531501051036550024653352255654121645532111163,
  0x35415665323465001446224624536160006025364124503660565266011311011632356134006434320212661564556120225505661162154520131343030625551255223303312516200526140256204306442515625020164050036406221410254163,
  0x3044142063134245043365044231626361664621633353534403456520225556334015032450143640513056162104230434556554236020535300421116242355322262502213413041403135555664215454362354013433566106110466144535006,
  0x64312430114654300410240124100213260243014613001155541443160401633603626410252350536214234660552655331503045434041105110635302066426654011106166506201021450625332230004626422045636136125220010643314621,
  0x14635055226102004131325666355615422203155032501635655115126631254346013215303043405462524366342444051502631513414646134066150141243000615116242314165140142245353102161431242535135032510420300216226331,
  0x54350441660336444503451433244550065262640601133604554563555544001350405346465505136531162561661623060355505561633431441002064101406502112633201336566364040410116154453540445441012142445530620053362623,
  0x56200230241203251541540464032660024043162103652226641204152036144333641333522514642306105556511050012321261020265401055500542411431312346246023312400261462646642343612463041031515462406506043361335460,
  0x20210230502661611604044303554616323553551464624025102312162515103312306354556316510254263252104233554304510644454033503646534230525412014423365143451612625201302655013155232313344223230031001460341262,
  0x5316252625511105540412441110626663633311365256563131401552314502555010101526235346560351442335060401065342245236063353065433303406426404554155421264131136134045141466645132341310450345364211053262425,
  0x42140143043522006304455251501414353212316504244444516004643653163423060161540662246166661543544641665514361125602526410524664516655122531405042425543252306031042366003235145212600103200524626424065061,
  0x163255602501613550562113141110534363554345164036126606015444254451060154540353533622556364214360633564141366645515536146112463406551464351364665551243216012262135012061600566045560054555655640052433,
  0x66010314211105541346333655213103513304304423264451144504663263151241355555556661044252143151263410346322664343301346211554330646262203454125665211515641646042433504261556063313256054140601020516053641,
  0x36110342260056251132655353543144555433216023355316504553300360664421652322444600351566604412563023616321655032210433244026054203350000314355500264453452032013400611454210112625204125546003055360413565,
  0x61014610641543231011002052432365160524362505654153546340363050435620032522622325205362161645421306160160513532655020565622344552345424256601025026111452521512626364430035100023016064643626544422052450,
  0x33652024123155030512610210622264314460155313245633134045166020650156332026063625353021013232061544464226230631104456621660341625615430042536215163444424621441242022142040463510051513062254664300401146,
  0x30641020416631062422515230655451022210512304231100053056323255410241425500230443343426260431364304140005226510504155465232402663614334564424331214630452054010230121144620606543011140316456410323633115,
  0x25110300524606631202311245056225332110410443463410504433266112645253024663546500312005414621131062314440260166261615535560311336122205321621562463522641430400651014011656443011445050106623244434525615,
  0x12402250522136161245502251226153163226036442466233615232242621000613540025342556601604565405520653242200603440515111124203544661210154460134234511242461244201460541546314640552541340520301434035505011,
  0x13351222023251603626126002016221642012202603506653233215300226553036021601520340604435211635160065410015611216230113526332544151140342132133642544322414420161125124600511242535164425656355316436331032,
  0x2046351114134621034504635053240103523056640056301502415533210420012065111662413363606340000255565262044210404032546416112213040521211462426623401602231106564113322410433530442611320020124606602062642,
  0x2622413064613231134343205011542663244214411436164645234265236345336630434106302632116545123506332334245224034126226416030625614201632635102305363446164362124265426112036636126523166150561151615301242,
  0x2421350104626141363661044520416611313416440562634414111624052111444640223613414436425101162434555353140420006304155114113234411553024151403003224511464330043225661334035123505636143043030530645121425,
  0x25411561640035155350031434313143145154254125104203035520320063460210603552656561243615512613321630124400642016625545163503615103200431434124220045146202125013143005320455226141025321200110054342644104,
  0x23634630145355051360303624252022542343016565063443652501321106213154360313510626145654061523542063456362006542655132366332542233624206404345401630352342112132062342464450365411414101462603552163252,
  0x3061336302551225253064351212252451321650102361215226245334260623000362610013123432555054254650514650213525006436426455535526036503422034403046214365354066010526544635326145016004026650341333333603513,
  0x34654066403545065501611306340126641315200240110003554156005442654226626602225524414460451660065320513322243641334413540350600053205433312224063642551503562166362215326506304263311526112350632343222361,
  0x23226522213623064464254612033352501056501230012021105565365325511615003226310025556160104156151046145023141133632333065555454666240432121000020515341305353135461026235456003123654445665345255445460626,
  0x44044461143546422656034345633440426416632413450023162515254342322026006264566131335336425621150036612364252350556125103535502602115544350245011354215542002040125045450242650004526136136121043546306200,
  0x44536662550623511460556021232402622034125344041526242210042230404402054340326423066211021050604466126065560211255006620221155053250401150215421314332230666462141466202322212010023130230200041623302430,
  0x11546020446433121241436510342405534155265433610513443540446166663133340314144046556441002060466342261313351141552153562563335533052000132165400665104323225453411223200020405255103105001361653356352646,
  0x63653261263345360013464254610516245066552645446505251152344616311000434113020234403063300105445643326311506415250236305524604061553560031211335412206063341612054431641132240533336625644063613420301210,
  0x65565223451032436310445644644061445215161413623441655533413164212106166634560235465513234424003224031220615226162622044224544315342450455554526046426013331151044033500646513223346603443050512300140650,
  0x14613365052565405135633153620465124500151360633526256141516066300010150502043224004543114135102430263041344440614444615261521612246525043052222233412621040405543603000320334505142461223310533430120204,
  0x25662422645026124064323134634354540644320620654533545340425245504124642032063631652331153433556345216112406551160106304365130362545525205616355240515162301646033035244225411535553665351004132202145000,
  0x61363520442103531406052463534133602566463265466152611260100342641031046306143043061631151601466540655016660301435056142634325306662134535063630425565220016161634135144302340301654365633004500612132442,
  0x41460246556422406050351261421032332235256126653205132503255643120053316114056155663211420446315321411424342651565612032622033604263311503042225653462334464256064625243163540156544401462306101244241046,
  0x36331226341144360060253410034441414040511555301652240531461402123501464011365143503235622036431550200026641543624254646103642541511366650605404531644410163502336666444353504400442105343533460516300202,
  0x26063551054251132011642003056542116642661060466321444205033522105654125553341516455232206245352602600123055050234401033046532651612106254463226202423400362600506043532002222441414442604204465203400211,
  0x23345163643604112660162366432222114246026522225412565110435514223135436402426012630064521441153650045360114032450606652111414011626553506256040403304036132056321466026654345364426116162503352366623444,
  0x62232415406430600300426103211356505400121016040660464155160314450046262534602453016622215533326060651163636400444220151540362310332636032655630561503502605415624525123423165152403203364324542345306002,
  0x5000421066441531400453413253622635126445143463164114051051612433664264530462616401535443234013521020032520651420512315502021306151263213024065002104661163051444360303326465131561460215343250155410042,
  0x60230503415031516452021046460125616644601145341461635455656641464411030334433642646054554416601602310451243150045435662226665130255654443254265240053411032012345460414550505546335336662146353003161653,
  0x143432352366211641004051145005111344213151102112113112252142425650252055413110606644151562312532201630533264210112343545642653411420340240204550420044053444324661541210154030664630443244050214355553,
  0x33244455604042152135423023461336443235656233351631621335444034026633511445246633036102421530516262030126416103405401646066014461511061365626044145603303622025415331233026604610122415331625452254526044,
  0x30022046135666630616220065201346462510454665525344526412356562506050446155641365302251535051406411111035504645013356030522002224053024642401232440345152460522636606551162243603133145611151433333522026,
  0x51660000522642340054166031103245105045434306110233616201521236124543214500206041262554534421001444544325400464535330426342260103310305600011013464550112146234046143365653001643532155552065262155043251,
  0x46166660211353250605451101346615145635322110435003135426232311243133233662442465113560526411041106406255252066201413120653140135033254506323265242506203002556133146043013300440361510505012232404406125,
  0x23450642402346400403211535554422014005652004030002313405655152444210346164452165455554525214306340621310430600416034624201362162522044125351063152311503662646025161343344235042061013160065210003345633,
  0x14644445441232600123604126314123033216252103353062152100265131054510626230636156634021045510110444422004520566222122106613525533412606440214126664425022030223501255333125114220414516354303253120403246,
  0x50316110360205246010444251010520155406330113521145466413622145363156546600134205434045601064026543265142621401546530632346043153456435332023250515022316320201530010423550654646410631031243310504133205,
  0x12425001465413356326203556501216510056642660026460012556402042465300024023524513506043253360606304302502001052406313352526515504215213255441312624036063264443642650522205402313500242062006333331206660,
  0x10344350156044125055144053145402122463252011025265554640004636302406333231612362034044450014213110454651115402341124640642553256206034330150405615352335262661332455012612024035665034243551550644236324,
  0x63130260445001451054242040324001153001643253060344260151665321545262450364345653662632052601342655224526600053040115525643353665440326505033556661603521316632044122441655335226166505451305423515551415,
  0x46012341311135350322234661216463166363635632065516356645335245235014546316165103121505313116335616651540026503445113415050652001136125321611421556160651136610245262311505242140554310125222141044013443,
  0x51511464022220531315336604463516005004216122440313125153144404505451204226332162553553310053543411463564002145624663103203632423056516545246551023545666244061032623126022440425502350015423344140356143,
  0x44651632625104303045521300212542056656524002610105612103410002453261435261455150222506322043053431515656111043211505542521641024541565352263155346044343152634133064160261311206115456543624454353263425,
  0x22240301003635632446166131513152603624411006202554026323634631002345030264061440050001460440614062540016013325532311104200260525613246646606241635502650436546503000506135436025162003066435531443463454,
  0x56616114602265630201312021106412065004663205350661000330156340105060565401216052023241156056002440446112024000262101205120352621432313020010045144124351336604541416431002064352160031433536510601250463,
  0x46436166251440452144303015335025026432256641222352254555113320610133551363064161030062623524563553154532345514316030425543661213204112310501451261323606366566011453123100243215135325331554116040323143,
  0x64255035661661301403256332012401052566456233352612464563163230250501211232510453451226431254356032164125326661554322412256036610636216554454362512644524112203065113523154206232134521233045106423605121,
  0x20664511133664454410020166065223514566246213533045514144625662440436666515641160400326603006403663236030554055053042243306043123455216461236644140431113621526543011200454354245453552164022036246001211,
  0x25242012004351211416364534221664652660564256114224016361546420103522621401426025546025016300653032003241265215445305556205136036040456100511203135216011040120646145456503410561065063214643135250502056,
  0x13021515406256162523466250364061415112201346226033205203635303446006055531065003426165102025005452552651416021530163216213462105121123211132626022365024326005603321030213416421326254336350426166026031,
  0x11145306666252331421214165612402360425013655242435435035641356636634041436264432110340161531464134052112445105034056644266500234120002210252563414145405432612245222362501605334126460521211222340100316,
  0x64130560500234624265343026134656665423623203410031515646612310656513002251406664153501533323204440233601342131032452520222514264256443545520246113653621054265421112301652135423151523253663033164034615,
  0x3636615041511365442253031300110463206605342316121616330132015046632121121514644632051241023602414266022655335043433546415336036566542065540115121542602064126451412506062023661011113463461242320555363,
  0x61533420234650205404614006206143155502643515504602425345365156350635526136653051241243254525653115365004041315120352326524106601456014340651561344453332441364234241510123242532301146506331636635355113,
  0x63541416206001211164331635545152224545112546252435365530246660224664014453550163102334041141365404422662351533155065066131220322412500551520654416012164335130661225124605516045022440446165460104356225,
  0x35526120626441526341240463436044302013125640204612140224550145065125025523322604014216301550165115263623211335321253340420203104130234166636100645636120030243310552363342610104652116646524424242365460,
  0x21641210461444441162350515101402122522365624414646646522606221611212134362255033322506025516030156010116000116515464232141154426322132623212226265201540455623626420350261612142611422363402516255403132,
  0x60014143542412162422426551423631625100514304010441660034406223645033666613134661633631116124340332042635366533564113304412153506614640506351325266320003524065515062415603365253105653235225306325331531,
  0x16135531313510053536404642561463142554332455046021332656651212066155401225553135041006300243153336162262162524202210560324115542324634550120002321135134053114436225206120620556064642226024530213556161,
  0x43001305553321544535110613401103251113161302364042656126065153112042505036343323414214626126361203041661141421545202024605516623113130056216552626550466034153246322421426031501414350242244432045132531,
  0x51516451260123443510455462134452211634203016525604104434642435126233360444121403242561636506102242516324555445424063444450210604225161130146612132543533426200314542300361631663213315066501521065300345,
  0x64033624056635311245665100643134133403042633453566121302245232400525164354154424511661244602401645263455115455441666262664050331152134012630115636252520060662562451235045635610262630350154650640320305,
  0x21056404135652222460051265401351011034253661243106611354652536311312226325143432262265143134303556050661653344635145024311566424336266353141110563333051365603316460022313105103050623636040526144542164,
  0x11116345046261630526515304231010604365601233436500050601133620023552065035312404616314231265142063050546042426346665253052450441233236645650224313552623154251456332123536652402366661143111426154403253,
  0x11660606645642553613534656046201441630013451342560501425306062322635105222606422236200421546031103264045543510123500260621302624101345422501143435652150104231052015365121622206324011203662532044235353,
  0x5313523315030352102612654224350231516605106663532140363666405634300131053222655620310522134124056326116241220014630011406032550264164125014223110504635112145016260063443662631510531120131602561413465,
  0x10124215065301424262404356025406032224313565102465624155051236263553425114361035314532616356455155566054431353436304446653015020356002335411121221660016164301266610444064025516626406555464001441253104,
  0x50335304013320452340223250342422512653336541452126022602000652034425451553125541355015342532065620430442214255112640366355000143511364006465210026243154104163363016664550546134405226035106212404204433,
  0x46634034133253152516561532465533625055456402466616542500654521544264122012412344400624600661453251542024343460600125634203453164152452501042514035613353351303510135445312206535546352441113543363131045,
  0x64225521011130010516000250001113435401421243454025322621005001003365166232525504555434421413663150050351301522322100250234630164350334152316225502354506624603122303355342320544020022513226100646143253,
  0x22354636121263043124445511324333402561144313632204025323553111252456631455003433666644405100624220143061105362322161634132633062526322024526556600632363343644552661224113516035353006354025022453456231,
  0x60403602465600510114003522330602122012226063346506251123533150545120636622420654240110201250121255144602244102364566463204203443666236152565024424123254240001351462500116121444241521633364102153330321,
  0x66136514251604223010623446164445346443024562325165052561453414331154554110664226620261053230402625046634046662450156655523232304054664551132641536423506636352032621662530033336414135333055430136365163,
  0x52613004122556444333630654462424046643135465666624032151615332336536461605223221441023621014050335024406400452021260222554210634530532636041511350305350024021516401246122441012346626504504145630521652,
  0x40265343503661011262125140554650363535360315636503245414366015000035265450313450343602616441231205432430553331533553653503063065261121451434456411524505033215252615366315022126050020165323636262114515,
  0x31501141513412411613354011446120325115036566000160315444433146030155655334236233344163455215306503256616231066415536425100260510622204132352300066250414026551442330144612411044651645606344563631260304,
  0x44341030262613143462631146240315625421462115122356456621015220115565450643104026046360310235224352201265401045042510325362355440450554436051131564310004553632636666203252154405442514242634644266141206,
  0x56440221636245662401444004331304365033135523634053305303516213123654363522143645455104422666423413533136612124556560164600132163260130060541622430512511601254665263660336564606245023202466035113433603,
  0x22061551035034141262540545211562641130044135561166155635426155011405402414060310044524225166415606350222613335626634630025063451116632403164542300150415253355661301165132524233031462231405600032660005,
  0x44151111663105101125136144024454235454242233554266202343326353323564602266422664455036133024522444441310526212600406136352655565054536143462604416344650252514303453200451404300353146560565556110640453,
  0x26433300221451112652151360343412235132220362413254031436626443625566161022163365262514005113101331162160543120030216220354463123052666411440260222061130304133516631642503624432066141455256423621252326,
  0x24351301441603104362464524053251132265543441463424111340252633613314531665104433334516620451126614303612016132523455663423402211662055110615125550016643331123311536215520325231331223225325103021545326,
  0x36205131142021544452601356255401524125506654013361023614500221432314603260256154065106515042236344536613336262254603660416441260312201351164425266232341613552352441025561005216251110211416142402510032,
  0x34525043644251413532641061142010620151401241532506654023151521043422104603306420534656416336142665652652212526236654535411466442510063022124014161311134330241222124513643141556221362521630303240061200,
  0x2651335342150434433413066650063153351626320005101362305555452436664035462554012253354214332641426320022241644201504300024000541512002350132400042401130031112546214301116525562633333125510100161564022,
  0x35611045551616250454231344412111426511143334412262214131403624154160146061416440451514325025333003012163531642631415103631253633601002642554322054352456315064230404414532335033554415016305125402513630,
  0x353434132243431524340103465340131031641265233664306060064366563516124503640442600424415442331244046214266226255606134314202253426301335026640340643060133300605652451446352465523052251243263535562061,
  0x34142200066012661460104123452120332025655502203516226534220665065212423220554100110462661466153050410654063410261232214425645130402624340510604114230432060500402544632555660262622141122620221450246460,
  0x2221502102104013550503446610125603412411533000625422044221650063562256565142545541335035042140141432356560264106350113115024203151650062431664634241060401405160663000010361366302006545411400413535225,
  0x436466425443044544252043352114064305336343403110636416155643321652444615054523146426600165221402163561556055154513664160554230016615041111525141445455002064314220033103113445502601220005214463060364,
  0x54454203553001566556234450555130111530136520366404223013641215350204536334023464636411106246211121153215131116323562026515246544650465653000146024066450415564255120241041236145500213564165632536213126,
  0x4502104563231642402026460263355405625202635415312261562304243553006140605161052125023464352146614630360603120533336433364502206644156615123635425133016555001440626346333426601542052400240201031410426,
  0x12461142635052255342521506213113603551130505640402436454533636233504321531652362462245222355605522436526102441056251033345220246351532103556360030505153016114511135362263623202462342405645004033252235,
  0x43621426261544213520256466044621350112611652062004366164035255016003215446306502131043444161010106406423313412644526466101501262643651063011353630112230532450503111441135146061442236030630342521614034,
  0x12132515153021553242545416554402141645025211200542540201445251625364602520115404422400420421634023513121026646402243404403241656556254322431622131544502651000011243140422444651056346353442340214120645,
  0x52004250124052266326514135223626456030632366150645210410001653211564413316405264130362364206423026410410010040646323156131645425241636302634131156345155022256356261063330230660645015530455652266562324,
  0x45133626503412153632142115535613242050014033565532636632034216254013203065353153636504034355404103236555616141254261021352054101206401431465414152011036141261063115632116014020005332445103544216205316,
  0x21024632626161610511416602536326330522421343144442500356630414616246346236323311040612151135115614665123211534652406351100213340222534152346163344560144455541214550646530211342430031514062120066536166,
  0x14560101516532540610036644320446523063362546302501220161626443652114240135123064533506214440366631132054433113135433546112615446551040510125062235003520613324214453044604434626403213512261403133054036,
  0x65154446613266202133054050151320420250615155320355516346602434421136416335246025106361664101652402143406400401130063144620614311215523423162410324345535301405602465525350021241060015263340065623054362,
  0x2013521220556622255465450506110154401330102131620131652163363563151450220433446466400446406521230464256562254603610320104561064040061154025440663503016661461663311210006421523016252062651433453162340,
  0x22531202220154234036233654312633103443061365016344043326505326224463053340304153300616536544564355523150334221030413143430243213531425646141234152565552563323634154226243524103650322632603040452442206,
  0x51210642111113460136405236146631651235164032166512402031656045531205121226433662414431663454200412621401546323425540423633664552530524400631443150551443142404125620606645000163500155141323303401363100,
  0x65326030362560254562464563034034550525611630223606221502560320124231626545430166506521130613401545501135156201451641526235306434346014644542143314164424305324260225603062431165523036602453063362552512
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem hbnd : ExactPairCore.checkBounds 40 17 7 34 5 200 P Q J R B U sel WQ = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem hgeom : ExactPairCore.checkGeomAndKB 40 34 5 P J R B = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem hU : ExactPairCore.checkAllU 40 34 P R U = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem hWQ : ExactPairCore.checkWQ 40 5 200 Q B sel WQ = true := by decide +kernel

theorem rank : Arxiv.«0805.3777».IsGenericRank [3, 23, 33] 40 :=
  ExactPairCore.solve_format_of_cert 23 33 40 17 7 34 5 200
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl (by decide) rfl (by decide) (by decide) (by decide) rfl (by decide)
    P Q J R B U sel WQ hbnd hgeom hU hWQ

end Seed23_33_40

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H2_R1.H1 :=
  ⟨Seed14_18_23.rank, Seed24_37_43.rank, Seed16_20_26.rank, Seed23_33_40.rank⟩
