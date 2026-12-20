import OMAStatements.S_mo_340007
import Mathlib

namespace OMA.P_mo_340007

open OMA.S_mo_340007

theorem mat_ext {M N : Mat2Z} (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c)
    (hd : M.d = N.d) : M = N := by
  cases M; cases N; simp_all

theorem det_mul (A B : Mat2Z) : matDet (matMul A B) = matDet A * matDet B := by
  simp only [matDet, matMul]; ring

theorem prim_of_mul (g : SL2Z) (M : Mat2Z) (hp : IsPrimitive M) :
    IsPrimitive (matMul g.mat M) := by
  intro k hk ha hb hc hd
  obtain ⟨⟨p, q, r, s⟩, hg⟩ := g
  simp only [matMul, matDet] at ha hb hc hd hg
  apply hp k hk
  · have e : M.a = s * (p * M.a + q * M.c) - q * (r * M.a + s * M.c) := by
      linear_combination (-M.a) * hg
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hc _)
  · have e : M.b = s * (p * M.b + q * M.d) - q * (r * M.b + s * M.d) := by
      linear_combination (-M.b) * hg
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right hd _)
  · have e : M.c = p * (r * M.a + s * M.c) - r * (p * M.a + q * M.c) := by
      linear_combination (-M.c) * hg
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right ha _)
  · have e : M.d = p * (r * M.b + s * M.d) - r * (p * M.b + q * M.d) := by
      linear_combination (-M.d) * hg
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hb _)

theorem hnf_exists (n : Nat) (hn : n ≥ 1) (M : Mat2Z) (hM : IsPrimDet n M) :
    ∃ H : Mat2Z, IsHNF n H ∧ SL2ZEquiv M H := by
  obtain ⟨hdet, hprim⟩ := hM
  set g : ℤ := (Int.gcd M.a M.c : ℤ) with hgdef
  have hgpos : 0 < g := by
    have : Int.gcd M.a M.c ≠ 0 := by
      intro h0
      rw [Int.gcd_eq_zero_iff] at h0
      simp only [matDet, h0.1, h0.2] at hdet
      omega
    omega
  obtain ⟨a', ha'⟩ : g ∣ M.a := Int.gcd_dvd_left _ _
  obtain ⟨c', hc'⟩ : g ∣ M.c := Int.gcd_dvd_right _ _
  set u := Int.gcdA M.a M.c
  set v := Int.gcdB M.a M.c
  have hbez : g = M.a * u + M.c * v := Int.gcd_eq_gcd_ab _ _
  have h1 : u * a' + v * c' = 1 := by
    have : g * (u * a' + v * c') = g * 1 := by
      rw [ha', hc'] at hbez; linear_combination -hbez
    exact mul_left_cancel₀ hgpos.ne' this
  set D : ℤ := a' * M.d - c' * M.b with hD
  set B : ℤ := u * M.b + v * M.d with hB
  set q : ℤ := B / D
  have hgD : g * D = n := by
    simp only [matDet] at hdet; rw [← hdet, hD, ha', hc']; ring
  have hDpos : 0 < D := by
    have : (0 : ℤ) < n := by omega
    rw [← hgD] at this
    exact pos_of_mul_pos_right this hgpos.le
  let G : SL2Z := ⟨⟨u + q * c', v - q * a', -c', a'⟩, by
    simp only [matDet]; linear_combination h1⟩
  refine ⟨matMul G.mat M, ⟨⟨?_, prim_of_mul G M hprim⟩, ?_, ?_, ?_, ?_, ?_⟩, G, rfl⟩
  · rw [det_mul, G.det_eq_one, hdet, one_mul]
  · simp only [G, matMul]; rw [ha', hc']; ring
  · simp only [G, matMul]
    have e : (u + q * c') * M.a + (v - q * a') * M.c = g := by
      rw [ha', hc']; linear_combination g * h1
    rw [e]; exact hgpos
  · simp only [G, matMul]; rw [hD] at hDpos; linarith
  · simp only [G, matMul]
    have e : (u + q * c') * M.b + (v - q * a') * M.d = B % D := by
      rw [Int.emod_def]; simp only [hB, hD, q]; ring
    rw [e]; exact Int.emod_nonneg _ hDpos.ne'
  · simp only [G, matMul]
    have e : (u + q * c') * M.b + (v - q * a') * M.d = B % D := by
      rw [Int.emod_def]; simp only [hB, hD, q]; ring
    rw [e]
    have := Int.emod_lt_of_pos B hDpos
    simp only [hD] at this ⊢; linarith

theorem hnf_unique (n : Nat) (H1 H2 : Mat2Z) (h1 : IsHNF n H1) (h2 : IsHNF n H2)
    (he : SL2ZEquiv H1 H2) : H1 = H2 := by
  obtain ⟨g, rfl⟩ := he
  obtain ⟨⟨p, q, r, s⟩, hg⟩ := g
  obtain ⟨⟨_, _⟩, hc1, ha1, hd1, hb1, hb1'⟩ := h1
  obtain ⟨⟨_, _⟩, hc2, ha2, hd2, hb2, hb2'⟩ := h2
  simp only [matMul, matDet] at hg hc2 ha2 hd2 hb2 hb2' ⊢
  simp only [hc1, mul_zero, add_zero] at hc2 ha2 hd2 hb2 hb2' ⊢
  have hr : r = 0 := by
    have : r * H1.a = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · omega
  subst hr
  have hps : p * s = 1 := by linarith
  have hp : 0 < p := by
    by_contra hcon
    have hcon' : p ≤ 0 := not_lt.mp hcon
    nlinarith
  have hp1 : p = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hps with h | h
    · exact h
    · omega
  subst hp1
  have hs1 : s = 1 := by linarith
  subst hs1
  have hq : q = 0 := by
    rcases lt_trichotomy q 0 with h | h | h
    · have : q * H1.d ≤ -H1.d := by nlinarith
      nlinarith
    · exact h
    · have : q * H1.d ≥ H1.d := by nlinarith
      nlinarith
  subst hq
  apply mat_ext <;> simp [hc1]

theorem hnf_prime (p : Nat) (hp : IsPrimeNat p) :
    ∃ f : Fin (p + 1) → Mat2Z,
      (∀ i : Fin (p + 1), IsHNF p (f i)) ∧
      (∀ i j : Fin (p + 1), f i = f j → i = j) ∧
      (∀ H : Mat2Z, IsHNF p H → ∃ i : Fin (p + 1), f i = H) := by
  have hp2 := hp.1
  refine ⟨fun i => if (i : ℕ) < p then ⟨1, (i : ℕ), 0, p⟩ else ⟨p, 0, 0, 1⟩, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : (i : ℕ) < p
    · simp only [hi, if_true]
      refine ⟨⟨by simp [matDet], ?_⟩, rfl, by norm_num, by simp; omega, by simp,
        by simp; omega⟩
      intro k _ ha _ _ _
      have : (k : ℤ) ∣ (1 : ℕ) := by simpa using ha
      exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp this)
    · simp only [hi, if_false]
      refine ⟨⟨by simp [matDet], ?_⟩, rfl, by simp; omega, by norm_num, by simp,
        by simp⟩
      intro k _ _ _ _ hd
      have : (k : ℤ) ∣ (1 : ℕ) := by simpa using hd
      exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp this)
  · intro i j hij
    have hi := i.2
    have hj := j.2
    by_cases h1 : (i : ℕ) < p <;> by_cases h2 : (j : ℕ) < p <;>
      simp only [h1, h2, if_true, if_false, Mat2Z.mk.injEq] at hij
    · apply Fin.ext; exact_mod_cast hij.2.1
    · omega
    · omega
    · apply Fin.ext; omega
  · intro H hH
    obtain ⟨⟨hdet, _⟩, hc, ha, hd, hb, hb'⟩ := hH
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le ha.le
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le hd.le
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le hb
    simp only [matDet, hc, mul_zero, sub_zero, hx, hy] at hdet
    have hxy : x * y = p := by exact_mod_cast hdet
    rcases hp.2 x ⟨y, hxy.symm⟩ with h | h
    · subst h
      have hyp : y = p := by omega
      subst hyp
      rw [hy, hz] at hb'
      have hzp : z < y := by exact_mod_cast hb'
      refine ⟨⟨z, by omega⟩, ?_⟩
      simp only [hzp, if_true]
      apply mat_ext <;> simp [hx, hy, hz, hc]
    · subst h
      have hy1 : y = 1 := by
        have : x * y = x * 1 := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      subst hy1
      rw [hy, hz] at hb'
      have hz0 : z = 0 := by omega
      refine ⟨⟨x, by omega⟩, ?_⟩
      simp only [lt_irrefl, if_false]
      apply mat_ext <;> simp [hx, hy, hz, hz0, hc]

def cg (C : AbGroup) : CommGroup C.G :=
  { mul := C.mul, one := C.one, inv := C.inv,
    mul_assoc := C.mul_assoc, one_mul := C.one_mul,
    mul_one := fun x => by
      show C.mul x C.one = x
      rw [C.mul_comm]; exact C.one_mul x,
    inv_mul_cancel := C.inv_mul, mul_comm := C.mul_comm }

theorem gd_part (C : AbGroup) :
    (∀ x y z : GenDih C, gdMul C (gdMul C x y) z = gdMul C x (gdMul C y z)) ∧
    (∀ x : GenDih C, gdMul C (gdOne C) x = x) ∧
    (∀ x : GenDih C, gdMul C (gdInv C x) x = gdOne C) ∧
    (∀ x y : GenDih C, (gdComm C x y).2 = false) := by
  letI := cg C
  have hm : ∀ a b : C.G, C.mul a b = a * b := fun _ _ => rfl
  have hi : ∀ a : C.G, C.inv a = a⁻¹ := fun _ => rfl
  have h1 : C.one = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, s⟩ ⟨b, t⟩ ⟨c, w⟩
    cases s <;> cases t <;> cases w <;>
      simp [gdMul, hm, hi, mul_inv, mul_assoc, mul_comm, mul_left_comm]
  · rintro ⟨a, s⟩
    cases s <;> simp [gdMul, gdOne, hm, hi, h1]
  · rintro ⟨a, s⟩
    cases s <;> simp [gdMul, gdInv, gdOne, hm, hi, h1]
  · rintro ⟨a, s⟩ ⟨b, t⟩
    cases s <;> cases t <;> simp [gdComm, gdMul, gdInv]

theorem gd_meta (C : AbGroup) (x1 x2 x3 x4 : GenDih C) :
    gdComm C (gdComm C x1 x2) (gdComm C x3 x4) = gdOne C := by
  have hA := (gd_part C).2.2.2 x1 x2
  have hB := (gd_part C).2.2.2 x3 x4
  generalize gdComm C x1 x2 = X at hA ⊢
  generalize gdComm C x3 x4 = Y at hB ⊢
  obtain ⟨a, s⟩ := X
  obtain ⟨b, t⟩ := Y
  simp only at hA hB
  subst hA hB
  letI := cg C
  have hm : ∀ a b : C.G, C.mul a b = a * b := fun _ _ => rfl
  have hi : ∀ a : C.G, C.inv a = a⁻¹ := fun _ => rfl
  have h1 : C.one = 1 := rfl
  simp [gdComm, gdMul, gdInv, gdOne, hm, hi, h1, mul_inv, mul_assoc, mul_left_comm b,
    mul_comm b]

theorem no_rat_root (p q : Int) (hq : q ≠ 0) :
    p * p - 1264000 * p * q - 681472000 * q * q ≠ 0 := by
  intro h
  have hK : (565760 : ℤ) * q ≠ 0 := mul_ne_zero (by norm_num) hq
  have key : (2 * p - 1264000 * q) ^ 2 = 5 * (565760 * q) ^ 2 := by
    linear_combination 4 * h
  have hsq : IsSquare (5 : ℚ) := by
    refine ⟨((2 * p - 1264000 * q : ℤ) : ℚ) / ((565760 * q : ℤ) : ℚ), ?_⟩
    have hK' : ((565760 * q : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hK
    have key' : (((2 * p - 1264000 * q : ℤ) : ℚ)) ^ 2 = 5 * (((565760 * q : ℤ) : ℚ)) ^ 2 := by
      exact_mod_cast key
    field_simp
    linear_combination -key'
  have h5 : IsSquare (5 : ℤ) := by
    have : IsSquare (((5 : ℤ)) : ℚ) := by simpa using hsq
    exact Rat.isSquare_intCast_iff.mp this
  obtain ⟨r, hr⟩ := h5
  have hr1 : r ≤ 2 := by nlinarith
  have hr2 : -2 ≤ r := by nlinarith
  interval_cases r <;> omega

end OMA.P_mo_340007

open OMA.P_mo_340007 OMA.S_mo_340007

/-- HNF reduction via Bezout, explicit enumeration for primes, trace bounds for CM
discriminants, semidirect-product computations, and irrationality of √5. -/
theorem OMA.solution : type_of% @OMA.S_mo_340007.main := by
  refine ⟨fun n hn => ⟨hnf_exists n hn, fun H1 H2 h1 h2 he => hnf_unique n H1 H2 h1 h2 he⟩,
    hnf_prime, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨gd_part, fun k Cs x1 x2 x3 x4 i =>
      gd_meta (Cs i) (x1 i) (x2 i) (x3 i) (x4 i)⟩, ⟨?_, no_rat_root⟩⟩
  · rintro ⟨⟨p, q, r, s⟩, hg⟩ M
    simp only [matDisc, matTrace, matDet, matMul, SL2Z.invMat] at hg ⊢
    linear_combination ((p * s - q * r + 1) *
      ((M.a + M.d) * (M.a + M.d) - 4 * (M.a * M.d - M.b * M.c))) * hg
  · intro M
    obtain ⟨m, hm⟩ := Int.even_or_odd' (matTrace M)
    rcases hm with hm | hm
    · have e : matDisc M = 4 * (m * m - matDet M) := by
        simp only [matDisc]; rw [hm]; ring
      left; rw [e]; generalize m * m - matDet M = X; omega
    · have e : matDisc M = 4 * (m * m + m - matDet M) + 1 := by
        simp only [matDisc]; rw [hm]; ring
      right; rw [e]; generalize m * m + m - matDet M = X; omega
  · intro n M h
    simp only [matDisc, h]
    constructor <;> intro <;> linarith
  · intro M h hneg
    have e : matDisc M = matTrace M * matTrace M - 4 * 2 := by simp only [matDisc, h]
    rw [e] at hneg ⊢
    generalize matTrace M = t at hneg ⊢
    have : t ≤ 2 := by nlinarith
    have : -2 ≤ t := by nlinarith
    interval_cases t <;> omega
  · intro M h hneg
    have e : matDisc M = matTrace M * matTrace M - 4 * 3 := by simp only [matDisc, h]
    rw [e] at hneg ⊢
    generalize matTrace M = t at hneg ⊢
    have : t ≤ 3 := by nlinarith
    have : -3 ≤ t := by nlinarith
    interval_cases t <;> omega
  · intro M h hneg
    have e : matDisc M = matTrace M * matTrace M - 4 * 5 := by simp only [matDisc, h]
    rw [e] at hneg ⊢
    generalize matTrace M = t at hneg ⊢
    have : t ≤ 4 := by nlinarith
    have : -4 ≤ t := by nlinarith
    interval_cases t <;> omega
  · intro x
    simp only [phi2]; ring
