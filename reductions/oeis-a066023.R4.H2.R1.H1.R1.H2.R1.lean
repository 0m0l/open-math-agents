import OMAReductions.R_oeis_a066023_R4_H2_R1_H1_R1

namespace A066023DivisibleCarry

theorem carry {n B L D t : ℤ} (hn : 2 ≤ n)
    (hL : 0 < L) (ht0 : 0 < t) (ht : t < n ^ 2)
    (hleft : B * D + t = n ^ 4) (hright : L * D = t * n ^ 3 + 1) :
    ∃ U : ℤ, 0 < U ∧ U < B ∧ n * L = t * B + U ∧
      n * L ^ 2 + B ^ 2 = U * (B * n ^ 3 + L) ∧ ¬ B ∣ n := by
  have hn0 : 0 < n := by omega
  have hD : 0 < D := by
    by_contra! h
    have hprod := mul_nonpos_of_nonneg_of_nonpos hL.le h
    have hpower : 0 < t * n ^ 3 := mul_pos ht0 (pow_pos hn0 _)
    linarith
  let U := n * L - t * B
  have hUD : U * D = t ^ 2 + n := by
    dsimp only [U]
    linear_combination n * hright - t * hleft
  have hU : 0 < U := by
    by_contra! h
    have hprod := mul_nonpos_of_nonpos_of_nonneg h hD.le
    nlinarith only [hprod, hUD, hn, sq_nonneg t]
  have hnproduct := mul_nonneg (show 0 ≤ n - 2 by omega) hn0.le
  have hmont : n < n ^ 2 := by
    nlinarith only [hn, hnproduct]
  have hsq : t ^ 2 + t ≤ n ^ 4 - n ^ 2 := by
    have h := mul_le_mul (show t ≤ n ^ 2 - 1 by omega) (show t + 1 ≤ n ^ 2 by omega)
      (show 0 ≤ t + 1 by omega) (show 0 ≤ n ^ 2 - 1 by omega)
    nlinarith only [h]
  have hUB : U < B := by
    have h : U * D < B * D := by linarith only [hUD, hleft, hsq, hmont]
    exact lt_of_mul_lt_mul_right h hD.le
  have hLcarry : t * L + B = U * n ^ 3 := by
    apply mul_right_cancel₀ (show D ≠ 0 by omega)
    linear_combination t * hright + hleft - n ^ 3 * hUD
  refine ⟨U, hU, hUB, by dsimp only [U]; ring, ?_, ?_⟩
  · unfold U at *
    linear_combination B * hLcarry
  · rintro ⟨q, hq⟩
    have hdiv : B ∣ U := ⟨q * L - t, by dsimp only [U]; rw [hq]; ring⟩
    exact (not_le_of_gt hUB) (Int.le_of_dvd hU hdiv)

private theorem two_square_le {b u : ℤ} (hb : 2 ≤ b) (hu : 0 < u) :
    2 ≤ b * u :=
  calc
    2 ≤ b := hb
    _ = b * 1 := by ring
    _ ≤ b * u := mul_le_mul_of_nonneg_left (by omega) (by omega)

private theorem norm_data {n B U L : ℤ} (hB : 2 ≤ B) (hU : 0 < U) (hUB : U < B)
    (hL : 0 < L) (hlarge : B ^ 2 ≤ n)
    (hcarry : n * L ^ 2 + B ^ 2 = U * (B * n ^ 3 + L)) :
    let δ := L ^ 2 - B * U * n ^ 2
    let Δ := B * U ^ 3 - δ ^ 2
    0 < δ ∧ 0 < Δ ∧ Δ * n ^ 2 = (2 * B ^ 2 * n - U ^ 2) * δ + B ^ 4 := by
  dsimp only
  let δ := L ^ 2 - B * U * n ^ 2
  let Δ := B * U ^ 3 - δ ^ 2
  change 0 < δ ∧ 0 < Δ ∧ Δ * n ^ 2 = (2 * B ^ 2 * n - U ^ 2) * δ + B ^ 4
  have hB0 : 0 < B := by omega
  have hB2 : 0 < B ^ 2 := pow_pos hB0 _
  have hn : 0 < n := by omega
  have hδ : n * δ = U * L - B ^ 2 := by
    dsimp only [δ]
    linear_combination hcarry
  have hδnonneg : 0 ≤ δ := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_left (show δ ≤ -1 by omega) hn.le
    have hUL := mul_pos hU hL
    linarith only [hδ, hmul, hUL, hlarge]
  have hδpos : 0 < δ := by
    by_contra! h
    have hzero : δ = 0 := by omega
    have hLbig : n < L := by
      by_contra! hLle
      have hL2 := pow_le_pow_left₀ hL.le hLle 2
      have hBU := mul_le_mul_of_nonneg_right (two_square_le hB hU) (sq_nonneg n)
      have hn2 : 0 < n ^ 2 := pow_pos hn _
      dsimp only [δ] at hzero
      nlinarith only [hL2, hBU, hzero, hn2]
    have hUL := mul_le_mul_of_nonneg_right (show 1 ≤ U by omega) hL.le
    rw [hzero, mul_zero] at hδ
    linarith only [hδ, hUL, hLbig, hlarge]
  have hnorm : Δ * n ^ 2 = (2 * B ^ 2 * n - U ^ 2) * δ + B ^ 4 := by
    calc
      Δ * n ^ 2 = -(U ^ 2) * δ + 2 * U * L * B ^ 2 - B ^ 4 := by
        dsimp only [Δ]
        rw [sub_mul, show δ ^ 2 * n ^ 2 = (n * δ) ^ 2 by ring, hδ]
        dsimp only [δ]
        ring
      _ = (2 * B ^ 2 * n - U ^ 2) * δ + B ^ 4 := by
        linear_combination -2 * B ^ 2 * hδ
  have hU2 := pow_lt_pow_left₀ hUB hU.le (by decide : 2 ≠ 0)
  have hn1 : 1 ≤ n := by omega
  have hBn := mul_le_mul_of_nonneg_left hn1 hB2.le
  have hcoef : 0 < 2 * B ^ 2 * n - U ^ 2 := by nlinarith only [hU2, hB2, hBn]
  have hΔ : 0 < Δ := by
    by_contra! h
    have hmul := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg n)
    have hright := mul_pos hcoef hδpos
    have hB4 : 0 < B ^ 4 := pow_pos hB0 _
    linarith only [hnorm, hmul, hright, hB4]
  exact ⟨hδpos, hΔ, hnorm⟩

theorem base_lt_two_B_four {n B U L : ℤ} (hB : 2 ≤ B) (hU : 0 < U) (hUB : U < B)
    (hL : 0 < L) (hcarry : n * L ^ 2 + B ^ 2 = U * (B * n ^ 3 + L)) :
    n < 2 * B ^ 4 := by
  have hB0 : 0 < B := by omega
  have hB2 : 0 < B ^ 2 := pow_pos hB0 _
  have hB4 : B ^ 2 ≤ B ^ 4 := by
    have hmult := mul_le_mul_of_nonneg_left (show 1 ≤ B ^ 2 by omega) hB2.le
    nlinarith only [hmult]
  by_cases hlarge : B ^ 2 ≤ n
  · obtain ⟨hδ, hΔ, hnorm⟩ := norm_data hB hU hUB hL hlarge hcarry
    let δ := L ^ 2 - B * U * n ^ 2
    let Δ := B * U ^ 3 - δ ^ 2
    change 0 < δ at hδ
    change 0 < Δ at hΔ
    change Δ * n ^ 2 = (2 * B ^ 2 * n - U ^ 2) * δ + B ^ 4 at hnorm
    have hn : 0 < n := by omega
    have hU3 := pow_lt_pow_left₀ hUB hU.le (by decide : 3 ≠ 0)
    have hBU3 := mul_lt_mul_of_pos_left hU3 hB0
    have hδB : δ < B ^ 2 := by
      by_contra! h
      have hpow := pow_le_pow_left₀ hB2.le h 2
      have hDef : Δ = B * U ^ 3 - δ ^ 2 := rfl
      nlinarith only [hpow, hBU3, hΔ, hDef]
    have hcoef : 0 < 2 * B ^ 2 * n := by positivity
    have htop := mul_le_mul_of_nonneg_left (show δ ≤ B ^ 2 - 1 by omega) hcoef.le
    have hbottom := mul_le_mul_of_nonneg_right (show 1 ≤ Δ by omega) (sq_nonneg n)
    have hconst := mul_le_mul_of_nonneg_left hlarge hB2.le
    have hsub := mul_nonneg (sq_nonneg U) hδ.le
    have hmul : n * n < (2 * B ^ 4) * n := by
      nlinarith only [hnorm, htop, hbottom, hconst, hsub, hcoef]
    exact lt_of_mul_lt_mul_right hmul hn.le
  · linarith only [hlarge, hB4, hB2]

theorem square_product_weighted {n B U L t a : ℤ} (hn : 2 ≤ n) (hB : 2 ≤ B)
    (hU : 0 < U) (hUB : U < B) (ht : 0 < t) (ha : 0 < a)
    (hroot : a ^ 2 = B * U) (hbalance : n * L = t * B + U)
    (hcarry : n * L ^ 2 + B ^ 2 = U * (B * n ^ 3 + L)) (hdvd : ¬ B ∣ n) :
    n ^ 2 * U < B ^ 3 := by
  have hn0 : 0 < n := by omega
  have hB0 : 0 < B := by omega
  have hpos := mul_pos ht hB0
  have hQ : 0 < 2 * n * L - U := by
    nlinarith only [hbalance, hU, hpos]
  let Q := 2 * n * L - U
  let P := 2 * a * n ^ 2
  change 0 < Q at hQ
  have hP : P = 2 * a * n ^ 2 := rfl
  have hdisc : Q ^ 2 = P ^ 2 - 4 * n * B ^ 2 + U ^ 2 := by
    dsimp only [Q, P]
    linear_combination 4 * n * hcarry - 4 * n ^ 4 * hroot
  have hU2 := pow_lt_pow_left₀ hUB hU.le (by decide : 2 ≠ 0)
  have hnB2 := mul_le_mul_of_nonneg_right (show 1 ≤ n by omega) (sq_nonneg B)
  have hB2 := sq_nonneg B
  have hQP : Q < P := by
    by_contra! hge
    have hPnonneg : 0 ≤ P := by dsimp only [P]; positivity
    have hpow := pow_le_pow_left₀ hPnonneg hge 2
    nlinarith only [hpow, hdisc, hU2, hnB2, hB2]
  have hlow := pow_le_pow_left₀ hQ.le (show Q ≤ P - 1 by omega) 2
  have haN : a * n < B ^ 2 := by
    by_contra! hlarge
    have hfirst := mul_nonneg (sub_nonneg.mpr hlarge) hn0.le
    have hsecond := pow_le_pow_left₀ (show (0 : ℤ) ≤ 1 by decide) (show 1 ≤ U by omega) 2
    have hUone : U = 1 := by
      by_contra! h
      have hUsq := pow_lt_pow_left₀ (show 1 < U by omega) (show (0 : ℤ) ≤ 1 by decide)
        (by decide : 2 ≠ 0)
      nlinarith only [hdisc, hP, hlow, hfirst, hUsq]
    have heq : a * n = B ^ 2 := by
      by_contra! h
      have hstrict := mul_pos (show 0 < a * n - B ^ 2 by omega) hn0
      nlinarith only [hdisc, hP, hlow, hstrict, hsecond]
    have hBa : B = a ^ 2 := by simpa [hUone] using hroot.symm
    have hna : n = a ^ 3 := by
      apply mul_left_cancel₀ (show a ≠ 0 by omega)
      rw [hBa] at heq
      nlinarith only [heq]
    exact hdvd ⟨a, by rw [hna, hBa]; ring⟩
  have hpow := pow_lt_pow_left₀ haN (mul_nonneg ha.le hn0.le) (by decide : 2 ≠ 0)
  by_contra! h
  have hprod := mul_le_mul_of_nonneg_left h hB0.le
  have hroot' : a ^ 2 * n ^ 2 = B * U * n ^ 2 := congrArg (fun y : ℤ => y * n ^ 2) hroot
  nlinarith only [hpow, hprod, hroot']

/-- The two carry equations of the divisible chart force a bounded carry witness
and a quantitative restriction on the coefficient `B`. -/
theorem nat_carry {n B L D t : ℕ} (hn : 2 ≤ n) (hB : 2 ≤ B)
    (hL : 0 < L) (ht0 : 0 < t) (ht : t < n ^ 2)
    (hleft : B * D + t = n ^ 4) (hright : L * D = t * n ^ 3 + 1) :
    ∃ U : ℕ, 0 < U ∧ U < B ∧ D * U = t ^ 2 + n ∧ n * L = t * B + U ∧
      n * L ^ 2 + B ^ 2 = U * (B * n ^ 3 + L) ∧ ¬ B ∣ n ∧
      n < 2 * B ^ 4 ∧ (IsSquare (B * U) → n ^ 2 * U < B ^ 3) := by
  have hnZ : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hBZ : (2 : ℤ) ≤ B := by exact_mod_cast hB
  have hLZ : 0 < (L : ℤ) := by exact_mod_cast hL
  have htZ : 0 < (t : ℤ) := by exact_mod_cast ht0
  have hcapZ : (t : ℤ) < (n : ℤ) ^ 2 := by exact_mod_cast ht
  have hleftZ : (B : ℤ) * D + t = (n : ℤ) ^ 4 := by exact_mod_cast hleft
  have hrightZ : (L : ℤ) * D = (t : ℤ) * (n : ℤ) ^ 3 + 1 := by exact_mod_cast hright
  obtain ⟨W, hW, hWB, hbalance, hcarry, hnot⟩ := carry hnZ hLZ htZ hcapZ hleftZ hrightZ
  have hWD : (D : ℤ) * W = (t : ℤ) ^ 2 + n := by
    linear_combination (n : ℤ) * hrightZ - (t : ℤ) * hleftZ - (D : ℤ) * hbalance
  let U : ℕ := W.toNat
  have hUW : (U : ℤ) = W := Int.toNat_of_nonneg hW.le
  rw [← hUW] at hW hWB hWD hbalance hcarry
  have hnotNat : ¬ B ∣ n := by
    intro h
    apply hnot
    exact_mod_cast h
  refine ⟨U, by exact_mod_cast hW, by exact_mod_cast hWB, by exact_mod_cast hWD,
    by exact_mod_cast hbalance, by exact_mod_cast hcarry, hnotNat, ?_, ?_⟩
  · exact_mod_cast base_lt_two_B_four hBZ hW hWB hLZ hcarry
  · rintro ⟨a, ha⟩
    have ha0 : 0 < a := by
      by_contra! h
      have hz : a = 0 := by omega
      have hBU : 0 < B * U := Nat.mul_pos (by omega) (by exact_mod_cast hW)
      simp [hz] at ha
      omega
    have haZ : 0 < (a : ℤ) := by exact_mod_cast ha0
    have haN : a ^ 2 = B * U := by simpa only [pow_two] using ha.symm
    have haZ' : (a : ℤ) ^ 2 = (B : ℤ) * U := by exact_mod_cast haN
    exact_mod_cast square_product_weighted hnZ hBZ hW hWB htZ haZ haZ' hbalance hcarry hnot

end A066023DivisibleCarry

namespace A066023.DivisibleHighCarry

private theorem quotient_small {n t k : ℕ} (h : t^7=k*(n^7+1)+1)
    (hratio : 5*t ≤ 11*n) : k ≤ 249 := by
  have hpow := Nat.pow_le_pow_left hratio 7
  norm_num [mul_pow] at hpow
  by_contra! hk
  have hmul := Nat.mul_le_mul_right (n^7+1) (show 250 ≤ k by omega)
  omega

private structure Large (n B L D t k U : ℕ) : Prop where
  base : 16 ≤ n
  leftSize : 2 ≤ B
  rightPos : 0 < L
  primitive : (n*B).Coprime L
  leftCarry : B*D+t=n^4
  rightCarry : L*D=t*n^3+1
  ratio : 11*n < 5*t
  upper : t < n^2
  homogeneous : (n*B*n^2+L)∣(n*B)^7+L^7
  original : (n^7+1)∣(t^7-1)
  binomial : t^7=k*(n^7+1)+1
  quotientRange : 249 < k ∧ k < n^7-1
  nonPower : ∀ a : ℕ, k ≠ a^7
  secondPositive : 0 < U
  secondUpper : U < B
  secondDivision : D*U=t^2+n
  secondCarry : n*L=t*B+U
  norm : n*L^2+B^2=U*(B*n^3+L)
  notDivides : ¬ B∣n
  height : n < 2*B^4
  gap : 10000000 ≤ n → n^7 < (8*(n^2-t))^11 ∧
    n^7 < Nat.gcd (n^7+1) (n^2-t)*(8*(n^2-t))^10

end A066023.DivisibleHighCarry

namespace OMA.R_oeis_a066023_R4_H2_R1_H1_R1_H2_R1

open A066023.DivisibleHighCarry

/-- The 121 explicit binomial equations with quotient 129 through 249. -/
def H1 : Prop :=
  ∀ (n t k : ℕ), 1 < n → 2*n < t → t < n^2 → 128 < k → k ≤ 249 →
    t^7=k*(n^7+1)+1 → False

/-- A square carry product gives a weighted height bound on the first carry. -/
def H2 : Prop :=
  ∀ (n B L D t k U : ℕ), Large n B L D t k U → IsSquare (B*U) →
    n^2*U < B^3 → False

/-- The nonsquare case retains the norm equation and both cube-deficit bounds. -/
def H3 : Prop :=
  ∀ (n B L D t k U : ℕ), Large n B L D t k U → ¬ IsSquare (B*U) → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a066023_R4_H2_R1_H1_R1.H2 := by
  intro finite square nonsquare n B L D t k chart ht hk gap
  rcases chart with ⟨hn, hB, hL, hprim, hleft, hright, _, htop, hhom, hroot,
    _, hbin, hkrange, hpower⟩
  by_cases hkSmall : k ≤ 249
  · exact finite n t k (by omega) ht htop hk hkSmall hbin
  · have hratio : 11*n < 5*t := by
      by_contra! hr
      exact hkSmall (quotient_small hbin hr)
    obtain ⟨U, hU, hUB, hDiv, hStep, hNorm, hBnd, hHeight, hSquare⟩ :=
      A066023DivisibleCarry.nat_carry (by omega) hB hL (by omega) htop hleft hright
    have refined : Large n B L D t k U :=
      ⟨hn, hB, hL, hprim, hleft, hright, hratio, htop, hhom, hroot, hbin,
        ⟨lt_of_not_ge hkSmall, hkrange.2⟩, hpower, hU, hUB, hDiv, hStep, hNorm,
        hBnd, hHeight, gap⟩
    by_cases hsq : IsSquare (B*U)
    · exact square n B L D t k U refined hsq (hSquare hsq)
    · exact nonsquare n B L D t k U refined hsq

end OMA.R_oeis_a066023_R4_H2_R1_H1_R1_H2_R1
