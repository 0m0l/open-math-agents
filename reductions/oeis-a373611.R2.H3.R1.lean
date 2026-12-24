import OMAReductions.R_oeis_a373611_R2

/-!
At a critical class modulo an odd prime p, the nonagonal polynomial is
constant modulo p². An index can therefore be chosen below p times the
smooth part of the practical seed, while the seed contains p².
-/

namespace OMA.R_oeis_a373611_R2_H3_R1

open OMA.S_oeis_a373611 PracticalNonagonal

private theorem index_modEq {m x r : ℕ} (h : x ≡ r [MOD m]) :
    x * (14 * x - 5) ≡ r * (14 * r - 5) [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_index m x, cast_index m r, (ZMod.natCast_eq_natCast_iff ..).mpr h]

private theorem index_mod_square {p x r : ℕ} (hx : x % p = r)
    (critical : ∃ d : ℤ, 28 * (r : ℤ) - 5 = p * d) :
    x * (14 * x - 5) ≡ r * (14 * r - 5) [MOD p ^ 2] := by
  obtain ⟨d, hd⟩ := critical
  let P : ZMod (p ^ 2) := p
  let R : ZMod (p ^ 2) := r
  let T : ZMod (p ^ 2) := (x / p : ℕ)
  have hx' : x = r + p * (x / p) := by
    simpa only [hx] using (Nat.mod_add_div x p).symm
  have hcast : (x : ZMod (p ^ 2)) = R + P * T := by
    have h := congrArg (fun v : ℕ => (v : ZMod (p ^ 2))) hx'
    simpa only [Nat.cast_add, Nat.cast_mul, R, P, T] using h
  have hd' : 28 * R - 5 = P * (d : ZMod (p ^ 2)) := by
    have h := congrArg (fun v : ℤ => (v : ZMod (p ^ 2))) hd
    push_cast at h
    exact h
  have hp' : P ^ 2 = 0 := by
    dsimp [P]
    rw [← Nat.cast_pow, ZMod.natCast_self]
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_index (p ^ 2) x, cast_index (p ^ 2) r, hcast]
  change (R + P * T) * (14 * (R + P * T) - 5) = R * (14 * R - 5)
  calc
    _ = R * (14 * R - 5) + P * T * (28 * R - 5) + 14 * P ^ 2 * T ^ 2 := by ring
    _ = R * (14 * R - 5) + P ^ 2 * (T * (d : ZMod (p ^ 2)) + 14 * T ^ 2) := by
      rw [hd']
      ring
    _ = _ := by simp [hp']

private theorem represent_from_square {p r t n : ℕ} (pp : 0 < p) (rlt : r < p)
    (tp : 0 < t) (cop : t.Coprime p) (base : IsPractical (p ^ 2 * t))
    (critical : ∃ d : ℤ, 28 * (r : ℤ) - 5 = p * d)
    (hr : r * (14 * r - 5) ≡ n [MOD p ^ 2])
    (existsRoot : ∃ u : ℕ, u * (14 * u - 5) ≡ n [MOD t])
    (lo : 14 * (p * t) ^ 2 ≤ n)
    (hi : n ≤ (p ^ 2 * t) * (∑ d ∈ (p ^ 2 * t).divisors, d)) :
    IsRepresentable n := by
  obtain ⟨u, hu⟩ := existsRoot
  let x := Nat.chineseRemainder cop u r
  have short : (x : ℕ) < p * t := by
    simpa only [Nat.mul_comm] using Nat.chineseRemainder_lt_mul cop u r tp.ne' pp.ne'
  have ht : (x : ℕ) * (14 * x - 5) ≡ n [MOD t] :=
    (index_modEq x.property.1).trans hu
  have xr : (x : ℕ) % p = r := by
    have h := x.property.2
    change (x : ℕ) % p = r % p at h
    simpa only [Nat.mod_eq_of_lt rlt] using h
  have hs : (x : ℕ) * (14 * x - 5) ≡ n [MOD p ^ 2] :=
    (index_mod_square xr critical).trans hr
  have hg := (Nat.modEq_and_modEq_iff_modEq_mul (cop.pow_right 2)).mp ⟨ht, hs⟩
  rw [Nat.mul_comm t (p ^ 2)] at hg
  have hsq := Nat.pow_lt_pow_left short (by decide : 2 ≠ 0)
  have hsub := Nat.mul_le_mul_left (x : ℕ) (Nat.sub_le (14 * x) 5)
  have below : (x : ℕ) * (14 * x - 5) < n := by
    nlinarith only [hsq, lo, hsub]
  obtain ⟨y, hy⟩ := (Nat.modEq_iff_dvd' below.le).mp hg
  have eq : p ^ 2 * t * y + (x : ℕ) * (14 * x - 5) = n := by omega
  have yp : 0 < y := by
    cases y with
    | zero => exact (below.ne (by simpa using eq)).elim
    | succ y => exact Nat.succ_pos _
  have yle := Nat.le_of_mul_le_mul_left (le_trans (by omega : p ^ 2 * t * y ≤ n) hi) base.1
  exact ⟨p ^ 2 * t * y, 2 * (x : ℕ), practical_mul base yp (by omega), by rwa [even_index]⟩

private theorem multiply_small {m q : ℕ} (base : IsPractical m) (qp : 0 < q)
    (small : q ≤ m + 1) : IsPractical (m * q) := by
  have hs : m ≤ ∑ d ∈ m.divisors, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d)
      (Nat.mem_divisors_self m base.1.ne')
  exact practical_mul base qp (by omega)

private theorem square_seed_practical {p a b : ℕ} (pp : 0 < p)
    (small : p ≤ (∑ d ∈ (2 ^ a : ℕ).divisors, d) + 1)
    (seven : 7 ≤ p ^ 2 * 2 ^ a + 1) : IsPractical (p ^ 2 * (2 ^ a * 7 ^ b)) := by
  have h := practical_mul (practical_two_pow a) pp small
  have pbound : p ≤ 2 ^ a * p := by
    simpa only [Nat.mul_comm] using Nat.le_mul_of_pos_right p (show 0 < 2 ^ a by positivity)
  have twice := multiply_small h pp (by omega)
  have first : IsPractical (p ^ 2 * 2 ^ a) := by convert twice using 1 <;> ring
  induction b with
  | zero => simpa using first
  | succ b ih =>
    rw [show (7 : ℕ) ^ (b + 1) = 7 ^ b * 7 from pow_succ 7 b,
      show p ^ 2 * (2 ^ a * (7 ^ b * 7)) = (p ^ 2 * (2 ^ a * 7 ^ b)) * 7 by ring]
    apply multiply_small ih (by decide)
    have hle := Nat.le_mul_of_pos_right (p ^ 2 * 2 ^ a) (show 0 < 7 ^ b by positivity)
    rw [Nat.mul_assoc] at hle
    omega

private theorem square_seed_sigma {p : ℕ} (hp : p.Prime) (cop₂ : Nat.Coprime 2 p)
    (cop₇ : Nat.Coprime 7 p) (a b : ℕ) :
    (∑ d ∈ (p ^ 2 * (2 ^ a * 7 ^ b)).divisors, d) =
      (∑ j ∈ Finset.range (2 + 1), p ^ j) *
      ((∑ j ∈ Finset.range (a + 1), 2 ^ j) * (∑ j ∈ Finset.range (b + 1), 7 ^ j)) := by
  have c : (p ^ 2).Coprime (2 ^ a * 7 ^ b) :=
    (Nat.Coprime.pow 2 a cop₂.symm).mul_right (Nat.Coprime.pow 2 b cop₇.symm)
  rw [Nat.Coprime.sum_divisors_mul c,
    Nat.Coprime.sum_divisors_mul (Nat.Coprime.pow a b (by decide : Nat.Coprime 2 7)),
    Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow Nat.prime_two,
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7)]

private theorem scale_by_two {m : ℕ} (base : IsPractical m) (h : ℕ) :
    IsPractical (2 ^ h * m) := by
  induction h with
  | zero => simpa using base
  | succ h ih =>
    rw [pow_succ, show 2 ^ h * 2 * m = (2 ^ h * m) * 2 by ring]
    exact multiply_small ih (by decide) (by have := ih.1; omega)

private theorem scaled_window (p r a b s W h n : ℕ) (pp : 0 < p) (rlt : r < p)
    (cop₂ : Nat.Coprime 2 p) (cop₇ : Nat.Coprime 7 p) (shape : 2 ^ a * 7 ^ b = s)
    (pr : IsPractical (p ^ 2 * s)) (hsig : (∑ d ∈ (p ^ 2 * s).divisors, d) = W)
    (critical : ∃ z : ℤ, 28 * (r : ℤ) - 5 = p * z)
    (hr : r * (14 * r - 5) ≡ n [MOD p ^ 2])
    (lo : 14 * (p * s) ^ 2 * 4 ^ h ≤ n) (hi : p ^ 2 * s * W * 4 ^ h ≥ n) :
    IsRepresentable n := by
  let t := 2 ^ (a + h) * 7 ^ b
  let z := 2 ^ h
  have factor : t = z * s := by dsimp [t, z]; rw [pow_add, ← shape]; ring
  have z2 : z ^ 2 = 4 ^ h := by
    dsimp [z]
    rw [← pow_mul, Nat.mul_comm h 2, pow_mul] <;> rfl
  have tp : 0 < t := by dsimp [t]; positivity
  have hp2 : 0 < p ^ 2 * s := pr.1
  have core : z * (p ^ 2 * s) = p ^ 2 * t := by rw [factor]; ring
  have pr' : IsPractical (p ^ 2 * t) := by rw [← core]; exact scale_by_two pr h
  have slo : 14 * (p * t) ^ 2 ≤ n := by
    calc
      _ = 14 * (p * s) ^ 2 * 4 ^ h := by rw [factor, ← z2]; ring
      _ ≤ _ := lo
  have sig := sigma_mul_lower z (p ^ 2 * s) (by dsimp [z]; positivity) hp2
  rw [hsig, core] at sig
  have shi : n ≤ p ^ 2 * t * (∑ d ∈ (p ^ 2 * t).divisors, d) := by
    calc
      n ≤ p ^ 2 * s * W * 4 ^ h := hi
      _ = p ^ 2 * t * (z * W) := by rw [factor, ← z2]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ sig
  have cop : t.Coprime p :=
    ((cop₂.symm.pow_right (a + h)).mul_right (cop₇.symm.pow_right b)).symm
  obtain ⟨u, hu⟩ := root_two (a + h) n
  obtain ⟨v, hv⟩ := root_seven b n
  let : NeZero (2 ^ (a + h) * 7 ^ b) := ⟨tp.ne'⟩
  obtain ⟨x, _, hx⟩ := combine_roots (2 ^ (a + h)) (7 ^ b) u v n
    (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 7)) hu hv
  exact represent_from_square pp rlt tp cop pr' critical hr ⟨x, hx⟩ slo shi

private theorem dyadic_range (A n : ℕ) (apos : 0 < A) (large : A ≤ n) :
    ∃ h : ℕ, A * 4 ^ h ≤ n ∧ n < (4 * A) * 4 ^ h := by
  let h := Nat.log 4 (n / A)
  have q : 0 < n / A := Nat.div_pos large apos
  have L := Nat.pow_log_le_self 4 q.ne'
  have U := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (n / A)
  refine ⟨h, ?_, ?_⟩
  · simpa [h, Nat.mul_comm] using (Nat.le_div_iff_mul_le apos).mp L
  · have B := (Nat.div_lt_iff_lt_mul apos).mp U
    change n < 4 ^ (h + 1) * A at B
    rw [pow_succ] at B
    convert B using 1 <;> ring

private theorem dyadic_class (p r W n : ℕ) (pp : 0 < p) (rlt : r < p)
    (cop₂ : Nat.Coprime 2 p) (cop₇ : Nat.Coprime 7 p)
    (pr : IsPractical (p ^ 2 * 8)) (hsig : (∑ d ∈ (p ^ 2 * 8).divisors, d) = W)
    (critical : ∃ z : ℤ, 28 * (r : ℤ) - 5 = p * z)
    (hr : r * (14 * r - 5) ≡ n [MOD p ^ 2])
    (overlap : 4 * (14 * (p * 8) ^ 2) ≤ p ^ 2 * 8 * W)
    (large : 14 * (p * 8) ^ 2 ≤ n) : IsRepresentable n := by
  obtain ⟨h, lo, hi⟩ := dyadic_range (14 * (p * 8) ^ 2) n (by positivity) large
  exact scaled_window p r 3 0 8 W h n pp rlt cop₂ cop₇ (by decide) pr hsig critical hr lo
    (hi.le.trans (Nat.mul_le_mul_right _ overlap))

set_option maxRecDepth 8192 in
private theorem cover_25 (n : ℕ) (large : 325808 < n) (cl : n % 25 = 0) : IsRepresentable n := by
  apply dyadic_class 5 0 465 n (by decide) (by decide) (by decide) (by decide)
  · exact square_seed_practical (p := 5) (a := 3) (b := 0) (by decide) (by decide) (by decide)
  · decide +kernel
  · exact ⟨-1, by norm_num⟩
  · change 0 = n % 25
    exact cl.symm
  · decide
  · omega

set_option maxRecDepth 8192 in
private theorem cover_121 (n : ℕ) (large : 325808 < n) (cl : n % 121 = 19) : IsRepresentable n := by
  apply dyadic_class 11 10 1995 n (by decide) (by decide) (by decide) (by decide)
  · exact square_seed_practical (p := 11) (a := 3) (b := 0) (by decide) (by decide) (by decide)
  · decide +kernel
  · exact ⟨25, by norm_num⟩
  · change 19 = n % 121
    exact cl.symm
  · decide
  · omega

set_option maxRecDepth 8192 in
private theorem cover_169 (n : ℕ) (large : 325808 < n) (cl : n % 169 = 75) : IsRepresentable n := by
  apply dyadic_class 13 9 2745 n (by decide) (by decide) (by decide) (by decide)
  · exact square_seed_practical (p := 13) (a := 3) (b := 0) (by decide) (by decide) (by decide)
  · decide +kernel
  · exact ⟨19, by norm_num⟩
  · change 75 = n % 169
    exact cl.symm
  · decide
  · omega

private theorem cover_9 (n : ℕ) (large : 33030144 ≤ n) (cl : n % 9 = 1) : IsRepresentable n := by
  have hr : 2 * (14 * 2 - 5) ≡ n [MOD 3 ^ 2] := by
    change 1 = n % 9
    exact cl.symm
  have hd : ∃ z : ℤ, 28 * (2 : ℤ) - 5 = 3 * z := ⟨17, by norm_num⟩
  obtain ⟨h, lo, hi⟩ := dyadic_range 33030144 n (by decide) large
  by_cases first : n ≤ 61281792 * 4 ^ h
  · refine scaled_window 3 2 9 0 512 13299 h n
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ hd hr ?_ ?_
    · exact square_seed_practical (p := 3) (a := 9) (b := 0) (by decide) (by decide) (by decide)
    · rw [show 512 = 2 ^ 9 * 7 ^ 0 by decide,
        square_seed_sigma (by decide : Nat.Prime 3) (by decide) (by decide)]
      decide +kernel
    · exact lo
    · exact first
  by_cases second : n ≤ 96314400 * 4 ^ h
  · refine scaled_window 3 2 1 3 686 15600 h n
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ hd hr ?_ ?_
    · exact square_seed_practical (p := 3) (a := 1) (b := 3) (by decide) (by decide) (by decide)
    · rw [show 686 = 2 ^ 1 * 7 ^ 3 by decide,
        square_seed_sigma (by decide : Nat.Prime 3) (by decide) (by decide)]
      decide +kernel
    · change 59295096 * 4 ^ h ≤ n
      omega
    · exact second
  · refine scaled_window 3 2 4 2 784 22971 h n
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ hd hr ?_ ?_
    · exact square_seed_practical (p := 3) (a := 4) (b := 2) (by decide) (by decide) (by decide)
    · rw [show 784 = 2 ^ 4 * 7 ^ 2 by decide,
        square_seed_sigma (by decide : Nat.Prime 3) (by decide) (by decide)]
      decide +kernel
    · change 77446656 * 4 ^ h ≤ n
      omega
    · change n ≤ 162083376 * 4 ^ h
      omega

/-- The residue classes outside the four critical classes handled here. -/
def H1 : Prop :=
  ∀ n : ℕ, 325808 < n → n % 15 ≠ 6 → n % 15 ≠ 9 →
    n % 25 ≠ 0 → n % 121 ≠ 19 → n % 169 ≠ 75 → n % 9 ≠ 1 → IsRepresentable n

/-- The bounded part of the critical class modulo nine. -/
def H2 : Prop :=
  ∀ n : ℕ, 325808 < n → n < 33030144 → n % 9 = 1 →
    n % 25 ≠ 0 → n % 121 ≠ 19 → n % 169 ≠ 75 → IsRepresentable n

theorem main : H1 → H2 → OMA.R_oeis_a373611_R2.H3 := by
  intro rest bounded n large h6 h9
  by_cases c25 : n % 25 = 0
  · exact cover_25 n large c25
  by_cases c121 : n % 121 = 19
  · exact cover_121 n large c121
  by_cases c169 : n % 169 = 75
  · exact cover_169 n large c169
  by_cases c9 : n % 9 = 1
  · by_cases cap : n < 33030144
    · exact bounded n large cap c9 c25 c121 c169
    · exact cover_9 n (by omega) c9
  · exact rest n large h6 h9 c25 c121 c169 c9

end OMA.R_oeis_a373611_R2_H3_R1
