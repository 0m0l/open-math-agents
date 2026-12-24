import OMAReductions.R_arxiv_2410_19186_R1_H2_R1_H2_R1

/-!
For the two-pole branch of Cooper, Huber and Opoku's Conjecture 5.1,
put m = b+c = r+s+1. A counterexample must have a large power of five
dividing a short odd product. More precisely, for some 2 ≤ k ≤ m,
5^k divides (2m+1-2k)(k-2)!. The first two exceptional families obey
additional congruences on the exponents.

We use the two residue equations together. In Gaussian coordinates the
numerator is, up to constants, (1+tX)^b (1-tX)^c where t=(2-i)/(2+i).
At the prime 2-i its j-th coefficient has valuation at least j. The dual
recurrence below controls all losses from clearing denominators.

The short tests in H1, H2 and H3 are necessary at every precision L+1.
One can use n = L + floor(log_5(2m)) whenever 2n ≤ m. Only the first
L+1 coefficients and a recurrence through n are then needed. The
alternative bound on k permits still shorter tests, for example n=L=3
in the first two families for m < 5^18.
-/

namespace RFObstruction

open Polynomial Finset

section

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- Below the pole the moments are forced by a single value. -/
lemma moments_even {r : ℕ} {g : ℕ → R}
    (h : ∀ k : ℕ, k < r →
      (k - (r : R)) * g k + 4 * (k - (r : R) + 1) * g (k + 2) = 0)
    (j : ℕ) (hj : 2 * j ≤ r) :
    g (r - 2 * j) = (-1 : R) ^ j * (Nat.choose (2 * j) j : R) * g r := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hrec := h (r - 2 * (j+1)) (by omega)
    rw [show r - 2 * (j+1) + 2 = r - 2 * j by omega, ih (by omega),
      Nat.cast_sub hj] at hrec
    have hc : ((j : R) + 1) * (Nat.choose (2 * (j + 1)) (j + 1) : R) =
        2 * (2 * (j : R) + 1) * (Nat.choose (2 * j) j : R) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ j
    push_cast at hrec
    have hn : 2 * ((j : R) + 1) ≠ 0 := by
      exact_mod_cast (show 2 * (j+1) ≠ 0 by omega)
    apply mul_left_cancel₀ hn
    rw [pow_succ]
    linear_combination -hrec + 2 * (-1 : R) ^ j * g r * hc

lemma moments_odd {r : ℕ} {g : ℕ → R}
    (h : ∀ k : ℕ, k < r →
      (k - (r : R)) * g k + 4 * (k - (r : R) + 1) * g (k + 2) = 0)
    (j : ℕ) (hj : 2 * j + 1 ≤ r) :
    g (r - (2 * j + 1)) = 0 := by
  induction j with
  | zero =>
    have hrec := h (r - 1) (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hrec
    change g (r - 1) = 0
    linear_combination -hrec
  | succ j ih =>
    have hrec := h (r - (2 * (j+1) + 1)) (by omega)
    rw [show r - (2 * (j+1) + 1) + 2 = r - (2 * j + 1) by omega,
      ih (by omega), Nat.cast_sub hj, sub_right_comm, sub_self, zero_sub,
      mul_zero, add_zero] at hrec
    exact (mul_eq_zero.mp hrec).resolve_left (neg_ne_zero.mpr
      (Nat.cast_ne_zero.mpr (by omega)))

end

section

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- Reindex the residue by the two exponents from the binomial expansions. -/
lemma lower_half {r b c : ℕ} {g : ℕ → R}
    (h : ∀ k : ℕ, k < r →
      (k - (r : R)) * g k + 4 * (k - (r : R) + 1) * g (k + 2) = 0)
    (hz : (∑ j ∈ range (r / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (r - 2 * j + 1),
          (Nat.choose b (r - 2 * j - k) : ℤ) *
            (Nat.choose c k : ℤ) * (-4 : ℤ) ^ k) = 0) :
    (∑ a ∈ range (b + 1), ∑ k ∈ range (c + 1),
      if a + k ≤ r then (b.choose a : R) * (c.choose k : R) * (-4 : R) ^ k *
        g (a + k) else 0) = 0 := by
  have hs := congrArg (fun x : ℤ => (x : R) * g r) hz
  push_cast at hs
  rw [zero_mul] at hs
  simp_rw [mul_sum, sum_mul] at hs
  refine Eq.trans (b := _) ?_ hs
  symm
  rw [sum_sigma' (σ := fun _ => ℕ), sum_sigma' (σ := fun _ => ℕ)]
  refine sum_bij_ne_zero
    (fun p _ _ => ⟨r - 2 * p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j,k⟩ hj hn
    simp only [mem_sigma, mem_range] at hj ⊢
    constructor
    · by_contra! h'
      simp [Nat.choose_eq_zero_of_lt h'] at hn
    · by_contra! h'
      simp [Nat.choose_eq_zero_of_lt h'] at hn
  · rintro ⟨j,k⟩ hj _ ⟨l,t⟩ hl _ he
    simp only [mem_sigma, mem_range] at hj hl
    have e₁ := congrArg Sigma.fst he
    have e₂ := congrArg (fun x : (Σ _ : ℕ, ℕ) => x.2) he
    dsimp only at e₁ e₂
    have : j = l := by omega
    subst l t
    rfl
  · rintro ⟨a,k⟩ ha hn
    simp only [mem_sigma, mem_range] at ha
    dsimp only at hn
    split at hn
    next hle =>
      let j := (r - (a+k)) / 2
      have hj : 2*j + (a+k) = r := by
        by_contra h'
        have hodd := moments_odd h j (by omega)
        rw [show r - (2*j+1) = a+k by omega] at hodd
        exact hn (by rw [hodd, mul_zero])
      refine ⟨⟨j,k⟩, ?_, ?_, ?_⟩
      · simp only [mem_sigma, mem_range]
        omega
      · dsimp only
        rw [show r - 2*j - k = a by omega]
        rw [show a+k = r-2*j by omega, moments_even h j (by omega)] at hn
        intro he
        apply hn
        linear_combination he
      · dsimp only
        rw [show r - 2*j - k = a by omega]
    next => contradiction
  · rintro ⟨j,k⟩ hj _
    simp only [mem_sigma, mem_range] at hj
    dsimp only
    rw [if_pos (by omega), show r - 2*j - k + k = r - 2*j by omega,
      moments_even h j (by omega)]
    ring

end

section

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- At the other pole reverse the direction and exchange the factors. -/
lemma residue_pair {r s b c m : ℕ} (hm : m = r + s + 1) (hbc : b + c = m)
    {g : ℕ → R}
    (h : ∀ k : ℕ, k + 2 ≤ m →
      (k - (r : R)) * g k + 4 * (k - (r : R) + 1) * g (k + 2) = 0)
    (hz : (∑ j ∈ range (r / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (r - 2 * j + 1),
          (Nat.choose b (r - 2 * j - k) : ℤ) *
            (Nat.choose c k : ℤ) * (-4 : ℤ) ^ k) = 0)
    (hw : (∑ j ∈ range (s / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (s - 2 * j + 1),
          (Nat.choose c (s - 2 * j - k) : ℤ) *
            (Nat.choose b k : ℤ) * (-4 : ℤ) ^ k) = 0) :
    (∑ a ∈ range (b+1), ∑ k ∈ range (c+1),
      (b.choose a : R) * (c.choose k : R) * (-4 : R)^k * g (a+k)) = 0 := by
  let f (k : ℕ) := (-4 : R)^(m-k) * g (m-k)
  have hf : ∀ k : ℕ, k < s →
      (k - (s : R)) * f k + 4 * (k - (s : R) + 1) * f (k + 2) = 0 := by
    intro k hk
    let n := m - (k + 2)
    have he : m - k = n + 2 := by omega
    have hn : (n : R) + k + 1 = (r : R) + s := by
      exact_mod_cast (show n + k + 1 = r + s by omega)
    have hg := h n (by omega)
    change (_ : R) * ((-4)^ (m-k) * g (m-k)) + _ * ((-4)^n * g n) = 0
    rw [he, pow_add]
    linear_combination -4 * (-4 : R)^n * hg +
      4 * (-4 : R)^n * (g n + 4 * g (n+2)) * hn
  have h₁ := lower_half (g := g) (fun k hk => h k (by omega)) hz
  have h₂ := lower_half hf hw
  rw [sum_comm] at h₂
  rw [← sum_range_reflect _ (b+1)] at h₂
  apply mul_left_cancel₀ (pow_ne_zero b (show (-4 : R) ≠ 0 by norm_num))
  have hh := congrArg₂ (· + ·) (congrArg ((-4 : R)^b * ·) h₁) h₂
  rw [mul_zero, add_zero] at hh
  rw [mul_zero]
  refine Eq.trans ?_ hh
  simp only [mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_range_reflect (n := c+1) (f := fun k =>
    if k + (b+1-1-a) ≤ s then (c.choose k : R) *
      (b.choose (b+1-1-a) : R) * (-4 : R) ^ (b+1-1-a) * f (k+(b+1-1-a)) else 0)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_range] at ha hk
  simp only [Nat.add_sub_cancel, Nat.choose_symm (by omega : k ≤ c),
    Nat.choose_symm (by omega : a ≤ b)]
  by_cases hle : a+k ≤ r
  · rw [if_pos hle, if_neg (by omega), add_zero]
  · rw [if_neg hle, if_pos (by omega), mul_zero, zero_add]
    dsimp only [f]
    rw [show m - (c-k+(b-a)) = a+k by omega,
      pow_add (-4 : R) a k]
    have hp : (-4 : R) ^ (b-a) * (-4 : R)^a = (-4 : R)^b := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    linear_combination -(b.choose a : R) * (c.choose k : R) * (-4 : R)^k * g (a+k) * hp

end

section

variable {R : Type*} [CommRing R]

/-- Multiplying a test polynomial by either linear factor shifts the recurrence.
This is the product rule in homogeneous coordinates. -/
lemma rotated_moments {r s m : ℕ} (hm : m = r + s + 1)
    {F : R[X] →ₗ[R] R}
    (h : ∀ j : ℕ, j + 2 ≤ m →
      (2 * (j : R) + 1) * F (X^j) + 2 * ((r : R)-s) * F (X^(j+1)) +
      (2 * (m : R) - 3 - 2 * j) * F (X^(j+2)) = 0)
    (k l : ℕ) (hkl : k + l + 2 = m) :
    let T : R[X] := (1 - X)^k * (1 + X)^l
    F T + (4 * (r : R) - 2 - 4 * k) * F (X*T) + F (X^2*T) = 0 := by
  let U (p q j : ℕ) := F (X^j * ((1 - X)^p * (1 + X)^q))
  have first (p q j : ℕ) : U (p+1) q j = U p q j - U p q (j+1) := by
    dsimp only [U]
    rw [← map_sub, pow_succ, pow_succ]
    congr 1
    ring
  have second (p q j : ℕ) : U p (q+1) j = U p q j + U p q (j+1) := by
    dsimp only [U]
    rw [← map_add, pow_succ, pow_succ]
    congr 1
    ring
  have shifted (p q j : ℕ) (hp : p+q+j+2 ≤ m) :
      (2 * (j : R) + 1) * U p q j +
      2 * ((r : R) - s + q - p) * U p q (j+1) +
      (2 * (m : R) - 3 - 2 * (j+p+q : R)) * U p q (j+2) = 0 := by
    induction p generalizing j with
    | zero =>
      induction q generalizing j with
      | zero => simpa [U] using h j (by omega)
      | succ q ih =>
        simp only [second, Nat.cast_succ]
        have e₀ := ih j (by omega)
        have e₁ := ih (j+1) (by omega)
        rw [Nat.cast_add, Nat.cast_one] at e₁
        linear_combination e₀ + e₁
    | succ p ih =>
      simp only [first, Nat.cast_succ]
      have e₀ := ih j (by omega)
      have e₁ := ih (j+1) (by omega)
      rw [Nat.cast_add, Nat.cast_one] at e₁
      linear_combination e₀ - e₁
  have he : (k : R) + l + 2 = (m : R) := by simp [← hkl]
  have he' : (m : R) = (r : R) + s + 1 := by simp [hm]
  have eq := shifted k l 0 (by omega)
  have hb : 2 * ((r : R) - s + l - k) = (4 * (r : R) - 2 - 4 * k) := by
    linear_combination 2 * he + 2 * he'
  have hc : 2 * (m : R) - 3 - 2 * (k+l : R) = 1 := by
    linear_combination -2 * he
  simp only [Nat.cast_zero, zero_add, mul_zero, one_mul, hb, hc] at eq
  simpa [U] using eq

end

section

variable {R : Type*} [CommRing R]

lemma apply_C (F : R[X] →ₗ[R] R) (a : R) (P : R[X]) : F (C a * P) = a * F P := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- Rotation carries the three-term recurrence back to the two residue ladders. -/
lemma rotate {r s m : ℕ} (hm : m = r + s + 1)
    {F : R[X] →ₗ[R] R}
    (h : ∀ j : ℕ, j + 2 ≤ m →
      (2 * (j : R) + 1) * F (X^j) + 2 * ((r : R)-s) * F (X^(j+1)) +
      (2 * (m : R) - 3 - 2 * j) * F (X^(j+2)) = 0)
    {i : R} (hi : i^2 = -1) :
    let U : R[X] := C 2 * (1 + X)
    let V : R[X] := C i * (1 - X)
    let g (k : ℕ) := F (U^(m-k) * V^k)
    ∀ k : ℕ, k + 2 ≤ m →
      (k - (r : R)) * g k + 4 * (k - (r : R) + 1) * g (k + 2) = 0 := by
  intro U V g k hk
  let l := m - (k+2)
  let T : R[X] := (1 - X)^k * (1 + X)^l
  let z := (2 : R)^l * i^k
  have h₀ : U^l * V^k = C z * T := by
    dsimp only [U, V, z, T]
    rw [map_mul, map_pow, map_pow, mul_pow, mul_pow]
    ring
  have hk₀ : U^(m-k) * V^k = C (4*z) * (T + 2 * X*T + X^2*T) := by
    rw [show m-k = l+2 by omega, pow_add, mul_right_comm, h₀, map_mul C (4:R) z, C_ofNat]
    dsimp only [U]
    rw [C_ofNat]
    ring
  have hk₁ : U^l * V^(k+2) = C (-z) * (T - 2 * X*T + X^2*T) := by
    rw [pow_add, ← mul_assoc, h₀, map_neg]
    dsimp only [V]
    rw [mul_pow, ← map_pow, hi, map_neg, map_one]
    ring
  have hlin : F (2 * X * T) = 2 * F (X*T) := by
    rw [mul_assoc, ← apply_C, C_ofNat]
  have hu := rotated_moments hm h k l (by omega)
  change F T + (4 * (r : R) - 2 - 4 * k) * F (X*T) + F (X^2*T) = 0 at hu
  dsimp only [g]
  rw [hk₀, show m - (k+2) = l from rfl, hk₁, apply_C, apply_C,
    map_add, map_add, map_add, map_sub, hlin]
  linear_combination -4 * z * hu

end

section

variable {R : Type*} [CommRing R]

lemma expand_moments (b c m : ℕ) (hbc : b+c=m)
    (F : R[X] →ₗ[R] R) (U V : R[X]) :
    F ((U + V)^b * (U + C (-4) * V)^c) =
      ∑ a ∈ range (b+1), ∑ k ∈ range (c+1),
        (b.choose a : R) * (c.choose k : R) * (-4 : R)^k *
          F (U^(m-(a+k)) * V^(a+k)) := by
  rw [add_comm U V, add_comm U (C (-4)*V), add_pow, add_pow]
  rw [sum_mul]
  simp only [mul_sum, map_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun k hk => ?_
  simp only [mem_range] at ha hk
  rw [← apply_C, show m - (a+k) = (b-a) + (c-k) by omega,
    pow_add U, pow_add V, mul_pow]
  congr 1
  simp only [map_mul, map_pow, map_natCast]
  ring

/-- A simultaneous zero kills a rotated polynomial. -/
lemma at_rotated_zero [IsDomain R] [CharZero R]
    {r s b c m : ℕ} (hm : m = r + s + 1) (hbc : b + c = m)
    (hz : (∑ j ∈ range (r / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (r - 2 * j + 1),
          (Nat.choose b (r - 2 * j - k) : ℤ) *
            (Nat.choose c k : ℤ) * (-4 : ℤ) ^ k) = 0)
    (hw : (∑ j ∈ range (s / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (s - 2 * j + 1),
          (Nat.choose c (s - 2 * j - k) : ℤ) *
            (Nat.choose b k : ℤ) * (-4 : ℤ) ^ k) = 0)
    (F : R[X] →ₗ[R] R)
    (h : ∀ j : ℕ, j + 2 ≤ m →
      (2 * (j : R) + 1) * F (X^j) + 2 * ((r : R)-s) * F (X^(j+1)) +
      (2 * (m : R) - 3 - 2 * j) * F (X^(j+2)) = 0)
    {i : R} (hi : i^2 = -1) :
    F ((C (2+i) + C (2-i)*X)^b * (C (2-4*i) + C ((2-i)*(2*i))*X)^c) = 0 := by
  let U : R[X] := C 2 * (1+X)
  let V : R[X] := C i * (1-X)
  have he : C (2+i) + C (2-i)*X = U+V := by
    dsimp only [U,V]
    rw [map_add, map_sub]
    ring
  have he' : C (2-4*i) + C ((2-i)*(2*i))*X = U+C (-4)*V := by
    have e : (2-i)*(2*i) = 2+4*i := by linear_combination -2 * hi
    dsimp only [U,V]
    rw [e, map_add, map_sub, map_mul C (4 : R) i, map_neg]
    simp only [C_ofNat]
    ring
  rw [he, he', expand_moments b c m hbc]
  exact residue_pair hm hbc (rotate hm h hi) hz hw

end

section

variable {R : Type*} [CommRing R]

lemma divisible_family {m : ℕ} {G : R[X] →ₗ[R] R} {d w : R}
    (hd : ∀ j ≤ m, d ∣ w^j * G (X^j))
    (u v t : R) (b c j : ℕ) (hj : b+c+j ≤ m) :
    d ∣ G ((C u + C w*X)^b * (C v + C (w*t)*X)^c * (C w * X)^j) := by
  induction b generalizing j with
  | zero =>
    induction c generalizing j with
    | zero =>
      rw [pow_zero, pow_zero, one_mul, one_mul, mul_pow, ← map_pow, apply_C]
      exact hd _ (by omega)
    | succ c ih =>
      let P := (C v + C (w*t)*X)^c
      let Y := C w * X
      rw [pow_succ]
      have he : (C u + C w * X)^0 * (P * (C v + C (w*t)*X)) * Y^j =
          C v * (1 * P * Y^j) + C t * (1 * P * Y^(j+1)) := by
        unfold Y
        rw [pow_succ, map_mul]
        ring
      rw [he, map_add, apply_C, apply_C]
      exact dvd_add (dvd_mul_of_dvd_right (ih j (by omega)) v)
        (dvd_mul_of_dvd_right (ih (j+1) (by omega)) t)
  | succ b ih =>
    let P := (C u + C w*X)^b
    let Q := (C v + C (w*t)*X)^c
    let Y := C w * X
    rw [pow_succ]
    have he : P * (C u + Y) * Q * Y^j =
        C u * (P * Q * Y^j) + P * Q * Y^(j+1) := by
      rw [pow_succ]
      ring
    rw [he, map_add, apply_C]
    exact dvd_add (dvd_mul_of_dvd_right (ih j (by omega)) u) (ih (j+1) (by omega))

end

section

variable {R : Type*} [CommRing R]

/-- Extend a finite solution of the three-term recurrence. Clear each new
denominator only from the moments preceding it. -/
lemma extend_moments {a : ℕ → R} {m n : ℕ} (_hn : 1 ≤ n)
    {d : R} (ha : ∀ j : ℕ, j + 2 ≤ n →
      (2 * (j : R) + 1) * a j + 2 * d * a (j+1) +
      (2 * (m : R) - 3 - 2*j) * a (j+2) = 0)
    (l : ℕ) (hl : n ≤ l) (hlm : l ≤ m) :
    ∃ v : ℕ → R,
      (∀ j : ℕ, j ≤ n → v j = ((∏ i ∈ Ico (n+1) (l+1), (2*m+1-2*i : ℕ) : ℕ) : R) * a j) ∧
      (∀ j : ℕ, n ≤ j → j ≤ l → ((∏ i ∈ Ico (j+1) (l+1), (2*m+1-2*i : ℕ) : ℕ) : R) ∣ v j) ∧
      (∀ j : ℕ, j + 2 ≤ l →
      (2 * (j : R) + 1) * v j + 2 * d * v (j+1) +
      (2 * (m : R) - 3 - 2*j) * v (j+2) = 0) := by
  induction l, hl using Nat.le_induction with
  | base =>
    refine ⟨a, ?_, ?_, ha⟩
    · simp
    · intro j h₁ h₂
      rw [show j=n by omega]
      simp
  | succ l hl ih =>
    obtain ⟨u, hu, hv, hw⟩ := ih (by omega)
    let z := (2*m+1-2*(l+1) : ℕ)
    let y := -((2 * ((l-1 : ℕ) : R) + 1) * u (l-1) + 2 * d * u l)
    let v (j : ℕ) := if j ≤ l then (z : R) * u j else y
    have hp (j : ℕ) (hj : j ≤ l) :
        (∏ i ∈ Ico (j+1) (l+1+1), (2*m+1-2*i : ℕ)) = (∏ i ∈ Ico (j+1) (l+1), (2*m+1-2*i : ℕ)) * z :=
      prod_Ico_succ_top (Nat.succ_le_succ hj) _
    have hv' (j : ℕ) (hj : j ≤ l) : v j = (z : R) * u j := if_pos hj
    refine ⟨v, ?_, ?_, ?_⟩
    · intro j hj
      rw [hv' j (by omega), hu j hj, hp n hl, Nat.cast_mul]
      ring
    · intro j hj h'
      by_cases hjl : j ≤ l
      · rw [hv' j hjl, hp j hjl, Nat.cast_mul, mul_comm _ (z : R)]
        exact mul_dvd_mul_left _ (hv j hj hjl)
      · rw [show j=l+1 by omega]
        simp
    · intro j hj
      by_cases hjl : j+2 ≤ l
      · rw [hv' j (by omega), hv' (j+1) (by omega), hv' (j+2) hjl]
        linear_combination (z : R) * hw j hjl
      · have hz : (z : R) = 2 * (m : R) - 3 - 2*j := by
          dsimp only [z]
          rw [show l+1 = j+2 by omega, Nat.cast_sub (by omega : 2*(j+2) ≤ 2*m+1)]
          push_cast
          ring
        have hvy : v (j+2) = -((2*(j : R)+1)*u j + 2*d*u (j+1)) := by
          dsimp only [v,y]
          rw [if_neg hjl, show l-1 = j by omega, show l = j+1 by omega]
        rw [hvy, hv' j (by omega), hv' (j+1) (by omega), hz]
        ring

end

section

variable {R : Type*} [CommRing R]

lemma high_contributes {w : R} (hw : w ∣ (5:R)) {p q n j L : ℕ}
    (hpq : p*q = n) (hn : n ≠ 0) (hl : ¬ 5^(j-L) ∣ p)
    {y : R} (hy : (q:R) ∣ y) :
    w ^ (padicValNat 5 n + (L+1)) ∣ w^j * y := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  subst n
  obtain ⟨hp, hq⟩ := mul_ne_zero_iff.mp hn
  have hj : padicValNat 5 p < j-L := lt_of_not_ge (mt (padicValNat_dvd_iff_le hp).mpr hl)
  rw [padicValNat.mul hp hq]
  refine dvd_trans (pow_dvd_pow w (show _ ≤ j + padicValNat 5 q by omega)) ?_
  rw [pow_add]
  apply mul_dvd_mul_left
  refine dvd_trans (pow_dvd_pow_of_dvd hw _) (dvd_trans ?_ hy)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (Nat.cast_dvd_cast (α := R) (pow_padicValNat_dvd (p := 5) (n := q)))

lemma recover_prefix [IsDomain R] [CharZero R]
    {w v : R} (hwv : w * v = (5:R))
    {L : ℕ} (hL : 0 < L) (ρ : R →+* ZMod (5^L))
    (hw : (ρ w)^L = 0) (hv : IsUnit (ρ v))
    {z : R} {n : ℕ} (hn : n ≠ 0)
    (h : w ^ (padicValNat 5 n + L) ∣ (n:R) * z) : ρ z = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let l := padicValNat 5 n
  obtain ⟨t, ht⟩ := pow_padicValNat_dvd (p := 5) (n := n)
  have ht' : IsUnit (t : ZMod (5^L)) := by
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_five hL]
    intro hd
    apply pow_succ_padicValNat_not_dvd (p := 5) hn
    rw [pow_succ]
    exact (mul_dvd_mul_left _ hd).trans (dvd_of_eq ht.symm)
  have hw₀ : w ≠ 0 := by
    intro h'
    rw [h', zero_mul] at hwv
    exact (by norm_num : (5:R) ≠ 0) hwv.symm
  have he : (n:R) = w^l * (v^l * t) := by
    calc (n:R) = ((5^l*t : ℕ) : R) := congrArg Nat.cast ht
         _ = _ := by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← hwv, mul_pow, mul_assoc]
  rw [he, pow_add, mul_assoc, mul_dvd_mul_iff_left (pow_ne_zero _ hw₀)] at h
  obtain ⟨x,hx⟩ := h
  have hρ := congrArg ρ hx
  rw [map_mul, map_mul, map_pow, map_natCast, map_mul, map_pow, hw, zero_mul] at hρ
  exact ((hv.pow l).mul ht').mul_right_eq_zero.mp hρ

end

section

variable {R : Type*} [CommRing R]

lemma positive_product {l m n : ℕ} (hl : l ≤ m) :
    0 < (∏ i ∈ Ico (n+1) (l+1), (2*m+1-2*i : ℕ)) := by
  apply prod_pos
  intro i hi
  rw [mem_Ico] at hi
  omega

lemma make_prefix {L n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {a : ℕ → R} {r s : ℕ}
    (ha : ∀ j : ℕ, j + 2 ≤ n →
      (2 * (j : R) + 1) * a j + 2 * ((r : R)-s) * a (j+1) +
      (2 * (m : R) - 3 - 2*j) * a (j+2) = 0)
    (hfail : ∀ j : ℕ, n < j → j ≤ m → ¬ 5^(j-L) ∣ (∏ i ∈ Ico (n+1) (j+1), (2*m+1-2*i : ℕ)))
    {w : R} (hw : w ∣ (5:R)) :
    let N : ℕ := (∏ i ∈ Ico (n+1) (m+1), (2*m+1-2*i : ℕ))
    ∃ F : R[X] →ₗ[R] R, (∀ j ≤ n, F (X^j) = (N:R) * a j) ∧
      (∀ j : ℕ, n < j → j ≤ m →
       w ^ (padicValNat 5 N + (L+1)) ∣ w^j * F (X^j)) ∧
      (∀ j : ℕ, j+2 ≤ m →
      (2 * (j : R) + 1) * F (X^j) + 2 * ((r : R)-s) * F (X^(j+1)) +
      (2 * (m : R) - 3 - 2 * j) * F (X^(j+2)) = 0) := by
  intro N
  have hN : N ≠ 0 := (positive_product le_rfl).ne'
  obtain ⟨v,hv₀,hv₁,hv₂⟩ := extend_moments (m:=m) hn ha m hnm le_rfl
  let F := Polynomial.lsum (R:=R) (A:=R) (M:=R) fun j => LinearMap.mulLeft R (v j)
  have hF (j : ℕ) : F (X^j) = v j := by
    rw [X_pow_eq_monomial]
    change ((monomial j) (1:R)).sum (fun k z => v k * z) = _
    rw [sum_monomial_index _ _ (by simp), mul_one]
  refine ⟨F, ?_, ?_, ?_⟩
  · exact fun j hj => (hF j).trans (hv₀ j hj)
  · intro j hj hjm
    rw [hF]
    exact high_contributes hw (prod_Ico_consecutive (fun i => (2*m+1-2*i : ℕ))
      (by omega : n+1 ≤ j+1) (by omega : j+1 ≤ m+1)) hN (hfail j hj hjm)
        (hv₁ j (by omega) hjm)
  · intro j hj
    rw [hF, hF, hF]
    exact hv₂ j hj

lemma finite_projection {b c m n N : ℕ} {F : R[X] →ₗ[R] R} {d w u v t : R}
    (hbc : b+c=m) (a : ℕ → R)
    (h₀ : ∀ j ≤ n, F (X^j) = (N:R) * a j)
    (hd : ∀ j : ℕ, n < j → j ≤ m → d ∣ w^j * F (X^j))
    (hz : F ((C u + C w*X)^b * (C v + C (w*t)*X)^c) = 0) :
    d ∣ (N:R) * ∑ j ∈ range (n+1), a j *
      ((C u + C w*X)^b * (C v + C (w*t)*X)^c).coeff j := by
  let T : R[X] →ₗ[R] R := ∑ j ∈ range (n+1), a j • lcoeff R j
  let G := F - (N:R) • T
  have hT (j : ℕ) : T (X^j) = if j ≤ n then a j else 0 := by
    simp [T, LinearMap.sum_apply, coeff_X_pow, mul_ite, sum_ite_eq']
  have hd' (j : ℕ) (hj : j ≤ m) : d ∣ w^j * G (X^j) := by
    by_cases h : j ≤ n
    · simp [G, hT, h, h₀ j h]
    · simpa [G, hT, h] using hd j (by omega) hj
  have hh := divisible_family hd' u v t b c 0 (by omega)
  simpa only [pow_zero, mul_one, G, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hz, zero_sub, dvd_neg, T, LinearMap.sum_apply, lcoeff_apply] using hh

end

section

variable {R S : Type*} [CommRing R] [CommRing S]

lemma rescale_split {i t : S} (hi : i^2 = -1) (ht : (2+i)*t = 2-i)
    (b c : ℕ) :
    (C (2+i) + C (2-i)*X)^b * (C (2-4*i) + C ((2-i)*(2*i))*X)^c =
      C ((2+i)^b * (2-4*i)^c) *
        (((1+X)^b * (1-X)^c : S[X]).comp (C t*X)) := by
  have h₁ : C (2+i) + C (2-i)*X = C (2+i)*(1+C t*X) := by
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul, ht]
  have h₂ : C (2-4*i) + C ((2-i)*(2*i))*X = C (2-4*i)*(1-C t*X) := by
    have e : (2-4*i)*t = -((2-i)*(2*i)) := by
      linear_combination 2*t*hi - 2*i*ht
    rw [mul_sub, mul_one, ← mul_assoc (C (2-4*i)), ← map_mul, e, map_neg, neg_mul, sub_neg_eq_add]
  rw [h₁, h₂, mul_pow, mul_pow, mul_comp, pow_comp, pow_comp, add_comp, sub_comp,
    X_comp, one_comp, map_mul, map_pow, map_pow]
  ring

lemma normalized_prefix (ρ : R →+* S) {i : R} (hi : i^2 = -1)
    {t : S} (ht : (2+ρ i)*t = 2-ρ i)
    (hu : IsUnit (2+ρ i)) (hv : IsUnit (2-4*ρ i))
    {b c n L : ℕ} (hL : L ≤ n+1) (htL : t^L = 0)
    (a : ℕ → ℤ)
    (h : ρ (∑ j ∈ range (n+1), (a j : R) *
      ((C (2+i) + C (2-i)*X)^b * (C (2-4*i) + C ((2-i)*(2*i))*X)^c).coeff j) = 0) :
    (∑ j ∈ range L, (a j : S) * (((1+X)^b * (1-X)^c : S[X]).coeff j * t^j)) = 0 := by
  have hi' : (ρ i)^2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
  apply ((hu.pow b).mul (hv.pow c)).mul_right_eq_zero.mp
  refine Eq.trans ?_ h
  rw [map_sum]
  have he : (∑ j ∈ range L, (a j : S) * (((1+X)^b * (1-X)^c : S[X]).coeff j * t^j)) =
      ∑ j ∈ range (n+1), (a j : S) * (((1+X)^b * (1-X)^c : S[X]).coeff j * t^j) := by
    apply sum_subset (range_mono hL)
    intro j _ hj
    rw [mem_range] at hj
    rw [pow_eq_zero_of_le (le_of_not_gt hj) htL, mul_zero, mul_zero]
  rw [he, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul ρ, map_intCast, ← coeff_map]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, map_X, map_C,
    map_mul ρ, map_sub ρ, map_add ρ, map_ofNat ρ]
  rw [rescale_split hi' ht, coeff_C_mul, comp_C_mul_X_coeff]
  ring

end

/-- For any precision, project to the initial terms. No division by a nonunit
in the residue ring is required. -/
lemma prefix_test
    {r s b c m : ℕ} (hm : m = r + s + 1) (hbc : b + c = m)
    (hz : (∑ j ∈ range (r / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (r - 2 * j + 1),
          (Nat.choose b (r - 2 * j - k) : ℤ) *
            (Nat.choose c k : ℤ) * (-4 : ℤ) ^ k) = 0)
    (hw : (∑ j ∈ range (s / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (s - 2 * j + 1),
          (Nat.choose c (s - 2 * j - k) : ℤ) *
            (Nat.choose b k : ℤ) * (-4 : ℤ) ^ k) = 0)
    {n L : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hL : L ≤ n)
    (hfail : ∀ j : ℕ, n < j → j ≤ m → ¬ 5^(j-L) ∣ (∏ i ∈ Ico (n+1) (j+1), (2*m+1-2*i : ℕ)))
    {y t : ZMod (5^(L+1))} (hy : y^2 = -1) (ht : (2+y)*t = 2-y)
    (hy₁ : IsUnit (2+y)) (hy₂ : IsUnit (2-4*y)) (htL : t^(L+1) = 0)
    (a : ℕ → ℤ)
    (ha : ∀ j : ℕ, j + 2 ≤ n →
      (2 * (j : ℤ) + 1) * a j + 2 * ((r : ℤ)-s) * a (j+1) +
      (2 * (m : ℤ) - 3 - 2*j) * a (j+2) = 0) :
    (∑ j ∈ range (L+1), (a j : ZMod (5^(L+1))) *
      (((1+X)^b * (1-X)^c : (ZMod (5^(L+1)))[X]).coeff j * t^j)) = 0 := by
  let i : GaussianInt := Zsqrtd.sqrtd
  have hi : i^2 = -1 := by
    rw [sq]
    exact (Zsqrtd.dmuld (d := -1)).trans (by norm_num)
  let ρ : GaussianInt →+* ZMod (5^(L+1)) :=
    Zsqrtd.lift ⟨y, by rw [← sq, hy]; norm_num⟩
  have hiρ : ρ i = y := by simp [ρ, i, Zsqrtd.lift_apply_apply]
  have hwv : (2-i) * (2+i) = 5 := by linear_combination -hi
  have hρ : ρ (2-i) ^ (L+1) = 0 := by
    rw [map_sub, hiρ, map_ofNat, ← ht, mul_pow, htL, mul_zero]
  have hρ' : IsUnit (ρ (2+i)) := by rw [map_add, hiρ, map_ofNat]; exact hy₁
  have ha' : ∀ j : ℕ, j + 2 ≤ n →
      (2 * (j : GaussianInt) + 1) * (a j : GaussianInt) +
        2 * ((r : GaussianInt)-s) * (a (j+1) : GaussianInt) +
        (2 * (m : GaussianInt) - 3 - 2*j) * (a (j+2) : GaussianInt) = 0 := by
    intro j hj
    exact_mod_cast ha j hj
  let N : ℕ := (∏ i ∈ Ico (n+1) (m+1), (2*m+1-2*i : ℕ))
  obtain ⟨F,hF₀,hF₁,hF₂⟩ := make_prefix hn hnm ha' hfail (show 2-i ∣ 5 from ⟨_,hwv.symm⟩)
  have hzero := at_rotated_zero hm hbc hz hw F hF₂ hi
  have hc := finite_projection hbc (fun j => (a j : GaussianInt)) hF₀ hF₁ hzero
  have hs := recover_prefix hwv (Nat.succ_pos L) ρ hρ hρ' (show N ≠ 0 from
    (positive_product le_rfl).ne') hc
  exact normalized_prefix ρ hi (by rw [hiρ]; exact ht) (by rw [hiρ]; exact hy₁)
    (by rw [hiρ]; exact hy₂) (Nat.succ_le_succ hL) htL a hs

lemma v5prod {α : Type*} {S : Finset α} {g : α → ℕ} (hg : ∀ i ∈ S, g i ≠ 0) :
    padicValNat 5 (∏ i ∈ S, g i) = ∑ i ∈ S, padicValNat 5 (g i) := by
  simp_rw [← Nat.factorization_def _ Nat.prime_five]
  exact Nat.factorization_prod_apply hg

lemma v5range (k : ℕ) :
    ∑ i ∈ Ico 1 (k+1), padicValNat 5 i = padicValNat 5 k.factorial := by
  rw [← prod_Ico_id_eq_factorial k, v5prod]
  intro i hi
  rw [mem_Ico] at hi
  omega

lemma v5distance {a b z t : ℕ} (h : a - b = 2*t) (ht : t ≠ 0)
    (ha : 5^z ∣ a) (hb : 5^z ∣ b) : z ≤ padicValNat 5 t := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hd := Nat.dvd_sub ha hb
  rw [h, padicValNat_dvd_iff_le (mul_ne_zero (by decide) ht),
    padicValNat.mul (by decide) ht, padicValNat.eq_zero_of_not_dvd
      (show ¬ 5 ∣ (2:ℕ) by decide), zero_add] at hd
  exact hd

/-- Away from a factor of maximal valuation the losses are bounded by
the valuations of the distances to it. The first factorial in the bound
is the cost on the left of the maximum, the second on the right. -/
lemma v5bound {m n j k : ℕ} (hjm : j ≤ m) (hnk : n < k) (hkj : k ≤ j)
    (hmax : ∀ i ∈ Ico (n+1) (j+1), padicValNat 5 (2*m+1-2*i) ≤
      padicValNat 5 (2*m+1-2*k)) :
    padicValNat 5 (∏ i ∈ Ico (n+1) (j+1), (2*m+1-2*i : ℕ)) ≤
      padicValNat 5 (k-n-1).factorial + padicValNat 5 (2*m+1-2*k) +
      padicValNat 5 (j-k).factorial := by
  let f (i : ℕ) := 2*m+1-2*i
  have hleft : (∑ i ∈ Ico (n+1) k, padicValNat 5 (f i)) ≤
      padicValNat 5 (k-n-1).factorial := by
    refine le_trans (b := ∑ i ∈ Ico (n+1) k, padicValNat 5 (k-i)) ?_ ?_
    · refine sum_le_sum fun i hi => ?_
      rw [mem_Ico] at hi
      exact v5distance (a := f i) (b := f k) (by dsimp [f]; omega) (by omega)
        pow_padicValNat_dvd ((pow_dvd_pow 5 (hmax i (mem_Ico.mpr (by omega)))).trans
          pow_padicValNat_dvd)
    · rw [sum_Ico_reflect (padicValNat 5) _ (n := k) (by omega),
        show k+1-k = 1 by omega, show k+1-(n+1) = k-n-1+1 by omega, v5range]
  have hright : (∑ i ∈ Ico (k+1) (j+1), padicValNat 5 (f i)) ≤
      padicValNat 5 (j-k).factorial := by
    refine le_trans (b := ∑ i ∈ Ico (k+1) (j+1), padicValNat 5 (i-k)) ?_ ?_
    · refine sum_le_sum fun i hi => ?_
      rw [mem_Ico] at hi
      exact v5distance (a := f k) (b := f i) (by dsimp [f]; omega) (by omega)
        ((pow_dvd_pow 5 (hmax i (mem_Ico.mpr (by omega)))).trans pow_padicValNat_dvd)
        pow_padicValNat_dvd
    · rw [← v5range, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range _ 1,
        show j+1-(k+1)=j-k+1-1 by omega]
      exact le_of_eq (sum_congr rfl (fun i _ => by rw [show k+1+i-k = 1+i by omega]))
  have hnz : ∀ i ∈ Ico (n+1) (j+1), f i ≠ 0 := by
    intro i hi
    simp only [mem_Ico] at hi
    dsimp [f]
    omega
  rw [v5prod hnz, ← sum_Ico_consecutive _ (show n+1 ≤ k+1 by omega)
    (show k+1 ≤ j+1 by omega), sum_Ico_succ_top hnk]
  exact Nat.add_le_add (Nat.add_le_add_right hleft _) hright

lemma isolate_jump {m n j L : ℕ} (hnj : n < j) (hjm : j ≤ m)
    (_hL : L ≤ n) (hd : 5^(j-L) ∣ (∏ i ∈ Ico (n+1) (j+1), (2*m+1-2*i : ℕ))) :
    ∃ k : ℕ, n < k ∧ k ≤ j ∧
      5^(k-L) ∣ (2*m+1-2*k) * (k-n-1).factorial := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image (Ico (n+1) (j+1))
    (fun i => padicValNat 5 (2*m+1-2*i)) (nonempty_Ico.mpr (by omega))
  rw [mem_Ico] at hk
  have he := v5bound hjm (by omega : n < k) (by omega) hmax
  have hv := (padicValNat_dvd_iff_le (p:=5) (positive_product hjm).ne').mp hd
  have hf := padicValNat_factorial_le (p:=5) (j-k)
  have ht : 2*m+1-2*k ≠ 0 := by omega
  have hu := (Nat.factorial_pos (k-n-1)).ne'
  refine ⟨k, by omega, by omega, ?_⟩
  rw [padicValNat_dvd_iff_le (mul_ne_zero ht hu), padicValNat.mul ht hu]
  omega

/-- At a given precision it suffices to extend by the number of base-five
digits of twice the degree. -/
lemma no_late_jump {m n j L : ℕ} (hnj : n < j) (hjm : j ≤ m)
    (hL : L ≤ n) (hsize : 2*m < 5^(n+1-L)) :
    ¬ 5^(j-L) ∣ (∏ i ∈ Ico (n+1) (j+1), (2*m+1-2*i : ℕ)) := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro hd
  obtain ⟨k,hk,hkj,he⟩ := isolate_jump hnj hjm hL hd
  have ht : 2*m+1-2*k ≠ 0 := by omega
  have hu := (Nat.factorial_pos (k-n-1)).ne'
  rw [padicValNat_dvd_iff_le (mul_ne_zero ht hu), padicValNat.mul ht hu] at he
  have hf := padicValNat_factorial_le (p:=5) (k-n-1)
  have hval : n+1-L ≤ padicValNat 5 (2*m+1-2*k) := by omega
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero ht) ((padicValNat_dvd_iff_le ht).mpr hval)
  omega

lemma short_test
    {r s b c m : ℕ} (hm : m = r + s + 1) (hbc : b + c = m)
    (hz : (∑ j ∈ range (r / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (r - 2 * j + 1),
          (Nat.choose b (r - 2 * j - k) : ℤ) *
            (Nat.choose c k : ℤ) * (-4 : ℤ) ^ k) = 0)
    (hw : (∑ j ∈ range (s / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (s - 2 * j + 1),
          (Nat.choose c (s - 2 * j - k) : ℤ) *
            (Nat.choose b k : ℤ) * (-4 : ℤ) ^ k) = 0)
    {n L : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hL : L ≤ n)
    (hsize : 2*m < 5^(n+1-L))
    {y t : ZMod (5^(L+1))} (hy : y^2 = -1) (ht : (2+y)*t = 2-y)
    (hy₁ : IsUnit (2+y)) (hy₂ : IsUnit (2-4*y)) (htL : t^(L+1) = 0)
    (a : ℕ → ℤ)
    (ha : ∀ j : ℕ, j + 2 ≤ n →
      (2 * (j : ℤ) + 1) * a j + 2 * ((r : ℤ)-s) * a (j+1) +
      (2 * (m : ℤ) - 3 - 2*j) * a (j+2) = 0) :
    (∑ j ∈ range (L+1), (a j : ZMod (5^(L+1))) *
      (((1+X)^b * (1-X)^c : (ZMod (5^(L+1)))[X]).coeff j * t^j)) = 0 := by
  exact prefix_test hm hbc hz hw hn hnm hL (fun _ h₁ h₂ => no_late_jump h₁ h₂ hL hsize)
    hy ht hy₁ hy₂ htL a ha

/-- The precision-one obstruction, with a freely chosen initial segment. -/
lemma head_test
    {r s b c m : ℕ} (hm : m = r + s + 1) (hbc : b + c = m)
    (hz : (∑ j ∈ range (r / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (r - 2 * j + 1),
          (Nat.choose b (r - 2 * j - k) : ℤ) *
            (Nat.choose c k : ℤ) * (-4 : ℤ) ^ k) = 0)
    (hw : (∑ j ∈ range (s / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (s - 2 * j + 1),
          (Nat.choose c (s - 2 * j - k) : ℤ) *
            (Nat.choose b k : ℤ) * (-4 : ℤ) ^ k) = 0)
    {n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (a : ℕ → ℤ) (ha₀ : (a 0 : ZMod 5) ≠ 0)
    (ha : ∀ j : ℕ, j + 2 ≤ n →
      (2 * (j : ℤ) + 1) * a j + 2 * ((r : ℤ)-s) * a (j+1) +
      (2 * (m : ℤ) - 3 - 2*j) * a (j+2) = 0) :
    ∃ k : ℕ, n < k ∧ k ≤ m ∧ 5^k ∣ (2*m+1-2*k) * (k-n-1).factorial := by
  by_contra! hnone
  have hfail (j : ℕ) (h₁ : n < j) (h₂ : j ≤ m) :
      ¬ 5^(j-0) ∣ (∏ i ∈ Ico (n+1) (j+1), (2*m+1-2*i : ℕ)) := by
    intro hd
    obtain ⟨k, hk, hkj, he⟩ := isolate_jump h₁ h₂ (Nat.zero_le n) hd
    exact hnone k hk (by omega) he
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hu : IsUnit (2+2 : ZMod 5) := isUnit_iff_ne_zero.mpr (by decide)
  have hv : IsUnit (2-4*2 : ZMod 5) := isUnit_iff_ne_zero.mpr (by decide)
  have h := prefix_test hm hbc hz hw hn hnm (Nat.zero_le n) hfail
    (y:=2) (t:=0) (by decide) (by decide) hu hv (by decide) a ha
  apply ha₀
  simpa [coeff_zero_eq_eval_zero] using h

lemma lift_phase {L : ℕ} {t : ZMod (5^(L+1))} (ht : 5*t^2+5 = 6*t) :
    ∃ y : ZMod (5^(L+1)), y^2 = -1 ∧ (2+y)*t = 2-y ∧
      IsUnit (2+y) ∧ IsUnit (2-4*y) ∧ t^(L+1) = 0 := by
  have hunit (n : ℕ) (hn : ¬5 ∣ n) : IsUnit (n : ZMod (5^(L+1))) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_five (Nat.succ_pos L)).mpr hn
  have h2 : IsUnit (2 : ZMod (5^(L+1))) := by simpa using hunit 2 (by decide)
  have h4 : IsUnit (4 : ZMod (5^(L+1))) := by simpa using hunit 4 (by decide)
  have h6 : IsUnit (6 : ZMod (5^(L+1))) := by simpa using hunit 6 (by decide)
  let y := (4:ZMod (5^(L+1)))⁻¹ * (3-5*t)
  have hy₀ : 4*y = 3-5*t := by
    dsimp only [y]
    rw [← mul_assoc, ZMod.mul_inv_of_unit _ h4, one_mul]
  have hy : y^2 = -1 := by
    apply (h4.pow 2).mul_left_cancel
    rw [← mul_pow, hy₀]
    linear_combination 5 * ht
  have hty : (2+y)*t = 2-y := by
    apply h4.mul_left_cancel
    linear_combination (t+1) * hy₀ - ht
  have hu : IsUnit (2+y) := by
    have h : (2+y)*(1+t) = 4 := by linear_combination hty
    exact isUnit_of_mul_isUnit_left (h.symm ▸ h4 : IsUnit ((2+y)*(1+t)))
  have hv : IsUnit (2-4*y) := by
    have he : 2-4*y = -(2*y)*(2+y) := by linear_combination 2 * hy
    have hy' : IsUnit y := IsUnit.of_mul_eq_one (-y) (by rw [mul_neg, ← sq, hy, neg_neg])
    rw [he]
    exact (h2.mul hy').neg.mul hu
  refine ⟨y,hy,hty,hu,hv,?_⟩
  apply (h6.pow (L+1)).mul_right_eq_zero.mp
  have h5 : (5 : ZMod (5^(L+1)))^(L+1) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (5^(L+1))
  rw [← mul_pow, ← ht, show 5*t^2+5 = 5*(t^2+1) by ring, mul_pow, h5, zero_mul]

/-- A necessary condition involving only short, integral recurrences. -/
lemma truncations
    {r s b c m : ℕ} (hm : m = r + s + 1) (hbc : b + c = m)
    (hz : (∑ j ∈ range (r / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (r - 2 * j + 1),
          (Nat.choose b (r - 2 * j - k) : ℤ) *
            (Nat.choose c k : ℤ) * (-4 : ℤ) ^ k) = 0)
    (hw : (∑ j ∈ range (s / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (s - 2 * j + 1),
          (Nat.choose c (s - 2 * j - k) : ℤ) *
            (Nat.choose b k : ℤ) * (-4 : ℤ) ^ k) = 0) :
    (∀ n L : ℕ, 1 ≤ n → 2*n ≤ m → L ≤ n →
        (2*m < 5^(n+1-L) ∨
          ∀ k : ℕ, n < k → k ≤ m →
            ¬ 5^(k-L) ∣ (2*m+1-2*k) * (k-n-1).factorial) →
        ∀ t : ZMod (5^(L+1)), 5*t^2+5 = 6*t →
        ∀ a : ℕ → ℤ, (∀ j : ℕ, j+2 ≤ n →
          (2*(j:ℤ)+1)*a j + 2*((r:ℤ)-s)*a (j+1) +
            (2*(m:ℤ)-3-2*j)*a (j+2) = 0) →
        (∑ j ∈ range (L+1), (a j : ZMod (5^(L+1))) *
          (((1+X)^b * (1-X)^c : (ZMod (5^(L+1)))[X]).coeff j * t^j)) = 0) := by
  intro n L hn hnm hL hsize t ht a ha
  obtain ⟨y, hy, ht', hu, hv, htL⟩ := lift_phase ht
  rcases hsize with hsize | hsize
  · exact short_test hm hbc hz hw hn (by omega) hL hsize hy ht' hu hv htL a ha
  · refine prefix_test hm hbc hz hw hn (by omega) hL ?_ hy ht' hu hv htL a ha
    intro j hj hjm hd
    obtain ⟨k,hk,hkj,he⟩ := isolate_jump hj hjm hL hd
    exact hsize k hk (by omega) he

lemma exceptional_index
    {r s b c m : ℕ} (hm : m = r + s + 1) (hbc : b + c = m)
    (hz : (∑ j ∈ range (r / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (r - 2 * j + 1),
          (Nat.choose b (r - 2 * j - k) : ℤ) *
            (Nat.choose c k : ℤ) * (-4 : ℤ) ^ k) = 0)
    (hw : (∑ j ∈ range (s / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (s - 2 * j + 1),
          (Nat.choose c (s - 2 * j - k) : ℤ) *
            (Nat.choose b k : ℤ) * (-4 : ℤ) ^ k) = 0)
    (hm4 : 4 ≤ m) :
    (m % 25 = 14 ∧ r % 5 = 4 ∧ s % 5 = 4) ∨
    (m % 125 = 65 ∧ ((r % 5 = 1 ∧ s % 5 = 3) ∨ (r % 5 = 3 ∧ s % 5 = 1))) ∨
    (∃ k : ℕ, 4 ≤ k ∧ k ≤ m ∧ 5^k ∣ (2*m+1-2*k) * (k-2).factorial) := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let d : ℤ := (r:ℤ)-s
  have later (n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) (a : ℕ → ℤ)
      (hu : (a 0 : ZMod 5) ≠ 0)
      (ha : ∀ j : ℕ, j+2 ≤ n →
        (2*(j:ℤ)+1)*a j + 2*d*a (j+1) + (2*(m:ℤ)-3-2*j)*a (j+2) = 0) :
      ∃ k : ℕ, n < k ∧ k ≤ m ∧ 5^k ∣ (2*m+1-2*k) * (k-2).factorial := by
    obtain ⟨k,hk,hkm,he⟩ := head_test hm hbc hz hw hn hnm a hu ha
    exact ⟨k,hk,hkm,he.trans (mul_dvd_mul_left _ (Nat.factorial_dvd_factorial (by omega)))⟩
  by_cases h₂ : m % 25 = 14 ∧ r % 5 = 4 ∧ s % 5 = 4
  · exact Or.inl h₂
  right
  have stage₂ : ∃ k : ℕ, 2 < k ∧ k ≤ m ∧ 5^k ∣ (2*m+1-2*k) * (k-2).factorial := by
    by_cases he : m % 25 = 14
    · let a (j : ℕ) := if j=0 then -2*d else if j=1 then 1 else 0
      refine later 2 (by decide) (by omega) a ?_ ?_
      · have hne : (r : ZMod 5) ≠ s := by rw [Ne, ZMod.natCast_eq_natCast_iff']; omega
        simpa [a,d] using mul_ne_zero (show (-2:ZMod 5) ≠ 0 by decide) (sub_ne_zero.mpr hne)
      · intro j hj
        rw [show j=0 by omega]
        norm_num [a]
    · obtain ⟨k,hk,hkm,hf⟩ := later 1 (by decide) (by omega) (fun _ => 1) (by norm_num)
        (fun j hj => by omega)
      refine ⟨k,?_,hkm,hf⟩
      by_contra! hh
      rw [show k=2 by omega] at hf
      norm_num at hf
      omega
  by_cases h₃ : m % 125 = 65
  · by_cases hu : (r % 5 = 1 ∧ s % 5 = 3) ∨ (r % 5 = 3 ∧ s % 5 = 1)
    · exact Or.inl ⟨h₃, hu⟩
    right
    let a (j : ℕ) := if j=0 then 4*d^2-3*(2*(m:ℤ)-3) else if j=1 then -2*d else
      if j=2 then 3 else 0
    refine later 3 (by decide) (by omega) a ?_ ?_
    · have hm₀ : (m:ZMod 5)=0 := (ZMod.natCast_eq_zero_iff m 5).mpr (by omega)
      have hd : (d:ZMod 5) = 0 ∨ (d:ZMod 5) = 1 ∨ (d:ZMod 5) = -1 := by
        have hd' : (d:ZMod 5) = (r:ZMod 5)-s := by simp [d]
        rw [hd', sub_eq_zero, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
        simp only [ZMod.natCast_eq_natCast_iff']
        have hr : (r:ZMod 5) = ↑(r%5) := by rw [ZMod.natCast_eq_natCast_iff']; omega
        have hs : (s:ZMod 5) = ↑(s%5) := by rw [ZMod.natCast_eq_natCast_iff']; omega
        rw [hr,hs]
        have hcases : (r%5,s%5) ∈ [(0,4),(2,2),(4,0)] := by simp; omega
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hcases
        rcases hcases with h|h|h <;> rw [h.1,h.2] <;> decide
      simp only [a, if_true, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hm₀]
      rcases hd with h|h|h <;> rw [h] <;> decide
    · intro j hj
      have hh : j=0 ∨ j=1 := by omega
      rcases hh with rfl|rfl <;> norm_num [a] <;> ring
  · right
    obtain ⟨k,hk,hkm,hf⟩ := stage₂
    refine ⟨k,?_,hkm,hf⟩
    by_contra! hh
    rw [show k=3 by omega] at hf
    norm_num at hf
    omega

lemma tail_bound_625 {m : ℕ} (hm : m%25 = 14 ∨ m%125 = 65)
    (hsmall : m < 5^18) (k : ℕ) (hk : 3 < k) (hkm : k ≤ m) :
    ¬ 5^(k-3) ∣ (2*m+1-2*k) * (k-3-1).factorial := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro hd
  have ht : 2*m+1-2*k ≠ 0 := by omega
  have hu := (Nat.factorial_pos (k-3-1)).ne'
  rw [padicValNat_dvd_iff_le (mul_ne_zero ht hu), padicValNat.mul ht hu] at hd
  have hb := sub_one_mul_padicValNat_factorial (p:=5) (k-3-1)
  have hk' : 27 ≤ k := by
    by_cases e : k=4
    · have hv : 1 ≤ padicValNat 5 (2*m+1-2*k) := by omega
      have h5 : 5 ∣ (2*m+1-2*k) := by simpa using (padicValNat_dvd_iff_le ht).mpr hv
      omega
    · have hv : 2 ≤ padicValNat 5 (2*m+1-2*k) := by omega
      have h25 : 25 ∣ (2*m+1-2*k) := (padicValNat_dvd_iff_le ht).mpr hv
      omega
  have hv : 19 ≤ padicValNat 5 (2*m+1-2*k) := by omega
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero ht) ((padicValNat_dvd_iff_le ht).mpr hv)
  norm_num at hle hsmall
  omega

/-- The first four terms give two concrete congruences. -/
lemma mod625 {m b c r s : ℕ} (hm : m%25 = 14 ∨ m%125 = 65)
    (hshort : (∀ n L : ℕ, 1 ≤ n → 2*n ≤ m → L ≤ n →
        (2*m < 5^(n+1-L) ∨
          ∀ k : ℕ, n < k → k ≤ m →
            ¬ 5^(k-L) ∣ (2*m+1-2*k) * (k-n-1).factorial) →
        ∀ t : ZMod (5^(L+1)), 5*t^2+5 = 6*t →
        ∀ a : ℕ → ℤ, (∀ j : ℕ, j+2 ≤ n →
          (2*(j:ℤ)+1)*a j + 2*((r:ℤ)-s)*a (j+1) +
            (2*(m:ℤ)-3-2*j)*a (j+2) = 0) →
        (∑ j ∈ range (L+1), (a j : ZMod (5^(L+1))) *
          (((1+X)^b * (1-X)^c : (ZMod (5^(L+1)))[X]).coeff j * t^j)) = 0)) :
    (m < 5^18 →
      let d : ZMod 625 := (r : ZMod 625) - s
      let f : (ZMod 625)[X] := (1+X)^b * (1-X)^c
      4*d^2 - 3*(2*(m:ZMod 625)-3) - 460*d*f.coeff 1 + 575*f.coeff 2 = 0 ∧
      (2*(m:ZMod 625)-5)*(2*d-230*f.coeff 1) + 375*f.coeff 3 = 0) := by
  intro hs d f
  have hphase : 5*(230:ZMod 625)^2+5 = 6*230 := by decide
  have h := hshort 3 3 (by decide) (by omega) le_rfl
    (Or.inr (tail_bound_625 hm hs)) 230 hphase
  let D : ℤ := (r:ℤ)-s
  let M : ℤ := m
  let a : ℕ → ℤ := fun j => if j=0 then 4*D^2-3*(2*M-3) else if j=1 then -2*D
      else if j=2 then 3 else 0
  let u : ℕ → ℤ := fun j => if j=0 then 2*D*(2*M-5) else if j=1 then -(2*M-5)
      else if j=3 then 3 else 0
  have ha := h a (by
    intro j hj
    have h₀ : j=0 ∨ j=1 := by omega
    rcases h₀ with rfl|rfl <;> norm_num [a,D,M] <;> ring)
  have hu := h u (by
    intro j hj
    have h₀ : j=0 ∨ j=1 := by omega
    rcases h₀ with rfl|rfl <;> norm_num [u,D,M] <;> ring)
  have hf : f.coeff 0 = 1 := by simp [f, coeff_zero_eq_eval_zero]
  have hd : (D : ZMod 625) = d := by simp [d,D]
  change (∑ j ∈ range 4, (a j : ZMod 625) * (f.coeff j * 230^j)) = 0 at ha
  change (∑ j ∈ range 4, (u j : ZMod 625) * (f.coeff j * 230^j)) = 0 at hu
  have he₂ : (3:ZMod 625)*230^2 = 575 := by decide
  have he₃ : (3:ZMod 625)*230^3 = 375 := by decide
  simp only [sum_range_succ, sum_range_zero, hf] at ha hu
  norm_num only [a, u, M, Nat.reduceEqDiff, if_true, if_false, Nat.reduceAdd,
    Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_neg, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_zero, hd] at ha hu
  constructor
  · linear_combination ha - f.coeff 2 * he₂
  · linear_combination hu - f.coeff 3 * he₃

lemma high_multiplicity {m n k : ℕ} (hnk : n < k) (hkm : k ≤ m)
    (hd : 5^k ∣ (2*m+1-2*k) * (k-n-1).factorial) :
    5^((3*k+n+4)/4) ∣ (2*m+1-2*k) := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have ht : 2*m+1-2*k ≠ 0 := by omega
  have hu := (Nat.factorial_pos (k-n-1)).ne'
  rw [padicValNat_dvd_iff_le (mul_ne_zero ht hu), padicValNat.mul ht hu] at hd
  rw [padicValNat_dvd_iff_le ht]
  have hb := sub_one_mul_padicValNat_factorial (p:=5) (k-n-1)
  omega


lemma high_index {m k : ℕ} (hk : 4 ≤ k) (hkm : k ≤ m)
    (hd : 5^k ∣ (2*m+1-2*k) * (k-2).factorial) :
    (316 ≤ m ∧ ∃ k : ℕ, 4 ≤ k ∧ k ≤ m ∧
      5^k ∣ (2*m+1-2*k) * (k-2).factorial ∧
      5^((3*k+5)/4) ∣ (2*m+1-2*k)) := by
  have hh := high_multiplicity (n:=1) (by omega) hkm hd
  rw [show 3*k+1+4 = 3*k+5 by omega] at hh
  have hv : 5^4 ∣ (2*m+1-2*k) :=
    dvd_trans (pow_dvd_pow 5 (by omega : 4 ≤ (3*k+5)/4)) hh
  have hle := Nat.le_of_dvd (by omega : 0 < 2*m+1-2*k) hv
  exact ⟨by norm_num at hle; omega, k, hk, hkm, hd, hh⟩

lemma choose_order {A D b c : ℕ} (hA : 2 ≤ A) (hD : 2 ≤ D)
    (hb : 2 ≤ b) (hc : 2 ≤ c) (h : A+D=b+c+1)
    (hz : (∑ j ∈ range ((D-1) / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range ((D-1) - 2 * j + 1),
          (Nat.choose b ((D-1) - 2 * j - k) : ℤ) *
            (Nat.choose c k : ℤ) * (-4 : ℤ) ^ k) = 0)
    (hw : (∑ j ∈ range ((A-1) / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range ((A-1) - 2 * j + 1),
          (Nat.choose c ((A-1) - 2 * j - k) : ℤ) *
            (Nat.choose b k : ℤ) * (-4 : ℤ) ^ k) = 0) :
    ∃ r s b c m : ℕ, 1 ≤ r ∧ r ≤ s ∧ 2 ≤ b ∧ 2 ≤ c ∧ m = r+s+1 ∧ b+c=m ∧
      (∑ j ∈ range (r / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (r - 2 * j + 1),
          (Nat.choose b (r - 2 * j - k) : ℤ) *
            (Nat.choose c k : ℤ) * (-4 : ℤ) ^ k) = 0 ∧ (∑ j ∈ range (s / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (s - 2 * j + 1),
          (Nat.choose c (s - 2 * j - k) : ℤ) *
            (Nat.choose b k : ℤ) * (-4 : ℤ) ^ k) = 0 := by
  by_cases hle : D ≤ A
  · exact ⟨D-1,A-1,b,c,b+c,by omega,by omega,hb,hc,by omega,rfl,hz,hw⟩
  · exact ⟨A-1,D-1,c,b,c+b,by omega,by omega,hc,hb,by omega,rfl,hw,hz⟩

end RFObstruction

namespace OMA.R_arxiv_2410_19186_R1_H2_R1_H2_R1_H2_R1

open Polynomial Finset RFObstruction

/-- The denominator at index two can absorb two factors of five. -/
def H1 : Prop :=
  ∀ r s b c m : ℕ, 1 ≤ r → r ≤ s → 2 ≤ b → 2 ≤ c → m = r+s+1 → b+c = m →
    m % 25 = 14 → r % 5 = 4 → s % 5 = 4 →
    (m < 5^18 →
      let d : ZMod 625 := (r : ZMod 625) - s
      let f : (ZMod 625)[X] := (1+X)^b * (1-X)^c
      4*d^2 - 3*(2*(m:ZMod 625)-3) - 460*d*f.coeff 1 + 575*f.coeff 2 = 0 ∧
      (2*(m:ZMod 625)-5)*(2*d-230*f.coeff 1) + 375*f.coeff 3 = 0) →
    (∀ n L : ℕ, 1 ≤ n → 2*n ≤ m → L ≤ n →
        (2*m < 5^(n+1-L) ∨
          ∀ k : ℕ, n < k → k ≤ m →
            ¬ 5^(k-L) ∣ (2*m+1-2*k) * (k-n-1).factorial) →
        ∀ t : ZMod (5^(L+1)), 5*t^2+5 = 6*t →
        ∀ a : ℕ → ℤ, (∀ j : ℕ, j+2 ≤ n →
          (2*(j:ℤ)+1)*a j + 2*((r:ℤ)-s)*a (j+1) +
            (2*(m:ℤ)-3-2*j)*a (j+2) = 0) →
        (∑ j ∈ range (L+1), (a j : ZMod (5^(L+1))) *
          (((1+X)^b * (1-X)^c : (ZMod (5^(L+1)))[X]).coeff j * t^j)) = 0) →
    (∑ j ∈ range (r / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (r - 2 * j + 1),
          (Nat.choose b (r - 2 * j - k) : ℤ) *
            (Nat.choose c k : ℤ) * (-4 : ℤ) ^ k) ≠ 0 ∨
    (∑ j ∈ range (s / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (s - 2 * j + 1),
          (Nat.choose c (s - 2 * j - k) : ℤ) *
            (Nat.choose b k : ℤ) * (-4 : ℤ) ^ k) ≠ 0

/-- The denominator at index three can absorb three factors of five. -/
def H2 : Prop :=
  ∀ r s b c m : ℕ, 1 ≤ r → r ≤ s → 2 ≤ b → 2 ≤ c → m = r+s+1 → b+c = m →
    m % 125 = 65 → ((r % 5 = 1 ∧ s % 5 = 3) ∨ (r % 5 = 3 ∧ s % 5 = 1)) →
    (m < 5^18 →
      let d : ZMod 625 := (r : ZMod 625) - s
      let f : (ZMod 625)[X] := (1+X)^b * (1-X)^c
      4*d^2 - 3*(2*(m:ZMod 625)-3) - 460*d*f.coeff 1 + 575*f.coeff 2 = 0 ∧
      (2*(m:ZMod 625)-5)*(2*d-230*f.coeff 1) + 375*f.coeff 3 = 0) →
    (∀ n L : ℕ, 1 ≤ n → 2*n ≤ m → L ≤ n →
        (2*m < 5^(n+1-L) ∨
          ∀ k : ℕ, n < k → k ≤ m →
            ¬ 5^(k-L) ∣ (2*m+1-2*k) * (k-n-1).factorial) →
        ∀ t : ZMod (5^(L+1)), 5*t^2+5 = 6*t →
        ∀ a : ℕ → ℤ, (∀ j : ℕ, j+2 ≤ n →
          (2*(j:ℤ)+1)*a j + 2*((r:ℤ)-s)*a (j+1) +
            (2*(m:ℤ)-3-2*j)*a (j+2) = 0) →
        (∑ j ∈ range (L+1), (a j : ZMod (5^(L+1))) *
          (((1+X)^b * (1-X)^c : (ZMod (5^(L+1)))[X]).coeff j * t^j)) = 0) →
    (∑ j ∈ range (r / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (r - 2 * j + 1),
          (Nat.choose b (r - 2 * j - k) : ℤ) *
            (Nat.choose c k : ℤ) * (-4 : ℤ) ^ k) ≠ 0 ∨
    (∑ j ∈ range (s / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (s - 2 * j + 1),
          (Nat.choose c (s - 2 * j - k) : ℤ) *
            (Nat.choose b k : ℤ) * (-4 : ℤ) ^ k) ≠ 0

/-- A later denominator has unusually high five-adic valuation. -/
def H3 : Prop :=
  ∀ r s b c m : ℕ, 1 ≤ r → r ≤ s → 2 ≤ b → 2 ≤ c → m = r+s+1 → b+c = m →
    (316 ≤ m ∧ ∃ k : ℕ, 4 ≤ k ∧ k ≤ m ∧
      5^k ∣ (2*m+1-2*k) * (k-2).factorial ∧
      5^((3*k+5)/4) ∣ (2*m+1-2*k)) →
    (∀ n L : ℕ, 1 ≤ n → 2*n ≤ m → L ≤ n →
        (2*m < 5^(n+1-L) ∨
          ∀ k : ℕ, n < k → k ≤ m →
            ¬ 5^(k-L) ∣ (2*m+1-2*k) * (k-n-1).factorial) →
        ∀ t : ZMod (5^(L+1)), 5*t^2+5 = 6*t →
        ∀ a : ℕ → ℤ, (∀ j : ℕ, j+2 ≤ n →
          (2*(j:ℤ)+1)*a j + 2*((r:ℤ)-s)*a (j+1) +
            (2*(m:ℤ)-3-2*j)*a (j+2) = 0) →
        (∑ j ∈ range (L+1), (a j : ZMod (5^(L+1))) *
          (((1+X)^b * (1-X)^c : (ZMod (5^(L+1)))[X]).coeff j * t^j)) = 0) →
    (∑ j ∈ range (r / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (r - 2 * j + 1),
          (Nat.choose b (r - 2 * j - k) : ℤ) *
            (Nat.choose c k : ℤ) * (-4 : ℤ) ^ k) ≠ 0 ∨
    (∑ j ∈ range (s / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (s - 2 * j + 1),
          (Nat.choose c (s - 2 * j - k) : ℤ) *
            (Nat.choose b k : ℤ) * (-4 : ℤ) ^ k) ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2410_19186_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ A D b c hA hD hb hc hsum
  by_contra! hf
  obtain ⟨r,s,B,C,m,hr,hrs,hB,hC,hm,hbc,hz,hw⟩ :=
    choose_order hA hD hb hc hsum hf.1 hf.2
  have htr := truncations hm hbc hz hw
  have goal :
      (∑ j ∈ range (r / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (r - 2 * j + 1),
          (Nat.choose B (r - 2 * j - k) : ℤ) *
            (Nat.choose C k : ℤ) * (-4 : ℤ) ^ k) ≠ 0 ∨
      (∑ j ∈ range (s / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ range (s - 2 * j + 1),
          (Nat.choose C (s - 2 * j - k) : ℤ) *
            (Nat.choose B k : ℤ) * (-4 : ℤ) ^ k) ≠ 0 := by
    rcases exceptional_index hm hbc hz hw (by omega) with
      ⟨he,he₁,he₂⟩ | ⟨he,he'⟩ | ⟨k,hk,hkm,hd⟩
    · exact h₁ r s B C m hr hrs hB hC hm hbc he he₁ he₂ (mod625 (Or.inl he) htr) htr
    · exact h₂ r s B C m hr hrs hB hC hm hbc he he' (mod625 (Or.inr he) htr) htr
    · exact h₃ r s B C m hr hrs hB hC hm hbc (high_index hk hkm hd) htr
  exact goal.elim (fun h => h hz) (fun h => h hw)

end OMA.R_arxiv_2410_19186_R1_H2_R1_H2_R1_H2_R1
