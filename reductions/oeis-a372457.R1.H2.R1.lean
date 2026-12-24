import OMAReductions.R_oeis_a372457_R1

-- Reduction oeis-a372457.R1.H2.R1 of step oeis-a372457.R1.H2
-- Credit: @theopavlove

namespace OMA.R_oeis_a372457_R1_H2_R1

/-!
A unimodular-neighbor problem in the triangular lattice. The first vector has
prescribed prime-power norm. How short can a second vector completing it to
a basis be? The bounds below suffice without comparing any lifted roots:
the product of the two norms would be too large for a competing minimum.
-/

def H1 : Prop := ∀ n p : ℕ, 11 ≤ n → p ∈ [13, 19] →
  ∀ u v x y : ℤ, u^2 + u*v + v^2 = (p : ℤ)^n → x*v - u*y = 1 →
    (49 : ℤ)^n ≤ (p : ℤ)^n * (x^2 + x*y + y^2)

def H2 : Prop := ∀ n p : ℕ, 11 ≤ n → p ∈ [31, 37, 43] →
  ∀ u v x y : ℤ, u^2 + u*v + v^2 = (p : ℤ)^n → x*v - u*y = 1 →
    (49 : ℤ)^n ≤ (p : ℤ)^n * (x^2 + x*y + y^2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/oeis-a372457.R2.lean#L13-L45 (via LTS Wiki)
theorem lifting_step {prime seed correction modulus root : ℕ} (pos : 0 < prime) (short : root < modulus)
    (residue : root ≡ seed [MOD prime]) (divides : modulus ∣ root ^ 2 + root + 1) (factor : prime ∣ modulus)
    (inverse : prime ∣ 1 + correction * (2 * seed + 1)) :
    let digit := correction * ((root ^ 2 + root + 1) / modulus) % prime
    let next := root + modulus * digit
    next < modulus * prime ∧ next ≡ seed [MOD prime] ∧ modulus * prime ∣ next ^ 2 + next + 1 := by
  let quotient := (root ^ 2 + root + 1) / modulus
  let digit := correction * quotient % prime
  have exactQuot : root ^ 2 + root + 1 = modulus * quotient := (Nat.mul_div_cancel' divides).symm
  have dz : prime ∣ modulus * digit := dvd_mul_of_dvd_left factor _
  have dz' : prime ∣ modulus * digit ^ 2 := dvd_mul_of_dvd_left factor _
  have dm : digit ≡ correction * quotient [MOD prime] := Nat.mod_modEq _ _
  have rm : 2 * root + 1 ≡ 2 * seed + 1 [MOD prime] := (Nat.ModEq.rfl.mul residue).add Nat.ModEq.rfl
  have multiple : prime ∣ quotient + correction * quotient * (2 * seed + 1) := by
    rw [show quotient + correction * quotient * (2 * seed + 1) = (1 + correction * (2 * seed + 1)) * quotient by ring]
    exact dvd_mul_of_dvd_left inverse quotient
  have core : prime ∣ quotient + digit * (2 * root + 1) := Nat.modEq_zero_iff_dvd.mp
    ((Nat.ModEq.rfl.add (dm.mul rm)).trans (Nat.modEq_zero_iff_dvd.mpr multiple))
  have larger := dvd_add core dz'
  have shortDigit : digit + 1 ≤ prime := Nat.mod_lt _ pos
  change root + modulus * digit < modulus * prime ∧ root + modulus * digit ≡ seed [MOD prime] ∧
    modulus * prime ∣ (root + modulus * digit) ^ 2 + (root + modulus * digit) + 1
  refine ⟨?_, ?_, ?_⟩
  · calc
      root + modulus * digit < modulus + modulus * digit := Nat.add_lt_add_right short _
      _ = modulus * (digit + 1) := by ring
      _ ≤ modulus * prime := Nat.mul_le_mul_left _ shortDigit
  · simpa using residue.add (Nat.modEq_zero_iff_dvd.mpr dz)
  · rw [show (root + modulus * digit) ^ 2 + (root + modulus * digit) + 1 = modulus * (quotient + digit * (2 * root + 1) + modulus * digit ^ 2) by
      calc
        _ = (root ^ 2 + root + 1) + modulus * (digit * (2 * root + 1) + modulus * digit ^ 2) := by ring
        _ = _ := by rw [exactQuot]; ring]
    exact Nat.mul_dvd_mul_left _ larger

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/oeis-a372457.R2.lean#L47-L56 (via LTS Wiki)
theorem roots_exist {prime seed correction : ℕ} (pos : 0 < prime) (small : seed < prime)
    (initial : prime ∣ seed ^ 2 + seed + 1) (inverse : prime ∣ 1 + correction * (2 * seed + 1)) (index : ℕ) :
    ∃ root < prime ^ (index + 1), root ≡ seed [MOD prime] ∧ prime ^ (index + 1) ∣ root ^ 2 + root + 1 := by
  induction index with
  | zero => exact ⟨seed, by simpa using small, Nat.ModEq.rfl, by simpa using initial⟩
  | succ index ih =>
    obtain ⟨root, short, residue, divides⟩ := ih
    have next := lifting_step pos short residue divides (dvd_pow_self prime (by omega)) inverse
    rw [pow_succ prime (index + 1)]
    exact ⟨_, next⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.lean#L667-L693 (via LTS Wiki)
private theorem rectangle (n : ℕ) (hn : 0<n) :
    let s := n.sqrt
    let t := n/(s+1)
    n < (s+1)*(t+1) ∧ s^2+s*t+t^2 < 3*n := by
  dsimp
  let s := n.sqrt
  let t := n/(s+1)
  change n < (s+1)*(t+1) ∧ s^2+s*t+t^2 < 3*n
  have hpos : 0<s+1 := by omega
  have division := Nat.mod_add_div n (s+1)
  have rem := Nat.mod_lt n hpos
  have dub : (s+1)*t≤n := Nat.mul_div_le _ _
  have upper : n<(s+1)^2 := Nat.lt_succ_sqrt' n
  have ts : t ≤ s := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left (s+1) h
    nlinarith
  have lower : s^2 ≤ n := Nat.sqrt_le' n
  have cross : s*t<n := by
    by_cases tz : t=0
    · simp [tz,hn]
    · nlinarith
  have tsq : t^2 ≤ s^2 := Nat.pow_le_pow_left ts 2
  constructor
  · change n < (s+1)*(n/(s+1)+1)
    nlinarith
  · omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.lean#L695-L738 (via LTS Wiki)
private theorem short_vector {n a : ℕ} (hn : 0<n) :
    ∃ u v k : ℤ, (u≠0 ∨ v≠0) ∧ u=(a:ℤ)*v+(n:ℤ)*k ∧ ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2) < 3*(n:ℤ) := by
  let s := n.sqrt
  let t := n/(s+1)
  let : NeZero n := ⟨hn.ne'⟩
  let f (b : Fin (s+1) × Fin (t+1)) : ZMod n := (b.1.val:ZMod n)-(a:ZMod n)*b.2.val
  have sizes := rectangle n hn
  change n < (s+1)*(t+1) ∧ s^2+s*t+t^2 < 3*n at sizes
  obtain ⟨b,c,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa only [ZMod.card,Fintype.card_prod,Fintype.card_fin] using sizes.1)
  let u : ℤ := (b.1.val:ℤ)-c.1.val
  let v : ℤ := (b.2.val:ℤ)-c.2.val
  have notzero : u≠0 ∨ v≠0 := by
    by_contra! both
    apply ne
    apply Prod.ext
    · apply Fin.ext
      dsimp [u] at both
      omega
    · apply Fin.ext
      dsimp [v] at both
      omega
  have dd : (n:ℤ) ∣ u-(a:ℤ)*v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    dsimp [u,v]
    push_cast
    change (b.1.val:ZMod n)-a*b.2.val=c.1.val-a*c.2.val at same
    linear_combination same
  obtain ⟨k,hk⟩ := dd
  refine ⟨u,v,k,notzero,by linarith,?_⟩
  have b1 := b.1.isLt
  have c1 := c.1.isLt
  have b2 := b.2.isLt
  have c2 := c.2.isLt
  have hu : |u|≤(s:ℤ) := by rw [abs_le]; dsimp [u]; omega
  have hv : |v|≤(t:ℤ) := by rw [abs_le]; dsimp [v]; omega
  have hsq1 := mul_self_le_mul_self (abs_nonneg u) hu
  have hsq2 := mul_self_le_mul_self (abs_nonneg v) hv
  have hmix := mul_le_mul hu hv (abs_nonneg v) (Nat.cast_nonneg s)
  rw [←abs_mul,abs_mul_self] at hsq1 hsq2
  rw [←abs_mul] at hmix
  have uv := (le_abs_self (u*v)).trans hmix
  have lim : (s:ℤ)^2+(s:ℤ)*t+(t:ℤ)^2<3*(n:ℤ) := by exact_mod_cast sizes.2
  try dsimp only
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.lean#L740-L754 (via LTS Wiki)
private theorem cannot_twice_odd {n : ℕ} (hn : n%2=1) (u v : ℤ) :
    ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2) ≠ 2*(n:ℤ) := by
  intro he
  have hm := congrArg (fun z : ℤ => (z:ZMod 4)) he
  try dsimp only at hm
  push_cast at hm
  have nmod : (2:ZMod 4)*(n:ZMod 4)=2 := by
    have nn : n = 2*(n/2)+1 := by omega
    nth_rw 1 [nn]
    push_cast
    ring_nf
    rw [show (4:ZMod 4)=0 by decide,mul_zero,add_zero]
  rw [nmod] at hm
  have impossible : ∀ x y : ZMod 4, x^2+x*y+y^2≠2 := by decide
  exact impossible _ _ hm

-- Adapt the short-vector proof of primitive_norm to retain the second
-- column, whose norm is exactly the cofactor of the original divisibility.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.lean#L758-L788 (via LTS Wiki)
private theorem neighbor {n a : ℕ} (hn : 0<n) (odd : n%2=1) (root : n ∣ a^2+a+1) :
    ∃ u v x y : ℤ, u^2 + u*v + v^2 = n ∧ x*v - u*y = 1 ∧
      (n : ℤ) * (x^2 + x*y + y^2) = (a : ℤ)^2 + a + 1 := by
  obtain ⟨u,v,k,nz,uv,upper⟩ := short_vector (a:=a) hn
  obtain ⟨c,hc⟩ := root
  have ac : (a:ℤ)^2+a+1=(n:ℤ)*c := by exact_mod_cast hc
  let b : ℤ := (c:ℤ)*v^2+(2*(a:ℤ)+1)*k*v+(n:ℤ)*k^2
  have eqn : ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(n:ℤ)*b := by
    rw [uv]
    dsimp [b]
    linear_combination v^2*ac
  have positive : 0<((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2) := by
    try dsimp only
    rcases nz with h | h
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (u+v),sq_nonneg v]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (u+v),sq_nonneg u]
  have npositive : (0:ℤ)<n := by exact_mod_cast hn
  have bp : 0<b := pos_of_mul_pos_right (eqn ▸ positive) npositive.le
  have bs : b<3 := by
    rw [eqn,mul_comm (3:ℤ)] at upper
    exact (mul_lt_mul_iff_right₀ npositive).mp upper
  have bt : b≠2 := by
    intro h
    exact cannot_twice_odd odd u v (by rw [eqn,h,mul_comm])
  have b1 : b=1 := by omega
  have val : ((u:ℤ)^2+(u:ℤ)*(v:ℤ)+(v:ℤ)^2)=(n:ℤ) := by rw [eqn,b1,mul_one]
  let x := (c : ℤ)*v + ((a : ℤ)+1)*k
  refine ⟨u, v, x, -k, val, ?_, ?_⟩
  · rw [uv]
    dsimp [x]
    dsimp [b] at b1
    linear_combination b1
  · have norm : x^2 + x*(-k) + (-k)^2 = (c : ℤ) * b := by
      dsimp [x, b]
      linear_combination k^2 * ac
    rw [norm, b1, mul_one, ac]

theorem main : H1 → H2 → OMA.R_oeis_a372457_R1.H2 := by
  intro small large n a hn least
  obtain ⟨p, hp, div⟩ := least.1
  by_cases seven : p = 7
  · exact seven ▸ div
  have short : a < 7^n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨t, ht, _, hit⟩ := roots_exist (prime := 7) (seed := 2) (correction := 4)
      (by decide) (by decide) (by decide) (by decide) m
    exact lt_of_le_of_lt (least.2 ⟨7, by decide, hit⟩) ht
  have upper : a^2 + a + 1 < 49^n := by
    have eq : (49:ℕ)^n = (7^n)^2 := by
      rw [show 49 = (7 : ℕ)^2 by decide, ← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [eq]
    rcases Nat.eq_zero_or_pos a with rfl | pos
    · have h : 1 < 7^n := Nat.one_lt_pow (by omega) (by decide)
      nlinarith
    · exact lt_of_lt_of_le (by nlinarith : a^2+a+1 < (a+1)^2) (Nat.pow_le_pow_left short 2)
  have bound : p < 49 := by
    by_contra! h
    exact upper.not_ge ((Nat.pow_le_pow_left h n).trans (Nat.le_of_dvd (by positivity) div))
  have ne : p ≠ 3 := by
    rintro rfl
    exact OMA.R_oeis_a372457_R1.not_nine_dvd_sq_add_add_one a
      ((Nat.pow_dvd_pow 3 (show 2 ≤ n by omega)).trans div)
  have res := OMA.R_oeis_a372457_R1.prime_dvd_sq_add_add_one_mod_three hp ne
    ((dvd_pow_self p (by omega : n ≠ 0)).trans div)
  have table : ∀ q : Fin 49, q.val.Prime → q.val % 3 = 1 → q.val ≠ 7 →
      q.val % 2 = 1 ∧ (q.val ∈ [13, 19] ∨ q.val ∈ [31, 37, 43]) := by decide
  obtain ⟨odd, group⟩ := table ⟨p, bound⟩ hp res seven
  have oddPow : p^n % 2 = 1 := by
    change p % 2 = 1 at odd
    rw [Nat.pow_mod, odd, one_pow]
    decide
  obtain ⟨u, v, x, y, norm, det, factor⟩ := neighbor (Nat.pow_pos hp.pos) oddPow div
  push_cast at norm factor
  have lower : (49:ℤ)^n ≤ (p:ℤ)^n * (x^2 + x*y + y^2) := by
    rcases group with h | h
    · exact small n p hn h u v x y norm det
    · exact large n p hn h u v x y norm det
  rw [factor] at lower
  exact (upper.not_ge (by exact_mod_cast lower)).elim

end OMA.R_oeis_a372457_R1_H2_R1
