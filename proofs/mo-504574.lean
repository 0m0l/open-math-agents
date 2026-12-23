import OMAStatements.S_mo_504574

/-!
# Nine integer parameters for SL₂(ℤ)

Vaserstein's power method is used as in the 14-variable solution by @Goodideax,
PR #173343. The block P, Chebyshev recurrence, q construction and parts of the
matrix algebra are from that solution. The sign choice modulo q uses the same
Fermat argument.

Three changes save five variables. A single polynomial switch covers both
signs and both parity adjustments. In M^k, the two diagonal entries differ
by (a-d)u, where u is its Chebyshev coefficient. This recovers three entries
of the polynomial word from one additional parameter a-d. Finally, choosing
k divisible by p(p-1) makes b divide u. A single parameter z with bz = u then
recovers both terminal lower shears as well as u. See OMA_mo504574.nine.
-/

namespace OMA_mo504574

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L10-L10 (via LTS Wiki)
private abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L12-L15 (via LTS Wiki)
private lemma m2 {R : Type*} {a b c d e f g h : R}
    (h1 : a = e) (h2 : b = f) (h3 : c = g) (h4 : d = h) :
    (!![a, b; c, d] : Mat R) = !![e, f; g, h] := by
  subst_vars; rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L17-L18 (via LTS Wiki)
private lemma m1 {R : Type*} [Zero R] [One R] : (1 : Mat R) = !![1, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L20-L23 (via LTS Wiki)
private lemma mm {R : Type*} [CommRing R] (a b c d e f g h : R) :
    (!![a, b; c, d] : Mat R) * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L25-L27 (via LTS Wiki)
private lemma map_m {R S : Type*} (g : R → S) (a b c d : R) :
    (!![a, b; c, d] : Mat R).map g = !![g a, g b; g c, g d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L29-L29 (via LTS Wiki)
private def up {R : Type*} [CommRing R] (x : R) : Mat R := !![1, x; 0, 1]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L30-L30 (via LTS Wiki)
private def lo {R : Type*} [CommRing R] (x : R) : Mat R := !![1, 0; x, 1]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L31-L31 (via LTS Wiki)
private def J {R : Type*} [CommRing R] : Mat R := !![0, -1; 1, 0]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L32-L32 (via LTS Wiki)
private def Ji {R : Type*} [CommRing R] : Mat R := !![0, 1; -1, 0]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L34-L41 (via LTS Wiki)
private def P {R : Type*} [CommRing R] (z1 z2 z3 z4 z5 : R) : Mat R :=
  let u := 1 + z1 * z5
  let w := 1 + z4 * z5
  let s := z1 + z4 + z5 * (z1 * z4 - z2 * z3)
  let k := -s * (2 + z5 * s)
  let l := 1 + z5 * k
  !![u * u + l * (z2 * z5) ^ 2, z5 ^ 2 * (u * z3 + l * z2 * w - k);
     u * z3 + l * z2 * w + k, (z3 * z5) ^ 2 + l * w * w]

private def rot {R : Type*} [CommRing R] (e : R) : Mat R :=
  let r := e*e-1
  !![e,r; -r,e*(1-r)]

private def switch {R : Type*} [CommRing R] (s : R) : Mat R :=
  rot (s*s-3*s+1) * up (-(2*s*s*s-9*s*s+10*s))

private def block {R : Type*} [CommRing R] (b c δ z p : R) : Mat R :=
  let u := b*z
  let r := p-δ*u
  let t := p+r
  let x := δ*p+2*b*c*u
  let y := -δ*r+2*b*c*u
  P x (b*t*t) c y u * (Ji * P (-p) (-b) (-c*u*u) (-r) t * J) *
    (lo (z*y) * up b * lo (z*x))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L43-L48 (via LTS Wiki)
private def F {R : Type*} [CommRing R] (v : Fin 9 → R) : Mat R :=
  switch (v 0) * lo (v 1) * (up (v 2) * block (v 3) (v 4) (v 5) (v 6) (v 7) * up (v 8))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L50-L52 (via LTS Wiki)
private lemma map_P {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (z1 z2 z3 z4 z5 : R) :
    (P z1 z2 z3 z4 z5).map g = P (g z1) (g z2) (g z3) (g z4) (g z5) := by
  simp only [P, map_m, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L54-L57 (via LTS Wiki)
private lemma map_F {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (v : Fin 9 → R) :
    (F v).map g = F (g ∘ v) := by
  simp only [F, switch, rot, block, lo, up, J, Ji, Matrix.map_mul, map_P, map_m, map_add, map_sub, map_mul, map_neg,
    map_one, map_zero, map_ofNat, Function.comp_apply]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L59-L64 (via LTS Wiki)
private lemma det_P_aux (u b c w e k l : ℤ) (hl : l = 1 + e * k)
    (hk : e * k = 1 - (u * w - b * c * e ^ 2) ^ 2) :
    (u * u + l * (b * e) ^ 2) * ((c * e) ^ 2 + l * w * w) -
      e ^ 2 * (u * c + l * b * w - k) * (u * c + l * b * w + k) = 1 := by
  calc _ = l * (u * w - b * c * e ^ 2) ^ 2 + (e * k) ^ 2 := by ring
    _ = 1 := by rw [hl, hk]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L66-L68 (via LTS Wiki)
private lemma det_P (z1 z2 z3 z4 z5 : ℤ) : (P z1 z2 z3 z4 z5).det = 1 := by
  simp only [P, Matrix.det_fin_two_of]
  apply det_P_aux <;> ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L70-L71 (via LTS Wiki)
private lemma det_F (v : Fin 9 → ℤ) : (F v).det = 1 := by
  simp only [F, switch, rot, block, Matrix.det_mul, det_P, up, lo, J, Ji, Matrix.det_fin_two_of]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L73-L78 (via LTS Wiki)
private lemma P_hit {z1 z2 z3 z4 z5 : ℤ} (h : z1 + z4 + z5 * (z1 * z4 - z2 * z3) = 0) :
    P z1 z2 z3 z4 z5 =
      !![1 + z1 * z5, z5 ^ 2 * z2; z3, 1 + z4 * z5] *
      !![1 + z1 * z5, z5 ^ 2 * z3; z2, 1 + z4 * z5] := by
  simp only [P, h, neg_zero, zero_mul, add_zero, sub_zero, mm]
  apply m2 <;> ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L80-L81 (via LTS Wiki)
private lemma up_add (x y : ℤ) : up x * up y = up (x + y) := by
  simp only [up, mm]; apply m2 <;> ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L83-L84 (via LTS Wiki)
private lemma lo_add (x y : ℤ) : lo x * lo y = lo (x + y) := by
  simp only [lo, mm]; apply m2 <;> ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L86-L86 (via LTS Wiki)
private lemma up_zero : up (0 : ℤ) = 1 := by rw [m1]; rfl
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L87-L87 (via LTS Wiki)
private lemma lo_zero : lo (0 : ℤ) = 1 := by rw [m1]; rfl

private lemma sign_sw {ε w : ℤ} (hε : ε = 1 ∨ ε = -1) (hw : w = 0 ∨ w = 3) :
    ∃ s : ℤ, switch s = ε • up (-w) := by
  rcases hε with rfl | rfl <;> rcases hw with rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L143-L173 (via LTS Wiki)
private lemma prime_q {a0 b0 c d : ℤ} (hodd : a0 % 2 ≠ 0) (hd : a0 * d - b0 * c = 1) :
    ∃ (q : ℕ) (t0 : ℤ), q.Prime ∧ q % 4 = 3 ∧ (q : ℤ) = c + t0 * a0 := by
  have ha0 : a0 ≠ 0 := by omega
  have hM : 4 * a0.natAbs ≠ 0 := by have := Int.natAbs_ne_zero.mpr ha0; omega
  obtain ⟨m, hm⟩ : ∃ m : ℤ, a0 = 2 * m + 1 := ⟨a0 / 2, by omega⟩
  set k0 := (3 - c) * a0
  set r0 := c + k0 * a0
  have h4 : (4 : ℤ) ∣ r0 - 3 := ⟨(3 - c) * (m * m + m), by dsimp [r0, k0]; rw [hm]; ring⟩
  have hc4 : IsCoprime r0 4 := ⟨-1, (3 - c) * (m * m + m) + 1, by dsimp [r0, k0]; rw [hm]; ring⟩
  have hca : IsCoprime r0 (a0.natAbs : ℤ) := by
    rcases Int.natAbs_eq a0 with h | h
    · exact ⟨-b0, d + b0 * k0, by dsimp [r0]; linear_combination hd - (d + b0 * k0) * h⟩
    · exact ⟨-b0, -(d + b0 * k0), by dsimp [r0]; linear_combination hd - (d + b0 * k0) * h⟩
  have hcop : IsCoprime r0 ((4 * a0.natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]; exact hc4.mul_right hca
  obtain ⟨q, _, hqp, hqm⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2 hM hcop
  have hsub := Int.modEq_iff_dvd.mp hqm
  have hq4 : q % 4 = 3 := by
    have hq3 : (4 : ℤ) ∣ (q : ℤ) - 3 := by
      rw [show (q : ℤ) - 3 = (r0 - 3) - (r0 - q) by ring]
      exact dvd_sub h4 (dvd_trans ⟨a0.natAbs, by rw [Nat.cast_mul, Nat.cast_ofNat]⟩ hsub)
    rcases hq3 with ⟨s, hs⟩; omega
  have haq : a0 ∣ (q : ℤ) - c := by
    have hda : a0 ∣ ((4 * a0.natAbs : ℕ) : ℤ) := by
      rcases Int.natAbs_eq a0 with h | h
      · exact ⟨4, by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith⟩
      · exact ⟨-4, by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith⟩
    rw [show (q : ℤ) - c = (r0 - c) - (r0 - q) by ring]
    exact dvd_sub ⟨k0, by dsimp [r0]; ring⟩ (dvd_trans hda hsub)
  rcases haq with ⟨t0, ht0⟩
  exact ⟨q, t0, hqp, hq4, by linarith⟩

-- The single Dirichlet class b − ad is b mod a and −1 mod (q−1)/2.
private lemma choose_p_k {a0 b0 d1 : ℤ} {q : ℕ} (hodd : a0 % 2 ≠ 0) (hq : q.Prime)
    (hq4 : q % 4 = 3) (hd : a0 * d1 - b0 * q = 1) :
    ∃ (p : ℕ) (u0 ε : ℤ) (k : ℕ), p.Prime ∧ 2 < p ∧ q < p ∧ (p : ℤ) = b0 + u0 * a0 ∧
    (ε = 1 ∨ ε = -1) ∧ 1 ≤ k ∧ p * (p-1) ∣ k ∧
    (ε * a0) ^ (2 * k) ≡ ε * a0 [ZMOD ε * q] := by
  let m := (q-1)/2
  let r := b0 - a0 * d1
  have hq' : (q : ℤ) = 2 * m + 1 := by omega
  have hr : r = -1 - 2 * b0 * m := by
    dsimp [r]; linear_combination -hd - b0 * hq'
  have hc : IsCoprime r (a0 * m) :=
    IsCoprime.mul_right ⟨-q, d1 * (1-q), by dsimp [r]; linear_combination hd⟩
      ⟨-1, -2*b0, by rw [hr]; ring⟩
  obtain ⟨p,hpq,hp,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq q
    (Int.natAbs_ne_zero.mpr (mul_ne_zero (by omega : a0 ≠ 0) (by omega : (m : ℤ) ≠ 0)))
    (hc.of_isCoprime_of_dvd_right (by rw [Int.natCast_natAbs, abs_dvd]))
  obtain ⟨s,hs⟩ := dvd_trans Int.dvd_natAbs_self (Int.modEq_iff_dvd.mp he)
  let x := (m+1)/2
  let k := p * (p-1) * x^2
  have hk : 1 ≤ k := by
    have hxp : 0 < x := by omega
    have hp1 : 0 < p-1 := by omega
    exact Nat.mul_pos (Nat.mul_pos hp.pos hp1) (pow_pos hxp _)
  have hm : m ∣ 2*k - 1 := by
    have hx : 2 * (x : ℤ) = m + 1 := by omega
    have h : (p : ℤ) + 1 = m * (-2 * b0 - a0 * s) := by
      rw [hr] at hs; linear_combination -hs
    rw [← Int.natCast_dvd_natCast, Nat.cast_sub (by omega : 1 ≤ 2*k)]
    dsimp [k]; push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
    refine ⟨2 * (p-2 : ℤ) * x^2 * (-2 * b0 - a0 * s) + (m + 2 : ℤ), ?_⟩
    linear_combination 2 * (p-2 : ℤ) * x^2 * h + (2 * (x : ℤ) + m + 1) * hx
  have : Fact q.Prime := ⟨hq⟩
  have hn : (a0 : ZMod q) ≠ 0 := by
    intro h
    have ht := congrArg (Int.cast (R := ZMod q)) hd
    simp [h] at ht
  obtain ⟨ε,hε,heq⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ((ε * a0 : ℤ) : ZMod q)^m = 1 := by
    have hz : ((a0 : ZMod q)^m)^2 = 1 := by
      rw [← pow_mul, show m*2 = q-1 by omega, ZMod.pow_card_sub_one_eq_one hn]
    rcases sq_eq_one_iff.mp hz with hh | hh
    · exact ⟨1,.inl rfl, by simpa using hh⟩
    · exact ⟨-1,.inr rfl,by rw [neg_one_mul, Int.cast_neg, (show Odd m by
        exact Nat.odd_iff.mpr (by omega)).neg_pow, hh, neg_neg]⟩
  refine ⟨p,-d1-m*s,ε,k,hp,by omega,hpq,?_,hε,hk,⟨x^2,rfl⟩,?_⟩
  · dsimp [r] at hs; linear_combination -hs
  have h : (ε * a0) ^ (2 * k) ≡ ε * a0 [ZMOD q] := by
    obtain ⟨y,hy⟩ := hm
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, show 2*k = 2*k-1+1 by omega,
      pow_succ, hy, pow_mul, heq, one_pow, one_mul]
  rcases hε with hε | hε <;> simpa [hε, Int.modEq_neg] using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L98-L101 (via LTS Wiki)
private def cheb (tr : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => tr * cheb tr (n + 1) - cheb tr n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L103-L115 (via LTS Wiki)
private lemma pow_cheb {a b c d : ℤ} (hd : a * d - b * c = 1) (n : ℕ) :
    (!![a, b; c, d] : Mat ℤ) ^ (n + 1) =
      !![a * cheb (a + d) (n + 1) - cheb (a + d) n, b * cheb (a + d) (n + 1);
         c * cheb (a + d) (n + 1), d * cheb (a + d) (n + 1) - cheb (a + d) n] := by
  induction n with
  | zero => simp [cheb]
  | succ n ih =>
    rw [pow_succ, ih, mm]
    apply m2
    · change _ = a * ((a + d) * _ - _) - _; linear_combination -cheb (a + d) (n + 1) * hd
    · change _ = b * ((a + d) * _ - _); ring
    · change _ = c * ((a + d) * _ - _); ring
    · change _ = d * ((a + d) * _ - _) - _; linear_combination -cheb (a + d) (n + 1) * hd

private lemma pow_mod_c (a b c d : ℤ) (n : ℕ) :
    ((!![a, b; c, d] : Mat ℤ) ^ n) 0 0 ≡ a ^ n [ZMOD c] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    exact (Int.modEq_iff_dvd.mpr ⟨-(!![a, b; c, d] ^ n) 0 1, by dsimp; ring⟩).trans (ih.mul_right a)

/-- Modulo p the matrix is lower triangular. Its (p-1)-st power is unipotent,
so an exponent divisible by p(p-1) kills the lower-left entry as well. -/
private lemma kill {a b c d u : ℤ} {p k : ℕ} (hp : p.Prime) (hb : b = p ∨ b = -(p:ℤ))
    (hc : (c : ZMod p) ≠ 0) (hd : a*d-b*c = 1) (hk : p*(p-1) ∣ k)
    (hu : ((!![a,b;c,d] : Mat ℤ)^k) 1 0 = c*u) : b ∣ u := by
  have : Fact p.Prime := ⟨hp⟩
  have bz : (b : ZMod p) = 0 := by rcases hb with h|h <;> simp [h]
  have ad := congrArg (Int.cast : ℤ → ZMod p) hd
  simp [bz] at ad
  let M : Mat ℤ := !![a,b;c,d]
  have diag (j : ℕ) :
      (((M^j) 0 0 : ℤ) : ZMod p) = (a : ZMod p)^j ∧
      (((M^j) 1 1 : ℤ) : ZMod p) = (d : ZMod p)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      constructor
      · rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, pow_succ']
        simp [show M 0 0 = a from rfl, show M 0 1 = b from rfl, bz, ih.1]
      · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
        simp [show M 1 1 = d from rfl, show M 0 1 = b from rfl, bz, ih.2]
  let X := M^(p-1)
  have xx : ((X 0 0 : ℤ) : ZMod p) = 1 :=
    (diag _).1.trans (ZMod.pow_card_sub_one_eq_one (left_ne_zero_of_mul_eq_one ad))
  have linear (j : ℕ) : (((X^j) 1 0 : ℤ) : ZMod p) = j * (X 1 0 : ZMod p) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have dx : (((X^j) 1 1 : ℤ) : ZMod p) = 1 := by
        unfold X
        rw [← pow_mul, (diag _).2, pow_mul, ZMod.pow_card_sub_one_eq_one
          (right_ne_zero_of_mul_eq_one ad), one_pow]
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      push_cast
      rw [ih, dx, xx]
      ring
  obtain ⟨r, rfl⟩ := hk
  have he := linear (p*r)
  unfold X at he
  rw [← pow_mul, show (p-1)*(p*r) = p*(p-1)*r by ring, hu] at he
  have h : (p : ℤ) ∣ u := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [hc] using he
  rcases hb with rfl|rfl <;> simpa using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L321-L323 (via LTS Wiki)
private lemma adj_mul {a b c d : ℤ} (h : a * d - b * c = 1) :
    (!![a, c; b, d] : Mat ℤ) * (Ji * !![a, b; c, d] * J) = 1 := by
  simp only [Ji, J, mm, m1]; apply m2 <;> first | linear_combination h | ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L325-L327 (via LTS Wiki)
private lemma mul_adj {a b c d : ℤ} (h : a * d - b * c = 1) :
    (Ji * !![a, c; b, d] * J) * (!![a, b; c, d] : Mat ℤ) = 1 := by
  simp only [Ji, J, mm, m1]; apply m2 <;> first | linear_combination h | ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L329-L434 (via LTS Wiki)
private lemma decomp {ta tb tc td : ℤ} {k p : ℕ} (hk : 1 ≤ k) (htb : tb ≠ 0)
    (hp : p.Prime) (hb : tb = p ∨ tb = -(p:ℤ)) (hc : (tc : ZMod p) ≠ 0)
    (hdiv : p*(p-1) ∣ k) (hdet : ta * td - tb * tc = 1)
    (hq : ta ^ (2 * k) ≡ ta [ZMOD tc]) :
    ∃ t1 t2 z pk : ℤ, up (-t1) * block tb tc (ta-td) z pk * up (-t2) = !![ta,tb;tc,td] := by
  set M : Mat ℤ := !![ta, tb; tc, td]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set u := cheb (ta + td) (k' + 1)
  set upv := cheb (ta + td) k'
  set pk := ta * u - upv
  set sk := td * u - upv
  set t := pk + sk
  have hMk : M ^ (k' + 1) = !![pk, tb * u; tc * u, sk] := pow_cheb hdet k'
  have hdetMk : pk * sk - tb * tc * u * u = 1 := by
    have h1 : (M ^ (k' + 1)).det = 1 := by rw [Matrix.det_pow, show M.det = 1 by simp [M, hdet], one_pow]
    rw [hMk, Matrix.det_fin_two_of] at h1; linear_combination h1
  set a2k := pk * pk + tb * tc * u * u
  set d2k := sk * sk + tb * tc * u * u
  have hM2k : M ^ (2 * (k' + 1)) = !![a2k, tb * u * t; tc * u * t, d2k] := by
    rw [two_mul, pow_add, hMk, mm]; apply m2 <;> dsimp [a2k, d2k, t] <;> ring
  have hdet2k : a2k * d2k - tb * tc * u * u * t * t = 1 := by
    dsimp [a2k, d2k, t]; linear_combination (pk * sk - tb * tc * u * u + 1) * hdetMk
  have hδ : (ta-td)*u = pk-sk := by dsimp [pk,sk]; ring
  set x1 := (ta-td)*pk+2*tb*tc*u
  set x2 := -(ta-td)*sk+2*tb*tc*u
  have ha1 : 1 + x1 * u = a2k := by dsimp [x1,a2k]; linear_combination -hdetMk + pk*hδ
  have hd1 : 1 + x2 * u = d2k := by dsimp [x2,d2k]; linear_combination -hdetMk - sk*hδ
  have hs1 : x1 + x2 + u * (x1 * x2 - tb * t * t * tc) = 0 := by
    by_cases hu : u = 0
    · dsimp [x1, x2]; rw [hu] at hδ ⊢; linear_combination -(ta-td)*hδ
    · apply mul_left_cancel₀ hu; rw [mul_zero]
      linear_combination (1 + x2 * u) * ha1 + a2k * hd1 + hdet2k
  have ha2 : 1 + (-pk) * t = -a2k := by dsimp [a2k, t]; linear_combination -hdetMk
  have hd2 : 1 + (-sk) * t = -d2k := by dsimp [d2k, t]; linear_combination -hdetMk
  have hs2 : (-pk) + (-sk) + t * ((-pk) * (-sk) - (-tb) * (-tc * u * u)) = 0 := by
    dsimp [t]; linear_combination t * hdetMk
  set A1 : Mat ℤ := !![a2k, tb * u * u * t * t; tc, d2k]
  set B1 : Mat ℤ := !![a2k, tb * t * t; tc * u * u, d2k]
  set B1T : Mat ℤ := !![a2k, tc * u * u; tb * t * t, d2k]
  set C1 : Mat ℤ := !![a2k, tb; tc * u * u * t * t, d2k]
  set C1T : Mat ℤ := !![a2k, tc * u * u * t * t; tb, d2k]
  have hP1 : P x1 (tb * t * t) tc x2 u = A1 * B1T := by
    rw [P_hit hs1, ha1, hd1]; congr 1 <;> (apply m2 <;> ring)
  have hP2 : P (-pk) (-tb) (-tc * u * u) (-sk) t = B1 * C1T := by
    rw [P_hit hs2, ha2, hd2]; simp only [B1, C1T, mm]; apply m2 <;> ring
  have hJJ : (J : Mat ℤ) * Ji = 1 := by simp only [J, Ji, mm, m1]; apply m2 <;> ring
  have hA1 : P x1 (tb * t * t) tc x2 u * (Ji * P (-pk) (-tb) (-tc * u * u) (-sk) t * J) * C1 = A1 := by
    rw [hP1, hP2]
    have hsp : Ji * (B1 * C1T) * J = (Ji * B1 * J) * (Ji * C1T * J) := by
      calc Ji * (B1 * C1T) * J = Ji * B1 * (1 : Mat ℤ) * C1T * J := by simp [Matrix.mul_assoc]
        _ = Ji * B1 * (J * Ji) * C1T * J := by rw [hJJ]
        _ = (Ji * B1 * J) * (Ji * C1T * J) := by simp [Matrix.mul_assoc]
    rw [hsp]
    have hB := adj_mul (show a2k * d2k - tb * t * t * (tc * u * u) = 1 by linear_combination hdet2k)
    have hC := mul_adj (show a2k * d2k - tb * (tc * u * u * t * t) = 1 by linear_combination hdet2k)
    calc A1 * B1T * ((Ji * B1 * J) * (Ji * C1T * J)) * C1
        = A1 * (B1T * (Ji * B1 * J)) * ((Ji * C1T * J) * C1) := by simp [Matrix.mul_assoc]
      _ = A1 := by rw [hB, hC, Matrix.mul_one, Matrix.mul_one]
  have h00 : (M ^ (2 * (k' + 1))) 0 0 = a2k := by rw [hM2k]; rfl
  obtain ⟨z,hz⟩ := kill hp hb hc hdet hdiv (show (M ^ (k' + 1)) 1 0 = tc*u by rw [hMk]; rfl)
  let x8 := z*x2
  let x9 := z*x1
  have hx9 : a2k = 1 + x9*tb := by rw [← ha1, hz]; unfold x9; ring
  have hx8 : d2k = 1 + x8*tb := by rw [← hd1, hz]; unfold x8; ring
  have hC1 : C1 = lo x8 * up tb * lo x9 := by
    have h21 : tc * u * u * t * t = x8 + x9 + x8 * x9 * tb :=
      mul_left_cancel₀ htb (by linear_combination -hdet2k + d2k * hx9 + (1 + x9 * tb) * hx8)
    simp only [C1, lo, up, mm]; apply m2 <;> linarith
  have ha_tc : a2k ≡ ta [ZMOD tc] := (h00 ▸ pow_mod_c ta tb tc td (2 * (k' + 1))).trans hq
  obtain ⟨t1, ht1⟩ : ∃ t1, a2k = ta + t1 * tc := by
    rcases Int.modEq_iff_dvd.mp ha_tc.symm with ⟨r, hr⟩; exact ⟨r, by linarith⟩
  let r := tb*u*u*t*t - t1*d2k
  let t2 := td*r - tb*d2k
  have hr : ta*d2k-tc*r = 1 := by unfold r; linear_combination hdet2k - d2k*ht1
  have eq : up (-t1) * A1 = M * up t2 := by
    simp only [up, M, A1, mm]
    apply m2
    · linear_combination ht1
    · have hs : ta*t2+tb = r := by unfold t2; linear_combination r*hdet - tb*hr
      unfold r at hs
      linear_combination -hs
    · ring
    · unfold t2; linear_combination -d2k*hdet + td*hr
  refine ⟨t1, t2, z, pk, ?_⟩
  have hs : pk - (ta-td)*u = sk := by linarith only [hδ]
  unfold block
  dsimp only
  rw [← hz, hs]
  change up (-t1) * (_ * (lo x8 * up tb * lo x9)) * up (-t2) = M
  rw [← hC1, hA1, eq, Matrix.mul_assoc, up_add, add_neg_cancel, up_zero, Matrix.mul_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L436-L493 (via LTS Wiki)
private lemma surj (A : Mat ℤ) (hA : A.det = 1) : ∃ v : Fin 9 → ℤ, F v = A := by
  set a := A 0 0; set b := A 0 1; set c := A 1 0; set d := A 1 1
  have hdetA : a * d - b * c = 1 := by rwa [Matrix.det_fin_two] at hA
  set w0 : ℤ := if a % 2 = 0 then 3 else 0
  set a0 := a + w0 * c; set b0 := b + w0 * d
  have hodd : a0 % 2 ≠ 0 := by
    by_cases ha : a % 2 = 0
    · simp only [a0, w0, ha, ite_true]
      have : c % 2 ≠ 0 := fun hc => by
        have h2 : (2 : ℤ) ∣ a * d - b * c := ⟨(a / 2) * d - b * (c / 2), by
          have : a = 2 * (a / 2) := by omega
          have : c = 2 * (c / 2) := by omega
          linear_combination d * ‹a = _› - b * ‹c = _›⟩
        rw [hdetA] at h2; rcases h2 with ⟨r, hr⟩; omega
      omega
    · simp [a0, w0, ha]
  have hd0 : a0 * d - b0 * c = 1 := by dsimp [a0, b0]; linear_combination hdetA
  obtain ⟨q, t0, hqp, hq4, hqeq⟩ := prime_q hodd hd0
  set d1 := d + t0 * b0
  have hd1 : a0 * d1 - b0 * q = 1 := by dsimp [d1]; linear_combination hd0 - b0 * hqeq
  obtain ⟨p,u0,ε,k,hpp,_,hqp',hpeq,hε,hk,hdiv,hmq⟩ := choose_p_k hodd hqp hq4 hd1
  set d2 := d1 + u0 * q
  have hd2 : a0 * d2 - p * q = 1 := by dsimp [d2]; linear_combination hd1 - q * hpeq
  have hA2 : lo t0 * up w0 * A * up u0 = !![a0, (p : ℤ); (q : ℤ), d2] := by
    rw [Matrix.eta_fin_two A]; simp only [lo, up, mm]
    apply m2
    · dsimp [a0]; ring
    · dsimp [a0, b0] at hpeq; linear_combination -hpeq
    · dsimp [a0] at hqeq; linear_combination -hqeq
    · dsimp [a0, b0, d1, d2]; linear_combination -u0 * hqeq
  set ta := ε * a0; set tb := ε * p; set tc := ε * q; set td := ε * d2
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  have hdetM : ta * td - tb * tc = 1 := by
    dsimp [ta, tb, tc, td]; linear_combination hd2 + (a0 * d2 - p * q) * hε2
  have htb : tb ≠ 0 := by dsimp [tb]; rcases hε with rfl | rfl <;> omega
  have hb : tb = p ∨ tb = -(p:ℤ) := by rcases hε with h | h <;> simp [tb,h]
  have hc : (tc : ZMod p) ≠ 0 := by
    have hq : (q : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hqp.pos hqp'
    rcases hε with h | h <;> simp [tc,h,hq]
  obtain ⟨t1,t2,z,pk,hdec⟩ := decomp hk htb hpp hb hc hdiv hdetM hmq
  obtain ⟨s,hs⟩ := sign_sw (w := w0) hε (by unfold w0; split <;> simp)
  refine ⟨![s,-t0,-t1,tb,tc,ta-td,z,pk,-t2-u0], ?_⟩
  change switch s * lo (-t0) * (up (-t1) * block tb tc (ta-td) z pk * up (-t2-u0)) = A
  have hsp : up (-t2-u0) = up (-t2) * up (-u0) := by rw [up_add, sub_eq_add_neg]
  have hM : (!![ta, tb; tc, td] : Mat ℤ) = ε • (lo t0 * up w0 * A * up u0) := by
    rw [hA2]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hs, hsp, ← Matrix.mul_assoc _ (up (-t2)), hdec, hM]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hε2, one_smul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (lo (-t0)) (lo t0), lo_add, neg_add_cancel, lo_zero, Matrix.one_mul,
    ← Matrix.mul_assoc (up (-w0)) (up w0), up_add, neg_add_cancel, up_zero, Matrix.one_mul,
    up_add, add_neg_cancel, up_zero, Matrix.mul_one]

end OMA_mo504574

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/mo-504574.lean#L497-L506 (via LTS Wiki)
theorem OMA_mo504574.nine : ∃ f, OMA.S_mo_504574.Parametrizes 9 f := by
  refine ⟨fun i j => OMA_mo504574.F MvPolynomial.X i j, ?_⟩
  have hev : ∀ x : Fin 9 → ℤ,
      (fun i j => MvPolynomial.eval x (OMA_mo504574.F MvPolynomial.X i j)) = OMA_mo504574.F x := fun x => by
    change (OMA_mo504574.F MvPolynomial.X).map (MvPolynomial.eval x) = _
    rw [OMA_mo504574.map_F]; congr 1; ext k; exact MvPolynomial.eval_X k
  ext A
  simp only [Set.mem_range]
  exact ⟨fun ⟨x, hx⟩ => hx ▸ hev x ▸ OMA_mo504574.det_F x,
    fun hA => let ⟨v, hv⟩ := OMA_mo504574.surj A hA; ⟨v, by rw [hev, hv]⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_504574.main := by
  obtain ⟨f,hf⟩ := OMA_mo504574.nine
  exact ⟨9,f,by decide,hf⟩
