import OMAStatements.S_oeis_a387060

/-!
Reduction oeis-a387060.R2. Credit: @woud420

The first task is finite. The other two are orbit avoidance questions,
split according to the relative signs of two square roots. They use no
primality predicates. In computations one can reduce both coordinates
modulo (c+1)(c-1) after every iteration.

The seed is the fourth trace of a reciprocal pair with sum -1/13.
The cubic step triples its exponent. The general Lucas-Lehmer method
for these numbers is due to Berrizbeitia and Berry (1999),
https://doi.org/10.1090/S0002-9939-99-04786-3.
Here explicit periods of order 13 give the signs for both neighbors.
Combining these signs gives just four targets for the shorter trace.
-/

namespace OMA.R_oeis_a387060_R2

def H1 : Prop :=
  ∀ k : ℕ, 3 < k → k ≤ 30000 → k % 6 = 3 →
    ¬ (Nat.Prime (16*3^k + 1) ∧ Nat.Prime (16*3^k - 1))

def H2 : Prop :=
  ∀ k : ℕ, 30000 < k → k % 6 = 3 →
    let c : ℤ := 16*3^k
    let t : ℤ := 4*3^((k+1)/2)
    let z := ((fun z : ℤ × ℤ => (z.1^3 - 3*z.1*z.2^2, z.2^3))^[k-1]) (56447,28561)
    ∀ v : ℤ, (v = 1 ∨ v = -1) →
      ¬ (c+1)*(c-1) ∣ 2*z.1 - v*(t*(c+1) - (c-1))*z.2

def H3 : Prop :=
  ∀ k : ℕ, 30000 < k → k % 6 = 3 →
    let c : ℤ := 16*3^k
    let t : ℤ := 4*3^((k+1)/2)
    let z := ((fun z : ℤ × ℤ => (z.1^3 - 3*z.1*z.2^2, z.2^3))^[k-1]) (56447,28561)
    ∀ v : ℤ, (v = 1 ∨ v = -1) →
      ¬ (c+1)*(c-1) ∣ 2*z.1 - v*(t*(c+1) + (c-1))*z.2

lemma getRoot (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ)
    [NeZero n] (hn : (n : K) ≠ 0) : ∃ z : K, IsPrimitiveRoot z n := by
  let _ : NeZero (n : K) := ⟨hn⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ (Polynomial.degree_cyclotomic_pos n K (NeZero.pos _)).ne.symm
  exact ⟨z, Polynomial.isRoot_cyclotomic_iff.mp hz⟩

/- Cubic periods and the quadratic Gauss sum at a primitive 13th root. -/
set_option maxHeartbeats 1800000 in
lemma signedTrace {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [IsAlgClosed K] [CharP K p] {d : ℕ}
    (hc : (p = 2*(3*d)+1 ∧ p % 13 = 4 ∧ p % 3 = 1) ∨
          (2*(3*d) = p+1 ∧ p % 13 = 2 ∧ p % 3 = 2)) :
    ∃ a b : K, a*b = 1 ∧ 13 * (a+b) = -1 ∧ a^d+b^d = ↑(2*(3*d) : ℕ) := by
  have hp : p.Prime := Fact.out
  have h₁₃ : (13 : K) ≠ 0 := by
    have h : ¬ p ∣ 13 := fun h => by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp h with h | h <;> omega
    exact_mod_cast mt (CharP.cast_eq_zero_iff K p 13).mp h
  have h₃ : (3 : K) ≠ 0 := by
    have h : ¬ p ∣ 3 := fun h => by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h with h | h <;> omega
    exact_mod_cast mt (CharP.cast_eq_zero_iff K p 3).mp h
  obtain ⟨t,ht⟩ := getRoot K 13 (by simpa using h₁₃)
  obtain ⟨w,hw⟩ := getRoot K 3 (by simpa using h₃)
  have h13 := h₁₃
  obtain ⟨X, eX⟩ : ∃ x : K, x = t + t^5 + t^8 + t^12 := ⟨_,rfl⟩
  obtain ⟨Y, eY⟩ : ∃ x : K, x = t^2 + t^3 + t^10 + t^11 := ⟨_,rfl⟩
  obtain ⟨Z, eZ⟩ : ∃ x : K, x = t^4 + t^6 + t^7 + t^9 := ⟨_,rfl⟩
  obtain ⟨A, eA⟩ : ∃ x : K, x = X + w * Y + w^2 * Z := ⟨_,rfl⟩
  obtain ⟨B, eB⟩ : ∃ x : K, x = X + w^2 * Y + w * Z := ⟨_,rfl⟩
  obtain ⟨gauss, egauss⟩ : ∃ x : K, x = t^1+t^3+t^4+t^9+t^10+t^12-(t^2+t^5+t^6+t^7+t^8+t^11) := ⟨_,rfl⟩
  have period_sum : X + Y + Z = -1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (ht.ne_one (by decide)))
    rw [eX,eY,eZ]
    linear_combination ht.pow_eq_one
  have period_pairs : X * Y + Y * Z + Z * X = -4 := by
    have h := period_sum
    rw [eX,eY,eZ] at h
    rw [eX,eY,eZ]
    linear_combination (t^11 + 2*t^7 + t^3 - 4*t + 4) * h
  have period_cubic : X ^ 3 + X ^ 2 - 4 * X + 1 = 0 := by
    have h := period_sum
    rw [eX,eY,eZ] at h
    rw [eX]
    linear_combination (t^24 - t^23 + 3*t^20 - 3*t^19 + 3*t^17 - 3*t^15 + 9*t^13 - 7*t^12 - t^11 + 2*t^10 + 6*t^9 - 7*t^8 + t^7 + 6*t^6 - 4*t^5 - t^4 + 5*t^2 - 5*t + 1) * h
  have omegaEq : w^2 + w + 1 = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hw.ne_one (by decide)))
    linear_combination hw.pow_eq_one
  have prodAB : A * B = 13 := by
    rw [eA,eB]
    linear_combination (X + Y + Z - 1) * period_sum - 3 * period_pairs +
      (X * (Y + Z) + (w^2 - w + 1) * Y * Z + (w - 1) * (Y ^ 2 + Z ^ 2)) * omegaEq
  have cubesAB : A ^ 3 + B ^ 3 = -65 := by
    have hab : A + B = 3 * X + 1 := by
      rw [eA,eB]
      linear_combination (Y + Z) * omegaEq - period_sum
    calc
      _ = (A + B)^3 - 3 * (A * B) * (A + B) := by ring
      _ = -65 := by rw [hab, prodAB]; linear_combination 27 * period_cubic
  have ratioTrace : (A / B)^3 * (B / A)^3 = 1 ∧
      13 * ((A / B)^3 + (B / A)^3) = -1 := by
    have he := prodAB
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp (he ▸ h13 : A * B ≠ 0)
    constructor
    · rw [← mul_pow, div_mul_div_comm, mul_comm B, div_self (mul_ne_zero ha hb), one_pow]
    · field_simp
      linear_combination 13 * (A ^ 3 + B ^ 3 - 65) * cubesAB -
        25 * ((A * B)^2 + 13 * A * B + 169) * he
  have cycle2 (h : p % 13 = 2) : X ^ p = Y ∧ Y ^ p = Z ∧ Z ^ p = X := by
    have e : t ^ p = t ^ 2 := (pow_eq_pow_mod p ht.pow_eq_one).trans (by rw [h])
    have f (j : ℕ) : (t ^ j)^p = t ^ (2 * j % 13) := by
      rw [← pow_mul, mul_comm, pow_mul, e, ← pow_mul]
      exact pow_eq_pow_mod _ ht.pow_eq_one
    rw [eX,eY,eZ]
    simp only [add_pow_char, f, e]
    norm_num
    (repeat' apply And.intro) <;> ring
  have cycle4 (h : p % 13 = 4) : X ^ p = Z ∧ Y ^ p = X ∧ Z ^ p = Y := by
    have e : t ^ p = t ^ 4 := (pow_eq_pow_mod p ht.pow_eq_one).trans (by rw [h])
    have f (j : ℕ) : (t ^ j)^p = t ^ (4 * j % 13) := by
      rw [← pow_mul, mul_comm, pow_mul, e, ← pow_mul]
      exact pow_eq_pow_mod _ ht.pow_eq_one
    rw [eX,eY,eZ]
    simp only [add_pow_char, f, e]
    norm_num
    (repeat' apply And.intro) <;> ring
  have action4 (h : p % 13 = 4) (h' : p % 3 = 1) : A ^ p = w * A ∧ B ^ p = w^2 * B := by
    obtain ⟨hx,hy,hz⟩ := cycle4 h
    have e : w ^ p = w := (pow_eq_pow_mod p hw.pow_eq_one).trans (by rw [h',pow_one])
    have f : (w^2)^p = w^2 := by rw [← pow_mul, mul_comm, pow_mul,e]
    rw [eA,eB]
    simp only [add_pow_char, mul_pow, hx, hy, hz, e, f]
    constructor
    · linear_combination -Z * hw.pow_eq_one
    · linear_combination -(w * Y + Z) * hw.pow_eq_one
  have action2 (h : p % 13 = 2) (h' : p % 3 = 2) : A ^ p = w * B ∧ B ^ p = w^2 * A := by
    obtain ⟨hx,hy,hz⟩ := cycle2 h
    have e : w ^ p = w^2 := (pow_eq_pow_mod p hw.pow_eq_one).trans (by rw [h'])
    have f : (w^2)^p = w := by
      rw [← pow_mul, mul_comm, pow_mul,e]
      linear_combination w * hw.pow_eq_one
    rw [eA,eB]
    simp only [add_pow_char, mul_pow, hx, hy, hz, e, f]
    constructor
    · linear_combination -Y * hw.pow_eq_one
    · linear_combination -(Y + w * Z) * hw.pow_eq_one
  have gsquare : gauss ^ 2 = 13 := by
    have h := period_sum
    rw [eX,eY,eZ] at h
    rw [egauss]
    linear_combination (1*t^12 - 3*t^11 + 5*t^10 - 3*t^9 - 3*t^8 + 5*t^7 - 3*t^6 - 3*t^5 + 5*t^4 - 3*t^3 + 1*t^2 + 13*t^1 - 13*t^0) * h
  have g2 (h : p%13 = 2) : gauss ^ p = -gauss := by
    have e : t ^ p = t ^ 2 := (pow_eq_pow_mod p ht.pow_eq_one).trans (by rw [h])
    have f (j : ℕ) : (t ^ j)^p = t ^ (2 * j % 13) := by
      rw [← pow_mul, mul_comm, pow_mul, e, ← pow_mul]
      exact pow_eq_pow_mod _ ht.pow_eq_one
    rw [egauss]
    simp only [sub_pow_char, add_pow_char, f]
    norm_num
    ring
  have g4 (h : p%13 = 4) : gauss ^ p = gauss := by
    have e : t ^ p = t ^ 4 := (pow_eq_pow_mod p ht.pow_eq_one).trans (by rw [h])
    have f (j : ℕ) : (t ^ j)^p = t ^ (4 * j % 13) := by
      rw [← pow_mul, mul_comm, pow_mul, e, ← pow_mul]
      exact pow_eq_pow_mod _ ht.pow_eq_one
    rw [egauss]
    simp only [sub_pow_char, add_pow_char, f]
    norm_num
    ring
  have halfRatio : (A / B)^(3*d) + (B / A)^(3*d) = ↑(2*(3*d) : ℕ) := by
    have he := prodAB
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp (he ▸ h13 : A * B ≠ 0)
    have hg : gauss ≠ 0 := fun h => h13 (by rw [← gsquare,h]; ring)
    have hsq : (A / gauss)^2 = A / B := by
      rw [div_pow,gsquare,← he]
      field_simp
    have inv : (A / B)^(3*d) * (B / A)^(3*d) = 1 := by
      rw [← mul_pow, div_mul_div_comm, mul_comm B, div_self (mul_ne_zero ha hb), one_pow]
    have cp := CharP.cast_eq_zero K p
    rcases hc with ⟨h,h1,h2⟩|⟨h,h1,h2⟩
    · have hA := (action4 h1 h2).1
      have u : (A / B)^(3*d) = w := by
        rw [← hsq, ← pow_mul]
        apply mul_right_cancel₀ (div_ne_zero ha hg)
        rw [← pow_succ,← h,div_pow,hA,g4 h1,mul_div_assoc]
      rw [u] at inv
      have v : (B / A)^(3*d) = w^2 := by
        apply mul_left_cancel₀ (hw.ne_zero (by decide))
        rw [inv,mul_comm w,← pow_succ,hw.pow_eq_one]
      rw [h,Nat.cast_add,Nat.cast_one] at cp
      rw [u,v]
      linear_combination omegaEq - cp
    · have hA := (action2 h1 h2).1
      have u : (A / B)^(3*d) = -w := by
        rw [← hsq, ← pow_mul,h,div_pow,pow_succ,pow_succ,hA,g2 h1]
        rw [neg_mul, ← sq, gsquare, ← he]
        field_simp
      rw [u] at inv
      have v : (B / A)^(3*d) = -(w^2) := by
        apply mul_left_cancel₀ (neg_ne_zero.mpr (hw.ne_zero (by decide)))
        rw [inv,neg_mul_neg,mul_comm w,← pow_succ,hw.pow_eq_one]
      rw [u,v,h,Nat.cast_add,Nat.cast_one,cp]
      linear_combination -omegaEq
  obtain ⟨hab,hs⟩ := ratioTrace
  refine ⟨_,_,hab,hs,?_⟩
  rw [← pow_mul, ← pow_mul]
  exact halfRatio

/-- Two trace doublings give (56447,28561). Each subsequent step
triples the exponent while keeping an integral numerator and denominator. -/
lemma short_dvd {n p : ℕ} (hp : p.Prime)
    (hc : (p = 16*3^(n+1)+1 ∧ p%13 = 4 ∧ p%3 = 1) ∨
          (16*3^(n+1) = p+1 ∧ p%13 = 2 ∧ p%3 = 2)) :
    let z := ((fun z : ℤ × ℤ => (z.1^3 - 3*z.1*z.2^2, z.2^3))^[n]) (56447,28561)
    (p : ℤ) ∣ z.1^2 - (↑(16*3^(n+1) : ℕ) + 2) * z.2^2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := (fun z : ℤ × ℤ => (z.1^3 - 3*z.1*z.2^2, z.2^3))
  let seed : ℤ × ℤ := (56447,28561)
  rw [show 16*3^(n+1) = 2*(3*(8*3^n)) by ring] at hc ⊢
  obtain ⟨a,b,hab,hs,ht⟩ := signedTrace (AlgebraicClosure (ZMod p)) hc
  have rep (i : ℕ) :
      let z := f^[i] seed
      (z.1 : (AlgebraicClosure (ZMod p))) = z.2 * (a^(4*3^i) + b^(4*3^i)) := by
    induction i with
    | zero =>
      have g (x y : (AlgebraicClosure (ZMod p))) (h : x*y=1) : x^2+y^2 = (x+y)^2-2 := by
        linear_combination -2*h
      have h1 := g a b hab
      have h2 := g (a^2) (b^2) (by rw [← mul_pow,hab,one_pow])
      norm_num only [Function.iterate_zero_apply, seed, pow_zero, mul_one, Int.cast_ofNat]
      rw [show (4:ℕ) = 2*2 by decide, pow_mul, pow_mul b, h2, h1]
      linear_combination (1 - 13*(a+b)) * ((13*(a+b))^2 - 675) * hs
    | succ i ih =>
      let z := f^[i] seed
      let x := a^(4*3^i)
      let y := b^(4*3^i)
      have xy : x*y = 1 := by unfold x y; rw [← mul_pow,hab,one_pow]
      change (z.1 : (AlgebraicClosure (ZMod p))) = z.2 * (x+y) at ih
      rw [Function.iterate_succ_apply',pow_succ 3 i,← mul_assoc,pow_mul a,pow_mul b]
      change (↑(z.1^3-3*z.1*z.2^2 : ℤ) : (AlgebraicClosure (ZMod p))) = ↑(z.2^3 : ℤ) * (x^3+y^3)
      push_cast
      rw [ih]
      linear_combination 3*(z.2 : (AlgebraicClosure (ZMod p)))^3*(x+y)*xy
  let z := f^[n] seed
  let x := a^(4*3^n)
  let y := b^(4*3^n)
  have xy : x*y = 1 := by unfold x y; rw [← mul_pow,hab,one_pow]
  have h : x^2+y^2 = ↑(2*(3*(8*3^n)) : ℕ) := by
    unfold x y
    rw [← pow_mul,← pow_mul,show 4*3^n*2 = 8*3^n by ring,ht]
  have hz : (z.1 : (AlgebraicClosure (ZMod p))) = z.2 * (x+y) := rep n
  change (p:ℤ) ∣ z.1^2 - (↑(2*(3*(8*3^n)) : ℕ) + 2)*z.2^2
  rw [← CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod p)) p]
  push_cast at h ⊢
  rw [hz]
  linear_combination (z.2 : (AlgebraicClosure (ZMod p)))^2 * (h + 2*xy)

lemma splitSign {x y d : ℤ} (hp : Prime d) (h : d ∣ x^2-y^2) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ d ∣ x-e*y := by
  rw [sq_sub_sq,hp.dvd_mul] at h
  rcases h with h|h
  · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  · exact ⟨1, Or.inl rfl, by simpa using h⟩

lemma combineSigns (x y c t u v : ℤ)
    (he : IsCoprime (c+1) (c-1))
    (h1 : c+1 ∣ x-u*y) (h2 : c-1 ∣ x-v*(t*y)) :
    (c+1)*(c-1) ∣ 2*x - (v*t*(c+1)-u*(c-1))*y := by
  apply he.mul_dvd
  · obtain ⟨d,hd⟩ := h1
    exact ⟨2*d + (u-v*t)*y,by linear_combination 2*hd⟩
  · obtain ⟨d,hd⟩ := h2
    exact ⟨2*d + (u-v*t)*y,by linear_combination 2*hd⟩

theorem lower (k : ℕ) : 16 ≤ (16*3^k) :=
  Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^k)

theorem cycle {p : ℕ} (k : ℕ) (h : 3^12 ≡ 1 [MOD p]) :
    (16*3^k) ≡ (16*3^(k%12)) [MOD p] := by
  have h' := (h.pow (k/12)).mul_left (16*3^(k%12))
  rw [one_pow,mul_one,mul_assoc,← pow_mul,← pow_add,Nat.mod_add_div] at h'
  exact h'

theorem forbidden {k p : ℕ} (ht : ((16*3^k+1).Prime ∧ (16*3^k-1).Prime)) (hp : 1 < p) (hp' : p < 15)
    (hh : 3^12 ≡ 1 [MOD p]) :
    (16*3^(k%12)) % p ≠ 1 ∧ ((16*3^(k%12))+1) % p ≠ 0 := by
  have lo := lower k
  constructor
  · intro h
    have he : 1 ≡ (16*3^k) [MOD p] := by
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt hp,show (16*3^k) % p = (16*3^(k%12)) % p from cycle k hh,h]
    have hd := (Nat.modEq_iff_dvd' (by omega : 1 ≤ (16*3^k))).mp he
    rcases (Nat.dvd_prime ht.2).mp hd with h|h <;> omega
  · intro h
    have he := (cycle k hh).add_right 1
    have hd := Nat.dvd_of_mod_eq_zero (show ((16*3^k)+1)%p = 0 from Eq.trans he h)
    rcases (Nat.dvd_prime ht.1).mp hd with h|h <;> omega

theorem residue {k : ℕ} (ht : ((16*3^k+1).Prime ∧ (16*3^k-1).Prime)) : k % 6 = 3 := by
  have hf := forbidden ht (p:=5) (by decide) (by decide) (by decide)
  have hg := forbidden ht (p:=7) (by decide) (by decide) (by decide)
  have hh := forbidden ht (p:=13) (by decide) (by decide) (by decide)
  generalize hx : k%12 = x at *
  have h : x < 12 := by omega
  have hc : ∀ y : Fin 12,
      ((16*3^(y : ℕ)) % 5 ≠ 1 ∧ ((16*3^(y : ℕ))+1) % 5 ≠ 0) →
      ((16*3^(y : ℕ)) % 7 ≠ 1 ∧ ((16*3^(y : ℕ))+1) % 7 ≠ 0) →
      ((16*3^(y : ℕ)) % 13 ≠ 1 ∧ ((16*3^(y : ℕ))+1) % 13 ≠ 0) → y.val % 6 = 3 := by decide
  have : x%6 = 3 := hc ⟨x,h⟩ hf hg hh
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a387060.main := by
  intro finite same opposite
  ext k
  change ((16*3^k+1).Prime ∧ (16*3^k-1).Prime) ↔ k = 3
  constructor
  · intro twins
    have h := residue twins
    by_contra hn
    have big : 30000 < k := by
      by_contra! small
      exact finite k (by omega) small h twins
    have same' := same k big h
    have opp' := opposite k big h
    have hk : 3 ≤ k := by omega
    have he : 3^k % 13 = 1 := by
      obtain ⟨i,rfl⟩ := (show 3 ∣ k by omega)
      rw [pow_mul,Nat.pow_mod]
      norm_num
    have hd : 3^k % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
    have hl : 27 ≤ 3^k := Nat.pow_le_pow_right (by decide : 0 < 3) hk
    obtain _|n := k
    · omega
    let c : ℤ := 16*3^(n+1)
    let t : ℤ := 4*3^((n+1+1)/2)
    let z := ((fun z : ℤ × ℤ => (z.1^3 - 3*z.1*z.2^2, z.2^3))^[n]) (56447,28561)
    let d : ℤ := 8*3^(n+1)
    have dc : c = 2*d := by unfold c d; ring
    have tt : t^2 = 3*c := by
      unfold t c
      rw [mul_pow,← pow_mul,show (n+1+1)/2*2=n+1+1 by omega]
      ring
    have cop : IsCoprime (c+1) (c-1) := by
      refine ⟨1-d,d,?_⟩
      rw [dc]
      ring
    have pm : (↑(16*3^(n+1)-1 : ℕ) : ℤ) = c-1 := by
      rw [Int.natCast_sub (by omega)]
      unfold c
      push_cast
      rfl
    have pp : (↑(16*3^(n+1)+1 : ℕ) : ℤ) = c+1 := by
      unfold c
      push_cast
      rfl
    obtain ⟨hp,hq⟩ := twins
    have hp' := Nat.prime_iff_prime_int.mp hp
    have hq' := Nat.prime_iff_prime_int.mp hq
    have e := short_dvd (n:=n) hp (Or.inl ⟨rfl, by omega, by omega⟩)
    have f := short_dvd (n:=n) hq (Or.inr ⟨by omega, by omega, by omega⟩)
    rw [pp] at e hp'
    rw [pm] at f hq'
    obtain ⟨a,ha⟩ := e
    obtain ⟨b,hb⟩ := f
    push_cast at ha hb
    change z.1^2 - (c+2)*z.2^2 = (c+1)*a at ha
    change z.1^2 - (c+2)*z.2^2 = (c-1)*b at hb
    have up : c+1 ∣ z.1^2-z.2^2 := ⟨a+z.2^2, by linear_combination ha⟩
    have dn : c-1 ∣ z.1^2-(t*z.2)^2 :=
      ⟨b-2*z.2^2, by linear_combination hb - z.2^2*tt⟩
    obtain ⟨u,hu,hu'⟩ := splitSign hp' up
    obtain ⟨v,hv,hv'⟩ := splitSign hq' dn
    have hh := combineSigns _ _ _ _ _ _ cop hu' hv'
    have hsign : u = v ∨ u = -v := by omega
    rcases hsign with s|s
    · subst u
      apply same' v hv
      change (c+1)*(c-1) ∣ 2*z.1 - v*(t*(c+1)-(c-1))*z.2
      convert hh using 1
      ring
    · subst u
      apply opp' v hv
      change (c+1)*(c-1) ∣ 2*z.1 - v*(t*(c+1)+(c-1))*z.2
      convert hh using 1
      ring
  · rintro rfl
    norm_num

end OMA.R_oeis_a387060_R2
