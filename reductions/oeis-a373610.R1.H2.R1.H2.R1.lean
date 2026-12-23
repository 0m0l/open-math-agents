import OMAReductions.R_oeis_a373610_R1_H2_R1

/-!
Choose M = 6·3^a at the cube root scale. Along the unique matching
progression modulo M, an exceptional n forces a different prime above
√n in each residual n − Q(k) with k < √n/6. Indeed, maximizing a practical
divisor leaves a cofactor without small divisors, and the cubic bound
forces that cofactor to be prime. The two inputs ask for a short-product
prime count and a bounded check restricted to saturated products.
-/
namespace OMA.R_oeis_a373610_R1_H2_R1_H2_R1

open OMA.S_oeis_a373610 PracticalOctagonal Finset

/-- A non-practical multiple of an abundant practical base, up to four
times its cube, must have a prime cofactor larger than twice its practical part. -/
lemma obstruction {M x : ℕ} (hm : IsPractical M) (six : 6 ∣ M)
    (hx : 0 < x) (dvd : M ∣ x) (bound : x ≤ 4*M^3) (bad : ¬ IsPractical x) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ 2*x < p^2 := by
  classical
  let T := x.divisors.filter fun d => M ∣ d ∧ IsPractical d
  have mem : M ∈ T := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd,hx.ne'⟩,dvd_refl _,hm⟩
  let d := T.max' ⟨M,mem⟩
  have hd : d ∈ T := max'_mem T _
  have md : M ≤ d := le_max' T M mem
  obtain ⟨divs,hdm,pr⟩ := mem_filter.mp hd
  obtain ⟨p,hp⟩ := (Nat.mem_divisors.mp divs).1
  have dp := pr.1
  have pp : 0 < p := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hp; omega)
  have no : ∀ b : ℕ, b ∣ p → 2 ≤ b → 2*d < b := by
    intro b hb h2
    by_contra! h
    have mem' : d*b ∈ T := by
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hx.ne'⟩,
        dvd_trans hdm (dvd_mul_right _ _), practical_mul pr (by omega) ?_⟩
      · rw [hp]
        exact Nat.mul_dvd_mul_left d hb
      · have := abundant_base d dp (dvd_trans six hdm)
        omega
    have le : d*b ≤ d := le_max' T _ mem'
    nlinarith
  have two : 2 ≤ p := by
    by_contra! h
    apply bad
    rwa [hp, show p = 1 by omega, mul_one]
  have prime : p.Prime := by
    refine Nat.prime_def_le_sqrt.mpr ⟨two, ?_⟩
    intro b hb hs hdiv
    have gt := no b hdiv hb
    have bp := Nat.le_sqrt.mp hs
    have big : 4*M^2 < p := by nlinarith
    have := Nat.mul_lt_mul_of_pos_left big hm.1
    nlinarith [Nat.mul_le_mul_right p md]
  refine ⟨p,prime,⟨d,hp.trans (mul_comm _ _)⟩,?_⟩
  rw [hp]
  nlinarith [Nat.mul_lt_mul_of_pos_right (no p (dvd_refl _) two) pp]

lemma oct_eq (k : ℕ) : k * (3*k-2) + 2*k = 3*k^2 := by
  cases k with
  | zero => decide
  | succ k =>
    rw [show 3*(k+1)-2 = 3*k+1 by omega]
    ring

lemma distinct {i j p n : ℕ} (lt : i < j) (small : 6*j < p)
    (hj : j*(3*j-2) < n)
    (prime : p.Prime) (di : p ∣ n-i*(3*i-2)) (dj : p ∣ n-j*(3*j-2)) : False := by
  have eq : n-i*(3*i-2)-(n-j*(3*j-2)) = (j-i)*(3*(j+i)-2) := by
    have sub : (j-i)*(3*(j+i)-2) + i*(3*i-2) = j*(3*j-2) := by
      have h := oct_eq i
      have t := oct_eq j
      generalize hu : j-i = u
      generalize hv : 3*(j+i)-2 = v
      have h₁ := congrArg (fun z : ℕ => z*v) (show u+i=j by omega)
      have h₂ := congrArg (fun z : ℕ => j*z) (show v+2=3*(j+i) by omega)
      have h₃ := congrArg (fun z : ℕ => i*z) (show v+2=3*(j+i) by omega)
      nlinarith
    omega
  have dv := Nat.dvd_sub di dj
  rw [eq] at dv
  rcases prime.dvd_mul.mp dv with h|h
  · have := Nat.le_of_dvd (by omega) h
    omega
  · have := Nat.le_of_dvd (by omega) h
    omega

/-- The bounded part only needs attention if there are at least L distinct
large prime factors. L < 128 implies n < (768M)^2 and 4M < 27·768². -/
def H1 : Prop :=
  ∀ n a r : ℕ, 4005819 < n → n % 5 ≠ 0 → n % 5 ≠ 1 →
    let M := 6*3^a
    4*M^3 < 27*n → n ≤ 4*M^3 → r < M → r*(3*r-2) ≡ n [MOD M] →
    let L := n.sqrt / (6*M)
    let P := ∏ j ∈ range L, (n - (r+j*M)*(3*(r+j*M)-2))
    L < 128 → L ≤ (P.primeFactors.filter fun p => n < p^2).card →
      ∃ k : ℕ, k*(3*k-2) < n ∧ IsPractical (n - k*(3*k-2))

/-- The long products must have fewer than L distinct primes exceeding √n. -/
def H2 : Prop :=
  ∀ n a r : ℕ, 4005819 < n → n % 5 ≠ 0 → n % 5 ≠ 1 →
    let M := 6*3^a
    4*M^3 < 27*n → n ≤ 4*M^3 → r < M → r*(3*r-2) ≡ n [MOD M] →
    let L := n.sqrt / (6*M)
    let P := ∏ j ∈ range L, (n - (r+j*M)*(3*(r+j*M)-2))
    128 ≤ L → (P.primeFactors.filter fun p => n < p^2).card < L

lemma scale (n : ℕ) (large : 4005819 < n) :
    ∃ a : ℕ, 4*(6*3^a)^3 < 27*n ∧ n ≤ 4*(6*3^a)^3 := by
  have ex : ∃ a : ℕ, n ≤ 4*(6*3^a)^3 := by
    refine ⟨n,?_⟩
    have := Nat.lt_pow_self (by decide : 1 < 3) (n := n)
    have := Nat.le_self_pow (by decide : 3 ≠ 0) (6*3^n)
    omega
  refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
  generalize he : Nat.find ex = a
  cases a with
  | zero => norm_num; omega
  | succ a =>
    have sm := Nat.find_min ex (show a < Nat.find ex by omega)
    rw [pow_succ 3]
    nlinarith

lemma matching (a n : ℕ) :
    ∃ r < 6*3^a, r*(3*r-2) ≡ n [MOD 6*3^a] := by
  have two : ∃ v : ℕ, v*(3*v-2) ≡ n [MOD 2] := by
    rcases Nat.mod_two_eq_zero_or_one n with h|h
    · exact ⟨0, show 0 = n%2 from h.symm⟩
    · exact ⟨1, show 1 = n%2 from h.symm⟩
  obtain ⟨v,hv⟩ := two
  obtain ⟨u,hu⟩ := root_three (a+1) n
  rw [show 6*3^a = 2*3^(a+1) by rw [pow_succ]; ring]
  exact combine_roots _ _ v u n ((by decide : Nat.Coprime 2 3).pow_right _) hv hu

lemma lift_index {n r M : ℕ} [NeZero M] (h : r*(3*r-2) ≡ n [MOD M]) (j : ℕ) :
    (r+j*M)*(3*(r+j*M)-2) ≡ n [MOD M] := by
  refine Nat.ModEq.trans ?_ h
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_index, cast_index]
  simp

set_option maxHeartbeats 1500000 in
lemma saturation {n M r : ℕ} (hm : IsPractical M) (six : 6 ∣ M)
    (exc : n ∈ S) (upper : n ≤ 4*M^3) (hr : r < M) (root : r*(3*r-2) ≡ n [MOD M]) :
    let L := n.sqrt / (6*M)
    let P := ∏ j ∈ range L, (n - (r+j*M)*(3*(r+j*M)-2))
    L ≤ (P.primeFactors.filter fun p => n < p^2).card := by
  classical
  let L := n.sqrt / (6*M)
  let k := fun j : ℕ => r+j*M
  let f := fun j : ℕ => n - k j * (3*k j-2)
  let P := ∏ j ∈ range L, f j
  change L ≤ (P.primeFactors.filter fun p => n < p^2).card
  have mp := hm.1
  let : NeZero M := ⟨mp.ne'⟩
  have small : ∀ j < L, 6*k j < n.sqrt := by
    intro j hj
    have t : 6*M*L ≤ n.sqrt := Nat.mul_div_le _ _
    unfold k
    nlinarith [Nat.mul_le_mul_right M (show j+1 ≤ L by omega)]
  have low : ∀ j < L, 2*(k j * (3*k j-2)) < n := by
    intro j hj
    have := Nat.mul_self_lt_mul_self (small j hj)
    nlinarith [Nat.sqrt_le n, oct_eq (k j)]
  have bp : ∀ j < L, ∃ p : ℕ, p.Prime ∧ p ∣ f j ∧ n < p^2 := by
    intro j hj
    have t : k j * (3*k j-2) < n := by have := low j hj; omega
    have hd : M ∣ f j := (Nat.modEq_iff_dvd' t.le).mp (lift_index root j)
    have bad : ¬ IsPractical (f j) := by
      intro pr
      exact exc.2 ⟨f j,k j,pr,(Nat.sub_add_cancel t.le).symm⟩
    obtain ⟨p,hp,dv,gt⟩ := obstruction hm six (Nat.sub_pos_of_lt t) hd
      ((Nat.sub_le _ _).trans upper) bad
    refine ⟨p,hp,dv,?_⟩
    have := low j hj
    omega
  choose! p hp dv gt using bp
  have pos : P ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    have := low j (mem_range.mp hj)
    unfold f
    omega
  have diff : ∀ i j, i < j → j < L → p i ≠ p j := by
    intro i j ij jl eq
    have il := ij.trans jl
    have sm := (small j jl).trans (Nat.sqrt_lt.mpr (by simpa [sq] using gt j jl))
    have less : k i < k j := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right ij mp) _
    have lj := low j jl
    have di : p j ∣ f i := eq ▸ dv i il
    exact distinct less sm (n := n) (by omega) (hp j jl) di (dv j jl)
  rw [← card_range L]
  apply card_le_card_of_injOn p
  · intro j hj
    have h := mem_range.mp hj
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp j h,dvd_trans (dv j h) (dvd_prod_of_mem f hj),pos⟩,gt j h⟩
  · intro i hi j hj eq
    rcases lt_trichotomy i j with lt|e|lt
    · exact False.elim (diff i j lt (mem_range.mp hj) eq)
    · exact e
    · exact False.elim (diff j i lt (mem_range.mp hi) eq.symm)

theorem main : H1 → H2 → OMA.R_oeis_a373610_R1_H2_R1.H2 := by
  intro bounded count n exc h0 h1
  by_contra! large
  obtain ⟨a,lower,upper⟩ := scale n large
  obtain ⟨r,hr,root⟩ := matching a n
  have pr : IsPractical (6*3^a) := by
    rw [show 6*3^a = 2*3^(a+1) by rw [pow_succ]; ring]
    exact practical_three _
  have sat := saturation pr (dvd_mul_right _ _) exc upper hr root
  rcases lt_or_ge (n.sqrt / (6*(6*3^a))) 128 with short|long
  · obtain ⟨k,lt,hk⟩ := bounded n a r large h0 h1 lower upper hr root short sat
    exact exc.2 ⟨_,k,hk,(Nat.sub_add_cancel lt.le).symm⟩
  · exact (count n a r large h0 h1 lower upper hr root long).not_ge sat

end OMA.R_oeis_a373610_R1_H2_R1_H2_R1
