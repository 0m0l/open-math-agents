import OMAReductions.R_oeis_a372916_R1

-- Reduction of oeis-a372916.R1.H2
-- Credit: @yxchen-leo
-- Model: gpt-6.3-astra
-- T repeats the private enumeration from the reduction by @para1lel.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/297652
-- See also: https://github.com/yxchen-leo/record-lattice-triangles
namespace OMA.R_oeis_a372916_R1_H2_R1

-- Count primitive directions in index 2n lattices, correcting for
-- rotations above 5 or 13. When D exhausts the split part there
-- are no further rotations. H is the lattice term and the number
-- of isosceles classes is bounded by the number of divisors of n^2.
def H1 : Prop :=
  let T : ℕ → ℕ := fun n : ℕ =>
      (((List.range n).flatMap fun i =>
        let p := i + 1
        (List.range (n+1)).flatMap fun q =>
          let g := Nat.gcd p q
          let u := p / g
          let v := q / g
          let d := 2*n / g
          let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
          let b := (v*a+d) / u
          (List.range (n / max u v + 1)).filterMap fun k =>
            let x := a + k*u
            let y := b + k*v
            if g ∣ 2*n ∧ x ≤ n ∧ y ≤ n then
              some ([p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·))
            else none).toFinset : Finset (List ℕ)).card
  let clean := fun n : ℕ => ∀ p ∈ n.primeFactors, p%4 ≠ 1
  let D := fun n : ℕ => if 5 ∣ n then 5 else if 13 ∣ n then 13 else 1
  let J := fun p r : ℕ =>
    (((Finset.Icc 1 r) ×ˢ (Finset.range (r+1))).filter fun z =>
      Nat.Coprime z.1 z.2 ∧
      (p = 1 ∨ if p = 5 then max (2*z.1+z.2) (z.1+2*z.2) ≤ r
       else max (3*z.1+2*z.2) (2*z.1+3*z.2) ≤ r)).card
  let C := fun p n : ℕ => ∑ g ∈ (2*n/p).divisors, g * J p (n/g)
  let U := fun n : ℕ => C 1 n - if D n = 1 then 0 else C (D n) n
  let H := fun n : ℕ => ∑ g ∈ (2*n).divisors.filter clean, 2*n/g
  ∀ n : ℕ, 3 ≤ n →
    2*T n + H n ≤ U n + 1 + (n^2).divisors.card ∧
    (clean (n / D n) → U n + 1 ≤ 2*T n + H n)

-- Finite sieve of coprime points in three polygons, using only divisor
-- sums and rational-prime data. No triangle enumeration in this step.
def H2 : Prop :=
  let clean := fun n : ℕ => ∀ p ∈ n.primeFactors, p%4 ≠ 1
  let D := fun n : ℕ => if 5 ∣ n then 5 else if 13 ∣ n then 13 else 1
  let J := fun p r : ℕ =>
    (((Finset.Icc 1 r) ×ˢ (Finset.range (r+1))).filter fun z =>
      Nat.Coprime z.1 z.2 ∧
      (p = 1 ∨ if p = 5 then max (2*z.1+z.2) (z.1+2*z.2) ≤ r
       else max (3*z.1+2*z.2) (2*z.1+3*z.2) ≤ r)).card
  let C := fun p n : ℕ => ∑ g ∈ (2*n/p).divisors, g * J p (n/g)
  let U := fun n : ℕ => C 1 n - if D n = 1 then 0 else C (D n) n
  let H := fun n : ℕ => ∑ g ∈ (2*n).divisors.filter clean, 2*n/g
  ∀ n : ℕ, 106 ≤ n → n ≤ 5000000 → ¬ 6 ∣ n →
    ∃ m : ℕ, 3 ≤ m ∧ m < n ∧ 6 ∣ m ∧ clean (m / D m) ∧
      U n + (n^2).divisors.card + H m < U m + H n

-- Uniform main term for twice the number of classes. One may take
-- w n = sigma_{-1}((2n)_0) G(split(2n)) / zeta(2) with G the averaged
-- area factor. Error 1/40 follows by the lattice discrepancy bound.
-- The second inequality controls replacing s by a multiple of u.
def H3 : Prop :=
  let T : ℕ → ℕ := fun n : ℕ =>
      (((List.range n).flatMap fun i =>
        let p := i + 1
        (List.range (n+1)).flatMap fun q =>
          let g := Nat.gcd p q
          let u := p / g
          let v := q / g
          let d := 2*n / g
          let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
          let b := (v*a+d) / u
          (List.range (n / max u v + 1)).filterMap fun k =>
            let x := a + k*u
            let y := b + k*v
            if g ∣ 2*n ∧ x ≤ n ∧ y ≤ n then
              some ([p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·))
            else none).toFinset : Finset (List ℕ)).card
  let S := fun n : ℕ => ∑ d ∈ (2*n).divisors, d
  ∃ w : ℕ → ℝ,
    (∀ n : ℕ, 3 ≤ n → 9/10 ≤ w n ∧
      |(2:ℝ)*T n - (n:ℝ)^2*w n| ≤ (max 5000000 (n:ℝ))^2/40) ∧
    ∀ b s v u k : ℕ, 0 < b → 0 < s → 0 < v → 0 < k →
      u ∈ ([2,3,4,6,8,16] : List ℕ) → u ∣ k → Nat.Coprime u (b*s*v) →
      w (b*s*v) * S (b*u) * s ≤ w (b*k*v) * S (b*s) * u

-- A divisor certificate. Use a prime factor >= 37 if one exists.
-- Otherwise cover the smooth integers by a finite divisibility tree,
-- where q=b*s is an initial divisor, n=q*v and k=u*floor(s/u).
def H4 : Prop :=
  let S := fun n : ℕ => ∑ d ∈ (2*n).divisors, d
  ∀ n : ℕ, 5000000 ≤ n → ¬ 6 ∣ n →
    ∃ b s v u k : ℕ, n = b*s*v ∧ 0 < b ∧ 0 < s ∧ 0 < v ∧ 0 < k ∧ k < s ∧
      u ∈ ([2,3,4,6,8,16] : List ℕ) ∧ u ∣ k ∧ Nat.Coprime u n ∧
      6 ∣ b*k*v ∧ 0 < S (b*s) ∧ 53*s*u*S (b*s) ≤ 50*k^2*S (b*u)


lemma scale_gain (b s v u k A B x y : ℝ)
    (hs : 0 ≤ s) (hu : 0 < u) (hB : 0 < B) (hx : 0 ≤ x)
    (hcost : 53*s*u*B ≤ 50*k^2*A) (hcomp : x*A*s ≤ y*B*u) :
    53*(b*s*v)^2*x ≤ 50*(b*k*v)^2*y := by
  have key : 53*s^2*x ≤ 50*k^2*y := by
    apply le_of_mul_le_mul_right _ (mul_pos hB hu)
    calc
      53*s^2*x*(B*u) = (53*s*u*B)*(x*s) := by ring
      _ ≤ (50*k^2*A)*(x*s) := mul_le_mul_of_nonneg_right hcost (mul_nonneg hx hs)
      _ = (x*A*s)*(50*k^2) := by ring
      _ ≤ (y*B*u)*(50*k^2) := mul_le_mul_of_nonneg_right hcomp (by positivity)
      _ = 50*k^2*y*(B*u) := by ring
  calc
    53*(b*s*v)^2*x = 53*s^2*x*(b*v)^2 := by ring
    _ ≤ 50*k^2*y*(b*v)^2 := mul_le_mul_of_nonneg_right key (sq_nonneg (b*v))
    _ = 50*(b*k*v)^2*y := by ring

private lemma compare_counts (n m x y t r : ℝ)
    (hn : 0 < n) (hm : m ≤ n) (hn' : 5000000 ≤ n)
    (hx : 9/10 ≤ x)
    (h₁ : |2*t - n^2*x| ≤ (max 5000000 n)^2/40)
    (h₂ : |2*r - m^2*y| ≤ (max 5000000 m)^2/40)
    (hgain : 53*n^2*x ≤ 50*m^2*y) : t < r := by
  have hsq : (max 5000000 m)^2 ≤ n^2 := by
    have hmax := max_le hn' hm
    have hnon : (0 : ℝ) ≤ max 5000000 m := by
      exact le_trans (by norm_num : (0 : ℝ) ≤ 5000000) (le_max_left _ _)
    nlinarith
  rw [max_eq_right hn'] at h₁
  nlinarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).1, hgain, hsq,
    mul_le_mul_of_nonneg_left hx (sq_nonneg n), sq_pos_of_pos hn]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a372916_R1.H2 := by
  intro h₁ h₂ h₃ h₄
  let T : ℕ → ℕ := fun n : ℕ =>
      (((List.range n).flatMap fun i =>
        let p := i + 1
        (List.range (n+1)).flatMap fun q =>
          let g := Nat.gcd p q
          let u := p / g
          let v := q / g
          let d := 2*n / g
          let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
          let b := (v*a+d) / u
          (List.range (n / max u v + 1)).filterMap fun k =>
            let x := a + k*u
            let y := b + k*v
            if g ∣ 2*n ∧ x ≤ n ∧ y ≤ n then
              some ([p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·))
            else none).toFinset : Finset (List ℕ)).card
  let clean := fun n : ℕ => ∀ p ∈ n.primeFactors, p%4 ≠ 1
  let D := fun n : ℕ => if 5 ∣ n then 5 else if 13 ∣ n then 13 else 1
  let J := fun p r : ℕ =>
    (((Finset.Icc 1 r) ×ˢ (Finset.range (r+1))).filter fun z =>
      Nat.Coprime z.1 z.2 ∧
      (p = 1 ∨ if p = 5 then max (2*z.1+z.2) (z.1+2*z.2) ≤ r
       else max (3*z.1+2*z.2) (2*z.1+3*z.2) ≤ r)).card
  let C := fun p n : ℕ => ∑ g ∈ (2*n/p).divisors, g * J p (n/g)
  let U := fun n : ℕ => C 1 n - if D n = 1 then 0 else C (D n) n
  let H := fun n : ℕ => ∑ g ∈ (2*n).divisors.filter clean, 2*n/g
  let S := fun n : ℕ => ∑ d ∈ (2*n).divisors, d
  change ∀ n : ℕ, 3 ≤ n →
    2*T n + H n ≤ U n + 1 + (n^2).divisors.card ∧
    (clean (n / D n) → U n + 1 ≤ 2*T n + H n) at h₁
  change ∀ n : ℕ, 106 ≤ n → n ≤ 5000000 → ¬ 6 ∣ n →
    ∃ m : ℕ, 3 ≤ m ∧ m < n ∧ 6 ∣ m ∧ clean (m / D m) ∧
      U n + (n^2).divisors.card + H m < U m + H n at h₂
  change ∃ w : ℕ → ℝ,
    (∀ n : ℕ, 3 ≤ n → 9/10 ≤ w n ∧
      |(2:ℝ)*T n - (n:ℝ)^2*w n| ≤ (max 5000000 (n:ℝ))^2/40) ∧
    ∀ b s v u k : ℕ, 0 < b → 0 < s → 0 < v → 0 < k →
      u ∈ ([2,3,4,6,8,16] : List ℕ) → u ∣ k → Nat.Coprime u (b*s*v) →
      w (b*s*v) * S (b*u) * s ≤ w (b*k*v) * S (b*s) * u at h₃
  change ∀ n : ℕ, 5000000 ≤ n → ¬ 6 ∣ n →
    ∃ b s v u k : ℕ, n = b*s*v ∧ 0 < b ∧ 0 < s ∧ 0 < v ∧ 0 < k ∧ k < s ∧
      u ∈ ([2,3,4,6,8,16] : List ℕ) ∧ u ∣ k ∧ Nat.Coprime u n ∧
      6 ∣ b*k*v ∧ 0 < S (b*s) ∧ 53*s*u*S (b*s) ≤ 50*k^2*S (b*u) at h₄
  change ∀ n, 106 ≤ n → ¬ 6 ∣ n → ∃ k : ℕ, 6*k < n ∧ T n ≤ T (6*k)
  intro n hn hd
  rcases le_or_gt n 5000000 with h | h
  · obtain ⟨m,hm,hmn,hm6,hc,hU⟩ := h₂ n hn h hd
    have hT := (h₁ n (by omega)).1
    have hM := (h₁ m hm).2 hc
    have hlt : T n < T m := by omega
    obtain ⟨k,rfl⟩ := hm6
    exact ⟨k,hmn,hlt.le⟩
  obtain ⟨w,he,hcomp⟩ := h₃
  obtain ⟨b,s,v,u,k,hbs,hb,hs,hv,hk,hks,hu,huk,hun,hdiv,hS,hcost⟩ := h₄ n h.le hd
  have hu0 : 0 < u := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    omega
  have hm : 3 ≤ b*k*v := by
    have hp : 0 < b*k*v := by positivity
    omega
  have hmn : b*k*v < n := by
    rw [hbs]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hks hb) hv
  obtain ⟨hw,hnerr⟩ := he n (by omega)
  have hmerr := (he _ hm).2
  rw [hbs] at hun
  have comp := hcomp b s v u k hb hs hv hk hu huk hun
  have gain : 53*(n:ℝ)^2 * w n ≤ 50*((b*k*v:ℕ):ℝ)^2 * w (b*k*v) := by
    rw [hbs] at hw ⊢
    push_cast
    refine scale_gain b s v u k (S (b*u)) (S (b*s)) _ _ (by positivity)
      (by exact_mod_cast hu0) (by exact_mod_cast hS) (by linarith) ?_ comp
    exact_mod_cast hcost
  have ht : (T n : ℝ) < ↑(T (b*k*v)) :=
    compare_counts n (b*k*v : ℕ) _ _ (T n) (T (b*k*v)) (by positivity)
      (by exact_mod_cast hmn.le) (by exact_mod_cast h.le) hw hnerr hmerr gain
  have ht' : T n < T (b*k*v) := by exact_mod_cast ht
  obtain ⟨l,hl⟩ := hdiv
  exact ⟨l,hl ▸ hmn,by rw [←hl]; exact ht'.le⟩

end OMA.R_oeis_a372916_R1_H2_R1
