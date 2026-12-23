import OMAReductions.R_oeis_a066023_R4

/-!
This reduction starts from the two canonical carry equations. It excludes the
first two values of the direction `A` and partitions the others by divisibility
and by the quadratic scale. The multiple-of-`n` branch replaces the original
seventh-power residue by a unit equation in the scaled coordinate `t`.
-/
namespace OMA.R_oeis_a066023_R4_H2_R1

private theorem canonical_equations {n k A L D S : ℤ} (hs0 : S ≠ 0)
    (hs : S = A * n^2 + L) (hbase : n^7 + 1 = D * S)
    (hk : k * S + A = L * n^5) : A * D + k = n^5 ∧ L * D = k * n^2 + 1 := by
  have hmul : S * (n^5 - k) = S * (D * A) := by
    linear_combination n^5 * hs - hk + A * hbase
  have hcut := mul_left_cancel₀ hs0 hmul
  have had : A * D + k = n^5 := by linear_combination -hcut
  refine ⟨had, ?_⟩
  linear_combination -hbase - D * hs - n^2 * had

private theorem no_diagonal {n t D L : ℤ} (hn : 1 < n) (ht : 0 < t) (htn : t < n^2)
    (hL : 0 < L) (hD : D = n^4 - t) (hLD : L * D = t * n^3 + 1) : False := by
  have hn0 : 0 < n := by omega
  have ht' : t ≤ n^2 - 1 := by omega
  have hn3 : 0 ≤ n^3 := by positivity
  have h1 : n^3 ≤ n^3 * (n^2 - t) := le_mul_of_one_le_right hn3 (by omega)
  have h2 := mul_le_mul_of_nonneg_left ht' (le_of_lt hn0)
  have hid : n * D - L * D = n^3 * (n^2 - t) - n * t - 1 := by
    linear_combination n * hD - hLD
  have hcomparison : L * D < n * D := by nlinarith only [hid, h1, h2, hn]
  have hD0 : 0 < D := by
    have hpow : n^2 ≤ n^4 := by
      have hn2 : 1 ≤ n^2 := by nlinarith only [hn, sq_nonneg (n-1)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hn2) (sq_nonneg n)]
    linarith only [hpow, hD, htn]
  have hLn : L < n := lt_of_mul_lt_mul_right hcomparison (le_of_lt hD0)
  have hLn' : L ≤ n - 1 := by omega
  have hntop : 0 ≤ n^2 - 1 := by omega
  have h3 := mul_le_mul ht' hLn' (le_of_lt hL) hntop
  have htop : t * L + 1 < n^3 := by nlinarith only [h3, hn, sq_nonneg (n-1)]
  have hbot : 0 < t * L + 1 := by positivity
  have hdiv : t * L + 1 = n^3 * (n * L - t) := by linear_combination L * hD - hLD
  have hc : 0 < n * L - t := pos_of_mul_pos_right (hdiv ▸ hbot) hn3
  have hstrong : n^3 ≤ n^3 * (n * L - t) := le_mul_of_one_le_right hn3 (by omega)
  omega

private theorem successor_carry {n L t D S j : ℤ} (hS : S = n^3 + n^2 + L)
    (hD : D = n^4 - n^3 + n^2 - n + 1 - t)
    (hLD : L * D = ((n + 1) * t - 1) * n^2 + 1) (hj : j = t - (n - 2) * L) :
    j * S = (3 * n^2 - n + 1) * L - (n - 2) * L^2 + n^2 - 1 := by
  linear_combination L * hD - hLD + (t - (n - 2) * L) * hS + S * hj

private theorem no_successor_carries {n L S j c : ℤ} (hn : 3 ≤ n)
    (hjmin : 1 ≤ j) (hjmax : j ≤ 2) (hcmin : 1 ≤ c) (hcmax : c ≤ 3)
    (hS : S = n^3 + n^2 + L) (hlinear : 3 * L = c * (n + 1) - 5 + j)
    (hcarry : j * S = (3 * n^2 - n + 1) * L - (n - 2) * L^2 + n^2 - 1) : False := by
  let pol (z v w : ℤ) :=
    let u := w * (z + 1) - 5 + v
    9 * v * (z^3 + z^2) + 3 * v * u - 3 * (3 * z^2 - z + 1) * u +
      (z - 2) * u^2 - 9 * z^2 + 9
  have hz : pol n j c = 0 := by
    dsimp only [pol]
    rw [← hlinear]
    linear_combination 9 * hcarry - 9 * j * hS
  set x := n - 3 with hx
  have hx0 : 0 ≤ x := by omega
  have hn' : n = x + 3 := by omega
  rw [hn'] at hz
  have hx3 : 0 ≤ x^3 := by positivity
  have hx2 := sq_nonneg x
  interval_cases j <;> interval_cases c <;> simp only [pol] at hz <;>
    nlinarith only [hz, hx0, hx2, hx3]

private theorem canonical_nat {n A L D k : ℕ} (hL : 0 < L)
    (hbase : n^7+1 = D*(A*n^2+L)) (hk : k*(A*n^2+L)+A = L*n^5) :
    A*D+k = n^5 ∧ L*D = k*n^2+1 := by
  have hb : (n:ℤ)^7+1 = D*((A:ℤ)*n^2+L) := by exact_mod_cast hbase
  have hc : (k:ℤ)*((A:ℤ)*n^2+L)+A = L*(n:ℤ)^5 := by exact_mod_cast hk
  have hLp : (0:ℤ) < L := by exact_mod_cast hL
  have hs : (A:ℤ)*n^2+L ≠ 0 := ne_of_gt (by positivity)
  obtain ⟨he1, he2⟩ := canonical_equations hs rfl hb hc
  exact ⟨by exact_mod_cast he1, by exact_mod_cast he2⟩

private theorem quadratic_gap {n A L D k : ℤ} (hn : 1 < n) (hD : 0 < D)
    (hk : k < n^3) (hA : A*D+k = n^5) (hL : L*D = k*n^2+1) :
    (L-A)*n^2 < A := by
  have hn0 : 0 ≤ n := by omega
  have hpow : n^3 ≤ n^4 := pow_le_pow_right₀ (by omega : 1 ≤ n) (by decide)
  have hh := mul_le_mul_of_nonneg_right (show k ≤ n^3-1 by omega)
    (show 0 ≤ n^4+n^2+1 by positivity)
  have hid : D*((L-A)*n^2-A) = k*(n^4+n^2+1)-n^7-n^5+n^2 := by
    linear_combination n^2*hL - (n^2+1)*hA
  have hz : D*((L-A)*n^2-A) < 0 := by nlinarith only [hid, hh, hpow]
  have hh' : (L-A)*n^2-A < 0 := neg_of_mul_neg_right hz hD.le
  omega

private theorem below_A {n A L D k : ℕ} (hn : 1<n) (hA2 : 2≤A) (hD : 0<D)
    (hcop : A.Coprime L) (hsmall : A≤n^2) (hk : k<n^3)
    (hA : A*D+k=n^5) (hL : L*D=k*n^2+1) : L<A := by
  have hn' : (1:ℤ)<n := by exact_mod_cast hn
  have hD' : (0:ℤ)<D := by exact_mod_cast hD
  have hk' : (k:ℤ)<(n:ℤ)^3 := by exact_mod_cast hk
  have hA' : (A:ℤ)*D+k=(n:ℤ)^5 := by exact_mod_cast hA
  have hL' : (L:ℤ)*D=(k:ℤ)*n^2+1 := by exact_mod_cast hL
  have hg := quadratic_gap hn' hD' hk' hA' hL'
  have hs : (A:ℤ) ≤ (n:ℤ)^2 := by exact_mod_cast hsmall
  by_contra! h
  by_cases he : L=A
  · subst L
    have : A=1 := hcop.eq_one_of_dvd dvd_rfl
    omega
  have hone' : (A:ℤ)+1 ≤ L := by exact_mod_cast (show A+1≤L by omega)
  have hone : (1:ℤ) ≤ (L:ℤ)-A := by omega
  nlinarith only [hg, hs, mul_le_mul_of_nonneg_right hone (sq_nonneg (n:ℤ))]

private theorem no_eq_A {n L D k : ℕ} (hn : 1<n) (hL : 0<L)
    (hk : n<k) (hkt : k<n^3) (he1 : n*D+k=n^5) (he2 : L*D=k*n^2+1) : False := by
  have hd : n ∣ n*D := dvd_mul_right ..
  have hnk : n ∣ k := (Nat.dvd_add_iff_right hd).mpr (he1 ▸ dvd_pow dvd_rfl (by decide))
  obtain ⟨t, rfl⟩ := hnk
  have ht : 0<t := by
    by_contra! h
    have hzero : t=0 := by omega
    simp [hzero] at hk
  have htt : t<n^2 := by
    have ht' : n*t<n*(n^2) := by simpa only [← pow_succ'] using hkt
    exact Nat.lt_of_mul_lt_mul_left ht'
  have hcast : (n:ℤ)*D+(n:ℤ)*t=(n:ℤ)^5 := by exact_mod_cast he1
  have hh : (n:ℤ)*(D-((n:ℤ)^4-t))=0 := by linear_combination hcast
  have hn0 : (n:ℤ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have hD := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn0)
  have hLD : (L:ℤ)*D=(t:ℤ)*(n:ℤ)^3+1 := by
    have hcast' : (L:ℤ)*D=((n:ℤ)*t)*n^2+1 := by exact_mod_cast he2
    linear_combination hcast'
  exact no_diagonal (by exact_mod_cast hn) (by exact_mod_cast ht) (by exact_mod_cast htt)
    (by exact_mod_cast hL) hD hLD

private theorem no_succ_A {n L D k : ℕ} (hn : 1<n) (hL : 0<L) (hD : 0<D)
    (hcop : (n+1).Coprime L) (hk : n<k) (hkt : k<n^3)
    (hbase : n^7+1 = D*((n+1)*n^2+L))
    (he1 : (n+1)*D+k=n^5) (he2 : L*D=k*n^2+1) : False := by
  by_cases htwo : n=2
  · subst n
    norm_num at hk hkt hbase he1
    have hD9 : D=9 := by omega
    subst D
    omega
  have hn3 : 3 ≤ n := by omega
  have hAn : n+1 ≤ n^2 := by nlinarith only [hn3, sq_nonneg (n-1)]
  have hLn := below_A hn (show 2≤n+1 by omega) hD hcop hAn hkt he1 he2
  have hdvd' : (n:ℤ)+1 ∣ (n:ℤ)^7+1 := by
    simpa only [one_pow] using (show Odd 7 by decide).add_dvd_pow_add_pow (n:ℤ) 1
  have hdvd : n+1 ∣ n^7+1 := by exact_mod_cast hdvd'
  have hhcop : (n+1).Coprime ((n+1)*n^2+L) := by
    rw [add_comm ((n+1)*n^2) L, Nat.coprime_add_mul_left_right]
    exact hcop
  obtain ⟨d,hd⟩ := hhcop.dvd_of_dvd_mul_right (hbase ▸ hdvd)
  let N : ℤ := n
  let S : ℤ := N^3+N^2+L
  let t : ℤ := N^4-N^3+N^2-N+1-D
  let j : ℤ := t-(N-2)*L
  let q : ℤ := N^3-2*N^2+3*N-4-d
  let c : ℤ := L-q
  have hN : 3 ≤ N := by dsimp [N]; exact_mod_cast hn3
  have hN0 : 0<N := by omega
  have hL0 : (0:ℤ)<L := by exact_mod_cast hL
  have hLu : (L:ℤ) ≤ N := by dsimp [N]; exact_mod_cast (show L≤n by omega)
  have hS0 : 0 < S := by dsimp [S]; positivity
  have had : (N+1)*D+k=N^5 := by dsimp [N]; exact_mod_cast he1
  have hld : (L:ℤ)*D=(k:ℤ)*N^2+1 := by dsimp [N]; exact_mod_cast he2
  have hDz : (D:ℤ) = (N+1)*d := by dsimp [N]; exact_mod_cast hd
  have hkt' : (k:ℤ)=(N+1)*t-1 := by dsimp [t]; linear_combination had
  have htc : t=5+(N+1)*q := by dsimp [t,q]; linear_combination -hDz
  have hlin : 3*(L:ℤ)=c*(N+1)-5+j := by dsimp [c,j]; linear_combination -htc
  rw [hkt'] at hld
  have hcarry := successor_carry (S := S) (D := (D:ℤ)) (n := N)
    (L := (L:ℤ)) (t := t) (j := j) rfl (show (D:ℤ)=N^4-N^3+N^2-N+1-t by dsimp [t]; ring) hld rfl
  have hSq0 : 0 ≤ (N-2)*(L:ℤ)^2 := mul_nonneg (by omega) (sq_nonneg _)
  have hcoeff : 0 ≤ 3*N^2-N+1 := by nlinarith only [hN,sq_nonneg (N-1)]
  have hjlo : 0<j := by
    have hLL := mul_le_mul_of_nonneg_right hLu hL0.le
    have hmul := mul_le_mul_of_nonneg_left hLL (show 0≤N-2 by omega)
    have hz : 0 < j*S := by
      nlinarith only [hcarry,hmul,
        show (0:ℤ) ≤ (2*N^2+N+1)*L by positivity,
        show (0:ℤ) < N^2-1 by nlinarith only [hN,sq_nonneg (N-1)]]
    exact pos_of_mul_pos_left hz hS0.le
  have hjhi : j≤2 := by
    by_contra! hj
    have hm := mul_le_mul_of_nonneg_left hLu hcoeff
    have hm' := mul_le_mul_of_nonneg_right (show 3≤j by omega) hS0.le
    dsimp [S] at hm'
    nlinarith only [hcarry, hm, hm', hSq0, hL0, hN, sq_nonneg N]
  have hclo : 1≤c := by
    by_contra! hc
    have hz := mul_nonpos_of_nonpos_of_nonneg (show c≤0 by omega) (show 0≤N+1 by omega)
    omega
  have hchi : c≤3 := by
    by_contra! hc
    have hz := mul_le_mul_of_nonneg_right (show 4≤c by omega) (show 0≤N+1 by omega)
    nlinarith only [hz,hlin,hLu,hjlo,hN]
  exact no_successor_carries hN (by omega) hjhi hclo hchi rfl hlin hcarry

/-- Unit residues in the integral coordinate after dividing both the first
carry and the candidate by `n`. -/
def H1 : Prop :=
  ∀ n B L D t : ℕ, 1<n → 2≤B → 0<L → (n*B).Coprime L →
    B*D+t=n^4 → L*D=t*n^3+1 → 1<t → t<n^2 →
    (n*B*n^2+L) ∣ (n*B)^7+L^7 → ¬ (n^7+1 ∣ t^7-1)

/-- Below the quadratic scale the primitive carry has a strict direction gap. -/
def H2 : Prop :=
  ∀ n A L D k : ℕ, 1<n → n+2≤A → A≤n^2 → 0<L → L<A → A.Coprime L →
    ¬ n∣k → A*D+k=n^5 → L*D=k*n^2+1 → D<n^4 →
    (A*n^2+L) ∣ A^7+L^7 → n<k → k<n^3 → ¬ (n^7+1 ∣ k^7+1)

/-- Above the quadratic scale the complementary divisor drops below `n³`. -/
def H3 : Prop :=
  ∀ n A L D k : ℕ, 1<n → n^2<A → 0<L → A.Coprime L →
    ¬ n∣k → A*D+k=n^5 → L*D=k*n^2+1 → D<n^3 →
    (A*n^2+L) ∣ A^7+L^7 → n<k → k<n^3 → ¬ (n^7+1 ∣ k^7+1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a066023_R4.H2 := by
  intro h1 h2 h3 n A L D hn hA0 hL0 hcop hAn S hbase hnorm hD4 k hcoord hk hkt hroot
  have hn0 : 0<n := by omega
  change n^7+1=D*(A*n^2+L) at hbase
  change A*n^2+L ∣ A^7+L^7 at hnorm
  change k*(A*n^2+L)+A=L*n^5 at hcoord
  have hD : 0<D := by
    by_contra! hd
    have hzero : D=0 := by omega
    simp [hzero] at hbase
  obtain ⟨he1, he2⟩ := canonical_nat hL0 hbase hcoord
  have hA2 : n+2≤A := by
    by_contra! h
    have he : A=n ∨ A=n+1 := by omega
    rcases he with rfl|rfl
    · exact no_eq_A hn hL0 hk hkt he1 he2
    · exact no_succ_A hn hL0 hD hcop hk hkt hbase he1 he2
  have hn5 : n∣n^5 := dvd_pow dvd_rfl (by decide)
  by_cases hna : n∣A
  · have hkdiv : n∣k := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hna D)).mpr (he1 ▸ hn5)
    obtain ⟨B, rfl⟩ := hna
    obtain ⟨t, rfl⟩ := hkdiv
    have hB2 : 2≤B := by
      by_contra! hB
      interval_cases B <;> simp at hA2
    have ht1 : 1<t := by
      by_contra! ht
      have hz := Nat.mul_le_mul_left n ht
      simp only [mul_one] at hz
      omega
    have ht2 : t<n^2 := by
      have hv : n*t<n*(n^2) := by simpa only [← pow_succ'] using hkt
      exact Nat.lt_of_mul_lt_mul_left hv
    have hcarry1 : B*D+t=n^4 := by
      apply Nat.eq_of_mul_eq_mul_left hn0
      calc
        n*(B*D+t) = n*B*D+n*t := by ring
        _ = n^5 := he1
        _ = n*n^4 := by ring
    have hcarry2 : L*D=t*n^3+1 := by
      rw [he2]
      ring
    have hterm : n^7+1 ∣ n^7*t^7+t^7 := ⟨t^7, by ring⟩
    have hterm' : n^7+1 ∣ n^7*t^7+1 := by simpa only [mul_pow] using hroot
    have hunit : n^7+1 ∣ t^7-1 := by
      have hh := Nat.dvd_sub hterm hterm'
      convert hh using 1; omega
    exact h1 n B L D t hn hB2 hL0 hcop hcarry1 hcarry2 ht1 ht2 hnorm hunit
  · have hn7 : n∣n^7 := dvd_pow dvd_rfl (by decide)
    have hc7 : (n^7).Coprime (n^7+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right ..)
    have hnd : n.Coprime D := (hc7.of_dvd_left hn7).of_dvd_right ⟨A*n^2+L, hbase⟩
    have hnkd : ¬n∣k := by
      intro hh
      have hm := (Nat.dvd_add_iff_left hh).mpr (he1 ▸ hn5)
      exact hna (hnd.dvd_of_dvd_mul_right hm)
    by_cases hsmall : A≤n^2
    · exact h2 n A L D k hn hA2 hsmall hL0 (below_A hn (by omega) hD hcop hsmall hkt he1 he2)
        hcop hnkd he1 he2 hD4 hnorm hk hkt hroot
    · have hD3 : D<n^3 := by
        by_contra! h
        have hv := Nat.mul_le_mul (show n^2≤A by omega) h
        rw [show n^2*n^3=n^5 by ring] at hv
        omega
      exact h3 n A L D k hn (by omega) hL0 hcop hnkd he1 he2 hD3 hnorm hk hkt hroot

end OMA.R_oeis_a066023_R4_H2_R1
