import OMAStatements.S_oeis_a167485

-- Credit: @JohannesDav

namespace A167485Research
def Attains (pool : Finset ℕ) (n : ℕ) : Prop :=
  ∃ picked ⊆ pool, ∑ p ∈ picked, p = n

theorem append_fresh {pool : Finset ℕ} {p n : ℕ} (hp : p ∉ pool)
    (h : Attains pool n) : Attains (insert p pool) (n+p) := by
  obtain ⟨s, hs, he⟩ := h
  refine ⟨insert p s, Finset.insert_subset_insert _ hs, ?_⟩
  rw [Finset.sum_insert (fun h => hp (hs h)), he, Nat.add_comm]

theorem extend_interval {pool : Finset ℕ} {lo hi p : ℕ} (hlo : lo ≤ hi)
    (hr : ∀ n, lo ≤ n → n ≤ hi → Attains pool n) (hp : p ∉ pool)
    (hgap : lo+p ≤ hi+1) : ∀ n, lo ≤ n → n ≤ hi+p → Attains (insert p pool) n := by
  intro n hn htop
  by_cases small : n ≤ hi
  · obtain ⟨s, hs, he⟩ := hr n hn small
    exact ⟨s, hs.trans (Finset.subset_insert _ _), he⟩
  · have h := append_fresh hp (hr (n-p) (by omega) (by omega))
    simpa only [Nat.sub_add_cancel (by omega : p ≤ n)] using h
end A167485Research

namespace A167485Research
open Nat Finset Real

def dyadPrimes (n : ℕ) : Finset ℕ := (Ioc n (2*n)).filter Nat.Prime

private theorem cb_band (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^(Nat.sqrt (2*n)) * 4^(2*n/3) *
      (2*n)^(dyadPrimes n).card := by
  let S := (range (2*n+1)).filter Nat.Prime
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have h1 : ∏ p ∈ S, f p = ∏ p ∈ range (2*n+1), f p := by
    apply Finset.prod_filter_of_ne
    intro p _ h
    contrapose h
    simp [f, Nat.factorization_eq_zero_of_not_prime _ h]
  rw [← n.prod_pow_factorization_centralBinom, ← h1,
    ← Finset.prod_filter_mul_prod_filter_not S (· ≤ n)]
  apply Nat.mul_le_mul
  · let T := S.filter (· ≤ n)
    change ∏ p ∈ T, f p ≤ _
    rw [← Finset.prod_filter_mul_prod_filter_not T (· ≤ Nat.sqrt (2*n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2*n)).trans ?_
      · exact Nat.pow_factorization_choose_le (by omega)
      rw [Finset.prod_const]
      apply pow_right_mono₀ (by omega : 1 ≤ 2*n)
      calc
        _ ≤ (Icc 1 (Nat.sqrt (2*n))).card := Finset.card_le_card fun p hp => by
          obtain ⟨h,h'⟩ := mem_filter.mp hp
          exact mem_Icc.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).2.one_lt.le,h'⟩
        _ = _ := by simp
    · let B := (T.filter fun p => ¬ p ≤ Nat.sqrt (2*n))
      have hB : ∏ p ∈ B, f p = ∏ p ∈ B.filter (· ≤ 2*n/3), f p := by
        symm
        apply Finset.prod_subset (Finset.filter_subset ..)
        intro p hp hnot
        have hl : ¬ p ≤ 2*n/3 := fun h => hnot (mem_filter.mpr ⟨hp,h⟩)
        have hp' := (mem_filter.mp (mem_filter.mp hp).1).2
        have h3 : 2*n < 3*p := by omega
        simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hp' h3]
      change ∏ p ∈ B, f p ≤ _
      rw [hB]
      refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      apply le_trans (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p))
      · apply Finset.prod_le_prod_of_subset_of_one_le'
        · intro p hp
          obtain ⟨hp,hle⟩ := mem_filter.mp hp
          obtain ⟨h,_⟩ := mem_filter.mp hp
          obtain ⟨h,_⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp h).2⟩
        · intro p hp _
          exact (mem_filter.mp hp).2.one_lt.le
      · obtain ⟨hb,_⟩ := mem_filter.mp hp
        obtain ⟨ht,hgt⟩ := mem_filter.mp hb
        obtain ⟨hs,_⟩ := mem_filter.mp ht
        apply le_trans (pow_right_mono₀ (mem_filter.mp hs).2.one_lt.le ?_) (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hgt))
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2*n)).trans ?_
    · exact Nat.pow_factorization_choose_le (by omega)
    rw [Finset.prod_const]
    apply pow_right_mono₀ (by omega : 1 ≤ 2*n)
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hs,hp'⟩ := mem_filter.mp hp
    obtain ⟨hr,hpr⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by simpa using hr⟩,hpr⟩

private theorem exponent_room {k : ℕ} (hk : 24 ≤ k) :
    6 * (k + (k+1)*Nat.sqrt (2*(2^k))) ≤ 2^k := by
  let j := k/2
  have hj : 12 ≤ j := by dsimp [j]; omega
  have hr : ∀ a : ℕ, 12 ≤ a → 18*(2*a+2) ≤ 2^a := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a ha ih => rw [pow_succ]; omega
  have hsmall : 18*(k+1) ≤ 2^j := le_trans (by dsimp [j]; omega) (hr j hj)
  have hl : (2^j)^2 ≤ (2^k : ℕ) := by
    rw [← pow_mul]
    exact pow_right_mono₀ (by decide) (by dsimp [j]; omega)
  have hh : 2*(2^k) ≤ ((2:ℕ)*2^j)^2 := by
    rw [← pow_succ', ← pow_succ', ← pow_mul]
    exact pow_right_mono₀ (by decide) (by dsimp [j]; omega)
  have hs := Nat.sqrt_le' (2*2^k)
  have hs' : Nat.sqrt (2*2^k) ≤ 2*2^j := by nlinarith
  have hp : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
  calc
    6*(k+(k+1)*Nat.sqrt (2*2^k)) ≤ 6*(k+(k+1)*(2*2^j)) := by gcongr
    _ ≤ (18*(k+1))*(2^j) := by nlinarith [Nat.mul_le_mul_left (k+1) hp]
    _ ≤ (2^j)^2 := by rw [pow_two]; gcongr
    _ ≤ _ := hl

/-- Explicit lower bound on the number of primes between consecutive powers of two. -/
theorem dyad_prime_count {k : ℕ} (hk : 24 ≤ k) :
    2^k ≤ 2*(k+1)*(dyadPrimes (2^k)).card := by
  let n : ℕ := 2^k
  let c := (dyadPrimes n).card
  have hn : 4 ≤ n := by
    change 2^2 ≤ (2:ℕ)^k
    exact pow_right_mono₀ (by decide) (by omega)
  have hb := cb_band n (by omega)
  have hlow := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have hh := hlow.trans_le (Nat.mul_le_mul_left n hb)
  have h2 : 2*n=2^(k+1) := by simp [n,pow_succ']
  change 4^n < n*((2*n)^Nat.sqrt (2*n) * 4^(2*n/3) * (2*n)^c) at hh
  rw [h2] at hh
  conv at hh =>
    lhs
    rw [show (4:ℕ)=2^2 by decide,←pow_mul]
  conv at hh =>
    rhs
    rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,
        show n=2^k by rfl,←pow_add]
  have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
  have room := exponent_room hk
  change 6 * (k + (k+1)*Nat.sqrt (2*n)) ≤ n at room
  rw [← h2] at he
  change n ≤ 2*(k+1)*c
  nlinarith [Nat.div_mul_le_self (2*n) 3]

end A167485Research

namespace A167485Research
open Nat Finset

/-- A dyadic reserve of at least t=2^j primes, all in (3t,32jt]. -/
theorem reserve_prime_count {j : ℕ} (hj : 24 ≤ j) :
    ∃ S : Finset ℕ, 2^j ≤ S.card ∧
      ∀ p ∈ S, p.Prime ∧ 3*2^j < p ∧ p ≤ 32*j*2^j := by
  let b := j.log2
  let m := 2^(j+b+4)
  refine ⟨dyadPrimes m, ?_, ?_⟩
  have hpow : m = 16*2^b*2^j := by simp [m,pow_add]; ring
  have hpos : 0 < m := pow_pos (by decide) _
  have hbig := dyad_prime_count (k := j+b+4) (by omega)
  change m ≤ _*(dyadPrimes m).card at hbig
  have hupper : b ≤ j := Nat.log2_le_self _
  have hnext := Nat.lt_log2_self (n := j)
  change j < 2^(b+1) at hnext
  rw [pow_succ] at hnext
  have hn : 2*(j+b+4+1) ≤ 16*(2^b) := by omega
  have hden := Nat.mul_le_mul_right (2^j) hn
  exact Nat.le_of_mul_le_mul_left ((hden.trans hpow.ge).trans hbig) (by omega)
  intro p hp
  obtain ⟨hr,hpr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hr
  have hpow : m = 16*2^b*2^j := by simp [m,pow_add]; ring
  have hlow : 3 ≤ 16*2^b := by have := Nat.two_pow_pos b; omega
  have hu : 2^b ≤ j := Nat.log2_self_le (by omega)
  refine ⟨hpr,lt_of_le_of_lt ((Nat.mul_le_mul_right _ hlow).trans hpow.ge) ha, ?_⟩
  calc
    p ≤ 2*m := hb
    _ = 32*2^b*2^j := by rw [hpow]; ring
    _ ≤ _ := by gcongr

/-- Sum of the late primes in (4u,8u], at scale u=2^k. -/
theorem tail_prime_mass {k : ℕ} (hk : 24 ≤ k) :
    (2^k)^2 ≤ (k+3)*∑ p ∈ dyadPrimes (4*2^k), p := by
  let u := 2^k
  let A := dyadPrimes (4*u)
  have hu : 0 < u := pow_pos (by decide) _
  have h := dyad_prime_count (k := k+2) (by omega)
  have hpow : 2^(k+2) = 4*u := by simp [u,pow_add,Nat.mul_comm]
  rw [hpow] at h
  change 4*u ≤ 2*(k+3)*A.card at h
  have hsum : A.card*(4*u) ≤ ∑ p ∈ A, p := by
    rw [← Finset.sum_const_nat (m := 4*u) (s := A) (f := fun _ => 4*u) (by simp)]
    exact Finset.sum_le_sum fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  change u^2 ≤ (k+3)*∑ p ∈ A, p
  calc
    u^2 ≤ (2*(k+3)*A.card)*u := by rw [pow_two]; gcongr; omega
    _ ≤ (k+3)*(A.card*(4*u)) := by ring_nf; omega
    _ ≤ _ := Nat.mul_le_mul_left _ hsum
end A167485Research

namespace A167485Research
open Finset

/-- Quantitative bridge for finite certificate scales: choose an integral dyadic
band above all base primes and below the square of their common lower bound. -/
theorem dyad_prime_mass {k : ℕ} (hk : 24 ≤ k) :
    (2^k)^2 ≤ (2*(k+1)) * ∑ p ∈ dyadPrimes (2^k), p := by
  let n : ℕ := 2^k
  let A := dyadPrimes n
  have h := dyad_prime_count hk
  have hs : A.card*n ≤ ∑ p ∈ A, p := by
    rw [← Finset.sum_const_nat (m := n) (s := A) (f := fun _ => n) (by simp)]
    exact Finset.sum_le_sum fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  calc
    (2^k)^2 ≤ (2*(k+1)*A.card)*n := by rw [pow_two]; exact Nat.mul_le_mul_right n h
    _ = (2*(k+1))*(A.card*n) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hs
end A167485Research

namespace A167485Research

abbrev scaleT (j : ℕ) := 2^j
abbrev scaleU (j : ℕ) := scaleT j * scaleT j
abbrev scaleH (j : ℕ) := 2*j+1
abbrev scaleD (j : ℕ) := scaleT j / (8*scaleH j)
abbrev scaleBins (j : ℕ) := 16*scaleH j
abbrev scaleM (j : ℕ) := 512*scaleT j*scaleH j
abbrev scaleStart (j : ℕ) :=
  1 + 2*scaleU j*scaleM j + scaleT j*(32*j*scaleT j)

private theorem scale_growth {j : ℕ} (hj : 34 ≤ j) :
    32768*(scaleH j)^3 < scaleT j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    change _ < 2^(j+1)
    rw [pow_succ (2:ℕ) j]
    have hpoly : (scaleH (j+1))^3 ≤ 2*(scaleH j)^3 := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hj
      dsimp [scaleH]
      nlinarith only [Nat.zero_le a,Nat.zero_le (a^2),Nat.zero_le (a^3)]
    change 32768 * (scaleH j)^3 < 2^j at ih
    omega

private theorem scale_params {j : ℕ} (hj : 34 ≤ j) :
    1 ≤ scaleH j ∧ 16*scaleH j ≤ scaleT j ∧ 32*j < scaleT j := by
  have h := scale_growth hj
  have h1 : 1 ≤ scaleH j := by simp only [scaleH]; omega
  have hh : scaleH j ≤ (scaleH j)^3 := Nat.le_self_pow (by decide) _
  have h32 : 32*j ≤ 16*scaleH j := by dsimp [scaleH]; omega
  omega

theorem scaleD_pos {j : ℕ} (hj : 34 ≤ j) : 0 < scaleD j := by
  have ⟨h,h1,_⟩ := scale_params hj
  exact Nat.div_pos (by omega) (by positivity)

private theorem scaleD_sandwich {j : ℕ} (hj : 34 ≤ j) :
    scaleT j ≤ 16*scaleH j*scaleD j ∧ 8*scaleH j*scaleD j ≤ scaleT j := by
  let m := 8*scaleH j
  have hm : 0 < m := by dsimp [m,scaleH]; positivity
  have hD := scaleD_pos hj
  have hlow : scaleD j*m ≤ scaleT j := Nat.div_mul_le_self _ _
  have hrem : scaleT j % m < m := Nat.mod_lt _ hm
  have hdecomp : scaleT j%m + m*scaleD j = scaleT j := Nat.mod_add_div _ _
  have hMD : m ≤ m*scaleD j := Nat.le_mul_of_pos_right _ hD
  change (scaleT j ≤ 16*scaleH j*scaleD j) ∧ _
  dsimp [m] at hlow hrem hdecomp hMD
  constructor <;> nlinarith

theorem scale_bins_cover {j : ℕ} (hj : 34 ≤ j) : scaleT j ≤ scaleD j * scaleBins j := by
  simpa [scaleBins, Nat.mul_comm] using (scaleD_sandwich hj).1

theorem scale_band_enough {j : ℕ} (hj : 34 ≤ j) :
    scaleT j*scaleD j + scaleBins j*scaleM j < (dyadPrimes (scaleU j)).card := by
  let t := scaleT j
  let h := scaleH j
  let D := scaleD j
  let K := (dyadPrimes (scaleU j)).card
  have hp : 0 < t := Nat.two_pow_pos _
  have hh : 0 < h := (scale_params hj).1
  have hg : 32768*h^3 < t := scale_growth hj
  have hU : scaleU j = 2^(2*j) := by dsimp [scaleU,scaleT]; rw [two_mul, pow_add]
  have hK := dyad_prime_count (k := 2*j) (by omega)
  rw [← hU] at hK
  change t*t ≤ 2*h*K at hK
  have hD : 8*h*D ≤ t := (scaleD_sandwich hj).2
  change t*D + (16*h)*(512*t*h) < K
  by_contra! hn
  have hK' := Nat.mul_le_mul_left (2*h) hn
  have hD' := Nat.mul_le_mul_right t hD
  have hg' := Nat.mul_lt_mul_of_pos_right hg hp
  nlinarith only [hK,hK',hD',hg']

theorem scale_prime_range {j : ℕ} (hj : 34 ≤ j) : 32*j*scaleT j < scaleU j :=
  Nat.mul_lt_mul_of_pos_right (scale_params hj).2.2 (Nat.two_pow_pos _)

theorem scale_offsets {j d : ℕ} (hj : 34 ≤ j) (hd : scaleD j ≤ d) :
    8*scaleU j + d*(32*j*scaleT j) ≤ d*scaleM j := by
  let t := scaleT j
  let h := scaleH j
  have hD := (scaleD_sandwich hj).1
  have ht : t ≤ 16*h*d := hD.trans (Nat.mul_le_mul_left _ hd)
  have hg := Nat.mul_le_mul_right t ht
  have hjh : j ≤ h := by dsimp [h,scaleH]; omega
  have hjh' := Nat.mul_le_mul_right t (Nat.mul_le_mul_left d hjh)
  change 8*(t*t)+d*(32*j*t) ≤ d*(512*t*h)
  nlinarith only [hg,hjh',Nat.zero_le (d*t*h)]

theorem scaleStart_overlap {j : ℕ} (hj : 34 ≤ j) :
    scaleStart (j+1) ≤ ∑ p ∈ dyadPrimes (4*scaleU j), p := by
  let t := scaleT j
  let h := scaleH j
  have ht : 1 ≤ t := Nat.two_pow_pos _
  have hh : 2 ≤ h := by dsimp [h,scaleH]; omega
  have hh' : j+1 ≤ h := by dsimp [h,scaleH]; omega
  have ht' : scaleT (j+1) = 2*t := by simp [scaleT,t,pow_succ']
  have hh2 : scaleH (j+1) = h+2 := by dsimp [h,scaleH]; omega
  have hstart : scaleStart (j+1) ≤ 32768*t^3*h := by
    dsimp only [scaleStart,scaleM,scaleU]
    rw [ht',hh2]
    have a : t^2 ≤ t^3 := Nat.pow_le_pow_right ht (by decide)
    have b := Nat.mul_le_mul_left (t^2) hh'
    have c := Nat.mul_le_mul_right h a
    have d := Nat.mul_le_mul_left (t^3) (by omega : 2 ≤ h)
    have e : 1 ≤ t^3 := Nat.one_le_pow _ _ ht
    nlinarith only [a,b,c,d,e]
  have h2 : 2*h^2 ≤ h^3 := by rw [pow_succ h 2]; nlinarith [Nat.mul_le_mul_left (h^2) hh]
  have hg : 32768*h^3 < t := scale_growth hj
  have hhg : 32768*h*(h+2) ≤ t := by nlinarith [sq_nonneg (h:ℤ),Nat.mul_le_mul_left h hh]
  have hsm : (h+2)*scaleStart (j+1) ≤ (t*t)^2 := by
    have a := Nat.mul_le_mul_left (h+2) hstart
    have b := Nat.mul_le_mul_left (t^3) hhg
    nlinarith only [a,b]
  have hU : scaleU j = 2^(2*j) := by dsimp [scaleU,scaleT]; rw [two_mul,pow_add]
  have hm := tail_prime_mass (k := 2*j) (by omega)
  rw [← hU] at hm
  change (t*t)^2 ≤ (h+2)*_ at hm
  exact Nat.le_of_mul_le_mul_left (hsm.trans hm) (by omega)

theorem scaleStart_at_base : scaleStart 34 < 10^36 := by decide

/-- Locate the dyadic band for each integer above the finite bridge. -/
theorem exists_covering_scale {n : ℕ} (hn : scaleStart 34 ≤ n) :
    ∃ j : ℕ, 34 ≤ j ∧ scaleStart j ≤ n ∧
      n ≤ ∑ p ∈ dyadPrimes (4*scaleU j), p := by
  by_contra! h
  have retained : ∀ j ≥ 34, scaleStart j ≤ n := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hn
    | succ j hj ih => exact (scaleStart_overlap hj).trans (h j hj ih).le
  have hr := retained (n+34) (by omega)
  let j := n+34
  have hl : j ≤ scaleStart j := by
    have ht : 1 ≤ scaleT j := Nat.two_pow_pos _
    have h1 : j ≤ j*scaleT j := Nat.le_mul_of_pos_right _ ht
    have h2 : j*scaleT j ≤ scaleT j*(32*j*scaleT j) := by
      calc
        j*scaleT j ≤ 32*(j*scaleT j) := by omega
        _ = 32*j*scaleT j := by ring
        _ ≤ scaleT j*(32*j*scaleT j) := Nat.le_mul_of_pos_left _ ht
    exact h1.trans (h2.trans (Nat.le_add_left _ _))
  change n+34 ≤ scaleStart (n+34) at hl
  omega
end A167485Research

namespace A167485Research

/-- Bucket by position and residue; assign each non-minimum to the minimum of its bucket. -/
theorem frequent_gap {s : Finset ℕ} {u t D l M : ℕ} (ht : 0 < t) (hD : 0 < D)
    (hband : ∀ x ∈ s, u ≤ x ∧ x < u+t*t) (hwidth : t ≤ D*l)
    (hmany : t*D + l*M < s.card) :
    ∃ d A, D ≤ d ∧ d < t ∧ M ≤ A.card ∧ A ⊆ s ∧
      (A.image (· + d)) ⊆ s ∧ Disjoint A (A.image (· + d)) := by
  classical
  let key := fun x : ℕ => ((x-u)/t,x%D)
  let piv := fun k : ℕ × ℕ => sInf {x : ℕ | x ∈ s ∧ key x = k}
  have spec (x) (hx : x ∈ s) : piv (key x) ∈ s ∧ key (piv (key x)) = key x :=
    Nat.sInf_mem (s := {z : ℕ | z ∈ s ∧ key z = key x}) ⟨x,hx,rfl⟩
  have le_piv (x) (hx : x ∈ s) : piv (key x) ≤ x :=
    Nat.sInf_le (show x ∈ {z : ℕ | z ∈ s ∧ key z = key x} from ⟨hx,rfl⟩)
  let keys := (Finset.range t) ×ˢ (Finset.range D)
  let bases := (s.image key).image piv
  have hsub : s.image key ⊆ keys := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨h1,h2⟩ := hband x hx
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul ht).mpr (by omega)),
      Finset.mem_range.mpr (Nat.mod_lt _ hD)⟩
  have bc : bases.card ≤ t*D := calc
    _ ≤ (s.image key).card := Finset.card_image_le
    _ ≤ keys.card := Finset.card_le_card hsub
    _ = _ := by simp [keys]
  have bs : bases ⊆ s := by
    intro x hx
    obtain ⟨_,hk,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hk
    exact (spec v hv).1
  let rest := s \ bases
  have rc : l*M < rest.card := by
    have := Finset.card_sdiff_add_card_eq_card bs
    dsimp [rest]; omega
  let gap := fun x => x/D - piv (key x)/D
  have facts (x) (hx : x ∈ rest) :
      x = piv (key x) + D*gap x ∧ 0 < gap x ∧ D*gap x < t := by
    obtain ⟨hx,hout⟩ := Finset.mem_sdiff.mp hx
    let p := piv (key x)
    have hpk := spec x hx
    have hp := hband p hpk.1
    have hxb := hband x hx
    have hlt : p < x := lt_of_le_of_ne (le_piv x hx) (by
      intro e; apply hout; rw [← e]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem key hx))
    have heq : p%D = x%D := congrArg Prod.snd hpk.2
    have hbin : (p-u)/t = (x-u)/t := congrArg Prod.fst hpk.2
    have hdiv : p/D ≤ x/D := Nat.div_le_div_right hlt.le
    have hid : x = p + D*gap x := by
      change x = p + D*(x/D-p/D)
      rw [Nat.mul_sub]
      have e1 := Nat.mod_add_div x D
      have e2 := Nat.mod_add_div p D
      have e3 := Nat.mul_le_mul_left D hdiv
      omega
    have hb1 := Nat.mod_add_div (p-u) t
    have hb2 := Nat.mod_add_div (x-u) t
    rw [hbin] at hb1
    have hb3 := Nat.mod_lt (x-u) ht
    refine ⟨hid, ?_, by omega⟩
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero, Nat.add_zero] at hid
    omega
  have maps (x) (hx : x ∈ rest) : gap x ∈ Finset.Icc 1 l := by
    have f := facts x hx
    have hl := lt_of_lt_of_le f.2.2 hwidth
    exact Finset.mem_Icc.mpr ⟨f.2.1,(Nat.lt_of_mul_lt_mul_left hl).le⟩
  obtain ⟨j,hj,hbig⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps
    (show (Finset.Icc 1 l).card*M < rest.card by simpa using rc)
  let S := rest.filter (fun x => gap x = j)
  have hS : M < S.card := hbig
  have props (x) (hx : x ∈ S) : x = piv (key x) + D*j ∧ D*j<t ∧ piv (key x) ∈ bases := by
    obtain ⟨hr,hj⟩ := Finset.mem_filter.mp hx
    have f := facts x hr
    rw [hj] at f
    exact ⟨f.1,f.2.2,Finset.mem_image_of_mem _ (Finset.mem_image_of_mem key (Finset.mem_sdiff.mp hr).1)⟩
  let A := S.image (fun x => piv (key x))
  have eqim : A.image (· + D*j) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨_,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
      rwa [← (props z hz).1]
    · intro hx
      exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ hx,(props x hx).1.symm⟩
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  refine ⟨D*j,A, Nat.le_mul_of_pos_right _ (Finset.mem_Icc.mp hj).1, (props z hz).2.1, ?_, ?_, ?_, ?_⟩
  · have := Finset.card_image_le (f := (· + D*j)) (s := A); rw [eqim] at this; omega
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact bs (props z hz).2.2
  · rw [eqim]; exact fun _ hx => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
  · rw [eqim]; apply Finset.disjoint_left.mpr
    intro x hx hsx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hsx).1).2 (props z hz).2.2
end A167485Research

namespace A167485Research

private def subsetResidues (d : ℕ) (S : Finset ℕ) : Finset (ZMod d) :=
  S.powerset.image fun (T : Finset ℕ) => ∑ p ∈ T, (p : ZMod d)

private theorem mem_subsetResidues {d : ℕ} {S : Finset ℕ} {x : ZMod d} :
    x ∈ subsetResidues d S ↔ ∃ T ⊆ S, ∑ p ∈ T, (p : ZMod d) = x := by
  simp [subsetResidues]

private theorem subsetResidues_mono (d : ℕ) {S T : Finset ℕ} (h : S ⊆ T) :
    subsetResidues d S ⊆ subsetResidues d T := by
  intro x hx
  obtain ⟨U,hU,rfl⟩ := mem_subsetResidues.mp hx
  exact mem_subsetResidues.mpr ⟨U,hU.trans h,rfl⟩

private theorem translate_mem {d p : ℕ} {S : Finset ℕ} (hp : p ∉ S) {x : ZMod d}
    (hx : x ∈ subsetResidues d S) : x+p ∈ subsetResidues d (insert p S) := by
  obtain ⟨T,hT,rfl⟩ := mem_subsetResidues.mp hx
  refine mem_subsetResidues.mpr ⟨insert p T, Finset.insert_subset_insert _ hT, ?_⟩
  rw [Finset.sum_insert (fun h => hp (hT h)), add_comm]

private theorem grow_residues {d p : ℕ} [NeZero d] {S : Finset ℕ}
    (hp : p ∉ S) (hunit : p.Coprime d) (hne : subsetResidues d S ≠ Finset.univ) :
    subsetResidues d S ⊂ subsetResidues d (insert p S) := by
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨subsetResidues_mono d (Finset.subset_insert _ _), ?_⟩
  intro heq
  apply hne
  apply Finset.eq_univ_of_forall
  intro x
  have hall (n : ℕ) : (n : ZMod d) * p ∈ subsetResidues d S := by
    induction n with
    | zero => exact mem_subsetResidues.mpr ⟨∅,Finset.empty_subset _,by simp⟩
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, heq]
      exact translate_mem hp ih
  let u := ZMod.unitOfCoprime p hunit
  have hh := hall ((x * (↑u⁻¹ : ZMod d)).val)
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime p hunit] at hh
  change x * (↑u⁻¹ : ZMod d) * ↑u ∈ subsetResidues d S at hh
  simpa only [mul_assoc, Units.inv_mul, mul_one] using hh

private theorem residue_lower_bound {d : ℕ} [NeZero d] (S : Finset ℕ)
    (hc : ∀ p ∈ S, p.Coprime d) :
    min d (S.card+1) ≤ (subsetResidues d S).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [subsetResidues]
  | @insert p S hp ih =>
    obtain hcp := hc p (Finset.mem_insert_self _ _)
    obtain h := ih fun q hq => hc q (Finset.mem_insert_of_mem hq)
    rw [Finset.card_insert_of_notMem hp]
    by_cases heq : subsetResidues d S = Finset.univ
    · have hg := Finset.card_le_card (subsetResidues_mono d (Finset.subset_insert p S))
      rw [heq,Finset.card_univ,ZMod.card] at hg
      omega
    · have hg := Finset.card_lt_card (grow_residues hp hcp heq)
      omega

/-- An attained integer representative of any residue, selected from the unused pool. -/
theorem representative_of_coprime {d : ℕ} (hd : 0 < d) (S : Finset ℕ)
    (hc : ∀ p ∈ S, p.Coprime d) (hn : d ≤ S.card+1) (n : ℕ) :
    ∃ T ⊆ S, (∑ p ∈ T, p) ≡ n [MOD d] := by
  let : NeZero d := ⟨hd.ne'⟩
  have hg := residue_lower_bound S hc
  have heq : subsetResidues d S = Finset.univ := by
    apply Finset.eq_univ_of_card
    apply le_antisymm (Finset.card_le_univ _)
    simpa [ZMod.card,min_eq_left hn] using hg
  have hm : (n : ZMod d) ∈ subsetResidues d S := heq ▸ Finset.mem_univ _
  obtain ⟨T,hT,ht⟩ := mem_subsetResidues.mp hm
  exact ⟨T,hT,(ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using ht)⟩

/-- A full progression in one pool and representatives from a disjoint pool
fill all the intermediate values once there is room for the correction sum. -/
theorem interval_of_progression_coprime {d B M : ℕ} (hd : 0 < d)
    (P S : Finset ℕ) (hdis : Disjoint P S) (hc : ∀ p ∈ S, p.Coprime d)
    (hcard : d ≤ S.card+1)
    (hprog : ∀ j ≤ M, ∃ U ⊆ P, ∑ p ∈ U, p = B + d*j)
    (n : ℕ) (hlo : B + (∑ p ∈ S, p) ≤ n) (hhi : n ≤ B+d*M) :
    ∃ W ⊆ P ∪ S, ∑ p ∈ W, p = n := by
  obtain ⟨T,hT,hmod⟩ := representative_of_coprime hd S hc hcard (n-B)
  have hsum : (∑ p ∈ T, p) ≤ ∑ p ∈ S, p := Finset.sum_le_sum_of_subset hT
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hmod
  have hmul : d*j ≤ d*M := by omega
  have hle := Nat.le_of_mul_le_mul_left hmul hd
  obtain ⟨U,hU,hu⟩ := hprog j hle
  refine ⟨U ∪ T, Finset.union_subset_union hU hT, ?_⟩
  rw [Finset.sum_union (hdis.mono hU hT),hu]
  omega

/-- Take one element from each disjoint pair at distance d. Switching any j
pairs to their right endpoints realizes the corresponding progression term. -/
theorem fixed_pairs_progression (A : Finset ℕ) (d : ℕ)
    (hpair : Disjoint A (A.image (·+d))) (j : ℕ) (hj : j ≤ A.card) :
    ∃ U ⊆ A ∪ A.image (·+d), (∑ p ∈ U, p) = (∑ p ∈ A, p) + d*j := by
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hj
  have hsub : T.image (·+d) ⊆ A.image (·+d) := Finset.image_subset_image hT
  refine ⟨(A \ T) ∪ T.image (·+d), Finset.union_subset_union Finset.sdiff_subset hsub, ?_⟩
  rw [Finset.sum_union (hpair.mono Finset.sdiff_subset hsub), Finset.sum_image]
  · have hs : (∑ p ∈ A \ T, p) + ∑ p ∈ T, p = ∑ p ∈ A, p := Finset.sum_sdiff hT
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [← add_assoc, hs]
    change _ + j*d = _ + d*j
    rw [Nat.mul_comm j d]
  · intro a _ b _ h; exact Nat.add_right_cancel h

theorem interval_of_disjoint_pairs (A S : Finset ℕ) (d : ℕ) (hd : 0 < d)
    (hpairs : Disjoint A (A.image (·+d))) (hdis : Disjoint (A ∪ A.image (·+d)) S)
    (hc : ∀ p ∈ S, p.Coprime d) (hn : d ≤ S.card+1) (n : ℕ)
    (hlo : (∑ p ∈ A, p) + ∑ p ∈ S, p ≤ n)
    (hhi : n ≤ (∑ p ∈ A, p) + d*A.card) :
    ∃ W ⊆ (A ∪ A.image (·+d)) ∪ S, ∑ p ∈ W, p = n :=
  interval_of_progression_coprime hd _ _ hdis hc hn (fixed_pairs_progression A d hpairs) n hlo hhi

end A167485Research

namespace A167485Research

/-- Append any disjoint finite family whose members each fit the initial width. -/
theorem cover_union_small {P : Finset ℕ} {lo hi : ℕ} (hle : lo ≤ hi)
    (hP : ∀ n, lo ≤ n → n ≤ hi → Attains P n)
    (T : Finset ℕ) (hd : Disjoint P T) (hgap : ∀ p ∈ T, lo+p ≤ hi+1) :
    ∀ n, lo ≤ n → n ≤ hi + ∑ p ∈ T, p → Attains (P ∪ T) n := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hP
  | @insert p T hp ih =>
    have ih' := ih (hd.mono_right (Finset.subset_insert _ _))
      (fun q hq => hgap q (Finset.mem_insert_of_mem hq))
    have hpf : p ∉ P := fun h => Finset.disjoint_left.mp hd h (Finset.mem_insert_self _ _)
    have hp' : p ∉ P ∪ T := by simp [hp,hpf]
    have hnew := extend_interval (by omega : lo ≤ hi + ∑ q ∈ T, q) ih' hp'
      (by have := hgap p (Finset.mem_insert_self _ _); omega)
    simpa only [Finset.union_insert, Finset.sum_insert hp, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using hnew

private abbrev primeTail (old top : ℕ) := (Finset.Ioc old top).filter Nat.Prime

private theorem primeTail_mem {old top p : ℕ} :
    p ∈ primeTail old top ↔ old < p ∧ p ≤ top ∧ p.Prime := by
  simp [primeTail, and_assoc]

private theorem primeTail_succ {old top : ℕ} :
    primeTail old (top+1) = if old < top+1 ∧ (top+1).Prime
      then insert (top+1) (primeTail old top) else primeTail old top := by
  ext p
  split
  · rename_i h
    simp only [primeTail_mem,Finset.mem_insert]
    by_cases h' : p = top+1
    · subst p; simp [h.1,h.2]
    · constructor
      · rintro ⟨hp,hl,hp'⟩; exact Or.inr ⟨hp,by omega,hp'⟩
      · rintro (he | ⟨hp,hl,hp'⟩)
        · exact False.elim (h' he)
        · exact ⟨hp,by omega,hp'⟩
  · rename_i h
    simp only [primeTail_mem]
    constructor
    · rintro ⟨hp,hl,hp'⟩
      have hneq : p ≠ top+1 := by rintro rfl; exact h ⟨hp,hp'⟩
      exact ⟨hp,by omega,hp'⟩
    · rintro ⟨hp,hl,hp'⟩; exact ⟨hp,by omega,hp'⟩

/-- Append every prime through top, even when this exceeds the initial width.
Each appended prime pays for the next one, by Bertrand's postulate. -/
theorem tail_primes_cover {P : Finset ℕ} {old lo hi : ℕ} (hold : 0 < old)
    (hpool : ∀ p ∈ P, p ≤ old) (hle : lo ≤ hi)
    (hP : ∀ n, lo ≤ n → n ≤ hi → Attains P n) (hw : lo+2*old ≤ hi+1) (top : ℕ) :
    ∀ n, lo ≤ n → n ≤ hi + ∑ p ∈ (Finset.Ioc old top).filter Nat.Prime, p →
      Attains (P ∪ (Finset.Ioc old top).filter Nat.Prime) n := by
  suffices aux : (∀ n, lo ≤ n → n ≤ hi + ∑ p ∈ primeTail old top, p →
      Attains (P ∪ primeTail old top) n) ∧
      (∀ q ∈ primeTail old top, lo+2*q ≤ hi + (∑ p ∈ primeTail old top, p) + 1) by
    exact aux.1
  induction top with
  | zero => simpa [primeTail] using hP
  | succ top ih =>
    rw [primeTail_succ]
    split
    · rename_i h
      have hf : top+1 ∉ primeTail old top := fun hm => by
        have := (primeTail_mem.mp hm).2.1; omega
      have hfP : top+1 ∉ P := fun hm => by have := hpool _ hm; omega
      have hgap : lo + (top+1) ≤ hi + (∑ p ∈ primeTail old top, p) + 1 := by
        by_cases hs : top+1 ≤ 2*old
        · omega
        obtain ⟨q, hqprime, hqgt, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul
          (top/2) (by omega)
        have hm := primeTail_mem.mpr (show old < q ∧ q ≤ top ∧ q.Prime from
          ⟨by omega, by omega, hqprime⟩)
        have := ih.2 q hm; omega
      have hf' : top+1 ∉ P ∪ primeTail old top := by simp [hf,hfP]
      have hcov := extend_interval (by omega : lo ≤ hi + ∑ p ∈ primeTail old top, p) ih.1 hf' hgap
      rw [Finset.sum_insert hf, Finset.union_insert]
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hcov
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · omega
        · have := ih.2 q hq; omega
    · exact ih

end A167485Research

namespace A167485Research

private theorem filter_prefix (xs : List ℕ) (c : ℕ) (hs : xs.Pairwise (· ≤ ·)) :
    ∃ j, xs.take j = xs.filter (· < c) := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons x xs ih =>
    obtain ⟨hall,ht⟩ := List.pairwise_cons.mp hs
    by_cases hx : x < c
    · obtain ⟨j,hj⟩ := ih ht
      exact ⟨j+1, by simp [hx,hj]⟩
    · refine ⟨0, ?_⟩
      have he : xs.filter (· < c) = [] := List.filter_eq_nil_iff.mpr
        fun z hz => by have := hall z hz; simp; omega
      simp [hx,he]

private theorem prime_mem_of_dvd {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ ∏ p ∈ s, p) : q ∈ s := by
  obtain ⟨p,hp,hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hd
  have he : q = p := ((Nat.dvd_prime (hs _ hp)).mp hqp).resolve_left hq.ne_one
  exact he ▸ hp

/-- The beginning of the sorted divisor list of a product of distinct primes
whose largest member is below the square of their common lower bound. -/
theorem prime_subset_prefix (s : Finset ℕ) (b : ℕ) (hb : 2 ≤ b)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ b ≤ p ∧ p < b*b) :
    ∃ j, ((((∏ p ∈ s, p).divisors.sort (· ≤ ·)).take j).sum) = 1 + ∑ p ∈ s, p := by
  let m := ∏ p ∈ s, p
  have hm : 0 < m := Finset.prod_pos (fun p hp => (hs p hp).1.pos)
  have prime_mem {q : ℕ} (hq : q.Prime) (h : q ∣ m) := prime_mem_of_dvd (fun p hp => (hs p hp).1) hq h
  have hset : m.divisors.filter (· < b*b) = insert 1 s := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, hm.ne', ne_eq,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨hd,hsmall⟩
      by_cases h1 : d = 1
      · exact Or.inl h1
      obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨v,he⟩ := hqd
      have hqm : q ∣ m := dvd_trans ⟨v,he⟩ hd
      have hqs := prime_mem hq hqm
      by_cases hv : v = 1
      · exact Or.inr (by simpa [he,hv] using hqs)
      obtain ⟨r,hr,hrv⟩ := Nat.exists_prime_and_dvd hv
      have hvm : v ∣ m := dvd_trans (he ▸ dvd_mul_left v q) hd
      have hrs := prime_mem hr (dvd_trans hrv hvm)
      have hvpos : 0 < v := by
        by_contra! hn
        have : d = 0 := by simp [he,Nat.eq_zero_of_le_zero hn]
        simp [this, hm.ne'] at hd
      have hrv' := Nat.le_of_dvd hvpos hrv
      have hprod := Nat.mul_le_mul (hs q hqs).2.1 (le_trans (hs r hrs).2.1 hrv')
      omega
    · rintro (rfl | h)
      · exact ⟨one_dvd _, by nlinarith⟩
      · exact ⟨Finset.dvd_prod_of_mem id h,(hs _ h).2.2⟩
  obtain ⟨j,hj⟩ := filter_prefix (m.divisors.sort (· ≤ ·)) (b*b) (Finset.pairwise_sort _ _)
  refine ⟨j, ?_⟩
  change ((m.divisors.sort (· ≤ ·)).take j).sum = _
  rw [hj]
  have hmulti : ((m.divisors.sort (· ≤ ·)).filter (· < b*b) : Multiset ℕ) =
      (insert 1 s).val := by
    rw [← hset]
    change Multiset.filter (· < b*b) (↑(m.divisors.sort (· ≤ ·)) : Multiset ℕ) = _
    rw [Finset.sort_eq]; rfl
  have hsum := congrArg Multiset.sum hmulti
  have h1 : 1 ∉ s := fun h => (hs 1 h).1.not_dvd_one (dvd_refl _)
  simpa [h1, Multiset.sum_coe] using hsum
end A167485Research

namespace A167485Research
open Finset

/-- Assemble one large-scale interval from the count estimates. The endpoints refer to
the divisor sum itself, including the initial divisor one. -/
theorem large_band_coverage {j t D l M : ℕ} (hj : 24 ≤ j) (ht : t = 2^j)
    (hD : 0 < D) (hl : t ≤ D*l)
    (hcount : t*D+l*M < (dyadPrimes (t*t)).card)
    (hwidth : 8*(t*t) + D*(32*j*t) ≤ D*M)
    (hreserve : 32*j*t < t*t) (htbig : 3 < t) (n : ℕ)
    (hnlo : 1+2*(t*t)*M+t*(32*j*t) ≤ n)
    (hnhi : n ≤ ∑ p ∈ dyadPrimes (4*(t*t)), p) :
    ∃ m > 0, ∃ k, ((m.divisors.sort (· ≤ ·)).take k).sum = n := by
  classical
  let u := t*t
  have hu : 0 < u := Nat.mul_pos (by omega) (by omega)
  have prop {v p : ℕ} (hp : p ∈ dyadPrimes v) : p.Prime ∧ v < p ∧ p ≤ 2*v := by
    have h := mem_filter.mp hp
    exact ⟨h.2,mem_Ioc.mp h.1⟩
  obtain ⟨d, A0, hdD, hdt, hM, has, hbs, hdis⟩ := frequent_gap
    (s := dyadPrimes u) (u := u+1) (by omega : 0<t) hD
    (fun x hx => by obtain ⟨_, h1,h2⟩ := prop hx; dsimp [u] at *; omega) hl hcount
  obtain ⟨A,hA,ac⟩ := exists_subset_card_eq hM
  have hAA : A ⊆ dyadPrimes u := hA.trans has
  have hAB : A.image (·+d) ⊆ dyadPrimes u := (image_subset_image hA).trans hbs
  obtain ⟨S0,hSc,hSp⟩ := reserve_prime_count hj
  rw [← ht] at hSc hSp
  obtain ⟨S,hS,sc⟩ := exists_subset_card_eq (hdt.le.trans hSc)
  have ps {p} (hp : p ∈ S) := hSp p (hS hp)
  have hsdis : Disjoint (A ∪ A.image (·+d)) S := by
    apply disjoint_left.mpr
    intro x hx hy
    have hm := (union_subset hAA hAB) hx
    have hu' := (prop hm).2.1
    have hx' := (ps hy).2.2
    omega
  let P := (A ∪ A.image (·+d)) ∪ S
  let B := ∑ p ∈ A, p
  let R := ∑ p ∈ S, p
  have Rle : R ≤ d*(32*j*t) := by
    calc
      R ≤ S.card • (32*j*t) := Finset.sum_le_card_nsmul _ _ _ (fun p hp => (ps hp).2.2)
      _ = _ := by simp [sc]
  have Ble : B ≤ M*(2*u) := by
    calc
      B ≤ A.card • (2*u) := Finset.sum_le_card_nsmul _ _ _ (fun p hp => (prop (hAA hp)).2.2)
      _ = _ := by simp [ac]
  have hcop (p) (hp : p ∈ S) : p.Coprime d := by
    apply (ps hp).1.coprime_iff_not_dvd.mpr
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := (ps hp).2.1; omega)
  have hbase : ∀ v, B+R ≤ v → v ≤ B+d*M → Attains P v := by
    intro v hlo hhi
    apply interval_of_disjoint_pairs A S d (by omega)
      (hdis.mono hA (image_subset_image hA)) hsdis hcop (by omega) v hlo
    simpa [ac] using hhi
  have hdwidth : R+8*u ≤ d*M := by
    have hm : 32*j*t ≤ M := by
      have hmult : D*(32*j*t) ≤ D*M := by omega
      exact Nat.le_of_mul_le_mul_left hmult hD
    have he1 := Nat.mul_le_mul_left (d-D) hm
    have he2 := Nat.sub_add_cancel hdD
    have e1 : (d-D)*(32*j*t) + D*(32*j*t) = d*(32*j*t) := by rw [← Nat.add_mul,he2]
    have e2 : (d-D)*M + D*M = d*M := by rw [← Nat.add_mul,he2]
    dsimp [u]; omega
  have pP {p} (hp : p ∈ P) : p.Prime ∧ 3*t < p ∧ p ≤ 2*u := by
    rcases mem_union.mp hp with h | h
    · obtain ⟨hp,hlo,hhi⟩ := prop ((union_subset hAA hAB) h)
      have hu' : 3*t ≤ u := Nat.mul_le_mul_right t htbig.le
      exact ⟨hp,by omega,hhi⟩
    · obtain ⟨hp,hlo,hhi⟩ := ps h
      exact ⟨hp,hlo,by dsimp [u]; omega⟩
  let T := dyadPrimes (4*u)
  have hPT : Disjoint P T := by
    apply disjoint_left.mpr; intro p hp ht'
    have := (pP hp).2.2; have := (prop ht').2.1; omega
  have hstart : B+R+1 ≤ n := by
    have := Nat.mul_le_mul_right (32*j*t) hdt.le
    rw [Nat.mul_comm M] at Ble
    dsimp [u] at Ble; omega
  obtain ⟨W,hW,hval⟩ := cover_union_small (by omega : B+R≤B+d*M) hbase T hPT
    (fun p hp => by have := (prop hp).2.2; omega)
    (n-1) (by omega) (by change n ≤ ∑ p ∈ T, p at hnhi; omega)
  have hW' : ∀ p ∈ W, p.Prime ∧ 3*t ≤ p ∧ p < (3*t)*(3*t) := by
    intro p hp
    have he : 8*u < (3*t)*(3*t) := by dsimp [u]; nlinarith
    rcases mem_union.mp (hW hp) with h | h
    · obtain ⟨hpp,hlo,hhi⟩ := pP h
      exact ⟨hpp,hlo.le,by omega⟩
    · obtain ⟨hpp,hlo,hhi⟩ := prop h
      have hut : 3*t ≤ u := Nat.mul_le_mul_right t htbig.le
      exact ⟨hpp,by omega,by omega⟩
  obtain ⟨k,hk⟩ := prime_subset_prefix W (3*t) (by omega) hW'
  exact ⟨_,Finset.prod_pos (fun p hp => (hW' p hp).1.pos), k, by rw [hk,hval]; omega⟩
end A167485Research

namespace A167485Research

theorem from_scale_start (n : ℕ) (hn : scaleStart 34 ≤ n) :
    ∃ m > 0, ∃ k, ((m.divisors.sort (· ≤ ·)).take k).sum = n := by
  obtain ⟨j,hj,hlo,hhi⟩ := exists_covering_scale hn
  have hb : 3 < scaleT j := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤j)
    change 3<2^j
    omega
  exact large_band_coverage (j := j) (by omega) rfl (scaleD_pos hj)
    (scale_bins_cover hj) (scale_band_enough hj) (scale_offsets hj le_rfl)
    (scale_prime_range hj) hb n hlo hhi
end A167485Research

namespace A167485Research

private theorem sorted_divs (m : ℕ) (hm : 0 < m) :
    (Nat.divisors m).sort (· ≤ ·) = (List.range (m+1)).filter (fun d => d ∣ m) := by
  apply List.SortedLT.eq_of_mem_iff
  · exact Finset.sortedLT_sort _
  · exact (List.pairwise_lt_range.filter _).sortedLT
  intro d
  simp only [Finset.mem_sort, Nat.mem_divisors, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h,_⟩
    exact ⟨by have := Nat.le_of_dvd hm h; omega, h⟩
  · rintro ⟨_,h⟩
    exact ⟨h,hm.ne'⟩

/-- Explicit divisor-prefix witnesses for all admissible targets below 88. -/
theorem small_prefix (n : ℕ) (hn : n < 88) (h2 : n ≠ 2) (h5 : n ≠ 5) :
    ∃ m > 0, ∃ j : ℕ, (((Nat.divisors m).sort (· ≤ ·)).take j).sum = n := by
  interval_cases n
  · exact ⟨1, by decide, 0, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨1, by decide, 1, by rw [sorted_divs _ (by decide)]; decide⟩
  · contradiction
  · exact ⟨2, by decide, 2, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨3, by decide, 2, by rw [sorted_divs _ (by decide)]; decide⟩
  · contradiction
  · exact ⟨5, by decide, 2, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨4, by decide, 3, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨7, by decide, 2, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨15, by decide, 3, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨12, by decide, 4, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨21, by decide, 3, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨6, by decide, 4, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨9, by decide, 3, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨13, by decide, 2, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨8, by decide, 4, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨12, by decide, 5, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨30, by decide, 5, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨10, by decide, 4, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨42, by decide, 5, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨19, by decide, 2, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨18, by decide, 5, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨20, by decide, 5, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨57, by decide, 3, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨14, by decide, 4, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨36, by decide, 6, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨46, by decide, 3, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨30, by decide, 6, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨12, by decide, 6, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨102, by decide, 5, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨29, by decide, 2, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨16, by decide, 5, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨21, by decide, 4, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨42, by decide, 6, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨62, by decide, 3, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨84, by decide, 7, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨22, by decide, 4, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨36, by decide, 7, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨37, by decide, 2, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨18, by decide, 6, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨27, by decide, 4, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨63, by decide, 5, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨20, by decide, 6, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨50, by decide, 5, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨43, by decide, 2, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨66, by decide, 6, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨52, by decide, 5, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨129, by decide, 3, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨33, by decide, 4, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨75, by decide, 5, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨40, by decide, 7, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨78, by decide, 6, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨48, by decide, 8, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨220, by decide, 7, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨34, by decide, 4, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨36, by decide, 8, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨28, by decide, 6, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨49, by decide, 3, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨60, by decide, 9, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨265, by decide, 3, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨24, by decide, 8, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨132, by decide, 8, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨61, by decide, 2, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨32, by decide, 6, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨56, by decide, 7, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨117, by decide, 5, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨54, by decide, 7, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨100, by decide, 7, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨67, by decide, 2, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨90, by decide, 9, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨84, by decide, 9, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨201, by decide, 3, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨30, by decide, 8, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨98, by decide, 5, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨70, by decide, 7, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨190, by decide, 6, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨48, by decide, 9, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨219, by decide, 3, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨45, by decide, 6, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨144, by decide, 10, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨57, by decide, 4, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨126, by decide, 9, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨108, by decide, 9, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨237, by decide, 3, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨44, by decide, 6, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨180, by decide, 11, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨120, by decide, 11, by rw [sorted_divs _ (by decide)]; decide⟩
  · exact ⟨72, by decide, 10, by rw [sorted_divs _ (by decide)]; decide⟩
end A167485Research

namespace A167485Research

private def seedPick (pool : List ℕ) (n : ℕ) :=
  ∃ s : Finset ℕ, (∀ x ∈ s, x ∈ pool) ∧ ∑ x ∈ s, x = n

private def pairTerms : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (p,g)::tail => p :: (p+2*g) :: pairTerms tail

private def pairBase (cert : List (ℕ × ℕ)) : ℕ := (cert.map Prod.fst).sum
private def pairWidth (cert : List (ℕ × ℕ)) : ℕ := (cert.map Prod.snd).sum

private def pairOK : List (ℕ × ℕ) → Bool
  | [] => true
  | (_,g)::tail => decide (g ≤ pairWidth tail + 1) && pairOK tail

private theorem append_pick {l L : List ℕ} {p v : ℕ} (fresh : p ∉ l)
    (inc : ∀ x ∈ l, x ∈ L) (hp : p ∈ L) (h : seedPick l v) : seedPick L (p+v) := by
  obtain ⟨s, hs, he⟩ := h
  refine ⟨insert p s, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · exact inc _ (hs _ hx)
  · rw [Finset.sum_insert (fun hm => fresh (hs p hm)), he]

private theorem pair_sound (cert : List (ℕ × ℕ)) (hw : pairOK cert = true)
    (hd : (pairTerms cert).Nodup) :
    ∀ j ≤ pairWidth cert, seedPick (pairTerms cert) (pairBase cert + 2*j) := by
  induction cert with
  | nil =>
    intro j hj
    have hj' : j = 0 := by simpa [pairWidth] using hj
    exact ⟨∅, by simp, by simp [hj',pairBase]⟩
  | cons h tail ih =>
    obtain ⟨p,g⟩ := h
    simp only [pairTerms, List.nodup_cons] at hd
    simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq] at hw
    intro j hj
    have hlen : j ≤ g + pairWidth tail := hj
    have hin : ∀ x ∈ pairTerms tail, x ∈ pairTerms ((p,g)::tail) := by
      intro x hx; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    by_cases hsmall : j ≤ pairWidth tail
    · have h := append_pick (p:=p) (l:=pairTerms tail)
          (fun hx => hd.1 (List.mem_cons_of_mem _ hx)) hin (by simp [pairTerms])
          (ih hw.2 hd.2.2 j hsmall)
      simpa [pairBase, Nat.add_assoc] using h
    · have hs := ih hw.2 hd.2.2 (j-g) (by omega)
      have h := append_pick hd.2.1 hin (by simp [pairTerms]) hs
      have heq : p + 2*g + (pairBase tail + 2*(j-g)) =
          pairBase ((p,g)::tail) + 2*j := by
        change _ = (p + pairBase tail) + 2*j
        omega
      simpa only [heq] using h

def finitePrimeSeed (s cap lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n ≤ hi → ∃ picked : Finset ℕ,
    (∀ p ∈ picked, s ≤ p ∧ p ≤ cap ∧ p.Prime) ∧ ∑ p ∈ picked, p = n

private theorem bridge_sound (cert : List (ℕ × ℕ)) (extra s cap : ℕ)
    (hw : pairOK cert = true) (hd : (extra :: pairTerms cert).Nodup)
    (hodd : extra % 2 = 1)
    (hp : ∀ p ∈ extra :: pairTerms cert, s ≤ p ∧ p ≤ cap ∧ p.Prime) :
    finitePrimeSeed s cap (pairBase cert+extra) (pairBase cert+2*pairWidth cert) := by
  intro n hlo hhi
  obtain ⟨hf, hd⟩ := List.nodup_cons.mp hd
  have hPick : seedPick (extra::pairTerms cert) n := by
    by_cases par : (n-pairBase cert)%2 = 0
    · let j := (n-pairBase cert)/2
      have hj : j ≤ pairWidth cert := by dsimp [j]; omega
      obtain ⟨g,hg,he⟩ := pair_sound cert hw hd j hj
      exact ⟨g,fun p h => List.mem_cons_of_mem _ (hg p h), by dsimp [j] at he; omega⟩
    · let j := (n-pairBase cert-extra)/2
      have hj : j ≤ pairWidth cert := by dsimp [j]; omega
      have h := append_pick hf (fun x h => List.mem_cons_of_mem extra h)
          (List.mem_cons_self) (pair_sound cert hw hd j hj)
      have eq : extra + (pairBase cert + 2*j) = n := by dsimp [j]; omega
      exact eq ▸ h
  obtain ⟨g,hg,he⟩ := hPick
  exact ⟨g,fun p h => hp p (hg p h),he⟩
end A167485Research

namespace A167485Research

private def seedMask : List ℕ → ℕ
  | [] => 1
  | p::l => let m := seedMask l; m ||| (m <<< p)

private theorem seedMask_sound (l : List ℕ) (hd : l.Nodup) (n : ℕ)
    (h : (seedMask l).testBit n = true) : seedPick l n := by
  induction l generalizing n with
  | nil =>
    have hn := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    exact ⟨∅,by simp,by simp [hn]⟩
  | cons p l ih =>
    obtain ⟨hf,hd⟩ := List.nodup_cons.mp hd
    simp only [seedMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft] at h
    rcases h with hy | hy
    · obtain ⟨s,hs,he⟩ := ih hd _ hy
      exact ⟨s,fun x hx => List.mem_cons_of_mem _ (hs x hx), he⟩
    · have hy' : p ≤ n ∧ (seedMask l).testBit (n-p) = true := by
        simpa using hy
      have h := append_pick hf (fun x hx => List.mem_cons_of_mem p hx) List.mem_cons_self
        (ih hd _ hy'.2)
      simpa [Nat.add_sub_of_le hy'.1] using h

private theorem small_seed_sound (l : List ℕ) (s cap lo count : ℕ) (hd : l.Nodup)
    (hp : ∀ p ∈ l, s ≤ p ∧ p ≤ cap ∧ p.Prime)
    (hok : (List.range (count+1)).all (fun k => (seedMask l).testBit (lo+k)) = true) :
    finitePrimeSeed s cap lo (lo+count) := by
  intro n hlo hhi
  have hn := List.all_eq_true.mp hok (n-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hlo] at hn
  obtain ⟨g,hg,he⟩ := seedMask_sound _ hd n hn
  exact ⟨g, fun p h => hp _ (hg p h), he⟩
end A167485Research

namespace A167485Research

private structure PCert where
  pred : ℕ
  base : ℕ
  factors : List ℕ

private def PCert.val (c : PCert) := c.pred + 1

private def PCert.check (c : PCert) (known : List ℕ) : Bool :=
  let a : ZMod (c.pred+1) := c.base
  c.pred != 0 && c.factors.prod == c.pred &&
    c.factors.all (fun q => q ∈ known) &&
    decide (npowBinRecAuto c.pred a = 1) &&
    c.factors.all (fun q => decide (npowBinRecAuto (c.pred/q) a ≠ 1))

private lemma prime_mem_factors {p : ℕ} (hp : p.Prime) {l : List ℕ}
    (h : ∀ q ∈ l, q.Prime) (hdvd : p ∣ l.prod) : p ∈ l := by
  induction l with
  | nil => exact False.elim (hp.not_dvd_one hdvd)
  | cons a t ih =>
    rcases hp.dvd_mul.mp hdvd with h1|h2
    · have ha := h a List.mem_cons_self
      have eq := ((Nat.dvd_prime ha).mp h1).resolve_left hp.ne_one
      exact List.mem_cons.mpr (Or.inl eq)
    · exact List.mem_cons_of_mem _ (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) h2)

private theorem PCert.sound {c : PCert} {known : List ℕ}
    (h : ∀ q ∈ known, q.Prime) (ok : c.check known = true) : c.val.Prime := by
  simp only [PCert.check, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_,hprod⟩,hknown⟩,hpow⟩,hdiv⟩ := ok
  apply lucas_primality _ (c.base : ZMod (c.pred+1))
  · change npowRecAuto c.pred _ = _
    rw [npowRec_eq_npowBinRec]
    exact hpow
  · intro q hq hd
    have hd' : q ∣ c.factors.prod := by rw [hprod]; exact hd
    have hmem := prime_mem_factors hq (fun q hq => h q (hknown q hq)) hd'
    change npowRecAuto (c.pred / q) _ ≠ _
    rw [npowRec_eq_npowBinRec]
    exact hdiv q hmem

private def certSeqOK : List PCert → Bool
  | [] => true
  | c::cs => c.check (2::cs.map PCert.val) && certSeqOK cs

private theorem certSeq_sound (cs : List PCert) (h : certSeqOK cs = true) :
    ∀ p ∈ 2 :: cs.map PCert.val, p.Prime := by
  induction cs with
  | nil =>
    intro p hp
    simpa using (List.mem_singleton.mp hp ▸ Nat.prime_two : Nat.Prime p)
  | cons c cs ih =>
    simp only [certSeqOK, Bool.and_eq_true] at h
    obtain ⟨hc,ht⟩ := h
    have hx := ih ht
    intro p hp
    simp only [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | rfl | hm
    · exact Nat.prime_two
    · exact PCert.sound hx hc
    · exact hx p (List.mem_cons_of_mem _ hm)
end A167485Research

namespace A167485Research
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private def primeTable : List PCert := [
  ⟨15000006156, 2, [2, 2, 3, 2081, 600673]⟩,
  ⟨15000004686, 3, [2, 3, 8011, 312071]⟩,
  ⟨15000004476, 2, [2, 2, 3, 3, 59, 7062149]⟩,
  ⟨15000003858, 2, [2, 3, 7, 3067, 116447]⟩,
  ⟨15000003786, 3, [2, 3, 1753, 1426127]⟩,
  ⟨15000003522, 2, [2, 3, 3, 3, 7, 83, 113, 4231]⟩,
  ⟨15000003288, 7, [2, 2, 2, 3, 3, 23, 9057973]⟩,
  ⟨15000003198, 3, [2, 3, 3, 3, 277777837]⟩,
  ⟨15000002526, 6, [2, 3, 83, 30120487]⟩,
  ⟨15000001872, 5, [2, 2, 2, 2, 3, 37, 47, 71, 2531]⟩,
  ⟨15000001518, 3, [2, 3, 2500000253]⟩,
  ⟨14294968888, 3, [2, 2, 2, 389, 4593499]⟩,
  ⟨12147484038, 6, [2, 3, 2024580673]⟩,
  ⟨11073742870, 7, [2, 5, 619, 1788973]⟩,
  ⟨10536871998, 6, [2, 3, 41, 42832813]⟩,
  ⟨10268436196, 2, [2, 2, 2567109049]⟩,
  ⟨10134218046, 3, [2, 3, 2339, 722119]⟩,
  ⟨10067110240, 3, [2, 2, 2, 2, 2, 5, 11, 5719949]⟩,
  ⟨10033555422, 5, [2, 3, 11, 71, 107, 20011]⟩,
  ⟨10016778178, 2, [2, 11, 455308099]⟩,
  ⟨10008389496, 5, [2, 2, 2, 3, 7, 463, 128669]⟩,
  ⟨10004195302, 5, [2, 1607, 3112693]⟩,
  ⟨10002097782, 3, [2, 3, 3, 3, 139, 1332547]⟩,
  ⟨10001049328, 3, [2, 2, 2, 2, 131, 4771493]⟩,
  ⟨10000524408, 17, [2, 2, 2, 3, 7, 113, 709, 743]⟩,
  ⟨10000263526, 5, [2, 11, 11, 11, 31, 179, 677]⟩,
  ⟨10000134012, 5, [2, 2, 3, 11, 241, 314351]⟩,
  ⟨10000065742, 5, [2, 181, 27624491]⟩,
  ⟨10000033026, 2, [2, 3, 1151, 1448021]⟩,
  ⟨10000017916, 2, [2, 2, 7, 17, 29, 41, 17669]⟩,
  ⟨10000008870, 3, [2, 3, 5, 37, 9009017]⟩,
  ⟨10000006156, 2, [2, 2, 7, 967, 369331]⟩,
  ⟨10000004686, 5, [2, 7, 163, 971, 4513]⟩,
  ⟨10000004476, 2, [2, 2, 7, 7, 7, 11, 149, 4447]⟩,
  ⟨10000004236, 2, [2, 2, 2467, 1013377]⟩,
  ⟨10000003858, 2, [2, 13, 293, 1312681]⟩,
  ⟨10000003786, 2, [2, 47, 109, 975991]⟩,
  ⟨10000003522, 2, [2, 271, 367, 50273]⟩,
  ⟨10000003288, 3, [2, 2, 2, 11, 43, 2642707]⟩,
  ⟨10000003198, 7, [2, 5000001599]⟩,
  ⟨10000002940, 3, [2, 2, 5, 31, 47, 571, 601]⟩,
  ⟨10000002526, 5, [2, 71, 101, 337, 2069]⟩,
  ⟨10000002450, 2, [2, 3, 5, 5, 66666683]⟩,
  ⟨10000001872, 3, [2, 2, 2, 2, 7, 19, 307, 15307]⟩,
  ⟨10000001746, 2, [2, 7, 2137, 334247]⟩,
  ⟨10000001592, 5, [2, 2, 2, 3, 3, 7, 19841273]⟩,
  ⟨10000001532, 2, [2, 2, 3, 71, 1811, 6481]⟩,
  ⟨10000001518, 7, [2, 13, 67, 83, 69163]⟩,
  ⟨10000001382, 3, [2, 3, 7, 449, 530279]⟩,
  ⟨10000001376, 5, [2, 2, 2, 2, 2, 3, 3, 103, 277, 1217]⟩,
  ⟨10000001100, 2, [2, 2, 3, 5, 5, 37, 163, 5527]⟩,
  ⟨10000001086, 5, [2, 17, 919, 320041]⟩,
  ⟨10000001056, 3, [2, 2, 2, 2, 2, 1871, 167023]⟩,
  ⟨10000001046, 3, [2, 3, 7, 7, 7, 4859087]⟩,
  ⟨10000001040, 11, [2, 2, 2, 2, 3, 5, 41666671]⟩,
  ⟨10000000998, 3, [2, 3, 3, 13, 19, 2249213]⟩,
  ⟨10000000990, 7, [2, 5, 7, 142857157]⟩,
  ⟨10000000962, 2, [2, 3, 3, 3, 3, 7, 61, 144563]⟩,
  ⟨10000000888, 3, [2, 2, 2, 1250000111]⟩,
  ⟨10000000792, 3, [2, 2, 2, 9539, 131041]⟩,
  ⟨10000000752, 5, [2, 2, 2, 2, 3, 7, 7, 79, 53819]⟩,
  ⟨10000000740, 2, [2, 2, 3, 5, 199, 837521]⟩,
  ⟨10000000722, 3, [2, 3, 137, 12165451]⟩,
  ⟨10000000678, 7, [2, 17, 5821, 50527]⟩,
  ⟨10000000630, 22, [2, 5, 73, 97, 141223]⟩,
  ⟨10000000600, 3, [2, 2, 2, 5, 5, 491, 101833]⟩,
  ⟨10000000596, 2, [2, 2, 3, 61, 223, 61261]⟩,
  ⟨10000000588, 2, [2, 2, 9931, 251737]⟩,
  ⟨10000000536, 5, [2, 2, 2, 3, 23, 43, 601, 701]⟩,
  ⟨10000000500, 2, [2, 2, 3, 5, 5, 5, 7, 952381]⟩,
  ⟨10000000468, 2, [2, 2, 2500000117]⟩,
  ⟨10000000402, 2, [2, 7, 47, 2939, 5171]⟩,
  ⟨10000000390, 19, [2, 5, 19, 157, 281, 1193]⟩,
  ⟨10000000318, 7, [2, 7, 11, 64935067]⟩,
  ⟨10000000278, 11, [2, 3, 3, 43, 79, 163543]⟩,
  ⟨10000000276, 2, [2, 2, 7, 19, 18796993]⟩,
  ⟨10000000258, 2, [2, 5000000129]⟩,
  ⟨10000000206, 3, [2, 3, 3, 3, 7, 4523, 5849]⟩,
  ⟨10000000146, 2, [2, 3, 6469, 257639]⟩,
  ⟨10000000140, 6, [2, 2, 3, 5, 13, 103, 124471]⟩,
  ⟨10000000120, 3, [2, 2, 2, 5, 11, 47, 79, 6121]⟩,
  ⟨10000000102, 5, [2, 101, 409, 121039]⟩,
  ⟨10000000096, 3, [2, 2, 2, 2, 2, 193, 1619171]⟩,
  ⟨10000000068, 6, [2, 2, 3, 347, 2401537]⟩,
  ⟨10000000060, 2, [2, 2, 5, 500000003]⟩,
  ⟨10000000032, 5, [2, 2, 2, 2, 2, 3, 11, 17, 557041]⟩,
  ⟨10000000018, 2, [2, 131, 521, 73259]⟩,
  ⟨5000001598, 13, [2, 313, 7987223]⟩,
  ⟨5000000128, 3, [2, 2, 2, 2, 2, 2, 2, 3529, 11069]⟩,
  ⟨2567109048, 11, [2, 2, 2, 3, 7, 491, 31121]⟩,
  ⟨2500000252, 2, [2, 2, 7639, 81817]⟩,
  ⟨2500000116, 2, [2, 2, 3, 208333343]⟩,
  ⟨2024580672, 5, [2, 2, 2, 2, 2, 2, 3, 3, 3514897]⟩,
  ⟨1250000110, 17, [2, 5, 43, 457, 6361]⟩,
  ⟨500000002, 2, [2, 41, 41, 148721]⟩,
  ⟨455308098, 2, [2, 3, 7, 7, 31, 49957]⟩,
  ⟨277777836, 2, [2, 2, 3, 3, 3, 3, 7, 122477]⟩,
  ⟨208333342, 5, [2, 7, 14880953]⟩,
  ⟨150003618, 3, [2, 3, 25000603]⟩,
  ⟨150003480, 34, [2, 2, 2, 3, 5, 11, 19, 5981]⟩,
  ⟨150003312, 10, [2, 2, 2, 2, 3, 29, 107761]⟩,
  ⟨150003036, 5, [2, 2, 3, 3, 3, 17, 81701]⟩,
  ⟨150002898, 3, [2, 3, 59, 643, 659]⟩,
  ⟨150002736, 14, [2, 2, 2, 2, 3, 13, 37, 73, 89]⟩,
  ⟨150002568, 7, [2, 2, 2, 3, 3, 19, 47, 2333]⟩,
  ⟨150002058, 2, [2, 3, 1061, 23563]⟩,
  ⟨150001842, 2, [2, 3, 71, 223, 1579]⟩,
  ⟨150001398, 3, [2, 3, 3, 29, 113, 2543]⟩,
  ⟨150001086, 3, [2, 3, 19, 83, 83, 191]⟩,
  ⟨142857156, 6, [2, 2, 3, 13, 409, 2239]⟩,
  ⟨133555650, 2, [2, 3, 5, 5, 890371]⟩,
  ⟨116777782, 5, [2, 11, 191, 27791]⟩,
  ⟨108389250, 10, [2, 3, 3, 5, 5, 5, 67, 719]⟩,
  ⟨104194732, 2, [2, 2, 26048683]⟩,
  ⟨102097812, 2, [2, 2, 3, 8508151]⟩,
  ⟨101049538, 2, [2, 50524769]⟩,
  ⟨100524750, 13, [2, 3, 5, 5, 5, 134033]⟩,
  ⟨100262380, 2, [2, 2, 5, 5013119]⟩,
  ⟨100131330, 10, [2, 3, 5, 13, 19, 13513]⟩,
  ⟨100065928, 3, [2, 2, 2, 12508241]⟩,
  ⟨100032816, 7, [2, 2, 2, 2, 3, 13, 160309]⟩,
  ⟨100016782, 5, [2, 619, 80789]⟩,
  ⟨100008198, 3, [2, 3, 3, 47, 118213]⟩,
  ⟨100004326, 5, [2, 31, 43, 37511]⟩,
  ⟨100003618, 2, [2, 11, 13, 349663]⟩,
  ⟨100003480, 3, [2, 2, 2, 5, 2500087]⟩,
  ⟨100003312, 3, [2, 2, 2, 2, 6250207]⟩,
  ⟨100003036, 2, [2, 2, 7, 43, 83059]⟩,
  ⟨100002898, 2, [2, 50001449]⟩,
  ⟨100002736, 3, [2, 2, 2, 2, 6250171]⟩,
  ⟨100002568, 3, [2, 2, 2, 17, 457, 1609]⟩,
  ⟨100002270, 3, [2, 3, 5, 829, 4021]⟩,
  ⟨100002058, 2, [2, 13, 17, 61, 3709]⟩,
  ⟨100001842, 2, [2, 50000921]⟩,
  ⟨100001398, 7, [2, 7, 7142957]⟩,
  ⟨100001302, 5, [2, 2801, 17851]⟩,
  ⟨100001218, 2, [2, 19, 227, 11593]⟩,
  ⟨100001086, 5, [2, 71, 704233]⟩,
  ⟨100000968, 11, [2, 2, 2, 3, 41, 101627]⟩,
  ⟨100000962, 2, [2, 3, 3, 5555609]⟩,
  ⟨100000936, 3, [2, 2, 2, 7, 17, 17, 37, 167]⟩,
  ⟨100000890, 2, [2, 3, 3, 5, 11, 83, 1217]⟩,
  ⟨100000668, 6, [2, 2, 3, 31, 268819]⟩,
  ⟨100000660, 2, [2, 2, 5, 71, 70423]⟩,
  ⟨100000642, 7, [2, 7, 23, 29, 10709]⟩,
  ⟨100000576, 3, [2, 2, 2, 2, 2, 2, 13, 120193]⟩,
  ⟨100000566, 3, [2, 3, 3, 37, 150151]⟩,
  ⟨100000560, 7, [2, 2, 2, 2, 3, 5, 11, 37879]⟩,
  ⟨100000540, 2, [2, 2, 5, 241, 20747]⟩,
  ⟨100000468, 2, [2, 2, 29, 239, 3607]⟩,
  ⟨100000462, 5, [2, 50000231]⟩,
  ⟨100000428, 10, [2, 2, 3, 11, 757579]⟩,
  ⟨100000420, 3, [2, 2, 5, 13, 19, 31, 653]⟩,
  ⟨100000398, 3, [2, 3, 59, 282487]⟩,
  ⟨100000392, 5, [2, 2, 2, 3, 17, 83, 2953]⟩,
  ⟨100000378, 2, [2, 907, 55127]⟩,
  ⟨100000356, 2, [2, 2, 3, 8333363]⟩,
  ⟨100000278, 6, [2, 3, 3, 3, 7, 7, 7, 5399]⟩,
  ⟨100000258, 2, [2, 733, 68213]⟩,
  ⟨100000236, 18, [2, 2, 3, 7, 29, 41051]⟩,
  ⟨100000230, 3, [2, 3, 5, 11, 19, 41, 389]⟩,
  ⟨100000222, 5, [2, 7, 17, 89, 4721]⟩,
  ⟨100000212, 2, [2, 2, 3, 13, 269, 2383]⟩,
  ⟨100000192, 3, [2, 2, 2, 2, 2, 2, 19, 82237]⟩,
  ⟨100000126, 5, [2, 50000063]⟩,
  ⟨100000122, 11, [2, 3, 37, 450451]⟩,
  ⟨100000080, 17, [2, 2, 2, 2, 3, 3, 5, 138889]⟩,
  ⟨100000072, 3, [2, 2, 2, 73, 171233]⟩,
  ⟨100000048, 3, [2, 2, 2, 2, 31, 37, 5449]⟩,
  ⟨100000038, 6, [2, 3, 1303, 12791]⟩,
  ⟨100000036, 2, [2, 2, 25000009]⟩,
  ⟨100000006, 5, [2, 491, 101833]⟩,
  ⟨66666682, 2, [2, 2293, 14537]⟩,
  ⟨64935066, 2, [2, 3, 7, 1546073]⟩,
  ⟨50524768, 3, [2, 2, 2, 2, 2, 7, 59, 3823]⟩,
  ⟨50001448, 3, [2, 2, 2, 7, 23, 38821]⟩,
  ⟨50000920, 3, [2, 2, 2, 5, 1250023]⟩,
  ⟨50000230, 7, [2, 5, 7, 17, 42017]⟩,
  ⟨50000062, 7, [2, 7, 3571433]⟩,
  ⟨42832812, 2, [2, 2, 3, 11, 324491]⟩,
  ⟨41666670, 3, [2, 3, 3, 3, 5, 154321]⟩,
  ⟨30120486, 3, [2, 3, 11, 41, 11131]⟩,
  ⟨27624490, 2, [2, 5, 17, 43, 3779]⟩,
  ⟨26048682, 2, [2, 3, 3, 3, 11, 43853]⟩,
  ⟨25000602, 3, [2, 3, 11, 73, 5189]⟩,
  ⟨25000008, 14, [2, 2, 2, 3, 11, 281, 337]⟩,
  ⟨19841272, 3, [2, 2, 2, 11, 23, 9803]⟩,
  ⟨18796992, 7, [2, 2, 2, 2, 2, 2, 3, 47, 2083]⟩,
  ⟨14880952, 3, [2, 2, 2, 19, 47, 2083]⟩,
  ⟨12508240, 3, [2, 2, 2, 2, 5, 156353]⟩,
  ⟨12165450, 2, [2, 3, 5, 5, 11, 73, 101]⟩,
  ⟨9057972, 2, [2, 2, 3, 7, 11, 9803]⟩,
  ⟨9009016, 3, [2, 2, 2, 43, 26189]⟩,
  ⟨8508150, 3, [2, 3, 3, 5, 5, 7, 37, 73]⟩,
  ⟨8333362, 2, [2, 19, 37, 5927]⟩,
  ⟨7987222, 5, [2, 73, 227, 241]⟩,
  ⟨7142956, 2, [2, 2, 113, 15803]⟩,
  ⟨7062148, 2, [2, 2, 19, 43, 2161]⟩,
  ⟨6250206, 5, [2, 3, 1041701]⟩,
  ⟨6250170, 2, [2, 3, 5, 157, 1327]⟩,
  ⟨5719948, 2, [2, 2, 13, 317, 347]⟩,
  ⟨5555608, 3, [2, 2, 2, 71, 9781]⟩,
  ⟨5013118, 11, [2, 11, 227869]⟩,
  ⟨4859086, 5, [2, 43, 56501]⟩,
  ⟨4771492, 2, [2, 2, 11, 17, 6379]⟩,
  ⟨4593498, 3, [2, 3, 7, 13, 47, 179]⟩,
  ⟨3571432, 3, [2, 2, 2, 79, 5651]⟩,
  ⟨3514896, 15, [2, 2, 2, 2, 3, 3, 7, 11, 317]⟩,
  ⟨3112692, 2, [2, 2, 3, 11, 23581]⟩,
  ⟨2642706, 2, [2, 3, 3, 3, 3, 11, 1483]⟩,
  ⟨2500086, 3, [2, 3, 269, 1549]⟩,
  ⟨2401536, 5, [2, 2, 2, 2, 2, 2, 2, 2, 3, 53, 59]⟩,
  ⟨2249212, 2, [2, 2, 7, 80329]⟩,
  ⟨1788972, 2, [2, 2, 3, 43, 3467]⟩,
  ⟨1619170, 2, [2, 5, 7, 23131]⟩,
  ⟨1546072, 3, [2, 2, 2, 11, 17569]⟩,
  ⟨1501368, 19, [2, 2, 2, 3, 11, 11, 11, 47]⟩,
  ⟨1501302, 3, [2, 3, 11, 23, 23, 43]⟩,
  ⟨1501176, 5, [2, 2, 2, 3, 62549]⟩,
  ⟨1501080, 11, [2, 2, 2, 3, 5, 7, 1787]⟩,
  ⟨1500972, 2, [2, 2, 3, 11, 83, 137]⟩,
  ⟨1500930, 2, [2, 3, 3, 3, 3, 5, 17, 109]⟩,
  ⟨1500858, 2, [2, 3, 3, 199, 419]⟩,
  ⟨1500846, 3, [2, 3, 41, 6101]⟩,
  ⟨1500690, 2, [2, 3, 5, 50023]⟩,
  ⟨1500618, 2, [2, 3, 7, 35729]⟩,
  ⟨1500408, 41, [2, 2, 2, 3, 3, 7, 13, 229]⟩,
  ⟨1448020, 2, [2, 2, 5, 7, 10343]⟩,
  ⟨1426126, 5, [2, 13, 54851]⟩,
  ⟨1332546, 13, [2, 3, 19, 11689]⟩,
  ⟨1312680, 13, [2, 2, 2, 3, 5, 10939]⟩,
  ⟨1262752, 3, [2, 2, 2, 2, 2, 39461]⟩,
  ⟨1250022, 3, [2, 3, 208337]⟩,
  ⟨1131750, 6, [2, 3, 3, 5, 5, 5, 503]⟩,
  ⟨1065808, 3, [2, 2, 2, 2, 29, 2297]⟩,
  ⟨1041700, 2, [2, 2, 5, 5, 11, 947]⟩,
  ⟨1032900, 6, [2, 2, 3, 5, 5, 11, 313]⟩,
  ⟨1016596, 2, [2, 2, 7, 36307]⟩,
  ⟨1013376, 10, [2, 2, 2, 2, 2, 2, 2, 3, 7, 13, 29]⟩,
  ⟨1008588, 2, [2, 2, 3, 7, 12007]⟩,
  ⟨1004278, 11, [2, 11, 191, 239]⟩,
  ⟨1002240, 17, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 29]⟩,
  ⟨1001368, 3, [2, 2, 2, 17, 37, 199]⟩,
  ⟨1001302, 5, [2, 41, 12211]⟩,
  ⟨1001176, 3, [2, 2, 2, 11, 31, 367]⟩,
  ⟨1001080, 3, [2, 2, 2, 5, 29, 863]⟩,
  ⟨1001026, 2, [2, 13, 38501]⟩,
  ⟨1000972, 2, [2, 2, 7, 7, 5107]⟩,
  ⟨1000930, 2, [2, 5, 7, 79, 181]⟩,
  ⟨1000858, 2, [2, 17, 29437]⟩,
  ⟨1000846, 5, [2, 7, 11, 67, 97]⟩,
  ⟨1000722, 2, [2, 3, 17, 9811]⟩,
  ⟨1000690, 6, [2, 5, 100069]⟩,
  ⟨1000678, 7, [2, 7, 7, 10211]⟩,
  ⟨1000618, 2, [2, 31, 16139]⟩,
  ⟨1000608, 17, [2, 2, 2, 2, 2, 3, 7, 1489]⟩,
  ⟨1000408, 3, [2, 2, 2, 23, 5437]⟩,
  ⟨1000396, 2, [2, 2, 383, 653]⟩,
  ⟨1000380, 2, [2, 2, 3, 5, 16673]⟩,
  ⟨1000312, 5, [2, 2, 2, 19, 6581]⟩,
  ⟨1000288, 3, [2, 2, 2, 2, 2, 31259]⟩,
  ⟨1000272, 10, [2, 2, 2, 2, 3, 7, 13, 229]⟩,
  ⟨1000252, 2, [2, 2, 11, 127, 179]⟩,
  ⟨1000248, 11, [2, 2, 2, 3, 71, 587]⟩,
  ⟨1000230, 7, [2, 3, 5, 7, 11, 433]⟩,
  ⟨1000212, 2, [2, 2, 3, 17, 4903]⟩,
  ⟨1000210, 2, [2, 5, 29, 3449]⟩,
  ⟨1000198, 7, [2, 19, 26321]⟩,
  ⟨1000192, 3, [2, 2, 2, 2, 2, 2, 2, 2, 3907]⟩,
  ⟨1000186, 5, [2, 11, 11, 4133]⟩,
  ⟨1000182, 3, [2, 3, 89, 1873]⟩,
  ⟨1000170, 10, [2, 3, 3, 5, 11113]⟩,
  ⟨1000158, 3, [2, 3, 166693]⟩,
  ⟨1000150, 11, [2, 5, 5, 83, 241]⟩,
  ⟨1000132, 2, [2, 2, 7, 23, 1553]⟩,
  ⟨1000120, 7, [2, 2, 2, 5, 11, 2273]⟩,
  ⟨1000116, 2, [2, 2, 3, 3, 13, 2137]⟩,
  ⟨1000080, 7, [2, 2, 2, 2, 3, 3, 3, 5, 463]⟩,
  ⟨1000038, 15, [2, 3, 13, 12821]⟩,
  ⟨1000036, 2, [2, 2, 29, 37, 233]⟩,
  ⟨1000032, 5, [2, 2, 2, 2, 2, 3, 11, 947]⟩,
  ⟨1000002, 2, [2, 3, 166667]⟩,
  ⟨975990, 3, [2, 3, 5, 32533]⟩,
  ⟨952380, 6, [2, 2, 3, 3, 5, 11, 13, 37]⟩,
  ⟨890370, 2, [2, 3, 3, 5, 13, 761]⟩,
  ⟨837520, 3, [2, 2, 2, 2, 5, 19, 19, 29]⟩,
  ⟨757578, 2, [2, 3, 31, 4073]⟩,
  ⟨722118, 6, [2, 3, 61, 1973]⟩,
  ⟨704232, 5, [2, 2, 2, 3, 3, 9781]⟩,
  ⟨600672, 5, [2, 2, 2, 2, 2, 3, 6257]⟩,
  ⟨557040, 37, [2, 2, 2, 2, 3, 5, 11, 211]⟩,
  ⟨530278, 7, [2, 7, 7, 7, 773]⟩,
  ⟨450450, 2, [2, 3, 3, 5, 5, 7, 11, 13]⟩,
  ⟨369330, 2, [2, 3, 5, 13, 947]⟩,
  ⟨349662, 3, [2, 3, 101, 577]⟩,
  ⟨334246, 5, [2, 11, 15193]⟩,
  ⟨324490, 2, [2, 5, 37, 877]⟩,
  ⟨320040, 13, [2, 2, 2, 3, 3, 5, 7, 127]⟩,
  ⟨314350, 7, [2, 5, 5, 6287]⟩,
  ⟨312070, 7, [2, 5, 11, 2837]⟩,
  ⟨282486, 3, [2, 3, 23, 23, 89]⟩,
  ⟨268818, 2, [2, 3, 11, 4073]⟩,
  ⟨257638, 7, [2, 128819]⟩,
  ⟨251736, 10, [2, 2, 2, 3, 17, 617]⟩,
  ⟨227868, 2, [2, 2, 3, 17, 1117]⟩,
  ⟨208336, 3, [2, 2, 2, 2, 29, 449]⟩,
  ⟨171232, 3, [2, 2, 2, 2, 2, 5351]⟩,
  ⟨167022, 5, [2, 3, 3, 3, 3, 1031]⟩,
  ⟨166692, 5, [2, 2, 3, 29, 479]⟩,
  ⟨166666, 2, [2, 167, 499]⟩,
  ⟨163542, 6, [2, 3, 97, 281]⟩,
  ⟨160308, 6, [2, 2, 3, 3, 61, 73]⟩,
  ⟨156352, 5, [2, 2, 2, 2, 2, 2, 7, 349]⟩,
  ⟨154320, 7, [2, 2, 2, 2, 3, 5, 643]⟩,
  ⟨150150, 6, [2, 3, 5, 5, 7, 11, 13]⟩,
  ⟨148720, 6, [2, 2, 2, 2, 5, 11, 13, 13]⟩,
  ⟨144562, 2, [2, 11, 6571]⟩,
  ⟨141222, 3, [2, 3, 23537]⟩,
  ⟨138888, 38, [2, 2, 2, 3, 3, 3, 643]⟩,
  ⟨134032, 3, [2, 2, 2, 2, 8377]⟩,
  ⟨131040, 17, [2, 2, 2, 2, 2, 3, 3, 5, 7, 13]⟩,
  ⟨128818, 2, [2, 29, 2221]⟩,
  ⟨128668, 2, [2, 2, 19, 1693]⟩,
  ⟨124470, 6, [2, 3, 3, 3, 5, 461]⟩,
  ⟨122476, 2, [2, 2, 67, 457]⟩,
  ⟨121038, 3, [2, 3, 20173]⟩,
  ⟨120192, 5, [2, 2, 2, 2, 2, 2, 2, 3, 313]⟩,
  ⟨118212, 2, [2, 2, 3, 9851]⟩,
  ⟨116446, 5, [2, 11, 67, 79]⟩,
  ⟨107760, 14, [2, 2, 2, 2, 3, 5, 449]⟩,
  ⟨101832, 5, [2, 2, 2, 3, 4243]⟩,
  ⟨101626, 2, [2, 7, 7, 17, 61]⟩,
  ⟨100068, 10, [2, 2, 3, 31, 269]⟩,
  ⟨83058, 2, [2, 3, 109, 127]⟩,
  ⟨82236, 5, [2, 2, 3, 7, 11, 89]⟩,
  ⟨81816, 5, [2, 2, 2, 3, 7, 487]⟩,
  ⟨81700, 2, [2, 2, 5, 5, 19, 43]⟩,
  ⟨80788, 2, [2, 2, 19, 1063]⟩,
  ⟨80328, 11, [2, 2, 2, 3, 3347]⟩,
  ⟨73258, 2, [2, 36629]⟩,
  ⟨70422, 5, [2, 3, 11, 11, 97]⟩,
  ⟨69162, 2, [2, 3, 11527]⟩,
  ⟨68212, 2, [2, 2, 17053]⟩,
  ⟨62548, 2, [2, 2, 19, 823]⟩,
  ⟨61260, 2, [2, 2, 3, 5, 1021]⟩,
  ⟨56500, 3, [2, 2, 5, 5, 5, 113]⟩,
  ⟨55126, 5, [2, 43, 641]⟩,
  ⟨54850, 6, [2, 5, 5, 1097]⟩,
  ⟨53818, 2, [2, 71, 379]⟩,
  ⟨50526, 3, [2, 3, 3, 7, 401]⟩,
  ⟨50272, 3, [2, 2, 2, 2, 2, 1571]⟩,
  ⟨50022, 3, [2, 3, 3, 7, 397]⟩,
  ⟨49956, 5, [2, 2, 3, 23, 181]⟩,
  ⟨43852, 2, [2, 2, 19, 577]⟩,
  ⟨42016, 3, [2, 2, 2, 2, 2, 13, 101]⟩,
  ⟨41050, 2, [2, 5, 5, 821]⟩,
  ⟨39460, 2, [2, 2, 5, 1973]⟩,
  ⟨38820, 2, [2, 2, 3, 5, 647]⟩,
  ⟨38500, 2, [2, 2, 5, 5, 5, 7, 11]⟩,
  ⟨37878, 7, [2, 3, 59, 107]⟩,
  ⟨37510, 11, [2, 5, 11, 11, 31]⟩,
  ⟨36628, 2, [2, 2, 9157]⟩,
  ⟨36306, 2, [2, 3, 3, 2017]⟩,
  ⟨35728, 3, [2, 2, 2, 2, 7, 11, 29]⟩,
  ⟨32532, 2, [2, 2, 3, 2711]⟩,
  ⟨31258, 2, [2, 15629]⟩,
  ⟨31120, 3, [2, 2, 2, 2, 5, 389]⟩,
  ⟨29436, 2, [2, 2, 3, 11, 223]⟩,
  ⟨27790, 7, [2, 5, 7, 397]⟩,
  ⟨26320, 3, [2, 2, 2, 2, 5, 7, 47]⟩,
  ⟨26188, 2, [2, 2, 6547]⟩,
  ⟨23580, 6, [2, 2, 3, 3, 5, 131]⟩,
  ⟨23562, 2, [2, 3, 3, 7, 11, 17]⟩,
  ⟨23536, 3, [2, 2, 2, 2, 1471]⟩,
  ⟨23130, 3, [2, 3, 3, 5, 257]⟩,
  ⟨20746, 5, [2, 11, 23, 41]⟩,
  ⟨20172, 2, [2, 2, 3, 41, 41]⟩,
  ⟨20010, 12, [2, 3, 5, 23, 29]⟩,
  ⟨17850, 2, [2, 3, 5, 5, 7, 17]⟩,
  ⟨17668, 2, [2, 2, 7, 631]⟩,
  ⟨17568, 11, [2, 2, 2, 2, 2, 3, 3, 61]⟩,
  ⟨17052, 2, [2, 2, 3, 7, 7, 29]⟩,
  ⟨16672, 3, [2, 2, 2, 2, 2, 521]⟩,
  ⟨16138, 2, [2, 8069]⟩,
  ⟨15802, 2, [2, 7901]⟩,
  ⟨15628, 2, [2, 2, 3907]⟩,
  ⟨15306, 3, [2, 3, 2551]⟩,
  ⟨15192, 5, [2, 2, 2, 3, 3, 211]⟩,
  ⟨14536, 3, [2, 2, 2, 23, 79]⟩,
  ⟨13512, 5, [2, 2, 2, 3, 563]⟩,
  ⟨12820, 2, [2, 2, 5, 641]⟩,
  ⟨12790, 7, [2, 5, 1279]⟩,
  ⟨12210, 2, [2, 3, 5, 11, 37]⟩,
  ⟨12006, 13, [2, 3, 3, 23, 29]⟩,
  ⟨11688, 7, [2, 2, 2, 3, 487]⟩,
  ⟨11592, 5, [2, 2, 2, 3, 3, 7, 23]⟩,
  ⟨11526, 5, [2, 3, 17, 113]⟩,
  ⟨11130, 2, [2, 3, 5, 7, 53]⟩,
  ⟨11112, 13, [2, 2, 2, 3, 463]⟩,
  ⟨11068, 2, [2, 2, 2767]⟩,
  ⟨10938, 3, [2, 3, 1823]⟩,
  ⟨10708, 2, [2, 2, 2677]⟩,
  ⟨10342, 5, [2, 5171]⟩,
  ⟨10210, 6, [2, 5, 1021]⟩,
  ⟨9930, 10, [2, 3, 5, 331]⟩,
  ⟨9850, 2, [2, 5, 5, 197]⟩,
  ⟨9810, 3, [2, 3, 3, 5, 109]⟩,
  ⟨9802, 2, [2, 13, 13, 29]⟩,
  ⟨9780, 6, [2, 2, 3, 5, 163]⟩,
  ⟨9538, 2, [2, 19, 251]⟩,
  ⟨9156, 6, [2, 2, 3, 7, 109]⟩,
  ⟨8376, 5, [2, 2, 2, 3, 349]⟩,
  ⟨8068, 2, [2, 2, 2017]⟩,
  ⟨8010, 14, [2, 3, 3, 5, 89]⟩,
  ⟨7900, 2, [2, 2, 5, 5, 79]⟩,
  ⟨7638, 7, [2, 3, 19, 67]⟩,
  ⟨6580, 14, [2, 2, 5, 7, 47]⟩,
  ⟨6570, 3, [2, 3, 3, 5, 73]⟩,
  ⟨6546, 2, [2, 3, 1091]⟩,
  ⟨6480, 7, [2, 2, 2, 2, 3, 3, 3, 3, 5]⟩,
  ⟨6468, 2, [2, 2, 3, 7, 7, 11]⟩,
  ⟨6378, 2, [2, 3, 1063]⟩,
  ⟨6360, 19, [2, 2, 2, 3, 5, 53]⟩,
  ⟨6286, 7, [2, 7, 449]⟩,
  ⟨6256, 3, [2, 2, 2, 2, 17, 23]⟩,
  ⟨6120, 7, [2, 2, 2, 3, 3, 5, 17]⟩,
  ⟨6100, 2, [2, 2, 5, 5, 61]⟩,
  ⟨5980, 3, [2, 2, 5, 13, 23]⟩,
  ⟨5926, 5, [2, 2963]⟩,
  ⟨5848, 3, [2, 2, 2, 17, 43]⟩,
  ⟨5820, 6, [2, 2, 3, 5, 97]⟩,
  ⟨5650, 2, [2, 5, 5, 113]⟩,
  ⟨5526, 5, [2, 3, 3, 307]⟩,
  ⟨5448, 7, [2, 2, 2, 3, 227]⟩,
  ⟨5436, 5, [2, 2, 3, 3, 151]⟩,
  ⟨5398, 7, [2, 2699]⟩,
  ⟨5350, 11, [2, 5, 5, 107]⟩,
  ⟨5188, 2, [2, 2, 1297]⟩,
  ⟨5170, 2, [2, 5, 11, 47]⟩,
  ⟨5106, 2, [2, 3, 23, 37]⟩,
  ⟨4902, 3, [2, 3, 19, 43]⟩,
  ⟨4720, 6, [2, 2, 2, 2, 5, 59]⟩,
  ⟨4522, 5, [2, 7, 17, 19]⟩,
  ⟨4512, 7, [2, 2, 2, 2, 2, 3, 47]⟩,
  ⟨4446, 3, [2, 3, 3, 13, 19]⟩,
  ⟨4242, 2, [2, 3, 7, 101]⟩,
  ⟨4230, 3, [2, 3, 3, 5, 47]⟩,
  ⟨4132, 2, [2, 2, 1033]⟩,
  ⟨4072, 3, [2, 2, 2, 509]⟩,
  ⟨4020, 2, [2, 2, 3, 5, 67]⟩,
  ⟨3906, 2, [2, 3, 3, 7, 31]⟩,
  ⟨3822, 3, [2, 3, 7, 7, 13]⟩,
  ⟨3778, 2, [2, 1889]⟩,
  ⟨3708, 2, [2, 2, 3, 3, 103]⟩,
  ⟨3700, 2, [2, 2, 5, 5, 37]⟩,
  ⟨3670, 13, [2, 5, 367]⟩,
  ⟨3616, 3, [2, 2, 2, 2, 2, 113]⟩,
  ⟨3606, 5, [2, 3, 601]⟩,
  ⟨3580, 2, [2, 2, 5, 179]⟩,
  ⟨3528, 17, [2, 2, 2, 3, 3, 7, 7]⟩,
  ⟨3526, 5, [2, 41, 43]⟩,
  ⟨3490, 2, [2, 5, 349]⟩,
  ⟨3466, 2, [2, 1733]⟩,
  ⟨3460, 2, [2, 2, 5, 173]⟩,
  ⟨3448, 3, [2, 2, 2, 431]⟩,
  ⟨3412, 2, [2, 2, 853]⟩,
  ⟨3406, 5, [2, 13, 131]⟩,
  ⟨3370, 2, [2, 5, 337]⟩,
  ⟨3346, 2, [2, 7, 239]⟩,
  ⟨3202, 2, [2, 1601]⟩,
  ⟨3136, 3, [2, 2, 2, 2, 2, 2, 7, 7]⟩,
  ⟨3066, 2, [2, 3, 7, 73]⟩,
  ⟨2962, 2, [2, 1481]⟩,
  ⟨2952, 13, [2, 2, 2, 3, 3, 41]⟩,
  ⟨2938, 2, [2, 13, 113]⟩,
  ⟨2836, 2, [2, 2, 709]⟩,
  ⟨2800, 3, [2, 2, 2, 2, 5, 5, 7]⟩,
  ⟨2766, 3, [2, 3, 461]⟩,
  ⟨2748, 6, [2, 2, 3, 229]⟩,
  ⟨2710, 7, [2, 5, 271]⟩,
  ⟨2698, 2, [2, 19, 71]⟩,
  ⟨2676, 2, [2, 2, 3, 223]⟩,
  ⟨2646, 3, [2, 3, 3, 3, 7, 7]⟩,
  ⟨2592, 7, [2, 2, 2, 2, 2, 3, 3, 3, 3]⟩,
  ⟨2556, 2, [2, 2, 3, 3, 71]⟩,
  ⟨2550, 6, [2, 3, 5, 5, 17]⟩,
  ⟨2542, 5, [2, 31, 41]⟩,
  ⟨2530, 2, [2, 5, 11, 23]⟩,
  ⟨2502, 3, [2, 3, 3, 139]⟩,
  ⟨2466, 2, [2, 3, 3, 137]⟩,
  ⟨2458, 2, [2, 1229]⟩,
  ⟨2436, 2, [2, 2, 3, 7, 29]⟩,
  ⟨2388, 2, [2, 2, 3, 199]⟩,
  ⟨2382, 5, [2, 3, 397]⟩,
  ⟨2346, 3, [2, 3, 17, 23]⟩,
  ⟨2338, 2, [2, 7, 167]⟩,
  ⟨2332, 2, [2, 2, 11, 53]⟩,
  ⟨2296, 5, [2, 2, 2, 7, 41]⟩,
  ⟨2292, 2, [2, 2, 3, 191]⟩,
  ⟨2272, 3, [2, 2, 2, 2, 2, 71]⟩,
  ⟨2238, 3, [2, 3, 373]⟩,
  ⟨2236, 2, [2, 2, 13, 43]⟩,
  ⟨2220, 2, [2, 2, 3, 5, 37]⟩,
  ⟨2206, 5, [2, 1103]⟩,
  ⟨2202, 5, [2, 3, 367]⟩,
  ⟨2178, 7, [2, 3, 3, 11, 11]⟩,
  ⟨2160, 23, [2, 2, 2, 2, 3, 3, 3, 5]⟩,
  ⟨2152, 3, [2, 2, 2, 269]⟩,
  ⟨2142, 3, [2, 3, 3, 7, 17]⟩,
  ⟨2140, 2, [2, 2, 5, 107]⟩,
  ⟨2136, 10, [2, 2, 2, 3, 89]⟩,
  ⟨2130, 2, [2, 3, 5, 71]⟩,
  ⟨2112, 5, [2, 2, 2, 2, 2, 2, 3, 11]⟩,
  ⟨2110, 7, [2, 5, 211]⟩,
  ⟨2098, 2, [2, 1049]⟩,
  ⟨2082, 2, [2, 3, 347]⟩,
  ⟨2080, 3, [2, 2, 2, 2, 2, 5, 13]⟩,
  ⟨2068, 2, [2, 2, 11, 47]⟩,
  ⟨2062, 5, [2, 1031]⟩,
  ⟨2052, 2, [2, 2, 3, 3, 3, 19]⟩,
  ⟨2016, 5, [2, 2, 2, 2, 2, 3, 3, 7]⟩,
  ⟨1972, 2, [2, 2, 17, 29]⟩,
  ⟨1888, 3, [2, 2, 2, 2, 2, 59]⟩,
  ⟨1872, 10, [2, 2, 2, 2, 3, 3, 13]⟩,
  ⟨1870, 14, [2, 5, 11, 17]⟩,
  ⟨1822, 5, [2, 911]⟩,
  ⟨1810, 6, [2, 5, 181]⟩,
  ⟨1786, 2, [2, 19, 47]⟩,
  ⟨1752, 7, [2, 2, 2, 3, 73]⟩,
  ⟨1732, 2, [2, 2, 433]⟩,
  ⟨1692, 2, [2, 2, 3, 3, 47]⟩,
  ⟨1608, 7, [2, 2, 2, 3, 67]⟩,
  ⟨1606, 5, [2, 11, 73]⟩,
  ⟨1600, 3, [2, 2, 2, 2, 2, 2, 5, 5]⟩,
  ⟨1578, 3, [2, 3, 263]⟩,
  ⟨1570, 2, [2, 5, 157]⟩,
  ⟨1552, 3, [2, 2, 2, 2, 97]⟩,
  ⟨1548, 2, [2, 2, 3, 3, 43]⟩,
  ⟨1488, 14, [2, 2, 2, 2, 3, 31]⟩,
  ⟨1482, 2, [2, 3, 13, 19]⟩,
  ⟨1480, 3, [2, 2, 2, 5, 37]⟩,
  ⟨1470, 6, [2, 3, 5, 7, 7]⟩,
  ⟨1326, 3, [2, 3, 13, 17]⟩,
  ⟨1302, 6, [2, 3, 7, 31]⟩,
  ⟨1296, 10, [2, 2, 2, 2, 3, 3, 3, 3]⟩,
  ⟨1278, 3, [2, 3, 3, 71]⟩,
  ⟨1228, 2, [2, 2, 307]⟩,
  ⟨1216, 3, [2, 2, 2, 2, 2, 2, 19]⟩,
  ⟨1192, 3, [2, 2, 2, 149]⟩,
  ⟨1150, 17, [2, 5, 5, 23]⟩,
  ⟨1116, 2, [2, 2, 3, 3, 31]⟩,
  ⟨1102, 5, [2, 19, 29]⟩,
  ⟨1096, 3, [2, 2, 2, 137]⟩,
  ⟨1090, 2, [2, 5, 109]⟩,
  ⟨1062, 3, [2, 3, 3, 59]⟩,
  ⟨1060, 2, [2, 2, 5, 53]⟩,
  ⟨1048, 3, [2, 2, 2, 131]⟩,
  ⟨1032, 5, [2, 2, 2, 3, 43]⟩,
  ⟨1030, 14, [2, 5, 103]⟩,
  ⟨1020, 10, [2, 2, 3, 5, 17]⟩,
  ⟨970, 6, [2, 5, 97]⟩,
  ⟨966, 5, [2, 3, 7, 23]⟩,
  ⟨946, 2, [2, 11, 43]⟩,
  ⟨918, 7, [2, 3, 3, 3, 17]⟩,
  ⟨910, 17, [2, 5, 7, 13]⟩,
  ⟨906, 2, [2, 3, 151]⟩,
  ⟨876, 2, [2, 2, 3, 73]⟩,
  ⟨862, 5, [2, 431]⟩,
  ⟨852, 2, [2, 2, 3, 71]⟩,
  ⟨828, 2, [2, 2, 3, 3, 23]⟩,
  ⟨822, 3, [2, 3, 137]⟩,
  ⟨820, 2, [2, 2, 5, 41]⟩,
  ⟨772, 2, [2, 2, 193]⟩,
  ⟨760, 6, [2, 2, 2, 5, 19]⟩,
  ⟨742, 5, [2, 7, 53]⟩,
  ⟨732, 6, [2, 2, 3, 61]⟩,
  ⟨718, 11, [2, 359]⟩,
  ⟨708, 2, [2, 2, 3, 59]⟩,
  ⟨700, 2, [2, 2, 5, 5, 7]⟩,
  ⟨676, 2, [2, 2, 13, 13]⟩,
  ⟨658, 2, [2, 7, 47]⟩,
  ⟨652, 2, [2, 2, 163]⟩,
  ⟨646, 5, [2, 17, 19]⟩,
  ⟨642, 11, [2, 3, 107]⟩,
  ⟨640, 3, [2, 2, 2, 2, 2, 2, 2, 5]⟩,
  ⟨630, 3, [2, 3, 3, 5, 7]⟩,
  ⟨618, 2, [2, 3, 103]⟩,
  ⟨616, 3, [2, 2, 2, 7, 11]⟩,
  ⟨600, 7, [2, 2, 2, 3, 5, 5]⟩,
  ⟨586, 2, [2, 293]⟩,
  ⟨576, 5, [2, 2, 2, 2, 2, 2, 3, 3]⟩,
  ⟨570, 3, [2, 3, 5, 19]⟩,
  ⟨562, 2, [2, 281]⟩,
  ⟨520, 3, [2, 2, 2, 5, 13]⟩,
  ⟨508, 2, [2, 2, 127]⟩,
  ⟨502, 5, [2, 251]⟩,
  ⟨498, 7, [2, 3, 83]⟩,
  ⟨490, 2, [2, 5, 7, 7]⟩,
  ⟨486, 3, [2, 3, 3, 3, 3, 3]⟩,
  ⟨478, 13, [2, 239]⟩,
  ⟨462, 3, [2, 3, 7, 11]⟩,
  ⟨460, 2, [2, 2, 5, 23]⟩,
  ⟨456, 13, [2, 2, 2, 3, 19]⟩,
  ⟨448, 3, [2, 2, 2, 2, 2, 2, 7]⟩,
  ⟨432, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨430, 7, [2, 5, 43]⟩,
  ⟨418, 2, [2, 11, 19]⟩,
  ⟨408, 21, [2, 2, 2, 3, 17]⟩,
  ⟨400, 3, [2, 2, 2, 2, 5, 5]⟩,
  ⟨396, 5, [2, 2, 3, 3, 11]⟩,
  ⟨388, 2, [2, 2, 97]⟩,
  ⟨382, 5, [2, 191]⟩,
  ⟨378, 2, [2, 3, 3, 3, 7]⟩,
  ⟨372, 2, [2, 2, 3, 31]⟩,
  ⟨366, 6, [2, 3, 61]⟩,
  ⟨358, 7, [2, 179]⟩,
  ⟨348, 2, [2, 2, 3, 29]⟩,
  ⟨346, 2, [2, 173]⟩,
  ⟨336, 10, [2, 2, 2, 2, 3, 7]⟩,
  ⟨330, 3, [2, 3, 5, 11]⟩,
  ⟨316, 2, [2, 2, 79]⟩,
  ⟨312, 10, [2, 2, 2, 3, 13]⟩,
  ⟨306, 5, [2, 3, 3, 17]⟩,
  ⟨292, 2, [2, 2, 73]⟩,
  ⟨280, 3, [2, 2, 2, 5, 7]⟩,
  ⟨276, 5, [2, 2, 3, 23]⟩,
  ⟨270, 6, [2, 3, 3, 3, 5]⟩,
  ⟨268, 2, [2, 2, 67]⟩,
  ⟨262, 5, [2, 131]⟩,
  ⟨256, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨250, 6, [2, 5, 5, 5]⟩,
  ⟨240, 7, [2, 2, 2, 2, 3, 5]⟩,
  ⟨238, 7, [2, 7, 17]⟩,
  ⟨232, 3, [2, 2, 2, 29]⟩,
  ⟨228, 6, [2, 2, 3, 19]⟩,
  ⟨226, 2, [2, 113]⟩,
  ⟨222, 3, [2, 3, 37]⟩,
  ⟨210, 2, [2, 3, 5, 7]⟩,
  ⟨198, 3, [2, 3, 3, 11]⟩,
  ⟨196, 2, [2, 2, 7, 7]⟩,
  ⟨192, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨190, 19, [2, 5, 19]⟩,
  ⟨180, 2, [2, 2, 3, 3, 5]⟩,
  ⟨178, 2, [2, 89]⟩,
  ⟨172, 2, [2, 2, 43]⟩,
  ⟨166, 5, [2, 83]⟩,
  ⟨162, 2, [2, 3, 3, 3, 3]⟩,
  ⟨156, 5, [2, 2, 3, 13]⟩,
  ⟨150, 6, [2, 3, 5, 5]⟩,
  ⟨148, 2, [2, 2, 37]⟩,
  ⟨138, 2, [2, 3, 23]⟩,
  ⟨136, 3, [2, 2, 2, 17]⟩,
  ⟨130, 2, [2, 5, 13]⟩,
  ⟨126, 3, [2, 3, 3, 7]⟩,
  ⟨112, 3, [2, 2, 2, 2, 7]⟩,
  ⟨108, 6, [2, 2, 3, 3, 3]⟩,
  ⟨106, 2, [2, 53]⟩,
  ⟨102, 5, [2, 3, 17]⟩,
  ⟨100, 2, [2, 2, 5, 5]⟩,
  ⟨96, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨88, 3, [2, 2, 2, 11]⟩,
  ⟨82, 2, [2, 41]⟩,
  ⟨78, 3, [2, 3, 13]⟩,
  ⟨72, 5, [2, 2, 2, 3, 3]⟩,
  ⟨70, 7, [2, 5, 7]⟩,
  ⟨66, 2, [2, 3, 11]⟩,
  ⟨60, 2, [2, 2, 3, 5]⟩,
  ⟨58, 2, [2, 29]⟩,
  ⟨52, 2, [2, 2, 13]⟩,
  ⟨46, 5, [2, 23]⟩,
  ⟨42, 3, [2, 3, 7]⟩,
  ⟨40, 6, [2, 2, 2, 5]⟩,
  ⟨36, 2, [2, 2, 3, 3]⟩,
  ⟨30, 3, [2, 3, 5]⟩,
  ⟨28, 2, [2, 2, 7]⟩,
  ⟨22, 5, [2, 11]⟩,
  ⟨18, 2, [2, 3, 3]⟩,
  ⟨16, 3, [2, 2, 2, 2]⟩,
  ⟨12, 2, [2, 2, 3]⟩,
  ⟨10, 2, [2, 5]⟩,
  ⟨6, 3, [2, 3]⟩,
  ⟨4, 2, [2, 2]⟩,
  ⟨2, 2, [2]⟩]

private def seedPrimes := 2 :: primeTable.map PCert.val
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem seedPrimes_sound : ∀ p ∈ seedPrimes, Nat.Prime p :=
  certSeq_sound primeTable (by decide)

private theorem isSeed (l : List ℕ) (s cap : ℕ)
    (h : l.all (fun p => decide (s ≤ p ∧ p ≤ cap ∧ p ∈ seedPrimes)) = true) :
    ∀ p ∈ l, s ≤ p ∧ p ≤ cap ∧ p.Prime := by
  intro p hp
  obtain ⟨a,b,c⟩ := of_decide_eq_true (List.all_eq_true.mp h _ hp)
  exact ⟨a,b,seedPrimes_sound _ c⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem seed16 : finitePrimeSeed 16 64 87 215 :=
  small_seed_sound [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 64 87 128 (by decide) (isSeed _ _ _ (by decide)) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem seed64 : finitePrimeSeed 64 256 232 744 :=
  small_seed_sound [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] 64 256 232 512 (by decide) (isSeed _ _ _ (by decide)) (by decide)

private def cert2048 : List (ℕ × ℕ) := [(2677, 512), (2647, 512), (2593, 512), (2557, 512), (2503, 512), (2467, 512), (2437, 512), (2389, 512), (2383, 512), (2347, 512), (2179, 512), (2113, 512), (2237, 256), (2203, 128), (2111, 64), (2143, 32), (2099, 16), (2053, 8), (2153, 4), (2137, 2), (2081, 1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem seed2048 : finitePrimeSeed 2048 4096 50572 61819 :=
  bridge_sound cert2048 2063 2048 4096 (by decide) (by decide) (by decide)
    (isSeed _ _ _ (by decide))

private def cert1000000 : List (ℕ × ℕ) := [(1001369, 250000), (1001303, 250000), (1001177, 250000), (1001081, 250000), (1000973, 250000), (1000931, 250000), (1000859, 250000), (1000847, 250000), (1000691, 250000), (1000619, 250000), (1000409, 250000), (1000609, 131072), (1000679, 65536), (1000273, 32768), (1000133, 16384), (1000213, 8192), (1000397, 4096), (1000183, 2048), (1000193, 1024), (1000003, 512), (1000211, 256), (1000033, 128), (1000253, 64), (1000249, 32), (1000199, 16), (1000171, 8), (1000151, 4), (1000117, 2), (1000037, 1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem seed1000000 : finitePrimeSeed 1000000 2000000 30014444 35038649 :=
  bridge_sound cert1000000 1000081 1000000 2000000 (by decide) (by decide) (by decide)
    (isSeed _ _ _ (by decide))

private def cert100000000 : List (ℕ × ℕ) := [(100003619, 25000000), (100003481, 25000000), (100003313, 25000000), (100003037, 25000000), (100002899, 25000000), (100002737, 25000000), (100002569, 25000000), (100002059, 25000000), (100001843, 25000000), (100001399, 25000000), (100001087, 25000000), (100001219, 16777216), (100000567, 8388608), (100000643, 4194304), (100000429, 2097152), (100000661, 1048576), (100000963, 524288), (100000463, 262144), (100000237, 131072), (100000259, 65536), (100000393, 32768), (100000049, 16384), (100000399, 8192), (100000007, 4096), (100000231, 2048), (100000223, 1024), (100000279, 512), (100000379, 256), (100000213, 128), (100000541, 64), (100000357, 32), (100000937, 16), (100000561, 8), (100000073, 4), (100000123, 2), (100000037, 1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem seed100000000 : finitePrimeSeed 100000000 200000000 3700038479 4217147148 :=
  bridge_sound cert100000000 100000193 100000000 200000000 (by decide) (by decide) (by decide)
    (isSeed _ _ _ (by decide))

private def cert10000000000 : List (ℕ × ℕ) := [(10000006157, 2500000000), (10000004687, 2500000000), (10000004477, 2500000000), (10000003859, 2500000000), (10000003787, 2500000000), (10000003523, 2500000000), (10000003289, 2500000000), (10000003199, 2500000000), (10000002527, 2500000000), (10000001873, 2500000000), (10000001519, 2500000000), (10000001593, 2147483648), (10000000391, 1073741824), (10000001047, 536870912), (10000001087, 268435456), (10000000741, 134217728), (10000000319, 67108864), (10000001377, 33554432), (10000000991, 16777216), (10000000963, 8388608), (10000000889, 4194304), (10000000999, 2097152), (10000000631, 1048576), (10000000753, 524288), (10000000121, 262144), (10000001383, 131072), (10000002941, 65536), (10000000207, 32768), (10000000259, 16384), (10000001533, 8192), (10000000679, 4096), (10000000141, 2048), (10000000403, 1024), (10000000723, 512), (10000000589, 256), (10000000537, 128), (10000000019, 64), (10000000033, 32), (10000000469, 16), (10000001041, 8), (10000000061, 4), (10000000597, 2), (10000000277, 1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem seed10000000000 : finitePrimeSeed 10000000000 20000000000 440000062794 493589997281 :=
  bridge_sound cert10000000000 10000000103 10000000000 20000000000 (by decide) (by decide) (by decide)
    (isSeed _ _ _ (by decide))

end A167485Research

namespace A167485Research

private abbrev prefixWitness (n : ℕ) :=
  ∃ m > 0, ∃ j : ℕ, (((Nat.divisors m).sort (· ≤ ·)).take j).sum = n

private theorem prime_seed_span {s cap lo hi top reach : ℕ}
    (seed : finitePrimeSeed s cap lo hi)
    (hs : 2 ≤ s) (hsc : s ≤ cap) (hc' : cap < s*s)
    (ht : top < s*s) (hlo : lo ≤ hi) (hw : lo+2*cap ≤ hi+1)
    (hmass : reach ≤ hi + ∑ p ∈ (Finset.Ioc cap top).filter Nat.Prime, p)
    (n : ℕ) (hstart : 1+lo ≤ n) (hend : n ≤ reach+1) : prefixWitness n := by
  let P := (Finset.Icc s cap).filter Nat.Prime
  have hP : ∀ v, lo ≤ v → v ≤ hi → Attains P v := by
    intro v hv hv'
    obtain ⟨T,hT,ht⟩ := seed v hv hv'
    exact ⟨T, fun q hq => Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(hT q hq).1,(hT q hq).2.1⟩,(hT q hq).2.2⟩,ht⟩
  obtain ⟨U,hU,hu⟩ := tail_primes_cover (by omega : 0 < cap)
    (fun q (hq : q ∈ P) => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2)
    hlo hP hw top (n-1) (by omega) (by omega)
  have hinfo : ∀ p ∈ U, Nat.Prime p ∧ s ≤ p ∧ p < s*s := by
    intro p hp
    rcases Finset.mem_union.mp (hU hp) with h | h
    · obtain ⟨hbound,hpr⟩ := Finset.mem_filter.mp h
      obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hbound
      exact ⟨hpr,hl,by omega⟩
    · obtain ⟨hbound,hpr⟩ := Finset.mem_filter.mp h
      obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hbound
      exact ⟨hpr,by omega,by omega⟩
  obtain ⟨j,hj⟩ := prime_subset_prefix U s hs hinfo
  exact ⟨_, Finset.prod_pos (fun p hp => (hinfo p hp).1.pos), j, by omega⟩

private theorem mass_of_subset {old top bound : ℕ} (T : Finset ℕ)
    (h : ∀ p ∈ T, old < p ∧ p ≤ top ∧ p.Prime) (hbound : bound ≤ ∑ p ∈ T, p) :
    bound ≤ ∑ p ∈ (Finset.Ioc old top).filter Nat.Prime, p := by
  exact hbound.trans (Finset.sum_le_sum_of_subset (fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(h p hp).1,(h p hp).2.1⟩,(h p hp).2.2⟩))

private theorem mass_of_dyad {cap top k bound : ℕ} (hk : 24 ≤ k)
    (hlo : cap ≤ 2^k) (hhi : 2*2^k ≤ top) (hm : (2*(k+1))*bound ≤ (2^k)^2) :
    bound ≤ ∑ p ∈ (Finset.Ioc cap top).filter Nat.Prime, p := by
  apply mass_of_subset (dyadPrimes (2^k))
  · intro p hp
    obtain ⟨hb, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpl,hph⟩ := Finset.mem_Ioc.mp hb
    exact ⟨by omega,by omega,hprime⟩
  · exact Nat.le_of_mul_le_mul_left (hm.trans (dyad_prime_mass hk)) (by omega)

private theorem bridge_mass_64 :
    100 ≤ ∑ p ∈ (Finset.Ioc 64 255).filter Nat.Prime, p := by
  apply mass_of_subset ({223} : Finset ℕ)
  · intro p hp
    obtain rfl := Finset.mem_singleton.mp hp
    norm_num
  · decide

private theorem bridge_mass_256 :
    51000 ≤ ∑ p ∈ (Finset.Ioc 256 4095).filter Nat.Prime, p := by
  apply mass_of_subset ({3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917} : Finset ℕ)
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide

private theorem bridge_mass_4096 :
    30100000 ≤ ∑ p ∈ (Finset.Ioc 4096 4194303).filter Nat.Prime, p := by
  apply mass_of_subset ({3900067,3900097,3900121,3900131,3900167,3900199,3900223,3900227} : Finset ℕ)
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide

theorem finite_bridge (n : ℕ) (hn : n < 10^36) (h2 : n ≠ 2) (h5 : n ≠ 5) :
    ∃ m > 0, ∃ j : ℕ, (((Nat.divisors m).sort (· ≤ ·)).take j).sum = n := by
  by_cases h : n < 88
  · exact small_prefix n h h2 h5
  by_cases h1 : n ≤ 233
  · exact prime_seed_span seed16 (by decide) (by decide) (by decide) (top := 255)
      (by decide) (by decide) (by decide) (reach := 315)
      (by have := bridge_mass_64; omega) n (by omega) (by omega)
  by_cases h2a : n ≤ 50573
  · exact prime_seed_span seed64 (by decide) (by decide) (by decide) (top := 4095)
      (by decide) (by decide) (by decide) (reach := 51744)
      (by have := bridge_mass_256; omega) n (by omega) (by omega)
  by_cases h3 : n ≤ 30014445
  · exact prime_seed_span seed2048 (by decide) (by decide) (by decide) (top := 4194303)
      (by decide) (by decide) (by decide) (reach := 30161819)
      (by have := bridge_mass_4096; omega) n (by omega) (by omega)
  by_cases h4 : n ≤ 440000062795
  · have hm := mass_of_dyad (cap := 2000000) (top := 999999999999) (k := 38)
      (bound := 440000062795) (by decide) (by decide) (by decide) (by decide)
    exact prime_seed_span seed1000000 (by decide) (by decide) (by decide)
      (top := 999999999999) (by decide) (by decide) (by decide) (reach := 440000062795)
      (by omega) n (by omega) (by omega)
  have hm := mass_of_dyad (cap := 20000000000) (top := 99999999999999999999) (k := 65)
    (bound := 10^36) (by decide) (by decide) (by decide) (by decide)
  exact prime_seed_span seed10000000000 (by decide) (by decide) (by decide)
    (top := 99999999999999999999) (by decide) (by decide) (by decide) (reach := 10^36)
    (by omega) n (by omega) (by omega)

end A167485Research

namespace A167485Research

theorem exceptional_sums (m : ℕ) (hm : 0 < m) (j : ℕ) :
    let n := ((m.divisors.sort (· ≤ ·)).take j).sum
    n ≠ 2 ∧ n ≠ 5 := by
  let L := m.divisors.sort (· ≤ ·)
  change (L.take j).sum ≠ 2 ∧ (L.take j).sum ≠ 5
  have hpos (x) (hx : x ∈ L) : 0 < x :=
    Nat.pos_of_mem_divisors ((Finset.mem_sort _).mp hx)
  have h1 : 1 ∈ L := (Finset.mem_sort _).mpr (Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩)
  have h4 (h : 4 ∈ L) : 2 ∈ L := by
    have hm4 := (Nat.mem_divisors.mp ((Finset.mem_sort _).mp h)).1
    exact (Finset.mem_sort _).mpr (Nat.mem_divisors.mpr ⟨dvd_trans (by decide : 2 ∣ 4) hm4,hm.ne'⟩)
  have ho : L.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  generalize he : L = xs at *
  cases xs with
  | nil => simp at h1
  | cons x xs =>
    have hxpos := hpos x (List.mem_cons_self)
    obtain ⟨hxs,ho⟩ := List.pairwise_cons.mp ho
    have hx : x=1 := by
      rcases List.mem_cons.mp h1 with e | h
      · omega
      · have := hxs 1 h; omega
    subst x
    cases j with
    | zero => simp
    | succ j =>
      cases xs with
      | nil => simp
      | cons y ys =>
        have hy := hxs y List.mem_cons_self
        have hys : ∀ w ∈ ys, y < w := (List.pairwise_cons.mp (by assumption : (y::ys).Pairwise (· < ·))).1
        have hy4 : y ≠ 4 := by
          rintro rfl
          have hh := h4 (by simp)
          simp at hh
          have := hys 2 hh
          omega
        cases j with
        | zero => simp
        | succ j =>
          cases ys with
          | nil => simp; omega
          | cons z zs =>
            have hz := hys z List.mem_cons_self
            cases j with
            | zero => simp; omega
            | succ j => simp; omega
end A167485Research

theorem OMA.solution : type_of% @OMA.S_oeis_a167485.main := by
  intro n
  constructor
  · rintro ⟨m,hm,k,hk⟩
    exact hk ▸ A167485Research.exceptional_sums m hm k
  · rintro ⟨h2,h5⟩
    by_cases h : n < 10^36
    · exact A167485Research.finite_bridge n h h2 h5
    · exact A167485Research.from_scale_start n
        (le_trans A167485Research.scaleStart_at_base.le (Nat.le_of_not_gt h))
