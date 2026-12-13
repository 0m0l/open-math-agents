import OMAStatements.S_mo_516513

/-!
# Removing a family of odd squarefree primitive abundant numbers

The divisors of 105 represent every integer from 18 through 69. Adjoining
a fresh prime p gives disjoint divisor layers. If the current weight is w
and p ≤ 51w+1, their represented intervals cover the new band from
18w(p+1) through 69w(p+1). Primitivity bounds the abundancy of the proper
divisor n/3, placing the half-target inside the resulting band.
-/

namespace OMA.R_mo_516513_R1

open OMA.S_mo_516513

theorem adjacent_layers {p n a b : ℕ} (hp : p.Prime) (hn : n≠0) (hpn : ¬p∣n)
    (hx : (∃ s ⊆ (n : ℕ).divisors, ∑ d ∈ s, d = a)) (hy : (∃ s ⊆ (n : ℕ).divisors, ∑ d ∈ s, d = b)) : (∃ s ⊆ (n*p : ℕ).divisors, ∑ d ∈ s, d = a+p*b) := by
  classical
  obtain ⟨s,hs,he⟩ := hx
  obtain ⟨u,hu,hf⟩ := hy
  refine ⟨s ∪ u.image (fun i => p*i),?_,?_⟩
  · intro x h
    rcases Finset.mem_union.mp h with hl|hr
    · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hs hl)).1.trans (dvd_mul_right ..),Nat.mul_ne_zero hn hp.ne_zero⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
      exact Nat.mem_divisors.mpr ⟨by rw [Nat.mul_comm n p]; exact Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp (hu hj)).1,Nat.mul_ne_zero hn hp.ne_zero⟩
  · have dj : Disjoint s (u.image (fun i => p*i)) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
      exact hpn ((dvd_mul_right p j).trans (Nat.mem_divisors.mp (hs hx)).1)
    rw [Finset.sum_union dj,Finset.sum_image,←Finset.mul_sum,he,hf]
    exact fun x _ y _ e => Nat.eq_of_mul_eq_mul_left hp.pos e

private theorem digit_cover {p w z : ℕ} (hp : 0<p) (hw : p≤w+1)
    (hz : z≤(p+1)*w) : ∃ a≤w, ∃ b≤w, z=a+p*b := by
  by_cases low : z≤p*w
  · refine ⟨z%p,by have := Nat.mod_lt z hp; omega,z/p,?_,(Nat.mod_add_div ..).symm⟩
    exact (Nat.div_le_div_right low).trans (by simp [hp.ne'])
  · refine ⟨z-p*w,?_,w,le_rfl,by omega⟩
    rw [Nat.add_mul,one_mul] at hz
    omega

theorem band_extend {p n l r : ℕ} (hp : p.Prime) (hn : n≠0) (hpn : ¬p∣n)
    (hlr : l≤r) (hsize : p≤r-l+1) (h : (∀ k : ℕ, l ≤ k → k ≤ r → (∃ s ⊆ (n : ℕ).divisors, ∑ d ∈ s, d = k))) :
    (∀ k : ℕ, l*(p+1) ≤ k → k ≤ r*(p+1) → (∃ s ⊆ (n*p : ℕ).divisors, ∑ d ∈ s, d = k)) := by
  intro k hkl hkr
  let z:=k-l*(p+1)
  have hz : z≤(p+1)*(r-l) := by
    dsimp [z]
    rw [Nat.mul_sub, Nat.mul_comm (p+1) r, Nat.mul_comm (p+1) l]
    omega
  obtain ⟨a,ha,b,hb,he⟩ := digit_cover hp.pos hsize hz
  have g := adjacent_layers hp hn hpn (h (l+a) (by omega) (by omega))
    (h (l+b) (by omega) (by omega))
  suffices hk : k = (l+a)+p*(l+b) by rw [hk]; exact g
  dsimp [z] at he
  rw [Nat.mul_add,Nat.mul_one] at he hkl
  rw [Nat.mul_add]
  rw [Nat.mul_comm p l]
  omega

theorem base_band : (∀ k : ℕ, 18 ≤ k → k ≤ 69 → (∃ s ⊆ (105 : ℕ).divisors, ∑ d ∈ s, d = k)) := by
  intro k hk hlo
  interval_cases k
  · exact ⟨{3,15},by decide,by decide⟩
  · exact ⟨{1,3,15},by decide,by decide⟩
  · exact ⟨{5,15},by decide,by decide⟩
  · exact ⟨{1,5,15},by decide,by decide⟩
  · exact ⟨{7,15},by decide,by decide⟩
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{3,7,15},by decide,by decide⟩
  · exact ⟨{1,3,7,15},by decide,by decide⟩
  · exact ⟨{5,7,15},by decide,by decide⟩
  · exact ⟨{1,5,7,15},by decide,by decide⟩
  · exact ⟨{3,5,21},by decide,by decide⟩
  · exact ⟨{3,5,7,15},by decide,by decide⟩
  · exact ⟨{1,3,5,7,15},by decide,by decide⟩
  · exact ⟨{1,3,7,21},by decide,by decide⟩
  · exact ⟨{5,7,21},by decide,by decide⟩
  · exact ⟨{1,5,7,21},by decide,by decide⟩
  · exact ⟨{35},by decide,by decide⟩
  · exact ⟨{3,5,7,21},by decide,by decide⟩
  · exact ⟨{1,3,5,7,21},by decide,by decide⟩
  · exact ⟨{3,35},by decide,by decide⟩
  · exact ⟨{3,15,21},by decide,by decide⟩
  · exact ⟨{1,3,15,21},by decide,by decide⟩
  · exact ⟨{5,15,21},by decide,by decide⟩
  · exact ⟨{1,5,15,21},by decide,by decide⟩
  · exact ⟨{7,15,21},by decide,by decide⟩
  · exact ⟨{3,5,15,21},by decide,by decide⟩
  · exact ⟨{1,3,5,15,21},by decide,by decide⟩
  · exact ⟨{3,7,15,21},by decide,by decide⟩
  · exact ⟨{1,3,7,15,21},by decide,by decide⟩
  · exact ⟨{5,7,15,21},by decide,by decide⟩
  · exact ⟨{1,5,7,15,21},by decide,by decide⟩
  · exact ⟨{3,5,7,35},by decide,by decide⟩
  · exact ⟨{3,5,7,15,21},by decide,by decide⟩
  · exact ⟨{1,3,5,7,15,21},by decide,by decide⟩
  · exact ⟨{3,15,35},by decide,by decide⟩
  · exact ⟨{1,3,15,35},by decide,by decide⟩
  · exact ⟨{5,15,35},by decide,by decide⟩
  · exact ⟨{1,5,15,35},by decide,by decide⟩
  · exact ⟨{7,15,35},by decide,by decide⟩
  · exact ⟨{3,5,15,35},by decide,by decide⟩
  · exact ⟨{1,3,5,15,35},by decide,by decide⟩
  · exact ⟨{3,7,15,35},by decide,by decide⟩
  · exact ⟨{1,3,7,15,35},by decide,by decide⟩
  · exact ⟨{5,7,15,35},by decide,by decide⟩
  · exact ⟨{1,5,7,15,35},by decide,by decide⟩
  · exact ⟨{3,5,21,35},by decide,by decide⟩
  · exact ⟨{3,5,7,15,35},by decide,by decide⟩
  · exact ⟨{1,3,5,7,15,35},by decide,by decide⟩
  · exact ⟨{1,3,7,21,35},by decide,by decide⟩
  · exact ⟨{5,7,21,35},by decide,by decide⟩
  · exact ⟨{1,5,7,21,35},by decide,by decide⟩

theorem band_chain {n w : ℕ} {ps : List ℕ} (hn : n≠0)
    (h : (∀ k : ℕ, 18*w ≤ k → k ≤ 69*w → (∃ s ⊆ (n : ℕ).divisors, ∑ d ∈ s, d = k))) (fresh : (ps.foldr (fun (p : ℕ) rest x => p.Prime ∧ ¬p∣x ∧ rest (x*p)) (fun _ : ℕ => True)) n) (growth : (ps.foldr (fun (p : ℕ) rest x => p≤51*x+1 ∧ rest (x*(p+1))) (fun _ : ℕ => True)) w) :
    (∀ k : ℕ, 18*(w*(ps.map (·+1)).prod) ≤ k → k ≤ 69*(w*(ps.map (·+1)).prod) → (∃ s ⊆ (n*ps.prod : ℕ).divisors, ∑ d ∈ s, d = k)) := by
  induction ps generalizing n w with
  | nil => simpa using h
  | cons p ps ih =>
    obtain ⟨hp,hpn,hnext⟩ := fresh
    obtain ⟨hg,hgrow⟩ := growth
    have h' := band_extend hp hn hpn (by omega : 18*w≤69*w) (by omega : p≤69*w-18*w+1) h
    simpa [Nat.mul_assoc] using ih (n:=n*p) (w:=w*(p+1)) (Nat.mul_ne_zero hn hp.ne_zero)
      (by simpa [Nat.mul_assoc] using h') hnext hgrow

theorem sigma_chain {n : ℕ} {ps : List ℕ} (fresh : (ps.foldr (fun (p : ℕ) rest x => p.Prime ∧ ¬p∣x ∧ rest (x*p)) (fun _ : ℕ => True)) n) :
    ArithmeticFunction.sigma 1 (n*ps.prod) = ArithmeticFunction.sigma 1 n * (ps.map (·+1)).prod := by
  induction ps generalizing n with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp,hpn,hn⟩ := fresh
    have sp : ArithmeticFunction.sigma 1 p=p+1 := by
      rw [ArithmeticFunction.sigma_one_apply,hp.divisors]
      simp [Ne.symm hp.ne_one,Nat.add_comm]
    rw [List.prod_cons,←Nat.mul_assoc,ih hn,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (hp.coprime_iff_not_dvd.mpr hpn).symm,sp]
    simp [Nat.mul_assoc]

theorem fresh_of_order {n : ℕ} {ps : List ℕ} (hord : ps.Pairwise (·<·))
    (primes : ∀ p∈ps, p.Prime) (bad : ∀ p∈ps, ¬p∣n) : (ps.foldr (fun (p : ℕ) rest x => p.Prime ∧ ¬p∣x ∧ rest (x*p)) (fun _ : ℕ => True)) n := by
  induction ps generalizing n with
  | nil => trivial
  | cons p xs ih =>
    have hp := primes p (by simp)
    obtain ⟨lt,rest⟩ := List.pairwise_cons.mp hord
    refine ⟨hp,bad p (by simp),ih rest (fun q hq => primes q (by simp [hq])) ?_⟩
    intro q hq dq
    have hprime := primes q (by simp [hq])
    rcases hprime.dvd_mul.mp dq with d|d
    · exact bad q (by simp [hq]) d
    · have := Nat.le_of_dvd hp.pos d
      exact (not_lt_of_ge this) (lt q hq)

theorem fresh_105 {ps : List ℕ} (hord : ps.Pairwise (·<·))
    (h : ∀ p∈ps, p.Prime ∧ 7<p) : (ps.foldr (fun (p : ℕ) rest x => p.Prime ∧ ¬p∣x ∧ rest (x*p)) (fun _ : ℕ => True)) 105 := by
  apply fresh_of_order (n:=105) hord (fun p hp => (h p hp).1)
  intro p hp hd
  obtain ⟨pr,lt⟩ := h p hp
  change p∣(3*5)*7 at hd
  rcases pr.dvd_mul.mp hd with d|d
  · rcases pr.dvd_mul.mp d with d|d
    · have := Nat.le_of_dvd (by decide : 0<3) d; omega
    · have := Nat.le_of_dvd (by decide : 0<5) d; omega
  · have := Nat.le_of_dvd (by decide : 0<7) d; omega


/-- The entire growth family satisfies the half-target and represents a central interval. -/
theorem covered_result {n : ℕ} (hcov : (∃ ps : List ℕ, ps.Pairwise (· < ·) ∧ (∀ p ∈ ps, p.Prime ∧ 7 < p) ∧
        (ps.foldr (fun (p : ℕ) rest x => p≤51*x+1 ∧ rest (x*(p+1))) (fun _ : ℕ => True)) 1 ∧
        n = 105*ps.prod)) (hab : n.Abundant)
    (hprim : ∀ m ∈ n.properDivisors, ¬m.Abundant) :
    (∃ s ⊆ (n : ℕ).divisors, ∑ d ∈ s, d = (n+1)/2) ∧ ∀ k : ℕ, n ≤ 4*k → 32*k ≤ 23*n → (∃ s ⊆ (n : ℕ).divisors, ∑ d ∈ s, d = k) := by
  obtain ⟨ps,ord,pr,gr,rfl⟩ := hcov
  have f105 := fresh_105 ord pr
  have f35 : (ps.foldr (fun (p : ℕ) rest x => p.Prime ∧ ¬p∣x ∧ rest (x*p)) (fun _ : ℕ => True)) 35 := by
    apply fresh_of_order (n:=35) ord (fun p hp => (pr p hp).1)
    intro p hp hd
    have pi := pr p hp
    change p∣5*7 at hd
    rcases pi.1.dvd_mul.mp hd with he|he
    · have := Nat.le_of_dvd (by decide : 0<5) he; omega
    · have := Nat.le_of_dvd (by decide : 0<7) he; omega
  have prodpos := List.prod_pos (s:=ps) (fun p hp => (pr p hp).1.pos)
  have hproper : 35*ps.prod∈(105*ps.prod).properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨3,by ring⟩,by omega⟩
  have small := hprim (35*ps.prod) hproper
  have s := sigma_chain f105
  have s' := sigma_chain f35
  rw [show ArithmeticFunction.sigma 1 105 =192 by rw [ArithmeticFunction.sigma_one_apply]; decide] at s
  rw [show ArithmeticFunction.sigma 1 35 =48 by rw [ArithmeticFunction.sigma_one_apply]; decide] at s'
  rw [Nat.abundant_iff_sum_divisors,←ArithmeticFunction.sigma_one_apply,s'] at small
  have lower := hab
  rw [Nat.abundant_iff_sum_divisors,←ArithmeticFunction.sigma_one_apply,s] at lower
  have seed : (∀ k : ℕ, 18*1 ≤ k → k ≤ 69*1 → (∃ s ⊆ (105 : ℕ).divisors, ∑ d ∈ s, d = k)) := by simpa using base_band
  have hb := band_chain (by decide : 105≠0) seed f105 gr
  simp only [Nat.one_mul] at hb
  constructor
  · apply hb <;> omega
  · intro k hk₁ hk₂
    apply hb <;> omega

/-- Primitive abundant numbers containing a repeated prime factor. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ Squarefree n → Odd n → IsAbundant n →
    (∀ d ∈ n.properDivisors, ¬ IsAbundant d) → (∃ s ⊆ (n : ℕ).divisors, ∑ d ∈ s, d = (n+1)/2)

/-- Squarefree inputs outside the growth family proved above. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → ¬ (∃ ps : List ℕ, ps.Pairwise (· < ·) ∧ (∀ p ∈ ps, p.Prime ∧ 7 < p) ∧
        (ps.foldr (fun (p : ℕ) rest x => p≤51*x+1 ∧ rest (x*(p+1))) (fun _ : ℕ => True)) 1 ∧
        n = 105*ps.prod) →
    Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    (∃ s ⊆ (n : ℕ).divisors, ∑ d ∈ s, d = (n+1)/2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_516513.main := by
  intro repeated residual n odd abundant primitive
  by_cases squarefree : Squarefree n
  · by_cases member : (∃ ps : List ℕ, ps.Pairwise (· < ·) ∧ (∀ p ∈ ps, p.Prime ∧ 7 < p) ∧
        (ps.foldr (fun (p : ℕ) rest x => p≤51*x+1 ∧ rest (x*(p+1))) (fun _ : ℕ => True)) 1 ∧
        n = 105*ps.prod)
    · exact (covered_result member abundant primitive).1
    · exact residual n squarefree member odd abundant primitive
  · exact repeated n squarefree odd abundant primitive

end OMA.R_mo_516513_R1
