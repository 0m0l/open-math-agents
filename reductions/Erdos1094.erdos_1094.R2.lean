import FormalConjectures.ErdosProblems.«1094»

-- Reduction Erdos1094.erdos_1094.R2 of Erdős Problem 1094
-- Credit: @minimumnz
/-!
Building on @MBimrose's observation on the desk that the multiple
k * floor(n/k) in the window divides L = lcm(1,...,k).

Vandermonde gives m | L * choose(n,k) for every m in the window.
Remove gcd(m,L). In the exceptional region n ≥ k² the quotient is
either one or a prime above n/k. Moreover the product of the removed
gcds is exactly k! by coprimality. Two terms dividing L have product
at most (k-1)L since their gcd divides their difference.

Thus above the square-root cutoff there is exactly one term dividing L,
at the prescribed location. The upper branch H2 is entirely a divisor
and simultaneous primality problem without a binomial coefficient.
-/

namespace OMA.R_Erdos1094_erdos_1094_R2

open Finset


lemma windowDvd {m n k : ℕ} (hm : 0 < m) (lo : n < m+k) (hi : m ≤ n) :
    m ∣ Nat.lcmUpto k * n.choose k := by
  have he : n = m + (n-m) := by omega
  conv_rhs => rhs; lhs; rw [he]
  rw [Nat.add_choose_eq, Finset.mul_sum]
  apply Finset.dvd_sum
  intro ij h
  have hu : ij.1 + ij.2 = k := mem_antidiagonal.mp h
  by_cases hz : ij.1 = 0
  · rw [Nat.choose_eq_zero_of_lt (show n-m < ij.2 by omega)]
    simp
  have hd : ij.1 ∣ Nat.lcmUpto k := Finset.dvd_lcm (f:=id)
    (mem_Icc.mpr ⟨by omega,by omega⟩ : ij.1 ∈ Icc 1 k)
  have hv : m ∣ m.choose ij.1 * ij.1 := by
    obtain ⟨a,h₁⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨b,h₂⟩ := Nat.exists_eq_succ_of_ne_zero hz
    rw [h₁,h₂,← Nat.add_one_mul_choose_eq]
    exact dvd_mul_right _ _
  obtain ⟨c,hc⟩ := hd
  rw [hc,show ij.1*c*(m.choose ij.1*(n-m).choose ij.2) =
    (m.choose ij.1*ij.1)*(c*(n-m).choose ij.2) by ring]
  exact hv.trans (dvd_mul_right _ _)

lemma strip {m n k : ℕ} (hm : 0 < m) (lo : n < m+k) (hi : m ≤ n) :
    m / m.gcd (Nat.lcmUpto k) ∣ n.choose k := by
  have hp := Nat.gcd_pos_of_pos_left (Nat.lcmUpto k) hm
  apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hp
  rw [← mul_assoc _ (_ / _) _,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact windowDvd hm lo hi

lemma quotient {m n k : ℕ} (hm : 0 < m) (lo : n < m+k) (hi : m ≤ n)
    (hk : 0 < k) (hk' : k*k ≤ n) (hmin : n/k < (n.choose k).minFac) :
    m ∣ Nat.lcmUpto k ∨
      ((m / m.gcd (Nat.lcmUpto k)).Prime ∧ n/k < m / m.gcd (Nat.lcmUpto k)) := by
  let L := Nat.lcmUpto k
  let q := m / m.gcd L
  have he : m.gcd L * q = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hp : 0 < q := Nat.pos_of_ne_zero fun eq => by rw [eq,mul_zero] at he;omega
  by_cases hq : q = 1
  · rw [hq,mul_one] at he
    exact Or.inl (he ▸ Nat.gcd_dvd_right m L)
  have hv : q ∣ n.choose k := strip hm lo hi
  have p := Nat.minFac_prime hq
  have l := hmin.trans_le (Nat.minFac_le_of_dvd p.two_le ((Nat.minFac_dvd q).trans hv))
  refine Or.inr ⟨?_,l.trans_le (Nat.minFac_le hp)⟩
  change q.Prime
  by_contra h
  have u : q ≤ n := (Nat.div_le_self _ _).trans hi
  have t := (Nat.minFac_sq_le_self hp h).trans u
  have e : k ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr hk'
  have r := (Nat.div_lt_iff_lt_mul hk).mp l
  nlinarith

lemma anchor {n k : ℕ} (hk : 0 < k) (hk' : k*k ≤ n)
    (hmin : n/k < (n.choose k).minFac) : k*(n/k) ∣ Nat.lcmUpto k := by
  have hq : k ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr hk'
  have hm := Nat.mul_pos hk (hk.trans_le hq)
  have h₀ : n < k*(n/k)+k := by rw [mul_comm k]; exact Nat.lt_div_mul_add hk
  rcases quotient hm h₀ (Nat.mul_div_le _ _) hk hk' hmin with h|⟨hp,hl⟩
  · exact h
  · have hv := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (k*(n/k)) (Nat.lcmUpto k))
    rcases hp.dvd_mul.mp hv with h|h
    · exact (hl.not_ge ((Nat.le_of_dvd hk h).trans hq)).elim
    · exact (hl.not_ge (Nat.le_of_dvd (hk.trans_le hq) h)).elim

lemma separated {x y L n k : ℕ} (hx : x ∣ L) (hy : y ∣ L) (hl : 0 < L)
    (ax : n < x+k) (ay : n < y+k) (bx : x ≤ n) (by' : y ≤ n)
    (ne : x ≠ y) : (n-k)^2 ≤ (k-1)*L := by
  have hd : x.gcd y ≤ k-1 := by
    have h := Nat.gcd_dvd_left x y
    have g := Nat.gcd_dvd_right x y
    rcases lt_or_gt_of_ne ne with l|l
    · have := Nat.le_of_dvd (show 0 < y-x by omega) (Nat.dvd_sub g h); omega
    · have := Nat.le_of_dvd (show 0 < x-y by omega) (Nat.dvd_sub h g); omega
  calc
    _ ≤ x*y := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    _ = x.gcd y * x.lcm y := (Nat.gcd_mul_lcm _ _).symm
    _ ≤ _ := Nat.mul_le_mul hd (Nat.le_of_dvd hl (Nat.lcm_dvd hx hy))

lemma gcdProduct {n k : ℕ} (hk : 0 < k) (hk' : k*k ≤ n)
    (hmin : n/k < (n.choose k).minFac) :
    (∏ i ∈ range k, (n-i).gcd (Nat.lcmUpto k)) = k.factorial := by
  let L := Nat.lcmUpto k
  let g := fun i => (n-i).gcd L
  let q := fun i => (n-i)/g i
  have hkn : k ≤ n := (Nat.le_mul_of_pos_left k hk).trans hk'
  have hn : k ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr hk'
  have hc : k.factorial.Coprime (n.choose k) := by
    apply Nat.coprime_of_dvd
    intro p hp hd hd'
    exact (lt_irrefl p) (((hp.dvd_factorial.mp hd).trans hn).trans_lt
      (hmin.trans_le (Nat.minFac_le_of_dvd hp.two_le hd')))
  have hg : (∏ i ∈ range k, g i).Coprime (n.choose k) := by
    rw [Nat.coprime_prod_left_iff]
    exact fun i _ => hc.of_dvd_left ((Nat.gcd_dvd_right _ L).trans (Nat.lcmUpto_dvd_factorial k))
  have hq : k.factorial.Coprime (∏ i ∈ range k, q i) := by
    rw [Nat.coprime_prod_right_iff]
    intro i hi
    have := mem_range.mp hi
    exact hc.of_dvd_right (strip (by omega : 0 < n-i) (by omega) (by omega))
  have e : (∏ i ∈ range k, g i) * (∏ i ∈ range k, q i) = k.factorial * n.choose k := by
    rw [← prod_mul_distrib,← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range]
    exact prod_congr rfl fun i _ => Nat.mul_div_cancel' (Nat.gcd_dvd_left _ L)
  apply Nat.dvd_antisymm
  · apply hg.dvd_of_dvd_mul_right
    rw [← e]
    exact dvd_mul_right _ _
  · apply hq.dvd_of_dvd_mul_right
    rw [e]
    exact dvd_mul_right _ _

def H1 : Prop :=
  {(n,k) : ℕ × ℕ | 0 < k ∧ 2*k ≤ n ∧
    (n < k*k ∨ (n-k)^2 ≤ (k-1)*Nat.lcmUpto k) ∧
    (n.choose k).minFac > max (n/k) k}.Finite

def H2 : Prop :=
  {(n,k) : ℕ × ℕ | 0 < k ∧ k*k ≤ n ∧
    (k-1)*Nat.lcmUpto k < (n-k)^2 ∧
    k*(n/k) ∣ Nat.lcmUpto k ∧
    (∏ i ∈ range k, (n-i).gcd (Nat.lcmUpto k)) = k.factorial ∧
    ∀ m : ℕ, n < m+k → m ≤ n → m ≠ k*(n/k) →
      let g := m.gcd (Nat.lcmUpto k)
      g < k ∧ (m/g).Prime ∧ n/k < m/g}.Finite

theorem main : H1 → H2 → type_of% @Erdos1094.erdos_1094 := by
  intro h₁ h₂
  apply Set.Finite.subset (Set.Finite.union h₁ h₂)
  rintro ⟨n,k⟩ ⟨hk,hn,hm⟩
  change 0 < k at hk
  change 2*k ≤ n at hn
  change max (n/k) k < (n.choose k).minFac at hm
  by_cases hl : n < k*k ∨ (n-k)^2 ≤ (k-1)*Nat.lcmUpto k
  · exact Or.inl ⟨hk,hn,hl,hm⟩
  push Not at hl
  have min := (le_max_left _ _).trans_lt hm
  have ax := anchor hk hl.1 min
  refine Or.inr ⟨hk,hl.1,hl.2,ax,gcdProduct hk hl.1 min,?_⟩
  intro m lo hi ne
  rcases quotient (by omega) lo hi hk hl.1 min with h|⟨p,l⟩
  · have hx : n < k*(n/k)+k := by rw [mul_comm k]; exact Nat.lt_div_mul_add hk
    exact (hl.2.not_ge (separated h ax (Nat.lcmUpto_pos _) lo hx hi (Nat.mul_div_le _ _) ne)).elim
  · refine ⟨?_,p,l⟩
    by_contra! hg
    have hq := (Nat.div_lt_iff_lt_mul hk).mp l
    have hu := Nat.mul_le_mul_left (m / m.gcd (Nat.lcmUpto k)) hg
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at hu
    omega

end OMA.R_Erdos1094_erdos_1094_R2
