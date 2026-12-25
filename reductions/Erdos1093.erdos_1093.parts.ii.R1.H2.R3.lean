import OMAReductions.R_Erdos1093_erdos_1093_parts_ii_R1

-- Reduction Erdos1093.erdos_1093.parts.ii.R1.H2.R3
-- Credit: @billylubanski
-- Separate height forcing from an independent question about three close
-- divisors of lcm(1,...,k). Both hypotheses are open. The exponent 4/5
-- follows the scale used in the root R2 height hypothesis.

namespace OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R3
open Erdos1093 Finset Nat

-- A lower bound only for the deficiency-at-least-three branch.
def H1 : Prop := ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 2*k ≤ n → 2 < deficiency n k →
  (∀ p, p.Prime → p ∣ choose n k → k < p) → k^4 ≤ (Nat.log 2 (n+1-k))^5

-- No binomial coefficient or smoothness condition. The cap on x is proved below.
def H2 : Prop := ∃ K : ℕ, ∀ k ≥ K,
  let L := (Finset.Icc 1 k).lcm id
  ∀ x y z : ℕ, x < y → y < z → z-x < k → x ∣ L → y ∣ L → z ∣ L →
    4*x^3 ≤ (k-1)^3 * L → (Nat.log 2 x)^5 < k^4

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a390107.R1.H2.R1.lean#L53-L70 (via LTS Wiki)
private theorem carry {p N K i : ℕ} (prime : p.Prime) (ki : K ≤ N) (ipos : 0 < i)
    (low : N % (p^i) < K % (p^i)) : p ∣ N.choose K := by
  let b := max (Nat.log p N) i+1
  have logb : Nat.log p N < b := by dsimp [b];omega
  have eq := Nat.factorization_choose prime ki logb
  have carry' : p^i ≤ K%(p^i) + (N-K)%(p^i) := by
    by_contra! h
    have mod := Nat.add_mod K (N-K) (p^i)
    rw [show K+(N-K)=N by omega,Nat.mod_eq_of_lt h] at mod
    rw [mod] at low
    exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) low
  by_contra bad
  have zero := Nat.factorization_eq_zero_of_not_dvd bad (n:=N.choose K)
  rw [eq] at zero
  have hit : i ∈ (Finset.Ico 1 b).filter (fun j => p^j ≤ K%(p^j)+(N-K)%(p^j)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ipos,by dsimp [b];omega⟩,carry'⟩
  have pos := Finset.card_pos.mpr (show ((Finset.Ico 1 b).filter (fun j => p^j ≤ K%(p^j)+(N-K)%(p^j))).Nonempty from ⟨i,hit⟩)
  omega

lemma smooth_dvd_lcm {n k i : ℕ} (hn : 2*k ≤ n) (hi : i < k)
    (good : ∀ p, p.Prime → p ∣ choose n k → k < p)
    (hs : n-i ∈ smoothNumbers (k+1)) : n-i ∣ (Finset.Icc 1 k).lcm id := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p a hp hpa
  by_cases ha : a = 0
  · simp [ha]
  have hpk := (Nat.mem_smoothNumbers'.mp hs) p hp (Nat.dvd_of_pow_dvd (by omega) hpa)
  have hpow : p^a ≤ k := by
    by_contra! hbig
    have hr : n % (p^a) = i := by
      rw [← Nat.sub_add_cancel (show i ≤ n by omega), Nat.add_mod,
        Nat.mod_eq_zero_of_dvd hpa, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have hdiv := carry hp (show k ≤ n by omega) (show 0 < a by omega)
      (by rw [hr, Nat.mod_eq_of_lt hbig]; exact hi)
    have := good p hp hdiv
    omega
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos, hpow⟩)

-- Multiply the partial fractions of 1/(x*y*z) by the three differences.
-- Writing y=x+a, z=x+a+b lets the proof work entirely over naturals.
lemma triple_dvd {L x a b : ℕ} (hx : x ∣ L) (hy : x+a ∣ L) (hz : x+a+b ∣ L) :
    x*(x+a)*(x+a+b) ∣ L*a*b*(a+b) := by
  have hm : x*(x+a)*(x+a+b) ∣ L*x*(x+a+b)*(a+b) := by
    obtain ⟨t, ht⟩ := hy
    exact ⟨t*(a+b), by rw [ht]; ring⟩
  apply (Nat.dvd_add_right hm).mp
  rw [show L*x*(x+a+b)*(a+b) + L*a*b*(a+b) =
    L*(x+a)*(x+a+b)*b + L*x*(x+a)*a by ring]
  apply dvd_add
  · obtain ⟨t, ht⟩ := hx
    exact ⟨t*b, by rw [ht]; ring⟩
  · obtain ⟨t, ht⟩ := hz
    exact ⟨t*a, by rw [ht]; ring⟩

lemma triple_cap {L x y z k : ℕ} (hL : 0 < L) (hxy : x < y) (hyz : y < z)
    (hw : z-x < k) (hx : x ∣ L) (hy : y ∣ L) (hz : z ∣ L) :
    4*x^3 ≤ (k-1)^3 * L := by
  let a := y-x
  let b := z-y
  have ha : 0 < a := by unfold a; omega
  have hb : 0 < b := by unfold b; omega
  have he : x+a = y := by unfold a; omega
  have hf : x+a+b = z := by unfold b; omega
  have hab : a+b ≤ k-1 := by omega
  have hd := triple_dvd (a := a) (b := b) hx (by rw [he]; exact hy) (by rw [hf]; exact hz)
  rw [hf, he] at hd
  have hprod : x^3 ≤ x*y*z := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hxy.le) (hxy.trans hyz).le
  have ham : 4*a*b ≤ (a+b)^2 := by nlinarith [sq_nonneg ((a : ℤ)-b)]
  calc
    4*x^3 ≤ 4*(x*y*z) := Nat.mul_le_mul_left _ hprod
    _ ≤ 4*(L*a*b*(a+b)) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) hd)
    _ = (4*a*b)*(a+b)*L := by ring
    _ ≤ (a+b)^2*(a+b)*L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ham)
    _ = (a+b)^3*L := by ring
    _ ≤ (k-1)^3*L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab _)

lemma sorted_three {s : Finset ℕ} (hs : 2 < s.card) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ l ∈ s, i < j ∧ j < l := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hs
  rcases lt_or_gt_of_ne hab with h|h
  · rcases lt_or_gt_of_ne hbc with h'|h'
    · exact ⟨a, ha, b, hb, c, hc, h, h'⟩
    · rcases lt_or_gt_of_ne hac with h''|h''
      · exact ⟨a, ha, c, hc, b, hb, h'', h'⟩
      · exact ⟨c, hc, a, ha, b, hb, h'', h⟩
  · rcases lt_or_gt_of_ne hac with h'|h'
    · exact ⟨b, hb, a, ha, c, hc, h, h'⟩
    · rcases lt_or_gt_of_ne hbc with h''|h''
      · exact ⟨b, hb, c, hc, a, ha, h'', h'⟩
      · exact ⟨c, hc, b, hb, a, ha, h'', h⟩

theorem main : H1 → H2 → OMA.R_Erdos1093_erdos_1093_parts_ii_R1.H2 := by
  rintro ⟨A, hg⟩ ⟨B, ht⟩
  apply (Set.finite_Iio (max A B)).subset
  rintro k ⟨n, hn, hd, good⟩
  change k < max A B
  by_contra! hlarge
  have hheight := hg k (le_trans (le_max_left _ _) hlarge) n hn hd good
  unfold deficiency at hd
  obtain ⟨i, hi, j, hj, l, hl, hij, hjl⟩ := sorted_three hd
  rw [Finset.mem_filter, Finset.mem_range] at hi hj hl
  have hx := smooth_dvd_lcm hn hl.1 good hl.2
  have hy := smooth_dvd_lcm hn hj.1 good hj.2
  have hz := smooth_dvd_lcm hn hi.1 good hi.2
  have hL : 0 < (Finset.Icc 1 k).lcm id := by
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    exact fun u hu => Nat.ne_of_gt (Finset.mem_Icc.mp hu).1
  have hxy : n-l < n-j := by omega
  have hyz : n-j < n-i := by omega
  have hw : n-i-(n-l) < k := by omega
  have hcap := triple_cap hL hxy hyz hw hx hy hz
  have hsmall := ht k (le_trans (le_max_right _ _) hlarge) _ _ _ hxy hyz hw hx hy hz hcap
  exact hsmall.not_ge (hheight.trans (Nat.pow_le_pow_left (Nat.log_mono_right (by omega)) _))

end OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R3
