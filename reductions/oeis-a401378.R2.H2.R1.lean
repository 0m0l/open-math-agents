import OMAReductions.R_oeis_a401378_R2
import Mathlib

/-! Compare the two local divisor sums after raising them to powers of equal
degree. Strict ordering is automatic for distinct bases. Under the explicit
gap bound the ratio is below two, preventing two powers of the same prime.
Shorten either length to any divisor before making the comparison.
Credit: @YizhiJiao for the parent and its coprime-part lemmas, and Angel
Miranda (DOI 10.5281/zenodo.24660683) for the preceding resultant approach. -/

namespace OMA.R_oeis_a401378_R2_H2_R1
open Finset Polynomial KarttunenBlocks OMA.S_oeis_a401378

private abbrev G (p k : ℕ) : ℕ := ∑ j ∈ range (k+1), p^j

theorem geom_bounds (p k : ℕ) (hk : 0 < k) :
    p^k < G p k ∧ G p k ≤ (p+1)^k := by
  have aux : ∀ k, 1 ≤ G p k ∧ G p k ≤ (p+1)^k := by
    intro j
    induction j with
    | zero => simp [G]
    | succ j ih =>
      have eq : G p (j+1) = 1+p*G p j := by
        simp only [G, ← Nat.succ_eq_add_one, Finset.sum_range_succ']
        simp_rw [pow_succ', ← Finset.mul_sum]
        simp; ring
      rw [eq, pow_succ]
      exact ⟨by omega, by
        calc
          1+p*G p j ≤ (p+1)*G p j := by rw [Nat.add_mul,one_mul]; omega
          _ ≤ (p+1)*(p+1)^j := Nat.mul_le_mul_left _ ih.2
          _ = (p+1)^j*(p+1) := Nat.mul_comm _ _⟩
  refine ⟨?_,(aux k).2⟩
  rw [show G p k = (∑ j ∈ range k, p^j) + p^k by simp [G,sum_range_succ]]
  have h1 : 1 ≤ ∑ j ∈ range k, p^j := by
    simpa using (Finset.single_le_sum (f := fun j : ℕ => p^j)
      (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr hk))
  omega

theorem pow_telescope (p C k : ℕ) :
    (p+C)^k ≤ p^k + k*C*(p+C)^(k-1) := by
  cases k with
  | zero => simp
  | succ k =>
    induction k with
    | zero => simp
    | succ k ih =>
      have hx : p^(k+1) ≤ (p+C)^(k+1) := Nat.pow_le_pow_left (by omega) _
      simp only [Nat.add_sub_cancel] at ih ⊢
      calc
        (p+C)^(k+1+1) = (p+C)^(k+1)*(p+C) := by rw [pow_succ]
        _ ≤ (p^(k+1)+(k+1)*C*(p+C)^k)*(p+C) := Nat.mul_le_mul_right _ ih
        _ = p^(k+1+1) + C*p^(k+1) +(k+1)*C*(p+C)^(k+1) := by
          rw [pow_succ p (k+1), pow_succ (p+C) k]; ring
        _ ≤ p^(k+1+1)+(k+1+1)*C*(p+C)^(k+1) := by
          have hh := Nat.mul_le_mul_left C hx
          calc
            _ ≤ p^(k+1+1)+C*(p+C)^(k+1)+(k+1)*C*(p+C)^(k+1) := by omega
            _ = _ := by ring

theorem power_ratio (p C k : ℕ) (hC : 0<C) (hk : 0<k) (hb : 2*k*C ≤ p) :
    (p+C)^k < 2*p^k := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  have ht := pow_telescope p C (j+1)
  have haux : 2*((j+1)*C*(p+C)^j) < (p+C)^(j+1) := by
    rw [pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
    have hd : 2*(j+1)*C < p+C := by omega
    simpa only [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hd
      (pow_pos (by omega : 0<p+C) j)
  simp only [Nat.add_sub_cancel] at ht
  omega

theorem normalized_compare {p q k l a b : ℕ} (hpq : p < q) (hk : 0<k) (hl : 0<l)
    (ha : 0<a) (hb : 0<b) (hdeg : k*a = l*b)
    (hsize : 2*(k*a)*(q+1-p)≤p) :
    G p k ^ a < G q l ^ b ∧ G q l ^ b < 2*G p k ^ a := by
  obtain ⟨hp₁,hp₂⟩ := geom_bounds p k hk
  obtain ⟨hq₁,hq₂⟩ := geom_bounds q l hl
  have hA : p^(k*a) < G p k ^ a := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left hp₁ ha.ne'
  have hB : q^(l*b) < G q l ^ b := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left hq₁ hb.ne'
  have hA' : G p k ^ a ≤ (p+1)^(k*a) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hp₂ _
  have hB' : G q l ^ b ≤ (q+1)^(l*b) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hq₂ _
  have hgap := power_ratio p (q+1-p) (k*a) (by omega) (Nat.mul_pos hk ha) hsize
  rw [show p+(q+1-p)=q+1 by omega] at hgap
  rw [← hdeg] at hB hB'
  exact ⟨hA'.trans_lt ((Nat.pow_le_pow_left (by omega : p+1≤q) _).trans_lt hB),
    hB'.trans_lt (hgap.trans (Nat.mul_lt_mul_of_pos_left hA (by decide)))⟩

theorem normalized_coprime_part {n p q k l a b : ℕ}
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p < q)
    (hk : 0<k) (hl : 0<l) (ha : 0<a) (hb : 0<b) (hdeg : k*a=l*b)
    (hmdiv : k+1 ∣ n.factorization p+1) (hldiv : l+1 ∣ n.factorization q+1)
    (hcP : (G p k).Coprime n) (hcQ : (G q l).Coprime n)
    (hsize : 2*(k*a)*(q+1-p)≤p) :
    2 ≤ (CoprimePartOfDivisorSum n).primeFactors.card := by
  let z := CoprimePartOfDivisorSum n
  have hnn := (Nat.mem_primeFactors.mp hp).2.2
  obtain ⟨hpz,hz⟩ := divides_coprime_part hnn (geometric_divides_sigma hp hmdiv) hcP
  obtain ⟨hqz,_⟩ := divides_coprime_part hnn (geometric_divides_sigma hq hldiv) hcQ
  obtain ⟨hAB,hBA⟩ := normalized_compare hpq hk hl ha hb hdeg hsize
  have hapos : 0 < G p k ^ a := Nat.pow_pos (by
    have hh := base_le_geometric (p:=p) (k:=k+1) (by omega)
    have hp2 := (Nat.mem_primeFactors.mp hp).1.two_le
    change p ≤ G p k at hh
    omega)
  have hbpos : 0 < G q l ^ b := hapos.trans hAB
  by_contra! hcard
  have hcf : (z^max a b).primeFactors.card ≤ 1 := by
    rw [Nat.primeFactors_pow z (by omega : max a b ≠ 0)]
    dsimp [z]
    omega
  have h₁ : G p k ^ a ∣ z^max a b := pow_dvd_pow_of_dvd_of_le hpz (le_max_left _ _)
  have h₂ : G q l ^ b ∣ z^max a b := pow_dvd_pow_of_dvd_of_le hqz (le_max_right _ _)
  rcases comparable hapos hbpos (pow_ne_zero _ hz) h₁ h₂ hcf with h | h
  · obtain ⟨u,hu⟩ := h
    have h₂u : 2≤u := by
      by_contra! hsmall
      interval_cases u <;> simp_all
    have hh := Nat.mul_le_mul_left (G p k ^ a) h₂u
    omega
  · exact (not_le_of_gt hAB) (Nat.le_of_dvd hapos h)


/-- A sharpened version of the parent's narrow-block theorem. No resultant
bound is required; the quantitative condition depends on the actual pair gap. -/
theorem narrow_block_normalized {n L D p q k l a b : ℕ}
    (block : ∀ s ∈ n.primeFactors, L ≤ s ∧ s ≤ L+D)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p < q)
    (hk : 0 < k) (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) (hdeg : k*a=l*b)
    (hpk : k+1 ∣ n.factorization p+1) (hql : l+1 ∣ n.factorization q+1)
    (hL : 2 < L) (hDk : D^(k+1)+1 < L) (hDl : D^(l+1)+1 < L)
    (hgap : 2*(k*a)*(q+1-p) ≤ p) :
    2 ≤ (CoprimePartOfDivisorSum n).primeFactors.card := by
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  exact normalized_coprime_part hp hq hpq hk hl ha hb hdeg hpk hql
    (geometric_coprime_in_interval hn block hp (by omega) hL hDk)
    (geometric_coprime_in_interval hn block hq (by omega) hL hDl) hgap

/-- Each pair of positive degrees can be normalized by passing to a common
multiple; taking a smaller common multiple improves the separation test. -/
private def HasClosePair (n : ℕ) : Prop :=
  ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p < q ∧
    ∃ k l a b : ℕ, 0 < k ∧ 0 < l ∧ 0 < a ∧ 0 < b ∧ k*a=l*b ∧
      k+1 ∣ n.factorization p+1 ∧ l+1 ∣ n.factorization q+1 ∧
      2*(k*a)*(q+1-p) ≤ p

private def HasSharedLength (n : ℕ) : Prop :=
  ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p < q ∧
    ∃ k : ℕ, 1 < k ∧ k ∣ n.factorization p+1 ∧ k ∣ n.factorization q+1

private def Bad (n t : ℕ) : Prop :=
  t.Prime ∧ ¬t ∣ n ∧
  (∀ p ∈ n.primeFactors, ∃ e : ℕ, (∑ i ∈ range (n.factorization p+1), p^i) = t^e) ∧
  ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p+2 ≤ q →
      let d := min (∑ i ∈ range (n.factorization p+1), p^i)
        (∑ i ∈ range (n.factorization q+1), q^i)
      let R := (Polynomial.X^(n.factorization p+1) - 1 : ℤ[X]).resultant
        ((Polynomial.X + Polynomial.C ((q-p : ℕ) : ℤ))^(n.factorization q+1) - 1)
      (d : ℤ) ∣ R ∧ d ≤ R.natAbs

theorem geom_length_dvd (p m k : ℕ) (h : m ∣ k) :
    (∑ i ∈ range m, p^i) ∣ ∑ i ∈ range k,p^i := by
  obtain ⟨j,rfl⟩ := h
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, sum_range_add]
    apply dvd_add ih
    simp_rw [pow_add]
    rw [← mul_sum]
    exact dvd_mul_left _ _

theorem close_pair_excludes_bad {n t : ℕ} (hc : HasClosePair n) (ht : Bad n t) :
    False := by
  obtain ⟨p,hp,q,hq,hpq,k,l,a,b,hk,hl,ha,hb,hnorm,hkp,hlq,hsize⟩ := hc
  obtain ⟨ep,hEp⟩ := ht.2.2.1 p hp
  obtain ⟨eq,hEq⟩ := ht.2.2.1 q hq
  have hdP : G p k ∣ t^ep := hEp ▸ geom_length_dvd p (k+1) _ hkp
  have hdQ : G q l ∣ t^eq := hEq ▸ geom_length_dvd q (l+1) _ hlq
  obtain ⟨hAB,hBA⟩ := normalized_compare hpq hk hl ha hb hnorm hsize
  have ha' : 0 < G p k ^ a := Nat.pow_pos (by have := (geom_bounds p k hk).1; omega)
  have hb' : 0 < G q l ^ b := ha'.trans hAB
  let z := t^(max (ep*a) (eq*b)+1)
  have hz : 0 < z := pow_pos ht.1.pos _
  have hcf : z.primeFactors.card ≤ 1 := by
    dsimp [z]
    rw [Nat.primeFactors_pow_succ, Nat.Prime.primeFactors ht.1]
    simp
  have h₁ : G p k ^ a ∣ z := by
    have h := pow_dvd_pow_of_dvd hdP a
    rw [← pow_mul] at h
    exact h.trans (pow_dvd_pow _ (by omega))
  have h₂ : G q l ^ b ∣ z := by
    have h := pow_dvd_pow_of_dvd hdQ b
    rw [← pow_mul] at h
    exact h.trans (pow_dvd_pow _ (by omega))
  rcases comparable ha' hb' hz.ne' h₁ h₂ hcf with h | h
  · obtain ⟨u,hu⟩ := h
    have hu2 : 2 ≤ u := by
      by_contra! hlow
      interval_cases u <;> simp_all
    have hle := Nat.mul_le_mul_left (G p k ^ a) hu2
    omega
  · exact (not_le_of_gt hAB) (Nat.le_of_dvd ha' h)

/-- When a length is shared, equal-length comparison is available. The
remaining shared-length case is beyond the normalized gap bound. -/
def H1 : Prop := ∀ n : ℕ, IsSquare n → 2 ≤ n.primeFactors.card →
  HasConsecutivePrimeFactors n → HasSharedLength n → ¬HasClosePair n →
  ∀ t, ¬Bad n t

/-- Pairwise coprime exponent lengths require different local lengths.
Those close enough after normalization are already excluded. -/
def H2 : Prop := ∀ n : ℕ, IsSquare n → 2 ≤ n.primeFactors.card →
  HasConsecutivePrimeFactors n → ¬HasSharedLength n → ¬HasClosePair n →
  ∀ t, ¬Bad n t

theorem main : H1 → H2 → OMA.R_oeis_a401378_R2.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a401378_R2.H2
  intro n sq sz hcon
  dsimp only
  rintro ⟨t,ht⟩
  change Bad n t at ht
  by_cases hc : HasClosePair n
  · exact close_pair_excludes_bad hc ht
  · by_cases hs : HasSharedLength n
    · exact h1 n sq sz hcon hs hc t ht
    · exact h2 n sq sz hcon hs hc t ht

end OMA.R_oeis_a401378_R2_H2_R1
