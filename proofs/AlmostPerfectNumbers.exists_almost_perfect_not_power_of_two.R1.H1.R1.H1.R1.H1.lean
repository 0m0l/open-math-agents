import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace AlmostPerfectTwo

private theorem geom {p e : ℕ} (hp : p.Prime) :
    ((p:ℤ)-1)*(σ 1 (p^e) : ℤ) = (p:ℤ)*(p^e:ℕ)-1 := by
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  rw [mul_geom_sum, pow_succ, mul_comm ((p:ℤ)^e)]

private theorem upper {k p e : ℕ} (hp : p.Prime) (hk : k ≤ p) :
    ((k:ℤ)-1)*(σ 1 (p^e) : ℤ) < (k:ℤ)*(p^e:ℕ) := by
  have h := geom (e:=e) hp
  have hbase : p^e ≤ σ 1 (p^e) := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
    omega
  have hdiff : (0:ℤ) ≤ (σ 1 (p^e):ℤ) - (p^e:ℕ) := by exact_mod_cast (Int.sub_nonneg_of_le (Int.ofNat_le.mpr hbase))
  have hpk : (0:ℤ) ≤ (p:ℤ) - (k:ℤ) := by omega
  nlinarith only [h, mul_nonneg hpk hdiff]

private theorem lower {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    ((p:ℤ)^2+(p:ℤ)+1)*(p^e:ℕ) ≤ (p:ℤ)^2*(σ 1 (p^e) : ℤ) := by
  have hgeom := geom (e:=e) hp
  have hpow : (p:ℤ)^2 ≤ (p^e:ℕ) := by exact_mod_cast Nat.pow_le_pow_right hp.pos he
  have hpos : (0:ℤ) < (p:ℤ)-1 := by have := hp.two_le; omega
  apply (mul_le_mul_iff_right₀ hpos).mp
  linear_combination (norm := nlinarith only [hpow]) -((p:ℤ)^2)*hgeom

private theorem ordered {p q a b m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (ha : 2 ≤ a) (hb : 2 ≤ b) (hm : m = p^a * q^b)
    (ho : Odd m) (h : 1 + 3*σ 1 m = 4*m) : False := by
  have dvd_p : p ∣ m := hm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : a ≠ 0)) _
  have dvd_q : q ∣ m := hm ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : b ≠ 0)) _
  have h5 : 5 ≤ p := by
    have h2 : p ≠ 2 := by rintro rfl; obtain ⟨u,hu⟩ := dvd_p; obtain ⟨v,hv⟩ := ho; omega
    have h3 : p ≠ 3 := by rintro rfl; obtain ⟨u,hu⟩ := dvd_p; omega
    have ht := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
    omega
  have hσ := (isMultiplicative_sigma (k:=1)).map_mul_of_coprime (((Nat.coprime_primes hp hq).2 hpq.ne).pow_left a |>.pow_right b)
  let P : ℤ := p^a
  let Q : ℤ := q^b
  let S : ℤ := σ 1 (p^a)
  let T : ℤ := σ 1 (q^b)
  have heq : 1+3*(S*T)=4*(P*Q) := by
    rw [hm,hσ] at h
    dsimp [P,Q,S,T]; exact_mod_cast h
  have hP : (p:ℤ) ≤ P := by dsimp [P]; exact_mod_cast (Nat.le_pow (a:=p) (by omega : 0<a))
  have hQ : (q:ℤ) ≤ Q := by dsimp [Q]; exact_mod_cast (Nat.le_pow (a:=q) (by omega : 0<b))
  have hSN : 0 ≤ S := by dsimp [S]; positivity
  have hTN : 0 ≤ T := by dsimp [T]; positivity
  have hbig {k l : ℕ} (hk : k ≤ p) (hl : l ≤ q) (hkl : (3:ℤ)*k*l < 4*(k-1:ℤ)*(l-1:ℤ))
      (hsize : (k-1:ℤ)*(l-1:ℤ) ≤ P*Q) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) : False := by
    have hs : ((k:ℤ)-1)*S < (k:ℤ)*P := upper hp hk
    have ht : ((l:ℤ)-1)*T < (l:ℤ)*Q := upper hq hl
    have hu : (((k:ℤ)-1)*S) * (((l:ℤ)-1)*T) < (k*P)*(l*Q) := by
      calc
        _ ≤ (k*P)*(((l:ℤ)-1)*T) := mul_le_mul_of_nonneg_right hs.le (mul_nonneg (by omega) hTN)
        _ < _ := mul_lt_mul_of_pos_left ht (mul_pos (by omega) (by omega))
    have hmul := mul_le_mul_of_nonneg_right (show 3*(k:ℤ)*l+1 ≤ 4*(k-1:ℤ)*(l-1:ℤ) by omega) (show 0 ≤ P*Q by apply mul_nonneg <;> omega)
    nlinarith only [hu,hsize,hmul,congrArg (fun z : ℤ => (((k:ℤ)-1)*((l:ℤ)-1))*z) heq]
  by_cases hp7 : 7 ≤ p
  · have hq11 : 11 ≤ q := by
      by_contra! hqlo
      have hq8 : 8 ≤ q := by omega
      interval_cases q <;> norm_num at hq
    apply hbig hp7 hq11 (by norm_num) _ (by decide) (by decide)
    have hh := mul_le_mul_of_nonneg_right (show 7 ≤ P by omega) (show 0 ≤ Q by omega)
    norm_num
    nlinarith
  · have hp5 : p = 5 := by
      have hh : p ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hp
      omega
    subst p
    by_cases hq17 : 17 ≤ q
    · apply hbig (by decide : 5 ≤ 5) hq17 (by norm_num) _ (by decide) (by decide)
      have hh := mul_le_mul_of_nonneg_right (show 5 ≤ P by omega) (show 0 ≤ Q by omega)
      norm_num
      nlinarith
    · have hqcases : q = 7 ∨ q = 11 ∨ q = 13 := by
        have tab : ∀ i : Fin 17, 5 < i.val → i.val.Prime →
            i.val = 7 ∨ i.val = 11 ∨ i.val = 13 := by decide
        exact tab ⟨q,by omega⟩ hpq hq
      have hslow : 31*P ≤ 25*S := by simpa [P,S] using lower hp ha
      have htlow : 183*Q ≤ 169*T := by
        have hqnonneg : 0 ≤ Q := by omega
        have hll : ((q:ℤ)^2+q+1)*Q ≤ (q:ℤ)^2*T := lower hq hb
        rcases hqcases with rfl|rfl|rfl <;> norm_num at hll <;> linarith
      have hprod := mul_le_mul hslow htlow (by nlinarith : 0 ≤ 183*Q) (by nlinarith : 0 ≤ 25*S)
      nlinarith


theorem two_prime_exclusion (m : ℕ) (ho : Odd m) (hm : 1 < m)
    (hs : IsSquare m) (hc : m.primeFactors.card = 2) :
    ¬ (1 + (2 ^ 2 - 1) * σ 1 m = 2 * (2 ^ 1 * m)) := by
  intro heq
  have h : 1+3*σ 1 m=4*m := by norm_num at heq ⊢; omega
  obtain ⟨p,q,hpq,hset⟩ := Finset.card_eq_two.mp hc
  have hm0 : m ≠ 0 := by omega
  have lift (v : ℕ) (hv : v ∈ m.primeFactors) : v.Prime ∧ 2 ≤ m.factorization v := by
    have hp := Nat.prime_of_mem_primeFactors hv
    have hpos := hp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hv)
    obtain ⟨x,hx⟩ := hs
    have hx2 : m = x^2 := by simpa [pow_two] using hx
    rw [hx2,Nat.factorization_pow] at hpos ⊢
    simp only [Finsupp.smul_apply, nsmul_eq_mul] at hpos ⊢
    exact ⟨hp,by omega⟩
  obtain ⟨hp,ha⟩ := lift p (by simp [hset])
  obtain ⟨hq,hb⟩ := lift q (by simp [hset])
  have hrep := Nat.prod_primeFactors_pow_factorization hm0
  rw [hset,Finset.prod_pair hpq] at hrep
  rcases lt_or_gt_of_ne hpq with hlt|hlt
  · exact ordered hp hq hlt ha hb hrep ho h
  · exact ordered hq hp hlt hb ha (hrep.trans (Nat.mul_comm _ _)) ho h

end AlmostPerfectTwo
theorem OMA.solution : OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1.H1 :=
  AlmostPerfectTwo.two_prime_exclusion

