import OMAReductions.R_oeis_a081237_R1

/-!
A monochromatic Möbius triple survives multiplication by an integer coprime
with all three entries. At squarefree centres the centre coprimality is
automatic when scaling from a divisor. The table uses triples of both signs.
At semiprime centres one prime factor between 5 and 97 always supplies a
triple or one of four explicit exceptions supplies a direct witness.
-/

namespace MobiusTriples

open ArithmeticFunction

/-- The multiplier need only be coprime to the three numbers of the original triple. -/
theorem scale_triple {d m k : ℕ} (hd : 0 < d) (hk : 0 < k) (hkm : k < m)
    (hc : d.Coprime m) (hl : d.Coprime (m-k)) (hr : d.Coprime (m+k))
    (hleft : moebius (m-k) = moebius m) (hright : moebius (m+k) = moebius m) :
    ∃ j : ℕ, 0 < j ∧ j < d*m ∧ moebius (d*m-j) = moebius (d*m) ∧
      moebius (d*m+j) = moebius (d*m) := by
  refine ⟨d*k,Nat.mul_pos hd hk,Nat.mul_lt_mul_of_pos_left hkm hd,?_,?_⟩
  · rw [← Nat.mul_sub, isMultiplicative_moebius.map_mul_of_coprime hl,
      isMultiplicative_moebius.map_mul_of_coprime hc, hleft]
  · rw [← Nat.mul_add, isMultiplicative_moebius.map_mul_of_coprime hr,
      isMultiplicative_moebius.map_mul_of_coprime hc, hright]

theorem scale_from_divisor {n m k : ℕ} (hn : Squarefree n) (hm : m ∣ n)
    (hk : 0 < k) (hkm : k < m) (hc : (n/m).Coprime ((m-k)*(m+k)))
    (hl : moebius (m-k) = moebius m) (hr : moebius (m+k) = moebius m) :
    ∃ j : ℕ, 0 < j ∧ j < n ∧ moebius (n-j) = moebius n ∧ moebius (n+j) = moebius n := by
  let d := n / m
  have hdn : d * m = n := Nat.div_mul_cancel hm
  have hd : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hn.ne_zero (by rw [← hdn,hz,zero_mul])
  have hdc : d.Coprime m := Nat.coprime_of_squarefree_mul (by rwa [hdn])
  have hda : d.Coprime (m-k) := hc.coprime_dvd_right ⟨m+k,rfl⟩
  have hdb : d.Coprime (m+k) := hc.coprime_dvd_right ⟨m-k,Nat.mul_comm _ _⟩
  simpa only [hdn] using scale_triple hd hk hkm hdc hda hdb hl hr


end MobiusTriples

namespace MobiusTriples

open ArithmeticFunction Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem template_facts : ∀ t ∈ ({(5,2), (7,4), (11,6), (13,6), (17,12), (19,12), (30,1), (23,6),
    (58,57), (62,7), (93,2), (87,32), (17,6), (35,34), (217,30), (203,138),
    (46,45), (247,246), (319,72), (217,102), (17,14), (33,32), (390,137), (209,90),
    (11,8), (483,452), (13,10), (39,38), (119,24), (26,25), (77,38), (34,1)} : Finset (ℕ × ℕ)),
    0 < t.2 ∧ t.2 < t.1 ∧ moebius (t.1 - t.2) = moebius t.1 ∧
      moebius (t.1 + t.2) = moebius t.1 := by
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [moebius, coe_mk, cardFactors_apply]
    decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem finite_prefix : ∀ n : Fin 129, 21 < (n : ℕ) → moebius n = 1 →
    ∃ k : Fin 40, 0 < (k : ℕ) ∧ (k : ℕ) < (n : ℕ) ∧
      moebius ((n : ℕ) - k) = 1 ∧ moebius ((n : ℕ) + k) = 1 := by
  simp only [moebius, coe_mk, cardFactors_apply]
  decide +kernel


end MobiusTriples

namespace MobiusTriples

open ArithmeticFunction

private theorem prime_pair {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hk : 0 < k) (hkp : k < p) (hleft : (p-k).Prime) (hright : (p+k).Prime)
    (hql : q ≠ p-k) (hqr : q ≠ p+k) :
    ∃ j : ℕ, 0 < j ∧ j < p*q ∧ moebius (p*q-j) = 1 ∧ moebius (p*q+j) = 1 := by
  have hqc := (Nat.coprime_primes hq hp).2 hpq.symm
  have ha := (Nat.coprime_primes hq hleft).2 hql
  have hb := (Nat.coprime_primes hq hright).2 hqr
  have hpval := moebius_apply_prime hp
  have hqval := moebius_apply_prime hq
  have hL : moebius (p-k) = moebius p := (moebius_apply_prime hleft).trans hpval.symm
  have hR : moebius (p+k) = moebius p := (moebius_apply_prime hright).trans hpval.symm
  have hprod : moebius (q*p) = 1 := by rw [isMultiplicative_moebius.map_mul_of_coprime hqc,hqval,hpval]; norm_num
  have h := scale_triple hq.pos hk hkp hqc ha hb hL hR
  rw [hprod] at h
  simpa only [Nat.mul_comm q p] using h

private theorem two_prime_pairs {p q k l : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hk : 0 < k) (hkp : k < p) (hl : 0 < l) (hlp : l < p) (hkl : k ≠ l)
    (hk₁ : (p-k).Prime) (hk₂ : (p+k).Prime) (hl₁ : (p-l).Prime) (hl₂ : (p+l).Prime) :
    ∃ j : ℕ, 0 < j ∧ j < p*q ∧ moebius (p*q-j) = 1 ∧ moebius (p*q+j) = 1 := by
  by_cases H : q = p-k ∨ q = p+k
  · have hlq : q ≠ p-l := by intro he; rcases H with H | H <;> omega
    have hlq' : q ≠ p+l := by intro he; rcases H with H | H <;> omega
    exact prime_pair hp hq hpq hl hlp hl₁ hl₂ hlq hlq'
  · exact prime_pair hp hq hpq hk hkp hk₁ hk₂ (fun he => H (.inl he)) (fun he => H (.inr he))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem prime_pair_table : ∀ p : Fin 98, 5 ≤ (p : ℕ) → (p : ℕ).Prime →
    (p : ℕ) = 5 ∨ (p : ℕ) = 7 ∨ (p : ℕ) = 19 ∨
    ∃ k l : Fin 90, 0 < (k : ℕ) ∧ (k : ℕ) < (p : ℕ) ∧
      0 < (l : ℕ) ∧ (l : ℕ) < (p : ℕ) ∧ (k : ℕ) ≠ (l : ℕ) ∧
      ((p : ℕ)-k).Prime ∧ ((p : ℕ)+k).Prime ∧ ((p : ℕ)-l).Prime ∧ ((p : ℕ)+l).Prime := by decide

/-- The three single-pair centres leave only four exceptional products above 21. -/
private theorem exceptional_products : ∀ t ∈ ({(35,20),(77,8),(133,10),(589,8)} : Finset (ℕ × ℕ)),
    0 < t.2 ∧ t.2 < t.1 ∧ moebius (t.1-t.2) = 1 ∧ moebius (t.1+t.2) = 1 := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  all_goals
    simp only [moebius,coe_mk,cardFactors_apply]
    decide +kernel

/-- Any squarefree semiprime with a factor between 5 and 97 has a positive triple. -/
theorem semiprime_with_small_factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h5 : 5 ≤ p) (h97 : p ≤ 97) (h21 : 21 < p*q) :
    ∃ j : ℕ, 0 < j ∧ j < p*q ∧ moebius (p*q-j) = 1 ∧ moebius (p*q+j) = 1 := by
  have hspecial (m k : ℕ) (hm : p*q = m)
      (ht : (m,k) ∈ ({(35,20),(77,8),(133,10),(589,8)} : Finset (ℕ × ℕ))) :
      ∃ j : ℕ, 0 < j ∧ j < p*q ∧ moebius (p*q-j) = 1 ∧ moebius (p*q+j) = 1 :=
    ⟨k,by rw [hm]; exact exceptional_products (m,k) ht⟩
  have htable := prime_pair_table ⟨p,by omega⟩ h5 hp
  change p = 5 ∨ p = 7 ∨ p = 19 ∨ _ at htable
  rcases htable with h | h | h | ⟨k,l,hk,hkp,hl,hlp,hkl,hk₁,hk₂,hl₁,hl₂⟩
  · by_cases h3 : q = 3
    · subst p; subst q; omega
    by_cases h7 : q = 7
    · exact hspecial 35 20 (by rw [h,h7]) (by decide)
    subst p
    exact prime_pair hp hq hpq (k := 2) (by decide) (by decide) (by decide) (by decide) h3 h7
  · by_cases h3 : q = 3
    · subst p; subst q; omega
    by_cases h11 : q = 11
    · exact hspecial 77 8 (by rw [h,h11]) (by decide)
    subst p
    exact prime_pair hp hq hpq (k := 4) (by decide) (by decide) (by decide) (by decide) h3 h11
  · by_cases h7 : q = 7
    · exact hspecial 133 10 (by rw [h,h7]) (by decide)
    by_cases h31 : q = 31
    · exact hspecial 589 8 (by rw [h,h31]) (by decide)
    subst p
    exact prime_pair hp hq hpq (k := 12) (by decide) (by decide) (by decide) (by decide) h7 h31
  · exact two_prime_pairs hp hq hpq hk hkp hl hlp hkl hk₁ hk₂ hl₁ hl₂


end MobiusTriples

namespace OMA.R_oeis_a081237_R1_H1_R1

open ArithmeticFunction MobiusTriples

/-- Products of two or three with a prime larger than the finite prime-pair table. -/
def H1 : Prop := ∀ p q : ℕ, (p = 2 ∨ p = 3) → q.Prime → 97 < q →
  ∃ k : ℕ, 0 < k ∧ k < p*q ∧ moebius (p*q-k) = 1 ∧ moebius (p*q+k) = 1

/-- Products of two distinct primes above the finite table. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → 97 < p → p < q →
  ∃ k : ℕ, 0 < k ∧ k < p*q ∧ moebius (p*q-k) = 1 ∧ moebius (p*q+k) = 1

/-- Squarefree positive-sign centres with at least four factors and no applicable template. -/
def H3 : Prop := ∀ n : ℕ, 128 < n → Squarefree n → moebius n = 1 →
  (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p*q) →
  (∀ t ∈ ({(5,2), (7,4), (11,6), (13,6), (17,12), (19,12), (30,1), (23,6),
    (58,57), (62,7), (93,2), (87,32), (17,6), (35,34), (217,30), (203,138),
    (46,45), (247,246), (319,72), (217,102), (17,14), (33,32), (390,137), (209,90),
    (11,8), (483,452), (13,10), (39,38), (119,24), (26,25), (77,38), (34,1)} : Finset (ℕ × ℕ)),
    t.1 ∣ n → ¬ (n / t.1).Coprime ((t.1-t.2)*(t.1+t.2))) →
  ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n-k) = 1 ∧ moebius (n+k) = 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a081237_R1.H1 := by
  intro hlow hrough hmany n hn hs hmu
  by_cases hsmall : n < 129
  · obtain ⟨k,hk,hkn,hl,hr⟩ := finite_prefix ⟨n,hsmall⟩ hn hmu
    exact ⟨k,hk,hkn,hl,hr⟩
  · have hn128 : 128 < n := by omega
    by_cases hpair : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p*q
    · obtain ⟨p,q,hp,hq,hpq,rfl⟩ := hpair
      by_cases hpSmall : 5 ≤ p ∧ p ≤ 97
      · exact semiprime_with_small_factor hp hq hpq.ne hpSmall.1 hpSmall.2 hn
      by_cases hqSmall : 5 ≤ q ∧ q ≤ 97
      · have ht := semiprime_with_small_factor hq hp hpq.ne.symm hqSmall.1 hqSmall.2 (by simpa only [Nat.mul_comm q p] using hn)
        simpa only [Nat.mul_comm q p] using ht
      have hqBig : 97 < q := by
        by_contra! hqLe
        have hq4 : q ≤ 4 := by omega
        have hp4 : p ≤ 4 := by omega
        have hval := Nat.mul_le_mul hp4 hq4
        omega
      by_cases hpBig : 97 < p
      · exact hrough p q hp hq hpBig hpq
      · have hp4 : p ≤ 4 := by omega
        have hp23 : p = 2 ∨ p = 3 := by
          have hp2 := hp.two_le
          interval_cases p
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact ((by decide : ¬ Nat.Prime 4) hp).elim
        exact hlow p q hp23 hq hqBig
    · by_cases ht : ∃ t ∈ ({(5,2), (7,4), (11,6), (13,6), (17,12), (19,12), (30,1), (23,6),
    (58,57), (62,7), (93,2), (87,32), (17,6), (35,34), (217,30), (203,138),
    (46,45), (247,246), (319,72), (217,102), (17,14), (33,32), (390,137), (209,90),
    (11,8), (483,452), (13,10), (39,38), (119,24), (26,25), (77,38), (34,1)} : Finset (ℕ × ℕ)),
          t.1 ∣ n ∧ (n/t.1).Coprime ((t.1-t.2)*(t.1+t.2))
      · obtain ⟨t,ht,hd,hc⟩ := ht
        obtain ⟨hk,hkm,hl,hr⟩ := template_facts t ht
        simpa only [hmu] using scale_from_divisor hs hd hk hkm hc hl hr
      · exact hmany n hn128 hs hmu hpair (fun t htmem hd hc => ht ⟨t,htmem,hd,hc⟩)

end OMA.R_oeis_a081237_R1_H1_R1
