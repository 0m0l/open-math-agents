import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1
import Mathlib

/-!
# Six consecutive integers around a product of powers of two and three

For b congruent to 2 modulo 3, the three intervals beginning at M, M-1 and M-2
share M+1, M+2 and M+3. The two residual questions below exclude several
families for which one of those three integers has at least three distinct prime
divisors. For fourth powers the offset may depend on the interval.

The exponent conditions record ordinary divisibility using positive quotients.
For instance, the second exclusion after the fourth-power condition in H2
removes common odd divisors of a and b-1. The product condition removes
composite odd divisors, including squares of odd primes.
-/

namespace OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H3_R1

open Finset Filter
open scoped ArithmeticFunction.omega

/-- The ray M = 2 * 3^b after removing every b with a composite odd divisor. -/
def H1 : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ b : ℕ, 0 < b → M = 2 * 3 ^ b → b % 3 = 2 →
    (¬ ∃ v n m : ℕ, 0 < v ∧ 3 ≤ n ∧ Odd n ∧ 3 ≤ m ∧ Odd m ∧ b = v*n*m) →
    ∀ i : ℕ, i ≤ 2 → ∃ x ∈ Ico (M-i) (M-i+6), 3 ≤ ω x

/-- The remaining exponent pairs off the ray after the congruence and factorization cases. -/
def H2 : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ a b : ℕ, 2 ≤ a → 0 < b → M = 2 ^ a * 3 ^ b → b % 3 = 2 →
    ¬ (a % 12 = 2 ∨ a % 12 = 11) →
    (¬ ∃ t : ℕ, 4 ≤ t ∧ Even t ∧ M = t ^ 4) →
    (¬ ∃ u v n : ℕ, 0 < u ∧ 0 < v ∧ 3 ≤ n ∧ Odd n ∧ a = u*n+1 ∧ b = v*n) →
    (¬ ∃ u v n : ℕ, 0 < u ∧ 0 < v ∧ 3 ≤ n ∧ Odd n ∧ a = u*n ∧ b = v*n+1) →
    (¬ ∃ u v n m : ℕ, 0 < u ∧ 0 < v ∧ 3 ≤ n ∧ Odd n ∧ 3 ≤ m ∧ Odd m ∧
      a = u*n*m ∧ b = v*n*m) →
    ∀ i : ℕ, i ≤ 2 → ∃ x ∈ Ico (M-i) (M-i+6), 3 ≤ ω x

private lemma six_growth {x n : ℕ} (hx : 3≤x) (hn : 3≤n) : n*(x+1)<x^n+1 := by
  induction n, hn using Nat.le_induction with
  | base => nlinarith [sq_nonneg (x:ℤ), Nat.mul_le_mul (show 3≤x by omega) (show 3≤x by omega)]
  | succ n hn ih =>
    rw [pow_succ]
    have hp : n*(x+1)≤x^n := by omega
    have hn' : x+1≤n*(x+1) := Nat.le_mul_of_pos_left _ (by omega)
    have h := Nat.mul_le_mul hp hx
    nlinarith

private lemma six_two_valuation {x n : ℕ} (ho : Odd n) (h : 2 ∣ x+1) :
    padicValNat 2 (x^n+1) = padicValNat 2 (x+1) := by
  have hxy : (2:ℤ) ∣ (x:ℤ)-(-1) := by simpa using (show (2:ℤ) ∣ (x:ℤ)+1 by exact_mod_cast h)
  have hx : ¬(2:ℤ) ∣ (x:ℤ) := by
    intro hz
    have ht : 2∣x := by exact_mod_cast hz
    omega
  have hn : ¬(2:ℤ) ∣ (n:ℤ) := by
    intro hz
    have ht : 2∣n := by exact_mod_cast hz
    obtain ⟨j,hj⟩:=ho
    omega
  have hh:=emultiplicity_pow_sub_pow_of_prime Int.prime_two hxy hx hn
  rw [ho.neg_one_pow] at hh
  simp only [sub_neg_eq_add] at hh
  rw [← Nat.cast_inj (R:=ℕ∞),padicValNat_eq_emultiplicity (by positivity),
    padicValNat_eq_emultiplicity (by positivity),← Int.natCast_emultiplicity,← Int.natCast_emultiplicity]
  simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using hh


lemma six_new_prime {x n : ℕ} (hx : 3≤x) (hn : 3≤n) (ho : Odd n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x^n+1 ∧ ¬ p ∣ x+1 := by
  by_contra! h
  have hdiv : x^n+1 ∣ n*(x+1) := by
    apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
    intro p
    by_cases hp : p.Prime
    · by_cases hd : p ∣ x^n+1
      · have hx1 := h p hp hd
        have hpx : ¬p ∣ x := by
          intro hh
          have := Nat.dvd_sub hx1 hh
          simp at this
          exact hp.ne_one this
        rw [Nat.factorization_mul (by omega : n≠0) (by omega : x+1≠0), Finsupp.add_apply]
        simp only [Nat.factorization_def _ hp]
        by_cases ht : p=2
        · subst p
          rw [six_two_valuation ho hx1]
          omega
        · let : Fact p.Prime := ⟨hp⟩
          have hz := padicValNat.pow_add_pow (y:=1) (hp.odd_of_ne_two ht) hx1 hpx ho
          simp only [one_pow] at hz
          rw [hz]; omega
      · simp [Nat.factorization_eq_zero_of_not_dvd hd]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact (six_growth hx hn).not_ge (Nat.le_of_dvd (by positivity) hdiv)

private lemma six_omega_card (m : ℕ) : ω m = m.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]


lemma six_omega_step {x n : ℕ} (hx : 3≤x) (hn : 3≤n) (ho : Odd n) :
    ω (x+1) + 1 ≤ ω (x^n+1) := by
  obtain ⟨p,hp,hd,hnot⟩ := six_new_prime hx hn ho
  have hdiv : x+1 ∣ x^n+1 := by simpa using ho.nat_add_dvd_pow_add_pow x 1
  have hi : insert p (x+1).primeFactors ⊆ (x^n+1).primeFactors := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h
    · exact Nat.mem_primeFactors.mpr ⟨hp,hd,by positivity⟩
    · obtain ⟨hq,hq',_⟩ := Nat.mem_primeFactors.mp h
      exact Nat.mem_primeFactors.mpr ⟨hq,hq'.trans hdiv,by positivity⟩
  have hno : p ∉ (x+1).primeFactors := fun h => hnot (Nat.mem_primeFactors.mp h).2.1
  simpa [six_omega_card, Finset.card_insert_of_notMem hno] using Finset.card_le_card hi

private lemma six_add_prime {c x n : ℕ} (hc : c.Prime) (hcx : c∣x)
    (hx : 3≤x) (hn : 3≤n) (ho : Odd n) : 3≤ω (c*(x^n+1)) := by
  have hcdiv : c∣x^n := hcx.trans (dvd_pow_self x (by omega : n≠0))
  have hcop : c.Coprime (x^n+1) := hc.coprime_iff_not_dvd.mpr (by
    intro hh
    have := Nat.dvd_sub hh hcdiv
    simp at this
    exact hc.ne_one this)
  have h₁ := ArithmeticFunction.cardDistinctFactors_pos.mpr (show 1<x+1 by omega)
  have h₂ := six_omega_step hx hn ho
  rw [ArithmeticFunction.cardDistinctFactors_mul hcop, ArithmeticFunction.cardDistinctFactors_apply_prime hc]
  omega

private lemma six_seed {u v : ℕ} (hu : 0<u) (hv : 0<v) :
    3≤2^u*3^v ∧ 2∣2^u*3^v ∧ 3∣2^u*3^v := by
  have h₂ := Nat.pow_le_pow_right (by decide : 0<2) hu
  have h₃ := Nat.pow_le_pow_right (by decide : 0<3) hv
  have hE := Nat.mul_le_mul h₂ h₃
  simp at hE
  exact ⟨by omega, dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _,
    dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _⟩


lemma six_shifted_two {u v n : ℕ} (hu : 0<u) (hv : 0<v) (hn : 3≤n) (ho : Odd n) :
    3 ≤ ω (2^(u*n+1)*3^(v*n)+2) := by
  obtain ⟨hx,he,_⟩ := six_seed hu hv
  have h:=six_add_prime Nat.prime_two he hx hn ho
  convert h using 2; ring


lemma six_shifted_three {u v n : ℕ} (hu : 0<u) (hv : 0<v) (hn : 3≤n) (ho : Odd n) :
    3 ≤ ω (2^(u*n)*3^(v*n+1)+3) := by
  obtain ⟨hx,he,ht⟩ := six_seed hu hv
  have h:=six_add_prime Nat.prime_three ht hx hn ho
  convert h using 2; ring


lemma six_shifted_one {u v n m : ℕ} (hu : 0<u) (hv : 0<v)
    (hn : 3≤n) (hon : Odd n) (hm : 3 ≤ m) (hom : Odd m) :
    3 ≤ ω (2^(u*n*m)*3^(v*n*m)+1) := by
  let x:=2^u*3^v
  obtain ⟨hx,he,_⟩ := six_seed hu hv
  have hxn : 3≤x^n := le_trans hx (Nat.le_self_pow (by omega) _)
  have h₁ := six_omega_step (x:=x) hx hn hon
  have h₂ := six_omega_step hxn hm hom
  have h₀ := ArithmeticFunction.cardDistinctFactors_pos.mpr (show 1<x+1 by dsimp [x]; omega)
  have h : 3≤ω ((x^n)^m+1) := by omega
  convert h using 2; dsimp [x]; ring


lemma six_omega_list (factors : List ℕ) (hf : ∀ r∈factors, 3≤r ∧ Odd r)
    (x : ℕ) (hx : 3≤x) : ω (x+1)+factors.length ≤ ω (x^factors.prod+1) := by
  induction factors generalizing x with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hr,ho⟩:=hf r (by simp)
    have h₁:=six_omega_step hx hr ho
    have h₂:=ih (fun j hj => hf j (by simp [hj])) (x^r)
      (le_trans hx (Nat.le_self_pow (by omega) _))
    simp only [List.prod_cons,List.length_cons,pow_mul]
    omega


lemma six_single_two_ray {v n m : ℕ} (hv : 0<v) (hn : 3≤n) (hon : Odd n)
    (hm : 3 ≤ m) (hom : Odd m) : 3 ≤ ω (2*3^(v*n*m)+2) := by
  have hbase : 3≤3^v := Nat.le_self_pow (by omega) _
  have h:=six_omega_list [n,m] (by simp_all) (3^v) hbase
  have h₁:=ArithmeticFunction.cardDistinctFactors_pos.mpr (show 1<3^v+1 by omega)
  have hz : ω ((3^v)^(n*m)+1)≤ω (2*3^(v*n*m)+2) := by
    rw [six_omega_card,six_omega_card]
    apply Finset.card_le_card
    apply Nat.primeFactors_mono _ (by positivity)
    exact ⟨2,by ring⟩
  simp only [List.length_cons,List.length_nil,List.prod_cons,List.prod_nil,mul_one] at h
  omega

lemma six_all_windows {M j : ℕ} (hM : 2≤M) (hj : j≤3) (hω : 3≤ω (M+j)) :
    ∀ i : ℕ, i≤2 → ∃ n∈Ico (M-i) (M-i+6), 3≤ω n := by
  intro i hi
  exact ⟨M+j,mem_Ico.mpr ⟨by omega,by omega⟩,hω⟩

private lemma six_three_product {a b c : ℕ} (ha : 1<a) (hb : 1<b) (hc : 1<c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c) : 3≤ω (a*b*c) := by
  rw [ArithmeticFunction.cardDistinctFactors_mul (hac.mul_left hbc),
    ArithmeticFunction.cardDistinctFactors_mul hab]
  have := ArithmeticFunction.cardDistinctFactors_pos.mpr ha
  have := ArithmeticFunction.cardDistinctFactors_pos.mpr hb
  have := ArithmeticFunction.cardDistinctFactors_pos.mpr hc
  omega

private lemma six_gap_two_coprime {a b q : ℕ} (ha : ¬2∣a) (hb : b=a*q+2) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  have h2 : p∣2 := by simpa [hb] using Nat.dvd_sub hpb (dvd_mul_of_dvd_left hpa q)
  exact ha ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2 ▸ hpa)


lemma six_fourth_lower {z : ℕ} (hz : 0<z) : 3≤ω ((2*(z+1))^4-1) := by
  let a:=2*z+1
  let b:=2*z+3
  let c:=(2*(z+1))^2+1
  have ha : ¬2∣a := by dsimp [a]; omega
  have hb : ¬2∣b := by dsimp [b]; omega
  have h := six_three_product (a:=a) (b:=b) (c:=c) (by dsimp [a]; omega) (by dsimp [b]; omega)
    (by dsimp [c]; nlinarith [Nat.zero_le (z^2)])
    (six_gap_two_coprime (q:=1) ha (by dsimp [b,a]; ring))
    (six_gap_two_coprime (q:=b) ha (by dsimp [c,a,b]; ring))
    (six_gap_two_coprime (q:=a) hb (by dsimp [c,a,b]; ring))
  have he : (2*(z+1))^4=a*b*c+1 := by dsimp [a,b,c]; ring
  rwa [he,Nat.add_sub_cancel] 


lemma six_fourth_upper {z : ℕ} (hz : 0<z) : 3≤ω ((2*(z+1))^4+4) := by
  let a:=2*z*(z+1)+1
  let b:=a+4*(z+1)
  have ha : ¬2∣a := by dsimp [a]; ring_nf; omega
  have hb : ¬2∣b := by dsimp [b,a]; ring_nf; omega
  have hab : a.Coprime b := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpb
    have hprod : p∣4*(z+1) := by simpa [b] using Nat.dvd_sub hpb hpa
    have h4 : ¬p∣4 := by
      intro h
      have ht := hp.dvd_mul.mp (show p∣2*2 from h)
      have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (ht.elim id id)
      exact ha (heq ▸ hpa)
    have hz' := (hp.dvd_mul.mp hprod).resolve_left h4
    have hx : p∣2*z*(z+1) := dvd_mul_of_dvd_right hz' _
    have h1 : p∣1 := by simpa [a] using Nat.dvd_sub hpa hx
    exact hp.not_dvd_one h1
  have h4a : (4:ℕ).Coprime a := (Nat.prime_two.coprime_iff_not_dvd.mpr ha).pow_left 2
  have h4b : (4:ℕ).Coprime b := (Nat.prime_two.coprime_iff_not_dvd.mpr hb).pow_left 2
  have h:=six_three_product (by decide : 1<4) (show 1<a by
    have he : 0<2*z*(z+1) := by positivity
    dsimp [a]; omega)
    (show 1<b by dsimp [b]; omega) h4a h4b hab
  convert h using 2; dsimp [a,b]; ring

lemma six_fourth_windows {t : ℕ} (ht : 4≤t) (he : Even t) :
    ∀ i : ℕ, i≤2 → ∃ m∈Ico (t^4-i) (t^4-i+6), 3≤ω m := by
  obtain ⟨w,hw⟩:=he
  obtain ⟨z,hz⟩ : ∃ z, w=z+1 := ⟨w-1,by omega⟩
  have hzt : t=2*(z+1) := by omega
  have hzpos : 0<z := by omega
  have hpow : 4≤t^4 := ht.trans (Nat.le_self_pow (by decide) _)
  intro i hi
  by_cases h : i=2
  · exact ⟨t^4-1,mem_Ico.mpr ⟨by omega,by omega⟩,hzt ▸ six_fourth_lower hzpos⟩
  · exact ⟨t^4+4,mem_Ico.mpr ⟨by omega,by omega⟩,hzt ▸ six_fourth_upper hzpos⟩

namespace SixThirteen

private lemma period (c : ℕ) {j k m : ℕ} (hm : 2 ≤ m) (h : c ^ k % m = 1) :
    c ^ j % m = c ^ (j % k) % m := by
  have he : c ^ j = c ^ (j % k) * (c ^ k) ^ (j/k) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [he,Nat.mul_mod,Nat.pow_mod (c ^ k),h,one_pow,Nat.mod_eq_of_lt (by omega : 1 < m),
    mul_one,Nat.mod_mod]

private lemma smooth_not_dvd {p u v : ℕ} (hp : p.Prime) (h2 : ¬ p ∣ 2) (h3 : ¬ p ∣ 3) :
    ¬ p ∣ 2 ^ u * 3 ^ v := by
  intro h
  rcases hp.dvd_mul.mp h with h | h
  · exact h2 (hp.dvd_of_dvd_pow h)
  · exact h3 (hp.dvd_of_dvd_pow h)

private lemma mod_obstruction (y : ℕ) (h7 : ¬ 7 ∣ y) (h61 : ¬ 61 ∣ y)
    (h89 : 8 ∣ y ∨ 9 ∣ y)
    (h : (y+1)%7=1 ∨ (y+1)%61=1 ∨ ((y+1)%8=5 ∧ (y+1)%9≠1)) : False := by
  rcases h with h|h|⟨h8,h9⟩
  · clear h61 h89; omega
  · clear h7 h89; omega
  · rcases h89 with h|h
    · clear h7 h61 h9; omega
    · clear h7 h61 h8; omega

set_option maxHeartbeats 2500000 in
theorem smooth_add_one_ne_pow13 {u v : ℕ} (hbig : 12 < 2 ^ u * 3 ^ v) (e : ℕ) :
    2 ^ u * 3 ^ v + 1 ≠ 13 ^ e := by
  intro eq
  have h7 : ¬ 7 ∣ 2 ^ u * 3 ^ v := smooth_not_dvd (by decide) (by decide) (by decide)
  have h61 : ¬ 61 ∣ 2 ^ u * 3 ^ v := smooth_not_dvd (by decide) (by decide) (by norm_num)
  have m7 := period 13 (j:=e) (k:=6) (m:=7) (by decide) (by norm_num)
  have m61 := period 13 (j:=e) (k:=6) (m:=61) (by decide) (by norm_num)
  have m8 := period 13 (j:=e) (k:=6) (m:=8) (by decide) (by norm_num)
  have m9 := period 13 (j:=e) (k:=6) (m:=9) (by decide) (by norm_num)
  have h89 : 8 ∣ 2 ^ u * 3 ^ v ∨ 9 ∣ 2 ^ u * 3 ^ v := by
    by_cases hu : 3 ≤ u
    · left
      exact dvd_mul_of_dvd_left (show 2 ^ 3 ∣ 2 ^ u from pow_dvd_pow 2 hu) _
    by_cases hv : 2 ≤ v
    · right
      exact dvd_mul_of_dvd_right (show 3 ^ 2 ∣ 3 ^ v from pow_dvd_pow 3 hv) _
    have au : 2 ^ u ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    have av : 3 ^ v ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul au av) hbig).elim
  apply mod_obstruction _ h7 h61 h89
  rw [eq]
  clear h7 h61 h89 eq hbig
  have he : e % 6 < 6 := Nat.mod_lt _ (by decide)
  generalize hj : e % 6 = j at m7 m61 m8 m9 he
  interval_cases j
  · exact Or.inl (by simpa using m7)
  · exact Or.inr (Or.inr ⟨by norm_num at m8; exact m8, by norm_num at m9; omega⟩)
  · exact Or.inl (by norm_num at m7; exact m7)
  · exact Or.inr (Or.inl (by norm_num at m61; exact m61))
  · exact Or.inl (by norm_num at m7; exact m7)
  · exact Or.inr (Or.inr ⟨by norm_num at m8; exact m8, by norm_num at m9; omega⟩)

private lemma distinct13 {s c : ℕ} (hc : c.Prime) (hc13 : c ≠ 13) (hcs : ¬c ∣ s)
    (hs : 13 ∣ s) (hs2 : 2 ≤ s) (he : ∀ e : ℕ, s ≠ 13 ^ e) : 3 ≤ ω (c * s) := by
  have hp : ∃ p, p.Prime ∧ p ∣ s ∧ p ≠ 13 := by
    by_contra! h
    exact he _ (Nat.eq_prime_pow_of_unique_prime_dvd (by omega) fun hp hd => h _ hp hd)
  obtain ⟨p,hp,hps,hp13⟩ := hp
  have hpc : p ≠ c := by rintro rfl; exact hcs hps
  have hω : ω (c*s) = (c*s).primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
  rw [hω]
  have hn : c * s ≠ 0 := Nat.mul_ne_zero hc.ne_zero (by omega)
  have hsub : ({p,13,c} : Finset ℕ) ⊆ (c * s).primeFactors := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_right hps _,hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide,dvd_mul_of_dvd_right hs _,hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨hc,dvd_mul_right _ _,hn⟩
  have hc3 : ({p,13,c} : Finset ℕ).card = 3 := by
    simp [hp13,hpc,Ne.symm hc13]
  exact hc3 ▸ Finset.card_le_card hsub

private lemma witness {u v c : ℕ} (hc : c.Prime) (hc13 : c ≠ 13)
    (hdiv : c ∣ 2 ^ u * 3 ^ v) (hbig : 12 < 2 ^ u * 3 ^ v) (hmod : (2 ^ u * 3 ^ v) % 13 = 12) :
    3 ≤ ω (c * (2 ^ u * 3 ^ v + 1)) := by
  apply distinct13 hc hc13
  · intro hh
    have : c ∣ 1 := (Nat.dvd_add_iff_right hdiv).mpr hh
    exact hc.not_dvd_one this
  · omega
  · omega
  · exact smooth_add_one_ne_pow13 hbig

theorem class_two {a b : ℕ} (ha : a % 12 = 2) (hb : b % 3 = 2)
    (hm : 39 < 2 ^ a * 3 ^ b) : 3 ≤ ω (2 ^ a * 3 ^ b + 3) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  have hM : 2 ^ a * 3 ^ (v + 1) = 3 * (2 ^ a * 3 ^ v) := by rw [pow_succ]; ring
  rw [hM] at hm ⊢
  rw [show 3 * (2 ^ a * 3 ^ v) + 3 = 3 * (2 ^ a * 3 ^ v + 1) by ring]
  apply witness Nat.prime_three (by decide)
  · exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega : v ≠ 0)) _
  · omega
  · rw [Nat.mul_mod,period 2 (k:=12) (by decide) (by decide),ha,
        period 3 (k:=3) (by decide) (by decide),show v % 3 = 1 by omega]
    decide

theorem class_eleven {a b : ℕ} (ha : a % 12 = 11) (hb : b % 3 = 2)
    (hm : 26 < 2 ^ a * 3 ^ b) : 3 ≤ ω (2 ^ a * 3 ^ b + 2) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  have hM : 2 ^ (u + 1) * 3 ^ b = 2 * (2 ^ u * 3 ^ b) := by rw [pow_succ]; ring
  rw [hM] at hm ⊢
  rw [show 2 * (2 ^ u * 3 ^ b) + 2 = 2 * (2 ^ u * 3 ^ b + 1) by ring]
  apply witness Nat.prime_two (by decide)
  · exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : u ≠ 0)) _
  · omega
  · rw [Nat.mul_mod,period 2 (k:=12) (by decide) (by decide),show u % 12 = 10 by omega,
        period 3 (k:=3) (by decide) (by decide),hb]
    decide

theorem windows {M a b i : ℕ} (hM : M = 2 ^ a * 3 ^ b) (hsize : 39 < M)
    (ha : a % 12 = 2 ∨ a % 12 = 11) (hb : b % 3 = 2) (hi : i ≤ 2) :
    ∃ m ∈ Ico (M-i) (M-i + 6), 3 ≤ ω m := by
  subst M
  rcases ha with h|h
  · exact ⟨_,mem_Ico.mpr (by constructor <;> omega),class_two h hb hsize⟩
  · exact ⟨_,mem_Ico.mpr (by constructor <;> omega),class_eleven h hb (by omega)⟩

end SixThirteen

theorem main : H1 → H2 → OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1.H3 := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  unfold OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1.H3
  filter_upwards [h₁, h₂, eventually_ge_atTop (40 : ℕ)] with M h₁M h₂M hsize
  intro a b ha hb hM hmod
  by_cases haxis : a = 1
  · have hvalue : M = 2 * 3 ^ b := by simpa only [haxis, pow_one] using hM
    by_cases h : ∃ v n m : ℕ, 0 < v ∧ 3 ≤ n ∧ Odd n ∧ 3 ≤ m ∧ Odd m ∧ b = v*n*m
    · obtain ⟨v, n, m, hv, hn, hon, hm, hom, hbv⟩ := h
      apply six_all_windows (j := 2) (by omega) (by decide)
      simpa only [hvalue, hbv] using six_single_two_ray hv hn hon hm hom
    · exact h₁M b hb hvalue hmod h
  by_cases hclass : a % 12 = 2 ∨ a % 12 = 11
  · exact fun _ hi => SixThirteen.windows hM (by omega) hclass hmod hi
  by_cases hfour : ∃ t : ℕ, 4 ≤ t ∧ Even t ∧ M = t ^ 4
  · obtain ⟨t, ht, he, rfl⟩ := hfour
    exact six_fourth_windows ht he
  by_cases htwo : ∃ u v n : ℕ, 0 < u ∧ 0 < v ∧ 3 ≤ n ∧ Odd n ∧ a = u*n+1 ∧ b = v*n
  · obtain ⟨u, v, n, hu, hv, hn, hon, hau, hbv⟩ := htwo
    apply six_all_windows (j := 2) (by omega) (by decide)
    simpa only [hM, hau, hbv] using six_shifted_two hu hv hn hon
  by_cases hthree : ∃ u v n : ℕ, 0 < u ∧ 0 < v ∧ 3 ≤ n ∧ Odd n ∧ a = u*n ∧ b = v*n+1
  · obtain ⟨u, v, n, hu, hv, hn, hon, hau, hbv⟩ := hthree
    apply six_all_windows (j := 3) (by omega) (by decide)
    simpa only [hM, hau, hbv] using six_shifted_three hu hv hn hon
  by_cases hone : ∃ u v n m : ℕ, 0 < u ∧ 0 < v ∧ 3 ≤ n ∧ Odd n ∧ 3 ≤ m ∧ Odd m ∧
      a = u*n*m ∧ b = v*n*m
  · obtain ⟨u, v, n, m, hu, hv, hn, hon, hm, hom, hau, hbv⟩ := hone
    apply six_all_windows (j := 1) (by omega) (by decide)
    simpa only [hM, hau, hbv] using six_shifted_one hu hv hn hon hm hom
  exact h₂M a b (by omega) hb hM hmod hclass hfour htwo hthree hone

end OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H3_R1
