import OMAReductions.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1_H1_R1

import Mathlib

/-! Exact factor interfaces for the finite checks and positivity cells in the public pair certificate by @ynishi2014 (commit 13451b63bb9d0919553a8942f99fdd8309557cb2). -/

namespace OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

private theorem split (n : ℤ) : (n+1)*(n^6-n^5+n^4-n^3+n^2-n+1)=n^7+1 := by
  ring

private theorem coprime_factor {u a b : ℤ} (h : IsCoprime u (a*b)) : IsCoprime u b := by
  obtain ⟨x,y,hxy⟩ := h
  exact ⟨x,y*a,by linear_combination hxy⟩

/-- Reconstruct the original divisibility from the unramified fractional chart. -/
private theorem unramified_original {n m g u v : ℤ} (hN : n+1=g*u) (hM : m+1=g*v)
    (hC : IsCoprime u (g*(n^6-n^5+n^4-n^3+n^2-n+1))) (hU : u∣(m^6-m^5+m^4-m^3+m^2-m+1)) (hF : (n^6-n^5+n^4-n^3+n^2-n+1)∣v*(m^6-m^5+m^4-m^3+m^2-m+1)) :
    n^7+1∣m^7+1 := by
  have hUv := dvd_mul_of_dvd_right hU v
  obtain ⟨r,hr⟩ := (coprime_factor hC).mul_dvd hUv hF
  refine ⟨r,?_⟩
  linear_combination -split m+r*split n+(m^6-m^5+m^4-m^3+m^2-m+1)*hM-(n^6-n^5+n^4-n^3+n^2-n+1)*r*hN+g*hr

/-- A divisor of the cyclotomic value that divides a projective witness
also divides the corresponding raw seventh-root difference. -/
private theorem witness_root {n m g u v d : ℤ} {i : Fin 7}
    (hN : n+1=g*u) (hM : m+1=g*v) (hF : d∣(n^6-n^5+n^4-n^3+n^2-n+1)) (hi : d∣(![v,v-u,v+(n-1)*u,(n^2-n+1)*u-v,(n^3-n^2+n-1)*u+v,n^2*v-(n-1)*u,n*v-u] : Fin 7 → ℤ) i) :
    d∣m-(-(-n)^(Fin.val i)) := by
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hF
  have hSeven : n^7+1=d*((n+1)*b) := by
    linear_combination -split n+(n+1)*hb
  have hCo : IsCoprime d n := ⟨(n+1)*b,-n^6,by linear_combination -hSeven⟩
  fin_cases i
  · change v=d*a at ha
    change d∣m- -(-n)^0
    exact ⟨g*a,by linear_combination g*ha+hM⟩
  · change v-u=d*a at ha
    change d∣m- -(-n)^1
    exact ⟨g*a,by linear_combination g*ha+hM-hN⟩
  · change v+(n-1)*u=d*a at ha
    change d∣m- -(-n)^2
    exact ⟨g*a,by linear_combination g*ha+hM+(n-1)*hN⟩
  · change (n^2-n+1)*u-v=d*a at ha
    change d∣m- -(-n)^3
    exact ⟨-g*a,by linear_combination -g*ha+hM-(n^2-n+1)*hN⟩
  · change (n^3-n^2+n-1)*u+v=d*a at ha
    change d∣m- -(-n)^4
    exact ⟨g*a,by linear_combination g*ha+hM+(n^3-n^2+n-1)*hN⟩
  · apply (hCo.pow_right (n:=2)).dvd_of_dvd_mul_left
    change n^2*v-(n-1)*u=d*a at ha
    change d∣n^2*(m- -(-n)^5)
    exact ⟨g*a-(n+1)*b,by linear_combination g*ha+n^2*hM-(n-1)*hN-hSeven⟩
  · apply hCo.dvd_of_dvd_mul_left
    change n*v-u=d*a at ha
    change d∣n*(m- -(-n)^6)
    exact ⟨g*a+(n+1)*b,by linear_combination g*ha+n*hM-hN+hSeven⟩

theorem interior {n m g u v : ℤ} (hg : 0<g) (hN : n+1=g*u) (hM : m+1=g*v)
    (hLo : u<v) (hHi : v<(n^2-n+1)*u) : n < m ∧ m<n^3 := by
  have hl := mul_lt_mul_of_pos_left hLo hg
  have hh := mul_lt_mul_of_pos_left hHi hg
  have hPoly : g*((n^2-n+1)*u)=n^3+1 := by
    linear_combination -(n^2-n+1)*hN
  constructor
  · nlinarith only [hN,hM,hl]
  · nlinarith only [hM,hh,hPoly]

private theorem phi_shift (n : ℤ) :
    (n^6-n^5+n^4-n^3+n^2-n+1) = 7+(n+1)*(n^5-2*n^4+3*n^3-4*n^2+5*n-6) := by ring

private theorem no_seven_shift {n : ℕ} (h7 : ¬ (7:ℤ)∣(n^6-n^5+n^4-n^3+n^2-n+1)) : n%7 ≠ 6 := by
  intro h
  have hd : 7∣n+1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  obtain ⟨k,hk⟩ : (7:ℤ)∣(n:ℤ)+1 := by exact_mod_cast hd
  apply h7
  rw [phi_shift, hk]
  exact ⟨1+k*((n:ℤ)^5-2*(n:ℤ)^4+3*(n:ℤ)^3-4*(n:ℤ)^2+5*(n:ℤ)-6), by ring⟩

private theorem coprime_base {n A B : ℕ} (h : (n^6-n^5+n^4-n^3+n^2-n+1)=(A:ℤ)*B)
    (h7 : ¬ (7:ℤ)∣(n^6-n^5+n^4-n^3+n^2-n+1)) : (n+1).Coprime (A*B) := by
  by_contra hc
  obtain ⟨p,prime,hl,hf⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hLin : (p:ℤ)∣(n:ℤ)+1 := by exact_mod_cast hl
  have hPhi : (p:ℤ)∣(n^6-n^5+n^4-n^3+n^2-n+1) := by rw [h]; exact_mod_cast hf
  let z : ℤ := n
  have hSeven : (p:ℤ)∣7 := by
    rw [show (7:ℤ)=(z^6-z^5+z^4-z^3+z^2-z+1)-(z+1)*(z^5-2*z^4+3*z^3-4*z^2+5*z-6) by
      linarith only [phi_shift z]]
    exact dvd_sub hPhi (dvd_mul_of_dvd_left hLin _)
  have peq := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 7)).mp (by exact_mod_cast hSeven)
  rw [peq] at hPhi
  exact h7 hPhi

/-- Finite prefix with the shifted denominator eligibility and full factor assignment. -/
def H1 : Prop :=
  ∀ n m A B u : ℕ, 28 ≤ n → n < 5000 → n % 7 ≠ 6 →
    29 ≤ u → u ∣ n+1 → n < 3*u^2 →
    (∀ p : ℕ, p.Prime → p ∣ u → p%14=1) →
    n^5*(n-1)+n^3*(n-1)+n*(n-1)+1=A*B → A.Coprime B →
    (A:ℤ) ∣ (m:ℤ)-(n:ℤ)^5 → (B:ℤ) ∣ (m:ℤ)+(n:ℤ)^6 →
    4*n^2<3*m → m<n^3 → n^7+1∣m^7+1 → False

/-- Lower positivity cells with the exact root blocks and linear divisibility. -/
def H2 : Prop :=
  ∀ n m A B : ℕ, 5000 ≤ n → n < m → 2*m<n^3 →
    n+1∣m^7+1 → (n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-n+1=(A:ℤ)*B → A.Coprime B → (n+1).Coprime (A*B) →
    (A:ℤ) ∣ (m:ℤ)-(n:ℤ)^5 → (B:ℤ) ∣ (m:ℤ)+(n:ℤ)^6 → False

/-- Middle positivity cells with the exact root blocks and linear divisibility. -/
def H3 : Prop :=
  ∀ n m A B : ℕ, 5000 ≤ n → n < m → n^3≤2*m → 4*m<3*n^3 →
    n+1∣m^7+1 → (n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-n+1=(A:ℤ)*B → A.Coprime B → (n+1).Coprime (A*B) →
    (A:ℤ) ∣ (m:ℤ)-(n:ℤ)^5 → (B:ℤ) ∣ (m:ℤ)+(n:ℤ)^6 → False

/-- Upper positivity cells with the exact root blocks and linear divisibility. -/
def H4 : Prop :=
  ∀ n m A B : ℕ, 5000 ≤ n → n < m → 3*n^3≤4*m → m<n^3 →
    n+1∣m^7+1 → (n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-n+1=(A:ℤ)*B → A.Coprime B → (n+1).Coprime (A*B) →
    (A:ℤ) ∣ (m:ℤ)-(n:ℤ)^5 → (B:ℤ) ∣ (m:ℤ)+(n:ℤ)^6 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro finite low mid high
  unfold OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2
  intro n m g u v c q hp hHeight _ hMax _
  rcases hp with ⟨hChart,_,_,_,_,_,ha,hb,hProd,hC,_,_,_,_⟩
  rcases hChart with ⟨hn,hg,hN,hM,hU29,hLo,hHi,_,_,hUF,h7,hUprime,hU,hF,_,hW,_,_,_,_,_,_⟩
  obtain ⟨hm,hmb⟩ := interior hg hN hM hLo hHi
  have hO := unramified_original hN hM hUF hU hF
  let U := u.toNat
  have hUcast : (U:ℤ) = u := Int.toNat_of_nonneg (by omega)
  let N := n.toNat
  let M := m.toNat
  let a := (q 5).toNat
  let b := (q 6).toNat
  have hNcast : (N:ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hMcast : (M:ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hac : (a:ℤ) = q 5 := Int.toNat_of_nonneg (by omega)
  have hbc : (b:ℤ) = q 6 := Int.toNat_of_nonneg (by omega)
  have hmN : N < M := by exact_mod_cast (show (N:ℤ) < (M:ℤ) by omega)
  have hmbN : M < N^3 := by exact_mod_cast (show (M:ℤ) < (N:ℤ)^3 by rwa [hNcast,hMcast])
  have hON : N^7+1 ∣ M^7+1 := by
    exact_mod_cast (show (N:ℤ)^7+1 ∣ (M:ℤ)^7+1 by rwa [hNcast,hMcast])
  change q 5*q 6 = (n^6-n^5+n^4-n^3+n^2-n+1) at hProd
  have hf : ((N:ℤ)^6-(N:ℤ)^5+(N:ℤ)^4-(N:ℤ)^3+(N:ℤ)^2-(N:ℤ)+1) = (a:ℤ)*b := by rw [hac,hbc,hProd,hNcast]
  have h7z : ¬ (7:ℤ) ∣ (n^6-n^5+n^4-n^3+n^2-n+1) := by
    intro hz
    change IsCoprime (7:ℤ) (g*(n^6-n^5+n^4-n^3+n^2-n+1)) at h7
    obtain ⟨x,y,hxy⟩ := h7
    have hOne : (7:ℤ) ∣ 1 := hxy ▸ dvd_add (dvd_mul_left 7 x)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hz g) y)
    norm_num at hOne
  have h7N : ¬ (7:ℤ) ∣ ((N:ℤ)^6-(N:ℤ)^5+(N:ℤ)^4-(N:ℤ)^3+(N:ℤ)^2-(N:ℤ)+1) := by rwa [hNcast]
  have hCoprime : a.Coprime b := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast, hac, hbc]
    exact Int.isCoprime_iff_gcd_eq_one.mp hC
  have hFa : q 5 ∣ (n^6-n^5+n^4-n^3+n^2-n+1) := hProd ▸ dvd_mul_right _ _
  have hFb : q 6 ∣ (n^6-n^5+n^4-n^3+n^2-n+1) := hProd ▸ dvd_mul_left _ _
  have hl := witness_root hN hM hFa (hW (5:Fin 7))
  have hr := witness_root hN hM hFb (hW (6:Fin 7))
  have hRoot5 : (-(-n)^(Fin.val (5:Fin 7))) = n^5 := by
    change -(-n)^5 = n^5
    ring
  have hRoot6 : (-(-n)^(Fin.val (6:Fin 7))) = -n^6 := by
    change -(-n)^6 = -n^6
    ring
  rw [hRoot5] at hl
  rw [hRoot6, sub_neg_eq_add] at hr
  have ht5 : (a:ℤ)∣(M:ℤ)-(N:ℤ)^5 := by rw [hac,hMcast,hNcast]; exact hl
  have ht6 : (b:ℤ)∣(M:ℤ)+(N:ℤ)^6 := by rw [hbc,hMcast,hNcast]; exact hr
  by_cases hs : N < 5000
  · have h28 : 28 ≤ N := by exact_mod_cast (show (28:ℤ) ≤ (N:ℤ) by omega)
    have hfN : N^5*(N-1)+N^3*(N-1)+N*(N-1)+1=a*b := by
      have heq : ((N-1:ℕ):ℤ)=(N:ℤ)-1 := Nat.cast_sub (by omega)
      exact_mod_cast (show ((N^5*(N-1)+N^3*(N-1)+N*(N-1)+1:ℕ):ℤ)=(a:ℤ)*b by
        push_cast
        rw [heq]
        linear_combination hf)
    have hUD : U ∣ N+1 := by
      have hz : (U:ℤ)∣(N:ℤ)+1 := ⟨g,by rw [hUcast,hNcast]; linear_combination hN⟩
      exact_mod_cast hz
    have h29 : 29 ≤ U := by exact_mod_cast (show (29:ℤ) ≤ (U:ℤ) by omega)
    have hHU : N < 3*U^2 := by exact_mod_cast (show (N:ℤ) < 3*(U:ℤ)^2 by rwa [hNcast,hUcast])
    have hPrime (p : ℕ) (hp : p.Prime) (hD : p ∣ U) : p%14=1 := by
      apply hUprime p hp
      rw [←hUcast]
      exact_mod_cast hD
    have hb : 4*N^2<3*M := by exact_mod_cast (show 4*(N:ℤ)^2<3*(M:ℤ) by rwa [hNcast,hMcast])
    exact finite N M a b U h28 hs (no_seven_shift h7N) h29 hUD hHU hPrime
      hfN hCoprime ht5 ht6 hb hmbN hON
  have hLinear : N+1∣M^7+1 := by
    have hz : (N:ℤ)+1∣(N:ℤ)^7+1 := ⟨((N:ℤ)^6-(N:ℤ)^5+(N:ℤ)^4-(N:ℤ)^3+(N:ℤ)^2-(N:ℤ)+1),(split N).symm⟩
    exact (show N+1∣N^7+1 by exact_mod_cast hz).trans hON
  have hDisjoint := coprime_base hf h7N
  by_cases hLow : 2*M<N^3
  · exact low N M a b (by omega) hmN hLow hLinear hf hCoprime hDisjoint ht5 ht6
  by_cases hMid : 4*M<3*N^3
  · exact mid N M a b (by omega) hmN (by omega) hMid hLinear hf hCoprime hDisjoint ht5 ht6
  exact high N M a b (by omega) hmN (by omega) hmbN hLinear hf hCoprime hDisjoint ht5 ht6

end OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
