import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R2_H2_R1
import Mathlib

/-! For u = a/2, every divisor of u lies in classes 1 and 3 modulo 8,
and the binary component contains exactly one factor of five.
On that restricted support, bound the prime factors and their total multiplicity separately. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R2_H2_R1_H2_R1

lemma bad_prime (n : ℕ) : n%3=2 → ∃ r : ℕ, r.Prime ∧ r%3=2 ∧ r∣n := by
  induction n using Nat.recOnMul with
  | zero => intro h; omega
  | one => intro h; omega
  | prime p hp => exact fun h => ⟨p,hp,h,dvd_rfl⟩
  | mul a b ha hb =>
    intro h
    by_cases hA : a%3=2
    · obtain ⟨r,hr,hm,hd⟩ := ha hA
      exact ⟨r,hr,hm,dvd_mul_of_dvd_left hd b⟩
    have hB : b%3=2 := by
      rw [Nat.mul_mod] at h
      rcases (show a%3=0 ∨ a%3=1 by omega) with h0|h1
      · simp [h0] at h
      · simpa [h1] using h
    obtain ⟨r,hr,hm,hd⟩ := hb hB
    exact ⟨r,hr,hm,dvd_mul_of_dvd_right hd a⟩

lemma witness {d : ℕ} (hd : d%8=5 ∨ d%8=7) :
    ∃ b : ℕ, b∣4^d+1 ∧ b%3=2 ∧ ¬5∣b := by
  let k := d/8
  have hm : 16^k ≡ 1 [MOD 15] := by
    simpa using (show 16 ≡ 1 [MOD 15] by decide).pow k
  change 16^k % 15 = 1 at hm
  let z := 16^k/15
  have hz : 16^k=15*z+1 := by dsimp [z]; omega
  have hpow (c : ℕ) : 4^(8*k+c) = (15*z+1)^4 * 4^c := by
    rw [←hz, pow_add, pow_mul]
    congr 1
    change ((16:ℕ)^4)^k = (16^k)^4
    rw [←pow_mul, ←pow_mul, Nat.mul_comm]
  rcases hd with h|h
  · rw [show d=8*k+5 by dsimp [k]; omega,hpow]
    refine ⟨7200*z^2+1080*z+41,⟨7200*z^2+840*z+25,by ring⟩,by omega,by omega⟩
  · rw [show d=8*k+7 by dsimp [k]; omega,hpow]
    exact ⟨28800*z^2+3600*z+113,⟨28800*z^2+4080*z+145,by ring⟩,by omega,by omega⟩

theorem sieve {u : ℕ} (hu : Odd u)
    (onlyFive : ∀ r : ℕ, r.Prime → r%3=2 → r ∣ 4^u+1 → r=5)
    {d : ℕ} (hd : d∣u) : d%8=1 ∨ d%8=3 := by
  obtain ⟨k,rfl⟩ := hd
  obtain ⟨hdo,hko⟩ := Nat.odd_mul.mp hu
  by_contra h
  have cases : d%8=5 ∨ d%8=7 := by obtain ⟨j,hj⟩ := hdo; omega
  obtain ⟨b,hb,hm,h5⟩ := witness cases
  obtain ⟨r,hr,hmr,hdv⟩ := bad_prime b hm
  have inc : 4^d+1 ∣ 4^(d*k)+1 := by
    rw [pow_mul]
    simpa only [one_pow] using hko.nat_add_dvd_pow_add_pow (4^d) 1
  exact h5 (onlyFive r hr hmr (hdv.trans (hb.trans inc)) ▸ hdv)



theorem exactFive {u : ℕ} (hu : Odd u)
    (h : ∀ r : ℕ, r.Prime → r % 3 = 2 → r ∣ 4^u+1 → r=5) :
    padicValNat 5 (4^u+1) = 1 := by
  have hn : ¬ 5 ∣ u := by
    intro hd
    have ht := sieve hu h hd
    norm_num at ht
  have hodd := Nat.odd_iff.mp hu
  have cycle : 4^u ≡ 4^(u%10) [MOD 25] := by
    conv_lhs => rw [← Nat.div_add_mod u 10, pow_add, pow_mul]
    simpa using ((show 4^10 ≡ 1 [MOD 25] by decide).pow (u/10)).mul_right (4^(u%10))
  change 4^u % 25 = 4^(u%10) % 25 at cycle
  have cases : u%10=1 ∨ u%10=3 ∨ u%10=7 ∨ u%10=9 := by omega
  have hh : 5 ∣ 4^u+1 ∧ ¬ 25 ∣ 4^u+1 := by
    rcases cases with hc|hc|hc|hc <;> rw [hc] at cycle <;> norm_num at cycle <;> omega
  have positive : 4^u+1 ≠ 0 := by positivity
  have lo := (padicValNat_dvd_iff_le_of_ne_one (p:=5) (n:=1) (by decide) positive).mp hh.1
  have hi := mt (padicValNat_dvd_iff_le_of_ne_one (p:=5) (n:=2) (by decide) positive).mpr hh.2
  omega


def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let t := e.factorization 2
    let seed := fun p : ℕ => p.Prime ∧ p ≠ 2 ∧ p ∣ 1 + 5 ^ e
    let P := (n.primeFactors.erase 2).erase 5
    let ordinary := fun p : ℕ => p ∈ P ∧ p % 3 = 1
    let weight := fun p : ℕ => padicValNat 2 (p+1) + padicValNat 5 (p+1)
    let child := fun p : ℕ => ∃ q ∈ P, q % 3 = 2 ∧ q ∣ p+1
    Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    29 ≤ t → t ∉ ({32,33,34,35,36,39,40,41,44,45,47,50,53,54,58,59,60,63,65,72,73,77,81,82,89,99,101,111,112,120} : Finset ℕ) →
    (∀ p, seed p → p % 3 = 1) →
    (∃ p : ℕ, seed p ∧ p ∣ 5 ^ (2 ^ t) + 1 ∧ (p % 5 = 2 ∨ p % 5 = 3) ∧
      ¬ IsSquare (5 : ZMod p) ∧ orderOf (5 : ZMod p) = 2 ^ (t+1) ∧
      2 ^ (t+1) ∣ p-1 ∧ ¬ 2 ^ (t+2) ∣ p-1 ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q % 3 = 1)) →
    (∃ s q, ordinary s ∧ Even (weight s) ∧ q ∈ P ∧ q % 3 = 2 ∧ q ∣ s+1 ∧
      (∀ r ∈ P, r % 3 = 2 → r = q) ∧
      (∀ p, ordinary p → p ≠ s → Odd (weight p) ∧ ¬ child p)) →
    a % 4 = 2 → padicValNat 5 (2^a+1) = 1 → (∀ d : ℕ, d ∣ a/2 → d%8=1 ∨ d%8=3) → ∀ p ∈ (a/2).primeFactorsList, p ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let t := e.factorization 2
    let seed := fun p : ℕ => p.Prime ∧ p ≠ 2 ∧ p ∣ 1 + 5 ^ e
    let P := (n.primeFactors.erase 2).erase 5
    let ordinary := fun p : ℕ => p ∈ P ∧ p % 3 = 1
    let weight := fun p : ℕ => padicValNat 2 (p+1) + padicValNat 5 (p+1)
    let child := fun p : ℕ => ∃ q ∈ P, q % 3 = 2 ∧ q ∣ p+1
    Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    29 ≤ t → t ∉ ({32,33,34,35,36,39,40,41,44,45,47,50,53,54,58,59,60,63,65,72,73,77,81,82,89,99,101,111,112,120} : Finset ℕ) →
    (∀ p, seed p → p % 3 = 1) →
    (∃ p : ℕ, seed p ∧ p ∣ 5 ^ (2 ^ t) + 1 ∧ (p % 5 = 2 ∨ p % 5 = 3) ∧
      ¬ IsSquare (5 : ZMod p) ∧ orderOf (5 : ZMod p) = 2 ^ (t+1) ∧
      2 ^ (t+1) ∣ p-1 ∧ ¬ 2 ^ (t+2) ∣ p-1 ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q % 3 = 1)) →
    (∃ s q, ordinary s ∧ Even (weight s) ∧ q ∈ P ∧ q % 3 = 2 ∧ q ∣ s+1 ∧
      (∀ r ∈ P, r % 3 = 2 → r = q) ∧
      (∀ p, ordinary p → p ≠ s → Odd (weight p) ∧ ¬ child p)) →
    a % 4 = 2 → padicValNat 5 (2^a+1) = 1 → (∀ d : ℕ, d ∣ a/2 → d%8=1 ∨ d%8=3) → (a/2).primeFactorsList.length ≤ A

private lemma list_bound (l : List ℕ) (M : ℕ) (h : ∀ p ∈ l, p ≤ M) :
    l.prod ≤ M^l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simpa [pow_succ, Nat.mul_comm] using
      Nat.mul_le_mul (h p (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R2_H2_R1.H2 := by
  rintro ⟨M, hm⟩ ⟨K, hk⟩
  refine ⟨2 * (M+1)^K, ?_⟩
  intro n
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).erase 5
  dsimp only
  intro hn hs ht hsurv hseed hw hex ham _
  change a % 4 = 2 at ham
  change a ≤ _
  have HEX := hex
  obtain ⟨s,q,hsord,_,hq,hq3,hqd,unique,_⟩ := hex
  have hPeq : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) = P := by
    ext r
    simp [P, and_comm]
  obtain ⟨hP,h5P,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn hs
  rw [hPeq] at hP h5P E
  obtain ⟨_,binary,_,separate,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 _) E
  let u := a/2
  have ha : a=2*u := by dsimp [u]; omega
  have hu : Odd u := by rw [Nat.odd_iff]; dsimp [u]; omega
  have poweq : 2^a = 4^u := by rw [ha,pow_mul]; rfl
  have onlyFive (r : ℕ) (hr : r.Prime) (hr3 : r%3=2) (hrd : r ∣ 4^u+1) : r=5 := by
    rw [←poweq] at hrd
    by_contra hr5
    have htwo := dvd_pow_self 2 (by omega : a ≠ 0)
    have hr2 : r ≠ 2 := by rintro rfl; omega
    have rP := binary r hr hr2 (by simpa using hr5) hrd
    have eq := unique r rP hr3
    subst r
    exact separate q hr hr2 (by simpa using hr5) hrd s hsord.1 hqd
  have val : padicValNat 5 (2^a+1)=1 := by
    rw [poweq]
    exact exactFive hu onlyFive
  have dv (d : ℕ) (hd : d ∣ u) : d%8=1 ∨ d%8=3 := sieve hu onlyFive hd
  have prod := list_bound u.primeFactorsList M (hm n hn hs ht hsurv hseed hw HEX ham val dv)
  have len := hk n hn hs ht hsurv hseed hw HEX ham val dv
  rw [Nat.prod_primeFactorsList (by dsimp [u]; omega)] at prod
  have h1 : M^u.primeFactorsList.length ≤ (M+1)^u.primeFactorsList.length :=
    Nat.pow_le_pow_left (by omega) _
  have h2 : (M+1)^u.primeFactorsList.length ≤ (M+1)^K :=
    Nat.pow_le_pow_right (by omega) len
  have bound := prod.trans (h1.trans h2)
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R2_H2_R1_H2_R1
