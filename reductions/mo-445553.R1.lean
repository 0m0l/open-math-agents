import OMAStatements.S_mo_445553

/-!
For a base-two Wieferich prime p > 99463 use the triple
(1, 2^n-1, 2^n) with n = 1092*(p-1).
The square of 99463 = 7*13*1093 divides 2^1092-1.
This fixed saving pays for all exponent weights, including those
at p and 2. Infinitude of the primes required in H2 is open.
-/
namespace OMA.R_mo_445553_R1
open OMA.S_mo_445553

private theorem fixed (h : (∀ p e : ℕ, p.Prime → 0 < e → F (p^e) = e*p) ∧
  (∀ a b : ℕ, 0 < a → 0 < b → F (a*b) ≤ F a * F b) ∧
  (∀ m : ℕ, 0 < m → F m ≤ m)) : F (99463^2) ≤ 8*99463 := by
  rw [show (99463:ℕ)^2 = 7^2 * (13^2 * 1093^2) by decide]
  apply (h.2.1 _ _ (by decide) (by decide)).trans
  apply le_trans (Nat.mul_le_mul_left _ (h.2.1 (13^2) (1093^2) (by decide) (by decide)))
  rw [h.1 7 2 (by norm_num) (by decide),h.1 13 2 (by norm_num) (by decide),
    h.1 1093 2 (by norm_num) (by decide)]

private theorem divides (p : ℕ) (hp : p.Prime) (big : 99463 < p)
    (w : 2^(p-1) ≡ 1 [MOD p^2]) :
    99463^2 * p^2 ∣ 2^(1092*(p-1))-1 := by
  have cop : p.Coprime 99463 := hp.coprime_iff_not_dvd.mpr fun h =>
    big.not_ge (Nat.le_of_dvd (by decide) h)
  apply (cop.symm.pow_left 2 |>.pow_right 2).mul_dvd_of_dvd_of_dvd
  · have a : 2^1092 ≡ 1 [MOD 99463^2] := by decide +kernel
    have b := a.pow (p-1)
    rw [one_pow,← pow_mul] at b
    exact (Nat.modEq_iff_dvd' (by exact Nat.one_le_pow _ _ (by decide) : 1 ≤ (2:ℕ)^(1092*(p-1)))).mp b.symm
  · have b := w.pow 1092
    rw [one_pow,← pow_mul,mul_comm (p-1)] at b
    exact (Nat.modEq_iff_dvd' (by exact Nat.one_le_pow _ _ (by decide) : 1 ≤ (2:ℕ)^(1092*(p-1)))).mp b.symm

private theorem build (h : (∀ p e : ℕ, p.Prime → 0 < e → F (p^e) = e*p) ∧
  (∀ a b : ℕ, 0 < a → 0 < b → F (a*b) ≤ F a * F b) ∧
  (∀ m : ℕ, 0 < m → F m ≤ m)) (p : ℕ) (hp : p.Prime) (big : 99463 < p)
    (w : 2^(p-1) ≡ 1 [MOD p^2]) :
    let n := 1092*(p-1)
    F ((2^n-1) * 2^n) < 2^n := by
  intro n
  have np : 0 < n := by unfold n;omega
  have l : n < 2^n := Nat.lt_two_pow_self
  have bp : 0 < 2^n-1 := by omega
  obtain ⟨r,er⟩ := divides p hp big w
  change 2^n-1 = 99463^2 * p^2 * r at er
  have rp : 0 < r := by
    by_contra! no
    rw [show r=0 by omega,mul_zero] at er
    omega
  have small : F (2^n-1) ≤ 8*99463*(2*p)*r := by
    rw [er]
    apply (h.2.1 _ _ (by positivity) rp).trans
    apply Nat.mul_le_mul _ (h.2.2 _ rp)
    apply (h.2.1 _ _ (by decide) (by positivity)).trans
    exact Nat.mul_le_mul (fixed h) (h.1 p 2 hp (by decide)).le
  apply lt_of_le_of_lt (h.2.1 _ _ bp (by positivity))
  apply lt_of_le_of_lt (Nat.mul_le_mul small (h.1 2 n Nat.prime_two np).le)
  have nn : n ≤ 1092*p := by unfold n;omega
  have bound : 8*99463*(2*p)*r*(n*2) ≤ 99463^2*p^2*r := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 nn))
    ring_nf
    exact Nat.mul_le_mul_left _ (by decide)
  omega

def H1 : Prop :=
  (∀ p e : ℕ, p.Prime → 0 < e → F (p^e) = e*p) ∧
  (∀ a b : ℕ, 0 < a → 0 < b → F (a*b) ≤ F a * F b) ∧
  (∀ m : ℕ, 0 < m → F m ≤ m)

def H2 : Prop :=
  {p : ℕ | p.Prime ∧ 2^(p-1) ≡ 1 [MOD p^2]}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_mo_445553.main := by
  intro h hw
  intro fin
  obtain ⟨B,hB⟩ := (fin.image Prod.snd).bddAbove
  obtain ⟨p,⟨hp,w⟩,high⟩ := hw.exists_gt (B+99463)
  let n := 1092*(p-1)
  have l : n < 2^n := Nat.lt_two_pow_self
  have b : B < n := by unfold n;omega
  have le : 2^n-1 ≤ B := by
    apply hB
    refine ⟨(1,2^n-1),?_,rfl⟩
    refine ⟨Nat.zero_lt_one,by dsimp;omega,Nat.coprime_one_left _,?_⟩
    change F (1*(2^n-1)*(1+(2^n-1))) < 1+(2^n-1)
    rw [one_mul,show 1+(2^n-1) = 2^n by omega]
    exact build h p hp (by omega) w
  omega

end OMA.R_mo_445553_R1
