import OMAStatements.S_oeis_a224242
import Mathlib

/-!
# An exact first-XOR cutoff for A224242

Write k=Bq with q odd and B a power of two at least 64. If the first
XOR is square, then it is below B^3 exactly in the known family. Also,
any simultaneous solution outside the family satisfies B^3 < 8(k+1).
This isolates the remaining range using two necessary inequalities.
The reverse implication to H4 is included after main. The sufficiency
uses the exact cutoff. The infinite family calculation itself is reused
from A224242.R1.
-/

namespace OMA.R_oeis_a224242_R2
open OMA.S_oeis_a224242



private lemma xor_eq_add_of_dvd_lt {a b m : ℕ} (ha : 2 ^ m ∣ a) (hb : b < 2 ^ m) :
    a ^^^ b = a + b := by
  have h1 : a = 2 ^ m * (a / 2 ^ m) := (Nat.mul_div_cancel' ha).symm
  have h2 : a + b = 2 ^ m * (a / 2 ^ m) + b := by rw [← h1]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < m
  · have ha_bit : a.testBit i = false := by
      rw [h1, Nat.testBit_two_pow_mul]
      simp [hi]
    have hab_bit : (a + b).testBit i = b.testBit i := by
      rw [h2, Nat.testBit_two_pow_mul_add _ hb]
      simp [hi]
    rw [ha_bit, hab_bit]
    simp
  · have hmi : m ≤ i := by omega
    have hb_lt : b < 2 ^ i := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hmi)
    have hb_bit : b.testBit i = false := Nat.testBit_lt_two_pow hb_lt
    have hab_bit : (a + b).testBit i = a.testBit i := by
      rw [h2, h1, Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul]
      simp [hmi]
    rw [hb_bit, hab_bit]
    simp

private lemma xor_cancel_left_pair (A X Y : ℕ) : (A ^^^ X) ^^^ (A ^^^ Y) = X ^^^ Y := by
  rw [Nat.xor_comm A X, Nat.xor_assoc, ← Nat.xor_assoc A A Y, Nat.xor_self, Nat.zero_xor]

private lemma family_P (n : ℕ) : P (2 ^ (n + 2) * (2 ^ (n + 1) - 1)) := by
  set k := 2 ^ (n + 2) * (2 ^ (n + 1) - 1)
  have hp1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by decide)
  have hp2 : 4 ≤ 2 ^ (n + 2) := by
    calc (4 : ℕ) = 2 ^ 2 := by decide
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hk_pos : 1 ≤ k := by
    have : 1 ≤ 2 ^ (n + 1) - 1 := by omega
    exact Nat.mul_pos (by omega) this |> Nat.succ_le_of_lt
  have h2m4 : 2 ^ (2 * n + 4) = 2 ^ (n + 2) * 2 ^ (n + 2) := by
    rw [← pow_add]; congr 1; omega
  have h2m5 : 2 ^ (2 * n + 5) = 2 * 2 ^ (2 * n + 4) := by
    rw [← pow_succ']
  have hdvd_k2 : 2 ^ (2 * n + 4) ∣ k ^ 2 := by
    rw [h2m4]
    refine ⟨(2 ^ (n + 1) - 1) ^ 2, ?_⟩
    dsimp [k]; ring
  have hlt_2k1 : 2 * k + 1 < 2 ^ (2 * n + 4) := by
    dsimp [k]
    zify [hp1]
    have hpow24 : (2 : ℤ) ^ (2 * n + 4) = 2 ^ (n + 2) * 2 ^ (n + 2) := by
      rw [← pow_add]; congr 1; omega
    have hpow12 : (2 : ℤ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [← pow_succ']
    nlinarith [show (4 : ℤ) ≤ (2 : ℤ) ^ (n + 2) by exact_mod_cast hp2]
  have hadd_k1 : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
  have hxor1 : k ^ 2 ^^^ (k + 1) ^ 2 = 2 * k + 1 := by
    rw [hadd_k1, ← xor_eq_add_of_dvd_lt hdvd_k2 hlt_2k1]
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hsq1 : IsSquare (k ^ 2 ^^^ (k + 1) ^ 2) := by
    rw [hxor1]
    refine ⟨2 ^ (n + 2) - 1, ?_⟩
    dsimp [k]
    zify [hp1, show 1 ≤ 2 ^ (n + 2) by omega]
    have hpow12 : (2 : ℤ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [← pow_succ']
    nlinarith
  have hModd : Odd ((2 ^ (n + 1) - 1) ^ 2) := by
    have h2 : Even (2 ^ (n + 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    have hM : Odd (2 ^ (n + 1) - 1) := by
      obtain ⟨t, ht⟩ := h2
      refine ⟨t - 1, ?_⟩
      omega
    exact hM.pow
  obtain ⟨q, hq⟩ := hModd
  have hk2_eq : k ^ 2 = 2 ^ (2 * n + 5) * q + 2 ^ (2 * n + 4) := by
    calc k ^ 2 = 2 ^ (2 * n + 4) * (2 ^ (n + 1) - 1) ^ 2 := by
          dsimp [k]; rw [h2m4]; ring
      _ = 2 ^ (2 * n + 4) * (2 * q + 1) := by rw [hq]
      _ = 2 ^ (2 * n + 5) * q + 2 ^ (2 * n + 4) := by rw [h2m5]; ring
  have hsub_eq : (k - 1) ^ 2 = 2 ^ (2 * n + 5) * q + (2 ^ (n + 3) + 1) := by
    have hk_def : k = 2 ^ (n + 2) * (2 ^ (n + 1) - 1) := rfl
    zify [hk_pos, hp1] at hk2_eq ⊢
    have hpow3 : (2 : ℤ) ^ (n + 3) = 2 * 2 ^ (n + 2) := by rw [← pow_succ']
    have hpow2 : (2 : ℤ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [← pow_succ']
    have hpow24 : (2 : ℤ) ^ (2 * n + 4) = 2 ^ (n + 2) * 2 ^ (n + 2) := by
      rw [← pow_add]; congr 1; omega
    have hsq_sub : ((k : ℤ) - 1) ^ 2 = (k : ℤ) ^ 2 - 2 * (k : ℤ) + 1 := by ring
    rw [hsq_sub, hk2_eq]
    have hkd : (k : ℤ) = (2 : ℤ) ^ (n + 2) * ((2 : ℤ) ^ (n + 1) - 1) := by
      rw [hk_def]; push_cast [hp1]; rfl
    rw [hkd, hpow24, hpow3, hpow2]
    ring
  have hlt1 : 2 ^ (2 * n + 4) < 2 ^ (2 * n + 5) := by
    rw [h2m5]; exact lt_two_mul_self (pow_pos (by decide) _)
  have hlt2 : 2 ^ (n + 3) + 1 < 2 ^ (2 * n + 4) := by
    have : 2 ^ (n + 3) ≤ 2 ^ (2 * n + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ (2 * n + 4) = 2 * 2 ^ (2 * n + 3) := by rw [← pow_succ']
    omega
  have hlt3 : 2 ^ (n + 3) + 1 < 2 ^ (2 * n + 5) := lt_trans hlt2 hlt1
  have hxor_a : k ^ 2 = (2 ^ (2 * n + 5) * q) ^^^ 2 ^ (2 * n + 4) := by
    rw [hk2_eq]
    exact (xor_eq_add_of_dvd_lt (dvd_mul_right _ _) hlt1).symm
  have hxor_b : (k - 1) ^ 2 = (2 ^ (2 * n + 5) * q) ^^^ (2 ^ (n + 3) + 1) := by
    rw [hsub_eq]
    exact (xor_eq_add_of_dvd_lt (dvd_mul_right _ _) hlt3).symm
  have hxor2 : k ^ 2 ^^^ (k - 1) ^ 2 = 2 ^ (2 * n + 4) + (2 ^ (n + 3) + 1) := by
    rw [hxor_a, hxor_b, xor_cancel_left_pair]
    exact xor_eq_add_of_dvd_lt (dvd_refl _) hlt2
  have hsq2 : IsSquare (k ^ 2 ^^^ (k - 1) ^ 2) := by
    rw [hxor2]
    refine ⟨2 ^ (n + 2) + 1, ?_⟩
    have hpow3 : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) := by rw [← pow_succ']
    rw [h2m4, hpow3]
    ring
  exact ⟨hsq1, hsq2⟩


/-- Normal form of a root, valid on both sides of k. -/
def H1 : Prop :=
  ∀ B q x : ℕ, (∃ s : ℕ, B = 2^s) → 64 ≤ B → q % 2 = 1 →
    (x^2 % (B^2) = (2*B*q+1) % (B^2) ∨ (x^2+2*B*q) % (B^2) = 1) →
    ∃ a : ℕ, a % 2 = 1 ∧ a^2 % B = q^2 % B ∧ (x = B*a+1 ∨ x+1 = B*a)

/-- For the plus sign the cubic cutoff characterizes the old family. -/
def H2 : Prop :=
  ∀ B q x a : ℕ, (∃ s : ℕ, B = 2^s) → 64 ≤ B → q % 2 = 1 →
    a % 2 = 1 → a^2 % B = q^2 % B → (x = B*a+1 ∨ x+1 = B*a) →
    (B*q)^2 ^^^ (B*q+1)^2 = x^2 →
    (x^2 < B^3 ↔ 2*(q+1) = B)

/-- In the large-XOR branch the minus sign forces large k. -/
def H3 : Prop :=
  ∀ B q y a : ℕ, (∃ s : ℕ, B = 2^s) → 64 ≤ B → q % 2 = 1 →
    a % 2 = 1 → a^2 % B = q^2 % B → (y = B*a+1 ∨ y+1 = B*a) →
    (B*q)^2 ^^^ (B*q-1)^2 = y^2 →
    B^3 ≤ (B*q)^2 ^^^ (B*q+1)^2 → B^3 < 8*(B*q+1)

/-- It remains to produce simultaneous squares in the indicated range. -/
def H4 : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N < k ∧ P k ∧
    ∀ B q : ℕ, (∃ s : ℕ, B = 2^s) → 64 ≤ B → q % 2 = 1 → k = B*q →
      B^3 ≤ k^2 ^^^ (k+1)^2 ∧ B^3 < 8*(k+1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a224242.main := by
  intro normalize cutoff _ large
  refine ⟨family_P,?_⟩
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨k,hk,hp,hr⟩ := large (N+4096)
  refine ⟨k,⟨hp,?_⟩,by omega⟩
  intro n eq
  let B := 2^(n+2)
  let q := 2^(n+1)-1
  have b : 2*(q+1) = B := by
    have := Nat.one_le_pow (n+1) 2 (by decide)
    unfold q B
    rw [show n+2 = (n+1)+1 by omega,pow_succ]
    omega
  have odd : q % 2 = 1 := by
    unfold q
    rw [pow_succ]
    have : 0 < 2^n := by positivity
    omega
  change k = B*q at eq
  have hb : 64 ≤ B := by
    by_contra! h
    have hh := Nat.mul_le_mul (show B ≤ 64 by omega) (show q ≤ 64 by omega)
    omega
  have lt := (hr B q ⟨n+2,rfl⟩ hb odd eq).1
  rw [eq] at hp lt
  obtain ⟨x,hx⟩ := hp.1
  rw [← sq] at hx
  have hmod : x^2 % (B^2) = (2*B*q+1) % (B^2) := by
    rw [← hx, show B^2=2^(2*(n+2)) by unfold B; rw [mul_comm 2,pow_mul],Nat.xor_mod_two_pow]
    rw [show 2^(2*(n+2))=B^2 by unfold B; rw [mul_comm 2,pow_mul]]
    rw [mul_pow,Nat.mul_mod_right,Nat.zero_xor,show (B*q+1)^2=2*B*q+1+B^2*q^2 by ring,
      Nat.add_mul_mod_self_left]
  obtain ⟨a,ha,hs,hh⟩ := normalize B q x ⟨n+2,rfl⟩ hb odd (.inl hmod)
  rw [hx] at lt
  exact (not_lt.mpr lt) ((cutoff B q x a ⟨n+2,rfl⟩ hb odd ha hs hh hx).mpr b)

/-- Necessity of both inequalities for the remaining infinitude statement. -/
private theorem converse (normalize : H1) (cutoff : H2) (high : H3)
    (solution : type_of% @OMA.S_oeis_a224242.main) : H4 := by
  intro N
  obtain ⟨k,⟨hp,notfam⟩,hk⟩ := Set.infinite_iff_exists_gt.mp solution.2 N
  refine ⟨k,hk,hp,?_⟩
  rintro B q ⟨s,rfl⟩ hb odd rfl
  let B := 2^s
  change 64 ≤ B at hb
  change P (B*q) at hp
  obtain ⟨x,hx⟩ := hp.1
  obtain ⟨y,hy⟩ := hp.2
  rw [← sq] at hx hy
  have pow : B^2=2^(s*2) := (pow_mul _ _ _).symm
  have hmod : x^2 % (B^2) = (2*B*q+1) % (B^2) := by
    rw [← hx,pow,Nat.xor_mod_two_pow,← pow]
    rw [mul_pow,Nat.mul_mod_right,Nat.zero_xor,show (B*q+1)^2=2*B*q+1+B^2*q^2 by ring,
      Nat.add_mul_mod_self_left]
  have lt : 0 < B*q := Nat.mul_pos (by omega) (by omega)
  have hmod' : (y^2+2*B*q) % (B^2) = 1 := by
    have eq : (B*q-1)^2+2*B*q=1+B^2*q^2 := by
      have hh : B*q-1+1=B*q := by omega
      nlinarith only [congrArg (fun z : ℕ => z^2) hh,hh]
    have hm : 1 < B^2 := by nlinarith
    rw [Nat.add_mod,← hy,pow,Nat.xor_mod_two_pow,← pow,mul_pow,
      Nat.mul_mod_right,Nat.zero_xor,← Nat.add_mod,eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]
  obtain ⟨a,ha,hs,hh⟩ := normalize B q x ⟨s,rfl⟩ hb odd (.inl hmod)
  have out : B^3 ≤ (B*q)^2 ^^^ (B*q+1)^2 := by
    rw [hx]
    by_contra! h
    have eq := (cutoff B q x a ⟨s,rfl⟩ hb odd ha hs hh hx).mp h
    have s2 : 2 ≤ s := by
      by_contra! h'
      have := Nat.pow_le_pow_right (n:=2) (by decide) (show s ≤ 1 by omega)
      unfold B at hb
      omega
    apply notfam (s-2)
    rw [show s-2+2=s by omega]
    have hpow : B=2^(s-2+1)*2 := by rw [← pow_succ,show s-2+1+1=s by omega]
    have : q = 2^(s-2+1)-1 := by omega
    rw [this]
  obtain ⟨a',ha',hs',hh'⟩ := normalize B q y ⟨s,rfl⟩ hb odd (.inr hmod')
  exact ⟨out,high B q y a' ⟨s,rfl⟩ hb odd ha' hs' hh' hy out⟩

end OMA.R_oeis_a224242_R2
