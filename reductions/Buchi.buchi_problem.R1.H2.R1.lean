import OMAReductions.R_Buchi_buchi_problem_R1
import Mathlib

/-
Büchi runs of arbitrary length. For a prime p at most the length, translating
the squares modulo p into themselves forces zero translation (use modulo 4
when p = 2). Taking every p-th index starting with a multiple of p divides
both the base and root by p. Iteration gives k² dividing the shift for
*every* k up to the length, with no coprimality restriction.

The second ingredient is the gap bound on the first root. It reduces the
search to an interval of width at most x² / (M-1)² in a single congruence
class modulo lcm(1,...,M)².
-/

namespace OMA.R_Buchi_buchi_problem_R1_H2_R1

private lemma square_translate {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (a : ZMod p) (h : ∀ y : ZMod p, IsSquare (y^2+a)) : a = 0 := by
  by_contra ha
  have hall (m : ℕ) : IsSquare ((m:ZMod p)*a) := by
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨y,hy⟩ := ih
      rw [Nat.cast_succ,add_mul,one_mul,hy,← pow_two]
      exact h y
  obtain ⟨b,hb⟩ := FiniteField.exists_nonsquare
    (F := ZMod p) (by rw [ringChar.eq (ZMod p) p]; exact hp)
  apply hb
  simpa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ha] using hall (b/a).val

private lemma prime_dvd {p : ℕ} (hp : p.Prime) (x a : ℤ)
    (h : ∀ i : ℕ, i < p → IsSquare ((x+i)^2+a)) : (p:ℤ) ∣ a := by
  by_cases hp2 : p = 2
  · subst p
    have h4 : ∀ X A : ZMod 4, IsSquare (X^2+A) → IsSquare ((X+1)^2+A) → A = 0 := by decide
    have hu := (h 0 (by decide)).map (Int.castRingHom (ZMod 4))
    have hv := (h 1 (by decide)).map (Int.castRingHom (ZMod 4))
    have hd : (4:ℤ) ∣ a := by
      change ((4:ℕ):ℤ) ∣ a
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact h4 x a (by simpa using hu) (by simpa using hv)
    exact dvd_trans (by norm_num : (2:ℤ) ∣ 4) hd
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply square_translate hp2
  intro y
  have hm := (h (y-x : ZMod p).val (ZMod.val_lt _)).map (Int.castRingHom (ZMod p))
  simpa [ZMod.natCast_zmod_val] using hm

private lemma descend {p : ℕ} (hp : p.Prime) {a b x : ℤ} (h : a = (p:ℤ)^2*b)
    (hs : IsSquare (((p:ℤ)*x)^2+a)) : IsSquare (x^2+b) := by
  obtain ⟨y,hy⟩ := hs
  have he : y^2 = (p:ℤ)^2*(x^2+b) := by rw [pow_two y,← hy,h]; ring
  have hd : (p:ℤ) ∣ y^2 := by rw [he]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  obtain ⟨z,rfl⟩ := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd
  rw [mul_pow] at he
  exact ⟨z,by rw [← pow_two]; exact (mul_left_cancel₀ (pow_ne_zero 2
    (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)) he).symm⟩

theorem shift_divisibility :
    ∀ k : ℕ, 0 < k → ∀ x a : ℤ, (∀ i : ℕ, i < k → IsSquare ((x+i)^2+a)) →
      (k:ℤ)^2 ∣ a := by
  apply induction_on_primes
  · simp
  · simp
  intro p k hp ih hpk x a hall
  have hk : 0 < k := Nat.pos_of_mul_pos_left hpk
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hpa := prime_dvd hp x a (fun i hi => hall i (hi.trans_le (Nat.le_mul_of_pos_right _ hk)))
  let j := (-x % (p:ℤ)).toNat
  have hj : (j:ℤ) = -x % (p:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  have hjp : j < p := by have := Int.emod_lt_of_pos (-x) hp'; omega
  have hd : (p:ℤ) ∣ x+j := by
    rw [hj,Int.emod_def]
    exact ⟨-(-x / (p:ℤ)),by ring⟩
  obtain ⟨t,ht⟩ := hd
  obtain ⟨y,hy⟩ := hall j (hjp.trans_le (Nat.le_mul_of_pos_right _ hk))
  rw [ht, ← pow_two] at hy
  have hpy : (p:ℤ) ∣ y^2 := by
    rw [← hy]
    exact dvd_add (dvd_pow (dvd_mul_right _ _) (by decide)) hpa
  obtain ⟨r,rfl⟩ := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpy
  have ha : a = (p:ℤ)^2*(r^2-t^2) := by nlinarith only [hy]
  have hsmall : (k:ℤ)^2 ∣ r^2-t^2 := by
    apply ih hk t
    intro i hi
    have hlt : j+p*i < p*k := by
      have hm := Nat.mul_le_mul_left p (show i+1 ≤ k by omega)
      rw [mul_add,mul_one] at hm
      omega
    have hs := hall (j+p*i) hlt
    rw [Nat.cast_add,Nat.cast_mul,← add_assoc,ht,← mul_add] at hs
    exact descend hp ha hs
  rw [ha,Nat.cast_mul,mul_pow]
  exact mul_dvd_mul_left _ hsmall

/-- The decreasing integer gaps bound the first root. -/
def H1 : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∀ x a : ℤ, 0 < x → a < 0 →
    (∀ i ∈ Finset.range M, IsSquare ((x+(i:ℤ))^2+a)) →
    ((M:ℤ)-1)^2*(x^2+a) ≤ x^2

/-- Residual search in the narrow interval with simultaneous square divisibility. -/
def H2 : Prop :=
  ∃ M : ℕ, 2 ≤ M ∧ ∀ x a : ℤ, 0 < x → a < 0 →
    ((M:ℤ)-1)^2*(x^2+a) ≤ x^2 →
    (∀ k : ℕ, 0 < k → k ≤ M → (k:ℤ)^2 ∣ a) →
    ¬ (∀ n ∈ Finset.range M, IsSquare ((x+(n:ℤ))^2+a))

theorem main : H1 → H2 → OMA.R_Buchi_buchi_problem_R1.H2 := by
  intro hgap hrest
  obtain ⟨M,hM,ht⟩ := hrest
  refine ⟨M,hM,?_⟩
  intro x a hx ha hall
  apply ht x a hx ha (hgap M hM x a hx ha hall) _ hall
  intro k hk hkm
  exact shift_divisibility k hk x a fun i hi => hall i (Finset.mem_range.mpr (hi.trans_le hkm))

end OMA.R_Buchi_buchi_problem_R1_H2_R1
