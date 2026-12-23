import OMAReductions.R_oeis_a337082_R1
import Mathlib

/-!
# A337082 above 300

Doubling all four coordinates multiplies their norm by four and raises the
exponent of the binary form by two. Strong induction therefore leaves numbers
indivisible by four and a base interval ending at four times 300.

Five explicit pairs supply offsets 1, 5, 10, 13 and 17 at every scale 4^t.
A remainder is a sum of two squares exactly when each of its prime divisors
congruent to 3 modulo 4 has even valuation. For the uncovered inputs, the
identity (4x-7y)^2 - 17y^2 = 8(2x^2 + 4y^2 - 7xy) gives a Pell-type search.
-/

namespace OMA.R_oeis_a337082_R1_H2_R1

/-- The base interval needed for descent from the tail beginning at 301. -/
def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 1200 →
  ∃ x y z w k : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧
    (2*(x:ℤ)^2+4*(y:ℤ)^2-7*(x:ℤ)*y) = 2^k

/-- Seek a new offset only for primitive inputs missed by every explicit family. -/
def H2 : Prop := ∀ n : ℕ, 1200 < n → ¬ 4 ∣ n →
  (∀ c ∈ ({1,5,10,13,17} : Finset ℕ), ∀ t : ℕ, c*4^t ≤ n →
    ¬ (∀ q ∈ (n-c*4^t).primeFactors, q % 4 = 3 → Even (padicValNat q (n-c*4^t)))) →
  ∃ x y k : ℕ, x^2+y^2 ≤ n ∧
    (4*(x:ℤ)-7*y)^2 - 17*(y:ℤ)^2 = 8*(2:ℤ)^k ∧
    (∀ q ∈ (n-(x^2+y^2)).primeFactors, q % 4 = 3 → Even (padicValNat q (n-(x^2+y^2))))

theorem scale_exponent {x y k : ℕ} (h : 2*(x:ℤ)^2+4*(y:ℤ)^2-7*(x:ℤ)*y = 2^k) :
    2*((2*x:ℕ):ℤ)^2+4*((2*y:ℕ):ℤ)^2-7*((2*x:ℕ):ℤ)*((2*y:ℕ):ℤ) = 2^(k+2) := by
  push_cast
  rw [pow_add]
  linarith only [h]

private theorem base_offset {c : ℕ} (hc : c ∈ ({1,5,10,13,17} : Finset ℕ)) :
    ∃ x y k : ℕ, c = x^2+y^2 ∧ 2*(x:ℤ)^2+4*(y:ℤ)^2-7*(x:ℤ)*y = 2^k := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,0,1,by decide,by decide⟩
  · exact ⟨1,2,2,by decide,by decide⟩
  · exact ⟨3,1,0,by decide,by decide⟩
  · exact ⟨2,3,1,by decide,by decide⟩
  · exact ⟨4,1,3,by decide,by decide⟩

private theorem scaled_offset {c : ℕ} (hc : c ∈ ({1,5,10,13,17} : Finset ℕ)) (t : ℕ) :
    ∃ x y k : ℕ, c*4^t = x^2+y^2 ∧ 2*(x:ℤ)^2+4*(y:ℤ)^2-7*(x:ℤ)*y = 2^k := by
  induction t with
  | zero => simpa using base_offset hc
  | succ t ih =>
    obtain ⟨x,y,k,hn,hp⟩ := ih
    exact ⟨2*x,2*y,k+2,by rw [pow_succ, ← Nat.mul_assoc, hn]; ring,
      scale_exponent hp⟩

private theorem from_offset {n s : ℕ}
    (h : ∃ x y k : ℕ, s = x^2+y^2 ∧ 2*(x:ℤ)^2+4*(y:ℤ)^2-7*(x:ℤ)*y = 2^k)
    (hle : s ≤ n) (hf : ∀ q ∈ (n-s).primeFactors, q % 4 = 3 → Even (padicValNat q (n-s))) :
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧
      2*(x:ℤ)^2+4*(y:ℤ)^2-7*(x:ℤ)*y = 2^k := by
  obtain ⟨x,y,k,hxy,hpow⟩ := h
  obtain ⟨z,w,hs⟩ := Nat.eq_sq_add_sq_iff.mpr hf
  rcases le_total z w with h | h
  · exact ⟨x,y,z,w,k,h,by omega,hpow⟩
  · exact ⟨x,y,w,z,k,h,by omega,hpow⟩

private theorem double_representation {n : ℕ}
    (h : ∃ x y z w k : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧
      2*(x:ℤ)^2+4*(y:ℤ)^2-7*(x:ℤ)*y = 2^k) :
    ∃ x y z w k : ℕ, z ≤ w ∧ 4*n = x^2+y^2+z^2+w^2 ∧
      2*(x:ℤ)^2+4*(y:ℤ)^2-7*(x:ℤ)*y = 2^k := by
  obtain ⟨x,y,z,w,k,hzw,hxy,hpow⟩ := h
  exact ⟨2*x,2*y,2*z,2*w,k+2,by omega,by rw [hxy]; ring,scale_exponent hpow⟩

private theorem form_identity (x y : ℕ) :
    (4*(x:ℤ)-7*y)^2 - 17*(y:ℤ)^2 = 8 * (2*(x:ℤ)^2+4*(y:ℤ)^2-7*(x:ℤ)*y) := by
  ring

theorem main : H1 → H2 → OMA.R_oeis_a337082_R1.H2 := by
  intro hbase htail n hn hpos
  clear hpos
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 1200
    · exact hbase n hn hsmall
    by_cases hd : 4 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      exact double_representation (ih m (by omega) (by omega))
    by_cases cover : ∃ c ∈ ({1,5,10,13,17} : Finset ℕ), ∃ t : ℕ, c*4^t ≤ n ∧
        ∀ q ∈ (n-c*4^t).primeFactors, q % 4 = 3 → Even (padicValNat q (n-c*4^t))
    · obtain ⟨c,hc,t,hle,hf⟩ := cover
      exact from_offset (scaled_offset hc t) hle hf
    obtain ⟨x,y,k,hle,he,hf⟩ := htail n (by omega) hd
      (fun c hc t hle hf => cover ⟨c,hc,t,hle,hf⟩)
    rw [form_identity] at he
    exact from_offset ⟨x,y,k,rfl,by linarith⟩ hle hf

end OMA.R_oeis_a337082_R1_H2_R1
