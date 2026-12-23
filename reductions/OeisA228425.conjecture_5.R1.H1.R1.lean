import OMAReductions.R_OeisA228425_conjecture_5_R1

/-! Reduce the triangular families to the positivity of A228425 and a prime
discriminant condition. The finite certificates give the split and its prime. -/

namespace OMA.R_OeisA228425_conjecture_5_R1_H1_R1

open OeisA228425

-- uses note #838901
private theorem double_poly (m t : ℕ) (hm : 2 ≤ m) (ht : 1 ≤ t) :
    2 * (Nat.polygonalNumber m t : ℤ) =
      ((m : ℤ)-2)*t*((t : ℤ)-1) + 2*t := by
  have hd : 2 ∣ (m-2)*t*(t-1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Nat.even_mul_pred_self t)) _
  have he : 2 * Nat.polygonalNumber m t = (m-2)*t*(t-1) + 2*t := by
    simp only [Nat.polygonalNumber, Nat.mul_add, Nat.mul_div_cancel' hd]
  exact_mod_cast he

set_option maxHeartbeats 4000000 in
private theorem small (m n : ℕ) (hm : (3,m) ∈ sunPolygonalPairs)
    (hn : 1 < n) (h : n ≤ 32) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=n ∧
      Nat.Prime (Nat.polygonalNumber 3 x + Nat.polygonalNumber m y) := by
  have useSplit (y p : ℕ) (hc : 0 < y ∧ y < n ∧
      Nat.polygonalNumber 3 (n-y) + Nat.polygonalNumber m y = p) (hp : p.Prime) :
      ∃ x z : ℕ, 0 < x ∧ 0 < z ∧ x+z=n ∧
        Nat.Prime (Nat.polygonalNumber 3 x + Nat.polygonalNumber m z) := by
    obtain ⟨hy,hyn,he⟩ := hc
    exact ⟨n-y,y,by omega,hy,by omega,he ▸ hp⟩
  simp [sunPolygonalPairs] at hm
  rcases hm with h|h|h|h|h|h|h <;> subst m
  · interval_cases n
    · exact useSplit 1 2 (by decide) (by norm_num)
    · exact useSplit 2 5 (by decide) (by norm_num)
    · exact useSplit 1 7 (by decide) (by norm_num)
    · exact useSplit 1 11 (by decide) (by norm_num)
    · exact useSplit 4 19 (by decide) (by norm_num)
    · exact useSplit 2 19 (by decide) (by norm_num)
    · exact useSplit 1 29 (by decide) (by norm_num)
    · exact useSplit 1 37 (by decide) (by norm_num)
    · exact useSplit 3 37 (by decide) (by norm_num)
    · exact useSplit 7 59 (by decide) (by norm_num)
    · exact useSplit 1 67 (by decide) (by norm_num)
    · exact useSplit 1 79 (by decide) (by norm_num)
    · exact useSplit 4 71 (by decide) (by norm_num)
    · exact useSplit 11 131 (by decide) (by norm_num)
    · exact useSplit 2 109 (by decide) (by norm_num)
    · exact useSplit 1 137 (by decide) (by norm_num)
    · exact useSplit 11 149 (by decide) (by norm_num)
    · exact useSplit 2 157 (by decide) (by norm_num)
    · exact useSplit 1 191 (by decide) (by norm_num)
    · exact useSplit 1 211 (by decide) (by norm_num)
    · exact useSplit 3 199 (by decide) (by norm_num)
    · exact useSplit 10 191 (by decide) (by norm_num)
    · exact useSplit 1 277 (by decide) (by norm_num)
    · exact useSplit 24 577 (by decide) (by norm_num)
    · exact useSplit 4 269 (by decide) (by norm_num)
    · exact useSplit 11 257 (by decide) (by norm_num)
    · exact useSplit 1 379 (by decide) (by norm_num)
    · exact useSplit 16 347 (by decide) (by norm_num)
    · exact useSplit 4 367 (by decide) (by norm_num)
    · exact useSplit 2 439 (by decide) (by norm_num)
    · exact useSplit 10 353 (by decide) (by norm_num)
  · interval_cases n
    · exact useSplit 1 2 (by decide) (by norm_num)
    · exact useSplit 2 7 (by decide) (by norm_num)
    · exact useSplit 1 7 (by decide) (by norm_num)
    · exact useSplit 1 11 (by decide) (by norm_num)
    · exact useSplit 4 31 (by decide) (by norm_num)
    · exact useSplit 6 67 (by decide) (by norm_num)
    · exact useSplit 1 29 (by decide) (by norm_num)
    · exact useSplit 1 37 (by decide) (by norm_num)
    · exact useSplit 3 43 (by decide) (by norm_num)
    · exact useSplit 7 101 (by decide) (by norm_num)
    · exact useSplit 1 67 (by decide) (by norm_num)
    · exact useSplit 1 79 (by decide) (by norm_num)
    · exact useSplit 4 83 (by decide) (by norm_num)
    · exact useSplit 2 97 (by decide) (by norm_num)
    · exact useSplit 9 181 (by decide) (by norm_num)
    · exact useSplit 1 137 (by decide) (by norm_num)
    · exact useSplit 7 157 (by decide) (by norm_num)
    · exact useSplit 3 151 (by decide) (by norm_num)
    · exact useSplit 1 191 (by decide) (by norm_num)
    · exact useSplit 1 211 (by decide) (by norm_num)
    · exact useSplit 4 199 (by decide) (by norm_num)
    · exact useSplit 7 227 (by decide) (by norm_num)
    · exact useSplit 1 277 (by decide) (by norm_num)
    · exact useSplit 12 367 (by decide) (by norm_num)
    · exact useSplit 4 281 (by decide) (by norm_num)
    · exact useSplit 2 331 (by decide) (by norm_num)
    · exact useSplit 1 379 (by decide) (by norm_num)
    · exact useSplit 4 353 (by decide) (by norm_num)
    · exact useSplit 4 379 (by decide) (by norm_num)
    · exact useSplit 3 421 (by decide) (by norm_num)
    · exact useSplit 10 443 (by decide) (by norm_num)
  · interval_cases n
    · exact useSplit 1 2 (by decide) (by norm_num)
    · exact useSplit 2 29 (by decide) (by norm_num)
    · exact useSplit 1 7 (by decide) (by norm_num)
    · exact useSplit 1 11 (by decide) (by norm_num)
    · exact useSplit 4 163 (by decide) (by norm_num)
    · exact useSplit 2 43 (by decide) (by norm_num)
    · exact useSplit 1 29 (by decide) (by norm_num)
    · exact useSplit 1 37 (by decide) (by norm_num)
    · exact useSplit 3 109 (by decide) (by norm_num)
    · exact useSplit 2 73 (by decide) (by norm_num)
    · exact useSplit 1 67 (by decide) (by norm_num)
    · exact useSplit 1 79 (by decide) (by norm_num)
    · exact useSplit 8 757 (by decide) (by norm_num)
    · exact useSplit 11 1451 (by decide) (by norm_num)
    · exact useSplit 5 331 (by decide) (by norm_num)
    · exact useSplit 1 137 (by decide) (by norm_num)
    · exact useSplit 7 619 (by decide) (by norm_num)
    · exact useSplit 2 181 (by decide) (by norm_num)
    · exact useSplit 1 191 (by decide) (by norm_num)
    · exact useSplit 1 211 (by decide) (by norm_num)
    · exact useSplit 3 271 (by decide) (by norm_num)
    · exact useSplit 22 6029 (by decide) (by norm_num)
    · exact useSplit 1 277 (by decide) (by norm_num)
    · exact useSplit 16 3181 (by decide) (by norm_num)
    · exact useSplit 7 743 (by decide) (by norm_num)
    · exact useSplit 2 353 (by decide) (by norm_num)
    · exact useSplit 1 379 (by decide) (by norm_num)
    · exact useSplit 8 967 (by decide) (by norm_num)
    · exact useSplit 7 829 (by decide) (by norm_num)
    · exact useSplit 2 463 (by decide) (by norm_num)
    · exact useSplit 5 643 (by decide) (by norm_num)
  · interval_cases n
    · exact useSplit 1 2 (by decide) (by norm_num)
    · exact useSplit 2 47 (by decide) (by norm_num)
    · exact useSplit 1 7 (by decide) (by norm_num)
    · exact useSplit 1 11 (by decide) (by norm_num)
    · exact useSplit 4 271 (by decide) (by norm_num)
    · exact useSplit 2 61 (by decide) (by norm_num)
    · exact useSplit 1 29 (by decide) (by norm_num)
    · exact useSplit 1 37 (by decide) (by norm_num)
    · exact useSplit 3 163 (by decide) (by norm_num)
    · exact useSplit 7 941 (by decide) (by norm_num)
    · exact useSplit 1 67 (by decide) (by norm_num)
    · exact useSplit 1 79 (by decide) (by norm_num)
    · exact useSplit 11 2437 (by decide) (by norm_num)
    · exact useSplit 2 137 (by decide) (by norm_num)
    · exact useSplit 2 151 (by decide) (by norm_num)
    · exact useSplit 1 137 (by decide) (by norm_num)
    · exact useSplit 4 373 (by decide) (by norm_num)
    · exact useSplit 2 199 (by decide) (by norm_num)
    · exact useSplit 1 191 (by decide) (by norm_num)
    · exact useSplit 1 211 (by decide) (by norm_num)
    · exact useSplit 4 439 (by decide) (by norm_num)
    · exact useSplit 2 277 (by decide) (by norm_num)
    · exact useSplit 1 277 (by decide) (by norm_num)
    · exact useSplit 4 499 (by decide) (by norm_num)
    · exact useSplit 4 521 (by decide) (by norm_num)
    · exact useSplit 10 2143 (by decide) (by norm_num)
    · exact useSplit 1 379 (by decide) (by norm_num)
    · exact useSplit 4 593 (by decide) (by norm_num)
    · exact useSplit 4 619 (by decide) (by norm_num)
    · exact useSplit 3 541 (by decide) (by norm_num)
    · exact useSplit 5 823 (by decide) (by norm_num)
  · interval_cases n
    · exact useSplit 1 2 (by decide) (by norm_num)
    · exact useSplit 2 53 (by decide) (by norm_num)
    · exact useSplit 1 7 (by decide) (by norm_num)
    · exact useSplit 1 11 (by decide) (by norm_num)
    · exact useSplit 4 307 (by decide) (by norm_num)
    · exact useSplit 2 67 (by decide) (by norm_num)
    · exact useSplit 1 29 (by decide) (by norm_num)
    · exact useSplit 1 37 (by decide) (by norm_num)
    · exact useSplit 3 181 (by decide) (by norm_num)
    · exact useSplit 2 97 (by decide) (by norm_num)
    · exact useSplit 1 67 (by decide) (by norm_num)
    · exact useSplit 1 79 (by decide) (by norm_num)
    · exact useSplit 4 359 (by decide) (by norm_num)
    · exact useSplit 7 1093 (by decide) (by norm_num)
    · exact useSplit 2 157 (by decide) (by norm_num)
    · exact useSplit 1 137 (by decide) (by norm_num)
    · exact useSplit 4 409 (by decide) (by norm_num)
    · exact useSplit 11 2797 (by decide) (by norm_num)
    · exact useSplit 1 191 (by decide) (by norm_num)
    · exact useSplit 1 211 (by decide) (by norm_num)
    · exact useSplit 16 6037 (by decide) (by norm_num)
    · exact useSplit 2 283 (by decide) (by norm_num)
    · exact useSplit 1 277 (by decide) (by norm_num)
    · exact useSplit 21 10531 (by decide) (by norm_num)
    · exact useSplit 4 557 (by decide) (by norm_num)
    · exact useSplit 11 2897 (by decide) (by norm_num)
    · exact useSplit 1 379 (by decide) (by norm_num)
    · exact useSplit 13 4049 (by decide) (by norm_num)
    · exact useSplit 16 6121 (by decide) (by norm_num)
    · exact useSplit 2 487 (by decide) (by norm_num)
    · exact useSplit 5 883 (by decide) (by norm_num)
  · interval_cases n
    · exact useSplit 1 2 (by decide) (by norm_num)
    · exact useSplit 2 83 (by decide) (by norm_num)
    · exact useSplit 1 7 (by decide) (by norm_num)
    · exact useSplit 1 11 (by decide) (by norm_num)
    · exact useSplit 4 487 (by decide) (by norm_num)
    · exact useSplit 2 97 (by decide) (by norm_num)
    · exact useSplit 1 29 (by decide) (by norm_num)
    · exact useSplit 1 37 (by decide) (by norm_num)
    · exact useSplit 3 271 (by decide) (by norm_num)
    · exact useSplit 2 127 (by decide) (by norm_num)
    · exact useSplit 1 67 (by decide) (by norm_num)
    · exact useSplit 1 79 (by decide) (by norm_num)
    · exact useSplit 8 2269 (by decide) (by norm_num)
    · exact useSplit 2 173 (by decide) (by norm_num)
    · exact useSplit 9 2917 (by decide) (by norm_num)
    · exact useSplit 1 137 (by decide) (by norm_num)
    · exact useSplit 7 1753 (by decide) (by norm_num)
    · exact useSplit 3 379 (by decide) (by norm_num)
    · exact useSplit 1 191 (by decide) (by norm_num)
    · exact useSplit 1 211 (by decide) (by norm_num)
    · exact useSplit 3 433 (by decide) (by norm_num)
    · exact useSplit 2 313 (by decide) (by norm_num)
    · exact useSplit 1 277 (by decide) (by norm_num)
    · exact useSplit 16 9661 (by decide) (by norm_num)
    · exact useSplit 7 1877 (by decide) (by norm_num)
    · exact useSplit 11 4547 (by decide) (by norm_num)
    · exact useSplit 1 379 (by decide) (by norm_num)
    · exact useSplit 4 809 (by decide) (by norm_num)
    · exact useSplit 16 9721 (by decide) (by norm_num)
    · exact useSplit 6 1531 (by decide) (by norm_num)
    · exact useSplit 2 547 (by decide) (by norm_num)
  · interval_cases n
    · exact useSplit 1 2 (by decide) (by norm_num)
    · exact useSplit 2 89 (by decide) (by norm_num)
    · exact useSplit 1 7 (by decide) (by norm_num)
    · exact useSplit 1 11 (by decide) (by norm_num)
    · exact useSplit 4 523 (by decide) (by norm_num)
    · exact useSplit 2 103 (by decide) (by norm_num)
    · exact useSplit 1 29 (by decide) (by norm_num)
    · exact useSplit 1 37 (by decide) (by norm_num)
    · exact useSplit 4 541 (by decide) (by norm_num)
    · exact useSplit 7 1823 (by decide) (by norm_num)
    · exact useSplit 1 67 (by decide) (by norm_num)
    · exact useSplit 1 79 (by decide) (by norm_num)
    · exact useSplit 8 2437 (by decide) (by norm_num)
    · exact useSplit 2 179 (by decide) (by norm_num)
    · exact useSplit 2 193 (by decide) (by norm_num)
    · exact useSplit 1 137 (by decide) (by norm_num)
    · exact useSplit 7 1879 (by decide) (by norm_num)
    · exact useSplit 2 241 (by decide) (by norm_num)
    · exact useSplit 1 191 (by decide) (by norm_num)
    · exact useSplit 1 211 (by decide) (by norm_num)
    · exact useSplit 4 691 (by decide) (by norm_num)
    · exact useSplit 7 1949 (by decide) (by norm_num)
    · exact useSplit 1 277 (by decide) (by norm_num)
    · exact useSplit 4 751 (by decide) (by norm_num)
    · exact useSplit 4 773 (by decide) (by norm_num)
    · exact useSplit 11 4877 (by decide) (by norm_num)
    · exact useSplit 1 379 (by decide) (by norm_num)
    · exact useSplit 8 2647 (by decide) (by norm_num)
    · exact useSplit 7 2089 (by decide) (by norm_num)
    · exact useSplit 2 523 (by decide) (by norm_num)
    · exact useSplit 10 4133 (by decide) (by norm_num)

/-- The square family is precisely the positivity question for OEIS A228425. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → 0 < a n

/-- For the six other families it suffices to find a prime whose discriminant
is a square in the indicated finite arithmetic progression. The endpoint
with y = 1 already supplies all cases in which the same triangular value
plus one is prime. -/
def H2 : Prop := ∀ m ∈ ({6, 28, 46, 52, 82, 88} : Finset ℕ),
  ∀ n : ℕ, 32 < n → ¬ Nat.Prime (Nat.polygonalNumber 3 (n-1) + 1) →
  let A : ℤ := (m : ℤ) - 1
  let B : ℤ := 3 - (m : ℤ) - 2*n
  ∃ p y : ℕ, Nat.Prime p ∧ 0 < y ∧ y < n ∧
    (2*A*y+B)^2 = B^2 + 4*A*(2*(p : ℤ) - n*((n : ℤ)+1))

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_5_R1.H1 := by
  intro hseq hdisc m hm n hn
  by_cases hsmall : n ≤ 32
  · exact small m n hm hn hsmall
  by_cases hm4 : m = 4
  · subst m
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (hseq n hn)
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hxn⟩ := Finset.mem_Ico.mp hi
    let y := n-x
    have hy : 0 < y := Nat.sub_pos_of_lt hxn
    change Nat.Prime (x * (x+1) / 2 + y^2) at hp
    have t := double_poly 3 x (by decide) hx1
    have s := double_poly 4 y (by decide) hy
    have htri : 2 * Nat.polygonalNumber 3 x = x*(x+1) := by
      exact_mod_cast (show 2 * (Nat.polygonalNumber 3 x : ℤ) = (x : ℤ)*(x+1) by
        push_cast at t; nlinarith)
    have hsq : Nat.polygonalNumber 4 y = y^2 := by
      exact_mod_cast (show (Nat.polygonalNumber 4 y : ℤ) = (y : ℤ)^2 by
        push_cast at s; nlinarith)
    exact ⟨x,y,hx1,hy,Nat.add_sub_of_le hxn.le, by simpa [← htri, hsq] using hp⟩
  by_cases hend : Nat.Prime (Nat.polygonalNumber 3 (n-1) + 1)
  · exact ⟨n-1,1,by omega,by decide,by omega,by simpa using hend⟩
  have hm' : m ∈ ({6,28,46,52,82,88} : Finset ℕ) := by
    simp [sunPolygonalPairs] at hm
    simpa using hm.resolve_left hm4
  have hm2 : 2 ≤ m := by simp at hm'; omega
  obtain ⟨p,y,hp,hy,hyn,hs⟩ := hdisc m hm' n (by omega) hend
  refine ⟨n-y,y,by omega,hy,by omega,?_⟩
  have ht := double_poly 3 (n-y) (by decide) (by omega)
  have hu := double_poly m y hm2 hy
  rw [Nat.cast_sub hyn.le] at ht
  push_cast at ht
  have hA : (m : ℤ) - 1 ≠ 0 := by omega
  have hz : (8*((m : ℤ)-1)) * ((p : ℤ) - (Nat.polygonalNumber 3 (n-y) : ℤ) -
      Nat.polygonalNumber m y) = 0 := by
    linear_combination -hs - 4*((m : ℤ)-1)*(ht+hu)
  have he := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by decide) hA)
  have eq : Nat.polygonalNumber 3 (n-y) + Nat.polygonalNumber m y = p := by
    exact_mod_cast (show (Nat.polygonalNumber 3 (n-y) : ℤ) + Nat.polygonalNumber m y = p by
      omega)
  exact eq ▸ hp

end OMA.R_OeisA228425_conjecture_5_R1_H1_R1
