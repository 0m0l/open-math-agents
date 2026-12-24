import OMAReductions.R_oeis_a036559_R1_H2_R1
import Mathlib

/- Reduce the height-zero branch to squarefree binary norms.
Given p² ∣ n, use the unrestricted witness for m = n/p² from R1.H2.R1.
A nonzero height scales directly. At height zero, the triple for 6m lies
in the plane of coordinate sum zero. A quaternion of norm p, with suitable
signs and permutation, moves it off that plane and gives a triple for 6n.
The residue of n then rules out height one. -/
namespace BarlowLeaf1

private lemma split_squares (p : ℕ) (hp : p.Prime) :
    ∃ a b c d : ℤ, a^2 + b^2 + c^2 + d^2 = (p : ℤ) ∧
      0 < a^2 + b^2 ∧ 0 < c^2 + d^2 := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares p
  have hn (x : ℕ) : x^2 ≠ p := by
    intro hx
    exact hp.prime.not_isSquare ⟨x, by rw [← hx, pow_two]⟩
  by_cases hs : 0 < a^2 + b^2 ∧ 0 < c^2 + d^2
  · exact ⟨a, b, c, d, by exact_mod_cast h, by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
  have ha := hn a
  have hb := hn b
  have hc := hn c
  have hd := hn d
  refine ⟨a, c, b, d, ?_, ?_, ?_⟩
  · exact_mod_cast (show a^2 + c^2 + b^2 + d^2 = p by omega)
  · exact_mod_cast (show 0 < a^2 + c^2 by omega)
  · exact_mod_cast (show 0 < b^2 + d^2 by omega)

/- The quaternion matrix and its transpose multiply squared lengths by p².
The first column is not a coordinate vector times p. -/
set_option maxHeartbeats 1200000 in
private lemma rotation : ∀ p : ℕ, p.Prime → ¬ 2 ∣ p →
  ∃ a b c d e f g h i : ℤ, a ≠ 0 ∧ a^2 ≠ (p : ℤ)^2 ∧
  a^2+d^2+g^2 = (p : ℤ)^2 ∧
  (∀ x y z : ℤ, (a*x+b*y+c*z)^2+(d*x+e*y+f*z)^2+(g*x+h*y+i*z)^2 =
    (p : ℤ)^2*(x^2+y^2+z^2)) ∧
  (∀ x y z : ℤ, (a*x+d*y+g*z)^2+(b*x+e*y+h*z)^2+(c*x+f*y+i*z)^2 =
    (p : ℤ)^2*(x^2+y^2+z^2)) := by
  intro p hp h2
  obtain ⟨a, b, c, d, h, hl, hr⟩ := split_squares p hp
  refine ⟨a^2+b^2-c^2-d^2, 2*(b*c-a*d), 2*(b*d+a*c),
    2*(b*c+a*d), a^2-b^2+c^2-d^2, 2*(c*d-a*b),
    2*(b*d-a*c), 2*(c*d+a*b), a^2-b^2-c^2+d^2, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · intro heq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with e|e <;> omega
  all_goals rw [← h]
  · ring
  all_goals intro x y z; ring

/-- Some signed column sum has square different from p². -/
private lemma signs : ∀ a d g p : ℤ, a ≠ 0 → a^2 ≠ p^2 → a^2+d^2+g^2 = p^2 →
  ∃ s t : ℤ, s^2 = 1 ∧ t^2 = 1 ∧ (a+s*d+t*g)^2 ≠ p^2 := by
  intro a d g p ha hne hlen
  by_contra! h
  have hpp := h 1 1 (by decide) (by decide)
  have hpm := h 1 (-1) (by decide) (by decide)
  have hmp := h (-1) 1 (by decide) (by decide)
  have hd : a*d = 0 := by
    have : 4*(a*d) = 0 := by linear_combination hpp + hpm - 2*hlen
    omega
  have hg : a*g = 0 := by
    have : 4*(a*g) = 0 := by linear_combination hpp + hmp - 2*hlen
    omega
  have dz := (mul_eq_zero.mp hd).resolve_left ha
  have gz := (mul_eq_zero.mp hg).resolve_left ha
  apply hne
  simpa [dz, gz] using hlen

private lemma coordinate_sign (a : ℤ) :
    a^2 % 9 = 0 ∨ (a^2 % 3 = 1 ∧ ∃ s : ℤ, s^2 = 1 ∧ (a*s)%3 = 1) := by
  by_cases h : 3 ∣ a
  · obtain ⟨k, rfl⟩ := h
    left
    rw [mul_pow, show (3 : ℤ)^2 = 9 by norm_num, Int.mul_emod_right]
  right
  have h3 : a % 3 = 1 ∨ a % 3 = 2 := by omega
  constructor
  · rw [pow_two, Int.mul_emod]
    rcases h3 with e | e <;> rw [e] <;> norm_num
  rcases h3 with e | e
  · exact ⟨1, by norm_num, by simpa using e⟩
  · exact ⟨-1, by norm_num, by rw [mul_neg_one]; omega⟩

/-- Choose signs to preserve the sum modulo three. If every permutation
then gives a zero dot product, swapping unequal row entries forces u=v=w. -/
private lemma permute : ∀ A B C p u v w : ℤ, ¬ 3 ∣ p → A^2+B^2+C^2 = 3*p^2 →
  A^2 ≠ p^2 → u+v+w = 0 → (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) →
  ∃ x y z : ℤ, x^2+y^2+z^2 = u^2+v^2+w^2 ∧
    (A*x+B*y+C*z)%3 = 0 ∧ A*x+B*y+C*z ≠ 0 := by
  intro A B C p u v w hp hn hne hsum hnz
  have hp2 : p^2 % 3 = 1 := by
    have h3 : p%3 = 1 ∨ p%3 = 2 := by omega
    rw [pow_two, Int.mul_emod]
    rcases h3 with e | e <;> rw [e] <;> norm_num
  rcases coordinate_sign A with hA | ⟨hA, s, hs, hAs⟩ <;>
    rcases coordinate_sign B with hB | ⟨hB, t, ht, hBt⟩ <;>
    rcases coordinate_sign C with hC | ⟨hC, r, hr, hCr⟩ <;> try omega
  by_contra hbad
  have van (i j k : ℤ) (hsum : i+j+k = 0)
      (he : i^2+j^2+k^2 = u^2+v^2+w^2) : A*s*i+B*t*j+C*r*k = 0 := by
    by_contra h
    apply hbad
    refine ⟨s*i, t*j, r*k, ?_, ?_, ?_⟩
    · rw [mul_pow, mul_pow, mul_pow, hs, ht, hr, one_mul, one_mul, one_mul, he]
    · rw [← mul_assoc, ← mul_assoc B, ← mul_assoc C]
      have h1 : (A*s*i)%3 = i%3 := by rw [Int.mul_emod, hAs, one_mul, Int.emod_emod]
      have h2 : (B*t*j)%3 = j%3 := by rw [Int.mul_emod, hBt, one_mul, Int.emod_emod]
      have h3 : (C*r*k)%3 = k%3 := by rw [Int.mul_emod, hCr, one_mul, Int.emod_emod]
      omega
    · simpa only [mul_assoc] using h
  have h1 := van u v w hsum rfl
  have h2 := van v u w (by omega) (by ring)
  have h3 := van w v u (by omega) (by ring)
  have h4 := van u w v (by omega) (by ring)
  have h5 := van v w u (by omega) (by ring)
  have huv : u = v → u = w → False := by omega
  by_cases hab : A*s = B*t
  · have hac : A*s ≠ C*r := by
      intro e
      have hb := congrArg (fun x : ℤ => x^2) hab
      have hc := congrArg (fun x : ℤ => x^2) e
      simp only [mul_pow, hs, ht, hr, mul_one] at hb hc
      omega
    have e1 : (A*s-C*r)*(v-u) = 0 := by linear_combination h5 - h4
    have e2 : (A*s-C*r)*(u-w) = 0 := by linear_combination h1 - h3
    exact huv (sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr hac))).symm
      (sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr hac)))
  · have e1 : (A*s-B*t)*(u-v) = 0 := by linear_combination h1 - h2
    have e2 : (A*s-B*t)*(w-v) = 0 := by linear_combination h3 - h5
    have e3 := sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr hab))
    have e4 := sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr hab))
    exact huv e3 (e3.trans e4.symm)

open OMA.S_oeis_a036559

/-- In residue class one a failed witness must be at height zero. -/
private lemma flat {n : ℕ} (hn : n%3=1) (bad : ¬ Attainable n) {x y z : ℤ}
    (h : (n : ℤ)=x^2+x*y+y^2+2*z^2) : z=0 := by
  have hb := abs_lt.mp (show |z| < 2 from lt_of_not_ge fun h' => bad ⟨x, y, z, h, Or.inl h'⟩)
  by_contra hz
  have hz1 : z^2 = 1 := by
    rcases (show z = -1 ∨ z = 1 by omega) with e|e <;> rw [e] <;> norm_num
  have hq : (x-y)^2%3=0 ∨ (x-y)^2%3=1 := by
    rw [sq, Int.mul_emod]
    rcases (show (x-y)%3=0 ∨ (x-y)%3=1 ∨ (x-y)%3=2 by omega) with e|e|e <;> rw [e] <;> decide
  have : (n : ℤ)=(x-y)^2+3*(x*y)+2*z^2 := by rw [h]; ring
  omega

private lemma convertTriple : ∀ (n : ℕ) (a b c : ℤ), n%3 = 1 → a^2+b^2+c^2 = 6*(n : ℤ) →
  (a+b+c)%3 = 0 → a+b+c ≠ 0 →
  Attainable n := by
  intro n a b c hn hlen hsum hne
  have table : ∀ i j k : ZMod 3, i^2+j^2+k^2 = 0 → i+j+k = 0 →
      i-k = 0 ∧ j-i = 0 := by decide +kernel
  have hsq := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+b^2+c^2) 3).2 (by omega)
  have hs := (ZMod.intCast_zmod_eq_zero_iff_dvd (a+b+c) 3).2 (by omega)
  push_cast at hsq hs
  obtain ⟨hac, hba⟩ := table a b c hsq hs
  have hdx := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-c) 3).1 (by simpa using hac)
  have hdy := (ZMod.intCast_zmod_eq_zero_iff_dvd (b-a) 3).1 (by simpa using hba)
  have parity (t : ℤ) : t^2%2 = t%2 := by
    rw [pow_two, Int.mul_emod]
    rcases (show t%2 = 0 ∨ t%2 = 1 by omega) with ht|ht <;> simp [ht]
  have evenSum : (a+b+c)%2 = 0 := by
    have ha := parity a
    have hb := parity b
    have hc := parity c
    omega
  let x := (a-c)/3
  let y := (b-a)/3
  let z := -(a+b+c)/6
  have hx : a-c = 3*x := by dsimp [x]; omega
  have hy : b-a = 3*y := by dsimp [y]; omega
  have hz : -(a+b+c) = 6*z := by dsimp [z]; omega
  have eq : (n : ℤ) = x^2+x*y+y^2+2*z^2 := by
    rw [show a = x-y-2*z by omega, show b = x+2*y-2*z by omega,
      show c = -(2*x+y+2*z) by omega] at hlen
    linarith only [hlen]
  by_contra bad
  have := flat hn bad eq
  omega

private lemma turn (m n p : ℕ) (hp : p.Prime) (ho : ¬ 2 ∣ p) (h3 : ¬ 3 ∣ p)
    (hn : n = p*p*m) (hr : n%3=1)
    (u v w : ℤ)
    (hs : u+v+w=0) (he : u^2+v^2+w^2=6*(m : ℤ)) : Attainable n := by
  obtain ⟨a, b, c, d, e, f, g, h, i, ha, hne, hcol, hR, hT⟩ := rotation p hp ho
  obtain ⟨s, t, hss, htt, hd⟩ := signs a d g p ha hne hcol
  have ht := hT 1 s t
  rw [hss, htt] at ht
  have he' : (a+s*d+t*g)^2+(b+s*e+t*h)^2+(c+s*f+t*i)^2=3*(p : ℤ)^2 := by
    linear_combination ht
  have hNZ : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 := by
    by_contra! hz
    simp [hz.1, hz.2.1, hz.2.2] at he
    simp [he] at hn
    omega
  obtain ⟨x, y, z, hxyz, hmod, hzero⟩ := permute _ _ _ _ u v w
    (by exact_mod_cast h3) he' hd hs hNZ
  let U := a*x+b*y+c*z
  let V := d*x+e*y+f*z
  let W := g*x+h*y+i*z
  have hsum : U+s*V+t*W = (a+s*d+t*g)*x+(b+s*e+t*h)*y+(c+s*f+t*i)*z := by
    dsimp [U, V, W]; ring
  have hnorm : U^2+(s*V)^2+(t*W)^2=6*(n : ℤ) := by
    rw [mul_pow, mul_pow, hss, htt, one_mul, one_mul]
    dsimp only [U, V, W]
    rw [hR, hxyz, he, hn]
    push_cast
    ring
  exact convertTriple n U (s*V) (t*W) hr hnorm
    (by rw [hsum]; exact hmod) (by rw [hsum]; exact hzero)

theorem nonsquarefree (n : ℕ) (h4 : ¬ 4 ∣ n) (h16 : n%16≠10)
    (hr : n%3=1) (hs : ¬ Squarefree n) : Attainable n := by
  have h3 : ¬ 3 ∣ n := by omega
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p, hp, m, hpm⟩ := hs
  have ho : ¬ 2 ∣ p := by
    rintro ⟨j, hj⟩
    exact h4 ⟨j*j*m, by rw [hpm, hj]; ring⟩
  have hm4 : ¬ 4 ∣ m := fun h => h4 (hpm ▸ dvd_mul_of_dvd_right h (p*p))
  have hm3 : ¬ 3 ∣ m := fun h => h3 (hpm ▸ dvd_mul_of_dvd_right h (p*p))
  have hp3 : ¬ 3 ∣ p := by
    intro h
    apply h3
    rw [hpm]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h p) m
  have hm16 : m%16≠10 := by
    intro hm
    apply h16
    have hp16 : p%16=1 ∨ p%16=3 ∨ p%16=5 ∨ p%16=7 ∨ p%16=9 ∨ p%16=11 ∨
        p%16=13 ∨ p%16=15 := by omega
    rw [hpm, Nat.mul_mod, Nat.mul_mod p p, hm]
    rcases hp16 with h|h|h|h|h|h|h|h <;> rw [h]
  obtain ⟨X, Y, Z, hq⟩ := BarlowTwoReflections.bare_witness hm4 hm16 hm3
  by_contra bad
  -- A nonzero height for m would give a nonzero height for n by scaling.
  have hscaled : (n : ℤ) = (p*X)^2 + (p*X)*(p*Y) + (p*Y)^2 + 2*(p*Z)^2 := by
    rw [hpm]
    push_cast
    rw [hq]
    ring
  have hz := (mul_eq_zero.mp (flat hr bad hscaled)).resolve_left (by exact_mod_cast hp.ne_zero)
  subst Z
  simp at hq
  exact bad (turn m n p hp ho hp3 hpm hr (X-Y) (X+2*Y) (-2*X-Y)
    (by ring) (by rw [hq]; ring))

end BarlowLeaf1

namespace OMA.R_oeis_a036559_R1_H2_R1_H1_R1
open OMA.S_oeis_a036559

def H1 : Prop := ∀ n : ℕ, n.Prime → Squarefree n → n%3=1 → n≠1 → n≠7 → n≠13 → n%16≠10 →
  ¬ (IsSquare (-(6*(n : ZMod 5))) ∧ IsSquare (-(6*(n : ZMod 23)))) →
  (∃ x y : ℤ, (n : ℤ)=x^2+x*y+y^2) → Attainable n

def H2 : Prop := ∀ n : ℕ, ¬ n.Prime → Squarefree n → n%3=1 → n≠1 → n≠7 → n≠13 → n%16≠10 →
  ¬ (IsSquare (-(6*(n : ZMod 5))) ∧ IsSquare (-(6*(n : ZMod 23)))) →
  (∃ x y : ℤ, (n : ℤ)=x^2+x*y+y^2) → Attainable n

theorem main : H1 → H2 → OMA.R_oeis_a036559_R1_H2_R1.H1 := by
  intro h1 h2 n _ h4 _ ha hb hc h16 h3 hr
  by_contra hbad
  have hs : Squarefree n := by
    by_contra h
    exact hbad (BarlowLeaf1.nonsquarefree n h4 h16 h3 h)
  obtain ⟨x, y, z, h⟩ := BarlowTwoReflections.bare_witness h4 h16 (by omega)
  have hz := BarlowLeaf1.flat h3 hbad h
  simp [hz] at h
  by_cases hp : n.Prime
  · exact hbad (h1 n hp hs h3 ha hb hc h16 hr ⟨x, y, h⟩)
  · exact hbad (h2 n hp hs h3 ha hb hc h16 hr ⟨x, y, h⟩)

end OMA.R_oeis_a036559_R1_H2_R1_H1_R1
