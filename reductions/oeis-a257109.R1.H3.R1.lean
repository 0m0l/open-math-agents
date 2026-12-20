import OMAReductions.R_oeis_a257109_R1
import Mathlib

/-!
For every m coprime to 3, a representation by (1,1,3) gives a
representation of d^2*m by (1,1,27) for every d > 1 coprime to 3.
For d >= 4 use a quaternion of norm d built from a representation of d-3.
A quarter turn gives a nonzero offset modulo 3. Choose the sign of the
old coordinate to cancel it. A binary identity handles d = 2.
The conjugation formulas and the swap test adapt @deepqntm's
proofs/oeis-a257109.R1.H2.lean (merged PR 184163).
-/

namespace OMA.R_oeis_a257109_R1_H3_R1

def H1 : Prop := ∀ m : ℕ, ¬ 3 ∣ m →
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = (m : ℤ)

def H2 : Prop := ∀ n : ℕ, Squarefree n → 14986 < n → ¬ 3 ∣ n →
    (∃ q ∈ n.primeFactors, q % 4 = 3 ∧ ¬ Even (padicValNat q n)) →
    ∃ x y z : ℤ, (n : ℤ) = 27 * x ^ 2 + y ^ 2 + z ^ 2

section

private lemma unit_sign {a b : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (hb : ¬ (3 : ℤ) ∣ b) :
    (3 : ℤ) ∣ a + b ∨ (3 : ℤ) ∣ -a + b := by
  have ea : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have eb : b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ea with ea | ea <;> rcases eb with eb | eb <;> omega

private lemma double_pair (a b c : ℤ) (ha : ¬ (3 : ℤ) ∣ a) (hb : ¬ (3 : ℤ) ∣ b) :
    ∃ u v t : ℤ, 4 * (3*a^2 + b^2 + c^2) = 27*u^2 + v^2 + t^2 := by
  rcases unit_sign ha hb with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k, b - 3*a, 2*c, ?_⟩
    linear_combination 3 * (a + b + 3*k) * hk
  · refine ⟨k, b + 3*a, 2*c, ?_⟩
    linear_combination 3 * (-a + b + 3*k) * hk

private lemma offset {w x y b c : ℤ}
    (hw : ¬ (3 : ℤ) ∣ w^2 + x^2) (hu : ¬ (3 : ℤ) ∣ y^2 + 1)
    (hbc : ¬ ((3 : ℤ) ∣ b ∧ (3 : ℤ) ∣ c)) :
    ¬ (3 : ℤ) ∣ 2*w*(y*c-b) + 2*x*(y*b+c) ∨
    ¬ (3 : ℤ) ∣ 2*(-x)*(y*c-b) + 2*w*(y*b+c) := by
  by_contra! h
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := h
  have hp : (3 : ℤ) ∣ (w^2+x^2)*(y*c-b) := by
    refine ⟨2*(w*k-x*l) - (w^2+x^2)*(y*c-b), ?_⟩
    linear_combination 2*w*hk - 2*x*hl
  have hq : (3 : ℤ) ∣ (w^2+x^2)*(y*b+c) := by
    refine ⟨2*(x*k+w*l) - (w^2+x^2)*(y*b+c), ?_⟩
    linear_combination 2*x*hk + 2*w*hl
  obtain ⟨s, hs⟩ := (Int.prime_three.dvd_or_dvd hp).resolve_left hw
  obtain ⟨t, ht⟩ := (Int.prime_three.dvd_or_dvd hq).resolve_left hw
  apply hbc
  constructor
  · exact (Int.prime_three.dvd_or_dvd (show (3 : ℤ) ∣ (y^2+1)*b from
      ⟨y*t-s, by linear_combination y*ht - hs⟩)).resolve_left hu
  · exact (Int.prime_three.dvd_or_dvd (show (3 : ℤ) ∣ (y^2+1)*c from
      ⟨y*s+t, by linear_combination y*hs + ht⟩)).resolve_left hu

private lemma quaternion (w x y a b c : ℤ)
    (ha : ¬ (3 : ℤ) ∣ a)
    (hw : ¬ (3 : ℤ) ∣ w^2 + x^2)
    (hoff : ¬ (3 : ℤ) ∣ 2*w*(y*c-b) + 2*x*(y*b+c)) :
    ∃ u v t : ℤ, (w^2+x^2+3*y^2+3)^2 * (3*a^2+b^2+c^2) =
      27*u^2 + v^2 + t^2 := by
  have h : ¬ (3 : ℤ) ∣ (w^2+x^2-3*y^2-3)*a := by
    intro hd
    have := (Int.prime_three.dvd_or_dvd hd).resolve_right ha
    omega
  have make (r : ℤ) (hr : r^2 = a^2)
      (hd : (3 : ℤ) ∣ (w^2+x^2-3*y^2-3)*r + (2*w*(y*c-b)+2*x*(y*b+c))) :
      ∃ u v t : ℤ, (w^2+x^2+3*y^2+3)^2 * (3*a^2+b^2+c^2) =
        27*u^2 + v^2 + t^2 := by
    obtain ⟨k, hk⟩ := hd
    refine ⟨k, (w^2-x^2+3*y^2-3)*b + 6*w*r - 2*w*x*c + 6*x*y*r + 6*y*c,
      (w^2-x^2-3*y^2+3)*c + 2*w*(x*b-3*y*r) + 6*x*r + 6*y*b, ?_⟩
    rw [← hr, show 27*k^2 = 3*(3*k)^2 by ring, ← hk]
    ring
  rcases unit_sign h hoff with hp | hm
  · exact make a rfl hp
  · exact make (-a) (by ring) (by rw [mul_neg]; exact hm)

private lemma lift (base : H1) {d m : ℕ} (h : 1 < d) (hd : ¬ 3 ∣ d) (hm : ¬ 3 ∣ m) :
    ∃ u v t : ℤ, ((d^2*m : ℕ) : ℤ) = 27*u^2 + v^2 + t^2 := by
  obtain ⟨b,c,a,he⟩ := base m hm
  have he' : (m : ℤ) = 3*a^2+b^2+c^2 := by linear_combination -he
  have hbc : ¬ ((3 : ℤ) ∣ b ∧ (3 : ℤ) ∣ c) := by
    rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    have h3 : (3 : ℤ) ∣ (m : ℤ) := by
      rw [he', hr, hs]
      exact ⟨a^2+3*r^2+3*s^2, by ring⟩
    exact hm (by exact_mod_cast h3)
  push_cast
  rw [he']
  by_cases ha : (3 : ℤ) ∣ a
  · obtain ⟨k,rfl⟩ := ha
    exact ⟨d*k, d*b, d*c, by ring⟩
  by_cases h2 : d = 2
  · subst d
    norm_num
    by_cases hb : (3 : ℤ) ∣ b
    · obtain ⟨u,v,t,hu⟩ := double_pair a c b ha (fun hc => hbc ⟨hb,hc⟩)
      exact ⟨u,v,t,by linear_combination hu⟩
    · exact double_pair a b c ha hb
  obtain ⟨w,x,y,hq⟩ := base (d-3) (by omega)
  have heq : w^2+x^2+3*y^2+3 = (d : ℤ) := by omega
  have hw : ¬ (3 : ℤ) ∣ w^2+x^2 := by omega
  have hu : ¬ (3 : ℤ) ∣ y^2+1 := by
    have hdiv := Int.mul_ediv_add_emod y 3
    have hsq : y^2 = 3*(3*(y/3)^2+2*(y/3)*(y%3))+(y%3)^2 := by
      linear_combination (y + (3*(y/3) + y%3))*hdiv.symm
    have hy : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
    rcases hy with hy | hy | hy <;> rw [hy] at hsq <;> omega
  rcases offset hw hu hbc with h1 | h2
  · rw [← heq]
    exact quaternion w x y a b c ha hw h1
  · have ew : (-x)^2+w^2 = w^2+x^2 := by ring
    rw [← heq, ← ew]
    exact quaternion (-x) w y a b c ha (by rw [ew]; exact hw) h2

end

theorem main : H1 → H2 → OMA.R_oeis_a257109_R1.H3 := by
  intro base sf n hn hn3 _ hq
  have ex : ∃ u v t : ℤ, (n : ℤ) = 27*u^2 + v^2 + t^2 := by
    by_cases hs : Squarefree n
    · exact sf n hs hn hn3 hq
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,m,he⟩ := hs
    rw [← pow_two] at he
    have hm : ¬ 3 ∣ m := fun e => hn3 (he.symm ▸ dvd_mul_of_dvd_right e _)
    have hd : ¬ 3 ∣ p := by
      intro e
      apply hn3
      rw [he, pow_two]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _
    rw [he]
    exact lift base hp.one_lt hd hm
  obtain ⟨u,v,t,he⟩ := ex
  have he' : n = 27*u.natAbs^2 + v.natAbs^2 + t.natAbs^2 := by
    zify
    simp only [sq_abs]
    exact he
  refine ⟨u.natAbs, by omega, Nat.eq_sq_add_sq_iff.mp ?_⟩
  exact ⟨v.natAbs,t.natAbs,by omega⟩

end OMA.R_oeis_a257109_R1_H3_R1
