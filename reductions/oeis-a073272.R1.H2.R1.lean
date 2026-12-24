import OMAReductions.R_oeis_a073272_R1
import Mathlib

/-!
# Adjacent gap products from overlapping intervals about squares

Credit: @ihor-sokoliuk

For p < q < r consecutive, let (M-1)^2 < p < M^2. Two primes in
(M^2,(M+1)^2) put r below (M+1)^2. If q lies outside the inner interval
(M^2-M,M^2+M), one of the gaps is small enough. Inside it, one additional
prime in the wider interval of radius (√12-2)M about M^2 suffices.

The proof gives the product bound without assuming a gap ordering. It uses
prime enumeration and primality from the parent reduction
https://github.com/lefttosolve2/open-math-agents/pull/65566.
-/

namespace OMA.R_oeis_a073272_R1_H2_R1

open OMA.S_oeis_a073272
open OMA.R_oeis_a073272_R1 (prime1_lt prime1_prime)

/-- Two primes between consecutive squares. -/
def H1 : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ M^2 < x ∧ x < y ∧ y < (M+1)^2

/-- A prime in the inner interval has a companion in the expanded interval.
No prime is required when the inner interval is empty. -/
def H2 : Prop :=
  ∀ M q : ℕ, 2 ≤ M → q.Prime → M^2 < q+M → q < M^2+M →
    ∃ x d : ℕ, x.Prime ∧ x ≠ q ∧ M ≤ d ∧ (2*M+d)^2 ≤ 12*M^2 ∧
      M^2 ≤ x+d ∧ x ≤ M^2+d

lemma next_le {n x : ℕ} (hn : 1 ≤ n) (hx : x.Prime) (lt : prime1 n < x) :
    prime1 (n+1) ≤ x := by
  unfold prime1 at *
  have e := Nat.nth_count hx
  rw [← e] at lt ⊢
  rw [Nat.nth_lt_nth Nat.infinite_setOfPred_prime] at lt
  rw [Nat.nth_le_nth Nat.infinite_setOfPred_prime]
  omega

/-- A pair of primes anywhere beyond p bounds the second successor of p. -/
lemma two_ahead {n x y : ℕ} (hn : 1 ≤ n) (hx : x.Prime) (hy : y.Prime)
    (hpx : prime1 n < x) (hxy : x < y) : prime1 (n+2) ≤ y :=
  next_le (n := n+1) (by omega) hy ((next_le hn hx hpx).trans_lt hxy)

lemma square_band (p : ℕ) (hp : p.Prime) :
    ∃ m : ℕ, 1 ≤ m ∧ m^2 < p ∧ p < (m+1)^2 := by
  refine ⟨p.sqrt,Nat.sqrt_pos.mpr hp.pos,lt_of_le_of_ne (Nat.sqrt_le' _) ?_,
    Nat.lt_succ_sqrt' _⟩
  intro he
  exact (Nat.prime_iff.mp hp).not_isSquare ⟨p.sqrt,by rw [← sq]; exact he.symm⟩

/-- Near either outer end the shorter gap and the total span suffice. -/
lemma outer {g h k : ℕ} (small : g ≤ k) (span : g+h ≤ 4*k+3) :
    g*h ≤ 3*(k^2+g) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le small
  have cut : h ≤ 3*g+4*t+3 := by omega
  nlinarith [Nat.mul_le_mul_left g cut]

lemma four_product (g h : ℕ) : 4*(g*h) ≤ (g+h)^2 := by
  zify
  nlinarith [sq_nonneg ((g : ℤ)-h)]

/-- For a companion on the right the lower square bound saves two units
in the total span, since p ≥ (M-1)^2+1. -/
lemma right_companion {p q r M d g h : ℕ}
    (gp : p+g = q) (hq : q+h = r)
    (lo : M^2+2 ≤ p+2*M) (mid : M^2 < q+M)
    (wide : M ≤ d) (radius : (2*M+d)^2 ≤ 12*M^2) (hi : r ≤ M^2+d) :
    g*h ≤ 3*q := by
  have span : g+h+2 ≤ 2*M+d := by omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le span
  have cut : (g+h)^2+4*(2*M+d) ≤ (2*M+d)^2+4 := by
    rw [ht]
    nlinarith
  nlinarith [four_product g h]

/-- A companion on the left bounds the first gap. Below the square the
offset from the square must be retained in both factors. -/
lemma left_companion {p q r M d g h : ℕ}
    (gp : p+g = q) (hq : q+h = r) (hm : 2 ≤ M)
    (lo : M^2 ≤ p+d) (radius : (2*M+d)^2 ≤ 12*M^2) (hi : r ≤ M^2+2*M) :
    g*h ≤ 3*q := by
  by_cases side : M^2 ≤ q
  · have span : g+h ≤ 2*M+d := by omega
    nlinarith [four_product g h,Nat.pow_le_pow_left span 2]
  have lt : 2*d < 3*M := by
    by_contra! bad
    have t : 7*M ≤ 2*(2*M+d) := by omega
    nlinarith [Nat.pow_le_pow_left t 2]
  have width : d+2 ≤ 2*M := by omega
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ M^2 by omega)
  have gl : g+(e+1) ≤ d := by omega
  have hr : h ≤ 2*M+(e+1) := by omega
  have l := Nat.mul_le_mul_right (2*M+(e+1)) gl
  have k := Nat.mul_le_mul_left g hr
  have a := Nat.mul_le_mul_left (e+1) width
  have b := Nat.mul_le_mul_left M lt.le
  nlinarith

/-- For a triple trapped in two square bands, the only remaining obstruction
is isolation of the middle prime inside the expanded interval. -/
lemma trapped (companion : H2) {p q r m : ℕ}
    (hm : 1 ≤ m) (pq : p < q) (qr : q < r)
    (lo : m^2 < p) (hi : r < (m+2)^2) (pr : q.Prime)
    (prev : ∀ x : ℕ, x.Prime → x < q → x ≤ p)
    (next : ∀ x : ℕ, x.Prime → q < x → r ≤ x) :
    (q-p)*(r-q) ≤ 3*q := by
  let g := q-p
  let h := r-q
  let M := m+1
  have gp : p+g = q := by dsimp [g]; omega
  have hq : q+h = r := by dsimp [h]; omega
  have m2 : 2 ≤ M := by dsimp [M]; omega
  have bot : M^2+2 ≤ p+2*M := by dsimp [M]; nlinarith
  have top : r ≤ M^2+2*M := by dsimp [M]; nlinarith
  have span : g+h ≤ 4*m+3 := by nlinarith
  change g*h ≤ 3*q
  by_cases low : q+M ≤ M^2
  · have small : g ≤ m := by dsimp [M] at low; nlinarith
    exact (outer small span).trans (by omega)
  by_cases high : M^2+M ≤ q
  · have small : h ≤ M := by omega
    have span' : h+g ≤ 4*M+3 := by dsimp [M]; omega
    rw [mul_comm]
    exact (outer small span').trans (by omega)
  obtain ⟨x,d,hx,ne,wide,radius,lx,ux⟩ :=
    companion M q m2 pr (by omega) (by omega)
  rcases lt_or_gt_of_ne ne with lt|gt
  · have xp := prev x hx lt
    exact left_companion gp hq m2 (by omega) radius top
  · have rx := next x hx gt
    exact right_companion gp hq bot (by omega) wide radius (by omega)

/-- The gap ordering plays no role in this stronger conclusion. -/
theorem all_triples (squares : H1) (companion : H2) (n : ℕ) (hn : 1 ≤ n) :
    (prime1 (n+1)-prime1 n)*(prime1 (n+2)-prime1 (n+1)) ≤ 3*prime1 (n+1) := by
  obtain ⟨m,hm,lo,up⟩ := square_band _ (prime1_prime n)
  obtain ⟨x,y,hx,hy,lx,xy,uy⟩ := squares (m+1) (by omega)
  have hi : prime1 (n+2) < (m+2)^2 := (two_ahead hn hx hy (up.trans lx) xy).trans_lt uy
  refine trapped companion hm (prime1_lt n hn) (prime1_lt (n+1) (by omega))
    lo hi (prime1_prime _) ?_ ?_
  · intro z hz zq
    by_contra! pz
    exact zq.not_ge (next_le hn hz pz)
  · intro z hz qz
    exact next_le (n := n+1) (by omega) hz qz

/-- Two primes in every interval between successive numbers M(M-1) and
M(M+1) would suffice. The actual H2 allows empty intervals. -/
lemma companion_of_two (double : ∀ M : ℕ, 2 ≤ M → ∃ x y : ℕ,
    x.Prime ∧ y.Prime ∧ M^2 < x+M ∧ x < y ∧ y < M^2+M) : H2 := by
  intro M q hm _ _ _
  obtain ⟨x,y,hx,hy,lo,lt,hi⟩ := double M hm
  have cut : (2*M+M)^2 ≤ 12*M^2 := by nlinarith
  by_cases e : x = q
  · exact ⟨y,M,hy,by omega,le_rfl,cut,by omega,hi.le⟩
  · exact ⟨x,M,hx,e,le_rfl,cut,lo.le,by omega⟩

/-- An Oppermann-type pair of one-sided assumptions implies both window
hypotheses. The square window uses halves at two successive centers. -/
theorem of_half_intervals
    (lower : ∀ M : ℕ, 2 ≤ M → ∃ x : ℕ, x.Prime ∧ M^2 < x+M ∧ x < M^2)
    (upper : ∀ M : ℕ, 2 ≤ M → ∃ x : ℕ, x.Prime ∧ M^2 < x ∧ x < M^2+M) :
    H1 ∧ H2 := by
  constructor
  · intro M hm
    obtain ⟨x,hx,lx,ux⟩ := upper M hm
    obtain ⟨y,hy,ly,uy⟩ := lower (M+1) (by omega)
    exact ⟨x,y,hx,hy,lx,by nlinarith,uy⟩
  · apply companion_of_two
    intro M hm
    obtain ⟨x,hx,lx,ux⟩ := lower M hm
    obtain ⟨y,hy,ly,uy⟩ := upper M hm
    exact ⟨x,y,hx,hy,lx,ux.trans ly,uy⟩

theorem main : H1 → H2 → OMA.R_oeis_a073272_R1.H2 := by
  intro squares companion n hn _
  exact all_triples squares companion n hn

end OMA.R_oeis_a073272_R1_H2_R1
