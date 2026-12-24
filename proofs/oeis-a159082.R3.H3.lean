import OMAReductions.R_oeis_a159082_R3

/-!
# No integral fourth power plus 5040 is an integral cube

-- Credit: @Cameron-Lyons
-- Source: https://oeis.org/A159082
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7725cdc6e28c617531e4a69368eb4bcae2284b42/reductions/oeis-a159082.R3.lean

Every integral solution of x² + 5040 = y³ has 3 ∣ y.
In particular y cannot be prime, and x cannot be a square.
We minimize an integral form of determinant 35, then use two identities
for the cube of a + b √(-35). The proof uses only integer arithmetic.
-/

namespace Cube5040

/-- Round the quotient of two integers to a nearest integer. -/
lemma nearest (r n : ℤ) (hn : 0 < n) :
    ∃ z : ℤ, -n ≤ 2 * (r - z * n) ∧ 2 * (r - z * n) ≤ n := by
  refine ⟨(r + n / 2) / n, ?_⟩
  have he := Int.emod_add_mul_ediv (r + n / 2) n
  rw [mul_comm n] at he
  have hh := Int.emod_nonneg (r + n / 2) hn.ne'
  have hl := Int.emod_lt_of_pos (r + n / 2) hn
  omega

/-- Reduce a basis for the congruence La ≡ xb (mod q).
The norm of a shortest first column is less than 7q. -/
lemma small (q x L : ℤ) (hq : 0 < q) (hc : IsCoprime q L) :
    ∃ a b : ℤ, q ∣ L*a - x*b ∧ 0 < a^2 + 35*b^2 ∧ a^2 + 35*b^2 < 7*q := by
  obtain ⟨u,v,huv⟩ := hc
  let P : ℤ → Prop := fun n => ∃ a b c d : ℤ,
    a*d-b*c = q ∧ q ∣ L*a-x*b ∧ q ∣ L*c-x*d ∧ n = a^2 + 35*b^2
  have ex : ∃ n, P n := by
    refine ⟨q^2, q, 0, v*x, 1, by ring, ⟨L, by ring⟩, ⟨-u*x, ?_⟩, by ring⟩
    linear_combination x * huv
  have bdd : ∃ t, ∀ n, P n → t ≤ n := by
    refine ⟨0, ?_⟩
    rintro n ⟨a,b,c,d,_,_,_,rfl⟩
    positivity
  obtain ⟨n,⟨a,b,c,d,det,ha,hc,hn⟩,hmin⟩ := Int.exists_least_of_bdd bdd ex
  have hp : 0 < n := by
    by_contra! hn'
    have az : a = 0 := by nlinarith [sq_nonneg b]
    have bz : b = 0 := by nlinarith [sq_nonneg a]
    simp [az,bz] at det
    omega
  obtain ⟨z,lo,hi⟩ := nearest (a*c+35*b*d) n hp
  let e := c-z*a
  let f := d-z*b
  have he : q ∣ L*e-x*f := by
    change q ∣ L*(c-z*a)-x*(d-z*b)
    rw [show L*(c-z*a)-x*(d-z*b) = (L*c-x*d)-z*(L*a-x*b) by ring]
    exact dvd_sub hc (dvd_mul_of_dvd_right ha z)
  have det' : a*f-b*e = q := by dsimp [e,f]; linear_combination det
  have hm : n ≤ e^2 + 35*f^2 := by
    apply hmin
    refine ⟨e,f,-a,-b,?_,he,?_,rfl⟩
    · linear_combination det'
    · simpa only [mul_neg, neg_sub_neg, neg_sub] using dvd_neg.mpr ha
  have hdot : a*e+35*b*f = a*c+35*b*d-z*n := by
    dsimp [e,f]
    rw [hn]
    ring
  rw [←hdot] at lo hi
  have hid : n*(e^2+35*f^2) = (a*e+35*b*f)^2 + 35*q^2 := by
    rw [hn,←det']
    ring
  refine ⟨a,b,ha,hn ▸ hp,?_⟩
  rw [←hn]
  by_contra! h
  nlinarith only [hid, mul_le_mul_of_nonneg_left hm hp.le, sq_nonneg q,
    mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi),
    mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ n + 7*q by omega),
    mul_pos hq hq]

/-- The cubed small element divided by x + L √(-35) has integral coordinates.
The last equality records the imaginary part after multiplying back. -/
lemma cubic (q x a b L w : ℤ) (hq : 0 < q) (hc : IsCoprime q L)
    (hx : x^2 + 35*L^2 = w*q^3) (hl : q ∣ L*a - x*b)
    (pos : 0 < a^2 + 35*b^2) (bound : a^2 + 35*b^2 < 7*q) :
    ∃ k c d : ℤ, 1 ≤ k ∧ k ≤ 6 ∧ c^2 + 35*d^2 = w*k^3 ∧
      w*(b*(3*a^2-35*b^2)) = L*c-x*d := by
  obtain ⟨t,ht⟩ := hl
  have hdvd : q ∣ a^2 + 35*b^2 := by
    apply (show IsCoprime q (L^2) from hc.pow_right).dvd_of_dvd_mul_left
    refine ⟨t*(L*a+x*b)+w*q^2*b^2, ?_⟩
    linear_combination (L*a+x*b) * ht + b^2 * hx
  obtain ⟨k,hk⟩ := hdvd
  have kl : 1 ≤ k := by
    by_contra! hh
    have : k ≤ 0 := by omega
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hq.le this)) (hk ▸ pos)
  have ku : k ≤ 6 := by
    by_contra! hh
    have : 7 ≤ k := by omega
    nlinarith only [hk,bound,mul_le_mul_of_nonneg_left this hq.le]
  let r := a^3 - 105*a*b^2
  let i := b*(3*a^2 - 35*b^2)
  have hi : q^3 ∣ L*r-x*i := by
    apply (show IsCoprime (q^3) (L^2) from hc.pow_left.pow_right).dvd_of_dvd_mul_left
    refine ⟨t^3+w*b^2*(x*b-3*L*a), ?_⟩
    rw [show L^2*(L*r-x*i) =
        (L*a-x*b)^3 + (x^2+35*L^2)*b^2*(x*b-3*L*a) by dsimp [r,i]; ring, ht, hx]
    ring
  obtain ⟨d,hd⟩ := hi
  have hr : q^3 ∣ x*r+35*L*i := by
    apply (show IsCoprime (q^3) L from hc.pow_left).dvd_of_dvd_mul_left
    refine ⟨x*d+w*i, ?_⟩
    linear_combination x * hd + i * hx
  obtain ⟨c,hr⟩ := hr
  refine ⟨k,c,d,kl,ku,?_,?_⟩
  · apply mul_left_cancel₀ (show q^6 ≠ 0 by positivity)
    calc
      q^6 * (c^2+35*d^2) = (q^3*c)^2 + 35*(q^3*d)^2 := by ring
      _ = (x^2 + 35*L^2) * (a^2+35*b^2)^3 := by
        rw [←hr, ←hd]
        dsimp [r,i]
        ring
      _ = q^6 * (w*k^3) := by rw [hx,hk]; ring
  · change w*i = L*c-x*d
    apply mul_left_cancel₀ (show q^3 ≠ 0 by positivity)
    linear_combination L * hr - x * hd - i * hx

/-- The short list of norms forces a real quotient with numerator prime to 3. -/
lemma tiny (k c d w : ℤ) (kl : 1 ≤ k) (ku : k ≤ 6) (hw : w = 1 ∨ w = 4)
    (h : c^2+35*d^2 = w*k^3) : d = 0 ∧ ¬3 ∣ c := by
  have ht : w*k^3 ≤ 864 := by
    have hu : k^3 ≤ (6:ℤ)^3 := pow_le_pow_left₀ (by omega) ku 3
    rcases hw with rfl|rfl <;> linarith
  have cd : -29 ≤ c ∧ c ≤ 29 := by
    constructor
    · by_contra! he
      have : c ≤ -30 := by omega
      nlinarith [sq_nonneg d]
    · by_contra! he
      have : 30 ≤ c := by omega
      nlinarith [sq_nonneg d]
  have dd : -4 ≤ d ∧ d ≤ 4 := by
    constructor
    · by_contra! he
      have : d ≤ -5 := by omega
      nlinarith [sq_nonneg c]
    · by_contra! he
      have : 5 ≤ d := by omega
      nlinarith [sq_nonneg c]
  have table : ∀ j ∈ Finset.Icc (1:ℤ) 6, ∀ u ∈ Finset.Icc (-29:ℤ) 29,
      ∀ v ∈ Finset.Icc (-4:ℤ) 4, (u^2+35*v^2=j^3 ∨ u^2+35*v^2=4*j^3) →
        v=0 ∧ ¬3 ∣ u := by decide +kernel
  apply table k (Finset.mem_Icc.mpr ⟨kl,ku⟩) c (Finset.mem_Icc.mpr cd)
    d (Finset.mem_Icc.mpr dd)
  rcases hw with rfl|rfl
  · exact Or.inl (by simpa using h)
  · exact Or.inr h

/-- Whenever 3 divides the imaginary part of a cube, so does 9. -/
lemma obstruction (a b : ℤ) (h : (3:ℤ) ∣ b*(3*a^2-35*b^2)) :
    (9:ℤ) ∣ b*(3*a^2-35*b^2) := by
  obtain ⟨t,ht⟩ := h
  have h3 : (3:ℤ) ∣ b^3 := by
    refine ⟨12*b^3-a^2*b+t, ?_⟩
    linear_combination ht
  have p : Prime (3:ℤ) := by norm_num
  obtain ⟨z,hz⟩ := p.dvd_of_dvd_pow h3
  rw [hz]
  exact ⟨z*(a^2-105*z^2), by ring⟩

lemma primitive (q x L w : ℤ) (hq : 0 < q) (hc : IsCoprime q L)
    (par : (L = 12 ∧ w = 1) ∨ (L = 3 ∧ w = 4)) :
    x^2 + 35*L^2 ≠ w*q^3 := by
  intro hx
  obtain ⟨a,b,hl,ha,hb⟩ := small q x L hq hc
  obtain ⟨k,c,d,kl,ku,hn,hi⟩ := cubic q x a b L w hq hc hx hl ha hb
  obtain ⟨rfl,hc'⟩ := tiny k c d w kl ku (by omega) hn
  simp only [mul_zero,sub_zero] at hi
  have hg := obstruction a b (by rcases par with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega)
  rcases par with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

lemma coprime_three (z : ℤ) (h : ¬3 ∣ z) : IsCoprime z 3 := by
  rcases show z % 3 = 1 ∨ z % 3 = 2 by omega with hz|hz
  · exact ⟨1, -(z/3), by omega⟩
  · exact ⟨-1, z/3+1, by omega⟩

/-- If the right side is even, 4 divides both coordinates. -/
lemma even_case (x y : ℤ) (h : x^2 + 5040 = y^3) (he : 2 ∣ y) :
    ∃ a b : ℤ, x = 4*a ∧ y = 4*b ∧ a^2 + 315 = 4*b^3 := by
  have p : Prime (2:ℤ) := by norm_num
  obtain ⟨v,rfl⟩ := he
  have h1 : (2:ℤ) ∣ x^2 := ⟨4*v^3-2520, by linarith⟩
  obtain ⟨u,rfl⟩ := p.dvd_of_dvd_pow h1
  have h2 : (2:ℤ) ∣ u^2 := ⟨v^3-630, by linarith⟩
  obtain ⟨a,rfl⟩ := p.dvd_of_dvd_pow h2
  have h3 : (2:ℤ) ∣ v^3 := ⟨a^2+315, by linarith⟩
  obtain ⟨b,rfl⟩ := p.dvd_of_dvd_pow h3
  exact ⟨a,b,by ring,by ring,by linarith⟩

/-- All integral points have cube base divisible by three. -/
theorem forced_three (x y : ℤ) (h : x^2 + 5040 = y^3) : 3 ∣ y := by
  have hy : 0 < y := by
    by_contra! hz
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hz
    nlinarith [sq_nonneg x]
  by_contra hn
  by_cases he : 2 ∣ y
  · obtain ⟨a,b,_,hb,ha⟩ := even_case x y h he
    have co := coprime_three b (by omega)
    exact primitive b a 3 4 (by omega) co (.inr ⟨rfl,rfl⟩) (by linarith)
  · have co2 : IsCoprime y 2 := ⟨1,-(y/2),by omega⟩
    have co : IsCoprime y 12 := by
      have h4 : IsCoprime y (2^2) := co2.pow_right
      convert h4.mul_right (coprime_three y hn) using 1
      norm_num
    exact primitive y x 12 1 hy co (.inl ⟨rfl,rfl⟩) (by linarith)

theorem no_prime_cube (x : ℤ) (q : ℕ) (hq : q.Prime) :
    x^2 + 5040 ≠ (q:ℤ)^3 := by
  intro h
  have hq3 : 3 ∣ q := by exact_mod_cast forced_three x q h
  have he := ((Nat.dvd_prime hq).mp hq3).resolve_left (by decide)
  subst q
  norm_num at h
  linarith only [h, sq_nonneg x]

/-- In particular, primality is unnecessary for the fourth-power equation. -/
theorem no_fourth_cube (m y : ℤ) : m^4 + 5040 ≠ y^3 := by
  intro h
  have h3 := forced_three (m^2) y (by rw [←pow_mul]; exact h)
  obtain ⟨v,rfl⟩ := h3
  have p : Prime (3:ℤ) := by norm_num
  have hd : (3:ℤ) ∣ m^4 := ⟨9*v^3-1680, by linarith⟩
  obtain ⟨u,rfl⟩ := p.dvd_of_dvd_pow hd
  ring_nf at h
  omega

theorem empty : {m : ℕ | ∃ q : ℕ, q.Prime ∧ m ^ 4 + 5040 = q ^ 3} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro m ⟨q,_,h⟩
  exact no_fourth_cube m q (by exact_mod_cast h)

end Cube5040

theorem OMA.solution : OMA.R_oeis_a159082_R3.H3 := by
  unfold OMA.R_oeis_a159082_R3.H3
  rw [Cube5040.empty]
  exact Set.finite_empty
