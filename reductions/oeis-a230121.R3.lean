import OMAStatements.S_oeis_a230121

/-! Two constructions for Sun's triangular sums. Setting t = z + 1 turns a
representation of 4n + 13 by two squares with a gap of at least five into a
solution. Smaller gaps force n + 2 or n + 3 to be triangular. The n + 2 case
is already covered by the mod-five constructions of reduction R1 (PR 58154).

In the n + 3 case the two-square representation by consecutive integers is primitive.
If 4n + 13 is composite, composition of two-square representations supplies
another representation, at least one of which has sufficient gap.
Polynomial witnesses for thirteen classes of k modulo 15 on n = k(k+1)/2 - 3
leave just k congruent to 4 or 10, and 4n + 13 prime, in H1.

A second construction uses two affine translates of an integral vector on
X² + Y² + Z² = T². It gives two progressions for every positive j, r, s,
with period r² + (2j+3)rs + (2j²+4j+1)s². For j=r=s=1 this period is 13.
The six exclusions and the three mod-five witnesses below are taken from R1. -/

namespace OMA.R_oeis_a230121_R3

/-- The thin exceptional family where n + 3 is triangular and 4n + 13 is prime. -/
def H1 : Prop := ∀ n k : ℕ, 12 < n → (k % 15 = 4 ∨ k % 15 = 10) →
    k*(k+1) = 2*(n+3) → (4*n+13).Prime → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2

/-- Outside the triangular exception and the affine families, only an odd
valuation at a prime congruent to three modulo four obstructs the construction. -/
def H2 : Prop := ∀ n : ℕ, 12 < n → (n % 5 = 0 ∨ n % 5 = 2) →
    (¬ ∃ k : ℕ, k*(k+1) = 2*(n+3)) →
    (∃ q ∈ (4*n+13).primeFactors, q%4=3 ∧ ¬ Even (padicValNat q (4*n+13))) →
    (¬ ∃ j r s m : ℕ, 1 ≤ j ∧ 1 ≤ r ∧ 1 ≤ s ∧ 2 ≤ m ∧
      (n+1 = m*(r^2+(2*j+3)*r*s+(2*j^2+4*j+1)*s^2)+j ∨
       n+j+2 = m*(r^2+(2*j+3)*r*s+(2*j^2+4*j+1)*s^2))) → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2

lemma tri_sum (x y z t : ℕ)
    (h : x * (x + 1) + y * (y + 1) + z * (z + 1) = t * (t + 1)) :
    x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  have half (a : ℕ) : a * (a+1) / 2 * 2 = a * (a+1) :=
    Nat.div_mul_cancel (Nat.even_mul_succ_self a).two_dvd
  have := half x
  have := half y
  have := half z
  have := half t
  omega

lemma affine_shifts (j X Y Z T n : ℕ)
    (hx : 2 ≤ X) (hxy : X < Y) (hyz : Y+j ≤ Z) (hzt : Z ≤ T)
    (hnorm : X^2 + Y^2 + Z^2 = T^2)
    (hortho : X + (2*j+1)*T = Y + (2*j+1)*Z)
    (hn : n+1 = X+Y+Z+j ∨ n+j+2 = X+Y+Z) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  rcases hn with hn | hn
  · have hX : X = X-1+1 := by omega
    refine ⟨X-1, Y, Z+j, T+j, by omega, by omega, by omega, by omega, tri_sum _ _ _ _ ?_⟩
    generalize X-1 = a at *
    rw [hX] at hnorm hortho
    nlinarith only [hnorm, hortho]
  · have hY : Y = Y-1+1 := by omega
    have hZ : Z = Z-(j+1)+(j+1) := by omega
    have hT : T = T-(j+1)+(j+1) := by omega
    refine ⟨X, Y-1, Z-(j+1), T-(j+1), by omega, by omega, by omega, by omega, tri_sum _ _ _ _ ?_⟩
    generalize Y-1 = b at *
    generalize Z-(j+1) = c at *
    generalize T-(j+1) = d at *
    rw [hY,hZ,hT] at hnorm hortho
    nlinarith only [hnorm, hortho]

lemma quadratic_families (j r s m n : ℕ) (hj : 1 ≤ j) (hr : 1 ≤ r) (hs : 1 ≤ s) (hm : 2 ≤ m)
    (hn : n+1 = m*(r^2+(2*j+3)*r*s+(2*j^2+4*j+1)*s^2)+j ∨
      n+j+2 = m*(r^2+(2*j+3)*r*s+(2*j^2+4*j+1)*s^2)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
      x*(x+1)/2+y*(y+1)/2+z*(z+1)/2=t*(t+1)/2 := by
  let X := m*r*s
  let Y := m*(r*s+(2*j+1)*s^2)
  let Z := m*(r^2+(2*j+1)*r*s+2*j*(j+1)*s^2)
  let T := Z+m*s^2
  apply affine_shifts j X Y Z T n
  · dsimp [X]
    calc
      2 = 2*1*1 := by decide
      _ ≤ m*r*s := Nat.mul_le_mul (Nat.mul_le_mul hm hr) hs
  · dsimp [X,Y]
    nlinarith only [show 0 < m*((2*j+1)*s^2) by positivity]
  · dsimp [Y,Z]
    obtain ⟨k,rfl⟩ : ∃ k, j=k+1 := ⟨j-1, by omega⟩
    obtain ⟨u,rfl⟩ : ∃ u, r=u+1 := ⟨r-1, by omega⟩
    obtain ⟨v,rfl⟩ : ∃ v, s=v+1 := ⟨s-1, by omega⟩
    obtain ⟨w,rfl⟩ : ∃ w, m=w+2 := ⟨m-2, by omega⟩
    ring_nf
    omega
  · dsimp [T]
    omega
  · dsimp [T,Z,Y,X]
    ring
  · dsimp [T,Z,Y,X]
    ring
  · dsimp [X,Y,Z]
    convert hn using 2 <;> ring

lemma two_square_witness (n A B : ℕ) (h : 4*n+13 = A^2+B^2) (hgap : B+5 ≤ A) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
      x*(x+1)/2+y*(y+1)/2+z*(z+1)/2=t*(t+1)/2 := by
  have sqpar (a : ℕ) : a^2%2 = a%2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> simp [ha]
  have par : (A%2+B%2)%2=1 := by
    calc
      _ = (A^2 + B^2)%2 := by rw [Nat.add_mod (A^2) (B^2), sqpar, sqpar]
      _ = (4*n+13)%2 := by rw [h]
      _ = 1 := by omega
  let x := (A-B-3)/2
  let y := x+B
  have hx : 0 < x := by dsimp [x]; omega
  have hA : A = x+y+3 := by dsimp [x,y]; omega
  have hB : y=x+B := rfl
  have hxy : x ≤ y := by omega
  let u := x*(x+1)/2
  let v := y*(y+1)/2
  have half (a : ℕ) : a*(a+1)/2*2 = a*(a+1) :=
    Nat.div_mul_cancel (Nat.even_mul_succ_self a).two_dvd
  have hu : u*2 = x*(x+1) := half x
  have hv : v*2 = y*(y+1) := half y
  have hu1 : 1 ≤ u := by nlinarith [show 1 ≤ x by omega]
  have hyv : y ≤ v := by nlinarith [Nat.mul_le_mul_left y (show 2 ≤ y+1 by omega)]
  let z := u+v-1
  have hz : z+1 = u+v := by dsimp [z]; omega
  refine ⟨x,y,z,z+1,hx,hxy,by omega,?_,?_⟩
  · rw [hA] at h
    dsimp [y] at h hv ⊢
    nlinarith only [h,hu,hv,hz]
  · change u+v+z*(z+1)/2=(z+1)*(z+1+1)/2
    have h1 := half z
    have h2 := half (z+1)
    nlinarith only [h1,h2,hz]

lemma two_square_or_triangular_shift (n : ℕ)
    (hfactor : ∀ q ∈ (4*n+13).primeFactors, q%4=3 → Even (padicValNat q (4*n+13))) :
    (∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
      x*(x+1)/2+y*(y+1)/2+z*(z+1)/2=t*(t+1)/2) ∨
    ∃ k : ℕ, k*(k+1)=2*(n+2) ∨ k*(k+1)=2*(n+3) := by
  obtain ⟨a,b,h⟩ := Nat.eq_sq_add_sq_iff.mpr hfactor
  wlog hab : b ≤ a generalizing a b
  · exact this b a (by simpa [add_comm] using h) (by omega)
  by_cases gap : b+5 ≤ a
  · exact Or.inl (two_square_witness n a b h gap)
  right
  have ha : a=b ∨ a=b+1 ∨ a=b+2 ∨ a=b+3 ∨ a=b+4 := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · ring_nf at h
    omega
  · exact ⟨b, Or.inr (by nlinarith only [h])⟩
  · ring_nf at h
    omega
  · exact ⟨b+1, Or.inl (by nlinarith only [h])⟩
  · ring_nf at h
    omega


lemma near_pair_forced (n k a b : ℕ) (hk : k*(k+1)=2*(n+3))
    (hs : 4*n+13=a^2+b^2)
    (hno : ¬ (∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
      x*(x+1)/2+y*(y+1)/2+z*(z+1)/2=t*(t+1)/2)) :
    (a=k+1 ∧ b=k) ∨ (b=k+1 ∧ a=k) := by
  wlog hba : b ≤ a generalizing a b
  · exact Or.symm (this b a (by simpa [add_comm] using hs) (by omega))
  have hb : a < b+5 := by
    by_contra! bad
    exact hno (two_square_witness n a b hs bad)
  have ha : a=b ∨ a=b+1 ∨ a=b+2 ∨ a=b+3 ∨ a=b+4 := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · ring_nf at hs
    omega
  · have he : b = k := by
      rcases lt_trichotomy b k with lt | eq | gt
      · have := Nat.mul_le_mul (show b+1 ≤ k by omega) (show b+2 ≤ k+1 by omega)
        nlinarith
      · exact eq
      · have := Nat.mul_le_mul (show k+1 ≤ b by omega) (show k+2 ≤ b+1 by omega)
        nlinarith
    exact Or.inl ⟨by omega, he⟩
  · ring_nf at hs
    omega
  · have hsmall : (b+1)*(b+2)=2*(n+2) := by nlinarith only [hs]
    have hb_lt : b+1 < k := by
      by_contra! hle
      have := Nat.mul_le_mul hle (show k+1 ≤ b+2 by omega)
      omega
    have := Nat.mul_le_mul (show b+2 ≤ k by omega) (show b+3 ≤ k+1 by omega)
    nlinarith
  · ring_nf at hs
    omega

lemma scaled_pair (n k u x y : ℕ) (hu : 1 < u)
    (hk : k*(k+1)=2*(n+3)) (hs : 4*n+13=(u*x)^2+(u*y)^2)
    (hno : ¬ (∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
      x*(x+1)/2+y*(y+1)/2+z*(z+1)/2=t*(t+1)/2)) : False := by
  have h := near_pair_forced n k (u*x) (u*y) hk hs hno
  have hxd : u ∣ u*x := by simp
  have hyd : u ∣ u*y := by simp
  have hu' : u ∣ Nat.gcd k (k+1) := by
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Nat.dvd_gcd (h2 ▸ hyd) (h1 ▸ hxd)
    · exact Nat.dvd_gcd (h2 ▸ hxd) (h1 ▸ hyd)
  simp at hu'
  omega

lemma composite_pair (n k x y u v : ℕ) (hk : k*(k+1)=2*(n+3))
    (hp : (x^2+y^2)*(u^2+v^2)=4*n+13) (hf : 1 < x^2+y^2) (hg : 1 < u^2+v^2)
    (hno : ¬ (∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
      x*(x+1)/2+y*(y+1)/2+z*(z+1)/2=t*(t+1)/2)) : False := by
  wlog hxy : y ≤ x generalizing x y
  · apply this y x (by simpa [add_comm] using hp) (by simpa [add_comm] using hf) (by omega)
  wlog huv : v ≤ u generalizing u v
  · apply this v u (by simpa [add_comm] using hg) (by simpa [add_comm] using hp) (by omega)
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · apply scaled_pair n k x u v (by by_contra! hn; interval_cases x <;> simp_all) hk _ hno
    rw [← hp]
    ring
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · apply scaled_pair n k u x y (by by_contra! hn; interval_cases u <;> simp_all) hk _ hno
    rw [← hp]
    ring
  have hx : y < x := by
    by_contra! rev
    obtain rfl : x=y := by omega
    ring_nf at hp
    omega
  have hu : v < u := by
    by_contra! rev
    obtain rfl : u=v := by omega
    ring_nf at hp
    omega
  have hxuvu : y*v ≤ x*u := Nat.mul_le_mul hxy huv
  have hdiff : x*u-y*v + y*v = x*u := Nat.sub_add_cancel hxuvu
  have hNorm : 4*n+13=(x*u-y*v)^2+(x*v+y*u)^2 := by
    rw [← hp]
    generalize x*u-y*v = c at *
    nlinarith only [congrArg (fun a : ℕ => a^2) hdiff,
      congrArg (fun a : ℕ => 2*(y*v)*a) hdiff]
  have hsmax : x*v+y*u < x*u+y*v := by
    obtain ⟨e,he⟩ : ∃ e, x=y+(e+1) := ⟨x-y-1,by omega⟩
    obtain ⟨f,hf⟩ : ∃ f, u=v+(f+1) := ⟨u-v-1,by omega⟩
    rw [he,hf]
    ring_nf
    omega
  have positive : 0 < y*v := Nat.mul_pos hy hv
  have hforced := near_pair_forced n k _ _ hk hNorm hno
  have hklt : k+1 < x*u+y*v := by rcases hforced with ⟨e,f⟩|⟨e,f⟩ <;> omega
  have hplus (b : ℕ) (hb : x*v=b+y*u ∨ y*u=b+x*v) :
      4*n+13=(x*u+y*v)^2+b^2 := by
    rw [← hp]
    rcases hb with he | he
    · nlinarith only [congrArg (fun a : ℕ => a^2) he,
        congrArg (fun a : ℕ => 2*(y*u)*a) he]
    · nlinarith only [congrArg (fun a : ℕ => a^2) he,
        congrArg (fun a : ℕ => 2*(x*v)*a) he]
  rcases le_total (y*u) (x*v) with h | h
  · have h' := near_pair_forced n k _ _ hk (hplus (x*v-y*u) (Or.inl (by omega))) hno
    omega
  · have h' := near_pair_forced n k _ _ hk (hplus (y*u-x*v) (Or.inr (by omega))) hno
    omega

lemma composite_triangular_shift (n k : ℕ) (hk : k*(k+1)=2*(n+3))
    (hcomp : ¬(4*n+13).Prime) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
      x*(x+1)/2+y*(y+1)/2+z*(z+1)/2=t*(t+1)/2 := by
  by_contra hno
  have hsum : 4*n+13=k^2+(k+1)^2 := by nlinarith
  have hneg := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime hsum (by simp)
  obtain ⟨f,g,hf,hg,he⟩ := (Nat.not_prime_iff_exists_mul_eq (show 2 ≤ 4*n+13 by omega)).mp hcomp
  have hf1 : 1 < f := by by_contra! h; interval_cases f <;> simp_all <;> omega
  have hg1 : 1 < g := by by_contra! h; interval_cases g <;> simp_all <;> omega
  obtain ⟨x,y,hs⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one
    (ZMod.isSquare_neg_one_of_dvd (show f ∣ 4*n+13 from ⟨g,he.symm⟩) hneg)
  obtain ⟨u,v,ht⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one
    (ZMod.isSquare_neg_one_of_dvd (show g ∣ 4*n+13 from ⟨f,by rw [← he,mul_comm]⟩) hneg)
  exact composite_pair n k x y u v hk (by simpa [← hs,← ht] using he)
    (by simpa [← hs] using hf1) (by simpa [← ht] using hg1) hno

lemma triangularSum13 (x y z t n : ℕ) (pos : 0 < x) (xy : x ≤ y) (yz : y ≤ z)
    (hs : x+y+z = n) (ht : x*(x+1)+y*(y+1)+z*(z+1)=t*(t+1)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
      x*(x+1)/2+y*(y+1)/2+z*(z+1)/2=t*(t+1)/2 := by
  exact ⟨x,y,z,t,pos,xy,yz,hs,tri_sum _ _ _ _ ht⟩

/-- Thirteen residue classes of the triangular-minus-three sequence. -/
lemma triangularMinusThree (k n : ℕ) (hkn : k*(k+1) = 2*n+6) (hn : 0 < n)
    (hex : n ∉ ({1, 2, 4, 5, 7, 12} : Set ℕ)) (hr4 : k%15 ≠ 4) (hr10 : k%15 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
      x*(x+1)/2+y*(y+1)/2+z*(z+1)/2=t*(t+1)/2 := by
  by_cases small : k < 30
  · interval_cases k <;> (try norm_num at hkn) <;> (try norm_num at hr4) <;> (try norm_num at hr10) <;> try omega
    · exact triangularSum13 1 1 1 2 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · have ne : n ≠ 12 := by intro h; apply hex; simp [h]
      omega
    · exact triangularSum13 2 4 12 13 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 2 9 14 17 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 4 5 24 25 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 3 10 29 31 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 3 13 47 49 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 1 15 59 61 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 2 32 54 63 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 3 29 70 76 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 3 54 60 81 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 2 62 69 93 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 1 48 101 112 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 2 39 127 133 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 4 40 163 168 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 1 61 166 177 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 2 69 179 192 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 4 67 202 213 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 1 108 188 217 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 2 134 212 251 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 2 44 329 332 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 3 68 332 339 n (by decide) (by decide) (by decide) (by omega) (by decide)
    · exact triangularSum13 4 75 353 361 n (by decide) (by decide) (by decide) (by omega) (by decide)
  · let m := k/30-1
    let r := k%30
    have hk : k = 30*(m+1)+r := by dsimp [m,r]; omega
    have hbound : r < 30 := Nat.mod_lt _ (by decide)
    have h4 : r ≠ 4 ∧ r ≠ 19 := by dsimp [r]; omega
    have h10 : r ≠ 10 ∧ r ≠ 25 := by dsimp [r]; omega
    rw [hk] at hkn
    generalize hr : r = j at hkn hbound h4 h10
    interval_cases j <;> try omega
    · apply triangularSum13 (12*m^2+28*m+15) (66*m^2+127*m+60) (372*m^2+760*m+387) (378*m^2+771*m+392) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (18*m^2+45*m+27) (108*m^2+228*m+119) (324*m^2+672*m+347) (342*m^2+711*m+368) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (18*m^2+39*m+20) (216*m^2+462*m+246) (216*m^2+474*m+259) (306*m^2+663*m+358) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (120*m^2+268*m+149) (120*m^2+268*m+149) (210*m^2+469*m+260) (270*m^2+603*m+335) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (12*m^2+32*m+20) (66*m^2+149*m+83) (372*m^2+884*m+524) (378*m^2+897*m+531) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (120*m^2+292*m+177) (120*m^2+292*m+177) (210*m^2+511*m+309) (270*m^2+657*m+398) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (18*m^2+45*m+27) (216*m^2+534*m+329) (216*m^2+546*m+344) (306*m^2+765*m+477) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (120*m^2+308*m+197) (120*m^2+308*m+197) (210*m^2+539*m+344) (270*m^2+693*m+443) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (12*m^2+28*m+15) (66*m^2+181*m+123) (372*m^2+976*m+639) (378*m^2+993*m+651) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (120*m^2+332*m+229) (120*m^2+332*m+229) (210*m^2+581*m+400) (270*m^2+747*m+515) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (18*m^2+51*m+35) (216*m^2+606*m+424) (216*m^2+618*m+441) (306*m^2+867*m+613) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (18*m^2+45*m+27) (108*m^2+312*m+224) (324*m^2+948*m+692) (342*m^2+999*m+728) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (12*m^2+32*m+20) (66*m^2+203*m+155) (372*m^2+1100*m+812) (378*m^2+1119*m+827) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (12*m^2+40*m+32) (66*m^2+193*m+140) (372*m^2+1132*m+860) (378*m^2+1149*m+872) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (18*m^2+63*m+54) (108*m^2+336*m+260) (324*m^2+996*m+764) (342*m^2+1053*m+809) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (18*m^2+57*m+44) (216*m^2+678*m+531) (216*m^2+690*m+550) (306*m^2+969*m+766) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (120*m^2+388*m+313) (120*m^2+388*m+313) (210*m^2+679*m+547) (270*m^2+873*m+704) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (12*m^2+44*m+39) (66*m^2+215*m+174) (372*m^2+1256*m+1059) (378*m^2+1275*m+1074) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (120*m^2+412*m+353) (120*m^2+412*m+353) (210*m^2+721*m+617) (270*m^2+927*m+794) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (18*m^2+63*m+54) (216*m^2+750*m+650) (216*m^2+762*m+671) (306*m^2+1071*m+936) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (120*m^2+428*m+381) (120*m^2+428*m+381) (210*m^2+749*m+666) (270*m^2+963*m+857) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (12*m^2+40*m+32) (66*m^2+247*m+230) (372*m^2+1348*m+1220) (378*m^2+1371*m+1242) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (120*m^2+452*m+425) (120*m^2+452*m+425) (210*m^2+791*m+743) (270*m^2+1017*m+956) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (18*m^2+69*m+65) (216*m^2+822*m+781) (216*m^2+834*m+804) (306*m^2+1173*m+1123) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (18*m^2+63*m+54) (108*m^2+420*m+407) (324*m^2+1272*m+1247) (342*m^2+1341*m+1313) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring
    · apply triangularSum13 (12*m^2+44*m+39) (66*m^2+269*m+273) (372*m^2+1472*m+1455) (378*m^2+1497*m+1481) n
      all_goals first | positivity | (ring_nf at hkn ⊢ <;> omega) | ring

lemma half_eq (a : ℕ) : a * (a + 1) / 2 * 2 = a * (a + 1) :=
  Nat.div_mul_cancel (Nat.even_mul_succ_self a).two_dvd

lemma tri_sum_rev (x y z t : ℕ)
    (h : x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2) :
    x * (x + 1) + y * (y + 1) + z * (z + 1) = t * (t + 1) := by
  have hx := half_eq x
  have hy := half_eq y
  have hz := half_eq z
  have ht := half_eq t
  generalize x * (x + 1) = A at *
  generalize y * (y + 1) = B at *
  generalize z * (z + 1) = C at *
  generalize t * (t + 1) = D at *
  omega

lemma excl (n x y z t : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 5 ∨ n = 7 ∨ n = 12)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hs : x + y + z = n)
    (ht : x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2) : False := by
  have key := tri_sum_rev x y z t ht
  have htn : t ≤ n := by
    by_contra hc
    push Not at hc
    subst hs
    have hc' : x + y + z + 1 ≤ t := hc
    nlinarith [Nat.zero_le (x * y), Nat.zero_le (y * z), Nat.zero_le (x * z),
      Nat.mul_le_mul hc' hc']
  obtain rfl : z = n - x - y := by omega
  have hxn : x ≤ n := by omega
  have hyn : y ≤ n := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases x <;> interval_cases y <;>
    first
    | omega
    | (interval_cases t <;> omega)

lemma outside_residual (n : ℕ) (hn : 12 < n) (h : ¬ (n % 5 = 0 ∨ n % 5 = 2)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  have cases : n % 5 = 1 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases cases with g | g | g
  · obtain ⟨s, rfl⟩ : ∃ s, n = 5 * s + 6 := ⟨n / 5 - 1, by omega⟩
    exact ⟨s + 1, 2 * s + 2, 2 * s + 3, 3 * s + 4, by omega, by omega, by omega, by omega,
      tri_sum _ _ _ _ (by ring)⟩
  · obtain ⟨s, rfl⟩ : ∃ s, n = 5 * s + 3 := ⟨n / 5, by omega⟩
    exact ⟨s + 1, 2 * s + 1, 2 * s + 1, 3 * s + 2, by omega, by omega, by omega, by omega,
      tri_sum _ _ _ _ (by ring)⟩
  · obtain ⟨s, rfl⟩ : ∃ s, n = 5 * s + 4 := ⟨n / 5, by omega⟩
    have hs1 : 1 ≤ s := by omega
    exact ⟨s, 2 * s + 2, 2 * s + 2, 3 * s + 3, by omega, by omega, by omega, by omega,
      tri_sum _ _ _ _ (by ring)⟩

lemma triangular_mod_five (k n : ℕ) (h : k*(k+1) = 2*(n+2)) :
    ¬ (n%5 = 0 ∨ n%5 = 2) := by
  have hh := congrArg (· % 5) h
  rw [Nat.mul_mod k, Nat.add_mod k, Nat.mul_mod 2, Nat.add_mod n] at hh
  have hk : k % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases e : k%5 <;> rintro (h0 | h0) <;> simp [h0] at hh

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230121.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, missing⟩
    by_contra excluded
    apply missing
    by_cases large : 12 < n
    · by_cases residues : n%5 = 0 ∨ n%5 = 2
      · by_cases thin : ∃ k : ℕ, k*(k+1)=2*(n+3)
        · obtain ⟨k,hk⟩ := thin
          by_cases hp : (4*n+13).Prime
          · by_cases hard : k%15=4 ∨ k%15=10
            · exact h1 n k large hard hk hp
            · apply triangularMinusThree k n (by omega) hn _ (by omega) (by omega)
              simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using excluded
          · exact composite_triangular_shift n k hk hp
        by_cases factor : ∀ q ∈ (4*n+13).primeFactors, q%4=3 → Even (padicValNat q (4*n+13))
        · rcases two_square_or_triangular_shift n factor with doneRep | ⟨k,hk | hk⟩
          · exact doneRep
          · exact (triangular_mod_five k n hk residues).elim
          · exact (thin ⟨k,hk⟩).elim
        push Not at factor
        by_cases family : ∃ j r s m : ℕ, 1 ≤ j ∧ 1 ≤ r ∧ 1 ≤ s ∧ 2 ≤ m ∧
          (n+1 = m*(r^2+(2*j+3)*r*s+(2*j^2+4*j+1)*s^2)+j ∨
           n+j+2 = m*(r^2+(2*j+3)*r*s+(2*j^2+4*j+1)*s^2))
        · obtain ⟨j,r,s,m,hj,hr,hs,hm,hf⟩ := family
          exact quadratic_families j r s m n hj hr hs hm hf
        exact h2 n large residues thin factor family
      · exact outside_residual n large residues
    · have small : n = 3 ∨ n = 6 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
      rcases small with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1,1,1,2, by decide⟩
      · exact ⟨1,2,3,4, by decide⟩
      · exact ⟨2,3,3,5, by decide⟩
      · exact ⟨1,4,4,6, by decide⟩
      · exact ⟨1,3,6,7, by decide⟩
      · exact ⟨2,4,5,7, by decide⟩
  · intro hn
    refine ⟨by omega, ?_⟩
    rintro ⟨x,y,z,t,hx,hxy,hyz,hs,ht⟩
    exact excl n x y z t hn hx hxy hyz hs ht

end OMA.R_oeis_a230121_R3
