import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1
import Mathlib

-- Credit: @William7743
/-
# Quaternion lifts for the large prime descent

Replace the arbitrary input triple and its gcd by two representation
questions for primes. These are sufficient conditions. The existence
of the representations is left open.

For the norm w² + 135a² + 5b² + 27c² = 2p the residue of p modulo
three determines which of w and b is divisible by three. Substituting
w = 3y or b = 3y gives the two different ternary forms in H1 and H2.
The pair inequalities ask for at least two nonzero ternary coordinates.
They force all three pair sums with w² strictly between zero and 2p.
None can equal p, by divisibility by three or five.

The matrix in similitude is half the numerator of conjugation by
a quaternion of this norm, in a basis with i = jk, j² = -5, k² = -27.
Its diagonal entries are precisely those pair sums minus p. Changing
signs on the primitive input avoids a common factor p in the image.
The determinant excludes every other common prime. Row sums give
oddness. Scaling back by g/p completes the descent.

The starting point is the gcd normalization in the parent by
@TheBeems. The cofactor argument also appears in my separate
small prime proof, where the maps depend on dyadic residue classes.
-/

namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 503 < p → p%3 = 1 →
    ∃ x y z t : ℤ, 5*x^2 + 9*(y^2 + 3*z^2 + 15*t^2) = 2*(p:ℤ) ∧
      0 < y^2 + z^2 ∧ 0 < y^2 + t^2 ∧ 0 < z^2 + t^2

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 503 < p → p%3 = 2 →
    ∃ x y z t : ℤ, x^2 + 9*(5*y^2 + 3*z^2 + 15*t^2) = 2*(p:ℤ) ∧
      0 < y^2 + z^2 ∧ 0 < y^2 + t^2 ∧ 0 < z^2 + t^2

lemma small_unit {p : ℕ} {s : ℤ} (hs : 0 < s) (ht : s < 2*(p:ℤ))
    (hne : s ≠ (p:ℤ)) : ¬ (p:ℤ) ∣ s - p := by
  intro hd
  have hle := Nat.le_of_dvd (show 0 < (s - (p:ℤ)).natAbs by omega)
    (Int.natCast_dvd.mp hd)
  omega

set_option maxHeartbeats 750000 in
lemma parameters (h1 : H1) (h2 : H2) {p : ℕ} (hp : p.Prime) (hb : 503 < p) :
    ∃ w a b c : ℤ, w^2 + 135*a^2 + 5*b^2 + 27*c^2 = 2*(p:ℤ) ∧
      (¬ (p:ℤ) ∣ w^2 + 135*a^2 - p) ∧ (¬ (p:ℤ) ∣ w^2 + 5*b^2 - p) ∧
      (¬ (p:ℤ) ∣ w^2 + 27*c^2 - p) := by
  have h3 : ¬ (3:ℤ) ∣ (p:ℤ) := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (by exact_mod_cast h)
    omega
  have h5 : ¬ (5:ℤ) ∣ (p:ℤ) := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
      (by exact_mod_cast h)
    omega
  have aux : ∃ w a b c : ℤ, w^2 + 135*a^2 + 5*b^2 + 27*c^2 = 2*(p:ℤ) ∧
      (3 ∣ w^2 + 135*a^2 ∨ 3 ∣ 5*b^2 + 27*c^2) ∧
      0 < w^2 + 135*a^2 ∧ 0 < 5*b^2 + 27*c^2 ∧
      0 < w^2 + 5*b^2 ∧ 0 < 135*a^2 + 27*c^2 ∧
      0 < w^2 + 27*c^2 ∧ 0 < 135*a^2 + 5*b^2 := by
    rcases (show p%3 = 1 ∨ p%3 = 2 by omega) with he | he
    · obtain ⟨x,y,z,t,h,hyz,hyt,hzt⟩ := h1 p hp hb he
      have hx : x ≠ 0 := by intro hh; rw [hh] at h; norm_num at h; omega
      have hx2 := sq_pos_of_ne_zero hx
      refine ⟨3*y,t,x,z,by linarith,Or.inl ⟨3*y^2+45*t^2, by ring⟩,?_,?_,?_,?_,?_,?_⟩ <;>
        nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg t]
    · obtain ⟨x,y,z,t,h,hyz,hyt,hzt⟩ := h2 p hp hb he
      have hx : x ≠ 0 := by intro hh; rw [hh] at h; norm_num at h; omega
      have hx2 := sq_pos_of_ne_zero hx
      refine ⟨x,t,3*y,z,by linarith,Or.inr ⟨15*y^2+9*z^2, by ring⟩,?_,?_,?_,?_,?_,?_⟩ <;>
        nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg t]
  obtain ⟨w,a,b,c,h,hd,s₁,t₁,s₂,t₂,s₃,t₃⟩ := aux
  refine ⟨w,a,b,c,h,small_unit s₁ (by omega) ?_,small_unit s₂ (by omega) ?_,
    small_unit s₃ (by omega) ?_⟩
  · omega
  · intro hh
    exact h3 ⟨45*a^2+9*c^2, by linarith⟩
  · intro hh
    exact h5 ⟨27*a^2+b^2, by linarith⟩

set_option maxHeartbeats 1200000 in
lemma similitude {p w a b c : ℤ} (hn : w^2 + 135*a^2 + 5*b^2 + 27*c^2 = 2*p) :
    let A := w^2+135*a^2-p
    let B := 5*a*b-w*c
    let C := 27*a*c+w*b
    let D := 27*(5*a*b+w*c)
    let E := w^2+5*b^2-p
    let F := 27*(b*c-w*a)
    let G := 5*(27*a*c-w*b)
    let H := 5*(b*c+w*a)
    let I := w^2+27*c^2-p
    A*(E*I-F*H) + B*(F*G-D*I) + C*(D*H-E*G) = p^3 ∧
    ∀ x y z : ℤ, 135*(A*x+B*y+C*z)^2 + 5*(D*x+E*y+F*z)^2 + 27*(G*x+H*y+I*z)^2 =
      p^2 * (135*x^2+5*y^2+27*z^2) := by
  dsimp only
  constructor
  · qify at hn ⊢
    rw [show (p:ℚ) = ((w:ℚ)^2 + 135*(a:ℚ)^2 + 5*(b:ℚ)^2 + 27*(c:ℚ)^2) / 2 by linarith]
    ring
  · intro x y z
    qify at hn ⊢
    rw [show (p:ℚ) = ((w:ℚ)^2 + 135*(a:ℚ)^2 + 5*(b:ℚ)^2 + 27*(c:ℚ)^2) / 2 by linarith]
    ring

lemma row_odd {r s t x y z : ℤ} (h : (r+s+t)%2=1)
    (hx : x%2=1) (hy : y%2=1) (hz : z%2=1) : (r*x+s*y+t*z)%2=1 := by
  obtain ⟨i,hi⟩ : (2:ℤ) ∣ x-1 := by omega
  obtain ⟨j,hj⟩ : (2:ℤ) ∣ y-1 := by omega
  obtain ⟨k,hk⟩ : (2:ℤ) ∣ z-1 := by omega
  rw [show r*x+s*y+t*z = (r+s+t)+2*(r*i+s*j+t*k) by
    linear_combination r*hi + s*hj + t*hk]
  omega

lemma square_parity (x : ℤ) : 2 ∣ x^2-x := by
  rcases (show (∃ t, x = 2*t) ∨ (∃ t, x = 2*t+1) by
    by_cases h : x%2=0
    · exact .inl ⟨x/2,by omega⟩
    · exact .inr ⟨x/2,by omega⟩) with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact ⟨2*t^2-t, by ring⟩
  · exact ⟨2*t^2+t, by ring⟩

lemma row_sums {p w a b c : ℤ} (hp : p%2 = 1)
    (hn : w^2 + 135*a^2 + 5*b^2 + 27*c^2 = 2*p) :
    ((w^2+135*a^2-p)+(5*a*b-w*c)+(27*a*c+w*b))%2=1 ∧
    (27*(5*a*b+w*c)+(w^2+5*b^2-p)+27*(b*c-w*a))%2=1 ∧
    (5*(27*a*c-w*b)+5*(b*c+w*a)+(w^2+27*c^2-p))%2=1 := by
  have hw := square_parity w
  have ha := square_parity a
  have hb := square_parity b
  have hc := square_parity c
  obtain ⟨k,hk⟩ : 2 ∣ w+a+b+c := by omega
  refine ⟨?_,?_,?_⟩
  · rw [show (w^2+135*a^2-p)+(5*a*b-w*c)+(27*a*c+w*b) =
      2*((w+a)*k + 67*a^2 + 2*a*b - w*c + 13*a*c - w*a) - p by
        linear_combination (w+a)*hk]
    omega
  · rw [show 27*(5*a*b+w*c)+(w^2+5*b^2-p)+27*(b*c-w*a) =
      2*((w+b)*k + 67*a*b + 13*w*c + 2*b^2 + 13*b*c - 14*w*a - w*b) - p by
        linear_combination (w+b)*hk]
    omega
  · rw [show 5*(27*a*c-w*b)+5*(b*c+w*a)+(w^2+27*c^2-p) =
      2*((w+c)*k + 67*a*c - 3*w*b + 2*b*c + 2*w*a + 13*c^2 - w*c) - p by
        linear_combination (w+c)*hk]
    omega

lemma remove {p : ℕ} (hp : p.Prime) {r s : ℤ}
    (h : (p : ℤ) ∣ r*s) (hr : ¬ (p : ℤ) ∣ r) : (p : ℤ) ∣ s := by
  rw [Int.natCast_dvd, Int.natAbs_mul] at h
  exact Int.natCast_dvd.mpr ((hp.dvd_mul.mp h).resolve_left (mt Int.natCast_dvd.mpr hr))

lemma det_dvd {p : ℕ} (hp : p.Prime) {x y z : ℤ}
    (hx : x.natAbs.gcd (y.natAbs.gcd z.natAbs) = 1)
    {A B C D E F G H I : ℤ}
    (h : (p:ℤ) ∣ A*x+B*y+C*z) (k : (p:ℤ) ∣ D*x+E*y+F*z) (l : (p:ℤ) ∣ G*x+H*y+I*z) :
    (p:ℤ) ∣ A*(E*I-F*H)+B*(F*G-D*I)+C*(D*H-E*G) := by
  by_contra hn
  have comb (i j m : ℤ) :
      (p:ℤ) ∣ i*(A*x+B*y+C*z) + j*(D*x+E*y+F*z) + m*(G*x+H*y+I*z) :=
    dvd_add (dvd_add (dvd_mul_of_dvd_right h i) (dvd_mul_of_dvd_right k j))
      (dvd_mul_of_dvd_right l m)
  apply hp.not_dvd_one
  rw [← hx]
  refine Nat.dvd_gcd (Int.natCast_dvd.mp (remove hp ?_ hn))
    (Nat.dvd_gcd (Int.natCast_dvd.mp (remove hp ?_ hn)) (Int.natCast_dvd.mp (remove hp ?_ hn)))
  · convert comb (E*I-F*H) (H*C-I*B) (B*F-C*E) using 1
    ring
  · convert comb (F*G-D*I) (I*A-G*C) (C*D-A*F) using 1
    ring
  · convert comb (D*H-E*G) (G*B-H*A) (A*E-B*D) using 1
    ring

lemma image_primitive {p : ℕ} (hp : p.Prime) {x y z : ℤ}
    (hx : x.natAbs.gcd (y.natAbs.gcd z.natAbs) = 1)
    {A B C D E F G H I : ℤ}
    (hd : A*(E*I-F*H)+B*(F*G-D*I)+C*(D*H-E*G) = (p:ℤ)^3)
    (hu : ¬ ((p:ℤ) ∣ A*x+B*y+C*z ∧ (p:ℤ) ∣ D*x+E*y+F*z ∧ (p:ℤ) ∣ G*x+H*y+I*z)) :
    (A*x+B*y+C*z).natAbs.gcd ((D*x+E*y+F*z).natAbs.gcd (G*x+H*y+I*z).natAbs) = 1 := by
  by_contra hne
  obtain ⟨q,hq,h⟩ := Nat.exists_prime_and_dvd hne
  simp only [Nat.dvd_gcd_iff, ← Int.natCast_dvd] at h
  have hn := det_dvd hq hx h.1 h.2.1 h.2.2
  rw [hd] at hn
  have hqp : q ∣ p^3 := by exact_mod_cast hn
  have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
  exact hu (heq ▸ h)

lemma signs {p : ℕ} (hp : p.Prime) (h2 : 2 < p) {x y z : ℤ}
    (hx : x.natAbs.gcd (y.natAbs.gcd z.natAbs) = 1)
    (A B C D E F G H I : ℤ) (ha : ¬ (p:ℤ) ∣ A) (he : ¬ (p:ℤ) ∣ E)
    (hi : ¬ (p:ℤ) ∣ I) :
    ∃ r s t : ℤ, (r=x ∨ r= -x) ∧ (s=y ∨ s= -y) ∧ (t=z ∨ t= -z) ∧
      ¬ ((p:ℤ) ∣ A*r+B*s+C*t ∧ (p:ℤ) ∣ D*r+E*s+F*t ∧ (p:ℤ) ∣ G*r+H*s+I*t) := by
  by_contra hn
  have bad (r s t : ℤ) (hr : r=x ∨ r= -x) (hs : s=y ∨ s= -y) (ht : t=z ∨ t= -z) :
      (p:ℤ) ∣ A*r+B*s+C*t ∧ (p:ℤ) ∣ D*r+E*s+F*t ∧ (p:ℤ) ∣ G*r+H*s+I*t := by
    by_contra hu
    exact hn ⟨r,s,t,hr,hs,ht,hu⟩
  have h := bad x y z (.inl rfl) (.inl rfl) (.inl rfl)
  have h₁ := (bad (-x) y z (.inr rfl) (.inl rfl) (.inl rfl)).1
  have h₂ := (bad x (-y) z (.inl rfl) (.inr rfl) (.inl rfl)).2.1
  have h₃ := (bad x y (-z) (.inl rfl) (.inl rfl) (.inr rfl)).2.2
  have htwo : ¬ (p:ℤ) ∣ (2:ℤ) := by
    intro hh
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < (2:ℕ)) h2) (by exact_mod_cast hh)
  apply hp.not_dvd_one
  rw [← hx]
  have pull {d n : ℤ} (hd : ¬ (p:ℤ) ∣ d) (hdiv : (p:ℤ) ∣ 2*(d*n)) : p ∣ n.natAbs :=
    Int.natCast_dvd.mp (remove hp (remove hp hdiv htwo) hd)
  refine Nat.dvd_gcd (pull ha ?_) (Nat.dvd_gcd (pull he ?_) (pull hi ?_))
  · rw [show 2*(A*x) = (A*x+B*y+C*z) - (A*(-x)+B*y+C*z) by ring]
    exact dvd_sub h.1 h₁
  · rw [show 2*(E*y) = (D*x+E*y+F*z) - (D*x+E*(-y)+F*z) by ring]
    exact dvd_sub h.2.1 h₂
  · rw [show 2*(I*z) = (G*x+H*y+I*z) - (G*x+H*y+I*(-z)) by ring]
    exact dvd_sub h.2.2 h₃

lemma lift_odd (h1 : H1) (h2 : H2) {p : ℕ} (hp : p.Prime) (hb : 503 < p)
    {x y z : ℤ} (hx : x%2=1) (hy : y%2=1) (hz : z%2=1)
    (hg : x.natAbs.gcd (y.natAbs.gcd z.natAbs) = 1) :
    ∃ X Y Z : ℤ, 135*X^2+5*Y^2+27*Z^2 = (p:ℤ)^2 * (135*x^2+5*y^2+27*z^2) ∧
      X%2=1 ∧ Y%2=1 ∧ Z%2=1 ∧ X.natAbs.gcd (Y.natAbs.gcd Z.natAbs) = 1 := by
  obtain ⟨w,a,b,c,hn,hA,hE,hI⟩ := parameters h1 h2 hp hb
  let A := w^2+135*a^2-(p:ℤ)
  let B := 5*a*b-w*c
  let C := 27*a*c+w*b
  let D := 27*(5*a*b+w*c)
  let E := w^2+5*b^2-(p:ℤ)
  let F := 27*(b*c-w*a)
  let G := 5*(27*a*c-w*b)
  let H := 5*(b*c+w*a)
  let I := w^2+27*c^2-(p:ℤ)
  obtain ⟨r,s,t,hr,hs,ht,hu⟩ := signs hp (by omega) hg A B C D E F G H I hA hE hI
  have keep {k l : ℤ} (hsign : k=l ∨ k= -l) (ho : l%2=1) :
      k.natAbs=l.natAbs ∧ k^2=l^2 ∧ k%2=1 := by
    rcases hsign with rfl|rfl
    · exact ⟨rfl,rfl,ho⟩
    · exact ⟨Int.natAbs_neg _, neg_sq _, by omega⟩
  obtain ⟨dr,qr,er⟩ := keep hr hx
  obtain ⟨ds,qs,es⟩ := keep hs hy
  obtain ⟨dt,qt,et⟩ := keep ht hz
  have hprim : r.natAbs.gcd (s.natAbs.gcd t.natAbs) = 1 := by rwa [dr,ds,dt]
  obtain ⟨hd,hq⟩ := similitude hn
  have hodd : (p:ℤ)%2=1 := by
    have hn2 : ¬ (2:ℤ) ∣ (p:ℤ) := by
      intro h
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (by exact_mod_cast h)
      omega
    omega
  obtain ⟨ha,he,hi⟩ := row_sums hodd hn
  refine ⟨A*r+B*s+C*t,D*r+E*s+F*t,G*r+H*s+I*t,?_,row_odd ha er es et,
    row_odd he er es et,row_odd hi er es et,image_primitive hp hprim hd hu⟩
  have h := hq r s t
  rw [qr,qs,qt] at h
  exact h

lemma odd_parts {a b : ℤ} (h : (a*b)%2=1) : a%2=1 ∧ b%2=1 := by
  rw [Int.mul_emod] at h
  by_cases ha : a%2=0
  · simp [ha] at h
  by_cases hb : b%2=0
  · simp [hb] at h
  omega

lemma odd_product {a b : ℤ} (ha : a%2=1) (hb : b%2=1) : (a*b)%2=1 := by
  rw [Int.mul_emod, ha, hb]
  decide

theorem main : H1 → H2 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 n a b c _ he ha hb hc g hpos _ _ hlarge
  let p := g.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ g := Nat.minFac_dvd _
  have hpb := hlarge p hp hd
  have hg : 0 < g := by omega
  have hga : g ∣ a.natAbs := Nat.gcd_dvd_left _ _
  have hgb : g ∣ b.natAbs := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hgc : g ∣ c.natAbs := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨x,hx⟩ := Int.natCast_dvd.mpr hga
  obtain ⟨y,hy⟩ := Int.natCast_dvd.mpr hgb
  obtain ⟨z,hz⟩ := Int.natCast_dvd.mpr hgc
  have hprim : x.natAbs.gcd (y.natAbs.gcd z.natAbs) = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [mul_one, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
    change _ = a.natAbs.gcd (b.natAbs.gcd c.natAbs)
    rw [hx,hy,hz]
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
  obtain ⟨ho,ox⟩ := odd_parts (hx ▸ ha)
  have oy := (odd_parts (hy ▸ hb)).2
  have oz := (odd_parts (hz ▸ hc)).2
  obtain ⟨X,Y,Z,hq,oX,oY,oZ,hG⟩ := lift_odd h1 h2 hp hpb ox oy oz hprim
  obtain ⟨f,hf⟩ := hd
  have hfp : 0 < f := Nat.pos_of_ne_zero (fun e => by simp [e] at hf; omega)
  have hcast : (g:ℤ) = (p:ℤ) * f := by exact_mod_cast hf
  have of' := (odd_parts (hcast ▸ ho)).2
  refine ⟨f*X,f*Y,f*Z,?_,odd_product of' oX,odd_product of' oY,odd_product of' oZ,?_⟩
  · rw [hx, hy, hz] at he
    rw [hcast] at he
    linear_combination (f:ℤ)^2 * hq + he
  · simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left, hG, mul_one]
    rw [hf]
    exact lt_mul_of_one_lt_left hfp hp.one_lt

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1
