import OMAStatements.S_oeis_a336344

-- Reduction oeis-a336344.R3 of OEIS A336344
-- Credit: @Cameron-Lyons (Codex)

/-!
# A finite test for the first conjecture in OEIS A336344

Source and statement at https://oeis.org/A336344, conjecture by Benoit Cloitre.

Write k = (u n ± h) / p in reduced slope coordinates, with h > 0.
The affine period used below is W = 2 u p² h (h / gcd(2up, h))².
For n ≥ 3W the pair of Euclidean lengths and the gcd are unchanged when
n increases by any multiple of W along this line. A constant k uses k².

For the square pair, remove the prefix corresponding to p²/u². With
V = pk + un and w = hV the remaining pair (z, w) satisfies
G z = J w + h³, where G = 4u²p²h and J = 4un - V - 4u²Ah.
Here A is the previous numerator of the chosen prefix. Reducing J/G
accounts for the second prefix. The proof of innerShift tracks the last
denominator and the change in its numerator exactly.

The two remaining tests involve only bounded integers. The common period
is 2^18 * 3^10 * 5^6 * 7^5 * (11*13*17*19*23)^3. The finite bounds allow
progression covers, so the hypotheses need not be checked one input at
a time. Neither finite test is assumed by any of the transport lemmas.
-/

namespace OMA.R_oeis_a336344_R3
open OMA.S_oeis_a336344

/-- The finite starting interval. -/
def H1 : Prop :=
  ∀ n : ℕ, 71 ≤ n → n < 100000000000000000 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
      cfLen (n^2) (k^2) = 2 * cfLen n k

/-- A single finite interval with a period test on the witness.
The first alternative keeps k constant. -/
def H2 : Prop :=
  ∀ n : ℕ, 100000000000000000 ≤ n →
    n < 100000000000000000 + 4873734675862893419672347398144000000 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
      cfLen (n^2) (k^2) = 2 * cfLen n k ∧
      (k^2 ∣ 4873734675862893419672347398144000000 ∨
        ∃ p u h : ℕ, 1 ≤ u ∧ u ≤ p ∧ p ≤ 70000 ∧ Nat.Coprime p u ∧
          0 < h ∧ h ≤ 60000000 ∧
          (p*k = u*n+h ∨ u*n = p*k+h) ∧
          3*(2*u*p^2*h*(h / Nat.gcd (2*u*p) h)^2) ≤ n ∧
          2*u*p^2*h*(h / Nat.gcd (2*u*p) h)^2 ∣ 4873734675862893419672347398144000000)

/-- Adding a multiple of a positive denominator leaves the number of divisions unchanged. -/
lemma addLen (x y z : ℕ) (hy : 0 < y) :
    cfLen (x + z*y) y = cfLen x y := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  conv_lhs => rw [cfLen]
  conv_rhs => rw [cfLen]
  rw [Nat.add_mul_mod_self_right]

lemma addGcd (x y z : ℕ) : Nat.gcd (x + z*y) y = Nat.gcd x y := by
  rw [Nat.gcd_comm (x + z*y), Nat.gcd_rec, Nat.add_mul_mod_self_right,
    ← Nat.gcd_rec, Nat.gcd_comm]

lemma front (a x y : ℕ) (h : y < x) :
    cfLen (a*x+y) x = cfLen x y + 1 ∧
    Nat.gcd (a*x+y) x = Nat.gcd x y := by
  have e : (a*x+y)%x = y := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h]
  constructor
  · cases x with
    | zero => omega
    | succ x => rw [cfLen, e]
  · rw [Nat.gcd_comm, Nat.gcd_rec, e, Nat.gcd_comm]

/-- Either orientation of a reduced slope, using the expansion ending in one
when necessary. The output length does not depend on the subsequent tail. -/
lemma slope (p u : ℕ) (u0 : 0 < u) (up : u ≤ p) (cop : Nat.Coprime p u)
    (s : ℤ) (sg : s = 1 ∨ s = -1) (eq : u = p → s = -1) :
    ∃ a b l : ℕ, a ≤ p ∧ b ≤ u ∧ b ≤ a ∧
      (p:ℤ)*b - (u:ℤ)*a = s ∧
      ∀ t h : ℕ, 0 < h → h < t →
        cfLen (p*t+a*h) (u*t+b*h) = l + cfLen t h ∧
        Nat.gcd (p*t+a*h) (u*t+b*h) = Nat.gcd t h := by
  induction u using Nat.strong_induction_on generalizing p s with
  | h u ih =>
    by_cases u1 : u = 1
    · subst u
      rcases sg with rfl | rfl
      · have p2 : 2 ≤ p := by omega
        refine ⟨p-1, 1, 2, by omega, by omega, by omega, ?_, ?_⟩
        · rw [Nat.cast_sub (by omega : 1 ≤ p)]
          push_cast
          ring
        intro t h h0 ht
        rw [one_mul, one_mul, show p*t+(p-1)*h = (p-1)*(t+h)+t by
          have := Nat.le_mul_of_pos_left t (by omega : 0 < p)
          rw [Nat.mul_add, Nat.sub_mul p 1 t, one_mul]; omega]
        have f := front (p-1) (t+h) t (by omega)
        have g := front 1 t h ht
        rw [one_mul] at g
        rw [f.1, g.1, f.2, g.2]
        exact ⟨by omega, rfl⟩
      · refine ⟨1, 0, 1, by omega, by omega, by omega, by simp, ?_⟩
        intro t h h0 ht
        simp only [one_mul, zero_mul, add_zero]
        have f := front p t h ht
        exact ⟨f.1.trans (Nat.add_comm ..), f.2⟩
    · let q := p/u
      let r := p%u
      have qr : p = q*u+r := by rw [mul_comm q]; exact (Nat.div_add_mod p u).symm
      have q0 : 1 ≤ q := Nat.div_pos up u0
      have ru : r < u := Nat.mod_lt _ u0
      have cop' : Nat.Coprime u r := by
        change Nat.gcd u (p % u) = 1
        rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        exact cop
      have r0 : 0 < r := by
        by_contra! hz
        have hr : r = 0 := by omega
        rw [hr] at cop'
        exact u1 (by simpa [Nat.Coprime] using cop')
      obtain ⟨a, b, l, au, br, ba, det, tail⟩ :=
        ih r ru u r0 ru.le cop' (-s) (by omega) (by omega)
      refine ⟨q*a+b, a, l+1, ?_, au, ?_, ?_, ?_⟩
      · exact (Nat.add_le_add (Nat.mul_le_mul_left q au) br).trans_eq qr.symm
      · exact (Nat.le_mul_of_pos_left _ q0).trans (Nat.le_add_right ..)
      · rw [qr]
        push_cast
        linarith
      intro t h h0 ht
      have lt : r*t+b*h < u*t+a*h :=
        Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ru (by omega))
          (Nat.mul_le_mul_right h ba)
      rw [qr, show (q*u+r)*t+(q*a+b)*h = q*(u*t+a*h)+(r*t+b*h) by ring]
      obtain ⟨f, g⟩ := front q _ _ lt
      obtain ⟨f', g'⟩ := tail t h h0 ht
      rw [f, g, f', g']
      exact ⟨by omega, rfl⟩

lemma invertSlope {p u a b x y h : ℕ} {s : ℤ}
    (ap : a ≤ p) (sg : s = 1 ∨ s = -1)
    (det : (p:ℤ)*b - (u:ℤ)*a = s)
    (rel : (p:ℤ)*y - (u:ℤ)*x = s*h) (big : 2*p*h < x) :
    ∃ t : ℕ, h < t ∧ x = p*t+a*h ∧ y = u*t+b*h := by
  let z := s*((b:ℤ)*x - (a:ℤ)*y)
  have ss : s*s = 1 := by rcases sg with rfl|rfl <;> norm_num
  have ex : (p:ℤ)*z + (a:ℤ)*h = x := by
    dsimp [z]
    linear_combination s*(x:ℤ)*det - s*(a:ℤ)*rel + ((x:ℤ) - a*h)*ss
  have ey : (u:ℤ)*z + (b:ℤ)*h = y := by
    dsimp [z]
    linear_combination s*(y:ℤ)*det - s*(b:ℤ)*rel + ((y:ℤ) - b*h)*ss
  have zbig : (h:ℤ) < z := by
    have g : (2:ℤ)*p*h < x := by exact_mod_cast big
    have ha : (a:ℤ) ≤ p := by exact_mod_cast ap
    by_contra! nh
    linarith only [ex, g, mul_le_mul_of_nonneg_left nh (Int.natCast_nonneg p),
      mul_le_mul_of_nonneg_right ha (Int.natCast_nonneg h)]
  refine ⟨z.toNat, by omega, ?_, ?_⟩
  · have ez : (z.toNat:ℤ) = z := by omega
    exact_mod_cast (show (x:ℤ) = (p:ℤ)*z.toNat+(a:ℤ)*h by rw [ez, ex])
  · have ez : (z.toNat:ℤ) = z := by omega
    exact_mod_cast (show (y:ℤ) = (u:ℤ)*z.toNat+(b:ℤ)*h by rw [ez, ey])

/-- The change along an integral multiple of the slope preserves both
the ordinary length and coprimality. -/
lemma linearShift (p u h n k z : ℕ) (s : ℤ) (u0 : 0 < u) (up : u ≤ p)
    (cop : Nat.Coprime p u) (sg : s = 1 ∨ s = -1) (eq : u = p → s = -1)
    (h0 : 0 < h) (rel : (p:ℤ)*k-(u:ℤ)*n = s*h) (big : 2*p*h < n) :
    cfLen (n+p*h*z) (k+u*h*z) = cfLen n k ∧
    Nat.gcd (n+p*h*z) (k+u*h*z) = Nat.gcd n k := by
  obtain ⟨a, b, l, ap, _, _, det, tail⟩ := slope p u u0 up cop s sg eq
  obtain ⟨t, ht, ex, ey⟩ := invertSlope ap sg det rel big
  have e1 : n+p*h*z = p*(t+z*h)+a*h := by rw [ex]; ring
  have e2 : k+u*h*z = u*(t+z*h)+b*h := by rw [ey]; ring
  rw [e1, e2]
  obtain ⟨al, ag⟩ := tail t h h0 ht
  obtain ⟨bl, bg⟩ := tail (t+z*h) h h0 (by omega)
  rw [bl, bg, ex, ey, al, ag, addLen _ _ _ h0, addGcd]
  exact ⟨rfl, rfl⟩

/-- The tail of the squared expansion. Reducing J/G gives C/D, and the
determinant is e. The change of the tail first advances in the direction
(C, D) by a multiple of e, then changes only the initial quotient. -/
lemma innerShift (G J h d R b w z z' : ℕ)
    (g0 : 0 < G) (gj : G < J) (h0 : 0 < h) (dh : h = d*R)
    (dj : d ∣ J) (dg : d ∣ G)
    (big : 2*G*h*R^2 < w) (f : G*z = J*w+h^3)
    (f' : G*z' = (J+G*(R^2*b))*(w+G*h*(R^2*b))+h^3) :
    cfLen z' (w+G*h*(R^2*b)) = cfLen z w := by
  let g := Nat.gcd J G
  have gp : 0 < g := Nat.gcd_pos_of_pos_right J g0
  have gj' : g ∣ J := Nat.gcd_dvd_left J G
  have gg : g ∣ G := Nat.gcd_dvd_right J G
  have gh : g ∣ h^3 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left gj' w)).mpr
    rw [← f]
    exact dvd_mul_of_dvd_left gg z
  let C := J/g
  let D := G/g
  let e := h^3/g
  have cJ : g*C = J := Nat.mul_div_cancel' gj'
  have dG : g*D = G := Nat.mul_div_cancel' gg
  have eh : g*e = h^3 := Nat.mul_div_cancel' gh
  have d0 : 0 < D := Nat.div_pos (Nat.le_of_dvd g0 gg) gp
  have e0 : 0 < e := Nat.div_pos (Nat.le_of_dvd (by positivity) gh) gp
  have dc : D < C := Nat.lt_of_mul_lt_mul_left (show g*D < g*C by rwa [cJ, dG])
  have cp : Nat.Coprime C D := Nat.coprime_div_gcd_div_gcd gp
  have rel : D*z = C*w+e := by
    apply Nat.mul_left_cancel gp
    rw [← mul_assoc, dG, mul_add, ← mul_assoc, cJ, eh, f]
  obtain ⟨m, gm⟩ := (show d ∣ g from Nat.dvd_gcd dj dg)
  have m0 : 0 < m := Nat.pos_of_mul_pos_left (by rwa [←gm] : 0 < d*m)
  have em : e*m^2 = g*h*R^2 := by
    apply Nat.mul_left_cancel gp
    rw [← mul_assoc, eh, gm, dh]
    ring
  have gap : 2*D*e < w := calc
    2*D*e ≤ 2*D*e*m^2 := Nat.le_mul_of_pos_right _ (by positivity)
    _ = 2*G*h*R^2 := by rw [mul_assoc (2*D), em, ← dG]; ring
    _ < w := big
  have zbig : 2*C*e < z := by
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    rw [rel, show D*(2*C*e) = C*(2*D*e) by ring]
    exact (Nat.mul_lt_mul_of_pos_left gap (by omega : 0 < C)).trans_le (Nat.le_add_right ..)
  have r : (C:ℤ)*w-(D:ℤ)*z = (-1:ℤ)*e := by
    have r' : (D:ℤ)*z = (C:ℤ)*w+e := by exact_mod_cast rel
    rw [r']; ring
  have eq := (linearShift C D e z w (m^2*b) (-1) d0 dc.le cp (Or.inr rfl)
    (fun _ => rfl) e0 r zbig).1
  have v1 : C*e*(m^2*b) = J*h*(R^2*b) := by
    rw [← mul_assoc (C*e), mul_assoc C e, em, ← cJ]; ring
  have v2 : D*e*(m^2*b) = G*h*(R^2*b) := by
    rw [← mul_assoc (D*e), mul_assoc D e, em, ← dG]; ring
  rw [v1, v2] at eq
  have newZ : z' = z+J*h*(R^2*b)+(R^2*b)*(w+G*h*(R^2*b)) := by
    apply Nat.mul_left_cancel g0
    rw [f', mul_add G (z+_), mul_add G z, f]
    ring
  rw [newZ, addLen _ _ _ (by omega)]
  exact eq

lemma multiplied (p u h n k : ℕ) (s : ℤ) (rel : (p:ℤ)*k-(u:ℤ)*n = s*h) :
    ((p^2:ℕ):ℤ)*(k^2:ℕ)-((u^2:ℕ):ℤ)*(n^2:ℕ) = s*(↑(h*(p*k+u*n)):ℤ) := by
  push_cast
  linear_combination ((p:ℤ)*k+(u:ℤ)*n)*rel

lemma sqRelation (p u h A n V z J : ℕ)
    (vrel : 2*u*n = V+h ∨ V = 2*u*n+h)
    (split : n^2 = p^2*z+A*(h*V))
    (e : J+V+4*u^2*A*h = 4*u*n) :
    4*u^2*p^2*h*z = J*(h*V)+h^3 := by
  have mid : (2*u*n)^2*h = (J+4*u^2*A*h)*(h*V)+h^3 := by
    rcases vrel with hv|hv
    · have t : J+4*u^2*A*h = V+2*h := by linarith only [e, hv]
      rw [t, hv]; ring
    · have t : 2*u*n = J+4*u^2*A*h+h := by linarith only [e, hv]
      rw [hv, t]; ring
  apply Nat.add_right_cancel (m:=4*u^2*A*h*(h*V))
  calc
    _ = 4*u^2*(p^2*z+A*(h*V))*h := by ring
    _ = (2*u*n)^2*h := by rw [← split]; ring
    _ = _ := by rw [mid]; ring

lemma sqBounds {p u h R A n V : ℕ}
    (u0 : 0 < u) (p0 : 0 < p) (h0 : 0 < h) (r0 : 0 < R)
    (ha : A ≤ p^2) (big : 6*u*p^2*h*R^2 ≤ n)
    (vrel : 2*u*n = V+h ∨ V = 2*u*n+h) :
    2*p^2*(h*V) < n^2 ∧
    2*(4*u^2*p^2*h)*h*R^2 < h*V ∧
    4*u^2*p^2*h+V+4*u^2*A*h < 4*u*n := by
  have n1 : 6*u*p^2*h ≤ n :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < R^2)).trans big
  have le1 : p^2*h ≤ u*p^2*h := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ u0)
  have le2 : h ≤ p^2*h := Nat.le_mul_of_pos_left _ (by positivity)
  have hn : h < n := by linarith only [n1, le1, le2, h0]
  have v1 : V ≤ 2*u*n+h := by omega
  have v2 : 2*u*n ≤ V+h := by omega
  have uv := Nat.mul_le_mul_left u big
  have rr : u^2*p^2*h ≤ u^2*p^2*h*R^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hh : h ≤ u^2*p^2*h := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · have t1 := Nat.mul_le_mul_left (2*p^2*h) v1
    have t2 := Nat.mul_le_mul_right n n1
    have t3 := Nat.mul_lt_mul_of_pos_left hn (by positivity : 0 < p^2*h)
    have t4 := Nat.mul_le_mul_right n le1
    linarith only [t1, t2, t3, t4]
  · have t : 8*u^2*p^2*h*R^2 < V := by linarith only [v2, uv, hh, rr, h0]
    linarith only [Nat.mul_lt_mul_of_pos_left t h0]
  · have t := Nat.mul_le_mul_left (4*u^2*h) ha
    linarith only [v1, uv, rr, hh, h0, t]

lemma sumSlope {p u h n k : ℕ} {s : ℤ} (sg : s = 1 ∨ s = -1)
    (rel : (p:ℤ)*k-(u:ℤ)*n = s*h) :
    2*u*n = p*k+u*n+h ∨ p*k+u*n = 2*u*n+h := by
  rcases sg with hs | hs
  · right
    have r : p*k = u*n+h := by
      rw [hs, one_mul] at rel
      exact_mod_cast sub_eq_iff_eq_add.mp rel |>.trans (add_comm ..)
    rw [r]; ring
  · left
    have r : u*n = p*k+h := by
      rw [hs, neg_one_mul] at rel
      have e : (u:ℤ)*n = (p:ℤ)*k+h := by linarith only [rel]
      exact_mod_cast e
    rw [show 2*u*n = 2*(u*n) by ring, r]; ring

lemma detDivides {p u h n k d A J : ℕ} {s : ℤ}
    (u0 : 0 < u) (up : u ≤ p) (cop : Nat.Coprime p u)
    (sg : s = 1 ∨ s = -1) (eq : u = p → s = -1)
    (rel : (p:ℤ)*k-(u:ℤ)*n = s*h) (big : 2*p*h < n)
    (dh : d∣h) (dp : d∣2*u*p)
    (j : J+(p*k+u*n)+4*u^2*A*h = 4*u*n) :
    d ∣ J := by
  obtain ⟨a, b, _, ap, _, _, det, _⟩ := slope p u u0 up cop s sg eq
  obtain ⟨t, _, ex, _⟩ := invertSlope ap sg det rel big
  have un : d ∣ 2*u*n := by
    rw [ex, mul_add, ← mul_assoc (2*u) p t, ← mul_assoc (2*u) a h]
    exact dvd_add (dvd_mul_of_dvd_left dp _) (dvd_mul_of_dvd_right dh _)
  have v : d∣p*k+u*n := by
    rcases sumSlope sg rel with hv|hv
    · apply (Nat.dvd_add_iff_left dh).mpr
      rwa [← hv]
    · rw [hv]
      exact dvd_add un dh
  apply (Nat.dvd_add_iff_left v).mpr
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right dh (4*u^2*A))).mpr
  rw [j, show 4*u*n = 2*(2*u*n) by ring]
  exact dvd_mul_of_dvd_right un 2

/-- Transport the square numerator and denominator along the affine progression. -/
lemma squareShift (p u h n k d R b : ℕ) (s : ℤ) (u0 : 0 < u) (up : u ≤ p)
    (cop : Nat.Coprime p u) (sg : s = 1 ∨ s = -1) (eq : u = p → s = -1)
    (h0 : 0 < h) (r0 : 0 < R) (dh : h = d*R) (dp : d∣2*u*p)
    (rel : (p:ℤ)*k-(u:ℤ)*n = s*h) (big : 6*u*p^2*h*R^2 ≤ n) (nb : 2*p*h < n) :
    cfLen ((n+2*u*p^2*h*(R^2*b))^2) ((k+2*u^2*p*h*(R^2*b))^2) =
      cfLen (n^2) (k^2) := by
  let S := R^2*b
  let nn := n+2*u*p^2*h*S
  let kk := k+2*u^2*p*h*S
  let V := p*k+u*n
  let G := 4*u^2*p^2*h
  have p0 : 0 < p := u0.trans_le up
  have g0 : 0 < G := by unfold G; positivity
  have hdiv : d∣h := ⟨R, dh⟩
  have dg : d∣G := dvd_mul_of_dvd_right hdiv _
  have eq2 : u^2 = p^2 → s = -1 := fun he => eq (by nlinarith)
  obtain ⟨A, B, l, ap, _, _, det, tail⟩ := slope (p^2) (u^2) (by positivity)
    (Nat.pow_le_pow_left up 2) (cop.pow 2 2) s sg eq2
  have vr := sumSlope sg rel
  obtain ⟨sq, gap, upper⟩ := sqBounds u0 p0 h0 r0 ap big vr
  obtain ⟨z, hz, ez, ek⟩ := invertSlope ap sg det (multiplied p u h n k s rel) sq
  let J := 4*u*n - (V + 4*u^2*A*h)
  have je : J+V+4*u^2*A*h = 4*u*n := by unfold J V; omega
  have gj : G < J := by unfold G J V; omega
  have dj : d∣J := detDivides u0 up cop sg eq rel nb hdiv dp je
  have f : G*z = J*(h*V)+h^3 := sqRelation p u h A n V z J vr ez je
  have rr : (p:ℤ)*kk-(u:ℤ)*nn = s*h := by
    dsimp [kk, nn]
    linear_combination rel
  have vr' := sumSlope sg rr
  have big' : 6*u*p^2*h*R^2 ≤ nn := by unfold nn; omega
  have sq' := (sqBounds u0 p0 h0 r0 ap big' vr').1
  obtain ⟨z', hz', ez', ek'⟩ := invertSlope ap sg det (multiplied p u h nn kk s rr) sq'
  have vn : p*kk+u*nn = V+G*S := by dsimp [V, G, kk, nn]; ring
  have je' : J+G*S+(p*kk+u*nn)+4*u^2*A*h = 4*u*nn := by
    rw [vn]
    dsimp [G, nn]
    linarith only [je]
  have f' := sqRelation p u h A nn _ z' (J+G*S) vr' ez' je'
  have w' : h*(p*kk+u*nn) = h*V+G*h*S := by rw [vn]; ring
  rw [w'] at f'
  have same := innerShift G J h d R b (h*V) z z' g0 gj h0 dh dj dg gap f f'
  have hV : 0 < h*V := by unfold V; omega
  have hV' : 0 < h*(p*kk+u*nn) := by rw [w']; omega
  change cfLen (nn^2) (kk^2) = _
  rw [ez', ek', ez, ek, (tail z' _ hV' hz').1, (tail z _ hV hz).1, w']
  exact congrArg (l+·) same

/-- One successful test of an affine witness propagates to every
nonnegative multiple of its explicit period. -/
lemma transportAffine {n k p u h : ℕ}
    (k0 : 1 ≤ k) (kn : k ≤ n) (kg : Nat.gcd n k = 1)
    (kf : cfLen (n^2) (k^2) = 2*cfLen n k)
    (u0 : 1 ≤ u) (up : u ≤ p) (cop : Nat.Coprime p u) (h0 : 0 < h)
    (off : p*k = u*n+h ∨ u*n = p*k+h)
    (large : 3*(2*u*p^2*h*(h/Nat.gcd (2*u*p) h)^2) ≤ n)
    (b : ℕ) :
    ∃ y : ℕ, 1 ≤ y ∧
      y ≤ n+2*u*p^2*h*(h/Nat.gcd (2*u*p) h)^2*b ∧
      Nat.gcd (n+2*u*p^2*h*(h/Nat.gcd (2*u*p) h)^2*b) y = 1 ∧
      cfLen ((n+2*u*p^2*h*(h/Nat.gcd (2*u*p) h)^2*b)^2) (y^2) =
        2*cfLen (n+2*u*p^2*h*(h/Nat.gcd (2*u*p) h)^2*b) y := by
  let d := Nat.gcd (2*u*p) h
  let R := h/d
  have p0 : 0 < p := by omega
  have d0 : 0 < d := Nat.gcd_pos_of_pos_right _ h0
  have dh : d∣h := Nat.gcd_dvd_right ..
  have hd : h = d*R := (Nat.mul_div_cancel' dh).symm
  have r0 : 0 < R := Nat.div_pos (Nat.le_of_dvd h0 dh) d0
  have dp : d∣2*u*p := Nat.gcd_dvd_left ..
  have srel : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (u = p → s = -1) ∧
      (p:ℤ)*k-(u:ℤ)*n = s*h := by
    rcases off with e|e
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · rintro rfl
        have := Nat.mul_le_mul_left u kn
        omega
      · have f : (p:ℤ)*k = (u:ℤ)*n+h := by exact_mod_cast e
        rw [f]; ring
    · refine ⟨-1, Or.inr rfl, fun _ => rfl, ?_⟩
      have f : (u:ℤ)*n = (p:ℤ)*k+h := by exact_mod_cast e
      rw [f]; ring
  obtain ⟨s, sg, eq, rel⟩ := srel
  have big : 6*u*p^2*h*R^2 ≤ n := by change 3*(2*u*p^2*h*R^2) ≤ n at large; linarith only [large]
  have nb : 2*p*h < n := by
    have e : 6*u*p^2*h ≤ n :=
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < R^2)).trans big
    have z : p*h ≤ u*p^2*h := Nat.mul_le_mul_right _ (by
      rw [pow_two]; exact (Nat.le_mul_of_pos_right p p0).trans (Nat.le_mul_of_pos_left _ u0))
    linarith only [e, z, show 0 < p*h by positivity]
  let X := 2*u*p^2*h*R^2
  let Y := 2*u^2*p*h*R^2
  have le : Y ≤ X := by
    have t := Nat.mul_le_mul_left (2*u*p*h*R^2) up
    dsimp [X, Y]; linarith only [t]
  have sq := squareShift p u h n k d R b s u0 up cop sg eq h0 r0 hd dp rel big nb
  rw [← mul_assoc (2*u*p^2*h), ← mul_assoc (2*u^2*p*h)] at sq
  have simple := linearShift p u h n k (2*u*p*R^2*b) s u0 up cop sg eq h0 rel nb
  rw [show p*h*(2*u*p*R^2*b) = X*b by unfold X; ring,
    show u*h*(2*u*p*R^2*b) = Y*b by unfold Y; ring] at simple
  refine ⟨k+Y*b, by omega, Nat.add_le_add kn (Nat.mul_le_mul_right b le), simple.2.trans kg, ?_⟩
  exact sq.trans (kf.trans (congrArg (2*·) simple.1.symm))

lemma constantShift {n k : ℕ} (k0 : 1 ≤ k) (kn : k ≤ n)
    (kg : Nat.gcd n k = 1) (kf : cfLen (n^2) (k^2) = 2*cfLen n k) (b : ℕ) :
    ∃ y : ℕ, 1 ≤ y ∧ y ≤ n+k^2*b ∧ Nat.gcd (n+k^2*b) y = 1 ∧
      cfLen ((n+k^2*b)^2) (y^2) = 2*cfLen (n+k^2*b) y := by
  refine ⟨k, k0, by omega, ?_, ?_⟩
  · rw [show k^2*b = b*k*k by ring, addGcd, kg]
  · rw [show (n+k^2*b)^2 = n^2+(2*n*b+k^2*b^2)*k^2 by ring,
      addLen _ _ _ (by positivity), kf, show k^2*b = b*k*k by ring, addLen _ _ _ k0]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336344.main := by
  intro small periodic n hn
  let N : ℕ := 100000000000000000
  let M : ℕ := 4873734675862893419672347398144000000
  by_cases hl : n < N
  · exact small n hn hl
  let a := N + (n-N)%M
  let q := (n-N)/M
  have l : N ≤ a := Nat.le_add_right ..
  have r : a < N+M := Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < M)) _
  have rep : n = a+M*q := by
    dsimp only [a, q]
    rw [Nat.add_assoc, Nat.mod_add_div]
    omega
  obtain ⟨k, k0, ka, cop, good, shape⟩ := periodic a l r
  rw [rep]
  rcases shape with const | ⟨p, u, h, u0, up, _, pc, h0, _, off, big, D⟩
  · obtain ⟨t, ht⟩ := const
    change M = k^2*t at ht
    rw [ht, mul_assoc]
    exact constantShift k0 ka cop good (t*q)
  · obtain ⟨t, ht⟩ := D
    change M = 2*u*p^2*h*(h/Nat.gcd (2*u*p) h)^2*t at ht
    rw [ht, mul_assoc _ t q]
    exact transportAffine k0 ka cop good u0 up pc h0 off big (t*q)

end OMA.R_oeis_a336344_R3

