import OMAStatements.S_oeis_a237050

-- Reduction oeis-a237050.R1 of A237050: Number of ways to write n = i1 + i2 + i3 + i4 + i5 (0 < i1 <= i2 <= i3 <= i4 <= i5) with i1, i2, ..., i5 not all equal such that t
-- Credit: @pankajarm
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a237050_R1

/- Sun's conjecture, as formalized by @JeremyDevs. Only primes are left.
   For k = 3, split primes are also handled below. -/

def H1 : Prop := ∃ B : ℕ, ∀ p : ℕ, p.Prime → p % 3 = 2 → B < p → (∃ x : Fin 3 → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = p ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, x i = t ^ 3)

def H2 : Prop := ∀ k : ℕ, 4 ≤ k → ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → (∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = p ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, x i = t ^ k)

/- Scaling permits the use of any representable divisor.
   The factorial bound here also follows from the bounded-components lemma
   on the LTS Wiki (Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R3.H3.R2).
   We instead use the prime-power criterion for divisibility directly. -/
theorem scale {k n m : ℕ} (h : (∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = n ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, x i = t ^ k)) (hm : 0 < m) : (∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = (n*m) ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, x i = t ^ k) := by
  obtain ⟨x,hx,rfl,⟨i,j,hij⟩,t,ht⟩ := h
  refine ⟨fun l => x l * m, fun l => Nat.mul_pos (hx l) hm,
    (Finset.sum_mul _ _ _).symm, ⟨i,j,fun e => hij (Nat.eq_of_mul_eq_mul_right hm e)⟩,t*m,?_⟩
  rw [Finset.prod_mul_distrib, ht, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]

theorem of_dvd {k d n : ℕ} (h : (∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = d ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, x i = t ^ k)) (hn : 0 < n) (hd : d ∣ n) : (∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = n ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, x i = t ^ k) := by
  obtain ⟨m,rfl⟩ := hd
  exact scale h (Nat.pos_of_ne_zero (by rintro rfl; simp at hn))

/-- Large prime powers alone suffice, with a factorial bound on exceptional inputs. -/
theorem primePowers {k B : ℕ}
    (h : ∀ p e : ℕ, p.Prime → B < p ^ e → (∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = (p ^ e) ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, x i = t ^ k)) :
    ∀ n : ℕ, B.factorial < n → (∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = n ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, x i = t ^ k) := by
  intro n hn
  by_contra bad
  have np : 0 < n := lt_trans (Nat.factorial_pos B) hn
  have : n ∣ B.factorial := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd B.factorial n).mpr
    intro p e hp hd
    apply Nat.dvd_factorial (pow_pos hp.pos _)
    exact le_of_not_gt (fun gt => bad (of_dvd (h p e hp gt) np hd))
  exact hn.not_ge (Nat.le_of_dvd (Nat.factorial_pos _) this)

theorem iff_primePowers (k : ℕ) :
    (∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, M < n → (∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = n ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, x i = t ^ k)) ↔
    ∃ B : ℕ, ∀ p e : ℕ, p.Prime → B < p ^ e → (∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = (p ^ e) ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, x i = t ^ k) := by
  constructor
  · rintro ⟨M,_,h⟩
    exact ⟨M,fun p e _ => h (p^e)⟩
  · rintro ⟨B,h⟩
    exact ⟨B.factorial,Nat.factorial_pos _,primePowers h⟩

/- Inspired by @wzwzwz9394's quadratic forms on desk note 2502939.
   Use a positive definite form tailored to each base. Match two vectors
   with the same residual norm, residues and sector, then multiply one
   by the conjugate of the other. This avoids dividing by a power of the
   base, and the signs alone ensure positivity. -/
/-- Lift the root 0 when the linear coefficient is 1 modulo the base.
    No primality assumption needed. -/
theorem liftRoot {p s d : ℤ} (hs : p ∣ s-1) (hd : p ∣ d) (e : ℕ) :
    ∃ u : ℤ, p ∣ u ∧ p^(e+1) ∣ (u^2 + s*u*1 + d*1^2) := by
  induction e with
  | zero => exact ⟨0,dvd_zero _,by simpa using hd⟩
  | succ e ih =>
    obtain ⟨u,hu,a,ha⟩ := ih
    let t := p^(e+1)
    have ht : p ∣ t := dvd_pow_self p (by omega : e+1 ≠ 0)
    refine ⟨u-t*a,dvd_sub hu (dvd_mul_of_dvd_left ht a),?_⟩
    have h : p ∣ t*a - 2*u - (s-1) :=
      dvd_sub (dvd_sub (dvd_mul_of_dvd_left ht a) (dvd_mul_of_dvd_right hu 2)) hs
    rw [pow_succ]
    have hdv := mul_dvd_mul (dvd_refl t) (dvd_mul_of_dvd_left h a)
    change (u^2 + s*u*1 + d*1^2) = t*a at ha
    rw [show ((u-t*a)^2 + s*(u-t*a)*1 + d*1^2) = t*((t*a-2*u-(s-1))*a) by
      linear_combination ha]
    exact hdv

private theorem lattice_aux {t : ℕ} (ht : 1 < t) (u : ℤ) :
    ∃ x y : ℤ, |x| ≤ t ∧ 0 < y ∧ y ≤ t ∧ (t:ℤ)^2 ∣ x-u*y := by
  let f : Fin (t+1) × Fin (t+1) → Fin (t^2) := fun z =>
    ⟨(((z.1.val:ℤ)-u*z.2.val) % (t:ℤ)^2).toNat, by
      have ht' : 0 < (t:ℤ)^2 := by positivity
      have hl := Int.emod_lt_of_pos ((z.1.val:ℤ)-u*z.2.val) ht'
      have hn := Int.emod_nonneg ((z.1.val:ℤ)-u*z.2.val) ht'.ne'
      rw [← Nat.cast_pow] at hl hn ⊢
      omega⟩
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith)
  have eq := congrArg Fin.val he
  let x : ℤ := a.1.val - (b.1.val:ℤ)
  let y : ℤ := a.2.val - (b.2.val:ℤ)
  have hd : (t:ℤ)^2 ∣ x-u*y := by
    let r := (a.1.val:ℤ)-u*a.2.val
    let z := (b.1.val:ℤ)-u*b.2.val
    change (r % (t:ℤ)^2).toNat = (z % (t:ℤ)^2).toNat at eq
    have ht' : (t:ℤ)^2 ≠ 0 := by positivity
    have h : z ≡ r [ZMOD (t:ℤ)^2] := by
      unfold Int.ModEq
      have := Int.emod_nonneg r ht'
      have := Int.emod_nonneg z ht'
      omega
    rw [show x-u*y = r-z by unfold x y r z;ring]
    exact h.dvd
  have hx : |x| ≤ t := by rw [abs_le];unfold x;omega
  have hn : y ≠ 0 := by
    intro h
    rw [h,mul_zero,sub_zero] at hd
    have lt : (t:ℤ) < (t:ℤ)^2 := by exact_mod_cast (show t < t^2 by nlinarith)
    have h0 := Int.eq_zero_of_abs_lt_dvd hd (hx.trans_lt lt)
    unfold x at h0
    unfold y at h
    exact hab (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  rcases lt_or_gt_of_ne hn with h|h
  · exact ⟨-x,-y,by rwa [abs_neg],neg_pos.mpr h,by unfold y;omega,
      by rw [show -x-u*(-y) = -(x-u*y) by ring];exact dvd_neg.mpr hd⟩
  · exact ⟨x,y,hx,h,by unfold y;omega,hd⟩

/-- A short vector with norm a bounded multiple of t² for t = p^(e+1). -/
theorem sample {p : ℕ} (hp : 1 < p) {s d : ℤ} (hs : 0 < s) (hd : s^2 < d)
    (hsp : (p:ℤ) ∣ s-1) (hdp : (p:ℤ) ∣ d) (e : ℕ) :
    let t : ℤ := (p:ℤ)^(e+1)
    ∃ x y u m : ℤ, 0 < y ∧ y ≤ t ∧ t^2 ∣ x-u*y ∧ t^2 ∣ (u^2 + s*u*1 + d*1^2) ∧
      0 < m ∧ m ≤ 1+s+d ∧ (x^2 + s*x*y + d*y^2) = t^2*m := by
  let t : ℤ := (p:ℤ)^(e+1)
  have hn : 1 < p^(e+1) := one_lt_pow₀ hp (by omega)
  have ht : 1 < t := by unfold t; exact_mod_cast hn
  have dt : 0 < d := lt_of_le_of_lt (sq_nonneg _) hd
  obtain ⟨u,_,hu⟩ := liftRoot hsp hdp (2*e+1)
  have hq : t^2 ∣ (u^2 + s*u*1 + d*1^2) := by
    unfold t
    rw [← pow_mul,show (e+1)*2=2*e+1+1 by omega]
    exact hu
  obtain ⟨x,y,hx,hy,hy',hxy⟩ := lattice_aux hn u
  push_cast at hx hy' hxy
  have hv : t^2 ∣ (x^2 + s*x*y + d*y^2) := by
    rw [show (x^2 + s*x*y + d*y^2) = (x-u*y)*(x+u*y+s*y)+(u^2 + s*u*1 + d*1^2)*y^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left hxy _) (dvd_mul_of_dvd_left hq _)
  obtain ⟨m,hm⟩ := hv
  refine ⟨x,y,u,m,hy,hy',hxy,hq,?_,?_,hm⟩
  · have hpos : 0 < (x^2 + s*x*y + d*y^2) := by
      nlinarith only [sq_nonneg x, sq_nonneg (x+s*y),
        mul_lt_mul_of_pos_right hd (sq_pos_of_pos hy), mul_pos dt (sq_pos_of_pos hy)]
    rw [hm] at hpos
    exact pos_of_mul_pos_right hpos (sq_nonneg _)
  · apply le_of_mul_le_mul_left _ (show (0:ℤ) < t^2 by nlinarith)
    rw [← hm]
    change |x| ≤ t at hx
    change y ≤ t at hy'
    obtain ⟨h1,h2⟩ := abs_le.mp hx
    have h3 : x*y ≤ t^2 := by nlinarith
    have h4 : y^2 ≤ t^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hs.le, mul_le_mul_of_nonneg_left h4 dt.le]

/-- Match the two signs. In the middle sector the d-term dominates. -/
private theorem cross_pos {s d x y z w : ℤ} (hs : 0 < s) (hd : s^2 < d)
    (hy : 0 < y) (hw : 0 < w) (h₀ : 0 ≤ x ↔ 0 ≤ z)
    (h₁ : 0 ≤ x+s*y ↔ 0 ≤ z+s*w) : 0 < x*z+s*x*w+d*y*w := by
  have h : 0 < d*y*w := mul_pos (mul_pos ((sq_nonneg _).trans_lt hd) hy) hw
  rw [show x*z+s*x*w+d*y*w = x*(z+s*w)+d*y*w by ring]
  by_cases h2 : 0 ≤ x
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h2 (add_nonneg (h₀.mp h2) (mul_pos hs hw).le)) h
  by_cases h3 : 0 ≤ z+s*w
  · have h4 : -x ≤ s*y := by linarith [h₁.mpr h3]
    have h5 : z+s*w ≤ s*w := by linarith [mt h₀.mpr h2]
    have h6 := mul_le_mul h4 h5 h3 (mul_pos hs hy).le
    have h7 := mul_lt_mul_of_pos_right hd (mul_pos hy hw)
    nlinarith only [h6,h7]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)) h

private theorem nonparallel {s d x y z w v t : ℤ}
    (hw : 0 < w) (hwt : w ≤ t) (hq : t^2 ∣ (v^2 + s*v*1 + d*1^2)) (hz : t^2 ∣ z-v*w)
    (h : 0 < (x^2 + s*x*y + d*y^2)) (ht : (x^2 + s*x*y + d*y^2) < t) : z*y-x*w ≠ 0 := by
  intro eq
  have h1 : t^2 ∣ (x-v*y)*w := by
    rw [show (x-v*y)*w = (z-v*w)*y by linear_combination -eq]
    exact dvd_mul_of_dvd_left hz _
  have h2 : t^2 ∣ w*(x^2 + s*x*y + d*y^2) := by
    rw [show w*(x^2 + s*x*y + d*y^2) = (x-v*y)*w*(x+v*y+s*y)+(v^2 + s*v*1 + d*1^2)*(w*y^2) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left hq _)
  have h3 := Int.le_of_dvd (mul_pos hw h) h2
  nlinarith [mul_lt_mul_of_pos_left ht hw]

theorem combine {s d x y z w m t r : ℤ} (hs : 0 < s) (hd : s^2 < d)
    (hy : 0 < y) (hw : 0 < w) (hm : 0 < m)
    (hx : (x^2 + s*x*y + d*y^2) = t^2*m) (hz : (z^2 + s*z*w + d*w^2) = r^2*m)
    (h₀ : 0 ≤ x ↔ 0 ≤ z) (h₁ : 0 ≤ x+s*y ↔ 0 ≤ z+s*w)
    (hxz : x ≡ z [ZMOD m]) (hyw : y ≡ w [ZMOD m]) (hne : z*y-x*w ≠ 0) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ (a^2 + s*a*b + d*b^2) = (t*r)^2 := by
  have he : m ∣ (x^2 + s*x*y + d*y^2) := by rw [hx]; exact dvd_mul_left _ _
  have ha : m ∣ x*z+s*x*w+d*y*w := by
    have h : (x^2 + s*x*y + d*y^2) ≡ x*z+s*x*w+d*y*w [ZMOD m] := by
      rw [sq,sq,← mul_assoc d y y]
      exact ((hxz.mul_left x).add (hyw.mul_left (s*x))).add (hyw.mul_left (d*y))
    exact h.dvd_iff.mp he
  have hb : m ∣ z*y-x*w := by
    have h : x*w ≡ z*y [ZMOD m] := (hyw.symm.mul_left x).trans (hxz.mul_right y)
    exact h.dvd
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have hp : 0 < a := by
    have h := cross_pos hs hd hy hw h₀ h₁
    rw [ha] at h
    exact pos_of_mul_pos_right h hm.le
  have hp' : 0 < a+s*b := by
    have h := cross_pos hs hd hw hy h₀.symm h₁.symm
    apply pos_of_mul_pos_right _ hm.le
    rw [show m*(a+s*b)=z*x+s*z*y+d*w*y by linear_combination -ha - s*hb]
    exact h
  have hq : (a^2 + s*a*b + d*b^2) = (t*r)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hm.ne')
    rw [show m^2 * (a^2 + s*a*b + d*b^2) = ((m*a)^2 + s*(m*a)*(m*b) + d*(m*b)^2) by ring,← ha,← hb]
    rw [show m^2*(t*r)^2 = t^2*m*(r^2*m) by ring,← hx,← hz]
    ring
  have bn : b ≠ 0 := by intro e; rw [e,mul_zero] at hb;exact hne hb
  rcases lt_or_gt_of_ne bn with h|h
  · exact ⟨a+s*b,-b,hp',neg_pos.mpr h,by rw [← hq];ring⟩
  · exact ⟨a,b,hp,h,hq⟩

/-- For a positive definite form with a simple root 0 modulo p,
    some power of p is represented in the strictly positive cone. -/
theorem powerNorm {p : ℕ} (hp : 1 < p) {s d : ℤ} (hs : 0 < s) (hd : s^2 < d)
    (hsp : (p:ℤ) ∣ s-1) (hdp : (p:ℤ) ∣ d) :
    ∃ (e : ℕ) (a b : ℤ), 0 < a ∧ 0 < b ∧ (a^2 + s*a*b + d*b^2) = (p:ℤ)^e := by
  classical
  choose x y u m h using fun e => sample hp hs hd hsp hdp e
  let C := (1+s+d).toNat+1
  have hm (i : ℕ) : 0 < m i ∧ m i ≤ 1+s+d :=
    ⟨(h i).2.2.2.2.1,(h i).2.2.2.2.2.1⟩
  let res (i : ℕ) (z : ℤ) : Fin C :=
    ⟨(z % m i).toNat,by
      have := Int.emod_lt_of_pos z (hm i).1
      have := (hm i).2
      unfold C;omega⟩
  let color : ℕ → Fin C × Fin C × Fin C × Bool × Bool := fun i =>
    (⟨(m i).toNat,by have := hm i; unfold C; omega⟩,
     res i (x i),res i (y i),decide (0 ≤ x i),decide (0 ≤ x i+s*y i))
  obtain ⟨c,hc⟩ := Finite.exists_infinite_fiber color
  have inf : (color ⁻¹' {c}).Infinite := Set.infinite_coe_iff.mp hc
  obtain ⟨i,hi⟩ := inf.nonempty
  have p1 : 1 < (p:ℤ) := by exact_mod_cast hp
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (((x i)^2 + s*(x i)*(y i) + d*(y i)^2)) p1
  obtain ⟨j,hj,hjn⟩ := inf.exists_gt n
  change color i = c at hi
  change color j = c at hj
  have eq := hi.trans hj.symm
  simp only [color,Prod.mk.injEq,Fin.mk.injEq,res,decide_eq_decide] at eq
  obtain ⟨eqm,eqx,eqy,e0,e1⟩ := eq
  obtain ⟨hyi,_,_,_,hmi,_,hqi⟩ := h i
  obtain ⟨hyj,hle,hzj,huj,hmj,_,hqj⟩ := h j
  have me : m j = m i := by omega
  rw [me] at hqj eqx eqy
  have er {a b : ℤ} (he : (a % m i).toNat = (b % m i).toNat) : a ≡ b [ZMOD m i] := by
    have := Int.emod_nonneg a hmi.ne'
    have := Int.emod_nonneg b hmi.ne'
    unfold Int.ModEq;omega
  have hn' : ((x i)^2 + s*(x i)*(y i) + d*(y i)^2) < (p:ℤ)^(j+1) :=
    hn.trans_le (pow_le_pow_right₀ p1.le (by omega))
  have pos : 0 < ((x i)^2 + s*(x i)*(y i) + d*(y i)^2) := by rw [hqi]; positivity
  have ne := nonparallel hyj hle huj hzj pos hn'
  obtain ⟨a,b,ha,hb,hab⟩ :=
    combine hs hd hyi hyj hmi hqi hqj e0 e1 (er eqx) (er eqy) ne
  exact ⟨(i+1+(j+1))*2,a,b,ha,hb,by rw [pow_mul,pow_add];exact hab⟩

theorem tuple {r a b g p : ℕ} (ha : 0 < a) (hb : 0 < b) (hg : 1 < g) (hp : 0 < p) :
    (∃ x : Fin (r+3) → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = (a^2 + (1 + r*p^(r+3))*a*b + g^(r+3)*b^2) ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, x i = t ^ (r+3)) := by
  let x : Fin (r+3) → ℕ := Fin.cons (a^2) (Fin.cons (g^(r+3)*b^2)
    (Fin.cons (a*b) (fun _ : Fin r => p^(r+3)*a*b)))
  refine ⟨x,?_,?_,?_,g*p^r*(a*b),?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [x,Fin.cons_zero]; positivity
    refine Fin.cases ?_ (fun l => ?_) j
    · simp only [x,Fin.cons_succ,Fin.cons_zero]; positivity
    refine Fin.cases ?_ (fun h => ?_) l
    · simp only [x,Fin.cons_succ,Fin.cons_zero]; positivity
    · simp only [x,Fin.cons_succ]; positivity
  · simp only [x, Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    ring
  · by_contra! h
    have he := h 0 (Fin.succ (Fin.succ 0))
    have hd := h (Fin.succ 0) 0
    simp only [x,Fin.cons_zero,Fin.cons_succ,sq] at he hd
    have eq := Nat.eq_of_mul_eq_mul_left ha he
    rw [eq] at hd
    exact (ne_of_gt (one_lt_pow₀ hg (by omega : r+3 ≠ 0)))
      (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hb hb) (hd.trans (one_mul _).symm))
  · simp only [x,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
    rw [mul_pow (g*p^r),mul_pow g,← pow_mul p r, Nat.mul_comm r (r+3),pow_mul]
    ring

/-- Every base p > 1, even composite, has a power with the desired representation. -/
theorem some_power (k p : ℕ) (hk : 3 ≤ k) (hp : 1 < p) : ∃ e : ℕ, (∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = (p^e) ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, x i = t ^ k) := by
  obtain ⟨r,rfl⟩ : ∃ r, k = r+3 := ⟨k-3,by omega⟩
  let s := 1 + r*p^(r+3)
  let g := p*(s+1)
  have hs : 0 < s := by unfold s;omega
  have hg : s < g := by unfold g; nlinarith
  have hd : s^2 < g^(r+3) :=
    (show s^2 < g^2 by nlinarith).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 : (p:ℤ) ∣ (s:ℤ)-1 := by
    unfold s
    push_cast
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : r+3 ≠ 0)) _
  have h2 : (p:ℤ) ∣ (g:ℤ)^(r+3) :=
    dvd_trans (by unfold g;push_cast;exact dvd_mul_right _ _) (dvd_pow_self _ (by omega))
  obtain ⟨e,a,b,ha,hb,he⟩ := powerNorm hp (s := (s:ℤ)) (d := (g:ℤ)^(r+3))
    (by exact_mod_cast hs) (by exact_mod_cast hd) h1 h2
  lift a to ℕ using ha.le
  lift b to ℕ using hb.le
  have eq : a^2+s*a*b+g^(r+3)*b^2=p^e := by exact_mod_cast he
  refine ⟨e,?_⟩
  rw [← eq]
  exact tuple (by omega) (by omega) (by omega) (by omega)

/-- Sun's conjecture, restricted to a single number of summands, is equivalent
    to its restriction to all sufficiently large primes (exponent one). -/
theorem iff_primes (k : ℕ) (hk : 3 ≤ k) :
    (∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, M < n → (∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = n ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, x i = t ^ k)) ↔
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → (∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = p ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, x i = t ^ k) := by
  constructor
  · rintro ⟨M,_,h⟩
    exact ⟨M,fun p _ => h p⟩
  rintro ⟨B,hB⟩
  have h (p : ℕ) : ∃ e : ℕ, 1 < p → (∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = (p^e) ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, x i = t ^ k) := by
    by_cases hp : 1 < p
    · obtain ⟨e,he⟩ := some_power k p hk hp
      exact ⟨e,fun _ => he⟩
    · exact ⟨0,fun h' => (hp h').elim⟩
  choose E hE using h
  let S := Finset.range (B+1)
  let b := max 1 (S.sup (fun p => p^E p))
  refine (iff_primePowers k).mpr ⟨b,?_⟩
  intro p e hp hgt
  have he : e ≠ 0 := by
    intro z
    rw [z,pow_zero] at hgt
    exact (not_lt_of_ge (le_max_left _ _)) hgt
  by_cases hlarge : B < p
  · exact of_dvd (hB p hp hlarge) (pow_pos hp.pos _) (dvd_pow_self p he)
  have hmem : p ∈ S := Finset.mem_range.mpr (by omega)
  have hle : p^E p ≤ b :=
    (Finset.le_sup (f := fun p => p^E p) hmem).trans (le_max_right _ _)
  have he' : E p ≤ e := by
    by_contra! hlt
    exact hgt.not_ge ((Nat.pow_le_pow_right hp.pos hlt.le).trans hle)
  exact of_dvd (hE p hp.one_lt) (pow_pos hp.pos _) (pow_dvd_pow _ he')

/- Split-prime lemmas by @Cube-Oakley from proof #66274, with the integer norm inlined. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/123ee26c4df0f93754a9fb688113cc67c6bdf022/proofs/oeis-a374090.lean#L90-L116 (via LTS Wiki)
/-- A prime congruent to two modulo three can divide the norm only if it divides
both coordinates. -/
theorem inert_dvd_coordinates {p x y : ℕ} (hp : p.Prime) (hm : p % 3 = 2)
    (h : p ∣ x^2 + x*y + y^2) : p ∣ x ∧ p ∣ y := by
  let : Fact p.Prime := ⟨hp⟩
  have eqn := (ZMod.natCast_eq_zero_iff _ p).mpr h
  push_cast at eqn
  by_cases hy : (y : ZMod p) = 0
  · rw [hy] at eqn
    have hx : (x : ZMod p) = 0 := by simpa using eqn
    exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hx, (ZMod.natCast_eq_zero_iff _ _).mp hy⟩
  · let r := (x : ZMod p) / (y : ZMod p)
    have quad : r^2 + r + 1 = 0 := by
      dsimp [r]
      field_simp
      linear_combination eqn
    have cube : r^3 = 1 := by linear_combination (r-1)*quad
    have hr : r ≠ 0 := by rintro h0; simp [h0] at cube
    have fermat := ZMod.pow_card_sub_one_eq_one hr
    have exp : p-1 = 3*(p/3)+1 := by omega
    rw [exp, pow_succ, pow_mul, cube, one_pow, one_mul] at fermat
    rw [fermat] at quad
    have h3 : (3 : ZMod p) = 0 := by linear_combination quad
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    have := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd
    have := hp.two_le
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/123ee26c4df0f93754a9fb688113cc67c6bdf022/proofs/oeis-a374090.lean#L718-L745 (via LTS Wiki)
/-- The two isotropic lines modulo a split prime have slopes r and -1-r. -/
theorem split_roots {p : ℕ} (hp : p.Prime) (hm : p % 3 = 1) :
    ∃ r : ZMod p, r ≠ -1-r ∧ ∀ z : ZMod p, z^2+z+1=0 ↔ z=r ∨ z= -1-r := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdiv : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    exact ⟨p/3, by omega⟩
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 hdiv
  let r : ZMod p := u
  have cube : r^3=1 := by
    have h := congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) (hu ▸ pow_orderOf_eq_one u : u^3=1)
    simpa [r] using h
  have hn : r ≠ 1 := by
    intro h
    have he : u=1 := Units.ext h
    simp [he] at hu
  have quad : r^2+r+1=0 := by
    have prod : (r-1)*(r^2+r+1)=0 := by linear_combination cube
    exact (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hn)
  refine ⟨r, ?_, fun z => ?_⟩
  · intro he
    have hthree : (3 : ZMod p)=0 := by linear_combination 4*quad - (2*r+1)*(he)
    have hpd := (ZMod.natCast_eq_zero_iff 3 p).mp hthree
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hpd with h | h <;> have := hp.two_le <;> omega
  · have id : z^2+z+1=(z-r)*(z-(-1-r)) := by linear_combination quad
    rw [id, mul_eq_zero, sub_eq_zero, sub_eq_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/123ee26c4df0f93754a9fb688113cc67c6bdf022/proofs/oeis-a374090.lean#L746-L754 (via LTS Wiki)
private theorem prime_ne_sq {p : ℕ} (hp : p.Prime) (t : ℕ) : p ≠ t^2 := by
  intro h
  have hd : t ∣ p := h ▸ dvd_pow_self t (by decide : 2 ≠ 0)
  rcases (Nat.dvd_prime hp).mp hd with ht | ht
  · simp [ht] at h
    exact hp.ne_one h
  · rw [ht] at h
    nlinarith [hp.two_le]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/123ee26c4df0f93754a9fb688113cc67c6bdf022/proofs/oeis-a374090.lean#L755-L771 (via LTS Wiki)
private theorem bounded_sector {x y s : ℤ} (hx : -s ≤ x ∧ x ≤ s) (hy : -s ≤ y ∧ y ≤ s) :
    ∃ u v : ℕ, (u : ℤ) ≤ s ∧ (v : ℤ) ≤ s ∧ ((u : ℤ)^2+(u : ℤ)*(v : ℤ)+(v : ℤ)^2) = ((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2) := by
  suffices ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a ≤ s ∧ b ≤ s ∧ ((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2) = ((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2) by
    obtain ⟨a,b,ha,hb,has,hbs,he⟩ := this
    exact ⟨a.toNat,b.toNat,by simpa [ha] using has,by simpa [hb] using hbs,by simpa [ha,hb] using he⟩
  by_cases ha : 0 ≤ x
  · by_cases hb : 0 ≤ y
    · exact ⟨x,y,ha,hb,hx.2,hy.2,rfl⟩
    · by_cases h : 0 ≤ x+y
      · exact ⟨x+y,-y,h,by omega,by omega,by omega,by ring⟩
      · exact ⟨x,-(x+y),ha,by omega,by omega,by omega,by ring⟩
  · by_cases hb : 0 ≤ y
    · by_cases h : 0 ≤ x+y
      · exact ⟨-x,x+y,by omega,h,by omega,by omega,by ring⟩
      · exact ⟨-(x+y),y,by omega,hb,by omega,by omega,by ring⟩
    · exact ⟨-x,-y,by omega,by omega,by omega,by omega,by ring⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/123ee26c4df0f93754a9fb688113cc67c6bdf022/proofs/oeis-a374090.lean#L772-L843 (via LTS Wiki)
/-- A pigeonhole argument in the square of side floor(sqrt p) produces a
nonzero norm below 3p. The inert-prime obstruction excludes 2p. -/
theorem split_prime_has_positive_norm {p : ℕ} (hp : p.Prime) (hm : p % 3 = 1) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u^2+u*v+v^2=p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,_,hr⟩ := split_roots hp hm
  have quad := (hr r).2 (Or.inl rfl)
  let grid := Fin (p.sqrt+1) × Fin (p.sqrt+1)
  let slope (q : grid) : ZMod p := (q.1.val : ZMod p)-r*q.2.val
  have hcard : Fintype.card (ZMod p) < Fintype.card grid := by
    simpa [grid, sq] using Nat.lt_succ_sqrt' p
  obtain ⟨⟨a,b⟩,⟨c,d⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt slope hcard
  let x : ℤ := (a.val : ℤ)-c.val
  let y : ℤ := (b.val : ℤ)-d.val
  have hx : -(p.sqrt : ℤ) ≤ x ∧ x ≤ p.sqrt := by dsimp [x]; have := a.isLt; have := c.isLt; omega
  have hy : -(p.sqrt : ℤ) ≤ y ∧ y ≤ p.sqrt := by dsimp [y]; have := b.isLt; have := d.isLt; omega
  have nz : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    apply hne
    exact Prod.ext (show a=c from Fin.ext (by dsimp [x] at h; omega))
      (show b=d from Fin.ext (by dsimp [y] at h; omega))
  have hsl : (x : ZMod p) = r * (y : ZMod p) := by
    dsimp [x,y]
    push_cast
    dsimp [slope] at he
    linear_combination he
  obtain ⟨u,v,hu,hv,heq⟩ := bounded_sector hx hy
  let n := u^2+u*v+v^2
  have eqI : (n : ℤ) = ((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2) := by exact_mod_cast heq
  have hmod : (n : ZMod p) = 0 := by
    have h := congrArg (fun z : ℤ => (z : ZMod p)) eqI
    push_cast at h
    rw [h, hsl]
    linear_combination (y : ZMod p)^2*quad
  have hd := (ZMod.natCast_eq_zero_iff n p).mp hmod
  have npos : 0 < n := by
    by_contra! h
    have e0 : ((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2)=0 := by omega
    have hxy : x^2+y^2 ≤ 0 := by nlinarith [sq_nonneg (x+y)]
    rcases nz with nx | ny
    · nlinarith [sq_pos_of_ne_zero nx, sq_nonneg y]
    · nlinarith [sq_nonneg x, sq_pos_of_ne_zero ny]
  have bound : n < 3*p := by
    have hsq := lt_of_le_of_ne (Nat.sqrt_le' p) (prime_ne_sq hp p.sqrt).symm
    have hu' : u ≤ p.sqrt := by exact_mod_cast hu
    have hv' : v ≤ p.sqrt := by exact_mod_cast hv
    dsimp [n]
    nlinarith [Nat.pow_le_pow_left hu' 2, Nat.pow_le_pow_left hv' 2, Nat.mul_le_mul hu' hv']
  obtain ⟨j,hj⟩ := hd
  have jpos : 0 < j := Nat.pos_of_mul_pos_left (hj ▸ npos)
  have jlt : j < 3 := by
    rw [hj, mul_comm 3 p] at bound
    exact (Nat.mul_lt_mul_left hp.pos).mp bound
  have notTwo : j ≠ 2 := by
    intro h
    have h2 : 2 ∣ n := ⟨p, by rw [hj,h,mul_comm]⟩
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := inert_dvd_coordinates (by decide : Nat.Prime 2) (by decide) h2
    have hn : n = 4*(a^2+a*b+b^2) := by dsimp [n]; rw [ha,hb]; ring
    have hp2 : 2 ∣ p := ⟨a^2+a*b+b^2, by rw [h] at hj; omega⟩
    rcases (Nat.dvd_prime hp).mp hp2 with ht | ht <;> omega
  have jone : j=1 := by omega
  have normeq : n=p := by simpa [jone] using hj
  have upos : 0 < u := by
    by_contra! h
    have hu0 : u=0 := by omega
    exact prime_ne_sq hp v (by simpa [n,hu0] using normeq.symm)
  have vpos : 0 < v := by
    by_contra! h
    have hv0 : v=0 := by omega
    exact prime_ne_sq hp u (by simpa [n,hv0] using normeq.symm)
  exact ⟨u,v,upos,vpos,normeq⟩

/-- A split prime above 3 supplies three terms in geometric progression. -/
theorem triple {p : ℕ} (hp : p.Prime) (_h3 : 3 < p) (h : p % 3 = 1) :
    (∃ x : Fin 3 → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = p ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, x i = t ^ 3) := by
  obtain ⟨u,v,hu,hv,he⟩ := split_prime_has_positive_norm hp h
  refine ⟨![u^2,u*v,v^2],?_,?_,?_,u*v,?_⟩
  · intro i
    fin_cases i <;> simp [hu,hv]
  · simpa [Fin.sum_univ_succ,add_assoc] using he
  · have hne : u ≠ v := by
      rintro rfl
      have hd : 3 ∣ p := ⟨u^2,by rw [← he]; ring⟩
      rcases (Nat.dvd_prime hp).mp hd with h' | h' <;> omega
    exact ⟨0,1,by change u^2 ≠ u*v;rw [sq]; exact fun h' => hne (Nat.eq_of_mul_eq_mul_left hu h')⟩
  · simp [Fin.prod_univ_succ]
    ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237050.main := by
  intro hc hm k hk
  apply (iff_primes k hk).mpr
  rcases eq_or_lt_of_le hk with h|h
  · subst k
    obtain ⟨B,hB⟩ := hc
    refine ⟨max 3 B,fun p hp hgt => ?_⟩
    have h3 : 3 < p := by omega
    have hne : p % 3 ≠ 0 := by
      intro eq
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero eq) with h'|h' <;> omega
    by_cases h1 : p % 3 = 1
    · exact triple hp h3 h1
    · exact hB p hp (by omega) (by omega)
  · exact hm k h

end OMA.R_oeis_a237050_R1
