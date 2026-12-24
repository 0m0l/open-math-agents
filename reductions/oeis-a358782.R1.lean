import OMAStatements.S_oeis_a358782

-- A358782. Triple intersections of diameter circles in a regular odd polygon.
-- Credit: @nixhound
-- Earlier desk note 492425 by @lounis1313 distinguished the endpoint patterns.

namespace OMA.R_oeis_a358782_R1

open Polynomial

lemma projection {u v b c : ℂ} (hbc : b ≠ c) (hu : u ≠ 1)
    (hb : (u-1)*(b*v-1) + b*(u-b)*(v-1) = 0)
    (hc : (u-1)*(c*v-1) + c*(u-c)*(v-1) = 0) :
    2*(u-1) = -(b-1)*(c-1) ∧ 2*b*c*(v-1) = -(b-1)*(c-1) := by
  have hh : (b-c)*((u-1)-b*c*(v-1)) = 0 := by
    linear_combination c*hb - b*hc
  have hv := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hbc)
  have he : (u-1)*(2*(u-1)+(b-1)*(c-1)) = 0 := by
    linear_combination c*hb + (2*u-1-b)*hv
  have hp := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hu)
  constructor
  · linear_combination hp
  · linear_combination hp - 2*hv

open scoped ComplexConjugate

lemma circle_eq {a b u : ℂ} (h : ‖u - (a+b)/2‖ = ‖a-b‖/2) :
    (u-a)*(conj u-conj b) + (u-b)*(conj u-conj a) = 0 := by
  have hn : 4*Complex.normSq (u-(a+b)/2) = Complex.normSq (a-b) := by
    rw [← Complex.sq_norm, ← Complex.sq_norm, h]
    ring
  have hc := congrArg (fun r : ℝ => (r : ℂ)) hn
  push_cast at hc
  simp only [Complex.normSq_eq_conj_mul_self, map_sub, map_add, map_div₀, map_ofNat] at hc
  linear_combination hc / 2

lemma cleared_circle {a b u : ℂ} (ha : a*conj a = 1) (hb : b*conj b = 1)
    (h : ‖u - (a+b)/2‖ = ‖a-b‖/2) :
    a*(u-a)*(b*conj u-1) + b*(u-b)*(a*conj u-1) = 0 := by
  linear_combination a*b*circle_eq h + a*(u-a)*hb + b*(u-b)*ha

open OMA.S_oeis_a358782

/-- Cyclotomic nondivisibility for the shared-endpoint cases surviving specialization at one. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 3 ≤ n → ∀ b c d e : Fin n,
  b.val ≠ 0 → c.val ≠ 0 → d.val ≠ 0 → e.val ≠ 0 → b ≠ c → d ≠ e →
  (∀ p k : ℕ, p.Prime → n = p^(k+1) → (p : ℤ) ∣ -8 * (d.val : ℤ) * e.val) →
  let geom (k : ℕ) : ℤ[X] := ∑ i ∈ Finset.range k, X ^ i

  let obstruction (b c d e : ℕ) : ℤ[X] :=
    let t := (X - 1) * geom b * geom c
    X^d * (-2 * geom d - t) * (2 * X^b * X^c * geom e - X^e * t) +
    X^e * (-2 * geom e - t) * (2 * X^b * X^c * geom d - X^d * t)
  ¬ cyclotomic n ℤ ∣ obstruction b c d e

/-- Three diameter circles using six distinct vertices cannot concur off the polygon. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 3 ≤ n → ∀ u : ℂ, (∀ i : Fin n, u ≠ z n i) →
  ∀ a b c : Fin n × Fin n, a.1 < a.2 → b.1 < b.2 → c.1 < c.2 →
  let separate (a b : Fin n × Fin n) : Prop :=
    a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2
  separate a b → separate a c → separate b c →
  OnCircle n a.1 a.2 u → OnCircle n b.1 b.2 u → ¬ OnCircle n c.1 c.2 u

lemma diameter_symm {a b u : ℂ} (h : ‖u - (a + b)/2‖ = ‖a - b‖/2) : ‖u - (b + a)/2‖ = ‖b - a‖/2 := by
  simpa only [add_comm b a, norm_sub_rev b a] using h

lemma scale_diameter {a b u : ℂ} (v : ℂ) (h : ‖u - (a + b)/2‖ = ‖a - b‖/2) :
    ‖(u/v) - ((a/v) + (b/v))/2‖ = ‖(a/v) - (b/v)‖/2 := by
  rw [show u/v - (a/v+b/v)/2 = (u-(a+b)/2)/v by ring,
      show a/v-b/v = (a-b)/v by ring, norm_div, norm_div, h]
  ring

lemma star {u b c e : ℂ} (hu : u ≠ 1) (hbc : b ≠ c) (hbe : b ≠ e)
    (hb : b*conj b = 1) (hc : c*conj c = 1) (he : e*conj e = 1)
    (ab : ‖u - (1 + b)/2‖ = ‖1 - b‖/2) (ac : ‖u - (1 + c)/2‖ = ‖1 - c‖/2) (ae : ‖u - (1 + e)/2‖ = ‖1 - e‖/2) : c = e := by
  have B := cleared_circle (a := 1) (by simp) hb ab
  have C := cleared_circle (a := 1) (by simp) hc ac
  have E := cleared_circle (a := 1) (by simp) he ae
  simp only [one_mul] at B C E
  have h := (projection hbc hu B C).1
  have h' := (projection hbe hu B E).1
  have hprod : (b-1)*(c-e) = 0 := by linear_combination h - h'
  rcases mul_eq_zero.mp hprod with hb1 | hce
  · have := h
    rw [hb1] at this
    exact (hu (by linear_combination this / 2)).elim
  · exact sub_eq_zero.mp hce

lemma shared_impossible (hyp : H1) {n : ℕ} (ho : Odd n) (hn : 3 ≤ n)
    (i j k d e : Fin n) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (de : d ≠ e)
    (dcase : d = i → e ≠ j ∧ e ≠ k) (ecase : e = i → d ≠ j ∧ d ≠ k)
    {u : ℂ} (hu : u ≠ z n i)
    (ab : ‖u - ((z n i) + (z n j))/2‖ = ‖(z n i) - (z n j)‖/2) (ac : ‖u - ((z n i) + (z n k))/2‖ = ‖(z n i) - (z n k)‖/2)
    (ce : ‖u - ((z n d) + (z n e))/2‖ = ‖(z n d) - (z n e)‖/2) : False := by
  let geom (k : ℕ) : ℤ[X] := ∑ i ∈ Finset.range k, X ^ i

  let obstruction (b c d e : ℕ) : ℤ[X] :=
    let t := (X - 1) * geom b * geom c
    X^d * (-2 * geom d - t) * (2 * X^b * X^c * geom e - X^e * t) +
    X^e * (-2 * geom e - t) * (2 * X^b * X^c * geom d - X^d * t)

  -- Removing the two factors X - 1 exposes the index product at X = 1.
  have specialization (b c d e : ℕ) :
      (obstruction b c d e).eval 1 = -8 * (d : ℤ) * e := by
    simp [obstruction, geom, eval_finsetSum]
    ring

  have divides_specialization {p k : ℕ} [hp : Fact p.Prime] {z : ℂ}
      (hz : IsPrimitiveRoot z (p^(k+1))) (b c d e : ℕ)
      (h : aeval z (obstruction b c d e) = 0) : (p : ℤ) ∣ -8 * (d : ℤ) * e := by
    have hn : 0 < p ^ (k + 1) := pow_pos hp.out.pos _
    have hd := minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn) h
    rw [← cyclotomic_eq_minpoly hz hn] at hd
    obtain ⟨f, hf⟩ := hd
    use f.eval 1
    simpa [specialization] using congrArg (eval (1 : ℤ)) hf

  have geom_mul (z : ℂ) (k : ℕ) :
      (z-1) * aeval z (geom k) = z^k-1 := by
    simp [geom, mul_comm (z-1), geom_sum_mul]

  -- Substitute the projection and its conjugate into the third circle equation.
  have concurrence_obstruction {z u v : ℂ} (hz : z ≠ 1) (b c d e : ℕ)
      (hu : 2*(u-1) = -(z^b-1)*(z^c-1))
      (hv : 2*z^b*z^c*(v-1) = -(z^b-1)*(z^c-1))
      (he : z^d*(u-z^d)*(z^e*v-1) + z^e*(u-z^e)*(z^d*v-1) = 0) :
      aeval z (obstruction b c d e) = 0 := by
    let g := fun k : ℕ => aeval z (geom k)
    let t := (z-1)*g b*g c
    have ht : (z-1)*t = (z^b-1)*(z^c-1) := by
      calc _ = ((z-1)*g b)*((z-1)*g c) := by dsimp [t]; ring
           _ = _ := by rw [show (z-1)*g b = _ from geom_mul z b, show (z-1)*g c = _ from geom_mul z c]
    have h₁ (k : ℕ) : (z-1)*(-2*g k-t) = 2*(u-z^k) := by
      have hg : (z-1)*g k = z^k-1 := geom_mul z k
      linear_combination -2*hg - ht - hu
    have h₂ (k : ℕ) : (z-1)*(2*z^b*z^c*g k - z^k*t) = 2*z^b*z^c*(z^k*v-1) := by
      have hg : (z-1)*g k = z^k-1 := geom_mul z k
      linear_combination 2*z^b*z^c*hg - z^k*ht - z^k*hv
    have hzero : (z-1)^2 * aeval z (obstruction b c d e) = 0 := by
      simp only [obstruction, map_add, map_sub, map_mul, map_neg, map_ofNat, map_one,
        map_pow, aeval_X]
      change (z-1)^2 * (z^d * (-2*g d-t) * (2*z^b*z^c*g e-z^e*t) +
        z^e * (-2*g e-t) * (2*z^b*z^c*g d-z^d*t)) = 0
      linear_combination z^d*((z-1)*(2*z^b*z^c*g e-z^e*t))*(h₁ d) +
        z^d*2*(u-z^d)*(h₂ e) + z^e*((z-1)*(2*z^b*z^c*g d-z^d*t))*(h₁ e) +
        z^e*2*(u-z^e)*(h₂ d) + 4*z^b*z^c*he

    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hz))
  let w := Complex.exp (2*Real.pi*Complex.I/n)
  have hw : IsPrimitiveRoot w n := Complex.isPrimitiveRoot_exp n (by omega)
  have hpow (l : Fin n) : w^l.val = z n l := by
    unfold w z
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hnz : n ≠ 0 := by omega
  let : NeZero n := ⟨hnz⟩
  have zinj : Function.Injective (fun l : Fin n => z n l) := by
    intro l m h
    apply Fin.ext
    apply hw.pow_inj l.isLt m.isLt
    simpa [hpow] using h
  have unity (l : Fin n) : (z n l)^n = 1 := by
    rw [← hpow, ← pow_mul, Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow]
  have zi : z n i ≠ 0 := Complex.exp_ne_zero _
  let f (l : Fin n) := z n l / z n i
  have f_inj : Function.Injective f := fun _ _ h => zinj ((div_left_inj' zi).mp h)
  have fi : f i = 1 := div_self zi
  have fn (l : Fin n) : (f l)^n = 1 := by simp [f,div_pow,unity]
  have unit (l : Fin n) : f l * conj (f l) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, Complex.norm_eq_one_of_pow_eq_one (fn l) hnz]
    norm_num
  have repr (l : Fin n) : ∃ t : Fin n, w^t.val = f l := by
    obtain ⟨t,ht,heq⟩ := hw.eq_pow_of_pow_eq_one (fn l)
    exact ⟨⟨t,ht⟩,heq⟩
  let v := u / z n i
  have hv : v ≠ 1 := by simpa [v, div_eq_one_iff_eq zi] using hu
  have B : ‖v - (1 + (f j))/2‖ = ‖1 - (f j)‖/2 := by simpa only [← fi] using scale_diameter (z n i) ab
  have C : ‖v - (1 + (f k))/2‖ = ‖1 - (f k)‖/2 := by simpa only [← fi] using scale_diameter (z n i) ac
  have E : ‖v - ((f d) + (f e))/2‖ = ‖(f d) - (f e)‖/2 := scale_diameter (z n i) ce
  have nonstar : ∀ l : Fin n, l ≠ j → l ≠ k → ¬ ‖v - (1 + (f l))/2‖ = ‖1 - (f l)‖/2 := by
    intro l lj lk circle
    exact lk ((f_inj (star hv (f_inj.ne jk) (f_inj.ne lj.symm)
      (unit j) (unit k) (unit l) B C circle)).symm)
  by_cases hd : d = i
  · rw [hd,fi] at E
    exact nonstar e (dcase hd).1 (dcase hd).2 E
  by_cases he : e = i
  · rw [he,fi] at E
    exact nonstar d (ecase he).1 (ecase he).2 (diameter_symm E)
  obtain ⟨b,hb⟩ := repr j
  obtain ⟨c,hc⟩ := repr k
  obtain ⟨r,hr⟩ := repr d
  obtain ⟨s,hs⟩ := repr e
  have nz {t l : Fin n} (ht : w^t.val = f l) (hl : l ≠ i) : t.val ≠ 0 := by
    intro h
    exact hl (f_inj (by simpa [h,fi] using ht.symm))
  have distinct {a b l m : Fin n} (ha : w^a.val = f l) (hb : w^b.val = f m)
      (hl : l ≠ m) : a ≠ b := by
    rintro rfl
    exact hl (f_inj (ha.symm.trans hb))
  have eb := cleared_circle (a := 1) (by simp) (unit j) B
  have ec := cleared_circle (a := 1) (by simp) (unit k) C
  simp only [one_mul] at eb ec
  obtain ⟨p₁,p₂⟩ := projection (f_inj.ne jk) hv eb ec
  have eqn := cleared_circle (unit d) (unit e) E
  rw [← hb, ← hc] at p₁ p₂
  rw [← hr, ← hs] at eqn
  have van := concurrence_obstruction (hw.ne_one (by omega)) b c r s p₁ p₂ eqn
  apply hyp n ho hn b c r s (nz hb ij.symm) (nz hc ik.symm) (nz hr hd) (nz hs he)
    (distinct hb hc jk) (distinct hr hs de) _ _
  · intro p a hp h
    let : Fact p.Prime := ⟨hp⟩
    exact divides_specialization (h ▸ hw) b c r s van
  · rw [cyclotomic_eq_minpoly hw (by omega)]
    exact minpoly.isIntegrallyClosed_dvd (hw.isIntegral (by omega)) van

lemma handle_overlap (hyp : H1) {n : ℕ} (ho : Odd n) (hn : 3 ≤ n) {u : ℂ}
    (hu : ∀ i : Fin n, u ≠ z n i) (a b c : Fin n × Fin n)
    (ao : a.1 < a.2) (bo : b.1 < b.2) (co : c.1 < c.2)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ov : ¬ (a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2))
    (A : OnCircle n a.1 a.2 u) (B : OnCircle n b.1 b.2 u)
    (C : OnCircle n c.1 c.2 u) : False := by
  obtain ⟨a₁,a₂⟩ := a
  obtain ⟨b₁,b₂⟩ := b
  obtain ⟨d,e⟩ := c
  simp only [not_and, not_not] at *
  change ‖u - ((z n a₁) + (z n a₂))/2‖ = ‖(z n a₁) - (z n a₂)‖/2 at A
  change ‖u - ((z n b₁) + (z n b₂))/2‖ = ‖(z n b₁) - (z n b₂)‖/2 at B
  by_cases h : a₁ = b₁
  · subst b₁
    exact shared_impossible hyp ho hn a₁ a₂ b₂ d e (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind) (hu _) A B C
  by_cases h' : a₁ = b₂
  · subst b₂
    exact shared_impossible hyp ho hn a₁ a₂ b₁ d e (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind) (hu _) A (diameter_symm B) C
  by_cases h'' : a₂ = b₁
  · subst b₁
    exact shared_impossible hyp ho hn a₂ a₁ b₂ d e (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind) (hu _) (diameter_symm A) B C
  have hh : a₂ = b₂ := by grind
  subst b₂
  exact shared_impossible hyp ho hn a₂ a₁ b₁ d e (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind) (hu _) (diameter_symm A) (diameter_symm B) C

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358782.main := by
  intro hyp disjoint n ho hn u hu
  by_contra! h
  obtain ⟨a,b,c,⟨ao,A⟩,⟨bo,B⟩,⟨co,C⟩,ab,ac,bc⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).mp h
  let separate (a b : Fin n × Fin n) : Prop :=
    a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2
  by_cases s : separate a b
  · by_cases t : separate a c
    · by_cases v : separate b c
      · exact disjoint n ho hn u hu a b c ao bo co s t v A B C
      · exact handle_overlap hyp ho hn hu b c a bo co ao bc ab.symm ac.symm v B C A
    · exact handle_overlap hyp ho hn hu a c b ao co bo ac ab bc.symm t A C B
  · exact handle_overlap hyp ho hn hu a b c ao bo co ab ac bc s A B C

end OMA.R_oeis_a358782_R1
