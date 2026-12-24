import OMAReductions.R_mse_2751881_R2_H2_R2

/-!
# An inert-prime test for two pairs of cubes

Reduction of mse-2751881.R2.H2.R2.H1. Credit to @jmillertasirio.

For a signed factorization n = s m with s = 1 modulo 3, take z = q 2^j.
Prescribe sums s and -2 s z² for the pairs of bases. The remaining equation is

    27 N = 4 m + s² (8 z⁶ - 1),     N = x² - 2 (2 z t)².

For integral N and odd n the first equation forces N = 1 modulo 8.
The second has a local test for the conductors q considered below.
First find a norm by a pigeonhole argument at split primes and multiplication.
A full projective orbit of the Pell unit 3 + 2√2 modulo q rotates the
second coordinate to zero modulo q. Odd half-period ensures that we can then
lift at 2 by successive squaring without losing divisibility by q.
The case q = 1 needs no finite field hypothesis.

Theorem searchCriterion proves both directions for these prescribed sums.
At q = 1 the choice s = 1 alone can be obstructed by 19. Theorem edgePair
shows that using s = -n as well always gives a sequence with no fixed inert
prime. This does not exclude different obstructions at different indices.

H1 and H2 concern only survivors of every test. For prime n the two sequences
are explicit. For composite n we can also vary over proper signed divisors.
No conjecture on prime values or on the order of a unit is assumed.
-/

namespace OMA.R_mse_2751881_R2_H2_R2_H1_R2

private lemma anisotropic (a b : ℤ) (h : a^2 = 2*b^2) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst b
    simp at h
    exact ⟨h,rfl⟩
  exfalso
  have hr : ((a : ℝ) / b)^2 = 2 := by
    rw [div_pow, div_eq_iff (by exact pow_ne_zero 2 (by exact_mod_cast hb))]
    exact_mod_cast h
  have hs := Real.sq_sqrt (by norm_num : (2:ℝ) ≥ 0)
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hs.trans hr.symm) with e|e
  · exact irrational_sqrt_two.ne_rational a b e
  · exact irrational_sqrt_two.ne_rational (-a) b (by simpa [neg_div] using e)

-- Two points of the square grid give a small nonzero norm divisible by N.
theorem norm_of_root (N : ℕ) (pos : 0 < N) (root : IsSquare (2 : ZMod N)) :
    ∃ x y : ℤ, (N : ℤ) = x^2 - 2*y^2 := by
  let _ : NeZero N := ⟨pos.ne'⟩
  by_cases sq : N.sqrt * N.sqrt = N
  · exact ⟨N.sqrt, 0, by simp [pow_two, ← Nat.cast_mul, sq]⟩
  obtain ⟨r, hr⟩ := root
  let f : Fin (N.sqrt+1) × Fin (N.sqrt+1) → ZMod N :=
    fun t => (t.1.val : ZMod N) + r * t.2.val
  obtain ⟨u,v,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt N)
  let a : ℤ := (u.1.val : ℤ) - v.1.val
  let b : ℤ := (u.2.val : ℤ) - v.2.val
  have bound (i j : Fin (N.sqrt+1)) : ((i.val:ℤ) - j.val)^2 < (N:ℤ) := by
    have h : (N.sqrt : ℤ) * N.sqrt < (N:ℤ) := by
      exact_mod_cast lt_of_le_of_ne (Nat.sqrt_le N) sq
    have l : -(N.sqrt : ℤ) ≤ (i.val:ℤ) - j.val := by omega
    have g : (i.val:ℤ) - j.val ≤ N.sqrt := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr l)]
  have ha : a^2 < (N:ℤ) := bound _ _
  have hb : b^2 < (N:ℤ) := bound _ _
  have dz : a^2 - 2*b^2 ≠ 0 := by
    intro h
    obtain ⟨z,w⟩ := anisotropic a b (sub_eq_zero.mp h)
    unfold a at z
    unfold b at w
    exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have dv : (N:ℤ) ∣ a^2 - 2*b^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have e : (a : ZMod N) = -(r * b) := by
      unfold a b
      push_cast
      unfold f at eq
      linear_combination eq
    push_cast
    rw [e, hr]
    ring
  obtain ⟨k,hk⟩ := dv
  have hk1 : -2 < k := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℤ) ≤ N)
    nlinarith [sq_nonneg a]
  have hk2 : k < 1 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℤ) ≤ N)
    nlinarith [sq_nonneg b]
  have nz : k ≠ 0 := by intro h; simp [h] at hk; contradiction
  have km : k = -1 := by omega
  rw [km] at hk
  exact ⟨a + 2*b, a+b, by linear_combination hk⟩


theorem norm_mul (a b : ℕ) (ha : ∃ x y : ℤ, (a:ℤ) = x^2 - 2*y^2)
    (hb : ∃ x y : ℤ, (b:ℤ) = x^2 - 2*y^2) :
    ∃ x y : ℤ, (↑(a*b:ℕ):ℤ) = x^2 - 2*y^2 := by
  obtain ⟨x,y,hx⟩ := ha
  obtain ⟨z,w,hz⟩ := hb
  exact ⟨x*z+2*y*w,x*w+y*z,by rw [Nat.cast_mul,hx,hz]; ring⟩

theorem norm_neg {N : ℤ} (hn : ∃ x y : ℤ, N = x^2 - 2*y^2) :
    ∃ x y : ℤ, -N = x^2 - 2*y^2 := by
  obtain ⟨x,y,h⟩ := hn
  exact ⟨x+2*y,x+y,by rw [h]; ring⟩

theorem norm_of_even {N : ℤ} (cond : ∀ p ∈ N.natAbs.primeFactors,
    p % 8 = 3 ∨ p % 8 = 5 → Even (padicValNat p N.natAbs)) :
    ∃ x y : ℤ, N = x^2 - 2*y^2 := by
  by_cases hz : N = 0
  · exact ⟨0,0,by simp [hz]⟩
  have hu : ∃ x y : ℤ, ((1:ℕ):ℤ) = x^2 - 2*y^2 := ⟨1,0,by norm_num⟩
  have hN : ∃ x y : ℤ, (N.natAbs:ℤ) = x^2 - 2*y^2 := by
    have prod := Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr hz)
    rw [prod] -- rewrite just the norm on the goal
    refine Finset.prod_induction _ (fun m : ℕ => ∃ x y : ℤ, (m:ℤ) = x^2 - 2*y^2) norm_mul hu ?_
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    let _ : Fact p.Prime := ⟨pp⟩
    by_cases inert : p % 8 = 3 ∨ p % 8 = 5
    · rw [Nat.factorization_def _ pp]
      obtain ⟨m,hm⟩ := cond p hp inert
      exact ⟨(p:ℤ)^m,0,by simp [hm,pow_add,pow_two]⟩
    have base : ∃ x y : ℤ, (p:ℤ) = x^2 - 2*y^2 := by
      by_cases h2 : p = 2
      · exact ⟨2,1,by norm_num [h2]⟩
      have hodd := pp.mod_two_eq_one_iff_ne_two.mpr h2
      exact norm_of_root p pp.pos ((ZMod.exists_sq_eq_two_iff h2).mpr (by omega))
    induction N.natAbs.factorization p with
    | zero => simpa only [pow_zero] using hu
    | succ e ih => rw [pow_succ]; exact norm_mul _ _ ih base
  rcases Int.natAbs_eq_iff.mp (rfl : N.natAbs = N.natAbs) with e|e
  · exact e.symm ▸ hN
  · exact e.symm ▸ norm_neg hN

theorem inert_divides (p : ℕ) (hp : p.Prime) (inert : p%8 = 3 ∨ p%8 = 5)
    (x y : ℤ) (hd : (p:ℤ) ∣ x^2 - 2*y^2) : (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  push_cast at hd
  have h := sub_eq_zero.mp hd
  have yy : (y : ZMod p) = 0 := by
    by_contra yn
    have sq : IsSquare (2 : ZMod p) := by
      refine ⟨(x:ZMod p)/y,?_⟩
      rw [← pow_two, div_pow,h,mul_div_cancel_right₀ _ (pow_ne_zero _ yn)]
    have := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mp sq
    omega
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [yy] at h
  exact ⟨h,yy⟩

theorem even_of_norm (N : ℤ) (hn : ∃ x y : ℤ, N = x^2 - 2*y^2)
    (p : ℕ) (hp : p.Prime) (inert : p%8 = 3 ∨ p%8 = 5) :
    Even (padicValNat p N.natAbs) := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases zd : ¬p ∣ N.natAbs
  · rw [padicValNat.eq_zero_of_not_dvd zd]; exact Even.zero
  by_cases hz : N = 0
  · simp [hz]
  have dv : (p:ℤ) ∣ N := Int.natAbs_dvd_natAbs.mp (by simpa using not_not.mp zd)
  obtain ⟨x,y,rfl⟩ := hn
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := inert_divides p hp inert x y dv
  have e : ((p:ℤ)*a)^2 - 2*(p*b)^2 = (p:ℤ)^2*(a^2 - 2*b^2) := by ring
  rw [e] at hz ⊢
  have nz := Int.natAbs_ne_zero.mpr (right_ne_zero_of_mul hz)
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,
      padicValNat.mul (pow_ne_zero _ hp.ne_zero) nz,padicValNat.pow]
  exact (even_two.mul_right _).add (even_of_norm _ ⟨a,b,rfl⟩ p hp inert)
termination_by N.natAbs
decreasing_by
  subst_vars
  rw [e,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  exact lt_mul_of_one_lt_left (by omega) (one_lt_pow₀ hp.one_lt (by decide))

-- Over an odd prime field the norm-one conic has at most q+1 points.
-- When 2 splits, evaluation at a square root embeds it in the multiplicative group.
theorem conicBound (q d : ℕ) [Fact q.Prime]
    (size : (q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1)) :
    Fintype.card {w : ZMod q × ZMod q // w.1^2-2*w.2^2 = 1} ≤ 2*d := by
  have two : (2 : ZMod q) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  rcases size with ⟨_,h⟩|⟨h7,h⟩
  · let f : {w : ZMod q × ZMod q // w.1^2-2*w.2^2 = 1} → Option (ZMod q) :=
      fun w => if w.val.1 + 1 = 0 then none else some (w.val.2 / (w.val.1 + 1))
    have inj : Function.Injective f := by
      rintro ⟨⟨a,b⟩,ha⟩ ⟨⟨c,e⟩,hc⟩ eq
      change a^2 - 2*b^2 = 1 at ha
      change c^2 - 2*e^2 = 1 at hc
      simp only [f] at eq
      suffices a = c ∧ b = e by simp [this.1,this.2]
      split_ifs at eq with u v v
      · have bz : b^2 = 0 := by
          apply mul_left_cancel₀ two
          linear_combination (a-1)*u - ha
        have ez : e^2 = 0 := by
          apply mul_left_cancel₀ two
          linear_combination (c-1)*v - hc
        exact ⟨by linear_combination u-v, (sq_eq_zero_iff.mp bz).trans (sq_eq_zero_iff.mp ez).symm⟩
      · have s := (div_eq_div_iff u v).mp (Option.some.inj eq)
        have d2 : (a-1)*(c+1) = (c-1)*(a+1) := by
          apply mul_left_cancel₀ (mul_ne_zero u v)
          linear_combination (c+1)^2*ha - (a+1)^2*hc + 2*(b*(c+1)+e*(a+1))*s
        have ac : a=c := by
          apply mul_left_cancel₀ two
          linear_combination d2
        exact ⟨ac,mul_right_cancel₀ u (by rwa [← ac] at s)⟩
    simpa only [Fintype.card_option,ZMod.card,h] using Fintype.card_le_of_injective f inj
  · obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)).mpr (Or.inr h7)
    have rn : r ≠ 0 := by intro e; rw [e,zero_mul] at hr; exact two hr
    have pair (a b : ZMod q) (h : a^2 - 2*b^2 = 1) : (a+r*b)*(a-r*b) = 1 := by
      rw [hr] at h
      linear_combination h
    let f : {w : ZMod q × ZMod q // w.1^2-2*w.2^2 = 1} → (ZMod q)ˣ :=
      fun w => Units.mk0 (w.val.1 + r*w.val.2) (left_ne_zero_of_mul (by rw [pair _ _ w.property]; exact one_ne_zero))
    have inj : Function.Injective f := by
      rintro ⟨⟨a,b⟩,ha⟩ ⟨⟨c,e⟩,hc⟩ eq
      have h1 : a+r*b = c+r*e := congrArg Units.val eq
      have ha' := pair a b ha
      have hc' := pair c e hc
      rw [← h1] at hc'
      have h2 := mul_left_cancel₀ (left_ne_zero_of_mul (ha'.symm ▸ one_ne_zero)) (ha'.trans hc'.symm)
      have ac : a=c := by apply mul_left_cancel₀ two; linear_combination h1+h2
      have be : b=e := by apply mul_left_cancel₀ rn; linear_combination h1-ac
      simp [ac,be]
    simpa only [ZMod.card_units,h] using Fintype.card_le_of_injective f inj

private lemma pellPower (i : ℕ) :
    ((⟨3,2⟩:Zsqrtd 2)^i).norm = 1 := by
  induction i with
  | zero => rw [pow_zero,Zsqrtd.norm_one]
  | succ i ih => rw [pow_succ,Zsqrtd.norm_mul,ih]; decide

private lemma pellResidue (i : ℕ) :
    ((⟨3,2⟩:Zsqrtd 2)^i).re % 2 = 1 ∧
    ((⟨3,2⟩:Zsqrtd 2)^i).im % 4 = (2*(i:ℤ))%4 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]
    simp only [Int.natCast_succ]
    omega

private lemma detPell (i k : ℕ) :
    let u := (⟨3,2⟩:Zsqrtd 2)
    (u^i).re * (u^(i+k)).im - (u^i).im * (u^(i+k)).re = (u^k).im := by
  intro u
  have h : (u^i).norm = 1 := pellPower i
  rw [Zsqrtd.norm_def] at h
  rw [pow_add,Zsqrtd.re_mul,Zsqrtd.im_mul]
  linear_combination (u^k).im * h

-- Distinct powers up to sign fill the conic. The test stops at the half order.
theorem fullOrbit (q d : ℕ) [Fact q.Prime]
    (size : (q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1))
    (cycle : ∀ i : ℕ, 0 < i → i < d → ¬ (q:ℤ) ∣ ((⟨3,2⟩ : Zsqrtd 2)^i).im)
    (x y : ZMod q) (norm : x^2 - 2*y^2 = 1) :
    ∃ i : ℕ, i < d ∧
      (((⟨3,2⟩:Zsqrtd 2)^i).re : ZMod q)*y = (((⟨3,2⟩:Zsqrtd 2)^i).im : ZMod q)*x := by
  let u := (⟨3,2⟩:Zsqrtd 2)
  let A := fun i : ℕ => ((u^i).re : ZMod q)
  let B := fun i : ℕ => ((u^i).im : ZMod q)
  have h (i : ℕ) : A i ^2 - 2 * B i ^2 = 1 := by
    have e : (u^i).norm = 1 := pellPower i
    rw [Zsqrtd.norm_def] at e
    unfold A B
    rw [pow_two,pow_two,← mul_assoc]
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_one] using congrArg (fun z : ℤ => (z : ZMod q)) e
  have sep (i j : Fin d) (e : A i * B j = B i * A j) : i = j := by
    have sep' (a b : Fin d) (lt : a < b) (s : A a * B b = B a * A b) : False := by
      apply cycle (b.val-a.val) (by omega) (by omega)
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have id := detPell a.val (b.val-a.val)
      dsimp only at id
      rw [Nat.add_sub_of_le (by omega : a.val ≤ b.val)] at id
      rw [← id]
      push_cast
      exact sub_eq_zero.mpr s
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (sep' i j lt e).elim
    · exact eq
    · exact (sep' j i gt (by linear_combination -e)).elim
  let f : Fin d × Bool → {w : ZMod q × ZMod q // w.1^2-2*w.2^2 = 1} :=
    fun z => if z.2 then ⟨(A z.1, B z.1), h _⟩
      else ⟨(-A z.1,-B z.1), by simpa only [neg_sq] using h z.1⟩
  have two : (2:ZMod q) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have inj : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    have v := congrArg Subtype.val he
    have ij : i=j := by
      apply sep
      cases b <;> cases c <;> simp [f] at v <;> first | rw [← v.1,← v.2]; ring | rw [v.1,v.2]; ring
    subst j
    have no (a : ZMod q) (t : -a=a) : a=0 := by
      apply mul_left_cancel₀ two
      linear_combination -t
    cases b <;> cases c
    · rfl
    · simp only [f,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq] at v
      have e := h i
      simp [no _ v.1,no _ v.2] at e
    · have v' := v.symm
      simp only [f,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq] at v'
      have e := h i
      simp [no _ v'.1,no _ v'.2] at e
    · rfl
  have card := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm] at card
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm]
             exact le_antisymm card (conicBound q d size)⟩
  obtain ⟨⟨i,b⟩,e⟩ := bij.2 ⟨(x,y),norm⟩
  refine ⟨i,i.isLt,?_⟩
  change A i*y = B i*x
  have s := congrArg Subtype.val e
  cases b <;> simp [f] at s <;> rw [← s.1,← s.2] <;> ring


-- A full projective cycle gives both a rotation into the real axis and a
-- stabilizer whose second coefficient has exactly one factor of two.
theorem rotation (q d : ℕ) [Fact q.Prime]
    (size : (q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1))
    (cycle : ∀ i : ℕ, 0 < i → i < d → ¬ (q:ℤ) ∣ ((⟨3,2⟩ : Zsqrtd 2)^i).im)
    (x y : ℤ) (sq : IsSquare ((x^2-2*y^2:ℤ) : ZMod q))
    (nz : ((x^2-2*y^2:ℤ) : ZMod q) ≠ 0) :
    (∃ z w : ℤ, x^2-2*y^2 = z^2-2*w^2 ∧ (q:ℤ) ∣ w) ∧
    (∃ a b : ℤ, a^2-2*b^2=1 ∧ a%2=1 ∧ b%4=2 ∧ (q:ℤ) ∣ b) := by
  let u := (⟨3,2⟩:Zsqrtd 2)
  have h (i : ℕ) : (u^i).re^2-2*(u^i).im^2=1 := by
    have h' : (u^i).norm = 1 := pellPower i
    rw [Zsqrtd.norm_def] at h'
    linear_combination h'
  constructor
  · obtain ⟨r,hr⟩ := sq
    have rn : r ≠ 0 := left_ne_zero_of_mul (hr ▸ nz)
    have eq : ((x:ZMod q)/r)^2-2*((y:ZMod q)/r)^2=1 := by
      push_cast at hr
      field_simp
      linear_combination hr
    obtain ⟨i,_,e⟩ := fullOrbit q d size cycle _ _ eq
    refine ⟨(u^i).re*x-2*(u^i).im*y, (u^i).re*y-(u^i).im*x, ?_, ?_⟩
    · linear_combination -(x^2-2*y^2)*(h i)
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      field_simp at e
      exact sub_eq_zero.mpr e
  · have eq : ((u^d).re : ZMod q)^2-2*((u^d).im : ZMod q)^2=1 := by
      simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_one] using
        congrArg (fun z : ℤ => (z:ZMod q)) (h d)
    obtain ⟨i,lt,e⟩ := fullOrbit q d size cycle _ _ eq
    have dvd : (q:ℤ) ∣ (u^(d-i)).im := by
      have id := detPell i (d-i)
      dsimp only at id
      rw [Nat.add_sub_of_le (by omega : i ≤ d)] at id
      rw [← id,← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr e
    have iz : i=0 := by
      by_contra hi
      exact cycle (d-i) (by omega) (by omega) dvd
    rw [iz,Nat.sub_zero] at dvd
    obtain ⟨a,b⟩ := pellResidue d
    refine ⟨(u^d).re,(u^d).im,h d,a,?_,dvd⟩
    unfold u
    omega

private lemma parity (x y : ℤ) (h : (x^2 - 2*y^2) % 8 = 1) :
    x % 2 = 1 ∧ y % 2 = 0 := by
  have tab : ∀ a b : Fin 8, ((a.val:ℤ)^2 - 2*b.val^2) % 8 = 1 →
      (a.val:ℤ) % 2 = 1 ∧ (b.val:ℤ) % 2 = 0 := by decide
  have key : ((x%8)^2 - 2*(y%8)^2) % 8 = 1 := by
    rw [← h]
    simp only [Int.sub_emod, Int.mul_emod, pow_two, Int.emod_emod]
  have z := tab ⟨(x%8).toNat, by omega⟩ ⟨(y%8).toNat, by omega⟩
  simp only [Int.toNat_of_nonneg (by omega : 0 ≤ x%8), Int.toNat_of_nonneg (by omega : 0 ≤ y%8)] at z
  specialize z key
  omega

private lemma units (q : ℕ) (odd : q%2=1)
    (h : ∃ a b : ℤ, a^2-2*b^2=1 ∧ a%2=1 ∧ b%4=2 ∧ (q:ℤ) ∣ b) (j : ℕ) :
    ∃ a b : ℤ, a^2 - 2*(2^(j+1)*b)^2 = 1 ∧ a%2=1 ∧ b%2=1 ∧ (q:ℤ) ∣ b := by
  induction j with
  | zero =>
    obtain ⟨a,b,eq,ha,hb,dv⟩ := h
    obtain ⟨t,rfl⟩ := dv
    have e : ((q:ℤ)*t)%2 = 0 := by omega
    rw [Int.mul_emod,show (q:ℤ)%2=1 by omega,one_mul] at e
    have et : 2*((q:ℤ)*(t/2)) = q*t := by
      rw [← mul_assoc,mul_comm 2,mul_assoc,show 2*(t/2) = t by omega]
    refine ⟨a,q*(t/2),by rw [pow_one,et]; exact eq,ha,?_,dvd_mul_right _ _⟩
    omega
  | succ j ih =>
    obtain ⟨a,b,eq,ha,hb,dv⟩ := ih
    refine ⟨a^2 + 2*(2^(j+1)*b)^2, a*b, ?_, ?_, ?_, dvd_mul_of_dvd_right dv a⟩
    · rw [pow_succ (2:ℤ) (j+1)]
      linear_combination (a^2 - 2*(2^(j+1)*b)^2 + 1)*eq
    · omega
    · rw [Int.mul_emod,ha,hb]; decide

private theorem liftNorm (N : ℤ) (res : N%8 = 1) (q : ℕ) (odd : q%2=1)
    (norm : ∃ x y : ℤ, N = x^2 - 2*y^2 ∧ (q:ℤ) ∣ y)
    (unit : ∃ a b : ℤ, a^2-2*b^2=1 ∧ a%2=1 ∧ b%4=2 ∧ (q:ℤ) ∣ b)
    (j : ℕ) : ∃ x t : ℤ, N = x^2 - 2*(2^(j+1)*q*t)^2 := by
  induction j with
  | zero =>
    obtain ⟨x,y,h,⟨t,rfl⟩⟩ := norm
    obtain ⟨_,hy⟩ := parity x _ (by rw [← h]; exact res)
    rw [Int.mul_emod,show (q:ℤ)%2=1 by omega,one_mul] at hy
    have et : 2^(0+1)*(q:ℤ)*(t/2) = q*t := by
      rw [pow_one,mul_comm 2,mul_assoc,show 2*(t/2) = t by omega]
    exact ⟨x,t/2,by rw [et]; exact h⟩
  | succ j ih =>
    obtain ⟨x,t,h⟩ := ih
    rw [pow_succ (2:ℤ) (j+1)]
    by_cases even : t%2=0
    · exact ⟨x,t/2,by rw [mul_right_comm _ 2,mul_assoc,show 2*(t/2) = t by omega]; exact h⟩
    obtain ⟨a,_,u,ha,hb,⟨b,rfl⟩⟩ := units q odd unit j
    rw [Int.mul_emod,show (q:ℤ)%2=1 by omega,one_mul] at hb
    obtain ⟨hx,_⟩ := parity x _ (by rw [← h]; exact res)
    have e : (x*b+a*t)%2 = 0 := by
      rw [Int.add_emod,Int.mul_emod,Int.mul_emod a t,ha,show b%2=1 by omega,hx,show t%2=1 by omega]; decide
    refine ⟨x*a + 2*(2^(j+1)*q*t)*(2^(j+1)*q*b), (x*b+a*t)/2, ?_⟩
    rw [mul_right_comm _ 2,mul_assoc (2^(j+1)*(q:ℤ)) 2,show 2*((x*b+a*t)/2) = x*b+a*t by omega]
    linear_combination h - (x^2 - 2*(2^(j+1)*q*t)^2)*u

theorem rotatedNorm (q j : ℕ) (N : ℤ) (res : N%8=1)
    (sieve : ∀ p ∈ N.natAbs.primeFactors, p%8 = 3 ∨ p%8 = 5 → Even (padicValNat p N.natAbs))
    (rot : q = 1 ∨ q.Prime ∧ IsSquare (N:ZMod q) ∧ (N:ZMod q) ≠ 0 ∧
      ∃ d : ℕ, ((q%8 = 5 ∧ 2*d = q+1) ∨ (q%8 = 7 ∧ 2*d = q-1)) ∧
      ∀ i : ℕ, 0 < i → i < d → ¬ (q:ℤ) ∣ ((⟨3,2⟩ : Zsqrtd 2)^i).im) :
    ∃ x t : ℤ, N = x^2 - 2*(2^(j+1)*q*t)^2 := by
  obtain ⟨x,y,h⟩ := norm_of_even sieve
  rcases rot with rfl|⟨pr,sq,nz,d,size,cycle⟩
  · exact liftNorm N res 1 (by decide) ⟨x,y,h,by simp⟩ ⟨3,2,by decide⟩ j
  · let _ : Fact q.Prime := ⟨pr⟩
    rw [h] at sq nz
    obtain ⟨⟨z,w,e,dv⟩,unit⟩ := rotation q d size cycle x y sq nz
    exact liftNorm N res q (by omega) ⟨z,w,h.trans e,dv⟩ unit j

-- Criterion for a prescribed pair of sums s and -2s(q*2^j)^2.
-- The equation defining N will force its residue modulo eight.
theorem searchCriterion (s m N : ℤ) (j q : ℕ) (hs : s%2=1) (hm : m%2=1)
    (eq : 4*m + s^2*(8*((q:ℤ)*2^j)^6-1) = 27*N)
    (rot : q = 1 ∨ q.Prime ∧ IsSquare (N:ZMod q) ∧ (N:ZMod q) ≠ 0 ∧
      ∃ d : ℕ, ((q%8 = 5 ∧ 2*d = q+1) ∨ (q%8 = 7 ∧ 2*d = q-1)) ∧
      ∀ i : ℕ, 0 < i → i < d → ¬ (q:ℤ) ∣ ((⟨3,2⟩ : Zsqrtd 2)^i).im) :
    (∃ x t : ℤ, x%2 = 1 ∧
      4*(s*m)-s^3-27*s*x^2 = 8*(-s*(q*2^j:ℤ)^2)*((-s*(q*2^j:ℤ)^2)^2+27*t^2)) ↔
    ∀ p ∈ N.natAbs.primeFactors, p%8 = 3 ∨ p%8 = 5 → Even (padicValNat p N.natAbs) := by
  constructor
  · rintro ⟨x,t,_,e⟩ p hp hin
    apply even_of_norm N _ p (Nat.prime_of_mem_primeFactors hp) hin
    refine ⟨x,2^(j+1)*q*t,?_⟩
    rw [pow_succ (2:ℤ) j]
    apply mul_left_cancel₀ (show (27:ℤ)*s ≠ 0 by exact mul_ne_zero (by decide) (by omega))
    linear_combination e - s*eq
  · intro hf
    have s2 : s^2 % 8 = 1 := by
      have h : s^2 % 8 = (s%8)^2 % 8 := by simp only [pow_two,Int.mul_emod,Int.emod_emod]
      rw [h]
      rcases show s%8=1 ∨ s%8=3 ∨ s%8=5 ∨ s%8=7 by omega with h|h|h|h <;> rw [h] <;> decide
    have res : N%8 = 1 := by
      rw [mul_sub,mul_one,← mul_assoc (s^2), mul_comm _ 8,mul_assoc 8] at eq
      omega
    obtain ⟨x,t,h⟩ := rotatedNorm q j N res hf rot
    obtain ⟨hx,_⟩ := parity x _ (by rw [← h]; exact res)
    refine ⟨x,t,hx,?_⟩
    rw [pow_succ (2:ℤ) j] at h
    linear_combination s*eq + 27*s*h

theorem fromFactors (n : ℕ) (s m N : ℤ) (j q : ℕ)
    (prod : (n:ℤ) = s*m) (odd : n%2=1) (r3 : s%3 = 1)
    (eq : 4*m + s^2*(8*((q:ℤ)*2^j)^6-1) = 27*N)
    (rot : q = 1 ∨ q.Prime ∧ IsSquare (N:ZMod q) ∧ (N:ZMod q) ≠ 0 ∧
      ∃ d : ℕ, ((q%8 = 5 ∧ 2*d = q+1) ∨ (q%8 = 7 ∧ 2*d = q-1)) ∧
      ∀ i : ℕ, 0 < i → i < d → ¬ (q:ℤ) ∣ ((⟨3,2⟩ : Zsqrtd 2)^i).im)
    (sieve : ∀ p ∈ N.natAbs.primeFactors, p%8 = 3 ∨ p%8 = 5 → Even (padicValNat p N.natAbs)) :
    ∃ sum spread center : ℤ, sum % 3 = 1 ∧ sum % 2 = 1 ∧ spread % 2 = 1 ∧ center % 3 = 2 ∧
      let total := 4*(n : ℤ) - sum^3 - 27*sum*spread^2
      8*center ∣ total ∧ 27 ∣ total / (8*center) - center^2 ∧
        IsSquare ((total / (8*center) - center^2) / 27) := by
  have par : (s*m)%2=1 := by omega
  rw [Int.mul_emod] at par
  have hs : s%2=1 := by by_contra! ne; rw [show s%2=0 by omega] at par; norm_num at par
  have hm : m%2=1 := by rw [hs,one_mul] at par; omega
  obtain ⟨x,t,hx,e⟩ := (searchCriterion s m N j q hs hm eq rot).mpr sieve
  have q3 : (q:ℤ)%3 ≠ 0 := by
    rcases rot with rfl|⟨hp,_,_,d,size,_⟩
    · decide
    · intro h
      have dv : 3 ∣ q := by omega
      rcases (Nat.dvd_prime hp).mp dv with h|h <;> omega
  have hc : (-s*(q*2^j:ℤ)^2)%3 = 2 := by
    have r : (2:ℤ)^j%3 ≠ 0 := by
      clear * - j
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ,Int.mul_emod]; norm_num; omega
    have z : (q*2^j:ℤ)%3 ≠ 0 := by
      rw [Int.mul_emod]
      rcases show (q:ℤ)%3=1 ∨ (q:ℤ)%3=2 by omega with h|h <;> rw [h] <;> omega
    have sq : (q*2^j:ℤ)^2%3 = 1 := by
      rw [pow_two,Int.mul_emod]
      rcases show (q*2^j:ℤ)%3=1 ∨ (q*2^j:ℤ)%3=2 by omega with h|h <;> rw [h] <;> decide
    rw [Int.mul_emod,sq]; omega
  refine ⟨s,x,-s*(q*2^j:ℤ)^2,r3,hs,hx,hc,?_⟩
  dsimp only
  have hn : 8*(-s*(q*2^j:ℤ)^2) ≠ 0 := mul_ne_zero (by decide) (by omega)
  rw [prod,e,Int.mul_ediv_cancel_left _ hn, add_sub_cancel_left,
      Int.mul_ediv_cancel_left _ (by decide : (27:ℤ) ≠ 0)]
  exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,t,pow_two t⟩

-- Only 19 can be an inert fixed divisor at successive admissible exponents.
private lemma only19 (s m N : ℤ) (j p : ℕ) (pr : p.Prime)
    (bad : p%8=3 ∨ p%8=5) (edge : s=1 ∨ m= -1)
    (e : 4*m+s^2*(8*64^j-1) = 27*N)
    (a : (p:ℤ) ∣ N) (b : (p:ℤ) ∣ N + s^2 * 8 * 64^j * 9709) : p = 19 := by
  have pi := Nat.prime_iff_prime_int.mp pr
  have np (r : ℕ) (hr : r.Prime) (hne : p ≠ r) : ¬(p:ℤ) ∣ r := by
    rw [Int.ofNat_dvd,Nat.dvd_prime hr]
    have := pr.one_lt
    omega
  have nt : ¬ (p:ℤ) ∣ 2 := np 2 (by decide) (by omega)
  have ns : ¬(p:ℤ) ∣ s := by
    intro h
    rcases edge with rfl|rfl
    · exact pi.not_isUnit (isUnit_of_dvd_one h)
    · have hm : (p:ℤ) ∣ (2:ℤ)^2 := by
        have g := dvd_sub (dvd_mul_of_dvd_left (dvd_pow h (by decide : 2 ≠ 0)) (8*(64:ℤ)^j-1))
          (dvd_mul_of_dvd_right a 27)
        rw [show (2:ℤ)^2 = s^2*(8*64^j-1) - 27*N by linear_combination -e]
        exact g
      exact nt (pi.dvd_of_dvd_pow hm)
  have t := dvd_sub b a
  rw [add_sub_cancel_left,show (9709:ℤ) = 7*19*73 by decide,show (8:ℤ)=2^3 by decide,
    show (64:ℤ)=2^6 by decide] at t
  simp only [pi.dvd_mul] at t
  rcases t with (((u|u)|u)|((u|u)|u))
  · exact (ns (pi.dvd_of_dvd_pow u)).elim
  · exact (nt (pi.dvd_of_dvd_pow u)).elim
  · exact (nt (pi.dvd_of_dvd_pow (pi.dvd_of_dvd_pow u))).elim
  · exact (np 7 (by decide) (by omega) u).elim
  · exact by_contra fun h => np 19 (by decide) h u
  · exact (np 73 (by decide) (by omega) u).elim

-- Pick one of the two edge divisors. For the first term 19-divisibility
-- forces an explicit residue of n modulo 19, incompatible with the other edge.
theorem edgePair (n : ℤ) (h : n%18 = 5) :
    ∃ s m N : ℤ, ∃ j : ℕ, n=s*m ∧ s%3=1 ∧ (s=1 ∨ m= -1) ∧ j<3 ∧
      4*m+s^2*(8*64^j-1) = 27*N ∧
      4*m+s^2*(8*64^(j+3)-1) = 27*(N + s^2 * 8 * 64^j * 9709) ∧
      ∀ p : ℕ, p.Prime → (p%8=3 ∨ p%8=5) →
        ¬((p:ℤ) ∣ N ∧ (p:ℤ) ∣ N + s^2 * 8 * 64^j * 9709) := by
  suffices ∃ s m : ℤ, ∃ j : ℕ, n=s*m ∧ s%3=1 ∧ (s=1 ∨ m= -1) ∧ j<3 ∧
      27 ∣ 4*m+s^2*(8*64^j-1) ∧ ¬19 ∣ 4*m+s^2*(8*64^j-1) by
    obtain ⟨s,m,j,a,b,c,d,⟨N,e⟩,f⟩ := this
    refine ⟨s,m,N,j,a,b,c,d,e,?_,?_⟩
    · rw [pow_add]; linear_combination e
    · rintro p pp inert ⟨u,v⟩
      have hp := only19 s m N j p pp inert c e u v
      subst p
      rw [e] at f
      exact f (dvd_mul_of_dvd_right u 27)
  have sq (k r : ℤ) (e : n%k=r) : n^2 % k = (r*r)%k := by
    rw [pow_two,Int.mul_emod n n,e]
  rcases show n%54=5 ∨ n%54=23 ∨ n%54=41 by omega with r|r|r
  · by_cases b : n%19=3
    · refine ⟨-n,-1,1,by ring,by omega,Or.inr rfl,by decide,?_⟩
      rw [neg_sq]
      have a := sq 27 5 (by omega)
      have c := sq 19 3 b
      norm_num at a c ⊢
      omega
    · exact ⟨1,n,0,by ring,by decide,Or.inl rfl,by decide,by norm_num; omega⟩
  · by_cases b : n%19=2
    · refine ⟨-n,-1,0,by ring,by omega,Or.inr rfl,by decide,?_⟩
      rw [neg_sq]
      have a := sq 27 23 (by omega)
      have c := sq 19 2 b
      norm_num at a c ⊢
      omega
    · exact ⟨1,n,2,by ring,by decide,Or.inl rfl,by decide,by norm_num; omega⟩
  · by_cases b : n%19=10
    · refine ⟨-n,-1,2,by ring,by omega,Or.inr rfl,by decide,?_⟩
      rw [neg_sq]
      have a := sq 27 14 (by omega)
      have c := sq 19 10 b
      norm_num at a c ⊢
      omega
    · exact ⟨1,n,1,by ring,by decide,Or.inl rfl,by decide,by norm_num; omega⟩

private theorem paired (n : ℕ) (a b c d : ℤ)
    (e : (n:ℤ)=a^3+b^3+c^3+d^3)
    (ha : a%3=2) (hb : b%3=2) (hc : c%3=2) (hd : d%3=2)
    (ab : (a+b)%2=1) (cd : (c+d)%2=0) :
    ∃ sum spread center : ℤ, sum % 3 = 1 ∧ sum % 2 = 1 ∧ spread % 2 = 1 ∧ center % 3 = 2 ∧
      let total := 4*(n : ℤ) - sum^3 - 27*sum*spread^2
      8*center ∣ total ∧ 27 ∣ total / (8*center) - center^2 ∧
        IsSquare ((total / (8*center) - center^2) / 27) := by
  let x := (a-b)/3
  let y := (c-d)/6
  let z := (c+d)/2
  have ax : 3*x=a-b := by unfold x; omega
  have de : 6*y=c-d := by unfold y; omega
  have ze : 2*z=c+d := by unfold z; omega
  have eq : 4*(n:ℤ)-(a+b)^3-27*(a+b)*x^2=8*z*(z^2+27*y^2) := by
    rw [e, show (27:ℤ)*(a+b)*x^2=3*(a+b)*(3*x)^2 by ring,ax,
      show 8*z*(z^2+27*y^2)=(2*z)^3+3*(2*z)*(6*y)^2 by ring, ze,de]
    ring
  refine ⟨a+b,x,z,by omega,ab,by omega,by omega,?_⟩
  dsimp only
  have hn : 8*z ≠ 0 := by omega
  rw [eq, Int.mul_ediv_cancel_left _ hn, add_sub_cancel_left,
      Int.mul_ediv_cancel_left _ (by decide : (27:ℤ) ≠ 0)]
  exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,y,pow_two y⟩

theorem fromCubes (n : ℕ) (res : n%9=5) (odd : n%2=1)
    (repr : ∃ a b c d : ℤ, (n:ℤ) = a^3+b^3+c^3+d^3) :
    ∃ sum spread center : ℤ, sum % 3 = 1 ∧ sum % 2 = 1 ∧ spread % 2 = 1 ∧ center % 3 = 2 ∧
      let total := 4*(n : ℤ) - sum^3 - 27*sum*spread^2
      8*center ∣ total ∧ 27 ∣ total / (8*center) - center^2 ∧
        IsSquare ((total / (8*center) - center^2) / 27) := by
  obtain ⟨a,b,c,d,e⟩ := repr
  have residue (x : ℤ) : (x^3+1)%9 ≤ 2 ∧ ((x^3+1)%9 = 0 → x%3 = 2) := by
    clear * - x
    have h : x^3%9 = (x%9)^3%9 := by simp only [pow_succ, pow_zero, Int.mul_emod, Int.emod_emod]
    rw [Int.add_emod,h]
    rcases show x%9=0 ∨ x%9=1 ∨ x%9=2 ∨ x%9=3 ∨ x%9=4 ∨ x%9=5 ∨ x%9=6 ∨ x%9=7 ∨ x%9=8
        by omega with u|u|u|u|u|u|u|u|u <;> rw [u] <;> norm_num <;> omega
  have r : a%3=2 ∧ b%3=2 ∧ c%3=2 ∧ d%3=2 := by
    clear odd
    obtain ⟨la,fa⟩ := residue a
    obtain ⟨lb,fb⟩ := residue b
    obtain ⟨lc,fc⟩ := residue c
    obtain ⟨ld,fd⟩ := residue d
    have h : (a^3+1)%9+(b^3+1)%9+(c^3+1)%9+(d^3+1)%9=0 := by omega
    exact ⟨fa (by omega),fb (by omega),fc (by omega),fd (by omega)⟩
  obtain ⟨ha,hb,hc,hd⟩ := r
  have par : (a+b+c+d)%2=1 := by
    clear res ha hb hc hd
    have cube (x : ℤ) : x^3%2=x%2 := by
      have g : x^3%2 = (x%2)^3%2 := by simp only [pow_succ, pow_zero, Int.mul_emod, Int.emod_emod]
      rw [g]
      rcases show x%2=0 ∨ x%2=1 by omega with u|u <;> rw [u] <;> decide
    have pa := cube a
    have pb := cube b
    have pc := cube c
    have pd := cube d
    omega
  clear odd res
  by_cases ab : (a+b)%2=1
  · exact paired n a b c d e ha hb hc hd ab (by omega)
  by_cases ac : (a+c)%2=1
  · exact paired n a c b d (by rw [e]; ring) ha hc hb hd ac (by omega)
  exact paired n a d b c (by rw [e]; ring) ha hd hb hc (by omega) (by omega)

-- Prime inputs have just the two edge divisors. Test the two explicit
-- sequences without having to enumerate divisors.
def H1 : Prop :=
  ∀ n : ℕ, 10000000 < n → n%9 = 5 → n%2 = 1 → n.Prime →
    (¬ ∃ a b k : ℕ, n = (3*a+2)^3 + (3*b+2)^3 + 27*k*(k+1) + 7) →
    (¬ ∃ center norm : ℕ, center%3 = 1 ∧ center%2 = 1 ∧
      4*n = 65*center^3 + 27*center*norm ∧ norm%8 = 1 ∧
      ∀ prime ∈ norm.primeFactors, prime%4 = 3 → Even (padicValNat prime norm)) →
    (∀ (j q : ℕ) (N : ℤ),
      (4*(n:ℤ) + (8*((q:ℤ)*2^j)^6-1) = 27*N ∨
        -4 + (n:ℤ)^2*(8*((q:ℤ)*2^j)^6-1) = 27*N) →
      (q = 1 ∨ q.Prime ∧ IsSquare (N:ZMod q) ∧ (N:ZMod q) ≠ 0 ∧
        ∃ d : ℕ, ((q%8 = 5 ∧ 2*d = q+1) ∨ (q%8 = 7 ∧ 2*d = q-1)) ∧
        ∀ i : ℕ, 0 < i → i < d → ¬ (q:ℤ) ∣ ((⟨3,2⟩ : Zsqrtd 2)^i).im) →
      ∃ p ∈ N.natAbs.primeFactors, (p%8=3 ∨ p%8=5) ∧ Odd (padicValNat p N.natAbs)) →
    ∃ a b c d : ℤ, (n:ℤ) = a^3+b^3+c^3+d^3

-- For composite inputs each factorization gives a separate family of candidates.
def H2 : Prop :=
  ∀ n : ℕ, 10000000 < n → n%9 = 5 → n%2 = 1 → ¬n.Prime →
    (¬ ∃ a b k : ℕ, n = (3*a+2)^3 + (3*b+2)^3 + 27*k*(k+1) + 7) →
    (¬ ∃ center norm : ℕ, center%3 = 1 ∧ center%2 = 1 ∧
      4*n = 65*center^3 + 27*center*norm ∧ norm%8 = 1 ∧
      ∀ prime ∈ norm.primeFactors, prime%4 = 3 → Even (padicValNat prime norm)) →
    (∀ (s m N : ℤ) (j q : ℕ), (n:ℤ) = s*m → s%3 = 1 →
      4*m + s^2*(8*((q:ℤ)*2^j)^6-1) = 27*N →
      (q = 1 ∨ q.Prime ∧ IsSquare (N:ZMod q) ∧ (N:ZMod q) ≠ 0 ∧
        ∃ d : ℕ, ((q%8 = 5 ∧ 2*d = q+1) ∨ (q%8 = 7 ∧ 2*d = q-1)) ∧
        ∀ i : ℕ, 0 < i → i < d → ¬ (q:ℤ) ∣ ((⟨3,2⟩ : Zsqrtd 2)^i).im) →
      ∃ p ∈ N.natAbs.primeFactors, (p%8=3 ∨ p%8=5) ∧ Odd (padicValNat p N.natAbs)) →
    ∃ a b c d : ℤ, (n:ℤ) = a^3+b^3+c^3+d^3

theorem main : H1 → H2 → OMA.R_mse_2751881_R2_H2_R2.H1 := by
  intro primeCase compositeCase n large res odd gap twoSq
  by_contra fail
  have blocked (s m N : ℤ) (j q : ℕ) (prod : (n:ℤ) = s*m) (r3 : s%3 = 1)
      (eq : 4*m + s^2*(8*((q:ℤ)*2^j)^6-1) = 27*N)
      (rot : q = 1 ∨ q.Prime ∧ IsSquare (N:ZMod q) ∧ (N:ZMod q) ≠ 0 ∧
        ∃ d : ℕ, ((q%8 = 5 ∧ 2*d = q+1) ∨ (q%8 = 7 ∧ 2*d = q-1)) ∧
        ∀ i : ℕ, 0 < i → i < d → ¬ (q:ℤ) ∣ ((⟨3,2⟩ : Zsqrtd 2)^i).im) :
      ∃ p ∈ N.natAbs.primeFactors, (p%8=3 ∨ p%8=5) ∧ Odd (padicValNat p N.natAbs) := by
    by_contra h
    apply fail
    apply fromFactors n s m N j q prod odd r3 eq rot
    intro p hp bad
    by_contra hne
    exact h ⟨p,hp,bad,Nat.not_even_iff_odd.mp hne⟩
  apply fail
  apply fromCubes n res odd
  by_cases pr : n.Prime
  · apply primeCase n large res odd pr gap twoSq
    intro j q N eq rot
    rcases eq with left|right
    · exact blocked 1 n N j q (by ring) (by decide) (by simpa using left) rot
    · exact blocked (-(n:ℤ)) (-1) N j q (by ring) (by omega) (by simpa using right) rot
  · exact compositeCase n large res odd pr gap twoSq blocked

end OMA.R_mse_2751881_R2_H2_R2_H1_R2
