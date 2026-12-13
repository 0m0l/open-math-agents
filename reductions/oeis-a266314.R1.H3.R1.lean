import OMAReductions.R_oeis_a266314_R1

/-!
Two special cases of Bunyakovsky suffice. We prove irreducibility,
absence of fixed prime divisors and the mod 4 condition in both cases.
For powers, splitting off a square leaves a cyclotomic factor after
quadratic substitution. Its prime value has odd valuation in the full
product even if it also divides the square.
The non-power progression uses note #798667 by @thejaytang.
-/

namespace OMA.R_oeis_a266314_R1_H3_R1
open Finset

lemma oddPower {x : ℤ} {p : ℕ} (hx : Odd x) (hp : Odd p) :
    x^p ≡ x [ZMOD 8] := by
  obtain ⟨k,rfl⟩ := hp
  have sq : x^2 ≡ 1 [ZMOD 8] := by
    obtain ⟨a,rfl⟩ := hx
    have test : ∀ a : ZMod 8, (2*a+1)^2 = 1 := by decide
    apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
    simpa using test (a : ZMod 8)
  rw [pow_succ,pow_mul]
  simpa using (sq.pow k).mul_right x

private lemma splitBase (a : ℤ) (ha : a ≠ 0) :
    ∃ (k : ℕ) (b : ℤ), Odd b ∧ a = 2^k*b := by
  obtain ⟨k,c,hc,e⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr ha)
  have odd : Odd (c:ℤ) := by exact_mod_cast hc
  have eq : |a| = (2:ℤ)^k*c := by
    simpa using congrArg (fun t : ℕ => (t:ℤ)) e
  rcases le_total 0 a with pos|neg
  · exact ⟨k,c,odd,by simpa [abs_of_nonneg pos] using eq⟩
  · rw [abs_of_nonpos neg] at eq
    exact ⟨k,-(c:ℤ),odd.neg,by rw [mul_neg,← eq,neg_neg]⟩

theorem identity {p : ℕ} (hp : Odd p) (b t : ℤ) :
    b^p + (2*t^2-b)^p = 2*t^2 * (∑ i ∈ Finset.range p, (2*(t:ℤ)^2-b)^i * (-b)^(p-1-i)) := by
  have e := geom_sum₂_mul (2*t^2-b) (-b) p
  rw [hp.neg_pow, show 2*t^2-b - -b = 2*t^2 by ring] at e
  change (∑ i ∈ Finset.range p, (2*(t:ℤ)^2-b)^i * (-b)^(p-1-i)) * _ = _ at e
  linarith

theorem oneModFour {p : ℕ} {b t : ℤ} (hp : Odd p) (hb : Odd b) (ht : Odd t) :
    (∑ i ∈ Finset.range p, (2*(t:ℤ)^2-b)^i * (-b)^(p-1-i)) ≡ 1 [ZMOD 4] := by
  have h := (oddPower hb hp).add (oddPower ((even_two.mul_right (t^2)).sub_odd hb) hp)
  rw [identity hp,add_sub_cancel] at h
  have sq : 2*t^2 ≡ 2 [ZMOD 8] := by
    obtain ⟨k,rfl⟩ := ht
    rw [Int.modEq_iff_dvd]
    exact ⟨-k*(k+1),by ring⟩
  obtain ⟨k,hk⟩ := ((sq.mul_right _).symm.trans (h.trans sq)).dvd
  exact Int.modEq_iff_dvd.mpr ⟨k,by linarith⟩

/-- No prime divides all values on the odd progression. -/
theorem admissible {p : ℕ} {b : ℤ} (pr : p.Prime) (hp : Odd p) (hb : Odd b)
    (q : ℕ) (hq : q.Prime) : ∃ u : ℕ, ¬ (q:ℤ) ∣ (∑ i ∈ Finset.range p, (2*((2*u+1):ℤ)^2-b)^i * (-b)^(p-1-i)) := by
  by_cases two : q = 2
  · subst q
    refine ⟨0,?_⟩
    have := (oneModFour hp hb (by decide : Odd (1:ℤ))).dvd
    norm_num at this ⊢
    omega
  have prime : Prime (q:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have nd : ¬ (q:ℤ) ∣ 2 := by
    intro h
    have : q ∣ 2 := by exact_mod_cast h
    exact two ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  by_cases d : (q:ℤ) ∣ (∑ i ∈ Finset.range p, (2*(1:ℤ)^2-b)^i * (-b)^(p-1-i))
  · have de : (q:ℤ) ∣ b^p + (2-b)^p := by
      simpa only [one_pow,mul_one] using
        (show (q:ℤ) ∣ b^p + (2*1^2-b)^p by rw [identity hp]; exact dvd_mul_of_dvd_right d _)
    have db : ¬ (q:ℤ) ∣ b := by
      intro dv
      have dx := prime.dvd_of_dvd_pow ((dvd_add_right (dvd_pow dv pr.pos.ne')).mp de)
      exact nd (by simpa using dvd_add dx dv)
    have dp : ¬ (q:ℤ) ∣ (p:ℤ) := by
      intro dv
      have eq := (Nat.prime_dvd_prime_iff_eq hq pr).mp (Int.natCast_dvd_natCast.mp dv)
      subst q
      let _ : Fact p.Prime := ⟨pr⟩
      have zz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr de
      push_cast at zz
      rw [ZMod.pow_card,ZMod.pow_card,add_sub_cancel] at zz
      exact nd ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using zz))
    obtain ⟨u,eu⟩ := hq.odd_of_ne_two two
    refine ⟨u,?_⟩
    have eq : 2*(u:ℤ)+1 = q := by exact_mod_cast eu.symm
    rw [eq]
    have h : 2*(q:ℤ)^2-b ≡ -b [ZMOD q] :=
      Int.modEq_iff_dvd.mpr ⟨-2*q,by ring⟩
    have ec : (∑ i ∈ Finset.range p, (2*(q:ℤ)^2-b)^i * (-b)^(p-1-i)) ≡ ∑ _ ∈ range p, (-b)^(p-1) [ZMOD q] := by
      apply Int.ModEq.sum
      intro i hi
      have := mem_range.mp hi
      simpa only [← pow_add,show i+(p-1-i) = p-1 by omega] using
        (h.pow i).mul_right ((-b)^(p-1-i))
    rw [sum_const,card_range,nsmul_eq_mul] at ec
    intro bad
    exact db (by simpa using prime.dvd_of_dvd_pow ((prime.dvd_mul.mp (ec.dvd_iff.mp bad)).resolve_left dp))
  · exact ⟨0,by simpa using d⟩

open Polynomial IntermediateField

private lemma affine {f : ℚ[X]} (hf : Irreducible f) (c : ℚ) (hc : c ≠ 0) :
    Irreducible (f.comp (1 + C c * X)) := by
  let L : ℚ[X] := 1 + C c * X
  let R : ℚ[X] := C c⁻¹ * (X-1)
  have e : L.comp R = X := by
    simp only [L,R,add_comp,one_comp,mul_comp,C_comp,X_comp]
    rw [← mul_assoc,← C.map_mul,mul_inv_cancel₀ hc,C_1]
    ring
  have d : R.comp L = X := by
    simp only [L,R,mul_comp,C_comp,sub_comp,X_comp,one_comp,add_sub_cancel_left]
    rw [← mul_assoc,← C.map_mul,inv_mul_cancel₀ hc,C_1,one_mul]
  exact (MulEquiv.irreducible_iff (algEquivOfCompEqX L R e d)).mpr hf

private lemma nonsquare {p : ℕ} (hp : p.Prime) (x : ℚ) : x^2 ≠ p := by
  intro e
  have h := congrArg Rat.num e
  rw [Rat.num_pow,Rat.num_natCast] at h
  have pr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  exact pr.not_isSquare ⟨x.num,by rw [← h,pow_two]⟩

private lemma quadratic {K : Type} [Field K] {f : K[X]} (hf : Irreducible f) (hm : f.Monic)
    (even : Even f.natDegree) (ns : ∀ t : K, t^2 ≠ f.coeff 0) :
    Irreducible (f.comp (X^2)) := by
  apply Polynomial.irreducible_comp hm (monic_X_pow 2) hf
  intro E _ _ x hx
  rw [Polynomial.map_pow,map_X]
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro t ht
  have hi : IsIntegral K x := by
    apply of_not_not
    intro hn
    exact hf.ne_zero (hx.symm.trans (minpoly.eq_zero hn))
  let pb := IntermediateField.adjoin.powerBasis hi
  have hmin : minpoly K pb.gen = f := by
    rw [show pb.gen = AdjoinSimple.gen K x from adjoin.powerBasis_gen hi,minpoly_gen,hx]
  have hnorm := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  rw [← pb.natDegree_minpoly,hmin,even.neg_one_pow,one_mul] at hnorm
  apply ns (Algebra.norm K t)
  rw [← map_pow, ht, ← hnorm]
  rfl

theorem cyclotomicQuadratic {p : ℕ} (hp : p.Prime) (odd : Odd p)
    (c : ℚ) (hc : c ≠ 0) :
    Irreducible (((cyclotomic p ℚ).comp (1+C c*X)).comp (X^2)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let L : ℚ[X] := 1 + C c*X
  let f := (cyclotomic p ℚ).comp L
  have hf : Irreducible f := affine (cyclotomic.irreducible_rat hp.pos) c hc
  have dl : L.natDegree = 1 := by
    dsimp [L]
    rw [natDegree_add_eq_right_of_natDegree_lt] <;> simp [natDegree_C_mul hc]
  have lc : L.leadingCoeff = c := by
    dsimp [L]
    rw [leadingCoeff_add_of_degree_lt,leadingCoeff_C_mul_X]
    simp [degree_C_mul_X hc]
  have df : f.natDegree = p-1 := by
    simp [f,natDegree_comp,dl,natDegree_cyclotomic,Nat.totient_prime hp]
  have lf : f.leadingCoeff = c^(p-1) := by
    dsimp [f]
    rw [leadingCoeff_comp (by omega : L.natDegree ≠ 0),lc,
      (cyclotomic.monic p ℚ).leadingCoeff,natDegree_cyclotomic,Nat.totient_prime hp,one_mul]
  have zf : f.coeff 0 = p := by
    simp [coeff_zero_eq_eval_zero,f,L,cyclotomic_prime,eval_finsetSum]
  have unit : IsUnit (C f.leadingCoeff⁻¹) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero))).map C
  have even : Even (p-1) := by obtain ⟨k,e⟩ := odd; exact ⟨k,by omega⟩
  have h := quadratic ((irreducible_mul_isUnit unit).mpr hf)
    (monic_mul_leadingCoeff_inv hf.ne_zero)
    (by simpa [df,natDegree_mul_C,leadingCoeff_ne_zero.mpr hf.ne_zero] using even)
    (by
      intro t e
      rw [coeff_mul_C,zf,lf] at e
      obtain ⟨k,hk⟩ := even
      apply nonsquare hp (t*c^k)
      rw [mul_pow,e,← pow_mul,show k*2 = p-1 by omega,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hc),mul_one])
  rw [mul_comp,C_comp] at h
  exact (irreducible_mul_isUnit unit).mp h

theorem polynomialWitness {p : ℕ} (hp : p.Prime) (odd : Odd p) (b : ℤ) (hb : b ≠ 0) :
    ∃ f : ℚ[X], Irreducible f ∧ ∀ u : ℕ,
      f.eval (u:ℚ) = (((∑ i ∈ Finset.range p, (2*((2*u+1):ℤ)^2-b)^i * (-b)^(p-1-i)) : ℤ) : ℚ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let c : ℚ := -2 / b
  have nb : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have hc : c ≠ 0 := div_ne_zero (by norm_num) nb
  have ir := affine (cyclotomicQuadratic hp odd c hc) 2 (by norm_num)
  have unit : IsUnit (C ((-(b:ℚ))^(p-1))) :=
    (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr nb))).map C
  refine ⟨_,(irreducible_mul_isUnit unit).mpr ir,?_⟩
  intro u
  rw [eval_mul,eval_C,eval_comp,eval_comp,eval_comp,cyclotomic_prime,eval_finsetSum,Finset.sum_mul]
  simp only [eval_add,eval_one,eval_pow,eval_mul,eval_C,eval_X]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have le : i ≤ p-1 := by have := Finset.mem_range.mp hi; omega
  have e : (1+c*(1+2*(u:ℚ))^2)*(-b) = 2*(2*(u:ℚ)+1)^2-b := by
    dsimp [c]
    field_simp
    ring
  rw [← e,mul_pow, mul_assoc,← pow_add,Nat.add_sub_of_le le]

private lemma certify (r k t : ℕ) (pr : r.Prime) (ht : 0 < t)
    (one : (r:ℤ) ≡ 1 [ZMOD 4]) :
    ¬ IsSquare (2^k*t^2*r) ∧ ∀ q ∈ (2^k*t^2*r).primeFactors,
      q % 4 = 3 → Even (padicValNat q (2^k*t^2*r)) := by
  have rem : r % 4 = 1 := by have := one.dvd; omega
  have hr := pr.pos
  have val (q : ℕ) (hq : q.Prime) (ne : q ≠ 2) :
      padicValNat q (2^k*t^2*r) = 2*padicValNat q t + padicValNat q r := by
    let _ : Fact q.Prime := ⟨hq⟩
    have nd : ¬ q ∣ 2 := fun h => ne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    rw [padicValNat.mul (by positivity) pr.ne_zero, padicValNat.mul (by positivity)
      (by positivity), padicValNat.pow, padicValNat.pow, padicValNat.eq_zero_of_not_dvd nd]
    simp
  constructor
  · rintro ⟨z,hz⟩
    let _ : Fact r.Prime := ⟨pr⟩
    have e := val r pr (by omega)
    rw [hz,← sq,padicValNat.pow,padicValNat.self pr.one_lt] at e
    omega
  · intro q hq h
    have pq := Nat.prime_of_mem_primeFactors hq
    have nd : ¬ q ∣ r := fun d => by
      have := (Nat.prime_dvd_prime_iff_eq pq pr).mp d
      omega
    rw [val q pq (by omega),padicValNat.eq_zero_of_not_dvd nd,add_zero]
    exact even_two.mul_right _

private lemma linearResidue (q : ℕ) (hq : q.Prime) (ne : q ≠ 2) (r y : ℤ) :
    ∃ u : ℕ, r+8*u ≡ y [ZMOD q] := by
  let _ : Fact q.Prime := ⟨hq⟩
  have two : (2 : ZMod q) ≠ 0 := by
    have nd : ¬ q ∣ 2 := fun h => ne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp nd
  have eight : (8 : ZMod q) ≠ 0 := by rw [show (8:ZMod q) = 2^3 by ring]; exact pow_ne_zero _ two
  refine ⟨(((y:ZMod q)-r)/8).val,?_⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val,mul_div_cancel₀ _ eight,add_sub_cancel]

def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ b : ℤ, Odd b →
  ∀ F : ℕ → ℤ, (∀ u : ℕ, F u = (∑ i ∈ Finset.range p, (2*((2*u+1):ℤ)^2-b)^i * (-b)^(p-1-i))) →
  (∃ f : ℚ[X], Irreducible f ∧ ∀ n : ℕ, f.eval (n:ℚ) = (F n : ℚ)) →
  (∀ q : ℕ, q.Prime → ∃ n : ℕ, ¬ (q:ℤ) ∣ F n) →
  ∃ u : ℕ, b.natAbs < u ∧ (F u).natAbs.Prime

def H2 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ m : ℤ, (¬ ∃ a : ℤ, a^p = m) →
  ∀ d : ℤ, (d = 1 ∨ d = 2) → ∀ F : ℕ → ℤ,
  (∀ u : ℕ, m+(d-m+8*u)^p = d*F u ∧ F u ≡ 1 [ZMOD 4]) →
  (∃ f : ℚ[X], Irreducible f ∧ ∀ n : ℕ, f.eval (n:ℚ) = (F n : ℚ)) →
  (∀ q : ℕ, q.Prime → ∃ n : ℕ, ¬ (q:ℤ) ∣ F n) →
  ∃ u : ℕ, m.natAbs < u ∧ (F u).natAbs.Prime

theorem main : H1 → H2 → OMA.R_oeis_a266314_R1.H3 := by
  intro powers other p pr bound m _ nonnorm _
  have hp := pr.odd_of_ne_two (by omega)
  by_cases no : ∃ a : ℤ, a^p = m
  · obtain ⟨a,rfl⟩ := no
    have ha : a ≠ 0 := by
      rintro rfl
      exact nonnorm ⟨0,0,by simp [zero_pow pr.ne_zero]⟩
    obtain ⟨k,b,odd,rfl⟩ := splitBase a ha
    have nz : b ≠ 0 := by obtain ⟨j,e⟩ := odd; omega
    obtain ⟨u,hu,prime⟩ := powers p pr bound b odd (fun u => (∑ i ∈ Finset.range p, (2*((2*u+1):ℤ)^2-b)^i * (-b)^(p-1-i)))
      (fun _ => rfl) (polynomialWitness pr hp b nz) (admissible pr hp odd)
    let t : ℤ := 2*u+1
    have ht : Odd t := ⟨u,rfl⟩
    have pos : 0 < t := by dsimp [t]; positivity
    have hx : 0 < 2*t^2-b := by
      have h : b < t := by dsimp [t]; omega
      nlinarith
    let g : ℤ := (∑ i ∈ Finset.range p, (2*(t:ℤ)^2-b)^i * (-b)^(p-1-i))
    have hg : 0 < g := by
      have lt : (-b)^p < (2*t^2-b)^p := hp.strictMono_pow (by nlinarith)
      rw [hp.neg_pow] at lt
      by_contra! h
      have e := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*t^2 by positivity) h
      unfold g at e
      rw [← identity hp] at e
      linarith
    have eg : (g.natAbs:ℤ) = g := by rw [Int.natCast_natAbs,abs_of_pos hg]
    refine ⟨2^k*(2*t^2-b),2^(k*p+1)*t.natAbs^2*g.natAbs,by positivity,?_,
      certify g.natAbs _ _ prime (Int.natAbs_pos.mpr pos.ne') (by rw [eg]; exact oneModFour hp odd ht)⟩
    rw [mul_pow,mul_pow,← mul_add,identity hp]
    push_cast
    rw [abs_of_pos hg,sq_abs,pow_succ _ (k*p),pow_mul]
    unfold g
    ring
  have ir : Irreducible (X^p-C (-(m:ℚ))) := by
    apply X_pow_sub_C_irreducible_of_prime pr
    intro b e
    have d := congrArg Rat.den e
    rw [Rat.den_pow,← Int.cast_neg,Rat.den_intCast] at d
    have hd := Rat.coe_int_num_of_den_eq_one ((Nat.pow_eq_one.mp d).resolve_right pr.ne_zero)
    apply no
    refine ⟨-b.num,?_⟩
    have eq : ((-b.num:ℤ):ℚ)^p = (m:ℚ) := by rw [Int.cast_neg,hd,hp.neg_pow,e,neg_neg]
    exact_mod_cast eq
  let d : ℤ := if m % 2 = 0 then 1 else 2
  have hd : d = 1 ∨ d = 2 := by unfold d; split <;> simp
  let r := d-m
  let x := fun u : ℕ => r+8*(u:ℤ)
  let F := fun u : ℕ => (m+(x u)^p)/d
  have hF (u : ℕ) : m+(x u)^p = d*F u ∧ F u ≡ 1 [ZMOD 4] := by
    have odd : Odd (x u) := by rw [Int.odd_iff]; dsimp [x,r,d]; split <;> omega
    obtain ⟨t,ht⟩ := (oddPower odd hp).dvd
    have e : x u = d-m+8*u := rfl
    dsimp only [F]
    rw [Int.modEq_iff_dvd]
    rcases hd with h|h <;> rw [h] <;> omega
  have poly : ∃ f : ℚ[X], Irreducible f ∧ ∀ u : ℕ, f.eval (u:ℚ) = (F u:ℚ) := by
    have tr := (MulEquiv.irreducible_iff (taylorEquiv ((r:ℚ)-1))).mpr ir
    change Irreducible (taylor _ _) at tr
    rw [taylor_apply] at tr
    have unit : IsUnit (C (d:ℚ)⁻¹) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)))).map C
    refine ⟨_,(irreducible_mul_isUnit unit).mpr (affine tr 8 (by norm_num)),?_⟩
    intro u
    simp only [eval_mul,eval_C,eval_comp,eval_sub,eval_pow,eval_X,eval_add,eval_one]
    have eq : (m:ℚ) + ((r:ℚ)+8*u)^p = (d:ℚ)*(F u:ℚ) := by
      exact_mod_cast (hF u).1
    have nd : (d:ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    rw [show (1+8*(u:ℚ)+(r-1)) = r+8*(u:ℚ) by ring,sub_neg_eq_add,add_comm,eq]
    field_simp
  have adm (q : ℕ) (hq : q.Prime) : ∃ u, ¬ (q:ℤ) ∣ F u := by
    by_cases ne : q = 2
    · subst q
      refine ⟨0,?_⟩
      have := (hF 0).2.dvd
      push_cast
      omega
    by_contra! h
    have dv (y : ℤ) : (q:ℤ) ∣ m+y^p := by
      obtain ⟨u,hu⟩ := linearResidue q hq ne r y
      apply ((hu.pow p).add_left m).dvd_iff.mp
      change (q:ℤ) ∣ m+(x u)^p
      rw [(hF u).1]
      exact dvd_mul_of_dvd_right (h u) _
    have one : (q:ℤ) ∣ 1 := by simpa [zero_pow pr.ne_zero] using dvd_sub (dv 1) (dv 0)
    exact hq.not_dvd_one (by exact_mod_cast one)
  obtain ⟨u,hu,prime⟩ := other p pr bound m no d hd F hF poly adm
  have hx : 0 < x u := by dsimp [x,r]; omega
  have val : 0 < F u := by
    have h : x u ≤ (x u)^p := le_self_pow₀ (by omega) pr.ne_zero
    have e := (hF u).1
    have : m+x u > 0 := by dsimp [x,r]; omega
    rcases hd with h|h <;> rw [h] at e <;> omega
  obtain ⟨k,hk⟩ : ∃ k : ℕ, d = 2^k := by
    rcases hd with h|h
    · exact ⟨0,by simp [h]⟩
    · exact ⟨1,by simp [h]⟩
  have abs : ((F u).natAbs:ℤ) = F u := by rw [Int.natCast_natAbs,abs_of_pos val]

  refine ⟨x u,2^k*1^2*(F u).natAbs,hx,?_,certify _ _ 1 prime (by decide)
    (by rw [abs]; exact (hF u).2)⟩
  rw [(hF u).1,hk]
  push_cast
  rw [abs_of_pos val,mul_one]

end OMA.R_oeis_a266314_R1_H3_R1
