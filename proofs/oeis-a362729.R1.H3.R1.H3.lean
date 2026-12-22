import OMAReductions.R_oeis_a362729_R1_H3_R1
import Mathlib

-- Credit: @Hiphex
-- The last quadratic moment of A362729, companion to A362727.
-- Apéry recurrence: formal certificate from the accepted A362727 reduction (adammcarter).
-- The signed projection loses its next digit by antisymmetry.
-- The other projection uses the first derivative of the ordinary transfer.
-- Both then gain a power through the denominator-swap congruence.

abbrev Dm (R : Type*):= Matrix (Fin 2) (Fin 2) R
abbrev Dz (p : ℕ):= ZMod p
abbrev Dkm (p : ℕ):= Dm (Dz p)
section
open Finset
open scoped BigOperators
namespace Dty73
def factor (x : ℚ) : ℚ:= (1-x)^2*(1+x)
noncomputable def pref (N j : ℕ) : ℚ:=
  ∏ i ∈ range j, factor ((N : ℚ)/(i+1 : ℕ))
theorem pref_succ (N j : ℕ) :
    pref N (j+1) = pref N j * factor ((N : ℚ)/(j+1 : ℕ)):= by
  simp [pref, prod_range_succ]
@[simp] theorem pref_zero (N : ℕ) : pref N 0 = 1:= by simp [pref]
theorem pref_end {N : ℕ} (hN : 0 < N) : pref N N = 0:= by
  classical
  unfold pref
  apply Finset.prod_eq_zero (i:= N - 1) (by simp; omega)
  have he : N - 1 + 1 = N:= by omega
  rw [he, div_self (by positivity : (N : ℚ) ≠ 0)]
  simp [factor]
theorem pref_binomial (N : ℕ) (hN : 0 < N) (j : ℕ) (hj : j ≤ N) :
    pref N j = ((N-1).choose j : ℚ)^2 * ((N+j).choose j : ℚ):= by
  induction j with
  | zero=> simp
  | succ j ih=>
    rw [pref_succ, ih (by omega)]
    have hN' : j ≤ N-1:= by omega
    have h1:= congrArg (fun t : ℕ=> (t : ℚ)) (Nat.choose_succ_right_eq (N-1) j)
    have h2:= congrArg (fun t : ℕ=> (t : ℚ)) (Nat.add_one_mul_choose_eq (N+j) j)
    push_cast [Nat.cast_sub hN', Nat.cast_sub (show 1 ≤ N by omega)] at h1 h2
    push_cast
    have hJ : (j : ℚ) + 1 ≠ 0:= by positivity
    have hh1 : ((N-1).choose (j+1) : ℚ) =
        ((N-1).choose j : ℚ) * ((N : ℚ)-1-j) / (j+1):=
      (eq_div_iff hJ).mpr h1
    have hh2 : ((N+j+1).choose (j+1) : ℚ) =
        ((N+j).choose j : ℚ) * ((N : ℚ)+j+1) / (j+1):=
      (eq_div_iff hJ).mpr (by linear_combination -h2)
    rw [show N+(j+1) = N+j+1 by omega, hh1, hh2]
    unfold factor
    field_simp [hJ] <;> ring
noncomputable def S (N k : ℕ) : ℚ:=
  ∑ i ∈ range N, ((N : ℚ)/(i+1 : ℕ))^k * pref N i
theorem telescoped {N : ℕ} (hn : 0<N) : S N 1 = 1 - S N 2 + S N 3:= by
  have hstep (i : ℕ) :
      ((N : ℚ)/(i+1 : ℕ) + ((N : ℚ)/(i+1 : ℕ))^2 - ((N : ℚ)/(i+1 : ℕ))^3) * pref N i =
        pref N i - pref N (i+1):= by
    rw [pref_succ]
    unfold factor
    ring
  have ht (k : ℕ) : (∑ i ∈ range k, (pref N i-pref N (i+1))) = 1 - pref N k:= by
    induction k with
    | zero=> simp
    | succ k ih=> rw [sum_range_succ, ih]; ring
  have ha:= ht N
  simp only [pref_end hn, sub_zero] at ha
  rw [← sum_congr rfl (fun x _=> hstep x)] at ha
  simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib] at ha
  unfold S
  simp only [pow_one]
  have hS : (∑ i ∈ range N, (N : ℚ) / ↑(i + 1) * pref N i) +
      (∑ i ∈ range N, ((N : ℚ) / ↑(i + 1)) ^ 2 * pref N i) -
      ∑ i ∈ range N, ((N : ℚ) / ↑(i + 1)) ^ 3 * pref N i = 1:= ha
  linarith only [hS]
theorem powered_pref {N i : ℕ} (hN : 0 < N) (hi : i < N) :
    let x:= (N : ℚ)/(i+1 : ℕ)
    (x * pref N i = (N.choose (i+1) : ℚ) * ((N-1).choose i : ℚ) * ((N+i).choose i : ℚ)) ∧
    (x^2 * pref N i = (N.choose (i+1) : ℚ)^2 * ((N+i).choose i : ℚ)) ∧
    (x^3 * pref N i = (N.choose (i+1) : ℚ)^2 * ((N+i).choose (i+1) : ℚ)):= by
  have hh1:= congrArg (fun n : ℕ=> (n:ℚ)) (Nat.add_one_mul_choose_eq (N-1) i)
  rw [show (N-1)+1=N by omega] at hh1
  have hh2:= congrArg (fun n : ℕ=> (n:ℚ)) (Nat.choose_succ_right_eq (N+i) i)
  rw [show (N+i)-i=N by omega] at hh2
  push_cast at hh1 hh2
  have hi0 : (i : ℚ) + 1 ≠ 0:= by positivity
  have e1 : ((N : ℚ)/(i+1 : ℕ)) * ((N-1).choose i : ℚ) = N.choose (i+1):= by
    push_cast
    rw [div_mul_eq_mul_div]
    exact (div_eq_iff hi0).mpr hh1
  have e2 : ((N : ℚ)/(i+1 : ℕ)) * ((N+i).choose i : ℚ) = (N+i).choose (i+1):= by
    push_cast
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff hi0).mpr
    simpa [mul_comm] using hh2.symm
  dsimp only
  rw [pref_binomial N hN i hi.le]
  constructor
  · calc
      _ = (((N : ℚ)/(i+1 : ℕ))*((N-1).choose i : ℚ)) * ((N-1).choose i : ℚ) * ((N+i).choose i : ℚ):= by ring
      _ = _:= by rw [e1]
  constructor
  · calc
      _ = (((N : ℚ)/(i+1 : ℕ))*((N-1).choose i : ℚ))^2 * ((N+i).choose i : ℚ):= by ring
      _ = _:= by rw [e1]
  · calc
      _ = (((N : ℚ)/(i+1 : ℕ))*((N-1).choose i : ℚ))^2 * (((N : ℚ)/(i+1 : ℕ))*((N+i).choose i : ℚ)):= by ring
      _ = _:= by rw [e1,e2]
theorem byparts {K : Type*} [CommRing K] (f h : ℕ→ K) (n : ℕ) :
    (∑ i ∈ range n, f i * (h (i+1) - h i)) =
      f n * h n - f 0 * h 0 + ∑ i ∈ range n, (f i - f (i+1)) * h (i+1):= by
  induction n with
  | zero=> simp
  | succ n ih=> simp only [sum_range_succ]; rw [ih]; ring
end Dty73
end

-- ActualLucas
section
open Finset
open scoped BigOperators
namespace Dty13
def B (n : ℕ) : ℕ:= ∑ k ∈ range (n+1), (n.choose k)^2*(n+k).choose k
variable (p : ℕ) [Fact p.Prime]
def term (n k : ℕ) : ZMod p:=
  (n.choose k : ZMod p)^2 * ((n+k).choose k : ZMod p)
theorem cast_B (n : ℕ) : (B n : ZMod p) = ∑ k ∈ range (n+1), term p n k:= by
  simp [B,term]
theorem choose_digit (a b c d : ℕ) (hb : b<p) (hd : d<p) :
    ((p*a+b).choose (p*c+d) : ZMod p) = (a.choose c : ZMod p)*(b.choose d : ZMod p):= by
  have hp : 0<p:= (Fact.out : p.Prime).pos
  have hmod (i j : ℕ) (h : j<p) : (p*i+j)%p=j:= by
    rw [add_comm,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  have hdiv (i j : ℕ) (h : j<p) : (p*i+j)/p=i:= by
    rw [add_comm,Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h,zero_add]
  have h:= Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p:= p) (n:= p*a+b) (k:= p*c+d)
  rw [hmod a b hb,hmod c d hd,hdiv a b hb,hdiv c d hd] at h
  have h':= (ZMod.natCast_eq_natCast_iff _ _ p).mpr h
  simpa only [Nat.cast_mul,mul_comm (b.choose d : ZMod p) (a.choose c : ZMod p)] using h'
theorem term_digit (a b c d : ℕ) (hb : b<p) (hd : d<p) :
    term p (p*a+b) (p*c+d) = term p a c * term p b d:= by
  unfold term
  rw [choose_digit p _ _ _ _ hb hd]
  by_cases h : b+d<p
  · rw [show p*a+b+(p*c+d)=p*(a+c)+(b+d) by ring, choose_digit p _ _ _ _ h hd]
    ring
  · rw [show p*a+b+(p*c+d)=p*(a+c+1)+(b+d-p) by
      rw [Nat.mul_add,Nat.mul_add,mul_one]
      omega,
      choose_digit p _ _ _ _ (by omega : b+d-p<p) hd,
      Nat.choose_eq_zero_of_lt (show b+d-p<d by omega),
      Nat.cast_zero,mul_zero,mul_zero]
    have hzero : ((b+d).choose d : ZMod p) = 0:= by
      have hh:= choose_digit p 1 (b+d-p) 0 d (by omega : b+d-p<p) hd
      rw [mul_one,mul_zero,zero_add,show p+(b+d-p)=b+d by omega,
        Nat.choose_zero_right,Nat.cast_one,one_mul,
        Nat.choose_eq_zero_of_lt (show b+d-p<d by omega),Nat.cast_zero] at hh
      exact hh
    rw [hzero,mul_zero,mul_zero]
theorem extend_sum (n M : ℕ) (h : n+1≤M) :
    (∑ k ∈ range M, term p n k) = ∑ k ∈ range (n+1), term p n k:= by
  symm
  apply sum_subset (range_mono h)
  intro k hk hk'
  rw [mem_range] at hk'
  simp [term,Nat.choose_eq_zero_of_lt (by omega : n<k)]
theorem block_range (a : ℕ) (f : ℕ→ ZMod p) :
    (∑ k ∈ range (p*(a+1)), f k) =
      ∑ cd ∈ (range (a+1)) ×ˢ (range p), f (p*cd.1+cd.2):= by
  have hp : 0<p:= (Fact.out : p.Prime).pos
  have he (k : ℕ) : p*(k/p)+k%p=k:= by
    rw [add_comm,Nat.mod_add_div]
  refine sum_bij (fun k _=> (k/p,k%p)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_product,mem_range] at hk ⊢
    exact ⟨(Nat.div_lt_iff_lt_mul hp).mpr (by simpa only [mul_comm] using hk),Nat.mod_lt _ hp⟩
  · intro k _ l _ hh
    rw [Prod.mk.injEq] at hh
    rw [←he k,←he l,hh.1,hh.2]
  · rintro ⟨c,d⟩ hcd
    simp only [mem_product,mem_range] at hcd
    refine ⟨p*c+d,mem_range.mpr ?_,?_⟩
    · have h1 : p*(c+1)≤p*(a+1):= Nat.mul_le_mul_left p (by omega)
      rw [Nat.mul_add,mul_one] at h1
      omega
    · rw [add_comm,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hcd.2,zero_add,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hcd.2]
  · intro k hk
    rw [he]
theorem lucas_B (a b : ℕ) (hb : b<p) :
    (B (p*a+b) : ZMod p) = (B a : ZMod p)*(B b : ZMod p):= by
  rw [cast_B,cast_B,cast_B, ← extend_sum p (p*a+b) (p*(a+1)) (by rw [Nat.mul_add,mul_one]; omega),
    block_range, ← extend_sum p b p (by omega)]
  rw [Finset.sum_product]
  calc
    _ = ∑ c ∈ range (a+1), ∑ d ∈ range p, term p a c * term p b d:= by
      refine sum_congr rfl fun c hc=> sum_congr rfl fun d hd=> ?_
      exact term_digit p a b c d hb (mem_range.mp hd)
    _ = _:= by rw [Finset.sum_mul]; exact sum_congr rfl fun c _=> (Finset.mul_sum (range p) (term p b) (term p a c)).symm
end Dty13
end

-- GeometricLocal
section
namespace Dty114
open Finset Polynomial
variable {R : Type*} [CommRing R]
theorem unit_one_sub (v : R) {k : ℕ} (h : v^k=0) : IsUnit (1-v):= by
  have hh:= geom_sum_mul_neg v k
  rw [h, sub_zero] at hh
  exact isUnit_iff_exists_inv.mpr ⟨∑ i ∈ range k, v^i, by rw [mul_comm]; exact hh⟩
theorem add_unit_of_nilpotent (a b : R) {k : ℕ} (ha : IsUnit a) (hb : b^k=0) :
    IsUnit (a+b):= by
  obtain ⟨u,rfl⟩:= ha
  let v : R:= -(↑(u⁻¹) * b)
  have hv : v^k=0:= by
    dsimp [v]
    rw [neg_pow,mul_pow,hb,mul_zero,mul_zero]
  have he : (↑u:R)+b=(↑u:R)*(1-v):= by
    dsimp [v]
    rw [sub_neg_eq_add,mul_add,mul_one,←mul_assoc,Units.mul_inv,one_mul]
  rw [he]
  exact u.isUnit.mul (unit_one_sub v hv)
theorem poly_affine_unit (a p : R) {k : ℕ} (ha : IsUnit a) (hp : p^k=0) (Q : R[X]) :
    IsUnit (C a+C p*Q):= by
  apply add_unit_of_nilpotent (C a) (C p*Q) (ha.map C) (k:=k)
  rw [mul_pow,← C_pow,hp,C_0,zero_mul]
end Dty114
end

-- LocalPolynomial
section
namespace Dty1
open MvPolynomial Finset
noncomputable section
variable (p : ℕ) (σ : Type*) [Fact p.Prime]
abbrev Poly:= MvPolynomial σ ℤ_[p]
def piv : Poly p σ:= C (p : ℤ_[p])
def Den : Submonoid (Poly p σ) where
  carrier:= {d | ∃ a : ℤ_[p], IsUnit a ∧ ∃ q : Poly p σ, d = C a + piv p σ * q}
  one_mem':= ⟨1,isUnit_one,0,by simp⟩
  mul_mem':= by
    rintro x y ⟨a,ha,f,rfl⟩ ⟨b,hb,g,rfl⟩
    refine ⟨a*b,ha.mul hb,C a*g+C b*f+piv p σ*f*g,?_⟩
    rw [map_mul]
    ring
abbrev Loc:= Localization (Den p σ)
def inc : Poly p σ→+* Loc p σ:= algebraMap _ _
def prime : Loc p σ:= inc p σ (piv p σ)
def tr (k : ℕ) : Poly p σ→+* MvPolynomial σ (ZMod (p^k)):=
  MvPolynomial.map (PadicInt.toZModPow k)
lemma trace_piv_pow (k : ℕ) : tr p σ k (piv p σ ^ k) = 0:= by
  have h : ((p:ZMod (p^k))^k) = 0:= by
    rw [← Nat.cast_pow]
    simp
  unfold tr piv
  rw [map_pow,MvPolynomial.map_C,map_natCast,← map_pow,h,map_zero]
lemma trace_den_unit (k : ℕ) (d : Den p σ) : IsUnit (tr p σ k d):= by
  obtain ⟨a,ha,q,he⟩:= d.property
  rw [he,map_add,map_mul]
  apply Dty114.add_unit_of_nilpotent (k:=k)
  · simpa [tr] using (ha.map (PadicInt.toZModPow k)).map (C (σ:= σ))
  · rw [mul_pow,← map_pow,trace_piv_pow,zero_mul]
def red (k : ℕ) : Loc p σ→+* MvPolynomial σ (ZMod (p^k)):=
  IsLocalization.lift (M:= Den p σ) (trace_den_unit p σ k)
@[simp] lemma red_inc (k : ℕ) (x : Poly p σ) : red p σ k (inc p σ x) = tr p σ k x:=
  IsLocalization.lift_eq (trace_den_unit p σ k) x
lemma trace_eq_zero_iff (k : ℕ) (f : Poly p σ) :
    tr p σ k f = 0 ↔ piv p σ ^ k ∣ f:= by
  constructor
  · intro hf
    have hh (m : σ→₀ ℕ) : (p : ℤ_[p])^k ∣ coeff m f:= by
      rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow, RingHom.mem_ker]
      have e:= congrArg (coeff m) hf
      simpa [tr, coeff_map] using e
    classical
    choose g hg using hh
    refine ⟨∑ m∈f.support, monomial m (g m),?_⟩
    rw [piv,← map_pow, mul_sum]
    calc
      f = ∑ m∈f.support, monomial m (coeff m f):= f.as_sum
      _ = ∑ m∈f.support, C ((p:ℤ_[p])^k) * monomial m (g m):= by
        apply sum_congr rfl
        intro m _
        rw [C_mul_monomial, ← hg m]
  · rintro ⟨g,rfl⟩
    rw [map_mul,trace_piv_pow,zero_mul]
theorem red_eq_zero_iff (k : ℕ) (z : Loc p σ) :
    red p σ k z = 0 ↔ prime p σ ^ k ∣ z:= by
  obtain ⟨⟨a,d⟩,hd⟩:= IsLocalization.surj (Den p σ) z
  change z * inc p σ (d:Poly p σ) = inc p σ a at hd
  constructor
  · intro h
    have h':= congrArg (red p σ k) hd
    rw [map_mul,h,zero_mul,red_inc] at h'
    obtain ⟨v,hv⟩:= (trace_eq_zero_iff p σ k a).mp h'.symm
    let u : (Loc p σ)ˣ:= (IsLocalization.map_units (Loc p σ) d).unit
    have hu : (u:Loc p σ) = inc p σ (d:Poly p σ):=
      (IsLocalization.map_units (Loc p σ) d).unit_spec
    refine ⟨inc p σ v * (↑(u⁻¹):Loc p σ),?_⟩
    calc
      z = z * (u:Loc p σ) * (↑(u⁻¹):Loc p σ):= by
        rw [mul_assoc,Units.mul_inv,mul_one]
      _ = inc p σ a * (↑(u⁻¹):Loc p σ):= by rw [hu,hd]
      _ = prime p σ ^ k * (inc p σ v * (↑(u⁻¹):Loc p σ)):= by
        rw [hv,map_mul,map_pow,prime,mul_assoc]
  · rintro ⟨g,rfl⟩
    have h : red p σ k (prime p σ ^ k) = 0:= by
      rw [prime,← map_pow,red_inc,trace_piv_pow]
    rw [map_mul,h,zero_mul]
end
end Dty1
end

-- MultiDilation
section
namespace Dty24
open MvPolynomial Finset
noncomputable section
variable {R : Type*} [CommRing R] {σ : Type*}
def weight (m : σ→₀ ℕ) : ℕ:= ∑ i∈m.support, m i
def dilate (p : R) : MvPolynomial σ R→+* MvPolynomial σ R:=
  eval₂Hom C (fun i=> C p * X i)
theorem monomial_dilate (p v : R) (m : σ→₀ ℕ) :
    dilate p (monomial m v) = monomial m (p^(weight m)*v):= by
  classical
  unfold dilate
  rw [eval₂Hom_monomial]
  simp only [Finsupp.prod,mul_pow,← map_pow, Finset.prod_mul_distrib,← map_prod,
    Finset.prod_pow_eq_pow_sum,← mul_assoc,← map_mul]
  rw [monomial_eq]
  simp [Finsupp.prod,weight,mul_comm]
theorem coeff_dilate (p : R) (F : MvPolynomial σ R) (m : σ→₀ ℕ) :
    coeff m (dilate p F) = p^(weight m)*coeff m F:= by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial d a=>
      by_cases he : d=m
      · subst d
        rw [monomial_dilate,coeff_monomial,coeff_monomial]
        simp
      · rw [monomial_dilate,coeff_monomial,coeff_monomial]
        simp [he]
  | add P Q hp hq=> simp [hp,hq,mul_add]
theorem coeff_zero_high (p : R) {k : ℕ} (h : p^k=0)
    (F : MvPolynomial σ R) (m : σ→₀ ℕ) (hm : k≤weight m) :
    coeff m (dilate p F) = 0:= by
  rw [coeff_dilate]
  have h' : p^weight m = 0:= by
    calc
      p ^ weight m = p ^ (k + (weight m - k)):= by rw [Nat.add_sub_of_le hm]
      _ = 0:= by simp [pow_add,h]
  simp [h']
end
end Dty24
end

-- LocalCoordinates
section
namespace Dty2
open MvPolynomial Dty1
noncomputable section
variable (p : ℕ) (σ τ : Type*) [Fact p.Prime]
def substPoly (g : σ→ Poly p τ) : Poly p σ→+* Poly p τ:=
  eval₂Hom C g
@[simp] lemma substPoly_C (g : σ→ Poly p τ) (x : ℤ_[p]) :
    substPoly p σ τ g (C x) = C x:= by simp [substPoly]
@[simp] lemma substPoly_X (g : σ→ Poly p τ) (x : σ) :
    substPoly p σ τ g (X x) = g x:= by simp [substPoly]
theorem subst_mem (g : σ→ Poly p τ) (d : Den p σ) :
    substPoly p σ τ g d ∈ Den p τ:= by
  obtain ⟨a,ha,v,hv⟩:= d.property
  exact ⟨a,ha,substPoly p σ τ g v, by rw [hv,map_add,map_mul,piv,piv,substPoly_C,substPoly_C]⟩
def subst (g : σ→ Poly p τ) : Loc p σ→+* Loc p τ:=
  IsLocalization.lift (M:= Den p σ) (g:= (inc p τ).comp (substPoly p σ τ g))
    (fun d=> IsLocalization.map_units (Loc p τ)
      ⟨substPoly p σ τ g d,subst_mem p σ τ g d⟩)
@[simp] theorem subst_inc (g : σ→ Poly p τ) (a : Poly p σ) :
    subst p σ τ g (inc p σ a) = inc p τ (substPoly p σ τ g a):=
  IsLocalization.lift_eq _ _
@[simp] theorem subst_prime (g : σ→ Poly p τ) :
    subst p σ τ g (prime p σ) = prime p τ:= by
  simp [prime,piv]
theorem denominator_ne (d : Den p σ) : (d:Poly p σ) ≠ 0:= by
  have h:= trace_den_unit p σ 1 d
  intro he
  rw [he,map_zero] at h
  have : NeZero p:= ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Nontrivial (ZMod (p^1)):= by simpa using
    (ZMod.nontrivial (n:= p))
  exact not_isUnit_zero h
abbrev Frac:= FractionRing (Poly p σ)
def intoFrac : Loc p σ→+* Frac p σ:=
  IsLocalization.lift (M:= Den p σ) (g:= algebraMap (Poly p σ) (Frac p σ))
    (fun d=> isUnit_iff_ne_zero.mpr (fun he=> denominator_ne p σ d
      ((IsFractionRing.injective (Poly p σ) (Frac p σ)) (by simpa using he))))
@[simp] theorem intoFrac_inc (a : Poly p σ) :
    intoFrac p σ (inc p σ a) = algebraMap (Poly p σ) (Frac p σ) a:=
  IsLocalization.lift_eq _ _
theorem intoFrac_injective : Function.Injective (intoFrac p σ):= by
  intro x y h
  obtain ⟨a,b,d,hdx,hdy⟩:= IsLocalization.surj₂ (Den p σ) (Loc p σ) x y
  have hdx' : x * inc p σ (d:Poly p σ) = inc p σ a:= hdx
  have hdy' : y * inc p σ (d:Poly p σ) = inc p σ b:= hdy
  have hab : a=b:= (IsFractionRing.injective (Poly p σ) (Frac p σ)) <| by
    rw [← intoFrac_inc p σ a,← intoFrac_inc p σ b,← hdx',← hdy',map_mul,map_mul,h]
  have hD : IsUnit (inc p σ (d:Poly p σ)):= IsLocalization.map_units (Loc p σ) d
  apply hD.mul_right_inj.mp
  rw [mul_comm (inc p σ (d:Poly p σ)) x,mul_comm (inc p σ (d:Poly p σ)) y,hdx',hdy',hab]
theorem eval_den_unit (a : σ→ ℤ_[p]) (d : Den p σ) : IsUnit (MvPolynomial.eval a d):= by
  rcases d.property with ⟨h,hh,g,he⟩
  rw [he,map_add,map_mul,eval_C,piv,eval_C]
  by_contra hn
  have hp : (p:ℤ_[p]) ∣ h+(p:ℤ_[p])*MvPolynomial.eval a g:=
    (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hn)
  have hp' : (p:ℤ_[p]) ∣ h:= by
    have hh2 : (p:ℤ_[p]) ∣ (p:ℤ_[p])*MvPolynomial.eval a g:= ⟨_,rfl⟩
    exact (add_sub_cancel_right h ((p:ℤ_[p])*MvPolynomial.eval a g)) ▸ dvd_sub hp hh2
  exact PadicInt.irreducible_p.not_isUnit (isUnit_of_dvd_unit hp' hh)
def value (a : σ→ ℤ_[p]) : Loc p σ→+* ℤ_[p]:=
  IsLocalization.lift (M:= Den p σ) (eval_den_unit p σ a)
@[simp] theorem value_inc (a : σ→ ℤ_[p]) (x : Poly p σ) :
    value p σ a (inc p σ x) = MvPolynomial.eval a x:=
  IsLocalization.lift_eq _ _
@[simp] theorem value_prime (a : σ→ ℤ_[p]) : value p σ a (prime p σ) = p:= by
  simp [prime,piv]
theorem value_dvd (a : σ→ ℤ_[p]) (k : ℕ) (z : Loc p σ) (h : prime p σ ^ k ∣ z) :
    (p:ℤ_[p])^k ∣ value p σ a z:= by
  simpa using map_dvd (value p σ a) h
end
end Dty2
end

-- LocalDilation
section
namespace Dty18
open MvPolynomial Dty1 Dty2 Dty24
noncomputable section
variable (p : ℕ) (σ : Type*) [Fact p.Prime]
def scaleAssign : σ→ Poly p σ:= fun i=> piv p σ * X i
def scale : Loc p σ→+* Loc p σ:= subst p σ σ (scaleAssign p σ)
lemma trace_scalePoly (k : ℕ) (a : Poly p σ) :
    tr p σ k (substPoly p σ σ (scaleAssign p σ) a) =
    dilate (p : ZMod (p^k)) (tr p σ k a):= by
  let F:= (tr p σ k).comp (substPoly p σ σ (scaleAssign p σ))
  let G:= (dilate (p : ZMod (p^k))).comp (tr p σ k)
  suffices h : F = G by exact RingHom.congr_fun h a
  ext i r <;> simp [F,G,tr,substPoly,scaleAssign,dilate,piv]
def castDown {m n : ℕ} (h : m≤n) : ZMod (p^n)→+* ZMod (p^m):=
  ZMod.castHom (pow_dvd_pow p h) _
theorem red_down {m n : ℕ} (h : m≤n) (z : Loc p σ) :
    MvPolynomial.map (castDown p h) (red p σ n z) = red p σ m z:= by
  let F:= (MvPolynomial.map (σ:= σ) (castDown p h)).comp (red p σ n)
  suffices he : F = red p σ m by exact RingHom.congr_fun he z
  apply IsLocalization.ringHom_ext (Den p σ)
  apply RingHom.ext
  intro x
  change MvPolynomial.map (castDown p h) (red p σ n (inc p σ x)) = red p σ m (inc p σ x)
  rw [red_inc,red_inc,tr,tr,MvPolynomial.map_map]
  unfold castDown
  rw [PadicInt.zmod_cast_comp_toZModPow m n h]
lemma red_prime (k : ℕ) :
    red p σ k (prime p σ) = C (p : ZMod (p^k)):= by
  simp [prime,piv]
lemma red_den_constant (d : Den p σ) :
    ∃ a : (ZMod (p^1))ˣ, red p σ 1 (scale p σ (inc p σ d)) = C (a:ZMod (p^1)):= by
  obtain ⟨a,ha,q,hq⟩:= d.property
  have hpp : (p : ZMod (p^1)) = 0:= (ZMod.natCast_eq_zero_iff _ _).mpr (by simp)
  have hU : IsUnit (PadicInt.toZModPow 1 a):= ha.map (PadicInt.toZModPow 1)
  refine ⟨hU.unit,?_⟩
  rw [hU.unit_spec,scale,subst_inc,red_inc,trace_scalePoly,hq]
  simp [tr,piv,dilate,hpp]
theorem cancel_last (k : ℕ) (a : ZMod (p^(k+1)))
    (h : (p:ZMod (p^(k+1)))^k * a = 0) :
    castDown p (show 1≤k+1 by omega) a = 0:= by
  have : NeZero (p^(k+1)):= ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h' : p^(k+1) ∣ p^k * a.val:= by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val] using h
  have hp : p ∣ a.val:= by
    have hx : p^k*p ∣ p^k*a.val:= by simpa only [pow_succ] using h'
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).mp hx
  rw [← ZMod.natCast_zmod_val a,map_natCast,ZMod.natCast_eq_zero_iff,pow_one]
  exact hp
theorem leading_degree (k : ℕ) (x y : Loc p σ)
    (hxy : scale p σ x = prime p σ ^ k * y)
    (m : σ→₀ ℕ) (hm : k < weight m) :
    coeff m (red p σ 1 y) = 0:= by
  obtain ⟨⟨a,d⟩,hd⟩:= IsLocalization.surj (Den p σ) x
  change x * inc p σ (d:Poly p σ) = inc p σ a at hd
  have e:= congrArg (fun v=> red p σ (k+1) (scale p σ v)) hd
  have e' : (C ((p:ZMod (p^(k+1)))^k)) *
      (red p σ (k+1) y * red p σ (k+1) (scale p σ (inc p σ d))) =
      dilate (p:ZMod (p^(k+1))) (tr p σ (k+1) a):= by
    change red p σ (k+1) (scale p σ (x * inc p σ (d:Poly p σ))) =
      red p σ (k+1) (scale p σ (inc p σ a)) at e
    rw [map_mul,hxy,map_mul,map_mul,map_pow,red_prime,←map_pow C,mul_assoc] at e
    change _ = red p σ (k+1) (subst p σ σ (scaleAssign p σ) (inc p σ a)) at e
    rw [subst_inc,red_inc,trace_scalePoly] at e
    exact e
  have hnil : (p:ZMod (p^(k+1)))^(k+1)=0:= by rw [←Nat.cast_pow]; simp
  have hhigh : coeff m (dilate (p:ZMod (p^(k+1))) (tr p σ (k+1) a)) = 0:=
    coeff_zero_high _ hnil _ _ (by omega)
  have hc:= congrArg (coeff m) e'
  rw [coeff_C_mul,hhigh] at hc
  have hlast:= cancel_last p k _ hc
  have hr:= congrArg (coeff m)
    (red_down p σ (show 1≤k+1 by omega) (y * scale p σ (inc p σ d)))
  rw [coeff_map] at hr
  simp only [map_mul] at hr
  rw [hlast] at hr
  obtain ⟨u,hu⟩:= red_den_constant p σ d
  rw [hu,mul_comm,coeff_C_mul] at hr
  exact (u.isUnit.mul_right_eq_zero).mp hr.symm
end
end Dty18
end

-- UnitCoordinates
section
namespace Dty19
open MvPolynomial Dty1 Dty2 Dty18
noncomputable section
variable (p : ℕ) (σ : Type*) [Fact p.Prime]
theorem unit_nat (n : ℕ) (hn : ¬p∣n) : IsUnit (n:ℤ_[p]):= by
  by_contra h
  have hh : (p:ℤ_[p]) ∣ (n:ℤ_[p]):=
    (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
  obtain ⟨a,ha⟩:= hh
  have he:= congrArg (PadicInt.toZModPow (p:=p) 1) ha
  have hp : (p:ZMod (p^1))=0:= (ZMod.natCast_eq_zero_iff _ _).mpr (by simp)
  rw [map_mul,map_natCast,map_natCast,hp,zero_mul] at he
  exact hn (by simpa using (ZMod.natCast_eq_zero_iff _ _).mp he)
def inverseDen (d : Den p σ) : Loc p σ:=
  ↑((IsLocalization.map_units (Loc p σ) d).unit⁻¹)
theorem denominator_mul_inverse (d : Den p σ) :
    inc p σ d * inverseDen p σ d = 1:= by
  let u : (Loc p σ)ˣ:= (IsLocalization.map_units (Loc p σ) d).unit
  have he : (u:Loc p σ)=inc p σ (d:Poly p σ):=
    (IsLocalization.map_units (Loc p σ) d).unit_spec
  change inc p σ (d:Poly p σ) * (↑(u⁻¹):Loc p σ) = 1
  calc
    _ = (u:Loc p σ) * (↑(u⁻¹):Loc p σ):= congrArg (fun t=> t * (↑(u⁻¹):Loc p σ)) he.symm
    _ = 1:= Units.mul_inv _
theorem intoFrac_inverse (d : Den p σ) :
    intoFrac p σ (inverseDen p σ d) = (algebraMap (Poly p σ) (Frac p σ) d)⁻¹:= by
  have hd:= congrArg (intoFrac p σ) (denominator_mul_inverse p σ d)
  rw [map_mul,map_one,intoFrac_inc] at hd
  exact eq_inv_of_mul_eq_one_right hd
def coord (i : σ) : Frac p σ:= algebraMap (Poly p σ) (Frac p σ) (X i)
def affineDen (u : ℤ_[p]) (hu : IsUnit u) (k : ℕ) (hk : 0<k) (i : σ) : Den p σ:=
  ⟨C u + piv p σ ^ k * X i,
    ⟨u,hu,piv p σ ^ (k-1)*X i,by
      rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤k)]⟩⟩
end
end Dty19
end

-- PadicDiv
section
namespace Dty6
open Finset
noncomputable section
variable (p : ℕ) [Fact p.Prime]
abbrev D (k : ℕ) (x : ℤ_[p]) : Prop:= (p:ℤ_[p])^k ∣ x
theorem d_mono {k m : ℕ} (h : k ≤ m) {x : ℤ_[p]} (hx : D p m x) : D p k x:=
  (pow_dvd_pow _ h).trans hx
theorem d_mul {k m : ℕ} {x y : ℤ_[p]} (hx : D p k x) (hy : D p m y) :
    D p (k+m) (x*y):= by
  unfold D at *
  rw [pow_add]
  exact mul_dvd_mul hx hy
theorem d_pow {k n : ℕ} {x : ℤ_[p]} (hx : D p k x) : D p (k*n) (x^n):= by
  unfold D at *
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd hx n
theorem d_sum {ι : Type*} (s : Finset ι) (f : ι→ℤ_[p]) (k : ℕ)
    (h : ∀ i∈s, D p k (f i)) : D p k (∑ i∈s,f i):= by
  classical
  induction s using Finset.induction_on with
  | empty=> simp [D]
  | @insert i s hi ih=>
    rw [sum_insert hi]
    exact dvd_add (h _ (mem_insert_self _ _)) (ih fun j hj=>h _ (mem_insert_of_mem hj))
theorem d_iff_red (k : ℕ) (x : ℤ_[p]) :
    D p k x ↔ PadicInt.toZModPow k x=0:= by
  rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
theorem d_cong_trans (k : ℕ) {a b c : ℤ_[p]} (ha : D p k (a-b)) (hb : D p k (b-c)) :
    D p k (a-c):= by
  rw [show a-c=(a-b)+(b-c) by ring]
  exact dvd_add ha hb
theorem d_cancel_unit (k : ℕ) {c x : ℤ_[p]} (hc : IsUnit c) (h : D p k (c*x)) :
    D p k x:= by
  obtain ⟨u,rfl⟩:= hc
  have hh:= h.mul_left ((↑u⁻¹:ℤ_[p]))
  simpa only [←mul_assoc,Units.inv_mul,one_mul] using hh
theorem d_cast (k n : ℕ) (h : p^k∣n) : D p k (n:ℤ_[p]):= by
  obtain ⟨m,hm⟩:= h
  exact ⟨m,by rw [hm,Nat.cast_mul,Nat.cast_pow]⟩
section Inverse
variable {R : Type*} [CommRing R]
theorem inv_rel (a t i j : R) (hi : a*i=1) (hj : (a+t)*j=1) : j*(1+t*i)=i:= by
  linear_combination i*hj-j*hi
theorem inv_ex1 (a t i j : R) (hi : a*i=1) (hj : (a+t)*j=1) :
    j - (i-t*i^2+t^2*i^3) = -t^3*i^3*j:= by
  have he:= inv_rel a t i j hi hj
  linear_combination (1-t*i+t^2*i^2)*he
theorem inv_ex2 (a t i j : R) (hi : a*i=1) (hj : (a+t)*j=1) :
    j^2 - (i^2-2*t*i^3+3*t^2*i^4) = -t^3*i^3*(4+3*t*i)*j^2:= by
  have he:= congrArg (·^2) (inv_rel a t i j hi hj)
  linear_combination (1-2*t*i+3*t^2*i^2)*he
theorem inv_ex3 (a t i j : R) (hi : a*i=1) (hj : (a+t)*j=1) :
    j^3 - (i^3-3*t*i^4) = t^2*i^2*(6+8*t*i+3*t^2*i^2)*j^3:= by
  have he:= congrArg (·^3) (inv_rel a t i j hi hj)
  linear_combination (1-3*t*i)*he
end Inverse
end
end Dty6
end

-- KernelDigits
section
namespace Dty41
open Finset
theorem right_interior {p q b j : ℕ} (hb : b<p) (hj : j<q) :
    p*q-(q*b+j) = q*(p-1-b)+(q-j):= by
  have h1 : (p-1-b)+(b+1)=p:= by omega
  have h2 : q*(p-1-b)+q*b+q=p*q:= by
    rw [add_assoc,←Nat.mul_succ,←Nat.mul_add,h1,Nat.mul_comm q p]
  omega
theorem right_boundary {p q b : ℕ} (_hb : b≤p) :
    p*q-q*b=q*(p-b):= by
  rw [Nat.mul_sub,Nat.mul_comm p q]
theorem interior_bounds {p q b j : ℕ} (_hp : 0<p) (_hq : 0<q)
    (hb : b<p) (hj : j<q) :
    q*b+j<p*q:= by
  have h:= Nat.mul_le_mul_left q (by omega : b+1≤p)
  rw [Nat.mul_succ,Nat.mul_comm q p] at h
  omega
variable {R : Type*} [AddCommMonoid R]
theorem sum_digits (p q : ℕ) (hq : 0<q) (f : ℕ→ R) :
    (∑ i∈range (p*q),f i) =
      ∑ ij ∈ range p ×ˢ range q, f (q*ij.1+ij.2):= by
  have he (k : ℕ) : q*(k/q)+k%q=k:= by rw [add_comm,Nat.mod_add_div]
  refine sum_bij (fun k _=> (k/q,k%q)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_product,mem_range] at hk ⊢
    exact ⟨(Nat.div_lt_iff_lt_mul hq).mpr hk,Nat.mod_lt _ hq⟩
  · intro k _ l _ hh
    rw [Prod.mk.injEq] at hh
    rw [←he k,←he l,hh.1,hh.2]
  · rintro ⟨b,j⟩ hj
    simp only [mem_product,mem_range] at hj
    refine ⟨q*b+j,mem_range.mpr (interior_bounds (by omega) hq hj.1 hj.2),?_⟩
    rw [add_comm,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt hj.2,zero_add,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj.2]
  · intro k hk
    rw [he]
theorem range_interior (q : ℕ) (hq : 0<q) (f : ℕ→R) :
    (∑ i∈range q,f i) = f 0 + ∑ i∈Ico 1 q,f i:= by
  obtain ⟨j,rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
  rw [sum_range_succ',sum_Ico_eq_sum_range]
  simp [add_comm]
theorem sum_interior_digits (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (f : ℕ→R) (h0 : f 0=0) :
    (∑ i∈Ico 1 (p*q),f i) =
      (∑ b∈range p,∑ j∈Ico 1 q,f (q*b+j)) +
        ∑ b∈Ico 1 p,f (q*b):= by
  have he:= sum_digits p q hq f
  rw [range_interior (p*q) (Nat.mul_pos hp hq),h0,zero_add,sum_product] at he
  simp_rw [range_interior q hq,add_zero,sum_add_distrib] at he
  rw [range_interior p hp] at he
  simpa [h0,add_comm] using he
section Signs
variable {K : Type*} [CommRing K]
theorem odd_radix_sign {q b j : ℕ} (hq : Odd q) :
    (-1:K)^(q*b+j)=(-1:K)^b*(-1:K)^j:= by
  obtain ⟨k,rfl⟩:= hq
  rw [pow_add,pow_mul,pow_succ,pow_mul]
  norm_num
theorem odd_reflect_sign {q i : ℕ} (hq : Odd q) (hi : i≤q) :
    (-1:K)^(q-i)=-((-1:K)^i):= by
  have h:= pow_add (-1:K) (q-i) i
  rw [Nat.sub_add_cancel hi] at h
  have hn : (-1:K)^q = -1:= by
    obtain ⟨k,rfl⟩:= hq
    rw [pow_succ,pow_mul]
    norm_num
  rw [hn] at h
  calc
    _ = (-1:K)^(q-i) * (-1:K)^(2*i):= by simp [pow_mul]
    _ = ((-1:K)^(q-i)*(-1:K)^i)*(-1:K)^i:= by rw [two_mul,pow_add,mul_assoc]
    _ = _:= by rw [←h,neg_one_mul]
end Signs
end Dty41
end

-- HarmonicDigits
section
namespace Dty7
open Finset Dty6 Dty19 Dty41
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def U (i : ℕ) : ℤ_[p]:=
  if h : ¬p∣i then ↑((unit_nat p i h).unit⁻¹) else 0
lemma u_zero {i : ℕ} (h : p∣i) : U p i=0:= dif_neg (not_not.mpr h)
@[simp] lemma u_z : U p 0=0:= u_zero p (dvd_zero _)
lemma u_mul {i : ℕ} (h : ¬p∣i) : (i:ℤ_[p])*U p i=1:= by
  rw [U,dif_pos h]
  let u : (ℤ_[p])ˣ:= (unit_nat p i h).unit
  have hu : (u:ℤ_[p])=(i:ℤ_[p]):= (unit_nat p i h).unit_spec
  change (i:ℤ_[p])*(↑u⁻¹:ℤ_[p])=1
  calc
    _ = (u:ℤ_[p])*(↑u⁻¹:ℤ_[p]):= congrArg (fun c : ℤ_[p]=> c*(↑u⁻¹:ℤ_[p])) hu.symm
    _ = 1:= Units.mul_inv _
lemma u_red (i : ℕ) : PadicInt.toZMod (U p i)= (i:ZMod p)⁻¹:= by
  by_cases h : p∣i
  · rw [u_zero p h,map_zero,(ZMod.natCast_eq_zero_iff i p).mpr h,inv_zero]
  · have he:= congrArg (PadicInt.toZMod (p:=p)) (u_mul p h)
    rw [map_mul,map_natCast,map_one] at he
    exact eq_inv_of_mul_eq_one_right he
def HS (n e : ℕ) : ℤ_[p]:= ∑ i∈range n, (U p i)^e
lemma hs_range (n e : ℕ) (hn : 0<n) (he : e≠0) :
    HS p n e=∑ i∈Ico 1 n, (U p i)^e:= by
  rw [HS,range_interior n hn,u_z,zero_pow he,zero_add]
lemma d_iff_zmod (x : ℤ_[p]) : D p 1 x ↔ PadicInt.toZMod x=0:= by
  rw [←RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  simp [D]
lemma hs_modp_base (e : ℕ) (he : e<p-1) : D p 1 (HS p p e):= by
  letI : NeZero p:= ⟨(Fact.out:p.Prime).ne_zero⟩
  rw [d_iff_zmod,HS,map_sum]
  simp_rw [map_pow,u_red]
  have hcast (i : Fin p) : (ZMod.finEquiv p) i=(i.val:ZMod p):= by
    cases p
    · exact False.elim (NeZero.ne 0 rfl)
    · exact (Fin.natCast_eq_mk i.isLt).symm
  calc
    (∑ i∈range p, (i:ZMod p)⁻¹ ^ e) =
      ∑ i : Fin p, (((ZMod.finEquiv p) i)⁻¹)^e:= by
        rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ=> (i:ZMod p)⁻¹ ^ e)]
        simp_rw [hcast]
    _ = ∑ x : ZMod p, (x⁻¹)^e:= Equiv.sum_comp (ZMod.finEquiv p).toEquiv (fun x : ZMod p=>x⁻¹^e)
    _ = ∑ x : ZMod p, x^e:= Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x : ZMod p=>x^e)
    _ = 0:= FiniteField.sum_pow_lt_card_sub_one _ _ (by simpa using he)
lemma shift_red (t i e : ℕ) (ht : p∣t) :
    PadicInt.toZMod ((U p (t+i))^e) = PadicInt.toZMod ((U p i)^e):= by
  simp [u_red,Nat.cast_add,(ZMod.natCast_eq_zero_iff t p).mpr ht]
lemma hs_modp_multiple (m e : ℕ) (he : e<p-1) : D p 1 (HS p (p*m) e):= by
  rw [d_iff_zmod,HS,mul_comm p m,sum_digits m p (Fact.out:p.Prime).pos,sum_product,map_sum]
  apply sum_eq_zero
  intro b hb
  rw [map_sum]
  simp_rw [shift_red p (p*b) _ e (dvd_mul_right p b)]
  have h:= (d_iff_zmod p (HS p p e)).mp (hs_modp_base p e he)
  simpa only [HS,map_sum] using h
lemma shift_nondiv {t i : ℕ} (ht : p∣t) : (¬p∣t+i) ↔ ¬p∣i:= by
  exact not_congr (Nat.dvd_add_right ht)
lemma minus_nondiv {q i : ℕ} (hqi : i ≤ q) (hq : p∣q) : (¬p∣q-i) ↔ ¬p∣i:= by
  constructor
  · intro h hi
    exact h (Nat.dvd_sub hq hi)
  · intro h hi
    have h' : p∣(q-i)+i:= by simpa [Nat.sub_add_cancel hqi] using hq
    exact h ((Nat.dvd_add_right hi).mp h')
theorem change2 (t i : ℕ) (ht : p∣t) :
    ∃ y : ℤ_[p], (U p (t+i))^2 - ((U p i)^2 - 2*(t:ℤ_[p])*(U p i)^3 +
      3*(t:ℤ_[p])^2*(U p i)^4) = (t:ℤ_[p])^3*y:= by
  by_cases hi : p∣i
  · refine ⟨0,?_⟩
    simp [u_zero p hi,u_zero p (dvd_add ht hi)]
  · have h1:= u_mul p hi
    have h2:= u_mul p ((shift_nondiv p ht).mpr hi)
    rw [Nat.cast_add,add_comm] at h2
    refine ⟨-(U p i)^3*(4+3*(t:ℤ_[p])*U p i)*(U p (t+i))^2,?_⟩
    rw [inv_ex2 (i:ℤ_[p]) (t:ℤ_[p]) _ _ h1 h2]
    ring
theorem refl1 (q i : ℕ) (hq : p∣q) (hi : i ≤ q) :
    ∃ y : ℤ_[p], U p (q-i)+(U p i)+(q:ℤ_[p])*(U p i)^2+
      (q:ℤ_[p])^2*(U p i)^3 = (q:ℤ_[p])^3*y:= by
  by_cases hd : p∣i
  · refine ⟨0,?_⟩
    simp [u_zero p hd,u_zero p (Nat.dvd_sub hq hd)]
  · have h1 : (-(i:ℤ_[p]))*(-U p i)=1:= by simpa using u_mul p hd
    have h2:= u_mul p ((minus_nondiv p hi hq).mpr hd)
    rw [Nat.cast_sub hi,sub_eq_add_neg,add_comm] at h2
    refine ⟨(U p i)^3*U p (q-i),?_⟩
    have he:= inv_ex1 (-(i:ℤ_[p])) (q:ℤ_[p]) (-U p i) (U p (q-i)) h1 h2
    linear_combination he
theorem refl3 (q i : ℕ) (hq : p∣q) (hi : i ≤ q) :
    ∃ y : ℤ_[p], (U p (q-i))^3+(U p i)^3+3*(q:ℤ_[p])*(U p i)^4 =
      (q:ℤ_[p])^2*y:= by
  by_cases hd : p∣i
  · refine ⟨0,?_⟩
    simp [u_zero p hd,u_zero p (Nat.dvd_sub hq hd)]
  · have h1 : (-(i:ℤ_[p]))*(-U p i)=1:= by simpa using u_mul p hd
    have h2:= u_mul p ((minus_nondiv p hi hq).mpr hd)
    rw [Nat.cast_sub hi,sub_eq_add_neg,add_comm] at h2
    refine ⟨(U p i)^2*(6-8*(q:ℤ_[p])*U p i+3*(q:ℤ_[p])^2*(U p i)^2)*(U p (q-i))^3,?_⟩
    have he:= inv_ex3 (-(i:ℤ_[p])) (q:ℤ_[p]) (-U p i) (U p (q-i)) h1 h2
    linear_combination he
end
end Dty7
end

-- WeightedPref
section
namespace Dty42
open Finset Dty73 Dty13 Dty6 Dty7
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def cp : ℤ_[p]→+* ℚ_[p]:= algebraMap _ _
theorem cp_inj : Function.Injective (cp p):= IsFractionRing.injective _ _
def Wnat (m i : ℕ) : ℕ→ℕ
  | 0=> ((m-1).choose i)^2*(m+i).choose i
  | 1=> (m.choose (i+1))*((m-1).choose i)*(m+i).choose i
  | 2=> (m.choose (i+1))^2*(m+i).choose i
  | 3=> (m.choose (i+1))^2*(m+i).choose (i+1)
  | _+4=> 0
def W (m i e : ℕ) : ℤ_[p]:= Wnat m i e
lemma wrat (m i e : ℕ) (hm : 0 < m) (hi : i < m) (he : e ≤ 3) :
    (Wnat m i e : ℚ) = ((m:ℚ)/(i+1:ℕ))^e * pref m i:= by
  interval_cases e
  · simp [Wnat,pref_binomial m hm i hi.le]
  · simpa [Wnat] using (powered_pref hm hi).1.symm
  · simpa [Wnat] using (powered_pref hm hi).2.1.symm
  · simpa [Wnat] using (powered_pref hm hi).2.2.symm
theorem weighted (m i e : ℕ) (hm : 0 < m) (hi : i < m) (he : e ≤ 3) :
    cp p (W p m i e)=((m:ℚ_[p])/(i+1:ℕ))^e*cp p (W p m i 0):= by
  have h:= congrArg (Rat.castHom ℚ_[p]) (wrat m i e hm hi he)
  have h0 : (Wnat m i 0:ℚ)=pref m i:= by simpa using wrat m i 0 hm hi (by decide)
  rw [←h0] at h
  simpa [cp,W] using h
lemma ratio_inverse (m i e : ℕ) (hm : 0 < m) (hi : i < m) (he : e ≤ 3) :
    cp p (W p m i e)=((i+1:ℕ):ℚ_[p])^(3-e)/(m:ℚ_[p])^(3-e)*cp p (W p m i 3):= by
  rw [weighted p m i 3 hm hi (by decide),weighted p m i e hm hi he]
  have hx : ((m:ℚ_[p])/(i+1:ℕ)) ≠ 0:= by
    apply div_ne_zero
    · exact_mod_cast (by omega : m≠0)
    · exact_mod_cast (Nat.succ_ne_zero i)
  have hy : (((i+1:ℕ):ℚ_[p])^(3-e)/(m:ℚ_[p])^(3-e))=
      (((m:ℚ_[p])/(i+1:ℕ))⁻¹)^(3-e):= by rw [inv_div,div_pow]
  rw [hy,inv_pow]
  let x : ℚ_[p]:= (m:ℚ_[p])/(i+1:ℕ)
  change x^e*cp p (W p m i 0) = (x^(3-e))⁻¹*(x^3*cp p (W p m i 0))
  have hEq : x^3=x^(3-e)*x^e:= by rw [←pow_add,Nat.sub_add_cancel he]
  conv_rhs=> rw [hEq, mul_assoc, ←mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx),one_mul]
def WS (m e : ℕ) : ℤ_[p]:= ∑ i∈range m,W p m i e
theorem weightsB (m : ℕ) : (B m : ℤ_[p])=1+WS p m 2+WS p m 3:= by
  unfold WS W B
  rw [sum_range_succ',Nat.cast_add]
  simp only [Nat.choose_zero_right,pow_one,mul_one,Nat.cast_one,Wnat,Nat.cast_sum,
    Nat.cast_mul,Nat.cast_pow]
  have h (i : ℕ) : (m.choose (i+1) : ℤ_[p])^2*((m+(i+1)).choose (i+1) : ℤ_[p]) =
      (m.choose (i+1) : ℤ_[p])^2*((m+i).choose i : ℤ_[p])+
      (m.choose (i+1) : ℤ_[p])^2*((m+i).choose (i+1) : ℤ_[p]):= by
    rw [show m+(i+1)=m+i+1 by omega,Nat.choose_succ_succ,Nat.cast_add,mul_add]
  rw [sum_congr rfl (fun i _=>h i),sum_add_distrib]
  ring
theorem weightsS1 (m : ℕ) (hm : 0 < m) : WS p m 1=1-WS p m 2+WS p m 3:= by
  have h:= congrArg (Rat.castHom ℚ_[p]) (telescoped hm)
  apply cp_inj p
  simp only [S, map_add, map_sub,map_sum,map_mul,map_pow,map_div₀,map_natCast,map_one] at h
  have t (e : ℕ) (he : e ≤ 3) :
      cp p (WS p m e) = ∑ i∈range m, ((m:ℚ_[p])/(i+1:ℕ))^e * (pref m i:ℚ_[p]):= by
    unfold WS
    rw [map_sum]
    apply sum_congr rfl
    intro i hi
    have hw:= congrArg (Rat.castHom ℚ_[p]) (wrat m i e hm (mem_range.mp hi) he)
    simpa [cp,W] using hw
  rw [map_add,map_sub,map_one,t 1 (by decide),t 2 (by decide),t 3 (by decide)]
  exact h
theorem sum_byparts (m : ℕ) (hm : 0 < m) :
    WS p m 1+2*WS p m 2=(B m:ℤ_[p]):= by
  rw [weightsB p m,weightsS1 p m hm]
  ring
lemma fact_nonzero (n : ℕ) (hn : 0 < n) :
    ∃ t u : ℕ, ¬p∣u ∧ n=p^t*u:=
  Nat.exists_eq_pow_mul_and_not_dvd (Nat.ne_of_gt hn) p (Fact.out:p.Prime).ne_one
lemma ratio_nat (a b t s : ℕ) (h : s ≤ t) (hb : ¬p∣b) :
    ((p^t*a:ℕ):ℚ_[p])/((p^s*b:ℕ):ℚ_[p]) =
      cp p ((p:ℤ_[p])^(t-s)*(a:ℤ_[p])*U p b):= by
  have h0 : (b:ℚ_[p])≠0:= by exact_mod_cast (fun h=> hb (h.symm ▸ dvd_zero p) : b≠0)
  have hu:= congrArg (cp p) (u_mul p hb)
  rw [map_mul,map_natCast,map_one] at hu
  have hu':= eq_inv_of_mul_eq_one_right hu
  simp only [Nat.cast_mul,Nat.cast_pow,map_mul,map_natCast,map_pow,hu']
  rw [show t=s+(t-s) by omega,pow_add]
  simp only [show s+(t-s)-s=t-s by omega]
  field_simp [h0,pow_ne_zero s (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero : (p:ℚ_[p])≠0)]
  <;> ring
lemma shallow_integrality (N J t s a b : ℕ) (hN : N=p^t*a) (hJ : J=p^s*b)
    (hle : s ≤ t) (hb : ¬p∣b) :
    ∃ x : ℤ_[p], ((N:ℚ_[p])/(J:ℚ_[p]))=cp p x ∧ D p (t-s) x:= by
  refine ⟨(p:ℤ_[p])^(t-s)*a*U p b,by rw [hN,hJ]; exact ratio_nat p a b t s hle hb,?_⟩
  exact (dvd_refl _).mul_right _ |>.mul_right _
theorem deep_weight (m i e : ℕ) (hm : 0 < m) (hi : i < m) (he : e ≤ 3)
    (u : ℤ_[p]) (hu : cp p u=((i+1:ℕ):ℚ_[p])/(m:ℚ_[p])) (hk : ℕ)
    (hD : D p hk u) : D p (hk*(3-e)) (W p m i e):= by
  have hw : W p m i e=u^(3-e)*W p m i 3:= by
    apply cp_inj p
    rw [map_mul,map_pow,hu,div_pow]
    exact ratio_inverse p m i e hm hi he
  rw [hw]
  exact (d_pow p hD).mul_right _
end
end Dty42
end

-- ParityBlocks
section
open Finset
namespace Dty101
variable {R : Type*} [CommRing R]
theorem antisymmetric_sum (h2 : IsUnit (2 : R)) {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α→ R) (g : α→ α)
    (hg : ∀ i ∈ s, g i ∈ s) (hi : ∀ i ∈ s, g (g i) = i)
    (hf : ∀ i ∈ s, f (g i) = -f i) : (∑ i ∈ s, f i) = 0:= by
  have h : (∑ i ∈ s, f (g i)) = ∑ i ∈ s, f i:= by
    exact sum_bij (fun i _=> g i) hg
      (fun a ha b hb hab=> by rw [← hi a ha, ← hi b hb, hab])
      (fun a ha=> ⟨g a, hg a ha, hi a ha⟩) (fun _ _=> rfl)
  have he : (∑ i ∈ s, f (g i)) = -(∑ i ∈ s, f i):= by
    simp_rw [← sum_neg_distrib]
    exact sum_congr rfl hf
  have hfin : (2:R)*(∑ i ∈ s, f i)=0:= by linear_combination -h+he
  exact h2.mul_left_cancel (by simpa using hfin)
end Dty101
end

-- MomentResidue
section
namespace Dty66
open Finset Dty101
variable {R : Type*} [CommRing R]
def V (B : ℕ→R) (p : ℕ) : R:= ∑ b∈range p, B b * B (p-1-b)
def C5 (B : ℕ→R) (b : ℕ) : R:= B b+2*B (b-1)
theorem ico_reflect_sum (f : ℕ→R) (p : ℕ) :
    (∑ b∈Ico 1 p,f (p-b))=∑ b∈Ico 1 p,f b:= by
  classical
  refine sum_bij (fun i _=> p-i) ?_ ?_ ?_ (by simp)
  · intro i hi
    simp only [mem_Ico] at hi ⊢
    omega
  · intro i hi j hj h
    simp only [mem_Ico] at hi hj
    omega
  · intro i hi
    simp only [mem_Ico] at hi
    exact ⟨p-i,mem_Ico.mpr (by omega),by omega⟩
theorem weighted_V (B : ℕ→R) (p : ℕ) :
    2*(∑ i∈range p, ((i:R)+1)*B i*B (p-1-i)) = ((p:R)+1)*V B p:= by
  let f (i:ℕ):= ((i:R)+1)*B i*B (p-1-i)
  have hrefl : (∑ i∈range p,f i) = ∑ i∈range p, ((p:R)-(i:R))*B i*B (p-1-i):= by
    classical
    refine sum_bij (fun i _=> p-1-i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_range] at hi ⊢
      omega
    · intro i hi j hj h
      rw [mem_range] at hi hj
      omega
    · intro i hi
      rw [mem_range] at hi
      exact ⟨p-1-i,mem_range.mpr (by omega),by omega⟩
    · intro i hi
      rw [mem_range] at hi
      unfold f
      rw [show p-1-(p-1-i)=i by omega]
      rw [Nat.cast_sub (by omega : i≤p-1),Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
      ring
  change 2*(∑ i∈range p,f i)=_
  rw [two_mul]
  nth_rw 2 [hrefl]
  rw [←sum_add_distrib,V,mul_sum]
  exact sum_congr rfl (fun i _=> by unfold f; ring)
theorem weighted_boundary (B : ℕ→R) (p : ℕ) (hp : 0<p) (h : (p:R)=0)
    (h2 : IsUnit (2:R)) :
    2*(∑ b∈Ico 1 p,(b:R)*B (b-1)*C5 B (p-b))=V B p:= by
  have hsplit :
      (∑ b∈Ico 1 p,(b:R)*B (b-1)*C5 B (p-b)) =
      (∑ b∈Ico 1 p,(b:R)*B (b-1)*B (p-b))+
      2*(∑ b∈Ico 1 p,(b:R)*B (b-1)*B (p-b-1)):= by
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro b _
    unfold C5
    ring
  have hzero : ∑ b∈Ico 1 p,(b:R)*B (b-1)*B (p-b-1)=0:= by
    apply antisymmetric_sum h2 (Ico 1 p) _ (fun b=>p-b)
    · intro b hb
      simp only [mem_Ico] at hb ⊢
      omega
    · intro b hb
      simp only [mem_Ico] at hb
      omega
    · intro b hb
      simp only [mem_Ico] at hb
      rw [show p-(p-b)=b by omega,Nat.cast_sub (by omega : b≤p),h]
      ring
  have hidx : (∑ b∈Ico 1 p,(b:R)*B (b-1)*B (p-b))=
      ∑ i∈range p,((i:R)+1)*B i*B (p-1-i):= by
    obtain ⟨k,rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
    rw [sum_Ico_eq_sum_range,sum_range_succ]
    have hw : ∑ x∈range (k+1-1),((1+x:ℕ):R)*B (1+x-1)*B (k+1-(1+x)) =
        ∑ i∈range k,((i:R)+1)*B i*B (k+1-1-i):= by
      have hk : k+1-1=k:= by omega
      simp only [hk]
      apply sum_congr rfl
      intro i _
      rw [show 1+i-1=i by omega,show k+1-(1+i)=k-i by omega]
      push_cast
      ring
    rw [hw,show (k+1:ℕ)=k+1 by rfl]
    push_cast at h ⊢
    rw [h,zero_mul,zero_mul,add_zero]
  rw [hsplit,hzero,mul_zero,add_zero,hidx,weighted_V,h,zero_add,one_mul]
theorem boundary_signed (p : ℕ) (hp : Odd p) (h2 : IsUnit (2:R))
    (W D F : ℕ→R) (hW : ∀ b∈Ico 1 p,W (p-b)=W b) :
    ∑ b∈Ico 1 p,(-1:R)^b*W b*(D b*F (p-b)+F b*D (p-b)) = 0:= by
  apply antisymmetric_sum h2 (Ico 1 p) _ (fun b=>p-b)
  · intros b hb; simp only [mem_Ico] at hb ⊢; omega
  · intros b hb; simp only [mem_Ico] at hb; omega
  · intro b hb
    have hbb:= mem_Ico.mp hb
    have hmul:= pow_add (-1:R) (p-b) b
    rw [Nat.sub_add_cancel (by omega),show (-1:R)^p = -1 by
      obtain ⟨i,rfl⟩:= hp; rw [pow_succ,pow_mul]; norm_num] at hmul
    have hs : (-1:R)^(p-b)=-(-1:R)^b:= by
      calc
        _ = (-1:R)^(p-b)*(-1:R)^(2*b):= by simp [pow_mul]
        _ = ((-1:R)^(p-b)*(-1:R)^b)*(-1:R)^b:= by rw [two_mul,pow_add,mul_assoc]
        _ = _:= by rw [←hmul,neg_one_mul]
    rw [hs,hW b hb,show p-(p-b)=b by omega]
    ring
end Dty66
end

-- HarmonicGain
section
namespace Dty43
open Finset Dty6 Dty19 Dty7 Dty41
open Dty66
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def Hshift (t n e : ℕ) : ℤ_[p]:= ∑ i∈range n, U p (t+i)^e
theorem split_H (q m e : ℕ) (hq : 0 < q) :
    HS p (q*m) e=∑ j∈range m,Hshift p (q*j) q e:= by
  rw [HS,mul_comm q m,sum_digits m q hq,sum_product]
  rfl
theorem H4_zero (q : ℕ) (hq : p∣q) (hp7 : 7 ≤ p) : D p 1 (HS p q 4):= by
  obtain ⟨m,rfl⟩:= hq
  exact hs_modp_multiple p m 4 (by omega)
theorem H2_zero (q : ℕ) (hq : p∣q) (hp7 : 7 ≤ p) : D p 1 (HS p q 2):= by
  obtain ⟨m,rfl⟩:= hq
  exact hs_modp_multiple p m 2 (by omega)
lemma two_unit (hp7 : 7 ≤ p) : IsUnit (2:ℤ_[p]):= by
  exact unit_nat p 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
theorem reflect_H3 (q s : ℕ) (hq : 0 < q) (hdiv : p∣q) (hs : p^s∣q) :
    D p (s*2) (2*HS p q 3+3*(q:ℤ_[p])*HS p q 4):= by
  let f (i : ℕ):= (U p (q-i))^3+(U p i)^3+3*(q:ℤ_[p])*(U p i)^4
  have he : D p (s*2) (∑ i∈Ico 1 q,f i):= by
    apply d_sum
    intro i hi
    obtain ⟨z,hz⟩:= refl3 p q i hdiv (mem_Ico.mp hi).2.le
    change D p (s*2) ((U p (q-i))^3+(U p i)^3+3*(q:ℤ_[p])*(U p i)^4)
    rw [hz]
    exact (d_pow p (n:=2) (d_cast p s q hs)).mul_right z
  simp only [f,sum_add_distrib,←mul_sum] at he
  rw [ico_reflect_sum (fun i=>U p i^3) q,←hs_range p q 3 hq (by decide),←hs_range p q 4 hq (by decide)] at he
  rwa [two_mul]
theorem H3_two (q : ℕ) (hq : 0 < q) (hpq : p∣q) (hp7 : 7 ≤ p) :
    D p 2 (HS p q 3):= by
  have he:= reflect_H3 p q 1 hq hpq (by simpa using hpq)
  have hm:= (d_mul p (d_cast p 1 q (by simpa using hpq)) (H4_zero p q hpq hp7)).mul_left 3
  have hz : D p 2 (3*(q:ℤ_[p])*HS p q 4):= by simpa only [←mul_assoc, Nat.reduceAdd] using hm
  apply d_cancel_unit p 2 (two_unit p hp7)
  have his:= dvd_sub he hz
  rwa [add_sub_cancel_right] at his
theorem reflect_H1 (q s : ℕ) (hq : 0 < q) (hdiv : p∣q) (hs : p^s∣q)
    (hs0 : 1 ≤ s) (hp7 : 7 ≤ p) :
    D p (2*s+1) (2*HS p q 1+(q:ℤ_[p])*HS p q 2):= by
  let f (i : ℕ):= U p (q-i)+U p i+(q:ℤ_[p])*(U p i)^2+(q:ℤ_[p])^2*(U p i)^3
  have he : D p (2*s+1) (∑ i∈Ico 1 q,f i):= by
    apply d_sum
    intro i hi
    obtain ⟨z,hz⟩:= refl1 p q i hdiv (mem_Ico.mp hi).2.le
    change D p (2*s+1) (U p (q-i)+U p i+(q:ℤ_[p])*(U p i)^2+(q:ℤ_[p])^2*(U p i)^3)
    rw [hz]
    exact (d_mono p (by omega : 2*s+1 ≤ s*3) (d_pow p (n:=3) (d_cast p s q hs))).mul_right z
  simp only [f,sum_add_distrib,←mul_sum] at he
  have ht : HS p q 1=∑ i∈Ico 1 q,U p i:= by simpa only [pow_one] using hs_range p q 1 hq (by decide)
  rw [ico_reflect_sum (U p) q,←ht,←hs_range p q 2 hq (by decide),
    ←hs_range p q 3 hq (by decide)] at he
  have hm:= d_mul p (d_pow p (n:=2) (d_cast p s q hs)) (H3_two p q hq hdiv hp7)
  have hz:= dvd_sub he (d_mono p (by omega : 2*s+1 ≤ s*2+2) hm)
  rw [add_sub_cancel_right] at hz
  simpa only [two_mul] using hz
theorem H2_shift (q t s : ℕ) (hq : 0 < q) (hpq : p∣q) (ht : p^s∣t)
    (hs : 1 ≤ s) (hp7 : 7 ≤ p) :
    D p (s+2) (Hshift p t q 2-HS p q 2):= by
  have hpt : p∣t:= (by simpa using (pow_dvd_pow p hs).trans ht : p∣t)
  have he : D p (s+2) (∑ i∈range q, ((U p (t+i))^2 -
      ((U p i)^2-2*(t:ℤ_[p])*(U p i)^3+3*(t:ℤ_[p])^2*(U p i)^4))):= by
    apply d_sum
    intro i hi
    obtain ⟨z,hz⟩:= change2 p t i hpt
    rw [hz]
    exact (d_mono p (by omega : s+2 ≤ s*3) (d_pow p (n:=3) (d_cast p s t ht))).mul_right z
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum] at he
  change D p (s+2) (Hshift p t q 2 -
    (HS p q 2-2*(t:ℤ_[p])*HS p q 3+3*(t:ℤ_[p])^2*HS p q 4)) at he
  have h3:= (d_mul p (d_cast p s t ht) (H3_two p q hq hpq hp7)).mul_left 2
  have h4:= (d_mul p (d_pow p (n:=2) (d_cast p s t ht)) (H4_zero p q hpq hp7)).mul_left 3
  have h3' : D p (s+2) (2*(t:ℤ_[p])*HS p q 3):= by simpa only [←mul_assoc] using h3
  have h4' : D p (s+2) (3*(t:ℤ_[p])^2*HS p q 4):= by
    simpa only [←mul_assoc] using d_mono p (by omega : s+2 ≤ s*2+1) h4
  have hh:= dvd_add (dvd_sub he h3') h4'
  convert hh using 1 <;> ring
theorem H2_block (q m s : ℕ) (hq : 0 < q) (hpq : p^s∣q) (hs : 1 ≤ s) (hp7 : 7 ≤ p) :
    D p (s+2) (HS p (q*m) 2-(m:ℤ_[p])*HS p q 2):= by
  rw [split_H p q m 2 hq]
  have he : (m:ℤ_[p])*HS p q 2=∑ _j∈range m, HS p q 2:= by
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [he,←sum_sub_distrib]
  apply d_sum
  intro b hb
  exact H2_shift p q (q*b) s hq
    (by simpa using (pow_dvd_pow p hs).trans hpq) (dvd_mul_of_dvd_left hpq _) hs hp7
theorem H2_powers (s : ℕ) (hs : 1 ≤ s) (hp7 : 7 ≤ p) :
    D p (s+1) (HS p (p^s) 2-(p:ℤ_[p])^(s-1)*HS p p 2):= by
  induction s with
  | zero=> omega
  | succ s ih=>
    by_cases h : s=0
    · subst s; simp [D]
    · have he:= H2_block p (p^s) p s (pow_pos (Fact.out:p.Prime).pos _) (dvd_refl _)
        (by omega) hp7
      have hw:= d_mul p (k:=1) (by simp [D] : D p 1 (p:ℤ_[p])) (ih (by omega))
      rw [show 1+(s+1)=s+2 by omega] at hw
      have hv:= dvd_add he hw
      rw [←pow_succ] at hv
      convert hv using 1
      rw [show s+1-1=s by omega]
      rw [show (p:ℤ_[p])^s=(p:ℤ_[p])*(p:ℤ_[p])^(s-1) by
        rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ s)]]
      ring
theorem H2_at_multiple (s m : ℕ) (hs : 1 ≤ s) (hp7 : 7 ≤ p) :
    D p (s+1) (HS p (p^s*m) 2-(m:ℤ_[p])*((p:ℤ_[p])^(s-1)*HS p p 2)):= by
  have he:= d_mono p (by omega : s+1 ≤ s+2) (H2_block p (p^s) m s
    (pow_pos (Fact.out:p.Prime).pos _) (dvd_refl _) hs hp7)
  have hh:= (H2_powers p s hs hp7).mul_left (m:ℤ_[p])
  have hsum:= dvd_add he hh
  convert hsum using 1 <;> ring
theorem lambda_exists (hp7 : 7 ≤ p) : ∃ l : ℤ_[p], HS p p 2=2*(p:ℤ_[p])*l:= by
  obtain ⟨w,hw⟩:= H2_zero p p (dvd_refl _) hp7
  obtain ⟨u,hu⟩:= two_unit p hp7
  refine ⟨(↑u⁻¹:ℤ_[p])*w,?_⟩
  calc
    _ = (p:ℤ_[p])*w:= by simpa only [pow_one] using hw
    _ = (p:ℤ_[p])*((u:ℤ_[p])*(↑u⁻¹:ℤ_[p]))*w:= by rw [Units.mul_inv,mul_one]
    _ = _:= by rw [hu]; ring
theorem H2_lambda (s m : ℕ) (hs : 1 ≤ s) (hp7 : 7 ≤ p) (l : ℤ_[p])
    (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    D p (s+1) (HS p (p^s*m) 2-2*l*((p^s*m:ℕ):ℤ_[p])):= by
  have h:= H2_at_multiple p s m hs hp7
  rw [hl] at h
  push_cast
  rw [show (p:ℤ_[p])^s=(p:ℤ_[p])*(p:ℤ_[p])^(s-1) by
    rw [←pow_succ',Nat.sub_add_cancel hs]]
  convert h using 1 <;> ring
theorem H1_lambda (s m : ℕ) (hs : 1 ≤ s) (hm : 0 < m) (hp7 : 7 ≤ p) (l : ℤ_[p])
    (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    D p (2*s+1) (HS p (p^s*m) 1+l*((p^s*m:ℕ):ℤ_[p])^2):= by
  let q:= p^s*m
  have hq : 0 < q:= Nat.mul_pos (pow_pos (Fact.out:p.Prime).pos _) hm
  have hds : p^s∣q:= dvd_mul_right _ _
  have hd1 : p∣q:= by simpa using (pow_dvd_pow p hs).trans hds
  have h1:= reflect_H1 p q s hq hd1 hds hs hp7
  have h2:= d_mul p (d_cast p s q hds) (H2_lambda p s m hs hp7 l hl)
  have hS : s+(s+1)=2*s+1:= by omega
  rw [hS] at h2
  have hh:= dvd_sub h1 h2
  apply d_cancel_unit p (2*s+1) (two_unit p hp7)
  convert hh using 1 <;> change _ = _ <;> ring
end
end Dty43
end

-- UnitTaylor
section
open Finset
open scoped BigOperators
namespace Dty86
variable {R : Type*} [CommRing R]
def Q (X y : R) : R:= (1-X*y)^2*(1+X*y)
def E6 (X a b c : R) : R:=
  6 - 6*X*a + 3*X^2*(a^2-3*b) + X^3*(-a^3+9*a*b-2*c)
def rem6 (X a b c y : R) : R:=
  X^2*(-a^3*y^3+9*a*b*y^3-2*c*y^3) +
    X*(a^3*y^2+3*a^2*y^3-9*a*b*y^2-9*b*y^3+2*c*y^2) +
    a^3*y-3*a^2*y^2-9*a*b*y-6*a*y^3+9*b*y^2+2*c*y
theorem step6 (X a b c y : R) :
    E6 X a b c * Q X y - E6 X (a+y) (b+y^2) (c+y^3) = X^4 * rem6 X a b c y:= by
  unfold E6 Q rem6
  ring
theorem finite_cubic {ι : Type*} (X : R) (s : Finset ι) (f : ι→ R) :
    ∃ z : R, 6*(∏ i∈s, Q X (f i)) -
      E6 X (∑ i∈s, f i) (∑ i∈s, (f i)^2) (∑ i∈s, (f i)^3) = X^4*z:= by
  classical
  induction s using Finset.induction_on with
  | empty=>
    exact ⟨0,by simp [E6]⟩
  | insert y s hy ih=>
    obtain ⟨z,hz⟩:= ih
    let a:= ∑ i∈s, f i
    let b:= ∑ i∈s, (f i)^2
    let c:= ∑ i∈s, (f i)^3
    let P:= ∏ i∈s, Q X (f i)
    refine ⟨z*Q X (f y)+rem6 X a b c (f y),?_⟩
    simp only [prod_insert hy,sum_insert hy]
    change 6*(Q X (f y)*P) - E6 X (f y+a) ((f y)^2+b) ((f y)^3+c) = _
    rw [add_comm (f y) a,add_comm ((f y)^2) b,add_comm ((f y)^3) c]
    let E:= E6 X a b c
    let E':= E6 X (a+f y) (b+(f y)^2) (c+(f y)^3)
    have h1 : 6*P-E = X^4*z:= hz
    have h2 : E*Q X (f y)-E' = X^4*rem6 X a b c (f y):= step6 X a b c (f y)
    change 6*(Q X (f y)*P)-E' = _
    linear_combination (Q X (f y))*h1+h2
theorem finite_linear {ι : Type*} (X : R) (s : Finset ι) (f : ι→ R) :
    ∃ z : R, (∏ i∈s, Q X (f i)) -(1-X*(∑ i∈s, f i)) = X^2*z:= by
  classical
  induction s using Finset.induction_on with
  | empty=> exact ⟨0,by simp⟩
  | insert y s hy ih=>
    obtain ⟨z,hz⟩:= ih
    let a:= ∑ i∈s, f i
    let Y:= f y
    refine ⟨z*Q X Y+X^2*(-a*Y^3)+X*(a*Y^2+Y^3)+a*Y-Y^2,?_⟩
    simp only [prod_insert hy,sum_insert hy]
    unfold Q at hz ⊢
    change (1-X*Y)^2*(1+X*Y)*(∏ i∈s,(1-X*f i)^2*(1+X*f i))-(1-X*(Y+a)) = _
    linear_combination ((1-X*Y)^2*(1+X*Y))*hz
end Dty86
end

-- UnitPrefixJet
section
namespace Dty87
open Finset Dty6 Dty19 Dty7 Dty43
  Dty86
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def unitProd (X : ℤ_[p]) (q : ℕ) : ℤ_[p]:= ∏ i∈range q, Q X (U p i)
lemma base_H1 (s m : ℕ) (hs : 1 ≤ s) (hm : 0 < m) (hp7 : 7 ≤ p) (l : ℤ_[p])
    (hl : HS p p 2=2*(p:ℤ_[p])*l) : D p (2*s) (HS p (p^s*m) 1):= by
  have hq:= d_cast p s (p^s*m) (dvd_mul_right _ _)
  have hq2:= d_pow p (n:=2) hq
  have h:= d_mono p (by omega : 2*s ≤ 2*s+1) (H1_lambda p s m hs hm hp7 l hl)
  have h' : D p (2*s) (l*((p^s*m:ℕ):ℤ_[p])^2):=
    (d_mono p (by omega : 2*s ≤ s*2) hq2).mul_left _
  exact (by simpa only [add_sub_cancel_right] using dvd_sub h h')
lemma base_H2 (s m : ℕ) (hs : 1 ≤ s) (hp7 : 7 ≤ p) (l : ℤ_[p])
    (hl : HS p p 2=2*(p:ℤ_[p])*l) : D p s (HS p (p^s*m) 2):= by
  have hq:= d_cast p s (p^s*m) (dvd_mul_right _ _)
  have h:= d_mono p (by omega : s ≤ s+1) (H2_lambda p s m hs hp7 l hl)
  simpa only [sub_add_cancel] using dvd_add h (hq.mul_left (2*l))
lemma six_unit (hp7 : 7 ≤ p) : IsUnit (6:ℤ_[p]):= by
  exact unit_nat p 6 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
theorem unit_jet (t s m k : ℕ) (ht : 1 ≤ t) (hs : 1 ≤ s) (hm : 0 < m) (hp7 : 7 ≤ p)
    (hk4 : k ≤ 4*t) (hk1 : k ≤ t+2*s+1) (hk2 : k ≤ 2*t+s+1) (hk3 : k ≤ 3*t+1)
    (X l : ℤ_[p]) (hX : D p t X) (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    D p k (unitProd p X (p^s*m) - (1+l*X*((p^s*m:ℕ):ℤ_[p])^2-
      3*l*X^2*((p^s*m:ℕ):ℤ_[p]))):= by
  let q:= p^s*m
  let z : ℤ_[p]:= (q:ℕ)
  let a:= HS p q 1
  let b:= HS p q 2
  let c:= HS p q 3
  have ha : D p (2*s) a:= base_H1 p s m hs hm hp7 l hl
  have hb : D p s b:= base_H2 p s m hs hp7 l hl
  have hc : D p 2 c:= H3_two p q (Nat.mul_pos (pow_pos (Fact.out:p.Prime).pos _) hm)
    (dvd_mul_of_dvd_left (by simpa using pow_dvd_pow p hs) m) hp7
  have hX2:= d_pow p (n:=2) hX
  have hX3:= d_pow p (n:=3) hX
  have hlin : D p k (X*(a+l*z^2)):=
    d_mono p (by omega) (d_mul p hX (H1_lambda p s m hs hm hp7 l hl))
  have hquad : D p k (X^2*(b-2*l*z)):=
    d_mono p (by omega) (d_mul p hX2 (H2_lambda p s m hs hp7 l hl))
  have hsquare : D p k (X^2*a^2):=
    d_mono p (by omega) (d_mul p hX2 (d_pow p (n:=2) ha))
  have hcube : D p k (X^3*a^3):=
    d_mono p (by omega) (d_mul p hX3 (d_pow p (n:=3) ha))
  have hcross : D p k (X^3*(a*b)):=
    d_mono p (by omega) (d_mul p hX3 (d_mul p ha hb))
  have hthird : D p k (X^3*c):= d_mono p (by omega) (d_mul p hX3 hc)
  have hcore : D p k (E6 X a b c-6*(1+l*X*z^2-3*l*X^2*z)):= by
    have he:= dvd_add (dvd_add (dvd_add (dvd_add (dvd_add
      (hlin.mul_left (-6)) (hquad.mul_left (-9))) (hsquare.mul_left 3))
      (hcube.mul_left (-1))) (hcross.mul_left 9)) (hthird.mul_left (-2))
    convert he using 1
    unfold E6
    ring
  obtain ⟨R,hR⟩:= finite_cubic X (range q) (U p)
  have hR' : D p k (6*unitProd p X q-E6 X a b c):= by
    have he : 6*unitProd p X q-E6 X a b c=X^4*R:= by simpa only [unitProd,a,b,c,HS,pow_one] using hR
    rw [he]
    exact (d_mono p (by omega) (d_pow p (n:=4) hX)).mul_right R
  apply d_cancel_unit p k (six_unit p hp7)
  convert dvd_add hR' hcore using 1
  change 6*(unitProd p X q-(1+l*X*z^2-3*l*X^2*z))= _
  ring
theorem unit_shallow (t s m : ℕ) (ht : 1 ≤ t) (hs : 1 ≤ s) (hST : s ≤ t)
    (hm : 0 < m) (hp7 : 7 ≤ p) (X l : ℤ_[p]) (hX : D p t X)
    (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    D p (t+2*s+1) (unitProd p X (p^s*m) - (1+l*X*((p^s*m:ℕ):ℤ_[p])^2-
      3*l*X^2*((p^s*m:ℕ):ℤ_[p]))):=
  unit_jet p t s m _ ht hs hm hp7 (by omega) (by omega) (by omega) (by omega) X l hX hl
theorem unit_deep (t s m : ℕ) (ht : 1 ≤ t) (hs : 1 ≤ s) (hTS : t < s)
    (hm : 0 < m) (hp7 : 7 ≤ p) (X l : ℤ_[p]) (hX : D p t X)
    (hl : HS p p 2=2*(p:ℤ_[p])*l) : D p (3*t+1) (unitProd p X (p^s*m)-1):= by
  let z : ℤ_[p]:= ((p^s*m:ℕ):ℤ_[p])
  have hz : D p s z:= d_cast p s _ (dvd_mul_right _ _)
  have he:= unit_jet p t s m (3*t+1) ht hs hm hp7 (by omega) (by omega) (by omega)
    (by omega) X l hX hl
  have h1:= d_mono p (by omega : 3*t+1 ≤ t+s*2) (d_mul p hX (d_pow p (n:=2) hz))
  have h2:= d_mono p (by omega : 3*t+1 ≤ t*2+s) (d_mul p (d_pow p (n:=2) hX) hz)
  have h:= dvd_add he (dvd_sub (h1.mul_left l) (h2.mul_left (3*l)))
  convert h using 1
  change unitProd p X (p^s*m)-1=
    unitProd p X (p^s*m)-(1+l*X*z^2-3*l*X^2*z)+(l*(X*z^2)-3*l*(X^2*z))
  ring
end
end Dty87
end

-- HarmonicTriangle
section
open Finset
open scoped BigOperators
namespace Dty30
def I (n : ℕ) : Finset ℕ:= Ico 1 n
def T (n : ℕ) : Finset (ℕ × ℕ):=
  ((I n) ×ˢ (I n)).filter fun z=> z.1+z.2<n
def L (n : ℕ) : Finset (ℕ × ℕ):=
  ((I n) ×ˢ (I n)).filter fun z=> z.1<z.2
def third (n : ℕ) (z : ℕ × ℕ) : ℕ:= n-(z.1+z.2)
theorem mem_T {n : ℕ} {z : ℕ × ℕ} :
    z ∈ T n ↔ 0<z.1 ∧ 0<z.2 ∧ z.1+z.2<n:= by
  simp only [T,I,mem_filter,mem_product,mem_Ico,Nat.one_le_iff_ne_zero,
    ← Nat.pos_iff_ne_zero]
  omega
theorem mem_L {n : ℕ} {z : ℕ × ℕ} : z ∈ L n ↔ 0<z.1 ∧ z.1<z.2 ∧ z.2<n:= by
  simp only [L,I,mem_filter,mem_product,mem_Ico,Nat.one_le_iff_ne_zero,
    ← Nat.pos_iff_ne_zero]
  omega
theorem third_pos {n : ℕ} {z : ℕ × ℕ} (hz : z ∈ T n) : 0<third n z:= by
  have h:= mem_T.mp hz
  unfold third
  omega
theorem swap_T (n : ℕ) (f : ℕ × ℕ→ ℚ) :
    (∑ z ∈ T n, f (z.2,z.1)) = ∑ z ∈ T n, f z:= by
  classical
  refine sum_bij (fun z _=> (z.2,z.1)) ?_ ?_ ?_ (by simp)
  · intro z hz
    obtain ⟨ha,hb,h⟩:= mem_T.mp hz
    exact mem_T.mpr ⟨hb, ha, by omega⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
    simp_all
  · intro z hz
    obtain ⟨ha,hb,h⟩:= mem_T.mp hz
    exact ⟨(z.2,z.1), mem_T.mpr ⟨hb,ha,by omega⟩, by simp⟩
theorem cycle_T (n : ℕ) (f : ℕ × ℕ→ ℚ) :
    (∑ z ∈ T n, f (z.2,third n z)) = ∑ z ∈ T n, f z:= by
  classical
  refine sum_bij (fun z _=> (z.2,third n z)) ?_ ?_ ?_ (by simp)
  · intro z hz
    obtain ⟨ha,hb,h⟩:= mem_T.mp hz
    exact mem_T.mpr ⟨hb,third_pos hz,by simp [third]; omega⟩
  · rintro ⟨a,b⟩ hz ⟨c,d⟩ hu he
    have h:= mem_T.mp hz
    have h':= mem_T.mp hu
    simp only [third,Prod.mk.injEq] at he
    simp only [Prod.mk.injEq]
    omega
  · intro z hz
    obtain ⟨ha,hb,h⟩:= mem_T.mp hz
    refine ⟨(third n z,z.1),mem_T.mpr ⟨third_pos hz,ha,by simp [third]; omega⟩,?_⟩
    apply Prod.ext
    · rfl
    · change n - ((n - (z.1 + z.2)) + z.1) = z.2
      omega
theorem triangle_reindex (n : ℕ) (f : ℕ × ℕ→ ℚ) :
    (∑ z ∈ T n, f (z.1,z.1+z.2)) = ∑ z ∈ L n, f z:= by
  classical
  refine sum_bij (fun z _=> (z.1,z.1+z.2)) ?_ ?_ ?_ (by simp)
  · intro z hz
    have h:= mem_T.mp hz
    exact mem_L.mpr ⟨h.1,by omega,h.2.2⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
    simp only [Prod.mk.injEq] at he ⊢
    omega
  · intro z hz
    have h:= mem_L.mp hz
    refine ⟨(z.1,z.2-z.1),mem_T.mpr ⟨h.1,by omega,by simp; omega⟩,?_⟩
    apply Prod.ext
    · rfl
    · change z.1 + (z.2-z.1) = z.2
      omega
noncomputable def Z (n : ℕ) : ℚ:=
  ∑ z ∈ T n, 1/((z.1:ℚ)*z.2*third n z)
noncomputable def E (n : ℕ) : ℚ:=
  ∑ z ∈ T n, 1/((z.1:ℚ)*z.2)
noncomputable def U (n : ℕ) : ℚ:=
  ∑ z ∈ L n, 1/((z.1:ℚ)*(z.2:ℚ)^2)
noncomputable def R (n : ℕ) : ℚ:=
  ∑ z ∈ T n, 1/((z.1:ℚ)*third n z*((z.1:ℚ)+z.2)^2)
theorem triple_cyclic (n : ℕ) : (n:ℚ)*Z n = 3*E n:= by
  classical
  have hstep (z : ℕ × ℕ) (hz : z ∈ T n) :
      (n:ℚ)*(1/((z.1:ℚ)*z.2*third n z)) =
        1/((z.1:ℚ)*z.2)+1/((z.2:ℚ)*third n z)+1/((third n z:ℚ)*z.1):= by
    obtain ⟨ha,hb,hs⟩:= mem_T.mp hz
    have hc:= third_pos hz
    have he : z.1+z.2+third n z=n:= by simp [third]; omega
    have he':= congrArg (fun k : ℕ=> (k:ℚ)) he
    push_cast at he'
    field_simp [show (z.1:ℚ)≠0 by positivity, show (z.2:ℚ)≠0 by positivity,
      show (third n z:ℚ)≠0 by positivity]
    linarith only [he']
  have hcycle:= cycle_T n (fun z=> 1/((z.1:ℚ)*z.2))
  have hswap:= swap_T n (fun z=> 1/((third n z:ℚ)*z.1))
  have hs : (∑ z ∈ T n, 1/((third n z:ℚ)*z.1)) = ∑ z ∈ T n, 1/((z.2:ℚ)*third n z):= by
    rw [←hswap]
    refine sum_congr rfl fun z _=> ?_
    simp [third,Nat.add_comm,mul_comm]
  unfold Z E
  rw [mul_sum, sum_congr rfl hstep, sum_add_distrib, sum_add_distrib, hs]
  change _ + _ + _ = _
  have hc : (∑ z ∈ T n, 1/((z.2:ℚ)*third n z)) = E n:= hcycle
  rw [hc]
  unfold E
  ring
theorem triangle_double (n : ℕ) : E n = 2*(∑ z ∈ L n, 1/((z.1:ℚ)*z.2)):= by
  classical
  have hterm (z : ℕ × ℕ) (hz : z∈T n) :
      (1/((z.1:ℚ)*z.2)) = 1/((z.1:ℚ)*((z.1:ℚ)+z.2))+1/((z.2:ℚ)*((z.1:ℚ)+z.2)):= by
    obtain ⟨ha,hb,_⟩:= mem_T.mp hz
    field_simp [show (z.1:ℚ)≠0 by positivity, show (z.2:ℚ)≠0 by positivity,
      show (z.1:ℚ)+z.2≠0 by positivity] <;> ring
  unfold E
  rw [sum_congr rfl hterm,sum_add_distrib]
  have hh:= swap_T n (fun z=> 1/((z.1:ℚ)*((z.1:ℚ)+z.2)))
  have heq : (∑ z ∈ T n, 1/((z.2:ℚ)*((z.1:ℚ)+z.2))) =
      ∑ z ∈ T n, 1/((z.1:ℚ)*((z.1:ℚ)+z.2)):= by
    simpa only [add_comm] using hh
  rw [heq]
  have he:= triangle_reindex n (fun z=> 1/((z.1:ℚ)*z.2))
  push_cast at he
  rw [he]
  ring
theorem triple_cross (n : ℕ) : Z n + 2*U n = 2*(n:ℚ)*R n:= by
  classical
  let V (z : ℕ × ℕ) : ℚ:= 1/((z.1:ℚ)*third n z*((z.1:ℚ)+z.2))
  have hpart (z : ℕ × ℕ) (hz : z∈T n) :
      1/((z.1:ℚ)*z.2*third n z) = V z + V (z.2,z.1):= by
    obtain ⟨ha,hb,_⟩:= mem_T.mp hz
    have hc:= third_pos hz
    have he : third n (z.2,z.1) = third n z:= by simp [third,Nat.add_comm]
    dsimp only [V]
    rw [he, add_comm (z.2:ℚ) (z.1:ℚ)]
    field_simp [show (z.1:ℚ)≠0 by positivity, show (z.2:ℚ)≠0 by positivity,
      show (third n z:ℚ)≠0 by positivity, show (z.1:ℚ)+z.2≠0 by positivity] <;> ring
  have hz : Z n = 2*(∑ z ∈ T n, V z):= by
    unfold Z
    rw [sum_congr rfl hpart, sum_add_distrib, swap_T]
    ring
  have hu:= triangle_reindex n (fun z=> 1/((z.1:ℚ)*(z.2:ℚ)^2))
  push_cast at hu
  unfold U R
  rw [hz, ←hu, ←mul_add, ←sum_add_distrib, mul_assoc (2 : ℚ) (n : ℚ)]
  apply congrArg (fun y : ℚ=> 2*y)
  rw [mul_sum]
  refine sum_congr rfl fun z hz=> ?_
  obtain ⟨ha,hb,hs⟩:= mem_T.mp hz
  have hc:= third_pos hz
  have he : z.1+z.2+third n z=n:= by simp [third]; omega
  have he':= congrArg (fun k : ℕ=> (k:ℚ)) he
  push_cast at he'
  dsimp [V]
  field_simp [show (z.1:ℚ)≠0 by positivity, show (third n z:ℚ)≠0 by positivity,
    show (z.1:ℚ)+z.2≠0 by positivity]
  linarith only [he']
noncomputable def H (n k : ℕ) : ℚ:= ∑ a ∈ I n, (a : ℚ)⁻¹ ^ k
theorem H_square (n : ℕ) :
    (H n 1)^2 - H n 2 = 2*(∑ z ∈ L n, 1/((z.1:ℚ)*z.2)):= by
  classical
  let f : ℕ × ℕ→ ℚ:= fun z=> 1/((z.1:ℚ)*z.2)
  let S:= I n ×ˢ I n
  have hfac : (H n 1)^2 = ∑ z ∈ S, f z:= by
    unfold H
    rw [pow_two, Finset.sum_mul, Finset.sum_product]
    refine sum_congr rfl fun a _=> ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun b _=> by simp [f,one_div,mul_comm]
  have hsym : (∑ z ∈ S.filter (fun z=> z.2<z.1), f z) = ∑ z ∈ L n, f z:= by
    refine sum_bij (fun z _=> (z.2,z.1)) ?_ ?_ ?_ ?_
    · intro z hz
      simpa [S,L,mem_filter,mem_product,and_comm] using hz
    · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
      simp_all
    · intro z hz
      refine ⟨(z.2,z.1), ?_, by simp⟩
      simpa [S,L,mem_filter,mem_product,and_comm] using hz
    · intro z _
      simp [f,mul_comm]
  have hdiag : (∑ z ∈ S.filter (fun z=> z.1=z.2), f z) = H n 2:= by
    unfold H
    refine sum_bij (fun z _=> z.1) ?_ ?_ ?_ ?_
    · intro z hz
      exact ((mem_product.mp (mem_filter.mp hz).1).1)
    · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc h
      have aeq:= (mem_filter.mp ha).2
      have ceq:= (mem_filter.mp hc).2
      simpa using (show a=c ∧ b=d by exact ⟨h, aeq.symm.trans (h.trans ceq)⟩)
    · intro z hz
      exact ⟨(z,z),mem_filter.mpr ⟨mem_product.mpr ⟨hz,hz⟩,rfl⟩,rfl⟩
    · intro z hz
      have he:= (mem_filter.mp hz).2
      simp [f,← he,pow_two,one_div]
  have hpoint (z : ℕ × ℕ) :
      f z = (if z.1<z.2 then f z else 0) + (if z.1=z.2 then f z else 0) +
        (if z.2<z.1 then f z else 0):= by
    rcases lt_trichotomy z.1 z.2 with h|h|h
    · simp [h,h.ne,h.not_gt]
    · simp [h]
    · simp [h,h.ne',h.not_gt]
  rw [hfac, sum_congr rfl (fun z _=> hpoint z), sum_add_distrib, sum_add_distrib,
    ← sum_filter, ← sum_filter, ← sum_filter, hdiag, hsym]
  change _ = 2 * ∑ z ∈ L n, f z
  unfold L S
  ring
theorem triple_square (n : ℕ) : (n:ℚ)*Z n = 3*((H n 1)^2-H n 2):= by
  rw [triple_cyclic, triangle_double, H_square]
end Dty30
end

-- HarmonicLocal
section
open Finset
open scoped BigOperators
namespace Dty115
open Dty30
def DivP (p k : ℕ) (q : ℚ) : Prop:=
  ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ q = (p : ℚ)^k * (a : ℚ) / (b : ℚ)
theorem den_ne {p : ℕ} {b : ℤ} (hb : ¬ (p:ℤ)∣b) : (b:ℚ)≠0:= by
  intro h
  exact hb ((Int.cast_eq_zero.mp h).symm ▸ dvd_zero _)
theorem den_prod {p : ℕ} (hp : p.Prime) {u v : ℤ}
    (hu : ¬(p:ℤ)∣u) (hv : ¬(p:ℤ)∣v) : ¬(p:ℤ)∣u*v:= by
  intro he
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd he).elim hu hv
theorem unit_denom {p x : ℕ} (hx : 0<x) (hxp : x<p) : ¬(p:ℤ)∣(x:ℤ):= by
  exact_mod_cast Nat.not_dvd_of_pos_of_lt hx hxp
theorem zero {p : ℕ} (hp : p.Prime) (k : ℕ) : DivP p k 0:=
  ⟨0,1,fun h=> (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one h), by simp⟩
theorem add {p k : ℕ} (hp : p.Prime) {x y : ℚ} (hx : DivP p k x) (hy : DivP p k y) :
    DivP p k (x+y):= by
  rcases hx with ⟨a,b,hb,rfl⟩
  rcases hy with ⟨c,d,hd,rfl⟩
  refine ⟨a*d+c*b,b*d,den_prod hp hb hd,?_⟩
  push_cast
  field_simp [den_ne hb,den_ne hd]
theorem neg {p k : ℕ} {x : ℚ} (h : DivP p k x) : DivP p k (-x):= by
  rcases h with ⟨a,b,hb,rfl⟩
  exact ⟨-a,b,hb,by push_cast; ring⟩
theorem sub {p k : ℕ} (hp : p.Prime) {x y : ℚ} (hx : DivP p k x) (hy : DivP p k y) :
    DivP p k (x-y):= by
  rw [sub_eq_add_neg]; exact add hp hx (neg hy)
theorem sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι→ ℚ)
    (h : ∀ x∈s, DivP p k (f x)) : DivP p k (∑ x∈s, f x):= by
  classical
  induction s using Finset.induction_on with
  | empty=> simpa using zero hp k
  | insert a s ha ih=>
    rw [sum_insert ha]
    exact add hp (h _ (mem_insert_self _ _)) (ih fun x hx=> h _ (mem_insert_of_mem hx))
theorem H1_reflected {p : ℕ} (hp : p.Prime) (hp2 : 2<p) : DivP p 1 (H p 1):= by
  let f (a : ℕ) : ℚ:= (a:ℚ)⁻¹
  have hmap : (∑ a∈I p, f (p-a)) = ∑ a∈I p, f a:= by
    classical
    refine sum_bij (fun a _=> p-a) ?_ ?_ ?_ (by simp)
    · intro a ha
      simp only [I,mem_Ico] at ha ⊢
      omega
    · intro a ha b hb h
      simp only [I,mem_Ico] at ha hb
      omega
    · intro a ha
      simp only [I,mem_Ico] at ha
      exact ⟨p-a,by simp only [I,mem_Ico]; omega,by omega⟩
  have hs (a : ℕ) (ha : a∈I p) :
      DivP p 1 ((f a+f (p-a))/2):= by
    have ha':= mem_Ico.mp ha
    have hb : 0<p-a:= by omega
    have hbp : p-a<p:= by omega
    have hac : ¬(p:ℤ)∣(a:ℤ):= unit_denom (by omega) ha'.2
    have hbc : ¬(p:ℤ)∣((p-a:ℕ):ℤ):= unit_denom hb hbp
    refine ⟨1,2*(a:ℤ)*((p-a:ℕ):ℤ),
      den_prod hp (den_prod hp (by exact_mod_cast Nat.not_dvd_of_pos_of_lt (by omega : 0<2) hp2) hac) hbc,?_⟩
    dsimp [f]
    have hn : (a:ℚ)+((p-a:ℕ):ℚ)=(p:ℚ):= by rw [Nat.cast_sub (by omega : a≤p)]; ring
    push_cast
    have h0a : (a:ℚ)≠0:= Nat.cast_ne_zero.mpr (by omega)
    have h0b : ((p-a:ℕ):ℚ)≠0:= Nat.cast_ne_zero.mpr (by omega)
    field_simp [h0a,h0b]
    linarith only [hn]
  have h:= sum hp (I p) _ hs
  have hi : (∑ a∈I p, (f a+f (p-a))/2) = H p 1:= by
    unfold H
    simp only [pow_one, ← sum_div, sum_add_distrib, hmap, f]
    ring
  rwa [hi] at h
theorem cross_minus_square {p : ℕ} (hp : p.Prime) (hp2 : 2<p) :
    DivP p 1 (U p - 3*H p 2/(2*(p:ℚ))):= by
  have hR : DivP p 1 ((p:ℚ)*R p):= by
    unfold R
    rw [mul_sum]
    apply sum hp
    intro z hz
    obtain ⟨ha,hb,hs⟩:= mem_T.mp hz
    have hc:= third_pos hz
    have hca : third p z<p:= by unfold third; omega
    have he2 : 0<z.1+z.2:= by omega
    have hd:= den_prod hp (den_prod hp (unit_denom ha (by omega : z.1<p)) (unit_denom hc hca))
      (den_prod hp (unit_denom he2 hs) (unit_denom he2 hs))
    refine ⟨1,(z.1:ℤ)*(third p z:ℤ)*(((z.1+z.2:ℕ):ℤ)*((z.1+z.2:ℕ):ℤ)),hd,?_⟩
    push_cast
    ring
  have hp0 : (p:ℚ)≠0:= by positivity
  have hsq : DivP p 1 (3*(H p 1)^2/(2*(p:ℚ))):= by
    obtain ⟨a,b,hb,he⟩:= H1_reflected hp hp2
    refine ⟨3*a^2,2*b*b,den_prod hp (den_prod hp (by exact_mod_cast Nat.not_dvd_of_pos_of_lt (by omega : 0<2) hp2) hb) hb,?_⟩
    rw [he]
    push_cast
    field_simp [den_ne hb,hp0]
  have hid1:= triple_square p
  have hid2:= triple_cross p
  have he : U p-3*H p 2/(2*(p:ℚ)) =
      (p:ℚ)*R p-3*(H p 1)^2/(2*(p:ℚ)):= by
    field_simp [hp0]
    linear_combination (p:ℚ)*hid2-hid1
  rw [he]
  exact sub hp hR hsq
end Dty115
end

-- RationalLocal
section
open Finset
namespace Dty49
def Integral (p : ℕ) (x : ℚ) : Prop:=
  ∃ a b : ℤ, ¬ (p:ℤ) ∣ b ∧ x=(a:ℚ)/(b:ℚ)
def Gain (p k : ℕ) (x : ℚ) : Prop:=
  ∃ y : ℚ, Integral p y ∧ x = (p:ℚ)^k*y
variable {p : ℕ} {x y : ℚ}
theorem integer (hp : p.Prime) (z : ℤ) : Integral p z:= by
  refine ⟨z,1,?_,by simp⟩
  have hp' : Prime (p:ℤ):= Int.prime_iff_natAbs_prime.mpr (by simpa)
  exact hp'.not_dvd_one
theorem integral_neg (h : Integral p x) : Integral p (-x):= by
  obtain ⟨a,b,hb,rfl⟩:= h
  exact ⟨-a,b,hb,by push_cast; rw [neg_div]⟩
private theorem denominator_ne {a b : ℤ} (h : ¬ a ∣ b) : (b:ℚ) ≠ 0:= by
  intro e
  have : b = 0:= by exact_mod_cast e
  rw [this] at h
  exact h (dvd_zero a)
private theorem unit_mul (hp : p.Prime) {a b : ℤ}
    (ha : ¬ (p:ℤ) ∣ a) (hb : ¬ (p:ℤ) ∣ b) : ¬ (p:ℤ) ∣ a*b:= by
  have hh : Prime (p:ℤ):= Int.prime_iff_natAbs_prime.mpr (by simpa)
  exact fun h=> (hh.dvd_mul.mp h).elim ha hb
theorem integral_add (hp : p.Prime) (hx : Integral p x) (hy : Integral p y) :
    Integral p (x+y):= by
  obtain ⟨a,b,hb,rfl⟩:= hx
  obtain ⟨c,d,hd,rfl⟩:= hy
  refine ⟨a*d+c*b,b*d,unit_mul hp hb hd,?_⟩
  push_cast
  rw [div_add_div _ _ (denominator_ne hb) (denominator_ne hd)]
  ring
theorem integral_mul (hp : p.Prime) (hx : Integral p x) (hy : Integral p y) :
    Integral p (x*y):= by
  obtain ⟨a,b,hb,rfl⟩:= hx
  obtain ⟨c,d,hd,rfl⟩:= hy
  refine ⟨a*c,b*d,unit_mul hp hb hd,?_⟩
  push_cast
  rw [div_mul_div_comm]
theorem gain_zero (hp : p.Prime) (k : ℕ) : Gain p k 0:=
  ⟨0, by simpa using integer hp 0, by simp⟩
theorem gain_neg {k : ℕ} (h : Gain p k x) : Gain p k (-x):= by
  obtain ⟨z,hz,rfl⟩:= h
  exact ⟨-z,integral_neg hz,by ring⟩
theorem gain_add {k : ℕ} (hp : p.Prime) (hx : Gain p k x) (hy : Gain p k y) :
    Gain p k (x+y):= by
  obtain ⟨a,ha,rfl⟩:= hx
  obtain ⟨b,hb,rfl⟩:= hy
  exact ⟨a+b,integral_add hp ha hb,by ring⟩
theorem gain_mul {k l : ℕ} (hp : p.Prime) (hx : Gain p k x) (hy : Gain p l y) :
    Gain p (k+l) (x*y):= by
  obtain ⟨a,ha,rfl⟩:= hx
  obtain ⟨b,hb,rfl⟩:= hy
  exact ⟨a*b,integral_mul hp ha hb,by rw [pow_add]; ring⟩
theorem witness {k : ℕ} (h : Gain p k x) :
    ∃ a b : ℤ, ¬ (p:ℤ) ∣ b ∧ x=(p:ℚ)^k*a/b:= by
  obtain ⟨z,⟨a,b,hb,rfl⟩,rfl⟩:= h
  exact ⟨a,b,hb,by rw [mul_div_assoc]⟩
end Dty49
end

-- RationalPadicBridge
section
namespace Dty67
open Dty49
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem integral_iff (x : ℚ) : Integral p x ↔ ‖(x : ℚ_[p])‖≤1:= by
  constructor
  · rintro ⟨a,b,hb,rfl⟩
    have hb' : ‖(b : ℚ_[p])‖=1:= by
      apply le_antisymm
      · exact (b:ℤ_[p]).property
      · apply le_of_not_gt
        exact fun h=> hb ((PadicInt.norm_int_lt_one_iff_dvd b).mp h)
    push_cast
    rw [norm_div,hb',div_one]
    exact (a:ℤ_[p]).property
  · intro hx
    have hu:= PadicInt.isUnit_den x hx
    have hden : ¬(p:ℤ) ∣ (x.den:ℤ):= by
      intro hd
      have hh : p ∣ x.den:= by exact_mod_cast hd
      obtain ⟨m,hm⟩:= hh
      have hz : (p:ℤ_[p]) ∣ (x.den:ℤ_[p]):= by
        refine ⟨m,?_⟩
        rw [hm,Nat.cast_mul]
      exact PadicInt.irreducible_p.not_isUnit (isUnit_of_dvd_unit hz hu)
    exact ⟨x.num,x.den,hden,by simpa using x.num_div_den.symm⟩
theorem padic_witness (x : ℚ) (k : ℕ) :
    Gain p k x ↔ ∃ y : ℤ_[p], (x:ℚ_[p])=(p:ℚ_[p])^k*(y:ℚ_[p]):= by
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨⟨(y:ℚ_[p]),(integral_iff p y).mp hy⟩,?_⟩
    push_cast
    rfl
  · rintro ⟨z,hz⟩
    let y : ℚ:= x/((p:ℚ)^k)
    have hp : p≠0:= (Fact.out : p.Prime).ne_zero
    have hnorm : (y:ℚ_[p])=(z:ℚ_[p]):= by
      dsimp [y]
      push_cast
      rw [hz,mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp))]
    refine ⟨y,(integral_iff p y).mpr (by rw [hnorm]; exact z.property),?_⟩
    dsimp [y]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp))]
end
end Dty67
end

-- BlockHarmonic
section
namespace Dty102
open Finset Dty6 Dty7 Dty43
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def ip : ℤ_[p]→+* ℚ_[p]:= algebraMap _ _
lemma ip_inj : Function.Injective (ip p):= IsFractionRing.injective _ _
lemma cast_U (i : ℕ) (h : ¬p∣i) : ip p (U p i)=(i:ℚ_[p])⁻¹:= by
  have he:= congrArg (ip p) (u_mul p h)
  rw [map_mul,map_natCast,map_one] at he
  exact eq_inv_of_mul_eq_one_right he
def cross (Q : ℕ) : ℤ_[p]:=
  ∑ b∈Ico 1 p, ∑ a∈Ico 1 b, U p (Q+a)*(U p (Q+b))^2
theorem cross_tri {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ→ℕ→R) :
    (∑ z∈Dty30.L n, f z.1 z.2) = ∑ b∈Ico 1 n, ∑ a∈Ico 1 b, f a b:= by
  classical
  unfold Dty30.L Dty30.I
  rw [sum_filter,Finset.sum_product_right]
  apply sum_congr rfl
  intro b hb
  rw [←sum_filter]
  congr 1
  ext a
  simp only [mem_filter,mem_Ico]
  have h:= mem_Ico.mp hb
  omega
lemma cross_ip : ip p (cross p 0) = (Dty30.U p : ℚ_[p]):= by
  change ip p (cross p 0)=(Rat.castHom ℚ_[p]) (Dty30.U p)
  rw [cross,map_sum,Dty30.U,cross_tri p (fun (a b : ℕ)=> (1:ℚ)/((a:ℚ)*(b:ℚ)^2)),map_sum]
  apply sum_congr rfl
  intro b hb
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro a ha
  have hb' : 0 < b ∧ b < p:= mem_Ico.mp hb
  have ha' : 0 < a ∧ a < b:= mem_Ico.mp ha
  have hu:= Nat.not_dvd_of_pos_of_lt ha'.1 (by omega : a < p)
  have hv:= Nat.not_dvd_of_pos_of_lt hb'.1 hb'.2
  rw [zero_add,zero_add,map_mul,map_pow,cast_U p a hu,cast_U p b hv]
  push_cast
  rw [one_div,mul_inv_rev,inv_pow,mul_comm]
  simp only [map_mul,map_inv₀,map_pow,map_natCast]
lemma H2_ip : ip p (HS p p 2) = (Dty30.H p 2 : ℚ_[p]):= by
  rw [hs_range p p 2 (Fact.out:p.Prime).pos (by decide)]
  change ip p _ = (Rat.castHom ℚ_[p]) _
  rw [map_sum,Dty30.H,Dty30.I,map_sum]
  apply sum_congr rfl
  intro a ha
  rw [map_pow,cast_U p a (Nat.not_dvd_of_pos_of_lt (mem_Ico.mp ha).1 (mem_Ico.mp ha).2)]
  simp only [map_inv₀,map_pow,map_natCast]
theorem cross_lead (l : ℤ_[p]) (hp7 : 7 ≤ p) (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    D p 1 (cross p 0-3*l):= by
  obtain ⟨a,b,hb,hq⟩:= Dty115.cross_minus_square (Fact.out:p.Prime) (by omega : 2 < p)
  have hG : Dty49.Gain p 1 (Dty30.U p - 3*Dty30.H p 2/(2*(p:ℚ))):= by
    refine ⟨(a:ℚ)/(b:ℚ),⟨a,b,hb,rfl⟩,?_⟩
    rw [hq]
    ring
  obtain ⟨w,hw⟩:= (Dty67.padic_witness p _ 1).mp hG
  have hl':= congrArg (ip p) hl
  rw [H2_ip,map_mul,map_mul,map_natCast,show ip p (2:ℤ_[p])=2 from map_ofNat (ip p) 2] at hl'
  have h2p : 2 * (p:ℚ_[p]) ≠ 0:=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero)
  have hc : ((Dty30.U p - 3*Dty30.H p 2/(2*(p:ℚ)) : ℚ):ℚ_[p])=
      ip p (cross p 0-3*l):= by
    push_cast
    rw [map_sub,map_mul,cross_ip,hl']
    have h3 : ip p (3:ℤ_[p])=3:= map_ofNat (ip p) 3
    rw [h3]
    have hp0 : (p:ℚ_[p])≠0:= Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
    field_simp [h2p,hp0]
    <;> ring
  refine ⟨w,ip_inj p ?_⟩
  rw [←hc,hw,map_mul,map_pow,map_natCast]
  rfl
lemma cross_shift (Q : ℕ) (h : p∣Q) : D p 1 (cross p Q-cross p 0):= by
  rw [d_iff_zmod,map_sub,sub_eq_zero]
  simp only [cross,map_sum,map_mul,zero_add]
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro a ha
  have h1:= shift_red p Q a 1 h
  rw [pow_one,pow_one] at h1
  change PadicInt.toZMod (U p (Q+a))*PadicInt.toZMod (U p (Q+b)^2) =
    PadicInt.toZMod (U p a)*PadicInt.toZMod (U p b^2)
  rw [h1,shift_red p Q b 2 h]
theorem cross_shift_lead (Q : ℕ) (h : p∣Q) (l : ℤ_[p]) (hp7 : 7 ≤ p)
    (hl : HS p p 2=2*(p:ℤ_[p])*l) : D p 1 (cross p Q-3*l):=
  d_cong_trans p 1 (cross_shift p Q h) (cross_lead p l hp7 hl)
theorem shift_range (Q n e : ℕ) (h : p∣Q) (hn : 0 < n) (he : e≠0) :
    Hshift p Q n e=∑ i∈Ico 1 n,U p (Q+i)^e:= by
  rw [Hshift,Dty41.range_interior n hn,add_zero,u_zero p h,zero_pow he,zero_add]
theorem Hshift_mod (Q : ℕ) (h : p∣Q) (e : ℕ) (he : e < p-1) :
    D p 1 (Hshift p Q p e):= by
  rw [d_iff_zmod,Hshift,map_sum]
  simp_rw [shift_red p Q _ e h]
  simpa only [HS,map_sum] using (d_iff_zmod p _).mp (hs_modp_base p e he)
end
end Dty102
end

-- UnitBlocksScalar
section
namespace Dty103
open Finset Dty6 Dty7 Dty43 Dty86
  Dty87 Dty102
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def linearTail (Q b : ℕ) : ℤ_[p]:= ∑ a∈Ico 1 b,U p (Q+a)
def randUnit (X : ℤ_[p]) (Q b e : ℕ) : ℤ_[p]:= X^e*U p (Q+b)^e*unitProd p X (Q+b)
def unitBlock (X : ℤ_[p]) (Q e : ℕ) : ℤ_[p]:= ∑ b∈Ico 1 p, randUnit p X Q b e
theorem prod_linear (X : ℤ_[p]) (t n : ℕ) (ht : 1 ≤ t) (hX : D p t X) :
    D p (t+1) (unitProd p X n-(1-X*HS p n 1)):= by
  obtain ⟨w,hw⟩:= finite_linear X (range n) (U p)
  have h : unitProd p X n-(1-X*HS p n 1)=X^2*w:= by
    simpa only [unitProd,HS,pow_one] using hw
  rw [h]
  exact (d_mono p (by omega : t+1 ≤ t*2) (d_pow p (n:=2) hX)).mul_right _
theorem prod_zeroth (X : ℤ_[p]) (t n : ℕ) (ht : 1 ≤ t) (hX : D p t X) :
    D p 1 (unitProd p X n-1):= by
  have h1:= d_mono p (by omega : 1 ≤ t+1) (prod_linear p X t n ht hX)
  have h2:= (d_mono p ht hX).mul_right (HS p n 1)
  have h:= dvd_sub h1 h2
  convert h using 1 <;> ring
lemma linearHS (Q b : ℕ) (hQ : p∣Q) (hb : 0 < b) :
    HS p (Q+b) 1=HS p Q 1+linearTail p Q b:= by
  unfold HS
  rw [sum_range_add]
  simp only [pow_one]
  have he:= shift_range p Q b 1 hQ hb (by decide)
  simp only [Hshift,pow_one] at he
  rw [he]
  rfl
theorem prod_linTail (X : ℤ_[p]) (t Q b : ℕ) (ht : 1 ≤ t) (hb : 0 < b) (hQ : p∣Q)
    (hp7 : 7 ≤ p) (hX : D p t X) :
    D p (t+1) (unitProd p X (Q+b)-(1-X*linearTail p Q b)):= by
  have h:= prod_linear p X t (Q+b) ht hX
  rw [linearHS p Q b hQ hb] at h
  have hz : D p 1 (HS p Q 1):= by
    obtain ⟨m,rfl⟩:= hQ
    exact hs_modp_multiple p m 1 (by omega)
  have hh:= dvd_sub h (d_mul p hX hz)
  convert hh using 1 <;> ring
theorem unit_2_each (X : ℤ_[p]) (t Q b : ℕ) (ht : 1 ≤ t) (hb : 0 < b) (hQ : p∣Q)
    (hp7 : 7 ≤ p) (hX : D p t X) :
    D p (3*t+1) (randUnit p X Q b 2 - (X^2*U p (Q+b)^2-X^3*U p (Q+b)^2*linearTail p Q b)):= by
  have hn : t*2+(t+1)=3*t+1:= by omega
  have h:= d_mul p ((d_pow p (n:=2) hX).mul_right (U p (Q+b)^2))
    (prod_linTail p X t Q b ht hb hQ hp7 hX)
  rw [hn] at h
  convert h using 1
  unfold randUnit
  ring
theorem unit_2_block (X l : ℤ_[p]) (t Q : ℕ) (ht : 1 ≤ t) (hQ : p∣Q)
    (hp7 : 7 ≤ p) (hX : D p t X) (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    D p (3*t+1) (unitBlock p X Q 2-(X^2*Hshift p Q p 2-3*l*X^3)):= by
  have h : D p (3*t+1) (∑ b∈Ico 1 p,
      (randUnit p X Q b 2 - (X^2*U p (Q+b)^2-X^3*U p (Q+b)^2*linearTail p Q b))):= by
    apply d_sum
    intro b hb
    exact unit_2_each p X t Q b ht (mem_Ico.mp hb).1 hQ hp7 hX
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←shift_range p Q p 2 hQ
    (Fact.out:p.Prime).pos (by decide)] at h
  have htri : (∑ b∈Ico 1 p,X^3*U p (Q+b)^2*linearTail p Q b)=X^3*cross p Q:= by
    rw [cross,mul_sum]
    apply sum_congr rfl
    intro b hB
    simp only [linearTail, mul_sum]
    apply sum_congr rfl
    intro a hA
    ring
  rw [htri] at h
  have hz:= d_mul p (d_pow p (n:=3) hX) (cross_shift_lead p Q hQ l hp7 hl)
  rw [show t*3+1=3*t+1 by omega] at hz
  have hh:= dvd_sub h hz
  convert hh using 1
  unfold unitBlock
  ring
theorem unit_3_block (X : ℤ_[p]) (t Q : ℕ) (ht : 1 ≤ t) (hQ : p∣Q)
    (hp7 : 7 ≤ p) (hX : D p t X) : D p (3*t+1) (unitBlock p X Q 3):= by
  have hn : t*3+1=3*t+1:= by omega
  have h : D p (3*t+1)
      (∑ b∈Ico 1 p,(randUnit p X Q b 3-X^3*U p (Q+b)^3)):= by
    apply d_sum
    intro b hb
    have hh:= d_mul p ((d_pow p (n:=3) hX).mul_right (U p (Q+b)^3))
      (prod_zeroth p X t (Q+b) ht hX)
    rw [hn] at hh
    convert hh using 1
    unfold randUnit
    ring
  rw [sum_sub_distrib,←mul_sum,←shift_range p Q p 3 hQ (Fact.out:p.Prime).pos (by decide)] at h
  have hz:= d_mul p (d_pow p (n:=3) hX) (Hshift_mod p Q hQ 3 (by omega))
  rw [hn] at hz
  simpa only [unitBlock,sub_add_cancel] using dvd_add h hz
end
end Dty103
end

-- ScalarRadix
section
namespace Dty116
open Finset Dty73 Dty86 Dty6 Dty7
  Dty42 Dty102 Dty87 Dty103 Dty41
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def fac (m i : ℕ) : ℚ_[p]:= Q (m:ℚ_[p]) ((i:ℚ_[p])⁻¹)
def PF (m J : ℕ) : ℚ_[p]:= ∏ i∈range J,fac p m i
lemma PF_pref (m i : ℕ) : PF p m (i+1)=(pref m i:ℚ_[p]):= by
  change PF p m (i+1)=(Rat.castHom ℚ_[p]) (pref m i)
  rw [PF,prod_range_succ',pref,map_prod]
  have he : fac p m 0=1:= by simp [fac,Q]
  rw [he,mul_one]
  apply prod_congr rfl
  intro j hj
  push_cast
  simp only [fac,Q,factor, div_eq_mul_inv, map_mul,map_sub,map_add,map_pow,map_one,
    map_natCast,map_inv₀,Nat.cast_add,Nat.cast_one]
lemma PF_W0 (m i : ℕ) (hm : 0 < m) (hi : i < m) : PF p m (i+1)=cp p (W p m i 0):= by
  rw [PF_pref]
  have he:= congrArg (Rat.castHom ℚ_[p]) (wrat m i 0 hm hi (by decide))
  simpa [cp,W] using he.symm
lemma W_PF (m i e : ℕ) (hm : 0 < m) (hi : i < m) (he : e ≤ 3) :
    cp p (W p m i e)=((m:ℚ_[p])/(i+1:ℕ))^e * PF p m (i+1):= by
  rw [weighted p m i e hm hi he,PF_W0 p m i hm hi]
lemma block_div_cast (m j : ℕ) :
    ((p*m:ℕ):ℚ_[p])/((p*j:ℕ):ℚ_[p])=(m:ℚ_[p])/j:= by
  push_cast
  rw [mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero)]
lemma fac_multiple (m j : ℕ) : fac p (p*m) (p*j)=fac p m j:= by
  unfold fac
  simp only [Q,←div_eq_mul_inv,block_div_cast]
lemma fac_split (m i : ℕ) :
    fac p (p*m) i = (if p∣i then fac p m (i/p) else 1) *
      cp p (Q ((p*m:ℕ):ℤ_[p]) (U p i)):= by
  by_cases hi : p∣i
  · obtain ⟨j,rfl⟩:= hi
    have hd : p ∣ p*j:= dvd_mul_right _ _
    rw [if_pos hd,u_zero p hd,fac_multiple,Nat.mul_div_cancel_left _ (Fact.out:p.Prime).pos]
    simp [Q]
  · rw [if_neg hi,one_mul,fac]
    unfold Q
    simp only [map_mul,map_pow,map_sub,map_add,map_one,map_natCast,cp]
    rw [show algebraMap ℤ_[p] ℚ_[p] (U p i) = (i:ℚ_[p])⁻¹ from cast_U p i hi]
lemma prod_multiples (m J k : ℕ) (h : ∀ j : ℕ, p*j<J ↔ j<k) :
    (∏ i∈range J, if p∣i then fac p m (i/p) else 1) = PF p m k:= by
  rw [←prod_filter,PF]
  symm
  refine prod_bij (fun j _=>p*j) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr ((h j).mpr (mem_range.mp hj)),dvd_mul_right _ _⟩
  · intro a ha b hb hab
    exact Nat.eq_of_mul_eq_mul_left (Fact.out:p.Prime).pos hab
  · intro i hi
    obtain ⟨hiJ,mid⟩:= mem_filter.mp hi
    obtain ⟨j,rfl⟩:= mid
    exact ⟨j,mem_range.mpr ((h j).mp (mem_range.mp hiJ)),rfl⟩
  · intro j hj
    rw [Nat.mul_div_cancel_left _ (Fact.out:p.Prime).pos]
theorem PF_split (m J k : ℕ) (h : ∀ j : ℕ, p*j<J ↔ j<k) :
    PF p (p*m) J = PF p m k * cp p (unitProd p ((p*m:ℕ):ℤ_[p]) J):= by
  rw [PF]
  simp_rw [fac_split p m]
  rw [prod_mul_distrib,prod_multiples p m J k h,unitProd,map_prod]
theorem PF_endpoint (m k : ℕ) :
    PF p (p*m) (p*k)=PF p m k * cp p (unitProd p ((p*m:ℕ):ℤ_[p]) (p*k)):= by
  apply PF_split
  intro j
  exact Nat.mul_lt_mul_left (Fact.out:p.Prime).pos
theorem PF_unit (m k b : ℕ) (hb : 0 < b) (hbp : b < p) :
    PF p (p*m) (p*k+b)=PF p m (k+1) * cp p (unitProd p ((p*m:ℕ):ℤ_[p]) (p*k+b)):= by
  apply PF_split
  intro j
  constructor
  · intro hj
    by_contra! hn
    have h:= Nat.mul_le_mul_left p hn
    rw [Nat.mul_succ] at h
    omega
  · intro hj
    exact lt_of_le_of_lt (Nat.mul_le_mul_left p (by omega : j ≤ k)) (by omega : p*k < p*k+b)
theorem W_endpoint (m k e : ℕ) (hm : 0 < m) (hk : k < m) (he : e ≤ 3) :
    W p (p*m) (p*k+(p-1)) e =
      W p m k e * unitProd p ((p*m:ℕ):ℤ_[p]) (p*(k+1)):= by
  have hp:= (Fact.out:p.Prime).pos
  have hj : p*k+(p-1)+1=p*(k+1):= by rw [Nat.mul_succ]; omega
  have hi : p*k+(p-1)<p*m:= by
    have hc:= Nat.mul_le_mul_left p (by omega : k+1 ≤ m)
    rw [←hj] at hc
    omega
  apply cp_inj p
  rw [W_PF p (p*m) _ e (Nat.mul_pos hp hm) hi he,hj,PF_endpoint,map_mul,W_PF p m k e hm hk he,
    block_div_cast]
  ring
theorem W_unit (m k j e : ℕ) (hm : 0 < m) (hk : k < m) (hj : j+1 < p) (he : e ≤ 3) :
    W p (p*m) (p*k+j) e =
      W p m k 0 * randUnit p ((p*m:ℕ):ℤ_[p]) (p*k) (j+1) e:= by
  have hp:= (Fact.out:p.Prime).pos
  have hi : p*k+j<p*m:= by
    have hc:= Nat.mul_le_mul_left p (by omega : k+1 ≤ m)
    rw [Nat.mul_succ] at hc
    omega
  have hd : ¬p∣p*k+(j+1):=
    (shift_nondiv p (dvd_mul_right p k)).mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) hj)
  apply cp_inj p
  rw [W_PF p (p*m) _ e (Nat.mul_pos hp hm) hi he,add_assoc,
    PF_unit p m k (j+1) (Nat.succ_pos j) hj,PF_W0 p m k hm hk,randUnit]
  simp only [map_mul,map_pow,map_natCast]
  have hc : cp p (U p (p*k+(j+1))) = ((p*k+(j+1):ℕ):ℚ_[p])⁻¹:= cast_U p _ hd
  rw [hc,div_eq_mul_inv,mul_pow]
  ring
theorem digit_sums (m e : ℕ) (hm : 0 < m) (he : e ≤ 3) :
    WS p (p*m) e-WS p m e =
      ∑ k∈range m, (W p m k e*(unitProd p ((p*m:ℕ):ℤ_[p]) (p*(k+1))-1)+
        W p m k 0*unitBlock p ((p*m:ℕ):ℤ_[p]) (p*k) e):= by
  have hp:= (Fact.out:p.Prime).pos
  unfold WS
  have hd : (∑ i∈range (p*m),W p (p*m) i e) =
      ∑ ij ∈ range m ×ˢ range p,W p (p*m) (p*ij.1+ij.2) e:= by
    calc
      _ = ∑ i∈range (m*p),W p (p*m) i e:=
        congrArg (fun n : ℕ=>∑ i∈range n,W p (p*m) i e) (Nat.mul_comm p m)
      _ = _:= sum_digits m p hp _
  rw [hd,sum_product,←sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  have hk':= mem_range.mp hk
  have hps : p-1+1=p:= by omega
  have hstep : (∑ j∈range p,W p (p*m) (p*k+j) e) =
      (∑ j∈range (p-1),W p (p*m) (p*k+j) e)+W p (p*m) (p*k+(p-1)) e:= by
    calc
      _ = ∑ j∈range (p-1+1),W p (p*m) (p*k+j) e:=
        congrArg (fun n : ℕ=>∑ j∈range n,W p (p*m) (p*k+j) e) hps.symm
      _ = _:= sum_range_succ _ _
  rw [hstep,W_endpoint p m k e hm hk' he]
  have hsum : (∑ j∈range (p-1),W p (p*m) (p*k+j) e) =
      W p m k 0 * unitBlock p ((p*m:ℕ):ℤ_[p]) (p*k) e:= by
    rw [unitBlock,sum_Ico_eq_sum_range,mul_sum]
    apply sum_congr rfl
    intro j hj
    have hb:= mem_range.mp hj
    simpa only [Nat.add_comm 1 j] using W_unit p m k j e hm hk' (by omega) he
  rw [hsum]
  ring
end
end Dty116
end

-- EndpointTaylor
section
namespace Dty82
open Finset Dty6 Dty7 Dty43
  Dty42 Dty87
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem exact_depth (N : ℕ) (hpN : p∣N) (hN : 0 < N) :
    ∃ t u : ℕ, 1 ≤ t ∧ 0 < u ∧ ¬p∣u ∧ N=p^t*u:= by
  obtain ⟨t,u,hu,hNu⟩:= fact_nonzero p N hN
  refine ⟨t,u,?_,?_,hu,hNu⟩
  · by_contra! hh
    have ht : t=0:= by omega
    rw [ht,pow_zero,one_mul] at hNu
    exact hu (hNu ▸ hpN)
  · by_contra! hh
    have hz : u=0:= by omega
    rw [hz,mul_zero] at hNu
    omega
lemma same_ratio (m j : ℕ) :
    ((p*m:ℕ):ℚ_[p])/((p*j:ℕ):ℚ_[p])=(m:ℚ_[p])/(j:ℚ_[p]):= by
  push_cast
  rw [mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero)]
lemma ratio_weights (m i : ℕ) (hm : 0 < m) (hi : i < m) (x : ℤ_[p])
    (hx : ((m:ℚ_[p])/((i+1:ℕ):ℚ_[p]))=cp p x) :
    ∀ e ≤ 3, W p m i e=x^e*W p m i 0:= by
  intro e he
  apply cp_inj p
  rw [weighted p m i e hm hi he,hx,map_mul,map_pow]
lemma linked (m i : ℕ) (hm : 0 < m) (hi : i < m) :
    (((p*(i+1):ℕ):ℤ_[p]))*(W p m i 1+W p m i 2-W p m i 3) =
    (((p*m:ℕ):ℤ_[p]))*(W p m i 0+W p m i 1-W p m i 2):= by
  apply cp_inj p
  simp only [map_mul,map_sub,map_add,map_natCast]
  rw [weighted p m i 3 hm hi (by decide),weighted p m i 2 hm hi (by decide),
    weighted p m i 1 hm hi (by decide),pow_one]
  push_cast
  field_simp [show ((i+1:ℕ):ℚ_[p])≠0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)]
  <;> ring
theorem endpoint_weight (m i t a e : ℕ) (hm : 0 < m) (hi : i < m) (ht : 1 ≤ t)
    (hN : p*m=p^t*a) (ha : ¬p∣a) (he2 : 2 ≤ e) (he3 : e ≤ 3) (hp7 : 7 ≤ p) (l : ℤ_[p])
    (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    let X : ℤ_[p]:= ((p*m:ℕ):ℤ_[p])
    D p (3*t+1) (W p m i e*(unitProd p X (p*(i+1))-1)-
      l*X^3*(W p m i (e-2)-3*W p m i (e-1))):= by
  let X : ℤ_[p]:= ((p*m:ℕ):ℤ_[p])
  let J:= p*(i+1)
  let z : ℤ_[p]:= (J:ℕ)
  have hxP : D p t X:= d_cast p t _ ⟨a,hN⟩
  have hJpos : 0 < J:= Nat.mul_pos (Fact.out:p.Prime).pos (Nat.succ_pos i)
  obtain ⟨s,b,hs,hb0,hb,hJ⟩:= exact_depth p J (dvd_mul_right _ _) hJpos
  change D p (3*t+1) (W p m i e*(unitProd p X J-1)-
    l*X^3*(W p m i (e-2)-3*W p m i (e-1)))
  by_cases hST : s ≤ t
  · obtain ⟨x,hx,hDx⟩:= shallow_integrality p (p*m) J t s a b hN hJ hST hb
    have hx' : ((m:ℚ_[p])/((i+1:ℕ):ℚ_[p]))=cp p x:= (same_ratio p m (i+1)).symm.trans hx
    have hw:= ratio_weights p m i hm hi x hx'
    have heq : X=x*z:= by
      apply cp_inj p
      change cp p (((p*m:ℕ):ℤ_[p]))=cp p (x*(J:ℤ_[p]))
      rw [map_mul,map_natCast,map_natCast,←hx]
      exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hJpos))).symm
    have hdW : D p ((t-s)*e) (W p m i e):= by
      rw [hw e he3]
      exact (d_pow p hDx).mul_right _
    have hU:= unit_shallow p t s b ht hs hST hb0 hp7 X l hxP hl
    rw [←hJ] at hU
    have hU' : D p (t+2*s+1) (unitProd p X J-(1+l*X*z^2-3*l*X^2*z)):= hU
    have h:= d_mul p hdW hU'
    have hk : 3*t+1 ≤ (t-s)*e+(t+2*s+1):= by interval_cases e <;> omega
    have hg:= d_mono p hk h
    convert hg using 1
    interval_cases e <;> simp only [Nat.reduceSub] <;>
      simp only [hw 1 (by decide),hw 2 (by decide),hw 3 (by decide),heq] <;> ring
  · obtain ⟨u,hu,hDu⟩:= shallow_integrality p J (p*m) s t b a hJ hN (by omega) ha
    have hu' : cp p u=((i+1:ℕ):ℚ_[p])/(m:ℚ_[p]):=
      hu.symm.trans (same_ratio p (i+1) m)
    have hW (d : ℕ) (hd : d ≤ 2) : D p 1 (W p m i d):= by
      have hpos : 0 < (s-t)*(3-d):= Nat.mul_pos (by omega) (by omega)
      exact d_mono p (by omega : 1 ≤ (s-t)*(3-d))
        (deep_weight p m i d hm hi (by omega) u hu' (s-t) hDu)
    have hU:= unit_deep p t s b ht hs (by omega) hb0 hp7 X l hxP hl
    rw [←hJ] at hU
    have h1:= hU.mul_left (W p m i e)
    have h2a:= dvd_sub (hW (e-2) (by omega)) ((hW (e-1) (by omega)).mul_left 3)
    have h2:= (d_mul p (d_pow p (n:=3) hxP) h2a).mul_left l
    rw [show t*3+1=3*t+1 by omega] at h2
    have h2' : D p (3*t+1) (l*X^3*(W p m i (e-2)-3*W p m i (e-1))):= by
      simpa only [←mul_assoc] using h2
    exact dvd_sub h1 h2'
theorem bypart_weight (m i t a : ℕ) (hm : 0 < m) (hi : i < m) (ht : 1 ≤ t)
    (hN : p*m=p^t*a) (hp7 : 7 ≤ p) (l : ℤ_[p])
    (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    let X : ℤ_[p]:= ((p*m:ℕ):ℤ_[p])
    D p (3*t+1) (X^2*HS p (p*(i+1)) 2*(W p m i 1+W p m i 2-W p m i 3)
      -2*l*X^3*(W p m i 0+W p m i 1-W p m i 2)):= by
  let X : ℤ_[p]:= ((p*m:ℕ):ℤ_[p])
  let J:= p*(i+1)
  let z : ℤ_[p]:= (J:ℕ)
  let g:= W p m i 1+W p m i 2-W p m i 3
  let f:= W p m i 0+W p m i 1-W p m i 2
  have hxP : D p t X:= d_cast p t _ ⟨a,hN⟩
  have hJpos : 0 < J:= Nat.mul_pos (Fact.out:p.Prime).pos (Nat.succ_pos i)
  obtain ⟨s,b,hs,hb0,hb,hJ⟩:= exact_depth p J (dvd_mul_right _ _) hJpos
  have hH:= H2_lambda p s b hs hp7 l hl
  rw [←hJ] at hH
  have hbE : D p (s+1) (HS p J 2-2*l*z):= hH
  have h2:= d_mul p (d_pow p (n:=2) hxP) hbE
  have hlink : z*g=X*f:= linked p m i hm hi
  have herr : D p (3*t+1) (X^2*(HS p J 2-2*l*z)*g):= by
    by_cases hST : s ≤ t
    · obtain ⟨x,hx,hDx⟩:= shallow_integrality p (p*m) J t s a b hN hJ hST hb
      have hx' : ((m:ℚ_[p])/((i+1:ℕ):ℚ_[p]))=cp p x:= (same_ratio p m (i+1)).symm.trans hx
      have hw:= ratio_weights p m i hm hi x hx'
      have hg : g=x*((1+x-x^2)*W p m i 0):= by
        dsimp [g]
        rw [hw 1 (by decide),hw 2 (by decide),hw 3 (by decide)]
        ring
      have hdg : D p (t-s) g:= by rw [hg]; exact hDx.mul_right _
      exact d_mono p (by omega) (d_mul p h2 hdg)
    · exact (d_mono p (by omega : 3*t+1 ≤ t*2+(s+1)) h2).mul_right g
  change D p (3*t+1) (X^2*HS p J 2*g-2*l*X^3*f)
  have he : X^2*HS p J 2*g-2*l*X^3*f=X^2*(HS p J 2-2*l*z)*g:= by
    calc
      _ = X^2*HS p J 2*g-(2*l*X^2)*(X*f):= by ring
      _ = _:= by rw [←hlink]; ring
  rw [he]
  exact herr
end
end Dty82
end

-- ScalarAggregate
section
namespace Dty104
open Finset Dty73 Dty86 Dty6 Dty7 Dty43
  Dty42 Dty87 Dty103 Dty82
  Dty116
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def XN (m : ℕ) : ℤ_[p]:= ((p*m:ℕ):ℤ_[p])
def EndSum (m e : ℕ) : ℤ_[p]:= ∑ i∈range m,
  W p m i e*(unitProd p (XN p m) (p*(i+1))-1)
def UnitSum (m e : ℕ) : ℤ_[p]:= ∑ i∈range m,
  W p m i 0*unitBlock p (XN p m) (p*i) e
def Hsum (m : ℕ) : ℤ_[p]:= ∑ i∈range m,W p m i 0*Hshift p (p*i) p 2
lemma split_ws (m e : ℕ) (hm : 0 < m) (he : e ≤ 3) :
    WS p (p*m) e-WS p m e=EndSum p m e+UnitSum p m e:= by
  rw [digit_sums p m e hm he,EndSum,UnitSum,←sum_add_distrib]
  rfl
lemma X_pow (m t a : ℕ) (hN : p*m=p^t*a) : D p t (XN p m):=
  d_cast p t _ ⟨a,hN⟩
lemma endpoint_sum (m t a e : ℕ) (hm : 0 < m) (ht : 1 ≤ t)
    (hN : p*m=p^t*a) (ha : ¬p∣a) (he2 : 2 ≤ e) (he3 : e ≤ 3) (hp7 : 7 ≤ p)
    (l : ℤ_[p]) (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    D p (3*t+1) (EndSum p m e-l*(XN p m)^3*(WS p m (e-2)-3*WS p m (e-1))):= by
  have hh:= d_sum p (range m)
    (fun i=>W p m i e*(unitProd p (XN p m) (p*(i+1))-1)
      -l*(XN p m)^3*(W p m i (e-2)-3*W p m i (e-1))) (3*t+1)
    (fun i hi=>endpoint_weight p m i t a e hm (mem_range.mp hi) ht hN ha he2 he3 hp7 l hl)
  simp only [sum_sub_distrib,←mul_sum] at hh
  exact hh
lemma unit_sum2 (m t a : ℕ) (ht : 1 ≤ t) (hN : p*m=p^t*a) (hp7 : 7 ≤ p)
    (l : ℤ_[p]) (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    D p (3*t+1) (UnitSum p m 2-((XN p m)^2*Hsum p m-3*l*(XN p m)^3*WS p m 0)):= by
  let X:= XN p m
  have hh:= d_sum p (range m) (fun i=>W p m i 0*
    (unitBlock p X (p*i) 2-(X^2*Hshift p (p*i) p 2-3*l*X^3))) (3*t+1)
    (fun i _=>(unit_2_block p X l t (p*i) ht (dvd_mul_right _ _) hp7 (X_pow p m t a hN) hl).mul_left _)
  simp only [mul_sub,sum_sub_distrib] at hh
  have h1 : (∑ i∈range m,W p m i 0*(X^2*Hshift p (p*i) p 2))=X^2*Hsum p m:= by
    rw [Hsum,mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  have h2 : (∑ i∈range m,W p m i 0*(3*l*X^3))=3*l*X^3*WS p m 0:= by
    rw [WS,mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  rw [h1,h2] at hh
  change D p (3*t+1) (UnitSum p m 2-(X^2*Hsum p m-3*l*X^3*WS p m 0))
  exact hh
lemma unit_sum3 (m t a : ℕ) (ht : 1 ≤ t) (hN : p*m=p^t*a) (hp7 : 7 ≤ p) :
    D p (3*t+1) (UnitSum p m 3):= by
  unfold UnitSum
  apply d_sum
  intro i hi
  exact (unit_3_block p (XN p m) t (p*i) ht (dvd_mul_right _ _) hp7
    (X_pow p m t a hN)).mul_left _
lemma w0_end (m : ℕ) (hm : 0 < m) : W p m m 0=0:= by
  simp [W,Wnat,Nat.choose_eq_zero_of_lt (by omega : m-1 < m)]
lemma w0_pref (m i : ℕ) (hm : 0 < m) (hi : i ≤ m) :
    cp p (W p m i 0)=(pref m i:ℚ_[p]):= by
  rw [pref_binomial m hm i hi]
  simp [W,Wnat,cp]
lemma w_diff (m i : ℕ) (hm : 0 < m) (hi : i < m) :
    W p m i 0-W p m (i+1) 0=W p m i 1+W p m i 2-W p m i 3:= by
  apply cp_inj p
  simp only [map_add,map_sub]
  rw [weighted p m i 1 hm hi (by decide),weighted p m i 2 hm hi (by decide),
    weighted p m i 3 hm hi (by decide),w0_pref p m i hm hi.le,
    w0_pref p m (i+1) hm (by omega),pref_succ,factor]
  push_cast
  ring
lemma hshift_sub (Q b e : ℕ) :
    Hshift p Q b e=HS p (Q+b) e-HS p Q e:= by
  unfold HS Hshift
  rw [sum_range_add,add_sub_cancel_left]
lemma Hsum_byparts (m : ℕ) (hm : 0 < m) :
    Hsum p m=∑ i∈range m,(W p m i 1+W p m i 2-W p m i 3)*HS p (p*(i+1)) 2:= by
  have hp:= byparts (fun i=>W p m i 0) (fun i=>HS p (p*i) 2) m
  rw [w0_end p m hm,zero_mul,Nat.mul_zero] at hp
  have hz : HS p 0 2=0:= by simp [HS]
  rw [hz,mul_zero,sub_zero,zero_add] at hp
  calc
    Hsum p m = ∑ i∈range m,W p m i 0*(HS p (p*(i+1)) 2-HS p (p*i) 2):= by
      unfold Hsum
      simp_rw [hshift_sub,←Nat.mul_succ]
    _ = ∑ i∈range m,(W p m i 0-W p m (i+1) 0)*HS p (p*(i+1)) 2:= hp
    _ = _:= by
      apply sum_congr rfl
      intro i hi
      rw [w_diff p m i hm (mem_range.mp hi)]
lemma harmonic_sum2 (m t a : ℕ) (hm : 0 < m) (ht : 1 ≤ t)
    (hN : p*m=p^t*a) (hp7 : 7 ≤ p) (l : ℤ_[p]) (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    D p (3*t+1) ((XN p m)^2*Hsum p m-
      2*l*(XN p m)^3*(WS p m 0+WS p m 1-WS p m 2)):= by
  let X:= XN p m
  have hh:= d_sum p (range m) (fun i=>X^2*HS p (p*(i+1)) 2*
      (W p m i 1+W p m i 2-W p m i 3)-
      2*l*X^3*(W p m i 0+W p m i 1-W p m i 2)) (3*t+1)
      (fun i hi=> bypart_weight p m i t a hm (mem_range.mp hi) ht hN hp7 l hl)
  simp only [sum_sub_distrib,←mul_sum,sum_add_distrib] at hh
  have he : (∑ i∈range m, X^2*HS p (p*(i+1)) 2*(W p m i 1+W p m i 2-W p m i 3))=
      X^2*Hsum p m:= by
    rw [Hsum_byparts p m hm,mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  rw [he] at hh
  exact hh
theorem S2_lead (m t a : ℕ) (hm : 0 < m) (ht : 1 ≤ t)
    (hN : p*m=p^t*a) (ha : ¬p∣a) (hp7 : 7 ≤ p) (l : ℤ_[p])
    (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    D p (3*t+1) (WS p (p*m) 2-WS p m 2+l*(XN p m)^3*(WS p m 1+2*WS p m 2)):= by
  rw [split_ws p m 2 hm (by decide)]
  have hE:= endpoint_sum p m t a 2 hm ht hN ha (by decide) (by decide) hp7 l hl
  have hU:= unit_sum2 p m t a ht hN hp7 l hl
  have hH:= harmonic_sum2 p m t a hm ht hN hp7 l hl
  have hh:= dvd_add (dvd_add hE hU) hH
  convert hh using 1
  simp only [Nat.reduceSub]
  ring
theorem S3_lead (m t a : ℕ) (hm : 0 < m) (ht : 1 ≤ t)
    (hN : p*m=p^t*a) (ha : ¬p∣a) (hp7 : 7 ≤ p) (l : ℤ_[p])
    (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    D p (3*t+1) (WS p (p*m) 3-WS p m 3-l*(XN p m)^3*(WS p m 1-3*WS p m 2)):= by
  rw [split_ws p m 3 hm (by decide)]
  have hE:= endpoint_sum p m t a 3 hm ht hN ha (by decide) (by decide) hp7 l hl
  have hU:= unit_sum3 p m t a ht hN hp7
  have hh:= dvd_add hE hU
  convert hh using 1
  simp only [Nat.reduceSub]
  ring
end
end Dty104
end

-- ScalarIdentity
section
namespace Dty44
open Finset Dty73 Dty42 Dty13
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def V (m i : ℕ) : ℚ:= ((m-1).choose i : ℚ)^2 * ((m-1+i).choose i : ℚ)
lemma V_ratio (m i : ℕ) (hm : 0 < m) (hi : i ≤ m) :
    V m i = (m:ℚ)/((m:ℚ)+i)*pref m i:= by
  have h:= congrArg (fun n : ℕ=> (n:ℚ)) (Nat.choose_mul_succ_eq (m-1+i) i)
  rw [show m-1+i+1=m+i by omega,show (m+i)-i=m by omega] at h
  push_cast at h
  rw [V,pref_binomial m hm i hi]
  have he : ((m-1+i).choose i : ℚ) =
      (m:ℚ)/((m:ℚ)+i)*((m+i).choose i : ℚ):= by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (by positivity : (m:ℚ)+i≠0)).mpr
    simpa [mul_comm] using h
  rw [he]
  ring
lemma V_succ (m i : ℕ) (hm : 0 < m) (hi : i < m) :
    let x:= (m:ℚ)/(i+1:ℕ)
    V m (i+1)=x*(1-x)^2*pref m i:= by
  dsimp
  rw [V_ratio m (i+1) hm (by omega),pref_succ,factor]
  push_cast
  have hi0 : (i:ℚ)+1≠0:= by positivity
  have hi1 : (m:ℚ)+((i:ℚ)+1)≠0:= by positivity
  field_simp [hi0,hi1] <;> ring
lemma diff_V (m i : ℕ) (hm : 0 < m) (hi : i < m) :
    (2*((m:ℚ)/(i+1:ℕ))-((m:ℚ)/(i+1:ℕ))^2)*pref m i - V m i =
      (V m (i+1)-pref m (i+1))-(V m i-pref m i):= by
  rw [V_succ m i hm hi,pref_succ,factor]
  ring
lemma V_end (m : ℕ) (hm : 0 < m) : V m m=0:= by
  simp [V,Nat.choose_eq_zero_of_lt (by omega : m-1 < m)]
lemma V_zero (m : ℕ) : V m 0=1:= by simp [V]
theorem sum_shifted (m : ℕ) (hm : 0 < m) :
    (B (m-1):ℤ_[p])=2*WS p m 1-WS p m 2:= by
  have st (g : ℕ→ℚ) (n : ℕ) : (∑ i∈range n,(g (i+1)-g i))=g n-g 0:= by
    induction n with
    | zero=> simp
    | succ n ih=> rw [sum_range_succ,ih]; ring
  have hr:= st (fun i=>V m i-pref m i) m
  rw [←sum_congr rfl (fun i hi=>diff_V m i hm (mem_range.mp hi))] at hr
  rw [V_end m hm,pref_end hm,V_zero,pref_zero] at hr
  simp only [sub_mul,mul_assoc,sum_sub_distrib,←mul_sum] at hr
  have hw (e : ℕ) (he : e ≤ 3) :
      (∑ i∈range m, (Wnat m i e:ℚ))=∑ i∈range m, ((m:ℚ)/(i+1:ℕ))^e*pref m i:=
    sum_congr rfl (fun i hi=>wrat m i e hm (mem_range.mp hi) he)
  have hv : (∑ i∈range m,V m i)=(B (m-1):ℚ):= by
    unfold B V
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    push_cast
    rfl
  rw [hv,←hw 2 (by decide)] at hr
  have hh:= hw 1 (by decide)
  simp only [pow_one] at hh
  rw [←hh] at hr
  have ht : (B (m-1):ℚ)=2*(∑ i∈range m,(Wnat m i 1:ℚ))-
      ∑ i∈range m,(Wnat m i 2:ℚ):= by linarith
  apply cp_inj p
  have hh:= congrArg (Rat.castHom ℚ_[p]) ht
  simp only [map_natCast,map_mul,map_sub,map_sum] at hh
  rw [map_sub,map_mul,map_natCast]
  have h2 : cp p (2:ℤ_[p])=2:= map_ofNat (cp p) 2
  rw [h2]
  simpa [cp,WS,W,map_sum] using hh
theorem five_s1 (m : ℕ) (hm : 0 < m) :
    5*WS p m 1=(B m:ℤ_[p])+2*(B (m-1):ℤ_[p]):= by
  rw [sum_shifted p m hm,←sum_byparts p m hm]
  ring
def Cterm (m j : ℕ) : ℕ:= m.choose j * (m-1).choose j * (m+j-1).choose j
def C (m : ℕ) : ℕ:= ∑ j∈range (m+1),Cterm m j
lemma Cterm_shift (m i : ℕ) (hm : 0 < m) (hi : i < m) :
    (Cterm m (i+1):ℚ)= (Wnat m i 3:ℚ)-(Wnat m i 2:ℚ):= by
  have h1:= congrArg (fun n : ℕ=> (n:ℚ)) (Nat.choose_mul_succ_eq (m-1) (i+1))
  have h2:= congrArg (fun n : ℕ=> (n:ℚ)) (Nat.choose_succ_right_eq (m+i) i)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h1
  rw [show m+i-i=m by omega] at h2
  push_cast [Nat.cast_sub (show i+1 ≤ m by omega)] at h1 h2
  have hA : ((m-1).choose (i+1):ℚ) =
      (m.choose (i+1):ℚ)*((m:ℚ)-(i+1:ℕ))/(m:ℚ):= by
    apply (eq_div_iff (by positivity : (m:ℚ)≠0)).mpr
    push_cast
    exact h1
  have hB : ((m+i).choose (i+1):ℚ) = ((m+i).choose i:ℚ)*(m:ℚ)/((i:ℚ)+1):=
    (eq_div_iff (by positivity : (i:ℚ)+1≠0)).mpr h2
  unfold Cterm
  rw [show m+(i+1)-1=m+i by omega]
  simp only [Wnat,Nat.cast_mul,Nat.cast_pow]
  rw [hA,hB]
  push_cast
  field_simp [show (m:ℚ)≠0 by positivity,show (i:ℚ)+1≠0 by positivity] <;> ring
theorem scalar_C (m : ℕ) (hm : 0 < m) : (C m:ℤ_[p])=WS p m 1:= by
  rw [weightsS1 p m hm]
  unfold C WS W
  rw [sum_range_succ',Nat.cast_add]
  simp only [Nat.cast_sum]
  have he : Cterm m 0=1:= by simp [Cterm]
  rw [he,Nat.cast_one]
  have hh (i : ℕ) (hi : i∈range m) : (Cterm m (i+1):ℤ_[p])=
      (Wnat m i 3:ℤ_[p])-(Wnat m i 2:ℤ_[p]):= by
    have hr:= congrArg (Rat.castHom ℚ_[p]) (Cterm_shift m i hm (mem_range.mp hi))
    apply cp_inj p
    simpa [cp] using hr
  rw [sum_congr rfl hh,sum_sub_distrib]
  ring
end
end Dty44
end

-- LocalDivisibility
section
namespace Dty117
open MvPolynomial Dty1 Dty2 Dty18
noncomputable section
variable (p : ℕ) (σ : Type*) [Fact p.Prime]
@[simp] theorem prime_natCast : prime p σ = p:= by simp [prime,piv,inc]
theorem cancel_p_left {x y : Loc p σ} (h : prime p σ*x = prime p σ*y) : x=y:= by
  apply intoFrac_injective p σ
  have he:= congrArg (intoFrac p σ) h
  simp only [map_mul,map_natCast,prime_natCast] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) he
theorem gain_succ {k : ℕ} (x y : Loc p σ)
    (h : x=prime p σ ^ k*y) (hr : red p σ 1 y=0) :
    prime p σ ^ (k+1) ∣ x:= by
  obtain ⟨z,hz⟩:= (red_eq_zero_iff p σ 1 y).mp hr
  refine ⟨z,?_⟩
  rw [h,hz,pow_one,pow_succ,mul_assoc]
end
end Dty117
end

-- LocalUnivariate
section
namespace Dty5
open Dty1 Dty2 Dty18
  Dty24
noncomputable section
variable (p : ℕ) [Fact p.Prime]
abbrev Co:= ZMod (p^1)
abbrev ULoc:= Loc p Unit
def rho : ULoc p→+* Polynomial (Co p):=
  (MvPolynomial.uniqueAlgEquiv (Co p) Unit).toRingEquiv.toRingHom.comp (red p Unit 1)
def atVal (a : ℤ_[p]) : ULoc p→+* ℤ_[p]:= value p Unit (fun _=> a)
def revLoc : ULoc p→+* ULoc p:=
  subst p Unit Unit (fun i=> -1-MvPolynomial.X i)
theorem rho_eq_zero_iff (x : ULoc p) :
    rho p x=0 ↔ prime p Unit ∣ x:= by
  constructor
  · intro h
    have h' : red p Unit 1 x=0:= by
      apply (MvPolynomial.uniqueAlgEquiv (Co p) Unit).injective
      simpa [rho] using h
    simpa only [pow_one] using (red_eq_zero_iff p Unit 1 x).mp h'
  · intro h
    have h' : red p Unit 1 x=0:= (red_eq_zero_iff p Unit 1 x).mpr (by simpa only [pow_one])
    simp [rho,h']
theorem rho_degree (k : ℕ) (x y : ULoc p) (he : scale p Unit x=prime p Unit ^ k*y) :
    (rho p y).natDegree ≤ k:= by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  change ((MvPolynomial.uniqueAlgEquiv (Co p) Unit) (red p Unit 1 y)).coeff n=0
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  apply leading_degree p Unit k x y he
  have hne : n ≠ 0:= by omega
  simpa [weight,Finsupp.support_single_ne_zero (default:Unit) hne] using hn
theorem rho_eval (a : ℤ_[p]) (x : ULoc p) :
    (rho p x).eval (PadicInt.toZModPow 1 a) = PadicInt.toZModPow 1 (atVal p a x):= by
  let F:= (Polynomial.evalRingHom (PadicInt.toZModPow 1 a)).comp (rho p)
  let G:= (PadicInt.toZModPow 1).comp (atVal p a)
  suffices he : F=G by exact RingHom.congr_fun he x
  apply IsLocalization.ringHom_ext (Den p Unit)
  apply RingHom.ext
  intro P
  change (rho p (inc p Unit P)).eval (PadicInt.toZModPow 1 a) =
      PadicInt.toZModPow 1 (atVal p a (inc p Unit P))
  change ((MvPolynomial.uniqueAlgEquiv (Co p) Unit) (red p Unit 1 (inc p Unit P))).eval
      (PadicInt.toZModPow 1 a) = _
  rw [red_inc,atVal,value_inc,tr]
  have h : ((Polynomial.evalRingHom (PadicInt.toZModPow 1 a)).comp
      ((MvPolynomial.uniqueAlgEquiv (Co p) Unit).toRingEquiv.toRingHom.comp
      (MvPolynomial.map (PadicInt.toZModPow 1)))) =
      (PadicInt.toZModPow 1).comp (MvPolynomial.eval (fun _ : Unit=>a)):= by
    ext i c <;> simp [MvPolynomial.uniqueAlgEquiv_apply]
  exact RingHom.congr_fun h P
theorem rho_rev (x : ULoc p) :
    rho p (revLoc p x) = (rho p x).comp (-1-Polynomial.X):= by
  let F:= (rho p).comp (revLoc p)
  let G:= (Polynomial.compRingHom (-1-Polynomial.X)).comp (rho p)
  suffices he : F=G by exact RingHom.congr_fun he x
  apply IsLocalization.ringHom_ext (Den p Unit)
  apply RingHom.ext
  intro P
  change rho p (revLoc p (inc p Unit P)) = (rho p (inc p Unit P)).comp _
  unfold revLoc
  rw [subst_inc]
  change (MvPolynomial.uniqueAlgEquiv (Co p) Unit)
    (red p Unit 1 (inc p Unit (substPoly p Unit Unit (fun i=> -1-MvPolynomial.X i) P))) =
    (((MvPolynomial.uniqueAlgEquiv (Co p) Unit) (red p Unit 1 (inc p Unit P))):Polynomial (Co p)).comp _
  rw [red_inc,red_inc]
  let L:= ((MvPolynomial.uniqueAlgEquiv (Co p) Unit).toRingEquiv.toRingHom.comp (tr p Unit 1))
  have h : L.comp (substPoly p Unit Unit (fun i=> -1-MvPolynomial.X i)) =
      (Polynomial.compRingHom (-1-Polynomial.X)).comp L:= by
    ext i c <;> simp [L,tr,MvPolynomial.uniqueAlgEquiv_apply]
  exact RingHom.congr_fun h P
end
end Dty5
end

-- AffineFraction
section
namespace Dty20
open MvPolynomial Dty1 Dty2 Dty18
  Dty24 Dty19
noncomputable section
variable (p : ℕ) (σ : Type*) [Fact p.Prime]
def affineAssign (a : σ→ℤ_[p]) : σ→Poly p σ:= fun i=> C (a i)+piv p σ*X i
def affinePoly (a : σ→ℤ_[p]) : Poly p σ→+* Poly p σ:=
  substPoly p σ σ (affineAssign p σ a)
def affineLoc (a : σ→ℤ_[p]) : Loc p σ→+* Loc p σ:=
  subst p σ σ (affineAssign p σ a)
def translatePoly (a : σ→ℤ_[p]) : Poly p σ→+* Poly p σ:=
  substPoly p σ σ (fun i=>C (a i)+X i)
def translateLoc (a : σ→ℤ_[p]) : Loc p σ→+* Loc p σ:=
  subst p σ σ (fun i=>C (a i)+X i)
theorem affinePoly_factor (a : σ→ℤ_[p]) :
    affinePoly p σ a = (substPoly p σ σ (scaleAssign p σ)).comp (translatePoly p σ a):= by
  ext i c <;> simp [affinePoly,translatePoly,affineAssign,scaleAssign]
theorem affineLoc_factor (a : σ→ℤ_[p]) :
    affineLoc p σ a = (scale p σ).comp (translateLoc p σ a):= by
  apply IsLocalization.ringHom_ext (Den p σ)
  apply RingHom.ext
  intro x
  change affineLoc p σ a (inc p σ x) = scale p σ (translateLoc p σ a (inc p σ x))
  unfold affineLoc scale translateLoc
  rw [subst_inc,subst_inc,subst_inc]
  exact congrArg (inc p σ) (RingHom.congr_fun (affinePoly_factor p σ a) x)
theorem translate_injective (a : σ→ℤ_[p]) : Function.Injective (translatePoly p σ a):= by
  have h : (translatePoly p σ (fun i=>-a i)).comp (translatePoly p σ a) = RingHom.id _:= by
    ext i x <;> simp [translatePoly]
  intro x y he
  exact show x=y from by
    have he':= congrArg (translatePoly p σ (fun i=>-a i)) he
    change ((translatePoly p σ (fun i=>-a i)).comp (translatePoly p σ a)) x =
      ((translatePoly p σ (fun i=>-a i)).comp (translatePoly p σ a)) y at he'
    simpa [h] using he'
theorem scalePoly_injective : Function.Injective (substPoly p σ σ (scaleAssign p σ)):= by
  intro x y e
  apply MvPolynomial.ext
  intro m
  have he:= congrArg (coeff m) e
  change coeff m (dilate (p:ℤ_[p]) x) = coeff m (dilate (p:ℤ_[p]) y) at he
  rw [coeff_dilate,coeff_dilate] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) he
theorem affinePoly_injective (a : σ→ℤ_[p]) : Function.Injective (affinePoly p σ a):= by
  rw [affinePoly_factor]
  exact (scalePoly_injective p σ).comp (translate_injective p σ a)
def affineFrac (a : σ→ℤ_[p]) : Frac p σ→+* Frac p σ:=
  IsFractionRing.lift (g:= (algebraMap (Poly p σ) (Frac p σ)).comp (affinePoly p σ a))
    ((IsFractionRing.injective (Poly p σ) (Frac p σ)).comp
    (affinePoly_injective p σ a))
@[simp] theorem affineFrac_base (a : σ→ℤ_[p]) (x : Poly p σ) :
    affineFrac p σ a (algebraMap (Poly p σ) (Frac p σ) x) =
    algebraMap (Poly p σ) (Frac p σ) (affinePoly p σ a x):= by
  unfold affineFrac
  rw [IsFractionRing.lift_algebraMap]
  rfl
theorem affine_frac_compat (a : σ→ℤ_[p]) (x : Loc p σ) :
    intoFrac p σ (affineLoc p σ a x) = affineFrac p σ a (intoFrac p σ x):= by
  let f:= (intoFrac p σ).comp (affineLoc p σ a)
  let g:= (affineFrac p σ a).comp (intoFrac p σ)
  suffices h : f=g by exact RingHom.congr_fun h x
  apply IsLocalization.ringHom_ext (Den p σ)
  apply RingHom.ext
  intro y
  change intoFrac p σ (affineLoc p σ a (inc p σ y)) =
    affineFrac p σ a (intoFrac p σ (inc p σ y))
  unfold affineLoc
  rw [subst_inc,intoFrac_inc,intoFrac_inc,affineFrac_base]
  rfl
end
end Dty20
end

-- TransferBlocks
section
namespace Dty0
open Finset
noncomputable section
variable {M : Type*} [Monoid M]
def roll (f : ℕ→ M) : ℕ→ M
  | 0=> 1
  | n+1=> f n * roll f n
@[simp] theorem roll_zero (f : ℕ→ M) : roll f 0=1:= rfl
@[simp] theorem roll_succ (f : ℕ→ M) (n : ℕ) : roll f (n+1)= f n * roll f n:= rfl
theorem roll_congr {f g : ℕ→M} (n : ℕ) (h : ∀ i<n, f i=g i) :
    roll f n = roll g n:= by
  induction n with
  | zero=> rfl
  | succ n ih=>
    rw [roll_succ,roll_succ,h n (by omega),ih (fun i hi=> h i (by omega))]
variable {F : Type*} [Field F]
abbrev Mat (F : Type*):= Matrix (Fin 2) (Fin 2) F
def num (x : F) : Mat F:= !![11*x*(x+1)+3,x^2;(x+1)^2,0]
def step (x : F) : Mat F:= (((x+1)^2)⁻¹:F) • num x
def trans (n : ℕ) (t : F) : Mat F:= roll (fun i=> step (t+i)) n
def norm (q : ℕ) (z : F) : Mat F:= (z+1)^2 • trans q ((q:F)*z)
theorem trans_add (m n : ℕ) (t : F) :
    trans (m+n) t=trans n (t+m)*trans m t:= by
  induction n with
  | zero=> simp [trans]
  | succ n ih=>
    simp only [trans, Nat.add_succ, roll_succ] at ih ⊢
    rw [ih,←mul_assoc]
    congr 1
    simp [Nat.cast_add,add_assoc]
theorem trans_blocksAt (q p : ℕ) (t : F) :
    trans (q*p) ((q:F)*t) = roll (fun i=> trans q ((q:F)*(t+i))) p:= by
  induction p with
  | zero=> simp [trans]
  | succ k ih=>
    rw [Nat.mul_succ, trans_add,roll_succ,ih]
    congr 1
    push_cast
    ring
theorem trans_blocks (q p : ℕ) (z : F) :
    trans (q*p) ((q:F)*(p:F)*z) =
      roll (fun i=> trans q ((q:F)*((p:F)*z+i))) p:= by
  rw [mul_assoc,trans_blocksAt]
theorem roll_smul (a : ℕ→F) (b : ℕ→Mat F) (n : ℕ) :
    roll (fun i=> a i • b i) n = (∏ i∈range n,a i) • roll b n:= by
  induction n with
  | zero=> simp
  | succ n ih=>
    rw [roll_succ,roll_succ,prod_range_succ,ih]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (a n)]
theorem trans_num (q : ℕ) (z : F) :
    trans q z = ((∏ i∈range q,(z+i+1)^2)⁻¹:F) •
      roll (fun i=> num (z+i)) q:= by
  simp only [trans,step]
  rw [roll_smul,Finset.prod_inv_distrib]
theorem norm_num (q : ℕ) (hq : 0<q) (z : F) (hz : z+1≠0) :
    norm q z = ((((q:F)^2) * ∏ i∈range (q-1),((q:F)*z+i+1)^2)⁻¹:F) •
        roll (fun i=> num ((q:F)*z+i)) q:= by
  rw [norm,trans_num,smul_smul]
  congr 1
  let u : ℕ→ F:= fun i=> ((q:F)*z+i+1)^2
  have hu : (∏ i∈range q,u i) = (∏ i∈range (q-1),u i) * u (q-1):= by
    nth_rw 1 [show q=q-1+1 by omega]
    rw [prod_range_succ]
  change (z+1)^2 * (∏ i∈range q,u i)⁻¹ =
    ((q:F)^2 * ∏ i∈range (q-1),u i)⁻¹
  have hq1 : ((q - 1 : ℕ):F)+1=(q:F):= by
    rw [Nat.cast_sub (by omega : 1≤q),Nat.cast_one,sub_add_cancel]
  have hEnd : u (q-1) = (q:F)^2 * (z+1)^2:= by
    dsimp only [u]
    rw [add_assoc,hq1,show (q:F)*z+(q:F)=(q:F)*(z+1) by ring,mul_pow]
  rw [hu,hEnd]
  let A : F:= ∏ i∈range (q-1),u i
  change (z+1)^2 * (A*((q:F)^2*(z+1)^2))⁻¹ = ((q:F)^2*A)⁻¹
  by_cases hA : A=0
  · simp [hA]
  by_cases hQ : (q:F)=0
  · simp [hQ]
  field_simp [hA,hQ,hz]
theorem split_scalar (q p : ℕ) (z : F)
    (h : ∀ i<p,(p:F)*z+i+1≠0) :
    trans (q*p) ((q:F)*(p:F)*z) =
      (∏ i∈range p,(((p:F)*z+i+1)^2)⁻¹) •
        roll (fun i=> norm q ((p:F)*z+i)) p:= by
  rw [trans_blocks, ← roll_smul]
  apply roll_congr
  intro i hi
  rw [norm,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ (h i hi)),one_smul]
end
end Dty0
end

-- TransferLift
section
namespace Dty83
open Finset MvPolynomial Dty1 Dty2 Dty0
noncomputable section
variable (p : ℕ) (σ : Type*) [Fact p.Prime]
theorem value_clear (s : σ→ ℤ_[p]) (x : Loc p σ) (a b : Poly p σ)
    (h : intoFrac p σ x * algebraMap (Poly p σ) (Frac p σ) b =
      algebraMap (Poly p σ) (Frac p σ) a) :
    value p σ s x * MvPolynomial.eval s b = MvPolynomial.eval s a:= by
  have h' : x * inc p σ b = inc p σ a:= intoFrac_injective p σ <| by
    simpa using h
  simpa using congrArg (value p σ s) h'
variable {F : Type*} [Field F]
theorem norm_split_clear (q p : ℕ) (z : F) (hp : 0<p)
    (h : ∀ i<p,(p:F)*z+i+1≠0) :
    ((p:F)^2*(∏ i∈range (p-1),((p:F)*z+i+1)^2)) • norm (q*p) z =
      roll (fun i=> norm q ((p:F)*z+i)) p:= by
  rw [Dty0.norm, smul_smul, Nat.cast_mul, split_scalar q p z h,smul_smul]
  let f : ℕ→F:= fun i=> (((p:F)*z+i+1)^2)⁻¹
  have he : (∏ i∈range p,f i) = (∏ i∈range (p-1),f i)*f (p-1):= by
    nth_rw 1 [show p=p-1+1 by omega]
    rw [prod_range_succ]
  have hcast : ((p-1:ℕ):F)+1=p:= by
    rw [Nat.cast_sub (by omega : 1≤p),Nat.cast_one,sub_add_cancel]
  have hl : f (p-1) = (((p:F)*(z+1))^2)⁻¹:= by
    dsimp [f]; rw [add_assoc,hcast]; congr 2; ring
  have hlast : (p:F)*(z+1) ≠ 0:= by
    simpa only [Nat.cast_sub (by omega : 1≤p),Nat.cast_one,sub_add_cancel,add_assoc,mul_add,mul_one]
      using h (p-1) (by omega)
  have hn : (∏ i∈range (p-1),((p:F)*z+i+1)^2) ≠ 0:= by
    apply prod_ne_zero_iff.mpr
    intro i hi
    exact pow_ne_zero _ (h i (by simp only [mem_range] at hi; omega))
  have he' : ((p:F)^2*(∏ i∈range (p-1),((p:F)*z+i+1)^2))*(z+1)^2 *
      (∏ i∈range p,f i) = 1:= by
    rw [he,hl]
    have hprod : (∏ i∈range (p-1),f i) =
        (∏ i∈range (p-1),((p:F)*z+i+1)^2)⁻¹:= by
      simp only [f,prod_inv_distrib]
    rw [hprod]
    let a : F:= ((p:F)*(z+1))^2
    let b : F:= ∏ i∈range (p-1),((p:F)*z+i+1)^2
    calc
      _ = (a*b)*(a⁻¹*b⁻¹):= by dsimp [a,b]; rw [mul_pow]; ac_rfl
      _ = (a*a⁻¹)*(b*b⁻¹):= by ac_rfl
      _ = 1:= by rw [mul_inv_cancel₀ (pow_ne_zero _ hlast),mul_inv_cancel₀ hn,one_mul]
  change (_ * (z+1)^2 * (∏ i∈range p,f i)) • _ = _
  rw [he',one_smul]
theorem roll_defect {R : Type*} [CommRing R] (r : R) (f g : ℕ→ Mat R) (n : ℕ)
    (h : ∀ i<n, ∃ D : Mat R, f i-g i=r • D) :
    ∃ D : Mat R, roll f n-roll g n=r • D:= by
  induction n with
  | zero=> exact ⟨0,by simp⟩
  | succ n ih=>
    obtain ⟨E,hE⟩:= ih (fun i hi=> h i (by omega))
    obtain ⟨D,hD⟩:= h n (by omega)
    refine ⟨D*roll f n+g n*E,?_⟩
    rw [roll_succ,roll_succ,smul_add,←smul_mul_assoc,←mul_smul_comm,←hD,←hE,sub_mul,mul_sub]
    abel
end
end Dty83
end

-- TransferDescent
section
namespace Dty3
open Dty1 Dty2 Dty18
  Dty20 Dty0 Dty83
open Matrix Finset
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
def mmap (f : R→+* S) : Mat R→+* Mat S:= RingHom.mapMatrix f
lemma mmap_smul (f : R→+* S) (r : R) (A : Mat R) :
    mmap f (r • A) = f r • mmap f A:= by
  ext i j
  change f (r*A i j)=f r*f (A i j)
  exact map_mul f _ _
lemma mmap_comp {T : Type*} [CommRing T] (f : R→+* S) (g : S→+* T) (A : Mat R) :
    mmap (g.comp f) A = mmap g (mmap f A):= by
  rfl
lemma mmap_roll (f : R→+* S) (A : ℕ→Mat R) (n : ℕ) :
    mmap f (roll A n) = roll (fun i=>mmap f (A i)) n:= by
  induction n with
  | zero=> simp
  | succ n ih=> simp [ih]
variable (p : ℕ) (σ : Type*) [Fact p.Prime]
lemma scale_p (k : ℕ) : scale p σ (prime p σ ^ k) = prime p σ ^ k:= by
  simp [scale]
lemma translate_p (a : σ→ℤ_[p]) (k : ℕ) :
    translateLoc p σ a (prime p σ ^ k) = prime p σ ^ k:= by
  simp [translateLoc]
theorem roll_digit_defect (a : ℕ→σ→ℤ_[p]) (A B : Mat (Loc p σ)) (n k : ℕ)
    (h : ∃ E : Mat (Loc p σ), A-B=prime p σ ^ k • E) :
    ∃ D : Mat (Loc p σ),
      roll (fun i=>mmap (affineLoc p σ (a i)) A) n -
      roll (fun i=>mmap (affineLoc p σ (a i)) B) n =
        prime p σ ^ k • mmap (scale p σ) D:= by
  obtain ⟨E,hE⟩:= h
  have hblock (i : ℕ) :
      ∃ T : Mat (Loc p σ), mmap (translateLoc p σ (a i)) A -
        mmap (translateLoc p σ (a i)) B = prime p σ ^ k • T:= by
    refine ⟨mmap (translateLoc p σ (a i)) E,?_⟩
    rw [←map_sub,hE,mmap_smul,translate_p]
  obtain ⟨D,hD⟩:= roll_defect (prime p σ ^ k)
    (fun i=>mmap (translateLoc p σ (a i)) A)
    (fun i=>mmap (translateLoc p σ (a i)) B) n (fun i _=> hblock i)
  refine ⟨D,?_⟩
  have hd:= congrArg (mmap (scale p σ)) hD
  rw [map_sub,mmap_roll,mmap_roll,mmap_smul,scale_p] at hd
  simpa only [affineLoc_factor,mmap_comp] using hd
theorem frac_prime (k : ℕ) :
    intoFrac p σ (prime p σ ^ k)=(p:Frac p σ)^k:= by
  simp [prime,piv]
theorem remove_prime_two {k : ℕ} (hk : 2≤k) (A D : Mat (Frac p σ))
    (h : (p:Frac p σ)^2 • A=(p:Frac p σ)^k • D) :
    A=(p:Frac p σ)^(k-2) • D:= by
  ext i j
  have he:= congrArg (fun X : Mat (Frac p σ)=> X i j) h
  simp only [Matrix.smul_apply,smul_eq_mul] at he ⊢
  apply mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  rw [he,←mul_assoc,←pow_add,Nat.add_sub_of_le hk]
end
end Dty3
end

-- TransferReflect
section
namespace Dty22
open Finset Matrix Dty0
noncomputable section
variable {M : Type*} [Monoid M]
theorem roll_head (f : ℕ→M) (n : ℕ) :
    roll f (n+1)=roll (fun i=> f (i+1)) n * f 0:= by
  induction n with
  | zero=> simp
  | succ n ih=> rw [roll_succ,ih,roll_succ,mul_assoc]
variable {F : Type*} [Field F]
theorem numerator_dual (x : F) :
    num (-x-1)=(num x)ᵀ:= by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [num] <;> ring
theorem roll_reflect (f : ℕ→Mat F) (n : ℕ) :
    (roll f n)ᵀ = roll (fun i=> (f (n-1-i))ᵀ) n:= by
  induction n with
  | zero=> simp
  | succ n ih=>
    rw [roll_succ,transpose_mul,ih,roll_head]
    congr 1
    · apply roll_congr
      intro i hi
      rw [show n+1-1-(i+1)=n-1-i by omega]
def reg (q : ℕ) (z : F) : Mat F:=
  ((((q:F)^2) * ∏ i∈range (q-1),((q:F)*z+i+1)^2)⁻¹:F) •
        roll (fun i=> num ((q:F)*z+i)) q
theorem reg_norm (q : ℕ) (hq : 0<q) (z : F) (hz : z+1≠0) :
    reg q z = norm q z:= (norm_num q hq z hz).symm
theorem scalar_reflect (q : ℕ) (z : F) :
    (∏ i∈range (q-1),((q:F)*(-1-z)+i+1)^2) =
      ∏ i∈range (q-1),((q:F)*z+i+1)^2:= by
  refine prod_bij (fun i _=> q-2-i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi ⊢
    omega
  · intro i hi j hj he
    rw [mem_range] at hi hj
    omega
  · intro i hi
    rw [mem_range] at hi
    exact ⟨q-2-i,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    rw [mem_range] at hi
    have h : ((q-2-i:ℕ):F)=(q:F)-2-(i:F):= by
      rw [Nat.cast_sub (by omega : i≤q-2),Nat.cast_sub (by omega : 2≤q),Nat.cast_ofNat]
    rw [h,show (q:F)*(-1-z)+(i:F)+1=-((q:F)*z+((q:F)-2-i)+1) by ring,neg_sq]
theorem reg_reflect (q : ℕ) (z : F) :
    reg q (-1-z)=(reg q z)ᵀ:= by
  unfold reg
  rw [scalar_reflect,transpose_smul,roll_reflect]
  congr 1
  apply roll_congr
  intro i hi
  have h : ((q-1-i:ℕ):F)=(q:F)-1-(i:F):= by
    rw [Nat.cast_sub (by omega : i≤q-1),Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
  rw [h,←numerator_dual]
  congr 1
  ring
end
end Dty22
end

-- TransferAction
section
namespace Dty36
open Finset Matrix Dty0
noncomputable section
variable {F : Type*} [Field F] [CharZero F]
def state (B : ℕ→F) (n : ℕ) : Fin 2→ F:= ![B n, if n=0 then 0 else B (n-1)]
theorem step_act (B : ℕ→ F)
    (hrec : ∀ n:ℕ, ((n:F)+1)^2*B (n+1) =
      (11*(n:F)*((n:F)+1)+3)*B n+(n:F)^2*state B n 1)
    (n : ℕ) :
    (step (n:F)).mulVec (state B n) = state B (n+1):= by
  ext i
  fin_cases i
  · have hn : (n:F)+1≠0:= by exact_mod_cast (Nat.succ_ne_zero n)
    have he : ((((n:F)+1)^2)⁻¹) * ((11*(n:F)*((n:F)+1)+3)*B n +
      ((n:F)^2)*(state B n 1)) = B (n+1):= by
      rw [←hrec n,inv_mul_cancel_left₀ (pow_ne_zero _ hn)]
    simpa [step,num,Matrix.mulVec,dotProduct,Fin.sum_univ_two,state,mul_add,mul_assoc] using he
  · have hn : (n:F)+1≠0:= by exact_mod_cast (Nat.succ_ne_zero n)
    simp [step, Matrix.mulVec, dotProduct, Fin.sum_univ_two, state,num,hn]
theorem trans_act (B : ℕ→ F)
    (hrec : ∀ n:ℕ, ((n:F)+1)^2*B (n+1) =
      (11*(n:F)*((n:F)+1)+3)*B n+(n:F)^2*state B n 1)
    (n k : ℕ) :
    (trans k (n:F)).mulVec (state B n) = state B (n+k):= by
  induction k with
  | zero=> simp [Dty0.trans]
  | succ k ih=>
    unfold Dty0.trans at ih ⊢
    rw [roll_succ,←mulVec_mulVec,ih,←Nat.cast_add,step_act B hrec,
      Nat.add_succ]
    rfl
end
end Dty36
end

-- RegularLifts
section
namespace Dty10
open Finset Matrix MvPolynomial Dty1 Dty2 Dty18
  Dty20 Dty19 Dty5
  Dty0 Dty22 Dty36 Dty3 Dty83
noncomputable section
variable {F G : Type*} [Field F] [Field G]
def nMat {R : Type*} [CommRing R] (x : R) : Mat R:= !![11*x*(x+1)+3,x^2;(x+1)^2,0]
lemma mmap_nMat {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+* S) (x : R) : mmap f (nMat x)=nMat (f x):= by
  have h11 : f (11:R)=11:= by exact map_ofNat f 11
  have h3 : f (3:R)=3:= by exact map_ofNat f 3
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mmap,nMat,h11,h3]
lemma map_num (f : F→+* G) (x : F) :
    mmap f (num x)=num (f x):= mmap_nMat f x
lemma map_reg (f : F→+* G) (q : ℕ) (z : F) :
    mmap f (reg q z)=reg q (f z):= by
  simp only [reg,mmap_smul,map_inv₀,map_mul,map_pow,map_prod,map_add,map_natCast,map_one]
  rw [mmap_roll]
  congr 1
  apply roll_congr
  intro i hi
  simp [map_num]
theorem reg_act [CharZero F] (B : ℕ→F)
    (hrec : ∀ n:ℕ,((n:F)+1)^2*B (n+1) =
      (11*(n:F)*((n:F)+1)+3)*B n+(n:F)^2*state B n 1)
    (q a : ℕ) (hq : 0 < q) :
    (reg q (a:F)).mulVec (state B (q*a)) = ((a:F)+1)^2 • state B (q*(a+1)):= by
  rw [reg_norm q hq _ (by exact_mod_cast (Nat.succ_ne_zero a)),Dty0.norm,
    Matrix.smul_mulVec,←Nat.cast_mul,trans_act B hrec,Nat.mul_succ]
theorem reg_zero_last (q : ℕ) (hq : 0 < q) (i : Fin 2) :
    (reg q (0:F)) i 1=0:= by
  have hprod : (roll (fun j=> num ((q:F)*(0:F)+j)) q : Mat F) i 1=0:= by
    obtain ⟨k,rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
    rw [roll_head]
    simp [Matrix.mul_apply,Fin.sum_univ_two,num]
  rw [reg,Matrix.smul_apply,hprod,smul_zero]
variable (p : ℕ) [Fact p.Prime]
abbrev Fr:= Frac p Unit
def Z : Fr p:= coord p Unit ()
def RF (q : ℕ) : Mat (Fr p):= reg q (Z p)
def denPoly (q : ℕ) : Poly p Unit:=
  ((q:Poly p Unit)^2) * ∏ i∈range (q-1),((q:Poly p Unit)*MvPolynomial.X ()+(i:Poly p Unit)+1)^2
def numPoly (q : ℕ) : Mat (Poly p Unit):=
  roll (fun i=> nMat ((q:Poly p Unit)*MvPolynomial.X ()+(i:Poly p Unit))) q
lemma denPoly_map (q : ℕ) :
    algebraMap (Poly p Unit) (Fr p) (denPoly p q) =
      (q:Fr p)^2 * ∏ i∈range (q-1),((q:Fr p)*Z p+i+1)^2:= by
  simp [denPoly,Z,coord]
lemma numPoly_map (q : ℕ) :
    mmap (algebraMap (Poly p Unit) (Fr p)) (numPoly p q) =
      roll (fun i=> num ((q:Fr p)*Z p+i)) q:= by
  rw [numPoly,mmap_roll]
  apply roll_congr
  intro i hi
  rw [mmap_nMat]
  simp [nMat,num,Z,coord]
lemma denPoly_value (q : ℕ) (a : ℤ_[p]) :
    MvPolynomial.eval (fun _ : Unit=> a) (denPoly p q)=
      (q:ℤ_[p])^2 * ∏ i∈range (q-1),((q:ℤ_[p])*a+i+1)^2:= by
  simp [denPoly]
lemma numPoly_value (q : ℕ) (a : ℤ_[p]) :
    mmap (MvPolynomial.eval (fun _ : Unit=> a)) (numPoly p q) =
      roll (fun i=> nMat ((q:ℤ_[p])*a+i)) q:= by
  rw [numPoly,mmap_roll]
  apply roll_congr
  intro i hi
  rw [mmap_nMat]
  simp
theorem poly_nonzero_at_nat (q : ℕ) (hq : 0 < q) (a : ℕ) :
    algebraMap (Poly p Unit) (Fr p) (denPoly p q) ≠ 0:= by
  intro he
  have he0 : denPoly p q=0:= (IsFractionRing.injective (Poly p Unit) (Fr p)) (by simpa using he)
  have hx:= congrArg (MvPolynomial.eval (fun _ : Unit=>(a:ℤ_[p]))) he0
  rw [denPoly_value,map_zero] at hx
  have hw : ((q:ℤ_[p])^2)*∏ i∈range (q-1),((q:ℤ_[p])*(a:ℤ_[p])+i+1)^2 ≠ 0:= by
    apply mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
    apply prod_ne_zero_iff.mpr
    intro i hi
    apply pow_ne_zero
    exact_mod_cast (Nat.succ_ne_zero (q*a+i))
  exact hw hx
theorem evaluate_scaled_lift (q a : ℕ) (hq : 0 < q) (c : ℤ_[p]) (L : Mat (ULoc p))
    (hL : mmap (intoFrac p Unit) L=algebraMap ℤ_[p] (Fr p) c • RF p q) :
    mmap ((algebraMap (ℤ_[p]) ℚ_[p]).comp (atVal p (a:ℤ_[p]))) L =
      (algebraMap ℤ_[p] ℚ_[p] c) • reg q (a:ℚ_[p]):= by
  have hmat : (algebraMap (Poly p Unit) (Fr p) (denPoly p q)) • (mmap (intoFrac p Unit) L) =
    mmap (algebraMap (Poly p Unit) (Fr p)) ((MvPolynomial.C c : Poly p Unit) • numPoly p q):= by
    have hd : (q:Fr p)^2 * ∏ i∈range (q-1),((q:Fr p)*Z p+i+1)^2 ≠ 0:= by
      simpa only [denPoly_map] using poly_nonzero_at_nat p q hq a
    have hc : algebraMap (Poly p Unit) (Fr p) (MvPolynomial.C c) =
      algebraMap ℤ_[p] (Fr p) c:= (IsScalarTower.algebraMap_apply ℤ_[p] (Poly p Unit) (Fr p) c).symm
    rw [hL,RF,reg,denPoly_map,mmap_smul,hc,numPoly_map,smul_comm _ (algebraMap ℤ_[p] (Fr p) c),
      smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hd, mul_one]
  have hvals (i j : Fin 2):=
    value_clear p Unit (fun _=>(a:ℤ_[p])) (L i j) (((MvPolynomial.C c : Poly p Unit) • numPoly p q) i j) (denPoly p q) (by
      have h:= congrArg (fun X : Mat (Fr p)=> X i j) hmat
      simpa [mmap,smul_eq_mul,mul_comm] using h)
  have hMv : (MvPolynomial.eval (fun _ : Unit=>(a:ℤ_[p])) (denPoly p q)) •
      mmap (atVal p a) L =
      c • mmap (MvPolynomial.eval (fun _ : Unit=>(a:ℤ_[p]))) (numPoly p q):= by
    ext i j
    simpa [mmap,smul_eq_mul,mul_comm,atVal] using hvals i j
  have he:= congrArg (mmap (algebraMap (ℤ_[p]) ℚ_[p])) hMv
  rw [mmap_smul,←mmap_comp,denPoly_value,mmap_smul,numPoly_value,mmap_roll] at he
  simp only [map_mul,map_pow,map_prod,map_add,map_natCast,map_one,mmap_nMat] at he
  rw [reg]
  let b : ℚ_[p]:= (q:ℚ_[p])^2*∏ i∈range (q-1),((q:ℚ_[p])*(a:ℚ_[p])+i+1)^2
  have hne : b≠0:= by
    dsimp [b]
    apply mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
    apply prod_ne_zero_iff.mpr
    intro i hi
    apply pow_ne_zero
    exact_mod_cast (Nat.succ_ne_zero (q*a+i))
  have he' : b • mmap ((algebraMap (ℤ_[p]) ℚ_[p]).comp (atVal p a)) L =
      (algebraMap ℤ_[p] ℚ_[p] c) • roll (fun i=>num ((q:ℚ_[p])*(a:ℚ_[p])+i)) q:= he
  change mmap ((algebraMap (ℤ_[p]) ℚ_[p]).comp (atVal p a)) L =
    (algebraMap ℤ_[p] ℚ_[p] c) • (b⁻¹ • _)
  rw [smul_comm (algebraMap ℤ_[p] ℚ_[p] c) (b⁻¹),←he',smul_smul,inv_mul_cancel₀ hne,one_smul]
end
end Dty10
end

-- RegApprox
section
namespace Dty84
open Matrix Finset Dty1 Dty2 Dty18
open Dty5 Dty20 Dty19
open Dty0 Dty22 Dty83 Dty10 Dty3
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def U (z : Fr p) : Fr p:= ∏ i∈range (p-1),((p:Fr p)*z+i+1)^2
def UL : ULoc p:=
  inc p Unit (∏ i∈range (p-1),(piv p Unit*MvPolynomial.X ()+(i:Poly p Unit)+1)^2)
lemma uFrac : intoFrac p Unit (UL p)=U p (Z p):= by
  simp [UL,U,piv,Z,coord]
lemma uUnit : IsUnit (UL p):= by
  unfold UL
  rw [map_prod]
  have single (i : ℕ) (hi : i ∈ range (p-1)) :
      IsUnit (inc p Unit ((piv p Unit*MvPolynomial.X ()+(i:Poly p Unit)+1)^2)):= by
    rw [map_pow]
    have h0 : 0 < i + 1:= by omega
    have hp : i + 1 < p:= by have:= mem_range.mp hi; omega
    let d : Den p Unit:= affineDen p Unit ((i + 1 : ℕ) : ℤ_[p])
      (unit_nat p (i+1) (Nat.not_dvd_of_pos_of_lt h0 hp)) 1 (by decide) ()
    have h : IsUnit (inc p Unit (d:Poly p Unit)):= IsLocalization.map_units (ULoc p) d
    apply IsUnit.pow
    have he : (d:Poly p Unit)=piv p Unit*MvPolynomial.X ()+(i:Poly p Unit)+1:= by
      simp [d,affineDen]
      ring
    rwa [←he]
  generalize hh : range (p-1) = s
  have sub : s ⊆ range (p-1):= by rw [←hh]
  clear hh
  induction s using Finset.induction_on with
  | empty=> simp
  | @insert i s hin ih=>
    rw [prod_insert hin]
    exact (single i (sub (mem_insert_self _ _))).mul (ih (fun j hj=> sub (mem_insert_of_mem hj)))
lemma uSymm (z : Fr p) : U p (-1-z)=U p z:= scalar_reflect p z
theorem affine_ne (a b : ℤ_[p]) (ha : a≠0) :
    (algebraMap ℤ_[p] (Fr p) a)*Z p+algebraMap ℤ_[p] (Fr p) b ≠ 0:= by
  have he : algebraMap (Poly p Unit) (Fr p) (MvPolynomial.C a*MvPolynomial.X ()+MvPolynomial.C b) =
      (algebraMap ℤ_[p] (Fr p) a)*Z p+algebraMap ℤ_[p] (Fr p) b:= by
    have hC (x : ℤ_[p]) : algebraMap (Poly p Unit) (Fr p) (MvPolynomial.C x) =
      algebraMap ℤ_[p] (Fr p) x:= (IsScalarTower.algebraMap_apply ℤ_[p] (Poly p Unit) (Fr p) x).symm
    simp only [map_add,map_mul,hC,Z,coord]
  intro he0
  have hPoly : MvPolynomial.C a*MvPolynomial.X ()+MvPolynomial.C b=0:=
    (IsFractionRing.injective (Poly p Unit) (Fr p)) (by rw [he,map_zero,he0])
  have hc:= congrArg (MvPolynomial.coeff (Finsupp.single () 1)) hPoly
  simp [MvPolynomial.coeff_C_mul,MvPolynomial.X,MvPolynomial.coeff_monomial,MvPolynomial.coeff_C] at hc
  have hs : (0 : Unit→₀ ℕ) ≠ Finsupp.single () 1:= by
    intro h
    have h:= congrArg (fun f : Unit→₀ ℕ=> f ()) h
    simp at h
  exact ha (by simpa [hs] using hc)
lemma Z_add_one_ne : Z p+1≠0:= by
  simpa using affine_ne p (1:ℤ_[p]) 1 one_ne_zero
lemma digit_ne (i : ℕ) : (p:Fr p)*Z p+i+1≠0:= by
  simpa [add_assoc] using affine_ne p (p:ℤ_[p]) (i+1:ℕ)
    (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero)
lemma affine_Z (i : ℕ) : affineFrac p Unit (fun _=> (i:ℤ_[p])) (Z p)=
    (p:Fr p)*Z p+i:= by
  unfold Z coord
  rw [affineFrac_base]
  simp [affinePoly,affineAssign,piv,add_comm]
theorem split_RF (q : ℕ) (hq : 0<q) :
    ((p:Fr p)^2*U p (Z p)) • RF p (q*p) =
      roll (fun i=> reg q ((p:Fr p)*Z p+i)) p:= by
  let v : Fr p:= Z p
  have hp : 0<p:= (Fact.out:p.Prime).pos
  have hDn : ∀ i<p, (p:Fr p)*v+i+1≠0:= fun i _=>digit_ne p i
  unfold RF U
  rw [reg_norm (q*p) (Nat.mul_pos hq hp) _ (Z_add_one_ne p),norm_split_clear q p _ hp hDn]
  apply roll_congr
  intro i hi
  exact (reg_norm q hq _ (digit_ne p i)).symm
theorem step_approx (q k : ℕ) (hq : 0<q) (hk : 2≤k) (A B : Mat (ULoc p))
    (hA : mmap (intoFrac p Unit) A=RF p (q*p))
    (hB : mmap (intoFrac p Unit) B=RF p q)
    (h : ∃ D : Mat (ULoc p), A-B=prime p Unit ^ k • D) :
    ∃ W : Mat (ULoc p), U p (Z p) • (RF p (q*p*p)-RF p (q*p)) =
      (p:Fr p)^(k-2) • mmap (intoFrac p Unit) (mmap (scale p Unit) W):= by
  obtain ⟨W,hw⟩:= roll_digit_defect p Unit (fun i _=>(i:ℤ_[p])) A B p k h
  refine ⟨W,remove_prime_two p Unit hk _ _ ?_⟩
  have he:= congrArg (mmap (intoFrac p Unit)) hw
  rw [map_sub,mmap_roll,mmap_roll,mmap_smul,frac_prime] at he
  have hA' (i : ℕ) : mmap (intoFrac p Unit) (mmap (affineLoc p Unit (fun _=>(i:ℤ_[p]))) A) =
      reg (q*p) ((p:Fr p)*Z p+i):= by
    have ht : (intoFrac p Unit).comp (affineLoc p Unit (fun _=>(i:ℤ_[p]))) =
        (affineFrac p Unit (fun _=>(i:ℤ_[p]))).comp (intoFrac p Unit):=
      RingHom.ext (affine_frac_compat p Unit _)
    rw [←mmap_comp,ht,mmap_comp,hA,RF,map_reg,affine_Z]
  have hB' (i : ℕ) : mmap (intoFrac p Unit) (mmap (affineLoc p Unit (fun _=>(i:ℤ_[p]))) B) =
      reg q ((p:Fr p)*Z p+i):= by
    have ht : (intoFrac p Unit).comp (affineLoc p Unit (fun _=>(i:ℤ_[p]))) =
        (affineFrac p Unit (fun _=>(i:ℤ_[p]))).comp (intoFrac p Unit):=
      RingHom.ext (affine_frac_compat p Unit _)
    rw [←mmap_comp,ht,mmap_comp,hB,RF,map_reg,affine_Z]
  simp only [hA',hB'] at he
  rw [smul_smul,smul_sub,split_RF p (q*p) (Nat.mul_pos hq (Fact.out:p.Prime).pos),
    split_RF p q hq]
  exact he
end
end Dty84
end

-- RegInvolution
section
namespace Dty85
open MvPolynomial Matrix Dty1 Dty2 Dty5
open Dty0 Dty3 Dty22 Dty10 Dty84
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def revPoly : Poly p Unit→+* Poly p Unit:= substPoly p Unit Unit (fun i=> -1-X i)
lemma revPoly_two : (revPoly p).comp (revPoly p)=RingHom.id _:= by
  ext i c <;> simp [revPoly]
lemma revPoly_inj : Function.Injective (revPoly p):= by
  intro a b h
  have he:= congrArg (revPoly p) h
  change ((revPoly p).comp (revPoly p)) a = ((revPoly p).comp (revPoly p)) b at he
  simpa [revPoly_two] using he
def revFrac : Fr p→+* Fr p:=
  IsFractionRing.lift (g:= (algebraMap (Poly p Unit) (Fr p)).comp (revPoly p))
    ((IsFractionRing.injective (Poly p Unit) (Fr p)).comp (revPoly_inj p))
@[simp] lemma revFrac_base (x : Poly p Unit) :
    revFrac p (algebraMap (Poly p Unit) (Fr p) x)=
      algebraMap (Poly p Unit) (Fr p) (revPoly p x):= by
  unfold revFrac
  rw [IsFractionRing.lift_algebraMap]
  rfl
lemma rev_z : revFrac p (Z p)=-1-Z p:= by
  unfold Z Dty19.coord
  rw [revFrac_base]
  simp [revPoly]
lemma rev_compat (x : ULoc p) :
    revFrac p (intoFrac p Unit x)=intoFrac p Unit (revLoc p x):= by
  let f:= (revFrac p).comp (intoFrac p Unit)
  let g:= (intoFrac p Unit).comp (revLoc p)
  suffices h : f=g by exact RingHom.congr_fun h x
  apply IsLocalization.ringHom_ext (Den p Unit)
  apply RingHom.ext
  intro a
  change revFrac p (intoFrac p Unit (inc p Unit a))=
    intoFrac p Unit (revLoc p (inc p Unit a))
  unfold revLoc
  rw [subst_inc,intoFrac_inc,intoFrac_inc,revFrac_base]
  rfl
lemma rev_RF (q : ℕ) :
    mmap (revFrac p) (RF p q)=(RF p q)ᵀ:= by
  rw [RF,map_reg,rev_z,reg_reflect]
lemma rev_U : revFrac p (U p (Z p))=U p (Z p):= by
  simp only [U,map_prod,map_pow,map_add,map_mul,map_natCast,map_one,rev_z]
  exact uSymm p (Z p)
end
end Dty85
end

-- CubicInterpolation
section
namespace Dty118
variable {R : Type*} [CommRing R]
theorem interpolate (u v w : R) (h750 : IsUnit (750 : R))
    (h1 : 3*u+3*v+w=0) (h2 : 19*u+38*v+6*w=0)
    (h3 : 147*u+441*v+57*w=0) : u=0 ∧ v=0 ∧ w=0:= by
  have hu : (750:R)*u=0:= by linear_combination (-480:R)*h1 + (270:R)*h2 - (20:R)*h3
  have hv : (750:R)*v=0:= by linear_combination (-201:R)*h1 + (24:R)*h2 + (1:R)*h3
  have hw : (750:R)*w=0:= by linear_combination (2793:R)*h1 - (882:R)*h2 + (57:R)*h3
  exact ⟨h750.mul_left_cancel (by simpa using hu),
    h750.mul_left_cancel (by simpa using hv), h750.mul_left_cancel (by simpa using hw)⟩
theorem rankOne (u v w : R) (h2unit : IsUnit (2 : R)) (h3unit : IsUnit (3 : R)) (h750 : IsUnit (750 : R))
    (h1 : (u+v)*3+w=0) (h2 : (2*u+4*v)*19+4*w*3=0)
    (h3 : (3*u+9*v)*147+9*w*19=0) : u=0 ∧ v=0 ∧ w=0:= by
  apply interpolate u v w h750
  · linear_combination h1
  · apply h2unit.mul_left_cancel
    linear_combination h2
  · apply h3unit.mul_left_cancel
    linear_combination h3
theorem bottomQuartic (u v w : R) (h750 : IsUnit (750 : R))
    (h2unit : IsUnit (2 : R)) (h3unit : IsUnit (3 : R)) (h4unit : IsUnit (4 : R))
    (h1 : ((1+1)^2*(u+v))*3+(1*(1+1))^2*w*1=0)
    (h2 : ((2+1)^2*(2*u+4*v))*19+(2*(2+1))^2*w*3=0)
    (h3 : ((3+1)^2*(3*u+9*v))*147+(3*(3+1))^2*w*19=0) :
    u=0 ∧ v=0 ∧ w=0:= by
  apply rankOne u v w h2unit h3unit h750
  · apply h4unit.mul_left_cancel
    linear_combination h1
  · apply (h3unit.pow 2).mul_left_cancel
    linear_combination h2
  · apply (h4unit.pow 2).mul_left_cancel
    linear_combination h3
theorem upperQuartic (u v : R) (h144 : IsUnit (144 : R))
    (h1 : 3*(2*u+4*v)=0) (h2 : 19*(6*u+36*v)=0) (h3 : 147*(12*u+144*v)=0) :
    u=0 ∧ v=0:= by
  have hU1 : (2736:R)*u=0:= by linear_combination (684:R)*h1-(12:R)*h2
  have hV1 : (2736:R)*v=0:= by linear_combination (-114:R)*h1+6*h2
  have hU2 : (105840:R)*u=0:= by linear_combination (21168:R)*h1-12*h3
  have hV2 : (105840:R)*v=0:= by linear_combination (-1764:R)*h1+6*h3
  have hu : (144:R)*u=0:= by linear_combination (-116:R)*hU1+3*hU2
  have hv : (144:R)*v=0:= by linear_combination (-116:R)*hV1+3*hV2
  exact ⟨h144.mul_left_cancel (by simpa using hu), h144.mul_left_cancel (by simpa using hv)⟩
theorem symmetricShape (a b c d : R) (h2 : IsUnit (2:R))
    (hr₃ : c = -c+4*d) (hconst : -a+b-c+d=0) :
    a=b-d ∧ c=2*d:= by
  have hc : (2:R)*(c-2*d)=0:= by linear_combination hr₃
  have he : c-2*d=0:= h2.mul_left_cancel (by simpa using hc)
  constructor
  · linear_combination -hconst - he
  · linear_combination he
end Dty118
end

-- QuarticShape
section
namespace Dty119
open Polynomial Finset Dty118
noncomputable section
variable {R : Type*} [CommRing R]
def f4 (a b c d : R) : R[X]:= C a*X+C b*X^2+C c*X^3+C d*X^4
theorem quartic_repr (P : R[X]) (h : P.natDegree≤4) (h0 : P.coeff 0=0) :
    P=f4 (P.coeff 1) (P.coeff 2) (P.coeff 3) (P.coeff 4):= by
  nth_rw 1 [P.as_sum_range_C_mul_X_pow' (n:=5) (by omega)]
  simp [f4,sum_range_succ,h0]
theorem f4_reflect (a b c d : R) :
    (f4 a b c d).comp (-1-X) =
      C (-a+b-c+d) + f4 (-a+2*b-3*c+4*d) (b-3*c+6*d) (-c+4*d) d:= by
  simp only [f4,add_comp,mul_comp,C_comp,X_comp,pow_comp,map_add,map_mul,map_ofNat,
    map_sub,map_neg]
  ring
theorem symmetric_quartic (P : R[X]) (h : P.natDegree≤4) (h0 : P.coeff 0=0)
    (h2 : IsUnit (2:R)) (hr : P.comp (-1-X)=P) :
    ∃ a b : R,P=C a*(X*(X+1))+C b*(X*(X+1))^2:= by
  have he:= quartic_repr P h h0
  let a:= P.coeff 1
  let b:= P.coeff 2
  let c:= P.coeff 3
  let d:= P.coeff 4
  change P=f4 a b c d at he
  rw [he,f4_reflect] at hr
  have hconst:= congrArg (fun (Q:R[X])=> Q.coeff 0) hr
  have hthird:= congrArg (fun (Q:R[X])=> Q.coeff 3) hr
  simp only [f4,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C] at hconst hthird
  norm_num [coeff_X] at hconst hthird
  obtain ⟨ha,hc⟩:= symmetricShape a b c d h2 hthird.symm hconst
  refine ⟨b-d,d,?_⟩
  rw [he,ha,hc]
  simp only [f4,map_sub,map_mul,map_ofNat]
  ring
section Dvd
variable [IsDomain R]
theorem first_lower_shape (P : R[X]) (h : P.natDegree≤4) (h0 : P.coeff 0=0)
    (hd : (X+1)^2 ∣ P) :
    ∃ a b : R,P=(X+1)^2*(C a*X+C b*X^2):= by
  obtain ⟨Q,hQ⟩:= hd
  by_cases hq : Q=0
  · exact ⟨0,0,by simp [hQ,hq]⟩
  have hfac : ((X+1:R[X])^2).natDegree=2:= by
    rw [show (X+1:R[X])=X+C 1 by simp,natDegree_pow,natDegree_X_add_C]
  have hneq : (X+1:R[X])^2≠0:= by
    intro hh
    rw [hh, natDegree_zero] at hfac
    omega
  have hQdeg : Q.natDegree≤2:= by
    rw [hQ,natDegree_mul hneq hq,hfac] at h
    omega
  have hQ0 : Q.coeff 0=0:= by
    have he:= congrArg (fun Q:R[X]=> Q.eval 0) hQ.symm
    have hp0 : P.eval 0=0:= by simpa only [coeff_zero_eq_eval_zero] using h0
    simpa [coeff_zero_eq_eval_zero,hp0] using he
  refine ⟨Q.coeff 1,Q.coeff 2,?_⟩
  rw [hQ]
  congr 1
  nth_rw 1 [Q.as_sum_range_C_mul_X_pow' (n:=3) (by omega)]
  simp [sum_range_succ,hQ0]
theorem bottom_corner_shape (P : R[X]) (h : P.natDegree≤4)
    (hd : (X*(X+1))^2 ∣ P) :
    ∃ a : R,P=(X*(X+1))^2*C a:= by
  obtain ⟨Q,hQ⟩:= hd
  by_cases hq : Q=0
  · exact ⟨0,by simp [hQ,hq]⟩
  have hf : ((X*(X+1):R[X])^2).natDegree=4:= by
    rw [show (X+1:R[X])=X+C 1 by simp,natDegree_pow,natDegree_mul X_ne_zero (X_add_C_ne_zero 1)]
    rw [natDegree_X,natDegree_X_add_C]
  have hh : (X*(X+1):R[X])^2≠0:= by
    intro e
    rw [e,natDegree_zero] at hf
    omega
  have hz : Q.natDegree≤0:= by
    rw [hQ,natDegree_mul hh hq,hf] at h
    omega
  exact ⟨Q.coeff 0,hQ.trans (congrArg (fun T : R[X]=> (X*(X+1))^2*T) (eq_C_of_natDegree_le_zero hz))⟩
end Dvd
end
end Dty119
end

-- WeakQuarticNumeric
section
namespace Dty120
variable {R : Type*} [CommRing R]
theorem numeric (a b c d e f g : R) (hu : IsUnit (86400:R))
    (h0 : 3*a + 6*b + e + (-2:R)*f + 4*g = 0)
    (h1 : c + 2*d + 3*e + 3*f + 3*g = 0)
    (h2 : 19*a + 114*b + 3*e + (-9:R)*f + 27*g = 0)
    (h3 : 3*c + 18*d + 19*e + 38*f + 76*g = 0)
    (h4 : 147*a + 1764*b + 19*e + (-76:R)*f + 304*g = 0)
    (h5 : 19*c + 228*d + 147*e + 441*f + 1323*g = 0)
    (h6 : 1251*a + 25020*b + 147*e + (-735:R)*f + 3675*g = 0)
    (h8 : 11253*a + 337590*b + 1251*e + (-7506:R)*f + 45036*g = 0)
    (h9 : 1251*c + 37530*d + 11253*e + 56265*f + 281325*g = 0)
    : a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 ∧ g=0:= by
  have ha : (86400:R)*a=0:= by linear_combination (-1464283344960:R)*h0 + 127157700960*h1 + 3102099085440*h2 + (-54187012800:R)*h3 + (-617651611200:R)*h4 + 997220160*h5 + 27397984320*h6 + 175320000*h8 + 13154400*h9
  have hb : (86400:R)*b=0:= by linear_combination (-5785894430640:R)*h0 + 498970795680*h1 + 12242361639600*h2 + (-210832841520:R)*h3 + (-2435762953440:R)*h4 + 3534451200*h5 + 107795923200*h6 + 707124000*h8 + 53056080*h9
  have hc : (86400:R)*c=0:= by linear_combination 709782615034560*h0 + (-61202079545760:R)*h1 + (-1501788392173440:R)*h2 + 25855358932800*h3 + 298793975428800*h4 + (-432536880960:R)*h5 + (-13222629241920:R)*h6 + (-86783400000:R)*h8 + (-6511428000:R)*h9
  have hd : (86400:R)*d=0:= by linear_combination (-722446382514960:R)*h0 + 62274188992320*h1 + 1528496591101200*h2 + (-26297933003280:R)*h3 + (-304097597883360:R)*h4 + 437935334400*h5 + 13455898848000*h6 + 88413876000*h8 + 6633763920*h9
  have he : (86400:R)*e=0:= by linear_combination 47057683596480*h0 + (-4049903098080:R)*h1 + (-99533080523520:R)*h2 + 1706893070400*h3 + 19799009726400*h4 + (-27774895680:R)*h5 + (-875614743360:R)*h6 + (-5785560000:R)*h8 + (-434095200:R)*h9
  have hf : (86400:R)*f=0:= by linear_combination 133310933194320*h0 + (-11489453994240:R)*h1 + (-282041113006800:R)*h2 + 4850962022160*h3 + 56111733119520*h4 + (-80598110400:R)*h5 + (-2482735147200:R)*h6 + (-16322292000:R)*h8 + (-1224674640:R)*h9
  have hg : (86400:R)*g=0:= by linear_combination 64668099874320*h0 + (-5576075691840:R)*h1 + (-136827403146000:R)*h2 + 2355647265360*h3 + 27222997266720*h4 + (-39404923200:R)*h5 + (-1204706260800:R)*h6 + (-7906932000:R)*h8 + (-593263440:R)*h9
  exact ⟨hu.mul_left_cancel (by simpa using ha),hu.mul_left_cancel (by simpa using hb),hu.mul_left_cancel (by simpa using hc),hu.mul_left_cancel (by simpa using hd),hu.mul_left_cancel (by simpa using he),hu.mul_left_cancel (by simpa using hf),hu.mul_left_cancel (by simpa using hg)⟩
end Dty120
end

-- WeakQuartic
section
namespace Dty121
open Polynomial Finset Dty119
noncomputable section
variable {R : Type*} [CommRing R] [IsDomain R]
private theorem two_roots (P : R[X]) (h : P.natDegree ≤ 4)
    (h0 : P.coeff 0=0) (h1 : P.eval (-1)=0) :
    ∃ e f g : R, P=(X*(X+1))*(C e+C f*X+C g*X^2):= by
  obtain ⟨Y,hY⟩:= X_dvd_iff.mpr h0
  have h1Y : Y.eval (-1)=0:= by
    rw [hY,eval_mul,eval_X,neg_one_mul,neg_eq_zero] at h1
    exact h1
  have hD : X+1 ∣ Y:= by
    rw [show X+1=X-C (-1:R) by simp, dvd_iff_isRoot]
    exact h1Y
  obtain ⟨Z,hZ⟩:= hD
  have hF : P=(X*(X+1))*Z:= by rw [hY,hZ,mul_assoc]
  by_cases hz : Z=0
  · exact ⟨0,0,0,by simp [hF,hz]⟩
  have hf : (X*(X+1):R[X]) ≠ 0:= by
    apply mul_ne_zero X_ne_zero
    simpa only [map_one] using (X_add_C_ne_zero (1:R))
  have hn : (X*(X+1):R[X]).natDegree=2:= by
    rw [show (X+1:R[X])=X+C 1 by simp,natDegree_mul X_ne_zero (X_add_C_ne_zero 1),
      natDegree_X,natDegree_X_add_C]
  have hdz : Z.natDegree≤2:= by
    rw [hF,natDegree_mul hf hz,hn] at h
    omega
  refine ⟨Z.coeff 0,Z.coeff 1,Z.coeff 2,?_⟩
  rw [hF]
  congr 1
  nth_rw 1 [Z.as_sum_range_C_mul_X_pow' (n:=3) (by omega)]
  simp [sum_range_succ]
theorem matrix_zero (A B L D : R[X]) (hA : A.natDegree≤4)
    (hL : L.natDegree≤4) (hD : D.natDegree≤4)
    (hA0 : A.coeff 0=0) (hL0 : L.coeff 0=0) (hD0 : D.coeff 0=0)
    (hL1 : L.eval (-1)=0)
    (hAs : A.comp (-1-X)=A) (hDs : D.comp (-1-X)=D)
    (hB : B=L.comp (-1-X))
    (u2 : IsUnit (2:R)) (u3 : IsUnit (3:R)) (u5 : IsUnit (5:R))
    (h01 : A.eval 1*3+B.eval 1=0)
    (h11 : L.eval 1*3+D.eval 1=0)
    (h02 : A.eval 2*19+B.eval 2*3=0)
    (h12 : L.eval 2*19+D.eval 2*3=0)
    (h03 : A.eval 3*147+B.eval 3*19=0)
    (h13 : L.eval 3*147+D.eval 3*19=0)
    (h04 : A.eval 4*1251+B.eval 4*147=0)
    (h05 : A.eval 5*11253+B.eval 5*1251=0)
    (h15 : L.eval 5*11253+D.eval 5*1251=0) :
    A=0 ∧ B=0 ∧ L=0 ∧ D=0:= by
  obtain ⟨a,b,ha⟩:= symmetric_quartic A hA hA0 u2 hAs
  obtain ⟨c,d,hd⟩:= symmetric_quartic D hD hD0 u2 hDs
  obtain ⟨e,f,g,hl⟩:= two_roots L hL hL0 hL1
  have h804 : IsUnit (86400:R):= by
    convert (((u2.pow 7).mul (u3.pow 3)).mul (u5.pow 2)) using 1 <;> norm_num
  have top (z m n : R) (hz : IsUnit (z*(z+1)))
      (he : A.eval z*m+B.eval z*n=0) :
      m*a+m*(z*(z+1))*b+n*e-n*(z+1)*f+n*(z+1)^2*g=0:= by
    apply hz.mul_right_eq_zero.mp
    simp only [ha,hB,hl,eval_comp,eval_sub,eval_mul,eval_add,eval_pow,eval_C,
      eval_X,eval_neg,eval_one] at he
    linear_combination he
  have bot (z m n : R) (hz : IsUnit (z*(z+1)))
      (he : L.eval z*m+D.eval z*n=0) :
      n*c+n*(z*(z+1))*d+m*e+m*z*f+m*z^2*g=0:= by
    apply hz.mul_right_eq_zero.mp
    simp only [hl,hd,eval_mul,eval_add,eval_pow,eval_C,eval_X,eval_one] at he
    linear_combination he
  have U1 : IsUnit ((1:R)*(1+1)):= by convert u2 using 1 <;> norm_num
  have U2 : IsUnit ((2:R)*(2+1)):= by convert u2.mul u3 using 1 <;> norm_num
  have U3 : IsUnit ((3:R)*(3+1)):= by convert u3.mul (u2.pow 2) using 1 <;> norm_num
  have U4 : IsUnit ((4:R)*(4+1)):= by convert (u2.pow 2).mul u5 using 1 <;> norm_num
  have U5 : IsUnit ((5:R)*(5+1)):= by convert (u5.mul u2).mul u3 using 1 <;> norm_num
  have a0:= top 1 3 1 U1 (by simpa using h01)
  have a1:= bot 1 3 1 U1 (by simpa using h11)
  have a2:= top 2 19 3 U2 h02
  have a3:= bot 2 19 3 U2 h12
  have a4:= top 3 147 19 U3 h03
  have a5:= bot 3 147 19 U3 h13
  have a6:= top 4 1251 147 U4 h04
  have a8:= top 5 11253 1251 U5 h05
  have a9:= bot 5 11253 1251 U5 h15
  have hz : a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 ∧ g=0:= by
    apply Dty120.numeric a b c d e f g h804
    · linear_combination a0
    · linear_combination a1
    · linear_combination a2
    · linear_combination a3
    · linear_combination a4
    · linear_combination a5
    · linear_combination a6
    · linear_combination a8
    · linear_combination a9
  obtain ⟨a',b',c',d',e',f',g'⟩:= hz
  have hzL : L=0:= by simp [hl,e',f',g']
  exact ⟨by simp [ha,a',b'],by simp [hB,hzL],hzL,by simp [hd,c',d']⟩
end
end Dty121
end

-- TransferWindow
section
namespace Dty74
open Matrix Polynomial Dty1 Dty2 Dty18
  Dty5 Dty117 Dty19
  Dty0 Dty3
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def bSmall (a : ℕ) : ℕ:= ([1,3,19,147,1251,11253] : List ℕ)[a]?.getD 0
abbrev Table:= ℕ→ Fin 2→ ℤ_[p]
def sample (C : Table p) (X : Mat (ULoc p)) (a : ℕ) (i : Fin 2) : ℤ_[p]:=
  atVal p a (X i 0) * C a 0 + atVal p a (X i 1) * C a 1
def Samples (C : Table p) (k : ℕ) (X : Mat (ULoc p)) : Prop:=
  (∀ i j, (p:ℤ_[p])^k ∣ atVal p 0 (X i j)) ∧
  (∀ a∈Finset.Icc 1 5, ∀ i, (p:ℤ_[p])^k ∣ sample p C X a i)
def Reflected (X : Mat (ULoc p)) : Prop:= ∀ i j, revLoc p (X i j) = X j i
lemma atVal_p (z : ℤ_[p]) (k : ℕ) :
    atVal p z (prime p Unit ^ k)=(p:ℤ_[p])^k:= by
  simp [atVal]
lemma sample_smul (C : Table p) (r : ULoc p) (X : Mat (ULoc p)) (a : ℕ) (i : Fin 2) :
    sample p C (r • X) a i=atVal p a r*sample p C X a i:= by
  simp [sample,Matrix.smul_apply,smul_eq_mul,map_mul,mul_add,mul_assoc]
lemma cancel_padic (m k : ℕ) (x : ℤ_[p])
    (h : (p:ℤ_[p])^(k+m) ∣ (p:ℤ_[p])^k*x) : (p:ℤ_[p])^m ∣ x:= by
  obtain ⟨y,hy⟩:= h
  refine ⟨y,mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero : (p:ℤ_[p])≠0)) ?_⟩
  rwa [pow_add,mul_assoc] at hy
theorem samples_div (C : Table p) (k m : ℕ) (X Y : Mat (ULoc p))
    (hX : X=prime p Unit ^ k • Y) (hs : Samples p C (k+m) X) :
    Samples p C m Y:= by
  obtain ⟨h0,hs⟩:= hs
  constructor
  · intro i j
    apply cancel_padic p m k
    have he:= h0 i j
    rw [hX,Matrix.smul_apply,smul_eq_mul,map_mul,atVal_p] at he
    exact he
  · intro a ha i
    apply cancel_padic p m k
    have he:= hs a ha i
    rw [hX,sample_smul,atVal_p] at he
    exact he
theorem samples_mono (C : Table p) (k m : ℕ) (h : m≤k) (X : Mat (ULoc p))
    (hs : Samples p C k X) : Samples p C m X:=
  ⟨fun i j=> (pow_dvd_pow (p:ℤ_[p]) h).trans (hs.1 i j),
   fun a ha i=> (pow_dvd_pow (p:ℤ_[p]) h).trans (hs.2 a ha i)⟩
theorem reflected_div (k : ℕ) (X Y : Mat (ULoc p))
    (hX : X=prime p Unit ^ k • Y) (hs : Reflected p X) : Reflected p Y:= by
  intro i j
  have hv:= hs i j
  rw [hX,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,map_mul,map_pow] at hv
  have hp0 : revLoc p (prime p Unit)=prime p Unit:= subst_prime p Unit Unit _
  rw [hp0] at hv
  apply intoFrac_injective p Unit
  have he:= congrArg (intoFrac p Unit) hv
  rw [map_mul,map_mul,frac_prime] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero)) he
lemma padic_vanish (x : ℤ_[p]) (h : (p:ℤ_[p])^1∣x) : PadicInt.toZModPow 1 x=0:= by
  rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  exact h
def Matches (C : Table p) : Prop:= ∀ a∈Finset.Icc 1 5, ∀ i : Fin 2,
  PadicInt.toZModPow 1 (C a i) = (bSmall (a-i.val):Co p)
theorem quartic_reduce (C : Table p) (hc:Matches p C) (Y : Mat (ULoc p)) (hp7 : 7≤p)
    (hd : ∀ i j, (rho p (Y i j)).natDegree ≤ 4)
    (hR : Reflected p Y) (hs : Samples p C 1 Y) :
    ∀ i j, rho p (Y i j)=0:= by
  let : Fact ((p^1).Prime):= ⟨by simpa only [pow_one] using (Fact.out : p.Prime)⟩
  let A:= rho p (Y 0 0)
  let B:= rho p (Y 0 1)
  let L:= rho p (Y 1 0)
  let D:= rho p (Y 1 1)
  have hz (i j : Fin 2) : (rho p (Y i j)).eval 0=0:= by
    have h:= rho_eval p 0 (Y i j)
    change (rho p (Y i j)).eval (PadicInt.toZModPow 1 0) = PadicInt.toZModPow 1 (atVal p 0 (Y i j)) at h
    rw [map_zero,padic_vanish p _ (hs.1 i j)] at h
    exact h
  have hr (i j : Fin 2) : (rho p (Y i j)).comp (-1-Polynomial.X)=rho p (Y j i):= by
    rw [←rho_rev,hR]
  have hL1 : L.eval (-1)=0:= by
    have he:= congrArg (fun Q : Polynomial (Co p)=> Q.eval 0) (hr 1 0)
    change (L.comp (-1-Polynomial.X)).eval 0=B.eval 0 at he
    rw [Polynomial.eval_comp] at he
    simpa [B,hz] using he
  have he (a : ℕ) (ha : a∈Finset.Icc 1 5) (i : Fin 2) :
      (rho p (Y i 0)).eval (a:Co p)*(bSmall a:Co p)+
      (rho p (Y i 1)).eval (a:Co p)*(bSmall (a-1):Co p)=0:= by
    have hr0:= rho_eval p a (Y i 0)
    have hr1:= rho_eval p a (Y i 1)
    rw [map_natCast] at hr0 hr1
    have hc0 : PadicInt.toZModPow 1 (C a 0)=(bSmall a:Co p):= by
      simpa using hc a ha 0
    have hc1 : PadicInt.toZModPow 1 (C a 1)=(bSmall (a-1):Co p):= by
      simpa using hc a ha 1
    rw [hr0,hr1,←hc0,←hc1,←map_mul,←map_mul,←map_add]
    exact padic_vanish p _ (hs.2 a ha i)
  have un (n : ℕ) (hn : 0<n) (h : n<p) : IsUnit (n:Co p):= by
    simpa using (unit_nat p n (Nat.not_dvd_of_pos_of_lt hn h)).map (PadicInt.toZModPow 1)
  obtain ⟨hA,hB,hL,hD⟩:= Dty121.matrix_zero A B L D
    (hd 0 0) (hd 1 0) (hd 1 1)
    (by simpa only [Polynomial.coeff_zero_eq_eval_zero] using hz 0 0)
    (by simpa only [Polynomial.coeff_zero_eq_eval_zero] using hz 1 0)
    (by simpa only [Polynomial.coeff_zero_eq_eval_zero] using hz 1 1)
    hL1 (hr 0 0) (hr 1 1) (hr 1 0).symm
    (un 2 (by omega) (by omega)) (un 3 (by omega) (by omega)) (un 5 (by omega) (by omega))
    (by simpa [A,B,bSmall] using he 1 (by decide) 0)
    (by simpa [L,D,bSmall] using he 1 (by decide) 1)
    (by simpa [A,B,bSmall] using he 2 (by decide) 0)
    (by simpa [L,D,bSmall] using he 2 (by decide) 1)
    (by simpa [A,B,bSmall] using he 3 (by decide) 0)
    (by simpa [L,D,bSmall] using he 3 (by decide) 1)
    (by simpa [A,B,bSmall] using he 4 (by decide) 0)
    (by simpa [A,B,bSmall] using he 5 (by decide) 0)
    (by simpa [L,D,bSmall] using he 5 (by decide) 1)
  intro i j
  fin_cases i <;> fin_cases j
  · exact hA
  · exact hB
  · exact hL
  · exact hD
theorem five_window (C : Table p) (hc : Matches p C) (n : ℕ) (hn : n≤5) (hp7 : 7≤p)
    (W X : Mat (ULoc p)) (hw : X=mmap (scale p Unit) W)
    (hs : Samples p C n X) (hr : Reflected p X) :
    ∃ Y : Mat (ULoc p), X=prime p Unit ^ n • Y:= by
  induction n with
  | zero=> exact ⟨X,by simp⟩
  | succ k ih=>
    obtain ⟨Y,hY⟩:= ih (by omega) (samples_mono p C (k+1) k (by omega) X hs)
    have hsd : Samples p C 1 Y:= samples_div p C k 1 X Y hY hs
    have hrd : Reflected p Y:= reflected_div p k X Y hY hr
    have hdeg (i j : Fin 2) : (rho p (Y i j)).natDegree≤4:= by
      apply (rho_degree p k (W i j) (Y i j) ?_).trans (by omega)
      have h:= congrArg (fun A : Mat (ULoc p)=>A i j) (hw.symm.trans hY)
      exact h
    have hz:= quartic_reduce p C hc Y hp7 hdeg hrd hsd
    have he (i j : Fin 2) : ∃ a : ULoc p, Y i j=prime p Unit*a:=
      (rho_eq_zero_iff p (Y i j)).mp (hz i j)
    choose Q hQ using he
    refine ⟨Matrix.of Q,?_⟩
    ext i j
    have h:= congrArg (fun A : Mat (ULoc p)=>A i j) hY
    change X i j=prime p Unit ^ k*Y i j at h
    change X i j=prime p Unit ^ (k+1)*Q i j
    rw [h,hQ,pow_succ,mul_assoc]
end
end Dty74
end

-- SampleAlignment
section
namespace Dty37
open Matrix Dty1 Dty2 Dty5
  Dty0 Dty22 Dty36 Dty10
  Dty3 Dty74
noncomputable section
variable (p : ℕ) [Fact p.Prime]
abbrev Vec (R : Type*):= Fin 2→ R
def stateI (B : ℕ→ℤ_[p]) (n : ℕ) : Vec ℤ_[p]:= ![B n, if n=0 then 0 else B (n-1)]
def cTable (B : ℕ→ℤ_[p]) (q : ℕ) : Table p:= fun a=> stateI p B (q*a)
lemma state_cast (B : ℕ→ℤ_[p]) (n : ℕ) (i : Fin 2) :
    algebraMap ℤ_[p] ℚ_[p] (stateI p B n i)=
      state (fun j=>algebraMap ℤ_[p] ℚ_[p] (B j)) n i:= by
  fin_cases i <;> simp [stateI,state] <;> split <;> simp
def ev (a : ℕ) (A : Mat (ULoc p)) : Mat ℤ_[p]:= mmap (atVal p a) A
theorem eval_act (B : ℕ→ℤ_[p])
    (hr : let b:= fun n=>algebraMap ℤ_[p] ℚ_[p] (B n)
      ∀ n:ℕ,((n:ℚ_[p])+1)^2*b (n+1)=
        (11*(n:ℚ_[p])*((n:ℚ_[p])+1)+3)*b n+(n:ℚ_[p])^2*state b n 1)
    (q a : ℕ) (hq : 0<q) (c : ℤ_[p]) (A : Mat (ULoc p))
    (hA : mmap (intoFrac p Unit) A=algebraMap ℤ_[p] (Fr p) c • RF p q) :
    (ev p a A).mulVec (cTable p B q a)=
      (c*((a:ℤ_[p])+1)^2) • cTable p B q (a+1):= by
  have he:= evaluate_scaled_lift p q a hq c A hA
  rw [mmap_comp] at he
  have ha:= reg_act (fun n=>algebraMap ℤ_[p] ℚ_[p] (B n)) hr q a hq
  have hv:= congrArg ((algebraMap ℤ_[p] ℚ_[p] c) • ·) ha
  rw [←smul_mulVec,←he,smul_smul] at hv
  ext i
  apply (IsFractionRing.injective ℤ_[p] ℚ_[p])
  have hi:= congrFun hv i
  simpa only [ev,cTable,Matrix.mulVec, dotProduct,Fin.sum_univ_two,map_add,map_mul,
    Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,mmap, RingHom.mapMatrix_apply,
    Matrix.map_apply, state_cast,map_pow,map_natCast,map_one] using hi
lemma eval_zero_last (q : ℕ) (hq : 0<q) (c : ℤ_[p]) (A : Mat (ULoc p))
    (hA : mmap (intoFrac p Unit) A=algebraMap ℤ_[p] (Fr p) c • RF p q) (i : Fin 2) :
    ev p 0 A i 1=0:= by
  have he:= evaluate_scaled_lift p q 0 hq c A hA
  rw [mmap_comp] at he
  apply (IsFractionRing.injective ℤ_[p] ℚ_[p])
  have hj:= congrArg (fun T : Mat ℚ_[p]=> T i 1) he
  simpa [ev,mmap,reg_zero_last q hq i] using hj
lemma mulVec_sub (A F : Mat ℤ_[p]) (v w : Vec ℤ_[p]) (i : Fin 2) :
    ((A-F).mulVec v) i = (A.mulVec w i - F.mulVec v i) +
      A i 0*(v 0-w 0) + A i 1*(v 1-w 1):= by
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring
theorem align_samples (B : ℕ→ℤ_[p]) (hB : B 0=1)
    (hr : let b:= fun n=>algebraMap ℤ_[p] ℚ_[p] (B n)
      ∀ n:ℕ,((n:ℚ_[p])+1)^2*b (n+1)=
        (11*(n:ℚ_[p])*((n:ℚ_[p])+1)+3)*b n+(n:ℚ_[p])^2*state b n 1)
    (f q m : ℕ) (hf : 0<f) (hq : 0<q) (c : ℤ_[p]) (A F : Mat (ULoc p))
    (hA : mmap (intoFrac p Unit) A=algebraMap ℤ_[p] (Fr p) c • RF p f)
    (hF : mmap (intoFrac p Unit) F=algebraMap ℤ_[p] (Fr p) c • RF p q)
    (h : ∀ a≤6, ∀ i, (p:ℤ_[p])^m ∣ cTable p B f a i-cTable p B q a i) :
    Samples p (cTable p B q) m (A-F):= by
  have hs (a : ℕ) (a6 : a≤5) (i : Fin 2) :
      (p:ℤ_[p])^m ∣ ((ev p a A-ev p a F).mulVec (cTable p B q a)) i:= by
    rw [mulVec_sub,eval_act p B hr f a hf c A hA,eval_act p B hr q a hq c F hF]
    simp only [Pi.smul_apply,smul_eq_mul,←mul_sub]
    have ho (j : Fin 2) : (p:ℤ_[p])^m ∣ cTable p B q a j-cTable p B f a j:= by
      simpa only [neg_sub] using dvd_neg.mpr (h a (by omega) j)
    exact dvd_add (dvd_add ((h (a+1) (by omega) i).mul_left _) ((ho 0).mul_left _)) ((ho 1).mul_left _)
  constructor
  · intro i j
    fin_cases j
    · have hb:= hs 0 (by decide) i
      simpa [ev,mmap,Matrix.mulVec,dotProduct,Fin.sum_univ_two,cTable,stateI,hB] using hb
    · have h0:= eval_zero_last p f hf c A hA i
      have h1:= eval_zero_last p q hq c F hF i
      simp only [ev,mmap,RingHom.mapMatrix_apply,Matrix.map_apply,Nat.cast_zero] at h0 h1
      simp [map_sub,h0,h1]
  · intro a ha i
    have h5:= (Finset.mem_Icc.mp ha).2
    simpa [sample,ev,mmap,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using hs a h5 i
end
end Dty37
end

-- WindowInduction
section
namespace Dty14
open Matrix Finset MvPolynomial Dty1 Dty2 Dty5
  Dty18 Dty0 Dty22 Dty10 Dty84
  Dty85 Dty3 Dty74 Dty37
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def liftF : Mat (ULoc p)→+* Mat (Fr p):= mmap (intoFrac p Unit)
lemma liftF_inj : Function.Injective (liftF p):= by
  intro X Y h
  ext i j
  exact intoFrac_injective p Unit (congrArg (fun T : Mat (Fr p)=>T i j) h)
lemma reflect_lift (X : Mat (ULoc p)) (h : mmap (revFrac p) (liftF p X)=(liftF p X)ᵀ) :
    Reflected p X:= by
  intro i j
  apply intoFrac_injective p Unit
  rw [←rev_compat]
  exact congrArg (fun T : Mat (Fr p)=>T i j) h
def invUL : ULoc p:= ↑((uUnit p).unit⁻¹)
lemma invUL_mul : invUL p*UL p=1:= by
  let u:= (uUnit p).unit
  have hu : (↑u : ULoc p) = UL p:= (uUnit p).unit_spec
  change (↑u⁻¹ : ULoc p)*UL p=1
  calc
    (↑u⁻¹ : ULoc p)*UL p = (↑u⁻¹ : ULoc p)*↑u:= congrArg ((↑u⁻¹ : ULoc p)*·) hu.symm
    _ = 1:= by rw [←Units.val_mul,inv_mul_cancel,Units.val_one]
lemma invUL_frac : intoFrac p Unit (invUL p)= (U p (Z p))⁻¹:= by
  have h:= congrArg (intoFrac p Unit) (invUL_mul p)
  rw [map_mul,map_one,uFrac] at h
  exact eq_inv_of_mul_eq_one_left h
lemma fracU_ne : U p (Z p) ≠ 0:= by
  have h:= congrArg (intoFrac p Unit) (invUL_mul p)
  rw [map_mul,map_one,uFrac] at h
  exact right_ne_zero_of_mul_eq_one h
lemma liftF_smul (k : ℕ) (X : Mat (ULoc p)) :
    liftF p (prime p Unit ^ k • X)=(p:Fr p)^k • liftF p X:= by
  unfold liftF
  rw [mmap_smul,frac_prime]
lemma map_prime (k : ℕ) : revFrac p ((p:Fr p)^k)=(p:Fr p)^k:= by simp
lemma reflected_dilation (X : Mat (ULoc p)) (k f q : ℕ)
    (h : U p (Z p) • (RF p f - RF p q) = (p:Fr p)^k • liftF p X) :
    Reflected p X:= by
  apply reflect_lift
  have hh:= congrArg (mmap (revFrac p)) h
  rw [mmap_smul,rev_U,map_sub,rev_RF,rev_RF,mmap_smul,map_prime] at hh
  have ht:= congrArg Matrix.transpose h
  rw [transpose_smul,transpose_sub,transpose_smul] at ht
  rw [ht] at hh
  ext i j
  have h':= congrArg (fun T : Mat (Fr p)=>T i j) hh.symm
  exact mul_left_cancel₀
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) h'
theorem fit_advance (X W Af Aq : Mat (ULoc p))
    (C : Table p) (hC : Matches p C) (hp7 : 7≤p) (k f q : ℕ)
    (hX : X=mmap (scale p Unit) W)
    (hf : liftF p Af = RF p f) (hq : liftF p Aq=RF p q)
    (h : U p (Z p) • (RF p f - RF p q) = (p:Fr p)^k • liftF p X)
    (hS : Samples p C (k+5) (Af-Aq)) :
    ∃ D : Mat (ULoc p), Af-Aq=prime p Unit ^ (k+5) • D:= by
  have hc : UL p • (Af-Aq)=prime p Unit ^ k • X:= by
    apply liftF_inj p
    unfold liftF at hf hq h ⊢
    rw [mmap_smul,uFrac,map_sub,hf,hq,mmap_smul,frac_prime]
    exact h
  have hs' : Samples p C (k+5) (UL p • (Af-Aq)):= by
    constructor
    · intro i j
      rw [Matrix.smul_apply,smul_eq_mul,map_mul]
      exact (hS.1 i j).mul_left _
    · intro a ha i
      rw [sample_smul]
      exact (hS.2 a ha i).mul_left _
  obtain ⟨E,hE⟩:= five_window p C hC 5 (by decide) hp7 W X hX
    (samples_div p C k 5 _ _ hc hs') (reflected_dilation p X k f q h)
  refine ⟨invUL p • E,?_⟩
  calc
    Af-Aq = invUL p • (UL p • (Af-Aq)):= by rw [smul_smul,invUL_mul,one_smul]
    _ = _:= by
      rw [hc,hE,pow_add]
      simp only [smul_smul]
      congr 1
      ring
end
end Dty14
end

-- TransferBase
section
namespace Dty105
open Matrix Finset MvPolynomial Dty1 Dty2 Dty5
  Dty18 Dty0 Dty22 Dty10 Dty84
  Dty85 Dty3 Dty74 Dty37 Dty14
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def Aone : Mat (ULoc p):= mmap (inc p Unit) (nMat (X ()))
lemma reg_one {K : Type*} [Field K] (x : K) : reg 1 x=num x:= by
  simp [reg,roll_succ]
lemma liftAone : liftF p (Aone p)=RF p 1:= by
  rw [RF,reg_one,Aone,liftF,←mmap_comp,mmap_nMat]
  congr 1
  exact intoFrac_inc p Unit (X ())
def Upre : Poly p Unit:= ∏ i ∈ range (p-1), (X ()+(i:Poly p Unit)+1)^2
def Npre : Mat (Poly p Unit):= roll (fun i=> nMat (X ()+(i:Poly p Unit))) p
def Nstar (x : Poly p Unit) : Mat (Poly p Unit):=
  !![11*x^2+11*(p:Poly p Unit)*x+3*(p:Poly p Unit)^2,x^2;
    (x+(p:Poly p Unit))^2,0]
def Wbase : Mat (ULoc p):= mmap (inc p Unit) (Npre p-Upre p • Nstar p (X ()))
def Xbase : Mat (ULoc p):= mmap (scale p Unit) (Wbase p)
def scF : Poly p Unit→+* Fr p:= (intoFrac p Unit).comp ((scale p Unit).comp (inc p Unit))
lemma scF_X : scF p (X ())=(p:Fr p)*Z p:= by
  change intoFrac p Unit (scale p Unit (inc p Unit (X ())))=_
  simp [scale,subst_inc,Z,Dty19.coord,piv,scaleAssign]
lemma scF_Upre : scF p (Upre p)=U p (Z p):= by
  simp [Upre,U,scF_X]
lemma scF_Npre : mmap (scF p) (Npre p)=
    roll (fun i=>reg 1 ((p:Fr p)*Z p+i)) p:= by
  rw [Npre,mmap_roll]
  apply roll_congr
  intro i hi
  rw [mmap_nMat,map_add,scF_X,map_natCast,reg_one]
  rfl
lemma scF_Nstar : mmap (scF p) (Nstar p (X ()))=(p:Fr p)^2 • RF p 1:= by
  rw [RF,reg_one]
  have h11 : scF p (11:Poly p Unit)=11:= map_ofNat (scF p) 11
  have h3 : scF p (3:Poly p Unit)=3:= map_ofNat (scF p) 3
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mmap,Nstar,num,scF_X,h11,h3,Matrix.smul_apply,smul_eq_mul] <;> ring
lemma liftXbase : liftF p (Xbase p) =
    ((p:Fr p)^2*U p (Z p)) • (RF p p-RF p 1):= by
  rw [Xbase,Wbase,liftF,←mmap_comp,←mmap_comp]
  change mmap (scF p) (Npre p-Upre p • Nstar p (X ()))=_
  rw [map_sub,mmap_smul,scF_Npre,scF_Upre,scF_Nstar,smul_smul,
    mul_comm (U p (Z p)),smul_sub]
  rw [←split_RF p 1 (by decide),one_mul]
def Aweak : Mat (ULoc p):= prime p Unit ^ 2 • Aone p+invUL p • Xbase p
lemma liftAweak : liftF p (Aweak p)=(p:Fr p)^2 • RF p p:= by
  rw [Aweak,map_add,liftF_smul,liftAone]
  have he : liftF p (invUL p • Xbase p)=(p:Fr p)^2 • (RF p p-RF p 1):= by
    unfold liftF
    rw [mmap_smul,invUL_frac]
    change (U p (Z p))⁻¹ • liftF p (Xbase p)=_
    rw [liftXbase,smul_smul,mul_comm ((p:Fr p)^2) (U p (Z p)),←mul_assoc,
      inv_mul_cancel₀ (fracU_ne p),one_mul]
  rw [he,←smul_add,add_sub_cancel]
lemma refl_base : Reflected p (Xbase p):= by
  apply reflect_lift
  rw [liftXbase,mmap_smul,map_mul,map_prime,rev_U,map_sub,rev_RF,rev_RF,
    transpose_smul,transpose_sub]
theorem bootstrap (C : Table p) (hC : Matches p C) (hp7 : 7≤p)
    (hS : Samples p C 2 (Aweak p-prime p Unit ^ 2 • Aone p)) :
    ∃ A, liftF p A=RF p p:= by
  have he : Aweak p-prime p Unit ^ 2 • Aone p=invUL p • Xbase p:= by
    simp [Aweak]
  have hj : UL p • (Aweak p-prime p Unit ^ 2 • Aone p)=Xbase p:= by
    rw [he,smul_smul,mul_comm,invUL_mul,one_smul]
  have hS' : Samples p C 2 (Xbase p):= by
    rw [←hj]
    constructor
    · intro i j
      rw [Matrix.smul_apply,smul_eq_mul,map_mul]
      exact (hS.1 i j).mul_left _
    · intro a ha i
      rw [sample_smul]
      exact (hS.2 a ha i).mul_left _
  obtain ⟨T,hT⟩:= five_window p C hC 2 (by decide) hp7 (Wbase p) (Xbase p)
    rfl hS' (refl_base p)
  refine ⟨Aone p+invUL p • T,?_⟩
  have ha : Aweak p=prime p Unit ^ 2 • (Aone p+invUL p • T):= by
    rw [Aweak,hT,smul_add,smul_smul,smul_smul,mul_comm (invUL p)]
  have hh:= liftAweak p
  rw [ha,liftF_smul] at hh
  ext i j
  have h':= congrArg (fun T : Mat (Fr p)=>T i j) hh
  exact mul_left_cancel₀
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero)) h'
end
end Dty105
end

-- ScalarToTransfer
section
namespace Dty75
open Matrix Finset Dty1 Dty2 Dty5
  Dty18 Dty0 Dty22 Dty10 Dty84
  Dty85 Dty3 Dty74 Dty37
  Dty14 Dty105 Dty36
noncomputable section
variable (p : ℕ) [Fact p.Prime]
lemma samples_times (C : Table p) (m : ℕ) (c : ULoc p) (A : Mat (ULoc p))
    (hS : Samples p C m A) : Samples p C m (c • A):= by
  constructor
  · intro i j
    rw [Matrix.smul_apply,smul_eq_mul,map_mul]
    exact (hS.1 i j).mul_left _
  · intro a ha i
    rw [sample_smul]
    exact (hS.2 a ha i).mul_left _
lemma samples_prime_gain (C : Table p) (m k : ℕ) (A : Mat (ULoc p))
    (hS : Samples p C m A) : Samples p C (k+m) (prime p Unit ^ k • A):= by
  constructor
  · intro i j
    rw [Matrix.smul_apply,smul_eq_mul,map_mul,atVal_p,pow_add]
    exact mul_dvd_mul_left _ (hS.1 i j)
  · intro a ha i
    rw [sample_smul,atVal_p,pow_add]
    exact mul_dvd_mul_left _ (hS.2 a ha i)
theorem refine_base (C : Table p) (hC : Matches p C) (hp7 : 7≤p)
    (A : Mat (ULoc p)) (hA : liftF p A=RF p p)
    (hs : Samples p C 3 (A-Aone p)) :
    ∃ D : Mat (ULoc p), A-Aone p=prime p Unit ^ 3 • D:= by
  have hX : Xbase p=prime p Unit ^ 2 • (UL p • (A-Aone p)):= by
    apply liftF_inj p
    rw [liftXbase,liftF_smul]
    unfold liftF at hA ⊢
    rw [mmap_smul,uFrac,map_sub,hA,←liftF,liftAone,smul_smul]
  have hs' : Samples p C 5 (Xbase p):= by
    rw [hX]
    exact samples_prime_gain p C 3 2 _ (samples_times p C 3 _ _ hs)
  obtain ⟨T,hT⟩:= five_window p C hC 5 (by decide) hp7 (Wbase p) (Xbase p)
    rfl hs' (refl_base p)
  have hc : UL p • (A-Aone p) = prime p Unit ^ 3 • T:= by
    have h':= hX.symm.trans hT
    rw [show (5:ℕ)=2+3 by decide,pow_add,←smul_smul] at h'
    have hc':= congrArg (liftF p) h'
    rw [liftF_smul,liftF_smul] at hc'
    apply liftF_inj p
    ext i j
    have hh:= congrArg (fun T : Mat (Fr p)=> T i j) hc'
    exact mul_left_cancel₀
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero)) hh
  refine ⟨invUL p • T,?_⟩
  calc
    A-Aone p = invUL p • (UL p • (A-Aone p)):= by rw [smul_smul,invUL_mul,one_smul]
    _ = _:= by rw [hc,smul_comm (invUL p)]
def Recurrence (B : ℕ→ℤ_[p]) : Prop:=
  let b:= fun n=>algebraMap ℤ_[p] ℚ_[p] (B n)
  ∀ n:ℕ,((n:ℚ_[p])+1)^2*b (n+1)=
    (11*(n:ℚ_[p])*((n:ℚ_[p])+1)+3)*b n+(n:ℚ_[p])^2*state b n 1
def Anchors (B : ℕ→ℤ_[p]) : Prop:=
  ∀ s a : ℕ, a≤6→ ∀ i, (p:ℤ_[p])^(3*(s+1)) ∣
    cTable p B (p^(s+1)) a i-cTable p B (p^s) a i
theorem anchor_matches (B : ℕ→ℤ_[p]) (h : Anchors p B)
    (h0 : Matches p (cTable p B 1)) (s : ℕ) : Matches p (cTable p B (p^s)):= by
  induction s with
  | zero=> simpa using h0
  | succ s ih=>
    intro a ha i
    have hw:= padic_vanish p _ ((pow_dvd_pow (p:ℤ_[p]) (by omega : 1≤3*(s+1))).trans
      (h s a (by have:= (Finset.mem_Icc.mp ha).2; omega) i))
    rw [map_sub,sub_eq_zero] at hw
    rw [hw,ih a ha i]
theorem scalar_to_transfers (B : ℕ→ℤ_[p]) (hB : B 0=1) (hr : Recurrence p B)
    (h : Anchors p B) (h0 : Matches p (cTable p B 1)) (hp7 : 7≤p) (s : ℕ) :
    ∃ F C D : Mat (ULoc p), liftF p F=RF p (p^(s+1)) ∧ liftF p C=RF p (p^s) ∧
      F-C=prime p Unit ^ (3*(s+1)) • D:= by
  have hp : 0<p:= (Fact.out:p.Prime).pos
  induction s with
  | zero=>
    simp only [zero_add,pow_one,pow_zero,Nat.mul_one]
    have hw : Samples p (cTable p B 1) 3 (Aweak p-prime p Unit ^ 2 • Aone p):= by
      apply align_samples p B hB hr p 1 3 hp (by decide) ((p:ℤ_[p])^2)
      · simpa [liftF] using liftAweak p
      · have hh:= liftF_smul p 2 (Aone p)
        rw [liftAone] at hh
        simpa [liftF] using hh
      · simpa using h 0
    obtain ⟨A,hA⟩:= bootstrap p _ h0 hp7 (samples_mono p _ 3 2 (by decide) _ hw)
    have hs3 : Samples p (cTable p B 1) 3 (A-Aone p):= by
      apply align_samples p B hB hr p 1 3 hp (by decide) 1
      · simpa [liftF] using hA
      · simpa [liftF] using liftAone p
      · simpa using h 0
    obtain ⟨D,hD⟩:= refine_base p _ h0 hp7 A hA hs3
    exact ⟨A,Aone p,D,hA,liftAone p,hD⟩
  | succ s ih=>
    obtain ⟨A,C,D,hA,hC,hD⟩:= ih
    let q:= p^s
    let k:= 3*(s+1)
    have hq : 0<q:= pow_pos hp _
    have hk : 2≤k:= by dsimp [k]; omega
    have hA' : liftF p A=RF p (q*p):= by simpa only [q,pow_succ] using hA
    obtain ⟨W,hW⟩:= step_approx p q k hq hk A C hA' hC ⟨D,hD⟩
    let X:= mmap (scale p Unit) W
    let F:= A+prime p Unit ^ (k-2) • (invUL p • X)
    have hf : liftF p F=RF p (q*p*p):= by
      have hh : liftF p (invUL p • X) = (U p (Z p))⁻¹ • liftF p X:= by
        unfold liftF
        rw [mmap_smul,invUL_frac]
      change U p (Z p) • (RF p (q*p*p)-RF p (q*p)) = (p:Fr p)^(k-2) • liftF p X at hW
      have h':= congrArg ((U p (Z p))⁻¹ • ·) hW
      rw [smul_smul,inv_mul_cancel₀ (fracU_ne p),one_smul,
        smul_comm ((U p (Z p))⁻¹)] at h'
      rw [show F=A+prime p Unit ^ (k-2) • (invUL p • X) from rfl,map_add,
        liftF_smul,hA',hh,←h']
      abel
    have hfit : (k-2)+5=3*(s+1+1):= by dsimp [k]; omega
    have hqp : 0<q*p:= Nat.mul_pos hq hp
    have hfN : q*p*p=p^(s+1+1):= by simp [q,pow_succ]
    have hqN : q*p=p^(s+1):= by simp [q,pow_succ]
    have hm : Matches p (cTable p B (q*p)):= by rw [hqN]; exact anchor_matches p B h h0 _
    have hs : Samples p (cTable p B (q*p)) ((k-2)+5) (F-A):= by
      apply align_samples p B hB hr (q*p*p) (q*p) _ (Nat.mul_pos hqp hp) hqp 1
      · simpa [liftF] using hf
      · simpa [liftF] using hA'
      · rw [hfit,hfN,hqN]
        exact h (s+1)
    obtain ⟨E,hE⟩:= fit_advance p X W F A _ hm hp7 (k-2) (q*p*p) (q*p)
      rfl hf hA' hW hs
    exact ⟨F,A,E,by simpa only [hfN] using hf,by simpa only [hqN] using hA',
      by simpa only [hfit,Nat.succ_eq_add_one] using hE⟩
end
end Dty75
end

-- ScalarTower
section
namespace Dty15
open Finset Dty73 Dty13 Dty6 Dty7 Dty43
  Dty42 Dty82 Dty104 Dty44
  Dty37 Dty75
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def bz (n : ℕ) : ℤ_[p]:= B n
def cz (n : ℕ) : ℤ_[p]:= C n
lemma shifted_recombination (m : ℕ) (hm : 0 < m) :
    WS p m 1-3*WS p m 2=bz p (m-1)-bz p m:= by
  rw [bz,bz,sum_shifted p m hm,←sum_byparts p m hm]
  ring
theorem B_pair_leading (m t a : ℕ) (hm : 0 < m) (ht : 1 ≤ t)
    (hN : p*m=p^t*a) (ha : ¬p∣a) (hp7 : 7 ≤ p) (l : ℤ_[p])
    (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    D p (3*t+1) (bz p (p*m)-bz p m-l*(XN p m)^3*(bz p (m-1)-2*bz p m)) ∧
    D p (3*t+1) (bz p (p*m-1)-bz p (m-1)-l*(XN p m)^3*(bz p m+2*bz p (m-1))) ∧
    D p (3*t+1) (cz p (p*m)-cz p m-l*(XN p m)^3*bz p (m-1)):= by
  have hp:= (Fact.out:p.Prime).pos
  have hpm:= Nat.mul_pos hp hm
  have h2:= S2_lead p m t a hm ht hN ha hp7 l hl
  have h3:= S3_lead p m t a hm ht hN ha hp7 l hl
  have hb : WS p m 1+2*WS p m 2=bz p m:= sum_byparts p m hm
  rw [hb] at h2
  rw [shifted_recombination p m hm] at h3
  constructor
  · have hh:= dvd_add h2 h3
    convert hh using 1
    rw [show bz p (p*m)=1+WS p (p*m) 2+WS p (p*m) 3 from weightsB p (p*m),
      show bz p m=1+WS p m 2+WS p m 3 from weightsB p m]
    ring
  constructor
  · have hh:= dvd_add (h2.mul_left (-3)) (h3.mul_left 2)
    convert hh using 1
    rw [show bz p (p*m-1)=2*WS p (p*m) 1-WS p (p*m) 2 from sum_shifted p (p*m) hpm,
      show bz p (m-1)=2*WS p m 1-WS p m 2 from sum_shifted p m hm,
      weightsS1 p (p*m) hpm,weightsS1 p m hm]
    ring
  · have hh:= dvd_sub h3 h2
    convert hh using 1
    rw [show cz p (p*m)=WS p (p*m) 1 from scalar_C p (p*m) hpm,
      show cz p m=WS p m 1 from scalar_C p m hm,weightsS1 p (p*m) hpm,weightsS1 p m hm]
    ring
lemma depth_order (N s t a : ℕ) (h : N=p^t*a) (ha : ¬p∣a) (hd : p^s∣N) : s ≤ t:= by
  by_contra! hn
  obtain ⟨b,hb⟩:= hd
  have hpow : p^s=p^t*p^(s-t):= by rw [←pow_add,Nat.add_sub_of_le (by omega : t ≤ s)]
  rw [hb,hpow,mul_assoc] at h
  have he:= Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out:p.Prime).pos t) h
  have hpw : p∣p^(s-t):= by simpa using pow_dvd_pow p (show 1 ≤ s-t by omega)
  exact ha ((he ▸ dvd_mul_of_dvd_left hpw b))
theorem B_pair_gain (m s : ℕ) (hm : 0 < m) (hs : p^s∣p*m) (hp7 : 7 ≤ p) :
    D p (3*s) (bz p (p*m)-bz p m) ∧
    D p (3*s) (bz p (p*m-1)-bz p (m-1)) ∧
    D p (3*s) (cz p (p*m)-cz p m):= by
  obtain ⟨t,a,ht,ha0,ha,hN⟩:= exact_depth p (p*m) (dvd_mul_right _ _)
    (Nat.mul_pos (Fact.out:p.Prime).pos hm)
  obtain ⟨l,hl⟩:= lambda_exists p hp7
  obtain ⟨hB,hP,hC⟩:= B_pair_leading p m t a hm ht hN ha hp7 l hl
  have hst:= depth_order p (p*m) s t a hN ha hs
  have hX:= d_cast p t (p*m) ⟨a,hN⟩
  have hx3 : D p (3*s) ((XN p m)^3):=
    d_mono p (by omega : 3*s ≤ t*3) (d_pow p (n:=3) hX)
  have h0 : 3*s ≤ 3*t+1:= by omega
  have mulg (y : ℤ_[p]) : D p (3*s) (l*(XN p m)^3*y):= (hx3.mul_left _).mul_right _
  constructor
  · simpa only [sub_add_cancel] using dvd_add (d_mono p h0 hB) (mulg (bz p (m-1)-2*bz p m))
  constructor
  · simpa only [sub_add_cancel] using dvd_add (d_mono p h0 hP) (mulg (bz p m+2*bz p (m-1)))
  · simpa only [sub_add_cancel] using dvd_add (d_mono p h0 hC) (mulg (bz p (m-1)))
theorem power_gain (u r : ℕ) (hp7 : 7 ≤ p) :
    D p (3*(r+1)) (bz p (p^(r+1)*u)-bz p (p^r*u)) ∧
    D p (3*(r+1)) (bz p (p^(r+1)*u-1)-bz p (p^r*u-1)) ∧
    D p (3*(r+1)) (cz p (p^(r+1)*u)-cz p (p^r*u)):= by
  by_cases h : u=0
  · simp [h,D]
  have hm : 0 < p^r*u:= Nat.mul_pos (pow_pos (Fact.out:p.Prime).pos _) (Nat.pos_of_ne_zero h)
  have he : p*(p^r*u)=p^(r+1)*u:= by rw [pow_succ',mul_assoc]
  rw [←he]
  exact B_pair_gain p (p^r*u) (r+1) hm (by rw [he]; exact dvd_mul_right _ _) hp7
theorem power_mod (u r : ℕ) (hp7 : 7 ≤ p) :
    D p 1 (bz p (p^r*u)-bz p u) ∧ D p 1 (bz p (p^r*u-1)-bz p (u-1)):= by
  induction r with
  | zero=> simp [D]
  | succ r ih=>
    obtain ⟨h1,h2,_⟩:= power_gain p u r hp7
    exact ⟨d_cong_trans p 1 (d_mono p (by omega) h1) ih.1,
      d_cong_trans p 1 (d_mono p (by omega) h2) ih.2⟩
theorem all_anchors (hp7 : 7 ≤ p) : Anchors p (bz p):= by
  intro s a ha i
  obtain ⟨hB,hP,_⟩:= power_gain p a s hp7
  fin_cases i
  · simpa [cTable,stateI] using hB
  · by_cases ha0 : a=0
    · simp [ha0,cTable,stateI,D]
    · have h1 : p^(s+1)*a≠0:= Nat.mul_ne_zero (pow_ne_zero _ (Fact.out:p.Prime).ne_zero) ha0
      have h2 : p^s*a≠0:= Nat.mul_ne_zero (pow_ne_zero _ (Fact.out:p.Prime).ne_zero) ha0
      simpa [cTable,stateI,h1,h2] using hP
end
end Dty15
end

-- KnownApery
section
namespace OMA.HiphexAperyRec
open Finset
open scoped Nat
theorem cq (N a b : ℕ) (h : N = a + b) :
    (N.choose a : ℚ) = (N ! : ℚ) / ((a ! : ℚ) * (b ! : ℚ)):= by
  subst h; exact Nat.cast_add_choose ℚ
theorem f1 (N x : ℕ) (h : N = x + 1) : (N ! : ℚ) = ((x : ℚ) + 1) * (x ! : ℚ):= by
  subst h; rw [Nat.factorial_succ]; push_cast; ring
theorem f2 (N x : ℕ) (h : N = x + 2) :
    (N ! : ℚ) = ((x : ℚ) + 2) * ((x : ℚ) + 1) * (x ! : ℚ):= by
  subst h; rw [show x + 2 = x + 1 + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
theorem f0 (N x : ℕ) (h : N = x) : (N ! : ℚ) = (x ! : ℚ):= by subst h; rfl
theorem Gt_ex : ∃ f : ℕ→ ℕ→ ℚ, ∀ n : ℕ, f n 0 = 0 ∧ ∀ k : ℕ, f n (k + 1) = ((n + 1).choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) * (-11 * (n : ℚ) ^ 2 + (6 * (k : ℚ) - 31) * n + (k : ℚ) ^ 2 + 9 * k - 22):=
  ⟨fun n k=> match k with
    | 0=> 0
    | k + 1=> ((n + 1).choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) * (-11 * (n : ℚ) ^ 2 + (6 * (k : ℚ) - 31) * n + (k : ℚ) ^ 2 + 9 * k - 22), fun _=> ⟨rfl, fun _=> rfl⟩⟩
theorem Gt_zero (n : ℕ) : Classical.choose Gt_ex n 0 = 0:= (Classical.choose_spec Gt_ex n).1
theorem Gt_succ (n k : ℕ) : Classical.choose Gt_ex n (k + 1) = ((n + 1).choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) * (-11 * (n : ℚ) ^ 2 + (6 * (k : ℚ) - 31) * n + (k : ℚ) ^ 2 + 9 * k - 22):= (Classical.choose_spec Gt_ex n).2 k
theorem wz_term (n k : ℕ) :
    ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 2 * ((n + 2 + k).choose k : ℚ)
      - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * ((n + 1).choose k : ℚ) ^ 2 *
          ((n + 1 + k).choose k : ℚ)
      - ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)
      = (Classical.choose Gt_ex) n (k + 1) - (Classical.choose Gt_ex) n k:= by
  rcases k with _ | j
  · simp [Gt_zero, Gt_succ]; ring
  · simp only [Gt_zero, Gt_succ]
    rcases (by omega : j + 1 ≤ n ∨ j = n ∨ j = n + 1 ∨ n + 2 ≤ j) with h | h | h | h
    · obtain ⟨t, ht⟩ : ∃ t, n = j + 1 + t:= ⟨n - (j + 1), by omega⟩
      rw [cq (n + 2) (j + 1) (t + 2) (by omega), cq (n + 2 + (j + 1)) (j + 1) (n + 2) (by omega),
        cq (n + 1) (j + 1) (t + 1) (by omega), cq (n + 1 + (j + 1)) (j + 1) (n + 1) (by omega),
        cq n (j + 1) t (by omega), cq (n + (j + 1)) (j + 1) n (by omega),
        cq (n + (j + 1) + 1) (j + 1) (n + 1) (by omega), cq (n + 1) j (t + 2) (by omega),
        cq (n + j + 1) j (n + 1) (by omega)]
      rw [f2 (n + 2) n rfl, f1 (n + 1) n rfl, f1 (j + 1) j rfl, f2 (t + 2) t rfl, f1 (t + 1) t rfl,
        f2 (n + 2 + (j + 1)) (n + j + 1) (by omega), f1 (n + 1 + (j + 1)) (n + j + 1) (by omega),
        f1 (n + (j + 1) + 1) (n + j + 1) (by omega), f0 (n + (j + 1)) (n + j + 1) (by omega)]
      have hq : (n : ℚ) = (j : ℚ) + 1 + (t : ℚ):= by rw [ht]; push_cast; ring
      have h1 : (n ! : ℚ) ≠ 0:= by positivity
      have h2 : (t ! : ℚ) ≠ 0:= by positivity
      have h3 : (j ! : ℚ) ≠ 0:= by positivity
      have h4 : ((n + j + 1) ! : ℚ) ≠ 0:= by positivity
      push_cast
      rw [hq]
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega : j < j + 1)]
      rw [cq (j + 2) (j + 1) 1 (by omega), cq (j + 2 + (j + 1)) (j + 1) (j + 2) (by omega),
        cq (j + 1) (j + 1) 0 (by omega), cq (j + 1 + (j + 1)) (j + 1) (j + 1) (by omega),
        cq (j + (j + 1) + 1) (j + 1) (j + 1) (by omega), cq (j + 1) j 1 (by omega),
        cq (j + j + 1) j (j + 1) (by omega)]
      rw [f2 (j + 2) j rfl, f1 (j + 1) j rfl,
        f2 (j + 2 + (j + 1)) (j + j + 1) (by omega), f1 (j + 1 + (j + 1)) (j + j + 1) (by omega),
        f1 (j + (j + 1) + 1) (j + j + 1) (by omega)]
      have h1 : (j ! : ℚ) ≠ 0:= by positivity
      have h4 : ((j + j + 1) ! : ℚ) ≠ 0:= by positivity
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
      push_cast
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < n + 1 + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < n + 1 + 1)]
      simp only [Nat.choose_self]
      rw [cq (n + 2 + (n + 1 + 1)) (n + 1 + 1) (n + 2) (by omega),
        cq (n + (n + 1) + 1) (n + 1) (n + 1) (by omega)]
      rw [f2 (n + 2 + (n + 1 + 1)) (n + (n + 1) + 1) (by omega), f1 (n + 2) (n + 1) rfl]
      have h1 : ((n + 1) ! : ℚ) ≠ 0:= by positivity
      have h4 : ((n + (n + 1) + 1) ! : ℚ) ≠ 0:= by positivity
      push_cast
      field_simp
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n + 2 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < j)]
      simp
theorem Ht_ex : ∃ f : ℕ→ ℕ→ ℚ, ∀ n : ℕ, f n 0 = 0 ∧ ∀ k : ℕ, f n (k + 1) = 2 * (n.choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ):=
  ⟨fun n k=> match k with
    | 0=> 0
    | k + 1=> 2 * (n.choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ), fun _=> ⟨rfl, fun _=> rfl⟩⟩
theorem Ht_zero (n : ℕ) : Classical.choose Ht_ex n 0 = 0:= (Classical.choose_spec Ht_ex n).1
theorem Ht_succ (n k : ℕ) : Classical.choose Ht_ex n (k + 1) = 2 * (n.choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ):= (Classical.choose_spec Ht_ex n).2 k
theorem bb_ex : ∃ f : ∀ (n : ℕ), ℤ, ∀ (n : ℕ), f n = ∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ):=
  ⟨fun (n : ℕ)=> ∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ), fun _=> rfl⟩
theorem bb_def : ∀ (n : ℕ), Classical.choose bb_ex n = ∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ):=
  Classical.choose_spec bb_ex
theorem cc_ex : ∃ f : ∀ (n : ℕ), ℤ, ∀ (n : ℕ), f n = ((∑ j ∈ range (n + 1), n.choose j * (n - 1).choose j * (n + j - 1).choose j : ℕ) : ℤ):=
  ⟨fun (n : ℕ)=> ((∑ j ∈ range (n + 1), n.choose j * (n - 1).choose j * (n + j - 1).choose j : ℕ) : ℤ), fun _=> rfl⟩
theorem cc_def : ∀ (n : ℕ), Classical.choose cc_ex n = ((∑ j ∈ range (n + 1), n.choose j * (n - 1).choose j * (n + j - 1).choose j : ℕ) : ℤ):=
  Classical.choose_spec cc_ex
theorem sum_ext (n N : ℕ) (hN : n + 1 ≤ N) (f : ℕ→ ℚ) (hf : ∀ k, n < k→ f k = 0) :
    ∑ k ∈ range N, f k = ∑ k ∈ range (n + 1), f k:= by
  symm
  apply Finset.sum_subset
  · intro x hx; simp only [mem_range] at hx ⊢; omega
  · intro k hk hk'
    simp only [mem_range, not_lt] at hk hk'
    exact hf k (by omega)
theorem bb_q (n N : ℕ) (hN : n + 1 ≤ N) :
    (((Classical.choose bb_ex) n : ℤ) : ℚ) = ∑ k ∈ range N, (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ):= by
  rw [sum_ext n N hN]
  · simp only [bb_def]; push_cast; rfl
  · intro k hk; rw [Nat.choose_eq_zero_of_lt hk]; simp
theorem apery_rec (n : ℕ) :
    ((n : ℤ) + 2) ^ 2 * (Classical.choose bb_ex) (n + 2) =
      (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * (Classical.choose bb_ex) (n + 1) + ((n : ℤ) + 1) ^ 2 * (Classical.choose bb_ex) n:= by
  have hq : ((n : ℚ) + 2) ^ 2 * (((Classical.choose bb_ex) (n + 2) : ℤ) : ℚ)
      - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * (((Classical.choose bb_ex) (n + 1) : ℤ) : ℚ)
      - ((n : ℚ) + 1) ^ 2 * (((Classical.choose bb_ex) n : ℤ) : ℚ) = 0:= by
    have hs : ∑ k ∈ range (n + 3),
        (((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 2 * ((n + 2 + k).choose k : ℚ)
        - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * ((n + 1).choose k : ℚ) ^ 2 *
            ((n + 1 + k).choose k : ℚ)
        - ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)) = 0:= by
      rw [sum_congr rfl (fun k _=> wz_term n k), sum_range_sub]
      simp [Gt_zero, Gt_succ]
    rw [bb_q (n + 2) (n + 3) (by omega), bb_q (n + 1) (n + 3) (by omega), bb_q n (n + 3) (by omega),
      ← hs, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have : ((((n : ℤ) + 2) ^ 2 * (Classical.choose bb_ex) (n + 2) -
      (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * (Classical.choose bb_ex) (n + 1) - ((n : ℤ) + 1) ^ 2 * (Classical.choose bb_ex) n : ℤ)
      : ℚ) = 0:= by push_cast; exact hq
  have:= (Int.cast_eq_zero).1 this
  linear_combination this
theorem cc_succ (n : ℕ) :
    (((Classical.choose cc_ex) (n + 1) : ℤ) : ℚ) = ∑ k ∈ range (n + 2),
      ((n + 1).choose k : ℚ) * (n.choose k : ℚ) * ((n + k).choose k : ℚ):= by
  simp only [cc_def]; push_cast
  apply sum_congr rfl
  intro k _
  rw [show n + 1 + k - 1 = n + k by omega]
end OMA.HiphexAperyRec
end

-- NaturalApRec
section
namespace Dty33
open Finset OMA.HiphexAperyRec Dty13 Dty75 Dty36
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def BP (n : ℕ) : ℤ_[p]:= B n
lemma B_int (n : ℕ) : Classical.choose bb_ex n=(B n:ℤ):= by
  rw [bb_def,B]
  push_cast
  rfl
@[simp] lemma BP_zero : BP p 0=1:= by simp [BP,B]
@[simp] lemma BP_one : BP p 1=3:= by simp [BP,B,sum_range_succ]
lemma BP_rec : Recurrence p (BP p):= by
  intro n
  dsimp
  have hb (i : ℕ) : ((BP p i:ℤ_[p]):ℚ_[p])=(B i:ℚ_[p]):= PadicInt.coe_natCast _
  cases n with
  | zero=>
    rw [show 0+1=1 by decide]
    simp only [hb]
    norm_num [B,sum_range_succ,state]
  | succ n=>
    have h:= congrArg (Int.castRingHom ℚ_[p]) (apery_rec n)
    simp only [B_int,map_add,map_mul,map_pow,map_intCast,map_natCast,map_one,map_ofNat] at h
    simp only [state, Matrix.cons_val_one, Matrix.cons_val_zero,
      Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, hb]
    push_cast
    convert h using 1 <;> ring
end
end Dty33
end

-- MatchSmall
section
namespace Dty122
open Dty36 Dty74 Dty75 Dty37
open Matrix Finset
noncomputable section
theorem aperture {F : Type*} [Field F] [CharZero F] (B : ℕ→F) (hz : B 0=1)
    (h : ∀ n:ℕ,((n:F)+1)^2*B (n+1) =
      (11*(n:F)*((n:F)+1)+3)*B n+(n:F)^2*state B n 1) :
    B 1=3 ∧ B 2=19 ∧ B 3=147 ∧ B 4=1251 ∧ B 5=11253:= by
  have hb1 : B 1=3:= by simpa [hz] using h 0
  have hb2 : B 2=19:= by
    have he:= h 1
    norm_num [state,hb1,hz] at he
    linear_combination (1/4:F)*he
  have hb3 : B 3=147:= by
    have he:= h 2
    norm_num [state,hb1,hb2] at he
    linear_combination (1/9:F)*he
  have hb4 : B 4=1251:= by
    have he:= h 3
    norm_num [state,hb2,hb3] at he
    linear_combination (1/16:F)*he
  have hb5 : B 5=11253:= by
    have he:= h 4
    norm_num [state,hb3,hb4] at he
    linear_combination (1/25:F)*he
  exact ⟨hb1,hb2,hb3,hb4,hb5⟩
variable (p : ℕ) [Fact p.Prime]
theorem rec_matches (B : ℕ→ℤ_[p]) (hz : B 0=1) (h : Recurrence p B) :
    Matches p (cTable p B 1):= by
  let b:= fun n=>algebraMap ℤ_[p] ℚ_[p] (B n)
  obtain ⟨h1,h2,h3,h4,h5⟩:= aperture b (by simp [b,hz]) h
  have h_cast (n : ℕ) (x : ℕ) (hx : b n=(x:ℚ_[p])) : B n=(x:ℤ_[p]):= by
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    simpa [b] using hx
  have H1:= h_cast 1 3 (by simpa using h1)
  have H2:= h_cast 2 19 (by simpa using h2)
  have H3:= h_cast 3 147 (by simpa using h3)
  have H4:= h_cast 4 1251 (by simpa using h4)
  have H5:= h_cast 5 11253 (by simpa using h5)
  intro a ha i
  obtain ⟨hlo,hhi⟩:= Finset.mem_Icc.mp ha
  interval_cases a <;> fin_cases i <;> simp [cTable,stateI,bSmall,hz,H1,H2,H3,H4,H5] <;> exact map_ofNat (PadicInt.toZModPow 1) _
theorem transfer_anchors (B : ℕ→ℤ_[p]) (hB : B 0=1) (hr : Recurrence p B)
    (h : Anchors p B) (hp7 : 7≤p) (s : ℕ) :
    ∃ F C D : Dty0.Mat (Dty5.ULoc p),
      Dty14.liftF p F=Dty10.RF p (p^(s+1)) ∧
      Dty14.liftF p C=Dty10.RF p (p^s) ∧
      F-C=Dty1.prime p Unit ^ (3*(s+1)) • D:=
  scalar_to_transfers p B hB hr h (rec_matches p B hB hr) hp7 s
end
end Dty122
end

-- ScalarLeadPower
section
namespace Dty50
open Finset Dty13 Dty6 Dty7 Dty43
  Dty42 Dty104 Dty15 Dty33
  Dty37 Dty75 Dty122
  Dty1 Dty5 Dty10 Dty14
  Dty0
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem depth_exact_lead (u r : ℕ) (hu : 0 < u) (hU : ¬p∣u) (hp7 : 7 ≤ p)
    (l : ℤ_[p]) (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    let k:= 3*(r+1)
    let Y:= (p:ℤ_[p])^k*l*(u:ℤ_[p])^3
    D p (k+1) (bz p (p^(r+1)*u)-bz p (p^r*u)-Y*(bz p (u-1)-2*bz p u)) ∧
    D p (k+1) (bz p (p^(r+1)*u-1)-bz p (p^r*u-1)-Y*(bz p u+2*bz p (u-1))) ∧
    D p (k+1) (cz p (p^(r+1)*u)-cz p (p^r*u)-Y*bz p (u-1)):= by
  let m:= p^r*u
  let k:= 3*(r+1)
  let Y:= (p:ℤ_[p])^k*l*(u:ℤ_[p])^3
  have hm : 0 < m:= Nat.mul_pos (pow_pos (Fact.out:p.Prime).pos _) hu
  have hp : p*m=p^(r+1)*u:= by simp [m,pow_succ',mul_assoc]
  obtain ⟨hB,hP,hC⟩:= B_pair_leading p m (r+1) u hm (by omega) hp hU hp7 l hl
  have hy : l*(XN p m)^3=Y:= by
    rw [XN,hp]
    push_cast
    rw [mul_pow,←pow_mul]
    dsimp [Y,k]
    rw [Nat.mul_comm (r+1) 3]
    ring
  rw [hy] at hB hP hC
  obtain ⟨hmB,hmP⟩:= power_mod p u r hp7
  change D p 1 (bz p m-bz p u) at hmB
  change D p 1 (bz p (m-1)-bz p (u-1)) at hmP
  have hY : D p k Y:= ⟨l*(u:ℤ_[p])^3,by dsimp [Y]; ring⟩
  have hz (a b : ℤ_[p]) (h : D p 1 (a-b)) :
      D p (k+1) (Y*(a-b)):= d_mul p hY h
  have h1 : D p 1 ((bz p (m-1)-2*bz p m)-(bz p (u-1)-2*bz p u)):= by
    have hx:= dvd_sub hmP (hmB.mul_left 2)
    convert hx using 1 <;> ring
  have h2 : D p 1 ((bz p m+2*bz p (m-1))-(bz p u+2*bz p (u-1))):= by
    have hx:= dvd_add hmB (hmP.mul_left 2)
    convert hx using 1 <;> ring
  have hh1:= dvd_add hB (hz _ _ h1)
  have hh2:= dvd_add hP (hz _ _ h2)
  have hh3:= dvd_add hC (hz _ _ hmP)
  rw [hp] at hh1 hh2 hh3
  change D p (k+1) (bz p (p^(r+1)*u)-bz p m-Y*(bz p (u-1)-2*bz p u)) ∧
    D p (k+1) (bz p (p^(r+1)*u-1)-bz p (m-1)-Y*(bz p u+2*bz p (u-1))) ∧
    D p (k+1) (cz p (p^(r+1)*u)-cz p m-Y*bz p (u-1))
  constructor
  · convert hh1 using 1 <;> ring
  constructor
  · convert hh2 using 1 <;> ring
  · convert hh3 using 1 <;> ring
theorem leading_witness (k : ℕ) (x a : ℤ_[p]) (h : D p (k+1) (x-(p:ℤ_[p])^k*a)) :
    ∃ Y : ℤ_[p], x=(p:ℤ_[p])^k*Y ∧ PadicInt.toZMod Y=PadicInt.toZMod a:= by
  obtain ⟨r,hr⟩:= h
  refine ⟨a+p*r,?_,?_⟩
  · rw [pow_succ] at hr
    linear_combination hr
  · rw [map_add,map_mul,map_natCast,(ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl _),zero_mul,add_zero]
theorem real_transfer (hp7 : 7 ≤ p) (s : ℕ) :
    ∃ F C D : Mat (ULoc p), liftF p F=RF p (p^(s+1)) ∧ liftF p C=RF p (p^s) ∧
      F-C=prime p Unit ^ (3*(s+1)) • D:=
  transfer_anchors p (bz p) (Dty33.BP_zero p) (Dty33.BP_rec p)
    (all_anchors p hp7) hp7 s
theorem real_transfer_lifts (hp7 : 7 ≤ p) :
    ∀ s, ∃ L, liftF p L=RF p (p^s):= by
  intro s
  obtain ⟨_,L,_,_,hL,_⟩:= real_transfer p hp7 s
  exact ⟨L,hL⟩
end
end Dty50
end

-- ScaledRational
section
namespace Dty45
open MvPolynomial Dty1 Dty2 Dty18
  Dty24
noncomputable section
variable (p : ℕ) (σ : Type*) [Fact p.Prime]
def Good (x : Loc p σ) : Prop:=
  ∃ n d : Loc p σ, IsUnit (scale p σ d) ∧ scale p σ d*x=scale p σ n
theorem pure (n : Loc p σ) : Good p σ (scale p σ n):= by
  exact ⟨n,1,by simp,by simp⟩
theorem zero_good : Good p σ (0 : Loc p σ):= by
  simpa using pure p σ 0
theorem one_good : Good p σ (1 : Loc p σ):= by
  simpa using pure p σ 1
theorem add_good {x y : Loc p σ} (hx : Good p σ x) (hy : Good p σ y) : Good p σ (x+y):= by
  obtain ⟨nx,dx,ux,hx⟩:= hx
  obtain ⟨ny,dy,uy,hy⟩:= hy
  refine ⟨dy*nx+dx*ny,dx*dy,by simpa using ux.mul uy,?_⟩
  simp only [map_mul,map_add,←hx,←hy]
  ring
theorem mul_good {x y : Loc p σ} (hx : Good p σ x) (hy : Good p σ y) : Good p σ (x*y):= by
  obtain ⟨nx,dx,ux,hx⟩:= hx
  obtain ⟨ny,dy,uy,hy⟩:= hy
  refine ⟨nx*ny,dx*dy,by simpa using ux.mul uy,?_⟩
  simp only [map_mul,←hx,←hy]
  ring
theorem sub_good {x y : Loc p σ} (hx : Good p σ x) (hy : Good p σ y) : Good p σ (x-y):= by
  obtain ⟨nx,dx,ux,hx⟩:= hx
  obtain ⟨ny,dy,uy,hy⟩:= hy
  refine ⟨dy*nx-dx*ny,dx*dy,by simpa using ux.mul uy,?_⟩
  simp only [map_mul,map_sub,←hx,←hy]
  ring
theorem inverse_good {d x : Loc p σ} (hd : IsUnit (scale p σ d))
    (hx : scale p σ d*x=1) : Good p σ x:= ⟨1,d,hd,by simpa using hx⟩
lemma weight_pos {m : σ→₀ ℕ} (hm : m≠0) : 0<weight m:= by
  classical
  obtain ⟨i,hi⟩:= Finsupp.support_nonempty_iff.mpr hm
  exact (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)).trans_le
    (Finset.single_le_sum (fun j _=> Nat.zero_le (m j)) hi)
theorem const_red_scale (d : Loc p σ) :
    red p σ 1 (scale p σ d)=C (coeff 0 (red p σ 1 (scale p σ d))):= by
  ext m
  by_cases hm : m=0
  · subst m
    simp
  · have h:= leading_degree p σ 0 d (scale p σ d) (by simp) m (weight_pos σ hm)
    rw [h,MvPolynomial.coeff_C_of_ne_zero hm]
theorem leading_good (k : ℕ) {x y : Loc p σ} (hx : Good p σ x)
    (hxy : x=prime p σ ^ k*y) (m : σ→₀ ℕ) (hm : k<weight m) :
    coeff m (red p σ 1 y)=0:= by
  obtain ⟨n,d,hd,hnd⟩:= hx
  have h:= leading_degree p σ k n (y*scale p σ d) (by rw [←hnd,hxy]; ring) m hm
  let a:= coeff 0 (red p σ 1 (scale p σ d))
  have ha : IsUnit a:= by
    have h':= hd.map (red p σ 1)
    rw [const_red_scale] at h'
    have h'':= h'.map (MvPolynomial.eval (fun _ : σ=> (0 : ZMod (p^1))))
    simpa [a] using h''
  rw [map_mul,const_red_scale p σ d,mul_comm,MvPolynomial.coeff_C_mul,mul_comm] at h
  change coeff m (red p σ 1 y)*a=0 at h
  obtain ⟨u,hu⟩:= ha
  rw [←hu] at h
  calc
    coeff m (red p σ 1 y)=coeff m (red p σ 1 y)*(↑u*(↑u⁻¹ : ZMod (p^1))):= by simp
    _ = 0:= by rw [←mul_assoc,h,zero_mul]
end
end Dty45
end

-- PrefixLifts
section
namespace Dty25
open Matrix Finset MvPolynomial Dty1 Dty2 Dty5
  Dty18 Dty0 Dty22 Dty10 Dty84
  Dty85 Dty3 Dty74 Dty37
  Dty14 Dty105 Dty36 Dty20
  Dty19 Dty45
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def dpre (i : ℕ) : Poly p Unit:= X ()+(i:Poly p Unit)+1
def dig (i : ℕ) (hi : i+1<p) : Den p Unit:=
  affineDen p Unit ((i+1:ℕ):ℤ_[p])
    (unit_nat p _ (Nat.not_dvd_of_pos_of_lt (by omega) hi)) 1 (by decide) ()
lemma dig_scale (i : ℕ) (hi : i+1<p) :
    inc p Unit (dig p i hi:Poly p Unit)=scale p Unit (inc p Unit (dpre p i)):= by
  rw [scale,subst_inc]
  congr 1
  simp [dig,affineDen,scaleAssign,dpre]
  ring
def dinv (i : ℕ) : ULoc p:=
  if hi : i+1<p then inverseDen p Unit (dig p i hi) else 0
theorem dinv_good (i : ℕ) : Good p Unit (dinv p i):= by
  unfold dinv
  split_ifs with hi
  · apply inverse_good p Unit (d:=inc p Unit (dpre p i))
    · rw [←dig_scale p i hi]
      exact IsLocalization.map_units (ULoc p) (dig p i hi)
    · rw [←dig_scale p i hi]
      exact denominator_mul_inverse p Unit _
  · exact zero_good p Unit
lemma dinv_f (i : ℕ) (hi : i+1<p) :
    intoFrac p Unit (dinv p i)=((p:Fr p)*Z p+i+1)⁻¹:= by
  simp only [dinv,dif_pos hi]
  rw [intoFrac_inverse,←intoFrac_inc, dig_scale]
  change (scF p (dpre p i))⁻¹=_
  rw [dpre,map_add,map_add,scF_X,map_natCast,map_one]
def prefDen (b : ℕ) : ULoc p:= ∏ i ∈ range b, (dinv p i)^2
lemma prefDen_good (b : ℕ) : Good p Unit (prefDen p b):= by
  induction b with
  | zero=> simpa [prefDen] using one_good p Unit
  | succ b ih=>
    rw [prefDen, Finset.prod_range_succ,←prefDen]
    have he:= mul_good p Unit (dinv_good p b) (dinv_good p b)
    exact mul_good p Unit ih (by simpa only [pow_two] using he)
def PL (A : Mat (ULoc p)) (b : ℕ) : Mat (ULoc p):=
  prefDen p b • roll (fun i=>mmap (affineLoc p Unit (fun _=>(i:ℤ_[p]))) A) b
lemma normalized_block (A : Mat (ULoc p)) (q i : ℕ)
    (hA : liftF p A=RF p q) :
    liftF p (mmap (affineLoc p Unit (fun _=>(i:ℤ_[p]))) A)=
      reg q ((p:Fr p)*Z p+i):= by
  unfold liftF at hA ⊢
  have ht : (intoFrac p Unit).comp (affineLoc p Unit (fun _=>(i:ℤ_[p]))) =
        (affineFrac p Unit (fun _=>(i:ℤ_[p]))).comp (intoFrac p Unit):=
      RingHom.ext (affine_frac_compat p Unit _)
  rw [←mmap_comp,ht,mmap_comp,hA,RF,map_reg,affine_Z]
lemma trans_reg (q i : ℕ) (hq : 0<q) : trans q ((q:Fr p)*((p:Fr p)*Z p+i)) =
    (((p:Fr p)*Z p+i+1)⁻¹)^2 • reg q ((p:Fr p)*Z p+i):= by
  rw [reg_norm q hq _ (digit_ne p i),Dty0.norm,smul_smul,inv_pow,inv_mul_cancel₀
    (pow_ne_zero _ (digit_ne p i)),one_smul]
theorem liftPL (q b : ℕ) (hq : 0<q) (hb : b<p) (A : Mat (ULoc p))
    (hA : liftF p A=RF p q) :
    liftF p (PL p A b)=trans (q*b) (((p*q:ℕ):Fr p)*Z p):= by
  dsimp [PL,liftF]
  rw [mmap_smul,mmap_roll,prefDen,map_prod,←roll_smul]
  rw [show (((p*q:ℕ):Fr p)*Z p)=(q:Fr p)*((p:Fr p)*Z p) by push_cast; ring,trans_blocksAt]
  apply roll_congr
  intro i hi
  rw [map_pow,dinv_f p i (by omega)]
  change _ • liftF p (mmap (affineLoc p Unit (fun _=>(i:ℤ_[p]))) A)=_
  rw [normalized_block p A q i hA,←trans_reg p q i hq]
theorem prefix_defect (A B : Mat (ULoc p)) (b k : ℕ)
    (h : ∃ D : Mat (ULoc p), A-B=prime p Unit ^ k • D) :
    ∃ D : Mat (ULoc p), PL p A b-PL p B b=prime p Unit ^ k • D ∧
      ∀ i j, Good p Unit (D i j):= by
  obtain ⟨E,hE⟩:= roll_digit_defect p Unit (fun i _=>(i:ℤ_[p])) A B b k h
  refine ⟨prefDen p b • mmap (scale p Unit) E,?_,?_⟩
  · have he:= congrArg ((prefDen p b) • ·) hE
    rw [smul_sub,smul_comm (prefDen p b) (prime p Unit^k)] at he
    exact he
  · intro i j
    exact mul_good p Unit (prefDen_good p b) (pure p Unit (E i j))
end
end Dty25
end

-- AffineResidue
section
namespace Dty51
open MvPolynomial Dty24 Finset
variable {σ R : Type*} [CommRing R]
lemma weight_eq_zero {m : σ→₀ ℕ} (h : weight m=0) : m=0:= by
  classical
  ext i
  have hs : ∀ i∈m.support, m i=0:= by
    intro i hi
    have hi' : m i≤weight m:= Finset.single_le_sum (fun j _=> Nat.zero_le (m j)) hi
    omega
  by_cases he : i∈m.support
  · exact hs i he
  · simpa using (Finsupp.notMem_support_iff.mp he)
lemma weight_one_iff {m : σ→₀ ℕ} :
    weight m=1 ↔ ∃ a, m=Finsupp.single a 1:= Finsupp.sum_eq_one_iff m
theorem affine_rep [Fintype σ] (P : MvPolynomial σ R)
    (h : ∀ m, 1 < weight m→ coeff m P=0) :
    P = C (coeff 0 P) +
        ∑ i : σ, C (coeff (Finsupp.single i 1) P) * X i:= by
  classical
  ext m
  have hEq (i : σ) :
      coeff m (C (coeff (Finsupp.single i 1) P) * X i) =
        if Finsupp.single i 1=m then coeff (Finsupp.single i 1) P else 0:= by
    rw [coeff_C_mul,X,coeff_monomial]
    split <;> simp_all [eq_comm]
  by_cases h0 : weight m=0
  · have hmz : m=0:= weight_eq_zero h0
    subst m
    simp only [coeff_add,coeff_C,if_true,coeff_sum, hEq]
    have hh : (∑ i : σ, if Finsupp.single i 1=(0:σ→₀ℕ) then coeff (Finsupp.single i 1) P else 0)=0:= by
      apply sum_eq_zero
      intro i _
      rw [if_neg]
      intro he
      have h:= congrArg (fun d : σ→₀ℕ=> d i) he
      simp at h
    rw [hh,add_zero]
  · by_cases h1 : weight m=1
    · obtain ⟨i,rfl⟩:= weight_one_iff.mp h1
      have hn : (Finsupp.single i 1:σ→₀ ℕ) ≠ 0:= by
        intro hh
        have:= congrArg (fun v : σ→₀ ℕ=> v i) hh
        simp at this
      simp only [coeff_add,coeff_C,if_neg (Ne.symm hn),zero_add,coeff_sum,hEq]
      have hsingle (j : σ) : Finsupp.single j 1=(Finsupp.single i 1:σ→₀ ℕ) ↔ j=i:= by
        constructor
        · intro h
          by_contra h'
          have:= congrArg (fun d : σ→₀ ℕ=> d i) h
          simp [Finsupp.single_eq_of_ne (Ne.symm h')] at this
        · rintro rfl
          rfl
      simp_rw [hsingle]
      simp
    · have hgt : 1 < weight m:= by omega
      have hmz : m≠0:= by
        intro he
        subst m
        exact h0 rfl
      rw [h m hgt,coeff_add,coeff_C,if_neg (Ne.symm hmz),zero_add,coeff_sum]
      symm
      apply sum_eq_zero
      intro i _
      rw [hEq,if_neg]
      intro he
      exact h1 (weight_one_iff.mpr ⟨i,he.symm⟩)
end Dty51
end

-- KernelShape
section
namespace Dty52
open Matrix MvPolynomial Dty24 Dty1 Dty2
  Dty18 Dty45 Dty51 Dty0
noncomputable section
variable (p : ℕ) (σ : Type*) [Fact p.Prime]
def locX (i : σ) : Loc p σ:= inc p σ (X i)
@[simp] lemma red_X (k : ℕ) (i : σ) : red p σ k (locX p σ i) = X i:= by
  simp [locX,tr]
theorem peel_keep_factor (k n : ℕ) (i : σ) (x y u : Loc p σ)
    (h : x=prime p σ ^ k*y) (hs : x=locX p σ i^n*u) :
    ∃ v, y=locX p σ i^n*v:= by
  have hz : red p σ k x=0:= (red_eq_zero_iff p σ k x).mpr ⟨y,h⟩
  rw [hs,map_mul,map_pow,red_X,X_pow_eq_monomial] at hz
  have hu : red p σ k u=0:= by
    ext m
    have he:= congrArg (coeff (Finsupp.single i n+m)) hz
    simpa using he
  obtain ⟨v,hv⟩:= (red_eq_zero_iff p σ k u).mp hu
  refine ⟨v,?_⟩
  have he : prime p σ ^ k*y=prime p σ ^ k*(locX p σ i^n*v):= by
    rw [←h,hs,hv]
    ring
  have he':= congrArg (intoFrac p σ) he
  rw [map_mul,map_mul,Dty3.frac_prime] at he'
  exact intoFrac_injective p σ (mul_left_cancel₀
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero)) he')
theorem affine_vanish_factor (g : MvPolynomial σ (ZMod (p^1)))
    (hd : ∀ m, 1<weight m→ coeff m g=0) (i : σ)
    (hf : ∃ v, g=X i^2*v) : g=0:= by
  ext m
  by_cases hm : 1<weight m
  · simpa using hd m hm
  obtain ⟨v,hv⟩:= hf
  have hn : ¬ Finsupp.single i 2 ≤ m:= by
    intro he
    have he' : 2 ≤ m i:= by simpa using he i
    classical
    have hi : i∈m.support:= Finsupp.mem_support_iff.mpr (by omega)
    have h' : m i ≤ weight m:= Finset.single_le_sum (fun j _=>Nat.zero_le (m j)) hi
    omega
  rw [hv,X_pow_eq_monomial,coeff_monomial_mul',if_neg hn]
  simp
variable {σ}
theorem quotient_affine (x y : Loc p σ) (hx : Good p σ x) (h : x=prime p σ*y) :
    ∀ m, 1<weight m→ coeff m (red p σ 1 y)=0:= by
  intro m hm
  exact leading_good p σ 1 hx (by simpa using h) m hm
theorem axis_offdiag (X Y : Mat (Loc p (Fin 2)))
    (hg : ∀ i j, Good p (Fin 2) (X i j))
    (h : X=prime p (Fin 2) • Y)
    (hr : ∀ j, ∃ u, X 1 j=locX p (Fin 2) 0^2*u)
    (hc : ∀ i, ∃ u, X i 1=locX p (Fin 2) 1^2*u) :
    (∀ j, red p (Fin 2) 1 (Y 1 j)=0) ∧ (∀ i, red p (Fin 2) 1 (Y i 1)=0):= by
  have foo (i j c : Fin 2) (hf : ∃ u, X i j=locX p (Fin 2) c^2*u) :
      red p (Fin 2) 1 (Y i j)=0:= by
    obtain ⟨u,hu⟩:= hf
    have hh:= congrArg (fun T : Mat (Loc p (Fin 2))=>T i j) h
    have hh' : X i j=prime p (Fin 2) * Y i j:= hh
    obtain ⟨v,hv⟩:= peel_keep_factor p (Fin 2) 1 2 c (X i j) (Y i j) u
      (by simpa using hh') hu
    apply affine_vanish_factor p (Fin 2) _ (quotient_affine p _ _ (hg i j) hh') c
    refine ⟨red p (Fin 2) 1 v,?_⟩
    rw [hv,map_mul,map_pow,red_X]
  exact ⟨fun j=>foo 1 j 0 (hr j),fun i=>foo i 1 1 (hc i)⟩
end
end Dty52
end

-- CoordinateSquare
section
namespace Dty106
open Matrix Finset MvPolynomial Dty1 Dty2 Dty5
  Dty0 Dty22 Dty3 Dty10
  Dty14 Dty83 Dty19 Dty25
  Dty52 Dty20
noncomputable section
variable (p : ℕ) [Fact p.Prime]
lemma poly_X_left {R : Type*} [CommRing R] [IsDomain R] (a b : Polynomial R)
    (hb : b.coeff 0≠0) (h : Polynomial.X ∣ a*b) : Polynomial.X ∣ a:= by
  apply Polynomial.X_dvd_iff.mpr
  have hh:= Polynomial.X_dvd_iff.mp h
  rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,
    ←Polynomial.coeff_zero_eq_eval_zero,←Polynomial.coeff_zero_eq_eval_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_right hb
theorem poly_sq_left {R : Type*} [CommRing R] [IsDomain R] (a b : Polynomial R)
    (hb : b.coeff 0≠0) (h : Polynomial.X^2 ∣ a*b) : Polynomial.X^2 ∣ a:= by
  have h1 : Polynomial.X ∣ a:=
    poly_X_left a b hb ((by rw [pow_two]; exact dvd_mul_right _ _ : Polynomial.X∣Polynomial.X^2).trans h)
  obtain ⟨c,rfl⟩:= h1
  obtain ⟨u,hu⟩:= h
  rw [pow_two,mul_assoc,mul_assoc] at hu
  have h2 : c*b=Polynomial.X*u:= mul_left_cancel₀ Polynomial.X_ne_zero hu
  obtain ⟨v,hv⟩:= poly_X_left c b hb ⟨u,h2⟩
  exact ⟨v,by rw [hv,pow_two,mul_assoc]⟩
def uni : Poly p Unit ≃ₐ[ℤ_[p]] Polynomial ℤ_[p]:= MvPolynomial.uniqueAlgEquiv _ _
lemma uni_eval (P : Poly p Unit) : (uni p P).eval 0=MvPolynomial.eval (fun _=>0) P:= by
  have hh : (Polynomial.evalRingHom (0:ℤ_[p])).comp (uni p).toRingEquiv.toRingHom =
      MvPolynomial.eval (fun _ : Unit=>0):= by
    ext i c <;> simp [uni,MvPolynomial.uniqueAlgEquiv_apply]
  exact RingHom.congr_fun hh P
lemma square_left (a b : Poly p Unit) (hb : MvPolynomial.eval (fun _=>0) b≠0)
    (h : MvPolynomial.X ()^2 ∣ a*b) : MvPolynomial.X ()^2 ∣ a:= by
  have hv : (uni p b).coeff 0≠0:= by rwa [Polynomial.coeff_zero_eq_eval_zero,uni_eval]
  have hx : uni p (MvPolynomial.X ())=Polynomial.X:= by simp [uni]
  obtain ⟨y,hy⟩:= h
  have h' : Polynomial.X^2 ∣ uni p a * uni p b:= by
    refine ⟨uni p y,?_⟩
    have hh:= congrArg (uni p) hy
    simpa only [map_mul,map_pow,hx] using hh
  obtain ⟨f,hf⟩:= poly_sq_left _ _ hv h'
  refine ⟨(uni p).symm f,(uni p).injective ?_⟩
  rw [map_mul,map_pow,hx,AlgEquiv.apply_symm_apply]
  exact hf
theorem loc_div_square (x : ULoc p) (a b : Poly p Unit)
    (hb : MvPolynomial.eval (fun _=>0) b≠0)
    (ha : MvPolynomial.X ()^2 ∣ a)
    (he : x*inc p Unit b=inc p Unit a) :
    ∃ y, x=(locX p Unit ())^2*y:= by
  obtain ⟨⟨v,d⟩,hd⟩:= IsLocalization.surj (Den p Unit) x
  change x*inc p Unit (d:Poly p Unit)=inc p Unit v at hd
  have hc : inc p Unit (v*b)=inc p Unit (a*d):= by
    rw [map_mul,map_mul,←hd,←he]
    ring
  have inj : Function.Injective (inc p Unit):= by
    intro u v hh
    have hn:= congrArg (intoFrac p Unit) hh
    exact IsFractionRing.injective (Poly p Unit) (Fr p) (by simpa using hn)
  have hh : v*b=a*d:= inj hc
  obtain ⟨w,hw⟩:= square_left p v b hb (by rw [hh]; exact ha.mul_right (d:Poly p Unit))
  refine ⟨inc p Unit w*inverseDen p Unit d,?_⟩
  calc
    x = x*(inc p Unit d*inverseDen p Unit d):= by rw [denominator_mul_inverse,mul_one]
    _ = locX p Unit ()^2*(inc p Unit w*inverseDen p Unit d):= by
      rw [←mul_assoc,hd,hw,map_mul,map_pow,locX,mul_assoc]
theorem num_last_factor (q : ℕ) (hq : 0<q) (i : Fin 2) :
    MvPolynomial.X ()^2 ∣ (numPoly p q) i 1:= by
  obtain ⟨k,rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
  rw [numPoly,roll_head]
  simp [Matrix.mul_apply,Fin.sum_univ_two,nMat,mul_pow]
  exact (dvd_mul_left _ _).mul_left _
lemma den_eval_nonzero (q : ℕ) (hq : 0<q) : MvPolynomial.eval (fun _=>0) (denPoly p q)≠0:= by
  rw [denPoly_value p q 0,mul_zero]
  simp only [zero_add]
  apply mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
  apply prod_ne_zero_iff.mpr
  intro i hi
  exact pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero i)
theorem reg_col_factor (q : ℕ) (hq : 0<q) (A : Mat (ULoc p)) (hA : liftF p A=RF p q)
    (i : Fin 2) : ∃ y, A i 1=(locX p Unit ())^2*y:= by
  apply loc_div_square p (A i 1) ((numPoly p q) i 1) (denPoly p q)
    (den_eval_nonzero p q hq) (num_last_factor p q hq i)
  apply intoFrac_injective p Unit
  have hh:= congrArg (fun T : Mat (Fr p)=>T i 1) hA
  have hN:= congrArg (fun T : Mat (Fr p)=>T i 1) (numPoly_map p q)
  have hn:= poly_nonzero_at_nat p q hq 0
  change intoFrac p Unit (A i 1)=RF p q i 1 at hh
  rw [map_mul,hh,intoFrac_inc,intoFrac_inc,RF,reg,Matrix.smul_apply,smul_eq_mul]
  rw [←denPoly_map]
  change (algebraMap (Poly p Unit) (Fr p) (denPoly p q))⁻¹*
        (roll (fun i=>num ((q:Fr p)*Z p+i)) q) i 1*
        (algebraMap (Poly p Unit) (Fr p) (denPoly p q)) =
      (algebraMap (Poly p Unit) (Fr p)) (numPoly p q i 1)
  rw [mul_right_comm,inv_mul_cancel₀ hn,one_mul]
  exact hN.symm
end
end Dty106
end

-- BivCoordinates
section
namespace Dty8
open RingHom Matrix MvPolynomial Dty1 Dty2 Dty5
  Dty18 Dty3 Dty10 Dty19 Dty45
noncomputable section
variable (p : ℕ) [Fact p.Prime]
abbrev BLoc:= Loc p (Fin 2)
abbrev BFr:= Frac p (Fin 2)
def axisP (i : Fin 2) : Poly p Unit→+* Poly p (Fin 2):=
  (MvPolynomial.rename (R:=ℤ_[p]) (fun _ : Unit=>i)).toRingHom
theorem axisP_subst (i : Fin 2) : axisP p i = substPoly p Unit (Fin 2) (fun _=>X i):= by
  ext j c <;> simp [axisP]
def axis (i : Fin 2) : ULoc p→+* BLoc p:= subst p Unit (Fin 2) (fun _=>X i)
def axisF (i : Fin 2) : Fr p→+* BFr p:=
  IsFractionRing.lift (g:= (algebraMap (Poly p (Fin 2)) (BFr p)).comp (axisP p i))
    ((IsFractionRing.injective (Poly p (Fin 2)) (BFr p)).comp
      (MvPolynomial.rename_injective _ (fun _ _ _=> rfl)))
lemma axisF_base (i : Fin 2) (x : Poly p Unit) :
    axisF p i (algebraMap (Poly p Unit) (Fr p) x)=
      algebraMap (Poly p (Fin 2)) (BFr p) (axisP p i x):= by
  unfold axisF
  rw [IsFractionRing.lift_algebraMap]
  rfl
lemma axisF_Z (i : Fin 2) : axisF p i (Z p)=coord p (Fin 2) i:= by
  unfold Z coord
  rw [axisF_base]
  simp [axisP]
lemma axis_compat (i : Fin 2) (x : ULoc p) :
    intoFrac p (Fin 2) (axis p i x)=axisF p i (intoFrac p Unit x):= by
  let f:= (intoFrac p (Fin 2)).comp (axis p i)
  let g:= (axisF p i).comp (intoFrac p Unit)
  suffices h : f=g by exact RingHom.congr_fun h x
  apply IsLocalization.ringHom_ext (Den p Unit)
  apply RingHom.ext
  intro a
  change intoFrac p (Fin 2) (axis p i (inc p Unit a)) =
    axisF p i (intoFrac p Unit (inc p Unit a))
  rw [axis,subst_inc,intoFrac_inc,intoFrac_inc,axisF_base,axisP_subst]
lemma axis_scale (i : Fin 2) : (axis p i).comp (scale p Unit) =
    (scale p (Fin 2)).comp (axis p i):= by
  apply IsLocalization.ringHom_ext (Den p Unit)
  apply RingHom.ext
  intro a
  change axis p i (scale p Unit (inc p Unit a))=scale p (Fin 2) (axis p i (inc p Unit a))
  unfold axis scale
  simp only [subst_inc]
  congr 1
  let f:= (substPoly p Unit (Fin 2) fun _=>X i).comp
    (substPoly p Unit Unit (scaleAssign p Unit))
  let g:= (substPoly p (Fin 2) (Fin 2) (scaleAssign p (Fin 2))).comp
    (substPoly p Unit (Fin 2) fun _=>X i)
  suffices h : f=g by exact RingHom.congr_fun h a
  ext j c <;> simp [f,g,scaleAssign,piv]
theorem axis_good (i : Fin 2) {x : ULoc p} (hx : Good p Unit x) :
    Good p (Fin 2) (axis p i x):= by
  obtain ⟨n,d,hu,he⟩:= hx
  have h (z : ULoc p) : axis p i (scale p Unit z)=scale p (Fin 2) (axis p i z):=
    RingHom.congr_fun (axis_scale p i) z
  refine ⟨axis p i n,axis p i d,?_,?_⟩
  · rw [←h]
    exact hu.map (axis p i)
  · rw [←h,←h,←map_mul,he]
end
end Dty8
end

-- BlockKernel
section
namespace Dty16
open Finset Matrix Dty0 Dty41
noncomputable section
variable {F : Type*} [Field F] [CharZero F]
def mask (signed : Bool) (i : ℕ) : F:= if signed then (-1:F)^i else 1
def head (q i : ℕ) (z : F) : Mat F:= Dty0.trans i ((q:F)*z)
def pre (p q b : ℕ) (z : F) : Mat F:= head (p*q) (q*b) z
def term (signed : Bool) (J : Mat F) (q : ℕ) (z w : F) (i : ℕ) : Mat F:=
  (mask signed i * ((q:F)/((q:F)*z+i))^2) •
    ((head q i z)ᵀ * J * (head q (q-i) w))
def K (signed : Bool) (J : Mat F) (q : ℕ) (z w : F) : Mat F:=
  ∑ i∈Ico 1 q,term signed J q z w i
lemma mask_digit (signed : Bool) {q b j : ℕ} (hq : Odd q) :
    (mask signed (q*b+j):F)=mask signed b * mask signed j:= by
  cases signed <;> simp [mask,odd_radix_sign hq]
lemma head_digit (p q b j : ℕ) (z : F) :
    head (p*q) (q*b+j) z = head q j ((p:F)*z+b)*pre p q b z:= by
  unfold head pre head
  rw [trans_add]
  congr 2 <;> push_cast <;> ring
theorem inner (signed : Bool) (J : Mat F) {p q b j : ℕ} (z w : F)
    (hq : Odd q) (hb : b<p) (hj : j<q) :
    term signed J (p*q) z w (q*b+j) =
      ((p:F)^2 * mask signed b) •
       ((pre p q b z)ᵀ * term signed J q ((p:F)*z+b) ((p:F)*w+(p-1-b:ℕ)) j *
        pre p q (p-1-b) w):= by
  unfold term
  rw [head_digit, right_interior hb hj,head_digit,transpose_mul,mask_digit signed hq]
  have hd : (((p*q:ℕ):F)*z+(q*b+j:ℕ)) = ((q:F)*((p:F)*z+b)+j):= by
    push_cast
    ring
  rw [hd,Nat.cast_mul,mul_div_assoc,mul_pow]
  simp only [mul_smul_comm,smul_mul_assoc,smul_smul]
  congr 1 <;> try ring
  simp only [Matrix.mul_assoc]
theorem boundary (signed : Bool) (J : Mat F) {p q b : ℕ} (z w : F)
    (hq : 0<q) (ho : Odd q) (hb : b≤p) :
    term signed J (p*q) z w (q*b) =
      ((p:F)^2 * mask signed b / (((p:F)*z+b)^2)) •
       ((pre p q b z)ᵀ * J * pre p q (p-b) w):= by
  unfold term pre
  rw [right_boundary hb]
  have hd : (((p*q:ℕ):F)*z+(q*b:ℕ)) = ((q:F)*((p:F)*z+b)):= by
    push_cast
    ring
  have hs : (mask signed (q*b):F)=mask signed b:= by
    simpa [mask] using (mask_digit (F:=F) signed (b:=b) (j:=0) ho)
  rw [hd,Nat.cast_mul,hs]
  have hu : ((p:F)*(q:F))/((q:F)*((p:F)*z+b)) = (p:F)/((p:F)*z+b):= by
    rw [mul_comm (p:F),mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega : q≠0))]
  rw [hu,div_pow]
  congr 1
  ring
theorem split (signed : Bool) (J : Mat F) {p q : ℕ} (z w : F)
    (hp : 0<p) (hq : 0<q) (ho : Odd q) :
    K signed J (p*q) z w =
      (∑ b∈range p, ((p:F)^2 * mask signed b) •
         ((pre p q b z)ᵀ * K signed J q ((p:F)*z+b) ((p:F)*w+(p-1-b:ℕ)) *
          pre p q (p-1-b) w)) +
      ∑ b∈Ico 1 p, ((p:F)^2 * mask signed b / (((p:F)*z+b)^2)) •
         ((pre p q b z)ᵀ * J * pre p q (p-b) w):= by
  let f (i : ℕ):= if i=0 then (0:Mat F) else term signed J (p*q) z w i
  have hf : f 0=0:= by simp [f]
  have h0 : (∑ i∈Ico 1 (p*q),f i)=K signed J (p*q) z w:= by
    apply sum_congr rfl
    intro i hi
    simp [f,show i≠0 by have:= mem_Ico.mp hi; omega]
  rw [←h0,sum_interior_digits p q hp hq f hf]
  congr 1
  · apply sum_congr rfl
    intro b hb
    simp only [K,Finset.mul_sum,Finset.sum_mul,Finset.smul_sum]
    apply sum_congr rfl
    intro j hj
    have h0 : q*b+j≠0:= by have:= mem_Ico.mp hj; omega
    simp only [f,if_neg h0]
    exact inner signed J z w ho (mem_range.mp hb) (mem_Ico.mp hj).2
  · apply sum_congr rfl
    intro b hb
    have h0 : q*b≠0:= Nat.mul_ne_zero (by omega) (by have:= mem_Ico.mp hb; omega)
    simp only [f,if_neg h0]
    exact boundary signed J z w hq ho (by have:= mem_Ico.mp hb; omega)
end
end Dty16
end

-- BivKernelConstruction
section
namespace Dty11
open Matrix Finset MvPolynomial Dty1 Dty2 Dty5
  Dty18 Dty3 Dty10 Dty19
  Dty45 Dty8 Dty0 Dty25
  Dty16 Dty20
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def bivF : Mat (BLoc p)→+* Mat (BFr p):= mmap (intoFrac p (Fin 2))
def zc (i : Fin 2) : BFr p:= coord p (Fin 2) i
def ba (b d : ℕ) : Fin 2→ ℤ_[p]:= ![(b:ℤ_[p]),(d:ℤ_[p])]
lemma map_step {F G : Type*} [Field F] [Field G] (f : F→+* G) (x : F) :
    mmap f (step x)=step (f x):= by simp only [step,mmap_smul,map_inv₀,map_pow,map_add,map_one,map_num]
lemma map_trans {F G : Type*} [Field F] [Field G] (f : F→+* G) (n : ℕ) (x : F) :
    mmap f (trans n x)=trans n (f x):= by
  rw [Dty0.trans,Dty0.trans,mmap_roll]
  apply roll_congr
  intro i hi
  rw [map_step,map_add,map_natCast]
lemma zc_aff (b d : ℕ) (i : Fin 2) :
    affineFrac p (Fin 2) (ba p b d) (zc p i) =
      (p:BFr p)*zc p i + if i=0 then (b:BFr p) else (d:BFr p):= by
  unfold zc coord
  rw [affineFrac_base]
  fin_cases i <;> simp [affinePoly,affineAssign,piv,ba,add_comm]
def axPL (A : Mat (ULoc p)) (i : Fin 2) (b : ℕ) : Mat (BLoc p):= mmap (axis p i) (PL p A b)
lemma axPL_eq (A : Mat (ULoc p)) (q b : ℕ) (hq : 0<q) (hb : b<p)
    (hA : Dty14.liftF p A=RF p q) (i : Fin 2) :
    bivF p (axPL p A i b)=pre p q b (zc p i):= by
  rw [bivF,axPL,←mmap_comp,show (intoFrac p (Fin 2)).comp (axis p i) =
    (axisF p i).comp (intoFrac p Unit) from RingHom.ext (axis_compat p i),mmap_comp]
  change mmap (axisF p i) (Dty14.liftF p (PL p A b))=_
  rw [liftPL p q b hq hb A hA, map_trans, map_mul,map_natCast,axisF_Z, pre,head]
  rfl
def dBi (b : ℕ) : BLoc p:= axis p 0 (dinv p (b-1))
lemma dBi_val (b : ℕ) (hb0 : 0<b) (hb : b<p) :
    intoFrac p (Fin 2) (dBi p b)=((p:BFr p)*zc p 0+b)⁻¹:= by
  rw [dBi,axis_compat,dinv_f p (b-1) (by omega),map_inv₀,map_add,map_add,map_mul,map_natCast,
    map_natCast,axisF_Z,map_one]
  have h : (↑(b-1):BFr p)+1=b:= by
    exact_mod_cast (Nat.sub_add_cancel (by omega : 1≤b))
  simp only [add_assoc,h]
  rfl
def signL (sgn : Bool) (b : ℕ) : BLoc p:= if sgn then (-1) ^ b else 1
@[simp] lemma signL_map (sgn : Bool) (b : ℕ) :
    intoFrac p (Fin 2) (signL p sgn b)=mask sgn b:= by cases sgn <;> simp [signL,mask]
def Kstep (sgn : Bool) (J : Mat (BLoc p)) (A : Mat (ULoc p)) (K0 : Mat (BLoc p)) :
    Mat (BLoc p):=
  (∑ b∈range p, (prime p (Fin 2)^2 * signL p sgn b) •
    ((axPL p A 0 b)ᵀ * mmap (affineLoc p (Fin 2) (ba p b (p-1-b))) K0 *
      axPL p A 1 (p-1-b)))+
  ∑ b∈Ico 1 p, (prime p (Fin 2)^2 * signL p sgn b * (dBi p b)^2) •
    ((axPL p A 0 b)ᵀ * J * axPL p A 1 (p-b))
theorem Kstep_correct (sgn : Bool) (J : Mat (BLoc p)) (A : Mat (ULoc p)) (K0 : Mat (BLoc p))
    (q : ℕ) (hq : 0<q) (ho : Odd q)
    (hA : Dty14.liftF p A=RF p q)
    (hsub : ∀ b d, bivF p (mmap (affineLoc p (Fin 2) (ba p b d)) K0)=
      K sgn (bivF p J) q ((p:BFr p)*zc p 0+b) ((p:BFr p)*zc p 1+d)) :
    bivF p (Kstep p sgn J A K0)=K sgn (bivF p J) (p*q) (zc p 0) (zc p 1):= by
  rw [Dty16.split sgn _ _ _ (Fact.out:p.Prime).pos hq ho]
  rw [Kstep,map_add,map_sum,map_sum]
  congr 1
  · apply sum_congr rfl
    intro b hb
    have hb':= mem_range.mp hb
    unfold bivF
    rw [mmap_smul,map_mul,frac_prime,signL_map,map_mul,map_mul]
    change _ • (bivF p ((axPL p A 0 b)ᵀ) *
      bivF p (mmap (affineLoc p (Fin 2) (ba p b (p-1-b))) K0) *
      bivF p (axPL p A 1 (p-1-b))) = _
    have ht : bivF p ((axPL p A 0 b)ᵀ)=(bivF p (axPL p A 0 b))ᵀ:= rfl
    rw [ht,axPL_eq p A q b hq hb' hA,axPL_eq p A q (p-1-b) hq (by omega) hA,hsub]
    simp [bivF]
  · apply sum_congr rfl
    intro b hb
    obtain ⟨hb0,hb'⟩:= mem_Ico.mp hb
    unfold bivF
    rw [mmap_smul,map_mul,map_mul,frac_prime,signL_map,map_pow,dBi_val p b hb0 hb',map_mul,map_mul]
    change _ • (bivF p ((axPL p A 0 b)ᵀ) * bivF p J *
      bivF p (axPL p A 1 (p-b))) = _
    have ht : bivF p ((axPL p A 0 b)ᵀ)=(bivF p (axPL p A 0 b))ᵀ:= rfl
    rw [ht,axPL_eq p A q b hq hb' hA,axPL_eq p A q (p-b) hq (by omega) hA]
    rw [div_eq_mul_inv,inv_pow]
    rfl
lemma map_mask {F G : Type*} [Field F] [Field G] [CharZero F] [CharZero G]
    (f : F→+* G) (sgn : Bool) (b : ℕ) :
    f (mask sgn b)=mask sgn b:= by cases sgn <;> simp [mask]
lemma mmap_transpose {R S : Type*} [CommRing R] [CommRing S] (f : R→+* S) (A : Mat R) :
    mmap f Aᵀ=(mmap f A)ᵀ:= rfl
lemma map_K {F G : Type*} [Field F] [Field G] [CharZero F] [CharZero G]
    (f : F→+* G) (sgn : Bool) (J : Mat F) (q : ℕ) (z w : F) :
    mmap f (K sgn J q z w)=K sgn (mmap f J) q (f z) (f w):= by
  simp only [K,term,head,map_sum,mmap_smul,map_mul,mmap_transpose,map_trans,map_div₀,
    map_pow,map_add,map_natCast,map_mask]
theorem Kstep_of (sgn : Bool) (J : Mat (BLoc p)) (A : Mat (ULoc p)) (K0 : Mat (BLoc p))
    (q : ℕ) (hq : 0<q) (ho : Odd q)
    (hA : Dty14.liftF p A=RF p q)
    (hJ : ∀ a, mmap (affineFrac p (Fin 2) a) (bivF p J)=bivF p J)
    (hK : bivF p K0=K sgn (bivF p J) q (zc p 0) (zc p 1)) :
    bivF p (Kstep p sgn J A K0)=K sgn (bivF p J) (p*q) (zc p 0) (zc p 1):= by
  apply Kstep_correct p sgn J A K0 q hq ho hA
  intro b d
  have ht : (intoFrac p (Fin 2)).comp (affineLoc p (Fin 2) (ba p b d)) =
      (affineFrac p (Fin 2) (ba p b d)).comp (intoFrac p (Fin 2)):=
    RingHom.ext (affine_frac_compat p (Fin 2) _)
  rw [bivF,←mmap_comp,ht,mmap_comp]
  change mmap (affineFrac p (Fin 2) (ba p b d)) (bivF p K0)=_
  rw [hK,map_K,hJ,zc_aff,zc_aff]
  simp [bivF]
end
end Dty11
end

-- KernelAxisFactors
section
namespace Dty94
open Matrix Finset MvPolynomial Dty1 Dty2 Dty5
  Dty3 Dty10 Dty0 Dty22
  Dty14 Dty20 Dty25 Dty52
  Dty8 Dty11 Dty106
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def Col {R : Type*} [CommRing R] (x : R) (A : Mat R) : Prop:= ∀ i, x ∣ A i 1
def Row {R : Type*} [CommRing R] (x : R) (A : Mat R) : Prop:= ∀ j, x ∣ A 1 j
lemma col_zero {R : Type*} [CommRing R] (x : R) : Col x (0:Mat R):= fun _=>dvd_zero x
lemma row_zero {R : Type*} [CommRing R] (x : R) : Row x (0:Mat R):= fun _=>dvd_zero x
lemma col_mul {R : Type*} [CommRing R] (x : R) (A B : Mat R) (hB : Col x B) :
    Col x (A*B):= by
  intro i
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact dvd_add ((hB 0).mul_left _) ((hB 1).mul_left _)
lemma row_mul {R : Type*} [CommRing R] (x : R) (A B : Mat R) (hA : Row x A) :
    Row x (A*B):= by
  intro j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact dvd_add ((hA 0).mul_right _) ((hA 1).mul_right _)
lemma factor_trans {R : Type*} [CommRing R] (x : R) (A : Mat R) (hA : Col x A) :
    Row x Aᵀ:= hA
lemma col_smul {R : Type*} [CommRing R] (x c : R) (A : Mat R) (h : Col x A) :
    Col x (c • A):= fun i=>(h i).mul_left c
lemma row_smul {R : Type*} [CommRing R] (x c : R) (A : Mat R) (h : Row x A) :
    Row x (c • A):= fun i=>(h i).mul_left c
lemma col_add {R : Type*} [CommRing R] (x : R) (A B : Mat R) (hA : Col x A) (hB : Col x B) :
    Col x (A+B):= fun i=>dvd_add (hA i) (hB i)
lemma row_add {R : Type*} [CommRing R] (x : R) (A B : Mat R) (hA : Row x A) (hB : Row x B) :
    Row x (A+B):= fun i=>dvd_add (hA i) (hB i)
lemma col_sum {R ι : Type*} [CommRing R] (x : R) (s : Finset ι) (A : ι→Mat R)
    (hA : ∀ i∈s, Col x (A i)) : Col x (∑ i∈s,A i):= by
  intro j
  rw [Matrix.sum_apply]
  exact dvd_sum (fun i hi=>hA i hi j)
lemma row_sum {R ι : Type*} [CommRing R] (x : R) (s : Finset ι) (A : ι→Mat R)
    (hA : ∀ i∈s, Row x (A i)) : Row x (∑ i∈s,A i):= by
  intro j
  rw [Matrix.sum_apply]
  exact dvd_sum (fun i hi=>hA i hi j)
lemma PL0 (A : Mat (ULoc p)) : PL p A 0=1:= by simp [PL,prefDen]
lemma PL_factor (A : Mat (ULoc p)) (b : ℕ) (hb : 0<b)
    (hA : Col (locX p Unit ()^2) A) :
    Col (locX p Unit ()^2) (PL p A b):= by
  obtain ⟨n,rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  rw [PL,roll_head]
  apply col_smul
  apply col_mul
  intro i
  have h:= map_dvd (affineLoc p Unit (fun _=>(0:ℤ_[p]))) (hA i)
  simp only [map_pow] at h
  have he : affineLoc p Unit (fun _=>(0:ℤ_[p])) (locX p Unit ())=
      prime p Unit*locX p Unit ():= by
    simp [affineLoc,affineAssign,prime,locX]
  rw [he,mul_pow] at h
  exact (dvd_mul_left _ _).trans h
lemma axPL0 (A : Mat (ULoc p)) (i : Fin 2) : axPL p A i 0=1:= by
  simp [axPL,PL0]
lemma axPL_factor (A : Mat (ULoc p)) (i : Fin 2) (b : ℕ) (hb : 0<b)
    (hA : Col (locX p Unit ()^2) A) :
    Col (locX p (Fin 2) i^2) (axPL p A i b):= by
  intro j
  change (locX p (Fin 2) i)^2 ∣ axis p i (PL p A b j 1)
  have h:= map_dvd (axis p i) (PL_factor p A b hb hA j)
  simpa [locX,axis,axPL] using h
lemma affine_factor0 (A : Mat (BLoc p)) (b d : ℕ) (hb : b=0)
    (hA : Row (locX p (Fin 2) 0^2) A) :
    Row (locX p (Fin 2) 0^2) (mmap (affineLoc p (Fin 2) (ba p b d)) A):= by
  subst b
  intro j
  have h:= map_dvd (affineLoc p (Fin 2) (ba p 0 d)) (hA j)
  simp only [map_pow] at h
  have he : affineLoc p (Fin 2) (ba p 0 d) (locX p (Fin 2) 0)=
      prime p (Fin 2)*locX p (Fin 2) 0:= by simp [affineLoc,affineAssign,ba,prime,locX,←map_mul]
  rw [he,mul_pow] at h
  exact (dvd_mul_left _ _).trans h
lemma affine_factor1 (A : Mat (BLoc p)) (b d : ℕ) (hd : d=0)
    (hA : Col (locX p (Fin 2) 1^2) A) :
    Col (locX p (Fin 2) 1^2) (mmap (affineLoc p (Fin 2) (ba p b d)) A):= by
  subst d
  intro j
  have h:= map_dvd (affineLoc p (Fin 2) (ba p b 0)) (hA j)
  simp only [map_pow] at h
  have he : affineLoc p (Fin 2) (ba p b 0) (locX p (Fin 2) 1)=
      prime p (Fin 2)*locX p (Fin 2) 1:= by simp [affineLoc,affineAssign,ba,prime,locX,←map_mul]
  rw [he,mul_pow] at h
  exact (dvd_mul_left _ _).trans h
theorem Kstep_axes (sgn : Bool) (J K : Mat (BLoc p)) (A : Mat (ULoc p))
    (hA : Col (locX p Unit ()^2) A)
    (hK0 : Row (locX p (Fin 2) 0^2) K) (hK1 : Col (locX p (Fin 2) 1^2) K) :
    Row (locX p (Fin 2) 0^2) (Kstep p sgn J A K) ∧
      Col (locX p (Fin 2) 1^2) (Kstep p sgn J A K):= by
  constructor
  · unfold Kstep
    apply row_add
    · apply row_sum
      intro b hb
      apply row_smul
      by_cases h : b=0
      · subst b
        rw [axPL0,transpose_one,one_mul]
        exact row_mul _ _ _ (affine_factor0 p K _ _ rfl hK0)
      · exact row_mul _ _ _ (row_mul _ _ _ (factor_trans _ _ (axPL_factor p A 0 b (by omega) hA)))
    · apply row_sum
      intro b hb
      exact row_smul _ _ _ (row_mul _ _ _ (row_mul _ _ _
        (factor_trans _ _ (axPL_factor p A 0 b (mem_Ico.mp hb).1 hA))))
  · unfold Kstep
    apply col_add
    · apply col_sum
      intro b hb
      apply col_smul
      by_cases hd : p-1-b=0
      · rw [show p-1-b=0 from hd,axPL0,mul_one]
        exact col_mul _ _ _ (affine_factor1 p K _ _ rfl hK1)
      · exact col_mul _ _ _ (axPL_factor p A 1 _ (by omega) hA)
    · apply col_sum
      intro b hb
      exact col_smul _ _ _ (col_mul _ _ _ (axPL_factor p A 1 _ (Nat.sub_pos_of_lt (mem_Ico.mp hb).2) hA))
end
end Dty94
end

-- GoodMatrices
section
namespace Dty53
open Matrix Finset Dty1 Dty2 Dty18
  Dty45 Dty0 Dty3 Dty20
  Dty8 Dty25
noncomputable section
variable (p : ℕ) (σ : Type*) [Fact p.Prime]
def MF (A : Mat (Loc p σ)) : Prop:= ∀ i j, Good p σ (A i j)
theorem mf_pure (A : Mat (Loc p σ)) : MF p σ (mmap (scale p σ) A):=
  fun i j=>pure p σ (A i j)
theorem mf_zero : MF p σ (0 : Mat (Loc p σ)):= fun _ _=> zero_good p σ
theorem mf_add {A B : Mat (Loc p σ)} (ha : MF p σ A) (hb : MF p σ B) : MF p σ (A+B):=
  fun i j=> add_good p σ (ha i j) (hb i j)
theorem mf_mul {A B : Mat (Loc p σ)} (ha : MF p σ A) (hb : MF p σ B) :
    MF p σ (A*B):= by
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact add_good p σ (mul_good p σ (ha i 0) (hb 0 j)) (mul_good p σ (ha i 1) (hb 1 j))
theorem mf_smul (c : Loc p σ) {A : Mat (Loc p σ)} (hc : Good p σ c) (hA : MF p σ A) :
    MF p σ (c • A):= fun i j=> mul_good p σ hc (hA i j)
theorem mf_transpose {A : Mat (Loc p σ)} (hA : MF p σ A) :
    MF p σ Aᵀ:= fun i j=>hA j i
theorem mf_sum {ι : Type*} (s : Finset ι) (f : ι→Mat (Loc p σ))
    (h : ∀ i∈s, MF p σ (f i)) : MF p σ (∑ i∈s,f i):= by
  classical
  induction s using Finset.induction_on with
  | empty=> simpa using mf_zero p σ
  | @insert i s hi ih=>
    rw [sum_insert hi]
    exact mf_add p σ (h i (mem_insert_self _ _)) (ih (fun j hj=>h j (mem_insert_of_mem hj)))
theorem mf_affine (a : σ→ℤ_[p]) (A : Mat (Loc p σ)) :
    MF p σ (mmap (affineLoc p σ a) A):= by
  rw [affineLoc_factor,mmap_comp]
  exact mf_pure p σ _
theorem mf_PL (A : Mat (Loc p Unit)) (b : ℕ) : MF p Unit (PL p A b):= by
  unfold PL
  apply mf_smul p Unit _ (prefDen_good p b)
  have h : roll (fun i=>mmap (affineLoc p Unit (fun _=>(i:ℤ_[p]))) A) b =
      mmap (scale p Unit) (roll (fun i=>mmap (translateLoc p Unit (fun _=>(i:ℤ_[p]))) A) b):= by
    rw [mmap_roll]
    apply roll_congr
    intro i hi
    rw [←mmap_comp,←affineLoc_factor]
  rw [h]
  exact mf_pure p Unit _
theorem mf_axis (i : Fin 2) {A : Mat (Loc p Unit)} (hA : MF p Unit A) :
    MF p (Fin 2) (mmap (axis p i) A):= fun a b=> axis_good p i (hA a b)
theorem triple_defect (k : ℕ) (A B C A' B' C' D E G : Mat (Loc p σ))
    (hA : A-A'=prime p σ^k • D) (hB : B-B'=prime p σ^k • E) (hC : C-C'=prime p σ^k • G)
    (ha' : MF p σ A') (hb : MF p σ B) (hb' : MF p σ B') (hc : MF p σ C)
    (hd : MF p σ D) (he : MF p σ E) (hg : MF p σ G) :
    ∃ V, A*B*C-A'*B'*C'=prime p σ^k • V ∧ MF p σ V:= by
  refine ⟨D*B*C+A'*E*C+A'*B'*G,?_,?_⟩
  · have ht : A*B*C-A'*B'*C' = (A-A')*B*C+A'*(B-B')*C+A'*B'*(C-C'):= by
      simp only [sub_mul,mul_sub]
      abel
    rw [ht,hA,hB,hC,smul_add,smul_add]
    simp only [Matrix.smul_mul,Matrix.mul_smul]
  · exact mf_add p σ (mf_add p σ (mf_mul p σ (mf_mul p σ hd hb) hc)
      (mf_mul p σ (mf_mul p σ ha' he) hc))
      (mf_mul p σ (mf_mul p σ ha' hb') hg)
end
end Dty53
end

-- BivKernelDefect
section
namespace Dty88
open Matrix Finset Dty1 Dty2 Dty18
  Dty45 Dty0 Dty3 Dty20
  Dty8 Dty25 Dty11 Dty53
noncomputable section
variable (p : ℕ) [Fact p.Prime]
lemma good_sign (s : Bool) (b : ℕ) : Good p (Fin 2) (signL p s b):= by
  cases s
  · simpa [signL] using pure p (Fin 2) 1
  · simpa [signL] using pure p (Fin 2) ((-1:BLoc p)^b)
lemma good_dBi2 (b : ℕ) : Good p (Fin 2) ((dBi p b)^2):= by
  have h : Good p (Fin 2) (dBi p b):= axis_good p 0 (dinv_good p (b-1))
  rw [pow_two]
  exact mul_good p (Fin 2) h h
lemma ax_defect (A B : Mat (Loc p Unit)) (b k : ℕ) (i : Fin 2)
    (h : ∃ D : Mat (Loc p Unit), A-B=prime p Unit ^ k • D) :
    ∃ D, axPL p A i b-axPL p B i b=prime p (Fin 2)^k • D ∧ MF p (Fin 2) D:= by
  obtain ⟨D,hD,hgd⟩:= prefix_defect p A B b k h
  refine ⟨mmap (axis p i) D,?_,mf_axis p i hgd⟩
  rw [axPL,axPL,←map_sub,hD,mmap_smul,map_pow]
  simp only [axis,subst_prime]
lemma aff_defect (A B D : Mat (BLoc p)) (a : Fin 2→ℤ_[p]) (k : ℕ)
    (h : A-B=prime p (Fin 2)^k • D) :
    mmap (affineLoc p (Fin 2) a) A-mmap (affineLoc p (Fin 2) a) B =
      prime p (Fin 2)^k • mmap (affineLoc p (Fin 2) a) D:= by
  rw [←map_sub,h,mmap_smul,affineLoc_factor,RingHom.comp_apply,translate_p,scale_p]
theorem sum_defect {ι : Type*} (s : Finset ι) (f g : ι→Mat (BLoc p)) (k : ℕ)
    (h : ∀ i∈s, ∃ D : Mat (BLoc p), f i-g i=prime p (Fin 2)^k • D ∧ MF p (Fin 2) D) :
    ∃ D, (∑ i∈s,f i)-(∑ i∈s,g i)=prime p (Fin 2)^k • D ∧ MF p (Fin 2) D:= by
  classical
  induction s using Finset.induction_on with
  | empty=> exact ⟨0,by simp,mf_zero p _⟩
  | @insert i s hi ih=>
    obtain ⟨D,hD,hg⟩:= h i (mem_insert_self _ _)
    obtain ⟨D',hD',hg'⟩:= ih (fun j hj=>h j (mem_insert_of_mem hj))
    refine ⟨D+D',?_,mf_add p _ hg hg'⟩
    rw [sum_insert hi,sum_insert hi,smul_add,←hD,←hD']
    abel
lemma powered_defect (k : ℕ) (a : BLoc p) (A B D : Mat (BLoc p))
    (hg : Good p (Fin 2) a) (hD : MF p (Fin 2) D)
    (h : A-B=prime p (Fin 2)^k • D) :
    ∃ E, (prime p (Fin 2)^2*a) • A-(prime p (Fin 2)^2*a) • B =
      prime p (Fin 2)^(k+2) • E ∧ MF p (Fin 2) E:= by
  refine ⟨a • D,?_,mf_smul p _ a hg hD⟩
  have he:= congrArg ((prime p (Fin 2)^2*a) • ·) h
  rw [smul_sub] at he
  rw [he,pow_add]
  simp only [smul_smul]
  congr 1
  ring
theorem block_defect (sgn : Bool) (J F C D : Mat (BLoc p)) (A B : Mat (Loc p Unit))
    (k : ℕ) (hJ : MF p (Fin 2) J)
    (hA : ∃ T : Mat (Loc p Unit), A-B=prime p Unit^k • T)
    (hK : F-C=prime p (Fin 2)^k • D) :
    ∃ E, Kstep p sgn J A F-Kstep p sgn J B C=prime p (Fin 2)^(k+2) • E ∧ MF p (Fin 2) E:= by
  have hPL (U : Mat (Loc p Unit)) (i : Fin 2) (b : ℕ) : MF p (Fin 2) (axPL p U i b):=
    mf_axis p i (mf_PL p U b)
  have hLeft (b : ℕ) : ∃ T, (axPL p A 0 b)ᵀ-(axPL p B 0 b)ᵀ=
      prime p (Fin 2)^k • T ∧ MF p (Fin 2) T:= by
    obtain ⟨T,hT,hg⟩:= ax_defect p A B b k 0 hA
    exact ⟨Tᵀ,by simpa [transpose_sub,transpose_smul] using congrArg Matrix.transpose hT,
      mf_transpose p _ hg⟩
  have hin (b : ℕ) :
      ∃ T, (prime p (Fin 2)^2*signL p sgn b) •
        ((axPL p A 0 b)ᵀ*mmap (affineLoc p (Fin 2) (ba p b (p-1-b))) F*axPL p A 1 (p-1-b)) -
      (prime p (Fin 2)^2*signL p sgn b) •
        ((axPL p B 0 b)ᵀ*mmap (affineLoc p (Fin 2) (ba p b (p-1-b))) C*axPL p B 1 (p-1-b)) =
        prime p (Fin 2)^(k+2) • T ∧ MF p (Fin 2) T:= by
    let t:= (affineLoc p (Fin 2) (ba p b (p-1-b)))
    obtain ⟨L,hL,hgL⟩:= hLeft b
    obtain ⟨R,hR,hgR⟩:= ax_defect p A B (p-1-b) k 1 hA
    obtain ⟨T,hT,hgT⟩:= triple_defect p (Fin 2) k (axPL p A 0 b)ᵀ (mmap t F)
      (axPL p A 1 (p-1-b)) (axPL p B 0 b)ᵀ (mmap t C) (axPL p B 1 (p-1-b))
      L (mmap t D) R hL (aff_defect p F C D _ k hK) hR
      (mf_transpose p _ (hPL B 0 b)) (mf_affine p _ _ F) (mf_affine p _ _ C)
      (hPL A 1 _) hgL (mf_affine p _ _ D) hgR
    exact powered_defect p k _ _ _ T (good_sign p sgn b) hgT hT
  have hbo (b : ℕ) :
      ∃ T, (prime p (Fin 2)^2*signL p sgn b*(dBi p b)^2) •
          ((axPL p A 0 b)ᵀ*J*axPL p A 1 (p-b)) -
        (prime p (Fin 2)^2*signL p sgn b*(dBi p b)^2) •
          ((axPL p B 0 b)ᵀ*J*axPL p B 1 (p-b)) =
        prime p (Fin 2)^(k+2) • T ∧ MF p (Fin 2) T:= by
    obtain ⟨L,hL,hgL⟩:= hLeft b
    obtain ⟨R,hR,hgR⟩:= ax_defect p A B (p-b) k 1 hA
    obtain ⟨T,hT,hgT⟩:= triple_defect p (Fin 2) k (axPL p A 0 b)ᵀ J
      (axPL p A 1 (p-b)) (axPL p B 0 b)ᵀ J (axPL p B 1 (p-b)) L 0 R hL (by simp) hR
      (mf_transpose p _ (hPL B 0 b)) hJ hJ (hPL A 1 _) hgL (mf_zero p _) hgR
    simpa only [mul_assoc] using powered_defect p k _ _ _ T
      (mul_good p (Fin 2) (good_sign p sgn b) (good_dBi2 p b)) hgT hT
  obtain ⟨U,hU,hgU⟩:= sum_defect p (range p) _ _ (k+2) (fun b _=>hin b)
  obtain ⟨V,hV,hgV⟩:= sum_defect p (Ico 1 p) _ _ (k+2) (fun b _=>hbo b)
  refine ⟨U+V,?_,mf_add p _ hgU hgV⟩
  rw [smul_add,←hU,←hV,Kstep,Kstep]
  abel
end
end Dty88
end

-- GoodResidue
section
namespace Dty31
open Matrix MvPolynomial Dty24 Dty1 Dty2
  Dty45 Dty18 Dty52 Dty0
  Dty53 Dty8
noncomputable section
variable (p : ℕ) (σ : Type*) [Fact p.Prime]
theorem value_red (k : ℕ) (a : σ→ℤ_[p]) (x : Loc p σ) :
    MvPolynomial.eval (fun i=>PadicInt.toZModPow k (a i)) (red p σ k x) =
      PadicInt.toZModPow k (value p σ a x):= by
  let F:= (MvPolynomial.eval (fun i=>PadicInt.toZModPow k (a i))).comp (red p σ k)
  let G:= (PadicInt.toZModPow k).comp (value p σ a)
  suffices he : F=G by exact RingHom.congr_fun he x
  apply IsLocalization.ringHom_ext (Den p σ)
  apply RingHom.ext
  intro P
  change MvPolynomial.eval (fun i=>PadicInt.toZModPow k (a i)) (red p σ k (inc p σ P)) =
    PadicInt.toZModPow k (value p σ a (inc p σ P))
  rw [red_inc,value_inc,tr]
  have h : (MvPolynomial.eval (fun i=>PadicInt.toZModPow k (a i))).comp
        (MvPolynomial.map (PadicInt.toZModPow k)) =
      (PadicInt.toZModPow k).comp (MvPolynomial.eval a):= by
    ext i c <;> simp
  exact RingHom.congr_fun h P
theorem good_constant (x : Loc p σ) (h : Good p σ x) :
    red p σ 1 x=C (coeff 0 (red p σ 1 x)):= by
  ext m
  by_cases hm : m=0
  · subst m
    simp
  · have he:= leading_good p σ 0 (y:=x) h (by simp) m (weight_pos σ hm)
    rw [he,MvPolynomial.coeff_C_of_ne_zero hm]
theorem value_reads_good (x : Loc p σ) (h : Good p σ x) (a : σ→ℤ_[p]) :
    red p σ 1 x=C (PadicInt.toZModPow 1 (value p σ a x)):= by
  have he:= value_red p σ 1 a x
  rw [good_constant p σ x h,MvPolynomial.eval_C] at he
  rw [good_constant p σ x h,he]
theorem gain_good (x : Loc p σ) (h : Good p σ x) (a : σ→ℤ_[p])
    (hz : PadicInt.toZModPow 1 (value p σ a x)=0) :
    ∃ E, x=prime p σ*E:= by
  have he:= value_reads_good p σ x h a
  rw [hz,map_zero] at he
  obtain ⟨q,hq⟩:= (red_eq_zero_iff p σ 1 x).mp he
  exact ⟨q,by simpa only [pow_one] using hq⟩
theorem cube_finish (k : ℕ) (X D : Mat (BLoc p)) (hX : X=prime p (Fin 2)^k • D)
    (hD : MF p (Fin 2) D) (a : Fin 2→ℤ_[p])
    (hz : ∀ i j, PadicInt.toZModPow 1 (value p (Fin 2) a (D i j))=0)
    (hr : ∀ j, ∃ u, X 1 j=locX p (Fin 2) 0^2*u)
    (hc : ∀ i, ∃ u, X i 1=locX p (Fin 2) 1^2*u) :
    ∃ W : Mat (BLoc p), X=prime p (Fin 2)^(k+1) • W ∧
      (∀ i j m, 1<weight m→ coeff m (red p (Fin 2) 1 (W i j))=0) ∧
      (∀ j, red p (Fin 2) 1 (W 1 j)=0) ∧
      (∀ i, red p (Fin 2) 1 (W i 1)=0):= by
  have hh (i j : Fin 2):= gain_good p (Fin 2) (D i j) (hD i j) a (hz i j)
  choose w hw using hh
  let W : Mat (BLoc p):= Matrix.of w
  have hW : D=prime p (Fin 2) • W:= by ext i j; exact hw i j
  have hrD (j : Fin 2) : ∃ u, D 1 j=locX p (Fin 2) 0^2*u:= by
    obtain ⟨u,hu⟩:= hr j
    exact peel_keep_factor p _ k 2 0 (X 1 j) (D 1 j) u
      (congrArg (fun T : Mat (BLoc p)=>T 1 j) hX) hu
  have hcD (i : Fin 2) : ∃ u, D i 1=locX p (Fin 2) 1^2*u:= by
    obtain ⟨u,hu⟩:= hc i
    exact peel_keep_factor p _ k 2 1 (X i 1) (D i 1) u
      (congrArg (fun T : Mat (BLoc p)=>T i 1) hX) hu
  refine ⟨W,by rw [hX,hW,smul_smul,pow_succ],?_,axis_offdiag p D W hD hW hrD hcD⟩
  intro i j m hm
  exact quotient_affine p (D i j) (W i j) (hD i j) (hw i j) m hm
end
end Dty31
end

-- KernelFirstGain
section
namespace Dty107
open Matrix Finset Dty1 Dty2 Dty18
  Dty45 Dty0 Dty3 Dty20
  Dty8 Dty25 Dty11 Dty53
  Dty88 Dty31
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def core (sgn : Bool) (J : Mat (BLoc p)) (A : Mat (Loc p Unit)) (K0 : Mat (BLoc p)) :
    Mat (BLoc p):=
  (∑ b∈range p, signL p sgn b •
    ((axPL p A 0 b)ᵀ * mmap (affineLoc p (Fin 2) (ba p b (p-1-b))) K0 *
      axPL p A 1 (p-1-b)))+
  ∑ b∈Ico 1 p, (signL p sgn b * (dBi p b)^2) •
    ((axPL p A 0 b)ᵀ * J * axPL p A 1 (p-b))
theorem core_lift (sgn : Bool) (J : Mat (BLoc p)) (A : Mat (Loc p Unit)) (K0 : Mat (BLoc p)) :
    Kstep p sgn J A K0=prime p (Fin 2)^2 • core p sgn J A K0:= by
  rw [Kstep,core,smul_add,Finset.smul_sum,Finset.smul_sum]
  simp only [smul_smul,mul_assoc]
theorem core_good (sgn : Bool) (J : Mat (BLoc p)) (A : Mat (Loc p Unit)) (K0 : Mat (BLoc p))
    (hJ : MF p (Fin 2) J) : MF p (Fin 2) (core p sgn J A K0):= by
  have hPL (i : Fin 2) (b : ℕ) : MF p (Fin 2) (axPL p A i b):=
    mf_axis p i (mf_PL p A b)
  unfold core
  apply mf_add p _
  · apply mf_sum p _
    intro b hb
    exact mf_smul p _ _ (good_sign p sgn b) (mf_mul p _
      (mf_mul p _ (mf_transpose p _ (hPL 0 b)) (mf_affine p _ _ K0)) (hPL 1 (p-1-b)))
  · apply mf_sum p _
    intro b hb
    exact mf_smul p _ _ (mul_good p _ (good_sign p sgn b) (good_dBi2 p b))
      (mf_mul p _ (mf_mul p _ (mf_transpose p _ (hPL 0 b)) hJ) (hPL 1 (p-b)))
lemma first_pos (sgn : Bool) (J : Mat (BLoc p)) (A : Mat (Loc p Unit)) (K0 : Mat (BLoc p))
    (hJ : MF p (Fin 2) J) :
    ∃ T, Kstep p sgn J A K0=prime p (Fin 2)^2 • T ∧ MF p (Fin 2) T:=
  ⟨core p sgn J A K0,core_lift p sgn J A K0,core_good p sgn J A K0 hJ⟩
end
end Dty107
end

-- RealKernel
section
namespace Dty17
open Matrix Dty1 Dty2 Dty5
  Dty3 Dty0 Dty10 Dty14
  Dty50 Dty20 Dty52
  Dty8 Dty11 Dty94
  Dty53 Dty106 Dty45 Dty18 Dty107
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def chooseTransfer (hp7 : 7 ≤ p) (s : ℕ) : Mat (ULoc p):=
  Classical.choose (real_transfer_lifts p hp7 s)
theorem chooseTransfer_eq (hp7 : 7 ≤ p) (s : ℕ) :
    liftF p (chooseTransfer p hp7 s)=RF p (p^s):=
  Classical.choose_spec (real_transfer_lifts p hp7 s)
theorem real_increment (hp7 : 7 ≤ p) (s : ℕ) :
    ∃ D, chooseTransfer p hp7 (s+1)-chooseTransfer p hp7 s=prime p Unit^(3*(s+1)) • D:= by
  obtain ⟨F,C,D,hF,hC,hD⟩:= real_transfer p hp7 s
  refine ⟨D,?_⟩
  have he : chooseTransfer p hp7 (s+1)=F:=
    liftF_inj p ((chooseTransfer_eq p hp7 _).trans hF.symm)
  have hf : chooseTransfer p hp7 s=C:=
    liftF_inj p ((chooseTransfer_eq p hp7 _).trans hC.symm)
  rwa [he,hf]
def Je : Mat (BLoc p):= !![1,2;2,4]
def Jf : Mat (BLoc p):= !![4,-2;-2,1]
lemma J_const (k : Bool) (a : Fin 2→ℤ_[p]) :
    mmap (affineFrac p (Fin 2) a) (bivF p (if k then Jf p else Je p)) =
      bivF p (if k then Jf p else Je p):= by
  ext i j
  have h2 : (affineFrac p (Fin 2) a) (2:BFr p)=2:= map_ofNat _ 2
  have h4 : (affineFrac p (Fin 2) a) (4:BFr p)=4:= map_ofNat _ 4
  have hh2 : (intoFrac p (Fin 2)) (2:BLoc p)=2:= map_ofNat _ 2
  have hh4 : (intoFrac p (Fin 2)) (4:BLoc p)=4:= map_ofNat _ 4
  cases k <;> fin_cases i <;> fin_cases j <;> simp [Je,Jf,bivF,mmap,h2,h4,hh2,hh4]
theorem J_good (k : Bool) : MF p (Fin 2) (if k then Jf p else Je p):= by
  intro i j
  have good_n (n : ℕ) : Good p (Fin 2) (n:BLoc p):= by
    simpa only [map_natCast] using pure p (Fin 2) (n:BLoc p)
  have good_neg2 : Good p (Fin 2) (-2:BLoc p):= by
    have h2 : scale p (Fin 2) (2:BLoc p)=2:= map_ofNat _ 2
    simpa only [map_neg,h2] using (pure p (Fin 2) (-(2:BLoc p)))
  cases k <;> fin_cases i <;> fin_cases j <;> simp [Je,Jf] <;> first
    | simpa only [Nat.cast_one] using good_n 1
    | exact good_n 2
    | exact good_n 4
    | exact good_neg2
def realK (hp7 : 7 ≤ p) (sgn k : Bool) : ℕ→Mat (BLoc p)
  | 0=> 0
  | s+1=> Kstep p sgn (if k then Jf p else Je p) (chooseTransfer p hp7 s) (realK hp7 sgn k s)
theorem realK_axis (hp7 : 7 ≤ p) (sgn k : Bool) (s : ℕ) :
    Row (locX p (Fin 2) 0^2) (realK p hp7 sgn k s) ∧
      Col (locX p (Fin 2) 1^2) (realK p hp7 sgn k s):= by
  induction s with
  | zero=> exact ⟨row_zero _,col_zero _⟩
  | succ s ih=>
    change Row _ (Kstep p sgn _ _ _) ∧ Col _ (Kstep p sgn _ _ _)
    exact Kstep_axes p sgn _ _ _ (fun i=>reg_col_factor p (p^s)
      (pow_pos (Fact.out:p.Prime).pos _) _ (chooseTransfer_eq p hp7 s) i) ih.1 ih.2
theorem realK_p2 (hp7 : 7 ≤ p) (sgn k : Bool) (s : ℕ) :
    ∃ T, realK p hp7 sgn k s=prime p (Fin 2)^2 • T ∧ MF p (Fin 2) T:= by
  cases s with
  | zero=> exact ⟨0,by simp [realK],mf_zero p _⟩
  | succ s=> exact first_pos p sgn _ _ _ (J_good p k)
end
end Dty17
end

-- ValueDigits
section
namespace Dty46
open Matrix MvPolynomial Dty1 Dty2 Dty18
  Dty3 Dty20 Dty8 Dty0
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem value_subst {σ τ : Type*} (g : σ→Poly p τ) (a : τ→ℤ_[p]) :
    (value p τ a).comp (subst p σ τ g) = value p σ (fun i=>MvPolynomial.eval a (g i)):= by
  apply IsLocalization.ringHom_ext (Den p σ)
  apply RingHom.ext
  intro P
  change value p τ a (subst p σ τ g (inc p σ P)) =
    value p σ (fun i=>MvPolynomial.eval a (g i)) (inc p σ P)
  rw [subst_inc,value_inc,value_inc]
  have h : (MvPolynomial.eval a).comp (substPoly p σ τ g) =
      MvPolynomial.eval (fun i=>MvPolynomial.eval a (g i)):= by
    ext i c <;> simp
  exact RingHom.congr_fun h P
theorem value_affine {σ : Type*} (d a : σ→ℤ_[p]) :
    (value p σ a).comp (affineLoc p σ d) = value p σ (fun i=>d i+(p:ℤ_[p])*a i):= by
  rw [affineLoc,value_subst]
  simp only [affineAssign,map_add,eval_C,map_mul,eval_X,piv]
theorem value_zero_affine {σ : Type*} (d : σ→ℤ_[p]) :
    (value p σ (fun _=>0)).comp (affineLoc p σ d) = value p σ d:= by
  simpa using value_affine p d (fun _=>0)
theorem value_axis (a : Fin 2→ℤ_[p]) (i : Fin 2) :
    (value p (Fin 2) a).comp (axis p i) = value p Unit (fun _=>a i):= by
  rw [axis,value_subst]
  simp
theorem mv_zero_affine {σ : Type*} (d : σ→ℤ_[p]) (A : Mat (Loc p σ)) :
    mmap (value p σ (fun _=>0)) (mmap (affineLoc p σ d) A)=mmap (value p σ d) A:= by
  rw [←mmap_comp,value_zero_affine]
end
end Dty46
end

-- NumericReg
section
namespace Dty9
open Matrix Finset MvPolynomial Dty1 Dty2 Dty5
  Dty0 Dty22 Dty3 Dty10 Dty83
  Dty46 Dty14 Dty11
  Dty6 Dty7 Dty20 Dty25 Dty19
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def ip : ℤ_[p]→+* ℚ_[p]:= algebraMap _ _
theorem ip_inj : Function.Injective (ip p):= IsFractionRing.injective _ _
def evQ (a : ℤ_[p]) : ULoc p→+* ℚ_[p]:= (ip p).comp (atVal p a)
theorem pow_den_ne (r i : ℕ) (hi : 0 < i) (hri : i < p^r) (a : ℤ_[p]) :
    ((p^r:ℕ):ℚ_[p])*ip p a+(i:ℚ_[p])≠0:= by
  intro h
  have hh : ((p:ℤ_[p])^r)*a+(i:ℤ_[p])=0:= by
    apply ip_inj p
    simp only [map_add,map_mul,map_pow,map_natCast,map_zero]
    simpa only [Nat.cast_pow] using h
  have hz : D p r (i:ℤ_[p]):= by
    refine ⟨-a,?_⟩
    linear_combination hh
  have he:= (d_iff_red p r _).mp hz
  rw [map_natCast,ZMod.natCast_eq_zero_iff] at he
  exact (Nat.not_dvd_of_pos_of_lt hi hri) he
theorem digit_den_ne (i : ℕ) (hi : i+1<p) (a : ℤ_[p]) :
    (p:ℚ_[p])*ip p a+(i:ℚ_[p])+1≠0:= by
  simpa only [pow_one,Nat.cast_add,Nat.cast_one,add_assoc] using pow_den_ne p 1 (i+1) (Nat.succ_pos i)
    (by simpa only [pow_one] using hi) a
theorem evaluate_any (q : ℕ) (a : ℤ_[p]) (hq : 0 < q)
    (hn : ∀ i ∈ range (q-1), (q:ℚ_[p])*(a:ℚ_[p])+i+1≠0) (c : ℤ_[p]) (L : Mat (ULoc p))
    (hL : mmap (intoFrac p Unit) L=algebraMap ℤ_[p] (Fr p) c • RF p q) :
    mmap ((algebraMap (ℤ_[p]) ℚ_[p]).comp (atVal p (a:ℤ_[p]))) L =
      (algebraMap ℤ_[p] ℚ_[p] c) • reg q (a:ℚ_[p]):= by
  have hmat : (algebraMap (Poly p Unit) (Fr p) (denPoly p q)) • (mmap (intoFrac p Unit) L) =
    mmap (algebraMap (Poly p Unit) (Fr p)) ((MvPolynomial.C c : Poly p Unit) • numPoly p q):= by
    have hd : (q:Fr p)^2 * ∏ i∈range (q-1),((q:Fr p)*Z p+i+1)^2 ≠ 0:= by
      simpa only [denPoly_map] using poly_nonzero_at_nat p q hq 0
    have hc : algebraMap (Poly p Unit) (Fr p) (MvPolynomial.C c) =
      algebraMap ℤ_[p] (Fr p) c:= (IsScalarTower.algebraMap_apply ℤ_[p] (Poly p Unit) (Fr p) c).symm
    rw [hL,RF,reg,denPoly_map,mmap_smul,hc,numPoly_map,smul_comm _ (algebraMap ℤ_[p] (Fr p) c),
      smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hd, mul_one]
  have hvals (i j : Fin 2):=
    value_clear p Unit (fun _=>(a:ℤ_[p])) (L i j) (((MvPolynomial.C c : Poly p Unit) • numPoly p q) i j) (denPoly p q) (by
      have h:= congrArg (fun X : Mat (Fr p)=> X i j) hmat
      simpa [mmap,smul_eq_mul,mul_comm] using h)
  have hMv : (MvPolynomial.eval (fun _ : Unit=>(a:ℤ_[p])) (denPoly p q)) •
      mmap (atVal p a) L =
      c • mmap (MvPolynomial.eval (fun _ : Unit=>(a:ℤ_[p]))) (numPoly p q):= by
    ext i j
    simpa [mmap,smul_eq_mul,mul_comm,atVal] using hvals i j
  have he:= congrArg (mmap (algebraMap (ℤ_[p]) ℚ_[p])) hMv
  rw [mmap_smul,←mmap_comp,denPoly_value,mmap_smul,numPoly_value,mmap_roll] at he
  simp only [map_mul,map_pow,map_prod,map_add,map_natCast,map_one,mmap_nMat] at he
  rw [reg]
  let b : ℚ_[p]:= (q:ℚ_[p])^2*∏ i∈range (q-1),((q:ℚ_[p])*(a:ℚ_[p])+i+1)^2
  have hne : b≠0:= by
    dsimp [b]
    apply mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
    apply prod_ne_zero_iff.mpr
    intro i hi
    apply pow_ne_zero
    exact hn i hi
  have he' : b • mmap ((algebraMap (ℤ_[p]) ℚ_[p]).comp (atVal p a)) L =
      (algebraMap ℤ_[p] ℚ_[p] c) • roll (fun i=>num ((q:ℚ_[p])*(a:ℚ_[p])+i)) q:= he
  change mmap ((algebraMap (ℤ_[p]) ℚ_[p]).comp (atVal p a)) L =
    (algebraMap ℤ_[p] ℚ_[p] c) • (b⁻¹ • _)
  rw [smul_comm (algebraMap ℤ_[p] ℚ_[p] c) (b⁻¹),←he',smul_smul,inv_mul_cancel₀ hne,one_smul]
theorem eval_power (r : ℕ) (a : ℤ_[p]) (A : Mat (ULoc p))
    (hA : liftF p A=RF p (p^r)) :
    mmap (evQ p a) A=reg (p^r) (ip p a):= by
  have hq : 0 < p^r:= pow_pos (Fact.out:p.Prime).pos _
  have hh (i : ℕ) (hi : i∈range (p^r-1)) :
      ((p^r:ℕ):ℚ_[p])*ip p a+i+1≠0:= by
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using
      pow_den_ne p r (i+1) (Nat.succ_pos i) (by have:= mem_range.mp hi; omega) a
  have he:= evaluate_any p (p^r) a hq hh 1 A (by simpa [liftF] using hA)
  simpa [evQ,ip] using he
lemma evQ_affine (a : ℤ_[p]) (i : ℕ) :
    (evQ p a).comp (affineLoc p Unit (fun _=>(i:ℤ_[p]))) =
      evQ p ((p:ℤ_[p])*a+i):= by
  rw [evQ,evQ,RingHom.comp_assoc,atVal,atVal,value_affine]
  simp only [add_comm]
lemma evQ_dinv (z : ℤ_[p]) (i : ℕ) (hi : i+1<p) :
    evQ p z (dinv p i)=((p:ℚ_[p])*ip p z+i+1)⁻¹:= by
  have he:= congrArg (evQ p z) (denominator_mul_inverse p Unit (dig p i hi))
  have hd : evQ p z (inc p Unit (dig p i hi:Poly p Unit)) =
      (p:ℚ_[p])*ip p z+i+1:= by
    simp [evQ,ip,atVal,dig,affineDen,piv,add_comm,add_left_comm,add_assoc]
  rw [map_mul,map_one,hd] at he
  simpa only [dinv,dif_pos hi] using eq_inv_of_mul_eq_one_right he
lemma eval_prefix (r b : ℕ) (hb : b<p) (z : ℤ_[p]) (A : Mat (ULoc p))
    (hA : liftF p A=RF p (p^r)) :
    mmap (evQ p z) (PL p A b)=
      Dty0.trans (p^r*b) (((p*p^r:ℕ):ℚ_[p])*ip p z):= by
  have hq : 0 < p^r:= pow_pos (Fact.out:p.Prime).pos _
  rw [PL,mmap_smul,mmap_roll,prefDen,map_prod,←roll_smul]
  rw [show (((p*p^r:ℕ):ℚ_[p])*ip p z)=((p^r:ℕ):ℚ_[p])*((p:ℚ_[p])*ip p z) by push_cast; ring,
    trans_blocksAt]
  apply roll_congr
  intro i hi
  have hi' : i+1<p:= by omega
  rw [map_pow,evQ_dinv p z i hi',←mmap_comp,evQ_affine,eval_power p r _ A hA]
  rw [reg_norm _ hq _ (by simpa [ip] using digit_den_ne p i hi' z),Dty0.norm]
  simp only [map_mul,map_natCast,map_add,smul_smul]
  rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (digit_den_ne p i hi' z)),one_smul]
end
end Dty9
end

-- FourthMoment
section
namespace Dty12
open Finset Dty9 Dty6 Dty7
  Dty42 Dty41
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def SP (k : ℕ) (a : ℚ_[p]) : Prop:= ∃ x : ℤ_[p], a=(p:ℚ_[p])^k*ip p x
lemma sp_sum {α : Type*} (s : Finset α) (f : α→ℚ_[p]) (k : ℕ)
    (h : ∀ x∈s,SP p k (f x)) : SP p k (∑ x∈s,f x):= by
  classical
  induction s using Finset.induction_on with
  | empty=> exact ⟨0,by simp⟩
  | @insert x s hx ih=>
    obtain ⟨a,ha⟩:= h x (mem_insert_self _ _)
    obtain ⟨b,hb⟩:= ih (fun y hy=>h y (mem_insert_of_mem hy))
    refine ⟨a+b,?_⟩
    rw [sum_insert hx,ha,hb,map_add,mul_add]
lemma sp_mono (k m : ℕ) (hk : k ≤ m) (x : ℚ_[p]) (h : SP p m x) : SP p k x:= by
  obtain ⟨a,ha⟩:= h
  refine ⟨(p:ℤ_[p])^(m-k)*a,?_⟩
  rw [ha,map_mul,map_pow,map_natCast,←mul_assoc,←pow_add,Nat.add_sub_of_le hk]
lemma field_unit (u : ℤ_[p]) (hu : ¬ (p:ℤ_[p])∣u) : IsUnit u:= by
  by_contra hn
  exact hu ((PadicInt.norm_lt_one_iff_dvd u).mp (PadicInt.not_isUnit_iff.mp hn))
theorem unit_add (k b : ℕ) (hk : 1 ≤ k) (hb : ¬p∣b) (z : ℤ_[p]) :
    IsUnit ((p:ℤ_[p])^k*z+b):= by
  apply field_unit p
  intro h
  have h1 : D p 1 ((p:ℤ_[p])^k*z+(b:ℤ_[p])):= by simpa only [D,pow_one] using h
  have h2 : D p 1 ((p:ℤ_[p])^k*z):= d_mono p hk ((dvd_refl _).mul_right _)
  have hx:= (d_iff_zmod p _).mp (by simpa only [add_sub_cancel_left] using dvd_sub h1 h2)
  rw [map_natCast,ZMod.natCast_eq_zero_iff] at hx
  exact hb hx
lemma inv_unit (a : ℤ_[p]) (ha : IsUnit a) : ∃ u : ℤ_[p], (ip p a)⁻¹=ip p u:= by
  obtain ⟨u,hu⟩:= ha
  refine ⟨(↑u⁻¹:ℤ_[p]),?_⟩
  have he:= congrArg (ip p) (Units.mul_inv u)
  rw [hu,map_mul,map_one] at he
  exact (eq_inv_of_mul_eq_one_right he).symm
def wt (r : ℕ) (z : ℤ_[p]) (i : ℕ) : ℚ_[p]:=
  (((p^r:ℕ):ℚ_[p])/(((p^r:ℕ):ℚ_[p])*ip p z+i))^4
def H (r : ℕ) (z : ℤ_[p]) : ℚ_[p]:= ∑ i∈Ico 1 (p^r),wt p r z i
theorem power_weight (r i s b : ℕ) (z : ℤ_[p]) (hs : s < r) (hb : ¬p∣b)
    (h : i=p^s*b) : SP p (4*(r-s)) (wt p r z i):= by
  have hu:= unit_add p (r-s) b (by omega) hb z
  obtain ⟨v,hv⟩:= inv_unit p _ hu
  refine ⟨v^4,?_⟩
  rw [wt,h,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,map_pow]
  have he : (p:ℚ_[p])^r=(p:ℚ_[p])^s*(p:ℚ_[p])^(r-s):= by
    rw [←pow_add,Nat.add_sub_of_le hs.le]
  rw [he]
  have h₂ : (p:ℚ_[p])^s*(p:ℚ_[p])^(r-s)*ip p z+(p:ℚ_[p])^s*(b:ℚ_[p])=
    (p:ℚ_[p])^s*((p:ℚ_[p])^(r-s)*ip p z+(b:ℚ_[p])):= by ring
  rw [h₂,mul_div_mul_left _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero)),
    div_eq_mul_inv,mul_pow,←pow_mul,Nat.mul_comm (r-s) 4]
  congr 1
  rw [←hv,map_add,map_mul,map_pow,map_natCast,map_natCast]
theorem H_integral (r : ℕ) (z : ℤ_[p]) : SP p 4 (H p r z):= by
  unfold H
  apply sp_sum
  intro i hi
  obtain ⟨hi0,hir⟩:= mem_Ico.mp hi
  obtain ⟨s,b,hb,he⟩:= fact_nonzero p i hi0
  have hs : s < r:= by
    by_contra! h'
    have hD : p^r∣i:= (pow_dvd_pow p h').trans ⟨b,he⟩
    exact (Nat.not_dvd_of_pos_of_lt hi0 hir) hD
  exact sp_mono p 4 (4*(r-s)) (by omega) _ (power_weight p r i s b z hs hb he)
lemma wt_match (r j : ℕ) (z : ℤ_[p]) : wt p (r+1) z (p*j)=wt p r z j:= by
  rw [wt,wt,pow_succ' p r,Nat.cast_mul,Nat.cast_mul]
  have h : ((p:ℚ_[p])*((p^r:ℕ):ℚ_[p]))*ip p z+(p:ℚ_[p])*(j:ℚ_[p])=
    (p:ℚ_[p])*(((p^r:ℕ):ℚ_[p])*ip p z+j):= by ring
  rw [h,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero)]
theorem H_diff (r : ℕ) (z : ℤ_[p]) : SP p (4*(r+1)) (H p (r+1) z-H p r z):= by
  let f : ℕ→ℚ_[p]:= fun i=>if i=0 then 0 else wt p (r+1) z i
  have hf : H p (r+1) z=∑ i∈Ico 1 (p^r*p),f i:= by
    unfold H
    rw [pow_succ]
    apply sum_congr rfl
    intro i hi
    simp [f,if_neg (by have:= mem_Ico.mp hi; omega : i≠0)]
  rw [hf,sum_interior_digits (p^r) p (pow_pos (Fact.out:p.Prime).pos _)
    (Fact.out:p.Prime).pos f (by simp [f])]
  have hh : (∑ b∈Ico 1 (p^r),f (p*b))=H p r z:= by
    unfold H
    apply sum_congr rfl
    intro b hb
    unfold f
    rw [if_neg (Nat.mul_ne_zero (Fact.out:p.Prime).ne_zero (by have:= mem_Ico.mp hb; omega)),
      wt_match]
  rw [hh,add_sub_cancel_right]
  apply sp_sum
  intro b hb
  apply sp_sum
  intro j hj
  have hj0:= (mem_Ico.mp hj).1
  have hjp:= (mem_Ico.mp hj).2
  have he : ¬p∣p*b+j:= (shift_nondiv p (dvd_mul_right _ _)).mpr
    (Nat.not_dvd_of_pos_of_lt hj0 hjp)
  unfold f
  rw [if_neg (by omega : p*b+j≠0)]
  have hh0 : p*b+j=p^0*(p*b+j):= by simp
  simpa only [Nat.sub_zero] using power_weight p (r+1) (p*b+j) 0 (p*b+j) z (by omega) he hh0
end
end Dty12
end

-- NumericKernel
section
namespace Dty38
open Matrix Finset Dty1 Dty2 Dty5
  Dty0 Dty3 Dty10 Dty14
  Dty25 Dty46 Dty8 Dty11
  Dty20 Dty9 Dty17 Dty16
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def pair (z w : ℤ_[p]) : Fin 2→ℤ_[p]:= ![z,w]
def evB (z w : ℤ_[p]) : BLoc p→+* ℚ_[p]:= (ip p).comp (value p (Fin 2) (pair p z w))
def evBmat (z w : ℤ_[p]) : Mat (BLoc p)→+* Mat ℚ_[p]:= mmap (evB p z w)
lemma evB_axis (z w : ℤ_[p]) (i : Fin 2) :
    (evB p z w).comp (axis p i)=evQ p (pair p z w i):= by
  rw [evB,evQ,RingHom.comp_assoc,value_axis]
  rfl
lemma evB_affine (z w : ℤ_[p]) (b d : ℕ) :
    (evB p z w).comp (affineLoc p (Fin 2) (ba p b d)) =
      evB p ((p:ℤ_[p])*z+b) ((p:ℤ_[p])*w+d):= by
  rw [evB,evB,RingHom.comp_assoc,value_affine]
  have he : (fun i=>ba p b d i+(p:ℤ_[p])*pair p z w i)=pair p ((p:ℤ_[p])*z+b) ((p:ℤ_[p])*w+d):= by
    funext i
    fin_cases i <;> simp [pair,ba,add_comm]
  rw [he]
lemma evBpre (z w : ℤ_[p]) (r b : ℕ) (hb : b<p) (i : Fin 2) (A : Mat (ULoc p))
    (hA : liftF p A=RF p (p^r)) :
    evBmat p z w (axPL p A i b)=pre p (p^r) b (ip p (pair p z w i)):= by
  rw [evBmat,axPL,←mmap_comp,evB_axis,eval_prefix p r b hb _ A hA]
  rfl
lemma evB_dBi (z w : ℤ_[p]) (b : ℕ) (hb0 : 0<b) (hb : b<p) :
    evB p z w (dBi p b)=((p:ℚ_[p])*ip p z+b)⁻¹:= by
  unfold dBi
  have h:= RingHom.congr_fun (evB_axis p z w 0) (dinv p (b-1))
  change evB p z w ((axis p 0) (dinv p (b-1)))=evQ p z (dinv p (b-1)) at h
  rw [h,evQ_dinv p z (b-1) (by omega)]
  have hcast : (((b-1:ℕ):ℚ_[p]))+1=b:= by
    have he:= congrArg (fun i:ℕ=>(i:ℚ_[p])) (Nat.sub_add_cancel (by omega : 1≤b))
    simpa only [Nat.cast_add,Nat.cast_one] using he
  rw [add_assoc,hcast]
lemma evB_prime (z w : ℤ_[p]) (k : ℕ) : evB p z w (prime p (Fin 2)^k)=(p:ℚ_[p])^k:= by
  simp [evB,ip]
lemma evBsign (s : Bool) (z w : ℤ_[p]) (b : ℕ) : evB p z w (signL p s b)=mask s b:= by
  cases s <;> simp [signL,mask]
lemma evB_matProj (k : Bool) (z w : ℤ_[p]) :
    evBmat p z w (if k then Jf p else Je p)= (if k then !![4,-2;-2,1] else !![1,2;2,4]):= by
  ext i j
  have h2 : evB p z w (2:BLoc p)=2:= map_ofNat _ 2
  have h4 : evB p z w (4:BLoc p)=4:= map_ofNat _ 4
  cases k <;> fin_cases i <;> fin_cases j <;> simp [evBmat,mmap,Jf,Je,h2,h4]
theorem eval_Kstep (sgn k : Bool) (r : ℕ) (ho : Odd p) (A : Mat (ULoc p)) (K0 : Mat (BLoc p))
    (hA : liftF p A=RF p (p^r)) (JQ : Mat ℚ_[p])
    (hK : ∀ z w : ℤ_[p], evBmat p z w K0=K sgn JQ (p^r) (ip p z) (ip p w))
    (hJ : ∀ z w : ℤ_[p], (evBmat p z w) (if k then Jf p else Je p)=JQ)
    (z w : ℤ_[p]) :
    evBmat p z w (Kstep p sgn (if k then Jf p else Je p) A K0)=
      K sgn JQ (p*p^r) (ip p z) (ip p w):= by
  rw [Dty16.split _ _ _ _ (Fact.out:p.Prime).pos (pow_pos (Fact.out:p.Prime).pos _) ho.pow]
  rw [Kstep,map_add,map_sum,map_sum]
  congr 1
  · apply sum_congr rfl
    intro b hb
    have hbp:= mem_range.mp hb
    rw [evBmat,mmap_smul,map_mul,evB_prime,evBsign,map_mul,map_mul,mmap_transpose]
    change _ • ((evBmat p z w (axPL p A 0 b))ᵀ *
      evBmat p z w (mmap (affineLoc p (Fin 2) (ba p b (p-1-b))) K0) *
      evBmat p z w (axPL p A 1 (p-1-b))) = _
    rw [evBpre p z w r b hbp 0 A hA,evBpre p z w r (p-1-b) (by omega) 1 A hA]
    have hh : evBmat p z w (mmap (affineLoc p (Fin 2) (ba p b (p-1-b))) K0)=
        K sgn JQ (p^r) (ip p ((p:ℤ_[p])*z+b)) (ip p ((p:ℤ_[p])*w+(p-1-b:ℕ))):= by
      unfold evBmat
      rw [←mmap_comp,evB_affine]
      exact hK _ _
    rw [hh]
    simp [pair,map_mul,map_add,map_natCast]
  · apply sum_congr rfl
    intro b hb
    obtain ⟨hb0,hbp⟩:= mem_Ico.mp hb
    rw [evBmat,mmap_smul,map_mul,map_mul,evB_prime,evBsign,map_pow,evB_dBi p z w b hb0 hbp,
      map_mul,map_mul,mmap_transpose]
    change _ • ((evBmat p z w (axPL p A 0 b))ᵀ * evBmat p z w (if k then Jf p else Je p) *
      evBmat p z w (axPL p A 1 (p-b))) = _
    rw [evBpre p z w r b hbp 0 A hA,evBpre p z w r (p-b) (by omega) 1 A hA,hJ,
      div_eq_mul_inv,inv_pow]
    rfl
theorem eval_realK (hp7 : 7≤p) (sgn k : Bool) (r : ℕ) (z w : ℤ_[p]) :
    evBmat p z w (realK p hp7 sgn k r)=
      K sgn (if k then !![4,-2;-2,1] else !![1,2;2,4]) (p^r) (ip p z) (ip p w):= by
  have ho : Odd p:= (Fact.out:p.Prime).odd_of_ne_two (by omega)
  induction r generalizing z w with
  | zero=> simp [realK,K]
  | succ r ih=>
    rw [realK]
    have hh:= eval_Kstep p sgn k r ho (chooseTransfer p hp7 r) (realK p hp7 sgn k r)
      (chooseTransfer_eq p hp7 r) _ ih (evB_matProj p k) z w
    simpa only [pow_succ'] using hh
end
end Dty38
end

-- VertexJet
section
namespace Dty26
open Dty0
variable {R : Type*} [CommRing R]
structure Jet (R : Type*) where
  a : Mat R
  b : Mat R
  c : Mat R
def horner (t : R) (x : Jet R) : Mat R:= x.a + t • x.b + t^2 • x.c
def mulJet (t : R) (x y : Jet R) : Jet R:=
  ⟨x.a*y.a, x.a*y.b+x.b*y.a,
    x.a*y.c+x.b*y.b+x.c*y.a + t • (x.b*y.c+x.c*y.b) + t^2 • (x.c*y.c)⟩
theorem horner_mul (t : R) (x y : Jet R) :
    horner t (mulJet t x y) = horner t x * horner t y:= by
  unfold horner mulJet
  simp only [Matrix.add_mul,Matrix.mul_add,smul_add,smul_mul_assoc,mul_smul_comm,smul_smul,
    pow_two,mul_assoc]
  abel
def delta (x y : Jet R) : Jet R:= ⟨x.a-y.a,x.b-y.b,x.c-y.c⟩
def sJet (r : R) (x : Jet R) : Jet R:= ⟨r • x.a,r • x.b,r • x.c⟩
def aJet (x y : Jet R) : Jet R:= ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩
theorem horner_scale (t r : R) (x : Jet R) : horner t (sJet r x)=r • horner t x:= by
  simp only [horner,sJet,smul_smul,smul_add,mul_comm t r,mul_comm (t^2) r]
def rollJet (t : R) (f : ℕ→Jet R) : ℕ→ Jet R
  | 0=> ⟨1,0,0⟩
  | n+1=> mulJet t (f n) (rollJet t f n)
theorem horner_roll (t : R) (f : ℕ→Jet R) (n : ℕ) :
    horner t (rollJet t f n) = roll (fun i=> horner t (f i)) n:= by
  induction n with
  | zero=> simp [rollJet,horner]
  | succ n ih=> rw [rollJet,horner_mul,ih,roll_succ]
theorem rollJet_defect (t r : R) (f g : ℕ→Jet R) (n : ℕ)
    (h : ∀ i<n, ∃ E : Jet R, delta (f i) (g i) = sJet r E) :
    ∃ E : Jet R, delta (rollJet t f n) (rollJet t g n)=sJet r E:= by
  induction n with
  | zero=>
    exact ⟨⟨0,0,0⟩,by simp [rollJet,delta,sJet]⟩
  | succ n ih=>
    obtain ⟨P,hP⟩:= ih (fun i hi=> h i (by omega))
    obtain ⟨Q,hQ⟩:= h n (by omega)
    refine ⟨aJet (mulJet t Q (rollJet t f n)) (mulJet t (g n) P),?_⟩
    have hPa:= congrArg Jet.a hP
    have hPb:= congrArg Jet.b hP
    have hPc:= congrArg Jet.c hP
    have hQa:= congrArg Jet.a hQ
    have hQb:= congrArg Jet.b hQ
    have hQc:= congrArg Jet.c hQ
    simp only [delta,sJet] at hPa hPb hPc hQa hQb hQc
    have H (a b c d e k : Mat R) (he : a-b=r • e) (hk : c-d=r • k) :
        a*c-b*d = r • (e*c + b*k):= by
      rw [smul_add,←smul_mul_assoc,←mul_smul_comm,←he,←hk,Matrix.sub_mul,Matrix.mul_sub]
      abel
    simp only [rollJet,delta,sJet,aJet,mulJet,Jet.mk.injEq]
    constructor
    · exact H _ _ _ _ _ _ hQa hPa
    constructor
    · simp only [smul_add]
      rw [show (f n).a*(rollJet t f n).b+(f n).b*(rollJet t f n).a-
          ((g n).a*(rollJet t g n).b+(g n).b*(rollJet t g n).a) =
          ((f n).a*(rollJet t f n).b-(g n).a*(rollJet t g n).b)+
          ((f n).b*(rollJet t f n).a-(g n).b*(rollJet t g n).a) by abel,
          H _ _ _ _ _ _ hQa hPb,H _ _ _ _ _ _ hQb hPa]
      simp only [smul_add]
      abel
    · have h1:= H _ _ _ _ _ _ hQa hPc
      have h2:= H _ _ _ _ _ _ hQb hPb
      have h3:= H _ _ _ _ _ _ hQc hPa
      have h4:= H _ _ _ _ _ _ hQb hPc
      have h5:= H _ _ _ _ _ _ hQc hPb
      have h6:= H _ _ _ _ _ _ hQc hPc
      simp only [smul_add] at *
      have h7:= congrArg (fun X : Mat R=> t • X) h4
      have h8:= congrArg (fun X : Mat R=> t • X) h5
      have h9:= congrArg (fun X : Mat R=> t^2 • X) h6
      simp only [smul_add,smul_sub,smul_smul] at h7 h8 h9 ⊢
      rw [mul_comm t r] at h7 h8
      simp only [mul_comm t r,mul_comm (t^2) r] at h7 h8 h9
      linear_combination (norm:= abel) h1+h2+h3+h7+h8+h9
end Dty26
end

-- JetAlgebra
section
namespace Dty56
open Finset Matrix Dty26 Dty0 Dty3
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
def jone : Jet R:= ⟨1,0,0⟩
def jconst (M : Mat R) : Jet R:= ⟨M,0,0⟩
theorem mul_jone (t : R) (x : Jet R) : mulJet t x jone=x:= by
  cases x
  simp [mulJet,jone]
theorem jone_mul (t : R) (x : Jet R) : mulJet t jone x=x:= by
  cases x
  simp [mulJet,jone]
theorem jet_assoc (t : R) (x y z : Jet R) :
    mulJet t (mulJet t x y) z=mulJet t x (mulJet t y z):= by
  cases x; cases y; cases z
  simp only [mulJet,Jet.mk.injEq]
  refine ⟨by simp only [Matrix.mul_assoc],?_,?_⟩
  · simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]
    abel
  · simp only [Matrix.add_mul,Matrix.mul_add,smul_add,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,Matrix.mul_assoc,mul_assoc,pow_succ,pow_zero,one_mul]
    abel
theorem jet_scale_left (t c : R) (x y : Jet R) :
    mulJet t (sJet c x) y=sJet c (mulJet t x y):= by
  simp only [mulJet,sJet,Matrix.smul_mul,smul_add,smul_smul]
  simp only [mul_comm t c,mul_comm (t^2) c]
theorem jet_scale_right (t c : R) (x y : Jet R) :
    mulJet t x (sJet c y)=sJet c (mulJet t x y):= by
  simp only [mulJet,sJet,Matrix.mul_smul,smul_add,smul_smul]
  simp only [mul_comm t c,mul_comm (t^2) c]
def reparam (c : R) (x : Jet R) : Jet R:= ⟨x.a,c • x.b,c^2 • x.c⟩
theorem reparam_mul (c t : R) (x y : Jet R) :
    mulJet t (reparam c x) (reparam c y)=reparam c (mulJet (c*t) x y):= by
  simp only [mulJet,reparam,Jet.mk.injEq,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,smul_add]
  have h2 : c*c=c^2:= by ring
  have h3 : t*(c*(c^2))=c^2*(c*t):= by ring
  have h3' : t*(c^2*c)=c^2*(c*t):= by ring
  have h4 : t^2*(c^2*c^2)=c^2*(c*t)^2:= by ring
  simp only [h2,h3,h3',h4,true_and]
theorem rollJet_reparam (c t : R) (f : ℕ→Jet R) (n : ℕ) :
    rollJet t (fun i=>reparam c (f i)) n=reparam c (rollJet (c*t) f n):= by
  induction n with
  | zero=> simp [rollJet,reparam]
  | succ n ih=> rw [rollJet,ih,reparam_mul,rollJet]
def jmap (f : R→+* S) (x : Jet R) : Jet S:=
  ⟨mmap f x.a,mmap f x.b,mmap f x.c⟩
theorem jmap_mul (f : R→+* S) (t : R) (x y : Jet R) :
    jmap f (mulJet t x y)=mulJet (f t) (jmap f x) (jmap f y):= by
  simp only [jmap,mulJet,map_add,map_mul,mmap_smul,map_pow]
theorem jmap_roll (f : R→+* S) (t : R) (a : ℕ→Jet R) (n : ℕ) :
    jmap f (rollJet t a n)=rollJet (f t) (fun i=>jmap f (a i)) n:= by
  induction n with
  | zero=> simp [jmap,rollJet]
  | succ n ih=> rw [rollJet,jmap_mul,ih,rollJet]
theorem rollJet_congr (t : R) {f g : ℕ→Jet R} (n : ℕ) (h : ∀ i<n, f i=g i) :
    rollJet t f n=rollJet t g n:= by
  induction n with
  | zero=> rfl
  | succ n ih=>
    rw [rollJet,rollJet,h n (Nat.lt_succ_self n),ih (fun i hi=>h i (by omega))]
theorem rollJet_scale (t : R) (a : ℕ→R) (b : ℕ→Jet R) (n : ℕ) :
    rollJet t (fun i=>sJet (a i) (b i)) n =
      sJet (∏ i∈range n,a i) (rollJet t b n):= by
  induction n with
  | zero=> simp [rollJet,sJet]
  | succ n ih=>
    rw [rollJet,rollJet,ih,jet_scale_left,jet_scale_right,prod_range_succ]
    simp only [sJet,smul_smul,mul_comm (a n)]
theorem rollJet_a (t : R) (f : ℕ→Jet R) (n : ℕ) :
    (rollJet t f n).a=roll (fun i=>(f i).a) n:= by
  induction n with
  | zero=> rfl
  | succ n ih=> simp only [rollJet,roll_succ,mulJet,ih]
theorem rollJet_b (t : R) (f : ℕ→Jet R) (n : ℕ) :
    (rollJet t f n).b=
      ∑ i∈range n,roll (fun j=>(f (i+1+j)).a) (n-1-i)*(f i).b*roll (fun j=>(f j).a) i:= by
  induction n with
  | zero=> simp [rollJet]
  | succ n ih=>
    rw [rollJet,mulJet,sum_range_succ]
    simp only [rollJet_a]
    rw [ih,Matrix.mul_sum]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have hs : n+1-1-i=(n-1-i)+1:= by have:= mem_range.mp hi; omega
      rw [hs,roll_succ,show i+1+(n-1-i)=n by have:= mem_range.mp hi; omega]
      simp only [Matrix.mul_assoc]
    · simp
end
end Dty56
end

-- PadicJets
section
namespace Dty23
open Matrix Finset Dty26 Dty56 Dty3 Dty0
  Dty9 Dty1 Dty2
  Dty6 Dty7
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def MP (k : ℕ) (A : Mat ℚ_[p]) : Prop:=
  ∃ L : Mat ℤ_[p], A=(p:ℚ_[p])^k • mmap (ip p) L
def JP (k : ℕ) (J : Jet ℚ_[p]) : Prop:=
  ∃ L : Jet ℤ_[p], J=sJet ((p:ℚ_[p])^k) (jmap (ip p) L)
def JI (J : Jet ℚ_[p]) : Prop:= ∃ L : Jet ℤ_[p], J=jmap (ip p) L
theorem mmap_ip_inj : Function.Injective (mmap (ip p)):= by
  intro A B h
  ext i j
  exact ip_inj p (congrArg (fun T : Mat ℚ_[p]=> T i j) h)
theorem jmap_ip_inj : Function.Injective (jmap (ip p)):= by
  intro A B h
  cases A with
  | mk a b c=>
    cases B with
    | mk a' b' c'=>
      simp only [jmap,Jet.mk.injEq] at h ⊢
      exact ⟨mmap_ip_inj p h.1,mmap_ip_inj p h.2.1,mmap_ip_inj p h.2.2⟩
lemma jmap_delta (A B : Jet ℤ_[p]) :
    jmap (ip p) (delta A B)=delta (jmap (ip p) A) (jmap (ip p) B):= by
  simp only [jmap,delta,map_sub]
lemma jmap_scale (c : ℤ_[p]) (A : Jet ℤ_[p]) :
    jmap (ip p) (sJet c A)=sJet (ip p c) (jmap (ip p) A):= by
  simp only [jmap,sJet,mmap_smul]
lemma jmp (t : ℤ_[p]) (A B : Jet ℚ_[p]) (ha : JI p A) (hb : JI p B) :
    JI p (mulJet (ip p t) A B):= by
  obtain ⟨a,rfl⟩:= ha
  obtain ⟨b,rfl⟩:= hb
  exact ⟨mulJet t a b,jmap_mul _ _ _ _ |>.symm⟩
theorem addMP (k : ℕ) (A B : Mat ℚ_[p]) (hA : MP p k A) (hB : MP p k B) :
    MP p k (A+B):= by
  obtain ⟨a,rfl⟩:= hA
  obtain ⟨b,rfl⟩:= hB
  exact ⟨a+b,by rw [map_add,smul_add]⟩
theorem subMP (k : ℕ) (A B : Mat ℚ_[p]) (hA : MP p k A) (hB : MP p k B) :
    MP p k (A-B):= by
  obtain ⟨a,rfl⟩:= hA
  obtain ⟨b,rfl⟩:= hB
  exact ⟨a-b,by rw [map_sub,smul_sub]⟩
theorem weakenMP (k m : ℕ) (A : Mat ℚ_[p]) (hk : k ≤ m) (h : MP p m A) : MP p k A:= by
  obtain ⟨B,rfl⟩:= h
  refine ⟨(p:ℤ_[p])^(m-k) • B,?_⟩
  rw [mmap_smul,map_pow,map_natCast,smul_smul,←pow_add,Nat.add_sub_of_le hk]
theorem rollJP (t : ℤ_[p]) (f g : ℕ→Jet ℚ_[p]) (n k : ℕ)
    (hf : ∀ i, JI p (f i)) (hg : ∀ i, JI p (g i))
    (hd : ∀ i<n, JP p k (delta (f i) (g i))) :
    JP p k (delta (rollJet (ip p t) f n) (rollJet (ip p t) g n)):= by
  choose fs hfs using hf
  choose gs hgs using hg
  have H (i : ℕ) (hi : i<n) : ∃ L : Jet ℤ_[p],
      delta (fs i) (gs i)=sJet ((p:ℤ_[p])^k) L:= by
    obtain ⟨L,hL⟩:= hd i hi
    refine ⟨L,jmap_ip_inj p ?_⟩
    rw [jmap_delta,jmap_scale,map_pow,map_natCast,←hfs,←hgs]
    exact hL
  obtain ⟨T,hT⟩:= rollJet_defect t ((p:ℤ_[p])^k) fs gs n H
  refine ⟨T,?_⟩
  have hh:= congrArg (jmap (ip p)) hT
  rw [jmap_delta,jmap_roll,jmap_roll,jmap_scale,map_pow,map_natCast] at hh
  simpa only [←hfs,←hgs] using hh
theorem scale_remainder (k : ℕ) (A B : Jet ℚ_[p]) (h : JP p k (delta A B))
    (u v : ℤ_[p]) (hu : u*v=1) :
    MP p (k+6)
      ((sJet (((p:ℚ_[p])^2*ip p u)⁻¹) (reparam ((p:ℚ_[p])^4) A)).c -
       (sJet (((p:ℚ_[p])^2*ip p u)⁻¹) (reparam ((p:ℚ_[p])^4) B)).c):= by
  obtain ⟨L,hL⟩:= h
  have hv:= congrArg (ip p) hu
  rw [map_mul,map_one] at hv
  have hv':= eq_inv_of_mul_eq_one_right hv
  have hc:= congrArg Jet.c hL
  change A.c-B.c=(p:ℚ_[p])^k • mmap (ip p) L.c at hc
  refine ⟨v • L.c,?_⟩
  simp only [sJet,reparam,smul_smul,←smul_sub,hc,mmap_smul]
  simp only [smul_smul,_root_.mul_inv_rev,←hv',←pow_mul,pow_add]
  congr 1
  have hh : (p:ℚ_[p])≠0:= Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
  field_simp [hh]
  <;> ring
end
end Dty23
end

-- BlockBilinear
section
namespace Dty76
open Finset Matrix Dty0 Dty3 Dty36
  Dty9 Dty38 Dty17 Dty16 Dty8
  Dty12 Dty23
  Dty15 Dty44 Dty33 Dty6
noncomputable section
def bil {R : Type*} [CommRing R] (u v : Fin 2→R) (M : Mat R) : R:=
  u 0*(M 0 0*v 0+M 0 1*v 1)+u 1*(M 1 0*v 0+M 1 1*v 1)
lemma bil_dot {R : Type*} [CommRing R] (u v : Fin 2→R) (M : Mat R) :
    bil u v M=u ⬝ᵥ (M *ᵥ v):= by
  simp only [bil,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
lemma bil_add {R : Type*} [CommRing R] (u v : Fin 2→R) (M N : Mat R) :
    bil u v (M+N)=bil u v M+bil u v N:= by
  unfold bil; simp only [Matrix.add_apply]; ring
lemma bil_sum {R : Type*} [CommRing R] {α : Type*} (u v : Fin 2→R) (s : Finset α) (M : α→Mat R) :
    bil u v (∑ i∈s,M i)=∑ i∈s,bil u v (M i):= by
  classical
  induction s using Finset.induction_on with
  | empty=> simp [bil]
  | insert i s hi ih=> rw [sum_insert hi,bil_add,ih,sum_insert hi]
lemma bil_tensor {R : Type*} [CommRing R] (u v : Fin 2→R) (J A B : Mat R) :
    bil u v (Aᵀ*J*B)=bil (A *ᵥ u) (B *ᵥ v) J:= by
  rw [bil_dot,bil_dot,Matrix.mul_assoc,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose,←Matrix.mulVec_mulVec]
lemma bil_smul {R : Type*} [CommRing R] (u v : Fin 2→R) (M : Mat R) (a : R) :
    bil u v (a • M)=a*bil u v M:= by unfold bil; simp only [Matrix.smul_apply,smul_eq_mul]; ring
lemma bil_change {R : Type*} [CommRing R] (u U v V : Fin 2→R) (M N : Mat R) :
    bil u v M-bil U V N=bil u v (M-N)+bil (u-U) v N+bil U (v-V) N:= by
  unfold bil
  simp only [Matrix.sub_apply,Pi.sub_apply]
  ring
variable (p : ℕ) [Fact p.Prime]
def VMP (k : ℕ) (v : Fin 2→ℚ_[p]) : Prop:=
  ∃ u : Fin 2→ℤ_[p], ∀ i, v i=(p:ℚ_[p])^k*ip p (u i)
def BQ (i : ℕ) : ℚ_[p]:= ip p (BP p i)
def sv (n : ℕ) : Fin 2→ℚ_[p]:= state (BQ p) n
lemma state_int (n : ℕ) : VMP p 0 (sv p n):= by
  refine ⟨![BP p n,if n=0 then 0 else BP p (n-1)],?_⟩
  intro i
  fin_cases i
  · simp [sv,BQ,state]
  · by_cases hn : n=0 <;> simp [sv,BQ,state,hn]
private lemma sp_mp {k : ℕ} {x y : ℤ_[p]} (h : D p k (x-y)) :
    SP p k (ip p x-ip p y):= by
  obtain ⟨u,hu⟩:= h
  refine ⟨u,?_⟩
  have hr:= congrArg (ip p) hu
  simpa only [map_sub,map_mul,map_pow,map_natCast] using hr
lemma state_diff (hp7 : 7≤p) (r a : ℕ) :
    VMP p (3*(r+1)) (sv p (p^(r+1)*a)-sv p (p^r*a)):= by
  let k:= 3*(r+1)
  obtain ⟨hB,hP,_⟩:= power_gain p a r hp7
  have hf (i : Fin 2) : SP p k ((sv p (p^(r+1)*a)-sv p (p^r*a)) i):= by
    by_cases ha : a=0
    · exact ⟨0,by simp [ha]⟩
    have h1:= Nat.mul_ne_zero (pow_ne_zero (r+1) (Fact.out:p.Prime).ne_zero) ha
    have h2:= Nat.mul_ne_zero (pow_ne_zero r (Fact.out:p.Prime).ne_zero) ha
    fin_cases i
    · simpa [sv,state,BQ,k,BP,bz] using sp_mp p hB
    · simpa [sv,state,BQ,h1,h2,k,BP,bz] using sp_mp p hP
  choose U hU using hf
  exact ⟨U,hU⟩
lemma bil_depth (u v : Fin 2→ℚ_[p]) (M : Mat ℚ_[p]) (a b c : ℕ)
    (hu : VMP p a u) (hv : VMP p b v) (hM : MP p c M) :
    SP p (a+b+c) (bil u v M):= by
  obtain ⟨U,hU⟩:= hu
  obtain ⟨V,hV⟩:= hv
  obtain ⟨N,hN⟩:= hM
  refine ⟨bil U V N,?_⟩
  rw [hN,bil_smul]
  unfold bil
  have hn (i j : Fin 2) : mmap (ip p) N i j=ip p (N i j):= rfl
  simp only [hU,hV,hn,map_add,map_mul,pow_add]
  ring
lemma head_state (q a i : ℕ) :
    (head q i (ip p (a:ℤ_[p]))) *ᵥ sv p (q*a)=sv p (q*a+i):= by
  have h:= trans_act (BQ p) (BP_rec p) (q*a) i
  simpa only [head,sv,map_natCast,Nat.cast_mul] using h
end
end Dty76
end

-- SisterScalar
section
namespace Dty32
open Finset Dty73 Dty42 Dty44 Dty9
  Dty76 Dty15 Dty36 Dty12 Dty13 Dty33
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def Fterm (m j : ℕ) : ℕ:= (m-1).choose j * m.choose j * (m+j).choose j
def Fval (m : ℕ) : ℕ:= ∑ j∈range m, Fterm m j
lemma fterm_shift (m i : ℕ) (hm : 0 < m) (hi : i < m) :
    (Fterm m (i+1):ℚ)= (Wnat m i 3:ℚ)-(Wnat m i 1:ℚ):= by
  have h1:= congrArg (fun n : ℕ=> (n:ℚ)) (Nat.choose_mul_succ_eq (m-1) (i+1))
  have h2:= congrArg (fun n : ℕ=> (n:ℚ)) (Nat.choose_succ_right_eq (m+i) i)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h1
  rw [show m+i-i=m by omega] at h2
  push_cast [Nat.cast_sub (show i+1 ≤ m by omega)] at h1 h2
  have hA : ((m-1).choose (i+1):ℚ) =
      (m.choose (i+1):ℚ)*((m:ℚ)-(i+1:ℕ))/(m:ℚ):= by
    apply (eq_div_iff (by positivity : (m:ℚ)≠0)).mpr
    push_cast
    exact h1
  have hB : ((m+i).choose (i+1):ℚ) = ((m+i).choose i:ℚ)*(m:ℚ)/((i:ℚ)+1):=
    (eq_div_iff (by positivity : (i:ℚ)+1≠0)).mpr h2
  have hw1:= wrat m i 1 hm hi (by decide)
  have hw2:= wrat m i 2 hm hi (by decide)
  have hw3:= wrat m i 3 hm hi (by decide)
  have hy : ((m+i+1).choose (i+1):ℚ)=((m+i).choose i:ℚ)+((m+i).choose (i+1):ℚ):= by
    exact_mod_cast Nat.choose_succ_succ (m+i) i
  have hP : ((m.choose (i+1):ℚ)^2)*((m+i).choose i:ℚ)=
      ((m:ℚ)/(i+1:ℕ))^2*pref m i:= by simpa only [Wnat,Nat.cast_mul,Nat.cast_pow] using hw2
  unfold Fterm
  rw [show m+(i+1)=m+i+1 by omega]
  push_cast
  rw [hA,hy,hB,hw3,hw1]
  push_cast at hP ⊢
  have he : (m.choose (i+1):ℚ)*((m:ℚ)-(↑i+1))/(m:ℚ)*(m.choose (i+1):ℚ)*
        (((m+i).choose i:ℚ)+((m+i).choose i:ℚ)*(m:ℚ)/(↑i+1)) =
        (((m:ℚ)-(↑i+1))/(m:ℚ)*(1+(m:ℚ)/(↑i+1)))*
        (((m.choose (i+1):ℚ)^2)*((m+i).choose i:ℚ)):= by ring
  rw [he,hP]
  field_simp [show (m:ℚ)≠0 by positivity,show (i:ℚ)+1≠0 by positivity] <;> ring
theorem scalar_F (m : ℕ) (hm : 0 < m) : (Fval m:ℤ_[p])=WS p m 2:= by
  have ht : Fterm m m=0:= by simp [Fterm,Nat.choose_eq_zero_of_lt (by omega : m - 1 < m)]
  have he : Fterm m 0=1:= by simp [Fterm]
  have hh (i : ℕ) (hi : i∈range m) : (Fterm m (i+1):ℤ_[p])=
      (Wnat m i 3:ℤ_[p])-(Wnat m i 1:ℤ_[p]):= by
    have hr:= congrArg (Rat.castHom ℚ_[p]) (fterm_shift m i hm (mem_range.mp hi))
    apply cp_inj p
    simpa [cp] using hr
  have ha : Fval m = ∑ i∈range (m+1), Fterm m i:= by rw [sum_range_succ,ht,add_zero,Fval]
  have hg : (Fval m:ℤ_[p])=1+WS p m 3-WS p m 1:= by
    rw [ha,sum_range_succ',he,Nat.cast_add,Nat.cast_sum,Nat.cast_one,sum_congr rfl hh,sum_sub_distrib]
    unfold WS W
    ring
  rw [hg,weightsS1 p m hm]
  ring
theorem five_s2 (m : ℕ) (hm : 0 < m) :
    5*(Fval m:ℤ_[p])=2*(B m:ℤ_[p])-(B (m-1):ℤ_[p]):= by
  rw [scalar_F p m hm,sum_shifted p m hm,←sum_byparts p m hm]
  ring
def fzQ (n : ℕ) : ℚ_[p]:= ip p (Fval n : ℤ_[p])
lemma dlead (n : ℕ) (hn : 0<n) : 2*sv p n 0-sv p n 1=5*fzQ p n:= by
  have h:= congrArg (ip p) (five_s2 p n hn)
  simpa [sv,Dty36.state,BQ,BP,fzQ,Nat.ne_of_gt hn,map_ofNat] using h.symm
theorem fz_integral (n : ℕ) : SP p 0 (fzQ p n):= ⟨Fval n,by simp [fzQ]⟩
theorem fz_power_gain (hp7 : 7≤p) (s u : ℕ) :
    SP p (3*(s+1)) (fzQ p (p^(s+1)*u)-fzQ p (p^s*u)):= by
  by_cases hu : u=0
  · exact ⟨0,by simp [hu]⟩
  have hpos (n : ℕ) : 0<p^n*u:=
    Nat.mul_pos (pow_pos (Fact.out:p.Prime).pos n) (Nat.pos_of_ne_zero hu)
  obtain ⟨V,hV⟩:= state_diff p hp7 s u
  have hp5 : ¬p∣5:= Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  obtain ⟨W,hW⟩:= Dty12.inv_unit p (5:ℤ_[p]) (Dty19.unit_nat p 5 hp5)
  have h5 : ip p (5:ℤ_[p])=5:= map_ofNat _ 5
  rw [h5] at hW
  have hWinv : (5:ℚ_[p])*ip p W=1:= by rw [←hW,mul_inv_cancel₀ (by norm_num)]
  refine ⟨(2*V 0-V 1)*W,?_⟩
  have h0:= hV 0
  have h1:= hV 1
  simp only [Pi.sub_apply] at h0 h1
  have he : (5:ℚ_[p])*(fzQ p (p^(s+1)*u)-fzQ p (p^s*u)) =
      (p:ℚ_[p])^(3*(s+1))*(2*ip p (V 0)-ip p (V 1)):= by
    rw [mul_sub,←dlead p _ (hpos (s+1)),←dlead p _ (hpos s)]
    linear_combination 2*h0-h1
  rw [map_mul,map_sub,map_mul,map_ofNat]
  calc
    _ = (5*ip p W)*(fzQ p (p^(s+1)*u)-fzQ p (p^s*u)):= by rw [hWinv,one_mul]
    _ = _:= by linear_combination (ip p W)*he
end
end Dty32
end

-- SliceCoordinates
section
namespace Dty39
open Matrix MvPolynomial Dty1 Dty2 Dty5
  Dty20 Dty3 Dty10 Dty8 Dty11
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem subst_comp {σ τ υ : Type*} (a : σ→Poly p τ) (b : τ→Poly p υ) :
    (subst p τ υ b).comp (subst p σ τ a) =
      subst p σ υ (fun i=>substPoly p τ υ b (a i)):= by
  apply IsLocalization.ringHom_ext (Den p σ)
  apply RingHom.ext
  intro P
  change subst p τ υ b (subst p σ τ a (inc p σ P)) =
      subst p σ υ (fun i=>substPoly p τ υ b (a i)) (inc p σ P)
  rw [subst_inc,subst_inc,subst_inc]
  have he : (substPoly p τ υ b).comp (substPoly p σ τ a) =
      substPoly p σ υ (fun i=>substPoly p τ υ b (a i)):= by
    ext i c <;> simp
  exact congrArg (inc p υ) (RingHom.congr_fun he P)
theorem subst_ident {σ : Type*} : subst p σ σ (fun i=>X i)=RingHom.id _:= by
  apply IsLocalization.ringHom_ext (Den p σ)
  apply RingHom.ext
  intro P
  change subst p σ σ (fun i=>X i) (inc p σ P)=inc p σ P
  rw [subst_inc]
  congr 1
  have he : substPoly p σ σ (fun i=>X i)=RingHom.id _:= by ext i c <;> simp
  exact RingHom.congr_fun he P
def slP : Fin 2→Poly p Unit:= ![X (),-1-X ()]
def sl : BLoc p→+* ULoc p:= subst p (Fin 2) Unit (slP p)
def swapP : Fin 2→Poly p (Fin 2):= ![X 1,X 0]
def swap : BLoc p→+* BLoc p:= subst p (Fin 2) (Fin 2) (swapP p)
lemma slice_axis0 : (sl p).comp (axis p 0)=RingHom.id _:= by
  rw [sl,axis,subst_comp,←subst_ident p]
  congr 1
  ext i
  simp [slP]
lemma slice_axis1 : (sl p).comp (axis p 1)=revLoc p:= by
  rw [sl,axis,revLoc,subst_comp]
  congr 1
  ext i
  cases i
  simp [slP]
theorem slice_affine (b : ℕ) (hb : b < p) :
    (sl p).comp (affineLoc p (Fin 2) (ba p b (p-1-b))) =
      (affineLoc p Unit (fun _=> (b:ℤ_[p]))).comp (sl p):= by
  rw [sl,affineLoc,affineLoc,subst_comp,subst_comp]
  congr 1
  funext i
  fin_cases i
  · simp [slP,affineAssign,ba,piv]
  · have hr : (((p-1-b:ℕ):ℤ_[p]))=(p:ℤ_[p])-1-b:= by
      rw [Nat.cast_sub (by omega : b ≤ p-1),Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
    simp [slP,affineAssign,ba,piv,hr]
    ring
end
end Dty39
end

-- SliceReflection
section
namespace Dty123
open Matrix MvPolynomial Dty1 Dty2 Dty5
  Dty20 Dty0 Dty3 Dty10 Dty25
  Dty85 Dty8 Dty11 Dty39
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def digit (b : ℕ) : ULoc p→+* ULoc p:= affineLoc p Unit (fun _=>(b:ℤ_[p]))
lemma rev_involutive : (revLoc p).comp (revLoc p)=RingHom.id _:= by
  rw [revLoc,subst_comp,←subst_ident p]
  congr 1
  funext i
  simp
theorem reverse_digit (b : ℕ) (hb : b < p) : (revLoc p).comp (digit p b) =
    (digit p (p-1-b)).comp (revLoc p):= by
  rw [digit,digit,revLoc,affineLoc,affineLoc,subst_comp,subst_comp]
  congr 1
  funext i
  have hr : (((p-1-b:ℕ):ℤ_[p]))=(p:ℤ_[p])-1-b:= by
    rw [Nat.cast_sub (by omega : b ≤ p-1),Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
  simp [affineAssign,piv,hr]
  ring
lemma reverse_inv (b : ℕ) (hb : 0 < b) (hbp : b < p) :
    revLoc p (dinv p (b-1)) = -dinv p (p-b-1):= by
  apply intoFrac_injective p Unit
  have hp : 0 < p-b:= by omega
  rw [←rev_compat,map_neg,dinv_f p (b-1) (by omega),dinv_f p (p-b-1) (by omega),
    map_inv₀,map_add,map_add,map_mul,rev_z,map_natCast,map_natCast,map_one,←inv_neg]
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_sub (by omega : 1 ≤ p-b),
    Nat.cast_sub (by omega : b ≤ p),Nat.cast_one]
  ring
lemma slice_axis (A : Mat (ULoc p)) (b : ℕ) :
    mmap (sl p) (axPL p A 0 b)=PL p A b ∧
      mmap (sl p) (axPL p A 1 b)=mmap (revLoc p) (PL p A b):= by
  constructor
  · rw [axPL,←mmap_comp,slice_axis0]
    rfl
  · rw [axPL,←mmap_comp,slice_axis1]
lemma reverse_axis (A : Mat (ULoc p)) (b : ℕ) :
    mmap (revLoc p) (mmap (sl p) (axPL p A 0 b))=mmap (sl p) (axPL p A 1 b) ∧
      mmap (revLoc p) (mmap (sl p) (axPL p A 1 b))=mmap (sl p) (axPL p A 0 b):= by
  obtain ⟨h0,h1⟩:= slice_axis p A b
  rw [h0,h1,←mmap_comp,rev_involutive]
  exact ⟨rfl,rfl⟩
lemma reverse_dBi_sq (b : ℕ) (hb : 0 < b) (hbp : b < p) :
    revLoc p (sl p ((dBi p b)^2))=sl p ((dBi p (p-b))^2):= by
  have h (j : ℕ) : sl p (dBi p j)=dinv p (j-1):=
    RingHom.congr_fun (slice_axis0 p) (dinv p (j-1))
  rw [map_pow,map_pow,map_pow,h,h,reverse_inv p b hb hbp]
  ring
lemma slice_digit_map (A : Mat (BLoc p)) (b : ℕ) (hb : b < p) :
    mmap (sl p) (mmap (affineLoc p (Fin 2) (ba p b (p-1-b))) A)=
      mmap (digit p b) (mmap (sl p) A):= by
  rw [←mmap_comp,←mmap_comp,slice_affine p b hb]
  rfl
end
end Dty123
end

-- LocalReflection
section
namespace Dty57
open Finset Matrix Dty1 Dty2 Dty5
  Dty0 Dty3 Dty8 Dty11
  Dty39 Dty123 Dty17
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def S : Mat (BLoc p)→+* Mat (ULoc p):= mmap (sl p)
def R : Mat (ULoc p)→+* Mat (ULoc p):= mmap (revLoc p)
def eps (sgn : Bool) : ULoc p:= if sgn then -1 else 1
def ss (sgn : Bool) (b : ℕ) : ULoc p:= if sgn then (-1)^b else 1
def Ref (sgn : Bool) (K : Mat (BLoc p)) : Prop:= R p (S p K)=eps p sgn • (S p K)ᵀ
@[simp] lemma sl_prime : sl p (prime p (Fin 2))=prime p Unit:= by simp [sl]
@[simp] lemma rv_prime : revLoc p (prime p Unit)=prime p Unit:= by simp [revLoc]
@[simp] lemma sl_sgn (s : Bool) (b : ℕ) : sl p (signL p s b)=ss p s b:= by cases s <;> simp [signL,ss]
@[simp] lemma rv_sgn (s : Bool) (b : ℕ) : revLoc p (ss p s b)=ss p s b:= by cases s <;> simp [ss]
@[simp] lemma map_eps (f : ULoc p→+* ULoc p) (s : Bool) : f (eps p s)=eps p s:= by cases s <;> simp [eps]
lemma sign_inner (s : Bool) (b : ℕ) (hb : b < p) (ho : Odd p) : ss p s (p-1-b)=ss p s b:= by
  cases s
  · rfl
  · simp only [ss,if_true]
    have hn : (-1:ULoc p)^2=1:= by ring
    have hE : (-1:ULoc p)^(p-1)=1:= by
      obtain ⟨j,hj⟩:= ho
      rw [show p-1=2*j by omega,pow_mul,hn,one_pow]
    have hh:= pow_add (-1:ULoc p) (p-1-b) b
    rw [Nat.sub_add_cancel (by omega : b ≤ p-1),hE] at hh
    calc
      _ = (-1:ULoc p)^(p-1-b)*((-1:ULoc p)^2)^b:= by rw [hn,one_pow,mul_one]
      _ = ((-1:ULoc p)^(p-1-b)*(-1:ULoc p)^b)*(-1:ULoc p)^b:= by
        rw [←pow_mul,two_mul,pow_add,←mul_assoc]
      _ = _:= by rw [←hh,one_mul]
lemma sign_edge (s : Bool) (b : ℕ) (hb : b ≤ p) (ho : Odd p) :
    ss p s b=eps p s*ss p s (p-b):= by
  cases s
  · simp [ss,eps]
  · simp only [ss,eps,if_true]
    have hn : (-1:ULoc p)^2=1:= by ring
    have hE : (-1:ULoc p)^p = -1:= by
      obtain ⟨j,hj⟩:= ho
      calc
        _ = (-1:ULoc p)^(2*j+1):= congrArg (fun n:ℕ=> (-1:ULoc p)^n) hj
        _ = _:= by rw [pow_succ,pow_mul,hn,one_pow,one_mul]
    have hh:= pow_add (-1:ULoc p) (p-b) b
    rw [Nat.sub_add_cancel hb,hE] at hh
    calc
      _ = ((-1:ULoc p)^2)^(p-b)*(-1:ULoc p)^b:= by rw [hn,one_pow,one_mul]
      _ = (-1:ULoc p)^(p-b)*((-1:ULoc p)^(p-b)*(-1:ULoc p)^b):= by
        rw [←pow_mul,two_mul,pow_add,mul_assoc]
      _ = _:= by rw [←hh,mul_comm]
def innerS (sgn : Bool) (A : Mat (ULoc p)) (K : Mat (BLoc p)) (b : ℕ) : Mat (ULoc p):=
  let d:= p-1-b
  (prime p Unit^2*ss p sgn b) • ((S p (axPL p A 0 b))ᵀ *
    mmap (digit p b) (S p K) * S p (axPL p A 1 d))
def edgeS (sgn : Bool) (J : Mat (BLoc p)) (A : Mat (ULoc p)) (b : ℕ) : Mat (ULoc p):=
  (prime p Unit^2*ss p sgn b*sl p ((dBi p b)^2)) •
    ((S p (axPL p A 0 b))ᵀ * S p J * S p (axPL p A 1 (p-b)))
lemma S_smul (a : BLoc p) (M : Mat (BLoc p)) :
    S p (a • M)=sl p a • S p M:= mmap_smul _ _ _
lemma R_smul (a : ULoc p) (M : Mat (ULoc p)) :
    R p (a • M)=revLoc p a • R p M:= mmap_smul _ _ _
lemma S_tr (M : Mat (BLoc p)) : S p Mᵀ=(S p M)ᵀ:= rfl
lemma R_tr (M : Mat (ULoc p)) : R p Mᵀ=(R p M)ᵀ:= rfl
lemma slice_sum (sgn : Bool) (J : Mat (BLoc p)) (A : Mat (ULoc p)) (K : Mat (BLoc p)) :
    S p (Kstep p sgn J A K) =
      (∑ b∈range p,innerS p sgn A K b)+∑ b∈Ico 1 p,edgeS p sgn J A b:= by
  rw [Kstep,map_add,map_sum,map_sum]
  congr 1
  · apply sum_congr rfl
    intro b hb
    rw [S_smul,map_mul,map_pow,sl_prime,sl_sgn,map_mul,map_mul,S_tr,innerS]
    have he : S p (mmap (Dty20.affineLoc p (Fin 2) (ba p b (p-1-b))) K)=
        mmap (digit p b) (S p K):= slice_digit_map p K b (mem_range.mp hb)
    rw [he]
  · apply sum_congr rfl
    intro b hb
    rw [S_smul,map_mul,map_mul,map_pow,sl_prime,sl_sgn,map_mul,map_mul,S_tr,edgeS]
lemma flip_K (sgn : Bool) (K : Mat (BLoc p)) (hK : Ref p sgn K) (b : ℕ) (hb : b < p) :
    R p (mmap (digit p b) (S p K)) =
      eps p sgn • (mmap (digit p (p-1-b)) (S p K))ᵀ:= by
  rw [R,←mmap_comp,reverse_digit p b hb,mmap_comp]
  change mmap (digit p (p-1-b)) (R p (S p K))=_
  rw [hK,mmap_smul,map_eps,mmap_transpose]
lemma R_axis0 (A : Mat (ULoc p)) (b : ℕ) :
    R p (S p (axPL p A 0 b))=S p (axPL p A 1 b):= (reverse_axis p A b).1
lemma R_axis1 (A : Mat (ULoc p)) (b : ℕ) :
    R p (S p (axPL p A 1 b))=S p (axPL p A 0 b):= (reverse_axis p A b).2
lemma flip_inner (sgn : Bool) (A : Mat (ULoc p)) (K : Mat (BLoc p)) (b : ℕ)
    (hb : b < p) (ho : Odd p) (hK : Ref p sgn K) :
    R p (innerS p sgn A K b)=eps p sgn • (innerS p sgn A K (p-1-b))ᵀ:= by
  rw [innerS,innerS,R_smul,map_mul,map_pow,rv_prime,rv_sgn,map_mul,map_mul,R_tr]
  change (_:ULoc p) • ((R p (S p (axPL p A 0 b)))ᵀ *
      R p (mmap (digit p b) (S p K)) * R p (S p (axPL p A 1 (p-1-b)))) = _
  rw [R_axis0,R_axis1,flip_K p sgn K hK b hb,
    ←sign_inner p sgn b hb ho,show p-1-(p-1-b)=b by omega,
    transpose_smul,transpose_mul,transpose_mul,transpose_transpose]
  rw [Matrix.mul_smul,Matrix.smul_mul,smul_comm (prime p Unit^2*ss p sgn (p-1-b)) (eps p sgn),Matrix.mul_assoc]
lemma flip_edge (sgn : Bool) (J : Mat (BLoc p)) (A : Mat (ULoc p)) (b : ℕ)
    (hb : b∈Ico 1 p) (ho : Odd p) (hJ : R p (S p J)=(S p J)ᵀ) :
    R p (edgeS p sgn J A b)=eps p sgn • (edgeS p sgn J A (p-b))ᵀ:= by
  obtain ⟨h0,h1⟩:= mem_Ico.mp hb
  rw [edgeS,edgeS,R_smul,map_mul,map_mul,map_pow,rv_prime,rv_sgn,
    reverse_dBi_sq p b h0 h1,map_mul,map_mul,R_tr]
  change (_:ULoc p) • ((R p (S p (axPL p A 0 b)))ᵀ * R p (S p J) *
      R p (S p (axPL p A 1 (p-b))))=_
  rw [R_axis0,hJ,R_axis1,
    sign_edge p sgn b h1.le ho,show p-(p-b)=b by omega,
    transpose_smul,transpose_mul,transpose_mul,transpose_transpose]
  simp only [smul_smul,Matrix.mul_assoc]
  congr 1
  ring
lemma reflect_Ico {δ : Type*} [AddCommMonoid δ] (f : ℕ→δ) (q : ℕ) :
    (∑ i∈Ico 1 q,f (q-i))=∑ i∈Ico 1 q,f i:= by
  refine sum_bij (fun i _=>q-i) ?_ ?_ ?_ (by simp)
  · intro i hi
    simp only [mem_Ico] at hi ⊢
    omega
  · intro i hi j hj h
    simp only [mem_Ico] at hi hj
    omega
  · intro i hi
    simp only [mem_Ico] at hi
    exact ⟨q-i,mem_Ico.mpr (by omega),by omega⟩
theorem Kstep_reflect (sgn : Bool) (J : Mat (BLoc p)) (A : Mat (ULoc p)) (K : Mat (BLoc p))
    (ho : Odd p) (hJ : R p (S p J)=(S p J)ᵀ) (hK : Ref p sgn K) :
    Ref p sgn (Kstep p sgn J A K):= by
  unfold Ref
  rw [slice_sum,map_add,map_sum,map_sum,transpose_add,transpose_sum,transpose_sum,smul_add,smul_sum,smul_sum]
  congr 1
  · rw [←Finset.sum_range_reflect (fun b=>eps p sgn • (innerS p sgn A K b)ᵀ) p]
    apply sum_congr rfl
    intro b hb
    exact flip_inner p sgn A K b (mem_range.mp hb) ho hK
  · rw [←reflect_Ico (fun b=>eps p sgn • (edgeS p sgn J A b)ᵀ) p]
    apply sum_congr rfl
    intro b hb
    exact flip_edge p sgn J A b hb ho hJ
lemma realJ_reflect (s : Bool) :
    R p (S p (if s then Jf p else Je p))=(S p (if s then Jf p else Je p))ᵀ:= by
  ext i j
  have hv2 : sl p (2:BLoc p)=2:= map_ofNat _ 2
  have hv4 : sl p (4:BLoc p)=4:= map_ofNat _ 4
  have hr2 : revLoc p (2:ULoc p)=2:= map_ofNat _ 2
  have hr4 : revLoc p (4:ULoc p)=4:= map_ofNat _ 4
  cases s <;> fin_cases i <;> fin_cases j <;>
    simp [R,S,mmap,Je,Jf,hv2,hv4,hr2,hr4]
theorem realK_reflect (hp7 : 7 ≤ p) (sgn k : Bool) (r : ℕ) :
    Ref p sgn (realK p hp7 sgn k r):= by
  have ho : Odd p:= (Fact.out:p.Prime).odd_of_ne_two (by omega)
  induction r with
  | zero=> simp [Ref,realK]
  | succ r ih=> exact Kstep_reflect p sgn _ _ _ ho (realJ_reflect p k) ih
end
end Dty57
end

-- KernelMomentDigits
section
namespace Dty68
open Finset Dty66 Dty101
noncomputable section
variable (p : ℕ) [Fact p.Prime]
lemma cast_p : (p:ZMod p)=0:= (ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl _)
lemma twoUnit (hp7 : 7 ≤ p) : IsUnit (2:ZMod p):= by
  apply isUnit_iff_ne_zero.mpr
  intro h
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
    ((ZMod.natCast_eq_zero_iff 2 p).mp h)
lemma inv_reflect (b : ℕ) (hb : b∈Ico 1 p) :
    (((p-b:ℕ):ZMod p)⁻¹)^2=((b:ZMod p)⁻¹)^2:= by
  have he:= mem_Ico.mp hb
  rw [Nat.cast_sub he.2.le,cast_p,zero_sub,inv_neg,neg_sq]
lemma sign_same (b : ℕ) (hb : b < p) (ho : Odd p) :
    (-1:ZMod p)^(p-1-b)=(-1:ZMod p)^b:= by
  have hev : (-1:ZMod p)^(p-1)=1:= by
    obtain ⟨t,ht⟩:= ho
    rw [show p-1=2*t by omega,pow_mul]
    simp
  have hh:= pow_add (-1:ZMod p) (p-1-b) b
  rw [Nat.sub_add_cancel (by omega),hev] at hh
  calc
    (-1:ZMod p)^(p-1-b)=(-1:ZMod p)^(p-1-b)*((-1:ZMod p)^2)^b:= by simp
    _ = ((-1:ZMod p)^(p-1-b)*(-1:ZMod p)^b)*(-1:ZMod p)^b:= by rw [←pow_mul,two_mul,pow_add,←mul_assoc]
    _ = (-1:ZMod p)^b:= by rw [←hh,one_mul]
theorem signed_inner (B : ℕ→ZMod p) (γ : ZMod p) (hp7 : 7 ≤ p) (ho : Odd p) :
    (∑ b∈range p,(-1:ZMod p)^b*γ*(2*(b:ZMod p)+1)*B b*B (p-1-b))=0:= by
  apply antisymmetric_sum (twoUnit p hp7) (range p) _ (fun b=>p-1-b)
  · intro b hb
    simp only [mem_range] at hb ⊢
    omega
  · intro b hb
    simp only [mem_range] at hb
    omega
  · intro b hb
    have he:= mem_range.mp hb
    rw [sign_same p b he ho,show p-1-(p-1-b)=b by omega,
      Nat.cast_sub (by omega : b ≤ p-1),Nat.cast_sub (by omega : 1 ≤ p),cast_p,Nat.cast_one]
    ring
theorem signed_boundary (F D : ℕ→ZMod p) (hp7 : 7 ≤ p) (ho : Odd p) :
    (∑ b∈Ico 1 p,(-1:ZMod p)^b*((b:ZMod p)⁻¹)^2*
      (D b*F (p-b)+F b*D (p-b)))=0:=
  boundary_signed p ho (twoUnit p hp7) _ D F (inv_reflect p)
theorem plain_boundary (B : ℕ→ZMod p) (lam : ZMod p) (hp7 : 7 ≤ p) :
    (∑ b∈Ico 1 p,((b:ZMod p)⁻¹)^2 *
      ((5*lam*(b:ZMod p)^3*B (b-1))*C5 B (p-b)
        + C5 B b*(5*lam*((p-b:ℕ):ZMod p)^3*B (p-b-1)))) =
      5*lam*V B p:= by
  let f (b : ℕ) : ZMod p:= ((b:ZMod p)⁻¹)^2*(5*lam*(b:ZMod p)^3*B (b-1))*C5 B (p-b)
  have hs (b : ℕ) (hb : b∈Ico 1 p) :
      ((b:ZMod p)⁻¹)^2 * (C5 B b*(5*lam*((p-b:ℕ):ZMod p)^3*B (p-b-1)))=f (p-b):= by
    have he:= mem_Ico.mp hb
    unfold f
    rw [inv_reflect p b hb,show p-(p-b)=b by omega]
    ring
  have hf (b : ℕ) (hb : b∈Ico 1 p) :
      f b=5*lam*((b:ZMod p)*B (b-1)*C5 B (p-b)):= by
    have he:= mem_Ico.mp hb
    have hn : (b:ZMod p)≠0:=
      fun e=>Nat.not_dvd_of_pos_of_lt he.1 he.2 ((ZMod.natCast_eq_zero_iff b p).mp e)
    unfold f
    field_simp [hn] <;> ring
  simp only [mul_add,sum_add_distrib]
  rw [sum_congr rfl hs,ico_reflect_sum f p]
  have hAssoc : (∑ b∈Ico 1 p,((b:ZMod p)⁻¹)^2*(5*lam*(b:ZMod p)^3*B (b-1)*C5 B (p-b))) =
      ∑ b∈Ico 1 p,f b:= by
    apply sum_congr rfl
    intro b hb
    simp only [f,mul_assoc]
  rw [hAssoc]
  rw [←two_mul,sum_congr rfl hf,←mul_sum]
  have h:= weighted_boundary B p (Fact.out:p.Prime).pos (cast_p p) (twoUnit p hp7)
  linear_combination (5*lam)*h
end
end Dty68
end

-- SliceDigitResidue
section
namespace Dty124
open Matrix MvPolynomial Dty1 Dty2 Dty5
  Dty20 Dty3 Dty0 Dty8 Dty11
  Dty39 Dty46 Dty68
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem slice_at_digit (b : ℕ) (hb : b < p) :
    PadicInt.toZMod.comp (value p (Fin 2) (ba p b (p-1-b))) =
      (PadicInt.toZMod.comp (atVal p b)).comp (sl p):= by
  apply IsLocalization.ringHom_ext (Den p (Fin 2))
  apply RingHom.ext
  intro Q
  change PadicInt.toZMod (value p (Fin 2) (ba p b (p-1-b)) (inc p (Fin 2) Q)) =
      PadicInt.toZMod (atVal p b (sl p (inc p (Fin 2) Q)))
  rw [value_inc,sl,subst_inc,atVal,value_inc]
  let f:= PadicInt.toZMod.comp (MvPolynomial.eval (ba p b (p-1-b)))
  let g:= PadicInt.toZMod.comp ((MvPolynomial.eval (fun _ : Unit=>(b:ℤ_[p]))).comp
      (substPoly p (Fin 2) Unit (slP p)))
  suffices he : f=g by exact RingHom.congr_fun he Q
  have hB : ((p-1-b:ℕ):ZMod p) = -1-(b:ZMod p):= by
    rw [Nat.cast_sub (by omega : b ≤ p-1),Nat.cast_sub (by omega : 1 ≤ p),cast_p p,Nat.cast_one,zero_sub]
  ext i
  · simp [f,g]
  · fin_cases i <;> simp [f,g,ba,slP,hB]
theorem matrix_slice_digit (b : ℕ) (hb : b < p) (D : Mat (BLoc p)) :
    mmap (PadicInt.toZMod.comp (value p (Fin 2) (ba p b (p-1-b)))) D =
      mmap (PadicInt.toZMod.comp (atVal p b)) (mmap (sl p) D):= by
  rw [←mmap_comp,slice_at_digit p b hb]
end
end Dty124
end

-- PrefixSamples
section
namespace Dty89
open Matrix Finset MvPolynomial Dty1 Dty2 Dty5
  Dty3 Dty10 Dty0 Dty22
  Dty37 Dty75 Dty14 Dty46
  Dty20 Dty25 Dty19 Dty36
  Dty7 Dty43 Dty15 Dty6
  Dty50 Dty33
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def vals (A : Mat (ULoc p)) (b : ℕ) : Mat ℤ_[p]:=
  mmap (atVal p 0) (PL p A b)
def R0 (A : Mat (ULoc p)) (b : ℕ) : Mat ℤ_[p]:= roll (fun i=>ev p i A) b
def scaleN (b : ℕ) : ℤ_[p]:= ∏ i∈range b, ((i:ℤ_[p])+1)^2
lemma values (A : Mat (ULoc p)) (b : ℕ) :
    vals p A b=atVal p 0 (prefDen p b) • R0 p A b:= by
  rw [vals,PL,mmap_smul,mmap_roll,R0]
  congr 1
  apply roll_congr
  intro i hi
  unfold atVal ev
  simpa [atVal,Nat.cast_zero] using mv_zero_affine p (fun _ : Unit=> (i:ℤ_[p])) A
lemma inv_digit_zero (i : ℕ) (hi : i+1<p) :
    atVal p 0 (dinv p i)*((i:ℤ_[p])+1)=1:= by
  have he:= congrArg (atVal p 0) (denominator_mul_inverse p Unit (dig p i hi))
  have hc : atVal p 0 (inc p Unit (dig p i hi:Poly p Unit)) = (i:ℤ_[p])+1:= by
    simp [atVal,dig,affineDen]
  rw [map_mul,map_one,hc,mul_comm] at he
  simpa only [dinv,dif_pos hi] using he
lemma scale_cancel (b : ℕ) (hb : b<p) :
    atVal p 0 (prefDen p b)*scaleN p b=1:= by
  rw [prefDen,map_prod,scaleN,←prod_mul_distrib]
  apply prod_eq_one
  intro i hi
  rw [map_pow,←mul_pow,inv_digit_zero p i (by have:= mem_range.mp hi; omega),one_pow]
lemma roll_on_vec (B : ℕ→ℤ_[p]) (hr : Recurrence p B) (q b : ℕ) (hq : 0<q)
    (A : Mat (ULoc p)) (hA : liftF p A=RF p q) :
    (R0 p A b).mulVec (cTable p B q 0)=scaleN p b • cTable p B q b:= by
  induction b with
  | zero=> simp [R0,scaleN]
  | succ b ih=>
    have ha:= eval_act p B hr q b hq 1 A (by simpa [liftF] using hA)
    simp only [map_one,one_mul] at ha
    rw [R0,roll_succ,←mulVec_mulVec]
    change (ev p b A).mulVec ((R0 p A b).mulVec (cTable p B q 0))=_
    rw [ih,mulVec_smul,ha,smul_smul]
    simp [scaleN,prod_range_succ]
theorem prefix_col0 (B : ℕ→ℤ_[p]) (hB : B 0=1) (hr : Recurrence p B)
    (q b : ℕ) (hq : 0<q) (hb : b<p)
    (A : Mat (ULoc p)) (hA : liftF p A=RF p q) (i : Fin 2) :
    vals p A b i 0=cTable p B q b i:= by
  have he : (vals p A b).mulVec (cTable p B q 0)=cTable p B q b:= by
    rw [values,smul_mulVec,roll_on_vec p B hr q b hq A hA,smul_smul,scale_cancel p b hb,one_smul]
  have hi:= congrFun he i
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,cTable,stateI,hB] using hi
theorem prefix_col1 (q b : ℕ) (hq : 0<q) (hb : 0<b)
    (A : Mat (ULoc p)) (hA : liftF p A=RF p q) (i : Fin 2) : vals p A b i 1=0:= by
  have ha (j : Fin 2):= eval_zero_last p q hq 1 A (by simpa [liftF] using hA) j
  obtain ⟨k,rfl⟩:= Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  rw [values,R0,roll_head]
  simp [Matrix.mul_apply,Fin.sum_univ_two,ha]
def rez (A : Mat (ULoc p)) (b : ℕ) : Mat (ZMod p):= mmap PadicInt.toZMod (vals p A b)
theorem prefix_r0 (r b : ℕ) (hb : b<p) (hp7 : 7≤p)
    (A : Mat (ULoc p)) (hA : liftF p A=RF p (p^r)) (i : Fin 2) :
    rez p A b i 0=PadicInt.toZMod (stateI p (bz p) b i):= by
  have hb0 : bz p 0=1:= BP_zero p
  have hr : Recurrence p (bz p):= BP_rec p
  have hq:= pow_pos (Fact.out:p.Prime).pos r
  have hh:= prefix_col0 p (bz p) hb0 hr (p^r) b hq hb A hA i
  change PadicInt.toZMod (vals p A b i 0)=_
  rw [hh,cTable]
  by_cases h : b=0
  · simp [h]
  · obtain ⟨h1,h2⟩:= power_mod p b r hp7
    rw [d_iff_zmod,map_sub,sub_eq_zero] at h1 h2
    have hz : p^r*b≠0:= Nat.mul_ne_zero (pow_ne_zero _ (Fact.out:p.Prime).ne_zero) h
    fin_cases i <;> simp [stateI,h,hz,h1,h2]
theorem prefix_r1 (q b : ℕ) (hq : 0<q) (hb : 0<b)
    (A : Mat (ULoc p)) (hA : liftF p A=RF p q) (i : Fin 2) : rez p A b i 1=0:= by
  change PadicInt.toZMod (vals p A b i 1)=0
  rw [prefix_col1 p q b hq hb A hA,map_zero]
lemma atVal_prime0 (k : ℕ) : atVal p 0 (prime p Unit^k)=(p:ℤ_[p])^k:= by
  simp [atVal]
lemma prefix_diff_value (A C T : Mat (ULoc p)) (b k : ℕ)
    (h : PL p A b-PL p C b=prime p Unit^k • T) (i j : Fin 2) :
    vals p A b i j-vals p C b i j=(p:ℤ_[p])^k*atVal p 0 (T i j):= by
  have he:= congrArg (mmap (atVal p 0)) h
  rw [map_sub,mmap_smul,atVal_prime0] at he
  exact congrArg (fun V : Mat ℤ_[p]=>V i j) he
theorem prefix_leading_digit (r b : ℕ) (hb : 0 < b) (hbp : b < p) (hp7 : 7 ≤ p)
    (l : ℤ_[p]) (hl : HS p p 2=2*(p:ℤ_[p])*l)
    (A C T : Mat (ULoc p)) (hA : liftF p A=RF p (p^(r+1))) (hC : liftF p C=RF p (p^r))
    (h : PL p A b-PL p C b=prime p Unit^(3*(r+1)) • T) :
    PadicInt.toZMod (atVal p 0 (T 0 0)+2*atVal p 0 (T 1 0)) =
      PadicInt.toZMod (5*l*(b:ℤ_[p])^3*bz p (b-1)) ∧
    (∀ i, atVal p 0 (T i 1)=0):= by
  let k:= 3*(r+1)
  have hq:= pow_pos (Fact.out:p.Prime).pos r
  have hq':= pow_pos (Fact.out:p.Prime).pos (r+1)
  have hx : bz p 0=1:= BP_zero p
  have hr : Recurrence p (bz p):= BP_rec p
  obtain ⟨hB,hP,_⟩:= depth_exact_lead p b r hb (Nat.not_dvd_of_pos_of_lt hb hbp) hp7 l hl
  have hcolA:= prefix_col0 p (bz p) hx hr _ b hq' hbp A hA
  have hcolC:= prefix_col0 p (bz p) hx hr _ b hq hbp C hC
  have hv0:= prefix_diff_value p A C T b k h 0 0
  have hv1:= prefix_diff_value p A C T b k h 1 0
  rw [hcolA,hcolC] at hv0 hv1
  have hzeroA : p^(r+1)*b≠0:= Nat.mul_ne_zero (pow_ne_zero _ (Fact.out:p.Prime).ne_zero) (by omega)
  have hzeroC : p^r*b≠0:= Nat.mul_ne_zero (pow_ne_zero _ (Fact.out:p.Prime).ne_zero) (by omega)
  simp only [cTable,stateI,Matrix.cons_val_zero,Matrix.cons_val_one,hzeroA,hzeroC,if_false] at hv0 hv1
  have hNorm (x y a : ℤ_[p]) (hx : x=(p:ℤ_[p])^k*y)
      (hD : D p (k+1) (x-(p:ℤ_[p])^k*a)) : PadicInt.toZMod y=PadicInt.toZMod a:= by
    obtain ⟨u,hu,hua⟩:= leading_witness p k x a hD
    rw [hu] at hx
    have hey:= mul_left_cancel₀
      (pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero : (p:ℤ_[p])≠0)) hx
    rw [←hey,hua]
  have h00:= hNorm _ _ (l*(b:ℤ_[p])^3*(bz p (b-1)-2*bz p b)) hv0
    (by convert hB using 1 <;> ring)
  have h10:= hNorm _ _ (l*(b:ℤ_[p])^3*(bz p b+2*bz p (b-1))) hv1
    (by convert hP using 1 <;> ring)
  constructor
  · rw [map_add,map_mul,h00,h10,←map_mul,←map_add]
    congr 1
    ring
  · intro i
    have he:= prefix_diff_value p A C T b k h i 1
    rw [prefix_col1 p _ b hq' hb A hA i,prefix_col1 p _ b hq hb C hC i,sub_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left
      (pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero))
end
end Dty89
end

-- KernelExplicitDefect
section
namespace Dty77
open Matrix Finset Dty1 Dty2 Dty5
  Dty3 Dty10 Dty0
  Dty14 Dty20 Dty25 Dty52
  Dty8 Dty11 Dty88
  Dty53 Dty107 Dty45 Dty46
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def triple {R : Type*} [CommRing R] (B C A' B' D E G : Mat R) : Mat R:=
  D*B*C+A'*E*C+A'*B'*G
lemma triple_exact {R : Type*} [CommRing R] (c : R)
    (A B C A' B' C' D E G : Mat R)
    (hA : A-A'=c • D) (hB : B-B'=c • E) (hC : C-C'=c • G) :
    A*B*C-A'*B'*C'=c • triple B C A' B' D E G:= by
  have he : A*B*C-A'*B'*C'=(A-A')*B*C+A'*(B-B')*C+A'*B'*(C-C'):= by
    simp only [mul_sub,sub_mul]
    abel
  rw [he,hA,hB,hC,triple,smul_add,smul_add]
  simp only [Matrix.smul_mul,Matrix.mul_smul]
def Ap (T : ℕ→Mat (ULoc p)) (i : Fin 2) (b : ℕ) : Mat (BLoc p):=
  mmap (axis p i) (T b)
def innerDiff (A C : Mat (ULoc p)) (F K D : Mat (BLoc p)) (T : ℕ→Mat (ULoc p))
    (b : ℕ) : Mat (BLoc p):=
  let d:= p-1-b
  let L:= affineLoc p (Fin 2) (ba p b d)
  triple (mmap L F) (axPL p A 1 d) (axPL p C 0 b)ᵀ (mmap L K)
    (Ap p T 0 b)ᵀ (mmap L D) (Ap p T 1 d)
def edgeDiff (A C : Mat (ULoc p)) (J : Mat (BLoc p)) (T : ℕ→Mat (ULoc p))
    (b : ℕ) : Mat (BLoc p):=
  (Ap p T 0 b)ᵀ*J*axPL p A 1 (p-b)+(axPL p C 0 b)ᵀ*J*Ap p T 1 (p-b)
def coreDiff (sgn : Bool) (A C : Mat (ULoc p)) (J F K D : Mat (BLoc p))
    (T : ℕ→Mat (ULoc p)) : Mat (BLoc p):=
  (∑ b∈range p,signL p sgn b • innerDiff p A C F K D T b) +
  ∑ b∈Ico 1 p,(signL p sgn b*(dBi p b)^2) • edgeDiff p A C J T b
lemma axis_diff (A C : Mat (ULoc p)) (T : ℕ→Mat (ULoc p)) (i : Fin 2) (b k : ℕ)
    (h : ∀ b, PL p A b-PL p C b=prime p Unit^k • T b) :
    axPL p A i b-axPL p C i b=prime p (Fin 2)^k • Ap p T i b:= by
  rw [axPL,axPL,←map_sub,h,mmap_smul,map_pow,Ap]
  simp [axis]
lemma left_diff (A C : Mat (ULoc p)) (T : ℕ→Mat (ULoc p)) (b k : ℕ)
    (h : ∀ b, PL p A b-PL p C b=prime p Unit^k • T b) :
    (axPL p A 0 b)ᵀ-(axPL p C 0 b)ᵀ=prime p (Fin 2)^k • (Ap p T 0 b)ᵀ:= by
  simpa only [transpose_sub,transpose_smul] using congrArg Matrix.transpose (axis_diff p A C T 0 b k h)
theorem explicit_defect (sgn : Bool) (A C : Mat (ULoc p)) (J F K D : Mat (BLoc p))
    (T : ℕ→Mat (ULoc p)) (k : ℕ)
    (hp : ∀ b, PL p A b-PL p C b=prime p Unit^k • T b)
    (hk : F-K=prime p (Fin 2)^k • D) :
    Kstep p sgn J A F-Kstep p sgn J C K =
      prime p (Fin 2)^(k+2) • coreDiff p sgn A C J F K D T:= by
  have hin (b : ℕ) :
      (axPL p A 0 b)ᵀ*mmap (affineLoc p (Fin 2) (ba p b (p-1-b))) F*axPL p A 1 (p-1-b) -
      (axPL p C 0 b)ᵀ*mmap (affineLoc p (Fin 2) (ba p b (p-1-b))) K*axPL p C 1 (p-1-b) =
      prime p (Fin 2)^k • innerDiff p A C F K D T b:= by
    apply triple_exact
    · exact left_diff p A C T b k hp
    · exact aff_defect p F K D _ k hk
    · exact axis_diff p A C T 1 (p-1-b) k hp
  have hout (b : ℕ) :
      (axPL p A 0 b)ᵀ*J*axPL p A 1 (p-b) -
      (axPL p C 0 b)ᵀ*J*axPL p C 1 (p-b) =
      prime p (Fin 2)^k • edgeDiff p A C J T b:= by
    have he:= triple_exact (prime p (Fin 2)^k) (axPL p A 0 b)ᵀ J (axPL p A 1 (p-b))
      (axPL p C 0 b)ᵀ J (axPL p C 1 (p-b)) (Ap p T 0 b)ᵀ 0 (Ap p T 1 (p-b))
      (left_diff p A C T b k hp) (by simp) (axis_diff p A C T 1 (p-b) k hp)
    simpa [edgeDiff,triple] using he
  have hc : core p sgn J A F-core p sgn J C K =
      prime p (Fin 2)^k • coreDiff p sgn A C J F K D T:= by
    unfold core coreDiff
    rw [add_sub_add_comm,←sum_sub_distrib,←sum_sub_distrib,smul_add,smul_sum,smul_sum]
    congr 1
    · apply sum_congr rfl
      intro b hb
      have he:= congrArg ((signL p sgn b) • ·) (hin b)
      simpa [smul_sub,smul_comm (signL p sgn b)] using he
    · apply sum_congr rfl
      intro b hb
      have he:= congrArg ((signL p sgn b*(dBi p b)^2) • ·) (hout b)
      simpa [smul_sub,smul_comm (signL p sgn b*(dBi p b)^2)] using he
  have he:= congrArg ((prime p (Fin 2)^2) • ·) hc
  rw [smul_sub,smul_smul,←pow_add,Nat.add_comm 2 k] at he
  simpa only [core_lift] using he
def red0 : BLoc p→+* ZMod p:=
  PadicInt.toZMod.comp (value p (Fin 2) (fun _=>0))
def Red0 : Mat (BLoc p)→+* Mat (ZMod p):= mmap (red0 p)
lemma red_aff (a : Fin 2→ℤ_[p]) (A : Mat (BLoc p)) :
    Red0 p (mmap (affineLoc p (Fin 2) a) A)=
      mmap (PadicInt.toZMod.comp (value p (Fin 2) a)) A:= by
  rw [Red0,←mmap_comp,red0,RingHom.comp_assoc,value_zero_affine]
lemma red0_axis (i : Fin 2) (A : Mat (ULoc p)) :
    Red0 p (mmap (axis p i) A)=mmap (PadicInt.toZMod.comp (atVal p 0)) A:= by
  rw [Red0,←mmap_comp,red0,RingHom.comp_assoc,value_axis]
  rfl
lemma zero_divided (A D : Mat (BLoc p)) (k : ℕ) (hk : 0<k)
    (h : A=prime p (Fin 2)^k • D) (a : Fin 2→ℤ_[p]) :
    mmap (PadicInt.toZMod.comp (value p (Fin 2) a)) A=0:= by
  rw [h,mmap_smul,map_pow,RingHom.comp_apply,value_prime,map_natCast,
    (ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl _),zero_pow (Nat.ne_of_gt hk),zero_smul]
theorem inner_drop (A C : Mat (ULoc p)) (F K D V W : Mat (BLoc p)) (T : ℕ→Mat (ULoc p))
    (hF : F=prime p (Fin 2)^2 • V) (hK : K=prime p (Fin 2)^2 • W) (b : ℕ) :
    Red0 p (innerDiff p A C F K D T b) =
      Red0 p ((axPL p C 0 b)ᵀ * mmap (affineLoc p (Fin 2) (ba p b (p-1-b))) D *
        axPL p A 1 (p-1-b)):= by
  unfold innerDiff triple
  simp only [map_add,map_mul,red_aff,zero_divided p F V 2 (by decide) hF,
    zero_divided p K W 2 (by decide) hK,mul_zero,zero_mul,zero_add,add_zero]
end
end Dty77
end

-- SliceQuotient
section
namespace Dty125
open Matrix Dty1 Dty2 Dty5
  Dty3 Dty0 Dty10 Dty14
  Dty8 Dty39
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem refl_normalized (k : ℕ) (X D : Mat (BLoc p)) (c : ULoc p)
    (h : X=prime p (Fin 2)^k • D)
    (hr : mmap (revLoc p) (mmap (sl p) X)=c • (mmap (sl p) X)ᵀ) :
    mmap (revLoc p) (mmap (sl p) D)=c • (mmap (sl p) D)ᵀ:= by
  have ha : sl p (prime p (Fin 2)^k)=prime p Unit^k:= by simp [sl]
  have hb : revLoc p (prime p Unit^k)=prime p Unit^k:= by simp [revLoc]
  rw [h] at hr
  simp only [mmap_smul,ha,hb,transpose_smul] at hr
  rw [smul_comm c (prime p Unit^k)] at hr
  have h':= congrArg (liftF p) hr
  rw [liftF_smul,liftF_smul] at h'
  apply liftF_inj p
  ext i j
  have he:= congrArg (fun T : Mat (Fr p)=>T i j) h'
  exact mul_left_cancel₀
    (pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero : (p:Fr p)≠0)) he
end
end Dty125
end

-- ProjectionMoments
section
namespace Dty29
open Matrix Finset Dty1 Dty2 Dty5
  Dty3 Dty0 Dty10 Dty14
  Dty25 Dty89 Dty37 Dty33 Dty15
  Dty8 Dty11 Dty77
  Dty68 Dty17
noncomputable section
def E00 {R : Type*} [CommRing R] : Mat R:= !![1,0;0,0]
def Eproj {R : Type*} [CommRing R] : Mat R:= !![1,2;2,4]
theorem inner_project {R : Type*} [CommRing R] (P Q : Mat R) (s : R)
    (hP : P 0 1=0) (hQ : Q 0 1=0) :
    Pᵀ*(s • E00)*Q=(s*P 0 0*Q 0 0) • E00:= by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,E00,hP,hQ] <;> ring
theorem edge_project {R : Type*} [CommRing R] (P Q : Mat R)
    (hP : ∀ j, P j 1=0) (hQ : ∀ j, Q j 1=0) :
    Pᵀ*Eproj*Q=((P 0 0+2*P 1 0)*(Q 0 0+2*Q 1 0)) • E00:= by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,E00,Eproj,hP,hQ] <;> ring
variable (p : ℕ) [Fact p.Prime]
lemma ax_rez (A : Mat (ULoc p)) (i : Fin 2) (b : ℕ) :
    Red0 p (axPL p A i b)=rez p A b:= by
  rw [axPL,red0_axis,rez,vals,mmap_comp]
lemma ax_delta_rez (T : ℕ→Mat (ULoc p)) (i : Fin 2) (b : ℕ) :
    Red0 p (Ap p T i b)=mmap (PadicInt.toZMod.comp (atVal p 0)) (T b):= by
  rw [Ap,red0_axis]
theorem ax_rez_row (A : Mat (ULoc p)) (r b : ℕ) (i : Fin 2)
    (hb : b<p) (hp7 : 7≤p) (hA : liftF p A=RF p (p^r)) :
    Red0 p (axPL p A i b) 0 0=PadicInt.toZMod (bz p b) ∧
    Red0 p (axPL p A i b) 0 1=0:= by
  rw [ax_rez]
  constructor
  · simpa [stateI] using prefix_r0 p r b hb hp7 A hA 0
  · by_cases h : b=0
    · rw [←ax_rez p A i b,h,Dty94.axPL0,map_one]
      simp [Matrix.one_apply]
    · exact prefix_r1 p (p^r) b (pow_pos (Fact.out:p.Prime).pos _) (Nat.pos_of_ne_zero h) A hA 0
theorem ax_rez_all (A : Mat (ULoc p)) (r b : ℕ) (i : Fin 2) (hb0 : 0<b)
    (hb : b<p) (hp7 : 7≤p) (hA : liftF p A=RF p (p^r)) :
    (Red0 p (axPL p A i b) 0 0+2*Red0 p (axPL p A i b) 1 0)=
      Dty66.C5 (fun j=>PadicInt.toZMod (bz p j)) b ∧
      (∀ j, Red0 p (axPL p A i b) j 1=0):= by
  rw [ax_rez]
  have h0:= prefix_r0 p r b hb hp7 A hA 0
  have h1:= prefix_r0 p r b hb hp7 A hA 1
  rw [h0,h1]
  refine ⟨?_,fun j=>prefix_r1 p (p^r) b (pow_pos (Fact.out:p.Prime).pos _) hb0 A hA j⟩
  simp [stateI,Nat.ne_of_gt hb0,Dty66.C5]
lemma red_dBi (b : ℕ) (hb0 : 0<b) (hb : b<p) :
    red0 p (dBi p b)=((b:ZMod p)⁻¹):= by
  have hz:= congrArg (PadicInt.toZMod (p:=p))
    (inv_digit_zero p (b-1) (by omega))
  rw [map_mul,map_add,map_natCast,map_one] at hz
  have hcast : (((b-1:ℕ):ZMod p))+1=(b:ZMod p):= by
    have h:= congrArg (fun j : ℕ=> (j:ZMod p)) (Nat.sub_add_cancel (by omega : 1≤b))
    simpa only [Nat.cast_add,Nat.cast_one] using h
  rw [hcast] at hz
  have he : red0 p (dBi p b)=PadicInt.toZMod (atVal p 0 (dinv p (b-1))):= by
    have h:= RingHom.congr_fun (Dty46.value_axis p (fun _=>0) 0) (dinv p (b-1))
    exact congrArg (PadicInt.toZMod (p:=p)) h
  rw [he]
  exact eq_inv_of_mul_eq_one_left hz
lemma red_Je : Red0 p (Je p)=Eproj:= by
  ext i j
  have h2 : red0 p (2:BLoc p)=2:= map_ofNat _ 2
  have h4 : red0 p (4:BLoc p)=4:= map_ofNat _ 4
  fin_cases i <;> fin_cases j <;> simp [Red0,mmap,Je,Eproj,h2,h4]
end
end Dty29
end

-- AffineSliceBase
section
namespace Dty27
open Matrix Finset MvPolynomial Dty24 Dty51
  Dty1 Dty2 Dty5
  Dty0 Dty3 Dty8 Dty11
  Dty39 Dty46 Dty31 Dty57
  Dty29 Dty6 Dty7
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def down : ZMod (p^1) ≃+* ZMod p:= ZMod.ringEquivCongr (pow_one p)
theorem down_mod (x : ℤ_[p]) : down p (PadicInt.toZModPow 1 x)=PadicInt.toZMod x:= by
  letI : NeZero p:= ⟨(Fact.out:p.Prime).ne_zero⟩
  let d:= PadicInt.toZMod x
  have hd:= PadicInt.toZMod_spec x
  rw [ZMod.cast_eq_val,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at hd
  have h : D p 1 (x-(d.val:ℤ_[p])):= by simpa only [D,pow_one,d] using hd
  have he:= (d_iff_red p 1 _).mp h
  rw [map_sub,map_natCast,sub_eq_zero] at he
  rw [he,map_natCast,ZMod.natCast_zmod_val]
def pt (z : ℤ_[p]) : Fin 2→ℤ_[p]:= ![z,-1-z]
def atZ (z : ℤ_[p]) : ULoc p→+* ZMod p:= PadicInt.toZMod.comp (atVal p z)
def Esl (z : ℤ_[p]) (D : Mat (BLoc p)) : Mat (ZMod p):=
  mmap (atZ p z) (S p D)
lemma value_on_slice (z : ℤ_[p]) : (atVal p z).comp (sl p)=value p (Fin 2) (pt p z):= by
  rw [atVal,sl,value_subst]
  congr 1
  funext i
  fin_cases i <;> simp [pt,slP]
lemma atVal_rev (z : ℤ_[p]) : (atVal p z).comp (revLoc p)=atVal p (-1-z):= by
  rw [atVal,atVal,revLoc,value_subst]
  congr 1
  funext i
  simp
lemma Esl_val (z : ℤ_[p]) (D : Mat (BLoc p)) (i j : Fin 2) :
    Esl p z D i j=PadicInt.toZMod (value p (Fin 2) (pt p z) (D i j)):= by
  unfold Esl atZ S
  rw [←mmap_comp,RingHom.comp_assoc,value_on_slice]
  rfl
lemma Esl_digit (b : ℕ) (hb : b < p) (D : Mat (BLoc p)) :
    mmap (PadicInt.toZMod.comp (value p (Fin 2) (ba p b (p-1-b)))) D=Esl p b D:=
  Dty124.matrix_slice_digit p b hb D
lemma Esl_reflected (s : Bool) (D : Mat (BLoc p)) (hR : Ref p s D) (z : ℤ_[p]) :
    Esl p (-1-z) D=(if s then (-1:ZMod p) else 1) • (Esl p z D)ᵀ:= by
  have he:= congrArg (mmap (atZ p z)) hR
  change mmap (atZ p z) (mmap (revLoc p) (S p D))=
    mmap (atZ p z) (eps p s • (S p D)ᵀ) at he
  have h : (atZ p z).comp (revLoc p)=atZ p (-1-z):= by
    rw [atZ,atZ,RingHom.comp_assoc,atVal_rev]
  rw [←mmap_comp,h,mmap_smul,mmap_transpose] at he
  have hs : atZ p z (eps p s)=(if s then (-1:ZMod p) else 1):= by
    cases s <;> simp [eps]
  rw [hs] at he
  exact he
def Shape (D : Mat (BLoc p)) : Prop:=
  (∀ i j m, 1 < weight m→ coeff m (red p (Fin 2) 1 (D i j))=0) ∧
  (∀ j, red p (Fin 2) 1 (D 1 j)=0) ∧ (∀ i, red p (Fin 2) 1 (D i 1)=0)
theorem value_down (a : Fin 2→ℤ_[p]) (x : BLoc p) :
    PadicInt.toZMod (value p (Fin 2) a x) =
       down p ((red p (Fin 2) 1 x).eval (fun i=>PadicInt.toZModPow 1 (a i))):= by
  rw [value_red,down_mod]
end
end Dty27
end

-- AffineSliceShape
section
namespace Dty27
open Matrix Finset MvPolynomial Dty24 Dty51
  Dty1 Dty2 Dty5
  Dty0 Dty3 Dty8 Dty11
  Dty39 Dty46 Dty31 Dty57
  Dty29 Dty6 Dty7
noncomputable section
variable (p : ℕ) [Fact p.Prime]
lemma Esl_shape (D : Mat (BLoc p)) (h : Shape p D) (z : ℤ_[p]) :
    Esl p z D=(Esl p z D 0 0) • E00:= by
  have he (i j : Fin 2) (hh : red p (Fin 2) 1 (D i j)=0) :
      Esl p z D i j=0:= by rw [Esl_val,value_down,hh,map_zero,map_zero]
  ext i j
  fin_cases i <;> fin_cases j
  · change Esl p z D 0 0=Esl p z D 0 0*1
    rw [mul_one]
  · change Esl p z D 0 1=Esl p z D 0 0*0
    rw [mul_zero]
    exact he 0 1 (h.2.2 0)
  · change Esl p z D 1 0=Esl p z D 0 0*0
    rw [mul_zero]
    exact he 1 0 (h.2.1 0)
  · change Esl p z D 1 1=Esl p z D 0 0*0
    rw [mul_zero]
    exact he 1 1 (h.2.1 1)
end
end Dty27
end

-- AffineValueTest
section
namespace Dty27
open Matrix Finset MvPolynomial Dty24 Dty51
  Dty1 Dty2 Dty5
  Dty0 Dty3 Dty8 Dty11
  Dty39 Dty46 Dty31 Dty57
  Dty29 Dty6 Dty7
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem eval_affine_two {R : Type*} [CommRing R] (Q : MvPolynomial (Fin 2) R)
    (h : ∀ m,1 < weight m→ coeff m Q=0) :
    ∃ a b c : R, ∀ x y : R, MvPolynomial.eval ![x,y] Q=a+b*x+c*y:= by
  refine ⟨coeff 0 Q,coeff (Finsupp.single 0 1) Q,coeff (Finsupp.single 1 1) Q,?_⟩
  intro x y
  have he:= congrArg (MvPolynomial.eval (![x,y] : Fin 2→R)) (affine_rep Q h)
  simpa only [Fin.sum_univ_two,map_add,map_mul,eval_X,eval_C,Matrix.cons_val_zero,Matrix.cons_val_one,
    ←add_assoc] using he
theorem slice_affine_value (D : Mat (BLoc p)) (h : Shape p D) :
    ∃ a b : ZMod p, ∀ z : ℤ_[p], Esl p z D 0 0 = a+b*PadicInt.toZMod z:= by
  obtain ⟨a,b,c,hE⟩:= eval_affine_two (red p (Fin 2) 1 (D 0 0)) (h.1 0 0)
  refine ⟨down p a-down p c,down p b-down p c,?_⟩
  intro z
  have hp : (fun i=>PadicInt.toZModPow 1 (pt p z i)) =
      ![PadicInt.toZModPow 1 z,PadicInt.toZModPow 1 (-1-z)]:= by
    funext i
    fin_cases i <;> rfl
  rw [Esl_val,value_down,hp,hE]
  simp only [map_add,map_mul,down_mod p,map_sub,map_neg,map_one]
  ring
end
end Dty27
end

-- AffineTestAlt
section
namespace Dty27
open Matrix Finset MvPolynomial Dty24 Dty51
  Dty1 Dty2 Dty5
  Dty0 Dty3 Dty8 Dty11
  Dty39 Dty46 Dty31 Dty57
  Dty29 Dty6 Dty7
noncomputable section
variable (p : ℕ) [Fact p.Prime]
lemma slope_plain {R : Type*} [CommRing R] (a b : R)
    (h : a+b*(-1)=a+b*0) : b=0:= by
  linear_combination -h
lemma slope_signed {R : Type*} [CommRing R] (a b : R)
    (h : a+b*(-1)=-(a+b*0)) : b=2*a:= by
  linear_combination -h
lemma diag_of_eq {R : Type*} [CommRing R] (A B : Mat R) (c : R)
    (h : A=c • Bᵀ) (i : Fin 2) : A i i=c*B i i:= by
  subst A
  rw [Matrix.smul_apply,Matrix.transpose_apply,smul_eq_mul]
lemma diag_reflect (s : Bool) (D : Mat (BLoc p)) (hr : Ref p s D) :
    Esl p (-1) D 0 0=(if s then (-1:ZMod p) else 1)*Esl p 0 D 0 0:= by
  let rev:= (-1:ℤ_[p])-0
  have hr0 : rev=(-1:ℤ_[p]):= sub_zero _
  have he : Esl p rev D=(if s then (-1:ZMod p) else 1) • (Esl p 0 D)ᵀ:=
    Esl_reflected p s D hr 0
  have hd:= diag_of_eq (Esl p rev D) (Esl p 0 D) (if s then (-1:ZMod p) else 1) he 0
  exact (congrArg (fun z : ℤ_[p]=> Esl p z D 0 0) hr0.symm).trans hd
lemma val_neg1 : PadicInt.toZMod (p:=p) (-1:ℤ_[p])=-1:= by
  rw [map_neg,map_one]
end
end Dty27
end

-- AffineSlice
section
namespace Dty27
open Matrix Finset MvPolynomial Dty24 Dty51
  Dty1 Dty2 Dty5
  Dty0 Dty3 Dty8 Dty11
  Dty39 Dty46 Dty31 Dty57
  Dty29 Dty6 Dty7
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem slice_plain (D : Mat (BLoc p)) (h : Shape p D) (hr : Ref p false D) :
    ∀ z : ℤ_[p], Esl p z D=(Esl p (-1) D 0 0) • E00:= by
  obtain ⟨a,b,hE⟩:= slice_affine_value p D h
  have he0:= (diag_reflect p false D hr)
  have he1 : a+b*(-1)=a+b*0:= by
    rw [hE (-1),hE 0,val_neg1,map_zero] at he0
    simpa only [Bool.false_eq_true,if_false,one_mul] using he0
  have he:= slope_plain a b he1
  intro z
  calc
    Esl p z D = (Esl p z D 0 0) • E00:= Esl_shape p D h z
    _ = _:= by rw [hE z,hE (-1),he,zero_mul,zero_mul]
theorem slice_signed (D : Mat (BLoc p)) (h : Shape p D) (hr : Ref p true D) :
    ∃ g : ZMod p, ∀ z : ℤ_[p], Esl p z D=(g*(2*PadicInt.toZMod z+1)) • E00:= by
  obtain ⟨a,b,hE⟩:= slice_affine_value p D h
  have he0:= (diag_reflect p true D hr)
  have he1 : a+b*(-1)=-(a+b*0):= by
    rw [hE (-1),hE 0,val_neg1,map_zero] at he0
    simpa only [if_true,neg_one_mul] using he0
  have he:= slope_signed a b he1
  refine ⟨a,?_⟩
  intro z
  calc
    Esl p z D = (Esl p z D 0 0) • E00:= Esl_shape p D h z
    _ = _:= by rw [hE z,he]; congr 1; ring
end
end Dty27
end

-- QuadraticResidue
section
namespace Dty108
open Matrix Finset Dty1 Dty2 Dty5
  Dty3 Dty0 Dty10 Dty14
  Dty25 Dty89 Dty37 Dty15
  Dty8 Dty11 Dty77
  Dty68 Dty17 Dty29 Dty7
  Dty31 Dty20
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def Bz (b : ℕ) : ZMod p:= PadicInt.toZMod (bz p b)
def E (b : ℕ) : ZMod p:= Dty66.C5 (Bz p) b
def jump (l : ℤ_[p]) (b : ℕ) : ZMod p:= 5*PadicInt.toZMod l*(b:ZMod p)^3*Bz p (b-1)
lemma red_trans (A : Mat (BLoc p)) : Red0 p Aᵀ=(Red0 p A)ᵀ:= rfl
theorem red_inner (A C : Mat (ULoc p)) (r : ℕ) (hp7 : 7 ≤ p)
    (hA : liftF p A=RF p (p^(r+1))) (hC : liftF p C=RF p (p^r))
    (F K D V W : Mat (BLoc p)) (T : ℕ→Mat (ULoc p))
    (hF : F=prime p (Fin 2)^2 • V) (hK : K=prime p (Fin 2)^2 • W) (b : ℕ) (hb : b < p)
    (x : ZMod p)
    (hD : mmap (PadicInt.toZMod.comp (value p (Fin 2) (ba p b (p-1-b)))) D=x • E00) :
    Red0 p (innerDiff p A C F K D T b) = (x*Bz p b*Bz p (p-1-b)) • E00:= by
  have hbd : p-1-b < p:= by omega
  obtain ⟨hP,hP'⟩:= ax_rez_row p C r b 0 hb hp7 hC
  obtain ⟨hQ,hQ'⟩:= ax_rez_row p A (r+1) (p-1-b) 1 hbd hp7 hA
  rw [inner_drop p A C F K D V W T hF hK b,map_mul,map_mul,red_trans,red_aff,hD]
  rw [inner_project _ _ x hP' hQ',hP,hQ]
  rfl
lemma red_delta_pair (A C : Mat (ULoc p)) (T : ℕ→Mat (ULoc p)) (r b : ℕ)
    (hb0 : 0 < b) (hb : b < p) (hp7 : 7 ≤ p)
    (hA : liftF p A=RF p (p^(r+1))) (hC : liftF p C=RF p (p^r))
    (hp : ∀ b, PL p A b-PL p C b=prime p Unit^(3*(r+1)) • T b)
    (l : ℤ_[p]) (hl : HS p p 2=2*(p:ℤ_[p])*l) (i : Fin 2) :
    (Red0 p (Ap p T i b) 0 0+2*Red0 p (Ap p T i b) 1 0=jump p l b) ∧
    (∀ j,Red0 p (Ap p T i b) j 1=0):= by
  obtain ⟨h0,h1⟩:= prefix_leading_digit p r b hb0 hb hp7 l hl A C (T b) hA hC (hp b)
  rw [ax_delta_rez]
  have h2 : PadicInt.toZMod (2:ℤ_[p])=2:= map_ofNat _ 2
  constructor
  · rw [show (mmap (PadicInt.toZMod.comp (atVal p 0)) (T b)) 0 0=
        PadicInt.toZMod (atVal p 0 (T b 0 0)) from rfl,
      show (mmap (PadicInt.toZMod.comp (atVal p 0)) (T b)) 1 0=
        PadicInt.toZMod (atVal p 0 (T b 1 0)) from rfl,
      ←h2,←map_mul,←map_add,h0]
    have h5 : PadicInt.toZMod (5:ℤ_[p])=5:= map_ofNat _ 5
    simp only [jump,Bz,map_mul,map_pow,map_natCast,h5]
  · intro j
    change PadicInt.toZMod (atVal p 0 (T b j 1))=0
    rw [h1 j,map_zero]
theorem red_edge (A C : Mat (ULoc p)) (T : ℕ→Mat (ULoc p)) (r b : ℕ)
    (hb0 : 0 < b) (hb : b < p) (hp7 : 7 ≤ p)
    (hA : liftF p A=RF p (p^(r+1))) (hC : liftF p C=RF p (p^r))
    (hp : ∀ b, PL p A b-PL p C b=prime p Unit^(3*(r+1)) • T b)
    (l : ℤ_[p]) (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    Red0 p (edgeDiff p A C (Je p) T b) = (jump p l b*E p (p-b)+E p b*jump p l (p-b)) • E00:= by
  have hd0 : 0 < p-b:= by omega
  have hd : p-b < p:= by omega
  obtain ⟨hP,hP'⟩:= ax_rez_all p C r b 0 hb0 hb hp7 hC
  obtain ⟨hQ,hQ'⟩:= ax_rez_all p A (r+1) (p-b) 1 hd0 hd hp7 hA
  obtain ⟨hD,hD'⟩:= red_delta_pair p A C T r b hb0 hb hp7 hA hC hp l hl 0
  obtain ⟨hG,hG'⟩:= red_delta_pair p A C T r (p-b) hd0 hd hp7 hA hC hp l hl 1
  simp only [edgeDiff,map_add,map_mul,red_trans,red_Je]
  rw [edge_project _ _ hD' hQ',edge_project _ _ hP' hG',hD,hQ,hP,hG,←add_smul]
  rfl
end
end Dty108
end

-- LastDigit
section
namespace Dty109
open Matrix Finset Dty1 Dty2 Dty5
  Dty3 Dty0 Dty10 Dty14
  Dty25 Dty89 Dty37 Dty15
  Dty8 Dty11 Dty77
  Dty68 Dty17 Dty29 Dty7
  Dty31 Dty108
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def sg (s : Bool) (b : ℕ) : ZMod p:= if s then (-1)^b else 1
@[simp] lemma red_sgn (s : Bool) (b : ℕ) :
    red0 p (signL p s b)=sg p s b:= by cases s <;> simp [sg,signL]
lemma Red0_smul (c : BLoc p) (M : Mat (BLoc p)) :
    Red0 p (c • M)=red0 p c • Red0 p M:= mmap_smul _ _ _
theorem reduced_core (sgn : Bool) (r : ℕ) (hp7 : 7 ≤ p) (A C : Mat (ULoc p))
    (hA : liftF p A=RF p (p^(r+1))) (hC : liftF p C=RF p (p^r))
    (F K D V W : Mat (BLoc p)) (T : ℕ→Mat (ULoc p))
    (hF : F=prime p (Fin 2)^2 • V) (hK : K=prime p (Fin 2)^2 • W)
    (hp : ∀ b, PL p A b-PL p C b=prime p Unit^(3*(r+1)) • T b)
    (l : ℤ_[p]) (hl : HS p p 2=2*(p:ℤ_[p])*l)
    (x : ℕ→ZMod p) (hD : ∀ b∈range p,
      mmap (PadicInt.toZMod.comp (value p (Fin 2) (ba p b (p-1-b)))) D=x b • E00) :
    Red0 p (coreDiff p sgn A C (Je p) F K D T) =
      ((∑ b∈range p,sg p sgn b*x b*Bz p b*Bz p (p-1-b)) +
      (∑ b∈Ico 1 p,sg p sgn b*((b:ZMod p)⁻¹)^2*
        (jump p l b*E p (p-b)+E p b*jump p l (p-b)))) • E00:= by
  rw [coreDiff,map_add,map_sum,map_sum,add_smul,Finset.sum_smul,Finset.sum_smul]
  congr 1
  · apply sum_congr rfl
    intro b hb
    rw [Red0_smul,red_sgn,red_inner p A C r hp7 hA hC F K D V W T hF hK b
      (mem_range.mp hb) (x b) (hD b hb),smul_smul]
    congr 1
    ring
  · apply sum_congr rfl
    intro b hb
    have h:= mem_Ico.mp hb
    rw [Red0_smul,map_mul,map_pow,red_sgn,red_dBi p b h.1 h.2,
      red_edge p A C T r b h.1 h.2 hp7 hA hC hp l hl,smul_smul]
theorem plain_reduced_zero (r : ℕ) (hp7 : 7 ≤ p) (A C : Mat (ULoc p))
    (hA : liftF p A=RF p (p^(r+1))) (hC : liftF p C=RF p (p^r))
    (F K D V W : Mat (BLoc p)) (T : ℕ→Mat (ULoc p))
    (hF : F=prime p (Fin 2)^2 • V) (hK : K=prime p (Fin 2)^2 • W)
    (hp : ∀ b, PL p A b-PL p C b=prime p Unit^(3*(r+1)) • T b)
    (l : ℤ_[p]) (hl : HS p p 2=2*(p:ℤ_[p])*l)
    (hD : ∀ b∈range p,
      mmap (PadicInt.toZMod.comp (value p (Fin 2) (ba p b (p-1-b)))) D=
        (-5*PadicInt.toZMod l) • E00) :
    Red0 p (coreDiff p false A C (Je p) F K D T)=0:= by
  rw [reduced_core p false r hp7 A C hA hC F K D V W T hF hK hp l hl _ hD]
  simp only [sg,Bool.false_eq_true,if_false,one_mul]
  have hmain : (∑ b∈range p,(-5*PadicInt.toZMod l)*Bz p b*Bz p (p-1-b)) =
      (-5*PadicInt.toZMod l)*Dty66.V (Bz p) p:= by
    rw [Dty66.V,mul_sum]
    apply sum_congr rfl
    intro b hb
    ring
  have hb:= plain_boundary p (Bz p) (PadicInt.toZMod l) hp7
  change (∑ b∈Ico 1 p,((b:ZMod p)⁻¹)^2*
       (jump p l b*E p (p-b)+E p b*jump p l (p-b)))=_ at hb
  rw [hmain,hb]
  simp
theorem signed_reduced_zero (r : ℕ) (hp7 : 7 ≤ p) (ho : Odd p) (A C : Mat (ULoc p))
    (hA : liftF p A=RF p (p^(r+1))) (hC : liftF p C=RF p (p^r))
    (F K D V W : Mat (BLoc p)) (T : ℕ→Mat (ULoc p))
    (hF : F=prime p (Fin 2)^2 • V) (hK : K=prime p (Fin 2)^2 • W)
    (hp : ∀ b, PL p A b-PL p C b=prime p Unit^(3*(r+1)) • T b)
    (l : ℤ_[p]) (hl : HS p p 2=2*(p:ℤ_[p])*l) (γ : ZMod p)
    (hD : ∀ b∈range p,
      mmap (PadicInt.toZMod.comp (value p (Fin 2) (ba p b (p-1-b)))) D=
        (γ*(2*(b:ZMod p)+1)) • E00) :
    Red0 p (coreDiff p true A C (Je p) F K D T)=0:= by
  rw [reduced_core p true r hp7 A C hA hC F K D V W T hF hK hp l hl _ hD]
  simp only [sg,if_true,←mul_assoc]
  rw [signed_inner p (Bz p) γ hp7 ho,signed_boundary p (E p) (jump p l) hp7 ho,add_zero,zero_smul]
end
end Dty109
end

-- CubeAssembly
section
namespace Dty110
open Matrix MvPolynomial Dty24
  Dty1 Dty2 Dty5
  Dty3 Dty0
  Dty25 Dty8 Dty11 Dty88
  Dty77 Dty31 Dty53 Dty52 Dty6
  Dty7
noncomputable section
variable (p : ℕ) [Fact p.Prime]
lemma cancel_matrix (k : ℕ) (A B : Mat (BLoc p))
    (h : prime p (Fin 2)^k • A = prime p (Fin 2)^k • B) : A=B:= by
  ext i j
  apply intoFrac_injective p (Fin 2)
  have he:= congrArg (fun T : Mat (BLoc p)=>intoFrac p (Fin 2) (T i j)) h
  change intoFrac p (Fin 2) (prime p (Fin 2)^k * A i j) =
    intoFrac p (Fin 2) (prime p (Fin 2)^k * B i j) at he
  rw [map_mul,map_mul,frac_prime] at he
  exact mul_left_cancel₀
    (pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero : (p:BFr p)≠0)) he
theorem finish_Kstep (sgn : Bool) (A C : Mat (ULoc p)) (J F K D : Mat (BLoc p))
    (T : ℕ→Mat (ULoc p)) (k : ℕ)
    (hp : ∀ b, PL p A b-PL p C b=prime p Unit^k • T b)
    (hA : ∃ C0 : Mat (ULoc p), A-C=prime p Unit^k • C0)
    (hk : F-K=prime p (Fin 2)^k • D)
    (hJ : MF p (Fin 2) J)
    (hzero : Red0 p (coreDiff p sgn A C J F K D T)=0)
    (hr : ∀ j, ∃ u, (Kstep p sgn J A F-Kstep p sgn J C K) 1 j=locX p (Fin 2) 0^2*u)
    (hc : ∀ i, ∃ u, (Kstep p sgn J A F-Kstep p sgn J C K) i 1=locX p (Fin 2) 1^2*u) :
    ∃ Y : Mat (BLoc p), Kstep p sgn J A F-Kstep p sgn J C K=prime p (Fin 2)^(k+3) • Y ∧
      (∀ i j m, 1 < weight m→ coeff m (red p (Fin 2) 1 (Y i j))=0) ∧
      (∀ j, red p (Fin 2) 1 (Y 1 j)=0) ∧
      (∀ i, red p (Fin 2) 1 (Y i 1)=0):= by
  have hX:= explicit_defect p sgn A C J F K D T k hp hk
  obtain ⟨Z,hZ,hgZ⟩:= block_defect p sgn J F K D A C k hJ hA hk
  have he : coreDiff p sgn A C J F K D T=Z:= cancel_matrix p _ _ _ (hX.symm.trans hZ)
  have hR (i j : Fin 2) : PadicInt.toZModPow 1
      (value p (Fin 2) (fun _=>0) (coreDiff p sgn A C J F K D T i j))=0:= by
    have hv:= congrArg (fun M : Mat (ZMod p)=>M i j) hzero
    change PadicInt.toZMod (value p (Fin 2) (fun _=>0) (coreDiff p sgn A C J F K D T i j))=0 at hv
    exact (d_iff_red p 1 _).mp ((d_iff_zmod p _).mpr hv)
  exact cube_finish p (k+2) _ _ hX (he.symm ▸ hgZ) _ hR hr hc
end
end Dty110
end

-- RealCubeStep
section
namespace Dty95
open Matrix Finset MvPolynomial Dty24
  Dty1 Dty2 Dty5
  Dty3 Dty0 Dty10 Dty14
  Dty25 Dty8 Dty11
  Dty77 Dty31 Dty53 Dty52
  Dty7 Dty17 Dty110 Dty109 Dty29
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem actual_next (sgn : Bool) (r : ℕ) (hp7 : 7 ≤ p) (D : Mat (BLoc p))
    (hK : realK p hp7 sgn false (r+1)-realK p hp7 sgn false r =
      prime p (Fin 2)^(3*(r+1)) • D)
    (l : ℤ_[p]) (hl : HS p p 2=2*(p:ℤ_[p])*l) (g : ZMod p)
    (hD : ∀ b∈range p,
      mmap (PadicInt.toZMod.comp (value p (Fin 2) (ba p b (p-1-b)))) D =
        (if sgn then g*(2*(b:ZMod p)+1) else -5*PadicInt.toZMod l) • E00) :
    ∃ Y : Mat (BLoc p), realK p hp7 sgn false (r+2)-realK p hp7 sgn false (r+1) =
      prime p (Fin 2)^(3*(r+2)) • Y ∧
      (∀ i j m, 1 < weight m→ coeff m (red p (Fin 2) 1 (Y i j))=0) ∧
      (∀ j, red p (Fin 2) 1 (Y 1 j)=0) ∧
      (∀ i, red p (Fin 2) 1 (Y i 1)=0):= by
  let A:= chooseTransfer p hp7 (r+1)
  let C:= chooseTransfer p hp7 r
  let F:= realK p hp7 sgn false (r+1)
  let K:= realK p hp7 sgn false r
  let k:= 3*(r+1)
  have hA : liftF p A=RF p (p^(r+1)):= chooseTransfer_eq p hp7 _
  have hC : liftF p C=RF p (p^r):= chooseTransfer_eq p hp7 _
  have hT : ∃ E0, A-C=prime p Unit^k • E0:= real_increment p hp7 r
  have hs (b : ℕ):= prefix_defect p A C b k hT
  choose T hPT hGT using hs
  obtain ⟨V,hV,hGV⟩:= realK_p2 p hp7 sgn false (r+1)
  obtain ⟨W,hW,hGW⟩:= realK_p2 p hp7 sgn false r
  have h0 : Red0 p (coreDiff p sgn A C (Je p) F K D T)=0:= by
    cases sgn
    · exact plain_reduced_zero p r hp7 A C hA hC F K D V W T hV hW hPT l hl
        (by simpa using hD)
    · have ho : Odd p:= (Fact.out:p.Prime).odd_of_ne_two (by omega)
      exact signed_reduced_zero p r hp7 ho A C hA hC F K D V W T hV hW hPT l hl g
        (by simpa using hD)
  have hr (j : Fin 2) :
    ∃ u, (Kstep p sgn (Je p) A F-Kstep p sgn (Je p) C K) 1 j=locX p (Fin 2) 0^2*u:=
    dvd_sub ((realK_axis p hp7 sgn false (r+2)).1 j)
      ((realK_axis p hp7 sgn false (r+1)).1 j)
  have hc (i : Fin 2) :
    ∃ u, (Kstep p sgn (Je p) A F-Kstep p sgn (Je p) C K) i 1=locX p (Fin 2) 1^2*u:=
    dvd_sub ((realK_axis p hp7 sgn false (r+2)).2 i)
      ((realK_axis p hp7 sgn false (r+1)).2 i)
  have h:= finish_Kstep p sgn A C (Je p) F K D T k hPT hT hK (J_good p false) h0 hr hc
  have hk : k+3=3*(r+2):= by dsimp [k]; omega
  obtain ⟨Y,hY,ha,hb,hc'⟩:= h
  refine ⟨Y,?_,ha,hb,hc'⟩
  change Kstep p sgn (Je p) A F-Kstep p sgn (Je p) C K=_
  rw [←hk]
  exact hY
end
end Dty95
end

-- SignedTower
section
namespace Dty96
open Matrix Finset MvPolynomial Dty24 Dty51
  Dty1 Dty2 Dty5
  Dty0 Dty3 Dty8 Dty11
  Dty39 Dty31 Dty57 Dty27 Dty17
  Dty52 Dty53 Dty45 Dty125
  Dty43 Dty95 Dty6 Dty7 Dty29
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem good_same (x : BLoc p) (hx : Good p (Fin 2) x) (a b : Fin 2→ℤ_[p]) :
    PadicInt.toZMod (value p (Fin 2) a x)=PadicInt.toZMod (value p (Fin 2) b x):= by
  have hA:= value_reads_good p (Fin 2) x hx a
  have hB:= value_reads_good p (Fin 2) x hx b
  have he:= congrArg (MvPolynomial.eval (fun _ : Fin 2=> (0 : ZMod (p^1)))) (hA.symm.trans hB)
  have h : PadicInt.toZModPow 1 (value p (Fin 2) a x)=
      PadicInt.toZModPow 1 (value p (Fin 2) b x):= by
    simpa only [MvPolynomial.eval_C] using he
  rw [←down_mod p,←down_mod p,h]
lemma base_shape (X D : Mat (BLoc p)) (hD : MF p (Fin 2) D)
    (h : X=prime p (Fin 2)^2 • D)
    (hr : ∀ j, locX p (Fin 2) 0^2 ∣ X 1 j)
    (hc : ∀ i, locX p (Fin 2) 1^2 ∣ X i 1) : Shape p D:= by
  have he (i j a : Fin 2) (hh : locX p (Fin 2) a^2 ∣ X i j) :
      red p (Fin 2) 1 (D i j)=0:= by
    obtain ⟨u,hu⟩:= hh
    obtain ⟨v,hv⟩:= peel_keep_factor p (Fin 2) 2 2 a (X i j) (D i j) u
      (congrArg (fun T : Mat (BLoc p)=>T i j) h) hu
    have H:= value_reads_good p (Fin 2) (D i j) (hD i j) (fun _=>0)
    have hz : value p (Fin 2) (fun _=>0) (D i j)=0:= by simp [hv,locX]
    rw [hz,map_zero,map_zero] at H
    exact H
  refine ⟨?_,fun j=>he 1 j 0 (hr j),fun i=>he i 1 1 (hc i)⟩
  intro i j m hm
  exact leading_good p (Fin 2) 0 (hD i j) (by simp) m (by omega)
theorem Ref_sub (s : Bool) (A B : Mat (BLoc p)) (ha : Ref p s A) (hb : Ref p s B) :
    Ref p s (A-B):= by
  unfold Ref at *
  rw [map_sub,map_sub,ha,hb,transpose_sub,smul_sub]
lemma Ref_quot (s : Bool) (X D : Mat (BLoc p)) (k : ℕ)
    (hX : X=prime p (Fin 2)^k • D) (hR : Ref p s X) : Ref p s D:=
  refl_normalized p k X D (eps p s) hX hR
theorem signed_base (hp7 : 7 ≤ p) :
    ∃ Y, realK p hp7 true false 1-realK p hp7 true false 0 =
      prime p (Fin 2)^3 • Y ∧ Shape p Y:= by
  let X:= realK p hp7 true false 1
  obtain ⟨D,hD,hgD⟩:= realK_p2 p hp7 true false 1
  have hX : X=prime p (Fin 2)^2 • D:= hD
  have hR : Ref p true D:= Ref_quot p true X D 2 hX (realK_reflect p hp7 true false 1)
  have haxis:= realK_axis p hp7 true false 1
  have hshape:= base_shape p X D hgD hX haxis.1 haxis.2
  have hsame (a b : ℤ_[p]) (i j : Fin 2) :
      Esl p a D i j=Esl p b D i j:= by
    rw [Esl_val,Esl_val]
    exact good_same p (D i j) (hgD i j) _ _
  have hv : Esl p 0 D 0 0=0:= by
    have hh : Esl p (-1) D 0 0= -Esl p 0 D 0 0:= by
      simpa only [if_true,neg_one_mul] using diag_reflect p true D hR
    rw [hsame (-1) 0 0 0] at hh
    have hh2 : (2:ZMod p)*Esl p 0 D 0 0=0:= by linear_combination hh
    exact (Dty68.twoUnit p hp7).mul_right_eq_zero.mp hh2
  have hzero' : Esl p 0 D=0:= by simp [Esl_shape p D hshape 0,hv]
  have hz (i j : Fin 2) :
      PadicInt.toZModPow 1 (value p (Fin 2) (fun _=>0) (D i j))=0:= by
    have he:= congrArg (fun M : Mat (ZMod p)=>M i j) hzero'
    have hr : PadicInt.toZMod (value p (Fin 2) (pt p 0) (D i j))=0:= by
      simpa only [Esl_val,Matrix.zero_apply] using he
    have hs:= good_same p (D i j) (hgD i j) (fun _=>0) (pt p 0)
    apply (down p).injective
    rw [down_mod,map_zero]
    exact hs.trans hr
  obtain ⟨Y,hY,h1,h2,h3⟩:= cube_finish p 2 X D hX hgD (fun _=>0) hz haxis.1 haxis.2
  refine ⟨Y,?_,⟨h1,h2,h3⟩⟩
  change X-0=_
  rw [sub_zero]
  exact hY
theorem signed_all (hp7 : 7 ≤ p) (r : ℕ) :
    ∃ D, realK p hp7 true false (r+1)-realK p hp7 true false r =
      prime p (Fin 2)^(3*(r+1)) • D ∧ Shape p D:= by
  induction r with
  | zero=> exact signed_base p hp7
  | succ r ih=>
    obtain ⟨D,hD,hshape⟩:= ih
    have hR:= Ref_sub p true _ _ (realK_reflect p hp7 true false (r+1))
      (realK_reflect p hp7 true false r)
    have hdR:= Ref_quot p true _ D (3*(r+1)) hD hR
    obtain ⟨g,hg⟩:= slice_signed p D hshape hdR
    obtain ⟨l,hl⟩:= lambda_exists p hp7
    have hh (b : ℕ) (hb : b∈range p) :
      mmap (PadicInt.toZMod.comp (value p (Fin 2) (ba p b (p-1-b)))) D=
        (if true then g*(2*(b:ZMod p)+1) else -5*PadicInt.toZMod l) • E00:= by
      rw [Esl_digit p b (mem_range.mp hb),hg (b:ℤ_[p]),map_natCast]
      rfl
    obtain ⟨Y,hY,h1,h2,h3⟩:= actual_next p true r hp7 D hD l hl g hh
    exact ⟨Y,hY,⟨h1,h2,h3⟩⟩
end
end Dty96
end

-- DeformedBlocks
section
namespace Dty90
open Dty0 Matrix
noncomputable section
variable {F : Type*} [Field F]
def impulse (J : Mat F) (u : F) : Mat F:= 1 - (u/(1+4*u)) • J
def impulseAt (J : Mat F) (h x : F) : Mat F:= impulse J (h/x^4)
def deform (J : Mat F) (h t : F) : ℕ→ Mat F
  | 0=> 1
  | n+1=> step (t+n) * (if n=0 then 1 else impulseAt J h (t+n)) *
      deform J h t n
theorem deform_add (J : Mat F) (h t : F) (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    deform J h t (a+b) =
      deform J h (t+a) b * impulseAt J h (t+a) * deform J h t a:= by
  obtain ⟨k,rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  clear hb
  induction k with
  | zero=> simp [deform,show a≠0 by omega]
  | succ k ih=>
    have he : a+(k+1+1)=a+(k+1)+1:= by omega
    rw [he]
    simp only [deform, if_neg (by omega : a+(k+1)≠0),
      if_neg (by omega : k+1≠0)] at ih ⊢
    rw [ih]
    push_cast
    simp only [add_assoc,mul_assoc]
theorem deform_blocksAt (J : Mat F) (h t : F) (q p : ℕ) (hq : 0<q) :
    deform J h t (q*p) =
    roll (fun i=>deform J h (t+(q*i:ℕ)) q *
      (if i=0 then 1 else impulseAt J h (t+(q*i:ℕ)))) p:= by
  induction p with
  | zero=> simp [deform]
  | succ k ih=>
    by_cases hk : k=0
    · subst k
      simp
    rw [Nat.mul_succ,deform_add J h t (q*k) q (Nat.mul_pos hq (by omega)) hq,
      roll_succ,if_neg hk,ih]
end
end Dty90
end

-- GroupedJets
section
namespace Dty40
open Matrix Finset Dty26 Dty56 Dty0
  Dty90 Dty41 Dty22
noncomputable section
variable {F : Type*} [Field F] [CharZero F]
def vjet (W u : F) (J : Mat F) : Jet F:=
  ⟨1,(-u) • J,(4*u^2/(1+4*W*u)) • J⟩
theorem vjet_exact (W u : F) (J : Mat F) (h : 1+4*W*u≠0) :
    horner W (vjet W u J)=impulse J (W*u):= by
  have h' : 1+4*(W*u)=1+4*W*u:= by ring
  have he : W*(-u)+W^2*(4*u^2/(1+4*W*u))=-(W*u/(1+4*W*u)):= by
    have hh : 1+W*u*4≠0:= by convert h using 1 <;> ring
    field_simp [h,hh]
    <;> ring
  unfold horner vjet impulse
  rw [h',smul_smul,smul_smul,add_assoc,←add_smul,he,sub_eq_add_neg,←neg_smul]
theorem vjet_scale (W u c : F) (J : Mat F) :
    reparam c (vjet (c*W) u J)=vjet W (c*u) J:= by
  unfold reparam vjet
  simp only [Jet.mk.injEq,smul_smul,true_and]
  constructor
  · simp [mul_neg,neg_mul]
  · have e : (1+4*(c*W)*u)=(1+4*W*(c*u)):= by ring
    rw [e]
    rw [mul_div_assoc]
    congr 1 <;> ring
def vFac (J : Mat F) (h W t : F) (i : ℕ) : Jet F:=
  mulJet W (jconst (num (t+i))) (if i=0 then jone else vjet W (h/(t+i)^4) J)
def rawJ (J : Mat F) (h W t : F) (n : ℕ) : Jet F:= rollJet W (vFac J h W t) n
theorem raw_a (J : Mat F) (h W t : F) (n : ℕ) :
    (rawJ J h W t n).a=roll (fun i=>num (t+i)) n:= by
  unfold rawJ
  rw [rollJet_a]
  apply roll_congr
  intro i hi
  by_cases he : i=0 <;> simp [vFac,he,vjet,jone,jconst,mulJet]
@[simp] lemma rollJet_nil (W : F) (f : ℕ→Jet F) : rollJet W f 0=jone:= rfl
lemma raw_succ (J : Mat F) (h W t : F) (n : ℕ) :
    rawJ J h W t (n+1)=mulJet W (vFac J h W t n) (rawJ J h W t n):= rfl
@[simp] lemma raw_nil (J : Mat F) (h W t : F) : rawJ J h W t 0=jone:= rfl
theorem raw_add (J : Mat F) (h W t : F) (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    rawJ J h W t (a+b) =
      mulJet W (mulJet W (rawJ J h W (t+a) b) (vjet W (h/(t+a)^4) J)) (rawJ J h W t a):= by
  obtain ⟨n,rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  clear hb
  induction n with
  | zero=>
    rw [raw_succ J h W t a,raw_succ J h W (t+a) 0]
    simp only [vFac,if_neg (by omega : a≠0),if_true,if_pos rfl, Nat.cast_zero,add_zero,
      raw_nil,mul_jone]
  | succ n ih=>
    have he : a+(n+1+1)=a+(n+1)+1:= by omega
    rw [he,raw_succ J h W t (a+(n+1)),ih,raw_succ J h W (t+a) (n+1)]
    simp only [vFac,if_neg (by omega : a+(n+1)≠0),if_neg (by omega : n+1≠0)]
    push_cast
    simp only [add_assoc,jet_assoc]
theorem raw_blocksAt (J : Mat F) (h W t : F) (q n : ℕ) (hq : 0<q) :
    rawJ J h W t (q*n) =
      rollJet W (fun i=>mulJet W (rawJ J h W (t+(q*i:ℕ)) q)
        (if i=0 then jone else vjet W (h/(t+(q*i:ℕ))^4) J)) n:= by
  induction n with
  | zero=> simp
  | succ n ih=>
    by_cases hn : n=0
    · subst n
      rw [Nat.mul_one,rollJet]
      simp only [Nat.mul_zero,Nat.cast_zero,add_zero,if_true,if_pos rfl,rollJet_nil,mul_jone]
    rw [Nat.mul_succ,raw_add J h W t (q*n) q (Nat.mul_pos hq (by omega)) hq,ih,rollJet,if_neg hn]
theorem raw_rescale (J : Mat F) (h c W t : F) (q : ℕ) :
    rawJ J (c*h) W t q=reparam c (rawJ J h (c*W) t q):= by
  unfold rawJ
  rw [←rollJet_reparam]
  apply rollJet_congr
  intro i hi
  rw [vFac,vFac,←reparam_mul]
  have hA : reparam c (jconst (num (t+i)))=jconst (num (t+i)):= by simp [jconst,reparam]
  rw [hA]
  by_cases h0 : i=0
  · rw [if_pos h0,if_pos h0]
    simp [reparam,jone]
  · rw [if_neg h0,if_neg h0,vjet_scale,mul_div_assoc]
def dn (q : ℕ) (z : F) : F:=
  (q:F)^2*∏ j∈range (q-1),((q:F)*z+j+1)^2
def jReg (J : Mat F) (q : ℕ) (z W : F) : Jet F:=
  sJet ((dn q z)⁻¹) (rawJ J ((q:F)^4) W ((q:F)*z) q)
lemma jReg_a (J : Mat F) (q : ℕ) (z W : F) : (jReg J q z W).a=reg q z:= by
  unfold jReg
  simp [sJet,raw_a,dn,reg]
end
end Dty40
end

-- NormalizedJets
section
namespace Dty97
open Matrix Finset Dty26 Dty56 Dty0
  Dty40 Dty41
noncomputable section
variable {F : Type*} [Field F] [CharZero F]
theorem prod_interior_digits {M : Type*} [CommMonoid M] (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (f : ℕ→M) (h0 : f 0=1) :
    (∏ i∈Ico 1 (p*q),f i)=(∏ b∈range p,∏ j∈Ico 1 q,f (q*b+j))*
      ∏ b∈Ico 1 p,f (q*b):= by
  exact sum_interior_digits p q hp hq (R:=Additive M) (fun i=>Additive.ofMul (f i)) h0
def uDen (p : ℕ) (z : F) : F:= ∏ i∈Ico 1 p,((p:F)*z+i)^2
lemma dn_interval (q : ℕ) (z : F) :
    dn q z=(q:F)^2*∏ i∈Ico 1 q,((q:F)*z+i)^2:= by
  rw [dn,prod_Ico_eq_prod_range]
  congr 1
  apply prod_congr rfl
  intro i _
  push_cast
  ring
theorem dn_split (p q : ℕ) (hp : 0<p) (hq : 0<q) (z : F) :
    dn (q*p) z=((p:F)^2*uDen p z)*∏ b∈range p,dn q ((p:F)*z+b):= by
  let f (i : ℕ) : F:= if i=0 then 1 else (((q*p:ℕ):F)*z+i)^2
  have h:= prod_interior_digits p q hp hq f (by simp [f])
  rw [Nat.mul_comm p q] at h
  have hX (b : ℕ) (hb : b∈range p) :
      (∏ j∈Ico 1 q,f (q*b+j))=∏ j∈Ico 1 q,((q:F)*((p:F)*z+b)+j)^2:= by
    apply prod_congr rfl
    intro j hj
    unfold f
    rw [if_neg (by have:= mem_Ico.mp hj; omega)]
    push_cast
    ring
  have hY : (∏ b∈Ico 1 p,f (q*b))=((q:F)^2)^(p-1)*uDen p z:= by
    unfold uDen
    have he : (∏ b∈Ico 1 p,(q:F)^2)=((q:F)^2)^(p-1):= by rw [prod_const,Nat.card_Ico]
    rw [←he,←prod_mul_distrib]
    apply prod_congr rfl
    intro b hb
    unfold f
    rw [if_neg (Nat.mul_ne_zero (by omega) (by have:= mem_Ico.mp hb; omega))]
    push_cast
    ring
  have hL : (∏ i∈Ico 1 (q*p),f i)=∏ i∈Ico 1 (q*p),(((q*p:ℕ):F)*z+i)^2:= by
    apply prod_congr rfl
    intro i hi
    simp [f,if_neg (by have:= mem_Ico.mp hi; omega : i≠0)]
  rw [hL,hY,prod_congr rfl hX] at h
  rw [dn_interval,h]
  simp_rw [dn_interval q]
  rw [prod_mul_distrib,prod_const,card_range]
  have hc : ((q:F)^2)^p=(q:F)^2*((q:F)^2)^(p-1):= by
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤p)]
  rw [hc]
  push_cast
  ring
lemma reparam_sJet (c a : F) (x : Jet F) : reparam c (sJet a x)=sJet a (reparam c x):= by
  simp only [reparam,sJet,smul_smul,mul_comm c a,mul_comm (c^2) a]
def boundJ (J : Mat F) (p b : ℕ) (W z : F) : Jet F:=
  if b=0 then jone else vjet W ((((p:F)*z+b)^4)⁻¹) J
theorem raw_block_scale (J : Mat F) (p q : ℕ) (hq : 0<q) (z W : F) :
    rawJ J (((q*p:ℕ):F)^4) W (((q*p:ℕ):F)*z) (q*p) =
      reparam ((p:F)^4) (rollJet ((p:F)^4*W) (fun b=>
        mulJet ((p:F)^4*W) (rawJ J ((q:F)^4) ((p:F)^4*W) ((q:F)*((p:F)*z+b)) q)
          (boundJ J p b ((p:F)^4*W) z)) p):= by
  rw [raw_blocksAt J _ _ _ q p hq,←rollJet_reparam]
  apply rollJet_congr
  intro b hb
  have ht : (((q*p:ℕ):F)*z+(q*b:ℕ))=(q:F)*((p:F)*z+b):= by push_cast; ring
  have hh : (((q*p:ℕ):F)^4)=((p:F)^4)*((q:F)^4):= by push_cast; ring
  rw [ht,hh,raw_rescale,←reparam_mul]
  congr 1
  unfold boundJ
  by_cases h0 : b=0
  · rw [if_pos h0,if_pos h0]
    simp [reparam,jone]
  · rw [if_neg h0,if_neg h0,vjet_scale]
    congr 1
    have hq' : (q:F)^4≠0:= pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    rw [mul_pow,mul_comm ((p:F)^4) ((q:F)^4),mul_div_mul_left _ _ hq',div_eq_mul_inv]
theorem normalized_split (J : Mat F) (p q : ℕ) (hp : 0<p) (hq : 0<q) (z W : F)
    (hU : ((p:F)^2*uDen p z)≠0)
    (hD : ∀ b∈range p,dn q ((p:F)*z+b)≠0) :
    jReg J (q*p) z W =
      sJet (((p:F)^2*uDen p z)⁻¹)
        (reparam ((p:F)^4) (rollJet ((p:F)^4*W) (fun b=>
          mulJet ((p:F)^4*W) (jReg J q ((p:F)*z+b) ((p:F)^4*W))
            (boundJ J p b ((p:F)^4*W) z)) p)):= by
  rw [jReg,raw_block_scale J p q hq,dn_split p q hp hq]
  have he : rollJet ((p:F)^4*W) (fun b=>
          mulJet ((p:F)^4*W) (jReg J q ((p:F)*z+b) ((p:F)^4*W))
            (boundJ J p b ((p:F)^4*W) z)) p =
      sJet ((∏ b∈range p,dn q ((p:F)*z+b))⁻¹) (rollJet ((p:F)^4*W) (fun b=>
        mulJet ((p:F)^4*W) (rawJ J ((q:F)^4) ((p:F)^4*W) ((q:F)*((p:F)*z+b)) q)
          (boundJ J p b ((p:F)^4*W) z)) p):= by
    simp_rw [jReg,jet_scale_left]
    rw [rollJet_scale,Finset.prod_inv_distrib]
  rw [he,reparam_sJet,_root_.mul_inv_rev]
  simp only [sJet,smul_smul,mul_comm ((∏ b∈range p,dn q ((p:F)*z+b))⁻¹)]
end
end Dty97
end

-- KernelPair
section
namespace Dty111
open Finset Matrix Dty0 Dty22 Dty16
noncomputable section
theorem roll_add {M : Type*} [Monoid M] (f : ℕ→M) (a b : ℕ) :
    roll f (a+b)=roll (fun i=> f (a+i)) b*roll f a:= by
  induction b with
  | zero=> simp
  | succ b ih=> rw [Nat.add_succ,roll_succ,ih,roll_succ,mul_assoc]
variable {F : Type*} [Field F] [CharZero F]
theorem raw_reflect_pair (q i : ℕ) (hi : i≤q) (z : F) :
    (roll (fun j=> num ((q:F)*z+j)) i)ᵀ *
      roll (fun j=> num ((q:F)*(-1-z)+j)) (q-i) =
        (roll (fun j=> num ((q:F)*z+j)) q)ᵀ:= by
  have hraw : roll (fun j=> num ((q:F)*(-1-z)+j)) (q-i) =
    (roll (fun j=> num ((q:F)*z+((i+j:ℕ):F))) (q-i))ᵀ:= by
    rw [roll_reflect]
    apply roll_congr
    intro j hj
    have ht : ((i+(q-i-1-j:ℕ):ℕ):F)=(q:F)-1-(j:F):= by
      rw [show i+(q-i-1-j:ℕ)=q-1-j by omega,
        Nat.cast_sub (by omega : j≤q-1),Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
    rw [ht,←numerator_dual]
    congr 1
    ring
  rw [hraw,←transpose_mul]
  have h:= roll_add (fun j : ℕ=> num ((q:F)*z+j)) i (q-i)
  rw [Nat.add_sub_cancel' hi] at h
  rw [h]
theorem reflected_den_product (q i : ℕ) (hi : 0 < i) (hiq : i < q) (z : F) :
    (∏ j∈range i,((q:F)*z+j+1)^2) *
      (∏ j∈range (q-i),((q:F)*(-1-z)+j+1)^2) =
    ((q:F)*z+i)^2 * (∏ j∈range (q-1),((q:F)*z+j+1)^2):= by
  let f : ℕ→F:= fun j=>((q:F)*z+j+1)^2
  have hr : (∏ j∈range (q-i),((q:F)*(-1-z)+j+1)^2) =
      ∏ j∈range (q-i),f (i-1+j):= by
    refine prod_bij (fun j _=> q-i-1-j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_range] at hj ⊢
      omega
    · intro a ha b hb e
      rw [mem_range] at ha hb
      omega
    · intro j hj
      rw [mem_range] at hj
      exact ⟨q-i-1-j,mem_range.mpr (by omega),by omega⟩
    · intro j hj
      have hj':= mem_range.mp hj
      have ht : ((i-1+(q-i-1-j):ℕ):F)= (q:F)-2-(j:F):= by
        rw [show i-1+(q-i-1-j)=q-2-j by omega,
          Nat.cast_sub (by omega : j≤q-2),Nat.cast_sub (by omega : 2≤q),Nat.cast_ofNat]
      unfold f
      rw [ht,show (q:F)*(-1-z)+j+1=-((q:F)*z+((q:F)-2-j)+1) by ring,neg_sq]
  rw [hr]
  have hrest : (∏ j∈range (q-i),f (i-1+j)) =
      f (i-1) * ∏ j∈range (q-1-i),f (i+j):= by
    have hq : q-i=(q-1-i)+1:= by omega
    rw [hq,prod_range_succ']
    simp only [add_zero]
    rw [mul_comm _ (f (i-1))]
    apply congrArg (fun x : F=> f (i-1) * x)
    apply prod_congr rfl
    intro j _
    rw [show i-1+(j+1)=i+j by omega]
  have hfull : (∏ j∈range (q-1),f j)=
      (∏ j∈range i,f j)*(∏ j∈range (q-1-i),f (i+j)):= by
    nth_rw 1 [show q-1=i+(q-1-i) by omega]
    rw [prod_range_add]
  have hi' : f (i-1)=((q:F)*z+i)^2:= by
    unfold f
    rw [add_assoc,Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one,sub_add_cancel]
  change (∏ j∈range i,f j)*_ = _*(∏ j∈range (q-1),f j)
  rw [hrest,hfull,hi']
  ac_rfl
theorem head_reflect_pair (q i : ℕ) (hi : 0 < i) (hiq : i < q) (z : F)
    (h : (q:F)*z+i ≠ 0) :
    (head q i z)ᵀ*(head q (q-i) (-1-z)) =
      (((q:F)/((q:F)*z+i))^2) • (reg q z)ᵀ:= by
  unfold head reg
  rw [trans_num,trans_num,transpose_smul,transpose_smul,
    smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,raw_reflect_pair q i (by omega) z]
  congr 1
  have hp (a b : F) : a⁻¹*b⁻¹=(a*b)⁻¹:= by
    by_cases ha : a=0
    · simp [ha]
    by_cases hb : b=0
    · simp [hb]
    field_simp
  rw [hp,reflected_den_product q i hi hiq z,div_pow]
  let A : F:= ∏ j∈range (q-1),((q:F)*z+j+1)^2
  change (((q:F)*z+i)^2*A)⁻¹ = (q:F)^2/((q:F)*z+i)^2 * ((q:F)^2*A)⁻¹
  by_cases ha : A=0
  · simp [ha]
  have hq : (q:F)≠0:= Nat.cast_ne_zero.mpr (by omega)
  field_simp [hq,h,ha]
theorem K_add (J J' : Mat F) (q : ℕ) (z w : F) :
    K false J q z w + K false J' q z w = K false (J+J') q z w:= by
  unfold K
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [term, Matrix.mul_add,Matrix.add_mul,smul_add]
theorem twin (J J' : Mat F) (hc : J+J'=(5:F) • 1) (q : ℕ) (z : F)
    (h : ∀ i∈Ico 1 q,(q:F)*z+i≠0) :
    K false J q z (-1-z)+K false J' q z (-1-z) =
       (5*(∑ i∈Ico 1 q,((q:F)/((q:F)*z+i))^4)) • (reg q z)ᵀ:= by
  rw [K_add,hc,K,mul_sum,sum_smul]
  apply sum_congr rfl
  intro i hi
  obtain ⟨h1,h2⟩:= mem_Ico.mp hi
  simp only [term,mask,Bool.false_eq_true,if_false,one_mul,
    mul_smul_comm,mul_one,smul_mul_assoc]
  rw [head_reflect_pair q i (by omega) h2 z (h i hi),smul_smul,smul_smul]
  congr 1
  ring
end
end Dty111
end

-- JetDerivative
section
namespace Dty98
open Matrix Finset Dty26 Dty56 Dty0
  Dty22 Dty41 Dty16 Dty111 Dty40
noncomputable section
variable {F : Type*} [Field F] [CharZero F]
def rawLeft (q : ℕ) (z : F) (i : ℕ) : Mat F:=
  roll (fun j=>num ((q:F)*z+j)) i
def rawRight (q : ℕ) (z : F) (i : ℕ) : Mat F:=
  roll (fun j=>num ((q:F)*z+((i+j:ℕ):F))) (q-i)
theorem reflected_right (q i : ℕ) (hi : i ≤ q) (z : F) :
    rawLeft q (-1-z) (q-i)=(rawRight q z i)ᵀ:= by
  unfold rawLeft rawRight
  rw [roll_reflect]
  apply roll_congr
  intro j hj
  have ht : ((i+(q-i-1-j:ℕ):ℕ):F)=(q:F)-1-(j:F):= by
    rw [show i+(q-i-1-j:ℕ)=q-1-j by omega,
      Nat.cast_sub (by omega : j ≤ q-1), Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  rw [ht,←numerator_dual]
  congr 1
  ring
theorem vFac_a (J : Mat F) (h W t : F) (i : ℕ) :
    (vFac J h W t i).a=num (t+i):= by
  by_cases hi : i=0 <;> simp [vFac,hi,jconst,vjet,jone,mulJet]
lemma vFac_b_pos (J : Mat F) (h W t : F) (i : ℕ) (hi : 0 < i) :
    (vFac J h W t i).b=num (t+i)*((-h/(t+i)^4) • J):= by
  simp [vFac,if_neg (by omega : i≠0),jconst,vjet,mulJet]
  rw [neg_div,neg_smul]
lemma vFac_b_zero (J : Mat F) (h W t : F) : (vFac J h W t 0).b=0:= by
  simp [vFac,jone,jconst,mulJet]
theorem raw_b (J : Mat F) (q : ℕ) (hq : 0<q) (z W : F) :
    (rawJ J ((q:F)^4) W ((q:F)*z) q).b=
      ∑ i∈Ico 1 q,(-((q:F)^4/((q:F)*z+i)^4)) • (rawRight q z i * J * rawLeft q z i):= by
  unfold rawJ
  rw [rollJet_b,range_interior q hq]
  simp only [vFac_a,vFac_b_zero,mul_zero,zero_mul,zero_add]
  apply sum_congr rfl
  intro i hi
  have hi':= mem_Ico.mp hi
  rw [vFac_b_pos J _ _ _ i (by omega)]
  unfold rawRight rawLeft
  have ht : q-i=(q-1-i)+1:= by omega
  rw [ht,roll_head]
  push_cast
  simp only [Nat.cast_zero,add_zero,Matrix.mul_assoc,neg_div,Matrix.mul_smul,
    Matrix.smul_mul]
  congr 1
  ring
theorem linear_term (J : Mat F) (hJ : Jᵀ=J) (q i : ℕ) (z : F) (hi : 0 < i) (hiq : i < q)
    (h : (q:F)*z+i≠0) :
    ((dn q z)⁻¹*(-((q:F)^4/((q:F)*z+i)^4))) •
      (rawRight q z i*J*rawLeft q z i) = -(term false J q z (-1-z) i)ᵀ:= by
  have hq : (q:F)≠0:= Nat.cast_ne_zero.mpr (by omega)
  let d : F:= ∏ j∈range (q-1),((q:F)*z+j+1)^2
  rw [term,mask]
  simp only [Bool.false_eq_true,if_false,one_mul]
  rw [transpose_smul,transpose_mul,transpose_mul,transpose_transpose,hJ]
  unfold head
  rw [trans_num,trans_num]
  let a : F:= ∏ j∈range i,((q:F)*z+j+1)^2
  let b : F:= ∏ j∈range (q-i),((q:F)*(-1-z)+j+1)^2
  change _ = -(((q:F)/((q:F)*z+i))^2 •
    ((b⁻¹ • rawLeft q (-1-z) (q-i))ᵀ * (J * (a⁻¹ • rawLeft q z i))))
  rw [transpose_smul,reflected_right q i (by omega) z,transpose_transpose]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.mul_assoc,←neg_smul]
  congr 1
  rw [dn,div_pow]
  have hD:= reflected_den_product (F:=F) q i hi hiq z
  change a*b=((q:F)*z+i)^2*d at hD
  change ((((q:F)^2*d)⁻¹)*(-((q:F)^4/((q:F)*z+i)^4))) =
    -(((q:F)^2/((q:F)*z+i)^2)*(a⁻¹*b⁻¹))
  rw [←_root_.mul_inv_rev b a,mul_comm b a,hD]
  by_cases hd : d=0
  · simp [hd]
  · field_simp [hq,h,hd]
    <;> ring
theorem jReg_b (J : Mat F) (hJ : Jᵀ=J) (q : ℕ) (z W : F) (hq : 0 < q)
    (hz : ∀ i∈Ico 1 q,(q:F)*z+i≠0) :
    (jReg J q z W).b=-(K false J q z (-1-z))ᵀ:= by
  simp only [jReg,sJet]
  rw [raw_b J q hq z W,smul_sum, K,transpose_sum,←sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  rw [smul_smul]
  exact linear_term J hJ q i z (mem_Ico.mp hi).1 (mem_Ico.mp hi).2 (hz i hi)
end
end Dty98
end

-- NumericJets
section
namespace Dty47
open Matrix Finset Dty26 Dty56 Dty0
  Dty3 Dty10 Dty14 Dty5
  Dty9 Dty38 Dty40 Dty97
  Dty98 Dty23 Dty12 Dty17
  Dty6 Dty7 Dty2 Dty11
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def fJ : Mat ℚ_[p]:= !![4,-2;-2,1]
def defJ (r : ℕ) (z W : ℤ_[p]) : Jet ℚ_[p]:=
  jReg (fJ p) (p^r) (ip p z) (ip p W)
def digU (z : ℤ_[p]) : ℤ_[p]:= ∏ i∈Ico 1 p,((p:ℤ_[p])*z+i)^2
lemma digU_unit (z : ℤ_[p]) : IsUnit (digU p z):= by
  unfold digU
  apply IsUnit.prod_iff.mpr
  intro i hi
  have h:= mem_Ico.mp hi
  apply IsUnit.pow
  simpa only [pow_one] using unit_add p 1 i (by decide) (Nat.not_dvd_of_pos_of_lt h.1 h.2) z
lemma digU_cast (z : ℤ_[p]) : ip p (digU p z)=uDen p (ip p z):= by
  simp only [digU,uDen,map_prod,map_add,map_mul,map_pow,map_natCast]
lemma digU_inv (z : ℤ_[p]) : ∃ v : ℤ_[p], digU p z*v=1:= by
  obtain ⟨u,hu⟩:= digU_unit p z
  refine ⟨(↑u⁻¹:ℤ_[p]),?_⟩
  rw [←hu,Units.mul_inv]
lemma JI_parts (A : Jet ℚ_[p])
    (ha : ∃ L : Mat ℤ_[p], A.a=mmap (ip p) L)
    (hb : ∃ L : Mat ℤ_[p], A.b=mmap (ip p) L)
    (hc : ∃ L : Mat ℤ_[p], A.c=mmap (ip p) L) : JI p A:= by
  obtain ⟨a,ha⟩:= ha
  obtain ⟨b,hb⟩:= hb
  obtain ⟨c,hc⟩:= hc
  refine ⟨⟨a,b,c⟩,?_⟩
  cases A
  simpa only [jmap,Jet.mk.injEq] using And.intro ha (And.intro hb hc)
lemma JI_a (r : ℕ) (z W : ℤ_[p]) (hp7 : 7≤p) :
    ∃ L : Mat ℤ_[p], (defJ p r z W).a=mmap (ip p) L:= by
  rw [defJ,jReg_a]
  refine ⟨mmap (Dty5.atVal p z) (chooseTransfer p hp7 r),?_⟩
  rw [←mmap_comp]
  exact (eval_power p r z _ (chooseTransfer_eq p hp7 r)).symm
lemma fJ_symm : (fJ p)ᵀ=fJ p:= by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl
lemma JI_b (r : ℕ) (z W : ℤ_[p]) (hp7 : 7≤p) :
    ∃ L : Mat ℤ_[p], (defJ p r z W).b=mmap (ip p) L:= by
  have hp:= pow_pos (Fact.out:p.Prime).pos r
  have hD (i : ℕ) (hi : i∈Ico 1 (p^r)) :
      ((p^r:ℕ):ℚ_[p])*ip p z+i≠0:= pow_den_ne p r i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2 z
  rw [defJ,jReg_b (fJ p) (fJ_symm p) _ _ _ hp hD]
  have he:= eval_realK p hp7 false true r z (-1-z)
  have hcast : ip p (-1-z)=-1-ip p z:= by simp
  rw [hcast] at he
  have he' : evBmat p z (-1-z) (realK p hp7 false true r)=
      Dty16.K false (fJ p) (p^r) (ip p z) (-1-ip p z):= he
  rw [←he',evBmat,evB,mmap_comp]
  refine ⟨- (mmap (value p (Fin 2) (pair p z (-1-z))) (realK p hp7 false true r))ᵀ,?_⟩
  rw [map_neg,mmap_transpose]
lemma dn_nz (r : ℕ) (z : ℤ_[p]) : dn (p^r) (ip p z)≠0:= by
  rw [dn_interval]
  apply mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out:p.Prime).ne_zero)))
  apply prod_ne_zero_iff.mpr
  intro b hb
  exact pow_ne_zero _ (pow_den_ne p r b (mem_Ico.mp hb).1 (mem_Ico.mp hb).2 z)
theorem num_split (r : ℕ) (z W : ℤ_[p]) :
    defJ p (r+1) z W=
      sJet (((p:ℚ_[p])^2*ip p (digU p z))⁻¹)
        (reparam ((p:ℚ_[p])^4) (rollJet (ip p ((p:ℤ_[p])^4*W)) (fun i=>
          mulJet (ip p ((p:ℤ_[p])^4*W))
            (defJ p r ((p:ℤ_[p])*z+i) ((p:ℤ_[p])^4*W))
            (boundJ (fJ p) p i (ip p ((p:ℤ_[p])^4*W)) (ip p z))) p)):= by
  unfold defJ
  have h:= normalized_split (fJ p) p (p^r) (Fact.out:p.Prime).pos
    (pow_pos (Fact.out:p.Prime).pos _) (ip p z) (ip p W)
  rw [pow_succ,digU_cast]
  simp only [map_mul,map_pow,map_natCast,map_add]
  apply h
  · rw [←digU_cast]
    apply mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero))
    exact (digU_unit p z).map (ip p) |>.ne_zero
  · intro b hb
    simpa only [map_mul,map_natCast,map_add] using dn_nz p r ((p:ℤ_[p])*z+b)
theorem bound_integral (z W : ℤ_[p]) (b : ℕ) (hb : b<p) :
    JI p (boundJ (fJ p) p b (ip p ((p:ℤ_[p])^4*W)) (ip p z)):= by
  unfold boundJ
  by_cases h0 : b=0
  · rw [if_pos h0]
    exact ⟨jone,by simp [jmap,jone]⟩
  · rw [if_neg h0]
    have hunit:= unit_add p 1 b (by decide)
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) hb) z
    have hu : IsUnit (((p:ℤ_[p])*z+b)^4):= by simpa only [pow_one] using hunit.pow 4
    obtain ⟨u,hu⟩:= inv_unit p _ hu
    rw [map_pow,map_add,map_mul,map_natCast,map_natCast] at hu
    rw [hu]
    let w:= (p:ℤ_[p])^4*W
    have hw : PadicInt.toZMod w=0:= by
      simp [w, ZMod.natCast_self]
    have hn : IsUnit ((1:ℤ_[p])+4*w*u):= by
      apply field_unit p
      intro hd
      have he:= (d_iff_zmod p _).mp (by simpa [D] using hd)
      have h4 : (PadicInt.toZMod (4:ℤ_[p]))=4:= map_ofNat _ 4
      rw [map_add,map_one,map_mul,map_mul,hw,h4,mul_zero,zero_mul,add_zero] at he
      exact one_ne_zero he
    obtain ⟨v,hv⟩:= inv_unit p _ hn
    let J : Mat ℤ_[p]:= mmap (value p (Fin 2) (pair p 0 0)) (Jf p)
    have hJ : mmap (ip p) J=fJ p:= by
      dsimp only [J]
      rw [←mmap_comp]
      exact evB_matProj p true 0 0
    refine ⟨⟨1,-u • J,(4*u^2*v) • J⟩,?_⟩
    have h4 : (ip p (4:ℤ_[p]))=4:= map_ofNat _ 4
    change vjet (ip p w) (ip p u) (fJ p)=_
    simp only [vjet,jmap,map_one,mmap_smul,map_neg,map_mul,map_pow,h4,hJ,Jet.mk.injEq,true_and]
    rw [div_eq_mul_inv,←hv]
    simp only [map_add,map_one,map_mul,map_pow,map_natCast,h4,w]
theorem lift_defJ (hp7 : 7≤p) (r : ℕ) (z W : ℤ_[p]) : JI p (defJ p r z W):= by
  induction r generalizing z W with
  | zero=>
    have he : defJ p 0 z W=jconst (num (ip p z)):= by simp [defJ,jReg,dn,rawJ,rollJet,vFac,jone,jconst,mulJet,sJet]
    rw [he]
    refine ⟨jconst (nMat z),?_⟩
    simp only [jmap,jconst,mmap_nMat,map_zero]
    rfl
  | succ r ih=>
    let w:= (p:ℤ_[p])^4*W
    apply JI_parts p _
    · exact JI_a p (r+1) z W hp7
    · exact JI_b p (r+1) z W hp7
    · have he (b : ℕ) : JI p (defJ p r ((p:ℤ_[p])*z+b) w):= ih _ _
      let f (b : ℕ) : Jet ℚ_[p]:=
        if b<p then mulJet (ip p w) (defJ p r ((p:ℤ_[p])*z+b) w)
            (boundJ (fJ p) p b (ip p w) (ip p z)) else jone
      have hh (b : ℕ) : JI p (f b):= by
        unfold f
        split_ifs with h
        · exact jmp p w _ _ (he b) (bound_integral p z W b h)
        · exact ⟨jone,by simp [jmap,jone]⟩
      choose L hL using hh
      have hroll : rollJet (ip p w) (fun b=>mulJet (ip p w) (defJ p r ((p:ℤ_[p])*z+b) w)
          (boundJ (fJ p) p b (ip p w) (ip p z))) p = jmap (ip p) (rollJet w L p):= by
        rw [jmap_roll]
        apply rollJet_congr
        intro b hb
        simpa [f,if_pos hb] using hL b
      obtain ⟨v,hv⟩:= digU_inv p z
      have hU:= eq_inv_of_mul_eq_one_right (show ip p (digU p z)*ip p v=1 by rw [←map_mul,hv,map_one])
      refine ⟨(v*(p:ℤ_[p])^6) • (rollJet w L p).c,?_⟩
      rw [num_split p r z W]
      change (sJet _ (reparam _ (rollJet (ip p w) _ p))).c=_
      rw [hroll]
      simp only [sJet,reparam,jmap,smul_smul,mmap_smul,map_mul,map_pow,map_natCast,_root_.mul_inv_rev,hU]
      congr 1
      have hp : (p:ℚ_[p])≠0:= Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
      field_simp [hp] <;> ring
end
end Dty47
end

-- KnownAlt
section
namespace SisterSteps.AltA208675
open Finset
theorem alt_pascal (N : ℕ) (f : ℕ→ ℤ) :
    ∑ i ∈ range (N + 2), (-1 : ℤ) ^ i * ((N + 1).choose i : ℤ) * f i =
      ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) * (f i - f (i + 1)):= by
  have hA : ∑ i ∈ range (N + 2), (-1 : ℤ) ^ i * (N.choose i : ℤ) * f i =
      ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) * f i:= by
    rw [sum_range_succ (n:= N + 1), Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul,
      add_zero]
  have hB:= sum_range_succ' (fun i=> (-1 : ℤ) ^ i * (N.choose i : ℤ) * f i) (N + 1)
  have hC:= sum_range_succ' (fun i=> (-1 : ℤ) ^ i * ((N + 1).choose i : ℤ) * f i) (N + 1)
  simp only [Nat.choose_succ_succ', Nat.cast_add, Nat.choose_zero_right, pow_zero,
    Nat.cast_one, one_mul] at hB hC
  rw [hC]
  have hD : ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) * (f i - f (i + 1)) =
      ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) * f i +
        ∑ i ∈ range (N + 1), (-1 : ℤ) ^ (i + 1) * (N.choose i : ℤ) * f (i + 1):= by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hD, ← hA, hB]
  have hE : ∀ i ∈ range (N + 1),
      (-1 : ℤ) ^ (i + 1) * ((N.choose i : ℤ) + (N.choose (i + 1) : ℤ)) * f (i + 1) =
        (-1 : ℤ) ^ (i + 1) * (N.choose (i + 1) : ℤ) * f (i + 1) +
          (-1 : ℤ) ^ (i + 1) * (N.choose i : ℤ) * f (i + 1):= by
    intro i _
    ring
  rw [sum_congr rfl hE, sum_add_distrib]
  ring
theorem fd (M n N : ℕ) :
    ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) * ((M + (N - i)).choose (n + N) : ℤ) =
      (M.choose n : ℤ):= by
  induction N with
  | zero=> simp
  | succ N ih=>
    rw [alt_pascal N (fun i=> ((M + (N + 1 - i)).choose (n + (N + 1)) : ℤ)), ← ih]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ N:= Nat.lt_succ_iff.mp (mem_range.mp hi)
    have e1 : M + (N + 1 - i) = (M + (N - i)) + 1:= by omega
    have e2 : M + (N + 1 - (i + 1)) = M + (N - i):= by omega
    have e3 : n + (N + 1) = (n + N) + 1:= by omega
    rw [e1, e2, e3, Nat.choose_succ_succ', Nat.cast_add]
    ring
theorem choose_swap (n i a : ℕ) :
    n.choose i * (n - i).choose a = n.choose a * (n - a).choose i:= by
  by_cases h : i + a ≤ n
  · have h1:= Nat.choose_mul (n:= n) (k:= i + a) (s:= i) (by omega)
    have h2:= Nat.choose_mul (n:= n) (k:= i + a) (s:= a) (by omega)
    rw [show i + a - i = a by omega] at h1
    rw [show i + a - a = i by omega] at h2
    rw [← h1, ← h2, Nat.choose_symm_add]
  · rw [not_le] at h
    have hl : n.choose i * (n - i).choose a = 0:= by
      rcases le_or_gt i n with hi | hi
      · rw [Nat.choose_eq_zero_of_lt (show n - i < a by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt hi, zero_mul]
    have hr : n.choose a * (n - a).choose i = 0:= by
      rcases le_or_gt a n with ha | ha
      · rw [Nat.choose_eq_zero_of_lt (show n - a < i by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt ha, zero_mul]
    rw [hl, hr]
theorem alt_eq_mid (n : ℕ) :
    ∑ i ∈ range (n + 1), (-1 : ℤ) ^ i * ((n + 1 - 1).choose i : ℤ) *
        ((2 * (n + 1) - i - 1).choose (n + 1 - i) : ℤ) ^ 2 =
      ∑ a ∈ range (n + 1), (n.choose a : ℤ) * ((n + 1).choose (a + 1) : ℤ) *
        ((n + a + 1).choose a : ℤ):= by
  have hsq : ∀ i ∈ range (n + 1), (-1 : ℤ) ^ i * ((n + 1 - 1).choose i : ℤ) *
      ((2 * (n + 1) - i - 1).choose (n + 1 - i) : ℤ) ^ 2 =
      ∑ a ∈ range (n + 1), (n.choose a : ℤ) * ((n + 1).choose (a + 1) : ℤ) *
        ((-1 : ℤ) ^ i * ((n - a).choose i : ℤ) * ((2 * n + 1 - i).choose n : ℤ)):= by
    intro i hi
    have hi' : i ≤ n:= Nat.lt_succ_iff.mp (mem_range.mp hi)
    have e1 : (2 * (n + 1) - i - 1).choose (n + 1 - i) = (2 * n + 1 - i).choose n:= by
      rw [show 2 * (n + 1) - i - 1 = 2 * n + 1 - i by omega]
      exact Nat.choose_symm_of_eq_add (by omega)
    have e2 : ((2 * n + 1 - i).choose n : ℤ) =
        ∑ a ∈ range (n + 1), ((n - i).choose a : ℤ) * ((n + 1).choose (n - a) : ℤ):= by
      rw [show 2 * n + 1 - i = (n - i) + (n + 1) by omega, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y=> (n - i).choose x * (n + 1).choose y)]
      push_cast
      rfl
    have hX : (-1 : ℤ) ^ i * ((n.choose i : ℕ) : ℤ) * (((2 * n + 1 - i).choose n : ℕ) : ℤ) ^ 2 =
        ∑ a ∈ range (n + 1), (-1 : ℤ) ^ i * (n.choose i : ℤ) * ((2 * n + 1 - i).choose n : ℤ) *
          (((n - i).choose a : ℤ) * ((n + 1).choose (n - a) : ℤ)):= by
      rw [← mul_sum, ← e2]; ring
    rw [Nat.add_sub_cancel, e1, hX]
    apply sum_congr rfl
    intro a ha
    have ha' : a ≤ n:= Nat.lt_succ_iff.mp (mem_range.mp ha)
    have hs : (n + 1).choose (n - a) = (n + 1).choose (a + 1):=
      Nat.choose_symm_of_eq_add (by omega)
    have hw : ((n.choose i : ℕ) : ℤ) * ((n - i).choose a : ℤ) =
        (n.choose a : ℤ) * ((n - a).choose i : ℤ):= by
      exact_mod_cast choose_swap n i a
    rw [hs]
    linear_combination ((-1 : ℤ) ^ i * ((2 * n + 1 - i).choose n : ℤ) *
      ((n + 1).choose (a + 1) : ℤ)) * hw
  rw [sum_congr rfl hsq, sum_comm]
  apply sum_congr rfl
  intro a ha
  have ha' : a ≤ n:= Nat.lt_succ_iff.mp (mem_range.mp ha)
  rw [← mul_sum]
  congr 1
  have hsub : range (n - a + 1) ⊆ range (n + 1):= by
    intro x hx
    simp only [mem_range] at hx ⊢
    omega
  rw [← sum_subset hsub (fun i _ hi=> by
    have : n - a < i:= by simpa using hi
    rw [Nat.choose_eq_zero_of_lt this]; simp)]
  rw [← fd (n + a + 1) a (n - a)]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n - a:= Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [show n + a + 1 + (n - a - i) = 2 * n + 1 - i by omega, show a + (n - a) = n by omega]
theorem key (n b : ℕ) :
    (n.choose (b + 1) : ℤ) * ((n + b + 1).choose b : ℤ) =
      (n.choose b : ℤ) * (((n + b + 1).choose (b + 1) : ℤ) - ((n + b + 1).choose b : ℤ)):= by
  have hb : (b : ℤ) + 1 ≠ 0:= by positivity
  apply mul_right_cancel₀ hb
  rcases le_or_gt b n with h | h
  · have h1 : (n.choose (b + 1) : ℤ) * ((b : ℤ) + 1) = (n.choose b : ℤ) * ((n : ℤ) - b):= by
      have:= Nat.choose_succ_right_eq n b
      have hc : ((n - b : ℕ) : ℤ) = (n : ℤ) - b:= by push_cast [Nat.cast_sub h]; ring
      rw [← hc]
      exact_mod_cast this
    have h2 : ((n + b + 1).choose (b + 1) : ℤ) * ((b : ℤ) + 1) =
        ((n + b + 1).choose b : ℤ) * ((n : ℤ) + 1):= by
      have:= Nat.choose_succ_right_eq (n + b + 1) b
      rw [show n + b + 1 - b = n + 1 by omega] at this
      exact_mod_cast this
    linear_combination ((n + b + 1).choose b : ℤ) * h1 - (n.choose b : ℤ) * h2
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show n < b + 1 by omega)]
    simp
theorem tele (n m : ℕ) :
    ∑ a ∈ range (m + 1), ((n.choose a : ℤ) * ((n + 1).choose (a + 1) : ℤ) *
        ((n + a + 1).choose a : ℤ) -
      ((n + 1).choose a : ℤ) * (n.choose a : ℤ) * ((n + a).choose a : ℤ)) =
      (n.choose (m + 1) : ℤ) * (n.choose m : ℤ) * ((n + m + 1).choose m : ℤ):= by
  induction m with
  | zero=> simp
  | succ m ih=>
    rw [sum_range_succ, ih]
    have hk:= key n m
    have p1 : ((n + 1).choose (m + 1 + 1) : ℤ) = (n.choose (m + 1) : ℤ) + (n.choose (m + 2) : ℤ):= by
      rw [Nat.choose_succ_succ', Nat.cast_add]
    have p2 : ((n + 1).choose (m + 1) : ℤ) = (n.choose m : ℤ) + (n.choose (m + 1) : ℤ):= by
      rw [Nat.choose_succ_succ', Nat.cast_add]
    have p3 : ((n + m + 1 + 1).choose (m + 1) : ℤ) =
        ((n + m + 1).choose m : ℤ) + ((n + m + 1).choose (m + 1) : ℤ):= by
      rw [Nat.choose_succ_succ', Nat.cast_add]
    have e4 : n + (m + 1) + 1 = n + m + 1 + 1:= by ring
    have e5 : n + (m + 1) = n + m + 1:= by ring
    rw [e4, e5, p1, p2, p3]
    linear_combination (n.choose (m + 1) : ℤ) * hk
theorem alt_eq_succ (n : ℕ) :
    ∑ i ∈ range (n + 1), (-1 : ℤ) ^ i * ((n + 1 - 1).choose i : ℤ) *
        ((2 * (n + 1) - i - 1).choose (n + 1 - i) : ℤ) ^ 2 =
      ((∑ j ∈ range (n + 1 + 1), (n + 1).choose j * (n + 1 - 1).choose j *
        (n + 1 + j - 1).choose j : ℕ) : ℤ):= by
  rw [alt_eq_mid]
  have ht:= tele n n
  rw [Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, sum_sub_distrib, sub_eq_zero] at ht
  rw [ht, Nat.add_sub_cancel]
  push_cast
  conv_rhs=> rw [sum_range_succ]
  simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro j _
  rw [show n + 1 + j - 1 = n + j by omega]
theorem alt_eq_A208675 (k : ℕ) (hk : 0 < k) :
    ∑ i ∈ range k, (-1 : ℤ) ^ i * ((k - 1).choose i : ℤ) * ((2 * k - i - 1).choose (k - i) : ℤ) ^ 2 =
      ((∑ j ∈ range (k + 1), k.choose j * (k - 1).choose j * (k + j - 1).choose j : ℕ) : ℤ):= by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1:= ⟨k - 1, by omega⟩
  exact alt_eq_succ n
end SisterSteps.AltA208675
namespace Dty28
open Finset Dty44
end Dty28
end

-- TailArithmetic
section
namespace Dty61
open Finset Dty9 Dty12 Dty15 Dty6
  Dty82 Dty50 Dty7 Dty19
noncomputable section
variable (p : ℕ) [Fact p.Prime]
lemma sp_add {k : ℕ} {x y : ℚ_[p]} (hx : SP p k x) (hy : SP p k y) : SP p k (x+y):= by
  obtain ⟨u,rfl⟩:= hx
  obtain ⟨v,rfl⟩:= hy
  exact ⟨u+v,by rw [map_add,mul_add]⟩
lemma sp_sub {k : ℕ} {x y : ℚ_[p]} (hx : SP p k x) (hy : SP p k y) : SP p k (x-y):= by
  obtain ⟨u,rfl⟩:= hx
  obtain ⟨v,rfl⟩:= hy
  exact ⟨u-v,by rw [map_sub,mul_sub]⟩
lemma sp_mul {k m : ℕ} {x y : ℚ_[p]} (hx : SP p k x) (hy : SP p m y) : SP p (k+m) (x*y):= by
  obtain ⟨u,rfl⟩:= hx
  obtain ⟨v,rfl⟩:= hy
  exact ⟨u*v,by rw [map_mul,pow_add]; ring⟩
lemma sp_mp {k : ℕ} {x y : ℤ_[p]} (h : D p k (x-y)) :
    SP p k (ip p x-ip p y):= by
  obtain ⟨u,hu⟩:= h
  refine ⟨u,?_⟩
  have hr:= congrArg (ip p) hu
  simpa only [map_sub,map_mul,map_pow,map_natCast] using hr
lemma take_div (r s u : ℕ) (hu : ¬p∣u) (x : ℚ_[p]) (hx : SP p (r+s) x) :
    SP p r (x/((p^s*u:ℕ):ℚ_[p])):= by
  obtain ⟨a,ha⟩:= hx
  obtain ⟨v,hv⟩:= inv_unit p (u:ℤ_[p]) (unit_nat p u hu)
  refine ⟨a*v,?_⟩
  rw [ha,Nat.cast_mul,Nat.cast_pow,pow_add,map_mul,←hv,map_natCast]
  have hh : (p:ℚ_[p])^r*(p:ℚ_[p])^s*ip p a=(p:ℚ_[p])^s*((p:ℚ_[p])^r*ip p a):= by ring
  rw [hh,mul_div_mul_left _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero)),
    div_eq_mul_inv,mul_assoc]
def czQ (n : ℕ) : ℚ_[p]:= ip p (cz p n)
def divTail (r a : ℕ) : ℚ_[p]:=
  (czQ p (p^r*a)-czQ p a)/(a:ℚ_[p])
theorem power_depth (hp7 : 7≤p) (r s u : ℕ) :
    SP p (3*(r+s+1)) (czQ p (p^(r+1)*(p^s*u))-czQ p (p^r*(p^s*u))):= by
  have h:= (power_gain p u (r+s) hp7).2.2
  have hs : p^(r+1)*(p^s*u)=p^(r+s+1)*u:= by
    rw [←mul_assoc,←pow_add,show r+1+s=r+s+1 by omega]
  have hr : p^r*(p^s*u)=p^(r+s)*u:= by rw [←mul_assoc,←pow_add]
  rw [hs,hr,czQ,czQ]
  exact sp_mp p h
theorem tail_step (hp7 : 7≤p) (r a : ℕ) :
    SP p (3*(r+1)) (divTail p (r+1) a-divTail p r a):= by
  by_cases h0 : a=0
  · exact ⟨0,by simp [h0,divTail]⟩
  obtain ⟨s,u,hu,ha⟩:= Dty42.fact_nonzero p a (Nat.pos_of_ne_zero h0)
  have hdepth:= power_depth p hp7 r s u
  have hg:= sp_mono p (3*(r+1)+s) _ (by omega) _ hdepth
  have hh:= take_div p (3*(r+1)) s u hu _ hg
  rw [divTail,divTail,←sub_div]
  rw [show czQ p (p^(r+1)*a)-czQ p a-(czQ p (p^r*a)-czQ p a)=
    czQ p (p^(r+1)*a)-czQ p (p^r*a) by ring,ha]
  exact hh
theorem tail_integral (hp7 : 7≤p) (r a : ℕ) : SP p 0 (divTail p r a):= by
  induction r with
  | zero=> exact ⟨0,by simp [divTail]⟩
  | succ r ih=>
    have h:= sp_mono p 0 _ (Nat.zero_le _) _ (tail_step p hp7 r a)
    simpa only [sub_add_cancel] using sp_add p h ih
theorem tail_product (hp7 : 7≤p) (r a b : ℕ) :
    SP p (3*(r+1))
      (divTail p (r+1) a*divTail p (r+1) b-divTail p r a*divTail p r b):= by
  have ha:= sp_mul p (tail_step p hp7 r a) (tail_integral p hp7 (r+1) b)
  have hb:= sp_mul p (tail_integral p hp7 r a) (tail_step p hp7 r b)
  rw [add_zero] at ha
  rw [zero_add] at hb
  have h:= sp_add p ha hb
  convert h using 1
  ring
theorem correction (r s u v n : ℕ) (hu : ¬p∣u) (hv : ¬p∣v)
    (hi : p^s*u+p^s*v=p^r*n) (x : ℚ_[p]) (hx : SP p (3*s) x) :
    let i:= ((p^s*u:ℕ):ℚ_[p])
    let j:= ((p^s*v:ℕ):ℚ_[p])
    SP p (3*r) (((p:ℚ_[p])^r)^2*x*((i*j)⁻¹+(i^2)⁻¹)):= by
  obtain ⟨w,hw⟩:= hx
  obtain ⟨U,hU⟩:= inv_unit p (u:ℤ_[p]) (unit_nat p u hu)
  obtain ⟨V,hV⟩:= inv_unit p (v:ℤ_[p]) (unit_nat p v hv)
  rw [map_natCast] at hU hV
  have hp0 : (p:ℚ_[p])≠0:= Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
  have hu0 : (u:ℚ_[p])≠0:= by exact_mod_cast (fun h=>hu (h.symm ▸ dvd_zero p) : u≠0)
  have hv0 : (v:ℚ_[p])≠0:= by exact_mod_cast (fun h=>hv (h.symm ▸ dvd_zero p) : v≠0)
  let i : ℚ_[p]:= ((p^s*u:ℕ):ℚ_[p])
  let j : ℚ_[p]:= ((p^s*v:ℕ):ℚ_[p])
  have h0 : i≠0:= by dsimp [i]; push_cast; exact mul_ne_zero (pow_ne_zero _ hp0) hu0
  have h1 : j≠0:= by dsimp [j]; push_cast; exact mul_ne_zero (pow_ne_zero _ hp0) hv0
  have he : i+j=(p:ℚ_[p])^r*n:= by
    have hh:= congrArg (fun n : ℕ=> (n:ℚ_[p])) hi
    simpa only [i,j,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using hh
  refine ⟨(n:ℤ_[p])*w*U^2*V,?_⟩
  change ((p:ℚ_[p])^r)^2*x*((i*j)⁻¹+(i^2)⁻¹)=_
  have ht : (i*j)⁻¹+(i^2)⁻¹=(i+j)/(i^2*j):= by field_simp [h0,h1] <;> ring
  rw [ht,he,hw,map_mul,map_mul,map_mul,map_pow,map_natCast,←hU,←hV]
  dsimp only [i,j]
  push_cast
  field_simp [hp0,hu0,hv0]
  simp only [←pow_mul, Nat.mul_comm 3 s]
  ring
end
end Dty61
end

-- OrdinaryNumeric
section
namespace Dty78
open Matrix Finset Dty0 Dty3 Dty1
  Dty2 Dty5 Dty8 Dty11
  Dty9 Dty38 Dty47 Dty57 Dty17
  Dty27 Dty12 Dty23 Dty61 Dty26
  Dty98 Dty16 Dty111 Dty22 Dty40
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def reflectE (z : ℤ_[p]) : Mat (BLoc p)→+* Mat ℚ_[p]:= evBmat p z (-1-z)
def kPlain (hp7 : 7 ≤ p) (r : ℕ) (z : ℤ_[p]) : Mat ℚ_[p]:=
  (reflectE p z (realK p hp7 false false r))ᵀ
def regulator (r : ℕ) (z : ℤ_[p]) : Mat ℚ_[p]:= reg (p^r) (ip p z)
def compensation (r : ℕ) (z : ℤ_[p]) : Mat ℚ_[p]:=
  (5*H p r z) • regulator p r z
lemma reflectE_comp (z : ℤ_[p]) (D : Mat (BLoc p)) :
    reflectE p z D = mmap (evQ p z) (S p D):= by
  unfold reflectE evBmat evB S
  rw [←mmap_comp,evQ,RingHom.comp_assoc,value_on_slice]
  rfl
lemma prime_witness (D : Mat (BLoc p)) (z : ℤ_[p]) (k : ℕ) :
    reflectE p z (prime p (Fin 2)^k • D)=
      (p:ℚ_[p])^k • mmap (ip p) (mmap (value p (Fin 2) (pt p z)) D):= by
  unfold reflectE evBmat
  rw [mmap_smul,evB_prime,evB,mmap_comp]
  rfl
theorem plain_gain_to_MP (hp7 : 7≤p) (r k : ℕ) (D : Mat (BLoc p))
    (h : realK p hp7 false false (r+1)-realK p hp7 false false r =
        prime p (Fin 2)^k • D) (z : ℤ_[p]) :
    MP p k (kPlain p hp7 (r+1) z-kPlain p hp7 r z):= by
  refine ⟨(mmap (value p (Fin 2) (pt p z)) D)ᵀ,?_⟩
  have he:= congrArg (fun T : Mat (BLoc p)=> (reflectE p z T)ᵀ) h
  change (reflectE p z (_-_))ᵀ=(reflectE p z (prime p (Fin 2)^k • D))ᵀ at he
  rw [map_sub,transpose_sub,prime_witness,transpose_smul,←mmap_transpose] at he
  exact he
theorem regulator_integral (hp7 : 7≤p) (r : ℕ) (z : ℤ_[p]) :
    MP p 0 (regulator p r z):= by
  obtain ⟨D,hD⟩:= JI_a p r z 0 hp7
  refine ⟨D,?_⟩
  rw [pow_zero,one_smul]
  simpa only [defJ,jReg_a,regulator] using hD
lemma scaleSP (k m : ℕ) {a : ℚ_[p]} {A : Mat ℚ_[p]} (h : SP p k a) (hA : MP p m A) :
    MP p (k+m) (a • A):= by
  obtain ⟨x,rfl⟩:= h
  obtain ⟨D,rfl⟩:= hA
  refine ⟨x • D,?_⟩
  rw [mmap_smul,pow_add,smul_smul,smul_smul]
  congr 1
  ring
lemma addsum (X Y : Mat ℚ_[p]) : X - (X+Y) = -Y:= by abel
theorem firstJet (hp7 : 7≤p) (r : ℕ) (z W : ℤ_[p]) :
    (defJ p r z W).b = kPlain p hp7 r z - compensation p r z:= by
  let e : Mat ℚ_[p]:= !![1,2;2,4]
  let f : Mat ℚ_[p]:= fJ p
  have hf : e+f=(5:ℚ_[p]) • 1:= by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [e,f,fJ,Matrix.one_apply]
  let q:= p^r
  have hb : ∀ i∈Ico 1 q,((q:ℕ):ℚ_[p])*ip p z+i≠0:= by
    intro i hi
    exact pow_den_ne p r i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2 z
  have hz : ip p (-1-z)=-1-ip p z:= by simp
  have he:= eval_realK p hp7 false false r z (-1-z)
  change reflectE p z (realK p hp7 false false r) = K false e q (ip p z) (ip p (-1-z)) at he
  rw [hz] at he
  have ht0:= twin e f hf q (ip p z) hb
  rw [←he] at ht0
  have ht:= congrArg Matrix.transpose ht0
  rw [transpose_add,transpose_smul,transpose_transpose] at ht
  change kPlain p hp7 r z+(K false f q (ip p z) (-1-ip p z))ᵀ=compensation p r z at ht
  rw [defJ,jReg_b (fJ p) (fJ_symm p) q _ _ (pow_pos (Fact.out:p.Prime).pos r) hb,←ht]
  exact (addsum p _ _).symm
lemma score_comp_smul_diff {F : Type*} [CommRing F] (a b : F) (A B : Mat F) :
    a • A-b • B=(a-b) • A+b • (A-B):= by
  rw [sub_smul,smul_sub]
  abel
lemma times_five (k : ℕ) {x : ℚ_[p]} (h : SP p k x) : SP p k (5*x):= by
  obtain ⟨u,rfl⟩:= h
  refine ⟨5*u,?_⟩
  have hm : ip p (5:ℤ_[p])=5:= map_ofNat _ 5
  rw [map_mul,hm]
  ring
theorem compensation_gain (hp7 : 7≤p) (r : ℕ) (z : ℤ_[p])
    (hT : MP p (3*(r+1)) (regulator p (r+1) z-regulator p r z)) :
    MP p (3*(r+1)+1) (compensation p (r+1) z-compensation p r z):= by
  have hH:= times_five p _ (H_diff p r z)
  have hH0:= times_five p _ (H_integral p r z)
  rw [compensation,compensation,score_comp_smul_diff,←mul_sub]
  apply addMP p
  · have h:= scaleSP p _ _ hH (regulator_integral p hp7 (r+1) z)
    exact weakenMP p _ _ _ (by omega) h
  · have h:= scaleSP p _ _ hH0 hT
    exact weakenMP p _ _ _ (by omega) h
end
end Dty78
end

-- EndpointScore
section
namespace Dty69
open Matrix Dty0 Dty3 Dty10
  Dty22 Dty61 Dty9 Dty33
  Dty44 Dty15 Dty36 Dty75
  Dty50 Dty7
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def score {R : Type*} [CommRing R] (A : Mat R) : R:= A 0 0+2*A 0 1
lemma score_map {R S : Type*} [CommRing R] [CommRing S] (f : R→+* S) (A : Mat R) :
    score (mmap f A)=f (score A):= by simp [score,mmap,map_ofNat]
lemma score_vec {R : Type*} [CommRing R] (A : Mat R) :
    (A.mulVec ![1,2]) 0 = score A:= by
  simp [score,Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm]
theorem terminal_plain (q : ℕ) (hq : 0<q) :
    score (reg q (-1:ℚ_[p]))=5*czQ p q:= by
  let B : ℕ→ℚ_[p]:= fun i=>ip p (BP p i)
  have hrec : ∀ n:ℕ, ((n:ℚ_[p])+1)^2*B (n+1) =
      (11*(n:ℚ_[p])*((n:ℚ_[p])+1)+3)*B n+(n:ℚ_[p])^2*state B n 1:= BP_rec p
  have hst : state B 0=![1,0]:= by
    ext i
    fin_cases i <;> simp [B,state,BP_zero]
  have ha : (reg q (0:ℚ_[p])).mulVec ![1,0] = state B q:= by
    have he:= reg_act B hrec q 0 hq
    simpa only [Nat.cast_zero,zero_add,one_pow,one_smul,Nat.mul_zero,Nat.zero_add,Nat.mul_one,hst] using he
  have h1:= congrFun ha (0:Fin 2)
  have h2:= congrFun ha (1:Fin 2)
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.head_cons,mul_one,mul_zero,add_zero] at h1 h2
  have hr : reg q (-1:ℚ_[p])=(reg q (0:ℚ_[p]))ᵀ:= by
     simpa only [sub_zero] using (reg_reflect q (0:ℚ_[p]))
  rw [hr,score,Matrix.transpose_apply,Matrix.transpose_apply,h1,h2]
  have ht:= five_s1 p q hq
  rw [←scalar_C p q hq] at ht
  have hp:= congrArg (ip p) ht
  simp only [map_add,map_mul,map_ofNat] at hp
  simpa [czQ,cz,B,BP,state,Nat.ne_of_gt hq] using hp.symm
end
end Dty69
end

-- DeformCertificate
section
open Finset
open scoped BigOperators
namespace Dty4
namespace FilePrivate_moment_Interior
end FilePrivate_moment_Interior
open FilePrivate_moment_Interior
variable {R : Type*} [CommRing R]
def down (x t : R) (k : ℕ) : R:= ∏ j ∈ range k, ((x-j)^2-t)
def up (x : R) (k : ℕ) : R:= ∏ j ∈ range k, (x+j+1)
def term (x t : R) (u : ℕ→ R) (k : ℕ) : R:= u k * down x t k * up x k
private theorem FilePrivate_moment_Interior.down_head (x t : R) (k : ℕ) :
    down x t (k+1) = (x^2-t)*down (x-1) t k:= by
  unfold down
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero, sub_zero]
  have h (i : ℕ) : x-(i+1) = x-1-i:= by ring
  simp_rw [h]
  ring
private theorem FilePrivate_moment_Interior.up_head (x : R) (k : ℕ) : up x (k+1) = (x+1)*up (x+1) k:= by
  unfold up
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
  have h (i : ℕ) : x+((i : R)+1)+1=x+1+i+1:= by ring
  simp_rw [h]
  ring
private theorem FilePrivate_moment_Interior.down_tail (x t : R) (k : ℕ) :
    down x t (k+1)=down x t k*((x-k)^2-t):= prod_range_succ _ _
private theorem FilePrivate_moment_Interior.up_tail (x : R) (k : ℕ) : up x (k+1)=up x k*(x+k+1):= prod_range_succ _ _
def ca (x t : R):= x^2*(x+1)*((x+1)^4+4*t^2)
def cb (x t : R):= (11*x*(x+1)+3)*x^2*(x+1)^3+2*t^2*((x+1)^3+x^2*(x+1))
def cc (x t : R):= (x+1)^3*(x^4-t^2)
private def FilePrivate_moment_Interior.cert (x t k : R):=
  (x^2+t)*(x+1)^3*k^2+
    x*(6*x^5+21*x^4-7*x^3*t+27*x^3-16*x^2*t+15*x^2+2*x*t^2-11*x*t+3*x-2*t)*k+
    (x+1)*(-11*x^6-31*x^5-31*x^4-13*x^3+x^2*t^2-2*x^2-2*x*t^2-t^2)
private def FilePrivate_moment_Interior.lhs (x t : R) (u : ℕ→ R) (k : ℕ):=
  ca x t * term (x+1) t u k - cb x t * term x t u k - cc x t * term (x-1) t u k
private theorem FilePrivate_moment_Interior.step (x t : R) (u : ℕ→ R) (j : ℕ)
    (hu : u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j) :
    lhs x t u (j+1) =
      cert x t (j+1)*term x t u (j+1) - cert x t j * term x t u j:= by
  cases j with
  | zero=>
    simp only [Nat.cast_zero,Nat.zero_add] at hu ⊢
    simp only [lhs,term,down,up,cert,ca,cb,cc,prod_range_succ,prod_range_zero,
      Nat.cast_zero,sub_zero,add_zero,one_mul]
    rw [←hu]
    ring
  | succ k=>
    simp only [Nat.cast_add,Nat.cast_one] at hu ⊢
    have dxu : down (x+1) t (k+1+1) = ((x+1)^2-t)*(x^2-t)*down (x-1) t k:= by
      rw [down_head,add_sub_cancel_right,down_head]; ring
    have dxm : down x t (k+1+1) = (x^2-t)*down (x-1) t k*((x-1-k)^2-t):= by
      rw [down_head,down_tail]; ring
    have dxd : down (x-1) t (k+1+1) = down (x-1) t k*((x-1-k)^2-t)*((x-1-k-1)^2-t):= by
      rw [down_tail,down_tail,Nat.cast_add,Nat.cast_one]; ring
    have uxu : up (x+1) (k+1+1) = up (x+1) k*(x+k+2)*(x+k+3):= by
      rw [up_tail,up_tail,Nat.cast_add,Nat.cast_one]; ring
    have uxm : up x (k+1+1) = (x+1)*up (x+1) k*(x+k+2):= by
      rw [up_head,up_tail]; ring
    have uxd : up (x-1) (k+1+1) = x*(x+1)*up (x+1) k:= by
      rw [up_head,sub_add_cancel,up_head]; ring
    simp only [lhs,term,dxu,dxm,dxd,uxu,uxm,uxd,down_head x t k,up_head x k]
    rw [←hu]
    unfold ca cb cc cert
    ring
private theorem FilePrivate_moment_Interior.step_zero (x t : R) (u : ℕ→ R) :
    lhs x t u 0 = cert x t 0 * term x t u 0:= by
  simp only [lhs,term,down,up,prod_range_zero,mul_one,ca,cb,cc,cert]
  ring
theorem recurrence (x t : R) (u : ℕ→ R) (N : ℕ)
    (hu : ∀ j < N, u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j)
    (hend : term x t u N=0) :
    ca x t * (∑ k ∈ range (N+1), term (x+1) t u k) =
    cb x t * (∑ k ∈ range (N+1), term x t u k) +
    cc x t * (∑ k ∈ range (N+1), term (x-1) t u k):= by
  let g (k : ℕ):= cert x t (k:R)*term x t u k
  have hrec : (∑ k ∈ range (N+1), lhs x t u k) = 0:= by
    rw [sum_range_succ',step_zero]
    have hh : (∑ k ∈ range N, lhs x t u (k+1)) =
        ∑ k ∈ range N, (g (k+1)-g k):= by
      apply sum_congr rfl
      intro k hk
      simpa [g] using step x t u k (hu k (mem_range.mp hk))
    rw [hh,sum_range_sub]
    simp [g,hend]
  simp only [lhs,sum_sub_distrib,←mul_sum] at hrec
  linear_combination hrec
def boundaryDefect (x t : R) (u : ℕ→R) (N : ℕ) : R:=
  cert x t (N:R)*term x t u N
end Dty4
end

-- SignedLayer
section
open Finset
open scoped BigOperators
namespace Dty70
variable (p : ℕ) [Fact p.Prime]
def combined (B : ℕ→ ZMod p) (k : ℕ) : ZMod p:= B k+2*B (k-1)
def folded (B : ℕ→ ZMod p) (b : ℕ) : ZMod p:=
  (b:ZMod p)*(B (b-1)^2+B b^2)
theorem neg_one_sq (b : ℕ) : (((-1 : ZMod p)^b)^2) = 1:= by
  rw [← pow_mul, mul_comm b 2, pow_mul]
  simp
theorem folded_reflect (B : ℕ→ ZMod p)
    (hR : ∀ b<p, B (p-1-b) = (-1 : ZMod p)^b * B b)
    {b : ℕ} (hb0 : 0<b) (hbp : b<p) : folded p B (p-b) = -folded p B b:= by
  have h1:= hR b hbp
  have h2:= hR (b-1) (by omega)
  rw [show p-1-b = p-b-1 by omega] at h1
  rw [show p-1-(b-1) = p-b by omega] at h2
  unfold folded
  rw [Nat.cast_sub hbp.le, h1, h2, mul_pow, mul_pow, neg_one_sq, neg_one_sq]
  rw [ZMod.natCast_self]
  ring
theorem folded_sum_zero (hp2 : 2<p) (B : ℕ→ ZMod p)
    (hR : ∀ b<p, B (p-1-b) = (-1 : ZMod p)^b * B b) :
    ∑ b ∈ Ico 1 p, folded p B b = 0:= by
  have hr : (∑ b ∈ Ico 1 p, folded p B (p-b)) = ∑ b ∈ Ico 1 p, folded p B b:= by
    refine sum_bij (fun b _=> p-b) ?_ ?_ ?_ (by simp)
    · intro b hb
      rw [mem_Ico] at hb ⊢
      omega
    · intro a ha b hb h
      rw [mem_Ico] at ha hb
      omega
    · intro b hb
      rw [mem_Ico] at hb
      exact ⟨p-b,mem_Ico.mpr (by omega),by omega⟩
  have he : (∑ b ∈ Ico 1 p, folded p B (p-b)) = -(∑ b ∈ Ico 1 p, folded p B b):= by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun b hb=> folded_reflect p B hR (by have:= (mem_Ico.mp hb).1; omega)
      (mem_Ico.mp hb).2
  have ht : (2 : ZMod p) ≠ 0:= by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0:= by exact_mod_cast h
    exact (Nat.not_dvd_of_pos_of_lt (by omega) hp2) ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
  have hk : (2 : ZMod p) * (∑ b ∈ Ico 1 p, folded p B b) = 0:= by
    rw [two_mul]
    exact (congrArg (fun x : ZMod p=> (∑ b ∈ Ico 1 p, folded p B b) + x)
      (hr.symm.trans he)).trans (add_neg_cancel _)
  exact (mul_eq_zero.mp hk).resolve_left ht
theorem inner_kernel (B : ℕ→ ZMod p)
    (hL : ∀ a b, b<p→ B (p*a+b) = B a * B b)
    (hR : ∀ b<p, B (p-1-b) = (-1 : ZMod p)^b * B b)
    (a c : ℕ) {b : ℕ} (hb0 : 0<b) (hbp : b<p) :
    let u:= p*a+b
    let v:= p*c+(p-b)
    ((-1 : ZMod p)^(b-1)) * (b : ZMod p) *
      (B (u-1)*combined p B v - B (v-1)*combined p B u) =
       B a * B c * folded p B b:= by
  have hh1:= hR b hbp
  have hh2:= hR (b-1) (by omega)
  rw [show p-1-b = p-b-1 by omega] at hh1
  rw [show p-1-(b-1) = p-b by omega] at hh2
  dsimp only
  unfold combined folded
  rw [show p*a+b-1=p*a+(b-1) by omega,
      show p*c+(p-b)-1=p*c+(p-b-1) by omega]
  rw [hL a b hbp,hL a (b-1) (by omega),hL c (p-b) (by omega),
      hL c (p-b-1) (by omega),hh1,hh2]
  have hsgn : (-1 : ZMod p)^b = -((-1 : ZMod p)^(b-1)):= by
    nth_rw 1 [show b = b-1+1 by omega]
    rw [pow_succ]
    simp
  rw [hsgn]
  have hs:= neg_one_sq p (b-1)
  calc
    _ = (((-1 : ZMod p)^(b-1))^2)*(B a * B c * ((b : ZMod p)*
      (B (b-1)^2+B b^2))):= by ring
    _ = _:= by rw [hs,one_mul]
theorem weighted_telescope {R : Type*} [CommRing R] (f : ℕ→ R) (n : ℕ) :
    (∑ a ∈ range n, ((a: R)+1)*(f a - f (a+1))) =
      (∑ a ∈ range (n+1), f a) - ((n:R)+1)* f n:= by
  induction n with
  | zero=> simp
  | succ n ih=>
    simp only [Nat.cast_succ]
    rw [sum_range_succ, ih, sum_range_succ f (n+1)]
    ring
end Dty70
end

-- ActualReflect
section
open Finset
open scoped BigOperators
namespace Dty13
private lemma fwd_diff_choose (d : ℕ) : ∀ a b : ℕ, d ≤ b→
    ∑ m ∈ Finset.range (d + 1),
      (-1 : ℤ) ^ (d - m) * (d.choose m : ℤ) * ((a + m).choose b : ℤ) =
    (a.choose (b - d) : ℤ):= by
  induction d with
  | zero=>
    intro a b _
    simp
  | succ d ih=>
    intro a b hdb
    have hsplit : ∑ m ∈ Finset.range (d + 2),
        (-1 : ℤ) ^ (d + 1 - m) * ((d + 1).choose m : ℤ) * ((a + m).choose b : ℤ) =
        ∑ m ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ (d - m) * (d.choose m : ℤ) *
            (((a + (m + 1)).choose b : ℤ) - ((a + m).choose b : ℤ)):= by
      have h1 : ∑ m ∈ Finset.range (d + 2),
          (-1 : ℤ) ^ (d + 1 - m) * ((d + 1).choose m : ℤ) * ((a + m).choose b : ℤ) =
          (-1 : ℤ) ^ (d + 1) * (a.choose b : ℤ) +
          ∑ m ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - m) * ((d.choose m : ℤ) + (d.choose (m + 1) : ℤ)) *
              ((a + (m + 1)).choose b : ℤ):= by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun m _=> ?_
        rw [Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add]
      rw [h1]
      have h2 : ∑ m ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ (d - m) * ((d.choose m : ℤ) + (d.choose (m + 1) : ℤ)) *
            ((a + (m + 1)).choose b : ℤ) =
          (∑ m ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - m) * (d.choose m : ℤ) * ((a + (m + 1)).choose b : ℤ)) +
          (∑ m ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - m) * (d.choose (m + 1) : ℤ) * ((a + (m + 1)).choose b : ℤ)):= by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _=> by ring
      rw [h2]
      have h3 : (-1 : ℤ) ^ (d + 1) * (a.choose b : ℤ) +
          ∑ m ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - m) * (d.choose (m + 1) : ℤ) * ((a + (m + 1)).choose b : ℤ) =
          -∑ m ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - m) * (d.choose m : ℤ) * ((a + m).choose b : ℤ):= by
        conv_rhs=> rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
        have hdrop : ∑ m ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - m) * (d.choose (m + 1) : ℤ) * ((a + (m + 1)).choose b : ℤ) =
            ∑ m ∈ Finset.range d,
              (-1 : ℤ) ^ (d - m) * (d.choose (m + 1) : ℤ) * ((a + (m + 1)).choose b : ℤ):= by
          rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega)]
          simp
        rw [hdrop]
        have hneg : ∑ m ∈ Finset.range d,
            (-1 : ℤ) ^ (d - m) * (d.choose (m + 1) : ℤ) * ((a + (m + 1)).choose b : ℤ) =
            -∑ m ∈ Finset.range d,
              (-1 : ℤ) ^ (d - (m + 1)) * (d.choose (m + 1) : ℤ) * ((a + (m + 1)).choose b : ℤ):= by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m hm=> ?_
          rw [Finset.mem_range] at hm
          have hsub : d - m = (d - (m + 1)) + 1:= by omega
          rw [hsub, pow_succ]
          ring
        rw [hneg, pow_succ]
        ring
      rw [← add_assoc, add_comm ((-1 : ℤ) ^ (d + 1) * (a.choose b : ℤ)), add_assoc, h3]
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _=> by ring
    rw [hsplit]
    have hpas : ∀ m, ((a + (m + 1)).choose b : ℤ) - ((a + m).choose b : ℤ) =
        ((a + m).choose (b - 1) : ℤ):= by
      intro m
      have hb1 : b = (b - 1) + 1:= by omega
      conv_lhs=> rw [hb1]
      rw [show a + (m + 1) = (a + m) + 1 by omega, Nat.choose_succ_succ]
      push_cast; ring
    have hrew : ∑ m ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ (d - m) * (d.choose m : ℤ) *
          (((a + (m + 1)).choose b : ℤ) - ((a + m).choose b : ℤ)) =
        ∑ m ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ (d - m) * (d.choose m : ℤ) * ((a + m).choose (b - 1) : ℤ):=
      Finset.sum_congr rfl fun m _=> by rw [hpas m]
    rw [hrew, ih a (b - 1) (by omega), show b - 1 - d = b - (d + 1) by omega]
private lemma B_dual (n : ℕ) :
    (B n : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) ^ 2:= by
  have hvand : ∀ k : ℕ, ((n + k).choose k : ℤ) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * (k.choose j : ℤ):= by
    intro k
    have hnat : (n + k).choose k = ∑ j ∈ Finset.range (n + 1), n.choose j * k.choose j:= by
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y=> n.choose x * k.choose y)]
      have h2 : ∑ j ∈ Finset.range (k + 1), n.choose j * k.choose (k - j) =
          ∑ j ∈ Finset.range (k + 1), n.choose j * k.choose j:= by
        refine Finset.sum_congr rfl fun j hj=> ?_
        rw [Finset.mem_range] at hj
        rw [Nat.choose_symm (by omega : j ≤ k)]
      rw [h2]
      have hle:= Finset.sum_subset (f:= fun j=> n.choose j * k.choose j)
        (s₁:= Finset.range (min n k + 1)) (s₂:= Finset.range (k + 1))
        (fun x hx=> Finset.mem_range.mpr (by rw [Finset.mem_range] at hx; omega))
        (fun x hx hnx=> by
          rw [Finset.mem_range] at hx hnx
          simp [Nat.choose_eq_zero_of_lt (by omega : n < x)])
      have hle2:= Finset.sum_subset (f:= fun j=> n.choose j * k.choose j)
        (s₁:= Finset.range (min n k + 1)) (s₂:= Finset.range (n + 1))
        (fun x hx=> Finset.mem_range.mpr (by rw [Finset.mem_range] at hx; omega))
        (fun x hx hnx=> by
          rw [Finset.mem_range] at hx hnx
          simp [Nat.choose_eq_zero_of_lt (by omega : k < x)])
      rw [← hle, hle2]
    exact_mod_cast hnat
  have hrhs : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) ^ 2 =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) ^ 2 *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - k) * ((n - j).choose (k - j) : ℤ) * ((n + k).choose n : ℤ) *
            (if j ≤ k then 1 else 0):= by
    have hstep1 : ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) ^ 2 =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) *
            ((n.choose j : ℤ) * (k.choose j : ℤ)):= by
      refine Finset.sum_congr rfl fun k _=> ?_
      have hsq : (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) ^ 2 =
          ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ)) *
            ((n + k).choose k : ℤ):= by ring
      rw [hsq, hvand k, Finset.mul_sum]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj=> ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk=> ?_
    rw [Finset.mem_range] at hj hk
    have hsym : (n + k).choose k = (n + k).choose n:= by
      have:= Nat.choose_symm (n:= n + k) (k:= k) (by omega)
      simpa [Nat.add_sub_cancel] using this.symm
    by_cases hjk : j ≤ k
    · simp only [hjk, ↓reduceIte, mul_one]
      have hcm:= Nat.choose_mul (n:= n) (k:= k) (s:= j) hjk
      have hcmZ : (n.choose k : ℤ) * (k.choose j : ℤ) =
          (n.choose j : ℤ) * ((n - j).choose (k - j) : ℤ):= by exact_mod_cast hcm
      rw [hsym]
      calc (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n + k).choose n : ℤ) *
              ((n.choose j : ℤ) * (k.choose j : ℤ))
          = (-1 : ℤ) ^ (n - k) * ((n.choose k : ℤ) * (k.choose j : ℤ)) *
              (n.choose j : ℤ) * ((n + k).choose n : ℤ):= by ring
        _ = (-1 : ℤ) ^ (n - k) * ((n.choose j : ℤ) * ((n - j).choose (k - j) : ℤ)) *
              (n.choose j : ℤ) * ((n + k).choose n : ℤ):= by rw [hcmZ]
        _ = (n.choose j : ℤ) ^ 2 * ((-1 : ℤ) ^ (n - k) * ((n - j).choose (k - j) : ℤ) *
              ((n + k).choose n : ℤ)):= by ring
    · simp only [hjk, ↓reduceIte, mul_zero]
      rw [Nat.choose_eq_zero_of_lt (by omega : k < j)]
      simp
  rw [hrhs]
  simp only [B, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun j hj=> ?_
  rw [Finset.mem_range] at hj
  congr 1
  have hreindex : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - k) * ((n - j).choose (k - j) : ℤ) * ((n + k).choose n : ℤ) *
        (if j ≤ k then 1 else 0) =
      ∑ m ∈ Finset.range (n - j + 1),
        (-1 : ℤ) ^ (n - j - m) * ((n - j).choose m : ℤ) * (((n + j) + m).choose n : ℤ):= by
    have hfilt : ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * ((n - j).choose (k - j) : ℤ) * ((n + k).choose n : ℤ) *
          (if j ≤ k then 1 else 0) =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k=> j ≤ k),
          (-1 : ℤ) ^ (n - k) * ((n - j).choose (k - j) : ℤ) * ((n + k).choose n : ℤ):= by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _=> by split_ifs <;> simp
    rw [hfilt]
    refine Finset.sum_bij (fun k _=> k - j) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨j + m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      rw [show n - j - (k - j) = n - k by omega, show n + j + (k - j) = n + k by omega]
  rw [hreindex, fwd_diff_choose (n - j) (n + j) n (by omega), show n - (n - j) = j by omega]
variable (p : ℕ) [Fact p.Prime]
def fchoose (z : ZMod p) (k : ℕ) : ZMod p:=
  (∏ i ∈ range k, (z - (i : ZMod p))) / (k.factorial : ZMod p)
theorem fchoose_nat (n k : ℕ) (hk : k<p) :
    fchoose p (n : ZMod p) k = (n.choose k : ZMod p):= by
  have hp : p.Prime:= Fact.out
  have hd : (k.factorial : ZMod p) ≠ 0:= by
    rw [ne_eq,ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
    omega
  unfold fchoose
  apply (div_eq_iff hd).mpr
  by_cases hkn : k≤n
  · have h : (∏ i ∈ range k, ((n : ZMod p) - (i : ZMod p))) =
        ((∏ i ∈ range k, (n-i) : ℕ) : ZMod p):= by
      rw [Nat.cast_prod]
      refine prod_congr rfl fun i hi=> ?_
      exact (Nat.cast_sub (by have:= mem_range.mp hi; omega : i≤n)).symm
    rw [h, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, mul_comm]
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
    exact prod_eq_zero (mem_range.mpr (by omega : n<k)) (sub_self _)
theorem fchoose_negative (z : ZMod p) (k : ℕ) :
    fchoose p (-1-z) k = (-1 : ZMod p)^k * fchoose p (z+(k:ZMod p)) k:= by
  unfold fchoose
  rw [← prod_range_reflect (fun i : ℕ=> z+(k:ZMod p)-(i:ZMod p)) k]
  have hb : 0 < k ∨ k=0:= by omega
  have e (i : ℕ) (hi : i ∈ range k) :
      -1-z-(i:ZMod p) = (-1 :ZMod p)*(z+(k:ZMod p)-((k-1-i:ℕ):ZMod p)):= by
    rw [mem_range] at hi
    rw [Nat.cast_sub (by omega : i≤k-1),Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
    ring
  rw [prod_congr rfl e,prod_mul_distrib,prod_const,card_range]
  ring
theorem signed_dual_cast (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (-1 : ZMod p)^n * (B n : ZMod p) =
      ∑ k ∈ range (n+1), (-1 : ZMod p)^k *
        (n.choose k : ZMod p) * ((n+k).choose k : ZMod p)^2:= by
  have h:= congrArg (Int.cast : ℤ→ ZMod p) (B_dual n)
  push_cast at h
  rw [h,mul_sum]
  refine sum_congr rfl fun k hk=> ?_
  have hnk : n-k+k=n:= Nat.sub_add_cancel (by have:= mem_range.mp hk; omega)
  have he : (-1 : ZMod p)^n * (-1 : ZMod p)^(n-k) = (-1 : ZMod p)^k:= by
    nth_rw 1 [← hnk]
    rw [pow_add]
    have hsq:= Dty70.neg_one_sq p (n-k)
    calc
      _ = (((-1 : ZMod p)^(n-k))^2)*(-1 : ZMod p)^k:= by ring
      _ = _:= by rw [hsq,one_mul]
  rw [← mul_assoc,← mul_assoc,he]
end Dty13
end

-- PlainGamma
section
open Finset
open scoped BigOperators
namespace Dty62
variable (p : ℕ) [Fact p.Prime]
def weighted (f g : ℕ→(Dz p)) (s : ℕ) : (Dz p):=
  (f s+2*f (s-1))*(g (p-s)+2*g (p-s-1))*((s:(Dz p))⁻¹)^2
private theorem reflect_sum {R : Type*} [AddCommMonoid R] (p : ℕ) (f : ℕ→R) :
    (∑ s∈Ico 1 p,f (p-s))=∑ s∈Ico 1 p,f s:= by
  refine sum_bij (fun s _=> p-s) ?_ ?_ ?_ (by simp)
  · intro s hs; rw [mem_Ico] at hs ⊢; omega
  · intro a ha b hb h; rw [mem_Ico] at ha hb; omega
  · intro s hs
    rw [mem_Ico] at hs
    exact ⟨p-s,mem_Ico.mpr (by omega),by omega⟩
theorem gamma_core (hp7 : 7≤p) (B W : ℕ→(Dz p)) (ω : (Dz p))
    (hB : ∀ d<p, B (p-1-d)=(-1:(Dz p))^d * B d)
    (hW : ∀ d<p, W (p-1-d)=(-1:(Dz p))^d * (ω*B d-W d))
    (hwro : ∀ s∈Ico 1 p, (s:(Dz p))^2*(W s*B (s-1)-W (s-1)*B s)=(-1:(Dz p))^(s-1))
    (hRank0 : (∑ s∈Ico 1 p,weighted p B B s)=0)
    (hH4 : (∑ s∈Ico 1 p,((s:(Dz p))⁻¹)^4)=0) :
    (∑ s∈Ico 1 p,weighted p W B s)=0:= by
  have hstep (s : ℕ) (hs : s∈Ico 1 p) :
      weighted p W B s + weighted p W B (p-s) =
        ω*weighted p B B s + 5*((s:(Dz p))⁻¹)^4:= by
    have hs':= mem_Ico.mp hs
    have hb0 : (s:(Dz p)) ≠ 0:= by
      rw [ne_eq,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hs'.2
    have hsB1:= hB s hs'.2
    have hsB2:= hB (s-1) (by omega)
    have hsW1:= hW s hs'.2
    have hsW2:= hW (s-1) (by omega)
    have es : (-1:(Dz p))^s = -(-1:(Dz p))^(s-1):= by
      nth_rw 1 [show s=s-1+1 by omega]
      rw [pow_succ]
      ring
    rw [es] at hsB1 hsW1
    rw [show p-1-s=p-s-1 by omega] at hsB1 hsW1
    rw [show p-1-(s-1)=p-s by omega] at hsB2 hsW2
    have hcast : ((p-s:ℕ):(Dz p))=-(s:(Dz p)):= by rw [Nat.cast_sub hs'.2.le,ZMod.natCast_self,zero_sub]
    have hz : (((-1:(Dz p))^(s-1))^2)=1:= Dty70.neg_one_sq p (s-1)
    have hw:= hwro s hs
    unfold weighted
    rw [show p-(p-s)=s by omega,hsB1,hsB2,hsW1,hsW2,hcast,inv_neg]
    calc
      _ = ω*((B s+2*B (s-1))*(((-1:(Dz p))^(s-1))*B (s-1)+2*(-(-1:(Dz p))^(s-1)*B s))*((s:(Dz p))⁻¹)^2) +
          5*((-1:(Dz p))^(s-1))*(W s*B (s-1)-W (s-1)*B s)*((s:(Dz p))⁻¹)^2:= by ring
      _ = _:= by
        field_simp [hb0]
        linear_combination 5*((-1:(Dz p))^(s-1))*hw+5*hz
  have hsum:= sum_congr rfl hstep
  simp only [sum_add_distrib,← mul_sum,reflect_sum,hRank0,hH4,mul_zero,add_zero] at hsum
  have ht : (2:(Dz p))≠0:= by
    intro h
    have hz : ((2:ℕ):(Dz p))=0:= by exact_mod_cast h
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p)
      ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
  rw [←two_mul] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left ht
end Dty62
end

-- Companion
section
open Finset
open scoped BigOperators
namespace Dty28
variable (p : ℕ) [Fact p.Prime]
private theorem cast_ne {k : ℕ} (h0 : 0<k) (hk : k<p) : (k:(Dz p))≠0:= by
  rw [ne_eq,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h0 hk
def μ (b : (Dz p)) : (Dz p):= 11*b*(b+1)+3
def recurrence (F : ℕ→(Dz p)) (k : ℕ) : Prop:=
    ((k:(Dz p))+1)^2*F (k+1) = μ p ((k:(Dz p)))*F k+(k:(Dz p))^2*F (k-1)
theorem unique (U V : ℕ→(Dz p)) (h0 : U 0=V 0) (h1 : U 1=V 1)
    (hU : ∀ k, 0<k→ k+1<p→ recurrence p U k)
    (hV : ∀ k, 0<k→ k+1<p→ recurrence p V k) :
    ∀ j<p, U j=V j:= by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih=>
    intro hj
    rcases j with _|j
    · exact h0
    rcases j with _|j
    · exact h1
    have h:= hU (j+1) (by omega) hj
    have hv:= hV (j+1) (by omega) hj
    unfold recurrence at h hv
    rw [show j+1-1=j by omega] at hv
    rw [ih (j+1) (by omega) (by omega),show j+1-1=j by omega,
      ih j (by omega) (by omega), ← hv] at h
    have hne : (((j+1:ℕ):(Dz p))+1)^2 ≠ 0:= by
      rw [←Nat.cast_succ]
      exact pow_ne_zero _ (cast_ne p (by omega) hj)
    exact mul_left_cancel₀ hne h
theorem wronskian (B W : ℕ→(Dz p)) (b0:B 0=1) (w0:W 0=0) (w1:W 1=1)
    (hB : ∀ k, 0<k→ k+1<p→ recurrence p B k)
    (hW : ∀ k, 0<k→ k+1<p→ recurrence p W k) :
    ∀ s∈Ico 1 p, (s:(Dz p))^2*(W s*B (s-1)-W (s-1)*B s)=(-1:(Dz p))^(s-1):= by
  intro s hs
  rw [mem_Ico] at hs
  obtain ⟨k,rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
  induction k with
  | zero=> simp [b0,w0,w1]
  | succ k ih=>
    have hb:= hB (k+1) (by omega) hs.2
    have hw:= hW (k+1) (by omega) hs.2
    have hi:= ih (by omega)
    unfold recurrence at hb hw
    simp only [Nat.succ_eq_add_one, Nat.add_one_sub_one] at hi ⊢
    rw [pow_succ]
    push_cast [Nat.cast_add] at hi hb hw ⊢
    linear_combination B (k+1)*hw-W (k+1)*hb-hi
theorem reflect_companion (hp2 : 2<p) (B W : ℕ→(Dz p))
    (b0:B 0=1) (b1:B 1=3) (w0:W 0=0) (w1:W 1=1)
    (hB : ∀ k, 0<k→ k+1<p→ recurrence p B k)
    (hW : ∀ k, 0<k→ k+1<p→ recurrence p W k)
    (hRb : ∀ j<p, B (p-1-j)=(-1:(Dz p))^j*B j) :
    ∀ j<p, W (p-1-j)=(-1:(Dz p))^j*(W (p-1)*B j-W j):= by
  let Y (j : ℕ) : (Dz p):= (-1:(Dz p))^j*W (p-1-j)
  let f (j : ℕ) : (Dz p):= W (p-1)*B j-W j
  have hY : ∀ k, 0<k→ k+1<p→ recurrence p Y k:= by
    intro k hk hkp
    let l : ℕ:= p-1-k
    have hl : 0<l:= by omega
    have hlp : l+1<p:= by omega
    have hm : l+1=p-k:= by omega
    have hm' : l-1=p-1-(k+1):= by omega
    have hm'' : l+1=p-1-(k-1):= by omega
    have hc : (l:(Dz p))=-(k:(Dz p))-1:= by
      dsimp [l]
      rw [Nat.cast_sub (by omega : k≤p-1),Nat.cast_sub (by omega : 1≤p),Nat.cast_one,ZMod.natCast_self]
      ring
    have hr:= hW l hl hlp
    unfold recurrence μ at hr ⊢
    rw [hc] at hr
    unfold Y
    rw [←hm',←hm'', show (-1:(Dz p))^(k+1)=(-1:(Dz p))^k*(-1) from pow_succ _ _]
    change ((k:(Dz p))+1)^2*((-1:(Dz p))^k*(-1:(Dz p))*W (l-1)) =
      (11*(k:(Dz p))*((k:(Dz p))+1)+3)*((-1:(Dz p))^k*W l)+(k:(Dz p))^2*((-1:(Dz p))^(k-1)*W (l+1))
    have hsg : (-1:(Dz p))^k=-((-1:(Dz p))^(k-1)):= by
      nth_rw 1 [show k=k-1+1 by omega]
      rw [pow_succ]
      ring
    rw [hsg]
    linear_combination -(((-1:(Dz p))^(k-1))*hr)
  have hf : ∀ k, 0<k→ k+1<p→ recurrence p f k:= by
    intro k hk hkp
    have ha:= hB k hk hkp
    have hb:= hW k hk hkp
    unfold recurrence f at *
    linear_combination W (p-1)*ha-hb
  have h0 : Y 0=f 0:= by simp [Y,f,b0,w0]
  have h1 : Y 1=f 1:= by
    have hwr:= wronskian p B W b0 w0 w1 hB hW (p-1) (mem_Ico.mpr (by omega))
    have hb:= hRb 0 (by omega)
    have hb':= hRb 1 (by omega)
    have ho : Odd (p-2):= by
      obtain ⟨a,ha⟩:= (Fact.out : p.Prime).odd_of_ne_two (by omega)
      exact ⟨a-1,by omega⟩
    simp only [Nat.sub_zero,pow_zero,one_mul,b0] at hb
    simp only [pow_one,b1,show p-1-1=p-2 by omega] at hb'
    rw [hb,show p-1-1=p-2 by omega,hb',ho.neg_one_pow,
      Nat.cast_sub (by omega : 1≤p),Nat.cast_one,ZMod.natCast_self] at hwr
    simp only [Y,f,pow_one,b1,w1,show p-1-1=p-2 by omega]
    linear_combination hwr
  intro j hj
  have he:= unique p Y f h0 h1 hY hf j hj
  unfold Y f at he
  have hh:= Dty70.neg_one_sq p j
  linear_combination ((-1:(Dz p))^j)*he - W (p-1-j)*hh
end Dty28
end

-- FourthGamma
section
open Finset
open scoped BigOperators
namespace Dty28
variable (p : ℕ) [Fact p.Prime]
theorem invFourth (hp7 : 7≤p) : (∑ j∈Ico 1 p, ((j:(Dz p))⁻¹)^4) = 0:= by
  have h2 : (2:(Dz p))≠0:= by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h))
  have h15 : (15:(Dz p))≠0:= by
    intro h
    have ht : p ∣ 15:= (ZMod.natCast_eq_zero_iff 15 p).mp (by exact_mod_cast h)
    rcases (Fact.out : p.Prime).dvd_mul.mp (show p ∣ 3*5 from ht) with ha|hb
    · have:= Nat.le_of_dvd (by decide : 0<3) ha
      omega
    · have:= Nat.le_of_dvd (by decide : 0<5) hb
      omega
  let S : (Dz p):= ∑ x:(Dz p), (x⁻¹)^4
  have hShift : (2:(Dz p))^4*S = S:= by
    rw [show S = ∑ x:(Dz p), (x⁻¹)^4 from rfl, mul_sum]
    calc
      _ = ∑ x:(Dz p), (((2:(Dz p))⁻¹*x)⁻¹)^4:= by
        refine sum_congr rfl (fun x _=> ?_)
        rw [mul_inv_rev, inv_inv, mul_pow, mul_comm]
      _ = _:= Equiv.sum_comp (Equiv.mulLeft₀ ((2:(Dz p))⁻¹) (inv_ne_zero h2)) (fun x:(Dz p)=> (x⁻¹)^4)
  have hz : (15:(Dz p))*S=0:= by
    norm_num at hShift
    linear_combination hShift
  have hS:= (mul_eq_zero.mp hz).resolve_left h15
  have hrange : (∑ j∈range p, ((j:(Dz p))⁻¹)^4) = S:= by
    unfold S
    refine sum_bij (fun j _=> (j:(Dz p))) (by simp) ?_ ?_ (by simp)
    · intro a ha b hb he
      have hv:= congrArg ZMod.val he
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha), ZMod.val_natCast_of_lt (mem_range.mp hb)] using hv
    · intro a _
      exact ⟨a.val, mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
  rw [←hrange] at hS
  rw [←hS]
  refine sum_subset (fun j hj=> mem_range.mpr (mem_Ico.mp hj).2) (fun j hp hj=> ?_)
  have hmem:= mem_range.mp hp
  have he : j=0:= by rw [mem_Ico] at hj; omega
  simp [he]
theorem gamma_from_rank_zero (hp7 : 7≤p) (B W : ℕ→(Dz p))
    (b0:B 0=1) (b1:B 1=3) (w0:W 0=0) (w1:W 1=1)
    (hB : ∀ k, 0<k→ k+1<p→ recurrence p B k)
    (hW : ∀ k, 0<k→ k+1<p→ recurrence p W k)
    (hRb : ∀ j<p, B (p-1-j)=(-1:(Dz p))^j*B j)
    (hRank0 : (∑ s∈Ico 1 p,Dty62.weighted p B B s)=0) :
    (∑ s∈Ico 1 p,Dty62.weighted p W B s)=0:=
  Dty62.gamma_core p hp7 B W (W (p-1)) hRb
    (reflect_companion p (by omega) B W b0 b1 w0 w1 hB hW hRb)
    (wronskian p B W b0 w0 w1 hB hW)
    hRank0 (invFourth p hp7)
end Dty28
end

-- ActualCompanion
section
open Finset
open scoped BigOperators
namespace Dty126
private def f (n k : ℕ) : ℚ:=
  (n.choose k : ℚ)^2 * ((n+k).choose k : ℚ)
private theorem van {n k : ℕ} (h : n<k) : f n k = 0:= by
  simp [f,Nat.choose_eq_zero_of_lt h]
private theorem up (n k : ℕ) :
    f (n+1) k * ((n:ℚ)+1-k)^2 = f n k * ((n:ℚ)+1)*(n+k+1):= by
  by_cases h : k≤n+1
  · have h1:= congrArg (fun t : ℕ=> (t:ℚ)) (Nat.choose_mul_succ_eq n k)
    have h2:= congrArg (fun t : ℕ=> (t:ℚ)) (Nat.choose_mul_succ_eq (n+k) k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at h1
    rw [show n+k+1-k = n+1 by omega] at h2
    push_cast at h1 h2
    unfold f
    rw [show n+1+k=n+k+1 by omega]
    calc
      _ = (((n+1).choose k:ℚ)*((n:ℚ)+1-k))^2*((n+k+1).choose k:ℚ):= by ring
      _ = (n.choose k:ℚ)^2*((n:ℚ)+1)*(((n+k+1).choose k:ℚ)*(n+1)):= by
        rw [←h1]; ring
      _ = _:= by rw [←h2]; ring
  · rw [van (show n+1<k by omega),van (show n<k by omega)]; ring
private theorem diagonal (n j : ℕ) :
    f (n+1) (j+1) * ((j:ℚ)+1)^3 =
      f n j * ((n:ℚ)+1)^2 * (n+j+2) * (n+j+1) / (n+1):= by
  have h1:= congrArg (fun t : ℕ=> (t:ℚ)) (Nat.add_one_mul_choose_eq n j)
  have h2:= congrArg (fun t : ℕ=> (t:ℚ)) (Nat.add_one_mul_choose_eq (n+j+1) j)
  have h3:= congrArg (fun t : ℕ=> (t:ℚ)) (Nat.choose_mul_succ_eq (n+j) j)
  rw [show n+j+1-j=n+1 by omega] at h3
  push_cast at h1 h2 h3
  unfold f
  rw [show n+1+(j+1)=n+j+1+1 by omega]
  apply (eq_div_iff (by positivity)).mpr
  calc
    _ = (((n+1).choose (j+1):ℚ)*(j+1))^2*(((n+j+1+1).choose (j+1):ℚ)*(j+1))*(n+1):= by ring
    _ = _:= by rw [←h1,←h2]; linear_combination (n.choose j:ℚ)^2 * (n+1)^2 * (n+j+2) * -h3
private def sigma (n k : ℚ):= k^2 + 3*(2*n+1)*k - 11*n^2 - 9*n - 2
private theorem step (n j : ℕ) :
    ((n:ℚ)+2)^2*f (n+2) (j+1) -
      (11*((n:ℚ)+1)^2+11*(n+1)+3)*f (n+1) (j+1) -
      ((n:ℚ)+1)^2*f n (j+1) =
      sigma (n+1) (j+1)*f (n+1) (j+1) - sigma (n+1) j*f (n+1) j:= by
  have ha:= up (n+1) (j+1)
  have hb:= up n (j+1)
  have hc:= diagonal (n+1) j
  push_cast at ha hb hc
  have hA : f (n+1) (j+1) = f (n+2) (j+1) * ((n:ℚ)+1+1-(j+1))^2 /
      (((n:ℚ)+1+1)*(n+1+(j+1)+1)):= by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination -ha
  have hB : f n (j+1) = f (n+1) (j+1) * ((n:ℚ)+1-(j+1))^2 /
      (((n:ℚ)+1)*(n+(j+1)+1)):= by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination -hb
  have hC : f (n+1) j = f (n+2) (j+1) * ((j:ℚ)+1)^3/
      (((n:ℚ)+2)*(n+1+j+2)*(n+1+j+1)):= by
    apply (eq_div_iff (by positivity)).mpr
    field_simp at hc
    linear_combination -hc
  rw [hB,hA,hC]
  unfold sigma
  field_simp
  ring
theorem apery_recurrence (n : ℕ) :
    (n+2)^2 * Dty13.B (n+2) =
      (11*(n+1)^2 + 11*(n+1) + 3)*Dty13.B (n+1) + (n+1)^2*Dty13.B n:= by
  let g (k : ℕ) : ℚ:= sigma (n+1) k * f (n+1) k
  let u (k : ℕ) : ℚ:= ((n:ℚ)+2)^2*f (n+2) k -
    (11*((n:ℚ)+1)^2+11*(n+1)+3)*f (n+1) k - ((n:ℚ)+1)^2*f n k
  have h0 : u 0 = g 0:= by simp [u,g,sigma,f]; ring
  have h1 (j : ℕ) : u (j+1) = g (j+1) - g j:= by simpa [u,g] using step n j
  have hz : ∑ i ∈ range (n+2+1), u i = 0:= by
    rw [sum_range_succ',h0]
    simp_rw [h1]
    rw [sum_range_sub]
    simp [g,van (show n+1<n+2 by omega)]
  have hs (a b : ℕ) (hab : a≤b) :
      (∑ i ∈ range (b+1), f a i) = (Dty13.B a : ℚ):= by
    unfold Dty13.B
    push_cast
    symm
    exact sum_subset (range_mono (Nat.succ_le_succ hab)) (fun i hi hni=> van (by
      simp at hni; omega))
  simp only [u,sum_sub_distrib,←mul_sum,hs _ _ (by omega : n+2≤n+2),
    hs _ _ (by omega : n+1≤n+2), hs _ _ (by omega : n≤n+2)] at hz
  exact_mod_cast (show ((n:ℚ)+2)^2*(Dty13.B (n+2):ℚ) =
    (11*((n:ℚ)+1)^2+11*(n+1)+3)*(Dty13.B (n+1):ℚ) +
    ((n:ℚ)+1)^2*(Dty13.B n:ℚ) by linarith only [hz])
variable (p : ℕ) [Fact p.Prime]
def W : ℕ→(Dz p)
  | 0=> 0
  | 1=> 1
  | n+2=> (Dty28.μ p ((n:(Dz p))+1)*W (n+1)+((n:(Dz p))+1)^2*W n)/((n:(Dz p))+2)^2
theorem recurrence_B (k : ℕ) (hk : 0<k) :
    Dty28.recurrence p (fun n=> (Dty13.B n:(Dz p))) k:= by
  obtain ⟨n,rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have he:= congrArg (fun m:ℕ=> (m:(Dz p))) (apery_recurrence n)
  unfold Dty28.recurrence Dty28.μ
  simp only [Nat.succ_eq_add_one,Nat.add_one_sub_one]
  push_cast at he ⊢
  linear_combination he
theorem recurrence_W (k : ℕ) (hk : 0<k) (hkp : k+1<p) :
    Dty28.recurrence p (W p) k:= by
  obtain ⟨n,rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  unfold Dty28.recurrence
  simp only [Nat.succ_eq_add_one,Nat.add_one_sub_one]
  have h0 : ((n:(Dz p))+2)≠0:= by
    rw [show (n:(Dz p))+2=((n+2:ℕ):(Dz p)) by push_cast; ring, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hkp
  have hn : (((n+1:ℕ):(Dz p))+1)=((n:(Dz p))+2):= by push_cast; ring
  rw [hn,show n+1+1=n+2 by omega,W]
  push_cast
  exact mul_div_cancel₀ _ (pow_ne_zero _ h0)
end Dty126
end

-- PlainCollapse
section
open Finset
open scoped BigOperators
namespace Dty131
variable {R : Type*} [CommRing R]
private theorem reflect_sum (n : ℕ) (f : ℕ→R) :
    (∑ i∈range n, f (n-1-i)) = ∑ i∈range n, f i:= by
  refine sum_bij (fun i _=> n-1-i) ?_ ?_ ?_ (by simp)
  · intro i hi; rw [mem_range] at hi ⊢; omega
  · intro i hi j hj h; rw [mem_range] at hi hj; omega
  · intro i hi; rw [mem_range] at hi
    exact ⟨n-1-i,mem_range.mpr (by omega),by omega⟩
private theorem reversed_weight (n : ℕ) (B D : ℕ→R) :
    (∑ i∈range n, ((i:R)+1)*B i*D (n-1-i)) =
    ∑ i∈range n, ((n:R)-(i:R))*D i*B (n-1-i):= by
  rw [←reflect_sum n (fun i=> ((n:R)-(i:R))*D i*B (n-1-i))]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  simp only [show n-1-(n-1-i)=i by omega]
  rw [Nat.cast_sub (by omega : i≤n-1),Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  ring
private theorem pair_weight (n : ℕ) (B D : ℕ→R) :
    (∑ i∈range n, ((i:R)+1)*D i*B (n-1-i)) +
      (∑ i∈range n, ((i:R)+1)*B i*D (n-1-i)) =
      ((n:R)+1)*(∑ i∈range n,D i*B (n-1-i)):= by
  rw [reversed_weight n B D,←sum_add_distrib,mul_sum]
  exact sum_congr rfl (fun _ _=> by ring)
end Dty131
end

-- PlainUnit
section
open Finset
open scoped BigOperators
namespace Dty132
variable {R : Type*} [CommRing R]
def dot (n : ℕ) (f g : ℕ→R) : R:= ∑ i∈Ico 1 n, f i*g (n-i)
theorem dot_comm (n : ℕ) (f g : ℕ→R) : dot n f g = dot n g f:= by
  unfold dot
  refine sum_bij (fun j _=> n-j) ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_Ico] at hi ⊢; omega
  · intro i hi j hj he; rw [mem_Ico] at hi hj; omega
  · intro i hi; rw [mem_Ico] at hi
    exact ⟨n-i, mem_Ico.mpr (by omega),by omega⟩
  · intro i hi; rw [mem_Ico] at hi
    rw [show n-(n-i)=i by omega, mul_comm]
def jet (A B C : ℕ→R) (t : R) (i : ℕ) : R:= A i+t*B i+t^2*C i
end Dty132
end

-- ShiftedBoundaries
section
open Finset
open scoped BigOperators
namespace Dty21
variable {R : Type*} [CommRing R]
def mu (x : R) : R:= 11*x*(x+1)+3
private theorem boundary_simplification (t H d : R)
    (hH : (1+t^2)*H=3-5*t+3*t^2)
    (hd : (t-1)^2*d=1) (hunit : IsUnit (1+t^2)) :
    (t-1)^2*H-mu (t-1)-2*t^4*(1-2*H)*d=2*t^2:= by
  apply hunit.mul_left_inj.mp
  unfold mu
  linear_combination ((t-1)^2+4*t^4*d)*hH+10*t^4*hd
theorem right_boundary (t X Y Up H d : R)
    (hH : (1+t^2)*H=3-5*t+3*t^2)
    (hd : (t-1)^2*d=1) (hunit : IsUnit (1+t^2))
    (hrec : (t-1)^2*Y=t^2*Up-mu (t-1)*X) :
    (t-1)^2*(Y+H*X)-2*t^4*X*(1-2*H)*d=t^2*(Up+2*X):= by
  have h:= boundary_simplification t H d hH hd hunit
  linear_combination hrec+X*h
section Coefficients
variable (p : ℕ) [Fact p.Prime]
private theorem fifteen (hp : 7≤p) : (15:(Dz p)) ≠ 0:= by
  intro h
  have hh : p ∣ 15:= (ZMod.natCast_eq_zero_iff 15 p).mp (by exact_mod_cast h)
  rcases (Fact.out : p.Prime).dvd_mul.mp (show p ∣ 3*5 from hh) with h|h
  · have:= Nat.le_of_dvd (by decide : 0<3) h
    omega
  · have:= Nat.le_of_dvd (by decide : 0<5) h
    omega
end Coefficients
end Dty21
end

-- ShiftedVariation
section
open Finset
open scoped BigOperators
namespace Dty133
variable (p : ℕ) [Fact p.Prime]
def wt (B : ℕ→(Dz p)) (i : ℕ) : (Dz p):= (2*B i-B (i-1))*((i:(Dz p))⁻¹)^2
def wr (W D : ℕ→(Dz p)) (i : ℕ) : (Dz p):=
  (-1:(Dz p))^i*(i:(Dz p))^2*(W (i-1)*D i-W i*D (i-1))
def force (B D : ℕ→(Dz p)) (i : ℕ) : Prop:=
  ((i:(Dz p))+1)^2*D (i+1) - Dty28.μ p (i:(Dz p))*D i - (i:(Dz p))^2*D (i-1) =
     -2*wt p B (i+1)+wt p B i
private theorem wr_step (B W D : ℕ→(Dz p)) (j : ℕ)
    (hw : Dty28.recurrence p W (j+1)) (hd : force p B D (j+1)) :
    wr p W D (j+1+1)-wr p W D (j+1) =
      (-1:(Dz p))^(j+1+1)*W (j+1)*(-2*wt p B (j+1+1)+wt p B (j+1)):= by
  unfold wr force Dty28.recurrence at *
  simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one] at *
  simp only [pow_succ (-1:(Dz p))] at *
  linear_combination ((-1:(Dz p))^j)*W (j+1)*hd-((-1:(Dz p))^j)*D (j+1)*hw
end Dty133
end

-- ShiftedGreen
section
open Finset
open scoped BigOperators
namespace Dty21
variable {R : Type*} [CommRing R]
def ordin (t : R) (U : ℕ→R) (i : ℕ) : Prop:=
  ((i:R)+t+1)^2*U (i+1)-mu ((i:R)+t)*U i-((i:R)+t)^2*U (i-1)=0
def adjExact (t δ : R) (G d : ℕ→R) (i : ℕ) : Prop:=
  ((i:R)+t+1)^2*G (i+1)-mu ((i:R)+t)*G i-((i:R)+t)^2*G (i-1)=
    δ*(G (i+1)*d (i+1)+2*G i*(d (i+1)+d i)+4*G (i-1)*d i)
def weight (U G d : ℕ→R) (i : ℕ) : R:=
  (-1:R)^(i-1)*(2*U i-U (i-1))*(G i+2*G (i-1))*d i
def wr (t δ : R) (U G d : ℕ→R) (i : ℕ) : R:=
  (-1:R)^i*((i:R)+t)^2*(U (i-1)*G i-U i*G (i-1))+
  δ*(-1:R)^(i-1)*U (i-1)*(G i+2*G (i-1))*d i
private theorem step (t δ : R) (U G d : ℕ→R) (j : ℕ)
    (hu : ordin t U (j+1)) (hg : adjExact t δ G d (j+1)) :
    δ*weight U G d (j+1)=wr t δ U G d (j+1+1)-wr t δ U G d (j+1):= by
  unfold ordin adjExact at *
  unfold weight wr
  simp only [Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one,pow_succ (-1:R)] at *
  linear_combination -((-1:R)^j)*(U (j+1)*hg-G (j+1)*hu)
end Dty21
end

-- TracePolynomial
section
open Polynomial
open scoped Polynomial BigOperators
namespace Dty63
variable (p : ℕ) [Fact p.Prime]
private theorem translate_all (P : (Dz p)[X]) (h : P.comp (X+1)=P) (a : (Dz p)) :
    P.comp (X+C a)=P:= by
  suffices hh : ∀ n : ℕ, P.comp (X+C (n:(Dz p)))=P by
    simpa only [ZMod.natCast_zmod_val] using hh a.val
  intro n
  induction n with
  | zero=> simp
  | succ n ih=>
    rw [Nat.cast_succ, map_add, C_1]
    have he : (X+1 : (Dz p)[X]).comp (X+C (n:(Dz p)))=X+(C (n:(Dz p))+1):= by
      simp only [add_comp,X_comp,one_comp]
      ring
    rw [←he, ←comp_assoc, h, ih]
private theorem field_polynomial :
    (∏ a:(Dz p), ((X:(Dz p)[X])-C a)) = (X:(Dz p)[X])^p-X:= by
  let Q : (Dz p)[X]:= X^p-X
  have hp : 1<p:= (Fact.out : p.Prime).one_lt
  have hd : Q.natDegree=p:= FiniteField.X_pow_card_sub_X_natDegree_eq (Dz p) hp
  have hm : Q.Monic:= by
    unfold Q
    exact monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp)
  have hr : Q.roots = (Finset.univ : Finset (Dz p)).val:= by
    unfold Q
    have h:= @FiniteField.roots_X_pow_card_sub_X (Dz p) _ _
    simpa only [ZMod.card] using h
  have hc : Q.roots.card=Q.natDegree:= by
    rw [hr,hd]; simp [ZMod.card]
  have h:= prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc
  rw [hr] at h
  exact h
private theorem coeff_one_neg (P : (Dz p)[X]) :
    (P.comp (-X)).coeff 1 = -P.coeff 1:= by
  have he (F : (Dz p)[X]) : F.derivative.eval 0 = F.coeff 1:= by
    rw [←coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  rw [←he]
  simp [derivative_comp,eval_comp,he]
theorem even_translate_degree (hp2 : 2<p) (P : (Dz p)[X])
    (hT : P.comp (X+1)=P) (hE : P.comp (-X)=P)
    (h0 : P.coeff 0=0) (hdeg : P.natDegree≤2*p) :
    P=C P.leadingCoeff*(X^p-X)^2:= by
  have h2 : (2:(Dz p))≠0:= by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0<2) hp2
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h))
  have h1':= congrArg (fun f : (Dz p)[X]=> f.coeff 1) hE
  rw [coeff_one_neg] at h1'
  have h1 : P.coeff 1=0:= by
    have hx : (2:(Dz p))*P.coeff 1=0:= by linear_combination -h1'
    exact (mul_eq_zero.mp hx).resolve_left h2
  have hdiv : (X:(Dz p)[X])^2 ∣ P:= X_pow_dvd_iff.mpr (fun d hd=> by
    interval_cases d <;> assumption)
  have hd' (a : (Dz p)) : (X-C a)^2 ∣ P:= by
    rw [X_sub_C_pow_dvd_iff,translate_all p P hT a]
    exact hdiv
  have hv : (∏ a:(Dz p), ((X:(Dz p)[X])-C a)^2) ∣ P:= by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ h=> ?_) (fun a _=> hd' a)
    exact (pairwise_coprime_X_sub_C (Function.injective_id) h).pow
  rw [Finset.prod_pow, field_polynomial p] at hv
  have hp : 1<p:= (Fact.out : p.Prime).one_lt
  have hm : ((X:(Dz p)[X])^p-X).Monic:= monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp)
  apply eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (hm.pow 2) hv
  rw [natDegree_pow, FiniteField.X_pow_card_sub_X_natDegree_eq (Dz p) hp]
  simpa [Nat.mul_comm] using hdeg
end Dty63
end

-- TraceMatrix
section
open Polynomial Matrix
open scoped Polynomial Matrix
namespace Dty63
variable {R : Type*} [CommRing R]
def numerator (x : R) : (Dm R):=
  !![11*x*(x+1)+3,x^2; (x+1)^2,0]
def product (n : ℕ) (x : R) : (Dm R):=
  match n with
  | 0=> 1
  | k+1=> numerator (x+(k:R))*product k x
theorem product_from_right (n : ℕ) (x : R) :
    product (n+1) x=product n (x+1)*numerator x:= by
  induction n with
  | zero=> simp [product]
  | succ n ih=>
    rw [product,ih,product,Matrix.mul_assoc]
    congr 2
    push_cast
    ring
theorem numerator_flip (x : R) : numerator (-x-1)= (numerator x)ᵀ:= by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [numerator,transpose_apply] <;> ring
theorem product_flip (n : ℕ) (x : R) :
    product n (-x-(n:R)) = (product n x)ᵀ:= by
  induction n with
  | zero=> simp [product]
  | succ n ih=>
    have h1 : -x-((n+1:ℕ):R)=- (x+(n:R))-1:= by push_cast; ring
    have h2 : -x-((n+1:ℕ):R)+1= -x-(n:R):= by push_cast; ring
    rw [product_from_right,h2,h1,ih,numerator_flip,product,transpose_mul]
theorem trace_translate (n : ℕ) (hn : 0<n) (hc : (n:R)=0) (x : R) :
    trace (product n (x+1))=trace (product n x):= by
  obtain ⟨k,rfl⟩:= Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h0 : x+1+(k:R)=x:= by
    simp only [Nat.cast_succ] at hc
    linear_combination hc
  rw [product_from_right (R:=R) k x, product, h0, trace_mul_comm]
theorem trace_flip (n : ℕ) (hc : (n:R)=0) (x : R) :
    trace (product n (-x))=trace (product n x):= by
  simpa only [hc,sub_zero,trace_transpose] using congrArg trace (product_flip n x)
section RingMap
variable {S : Type*} [CommRing S]
theorem numerator_map (f : R→+*S) (x : R) : (numerator x).map f=numerator (f x):= by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [numerator,Matrix.map_apply,map_ofNat]
theorem product_map (f : R→+*S) (n : ℕ) (x : R) :
    (product n x).map f=product n (f x):= by
  induction n with
  | zero=> simp [product,Matrix.map_one]
  | succ n ih=>
    rw [product, Matrix.map_mul, numerator_map, ih, product, map_add, map_natCast]
theorem trace_map_hom (f : R→+*S) (A : (Dm R)) : f (trace A)=trace (A.map f):= by
  simp [trace, Matrix.map_apply, Matrix.diag]
end RingMap
theorem raw_translation (p : ℕ) [Fact p.Prime] :
    (trace (product p (X:(ZMod p)[X]))).comp (X+1)=trace (product p (X:(ZMod p)[X])):= by
  let f : (ZMod p)[X]→+* (ZMod p)[X]:= compRingHom (X+1)
  change f (trace (product p X))=_
  rw [trace_map_hom, product_map]
  have hc : (p:(ZMod p)[X])=0:= by rw [← Polynomial.C_eq_natCast,ZMod.natCast_self,map_zero]
  have hf : f X = X+1:= X_comp
  rw [hf]
  exact trace_translate p (Fact.out : p.Prime).pos hc (X:(ZMod p)[X])
theorem raw_even (p : ℕ) [Fact p.Prime] :
    (trace (product p (X:(ZMod p)[X]))).comp (-X)=trace (product p (X:(ZMod p)[X])):= by
  let f : (ZMod p)[X]→+* (ZMod p)[X]:= compRingHom (-X)
  change f (trace (product p X))=_
  rw [trace_map_hom, product_map]
  have hc : (p:(ZMod p)[X])=0:= by rw [← Polynomial.C_eq_natCast,ZMod.natCast_self,map_zero]
  have hf : f X = -X:= X_comp
  rw [hf]
  exact trace_flip p hc (X:(ZMod p)[X])
end Dty63
end

-- TraceValue
section
open Polynomial Matrix Finset
open scoped Polynomial Matrix BigOperators
namespace Dty63
variable (p : ℕ) [Fact p.Prime]
def lead : (Dkm p):= !![11,1;1,0]
noncomputable def quad (a b c : (Dz p)) : (Dz p)[X]:= C a*X^2+C b*X+C c
private theorem quad_degree (a b c : (Dz p)) : (quad p a b c).natDegree≤2:= by
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · exact natDegree_mul_le.trans (by simp)
    · exact natDegree_mul_le.trans (by simp)
  · simp
private theorem quad_coeff (a b c : (Dz p)) : (quad p a b c).coeff 2=a:= by
  simp [quad,coeff_add,coeff_C_mul,coeff_X_pow]
private theorem numerator_00 (a : (Dz p)) :
    numerator (X+C a) 0 0=quad p 11 (11*(2*a+1)) (11*a*(a+1)+3):= by
  simp only [numerator, Matrix.cons_val_zero, Matrix.of_apply, quad, C_add, C_mul, map_ofNat, map_one]
  ring
private theorem numerator_01 (a : (Dz p)) :
    numerator (X+C a) 0 1=quad p 1 (2*a) (a^2):= by
  simp [numerator,quad,C_mul,map_pow,map_ofNat]
  ring
private theorem numerator_10 (a : (Dz p)) :
    numerator (X+C a) 1 0=quad p 1 (2*(a+1)) ((a+1)^2):= by
  simp [numerator,quad,C_mul,map_pow,map_ofNat]
  ring
private theorem numerator_degree (a : (Dz p)) (i j : Fin 2) :
    (numerator (X+C a) i j).natDegree≤2:= by
  fin_cases i <;> fin_cases j
  · change (numerator (X+C a) 0 0).natDegree≤2
    rw [numerator_00]; exact quad_degree p _ _ _
  · change (numerator (X+C a) 0 1).natDegree≤2
    rw [numerator_01]; exact quad_degree p _ _ _
  · change (numerator (X+C a) 1 0).natDegree≤2
    rw [numerator_10]; exact quad_degree p _ _ _
  · simp [numerator]
private theorem numerator_lead (a : (Dz p)) (i j : Fin 2) :
    (numerator (X+C a) i j).coeff 2=lead p i j:= by
  fin_cases i <;> fin_cases j
  · change (numerator (X+C a) 0 0).coeff 2=lead p 0 0
    rw [numerator_00,quad_coeff]; simp [lead]
  · change (numerator (X+C a) 0 1).coeff 2=lead p 0 1
    rw [numerator_01,quad_coeff]; simp [lead]
  · change (numerator (X+C a) 1 0).coeff 2=lead p 1 0
    rw [numerator_10,quad_coeff]; simp [lead]
  · simp [numerator,lead]
theorem raw_degree_entries (n : ℕ) (i j : Fin 2) :
    (product n (X:(Dz p)[X]) i j).natDegree≤2*n:= by
  induction n generalizing i j with
  | zero=> by_cases h : i=j <;> simp [product,Matrix.one_apply,h]
  | succ n ih=>
    rw [product, Matrix.mul_apply,←Polynomial.C_eq_natCast]
    apply natDegree_sum_le_of_forall_le
    intro k hk
    exact natDegree_mul_le.trans (by
      have h:= numerator_degree p (n:(Dz p)) i k
      have h':= ih k j
      omega)
theorem raw_lead_entries (n : ℕ) (i j : Fin 2) :
    (product n (X:(Dz p)[X]) i j).coeff (2*n)=(lead p ^ n) i j:= by
  induction n generalizing i j with
  | zero=> by_cases h : i=j <;> simp [product,Matrix.one_apply,h]
  | succ n ih=>
    rw [product,pow_succ',Matrix.mul_apply,Matrix.mul_apply,
      ←Polynomial.C_eq_natCast, finsetSum_coeff]
    refine sum_congr rfl (fun k _=> ?_)
    rw [show 2*(n+1)=2+2*n by omega,
      coeff_mul_add_eq_of_natDegree_le (numerator_degree p (n:(Dz p)) i k) (raw_degree_entries p n k j),
      numerator_lead,ih]
theorem raw_degree (n : ℕ) : (trace (product n (X:(Dz p)[X]))).natDegree≤2*n:= by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact raw_degree_entries p n i i
theorem raw_lead : (trace (product p (X:(Dz p)[X]))).coeff (2*p)=11:= by
  have h : (trace (product p (X:(Dz p)[X]))).coeff (2*p)=trace (lead p ^ p):= by
    unfold trace
    rw [finsetSum_coeff]
    exact sum_congr rfl (fun i _=> raw_lead_entries p p i i)
  rw [h, ZMod.trace_pow_card]
  have hlead : trace (lead p)=11:= by simp [trace,Fin.sum_univ_two,Matrix.diag,lead]
  rw [hlead,ZMod.pow_card]
def scale (n : ℕ) : (Dz p):= ∏ k∈range n, ((k:(Dz p))+1)^2
def col (n : ℕ) : (Dkm p):=
  !![(Dty13.B n:(Dz p)),0; (Dty13.B (n-1):(Dz p)),0]
theorem origin_multiplication (n : ℕ) (hn : 0<n) :
    numerator (n:(Dz p))*col p n=((n:(Dz p))+1)^2 • col p (n+1):= by
  have h:= Dty126.recurrence_B p n hn
  unfold Dty28.recurrence Dty28.μ at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [numerator,col,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul] <;> try ring
  rw [Nat.add_comm 1 n]
  linear_combination -h
theorem origin_loop (n : ℕ) (hn : 0<n) :
    product n (0:(Dz p))=scale p n • col p n:= by
  obtain ⟨k,rfl⟩:= Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k with
  | zero=>
    have hb0 : Dty13.B 0=1:= by decide
    have hb1 : Dty13.B 1=3:= by decide
    ext i j
    fin_cases i <;> fin_cases j <;> simp [product,numerator,scale,col,hb0,hb1,smul_eq_mul]
  | succ k ih=>
    simp only [Nat.succ_eq_add_one] at ih ⊢
    rw [product,ih (by omega),zero_add,mul_smul_comm,origin_multiplication p _ (by omega),smul_smul]
    simp only [scale,Finset.prod_range_succ]
theorem origin_zero : product p (0:(Dz p))=0:= by
  rw [origin_loop p p (Fact.out : p.Prime).pos]
  have hs : scale p p=0:= by
    unfold scale
    apply Finset.prod_eq_zero (i:=p-1) (Finset.mem_range.mpr (by have:= (Fact.out : p.Prime).pos; omega))
    rw [Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one, ZMod.natCast_self, zero_sub, neg_add_cancel, zero_pow (by decide)]
  rw [hs, zero_smul]
theorem raw_origin : (trace (product p (X:(Dz p)[X]))).coeff 0 = 0:= by
  let f : (Dz p)[X]→+*(Dz p):= evalRingHom 0
  rw [coeff_zero_eq_eval_zero]
  change f (trace (product p X))=_
  rw [trace_map_hom,product_map]
  have hf : f X=0:= eval_X
  rw [hf,origin_zero p,trace_zero]
theorem apery_trace_polynomial (hp2 : 2<p) :
    trace (product p (X:(Dz p)[X]))=C 11*(X^p-X)^2:= by
  let T:= trace (product p (X:(Dz p)[X]))
  have he : T=C T.leadingCoeff*(X^p-X)^2:=
    even_translate_degree p hp2 T (raw_translation p) (raw_even p) (raw_origin p) (raw_degree p p)
  have hl:= congrArg (fun g:(Dz p)[X]=> g.coeff (2*p)) he
  have hp : 1<p:= (Fact.out : p.Prime).one_lt
  have hm : ((X:(Dz p)[X])^p-X).Monic:= monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp)
  have hdeg : (((X:(Dz p)[X])^p-X)^2).natDegree=2*p:= by
    rw [natDegree_pow,FiniteField.X_pow_card_sub_X_natDegree_eq (Dz p) hp,Nat.mul_comm]
  rw [coeff_C_mul,←hdeg,coeff_natDegree,(hm.pow 2).leadingCoeff,mul_one,hdeg] at hl
  have hlead : T.leadingCoeff=11:= hl.symm.trans (raw_lead p)
  simpa only [T,hlead] using he
end Dty63
end

-- ShiftTrace
section
open Polynomial Matrix Finset
open scoped Polynomial Matrix BigOperators
namespace Dty63
section shifted
variable {R : Type*} [CommRing R]
def shiftedScale (t : R) (n : ℕ) : R:=
  ∏ k∈range n, ((k:R)+t+1)^2
def columns (z : R) (U W : ℕ→R) (n : ℕ) : (Dm R):=
  !![U n,z*W n; U (n-1),z*W (n-1)]
private theorem step_columns (t z : R) (U W : ℕ→R) (n : ℕ)
    (hU : Dty21.ordin t U n) (hW : Dty21.ordin t W n) :
    numerator (t+(n:R))*columns z U W n = ((n:R)+t+1)^2 • columns z U W (n+1):= by
  unfold Dty21.ordin Dty21.mu at hU hW
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [numerator,columns,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul] <;>
    first | linear_combination -hU | linear_combination -z*hW | ring
end shifted
section reduction
variable (p : ℕ) [Fact p.Prime]
variable {R : Type*} [CommRing R]
end reduction
end Dty63
end

-- DualShift
section
open Finset Matrix Dty21
open scoped Matrix BigOperators
namespace Dty63
variable {R : Type*} [CommRing R]
def edge (n : ℕ) (t : R) (U : ℕ→R) : R:=
  mu (((n-1:ℕ):R)+t)*U (n-1)+(((n-1:ℕ):R)+t)^2*U (n-2)
theorem last_matrix (n : ℕ) (hn : 2≤n) (t z : R) (U W : ℕ→R)
    (h : product (n-1) t=shiftedScale t (n-1) • columns z U W (n-1)) :
    product n t = shiftedScale t (n-1) •
      (!![edge n t U, z*edge n t W; ((n:R)+t)^2*U (n-1), ((n:R)+t)^2*z*W (n-1)] : (Dm R)):= by
  have hp : product n t = numerator (t+((n-1:ℕ):R))*product (n-1) t:= by
    nth_rw 1 [show n=n-1+1 by omega]
    rfl
  rw [hp,h,mul_smul_comm]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [numerator,columns,edge,mu,Matrix.mul_apply,Fin.sum_univ_two,
      show n-1-1=n-2 by omega,Nat.cast_sub (by omega : 1≤n)] <;> ring
theorem scale_reflection (n : ℕ) (hn : 2≤n) (t : R) :
    shiftedScale (-t-(n:R)) (n-1)=shiftedScale t (n-1):= by
  unfold shiftedScale
  refine prod_bij (fun k _=> n-2-k) ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_range] at hk ⊢; omega
  · intro a ha b hb h; rw [mem_range] at ha hb; omega
  · intro k hk; rw [mem_range] at hk
    exact ⟨n-2-k,mem_range.mpr (by omega),by omega⟩
  · intro k hk
    rw [mem_range] at hk
    rw [Nat.cast_sub (by omega : k≤n-2),Nat.cast_sub hn,Nat.cast_ofNat]
    ring
end Dty63
end

-- ShiftedDeformation
section
open Finset Dty21
open scoped BigOperators
namespace Dty91
variable {R : Type*} [CommRing R]
abbrev A (n : ℕ) (t : R) : R:= (n:R)+t
def row (n : ℕ) (a : R) (u : ℕ→R) (x : R) : R:=
  ∑ k∈range n, Dty4.term x (a^2) u k
def mirror (n : ℕ) (t : R) (u : ℕ→R) (i : ℕ) : R:=
  (-1:R)^i*row n (A n t) u (-(i:R)-1-t)
private theorem normalize (x t a b c d e : R) (hd : x^2*d=1) (he : (x+1)^2*e=1)
    (hr : Dty4.ca (-x-1) t*c + Dty4.cb (-x-1) t*b - Dty4.cc (-x-1) t*a=0) :
    (x+1)^2*a-mu x*b-x^2*c =
      t^2*(a*e+2*b*(e+d)+4*c*d):= by
  have hx : IsUnit x:= isUnit_iff_exists_inv.mpr ⟨x*d,by linear_combination hd⟩
  have hy : IsUnit (x+1):= isUnit_iff_exists_inv.mpr ⟨(x+1)*e,by linear_combination he⟩
  apply ((hx.pow 3).mul (hy.pow 2)).mul_left_inj.mp
  unfold Dty4.ca Dty4.cb Dty4.cc at hr
  unfold mu
  linear_combination hr - x*(x+1)^2*t^2*(2*b+4*c)*hd - x^3*t^2*(a+2*b)*he
private theorem down_zero (x a : R) {j k : ℕ} (hj : j<k) (hz : (x-(j:R))^2=a^2) :
    Dty4.down x (a^2) k=0:= by
  unfold Dty4.down
  exact prod_eq_zero (mem_range.mpr hj) (sub_eq_zero.mpr hz)
private theorem up_zero (x : R) {j k : ℕ} (hj : j<k) (hz : x+(j:R)+1=0) :
    Dty4.up x k=0:= by
  unfold Dty4.up
  exact prod_eq_zero (mem_range.mpr hj) hz
private theorem row_single (n : ℕ) (hn : 0<n) (a : R) (u : ℕ→R) (hu0 : u 0=1)
    (x : R) (hx : ∀ k, 0<k→ k<n→ Dty4.term x (a^2) u k=0) : row n a u x=1:= by
  unfold row
  rw [show n=n-1+1 by omega,sum_range_succ']
  simp only [Dty4.term,Dty4.down,Dty4.up,prod_range_zero,hu0,one_mul]
  have hZ : (∑ j∈range (n-1), Dty4.term x (a^2) u (j+1))=0:=
    sum_eq_zero (fun j hj=> hx (j+1) (by omega) (by have:= mem_range.mp hj; omega))
  unfold Dty4.term Dty4.down Dty4.up at hZ
  rw [hZ,zero_add]
private theorem row_double (n : ℕ) (hn : 2≤n) (a : R) (u : ℕ→R) (hu0 : u 0=1) (x : R)
    (hx : ∀ k, 2≤k→ k<n→ Dty4.term x (a^2) u k=0) :
    row n a u x=1+u 1*(x^2-a^2)*(x+1):= by
  unfold row
  have hsplit:= sum_range_add (Dty4.term x (a^2) u) 2 (n-2)
  rw [show 2+(n-2)=n by omega] at hsplit
  rw [hsplit,sum_eq_zero (f:=fun j=>Dty4.term x (a^2) u (2+j)) (by
    intro j hj
    exact hx _ (by omega) (by have:= mem_range.mp hj;omega)),add_zero]
  simp [Dty4.term,Dty4.down,Dty4.up,sum_range_succ,hu0]
end Dty91
end

-- DoubleGreen
section
open Finset Dty21
open scoped BigOperators
namespace Dty99
variable {R : Type*} [CommRing R]
def forward (t δ : R) (U d : ℕ→R) (i : ℕ) : Prop:=
  ((i:R)+t+1)^2*U (i+1)-mu ((i:R)+t)*U i-((i:R)+t)^2*U (i-1)=
    δ*(-2*(2*U (i+1)-U i)*d (i+1)+(2*U i-U (i-1))*d i)
def dw (t δ τ : R) (U G d : ℕ→R) (i : ℕ) : R:=
  wr t δ U G d i+2*τ*(-1:R)^(i-1)*G (i-1)*(2*U i-U (i-1))*d i
theorem step (t δ τ : R) (U G d : ℕ→R) (j : ℕ)
    (hu : forward t τ U d (j+1)) (hg : adjExact t δ G d (j+1)) :
    (δ-τ)*weight U G d (j+1)=dw t δ τ U G d (j+1+1)-dw t δ τ U G d (j+1):= by
  unfold forward adjExact at *
  unfold dw wr weight
  simp only [Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one,pow_succ (-1:R)] at *
  linear_combination -((-1:R)^j)*(U (j+1)*hg-G (j+1)*hu)
def edge (a τ d P X E : R) : R:=
  (a^2+4*τ*d)*P+(2*a^2-2*τ*d)*X-E
end Dty99
end

-- ForwardDeform
section
open Finset Dty21
open scoped BigOperators
namespace Dty91
variable {R : Type*} [CommRing R]
def plain (n : ℕ) (t : R) (u : ℕ→R) (i : ℕ) : R:=
  row n t u ((i:R)+t)
theorem rational_normalize (x u a b c d e D : R)
    (hd : x^2*d=1) (he : (x+1)^2*e=1)
    (h : Dty4.ca x u*a-Dty4.cb x u*b-Dty4.cc x u*c=D) :
    ((x+1)^2+4*u^2*e)*a-(mu x+2*u^2*(d+e))*b-(x^2-u^2*d)*c =
      D*(d*e^2*(x+1)):= by
  have hx : IsUnit x:= isUnit_iff_exists_inv.mpr ⟨x*d,by linear_combination hd⟩
  have hy : IsUnit (x+1):= isUnit_iff_exists_inv.mpr ⟨(x+1)*e,by linear_combination he⟩
  let L:= x^2*(x+1)^3
  have hun : IsUnit L:= (hx.pow 2).mul (hy.pow 3)
  have hn : L* (((x+1)^2+4*u^2*e)*a-(mu x+2*u^2*(d+e))*b-(x^2-u^2*d)*c) =
      Dty4.ca x u*a-Dty4.cb x u*b-Dty4.cc x u*c:= by
    unfold L Dty4.ca Dty4.cb Dty4.cc mu
    linear_combination
      (4*u^2*x^2*(x+1)*a-2*u^2*x^2*(x+1)*b)*he+
      ((-2*u^2*b+u^2*c)*(x+1)^3)*hd
  have hi : L*(d*e^2*(x+1))=1:= by
    unfold L
    linear_combination ((x+1)^2*e)^2*hd+((x+1)^2*e+1)*he
  apply hun.mul_right_inj.mp
  rw [hn,h,mul_left_comm L D,hi,mul_one]
theorem plain_forward (n : ℕ) (t : R) (u d : ℕ→R)
    (hu : ∀ k<n-1, u (k+1)*((k:R)+1)*(((k:R)+1)^2+t^2)=u k)
    (hd : ∀ (i : ℕ), 0 < i→ i<n→ ((i:R)+t)^2*d i=1)
    (i : ℕ) (hi : 0 < i) (hin : i+1<n) :
    Dty99.forward t (t^4) (plain n t u) d i:= by
  let x : R:= (i:R)+t
  have hz : Dty4.term x (t^2) u (n-1)=0:= by
    have hf : Dty4.down x (t^2) (n-1)=0:= by
      unfold Dty4.down
      apply prod_eq_zero (i:=i) (mem_range.mpr (by omega))
      dsimp only [x]
      ring
    rw [Dty4.term,hf,mul_zero,zero_mul]
  have hr:= Dty4.recurrence x (t^2) u (n-1) hu hz
  rw [show n-1+1=n by omega] at hr
  change Dty4.ca x (t^2)*row n t u (x+1) =
    Dty4.cb x (t^2)*row n t u x+Dty4.cc x (t^2)*row n t u (x-1) at hr
  have ha:= hd i hi (by omega)
  have hb : (x+1)^2*d (i+1)=1:= by convert hd (i+1) (by omega) hin using 2; dsimp only [x]; push_cast;ring
  have hn:= rational_normalize x (t^2) (row n t u (x+1)) (row n t u x) (row n t u (x-1)) (d i) (d (i+1)) 0 ha hb (by linear_combination hr)
  simp only [zero_mul] at hn
  unfold Dty99.forward plain
  have hpv : ((i+1:ℕ):R)+t=x+1:= by dsimp only [x]; push_cast; ring
  have hp0 : 1 ≤ i:= by omega
  have hprev : ((i-1:ℕ):R)+t=x-1:= by dsimp only [x]; rw [Nat.cast_sub hp0, Nat.cast_one]; ring
  rw [hpv,hprev]
  dsimp only [x] at hn ⊢
  linear_combination hn
end Dty91
end

-- VertexGauge
section
namespace Dty64
variable {R : Type*} [CommRing R]
def mu (x : R) : R:= 11*x*(x+1)+3
def project : Matrix (Fin 2) (Fin 2) R:= !![4,-2;-2,1]
def complement : Matrix (Fin 2) (Fin 2) R:= !![1,2;2,4]
theorem endpoint (q m v : R) (h : (1+q^2)*m=2*q^2-3) (hv : v=q^4) :
    3+(1-v)*m+2*v=5*q^2:= by
  rw [hv]
  linear_combination (1-q^2)*h
theorem first (x h : R) (hh : (1+x^2)*h=3+5*x+3*x^2) :
    ((x+1)^4+4*x^4)*h = (mu x+2*x^2)*(x+1)^2+2*x^4:= by
  unfold mu
  linear_combination (5*x^2+4*x+1)*hh
end Dty64
end

-- VertexHypergeom
section
namespace Dty127
open Finset Dty4 Dty91
noncomputable section
def denom (q k : ℕ) : ℚ:=
  ∏ j∈range k, ((j:ℚ)+1)*(((j:ℚ)+1)^2+(q:ℚ)^2)
def weights (q k : ℕ) : ℚ:= (denom q k)⁻¹
lemma denom_pos (q k : ℕ) : 0 < denom q k:= by
  unfold denom
  apply prod_pos
  intro j hj
  positivity
@[simp] theorem weights_zero (q : ℕ) : weights q 0 = 1:= by simp [weights,denom]
theorem weights_step (q k : ℕ) :
    weights q (k+1)*((k:ℚ)+1)*(((k:ℚ)+1)^2+(q:ℚ)^2)=weights q k:= by
  unfold weights
  have h : denom q (k+1)=denom q k*(((k:ℚ)+1)*(((k:ℚ)+1)^2+(q:ℚ)^2)):= by
    unfold denom
    rw [prod_range_succ]
  rw [h]
  have hk : 0 < (((k:ℚ)+1)*(((k:ℚ)+1)^2+(q:ℚ)^2)):= by positivity
  field_simp [(denom_pos q k).ne',hk.ne']
def P (q : ℕ) (x : ℚ):= row q (-(q:ℚ)) (weights q) x
private theorem term_down_zero (q : ℕ) (x : ℚ) {k j : ℕ} (hj : j<k)
    (hz : (x-(j:ℚ))^2=(-(q:ℚ))^2) :
    term x ((-(q:ℚ))^2) (weights q) k=0:= by
  have he : down x ((-(q:ℚ))^2) k=0:= by
    exact prod_eq_zero (mem_range.mpr hj) (sub_eq_zero.mpr hz)
  unfold term
  rw [he,mul_zero,zero_mul]
private theorem term_up_zero (q : ℕ) (x : ℚ) {k j : ℕ} (hj : j<k)
    (hz : x+(j:ℚ)+1=0) : term x ((-(q:ℚ))^2) (weights q) k=0:= by
  have he : up x k=0:= by exact prod_eq_zero (mem_range.mpr hj) hz
  simp [term,he]
lemma one_term (q : ℕ) (x : ℚ) (hq : 0<q)
    (hz : ∀ k, 0<k→ k<q→ term x ((-(q:ℚ))^2) (weights q) k=0) :
    P q x=1:= by
  unfold P row
  obtain ⟨j,rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
  rw [sum_range_succ']
  have h1 : (∑ k∈range j,term x ((-(j+1:ℕ):ℚ)^2) (weights (j+1)) (k+1))=0:= by
    apply sum_eq_zero
    intro k hk
    exact hz (k+1) (by omega) (by simp only [mem_range] at hk; omega)
  rw [h1,zero_add]
  simp [term,down,up]
lemma two_terms (q : ℕ) (x : ℚ) (hq : 2≤q)
    (hz : ∀ k, 2≤k→ k<q→ term x ((-(q:ℚ))^2) (weights q) k=0) :
    P q x=1+term x ((-(q:ℚ))^2) (weights q) 1:= by
  unfold P row
  have hq' : q=2+(q-2):= by omega
  nth_rw 1 [hq']
  rw [sum_range_add]
  have h1 : (∑ k∈range (q-2),term x ((-(q:ℚ))^2) (weights q) (2+k))=0:= by
    apply sum_eq_zero
    intro k hk
    exact hz (2+k) (by omega) (by simp only [mem_range] at hk; omega)
  rw [h1,add_zero]
  simp [sum_range_succ,term,down,up]
theorem at_start (q : ℕ) (hq : 0<q) : P q (-(q:ℚ))=1:= by
  apply one_term q _ hq
  intro k hk _
  apply term_down_zero q _ hk
  norm_num
theorem at_end (q : ℕ) (hq : 0<q) : P q (-1)=1:= by
  apply one_term q _ hq
  intro k hk _
  apply term_up_zero q _ hk
  norm_num
theorem before_end (q : ℕ) (hq : 2≤q) :
    P q (-2)=(2*(q:ℚ)^2-3)/(1+(q:ℚ)^2):= by
  rw [two_terms q _ hq]
  · simp [term,down,up,weights,denom]
    have hn : (1:ℚ)+(q:ℚ)^2 ≠ 0:= by positivity
    field_simp [hn]
    <;> ring
  · intro k hk _
    apply term_up_zero q _ (show 1<k by omega)
    norm_num
theorem after_start (q : ℕ) (hq : 2≤q) :
    P q (1-(q:ℚ))=(3+5*(-(q:ℚ))+3*(q:ℚ)^2)/(1+(q:ℚ)^2):= by
  rw [two_terms q _ hq]
  · simp [term,down,up,weights,denom]
    have hn : (1:ℚ)+(q:ℚ)^2 ≠ 0:= by positivity
    field_simp [hn]
    <;> ring
  · intro k hk _
    apply term_down_zero q _ (show 1<k by omega)
    push_cast
    ring
end
end Dty127
end

-- VertexAction
section
namespace Dty79
open Matrix Dty0 Dty90
noncomputable section
variable {F : Type*} [Field F]
def J : Mat F:= !![4,-2;-2,1]
theorem impulse_vec (u a b : F) (h : 1+4*u≠0) :
    (impulse J u).mulVec ![a,b] =
      ![(a+2*u*b)/(1+4*u), (2*u*a+(1+3*u)*b)/(1+4*u)]:= by
  have h' : 1+u*4≠0:= by simpa only [mul_comm u 4] using h
  ext i
  fin_cases i <;> simp [impulse,J,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.one_apply] <;>
    field_simp [h,h'] <;> ring
theorem step_vec (x a b : F) (hx : x+1≠0) :
    (step x).mulVec ![a,b] = ![(Dty64.mu x*a+x^2*b)/(x+1)^2,a]:= by
  ext i
  fin_cases i <;> simp [step,num,Dty64.mu,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hx] <;>
    field_simp [hx] <;> ring
theorem gauge_vec (x u v f g h : F) (hx : x+1≠0) (hv : 1+4*v≠0)
    (he : (x+1)^2*(1+4*v)*h =
      (Dty64.mu x+2*v*(x+1)^2)*g+x^2*((1-u)*f+2*u*g)) :
    (impulse J v * step x).mulVec ![g,(1-u)*f+2*u*g] =
       ![h,(1-v)*g+2*v*h]:= by
  rw [←mulVec_mulVec,step_vec x _ _ hx,impulse_vec v _ _ hv]
  have hfirst : (Dty64.mu x*g+x^2*((1-u)*f+2*u*g))/(x+1)^2 =
      (1+4*v)*h-2*v*g:= by
    apply (div_eq_iff (pow_ne_zero _ hx)).mpr
    linear_combination -he
  rw [hfirst]
  have hv' : 1+v*4≠0:= by simpa only [mul_comm v 4] using hv
  ext i
  fin_cases i <;> simp <;> field_simp [hv,hv'] <;> ring
end
end Dty79
end

-- VertexTransition
section
namespace Dty34
open Matrix Dty127 Dty79 Dty90
  Dty0 Dty91
noncomputable section
def x (q j : ℕ) : ℚ:= (j:ℚ)-(q:ℚ)
def u (q j : ℕ) : ℚ:= (q:ℚ)^4/(x q j)^4
def H (q j : ℕ) : Fin 2→ ℚ:=
  ![P q (x q j), (1-u q j)*P q (x q j-1)+2*(u q j)*P q (x q j)]
lemma x_succ (q j : ℕ) : x q (j+1)=x q j+1:= by unfold x; push_cast; ring
lemma x_prev {q j : ℕ} (h : 0 < j) : x q (j-1)=x q j-1:= by
  unfold x
  rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]
  ring
lemma x_ne (q j : ℕ) (hj : j < q) : x q j ≠ 0:= by
  unfold x
  exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_lt hj))
lemma vertex_den (q j : ℕ) : 1+4*u q j ≠ 0:= by
  unfold u
  positivity
theorem initial_state (q : ℕ) (hq : 0 < q) : H q 0 = ![1,2]:= by
  have hq0 : (q:ℚ) ≠ 0:= Nat.cast_ne_zero.mpr (by omega)
  have hu : u q 0=1:= by
    simp only [u,x,Nat.cast_zero,zero_sub]
    rw [show (-(q:ℚ))^4=(q:ℚ)^4 by ring,div_self (pow_ne_zero _ hq0)]
  simp [H,x,hu,at_start q hq]
theorem first_step (q : ℕ) (hq : 2 ≤ q) :
    (impulse J (u q 1)*step (x q 0)).mulVec (H q 0)=H q 1:= by
  let t:= x q 0
  have ht : t=-(q:ℚ):= by simp [t,x]
  have h1 : x q 1=t+1:= x_succ q 0
  have ht0 : t≠0:= x_ne q 0 (by omega)
  have ht1 : t+1≠0:= by rw [←h1]; exact x_ne q 1 (by omega)
  rw [H,H,h1,show t+1-1=t by ring]
  apply gauge_vec _ _ _ _ _ _ ht1 (vertex_den q 1)
  change (t+1)^2*(1+4*u q 1)*P q (t+1) =
    (Dty64.mu t+2*u q 1*(t+1)^2)*P q t+
      t^2*((1-u q 0)*P q (t-1)+2*u q 0*P q t)
  have hq0 : (q:ℚ)≠0:= Nat.cast_ne_zero.mpr (by omega)
  have hu : u q 0=1:= by
    unfold u
    change (q:ℚ)^4/t^4=1
    rw [ht,show (-(q:ℚ))^4=(q:ℚ)^4 by ring,div_self (pow_ne_zero _ hq0)]
  have hP : P q t=1:= by rw [ht,at_start q (by omega)]
  have hF : (1+t^2)*P q (t+1)=3+5*t+3*t^2:= by
    rw [ht,show -(q:ℚ)+1=1-(q:ℚ) by ring,after_start q hq]
    have hn : 1+(q:ℚ)^2≠0:= by positivity
    field_simp [hn]
  have hv : (t+1)^4*u q 1=t^4:= by
    unfold u
    rw [h1,mul_div_cancel₀ _ (pow_ne_zero _ ht1),ht]
    ring
  have hG:= Dty64.first t (P q (t+1)) hF
  rw [hP,hu]
  apply mul_left_cancel₀ (pow_ne_zero 2 ht1)
  linear_combination hG + (4*P q (t+1)-2)*hv
theorem actual_step (q j : ℕ) (hj : 0 < j) (hjq : j+1 < q) :
    (impulse J (u q (j+1))*step (x q j)).mulVec (H q j) = H q (j+1):= by
  have hx:= x_ne q j (by omega)
  have hy:= x_ne q (j+1) hjq
  rw [x_succ] at hy
  rw [H,H,x_succ,show x q j+1-1=x q j by ring]
  apply gauge_vec _ _ _ _ _ _ hy (vertex_den q (j+1))
  let d (i : ℕ):= ((x q i)^2)⁻¹
  have hd (i : ℕ) (hi : 0 < i) (hiq : i < q) : ((i:ℚ)+(-(q:ℚ)))^2*d i=1:= by
    dsimp [d,x]
    rw [←sub_eq_add_neg]
    exact mul_inv_cancel₀ (pow_ne_zero _ (x_ne q i hiq))
  have hf:= plain_forward q (-(q:ℚ)) (weights q) d
    (fun k _=> by simpa using weights_step q k) hd j hj hjq
  unfold Dty99.forward plain d at hf
  simp only [←sub_eq_add_neg] at hf
  change (x q j+1)^2*P q (x q (j+1))-Dty21.mu (x q j)*P q (x q j)-
    (x q j)^2*P q (x q (j-1))=
    (-(q:ℚ))^4*(-2*(2*P q (x q (j+1))-P q (x q j))*((x q (j+1))^2)⁻¹+
      (2*P q (x q j)-P q (x q (j-1)))*((x q j)^2)⁻¹) at hf
  rw [show (-(q:ℚ))^4=(q:ℚ)^4 by ring,x_succ,x_prev hj] at hf
  have hu : (x q j)^2 * u q j = (q:ℚ)^4*((x q j)^2)⁻¹:= by
    unfold u
    field_simp [hx]
  have hv : (x q j+1)^2 * u q (j+1) = (q:ℚ)^4*((x q j+1)^2)⁻¹:= by
    unfold u
    rw [x_succ]
    field_simp [hy]
  simp only [Dty64.mu,Dty21.mu] at hf ⊢
  linear_combination hf + 4*P q (x q j+1)*hv - 2*P q (x q j)*hv -
    (2*P q (x q j)-P q (x q j-1))*hu
theorem endpoint_num (q : ℕ) (hq : 2 ≤ q) :
    ((num (-1:ℚ)).mulVec (H q (q-1))) 0 = 5*(q:ℚ)^2:= by
  have hx : x q (q-1)=-1:= by
    unfold x
    rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
    ring
  have hu : u q (q-1)=(q:ℚ)^4:= by norm_num [u,hx]
  have hfin:= at_end q (by omega)
  have hprev:= before_end q hq
  have hn : 1+(q:ℚ)^2 ≠ 0:= by positivity
  have h0 : (1+(q:ℚ)^2)*P q (-2)=2*(q:ℚ)^2-3:= by
    rw [hprev,mul_div_cancel₀ _ hn]
  have he:= Dty64.endpoint (q:ℚ) (P q (-2)) ((q:ℚ)^4) h0 rfl
  simp [num,Matrix.mulVec,dotProduct,Fin.sum_univ_two,H,hx,hu,hfin]
  rw [show (-1:ℚ)-1=-2 by norm_num]
  linear_combination he
def evolved (q j : ℕ) : Fin 2→ ℚ:=
  if j=0 then ![1,2] else
    (impulse J (u q j)*deform J ((q:ℚ)^4) (-(q:ℚ)) j).mulVec ![1,2]
theorem evolved_exact (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hjq : j < q) :
    evolved q j = H q j:= by
  induction j with
  | zero=> simp [evolved,initial_state q (by omega)]
  | succ j ih=>
    by_cases hj : j=0
    · subst j
      have he:= first_step q hq
      rw [initial_state q (by omega)] at he
      simpa [evolved,deform,x] using he
    · have hprev:= ih (by omega)
      have he:= actual_step q j (by omega) hjq
      rw [←hprev] at he
      simp only [evolved,if_neg hj] at he
      rw [evolved,if_neg (by omega : j+1≠0),deform,if_neg hj]
      have hs : -(q:ℚ)+(j:ℚ)=x q j:= by unfold x; ring
      rw [hs]
      change (impulse J (u q (j+1)) *
        (step (x q j) * impulse J (u q j) * deform J ((q:ℚ)^4) (-(q:ℚ)) j)).mulVec ![1,2] = _
      have eqm : impulse J (u q (j+1)) *
        (step (x q j) * impulse J (u q j) * deform J ((q:ℚ)^4) (-(q:ℚ)) j) =
        (impulse J (u q (j+1)) * step (x q j)) *
          (impulse J (u q j) * deform J ((q:ℚ)^4) (-(q:ℚ)) j):= by
        simp only [mul_assoc]
      rw [eqm,←mulVec_mulVec]
      exact he
theorem deformed_terminal (q : ℕ) (hq : 2 ≤ q) :
    ((num (-1:ℚ) * (impulse J (u q (q-1)) *
      deform J ((q:ℚ)^4) (-(q:ℚ)) (q-1))).mulVec ![1,2]) 0 =
      5*(q:ℚ)^2:= by
  rw [←mulVec_mulVec]
  have h:= evolved_exact q hq (q-1) (by omega)
  simp only [evolved,if_neg (by omega : q-1 ≠ 0)] at h
  rw [h,endpoint_num q hq]
end
end Dty34
end

-- JetTerminal
section
namespace Dty128
open Matrix Finset Dty26 Dty56 Dty0
  Dty40 Dty90 Dty10 Dty3
noncomputable section
variable {F : Type*} [Field F] [CharZero F]
lemma deform_roll (J : Mat F) (h t : F) (n : ℕ) :
    deform J h t n=roll (fun i=>step (t+i)*(if i=0 then 1 else impulseAt J h (t+i))) n:= by
  induction n with
  | zero=> rfl
  | succ n ih=> rw [deform,ih,roll_succ]
theorem raw_horner_deform (J : Mat F) (h W t : F) (n : ℕ)
    (hn : ∀ i < n,t+i+1≠0) (hv : ∀ i < n,0 < i→ 1+4*W*(h/(t+i)^4)≠0) :
    horner W (rawJ J h W t n)=
      (∏ i∈range n,(t+i+1)^2) • deform J (W*h) t n:= by
  rw [rawJ,horner_roll,deform_roll,←roll_smul]
  apply roll_congr
  intro i hi
  have hd : t+i+1≠0:= hn i hi
  rw [vFac,horner_mul]
  have hN : horner W (jconst (num (t+i)))=num (t+i):= by simp [horner,jconst]
  rw [hN]
  have hnum : (t+i+1)^2 • step (t+i)=num (t+i):= by
    rw [step,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hd),one_smul]
  rw [←smul_mul_assoc,hnum]
  congr 1
  by_cases h0 : i=0
  · rw [if_pos h0,if_pos h0]
    simp [horner,jone]
  · rw [if_neg h0,if_neg h0,vjet_exact W _ J (hv i hi (Nat.pos_of_ne_zero h0)),
      impulseAt,mul_div_assoc]
theorem jmap_vjet {G : Type*} [Field G] (f : F→+* G) (W u : F) (J : Mat F) :
    jmap f (vjet W u J)=vjet (f W) (f u) (mmap f J):= by
  simp only [jmap,vjet,map_one,mmap_smul,map_neg,map_div₀,map_mul,map_pow,map_add,map_ofNat]
theorem jmap_raw {G : Type*} [Field G] (f : F→+* G) (J : Mat F) (h W t : F) (n : ℕ) :
    jmap f (rawJ J h W t n)=rawJ (mmap f J) (f h) (f W) (f t) n:= by
  rw [rawJ,jmap_roll,rawJ]
  apply rollJet_congr
  intro i hi
  rw [vFac,vFac,jmap_mul]
  have hN : jmap f (jconst (num (t+i)))=jconst (num (f t+i)):= by
    simp only [jmap,jconst,map_num,map_add,map_natCast,map_zero]
  rw [hN]
  by_cases he : i=0
  · simp [he,jmap,jone]
  · simp only [he,if_false,jmap_vjet,map_div₀,map_pow,map_add,map_natCast]
theorem jmap_reg {G : Type*} [Field G] [CharZero G] (f : F→+* G) (J : Mat F)
    (q : ℕ) (z W : F) :
    jmap f (jReg J q z W)=jReg (mmap f J) q (f z) (f W):= by
  have h (c : F) (X : Jet F) : jmap f (sJet c X)=sJet (f c) (jmap f X):= by
    simp only [jmap,sJet,mmap_smul]
  rw [jReg,jReg,h,jmap_raw,dn,dn]
  simp only [map_inv₀,map_mul,map_pow,map_natCast,map_prod,map_add,map_one]
theorem jmap_horner {G : Type*} [Field G] (f : F→+* G) (W : F) (J : Jet F) :
    mmap f (horner W J)=horner (f W) (jmap f J):= by
  simp only [horner,jmap,map_add,mmap_smul,map_pow]
theorem terminal_jet_rat (q : ℕ) (hq : 2 ≤ q) :
    ((horner 1 (jReg (Dty79.J : Mat ℚ) q (-1) 1)).mulVec ![1,2]) 0=5:= by
  let J : Mat ℚ:= Dty79.J
  let t : ℚ:= -(q:ℚ)
  let h : ℚ:= (q:ℚ)^4
  let n:= q-1
  let X : Mat ℚ:= num (-1)
  have hn : q=n+1:= by dsimp [n]; omega
  have ht : t+(n:ℚ)=-1:= by
    dsimp [t,n]
    rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
    ring
  have uval : h/(t+(n:ℚ))^4=Dty34.u q n:= by
    dsimp [h,t,Dty34.u,Dty34.x]
    congr 2
    ring
  have hb (i : ℕ) (hi : i < n) : t+i+1≠0:= by
    dsimp [t,n] at hi ⊢
    have ha : (i+1:ℕ) < q:= by omega
    have hb : ((i+1:ℕ):ℚ) < q:= by exact_mod_cast ha
    push_cast at hb
    linarith
  have hd (i : ℕ) (hi : i < n) (_h : 0 < i) : 1+4*(1:ℚ)*(h/(t+i)^4)≠0:= by
    have hr : h/(t+(i:ℚ))^4=Dty34.u q i:= by
      dsimp [h,t,Dty34.u,Dty34.x]
      congr 2
      ring
    rw [mul_one,hr]
    exact Dty34.vertex_den q i
  have hc:= Dty34.vertex_den q n
  have hlast :
    horner 1 (vFac J h 1 t n)=X*impulse J (Dty34.u q n):= by
    rw [vFac,horner_mul,if_neg (by dsimp [n]; omega : n≠0),uval,vjet_exact 1 _ J (by simpa using hc),one_mul]
    simp [horner,jconst,ht,X]
  have hnprod : (∏ i∈range n,(t+(i:ℚ)+1)^2)≠0:= by
    apply prod_ne_zero_iff.mpr
    intro i hi
    exact pow_ne_zero _ (hb i (mem_range.mp hi))
  have hdn : dn q (-1:ℚ)= (q:ℚ)^2*(∏ i∈range n,(t+(i:ℚ)+1)^2):= by
    simp [dn,n,t,mul_neg]
  have hraw :
    horner 1 (rawJ J h 1 t q)=(∏ i∈range n,(t+(i:ℚ)+1)^2) •
      (X*impulse J (Dty34.u q n)*deform J h t n):= by
    have hh:= congrArg (fun m : ℕ=>horner 1 (rawJ J h 1 t m)) hn
    rw [raw_succ,horner_mul,hlast,raw_horner_deform J h 1 t n hb hd,one_mul,
      Matrix.mul_smul] at hh
    exact hh
  change ((horner 1 (jReg J q (-1:ℚ) 1)).mulVec ![1,2]) 0=5
  rw [jReg,horner_scale,mul_neg_one]
  change (( (dn q (-1:ℚ))⁻¹ • horner 1 (rawJ J h 1 t q)).mulVec ![1,2]) 0=5
  let d : ℚ:= ∏ i∈range n,(t+(i:ℚ)+1)^2
  have hd0 : ((q:ℚ)^2*d)⁻¹*d=((q:ℚ)^2)⁻¹:= by
    have hd' : d≠0:= hnprod
    rw [_root_.mul_inv_rev,mul_right_comm,inv_mul_cancel₀ hd',one_mul]
  rw [hdn,hraw,smul_smul]
  change (((((q:ℚ)^2*d)⁻¹*d) •
    (X*impulse J (Dty34.u q n)*deform J h t n)).mulVec ![1,2]) 0=5
  rw [hd0,smul_mulVec,Pi.smul_apply,smul_eq_mul,Matrix.mul_assoc]
  have he:= Dty34.deformed_terminal q hq
  change ((X*(impulse J (Dty34.u q n) * deform J h t n)).mulVec ![1,2]) 0=5*(q:ℚ)^2 at he
  rw [he]
  have hq0 : (q:ℚ)^2≠0:= pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  calc
    ((q:ℚ)^2)⁻¹*(5*(q:ℚ)^2) = 5*(((q:ℚ)^2)⁻¹*(q:ℚ)^2):= by ring
    _ = 5:= by rw [inv_mul_cancel₀ hq0,mul_one]
end
end Dty128
end

-- EndpointJet
section
namespace Dty92
open Matrix Dty69 Dty26 Dty128 Dty56
  Dty40 Dty47 Dty9 Dty0 Dty3
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem terminal_jet (r : ℕ) (hr : 0<r) (hp7 : 7≤p) :
    score (horner (1:ℚ_[p]) (defJ p r (-1) 1))=5:= by
  let q:= p^r
  have hq : 2 ≤ q:= by
    cases r with
    | zero=> omega
    | succ r=>
      have hh:= pow_pos (Fact.out:p.Prime).pos r
      dsimp [q]
      rw [pow_succ]
      nlinarith
  have h:= terminal_jet_rat q hq
  rw [score_vec] at h
  have he:= congrArg (Rat.castHom ℚ_[p]) h
  change (Rat.castHom ℚ_[p]) (score (horner 1 (jReg (Dty79.J : Mat ℚ) q (-1) 1)))=5 at he
  rw [←score_map,jmap_horner,jmap_reg] at he
  have hJ : mmap (Rat.castHom ℚ_[p]) (Dty79.J : Mat ℚ)=fJ p:= by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mmap,Dty79.J,fJ]
  simpa only [hJ,map_one,map_neg,q,defJ] using he
theorem terminal_jet_all (r : ℕ) (hp7 : 7≤p) :
    score (horner (1:ℚ_[p]) (defJ p r (-1) 1))=5:= by
  by_cases hr : 0<r
  · exact terminal_jet p r hr hp7
  · have h0 : r=0:= by omega
    subst r
    have he : defJ p 0 (-1) 1 = jconst (num (-1:ℚ_[p])):= by
      simp [defJ,jReg,dn,rawJ,rollJet,vFac,jone,jconst,mulJet,sJet]
    rw [he]
    norm_num [horner,jconst,num,score]
end
end Dty92
end

-- NumericJetStep
section
namespace Dty80
open Matrix Finset Dty26 Dty56 Dty0
  Dty3 Dty10 Dty22 Dty14
  Dty9 Dty38 Dty47 Dty23
  Dty97 Dty40 Dty17 Dty12
  Dty5 Dty1 Dty2
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem transfer_diff_num (hp7 : 7 ≤ p) (s : ℕ) (z : ℤ_[p]) :
    MP p (3*(s+1)) (reg (p^(s+1)) (ip p z)-reg (p^s) (ip p z)):= by
  obtain ⟨D,hD⟩:= real_increment p hp7 s
  refine ⟨mmap (atVal p z) D,?_⟩
  have he:= congrArg (mmap (evQ p z)) hD
  rw [map_sub,eval_power p (s+1) z _ (chooseTransfer_eq p hp7 (s+1)),
    eval_power p s z _ (chooseTransfer_eq p hp7 s),mmap_smul] at he
  have hh : evQ p z (prime p Unit^(3*(s+1)))=(p:ℚ_[p])^(3*(s+1)):= by
    simp [evQ,atVal]
  rw [hh] at he
  unfold evQ at he
  rwa [mmap_comp] at he
theorem componentJP (k : ℕ) (D : Jet ℚ_[p])
    (ha : MP p k D.a) (hb : MP p k D.b) (hc : MP p k D.c) : JP p k D:= by
  obtain ⟨a,ha⟩:= ha
  obtain ⟨b,hb⟩:= hb
  obtain ⟨c,hc⟩:= hc
  refine ⟨⟨a,b,c⟩,?_⟩
  cases D
  simpa only [jmap,sJet,Jet.mk.injEq] using And.intro ha (And.intro hb hc)
theorem delta_right (t : ℚ_[p]) (A B C : Jet ℚ_[p]) :
    delta (mulJet t A C) (mulJet t B C)=mulJet t (delta A B) C:= by
  simp only [delta,mulJet,Jet.mk.injEq,Matrix.sub_mul,smul_sub,smul_add,true_and]
  constructor <;> abel
theorem JP_right (t : ℤ_[p]) (A B C : Jet ℚ_[p]) (k : ℕ)
    (h : JP p k (delta A B)) (hC : JI p C) :
    JP p k (delta (mulJet (ip p t) A C) (mulJet (ip p t) B C)):= by
  obtain ⟨c,rfl⟩:= hC
  obtain ⟨L,hL⟩:= h
  refine ⟨mulJet t L c,?_⟩
  rw [delta_right,hL,jet_scale_left,jmap_mul]
theorem c_next (hp7 : 7 ≤ p) (r : ℕ) (z W : ℤ_[p])
    (hb : ∀ a b : ℤ_[p], MP p (3*(r+1)) ((defJ p (r+1) a b).b-(defJ p r a b).b))
    (hc : ∀ a b : ℤ_[p], MP p (3*(r+1)) ((defJ p (r+1) a b).c-(defJ p r a b).c)) :
    MP p (3*(r+1)+6) ((defJ p (r+2) z W).c-(defJ p (r+1) z W).c):= by
  let w:= (p:ℤ_[p])^4*W
  let T (i : ℕ):= (p:ℤ_[p])*z+i
  let f (i : ℕ) : Jet ℚ_[p]:= if i<p then mulJet (ip p w)
    (defJ p (r+1) (T i) w) (boundJ (fJ p) p i (ip p w) (ip p z)) else jone
  let g (i : ℕ) : Jet ℚ_[p]:= if i<p then mulJet (ip p w)
    (defJ p r (T i) w) (boundJ (fJ p) p i (ip p w) (ip p z)) else jone
  have hOne : JI p (jone:Jet ℚ_[p]):= ⟨jone,by simp [jone,jmap]⟩
  have fI (i : ℕ) : JI p (f i):= by
    unfold f
    split_ifs with h
    · exact jmp p w _ _ (lift_defJ p hp7 _ _ _) (bound_integral p z W i h)
    · exact hOne
  have gI (i : ℕ) : JI p (g i):= by
    unfold g
    split_ifs with h
    · exact jmp p w _ _ (lift_defJ p hp7 _ _ _) (bound_integral p z W i h)
    · exact hOne
  have hD (i : ℕ) (hi : i < p) : JP p (3*(r+1)) (delta (f i) (g i)):= by
    simp only [f,g,if_pos hi]
    refine JP_right p w _ _ _ _ ?_ (bound_integral p z W i hi)
    apply componentJP p
    · simp only [delta,defJ,jReg_a]
      exact transfer_diff_num p hp7 r (T i)
    · exact hb _ _
    · exact hc _ _
  have hf : rollJet (ip p w) f p =
      rollJet (ip p w) (fun i=>mulJet (ip p w) (defJ p (r+1) (T i) w)
        (boundJ (fJ p) p i (ip p w) (ip p z))) p:=
    rollJet_congr _ _ (fun i hi=>if_pos hi)
  have hg : rollJet (ip p w) g p =
      rollJet (ip p w) (fun i=>mulJet (ip p w) (defJ p r (T i) w)
        (boundJ (fJ p) p i (ip p w) (ip p z))) p:=
    rollJet_congr _ _ (fun i hi=>if_pos hi)
  have he:= rollJP p w f g p (3*(r+1)) fI gI hD
  obtain ⟨v,hv⟩:= digU_inv p z
  have rem:= scale_remainder p (3*(r+1)) _ _ he (digU p z) v hv
  rw [hf,hg] at rem
  rw [num_split p (r+1) z W,num_split p r z W]
  exact rem
end
end Dty80
end

-- CancelGain
section
namespace Dty71
open Matrix Dty61 Dty12 Dty23 Dty9
  Dty6 Dty7 Dty0 Dty3
noncomputable section
variable (p : ℕ) [Fact p.Prime]
lemma peel_power (k : ℕ) (a : ℤ_[p])
    (h : SP p (k+1) ((p:ℚ_[p])^k*ip p a)) : D p 1 a:= by
  obtain ⟨b,hb⟩:= h
  rw [pow_succ,mul_assoc] at hb
  have hp0 : (p:ℚ_[p])≠0:= Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
  have hv:= mul_left_cancel₀ (pow_ne_zero k hp0) hb
  refine ⟨b,?_⟩
  apply ip_inj p
  simpa only [pow_one,map_mul,map_natCast] using hv
theorem leading_unique (k : ℕ) (a b : ℤ_[p])
    (h : SP p (k+1) ((p:ℚ_[p])^k*ip p a-(p:ℚ_[p])^k*ip p b)) :
    PadicInt.toZMod a=PadicInt.toZMod b:= by
  rw [←mul_sub,←map_sub] at h
  have hg:= (d_iff_zmod p (a-b)).mp (peel_power p k (a-b) h)
  rwa [map_sub,sub_eq_zero] at hg
end
end Dty71
end

-- OrdinaryScoreLemmas
section
namespace Dty65
open Matrix Finset Dty0 Dty3 Dty1
  Dty2 Dty8 Dty11
  Dty9 Dty38 Dty47 Dty80
  Dty78 Dty69 Dty92 Dty6 Dty7
  Dty12 Dty23 Dty61 Dty26 Dty40
  Dty27 Dty29 Dty15 Dty50 Dty71
  Dty33 Dty17
noncomputable section
variable (p : ℕ) [Fact p.Prime]
lemma s_add {F : Type*} [CommRing F] (A B : Mat F) :
    score (A+B)=score A+score B:= by unfold score; simp only [Matrix.add_apply]; ring
lemma s_sub {F : Type*} [CommRing F] (A B : Mat F) :
    score (A-B)=score A-score B:= by unfold score; simp only [Matrix.sub_apply]; ring
lemma s_scale {F : Type*} [CommRing F] (a : F) (A : Mat F) :
    score (a • A)=a*score A:= by unfold score; simp only [Matrix.smul_apply,smul_eq_mul]; ring
lemma s_transpose_map {F G : Type*} [CommRing F] [CommRing G] (f : F→+* G)
    (c : G) (A : Mat F) : score ((c • mmap f A)ᵀ)=c*f (score Aᵀ):= by
  rw [transpose_smul,←mmap_transpose,s_scale,score_map]
lemma s_eval (z : ℤ_[p]) (A : Mat (BLoc p)) (k : ℕ) :
    score ((reflectE p z (prime p (Fin 2)^k • A))ᵀ)=
      (p:ℚ_[p])^k*ip p (score ((mmap (value p (Fin 2) (pt p z)) A)ᵀ)):= by
  have ht:= congrArg (fun M : Mat ℚ_[p]=> score Mᵀ) (prime_witness p A z k)
  exact ht.trans (s_transpose_map (ip p) ((p:ℚ_[p])^k) _)
lemma s_depth (k : ℕ) (A : Mat ℚ_[p]) (hA : MP p k A) :
    SP p k (score A):= by
  obtain ⟨L,rfl⟩:= hA
  exact ⟨score L,by rw [s_scale,score_map]⟩
lemma s_horner {F : Type*} [CommRing F] (A : Jet F) :
    score (horner 1 A)=score A.a+score A.b+score A.c:= by
  simp only [horner,one_pow,one_smul,s_add]
end
end Dty65
end

-- OrdinaryLeadLemmas
section
namespace Dty65
open Matrix Finset Dty0 Dty3 Dty1
  Dty2 Dty8 Dty11
  Dty9 Dty38 Dty47 Dty80
  Dty78 Dty69 Dty92 Dty6 Dty7
  Dty12 Dty23 Dty61 Dty26 Dty40
  Dty27 Dty29 Dty15 Dty50 Dty71
  Dty33 Dty17
noncomputable section
variable (p : ℕ) [Fact p.Prime]
lemma cw_one (r : ℕ) (hp7 : 7 ≤ p) (l : ℤ_[p])
    (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    SP p (3*(r+1)+1)
      (czQ p (p^(r+1))-czQ p (p^r)-(p:ℚ_[p])^(3*(r+1))*ip p l):= by
  have hp1 : ¬p∣1:= by
    intro h
    have h1:= Nat.dvd_one.mp h
    omega
  have hc:= (depth_exact_lead p 1 r Nat.one_pos hp1 hp7 l hl).2.2
  have hB0 : bz p 0=1:= BP_zero p
  have he : D p (3*(r+1)+1) (cz p (p^(r+1))-cz p (p^r)-(p:ℤ_[p])^(3*(r+1))*l):= by
    simpa only [mul_one,Nat.cast_one,one_pow,Nat.sub_self,hB0] using hc
  obtain ⟨u,hu⟩:= he
  refine ⟨u,?_⟩
  have hv:= congrArg (ip p) hu
  simpa only [czQ,map_sub,map_mul,map_pow,map_natCast] using hv
end
end Dty65
end

-- OrdinaryLeadCore
section
namespace Dty65
open Matrix Finset Dty0 Dty3 Dty1
  Dty2 Dty8 Dty11
  Dty9 Dty38 Dty47 Dty80
  Dty78 Dty69 Dty92 Dty6 Dty7
  Dty12 Dty23 Dty61 Dty26 Dty40
  Dty27 Dty29 Dty15 Dty50 Dty71
  Dty33 Dty17
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem exact_scored_delta (hp7 : 7≤p) (r : ℕ) :
    score (kPlain p hp7 (r+1) (-1)-kPlain p hp7 r (-1))+
      5*(czQ p (p^(r+1))-czQ p (p^r)) =
      score ((compensation p (r+1) (-1)-compensation p r (-1))-
          ((defJ p (r+1) (-1) 1).c-(defJ p r (-1) 1).c)):= by
  have hh (s : ℕ) : 5*czQ p (p^s)+
      (score (kPlain p hp7 s (-1))-score (compensation p s (-1)))+
        score ((defJ p s (-1) 1).c)=5:= by
    have H:= terminal_jet_all p s hp7
    rw [s_horner,firstJet p hp7,s_sub,defJ,jReg_a,map_neg,map_one,
      terminal_plain p (p^s) (pow_pos (Fact.out:p.Prime).pos s)] at H
    exact H
  simp only [s_sub]
  linear_combination hh (r+1)-hh r
theorem scored_delta (hp7 : 7≤p) (r : ℕ) (l : ℤ_[p])
    (hl : HS p p 2=2*(p:ℤ_[p])*l)
    (hc : MP p (3*(r+1)+1) ((defJ p (r+1) (-1) 1).c-(defJ p r (-1) 1).c)) :
    SP p (3*(r+1)+1)
      (score (kPlain p hp7 (r+1) (-1)-kPlain p hp7 r (-1))-
        (p:ℚ_[p])^(3*(r+1))*ip p (-5*l)):= by
  let k:= 3*(r+1)+1
  have hT:= transfer_diff_num p hp7 r (-1)
  have hcomp:= compensation_gain p hp7 r (-1) hT
  have hsum:= s_depth p k _ (subMP p k _ _ hcomp hc)
  rw [←exact_scored_delta p hp7 r] at hsum
  have hC:= times_five p k (cw_one p r hp7 l hl)
  convert sp_sub p hsum hC using 1
  have h5 : ip p (5:ℤ_[p])=5:= map_ofNat _ 5
  rw [map_mul,map_neg,h5]
  ring
end
end Dty65
end

-- OrdinaryLead
section
namespace Dty65
open Matrix Finset Dty0 Dty3 Dty1
  Dty2 Dty8 Dty11
  Dty9 Dty38 Dty47 Dty80
  Dty78 Dty69 Dty92 Dty6 Dty7
  Dty12 Dty23 Dty61 Dty26 Dty40
  Dty27 Dty29 Dty15 Dty50 Dty71
  Dty33 Dty17
noncomputable section
variable (p : ℕ) [Fact p.Prime]
lemma shape_score (z : ℤ_[p]) (D : Mat (BLoc p)) (h : Shape p D) :
    PadicInt.toZMod (score ((mmap (value p (Fin 2) (pt p z)) D)ᵀ))=Esl p z D 0 0:= by
  have ha:= congrArg (fun A : Mat (ZMod p)=> A 1 0) (Esl_shape p D h z)
  have hf : (E00 : Mat (ZMod p)) 1 0=0:= rfl
  rw [Matrix.smul_apply,smul_eq_mul,hf,mul_zero] at ha
  change PadicInt.toZMod (value p (Fin 2) (pt p z) (D 0 0)+2*value p (Fin 2) (pt p z) (D 1 0))=_
  rw [map_add,map_mul,←Esl_val,←Esl_val,ha,mul_zero,add_zero]
theorem normalized_score (hp7 : 7≤p) (r : ℕ) (l : ℤ_[p])
    (hl : HS p p 2=2*(p:ℤ_[p])*l)
    (hc : MP p (3*(r+1)+1) ((defJ p (r+1) (-1) 1).c-(defJ p r (-1) 1).c))
    (D : Mat (BLoc p)) (h : Shape p D)
    (hK : realK p hp7 false false (r+1)-realK p hp7 false false r=
      prime p (Fin 2)^(3*(r+1)) • D) :
    Esl p (-1) D 0 0= -5*PadicInt.toZMod l:= by
  have hg:= scored_delta p hp7 r l hl hc
  unfold kPlain at hg
  rw [←transpose_sub,←map_sub,hK,s_eval] at hg
  have hb:= leading_unique p _ _ _ hg
  have h5 : PadicInt.toZMod (5:ℤ_[p])=(5:ZMod p):= map_ofNat _ 5
  rwa [shape_score p _ _ h,map_mul,map_neg,h5] at hb
end
end Dty65
end

-- OrdinaryRemainder
section
namespace Dty112
open Matrix Finset Dty0 Dty3 Dty10
  Dty26 Dty56 Dty40 Dty97
  Dty9 Dty47 Dty23
noncomputable section
variable (p : ℕ) [Fact p.Prime]
lemma rank_zero (z W : ℤ_[p]) : defJ p 0 z W=jconst (num (ip p z)):= by
  simp [defJ,jReg,dn,rawJ,rollJet,vFac,jone,jconst,mulJet,sJet]
lemma remainder_zero (z W : ℤ_[p]) : (defJ p 0 z W).c=0:= by rw [rank_zero]; rfl
theorem remainder_p6 (hp7 : 7≤p) (r : ℕ) (z W : ℤ_[p]) :
    MP p 6 (defJ p (r+1) z W).c:= by
  let w:= (p:ℤ_[p])^4*W
  let f (b : ℕ) : Jet ℚ_[p]:=
    if b<p then mulJet (ip p w) (defJ p r ((p:ℤ_[p])*z+b) w)
      (boundJ (fJ p) p b (ip p w) (ip p z)) else jone
  have hh (b : ℕ) : JI p (f b):= by
    unfold f
    split_ifs with h
    · exact jmp p w _ _ (lift_defJ p hp7 _ _ _) (bound_integral p z W b h)
    · exact ⟨jone,by simp [jmap,jone]⟩
  choose L hL using hh
  have hroll : rollJet (ip p w) (fun b=>mulJet (ip p w) (defJ p r ((p:ℤ_[p])*z+b) w)
      (boundJ (fJ p) p b (ip p w) (ip p z))) p = jmap (ip p) (rollJet w L p):= by
    rw [jmap_roll]
    apply rollJet_congr
    intro b hb
    simpa [f,if_pos hb] using hL b
  obtain ⟨v,hv⟩:= digU_inv p z
  have hU:= eq_inv_of_mul_eq_one_right (show ip p (digU p z)*ip p v=1 by rw [←map_mul,hv,map_one])
  refine ⟨v • (rollJet w L p).c,?_⟩
  rw [num_split p r z W]
  change (sJet _ (reparam _ (rollJet (ip p w) _ p))).c=_
  rw [hroll]
  simp only [sJet,reparam,jmap,smul_smul,mmap_smul,map_mul,map_pow,map_natCast,_root_.mul_inv_rev,hU]
  congr 1
  have hp : (p:ℚ_[p])≠0:= Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
  field_simp [hp] <;> ring
theorem base_remainder (hp7 : 7≤p) (z W : ℤ_[p]) :
    MP p 6 ((defJ p 1 z W).c-(defJ p 0 z W).c):= by
  rw [remainder_zero,sub_zero]
  exact remainder_p6 p hp7 0 z W
end
end Dty112
end

-- OrdinaryTower
section
namespace Dty81
open Matrix Finset MvPolynomial Dty24 Dty51
  Dty1 Dty2 Dty5 Dty39
  Dty0 Dty3 Dty8 Dty11
  Dty31 Dty57 Dty17 Dty96 Dty27
  Dty9 Dty38 Dty47 Dty78
  Dty12 Dty23 Dty6 Dty7 Dty43
  Dty61 Dty26 Dty29 Dty95
  Dty71 Dty65 Dty112 Dty80 Dty69
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem plain_base (hp7 : 7≤p) (l : ℤ_[p])
    (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    ∃ Y, realK p hp7 false false 1-realK p hp7 false false 0 =
      prime p (Fin 2)^3 • Y ∧ Shape p Y:= by
  let X:= realK p hp7 false false 1
  obtain ⟨D,hD,hgD⟩:= realK_p2 p hp7 false false 1
  have hX : X=prime p (Fin 2)^2 • D:= hD
  have haxis:= realK_axis p hp7 false false 1
  have hshape:= base_shape p X D hgD hX haxis.1 haxis.2
  have hc:= weakenMP p 4 6 _ (by decide) (base_remainder p hp7 (-1) 1)
  have hg4:= scored_delta p hp7 0 l hl hc
  let x:= score (kPlain p hp7 1 (-1)-kPlain p hp7 0 (-1))
  let y:= (p:ℚ_[p])^3*ip p (-5*l)
  have hf : SP p 4 (x-y):= hg4
  have hy : SP p 3 y:= ⟨-5*l,rfl⟩
  have hh:= sp_add p (sp_mono p 3 4 (by decide) (x-y) hf) hy
  have hx : SP p 3 x:= by rwa [sub_add_cancel] at hh
  have hdiff : realK p hp7 false false 1-realK p hp7 false false 0=
        prime p (Fin 2)^2 • D:= by
    change X-0=_
    rwa [sub_zero]
  have hr : SP p 3 ((p:ℚ_[p])^2*ip p (score ((mmap (value p (Fin 2) (pt p (-1))) D)ᵀ))):= by
    unfold x kPlain at hx
    rwa [←transpose_sub,←map_sub,hdiff,s_eval] at hx
  have hn:= (d_iff_zmod p _).mp (peel_power p 2 _ hr)
  have hdiag : Esl p (-1) D 0 0=0:= by rwa [shape_score p _ _ hshape] at hn
  have hzero : Esl p (-1) D=0:= by rw [Esl_shape p D hshape (-1),hdiag,zero_smul]
  have hz (i j : Fin 2) : PadicInt.toZModPow 1 (value p (Fin 2) (fun _=>0) (D i j))=0:= by
    have he:= congrArg (fun M : Mat (ZMod p)=> M i j) hzero
    have hs : PadicInt.toZMod (value p (Fin 2) (pt p (-1)) (D i j))=0:= by
      simpa only [Esl_val,Matrix.zero_apply] using he
    have ht:= good_same p (D i j) (hgD i j) (fun _=>0) (pt p (-1))
    apply (down p).injective
    rw [down_mod,map_zero]
    exact ht.trans hs
  obtain ⟨Y,hY,h1,h2,h3⟩:= cube_finish p 2 X D hX hgD (fun _=>0) hz haxis.1 haxis.2
  refine ⟨Y,?_,⟨h1,h2,h3⟩⟩
  change X-0=_
  rw [sub_zero]
  exact hY
theorem firstJet_gain (hp7 : 7≤p) (r : ℕ)
    (D : Mat (BLoc p))
    (h : realK p hp7 false false (r+1)-realK p hp7 false false r=
      prime p (Fin 2)^(3*(r+1)) • D) (z W : ℤ_[p]) :
    MP p (3*(r+1)) ((defJ p (r+1) z W).b-(defJ p r z W).b):= by
  let k:= 3*(r+1)
  have hK:= plain_gain_to_MP p hp7 r k D h z
  have hT:= transfer_diff_num p hp7 r z
  have hc:= weakenMP p k (k+1) _ (Nat.le_succ _) (compensation_gain p hp7 r z hT)
  have hS:= subMP p k _ _ hK hc
  rw [firstJet p hp7,firstJet p hp7]
  convert hS using 1
  abel
theorem plain_all_precise (hp7 : 7≤p) (l : ℤ_[p])
    (hl : HS p p 2=2*(p:ℤ_[p])*l) (r : ℕ) :
    (∃ D : Mat (BLoc p), realK p hp7 false false (r+1)-realK p hp7 false false r=
      prime p (Fin 2)^(3*(r+1)) • D ∧ Shape p D ∧
      ∀ z : ℤ_[p], Esl p z D=(-5*PadicInt.toZMod l) • E00) ∧
    ∀ z W : ℤ_[p], MP p (3*(r+1)+3) ((defJ p (r+1) z W).c-(defJ p r z W).c):= by
  induction r with
  | zero=>
    have hb:= base_remainder p hp7
    refine ⟨?_,hb⟩
    obtain ⟨D,hD,hshape⟩:= plain_base p hp7 l hl
    have hK:= Ref_sub p false _ _ (realK_reflect p hp7 false false 1)
      (realK_reflect p hp7 false false 0)
    have hR:= Ref_quot p false _ D 3 hD hK
    have hd:= normalized_score p hp7 0 l hl (weakenMP p 4 6 _ (by decide) (hb (-1) 1)) D hshape hD
    exact ⟨D,hD,hshape,fun z=>(slice_plain p D hshape hR z).trans (congrArg (fun c : ZMod p=> c • (E00 : Mat (ZMod p))) hd)⟩
  | succ r ih=>
    obtain ⟨⟨D,hD,_hshape,hE⟩,hC⟩:= ih
    have hDig (b : ℕ) (hb : b∈range p) :
        mmap (PadicInt.toZMod.comp (value p (Fin 2) (ba p b (p-1-b)))) D=
          (if false then (0:ZMod p)*(2*(b:ZMod p)+1) else -5*PadicInt.toZMod l) • E00:= by
      rw [Esl_digit p b (mem_range.mp hb),hE] <;> rfl
    obtain ⟨Y,hY,h1,h2,h3⟩:= actual_next p false r hp7 D hD l hl 0 hDig
    have hshape : Shape p Y:= ⟨h1,h2,h3⟩
    have hc (z W : ℤ_[p]) : MP p (3*(r+2)+3) ((defJ p (r+2) z W).c-(defJ p (r+1) z W).c):= by
      have he:= c_next p hp7 r z W (firstJet_gain p hp7 r D hD)
        (fun a b=>weakenMP p _ _ _ (by omega) (hC a b))
      rwa [show 3*(r+1)+6=3*(r+2)+3 by omega] at he
    refine ⟨⟨Y,hY,hshape,?_⟩,hc⟩
    have hK:= Ref_sub p false _ _ (realK_reflect p hp7 false false (r+2))
      (realK_reflect p hp7 false false (r+1))
    have hR:= Ref_quot p false _ Y (3*(r+2)) hY hK
    have hL:= normalized_score p hp7 (r+1) l hl (weakenMP p _ _ _ (by omega) (hc (-1) 1)) Y hshape hY
    exact fun z=>(slice_plain p Y hshape hR z).trans (congrArg (fun c : ZMod p=>c • (E00 : Mat (ZMod p))) hL)
theorem both_all (hp7 : 7≤p) (sgn : Bool) (r : ℕ) :
    ∃ D : Mat (BLoc p), realK p hp7 sgn false (r+1)-realK p hp7 sgn false r =
      prime p (Fin 2)^(3*(r+1)) • D:= by
  cases sgn
  · obtain ⟨l,hl⟩:= lambda_exists p hp7
    obtain ⟨⟨D,hD,_⟩,_⟩:= plain_all_precise p hp7 l hl r
    exact ⟨D,hD⟩
  · obtain ⟨D,hD,_⟩:= signed_all p hp7 r
    exact ⟨D,hD⟩
end
end Dty81
end

-- SisterKernel
section
namespace Dty129
open Matrix Finset MvPolynomial Dty24 Dty51
  Dty1 Dty2 Dty5 Dty39
  Dty0 Dty3 Dty8 Dty11
  Dty31 Dty57 Dty17 Dty96 Dty27
  Dty9 Dty38 Dty47 Dty78 Dty81
  Dty12 Dty23 Dty6 Dty7 Dty43
  Dty26 Dty29 Dty95
  Dty71 Dty65 Dty112 Dty80 Dty69
  Dty77 Dty94 Dty68 Dty25
  Dty53 Dty110 Dty52 Dty108 Dty109
  Dty14 Dty10 Dty89 Dty37 Dty15
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def Dv (T : ℕ→ Mat (ULoc p)) (b : ℕ) : ZMod p:=
  let M:= mmap (PadicInt.toZMod.comp (atVal p 0)) (T b)
  2*M 0 0-M 1 0
def Fv (b : ℕ) : ZMod p:= 2*Bz p b-Bz p (b-1)
lemma red_Jf : Red0 p (Jf p)= (!![4,-2;-2,1]:Mat (ZMod p)):= by
  ext i j
  have h2 : red0 p (2:BLoc p)=2:= map_ofNat _ 2
  have h4 : red0 p (4:BLoc p)=4:= map_ofNat _ 4
  fin_cases i <;> fin_cases j <;> simp [Red0,mmap,Jf,h2,h4]
theorem edge_project_f {R : Type*} [CommRing R] (P Q : Mat R)
    (hP : ∀ j, P j 1=0) (hQ : ∀ j, Q j 1=0) :
    Pᵀ* (!![4,-2;-2,1]:Mat R)*Q=((2*P 0 0-P 1 0)*(2*Q 0 0-Q 1 0)) • E00:= by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,E00,hP,hQ] <;> ring
theorem red_prefix_f (A : Mat (ULoc p)) (r b : ℕ) (i : Fin 2)
    (hb0 : 0 < b) (hb : b < p) (hp7 : 7 ≤ p) (hA : liftF p A=RF p (p^r)) :
    2*Red0 p (axPL p A i b) 0 0-Red0 p (axPL p A i b) 1 0=Fv p b:= by
  rw [ax_rez,prefix_r0 p r b hb hp7 A hA 0,prefix_r0 p r b hb hp7 A hA 1]
  simp [Fv,Bz,stateI,Nat.ne_of_gt hb0]
theorem red_edge_f (A C : Mat (ULoc p)) (T : ℕ→Mat (ULoc p)) (r b : ℕ)
    (hb0 : 0 < b) (hb : b < p) (hp7 : 7 ≤ p)
    (hA : liftF p A=RF p (p^(r+1))) (hC : liftF p C=RF p (p^r))
    (hp : ∀ b, PL p A b-PL p C b=prime p Unit^(3*(r+1)) • T b)
    (l : ℤ_[p]) (hl : HS p p 2=2*(p:ℤ_[p])*l) :
    Red0 p (edgeDiff p A C (Jf p) T b) = (Dv p T b*Fv p (p-b)+Fv p b*Dv p T (p-b)) • E00:= by
  have hd0 : 0 < p-b:= by omega
  have hd : p-b < p:= by omega
  have hP:= (ax_rez_all p C r b 0 hb0 hb hp7 hC).2
  have hQ:= (ax_rez_all p A (r+1) (p-b) 1 hd0 hd hp7 hA).2
  have hD:= (red_delta_pair p A C T r b hb0 hb hp7 hA hC hp l hl 0).2
  have hG:= (red_delta_pair p A C T r (p-b) hd0 hd hp7 hA hC hp l hl 1).2
  simp only [edgeDiff,map_add,map_mul,red_trans,red_Jf]
  rw [edge_project_f _ _ hD hQ,edge_project_f _ _ hP hG,
      red_prefix_f p A (r+1) (p-b) 1 hd0 hd hp7 hA,
      red_prefix_f p C r b 0 hb0 hb hp7 hC,ax_delta_rez,ax_delta_rez,←add_smul]
  rfl
theorem signed_reduced_zero_f (r : ℕ) (hp7 : 7 ≤ p) (ho : Odd p) (A C : Mat (ULoc p))
    (hA : liftF p A=RF p (p^(r+1))) (hC : liftF p C=RF p (p^r))
    (F K D V W : Mat (BLoc p)) (T : ℕ→Mat (ULoc p))
    (hF : F=prime p (Fin 2)^2 • V) (hK : K=prime p (Fin 2)^2 • W)
    (hp : ∀ b, PL p A b-PL p C b=prime p Unit^(3*(r+1)) • T b)
    (l : ℤ_[p]) (hl : HS p p 2=2*(p:ℤ_[p])*l) (g : ZMod p)
    (hD : ∀ b∈range p,
      mmap (PadicInt.toZMod.comp (value p (Fin 2) (ba p b (p-1-b)))) D=
        (g*(2*(b:ZMod p)+1)) • E00) :
    Red0 p (coreDiff p true A C (Jf p) F K D T)=0:= by
  have hi : (∑ b∈range p, Red0 p (signL p true b • innerDiff p A C F K D T b)) =
      (∑ b∈range p,(-1:ZMod p)^b*g*(2*(b:ZMod p)+1)*Bz p b*Bz p (p-1-b)) • E00:= by
    rw [Finset.sum_smul]
    apply sum_congr rfl
    intro b hb
    rw [Red0_smul,red_sgn,sg,if_pos rfl,red_inner p A C r hp7 hA hC F K D V W T hF hK
      b (mem_range.mp hb) _ (hD b hb),smul_smul]
    congr 1
    ring
  have he : (∑ b∈Ico 1 p,Red0 p ((signL p true b*(dBi p b)^2) • edgeDiff p A C (Jf p) T b)) =
      (∑ b∈Ico 1 p,(-1:ZMod p)^b*((b:ZMod p)⁻¹)^2*
        (Dv p T b*Fv p (p-b)+Fv p b*Dv p T (p-b))) • E00:= by
    rw [Finset.sum_smul]
    apply sum_congr rfl
    intro b hb
    have hm:= mem_Ico.mp hb
    rw [Red0_smul,map_mul,map_pow,red_sgn,sg,if_pos rfl,red_dBi p b hm.1 hm.2,
       red_edge_f p A C T r b hm.1 hm.2 hp7 hA hC hp l hl,smul_smul]
  rw [coreDiff,map_add,map_sum,map_sum,hi,he,signed_inner p _ g hp7 ho,
      signed_boundary p _ _ hp7 ho,zero_smul,add_zero]
theorem signed_next_f (r : ℕ) (hp7 : 7 ≤ p) (D : Mat (BLoc p))
    (hK : realK p hp7 true true (r+1)-realK p hp7 true true r =
      prime p (Fin 2)^(3*(r+1)) • D)
    (l : ℤ_[p]) (hl : HS p p 2=2*(p:ℤ_[p])*l) (g : ZMod p)
    (hD : ∀ b∈range p,
      mmap (PadicInt.toZMod.comp (value p (Fin 2) (ba p b (p-1-b)))) D=
        (g*(2*(b:ZMod p)+1)) • E00) :
    ∃ Y : Mat (BLoc p), realK p hp7 true true (r+2)-realK p hp7 true true (r+1) =
      prime p (Fin 2)^(3*(r+2)) • Y ∧ Shape p Y:= by
  let A:= chooseTransfer p hp7 (r+1)
  let C:= chooseTransfer p hp7 r
  let F:= realK p hp7 true true (r+1)
  let K:= realK p hp7 true true r
  let k:= 3*(r+1)
  have hA : liftF p A=RF p (p^(r+1)):= chooseTransfer_eq p hp7 _
  have hC : liftF p C=RF p (p^r):= chooseTransfer_eq p hp7 _
  have hT : ∃ J0, A-C=prime p Unit^k • J0:= real_increment p hp7 r
  have hs (b : ℕ):= prefix_defect p A C b k hT
  choose T hPT _ using hs
  obtain ⟨V,hV,_⟩:= realK_p2 p hp7 true true (r+1)
  obtain ⟨W,hW,_⟩:= realK_p2 p hp7 true true r
  have h0 : Red0 p (coreDiff p true A C (Jf p) F K D T)=0:=
    signed_reduced_zero_f p r hp7 ((Fact.out:p.Prime).odd_of_ne_two (by omega))
      A C hA hC F K D V W T hV hW hPT l hl g hD
  have hr (j : Fin 2) :
    ∃ u, (Kstep p true (Jf p) A F-Kstep p true (Jf p) C K) 1 j=locX p (Fin 2) 0^2*u:=
    dvd_sub ((realK_axis p hp7 true true (r+2)).1 j)
      ((realK_axis p hp7 true true (r+1)).1 j)
  have hc (i : Fin 2) :
    ∃ u, (Kstep p true (Jf p) A F-Kstep p true (Jf p) C K) i 1=locX p (Fin 2) 1^2*u:=
    dvd_sub ((realK_axis p hp7 true true (r+2)).2 i)
      ((realK_axis p hp7 true true (r+1)).2 i)
  obtain ⟨Y,hY,ha,hb,hc'⟩:=
    finish_Kstep p true A C (Jf p) F K D T k hPT hT hK (J_good p true) h0 hr hc
  have hk : k+3=3*(r+2):= by dsimp [k]; omega
  refine ⟨Y,?_,⟨ha,hb,hc'⟩⟩
  change Kstep p true (Jf p) A F-Kstep p true (Jf p) C K=_
  rwa [←hk]
theorem signed_base_f (hp7 : 7 ≤ p) :
    ∃ Y, realK p hp7 true true 1-realK p hp7 true true 0 =
      prime p (Fin 2)^3 • Y ∧ Shape p Y:= by
  let X:= realK p hp7 true true 1
  obtain ⟨D,hD,hgD⟩:= realK_p2 p hp7 true true 1
  have hX : X=prime p (Fin 2)^2 • D:= hD
  have hR : Ref p true D:= Ref_quot p true X D 2 hX (realK_reflect p hp7 true true 1)
  have haxis:= realK_axis p hp7 true true 1
  have hshape:= base_shape p X D hgD hX haxis.1 haxis.2
  have hsame (a b : ℤ_[p]) (i j : Fin 2) :
      Esl p a D i j=Esl p b D i j:= by
    rw [Esl_val,Esl_val]
    exact good_same p (D i j) (hgD i j) _ _
  have hv : Esl p 0 D 0 0=0:= by
    have hh : Esl p (-1) D 0 0= -Esl p 0 D 0 0:= by
      simpa only [if_true,neg_one_mul] using diag_reflect p true D hR
    rw [hsame (-1) 0 0 0] at hh
    have hh2 : (2:ZMod p)*Esl p 0 D 0 0=0:= by linear_combination hh
    exact (Dty68.twoUnit p hp7).mul_right_eq_zero.mp hh2
  have hzero' : Esl p 0 D=0:= by simp [Esl_shape p D hshape 0,hv]
  have hz (i j : Fin 2) :
      PadicInt.toZModPow 1 (value p (Fin 2) (fun _=>0) (D i j))=0:= by
    have he:= congrArg (fun M : Mat (ZMod p)=>M i j) hzero'
    have hr : PadicInt.toZMod (value p (Fin 2) (pt p 0) (D i j))=0:= by
      simpa only [Esl_val,Matrix.zero_apply] using he
    have hs:= good_same p (D i j) (hgD i j) (fun _=>0) (pt p 0)
    apply (down p).injective
    rw [down_mod,map_zero]
    exact hs.trans hr
  obtain ⟨Y,hY,h1,h2,h3⟩:= cube_finish p 2 X D hX hgD (fun _=>0) hz haxis.1 haxis.2
  refine ⟨Y,?_,⟨h1,h2,h3⟩⟩
  change X-0=_
  rw [sub_zero]
  exact hY
theorem signed_all_f (hp7 : 7 ≤ p) (r : ℕ) :
    ∃ D, realK p hp7 true true (r+1)-realK p hp7 true true r =
      prime p (Fin 2)^(3*(r+1)) • D ∧ Shape p D:= by
  induction r with
  | zero=> exact signed_base_f p hp7
  | succ r ih=>
    obtain ⟨D,hD,hshape⟩:= ih
    have hR:= Ref_sub p true _ _ (realK_reflect p hp7 true true (r+1))
      (realK_reflect p hp7 true true r)
    have hdR:= Ref_quot p true _ D (3*(r+1)) hD hR
    obtain ⟨g,hg⟩:= slice_signed p D hshape hdR
    obtain ⟨l,hl⟩:= lambda_exists p hp7
    have hh (b : ℕ) (hb : b∈range p) :
      mmap (PadicInt.toZMod.comp (value p (Fin 2) (ba p b (p-1-b)))) D=
        (g*(2*(b:ZMod p)+1)) • E00:= by
      rw [Esl_digit p b (mem_range.mp hb),hg (b:ℤ_[p]),map_natCast]
    exact signed_next_f p r hp7 D hD l hl g hh
end
end Dty129
end

-- SisterOrdinary
section
namespace Dty130
open Matrix Finset MvPolynomial Dty1 Dty2
  Dty0 Dty3 Dty11 Dty31
  Dty17 Dty5 Dty9 Dty38
  Dty47 Dty81 Dty23 Dty12
  Dty6 Dty71 Dty88 Dty96
  Dty53 Dty7 Dty8 Dty52 Dty51 Dty27
noncomputable section
variable (p : ℕ) [Fact p.Prime]
lemma jet_b_eq (hp7 : 7≤p) (r : ℕ) (z W : ℤ_[p]) :
    (defJ p r z W).b=-(evBmat p z (-1-z) (realK p hp7 false true r))ᵀ:= by
  have hp:= pow_pos (Fact.out:p.Prime).pos r
  have hD (i : ℕ) (hi : i∈Ico 1 (p^r)) :
      ((p^r:ℕ):ℚ_[p])*ip p z+i≠0:=
    pow_den_ne p r i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2 z
  rw [defJ,Dty98.jReg_b (fJ p) (fJ_symm p) _ _ _ hp hD]
  have he:= eval_realK p hp7 false true r z (-1-z)
  have hcast : ip p (-1-z)=-1-ip p z:= by simp
  rw [hcast] at he
  exact congrArg (fun M : Mat ℚ_[p]=> -Mᵀ) he.symm
theorem sample_gain (hp7 : 7≤p) (r : ℕ) :
    MP p (3*(r+1)) (evBmat p 0 (-1)
       (realK p hp7 false true (r+1)-realK p hp7 false true r)):= by
  obtain ⟨L,hL⟩:= both_all p hp7 false r
  obtain ⟨T,hT⟩:= firstJet_gain p hp7 r L hL 0 0
  rw [jet_b_eq p hp7,jet_b_eq p hp7,sub_zero] at hT
  rw [evBmat,map_sub]
  refine ⟨-Tᵀ,?_⟩
  ext i j
  have hh:= congrArg (fun M : Mat ℚ_[p]=> M j i) hT
  change -evB p 0 (-1) (realK p hp7 false true (r+1) i j) -
    -evB p 0 (-1) (realK p hp7 false true r i j) =
      (p:ℚ_[p])^(3*(r+1))*ip p (T j i) at hh
  change evB p 0 (-1) (realK p hp7 false true (r+1) i j) -
    evB p 0 (-1) (realK p hp7 false true r i j) =
      (p:ℚ_[p])^(3*(r+1))*ip p (-T j i)
  rw [map_neg,mul_neg]
  linear_combination -hh
theorem lift_sample (k : ℕ) (X Z : Mat (BLoc p))
    (hX : X=prime p (Fin 2)^k • Z) (hZ : MF p (Fin 2) Z)
    (hs : MP p (k+1) (evBmat p 0 (-1) X))
    (hr : ∀ j, ∃ u, X 1 j=locX p (Fin 2) 0^2*u)
    (hc : ∀ i, ∃ u, X i 1=locX p (Fin 2) 1^2*u) :
    ∃ W, X=prime p (Fin 2)^(k+1) • W:= by
  have hs':= hs
  rw [hX,evBmat,mmap_smul,evB_prime] at hs'
  obtain ⟨T,hT⟩:= hs'
  have hd (i j : Fin 2) : PadicInt.toZModPow 1 (value p (Fin 2) (pair p 0 (-1)) (Z i j))=0:= by
    let a:= value p (Fin 2) (pair p 0 (-1)) (Z i j)
    have ha : SP p (k+1) ((p:ℚ_[p])^k*ip p a):= by
      refine ⟨T i j,?_⟩
      exact congrArg (fun M : Mat ℚ_[p]=>M i j) hT
    have hh:= (d_iff_zmod p a).mp (peel_power p k a ha)
    apply (down p).injective
    rwa [down_mod,map_zero]
  obtain ⟨W,hW,_⟩:= cube_finish p k X Z hX hZ (pair p 0 (-1)) hd hr hc
  exact ⟨W,hW⟩
theorem plain_all_f (hp7 : 7≤p) (r : ℕ) :
    ∃ D, realK p hp7 false true (r+1)-realK p hp7 false true r =
      prime p (Fin 2)^(3*(r+1)) • D:= by
  have axisRows (s : ℕ) :
      ∀ j, ∃ u, (realK p hp7 false true (s+1)-realK p hp7 false true s) 1 j =
        locX p (Fin 2) 0^2*u:=
    fun j=> dvd_sub ((realK_axis p hp7 false true (s+1)).1 j)
      ((realK_axis p hp7 false true s).1 j)
  have axisCols (s : ℕ) :
      ∀ i, ∃ u, (realK p hp7 false true (s+1)-realK p hp7 false true s) i 1 =
        locX p (Fin 2) 1^2*u:=
    fun i=> dvd_sub ((realK_axis p hp7 false true (s+1)).2 i)
      ((realK_axis p hp7 false true s).2 i)
  induction r with
  | zero=>
    obtain ⟨Z,hZ,hgood⟩:= realK_p2 p hp7 false true 1
    have he : realK p hp7 false true (0+1)-realK p hp7 false true 0 =
      prime p (Fin 2)^2 • Z:= by
      change realK p hp7 false true 1-0=_
      rw [sub_zero,hZ]
    exact lift_sample p 2 _ Z he hgood (sample_gain p hp7 0) (axisRows 0) (axisCols 0)
  | succ r ih=>
    obtain ⟨D,hD⟩:= ih
    have hA:= real_increment p hp7 r
    obtain ⟨Z,hZ,hgood⟩:= block_defect p false (Jf p)
      (realK p hp7 false true (r+1)) (realK p hp7 false true r) D
      (chooseTransfer p hp7 (r+1)) (chooseTransfer p hp7 r)
      (3*(r+1)) (J_good p true) hA hD
    have hk : 3*(r+1)+2+1=3*(r+1+1):= by omega
    have hs:= sample_gain p hp7 (r+1)
    rw [←hk] at hs ⊢
    exact lift_sample p (3*(r+1)+2) _ Z hZ hgood hs (axisRows (r+1)) (axisCols (r+1))
end
end Dty130
end

-- OddSquare
section
open Finset
namespace Dty35
variable {R : Type*} [CommRing R]
def sign (i : ℕ) : R:= (-1:R)^(i+1)
def filt (f : ℕ→ R) (i : ℕ) : R:= if i%2=1 then 2*f i else 0
theorem sign_value (i : ℕ) : (sign i : R) = (if i%2=1 then 1 else -1):= by
  unfold sign
  by_cases ho : i%2=1
  · rw [if_pos ho]
    rw [show i+1=2*(i/2+1) by omega,pow_mul]
    norm_num
  · rw [if_neg ho]
    rw [show i+1=2*(i/2)+1 by omega,pow_succ,pow_mul]
    norm_num
theorem even_pair (f : ℕ→R) {N i : ℕ} (hi : i ≤ N) (hN : N%2=0) :
    filt f i * filt f (N-i) =
      2*(f i*f (N-i)+sign i*f i*f (N-i)):= by
  have he : (N-i)%2=i%2:= by omega
  unfold filt
  rw [he,sign_value]
  split <;> ring
theorem odd_pair (f : ℕ→R) {N i : ℕ} (hi : i ≤ N) (hN : N%2=1) :
    filt f i * filt f (N-i) = 0:= by
  unfold filt
  by_cases h : i%2=1
  · have hh : ¬ (N-i)%2=1:= by omega
    simp [h,hh]
  · simp [h]
def sq (f : ℕ→R) (N : ℕ) : R:= ∑ i ∈ range (N+1), f i*f (N-i)
theorem even_square (f : ℕ→R) {N : ℕ} (hN : N%2=0) :
    sq (filt f) N = 2*(sq f N + ∑ i ∈ range (N+1), sign i*f i*f (N-i)):= by
  unfold sq
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  exact even_pair f (by simpa using hi) hN
theorem odd_square (f : ℕ→R) {N : ℕ} (hN : N%2=1) : sq (filt f) N = 0:= by
  unfold sq
  exact sum_eq_zero (fun _ hi=> odd_pair f (by simpa using hi) hN)
end Dty35
end

-- CoeffBridge
section
namespace Dty72
open Finset Dty35 Dty49
open scoped PowerSeries
variable {R : Type*} [CommRing R]
variable (f : ℕ→ R)
theorem coeff_square (N : ℕ) :
    PowerSeries.coeff N ((PowerSeries.mk f)^2) = sq f N:= by
  rw [pow_two, PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk,Dty35.sq]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=> f i*f j) N
def tail (q : ℕ) (f : ℕ→ R) (i : ℕ) : R:=
  (q:R)*f i - if q ∣ i then f (i/q) else 0
theorem tail_sign_commute {q : ℕ} (hq : Odd q) (i : ℕ) :
    tail q (filt f) i = filt (tail q f) i:= by
  by_cases hdiv : q ∣ i
  · have hpar : (i/q)%2=i%2:= by
      have hd:= Nat.mul_div_cancel' hdiv
      obtain ⟨k,hk⟩:= hq
      have he : q%2=1:= by omega
      conv_rhs=> rw [←hd]
      rw [Nat.mul_mod,he]
      simp
    unfold tail filt
    simp only [if_pos hdiv,hpar]
    split <;> ring
  · unfold tail filt
    simp only [if_neg hdiv,sub_zero]
    split <;> ring
theorem coeff_even (q N : ℕ) (hq : Odd q) (hN : N%2=0) :
    PowerSeries.coeff N ((PowerSeries.mk (tail q (filt f)))^2) =
     2*(sq (tail q f) N +
       ∑ i∈range (N+1), sign i*tail q f i*tail q f (N-i)):= by
  have h : tail q (filt f) = filt (tail q f):= funext (tail_sign_commute f hq)
  rw [h,coeff_square,even_square _ hN]
theorem coeff_odd (q N : ℕ) (hq : Odd q) (hN : N%2=1) :
    PowerSeries.coeff N ((PowerSeries.mk (tail q (filt f)))^2) = 0:= by
  have h : tail q (filt f) = filt (tail q f):= funext (tail_sign_commute f hq)
  rw [h,coeff_square,odd_square _ hN]
end Dty72
end

-- CompareGrid
section
namespace Dty93
open Finset
variable {R : Type*} [AddCommGroup R]
theorem via_multiples (p n : ℕ) (hp : 0<p) (f : ℕ→R) :
    ∑ i∈(Ico 1 (p*n)).filter (fun i=>p∣i), f (i/p) =
      ∑ j∈Ico 1 n,f j:= by
  classical
  refine sum_bij (fun i _=> i/p) ?_ ?_ ?_ (by simp)
  · intro i hi
    obtain ⟨hi,hd⟩:= mem_filter.mp hi
    have hb:=mem_Ico.mp hi
    have hmul:= Nat.mul_div_cancel' hd
    refine mem_Ico.mpr ⟨?_,?_⟩
    · by_cases h0 : i/p=0
      · rw [h0,mul_zero] at hmul
        omega
      · exact Nat.pos_of_ne_zero h0
    · apply (Nat.div_lt_iff_lt_mul hp).mpr
      simpa only [Nat.mul_comm] using hb.2
  · intro i hi j hj he
    have hd:= Nat.mul_div_cancel' (mem_filter.mp hi).2
    have hd':= Nat.mul_div_cancel' (mem_filter.mp hj).2
    rw [he,hd'] at hd
    exact hd.symm
  · intro j hj
    have hb:= mem_Ico.mp hj
    refine ⟨p*j,mem_filter.mpr ⟨mem_Ico.mpr ⟨by
      have h:= Nat.mul_pos hp (by omega : 0<j)
      omega, Nat.mul_lt_mul_of_pos_left hb.2 hp⟩,dvd_mul_right _ _⟩,?_⟩
    rw [Nat.mul_comm,Nat.mul_div_cancel j hp]
theorem fine_minus_coarse (p n : ℕ) (hp : 0<p) (fine coarse : ℕ→R) :
    ((∑ i∈Ico 1 (p*n),fine i) - ∑ j∈Ico 1 n,coarse j) =
       ∑ i∈Ico 1 (p*n), (fine i - if p∣i then coarse (i/p) else 0):= by
  classical
  rw [sum_sub_distrib, ← sum_filter, via_multiples p n hp]
theorem same_valuation_step (p i n j : ℕ) (he : i+j=n) (hp : p∣n) :
    p∣i ↔ p∣j:= by
  constructor
  · intro hi
    rw [←he] at hp
    have h:= Nat.dvd_sub hp hi
    simpa using h
  · intro hj
    rw [←he] at hp
    have h:= Nat.dvd_sub hp hj
    simpa using h
end Dty93
end

-- ExactLeafBridge
section
namespace Dty58
open Finset Dty49 Dty35 Dty72
noncomputable section
def cSeq (A : ℕ→ℤ) (i : ℕ) : ℚ:= (A i : ℚ)/(i:ℚ)
def plain (A : ℕ→ℤ) (q j : ℕ) : ℚ:= Dty35.sq (tail q (cSeq A)) (q*j)
def signed (A : ℕ→ℤ) (q j : ℕ) : ℚ:=
  ∑ i∈range (q*j+1), sign i*tail q (cSeq A) i*tail q (cSeq A) (q*j-i)
def target (A : ℕ→ℤ) (q : ℕ) : PowerSeries ℚ:=
  PowerSeries.mk (fun i=> ((q:ℕ):ℚ) *
    (if i%2=1 then 2*(A i:ℚ)/(i:ℚ) else 0) - if q∣i then
      (if (i/q)%2=1 then 2*(A (i/q):ℚ)/((i/q:ℕ):ℚ) else 0) else 0)
lemma target_is_tail (A : ℕ→ℤ) (q : ℕ) :
    target A q = PowerSeries.mk (tail q (filt (cSeq A))):= by
  unfold target
  congr 1
  funext i
  unfold tail filt cSeq
  simp only [mul_div_assoc]
theorem odd_pair_tower (A : ℕ→ℤ) (p r j : ℕ) (hp : p.Prime) (hp7 : 7≤p)
    (hplus : Gain p (3*r) (plain A (p^r) j-plain A (p^(r-1)) j))
    (hminus : Gain p (3*r) (signed A (p^r) j-signed A (p^(r-1)) j)) :
    ∃ a b : ℤ, ¬(p:ℤ)∣b ∧
       PowerSeries.coeff (p^r*j) ((target A (p^r))^2) -
       PowerSeries.coeff (p^(r-1)*j) ((target A (p^(r-1)))^2)
       = (p:ℚ)^(3*r)*(a:ℚ)/(b:ℚ):= by
  have ho : Odd p:= hp.odd_of_ne_two (by omega)
  have hq : Odd (p^r):= ho.pow
  have hq' : Odd (p^(r-1)):= ho.pow
  have hm (q : ℕ) (h : Odd q) : (q*j)%2=j%2:= by
    obtain ⟨k,e⟩:= h
    have h' : q%2=1:= by omega
    rw [Nat.mul_mod,h',one_mul,Nat.mod_mod]
  simp only [target_is_tail]
  by_cases hj : j%2=0
  · rw [coeff_even (cSeq A) (p^r) _ hq (by rw [hm _ hq,hj]),
      coeff_even (cSeq A) (p^(r-1)) _ hq' (by rw [hm _ hq',hj])]
    change ∃ a b : ℤ, ¬(p:ℤ)∣b ∧
      2*(plain A (p^r) j+signed A (p^r) j)-
        2*(plain A (p^(r-1)) j+signed A (p^(r-1)) j) =
      (p:ℚ)^(3*r)*(a:ℚ)/(b:ℚ)
    apply witness
    have h:= gain_add hp hplus hminus
    have ht : Gain p 0 (2:ℚ):=
      ⟨2,by simpa using integer hp 2,by simp⟩
    have hh:= gain_mul hp ht h
    rw [zero_add] at hh
    convert hh using 1
    ring
  · have hj' : j%2=1:= by omega
    rw [coeff_odd (cSeq A) (p^r) _ hq (by rw [hm _ hq,hj']),
      coeff_odd (cSeq A) (p^(r-1)) _ hq' (by rw [hm _ hq',hj']),sub_zero]
    exact witness (gain_zero hp (3*r))
end
end Dty58
end

-- SisterCoefficient
section
namespace Dty100
open Finset Matrix Dty0 Dty3 Dty36
  Dty9 Dty38 Dty17 Dty16 Dty8
  Dty12 Dty23 Dty76
  Dty32 Dty15 Dty33 Dty6
noncomputable section
variable (p : ℕ) [Fact p.Prime]
lemma bilJf {R : Type*} [CommRing R] (u v : Fin 2→R) :
    bil u v !![4,-2;-2,1]=(2*u 0-u 1)*(2*v 0-v 1):= by
  simp [bil]
  ring
lemma k_evaluated_int (hp7 : 7≤p) (s : Bool) (r : ℕ) (z w : ℤ_[p]) :
    MP p 0 (K s (!![4,-2;-2,1] : Mat ℚ_[p]) (p^r) (ip p z) (ip p w)):= by
  refine ⟨mmap (Dty2.value p (Fin 2) (pair p z w)) (realK p hp7 s true r),?_⟩
  rw [pow_zero,one_smul,←mmap_comp]
  exact (eval_realK p hp7 s true r z w).symm
lemma k_evaluated_gain (hp7 : 7≤p) (s : Bool) (r : ℕ) (z w : ℤ_[p]) (D : Mat (BLoc p))
    (hD : realK p hp7 s true (r+1)-realK p hp7 s true r =
      Dty1.prime p (Fin 2)^(3*(r+1)) • D) :
    MP p (3*(r+1))
      (K s (!![4,-2;-2,1] : Mat ℚ_[p]) (p^(r+1)) (ip p z) (ip p w)-
       K s (!![4,-2;-2,1] : Mat ℚ_[p]) (p^r) (ip p z) (ip p w)):= by
  refine ⟨mmap (Dty2.value p (Fin 2) (pair p z w)) D,?_⟩
  have hr:= congrArg (evBmat p z w) hD
  rw [map_sub,eval_realK p hp7 s true (r+1),eval_realK p hp7 s true r] at hr
  unfold evBmat at hr
  rw [mmap_smul,evB_prime,evB,mmap_comp] at hr
  exact hr
theorem block_exact (s : Bool) (q a b : ℕ) :
    bil (sv p (q*a)) (sv p (q*b))
      (K s (!![4,-2;-2,1] : Mat ℚ_[p]) q (ip p (a:ℤ_[p])) (ip p (b:ℤ_[p]))) =
    25*(∑ i∈Ico 1 q,mask s i*(((q:ℚ_[p])/((q:ℚ_[p])*a+i))^2)*
        (fzQ p (q*a+i)*fzQ p (q*b+(q-i)))):= by
  rw [K,bil_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  obtain ⟨h0,h1⟩:= mem_Ico.mp hi
  rw [term,bil_smul,bil_tensor,head_state,head_state,bilJf,dlead p _ (by omega),dlead p _ (by omega),
    map_natCast]
  ring
end
end Dty100
namespace Dty48
open Finset Dty9 Dty12 Dty15 Dty6
  Dty82 Dty50 Dty7 Dty19
open Dty32
noncomputable section
variable (p : ℕ) [Fact p.Prime]
lemma sp_add {k : ℕ} {x y : ℚ_[p]} (hx : SP p k x) (hy : SP p k y) : SP p k (x+y):= by
  obtain ⟨u,rfl⟩:= hx
  obtain ⟨v,rfl⟩:= hy
  exact ⟨u+v,by rw [map_add,mul_add]⟩
lemma sp_sub {k : ℕ} {x y : ℚ_[p]} (hx : SP p k x) (hy : SP p k y) : SP p k (x-y):= by
  obtain ⟨u,rfl⟩:= hx
  obtain ⟨v,rfl⟩:= hy
  exact ⟨u-v,by rw [map_sub,mul_sub]⟩
lemma sp_mul {k m : ℕ} {x y : ℚ_[p]} (hx : SP p k x) (hy : SP p m y) : SP p (k+m) (x*y):= by
  obtain ⟨u,rfl⟩:= hx
  obtain ⟨v,rfl⟩:= hy
  exact ⟨u*v,by rw [map_mul,pow_add]; ring⟩
lemma sp_mp {k : ℕ} {x y : ℤ_[p]} (h : D p k (x-y)) :
    SP p k (ip p x-ip p y):= by
  obtain ⟨u,hu⟩:= h
  refine ⟨u,?_⟩
  have hr:= congrArg (ip p) hu
  simpa only [map_sub,map_mul,map_pow,map_natCast] using hr
lemma take_div (r s u : ℕ) (hu : ¬p∣u) (x : ℚ_[p]) (hx : SP p (r+s) x) :
    SP p r (x/((p^s*u:ℕ):ℚ_[p])):= by
  obtain ⟨a,ha⟩:= hx
  obtain ⟨v,hv⟩:= inv_unit p (u:ℤ_[p]) (unit_nat p u hu)
  refine ⟨a*v,?_⟩
  rw [ha,Nat.cast_mul,Nat.cast_pow,pow_add,map_mul,←hv,map_natCast]
  have hh : (p:ℚ_[p])^r*(p:ℚ_[p])^s*ip p a=(p:ℚ_[p])^s*((p:ℚ_[p])^r*ip p a):= by ring
  rw [hh,mul_div_mul_left _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero)),
    div_eq_mul_inv,mul_assoc]
def divTail (r a : ℕ) : ℚ_[p]:=
  (fzQ p (p^r*a)-fzQ p a)/(a:ℚ_[p])
theorem power_depth (hp7 : 7≤p) (r s u : ℕ) :
    SP p (3*(r+s+1)) (fzQ p (p^(r+1)*(p^s*u))-fzQ p (p^r*(p^s*u))):= by
  have hs : p^(r+1)*(p^s*u)=p^(r+s+1)*u:= by
    rw [←mul_assoc,←pow_add,show r+1+s=r+s+1 by omega]
  have hr : p^r*(p^s*u)=p^(r+s)*u:= by rw [←mul_assoc,←pow_add]
  rw [hs,hr]
  exact fz_power_gain p hp7 (r+s) u
theorem tail_step (hp7 : 7≤p) (r a : ℕ) :
    SP p (3*(r+1)) (divTail p (r+1) a-divTail p r a):= by
  by_cases h0 : a=0
  · exact ⟨0,by simp [h0,divTail]⟩
  obtain ⟨s,u,hu,ha⟩:= Dty42.fact_nonzero p a (Nat.pos_of_ne_zero h0)
  have hdepth:= power_depth p hp7 r s u
  have hg:= sp_mono p (3*(r+1)+s) _ (by omega) _ hdepth
  have hh:= take_div p (3*(r+1)) s u hu _ hg
  rw [divTail,divTail,←sub_div]
  rw [show fzQ p (p^(r+1)*a)-fzQ p a-(fzQ p (p^r*a)-fzQ p a)=
    fzQ p (p^(r+1)*a)-fzQ p (p^r*a) by ring,ha]
  exact hh
theorem tail_integral (hp7 : 7≤p) (r a : ℕ) : SP p 0 (divTail p r a):= by
  induction r with
  | zero=> exact ⟨0,by simp [divTail]⟩
  | succ r ih=>
    have h:= sp_mono p 0 _ (Nat.zero_le _) _ (tail_step p hp7 r a)
    simpa only [sub_add_cancel] using sp_add p h ih
theorem tail_product (hp7 : 7≤p) (r a b : ℕ) :
    SP p (3*(r+1))
      (divTail p (r+1) a*divTail p (r+1) b-divTail p r a*divTail p r b):= by
  have ha:= sp_mul p (tail_step p hp7 r a) (tail_integral p hp7 (r+1) b)
  have hb:= sp_mul p (tail_integral p hp7 r a) (tail_step p hp7 r b)
  rw [add_zero] at ha
  rw [zero_add] at hb
  have h:= sp_add p ha hb
  convert h using 1
  ring
theorem correction (r s u v n : ℕ) (hu : ¬p∣u) (hv : ¬p∣v)
    (hi : p^s*u+p^s*v=p^r*n) (x : ℚ_[p]) (hx : SP p (3*s) x) :
    let i:= ((p^s*u:ℕ):ℚ_[p])
    let j:= ((p^s*v:ℕ):ℚ_[p])
    SP p (3*r) (((p:ℚ_[p])^r)^2*x*((i*j)⁻¹+(i^2)⁻¹)):= by
  obtain ⟨w,hw⟩:= hx
  obtain ⟨U,hU⟩:= inv_unit p (u:ℤ_[p]) (unit_nat p u hu)
  obtain ⟨V,hV⟩:= inv_unit p (v:ℤ_[p]) (unit_nat p v hv)
  rw [map_natCast] at hU hV
  have hp0 : (p:ℚ_[p])≠0:= Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
  have hu0 : (u:ℚ_[p])≠0:= by exact_mod_cast (fun h=>hu (h.symm ▸ dvd_zero p) : u≠0)
  have hv0 : (v:ℚ_[p])≠0:= by exact_mod_cast (fun h=>hv (h.symm ▸ dvd_zero p) : v≠0)
  let i : ℚ_[p]:= ((p^s*u:ℕ):ℚ_[p])
  let j : ℚ_[p]:= ((p^s*v:ℕ):ℚ_[p])
  have h0 : i≠0:= by dsimp [i]; push_cast; exact mul_ne_zero (pow_ne_zero _ hp0) hu0
  have h1 : j≠0:= by dsimp [j]; push_cast; exact mul_ne_zero (pow_ne_zero _ hp0) hv0
  have he : i+j=(p:ℚ_[p])^r*n:= by
    have hh:= congrArg (fun n : ℕ=> (n:ℚ_[p])) hi
    simpa only [i,j,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using hh
  refine ⟨(n:ℤ_[p])*w*U^2*V,?_⟩
  change ((p:ℚ_[p])^r)^2*x*((i*j)⁻¹+(i^2)⁻¹)=_
  have ht : (i*j)⁻¹+(i^2)⁻¹=(i+j)/(i^2*j):= by field_simp [h0,h1] <;> ring
  rw [ht,he,hw,map_mul,map_mul,map_mul,map_pow,map_natCast,←hU,←hV]
  dsimp only [i,j]
  push_cast
  field_simp [hp0,hu0,hv0]
  simp only [←pow_mul, Nat.mul_comm 3 s]
  ring
end
end Dty48
namespace Dty59
open Dty48 Dty12 Dty9 Dty15
  Dty50 Dty82 Dty6
open Dty32
noncomputable section
variable (p : ℕ) [Fact p.Prime]
lemma sp_int (c : ℤ_[p]) : SP p 0 (ip p c):= ⟨c,by simp⟩
lemma sp_neg {k : ℕ} {x : ℚ_[p]} (h : SP p k x) : SP p k (-x):= by
  obtain ⟨a,rfl⟩:= h
  exact ⟨-a,by rw [map_neg,mul_neg]⟩
theorem adjacent (hp7 : 7≤p) (s u : ℕ) :
    SP p (3*(s+1)) (fzQ p (p^(s+1)*u)-fzQ p (p^s*u)):= by
  exact fz_power_gain p hp7 s u
theorem pair_gain_succ (hp7 : 7≤p) (s u v : ℕ) :
    SP p (3*(s+1))
      (fzQ p (p^(s+1)*u)*fzQ p (p^(s+1)*v)-
        fzQ p (p^s*u)*fzQ p (p^s*v)):= by
  have ha:= sp_mul p (adjacent p hp7 s u) (fz_integral p (p^(s+1)*v))
  have hb:= sp_mul p (fz_integral p (p^s*u)) (adjacent p hp7 s v)
  rw [add_zero] at ha
  rw [zero_add] at hb
  convert sp_add p ha hb using 1
  ring
def coarse (i j : ℕ) : ℚ_[p]:=
  if p∣i then fzQ p (i/p)*fzQ p (j/p) else 0
theorem coarse_val (hp7 : 7≤p) (s u v : ℕ) (hu : ¬p∣u) :
    SP p (3*s) (fzQ p (p^s*u)*fzQ p (p^s*v)-coarse p (p^s*u) (p^s*v)):= by
  cases s with
  | zero=>
    simpa only [pow_zero,one_mul,coarse,if_neg hu,sub_zero,Nat.mul_zero] using
      sp_mul p (fz_integral p u) (fz_integral p v)
  | succ s=>
    have hpu : p^(s+1)*u=p*(p^s*u):= by rw [pow_succ']; ring
    have hpv : p^(s+1)*v=p*(p^s*v):= by rw [pow_succ']; ring
    have hpos:= (Fact.out:p.Prime).pos
    have hc : coarse p (p^(s+1)*u) (p^(s+1)*v)=fzQ p (p^s*u)*fzQ p (p^s*v):= by
      rw [hpu,hpv,coarse,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hpos,
        Nat.mul_div_cancel_left _ hpos]
    rw [hc]
    exact pair_gain_succ p hp7 s u v
theorem coarse_error (hp7 : 7≤p) (r s u v n : ℕ) (hu : ¬p∣u) (hv : ¬p∣v)
    (hi : p^s*u+p^s*v=p^r*n) :
    let a:= p^s*u
    let b:= p^s*v
    let i:= (a:ℚ_[p])
    let j:= (b:ℚ_[p])
    let X:= fzQ p a*fzQ p b-coarse p a b
    SP p (3*r) (((p:ℚ_[p])^r)^2*X/(i*j) - -(((p:ℚ_[p])^r)^2*X/i^2)):= by
  dsimp only
  have h:= correction p r s u v n hu hv hi _ (coarse_val p hp7 s u v hu)
  dsimp only at h
  simp only [div_eq_mul_inv]
  convert h using 1
  ring
end
end Dty59
namespace Dty60
open Finset Dty41 Dty16 Dty48 Dty12
  Dty9 Dty72 Dty58 Dty35 Dty59
  Dty44 Dty15 Dty67 Dty49
open Dty32
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def rawTail (q i : ℕ) : ℚ_[p]:=
  (q:ℚ_[p])*(fzQ p i/i) - if q∣i then fzQ p (i/q)/(i/q:ℕ) else 0
def rawCoeff (s : Bool) (q j : ℕ) : ℚ_[p]:=
  ∑ i∈Ico 1 (q*j), mask s i*rawTail p q i*rawTail p q (q*j-i)
def prodTerm (q a c b : ℕ) : ℚ_[p]:=
  ((q:ℚ_[p])^2*(fzQ p (q*a+b)*fzQ p (q*c+(q-b))))/
    (((q*a+b:ℕ):ℚ_[p])*((q*c+(q-b):ℕ):ℚ_[p]))
def cross (s : Bool) (q a c : ℕ) : ℚ_[p]:=
  ∑ b∈Ico 1 q,mask s b*prodTerm p q a c b
def boundaryTerm (r j a : ℕ) : ℚ_[p]:= divTail p r a*divTail p r (j-a)
lemma mask_zero (s : Bool) : (mask s 0:ℚ_[p])=1:= by cases s <;> simp [mask]
lemma mask_integral (s : Bool) (i : ℕ) : SP p 0 (mask s i:ℚ_[p]):= by
  cases s
  · exact sp_int p 1
  · refine ⟨(-1:ℤ_[p])^i,?_⟩
    simp [mask]
lemma tail_zero (q : ℕ) : rawTail p q 0=0:= by simp [rawTail]
lemma tail_nondvd {q i : ℕ} (h : ¬ q∣i) :
    rawTail p q i=(q:ℚ_[p])*(fzQ p i/i):= by simp [rawTail,h]
lemma tail_on_power (r a : ℕ) (ha : 0<a) :
    rawTail p (p^r) (p^r*a)=divTail p r a:= by
  have qpos:= pow_pos (Fact.out:p.Prime).pos r
  have qnz : ((p^r:ℕ):ℚ_[p])≠0:= Nat.cast_ne_zero.mpr (Nat.ne_of_gt qpos)
  have anz : (a:ℚ_[p])≠0:= Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  rw [rawTail,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ qpos,divTail,Nat.cast_mul]
  field_simp [qnz,anz]
lemma positive_pair {q j a b : ℕ} (ha : a<j) (hb : b<q) :
    (q*a+b)+(q*(j-1-a)+(q-b))=q*j:= by
  have hj : j=a+1+(j-1-a):= by omega
  calc
    (q*a+b)+(q*(j-1-a)+(q-b))=(q*a+q)+q*(j-1-a):= by omega
    _ = q*(a+1+(j-1-a)):= by rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    _ = q*j:= by rw [←hj]
lemma div_add_power_iff {q a b : ℕ} : q∣q*a+b ↔ q∣b:= by
  constructor
  · intro h
    have ht:= Nat.dvd_sub h (dvd_mul_right q a)
    rwa [Nat.add_sub_cancel_left] at ht
  · intro h
    exact dvd_add (dvd_mul_right q a) h
lemma inner_exact (s : Bool) (q j a b : ℕ) (ho : Odd q) (ha : a<j)
    (hb1 : 0<b) (hb2 : b<q) :
    mask s (q*a+b)*rawTail p q (q*a+b)*rawTail p q (q*j-(q*a+b)) =
      (mask s a:ℚ_[p])*(mask s b*prodTerm p q a (j-1-a) b):= by
  have hs:= positive_pair ha hb2
  rw [show q*j-(q*a+b)=q*(j-1-a)+(q-b) by omega]
  have hx : ¬q∣q*a+b:= fun h=>(Nat.not_dvd_of_pos_of_lt hb1 hb2) (div_add_power_iff.mp h)
  have hy : ¬q∣q*(j-1-a)+(q-b):= fun h=>
    (Nat.not_dvd_of_pos_of_lt (by omega : 0<q-b) (by omega : q-b<q)) (div_add_power_iff.mp h)
  rw [mask_digit s ho,tail_nondvd p hx,tail_nondvd p hy,prodTerm]
  simp only [div_eq_mul_inv,mul_inv_rev,pow_two]
  ring
lemma boundary_exact (hp7 : 7≤p) (s : Bool) (r j a : ℕ) (ha : 0<a) (haj : a<j) :
    mask s (p^r*a)*rawTail p (p^r) (p^r*a)*rawTail p (p^r) (p^r*j-p^r*a) =
      mask s a*boundaryTerm p r j a:= by
  have ho : Odd p:= (Fact.out:p.Prime).odd_of_ne_two (by omega)
  have hm : (mask s (p^r*a):ℚ_[p])=mask s a:= by
    simpa only [Nat.add_zero,mask_zero p,mul_one] using (mask_digit (F:=ℚ_[p]) s (b:=a) (j:=0) (ho.pow (n:=r)))
  rw [hm,←Nat.mul_sub_left_distrib,tail_on_power p r a ha,tail_on_power p r (j-a) (by omega),boundaryTerm]
  ring
theorem split_coeff (hp7 : 7≤p) (s : Bool) (r j : ℕ) :
    rawCoeff p s (p^r) j=
      (∑ a∈range j,mask s a*cross p s (p^r) a (j-1-a))+
        ∑ a∈Ico 1 j,mask s a*boundaryTerm p r j a:= by
  let q:= p^r
  by_cases hJ : j=0
  · simp [hJ,rawCoeff]
  have hq : 0<q:= pow_pos (Fact.out:p.Prime).pos _
  have hj : 0<j:= Nat.pos_of_ne_zero hJ
  have ho : Odd q:= ((Fact.out:p.Prime).odd_of_ne_two (by omega)).pow
  let f (i : ℕ) : ℚ_[p]:= mask s i*rawTail p q i*rawTail p q (q*j-i)
  have f0 : f 0=0:= by simp [f,tail_zero]
  change (∑ i∈Ico 1 (q*j),f i)=_
  rw [Nat.mul_comm q j,sum_interior_digits j q hj hq f f0]
  congr 1
  · apply sum_congr rfl
    intro a ha
    rw [cross,mul_sum]
    apply sum_congr rfl
    intro b hb
    exact inner_exact p s q j a b ho (mem_range.mp ha) (mem_Ico.mp hb).1 (mem_Ico.mp hb).2
  · apply sum_congr rfl
    intro a ha
    exact boundary_exact p hp7 s r j a (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
end
end Dty60
namespace Dty54
open Finset Dty9 Dty12 Dty48
  Dty59 Dty60 Dty16 Dty93
open Dty32
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def wprod (sq : Bool) (q i j : ℕ) (x : ℚ_[p]) : ℚ_[p]:=
  ((q:ℚ_[p])^2*x)/(if sq then (i:ℚ_[p])^2 else (i:ℚ_[p])*(j:ℚ_[p]))
def grid (sq s : Bool) (q a c : ℕ) : ℚ_[p]:=
  ∑ b∈Ico 1 q,mask s b*wprod p sq q (q*a+b) (q*c+(q-b))
    (fzQ p (q*a+b)*fzQ p (q*c+(q-b)))
lemma grid_cross (s : Bool) (q a c : ℕ) : grid p false s q a c=cross p s q a c:= rfl
lemma wprod_sub (sq : Bool) (q i j : ℕ) (x y : ℚ_[p]) :
    wprod p sq q i j (x-y)=wprod p sq q i j x-wprod p sq q i j y:= by
  unfold wprod
  rw [mul_sub,sub_div]
lemma wprod_joint (sq : Bool) (q i j : ℕ) (x : ℚ_[p]) :
    wprod p sq (p*q) (p*i) (p*j) x=wprod p sq q i j x:= by
  have hp : (p:ℚ_[p])≠0:= Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
  cases sq <;> simp only [wprod,Nat.cast_mul,Bool.false_eq_true,if_false,if_true]
  · rw [show (p:ℚ_[p])*i*((p:ℚ_[p])*j)=(p:ℚ_[p])^2*((i:ℚ_[p])*j) by ring]
    rw [mul_pow,mul_assoc,mul_div_mul_left _ _ (pow_ne_zero _ hp)]
  · rw [mul_pow,mul_pow,mul_assoc,mul_div_mul_left _ _ (pow_ne_zero _ hp)]
lemma match_index (q a c b : ℕ) (hb : p∣b) :
    (p*q*a+b = p*(q*a+b/p)) ∧
    (p*q*c+(p*q-b)=p*(q*c+(q-b/p))):= by
  have hB:= Nat.mul_div_cancel' hb
  constructor
  · rw [Nat.mul_add,hB,mul_assoc]
  · rw [Nat.mul_add,Nat.mul_sub_left_distrib,hB,mul_assoc]
theorem grid_diff (hp7 : 7≤p) (sq s : Bool) (q a c : ℕ) :
    grid p sq s (p*q) a c-grid p sq s q a c=
      ∑ b∈Ico 1 (p*q),mask s b*
        wprod p sq (p*q) (p*q*a+b) (p*q*c+(p*q-b))
          (fzQ p (p*q*a+b)*fzQ p (p*q*c+(p*q-b))-
            coarse p (p*q*a+b) (p*q*c+(p*q-b))):= by
  have hp:= (Fact.out:p.Prime).pos
  have ho:= (Fact.out:p.Prime).odd_of_ne_two (by omega)
  unfold grid
  rw [fine_minus_coarse p q hp]
  apply sum_congr rfl
  intro b hb
  have hD : p∣p*q*a+b ↔ p∣b:= by
    rw [mul_assoc]
    exact div_add_power_iff
  by_cases hB : p∣b
  · obtain ⟨hI,hJ⟩:= match_index p q a c b hB
    have hd:= Nat.mul_div_cancel' hB
    have hm : (mask s b:ℚ_[p])=mask s (b/p):= by
      conv_lhs=> rw [←hd,←Nat.add_zero (p*(b/p))]
      rw [mask_digit s ho,mask_zero p,mul_one]
    rw [if_pos hB,coarse,if_pos (hD.mpr hB),wprod_sub,mul_sub]
    rw [hI,hJ,Nat.mul_div_cancel_left _ hp,Nat.mul_div_cancel_left _ hp,hm]
    simp only [wprod_joint]
  · rw [if_neg hB,coarse,if_neg (fun h=>hB (hD.mp h)),sub_zero,sub_zero]
end
end Dty54
namespace Dty54
open Finset Dty9 Dty12 Dty48
  Dty59 Dty60 Dty16 Dty93
open Dty32
noncomputable section
variable (p : ℕ) [Fact p.Prime]
lemma valuations {i j n r : ℕ} (hi : 0 < i) (hij : i+j=p^r*n) (hn : ¬p^r∣i) :
    ∃ s u v : ℕ, s < r ∧ ¬p∣u ∧ ¬p∣v ∧ i=p^s*u ∧ j=p^s*v:= by
  obtain ⟨s,u,hu,hiS⟩:= Dty42.fact_nonzero p i hi
  have hs : s < r:= by
    by_contra! h
    exact hn ((pow_dvd_pow p h).trans (by rw [hiS]; exact dvd_mul_right _ _))
  have hps : p^s∣i:= ⟨u,hiS⟩
  have hpSn : p^s∣p^r*n:= (pow_dvd_pow p (by omega : s≤r)).trans (dvd_mul_right _ _)
  have hpSj : p^s∣j:= (same_valuation_step (p^s) i _ j hij hpSn).mp hps
  obtain ⟨v,hjS⟩:= hpSj
  have hv : ¬p∣v:= by
    intro hv
    have hPN : p^(s+1)∣p^r*n:= (pow_dvd_pow p (by omega : s+1≤r)).trans (dvd_mul_right _ _)
    have hPJ : p^(s+1)∣j:= by
      rw [hjS,pow_succ]
      exact Nat.mul_dvd_mul_left (p^s) hv
    have hPI:= (same_valuation_step (p^(s+1)) i _ j hij hPN).mpr hPJ
    rw [hiS,pow_succ] at hPI
    exact hu (Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out:p.Prime).pos s) hPI)
  exact ⟨s,u,v,hs,hu,hv,hiS,hjS⟩
end
end Dty54
namespace Dty54
open Finset Dty9 Dty12 Dty48
  Dty59 Dty60 Dty16 Dty93
open Dty32
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem reciprocal_error (hp7 : 7≤p) (s : Bool) (r a c b : ℕ)
    (hb1 : 0<b) (hb2 : b<p^r) :
    let q:= p^r
    let i:= q*a+b
    let j:= q*c+(q-b)
    let X:= fzQ p i*fzQ p j-coarse p i j
    SP p (3*r) (mask s b*wprod p false q i j X+mask s b*wprod p true q i j X):= by
  dsimp only
  let i:= p^r*a+b
  let j:= p^r*c+(p^r-b)
  have hsum : i+j=p^r*(a+c+1):= by
    dsimp only [i,j]
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  have hi : 0 < i:= by dsimp only [i]; omega
  have hni : ¬ p^r∣i:= fun h=>(Nat.not_dvd_of_pos_of_lt hb1 hb2) (div_add_power_iff.mp h)
  obtain ⟨t,u,v,_ht,hu,hv,hI,hJ⟩:= valuations p hi hsum hni
  have hsum' : p^t*u+p^t*v=p^r*(a+c+1):= by rwa [←hI,←hJ]
  have he:= coarse_error p hp7 r t u v (a+c+1) hu hv hsum'
  dsimp only at he
  rw [←hI,←hJ,sub_neg_eq_add] at he
  have hh:= sp_mul p (mask_integral p s b) he
  rw [zero_add] at hh
  simpa only [wprod,Bool.false_eq_true,if_false,if_true,mul_add,Nat.cast_pow] using hh
end
end Dty54
namespace Dty54
open Finset Dty9 Dty12 Dty48
  Dty59 Dty60 Dty16 Dty93
open Dty32
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem grid_reciprocal (hp7 : 7≤p) (s : Bool) (r a c : ℕ) :
    SP p (3*(r+1)) ((grid p false s (p^(r+1)) a c-grid p false s (p^r) a c) +
      (grid p true s (p^(r+1)) a c-grid p true s (p^r) a c)):= by
  simp only [pow_succ' p r]
  rw [grid_diff p hp7 false,grid_diff p hp7 true,←sum_add_distrib]
  apply sp_sum p
  intro b hb
  have h1:= (mem_Ico.mp hb).1
  have h2 : b<p^(r+1):= by simpa only [pow_succ'] using (mem_Ico.mp hb).2
  simpa only [pow_succ'] using reciprocal_error p hp7 s (r+1) a c b h1 h2
end
end Dty54
namespace Dty55
open Finset Matrix Dty0 Dty9 Dty23 Dty12 Dty48
  Dty60 Dty17 Dty81 Dty76
  Dty54 Dty59 Dty16 Dty19
  Dty58 Dty67 Dty49 Dty72
  Dty44 Dty15 Dty35
open Dty32
noncomputable section
variable (p : ℕ) [Fact p.Prime]
private theorem square_weight {F : Type*} [Field F] (m q d x y : F) :
    m*(q/d)^2*(x*y)=m*(q^2*(x*y)/d^2):= by
  rw [div_pow]
  ring
lemma square_identity (s : Bool) (q a c : ℕ) :
    bil (sv p (q*a)) (sv p (q*c))
      (K s (!![4,-2;-2,1] : Mat ℚ_[p]) q (ip p (a:ℤ_[p])) (ip p (c:ℤ_[p]))) =
        25*grid p true s q a c:= by
  refine (Dty100.block_exact p s q a c).trans ?_
  apply congrArg (fun t : ℚ_[p]=> 25*t)
  unfold grid
  apply sum_congr rfl
  intro b _
  simp only [wprod,if_true,Nat.cast_add,Nat.cast_mul]
  exact square_weight _ _ _ _ _
lemma strip25 (hp7 : 7≤p) (k : ℕ) (x : ℚ_[p]) (h : SP p k (25*x)) : SP p k x:= by
  obtain ⟨v,hv⟩:= inv_unit p ((5:ℤ_[p])^2)
    ((unit_nat p 5 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).pow 2)
  have hm : ip p (5:ℤ_[p])=(5:ℚ_[p]):= map_ofNat _ 5
  rw [map_pow,hm,show (5:ℚ_[p])^2=25 by norm_num] at hv
  have hU : SP p 0 ((25:ℚ_[p])⁻¹):= ⟨v,by simpa only [pow_zero,one_mul] using hv⟩
  have hr:= sp_mul p hU h
  rwa [zero_add,inv_mul_cancel_left₀ (by norm_num : (25:ℚ_[p])≠0)] at hr
end
end Dty55
namespace Dty55
open Finset Matrix Dty0 Dty9 Dty23 Dty12 Dty48
  Dty60 Dty17 Dty81 Dty76
  Dty54 Dty59 Dty16 Dty19
  Dty58 Dty67 Dty49 Dty72
  Dty44 Dty15 Dty35
open Dty32
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem both_all_f (hp7 : 7≤p) (s : Bool) (r : ℕ) :
    ∃ D, realK p hp7 s true (r+1)-realK p hp7 s true r =
      Dty1.prime p (Fin 2)^(3*(r+1)) • D:= by
  cases s
  · exact Dty130.plain_all_f p hp7 r
  · obtain ⟨D,hD,_⟩:= Dty129.signed_all_f p hp7 r
    exact ⟨D,hD⟩
theorem square_gain (hp7 : 7≤p) (s : Bool) (r a c : ℕ) :
    SP p (3*(r+1))
      (grid p true s (p^(r+1)) a c-grid p true s (p^r) a c):= by
  let q:= p^(r+1)
  let t:= p^r
  let k:= 3*(r+1)
  let Q (k0 : ℕ):= K s (!![4,-2;-2,1] : Mat ℚ_[p]) k0 (ip p (a:ℤ_[p])) (ip p (c:ℤ_[p]))
  obtain ⟨D,hD⟩:= both_all_f p hp7 s r
  have hA : MP p k (Q q-Q t):= Dty100.k_evaluated_gain p hp7 s r _ _ D hD
  have hA0 : MP p 0 (Q t):= Dty100.k_evaluated_int p hp7 s r _ _
  have ha:= state_int p (q*a)
  have hc:= state_int p (q*c)
  have ha0:= state_int p (t*a)
  have hd:= state_diff p hp7 r a
  have he:= state_diff p hp7 r c
  have h1:= bil_depth p _ _ _ 0 0 k ha hc hA
  have h2:= bil_depth p _ _ _ k 0 0 hd hc hA0
  have h3:= bil_depth p _ _ _ 0 k 0 ha0 he hA0
  rw [zero_add,zero_add] at h1
  rw [add_zero,add_zero] at h2
  rw [zero_add,add_zero] at h3
  have hh:= sp_add p (sp_add p h1 h2) h3
  have hf : SP p k (bil (sv p (q*a)) (sv p (q*c)) (Q q)-
      bil (sv p (t*a)) (sv p (t*c)) (Q t)):= by
    rw [bil_change (sv p (q*a)) (sv p (t*a)) (sv p (q*c)) (sv p (t*c)) (Q q) (Q t)]
    exact hh
  have hq : bil (sv p (q*a)) (sv p (q*c)) (Q q)=25*grid p true s q a c:=
    square_identity p s q a c
  have ht : bil (sv p (t*a)) (sv p (t*c)) (Q t)=25*grid p true s t a c:=
    square_identity p s t a c
  rw [hq,ht,←mul_sub] at hf
  exact strip25 p hp7 k _ hf
end
end Dty55
namespace Dty55
open Finset Matrix Dty9 Dty23 Dty12 Dty48
  Dty60 Dty17 Dty81 Dty76
  Dty54 Dty59 Dty16 Dty19
  Dty58 Dty67 Dty49 Dty72
  Dty44 Dty15 Dty35
open Dty32
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem cross_gain (hp7 : 7≤p) (s : Bool) (r a c : ℕ) :
    SP p (3*(r+1)) (cross p s (p^(r+1)) a c-cross p s (p^r) a c):= by
  have hh:= sp_sub p (grid_reciprocal p hp7 s r a c) (square_gain p hp7 s r a c)
  rwa [add_sub_cancel_right,grid_cross p s,grid_cross p s] at hh
theorem coefficient_gain (hp7 : 7≤p) (s : Bool) (r j : ℕ) :
    SP p (3*(r+1)) (rawCoeff p s (p^(r+1)) j-rawCoeff p s (p^r) j):= by
  rw [split_coeff p hp7,split_coeff p hp7,add_sub_add_comm,←sum_sub_distrib,←sum_sub_distrib]
  apply sp_add p
  · apply sp_sum p
    intro a ha
    rw [←mul_sub]
    have h:= sp_mul p (mask_integral p s a) (cross_gain p hp7 s r a (j-1-a))
    rwa [zero_add] at h
  · apply sp_sum p
    intro a ha
    rw [←mul_sub]
    have h:= sp_mul p (mask_integral p s a) (tail_product p hp7 r a (j-a))
    rwa [zero_add] at h
end
end Dty55
namespace Dty55
open Finset Dty9 Dty12 Dty48 Dty60
  Dty16 Dty58 Dty67 Dty49
  Dty72 Dty44 Dty15 Dty35
open Dty32
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def cInt (i : ℕ) : ℤ:= Fval i
lemma map_tail (q i : ℕ) :
    ((tail q (cSeq cInt) i:ℚ):ℚ_[p])=rawTail p q i:= by
  unfold tail cSeq cInt rawTail fzQ
  by_cases h : q∣i <;> simp only [h,if_true,if_false,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,
    Rat.cast_natCast,Rat.cast_intCast,Int.cast_natCast,map_natCast,Rat.cast_zero]
lemma range_trim {R : Type*} [AddCommMonoid R] (f : ℕ→R) (N : ℕ) (f0 : f 0=0) (fN : f N=0) :
    (∑ n∈range (N+1),f n)=∑ n∈Ico 1 N,f n:= by
  rw [sum_range_succ,fN,add_zero]
  by_cases hn : N=0
  · simp [hn]
  · rw [Dty41.range_interior N (Nat.pos_of_ne_zero hn),f0,zero_add]
lemma map_plain (q j : ℕ) :
    ((plain cInt q j:ℚ):ℚ_[p])=rawCoeff p false q j:= by
  unfold plain Dty35.sq rawCoeff
  push_cast
  simp only [map_tail,mask,Bool.false_eq_true,if_false,one_mul]
  apply range_trim
  · simp [tail_zero]
  · simp [tail_zero]
lemma map_signed (q j : ℕ) :
    ((Dty58.signed cInt q j:ℚ):ℚ_[p])= -rawCoeff p true q j:= by
  unfold Dty58.signed rawCoeff
  push_cast
  simp only [map_tail,Dty35.sign,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,pow_succ, mul_neg_one,
    Dty16.mask,if_true,neg_mul,Finset.sum_neg_distrib]
  congr 1
  apply range_trim
  · simp [tail_zero]
  · simp [tail_zero]
lemma gain_from_SP (k : ℕ) (x : ℚ) (h : SP p k (x:ℚ_[p])) : Gain p k x:=
  (padic_witness p x k).mpr h
end
end Dty55
namespace Dty55
open Finset Matrix Dty9 Dty23 Dty12 Dty48
  Dty60 Dty17 Dty81 Dty76
  Dty54 Dty59 Dty16 Dty19
  Dty58 Dty67 Dty49 Dty72
  Dty44 Dty15 Dty35
open Dty32
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem closed_odd_leaf (hp7 : 7≤p) (r j : ℕ) (hr : 1≤r) :
    ∃ a b : ℤ, ¬(p:ℤ)∣b ∧
       PowerSeries.coeff (p^r*j) ((target cInt (p^r))^2) -
       PowerSeries.coeff (p^(r-1)*j) ((target cInt (p^(r-1)))^2)
       = (p:ℚ)^(3*r)*(a:ℚ)/(b:ℚ):= by
  have hR : r-1+1=r:= by omega
  apply odd_pair_tower cInt p r j Fact.out hp7
  · apply gain_from_SP
    rw [Rat.cast_sub,map_plain,map_plain]
    simpa only [hR] using coefficient_gain p hp7 false (r-1) j
  · apply gain_from_SP
    rw [Rat.cast_sub,map_signed,map_signed]
    have h:= sp_neg p (coefficient_gain p hp7 true (r-1) j)
    rw [hR] at h
    convert h using 1
    ring
end
end Dty55
end
namespace Dty113
open Finset Dty58 Dty55 Dty32

theorem value_eq (i : ℕ) (hi : 0 < i) :
    Fval i = OMA.S_oeis_a362729.c (i-1):= by
  have hn : i-1+1=i:= by omega
  unfold Fval OMA.S_oeis_a362729.c Fterm
  rw [hn]
  apply sum_congr rfl
  intro k _
  rw [show i-1+k+1=i+k by omega]

theorem odd_value (i : ℕ) :
    (if i%2=1 then 2*(cInt i:ℚ)/(i:ℚ) else 0) =
    (if i%2=1 then 2*(OMA.S_oeis_a362729.c (i-1):ℚ)/(i:ℚ) else 0):= by
  by_cases hi : i%2=1
  · simp only [hi,if_true,cInt,Int.cast_natCast,value_eq i (by omega)]
  · simp [hi]

theorem exact_series (q : ℕ) :
    target cInt q =
    PowerSeries.mk (fun i : ℕ=> (q:ℚ)*
      (if i%2=1 then 2*(OMA.S_oeis_a362729.c (i-1):ℚ)/(i:ℚ) else 0) -
      if q∣i then (if (i/q)%2=1 then
        2*(OMA.S_oeis_a362729.c (i/q-1):ℚ)/((i/q:ℕ):ℚ) else 0) else 0):= by
  unfold target
  congr 1
  funext i
  rw [odd_value,odd_value]

end Dty113

theorem OMA.solution : OMA.R_oeis_a362729_R1_H3_R1.H3:= by
  intro p hp hp7 r j hr _hj
  letI : Fact p.Prime:= ⟨hp⟩
  have h:= Dty55.closed_odd_leaf p hp7 r j (by omega)
  rw [Dty113.exact_series,Dty113.exact_series] at h
  exact h
