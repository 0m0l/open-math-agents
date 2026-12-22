import OMAStatements.S_oeis_a176827
open OMA.S_oeis_a176827

/-!
Complete proof of both A176827 conjectures, with existence and uniqueness.
Credit: 7fff-zip with Codex (gpt-6-astra).

Work locally in the rationals whose denominators are prime to p. If p does
not divide q, pair the logarithm terms indexed by k and pk and apply a proved
formal Dwork integrality criterion. If p divides q, the weighted product
formula supplies powers of q that cancel the logarithm and q9
denominators. Its sharper form gives the congruence modulo q; the quadratic
term uses symmetry and the low degrees are calculated separately. A finite
prefix induction intersects all these local rings and proves both claims.
The source transformation raises coefficient agreement by one degree, which
also supplies existence and uniqueness independently of arithmetic claims.
-/

open scoped BigOperators PowerSeries
open PowerSeries Finset
noncomputable section
namespace OMA.P_oeis_a176827

def q0 (p : ℕ) [hp : Fact p.Prime] : Subring ℚ where
  carrier := {q | ¬ p ∣ q.den}
  zero_mem' := by simpa using hp.out.not_dvd_one
  one_mem' := by simpa using hp.out.not_dvd_one
  add_mem' := by
    intro a b ha hb hab
    exact hp.out.not_dvd_mul ha hb (hab.trans (Rat.add_den_dvd a b))
  mul_mem' := by
    intro a b ha hb hab
    exact hp.out.not_dvd_mul ha hb (hab.trans (Rat.mul_den_dvd a b))
  neg_mem' := by intro a ha; simpa using ha

lemma q1 (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : ¬p ∣ n) :
    (n:ℚ)⁻¹ ∈ q0 p := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  change ¬p ∣ ((n:ℚ)⁻¹).den
  simpa [hn0] using hn

lemma q2 (q : ℚ) (h : ∀ p : ℕ, ∀ hp : p.Prime, q ∈ @q0 p ⟨hp⟩) :
    ∃ z : ℤ, q=z := by
  have hd : q.den=1 := by
    by_contra hd
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd
    exact h p hp hpd
  exact ⟨q.num,(Rat.coe_int_num_of_den_eq_one hd).symm⟩

lemma q3 (p : ℕ) [hp : Fact p.Prime] {q n k : ℕ}
    (hq : p ∣ q) (hn : n ≠ 0) (hk : padicValNat p n ≤ k) :
    (q:ℚ)^k/(n:ℚ) ∈ q0 p := by
  obtain ⟨e,u,hu,hnu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have he : padicValNat p n=e := by
    rw [hnu,padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) hu0,
      padicValNat.prime_pow,padicValNat.eq_zero_of_not_dvd hu,add_zero]
  have hek : e ≤ k := by omega
  obtain ⟨r,hr⟩ := hq
  have eqn : (q:ℚ)^k/(n:ℚ) = (p:ℚ)^(k-e)*(r:ℚ)^k*(u:ℚ)⁻¹ := by
    rw [hr,hnu]
    push_cast
    rw [mul_pow,div_mul_eq_div_mul_one_div,div_eq_mul_inv]
    have hpow : (p:ℚ)^k = (p:ℚ)^(k-e)*(p:ℚ)^e := by
      rw [← pow_add,Nat.sub_add_cancel hek]
    rw [hpow]
    field_simp
  rw [eqn]
  exact (q0 p).mul_mem
    ((q0 p).mul_mem ((q0 p).pow_mem (natCast_mem _ _) _)
      ((q0 p).pow_mem (natCast_mem _ _) _)) (q1 p hu)

lemma q4 (p : ℕ) [hp : Fact p.Prime] {q r : ℕ} (hq : p ∣ q) :
    (q:ℚ)^(r*(r-1)/2)/(r.factorial:ℚ) ∈ q0 p := by
  rcases r with _ | _ | r
  · norm_num
  · norm_num
  · apply q3 p hq (Nat.factorial_ne_zero _)
    change padicValNat p (r+2).factorial ≤ (r+2)*(r+1)/2
    have h := padicValNat_factorial_lt_of_ne_zero p (by omega : r+2 ≠ 0)
    have he : 2*(r+1) ≤ (r+2)*(r+1) := Nat.mul_le_mul_right _ (by omega)
    omega

lemma q5 (p : ℕ) [hp : Fact p.Prime] {q r : ℕ} (hq : p ∣ q)
    (hr : 3 ≤ r) : (q:ℚ)^(r*(r-1)/2-1)/(r.factorial:ℚ) ∈ q0 p := by
  apply q3 p hq (Nat.factorial_ne_zero _)
  have h := padicValNat_factorial_lt_of_ne_zero p (by omega : r ≠ 0)
  have he : r ≤ r*(r-1)/2 := by
    have hprod : 2*r ≤ r*(r-1) := by
      calc 2*r = r*2 := by omega
           _ ≤ r*(r-1) := Nat.mul_le_mul_left r (by omega)
    omega
  omega

section Series
variable {R : Type*} [CommRing R]

lemma q6 {g : PowerSeries R} (hg : constantCoeff g=0) (f : PowerSeries R) :
    constantCoeff (f.subst g)=constantCoeff f := by
  have h := constantCoeff_subst (HasSubst.of_constantCoeff_zero' hg) f
  change constantCoeff (f.subst g) = ∑ᶠ k : ℕ, coeff k f * constantCoeff (g^k) at h
  rw [h,finsum_eq_single _ 0]
  · simp
  · intro k hk
    simp [hg,zero_pow hk]

lemma q7 {f : PowerSeries R} (hf : constantCoeff f=0) {k n : ℕ} (hn : n<k) :
    coeff n (f^k)=0 := by
  have hd : (X : PowerSeries R)^k ∣ f^k := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) k
  exact (X_pow_dvd_iff.mp hd) n hn

end Series

lemma q8 (H f g : PowerSeries ℚ) (h0 : constantCoeff f=constantCoeff g)
    (hf : d⁄dX ℚ f=H*f) (hg : d⁄dX ℚ g=H*g) : f=g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simpa only [coeff_zero_eq_constantCoeff_apply] using h0
    · have he : coeff n (d⁄dX ℚ f)=coeff n (d⁄dX ℚ g) := by
        rw [hf,hg,coeff_mul,coeff_mul]
        apply Finset.sum_congr rfl
        intro ab hab
        have hs := mem_antidiagonal.mp hab
        rw [ih ab.2 (by omega)]
      rw [coeff_derivative,coeff_derivative] at he
      exact mul_right_cancel₀ (by positivity : (n:ℚ)+1 ≠ 0) he

def q9 (f : PowerSeries ℚ) : PowerSeries ℚ := (exp ℚ).subst f

lemma q10 {f : PowerSeries ℚ} (hf : constantCoeff f=0) :
    constantCoeff (q9 f)=1 := by
  rw [q9,q6 hf,constantCoeff_exp]

lemma q11 {f : PowerSeries ℚ} (hf : constantCoeff f=0) :
    d⁄dX ℚ (q9 f)=(d⁄dX ℚ f)*q9 f := by
  rw [q9,derivative_subst (HasSubst.of_constantCoeff_zero' hf),derivative_exp,mul_comm]

lemma q12 {f g : PowerSeries ℚ} (hf : constantCoeff f=0) (hg : constantCoeff g=0) :
    q9 (f+g)=q9 f*q9 g := by
  apply q8 (d⁄dX ℚ (f+g))
  · rw [map_mul,q10 hf,q10 hg,
      q10 (by simp [hf,hg]),one_mul]
  · exact q11 (by simp [hf,hg])
  · rw [Derivation.leibniz,q11 hf,q11 hg,map_add]
    simp only [smul_eq_mul]
    ring

lemma q13 : q9 (0 : PowerSeries ℚ)=1 := by
  apply q8 0
  · simpa using q10 (by simp : constantCoeff (0 : PowerSeries ℚ)=0)
  · rw [q11 (by simp)]; simp
  · simp

lemma q14 {f : PowerSeries ℚ} (hf : constantCoeff f=0) (n : ℕ) :
    q9 (C (n:ℚ)*f)=(q9 f)^n := by
  induction n with
  | zero => simp [q13]
  | succ n ih =>
    have he : C ((n+1:ℕ):ℚ)*f=C (n:ℚ)*f+f := by simp only [Nat.cast_add,Nat.cast_one,map_add,map_one]; ring
    rw [he,q12 (by simp [hf]) hf,ih,pow_succ]

lemma q15 {f : PowerSeries ℚ} (hf : constantCoeff f=0) (n : ℕ) :
    coeff n (q9 f)=∑ k ∈ range (n+1), (k.factorial:ℚ)⁻¹*coeff n (f^k) := by
  rw [q9,coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [coeff_exp,smul_eq_mul,Algebra.algebraMap_self,one_div,RingHom.id_apply]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  by_contra hn
  have hz : coeff n (f^k)=0 := q7 hf (by simpa using hn)
  simp [hz] at hk

section Lifting
variable {R : Type*} [CommRing R]

lemma q16 {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) {x y : R}
    (hxy : (p:R)^a ∣ x-y) : (p:R)^(a+1) ∣ x^p-y^p := by
  obtain ⟨z,hz⟩ := hxy
  have hx : x=(p:R)^a*z+y := by linear_combination hz
  rw [hx]
  apply hp.dvd_add_pow_sub_pow_of_dvd
  · rw [mul_pow,← pow_mul]
    apply dvd_mul_of_dvd_left
    apply pow_dvd_pow
    have h := Nat.mul_le_mul_left a hp.two_le
    omega
  · rw [← mul_assoc,← pow_succ']
    exact dvd_mul_right _ _

lemma q17 {p : ℕ} (hp : p.Prime) {x y : R} (hxy : (p:R) ∣ x-y) (r : ℕ) :
    (p:R)^(r+1) ∣ x^(p^r)-y^(p^r) := by
  induction r with
  | zero => simpa using hxy
  | succ r ih =>
    have hh := q16 hp (by omega : 1 ≤ r+1) ih
    simpa only [pow_succ,pow_mul] using hh

lemma q18 (p : ℕ) [hp : Fact p.Prime] {x y : R}
    (hxy : (p:R) ∣ x-y) {n : ℕ} (hn : n ≠ 0) :
    (p:R)^(padicValNat p n+1) ∣ x^n-y^n := by
  obtain ⟨e,u,hu,hnu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have he : padicValNat p n=e := by
    rw [hnu,padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) hu0,
      padicValNat.prime_pow,padicValNat.eq_zero_of_not_dvd hu,add_zero]
  rw [he,hnu,pow_mul,pow_mul]
  exact (q17 hp.out hxy e).trans (sub_dvd_pow_sub_pow _ _ u)

end Lifting

lemma q19 (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : ¬p ∣ n) :
    IsUnit (n : q0 p) := by
  have hn0 : (n:ℚ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by rintro rfl; exact hn (dvd_zero p))
  apply isUnit_iff_dvd_one.mpr
  refine ⟨⟨(n:ℚ)⁻¹,q1 p hn⟩,?_⟩
  apply Subtype.ext
  change (1:ℚ)=(n:ℚ)*(n:ℚ)⁻¹
  field_simp

lemma q20 (p : ℕ) [hp : Fact p.Prime] : (p : q0 p) ∈ nonunits (q0 p) := by
  intro h
  obtain ⟨v,hv⟩ := h.exists_right_inv
  have he := congrArg (fun x : q0 p => (x:ℚ)) hv
  change (p:ℚ)*(v:ℚ)=1 at he
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hv' : (v:ℚ)=(p:ℚ)⁻¹ := by
    apply mul_left_cancel₀ hp0
    rw [he,mul_inv_cancel₀ hp0]
  have hh := v.property
  change ¬p ∣ (v:ℚ).den at hh
  rw [hv',Rat.inv_natCast_den,if_neg hp.out.ne_zero] at hh
  exact hh (dvd_refl p)

abbrev q21 (p : ℕ) [Fact p.Prime] :=
  (q0 p) ⧸ (Ideal.span {(p : q0 p)} : Ideal (q0 p))

instance q22 (p : ℕ) [Fact p.Prime] : CharP (q21 p) p :=
  CharP.quotient (q0 p) p (q20 p)

lemma q23 (p : ℕ) [Fact p.Prime] (x : q21 p) : x^p=x := by
  let π : q0 p →+* q21 p := Ideal.Quotient.mk _
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hy : ((y:ℚ).den : q0 p)*y=((y:ℚ).num : q0 p) := by
    apply Subtype.ext
    change (((y:ℚ).den:ℚ)*(y:ℚ))=((y:ℚ).num:ℚ)
    have ht := Rat.num_div_den (y:ℚ)
    have hd : (((y:ℚ).den:ℚ)) ≠ 0 := by exact_mod_cast (y:ℚ).den_ne_zero
    have hh := (div_eq_iff hd).mp ht
    linear_combination -hh
  have hmap := congrArg π hy
  simp only [map_mul,map_natCast,map_intCast] at hmap
  have hh := congrArg (fun a : q21 p => a^p) hmap
  have hd : (((y:ℚ).den : q21 p))^p=((y:ℚ).den : q21 p) := by
    simpa only [frobenius_def] using map_natCast (frobenius (q21 p) p) (y:ℚ).den
  have hn : (((y:ℚ).num : q21 p))^p=((y:ℚ).num : q21 p) := by
    simpa only [frobenius_def] using map_intCast (frobenius (q21 p) p) (y:ℚ).num
  rw [mul_pow,hd,hn,← hmap] at hh
  have hu : IsUnit (((y:ℚ).den : q21 p)) := by
    simpa only [map_natCast] using (q19 p y.property).map π
  obtain ⟨v,hv⟩ := hu.exists_left_inv
  have hcancel := congrArg (fun z => v*z) hh
  simpa only [← mul_assoc,hv,one_mul] using hcancel

def q24 (S : Subring ℚ) (f : PowerSeries ℚ) : Prop :=
  ∀ n, coeff n f ∈ S

lemma q25 (S : Subring ℚ) : q24 S 1 := by
  intro n
  rw [coeff_one]
  split_ifs <;> simp

lemma q26 (S : Subring ℚ) : q24 S X := by
  intro n
  rw [coeff_X]
  split_ifs <;> simp

lemma q27 (S : Subring ℚ) {c : ℚ} (hc : c ∈ S) : q24 S (C c) := by
  intro n
  rw [coeff_C]
  split_ifs <;> simp [hc]

lemma q28 {S : Subring ℚ} {f g : PowerSeries ℚ}
    (hf : q24 S f) (hg : q24 S g) : q24 S (f+g) := by
  intro n
  rw [map_add]
  exact S.add_mem (hf n) (hg n)

lemma q29 {S : Subring ℚ} {f g : PowerSeries ℚ}
    (hf : q24 S f) (hg : q24 S g) : q24 S (f*g) := by
  intro n
  rw [coeff_mul]
  exact S.sum_mem fun ij _ => S.mul_mem (hf ij.1) (hg ij.2)

lemma q30 {S : Subring ℚ} {f : PowerSeries ℚ}
    (hf : q24 S f) (k : ℕ) : q24 S (f^k) := by
  induction k with
  | zero => simpa using q25 S
  | succ k ih => simpa [pow_succ] using q29 ih hf

lemma q31 {S : Subring ℚ} {f g : PowerSeries ℚ}
    (hf : q24 S f) (hg : q24 S g) (h0 : constantCoeff g = 0) :
    q24 S (f.subst g) := by
  intro n
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' h0)]
  exact finsum_induction (· ∈ S) S.zero_mem (fun _ _ => S.add_mem)
    (fun k => S.mul_mem (hf k) (q30 hg k n))

def q32 (S : Subring ℚ) (f : PowerSeries ℚ) (hf : q24 S f) : PowerSeries S :=
  mk fun n => ⟨coeff n f, hf n⟩

lemma q33 (S : Subring ℚ) (f : PowerSeries ℚ) (hf : q24 S f) :
    map S.subtype (q32 S f hf) = f := by
  ext n
  simp [coeff_map, q32]

lemma q34 {S : Subring ℚ} {f g : PowerSeries ℚ}
    (hf : q24 S f) (hg : q24 S g) : q24 S (f-g) := by
  intro n
  rw [map_sub]
  exact S.sub_mem (hf n) (hg n)

lemma q35 (p : ℕ) [hp : Fact p.Prime] (f : PowerSeries (q21 p)) :
    f^p=expand p hp.out.ne_zero f := by
  have hh := MvPowerSeries.map_frobenius_expand (R := q21 p) p hp.out.ne_zero (f := f)
  change map (frobenius (q21 p) p) (expand p hp.out.ne_zero f)=f^p at hh
  rw [← hh]
  ext n
  simp only [coeff_map,frobenius_def,q23]

lemma q36 (p : ℕ) [hp : Fact p.Prime] (x : q0 p)
    (hx : Ideal.Quotient.mk (Ideal.span {(p : q0 p)}) x = 0) :
    (x:ℚ)/(p:ℚ) ∈ q0 p := by
  have hh := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  obtain ⟨r,hr⟩ := hh
  have hrat := congrArg (fun z : q0 p => (z:ℚ)) hr
  change (x:ℚ)=(p:ℚ)*(r:ℚ) at hrat
  rw [hrat,mul_div_cancel_left₀ _ (by exact_mod_cast hp.out.ne_zero : (p:ℚ) ≠ 0)]
  exact r.property

lemma q37 (p : ℕ) [hp : Fact p.Prime] {f : PowerSeries ℚ}
    (hf : q24 (q0 p) f) (n : ℕ) :
    (coeff n (f^p)-coeff n (expand p hp.out.ne_zero f))/(p:ℚ) ∈ q0 p := by
  let L := q32 (q0 p) f hf
  let π : q0 p →+* q21 p := Ideal.Quotient.mk _
  let d : q0 p := coeff n (L^p)-coeff n (expand p hp.out.ne_zero L)
  have hd : π d=0 := by
    change π (coeff n (L^p)-coeff n (expand p hp.out.ne_zero L))=0
    rw [map_sub,← coeff_map,← coeff_map,map_pow,map_expand,
      q35,sub_self]
  have hh := q36 p d hd
  have he : (d:ℚ)=coeff n (f^p)-coeff n (expand p hp.out.ne_zero f) := by
    change (q0 p).subtype d = _
    dsimp only [d]
    rw [map_sub,← coeff_map,← coeff_map,map_pow,map_expand]
    simp only [L,q33]
  rwa [he] at hh

lemma q38 (p : ℕ) [hp : Fact p.Prime] {f : PowerSeries ℚ}
    (hf : q24 (q0 p) f) (h0 : constantCoeff f=0) {n : ℕ} (hn : 0<n) :
    coeff n (q9 (C (p:ℚ)*f))/(p:ℚ) ∈ q0 p := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [q15 (by simp [h0]),Finset.sum_div]
  apply (q0 p).sum_mem
  intro k hk
  rcases k with _ | k
  · simp [coeff_one,ne_of_gt hn]
  · have he : ((k+1).factorial:ℚ)⁻¹*coeff n ((C (p:ℚ)*f)^(k+1))/(p:ℚ) =
        (p:ℚ)^k/((k+1).factorial:ℚ)*coeff n (f^(k+1)) := by
      rw [mul_pow,← map_pow,coeff_C_mul,pow_succ]
      field_simp
    rw [he]
    apply (q0 p).mul_mem _ (q30 hf _ n)
    apply q3 p (dvd_refl p) (Nat.factorial_ne_zero _)
    have hh := padicValNat_factorial_lt_of_ne_zero p (by omega : k+1 ≠ 0)
    omega

lemma q39 (p : ℕ) [hp : Fact p.Prime] {f : PowerSeries ℚ}
    (hf : q24 (q0 p) f) (h0 : constantCoeff f=0) :
    ∃ W : PowerSeries ℚ, q24 (q0 p) W ∧ constantCoeff W=0 ∧
      q9 (C (p:ℚ)*f)=1+C (p:ℚ)*W := by
  let W := C (p:ℚ)⁻¹*(q9 (C (p:ℚ)*f)-1)
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hW0 : constantCoeff W=0 := by
    dsimp only [W]
    rw [map_mul,map_sub,q10 (by simp [h0]),map_one,sub_self,mul_zero]
  refine ⟨W,?_,hW0,?_⟩
  · intro n
    rcases n with _ | n
    · simpa only [coeff_zero_eq_constantCoeff_apply,hW0] using (q0 p).zero_mem
    · change coeff (n+1) (C (p:ℚ)⁻¹*(_-1)) ∈ q0 p
      rw [coeff_C_mul,map_sub,coeff_one,if_neg (by omega),sub_zero]
      simpa only [div_eq_mul_inv,mul_comm] using q38 p hf h0 (by omega : 0<n+1)
  · dsimp [W]
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hp0,map_one,one_mul]
    ring

lemma q40 {R : Type*} [CommRing R] {D H : PowerSeries R} {n : ℕ}
    (hD : ∀ i<n,coeff i D=0) : coeff n (D*H)=coeff n D*constantCoeff H := by
  rw [coeff_mul,← coeff_zero_eq_constantCoeff_apply]
  apply Finset.sum_eq_single (n,0)
  · intro ab hab hne
    have hs := mem_antidiagonal.mp hab
    have hi : ab.1<n := by
      by_contra hi
      have he : ab=(n,0) := by ext <;> omega
      exact hne he
    rw [hD _ hi,zero_mul]
  · simp

lemma q41 {R : Type*} [CommRing R] {F G : PowerSeries R} {n : ℕ}
    (hF : constantCoeff F=1) (hG : constantCoeff G=1)
    (ha : ∀ i<n, coeff i F=coeff i G) (k : ℕ) :
    coeff n (F^k)-coeff n (G^k)=(k:R)*(coeff n F-coeff n G) := by
  have h := congrArg (coeff n) ((Commute.all F G).mul_geom_sum₂ k)
  rw [q40 (by intro i hi; simp [ha i hi]),map_sub] at h
  have hc : constantCoeff (∑ i ∈ range k, F^i*G^(k-1-i))=(k:R) := by
    simp [hF,hG]
  rw [hc,map_sub] at h
  linear_combination -h

lemma q42 (p : ℕ) [hp : Fact p.Prime] {F W : PowerSeries ℚ}
    (h0 : constantCoeff F=1) (hW : q24 (q0 p) W) (hW0 : constantCoeff W=0)
    (he : F^p=expand p hp.out.ne_zero F*(1+C (p:ℚ)*W)) :
    q24 (q0 p) F := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simpa only [coeff_zero_eq_constantCoeff_apply,h0] using (q0 p).one_mem
    · let m := n+1
      let K : PowerSeries ℚ := mk fun i => if i < m then coeff i F else 0
      have hK : q24 (q0 p) K := by
        intro i
        simp only [K,coeff_mk]
        split_ifs with hi
        · exact ih i hi
        · exact (q0 p).zero_mem
      have ha : ∀ i < m,coeff i F=coeff i K := by intro i hi; simp [K,hi]
      have hK0 : constantCoeff K=1 := by
        rw [← coeff_zero_eq_constantCoeff_apply]
        simp [K,m,coeff_zero_eq_constantCoeff_apply,h0]
      have hKm : coeff m K=0 := by simp [K]
      have ht := q41 h0 hK0 ha p
      rw [hKm,sub_zero] at ht
      have hx : coeff m (expand p hp.out.ne_zero F)=
          coeff m (expand p hp.out.ne_zero K) := by
        rw [coeff_expand,coeff_expand]
        split_ifs
        · exact ha _ (Nat.div_lt_self (by dsimp [m]; omega) hp.out.one_lt)
        · rfl
      have hprod : coeff m (expand p hp.out.ne_zero F*W) ∈ q0 p := by
        rw [coeff_mul]
        apply (q0 p).sum_mem
        intro ab hab
        have hs := mem_antidiagonal.mp hab
        by_cases hb : ab.2=0
        · simp [hb,coeff_zero_eq_constantCoeff_apply,hW0]
        · apply (q0 p).mul_mem _ (hW _)
          rw [coeff_expand]
          split_ifs
          · exact ih _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by dsimp [m] at hs; omega))
          · exact (q0 p).zero_mem
      have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      have hcoef := congrArg (coeff m) he
      have hring : expand p hp.out.ne_zero F*(1+C (p:ℚ)*W)=
          expand p hp.out.ne_zero F+C (p:ℚ)*(expand p hp.out.ne_zero F*W) := by ring
      rw [hring,map_add,coeff_C_mul,hx] at hcoef
      have hformula : coeff m F=coeff m (expand p hp.out.ne_zero F*W)-
          (coeff m (K^p)-coeff m (expand p hp.out.ne_zero K))/(p:ℚ) := by
        field_simp
        linear_combination hcoef-ht
      rw [show n+1=m from rfl,hformula]
      exact (q0 p).sub_mem hprod (q37 p hK m)

lemma q43 (p : ℕ) (hp : p ≠ 0) {f : PowerSeries ℚ} (hf : constantCoeff f=0) :
    q9 (expand p hp f)=expand p hp (q9 f) := by
  exact (expand_subst p hp (HasSubst.of_constantCoeff_zero' hf) (exp ℚ)).symm

lemma q44 (p : ℕ) [hp : Fact p.Prime] {S : PowerSeries ℚ}
    (hS0 : constantCoeff S=0)
    (hD : q24 (q0 p)
      (C (p:ℚ)⁻¹*(C (p:ℚ)*S-expand p hp.out.ne_zero S))) :
    q24 (q0 p) (q9 S) := by
  let D := C (p:ℚ)⁻¹*(C (p:ℚ)*S-expand p hp.out.ne_zero S)
  have hD0 : constantCoeff D=0 := by simp [D,hS0]
  obtain ⟨W,hW,hW0,hEW⟩ := q39 p hD hD0
  apply q42 p (q10 hS0) hW hW0
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hsplit : C (p:ℚ)*S=expand p hp.out.ne_zero S+C (p:ℚ)*D := by
    dsimp [D]
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hp0,map_one,one_mul]
    ring
  rw [← q14 hS0 p,hsplit,
    q12 (by simp [hS0]) (by simp [hD0]),q43 p hp.out.ne_zero hS0,hEW]

def q45 (L : ℕ → PowerSeries ℚ) : PowerSeries ℚ :=
  mk fun n => ∑ᶠ k : ℕ, coeff n (L k)

lemma q46 (L : ℕ → PowerSeries ℚ)
    (hL : ∀ k n, n<k → coeff n (L k)=0) {n M : ℕ} (hM : n<M) :
    coeff n (q45 L)=∑ k ∈ range M, coeff n (L k) := by
  rw [q45,coeff_mk]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  by_contra h
  have hn : n<k := by simp only [Finset.mem_coe,mem_range] at h; omega
  exact hk (hL k n hn)

lemma q47 (p : ℕ) (hp : p ≠ 0) (L : ℕ → PowerSeries ℚ)
    (hL : ∀ k n, n<k → coeff n (L k)=0) (n : ℕ) :
    coeff n (expand p hp (q45 L))=
      ∑ k ∈ range (n+1),coeff n (expand p hp (L k)) := by
  rw [coeff_expand]
  split_ifs with hd
  · rw [q46 L hL (Nat.lt_succ_of_le (Nat.div_le_self n p))]
    apply Finset.sum_congr rfl
    intro k hk
    rw [coeff_expand,if_pos hd]
  · simp only [coeff_expand,if_neg hd,Finset.sum_const_zero]

lemma q48 (f : ℕ → ℚ) (p N : ℕ) :
    ∑ k ∈ range (N*p),f k=∑ i ∈ range N,∑ r ∈ range p,f (i*p+r) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

lemma q49 (p : ℕ) [hp : Fact p.Prime] (L : ℕ → PowerSeries ℚ)
    (hL : ∀ k n, n<k → coeff n (L k)=0)
    (hunit : ∀ k, ¬p ∣ k → q24 (q0 p) (L k))
    (hpair : ∀ k, q24 (q0 p)
      (C (p:ℚ)⁻¹*(C (p:ℚ)*L (p*k)-expand p hp.out.ne_zero (L k)))) :
    q24 (q0 p)
      (C (p:ℚ)⁻¹*(C (p:ℚ)*q45 L-expand p hp.out.ne_zero (q45 L))) := by
  intro n
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hbound : n<(n+1)*p := by
    have hh := Nat.mul_le_mul_left (n+1) hp.out.one_lt.le
    omega
  rw [coeff_C_mul,map_sub,coeff_C_mul,q46 L hL hbound,
    q47 p hp.out.ne_zero L hL n,q48,
    Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (q0 p).sum_mem
  intro i hi
  have he : (p:ℚ)⁻¹*((p:ℚ)*(∑ r ∈ range p,coeff n (L (i*p+r)))-
      coeff n (expand p hp.out.ne_zero (L i))) =
      coeff n (C (p:ℚ)⁻¹*(C (p:ℚ)*L (p*i)-expand p hp.out.ne_zero (L i)))+
      ∑ r ∈ range (p-1),coeff n (L (i*p+(r+1))) := by
    have hs : (∑ r ∈ range p,coeff n (L (i*p+r))) =
        (∑ r ∈ range (p-1),coeff n (L (i*p+(r+1))))+coeff n (L (i*p)) := by
      simpa only [Nat.sub_add_cancel hp.out.one_lt.le,Nat.add_zero] using
        sum_range_succ' (fun r => coeff n (L (i*p+r))) (p-1)
    rw [hs,coeff_C_mul,map_sub,coeff_C_mul]
    simp only [Nat.mul_comm p i]
    field_simp
    ring
  rw [he]
  apply (q0 p).add_mem (hpair i n)
  apply (q0 p).sum_mem
  intro r hr
  apply hunit
  have hr' := mem_range.mp hr
  intro hd
  have hrlt : r+1<p := by omega
  have hm := Nat.mod_eq_zero_of_dvd hd
  simp [Nat.add_mod,Nat.mod_eq_of_lt hrlt] at hm

lemma q50 (p : ℕ) [Fact p.Prime] (f : PowerSeries (q0 p))
    (hf : map (Ideal.Quotient.mk (Ideal.span {(p : q0 p)})) f=0) :
    C (p : q0 p) ∣ f := by
  have hh : ∀ n,∃ w : q0 p,coeff n f=(p : q0 p)*w := by
    intro n
    have he := congrArg (coeff n) hf
    rw [coeff_map,map_zero] at he
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  choose w hw using hh
  refine ⟨mk w,?_⟩
  ext n
  rw [coeff_C_mul,coeff_mk]
  exact congrArg Subtype.val (hw n)

lemma q51 (p : ℕ) [hp : Fact p.Prime] (u : q0 p)
    (A : PowerSeries (q0 p)) (k : ℕ) :
    (p : PowerSeries (q0 p)) ∣
      (rescale (u^(p*k)) A)^p-expand p hp.out.ne_zero (rescale (u^k) A) := by
  let π : q0 p →+* q21 p := Ideal.Quotient.mk _
  have hu : π (u^(p*k))=π (u^k) := by
    rw [map_pow,pow_mul,q23,map_pow]
  apply q50
  change map π (_-_) = 0
  rw [map_sub,map_pow,← rescale_map,map_expand,← rescale_map,
    hu,q35,sub_self]

lemma q52 (p : ℕ) [hp : Fact p.Prime]
    {x y : PowerSeries (q0 p)} (hxy : (p : PowerSeries (q0 p)) ∣ x-y)
    {k : ℕ} (hk : k ≠ 0) :
    q24 (q0 p) (C (((p:ℚ)*(k:ℚ))⁻¹)*
      map (q0 p).subtype (x^k-y^k)) := by
  obtain ⟨V,hV⟩ := q18 p hxy hk
  rw [hV,map_mul,map_pow,map_natCast]
  have he : (p : PowerSeries ℚ)^(padicValNat p k+1) = C ((p:ℚ)^(padicValNat p k+1)) := by simp
  rw [he,← mul_assoc,← map_mul]
  apply q29
  · apply q27
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hk0 : (k:ℚ) ≠ 0 := by exact_mod_cast hk
    have hrat : ((p:ℚ)*(k:ℚ))⁻¹*(p:ℚ)^(padicValNat p k+1)=
        (p:ℚ)^(padicValNat p k)/(k:ℚ) := by rw [pow_succ]; field_simp
    rw [hrat]
    exact q3 p (dvd_refl p) hk le_rfl
  · intro n
    rw [coeff_map]
    exact Subtype.coe_prop _

def q53 (V : ℕ → PowerSeries ℚ) (k : ℕ) : PowerSeries ℚ :=
  C (k:ℚ)⁻¹*X^k*(V k)^k

lemma q54 (V : ℕ → PowerSeries ℚ) : q53 V 0=0 := by simp [q53]

lemma q55 (V : ℕ → PowerSeries ℚ) (k n : ℕ) (hn : n<k) : coeff n (q53 V k)=0 := by
  rw [q53,mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_neg (by omega),mul_zero]

lemma q56 (p k : ℕ) (hp : p ≠ 0) (f g : PowerSeries ℚ) :
    C (p:ℚ)⁻¹*(C (p:ℚ)*(C ((p*k:ℕ):ℚ)⁻¹*f)-C (k:ℚ)⁻¹*g)=
      C ((p*k:ℕ):ℚ)⁻¹*(f-g) := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp
  have hc : C (p:ℚ)⁻¹*C (k:ℚ)⁻¹ = (C ((p*k:ℕ):ℚ)⁻¹ : PowerSeries ℚ) := by
    rw [← map_mul,Nat.cast_mul,mul_inv]
  calc
    _ = (C (p:ℚ)⁻¹*C (p:ℚ))*C ((p*k:ℕ):ℚ)⁻¹*f-(C (p:ℚ)⁻¹*C (k:ℚ)⁻¹)*g := by ring
    _ = _ := by rw [← map_mul,inv_mul_cancel₀ hp0,map_one,one_mul,hc]; ring

lemma q57 (p : ℕ) [Fact p.Prime] (V : ℕ → PowerSeries (q0 p))
    {k : ℕ} (hk : ¬p ∣ k) :
    q24 (q0 p) (q53 (fun j => map (q0 p).subtype (V j)) k) := by
  apply q29
  · exact q29 (q27 _ (q1 p hk))
      (q30 (q26 _) _)
  · apply q30
    intro n
    rw [coeff_map]
    exact Subtype.coe_prop _

lemma q58 (p : ℕ) [hp : Fact p.Prime] (V : ℕ → PowerSeries (q0 p))
    (hV : ∀ k, (p : PowerSeries (q0 p)) ∣ (V (p*k))^p-expand p hp.out.ne_zero (V k))
    (k : ℕ) :
    q24 (q0 p)
      (C (p:ℚ)⁻¹*(C (p:ℚ)*q53 (fun j => map (q0 p).subtype (V j)) (p*k)-
        expand p hp.out.ne_zero (q53 (fun j => map (q0 p).subtype (V j)) k))) := by
  by_cases hk : k=0
  · subst k
    intro n
    simp [q54]
  · have hnorm := q52 p (hV k) hk
    have hxp := q30 (q26 (q0 p)) (p*k)
    have hout := q29 hxp hnorm
    have he :
        C (p:ℚ)⁻¹*(C (p:ℚ)*q53 (fun j => map (q0 p).subtype (V j)) (p*k)-
          expand p hp.out.ne_zero (q53 (fun j => map (q0 p).subtype (V j)) k)) =
        X^(p*k)*(C (((p:ℚ)*(k:ℚ))⁻¹)*map (q0 p).subtype
          (((V (p*k))^p)^k-(expand p hp.out.ne_zero (V k))^k)) := by
      simp only [q53,map_mul,map_pow,expand_C,expand_X,
        map_sub,map_expand]
      rw [← pow_mul]
      simp only [mul_assoc]
      rw [q56 p k hp.out.ne_zero]
      push_cast
      ring
    rw [he]
    exact hout

lemma q59 (p : ℕ) [hp : Fact p.Prime] (u : q0 p)
    (A : PowerSeries (q0 p)) :
    q24 (q0 p) (q9 (q45
      (q53 (fun k => map (q0 p).subtype (rescale (u^k) A))))) := by
  let V := fun k => rescale (u^k) A
  let L := q53 (fun k => map (q0 p).subtype (V k))
  apply q44 p
  · rw [← coeff_zero_eq_constantCoeff_apply,q46 L (q55 _) (by omega : 0<1)]
    simp [L,q54]
  · exact q49 p L (q55 _)
      (fun k hk => q57 p V hk)
      (q58 p V (fun k => q51 p u A k))

def q60 (q : ℕ) (A : PowerSeries ℚ) : PowerSeries ℚ :=
  q9 (q45 (q53 (fun k => rescale (((q:ℚ)⁻¹)^k) A)))

lemma q61 (p : ℕ) [hp : Fact p.Prime] {q : ℕ} (hq : ¬p ∣ q)
    {A : PowerSeries ℚ} (hA : q24 (q0 p) A) :
    q24 (q0 p) (q60 q A) := by
  let u : q0 p := ⟨(q:ℚ)⁻¹,q1 p hq⟩
  have h := q59 p u (q32 (q0 p) A hA)
  have he : (fun k => map (q0 p).subtype
      (rescale (u^k) (q32 (q0 p) A hA))) =
      (fun k => rescale (((q:ℚ)⁻¹)^k) A) := by
    funext k
    rw [← rescale_map,q33,map_pow]
    rfl
  rw [he] at h
  exact h

def q62 (q : ℕ) (S : Subring ℚ) (f : PowerSeries ℚ) : Prop :=
  ∀ n,scaledCoeff q n f ∈ S

lemma q63 (n : ℕ) : (n+1).choose 2=n+n.choose 2 := by
  simpa using Nat.choose_succ_succ n 1

lemma q64 (i j : ℕ) : (i+j).choose 2=i.choose 2+j.choose 2+i*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,q63,q63,ih,Nat.mul_succ]
    omega

lemma q65 (q n : ℕ) (f g : PowerSeries ℚ) :
    scaledCoeff q n (f+g)=scaledCoeff q n f+scaledCoeff q n g := by
  simp only [scaledCoeff,map_add,mul_add]

lemma q66 (q n : ℕ) (f g : PowerSeries ℚ) :
    scaledCoeff q n (f*g)=∑ ab ∈ antidiagonal n,
      (q:ℚ)^(ab.1*ab.2)*scaledCoeff q ab.1 f*scaledCoeff q ab.2 g := by
  rw [scaledCoeff,coeff_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ab hab
  have hs := mem_antidiagonal.mp hab
  rw [← hs,q64,pow_add,pow_add]
  dsimp only [scaledCoeff]
  ring

lemma q67 (q : ℕ) (S : Subring ℚ) : q62 q S 1 := by
  intro n
  rcases n with _ | n <;> simp [scaledCoeff,coeff_one]

lemma q68 {q : ℕ} {S : Subring ℚ} {f g : PowerSeries ℚ}
    (hf : q62 q S f) (hg : q62 q S g) : q62 q S (f*g) := by
  intro n
  rw [q66]
  exact S.sum_mem fun ab _ => S.mul_mem (S.mul_mem (S.pow_mem (natCast_mem _ _) _) (hf _)) (hg _)

lemma q69 {q : ℕ} {S : Subring ℚ} {f : PowerSeries ℚ} (hf : q62 q S f) (k : ℕ) :
    q62 q S (f^k) := by
  induction k with
  | zero => simpa using q67 q S
  | succ k ih => simpa [pow_succ] using q68 ih hf

lemma q70 (p : ℕ) [hp : Fact p.Prime] {q : ℕ} (hq : ¬p ∣ q)
    {f : PowerSeries ℚ} (hf : q62 q (q0 p) f) : q24 (q0 p) f := by
  have hq0 : (q:ℚ) ≠ 0 := by
    exact_mod_cast (show q ≠ 0 by rintro rfl; exact hq (dvd_zero p))
  intro n
  have h := (q0 p).mul_mem ((q0 p).pow_mem (q1 p hq) (n.choose 2)) (hf n)
  simpa [scaledCoeff,← mul_assoc,← mul_pow,hq0] using h

lemma q71 {q : ℕ} {S : Subring ℚ} {f : PowerSeries ℚ}
    (hf : q62 q S f) (h0 : constantCoeff f=0) (r : ℕ) :
    ∀ n, ∃ b : ℚ, b ∈ S ∧ scaledCoeff q n (f^r)=(q:ℚ)^(r.choose 2)*b := by
  induction r with
  | zero =>
    intro n
    refine ⟨scaledCoeff q n 1,q67 q S n,?_⟩
    simp
  | succ r ih =>
    choose b hb he using ih
    intro n
    let c := ∑ ab ∈ antidiagonal n, if r ≤ ab.1 ∧ 1 ≤ ab.2 then
      (q:ℚ)^(ab.1*ab.2-r)*b ab.1*scaledCoeff q ab.2 f else 0
    refine ⟨c,?_,?_⟩
    · apply S.sum_mem
      intro ab hab
      split_ifs
      · exact S.mul_mem (S.mul_mem (S.pow_mem (natCast_mem _ _) _) (hb _)) (hf _)
      · exact S.zero_mem
    · rw [pow_succ,q66]
      dsimp only [c]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ab hab
      by_cases hc : r ≤ ab.1 ∧ 1 ≤ ab.2
      · rw [if_pos hc,he]
        have hr : r ≤ ab.1*ab.2 := by nlinarith [hc.1,hc.2]
        have hpow : (q:ℚ)^(ab.1*ab.2)*(q:ℚ)^(r.choose 2)=
            (q:ℚ)^((r+1).choose 2)*(q:ℚ)^(ab.1*ab.2-r) := by
          rw [← pow_add,← pow_add]
          congr 1
          rw [q63]
          omega
        calc
          _ = ((q:ℚ)^(ab.1*ab.2)*(q:ℚ)^(r.choose 2))*b ab.1*scaledCoeff q ab.2 f := by ring
          _ = _ := by rw [hpow]; ring
      · rw [if_neg hc,mul_zero]
        by_cases ha : ab.1<r
        · simp [scaledCoeff,q7 h0 ha]
        · have hz : ab.2=0 := by omega
          simp [hz,scaledCoeff,coeff_zero_eq_constantCoeff_apply,h0]

lemma q72 (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : p ∣ q)
    {f : PowerSeries ℚ} (hf : q62 q (q0 p) f) (h0 : constantCoeff f=0) :
    q62 q (q0 p) (q9 f) := by
  intro n
  rw [scaledCoeff,q15 h0,Finset.mul_sum]
  apply (q0 p).sum_mem
  intro r hr
  obtain ⟨b,hb,he⟩ := q71 hf h0 r n
  have he' : (q:ℚ)^(n.choose 2)*((r.factorial:ℚ)⁻¹*coeff n (f^r))=
      ((q:ℚ)^(r.choose 2)/(r.factorial:ℚ))*b := by
    dsimp only [scaledCoeff] at he
    linear_combination (r.factorial:ℚ)⁻¹*he
  rw [he']
  apply (q0 p).mul_mem _ hb
  simpa only [Nat.choose_two_right] using q4 p hq (r := r)

lemma q73 {q : ℕ} {S : Subring ℚ} {f : PowerSeries ℚ}
    (hf : q62 q S f) (h0 : constantCoeff f=0) {n : ℕ} (hn : 3 ≤ n) :
    ∃ b : ℚ, b ∈ S ∧ scaledCoeff q n (f^2)=(q:ℚ)^2*b := by
  let b := ∑ ab ∈ antidiagonal n, if 1 ≤ ab.1 ∧ 1 ≤ ab.2 then
    (q:ℚ)^(ab.1*ab.2-2)*scaledCoeff q ab.1 f*scaledCoeff q ab.2 f else 0
  refine ⟨b,?_,?_⟩
  · apply S.sum_mem
    intro ab hab
    split_ifs
    · exact S.mul_mem (S.mul_mem (S.pow_mem (natCast_mem _ _) _) (hf _)) (hf _)
    · exact S.zero_mem
  · rw [pow_two,q66]
    dsimp only [b]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ab hab
    have hs := mem_antidiagonal.mp hab
    by_cases hc : 1 ≤ ab.1 ∧ 1 ≤ ab.2
    · rw [if_pos hc]
      have ht : 2 ≤ ab.1*ab.2 := by
        have hh : 2 ≤ ab.1 ∨ 2 ≤ ab.2 := by omega
        rcases hh with h | h <;> nlinarith [hc.1,hc.2]
      have hpow : (q:ℚ)^(ab.1*ab.2)=(q:ℚ)^2*(q:ℚ)^(ab.1*ab.2-2) := by
        rw [← pow_add,Nat.add_sub_of_le ht]
      rw [hpow]
      ring
    · rw [if_neg hc,mul_zero]
      have hz : ab.1=0 ∨ ab.2=0 := by omega
      rcases hz with hz | hz <;> simp [hz,scaledCoeff,coeff_zero_eq_constantCoeff_apply,h0]

lemma q74 {q : ℕ} {f : PowerSeries ℚ} (h0 : constantCoeff f=0) (n : ℕ) :
    scaledCoeff q n (q9 f)=
      ∑ r ∈ range (n+1),(r.factorial:ℚ)⁻¹*scaledCoeff q n (f^r) := by
  rw [scaledCoeff,q15 h0,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  dsimp only [scaledCoeff]
  ring

lemma q75 (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : p ∣ q) (hqpos : 0<q)
    {f : PowerSeries ℚ} (hf : q62 q (q0 p) f) (h0 : constantCoeff f=0)
    {n : ℕ} (hn : 3 ≤ n) :
    (scaledCoeff q n (q9 f)-scaledCoeff q n f)/(q:ℚ) ∈ q0 p := by
  classical
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hqpos
  have h1 : 1 ∈ range (n+1) := by simp; omega
  rw [q74 h0,
    ← sum_erase_add (range (n+1)) (fun r => (r.factorial:ℚ)⁻¹*scaledCoeff q n (f^r)) h1]
  simp only [Nat.factorial_one,Nat.cast_one,inv_one,pow_one,one_mul,add_sub_cancel_right]
  rw [Finset.sum_div]
  apply (q0 p).sum_mem
  intro r hr
  have hr1 := (mem_erase.mp hr).1
  by_cases hr0 : r=0
  · subst r
    simp [scaledCoeff,coeff_one,show n ≠ 0 by omega]
  by_cases hr2 : r=2
  · subst r
    obtain ⟨b,hb,he⟩ := q73 hf h0 hn
    rw [he]
    have he' : ((2).factorial:ℚ)⁻¹*((q:ℚ)^2*b)/(q:ℚ)=((q:ℚ)/2)*b := by
      norm_num
      field_simp
    rw [he']
    apply (q0 p).mul_mem _ hb
    simpa using q4 p hq (r := 2)
  · have hr3 : 3 ≤ r := by omega
    obtain ⟨b,hb,he⟩ := q71 hf h0 r n
    rw [he]
    have hchoose : 1 ≤ r.choose 2 := Nat.succ_le_of_lt (Nat.choose_pos (by omega))
    have hpow : (q:ℚ)^(r.choose 2)=(q:ℚ)^(r.choose 2-1)*(q:ℚ) := by
      rw [← pow_succ,Nat.sub_add_cancel hchoose]
    have he' : (r.factorial:ℚ)⁻¹*((q:ℚ)^(r.choose 2)*b)/(q:ℚ)=
        ((q:ℚ)^(r.choose 2-1)/(r.factorial:ℚ))*b := by
      rw [hpow]
      field_simp
    rw [he']
    apply (q0 p).mul_mem _ hb
    simpa only [Nat.choose_two_right] using q5 p hq hr3

lemma q76 {R : Type*} [CommRing R] {f : PowerSeries R}
    (h0 : constantCoeff f=0) (k : ℕ) : coeff k (f^k)=(coeff 1 f)^k := by
  obtain ⟨g,hg⟩ := X_dvd_iff.mpr h0
  have hc : coeff 1 f=constantCoeff g := by
    rw [hg,show 1=0+1 from rfl,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply]
  rw [hc,hg,mul_pow]
  have he := coeff_X_pow_mul (g^k) k 0
  simpa only [zero_add,coeff_zero_eq_constantCoeff_apply,map_pow] using he

lemma q77 {f : PowerSeries ℚ} (h0 : constantCoeff f=0) :
    coeff 2 (q9 f)=coeff 2 f+(coeff 1 f)^2/2 := by
  rw [q15 h0]
  norm_num [Finset.sum_range_succ,coeff_one,q76 h0]
  ring

lemma q78 (q : ℕ) {f : PowerSeries ℚ} (h0 : constantCoeff f=0) :
    scaledCoeff q 2 (q9 f)=scaledCoeff q 2 f+(q:ℚ)/2*(coeff 1 f)^2 := by
  simp only [scaledCoeff,q77 h0]
  norm_num
  ring

lemma q79 (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : p ∣ q) (k : ℕ) :
    (q:ℚ)^(k.choose 2)/(k:ℚ) ∈ q0 p := by
  rcases k with _ | k
  · simp
  · have h := (q0 p).mul_mem (q4 p hq (r := k+1)) (natCast_mem (q0 p) k.factorial)
    have he : (q:ℚ)^((k+1)*(k+1-1)/2)/((k+1).factorial:ℚ)*(k.factorial:ℚ)=
        (q:ℚ)^((k+1).choose 2)/((k+1:ℕ):ℚ) := by
      rw [Nat.choose_two_right,Nat.factorial_succ,Nat.cast_mul]
      field_simp
    rwa [he] at h

lemma q80 (p : ℕ) [Fact p.Prime] {q k : ℕ} (hq : p ∣ q) (hk : 3 ≤ k) :
    (q:ℚ)^(k.choose 2-1)/(k:ℚ) ∈ q0 p := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h := (q0 p).mul_mem (q5 p hq hk) (natCast_mem (q0 p) r.factorial)
  have he : (q:ℚ)^((r+1)*(r+1-1)/2-1)/((r+1).factorial:ℚ)*(r.factorial:ℚ)=
      (q:ℚ)^((r+1).choose 2-1)/((r+1:ℕ):ℚ) := by
    rw [Nat.choose_two_right,Nat.factorial_succ,Nat.cast_mul]
    field_simp
  rwa [he] at h

lemma q81 {q : ℕ} (hq : 0<q) (A : PowerSeries ℚ) (k m : ℕ) :
    scaledCoeff q (m+k) (q53 (fun j => rescale (((q:ℚ)⁻¹)^j) A) k)=
      (q:ℚ)^(k.choose 2)/(k:ℚ)*scaledCoeff q m (A^k) := by
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hq
  rw [scaledCoeff,q53,mul_assoc,coeff_C_mul,coeff_X_pow_mul,← map_pow,coeff_rescale,
    q64,pow_add,pow_add]
  dsimp only [scaledCoeff]
  simp only [← pow_mul,inv_pow,Nat.mul_comm k m]
  field_simp

lemma q82 (q n : ℕ) (L : ℕ → PowerSeries ℚ)
    (hL : ∀ k n,n<k → coeff n (L k)=0) :
    scaledCoeff q n (q45 L)=∑ k ∈ range (n+1),scaledCoeff q n (L k) := by
  rw [scaledCoeff,q46 L hL (by omega : n<n+1),Finset.mul_sum]
  rfl

lemma q83 (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : p ∣ q) (hqpos : 0<q)
    {A : PowerSeries ℚ} (hA : q62 q (q0 p) A) :
    q62 q (q0 p) (q45 (q53 (fun k => rescale (((q:ℚ)⁻¹)^k) A))) := by
  intro n
  rw [q82 q n _ (q55 _)]
  apply (q0 p).sum_mem
  intro k hk
  have hkn : k ≤ n := by simpa using hk
  have he : n=(n-k)+k := (Nat.sub_add_cancel hkn).symm
  rw [he,q81 hqpos]
  exact (q0 p).mul_mem (q79 p hq k) (q69 hA k (n-k))

lemma q84 {q : ℕ} {S : Subring ℚ} {a : ℚ} (ha : a ∈ S) : q62 q S (C a) := by
  intro n
  rcases n with _ | n <;> simp [scaledCoeff,coeff_C,ha]

lemma q85 {q : ℕ} {S : Subring ℚ} {f g : PowerSeries ℚ}
    (hf : q62 q S f) (hg : q62 q S g) : q62 q S (f-g) := by
  intro n
  have he : scaledCoeff q n (f-g)=scaledCoeff q n f-scaledCoeff q n g := by
    simp only [scaledCoeff,map_sub,mul_sub]
  rw [he]
  exact S.sub_mem (hf n) (hg n)

lemma q86 (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : p ∣ q)
    {A : PowerSeries ℚ} (hA : q62 q (q0 p) A) {n : ℕ} (hn : 0<n) :
    scaledCoeff q n (A^2)/2 ∈ q0 p := by
  let c := constantCoeff A
  let f := A-C c
  have hc : c ∈ q0 p := by simpa [c,scaledCoeff,coeff_zero_eq_constantCoeff_apply] using hA 0
  have hf : q62 q (q0 p) f := q85 hA (q84 hc)
  have hf0 : constantCoeff f=0 := by simp [f,c]
  obtain ⟨b,hb,he⟩ := q71 hf hf0 2 n
  norm_num at he
  have hId : A^2=C (c^2)+C (2*c)*f+f^2 := by
    dsimp [f]
    simp only [map_mul,map_pow,map_ofNat]
    ring
  have hcoef := congrArg (coeff n) hId
  have hcf : coeff n f=coeff n A := by simp [f,coeff_C,ne_of_gt hn]
  rw [map_add,map_add,coeff_C,if_neg (ne_of_gt hn),zero_add,coeff_C_mul,hcf] at hcoef
  have hformula : scaledCoeff q n (A^2)/2=c*scaledCoeff q n A+((q:ℚ)/2)*b := by
    dsimp only [scaledCoeff] at he ⊢
    linear_combination ((q:ℚ)^(n.choose 2)/2)*hcoef+he/2
  rw [hformula]
  apply (q0 p).add_mem ((q0 p).mul_mem hc (hA n))
  apply (q0 p).mul_mem _ hb
  simpa using q4 p hq (r := 2)

lemma q87 (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : p ∣ q)
    (hqpos : 0<q) {A : PowerSeries ℚ} (hA : q62 q (q0 p) A)
    {n : ℕ} (hn : 3 ≤ n) :
    (scaledCoeff q n (q45 (q53 (fun k => rescale (((q:ℚ)⁻¹)^k) A)))-
      scaledCoeff q (n-1) A)/(q:ℚ) ∈ q0 p := by
  classical
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hqpos
  let L := q53 (fun k => rescale (((q:ℚ)⁻¹)^k) A)
  have h1 : 1 ∈ range (n+1) := by simp; omega
  have hc1 : scaledCoeff q n (L 1)=scaledCoeff q (n-1) A := by
    have he : n=(n-1)+1 := by omega
    rw [he,q81 hqpos]
    simp
  change (scaledCoeff q n (q45 L)-scaledCoeff q (n-1) A)/(q:ℚ) ∈ q0 p
  rw [q82 q n L (q55 _),
    ← sum_erase_add (range (n+1)) (fun k => scaledCoeff q n (L k)) h1,
    hc1,add_sub_cancel_right,Finset.sum_div]
  apply (q0 p).sum_mem
  intro k hk
  have hk1 := (mem_erase.mp hk).1
  have hkn : k ≤ n := by simpa using (mem_erase.mp hk).2
  by_cases hk0 : k=0
  · subst k
    simp [L,q54,scaledCoeff]
  have he : n=(n-k)+k := (Nat.sub_add_cancel hkn).symm
  rw [he,q81 hqpos]
  by_cases hk2 : k=2
  · subst k
    norm_num
    have he' : (q:ℚ)/2*scaledCoeff q (n-2) (A^2)/(q:ℚ)=
        scaledCoeff q (n-2) (A^2)/2 := by field_simp
    rw [he']
    exact q86 p hq hA (by omega)
  · have hk3 : 3 ≤ k := by omega
    have hc : 1 ≤ k.choose 2 := Nat.succ_le_of_lt (Nat.choose_pos (by omega))
    have hp : (q:ℚ)^(k.choose 2)=(q:ℚ)^(k.choose 2-1)*(q:ℚ) := by
      rw [← pow_succ,Nat.sub_add_cancel hc]
    have he' : ((q:ℚ)^(k.choose 2)/(k:ℚ)*scaledCoeff q (n-k) (A^k))/(q:ℚ)=
        ((q:ℚ)^(k.choose 2-1)/(k:ℚ))*scaledCoeff q (n-k) (A^k) := by
      rw [hp]
      field_simp
    rw [he']
    exact (q0 p).mul_mem (q80 p hq hk3) (q69 hA k (n-k))

lemma q88 (q : ℕ) (A : PowerSeries ℚ) :
    constantCoeff (q45 (q53 (fun k => rescale (((q:ℚ)⁻¹)^k) A)))=0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,
    q46 _ (q55 _) (by omega : 0<1)]
  simp [q54]

lemma q89 (q : ℕ) (A : PowerSeries ℚ) :
    coeff 1 (q45 (q53 (fun k => rescale (((q:ℚ)⁻¹)^k) A)))=constantCoeff A := by
  rw [q46 _ (q55 _) (by omega : 1<2)]
  norm_num [Finset.sum_range_succ,q53,mul_assoc,coeff_C_mul,coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff_apply]

lemma q90 {q : ℕ} (hq : 0<q) (A : PowerSeries ℚ) :
    scaledCoeff q 2 (q45 (q53 (fun k => rescale (((q:ℚ)⁻¹)^k) A)))=
      coeff 1 A+(q:ℚ)/2*(constantCoeff A)^2 := by
  rw [q82 _ _ _ (q55 _)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  rw [show 2=1+1 from rfl,q81 hq,show 1+1=0+2 from rfl,q81 hq]
  simp [scaledCoeff,q54,coeff_zero_eq_constantCoeff_apply]

lemma q91 (q : ℕ) (A : PowerSeries ℚ) : constantCoeff (q60 q A)=1 :=
  q10 (q88 q A)

lemma q92 (q : ℕ) (A : PowerSeries ℚ) : coeff 1 (q60 q A)=constantCoeff A := by
  rw [q60,q15 (q88 q A)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
    Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,inv_one,one_mul,coeff_one,
    show (1:ℕ) ≠ 0 by omega,if_false,zero_add]
  exact q89 q A

lemma q93 {q : ℕ} (hq : 0<q) (A : PowerSeries ℚ) :
    scaledCoeff q 2 (q60 q A)=coeff 1 A+(q:ℚ)*(constantCoeff A)^2 := by
  rw [q60,q78 q (q88 q A),
    q90 hq,q89]
  ring

lemma q94 (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : p ∣ q)
    (hqpos : 0<q) {A : PowerSeries ℚ} (hA : q62 q (q0 p) A)
    {n : ℕ} (hn : 0<n) :
    (scaledCoeff q n (q60 q A)-scaledCoeff q (n-1) A)/(q:ℚ) ∈ q0 p := by
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hqpos
  by_cases hn1 : n=1
  · subst n
    simp [scaledCoeff,q92,coeff_zero_eq_constantCoeff_apply]
  by_cases hn2 : n=2
  · subst n
    rw [q93 hqpos]
    have he : (coeff 1 A+(q:ℚ)*(constantCoeff A)^2-scaledCoeff q (2-1) A)/(q:ℚ)=
        (constantCoeff A)^2 := by simp [scaledCoeff]; field_simp
    rw [he]
    apply (q0 p).pow_mem
    simpa [scaledCoeff,coeff_zero_eq_constantCoeff_apply] using hA 0
  · have hn3 : 3 ≤ n := by omega
    have h1 := q75 p hq hqpos
      (q83 p hq hqpos hA) (q88 q A) hn3
    have h2 := q87 p hq hqpos hA hn3
    have he := (q0 p).add_mem h1 h2
    convert he using 1; dsimp only [q60]; ring

def q95 (n : ℕ) (f g : PowerSeries ℚ) : Prop := ∀ k < n, coeff k f = coeff k g

lemma q96 (n : ℕ) (f g : PowerSeries ℚ) :
    q95 n f g ↔ (X : PowerSeries ℚ)^n ∣ f-g := by
  simp only [q95, X_pow_dvd_iff, map_sub, sub_eq_zero]

lemma q95.refl (n : ℕ) (f : PowerSeries ℚ) : q95 n f f := by intro k _; rfl

lemma q95.symm {n : ℕ} {f g : PowerSeries ℚ} (h : q95 n f g) : q95 n g f := by
  intro k hk
  exact (h k hk).symm

lemma q95.trans {n : ℕ} {f g h : PowerSeries ℚ} (hfg : q95 n f g) (hgh : q95 n g h) :
    q95 n f h := by intro k hk; exact (hfg k hk).trans (hgh k hk)

lemma q95.mono {n m : ℕ} {f g : PowerSeries ℚ} (h : q95 n f g) (hm : m ≤ n) :
    q95 m f g := by intro k hk; exact h k (lt_of_lt_of_le hk hm)

lemma q95.add {n : ℕ} {f g u v : PowerSeries ℚ} (hfg : q95 n f g) (huv : q95 n u v) :
    q95 n (f+u) (g+v) := by intro k hk; simp [hfg k hk, huv k hk]

lemma q95.sub {n : ℕ} {f g u v : PowerSeries ℚ} (hfg : q95 n f g) (huv : q95 n u v) :
    q95 n (f-u) (g-v) := by intro k hk; simp [hfg k hk, huv k hk]

lemma q95.mul {n : ℕ} {f g u v : PowerSeries ℚ} (hfg : q95 n f g) (huv : q95 n u v) :
    q95 n (f*u) (g*v) := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hij' := mem_antidiagonal.mp hij
  rw [hfg ij.1 (by omega), huv ij.2 (by omega)]

lemma q95.pow {n : ℕ} {f g : PowerSeries ℚ} (h : q95 n f g) (r : ℕ) :
    q95 n (f^r) (g^r) := by
  apply (q96 _ _ _).mpr
  exact ((q96 _ _ _).mp h).trans (sub_dvd_pow_sub_pow f g r)

lemma q95.subst_right {n : ℕ} {g h : PowerSeries ℚ} (he : q95 n g h)
    (hg : constantCoeff g = 0) (hh : constantCoeff h = 0) (f : PowerSeries ℚ) :
    q95 n (f.subst g) (f.subst h) := by
  intro k hk
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg),
    coeff_subst' (HasSubst.of_constantCoeff_zero' hh)]
  apply finsum_congr
  intro r
  rw [he.pow r k hk]

lemma q95.rescale {n : ℕ} {f g : PowerSeries ℚ} (h : q95 n f g) (a : ℚ) :
    q95 n (rescale a f) (rescale a g) := by
  intro k hk
  simp only [coeff_rescale,h k hk]

lemma q97 (q : ℕ) {n : ℕ} {A B : PowerSeries ℚ} (h : q95 n A B) :
    q95 (n+1) (q45 (q53 (fun k => rescale (((q:ℚ)⁻¹)^k) A)))
      (q45 (q53 (fun k => rescale (((q:ℚ)⁻¹)^k) B))) := by
  intro j hj
  rw [q46 _ (q55 _) (by omega : j<j+1),
    q46 _ (q55 _) (by omega : j<j+1)]
  apply Finset.sum_congr rfl
  intro k hk
  have hkj : k ≤ j := by simpa using hk
  by_cases hk0 : k=0
  · subst k
    simp [q54]
  · have he := ((h.rescale (((q:ℚ)⁻¹)^k)).pow k) (j-k) (by omega)
    simpa only [q53,mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_pos hkj] using
      congrArg (fun z : ℚ => (k:ℚ)⁻¹*z) he

lemma q98 (q : ℕ) {n : ℕ} {A B : PowerSeries ℚ} (h : q95 n A B) :
    q95 (n+1) (q60 q A) (q60 q B) :=
  (q97 q h).subst_right (q88 q A) (q88 q B) (exp ℚ)

def q99 (q : ℕ) : ℕ → PowerSeries ℚ
  | 0 => 0
  | n+1 => q60 q (q99 q n)

def q100 (q : ℕ) : PowerSeries ℚ := mk fun n => coeff n (q99 q (n+1))

lemma q101 (q n : ℕ) : q95 n (q99 q (n+1)) (q99 q n) := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih => exact q98 q ih

lemma q102 (q : ℕ) {n m : ℕ} (h : n ≤ m) : q95 n (q99 q m) (q99 q n) := by
  induction m,h using Nat.le_induction with
  | base => exact q95.refl _ _
  | succ m hm ih => exact ((q101 q m).mono hm).trans ih

lemma q103 (q n : ℕ) : q95 n (q100 q) (q99 q n) := by
  intro k hk
  rw [q100,coeff_mk]
  exact (q102 q (by omega : k+1 ≤ n) k (by omega)).symm

lemma q104 (q : ℕ) : q100 q=q60 q (q100 q) := by
  ext n
  have h := q98 q (q103 q n) n (by omega)
  simpa only [q100,coeff_mk,q99] using h.symm

lemma q105 (q : ℕ) {F : PowerSeries ℚ} (hF : F=q60 q F) : F=q100 q := by
  have h : ∀ n,q95 n F (q99 q n) := by
    intro n
    induction n with
    | zero => intro k hk; omega
    | succ n ih => simpa only [← hF,q99] using q98 q ih
  ext n
  rw [q100,coeff_mk]
  exact h (n+1) n (by omega)

lemma q106 {q : ℕ} (hq : 0<q) {F : PowerSeries ℚ}
    (hF : F=q60 q F) : ∀ n, ∃ z : ℤ, scaledCoeff q n F=1+(q:ℚ)*z := by
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hq
  have hF0 : constantCoeff F=1 := by
    simpa only [q91] using congrArg constantCoeff hF
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n=0
    · subst n
      exact ⟨0,by simp [scaledCoeff,coeff_zero_eq_constantCoeff_apply,hF0]⟩
    have hn : 0<n := Nat.pos_of_ne_zero hn0
    let A : PowerSeries ℚ := mk fun k => if k < n then coeff k F else 0
    have hAg : q95 n A F := by intro k hk; simp [A,hk]
    have hscaled (k : ℕ) (hk : k<n) : scaledCoeff q k A=scaledCoeff q k F := by
      simp only [scaledCoeff,hAg k hk]
    have htrans : scaledCoeff q n (q60 q A)=scaledCoeff q n F := by
      have hc := (q98 q hAg n (by omega)).trans (congrArg (coeff n) hF).symm
      simp only [scaledCoeff,hc]
    have hlocal : ∀ p : ℕ, ∀ hp : p.Prime,
        (scaledCoeff q n F-1)/(q:ℚ) ∈ @q0 p ⟨hp⟩ := by
      intro p hp
      haveI : Fact p.Prime := ⟨hp⟩
      have hA : q62 q (q0 p) A := by
        intro k
        by_cases hk : k<n
        · rw [hscaled k hk]
          obtain ⟨z,hz⟩ := ih k hk
          rw [hz]
          exact (q0 p).add_mem (q0 p).one_mem
            ((q0 p).mul_mem (natCast_mem _ _) (intCast_mem _ _))
        · simp [scaledCoeff,A,hk]
      by_cases hpq : p ∣ q
      · have hs := q94 p hpq hq hA hn
        rw [htrans,hscaled (n-1) (by omega)] at hs
        obtain ⟨z,hz⟩ := ih (n-1) (by omega)
        have hz' : (scaledCoeff q (n-1) F-1)/(q:ℚ)=(z:ℚ) := by rw [hz]; field_simp; ring
        have hh := (q0 p).add_mem hs (show (z:ℚ) ∈ q0 p from intCast_mem _ _)
        rw [← hz'] at hh
        convert hh using 1 <;> ring
      · have hc := q61 p hpq (q70 p hpq hA) n
        have hs : scaledCoeff q n (q60 q A) ∈ q0 p :=
          (q0 p).mul_mem ((q0 p).pow_mem (natCast_mem _ _) _) hc
        rw [htrans] at hs
        simpa only [div_eq_mul_inv] using
          (q0 p).mul_mem ((q0 p).sub_mem hs (q0 p).one_mem) (q1 p hpq)
    obtain ⟨z,hz⟩ := q2 ((scaledCoeff q n F-1)/(q:ℚ)) hlocal
    refine ⟨z,?_⟩
    have he := (div_eq_iff hq0).mp hz
    linear_combination he

theorem q107 {q : ℕ} (hq : 0<q) :
    (∃! F : PowerSeries ℚ, F=q60 q F) ∧
    ∀ F : PowerSeries ℚ, F=q60 q F →
      ∀ n, ∃ a : ℤ, scaledCoeff q n F=(a:ℚ) ∧ (q:ℤ) ∣ a-1 := by
  constructor
  · exact ⟨q100 q,q104 q,fun F hF => q105 q hF⟩
  · intro F hF n
    obtain ⟨z,hz⟩ := q106 hq hF n
    refine ⟨1+(q:ℤ)*z,?_,?_⟩
    · simpa using hz
    · exact ⟨z,by ring⟩

lemma q108 (q : ℕ) (F : PowerSeries ℚ) :
    sourceExponent q F=
      q45 (q53 (fun k => rescale (((q:ℚ)⁻¹)^k) F)) := by
  ext n
  rw [sourceExponent,coeff_mk,
    q46 _ (q55 _) (by omega : n<n+1)]
  rfl

lemma q109 (q : ℕ) (F : PowerSeries ℚ) :
    SourceEquation q F ↔ F=q60 q F := by
  rw [SourceEquation,q108]
  rfl

end OMA.P_oeis_a176827

theorem OMA.solution : type_of% @OMA.S_oeis_a176827.main := by
  intro q hq
  simpa only [OMA.P_oeis_a176827.q109] using
    OMA.P_oeis_a176827.q107 hq
