import OMAStatements.S_mo_440308
namespace MO440308.Ax
open scoped BigOperators
structure FDeriv (R : Type*) [CommRing R] where
 toFun : R → R
 map_add' : ∀ x y,toFun (x + y) = toFun x + toFun y
 map_mul' : ∀ x y,toFun (x * y) = x * toFun y + toFun x * y
instance {R : Type*} [CommRing R] : CoeFun (FDeriv R) (fun _ => R → R) :=
 ⟨FDeriv.toFun⟩
namespace FDeriv
lemma ext {R : Type*} [CommRing R] {D₁ D₂ : FDeriv R} (h : ∀ x,D₁ x = D₂ x) : D₁ = D₂ := by
 cases D₁;cases D₂;congr;funext x;exact h x
def transport {L : Type*} [Field L] {K₁ K₂ : Subfield L} (h : K₁ = K₂) (D : FDeriv K₁) :
  FDeriv K₂ := by
 subst h
 exact D
lemma transport_apply {L : Type*} [Field L] {K₁ K₂ : Subfield L} (h : K₁ = K₂) (D : FDeriv K₁)
  (x : K₂) : (transport h D x).1 = (D ⟨x.1,h ▸ x.2⟩).1 := by
 subst h
 rfl
variable {L : Type*} [Field L] (D : FDeriv L)
lemma map_add (x y : L) : D (x + y) = D x + D y := D.map_add' x y
lemma map_mul (x y : L) : D (x * y) = x * D y + D x * y := D.map_mul' x y
lemma map_zero : D 0 = 0 := by
 have h := D.map_add 0 0
 rw [add_zero] at h
 exact add_left_cancel (h.symm.trans (add_zero _).symm)
lemma map_one : D 1 = 0 := by
 have h := D.map_mul 1 1
 simp only [one_mul,mul_one] at h
 exact add_left_cancel (h.symm.trans (add_zero _).symm)
lemma map_neg (x : L) : D (-x) = -D x := by
 have h := D.map_add x (-x)
 rw [add_neg_cancel,D.map_zero] at h
 exact eq_neg_of_add_eq_zero_right h.symm
lemma map_sub (x y : L) : D (x - y) = D x - D y := by
 rw [sub_eq_add_neg,D.map_add,D.map_neg,sub_eq_add_neg]
lemma map_natCast (n : ℕ) : D (n : L) = 0 := by
 induction n with
 | zero => simpa using D.map_zero
 | succ k ih => rw [Nat.cast_succ,D.map_add,ih,D.map_one,add_zero]
lemma map_intCast (n : ℤ) : D (n : L) = 0 := by
 cases n with
 | ofNat k => simpa using D.map_natCast k
 | negSucc k => rw [Int.cast_negSucc,D.map_neg,D.map_natCast,neg_zero]
lemma map_inv {x : L} (hx : x ≠ 0) : D x⁻¹ = -D x / x ^ 2 := by
 have h := D.map_mul x x⁻¹
 rw [mul_inv_cancel₀ hx,D.map_one] at h
 have h1 : x * D x⁻¹ = -(D x * x⁻¹) := eq_neg_of_add_eq_zero_left h.symm
 have h2 : D x⁻¹ = -(D x * x⁻¹) * x⁻¹ := by
  calc D x⁻¹ = x⁻¹ * (x * D x⁻¹) := by field_simp [hx]
    _ = x⁻¹ * -(D x * x⁻¹) := by rw [h1]
    _ = -(D x * x⁻¹) * x⁻¹ := by ring
 rw [h2]
 field_simp [hx]
lemma map_div {x y : L} (hy : y ≠ 0) : D (x / y) = (D x * y - x * D y) / y ^ 2 := by
 rw [div_eq_mul_inv,D.map_mul,D.map_inv hy]
 field_simp [hy]
 ring
lemma map_pow (x : L) : ∀ n : ℕ,D (x ^ n) = (n : L) * x ^ (n - 1) * D x
 | 0 => by simp [D.map_one]
 | 1 => by simp
 | n + 2 => by
   rw [pow_succ,D.map_mul,map_pow x (n + 1)]
   push_cast
   rw [pow_succ]
   ring
lemma map_zpow {x : L} (hx : x ≠ 0) (n : ℤ) : D (x ^ n) = (n : L) * x ^ n * (D x / x) := by
 cases n with
 | ofNat k =>
   cases k with
   | zero => simp [D.map_one]
   | succ m =>
     simp only [Int.ofNat_eq_natCast,zpow_natCast,Int.cast_natCast]
     rw [D.map_pow,Nat.add_sub_cancel,pow_succ]
     field_simp [hx]
 | negSucc m =>
   rw [zpow_negSucc,D.map_inv (pow_ne_zero _ hx),D.map_pow]
   rw [Int.cast_negSucc,Nat.add_sub_cancel,pow_succ]
   field_simp [hx]
   ring
lemma map_sum {ι : Type*} (s : Finset ι) (f : ι → L) :
  D (∑ i ∈ s,f i) = ∑ i ∈ s,D (f i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simp [D.map_zero]
 | insert a s ha ih => rw [Finset.sum_insert ha,D.map_add,ih,Finset.sum_insert ha]
lemma map_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → L) :
  D (∏ i ∈ s,f i) = ∑ k ∈ s,D (f k) * ∏ i ∈ s.erase k,f i := by
 induction s using Finset.induction_on with
 | empty => simp [D.map_one]
 | insert a s ha ih =>
   rw [Finset.prod_insert ha,D.map_mul,ih,Finset.sum_insert ha,Finset.erase_insert ha]
   rw [Finset.mul_sum]
   rw [add_comm]
   congr 1
   refine Finset.sum_congr rfl fun k hk => ?_
   have hka : k ≠ a := fun h => ha (h ▸ hk)
   rw [Finset.erase_insert_of_ne hka.symm,Finset.prod_insert (by simp [ha])]
   ring
lemma logDeriv_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
  D (x * y) / (x * y) = D x / x + D y / y := by
 rw [D.map_mul]
 field_simp [hx,hy]
 ring
lemma logDeriv_zpow {x : L} (hx : x ≠ 0) (n : ℤ) :
  D (x ^ n) / x ^ n = (n : L) * (D x / x) := by
 rw [D.map_zpow hx n]
 have hxn : x ^ n ≠ 0 := zpow_ne_zero n hx
 field_simp [hxn]
lemma logDeriv_prod {ι : Type*} (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s,f i ≠ 0) :
  D (∏ i ∈ s,f i) / (∏ i ∈ s,f i) = ∑ i ∈ s,D (f i) / f i := by
 classical
 induction s using Finset.induction_on with
 | empty => simp [D.map_one]
 | insert a s ha ih =>
   have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
   have hs0 : ∏ i ∈ s,f i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi =>
    hf i (Finset.mem_insert_of_mem hi)
   rw [Finset.prod_insert ha,Finset.sum_insert ha,D.logDeriv_mul ha0 hs0,
    ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
end FDeriv
noncomputable def mdPl {E : Type*} [Field E] (DE : FDeriv E) (P : Polynomial E) :
  Polynomial E :=
 P.sum fun n c => Polynomial.monomial n (DE c)
lemma mapDerivPoly_zero {E : Type*} [Field E] (DE : FDeriv E) :
  mdPl DE 0 = 0 := by
 simp [mdPl]
lemma mapDerivPoly_add {E : Type*} [Field E] (DE : FDeriv E) (P Q : Polynomial E) :
  mdPl DE (P + Q) = mdPl DE P + mdPl DE Q := by
 unfold mdPl
 rw [Polynomial.sum_add_index]
 · intro n;simp [DE.map_zero]
 · intro n a b;simp [DE.map_add,map_add]
lemma mapDerivPoly_monomial {E : Type*} [Field E] (DE : FDeriv E) (n : ℕ) (c : E) :
  mdPl DE (Polynomial.monomial n c) = Polynomial.monomial n (DE c) := by
 unfold mdPl
 rw [Polynomial.sum_monomial_index]
 simp [DE.map_zero]
lemma mapDerivPoly_C {E : Type*} [Field E] (DE : FDeriv E) (c : E) :
  mdPl DE (Polynomial.C c) = Polynomial.C (DE c) := by
 rw [← Polynomial.monomial_zero_left,mapDerivPoly_monomial,Polynomial.monomial_zero_left]
lemma mapDerivPoly_mul {E : Type*} [Field E] (DE : FDeriv E) (P Q : Polynomial E) :
  mdPl DE (P * Q) = P * mdPl DE Q + mdPl DE P * Q := by
 induction P using Polynomial.induction_on' with
 | add P₁ P₂ ih₁ ih₂ =>
   rw [add_mul,mapDerivPoly_add,ih₁,ih₂,mapDerivPoly_add,add_mul,add_mul]
   ring
 | monomial n a =>
   induction Q using Polynomial.induction_on' with
   | add Q₁ Q₂ ih₁ ih₂ =>
     rw [mul_add,mapDerivPoly_add,ih₁,ih₂,mapDerivPoly_add,mul_add,mul_add]
     ring
   | monomial m b =>
     rw [Polynomial.monomial_mul_monomial,mapDerivPoly_monomial,DE.map_mul,
      map_add,mapDerivPoly_monomial,mapDerivPoly_monomial,
      Polynomial.monomial_mul_monomial,Polynomial.monomial_mul_monomial]
lemma FDeriv.map_poly_eval {L E : Type*} [Field L] [Field E] (D : FDeriv L) (f : E →+* L)
  (DE : FDeriv E) (hDE : ∀ e,D (f e) = f (DE e)) (P : Polynomial E) (x : L) :
  D (Polynomial.eval₂ f x P) =
   Polynomial.eval₂ f x (mdPl DE P) + Polynomial.eval₂ f x P.derivative * D x := by
 induction P using Polynomial.induction_on' with
 | add P₁ P₂ ih₁ ih₂ =>
   rw [Polynomial.eval₂_add,D.map_add,ih₁,ih₂,mapDerivPoly_add,Polynomial.derivative_add,
    Polynomial.eval₂_add,Polynomial.eval₂_add]
   ring
 | monomial n c =>
   rw [Polynomial.eval₂_monomial,mapDerivPoly_monomial,Polynomial.eval₂_monomial,
    Polynomial.derivative_monomial,Polynomial.eval₂_monomial,D.map_mul,hDE,D.map_pow,
    RingHom.map_mul,_root_.map_natCast f n]
   ring
section SubfieldAlg
variable {L : Type*} [Field L]
def sfA (E : Subfield L) (S : Set L) : Subfield L :=
 Subfield.closure ((E : Set L) ∪ S)
lemma le_sfA (E : Subfield L) (S : Set L) : E ≤ sfA E S :=
 fun _ hx => Subfield.subset_closure (Or.inl hx)
lemma sub_sfA (E : Subfield L) (S : Set L) : S ⊆ sfA E S :=
 fun _ hx => Subfield.subset_closure (Or.inr hx)
lemma sfA_le {E K : Subfield L} {S : Set L} :
  sfA E S ≤ K ↔ E ≤ K ∧ S ⊆ K := by
 constructor
 ·
  intro h
  exact ⟨(le_sfA E S).trans h,(sub_sfA E S).trans h⟩
 ·
  rintro ⟨hE,hS⟩
  exact Subfield.closure_le.2 (Set.union_subset hE hS)
lemma sfA_mono {E₁ E₂ : Subfield L} {S₁ S₂ : Set L}
  (hE : E₁ ≤ E₂) (hS : S₁ ⊆ S₂) : sfA E₁ S₁ ≤ sfA E₂ S₂ :=
 sfA_le.2 ⟨hE.trans (le_sfA E₂ S₂),hS.trans (sub_sfA E₂ S₂)⟩
lemma subfieldAdjoin_union (E : Subfield L) (S T : Set L) :
  sfA (sfA E S) T = sfA E (S ∪ T) := by
 apply le_antisymm
 ·
  rw [sfA_le,sfA_le]
  exact ⟨⟨le_sfA E _,Set.subset_union_left.trans (sub_sfA E _)⟩,
   Set.subset_union_right.trans (sub_sfA E _)⟩
 ·
  rw [sfA_le]
  refine ⟨(le_sfA E S).trans (le_sfA _ T),?_⟩
  exact Set.union_subset
   ((sub_sfA E S).trans (le_sfA _ T))
   (sub_sfA _ T)
lemma coe_eval₂_inclusion {E K : Subfield L} (hEK : E ≤ K) (x : K) (P : Polynomial E) :
  ((Polynomial.eval₂ (Subfield.inclusion hEK) x P : K) : L) = Polynomial.eval₂ E.subtype x.1 P := by
 induction P using Polynomial.induction_on' with
 | add P₁ P₂ ih₁ ih₂ =>
   simp only [Polynomial.eval₂_add,Subfield.coe_add,ih₁,ih₂]
 | monomial n c =>
   simp only [Polynomial.eval₂_monomial,Subfield.coe_mul,SubmonoidClass.coe_pow]
   rfl
lemma coe_mv_eval₂_inclusion {E K : Subfield L} {ι : Type*} (hEK : E ≤ K)
  (t : ι → K) (P : MvPolynomial ι E) :
  ((MvPolynomial.eval₂ (Subfield.inclusion hEK) t P : K) : L) =
   MvPolynomial.eval₂ E.subtype (fun i => (t i).1) P := by
 induction P using MvPolynomial.induction_on with
 | C c => simp;rfl
 | add P₁ P₂ ih₁ ih₂ => simp only [MvPolynomial.eval₂_add,Subfield.coe_add,ih₁,ih₂]
 | mul_X P i ih => simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,Subfield.coe_mul,ih]
def IAg (E : Subfield L) (x : L) : Prop :=
 ∃ P : Polynomial E,P ≠ 0 ∧ Polynomial.eval₂ E.subtype x P = 0
lemma iAg_mem {E : Subfield L} {x : L} (hx : x ∈ E) : IAg E x := by
 refine ⟨Polynomial.X - Polynomial.C ⟨x,hx⟩,Polynomial.X_sub_C_ne_zero _,?_⟩
 simp
lemma isAlgOver_mono {E₁ E₂ : Subfield L} (h : E₁ ≤ E₂) {x : L} (hx : IAg E₁ x) :
  IAg E₂ x := by
 rcases hx with ⟨P,hP0,hPx⟩
 refine ⟨P.map (Subfield.inclusion h),?_,?_⟩
 ·
  intro h0
  apply hP0
  have hinj : Function.Injective (Subfield.inclusion h) :=
   fun a b hab => Subtype.ext (congrArg (Subtype.val : E₂ → L) hab)
  exact Polynomial.map_injective _ hinj (by rw [h0,Polynomial.map_zero])
 ·
  rw [Polynomial.eval₂_map]
  exact hPx
lemma exists_minPoly_over (E : Subfield L) {x : L} (hx : IAg E x) :
  ∃ P : Polynomial E,P ≠ 0 ∧ Polynomial.eval₂ E.subtype x P = 0 ∧
   ∀ Q : Polynomial E,Polynomial.eval₂ E.subtype x Q = 0 → P ∣ Q := by
 classical
 have hex : ∃ n : ℕ,∃ P : Polynomial E,P ≠ 0 ∧ Polynomial.eval₂ E.subtype x P = 0 ∧ P.natDegree = n := by
  rcases hx with ⟨P,hP0,hPx⟩
  exact ⟨P.natDegree,P,hP0,hPx,rfl⟩
 let d := Nat.find hex
 rcases Nat.find_spec hex with ⟨P,hP0,hPx,hPdeg⟩
 refine ⟨P,hP0,hPx,fun Q hQx => ?_⟩
 have hrem_eval : Polynomial.eval₂ E.subtype x (Q % P) = 0 := by
  have hdiv := EuclideanDomain.div_add_mod Q P
  have hev := congrArg (Polynomial.eval₂ E.subtype x) hdiv
  simp only [Polynomial.eval₂_add,Polynomial.eval₂_mul,hPx,zero_mul,zero_add] at hev
  rw [hev,hQx]
 by_contra hndvd
 have hrem_ne : Q % P ≠ 0 := by
  intro h0
  exact hndvd (EuclideanDomain.mod_eq_zero.1 h0)
 have hlt : (Q % P).natDegree < Nat.find hex := by
  rw [← hPdeg]
  exact Polynomial.natDegree_mod_lt Q (by
   intro hdeg0
   have hconst := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
   rw [hconst,Polynomial.eval₂_C] at hPx
   have hc0 : P.coeff 0 = 0 := E.subtype.injective (by simpa using hPx)
   apply hP0
   rw [hconst,hc0,map_zero])
 exact Nat.find_min hex hlt ⟨Q % P,hrem_ne,hrem_eval,rfl⟩
lemma minPoly_deriv_ne_zero [CharZero L] (E : Subfield L) {x : L}
  {P : Polynomial E} (hP0 : P ≠ 0) (hPx : Polynomial.eval₂ E.subtype x P = 0)
  (hmin : ∀ Q : Polynomial E,Polynomial.eval₂ E.subtype x Q = 0 → P ∣ Q) :
  Polynomial.eval₂ E.subtype x P.derivative ≠ 0 := by
 have hdeg_pos : 0 < P.natDegree := by
  by_contra h0
  have hdeg0 : P.natDegree = 0 := Nat.eq_zero_of_not_pos h0
  have hconst := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  rw [hconst,Polynomial.eval₂_C] at hPx
  have hc0 : P.coeff 0 = 0 := E.subtype.injective (by simpa using hPx)
  exact hP0 (by rw [hconst,hc0,map_zero])
 have hderiv_ne : P.derivative ≠ 0 := by
  intro h0
  have hc := congrArg (fun q => q.coeff (P.natDegree - 1)) h0
  simp only [Polynomial.coeff_derivative,Polynomial.coeff_zero] at hc
  rw [Nat.sub_add_cancel hdeg_pos] at hc
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP0
  have hnat : ((P.natDegree : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hdeg_pos)
  have hEq : P.leadingCoeff * ((P.natDegree : ℕ) : E) = 0 := by
   rw [Polynomial.leadingCoeff]
   have hcast : ((P.natDegree - 1 : ℕ) : E) + 1 = ((P.natDegree : ℕ) : E) := by
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hdeg_pos]
   rwa [← hcast]
  exact mul_ne_zero hlc hnat hEq
 intro hdx
 have hdvd : P ∣ P.derivative := hmin P.derivative hdx
 have hle : P.natDegree ≤ P.derivative.natDegree := Polynomial.natDegree_le_of_dvd hdvd hderiv_ne
 have hlt : P.derivative.natDegree < P.natDegree := Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hdeg_pos)
 omega
lemma const_alg_closed [CharZero L] (D : FDeriv L) (C : Subfield L)
  (hC : ∀ x : L,x ∈ C ↔ D x = 0) {x : L} (hx : IAg C x) : x ∈ C := by
 rcases exists_minPoly_over C hx with ⟨P,hP0,hPx,hmin⟩
 let D0 : FDeriv C := ⟨fun _ => 0,fun _ _ => by simp,fun _ _ => by simp⟩
 have hD_eval := D.map_poly_eval C.subtype D0 (fun c => by
  change D c.1 = C.subtype 0
  rw [map_zero]
  exact (hC c.1).1 c.2) P x
 rw [hPx,D.map_zero] at hD_eval
 have hmp0 : mdPl D0 P = 0 := by
  unfold mdPl
  exact Finset.sum_eq_zero fun _ _ => by simp [D0]
 rw [hmp0,Polynomial.eval₂_zero,zero_add] at hD_eval
 have hdx : D x = 0 := by
  rcases mul_eq_zero.mp hD_eval.symm with h1 | h2
  · exact absurd h1 (minPoly_deriv_ne_zero C hP0 hPx hmin)
  · exact h2
 exact (hC x).2 hdx
lemma mem_subfieldAdjoin_singleton_of_alg {E : Subfield L} {a : L} (ha : IAg E a)
  {x : L} (hx : x ∈ sfA E {a}) :
  ∃ Q : Polynomial E,x = Polynomial.eval₂ E.subtype a Q := by
 classical
 rcases exists_minPoly_over E ha with ⟨P,hP0,hPa,hmin⟩
 let S : Subfield L :=
  {
   carrier := {y : L | ∃ Q : Polynomial E,y = Polynomial.eval₂ E.subtype a Q}
   zero_mem' := ⟨0,by simp⟩
   one_mem' := ⟨1,by simp⟩
   add_mem' := by
    rintro _ _ ⟨Q₁,rfl⟩ ⟨Q₂,rfl⟩
    exact ⟨Q₁ + Q₂,by simp⟩
   neg_mem' := by
    rintro _ ⟨Q,rfl⟩
    exact ⟨-Q,by simp⟩
   mul_mem' := by
    rintro _ _ ⟨Q₁,rfl⟩ ⟨Q₂,rfl⟩
    exact ⟨Q₁ * Q₂,by simp⟩
   inv_mem' := by
    rintro y ⟨Q,rfl⟩
    by_cases hQ : Polynomial.eval₂ E.subtype a Q = 0
    ·
     rw [hQ,inv_zero]
     exact ⟨0,by simp⟩
    ·
     have hg_eval : Polynomial.eval₂ E.subtype a (EuclideanDomain.gcd P Q) ≠ 0 := by
      intro hg0
      have hdvdP : P ∣ EuclideanDomain.gcd P Q := hmin _ hg0
      have hdvdQ : EuclideanDomain.gcd P Q ∣ Q := EuclideanDomain.gcd_dvd_right P Q
      have hPQ : P ∣ Q := hdvdP.trans hdvdQ
      rcases hPQ with ⟨R,rfl⟩
      exact hQ (by simp [hPa])
     have hg_deg : (EuclideanDomain.gcd P Q).natDegree = 0 := by
      by_contra hpos
      have hlt : (EuclideanDomain.gcd P Q).natDegree < P.natDegree := by
       have hle := Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left P Q) hP0
       by_cases heq : (EuclideanDomain.gcd P Q).natDegree = P.natDegree
       ·
        have hassoc : P ∣ EuclideanDomain.gcd P Q := by
         rcases EuclideanDomain.gcd_dvd_left P Q with ⟨R,hR⟩
         have hR0 : R ≠ 0 := by
          intro h0;rw [h0,mul_zero] at hR;exact hP0 hR
         have hg0 : EuclideanDomain.gcd P Q ≠ 0 := by
          intro h0;rw [h0,zero_mul] at hR;exact hP0 hR
         have hRdeg : R.natDegree = 0 := by
          have := Polynomial.natDegree_mul hg0 hR0
          rw [← hR,heq] at this
          omega
         have hRconst := Polynomial.eq_C_of_natDegree_eq_zero hRdeg
         have hRc0 : R.coeff 0 ≠ 0 := by
          intro h0;apply hP0;rw [hR,hRconst,h0,map_zero,mul_zero]
         refine ⟨Polynomial.C (R.coeff 0)⁻¹,?_⟩
         calc EuclideanDomain.gcd P Q
             = EuclideanDomain.gcd P Q * (Polynomial.C (R.coeff 0) * Polynomial.C (R.coeff 0)⁻¹) := by
                 rw [← map_mul,mul_inv_cancel₀ hRc0,map_one,mul_one]
           _ = (EuclideanDomain.gcd P Q * R) * Polynomial.C (R.coeff 0)⁻¹ := by
                 rw [← mul_assoc,← hRconst]
           _ = P * Polynomial.C (R.coeff 0)⁻¹ := by rw [← hR]
        rcases hassoc with ⟨S',hS'⟩
        exact absurd (by rw [hS',Polynomial.eval₂_mul,hPa,zero_mul]) hg_eval
       · exact lt_of_le_of_ne hle heq
      rcases EuclideanDomain.gcd_dvd_left P Q with ⟨R,hR⟩
      have hReval : Polynomial.eval₂ E.subtype a R = 0 := by
       have h0 := congrArg (Polynomial.eval₂ E.subtype a) hR
       rw [hPa,Polynomial.eval₂_mul] at h0
       exact (mul_eq_zero.mp h0.symm).resolve_left hg_eval
      have hR0 : R ≠ 0 := by
       intro h0;rw [h0,mul_zero] at hR;exact hP0 hR
      have hdvdR : P ∣ R := hmin R hReval
      have hleR := Polynomial.natDegree_le_of_dvd hdvdR hR0
      have hg0 : EuclideanDomain.gcd P Q ≠ 0 := by
       intro h0;rw [h0,zero_mul] at hR;exact hP0 hR
      have hmul := Polynomial.natDegree_mul hg0 hR0
      rw [← hR] at hmul
      omega
     have hg_const := Polynomial.eq_C_of_natDegree_eq_zero hg_deg
     have hgc0 : (EuclideanDomain.gcd P Q).coeff 0 ≠ 0 := by
      intro h0
      apply hg_eval
      rw [hg_const,h0,map_zero,Polynomial.eval₂_zero]
     have hbez := EuclideanDomain.gcd_eq_gcd_ab P Q
     refine ⟨Polynomial.C ((EuclideanDomain.gcd P Q).coeff 0)⁻¹ * EuclideanDomain.gcdB P Q,?_⟩
     have hev := congrArg (Polynomial.eval₂ E.subtype a) hbez
     rw [hg_const] at hev
     simp only [Polynomial.eval₂_C,Polynomial.eval₂_add,Polynomial.eval₂_mul,
      hPa,zero_mul,zero_add] at hev
     have hc_ne : E.subtype ((EuclideanDomain.gcd P Q).coeff 0) ≠ 0 :=
      (map_ne_zero_iff E.subtype E.subtype_injective).2 hgc0
     simp only [Polynomial.eval₂_mul,Polynomial.eval₂_C,map_inv₀]
     apply mul_left_cancel₀ hQ
     rw [mul_inv_cancel₀ hQ]
     symm
     calc Polynomial.eval₂ E.subtype a Q *
           ((E.subtype ((EuclideanDomain.gcd P Q).coeff 0))⁻¹ *
             Polynomial.eval₂ E.subtype a (EuclideanDomain.gcdB P Q))
         = (E.subtype ((EuclideanDomain.gcd P Q).coeff 0))⁻¹ *
             (Polynomial.eval₂ E.subtype a Q *
               Polynomial.eval₂ E.subtype a (EuclideanDomain.gcdB P Q)) := by ring
       _ = (E.subtype ((EuclideanDomain.gcd P Q).coeff 0))⁻¹ *
             E.subtype ((EuclideanDomain.gcd P Q).coeff 0) := by rw [← hev]
       _ = 1 := inv_mul_cancel₀ hc_ne }
 have hle : sfA E {a} ≤ S := by
  rw [sfA_le]
  refine ⟨fun y hy => ⟨Polynomial.C ⟨y,hy⟩,by simp⟩,?_⟩
  intro y hy
  rw [Set.mem_singleton_iff.1 hy]
  exact ⟨Polynomial.X,by simp⟩
 exact hle hx
lemma extend_deriv_simple [CharZero L] (E : Subfield L) (DE : FDeriv E)
  {a : L} (ha : IAg E a) :
  ∃ D' : FDeriv (sfA E {a}),
   ∀ e : E,(D' ⟨e.1,le_sfA E {a} e.2⟩).1 = (DE e).1 := by
 classical
 let E' := sfA E {a}
 have hEE' : E ≤ E' := le_sfA E {a}
 have haE' : a ∈ E' := sub_sfA E {a} (Set.mem_singleton a)
 rcases exists_minPoly_over E ha with ⟨P,hP0,hPa,hmin⟩
 let inc : E →+* E' := Subfield.inclusion hEE'
 let a' : E' := ⟨a,haE'⟩
 have hPa' : Polynomial.eval₂ inc a' P = 0 := by
  apply Subtype.ext
  rw [coe_eval₂_inclusion hEE' a' P]
  exact hPa
 have hP'a'_ne : Polynomial.eval₂ inc a' P.derivative ≠ 0 := by
  intro h0
  apply minPoly_deriv_ne_zero E hP0 hPa hmin
  have hval := congrArg Subtype.val h0
  rwa [coe_eval₂_inclusion hEE' a' P.derivative] at hval
 let u : E' := -(Polynomial.eval₂ inc a' (mdPl DE P)) / Polynomial.eval₂ inc a' P.derivative
 let δ : Polynomial E → E' := fun Q =>
  Polynomial.eval₂ inc a' (mdPl DE Q) + Polynomial.eval₂ inc a' Q.derivative * u
 have hδ_add : ∀ Q₁ Q₂,δ (Q₁ + Q₂) = δ Q₁ + δ Q₂ := by
  intro Q₁ Q₂
  simp only [δ,mapDerivPoly_add,Polynomial.derivative_add,Polynomial.eval₂_add]
  ring
 have hδ_mul : ∀ Q₁ Q₂,δ (Q₁ * Q₂) =
   Polynomial.eval₂ inc a' Q₁ * δ Q₂ + δ Q₁ * Polynomial.eval₂ inc a' Q₂ := by
  intro Q₁ Q₂
  simp only [δ,mapDerivPoly_mul,Polynomial.derivative_mul,Polynomial.eval₂_add,
   Polynomial.eval₂_mul]
  ring
 have hδ_P : δ P = 0 := by
  simp only [δ,u]
  field_simp [hP'a'_ne]
  ring
 have hδ_zero : ∀ Q,Polynomial.eval₂ inc a' Q = 0 → δ Q = 0 := by
  intro Q hQ
  have hQL : Polynomial.eval₂ E.subtype a Q = 0 := by
   have hval := congrArg Subtype.val hQ
   rwa [coe_eval₂_inclusion hEE' a' Q] at hval
  rcases hmin Q hQL with ⟨R,rfl⟩
  rw [hδ_mul,hPa',hδ_P,zero_mul,zero_mul,add_zero]
 have hrep : ∀ x : E',∃ Q : Polynomial E,x = Polynomial.eval₂ inc a' Q := by
  intro x
  rcases mem_subfieldAdjoin_singleton_of_alg ha x.2 with ⟨Q,hQ⟩
  refine ⟨Q,Subtype.ext ?_⟩
  rw [coe_eval₂_inclusion hEE' a' Q]
  exact hQ
 let rep : E' → Polynomial E := fun x => Classical.choose (hrep x)
 have hrep_spec : ∀ x : E',Polynomial.eval₂ inc a' (rep x) = x :=
  fun x => (Classical.choose_spec (hrep x)).symm
 have hδ_eval : ∀ Q : Polynomial E,δ (rep (Polynomial.eval₂ inc a' Q)) = δ Q := by
  intro Q
  have hsub : Polynomial.eval₂ inc a' (rep (Polynomial.eval₂ inc a' Q) - Q) = 0 := by
   rw [Polynomial.eval₂_sub,hrep_spec,sub_self]
  have h0 := hδ_zero _ hsub
  have hadd := hδ_add (rep (Polynomial.eval₂ inc a' Q) - Q) Q
  rw [sub_add_cancel,h0,zero_add] at hadd
  exact hadd
 let D' : FDeriv E' :=
  {
   toFun := fun x => δ (rep x)
   map_add' := fun x y => by
    have hxy : Polynomial.eval₂ inc a' (rep x + rep y) = x + y := by
     rw [Polynomial.eval₂_add,hrep_spec,hrep_spec]
    rw [← hxy,hδ_eval,hδ_add]
   map_mul' := fun x y => by
    have hxy : Polynomial.eval₂ inc a' (rep x * rep y) = x * y := by
     rw [Polynomial.eval₂_mul,hrep_spec,hrep_spec]
    rw [← hxy,hδ_eval,hδ_mul,hrep_spec,hrep_spec] }
 refine ⟨D',fun e => ?_⟩
 have he : (⟨e.1,hEE' e.2⟩ : E') = Polynomial.eval₂ inc a' (Polynomial.C e) := by
  apply Subtype.ext;simp [inc];rfl
 change (δ (rep ⟨e.1,hEE' e.2⟩)).1 = (DE e).1
 rw [he,hδ_eval]
 simp [δ,mapDerivPoly_C,inc]
 rfl
lemma extend_deriv_finset [CharZero L] (E : Subfield L) (DE : FDeriv E)
  (S : Finset L) (hS : ∀ a ∈ S,IAg E a) :
  ∃ D' : FDeriv (sfA E (S : Set L)),
   ∀ e : E,(D' ⟨e.1,le_sfA E (S : Set L) e.2⟩).1 = (DE e).1 := by
 classical
 induction S using Finset.induction_on with
 | empty =>
   have heq : E = sfA E ((∅ : Finset L) : Set L) := by
    apply le_antisymm
    · exact le_sfA E _
    · rw [sfA_le];exact ⟨le_rfl,by simp⟩
   refine ⟨FDeriv.transport heq DE,fun e => ?_⟩
   rw [FDeriv.transport_apply]
 | insert a s ha ih =>
   rcases ih (fun b hb => hS b (Finset.mem_insert_of_mem hb)) with ⟨Ds,hDs⟩
   have ha_alg : IAg (sfA E (s : Set L)) a :=
    isAlgOver_mono (le_sfA E (s : Set L)) (hS a (Finset.mem_insert_self a s))
   rcases extend_deriv_simple (sfA E (s : Set L)) Ds ha_alg with ⟨D',hD'⟩
   have heq : sfA (sfA E (s : Set L)) {a} =
     sfA E ((insert a s : Finset L) : Set L) := by
    rw [subfieldAdjoin_union,Finset.coe_insert,Set.union_comm,Set.singleton_union]
   refine ⟨FDeriv.transport heq D',fun e => ?_⟩
   rw [FDeriv.transport_apply]
   exact (hD' ⟨e.1,le_sfA E (s : Set L) e.2⟩).trans (hDs e)
lemma deriv_to_ambient_unique [CharZero L] {E K : Subfield L} (hEK : E ≤ K)
  (halg : ∀ x : K,IAg E x.1)
  (δ₁ δ₂ : K → L)
  (hadd₁ : ∀ x y,δ₁ (x + y) = δ₁ x + δ₁ y)
  (hmul₁ : ∀ x y,δ₁ (x * y) = x.1 * δ₁ y + δ₁ x * y.1)
  (hadd₂ : ∀ x y,δ₂ (x + y) = δ₂ x + δ₂ y)
  (hmul₂ : ∀ x y,δ₂ (x * y) = x.1 * δ₂ y + δ₂ x * y.1)
  (heq : ∀ e : E,δ₁ ⟨e.1,hEK e.2⟩ = δ₂ ⟨e.1,hEK e.2⟩) :
  ∀ x : K,δ₁ x = δ₂ x := by
 let Δ : K → L := fun x => δ₁ x - δ₂ x
 have hΔ_add : ∀ x y,Δ (x + y) = Δ x + Δ y := fun x y => by
  simp only [Δ,hadd₁,hadd₂];ring
 have hΔ_mul : ∀ x y,Δ (x * y) = x.1 * Δ y + Δ x * y.1 := fun x y => by
  simp only [Δ,hmul₁,hmul₂];ring
 have hΔ_zero : Δ 0 = 0 := by
  have h := hΔ_add 0 0;rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
 have hΔ_one : Δ 1 = 0 := by
  have h := hΔ_mul 1 1;simp only [one_mul,mul_one,OneMemClass.coe_one] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
 have hΔ_pow : ∀ (x : K) (n : ℕ),Δ (x ^ n) = (n : L) * x.1 ^ (n - 1) * Δ x := by
  intro x n
  induction n with
  | zero => simp [hΔ_one]
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [pow_succ,hΔ_mul,ih]
      simp only [SubmonoidClass.coe_pow,Subfield.coe_mul,Nat.add_sub_cancel,
       Nat.cast_succ,pow_succ]
      ring
 have hΔ_E : ∀ e : E,Δ (Subfield.inclusion hEK e) = 0 := fun e => sub_eq_zero.2 (heq e)
 have hΔ_poly : ∀ (P : Polynomial E) (x : K),
   Δ (Polynomial.eval₂ (Subfield.inclusion hEK) x P) =
    Polynomial.eval₂ E.subtype x.1 P.derivative * Δ x := by
  intro P x
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [Polynomial.eval₂_add,hΔ_add,ih₁,ih₂,Polynomial.derivative_add,
     Polynomial.eval₂_add]
    ring
  | monomial n c =>
    rw [Polynomial.eval₂_monomial,hΔ_mul,hΔ_E,zero_mul,add_zero,hΔ_pow,
     Polynomial.derivative_monomial,Polynomial.eval₂_monomial]
    have hinc : ((Subfield.inclusion hEK c : K) : L) = c.1 := rfl
    rw [hinc]
    simp only [Subfield.coe_subtype,map_mul,map_natCast]
    ring
 intro x
 rcases exists_minPoly_over E (halg x) with ⟨P,hP0,hPx,hmin⟩
 have hPxK : Polynomial.eval₂ (Subfield.inclusion hEK) x P = 0 := by
  apply Subtype.ext
  rw [coe_eval₂_inclusion hEK x P]
  exact hPx
 have h0 := hΔ_poly P x
 rw [hPxK,hΔ_zero] at h0
 have hΔx : Δ x = 0 := (mul_eq_zero.mp h0.symm).resolve_left (minPoly_deriv_ne_zero E hP0 hPx hmin)
 exact sub_eq_zero.1 hΔx
lemma finiteDimensional_subfieldAdjoin {E : Subfield L} (S : Finset L)
  (hS : ∀ a ∈ S,IAg E a) :
  let K := sfA E (S : Set L)
  let _ : Algebra E K := RingHom.toAlgebra (Subfield.inclusion (le_sfA E (S : Set L)))
  Module.Finite E K := by
 classical
 induction S using Finset.induction_on with
 | empty =>
   intro K
   let _ : Algebra E K := RingHom.toAlgebra (Subfield.inclusion (le_sfA E ((∅ : Finset L) : Set L)))
   refine Module.Finite.of_surjective (Algebra.linearMap E K) ?_
   intro x
   have hxE : x.1 ∈ E := by
    have hle : sfA E ((∅ : Finset L) : Set L) ≤ E :=
     sfA_le.2 ⟨le_rfl,by simp⟩
    exact hle x.2
   exact ⟨⟨x.1,hxE⟩,Subtype.ext rfl⟩
 | insert a s ha ih =>
   intro K
   let _ : Algebra E K := RingHom.toAlgebra (Subfield.inclusion (le_sfA E _))
   let M := sfA E (s : Set L)
   let _ : Algebra E M := RingHom.toAlgebra (Subfield.inclusion (le_sfA E (s : Set L)))
   have hMK : M ≤ K := sfA_mono le_rfl (by simp)
   let _ : Algebra M K := RingHom.toAlgebra (Subfield.inclusion hMK)
   have _ : IsScalarTower E M K := IsScalarTower.of_algebraMap_eq' rfl
   have _ : Module.Finite E M := ih (fun b hb => hS b (Finset.mem_insert_of_mem hb))
   have ha_alg : IAg M a :=
    isAlgOver_mono (le_sfA E (s : Set L)) (hS a (Finset.mem_insert_self a s))
   have _ : Module.Finite M K := by
    rcases exists_minPoly_over M ha_alg with ⟨P,hP0,hPa,_⟩
    let d := P.natDegree
    have haK : a ∈ K := sub_sfA E _ (by simp)
    let aK : K := ⟨a,haK⟩
    have hKM : K = sfA M {a} := by
     dsimp [K,M]
     rw [subfieldAdjoin_union,Finset.coe_insert,Set.union_comm,Set.singleton_union]
    have hspan : Submodule.span M (Set.range fun i : Fin (d + 1) => aK ^ (i : ℕ)) = ⊤ := by
     rw [eq_top_iff]
     intro x _
     have hxM : x.1 ∈ sfA M {a} := by rw [← hKM];exact x.2
     rcases mem_subfieldAdjoin_singleton_of_alg ha_alg hxM with ⟨Q,hQ⟩
     have hrem : Q % P = Q - P * (Q / P) := by
      have := EuclideanDomain.div_add_mod Q P
      calc Q % P = P * (Q / P) + Q % P - P * (Q / P) := by ring
        _ = Q - P * (Q / P) := by rw [this]
     have hQrem : x = Polynomial.eval₂ (Subfield.inclusion hMK) aK (Q % P) := by
      apply Subtype.ext
      rw [coe_eval₂_inclusion hMK aK (Q % P),hQ,hrem]
      change Polynomial.eval₂ M.subtype a Q =
       Polynomial.eval₂ M.subtype a (Q - P * (Q / P))
      rw [Polynomial.eval₂_sub,Polynomial.eval₂_mul,hPa,zero_mul,sub_zero]
     rw [hQrem,Polynomial.eval₂_eq_sum]
     refine Submodule.sum_mem _ fun n hn => ?_
     have hlt : n < d + 1 := by
      have hne : Q % P ≠ 0 := by
       intro h0;rw [h0] at hn;simp at hn
      have hle := Polynomial.le_natDegree_of_mem_supp n hn
      have hdeg_lt : (Q % P).natDegree < d := Polynomial.natDegree_mod_lt Q (by
       intro h0
       have hconst := Polynomial.eq_C_of_natDegree_eq_zero h0
       rw [hconst,Polynomial.eval₂_C] at hPa
       have hc0 : P.coeff 0 = 0 := M.subtype.injective (by simpa using hPa)
       exact hP0 (by rw [hconst,hc0,map_zero]))
      omega
     change ((Q % P).coeff n) • (aK ^ (⟨n,hlt⟩ : Fin (d + 1)).1) ∈ _
     exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨n,hlt⟩,rfl⟩)
    exact Module.Finite.of_fg_top ⟨Finset.univ.image (fun i : Fin (d + 1) => aK ^ (i : ℕ)),by
     simpa [Finset.coe_image,Finset.coe_univ,Set.image_univ] using hspan⟩
   exact Module.Finite.trans M K
lemma iAg_sfA {E : Subfield L} (S : Finset L)
  (hS : ∀ a ∈ S,IAg E a) {x : L} (hx : x ∈ sfA E (S : Set L)) :
  IAg E x := by
 let K := sfA E (S : Set L)
 let _ : Algebra E K := RingHom.toAlgebra (Subfield.inclusion (le_sfA E (S : Set L)))
 have _ : Module.Finite E K := finiteDimensional_subfieldAdjoin S hS
 have halg : IsIntegral E (⟨x,hx⟩ : K) := Algebra.IsIntegral.isIntegral (⟨x,hx⟩ : K)
 rcases halg.isAlgebraic with ⟨P,hP0,hPx⟩
 refine ⟨P,hP0,?_⟩
 have hval := congrArg Subtype.val hPx
 rw [Polynomial.aeval_def] at hval
 change ((Polynomial.eval₂ (Subfield.inclusion (le_sfA E (S : Set L))) (⟨x,hx⟩ : K) P : K) : L) = 0 at hval
 rwa [coe_eval₂_inclusion] at hval
lemma isAlgOver_trans_finset {E : Subfield L} (S : Finset L)
  (hS : ∀ a ∈ S,IAg E a) {x : L}
  (hx : IAg (sfA E (S : Set L)) x) : IAg E x := by
 let M := sfA E (S : Set L)
 let K := sfA M (({x} : Finset L) : Set L)
 let _ : Algebra E M := RingHom.toAlgebra (Subfield.inclusion (le_sfA E (S : Set L)))
 have hMK : M ≤ K := le_sfA M _
 have hEK : E ≤ K := (le_sfA E (S : Set L)).trans hMK
 let _ : Algebra M K := RingHom.toAlgebra (Subfield.inclusion hMK)
 let _ : Algebra E K := RingHom.toAlgebra (Subfield.inclusion hEK)
 have _ : IsScalarTower E M K := IsScalarTower.of_algebraMap_eq' rfl
 have _ : Module.Finite E M := finiteDimensional_subfieldAdjoin S hS
 have _ : Module.Finite M K := finiteDimensional_subfieldAdjoin ({x} : Finset L) (fun a ha => by
  rw [Finset.mem_singleton.1 ha];exact hx)
 have _ : Module.Finite E K := Module.Finite.trans M K
 have hxK : x ∈ K := sub_sfA M _ (by simp)
 rcases (Algebra.IsIntegral.isIntegral (R := E) (⟨x,hxK⟩ : K)).isAlgebraic with ⟨P,hP0,hPx⟩
 refine ⟨P,hP0,?_⟩
 have hval := congrArg Subtype.val hPx
 rw [Polynomial.aeval_def] at hval
 change ((Polynomial.eval₂ (Subfield.inclusion hEK) (⟨x,hxK⟩ : K) P : K) : L) = 0 at hval
 rwa [coe_eval₂_inclusion] at hval
lemma isAlgOver_of_alg_sub {E₁ E₂ : Subfield L} (S : Finset L)
  (hE₂ : E₂ = sfA E₁ (S : Set L))
  (hS : ∀ a ∈ S,IAg E₁ a) {x : L} (hx : IAg E₂ x) : IAg E₁ x := by
 subst hE₂
 exact isAlgOver_trans_finset S hS hx
end SubfieldAlg
section PureTranscendental
variable {L : Type*} [Field L]
lemma mem_subfieldAdjoin_range {r : ℕ} (C : Subfield L) (t : Fin r → L)
  {x : L} (hx : x ∈ sfA C (Set.range t)) :
  ∃ P Q : MvPolynomial (Fin r) C,
   MvPolynomial.eval₂ C.subtype t Q ≠ 0 ∧
   x = MvPolynomial.eval₂ C.subtype t P / MvPolynomial.eval₂ C.subtype t Q := by
 let S : Subfield L :=
  {
   carrier := {y : L | ∃ P Q : MvPolynomial (Fin r) C,
    MvPolynomial.eval₂ C.subtype t Q ≠ 0 ∧
    y = MvPolynomial.eval₂ C.subtype t P / MvPolynomial.eval₂ C.subtype t Q}
   zero_mem' := ⟨0,1,by simp,by simp⟩
   one_mem' := ⟨1,1,by simp,by simp⟩
   add_mem' := by
    rintro _ _ ⟨P₁,Q₁,hQ₁,rfl⟩ ⟨P₂,Q₂,hQ₂,rfl⟩
    refine ⟨P₁ * Q₂ + P₂ * Q₁,Q₁ * Q₂,by simp [mul_ne_zero hQ₁ hQ₂],?_⟩
    simp only [MvPolynomial.eval₂_add,MvPolynomial.eval₂_mul]
    field_simp [hQ₁,hQ₂]
   neg_mem' := by
    rintro _ ⟨P,Q,hQ,rfl⟩
    refine ⟨-P,Q,hQ,?_⟩
    simp [neg_div]
   mul_mem' := by
    rintro _ _ ⟨P₁,Q₁,hQ₁,rfl⟩ ⟨P₂,Q₂,hQ₂,rfl⟩
    refine ⟨P₁ * P₂,Q₁ * Q₂,by simp [mul_ne_zero hQ₁ hQ₂],?_⟩
    simp only [MvPolynomial.eval₂_mul]
    ring
   inv_mem' := by
    rintro _ ⟨P,Q,hQ,rfl⟩
    by_cases hP : MvPolynomial.eval₂ C.subtype t P = 0
    ·
     rw [hP,zero_div,inv_zero]
     exact ⟨0,1,by simp,by simp⟩
    ·
     refine ⟨Q,P,hP,?_⟩
     rw [inv_div] }
 have hle : sfA C (Set.range t) ≤ S := by
  rw [sfA_le]
  refine ⟨fun c hc => ⟨MvPolynomial.C ⟨c,hc⟩,1,by simp,by simp⟩,?_⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨MvPolynomial.X i,1,by simp,by simp⟩
 exact hle hx
lemma mem_subfieldAdjoin_singleton_rat (F : Subfield L) (T : L)
  {x : L} (hx : x ∈ sfA F {T}) :
  ∃ P Q : Polynomial F,
   Polynomial.eval₂ F.subtype T Q ≠ 0 ∧
   x = Polynomial.eval₂ F.subtype T P / Polynomial.eval₂ F.subtype T Q := by
 let S : Subfield L :=
  {
   carrier := {y : L | ∃ P Q : Polynomial F,
    Polynomial.eval₂ F.subtype T Q ≠ 0 ∧
    y = Polynomial.eval₂ F.subtype T P / Polynomial.eval₂ F.subtype T Q}
   zero_mem' := ⟨0,1,by simp,by simp⟩
   one_mem' := ⟨1,1,by simp,by simp⟩
   add_mem' := by
    rintro _ _ ⟨P₁,Q₁,hQ₁,rfl⟩ ⟨P₂,Q₂,hQ₂,rfl⟩
    refine ⟨P₁ * Q₂ + P₂ * Q₁,Q₁ * Q₂,by simp [mul_ne_zero hQ₁ hQ₂],?_⟩
    simp only [Polynomial.eval₂_add,Polynomial.eval₂_mul]
    field_simp [hQ₁,hQ₂]
   neg_mem' := by
    rintro _ ⟨P,Q,hQ,rfl⟩
    refine ⟨-P,Q,hQ,?_⟩
    simp [neg_div]
   mul_mem' := by
    rintro _ _ ⟨P₁,Q₁,hQ₁,rfl⟩ ⟨P₂,Q₂,hQ₂,rfl⟩
    refine ⟨P₁ * P₂,Q₁ * Q₂,by simp [mul_ne_zero hQ₁ hQ₂],?_⟩
    simp only [Polynomial.eval₂_mul]
    ring
   inv_mem' := by
    rintro _ ⟨P,Q,hQ,rfl⟩
    by_cases hP : Polynomial.eval₂ F.subtype T P = 0
    ·
     rw [hP,zero_div,inv_zero]
     exact ⟨0,1,by simp,by simp⟩
    ·
     refine ⟨Q,P,hP,?_⟩
     rw [inv_div] }
 have hle : sfA F {T} ≤ S := by
  rw [sfA_le]
  refine ⟨fun c hc => ⟨Polynomial.C ⟨c,hc⟩,1,by simp,by simp⟩,?_⟩
  intro y hy
  rw [Set.mem_singleton_iff.1 hy]
  exact ⟨Polynomial.X,1,by simp,by simp⟩
 exact hle hx
lemma exists_pderiv_on_transcendental {r : ℕ} (C : Subfield L) (t : Fin r → L)
  (ht : ∀ P : MvPolynomial (Fin r) C,MvPolynomial.eval₂ C.subtype t P = 0 → P = 0)
  (p : Fin r) :
  ∃ Dp : FDeriv (sfA C (Set.range t)),
   (∀ c : C,Dp ⟨c.1,le_sfA C _ c.2⟩ = 0) ∧
   (∀ q : Fin r,(Dp ⟨t q,sub_sfA C _ ⟨q,rfl⟩⟩).1 = if p = q then 1 else 0) := by
 classical
 let M := sfA C (Set.range t)
 let tM : Fin r → M := fun i => ⟨t i,sub_sfA C _ ⟨i,rfl⟩⟩
 let ev : MvPolynomial (Fin r) C →+* M :=
  MvPolynomial.eval₂Hom (Subfield.inclusion (le_sfA C _)) tM
 have hev_val : ∀ P,(ev P).1 = MvPolynomial.eval₂ C.subtype t P := fun P =>
  coe_mv_eval₂_inclusion (le_sfA C _) tM P
 have hev_inj : Function.Injective ev := by
  intro P₁ P₂ h
  have hsub : MvPolynomial.eval₂ C.subtype t (P₁ - P₂) = 0 := by
   rw [← hev_val,map_sub,h,sub_self,ZeroMemClass.coe_zero]
  exact sub_eq_zero.1 (ht _ hsub)
 have hrep : ∀ x : M,∃ pq : MvPolynomial (Fin r) C × MvPolynomial (Fin r) C,
   ev pq.2 ≠ 0 ∧ x = ev pq.1 / ev pq.2 := by
  intro x
  rcases mem_subfieldAdjoin_range C t x.2 with ⟨P,Q,hQ,hx⟩
  refine ⟨(P,Q),?_,Subtype.ext ?_⟩
  · intro h0;apply hQ;rw [← hev_val,h0];rfl
  · simpa [hev_val] using hx
 let num : M → MvPolynomial (Fin r) C := fun x => (Classical.choose (hrep x)).1
 let den : M → MvPolynomial (Fin r) C := fun x => (Classical.choose (hrep x)).2
 have hden_ne : ∀ x : M,ev (den x) ≠ 0 := fun x => (Classical.choose_spec (hrep x)).1
 have hrep_eq : ∀ x : M,x = ev (num x) / ev (den x) := fun x => (Classical.choose_spec (hrep x)).2
 let raw : MvPolynomial (Fin r) C → MvPolynomial (Fin r) C → M := fun P Q =>
  (ev (MvPolynomial.pderiv p P) * ev Q - ev P * ev (MvPolynomial.pderiv p Q)) / (ev Q) ^ 2
 have hraw_wd : ∀ P₁ Q₁ P₂ Q₂,ev Q₁ ≠ 0 → ev Q₂ ≠ 0 →
   ev P₁ / ev Q₁ = ev P₂ / ev Q₂ → raw P₁ Q₁ = raw P₂ Q₂ := by
  intro P₁ Q₁ P₂ Q₂ hQ₁ hQ₂ heq
  have hmul : ev P₁ * ev Q₂ = ev P₂ * ev Q₁ := (div_eq_div_iff hQ₁ hQ₂).1 heq
  have hcross : P₁ * Q₂ = P₂ * Q₁ := hev_inj (by rw [map_mul,map_mul,hmul])
  have hdp := congrArg (MvPolynomial.pderiv p) hcross
  simp only [Derivation.leibniz,smul_eq_mul] at hdp
  have hev_dp := congrArg ev hdp
  simp only [map_add,map_mul] at hev_dp
  dsimp [raw]
  rw [div_eq_div_iff (pow_ne_zero 2 hQ₁) (pow_ne_zero 2 hQ₂)]
  have hcalc : (ev (MvPolynomial.pderiv p P₁) * ev Q₁ - ev P₁ * ev (MvPolynomial.pderiv p Q₁)) * ev Q₂ ^ 2 -
    (ev (MvPolynomial.pderiv p P₂) * ev Q₂ - ev P₂ * ev (MvPolynomial.pderiv p Q₂)) * ev Q₁ ^ 2 =
    (ev P₁ * ev (MvPolynomial.pderiv p Q₂) + ev Q₂ * ev (MvPolynomial.pderiv p P₁) -
     (ev P₂ * ev (MvPolynomial.pderiv p Q₁) + ev Q₁ * ev (MvPolynomial.pderiv p P₂))) * (ev Q₁ * ev Q₂) -
    (ev P₁ * ev Q₂ - ev P₂ * ev Q₁) * (ev Q₂ * ev (MvPolynomial.pderiv p Q₁) + ev Q₁ * ev (MvPolynomial.pderiv p Q₂)) := by
   ring
  apply sub_eq_zero.1
  rw [hcalc,hev_dp,sub_self,zero_mul,hmul,sub_self,zero_mul,sub_self]
 let Dp : M → M := fun x => raw (num x) (den x)
 have hDp_div : ∀ P Q,ev Q ≠ 0 → Dp (ev P / ev Q) = raw P Q := by
  intro P Q hQ
  exact hraw_wd _ _ P Q (hden_ne _) hQ (hrep_eq (ev P / ev Q)).symm
 refine ⟨⟨Dp,?_,?_⟩,?_,?_⟩
 ·
  intro x y
  have hadd : x + y = ev (num x * den y + num y * den x) / ev (den x * den y) := by
   conv_lhs => rw [hrep_eq x,hrep_eq y]
   rw [map_add,map_mul,map_mul,map_mul]
   field_simp [hden_ne x,hden_ne y]
  rw [hadd,hDp_div _ _ (by rw [map_mul];exact mul_ne_zero (hden_ne x) (hden_ne y))]
  dsimp [Dp,raw]
  simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul]
  field_simp [hden_ne x,hden_ne y]
  ring
 ·
  intro x y
  set nx := num x
  set dx := den x
  set ny := num y
  set dy := den y
  have hdx : ev dx ≠ 0 := hden_ne x
  have hdy : ev dy ≠ 0 := hden_ne y
  have hx_eq : x = ev nx / ev dx := hrep_eq x
  have hy_eq : y = ev ny / ev dy := hrep_eq y
  have hmul : x * y = ev (nx * ny) / ev (dx * dy) := by
   rw [hx_eq,hy_eq,map_mul,map_mul];ring
  rw [hmul,hDp_div _ _ (by rw [map_mul];exact mul_ne_zero hdx hdy)]
  change raw (nx * ny) (dx * dy) = x * raw ny dy + raw nx dx * y
  rw [hx_eq,hy_eq]
  dsimp [raw]
  simp only [Derivation.leibniz,smul_eq_mul,map_mul,map_add]
  field_simp [hdx,hdy]
  ring
 ·
  intro c
  have hc : (⟨c.1,le_sfA C _ c.2⟩ : M) = ev (MvPolynomial.C c) / ev 1 := by
   apply Subtype.ext;simp [ev];rfl
  change Dp ⟨c.1,le_sfA C _ c.2⟩ = 0
  rw [hc,hDp_div _ _ (by simp)]
  simp [raw]
 ·
  intro q
  have hq : (⟨t q,sub_sfA C _ ⟨q,rfl⟩⟩ : M) = ev (MvPolynomial.X q) / ev 1 := by
   apply Subtype.ext;simp [ev,tM]
  change (Dp ⟨t q,sub_sfA C _ ⟨q,rfl⟩⟩).1 = if p = q then 1 else 0
  rw [hq,hDp_div _ _ (by simp)]
  simp only [raw,MvPolynomial.pderiv_X,Pi.single_apply,map_one,mul_one,
   MvPolynomial.pderiv_one,map_zero,mul_zero,sub_zero,one_pow,div_one]
  by_cases h : p = q
  · subst h;simp
  · simp [h,Ne.symm h]
lemma exists_deriv_ratfunc (F : Subfield L) (T : L)
  (hT : ∀ P : Polynomial F,Polynomial.eval₂ F.subtype T P = 0 → P = 0) :
  ∃ DT : FDeriv (sfA F {T}),
   (∀ f : F,DT ⟨f.1,le_sfA F {T} f.2⟩ = 0) ∧
   (DT ⟨T,sub_sfA F {T} (Set.mem_singleton T)⟩).1 = 1 ∧
   ∀ P Q : Polynomial F,Polynomial.eval₂ F.subtype T Q ≠ 0 →
    (DT ⟨Polynomial.eval₂ F.subtype T P / Polynomial.eval₂ F.subtype T Q,
     div_mem (by
      have : Polynomial.eval₂ F.subtype T P =
        ((Polynomial.eval₂ (Subfield.inclusion (le_sfA F {T}))
         (⟨T,sub_sfA F {T} (Set.mem_singleton T)⟩ : sfA F {T}) P :
          sfA F {T}) : L) :=
       (coe_eval₂_inclusion (le_sfA F {T})
        ⟨T,sub_sfA F {T} (Set.mem_singleton T)⟩ P).symm
      rw [this];exact SetLike.coe_mem _)
     (by
      have : Polynomial.eval₂ F.subtype T Q =
        ((Polynomial.eval₂ (Subfield.inclusion (le_sfA F {T}))
         (⟨T,sub_sfA F {T} (Set.mem_singleton T)⟩ : sfA F {T}) Q :
          sfA F {T}) : L) :=
       (coe_eval₂_inclusion (le_sfA F {T})
        ⟨T,sub_sfA F {T} (Set.mem_singleton T)⟩ Q).symm
      rw [this];exact SetLike.coe_mem _)⟩).1 =
    (Polynomial.eval₂ F.subtype T P.derivative * Polynomial.eval₂ F.subtype T Q -
     Polynomial.eval₂ F.subtype T P * Polynomial.eval₂ F.subtype T Q.derivative) /
     (Polynomial.eval₂ F.subtype T Q) ^ 2 := by
 classical
 let E := sfA F {T}
 let TE : E := ⟨T,sub_sfA F {T} (Set.mem_singleton T)⟩
 let ev : Polynomial F →+* E :=
  Polynomial.eval₂RingHom (Subfield.inclusion (le_sfA F {T})) TE
 have hev_val : ∀ P,(ev P).1 = Polynomial.eval₂ F.subtype T P := fun P =>
  coe_eval₂_inclusion (le_sfA F {T}) TE P
 have hev_inj : Function.Injective ev := by
  intro P₁ P₂ h
  have hsub : Polynomial.eval₂ F.subtype T (P₁ - P₂) = 0 := by
   rw [← hev_val,map_sub,h,sub_self,ZeroMemClass.coe_zero]
  exact sub_eq_zero.1 (hT _ hsub)
 have hrep : ∀ x : E,∃ pq : Polynomial F × Polynomial F,
   ev pq.2 ≠ 0 ∧ x = ev pq.1 / ev pq.2 := by
  intro x
  rcases mem_subfieldAdjoin_singleton_rat F T x.2 with ⟨P,Q,hQ,hx⟩
  refine ⟨(P,Q),?_,Subtype.ext ?_⟩
  · intro h0;apply hQ;rw [← hev_val,h0];rfl
  · simpa [hev_val] using hx
 let num : E → Polynomial F := fun x => (Classical.choose (hrep x)).1
 let den : E → Polynomial F := fun x => (Classical.choose (hrep x)).2
 have hden_ne : ∀ x : E,ev (den x) ≠ 0 := fun x => (Classical.choose_spec (hrep x)).1
 have hrep_eq : ∀ x : E,x = ev (num x) / ev (den x) := fun x => (Classical.choose_spec (hrep x)).2
 let raw : Polynomial F → Polynomial F → E := fun P Q =>
  (ev P.derivative * ev Q - ev P * ev Q.derivative) / (ev Q) ^ 2
 have hraw_wd : ∀ P₁ Q₁ P₂ Q₂,ev Q₁ ≠ 0 → ev Q₂ ≠ 0 →
   ev P₁ / ev Q₁ = ev P₂ / ev Q₂ → raw P₁ Q₁ = raw P₂ Q₂ := by
  intro P₁ Q₁ P₂ Q₂ hQ₁ hQ₂ heq
  have hmul : ev P₁ * ev Q₂ = ev P₂ * ev Q₁ := (div_eq_div_iff hQ₁ hQ₂).1 heq
  have hcross : P₁ * Q₂ = P₂ * Q₁ := hev_inj (by rw [map_mul,map_mul,hmul])
  have hdp := congrArg Polynomial.derivative hcross
  simp only [Polynomial.derivative_mul] at hdp
  have hev_dp := congrArg ev hdp
  simp only [map_add,map_mul] at hev_dp
  dsimp [raw]
  rw [div_eq_div_iff (pow_ne_zero 2 hQ₁) (pow_ne_zero 2 hQ₂)]
  have hcalc : (ev P₁.derivative * ev Q₁ - ev P₁ * ev Q₁.derivative) * ev Q₂ ^ 2 -
    (ev P₂.derivative * ev Q₂ - ev P₂ * ev Q₂.derivative) * ev Q₁ ^ 2 =
    (ev P₁.derivative * ev Q₂ + ev P₁ * ev Q₂.derivative -
     (ev P₂.derivative * ev Q₁ + ev P₂ * ev Q₁.derivative)) * (ev Q₁ * ev Q₂) -
    (ev P₁ * ev Q₂ - ev P₂ * ev Q₁) * (ev Q₂ * ev Q₁.derivative + ev Q₁ * ev Q₂.derivative) := by
   ring
  apply sub_eq_zero.1
  rw [hcalc,hev_dp,sub_self,zero_mul,hmul,sub_self,zero_mul,sub_self]
 let DT : E → E := fun x => raw (num x) (den x)
 have hDT_div : ∀ P Q,ev Q ≠ 0 → DT (ev P / ev Q) = raw P Q := by
  intro P Q hQ
  exact hraw_wd _ _ P Q (hden_ne _) hQ (hrep_eq (ev P / ev Q)).symm
 refine ⟨⟨DT,?_,?_⟩,?_,?_,?_⟩
 ·
  intro x y
  have hadd : x + y = ev (num x * den y + num y * den x) / ev (den x * den y) := by
   conv_lhs => rw [hrep_eq x,hrep_eq y]
   rw [map_add,map_mul,map_mul,map_mul]
   field_simp [hden_ne x,hden_ne y]
  rw [hadd,hDT_div _ _ (by rw [map_mul];exact mul_ne_zero (hden_ne x) (hden_ne y))]
  dsimp [DT,raw]
  simp only [Polynomial.derivative_mul,map_add,map_mul]
  field_simp [hden_ne x,hden_ne y]
  ring
 ·
  intro x y
  set nx := num x
  set dx := den x
  set ny := num y
  set dy := den y
  have hdx : ev dx ≠ 0 := hden_ne x
  have hdy : ev dy ≠ 0 := hden_ne y
  have hx_eq : x = ev nx / ev dx := hrep_eq x
  have hy_eq : y = ev ny / ev dy := hrep_eq y
  have hmul : x * y = ev (nx * ny) / ev (dx * dy) := by
   rw [hx_eq,hy_eq,map_mul,map_mul];ring
  rw [hmul,hDT_div _ _ (by rw [map_mul];exact mul_ne_zero hdx hdy)]
  change raw (nx * ny) (dx * dy) = x * raw ny dy + raw nx dx * y
  rw [hx_eq,hy_eq]
  dsimp [raw]
  simp only [Polynomial.derivative_mul,map_mul,map_add]
  field_simp [hdx,hdy]
  ring
 ·
  intro f
  have hf : (⟨f.1,le_sfA F {T} f.2⟩ : E) = ev (Polynomial.C f) / ev 1 := by
   apply Subtype.ext;simp [ev];rfl
  change DT ⟨f.1,le_sfA F {T} f.2⟩ = 0
  rw [hf,hDT_div _ _ (by simp)]
  simp [raw]
 ·
  have hTeq : TE = ev Polynomial.X / ev 1 := by
   apply Subtype.ext;simp [ev,TE]
  change (DT TE).1 = 1
  rw [hTeq,hDT_div _ _ (by simp)]
  simp [raw]
 ·
  intro P Q hQ
  have hQev : ev Q ≠ 0 := by
   intro h0;apply hQ;rw [← hev_val,h0];rfl
  have heq : (⟨Polynomial.eval₂ F.subtype T P / Polynomial.eval₂ F.subtype T Q,
    div_mem (by rw [← hev_val P];exact (ev P).2)
     (by rw [← hev_val Q];exact (ev Q).2)⟩ : E) = ev P / ev Q := by
   apply Subtype.ext
   simp [hev_val]
  change (DT _).1 = _
  rw [heq,hDT_div P Q hQev]
  simp [raw,hev_val]
lemma cartan_lemma {K L : Type*} [Field K] [Field L] (inc : K →+* L)
  {k r : ℕ} (ω v : Fin k → Fin r → K)
  (hω_ind : LinearIndependent K ω)
  (hwedge : ∀ p q : Fin r,∑ j : Fin k,(v j p * ω j q - v j q * ω j p) = 0)
  (u : Fin r → L)
  (horth : ∀ j : Fin k,∑ p : Fin r,u p * inc (ω j p) = 0) :
  ∀ i : Fin k,∑ p : Fin r,u p * inc (v i p) = 0 := by
 let f : (Fin k → K) →ₗ[K] (Fin r → K) :=
  {
   toFun := fun c q => ∑ j : Fin k,c j * ω j q
   map_add' := fun c₁ c₂ => by ext q;simp [add_mul,Finset.sum_add_distrib]
   map_smul' := fun a c => by ext q;simp [Finset.mul_sum,mul_assoc] }
 have hker : LinearMap.ker f = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro c hc
  have hlin : ∑ j : Fin k,c j • ω j = 0 := by
   ext q
   have hq := congrFun (LinearMap.mem_ker.1 hc) q
   simpa [f,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hq
  ext j
  exact Fintype.linearIndependent_iff.1 hω_ind c hlin j
 rcases LinearMap.exists_leftInverse_of_injective f hker with ⟨g,hg⟩
 let w : Fin k → Fin r → K := fun i q => g (Pi.single q 1) i
 have hdual : ∀ i j : Fin k,∑ q : Fin r,w i q * ω j q = if i = j then 1 else 0 := by
  intro i j
  have hωj : ω j = ∑ q : Fin r,ω j q • Pi.single q (1 : K) := by
   ext q;simp [Finset.sum_apply,Pi.single_apply]
  have hfj : f (Pi.single j 1) = ω j := by
   ext q;simp [f,Pi.single_apply]
  have hgi : g (ω j) i = if i = j then 1 else 0 := by
   rw [← hfj]
   have := congrFun (LinearMap.congr_fun hg (Pi.single j 1)) i
   simpa [Pi.single_apply] using this
  rw [← hgi]
  conv_rhs => rw [hωj]
  rw [map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,w]
  refine Finset.sum_congr rfl fun q _ => mul_comm _ _
 intro i
 have hvi : ∀ p : Fin r,v i p = ∑ j : Fin k,(∑ q : Fin r,w i q * v j q) * ω j p := by
  intro p
  have hsum : ∑ q : Fin r,w i q * ∑ j : Fin k,(v j p * ω j q - v j q * ω j p) = 0 := by
   simp [hwedge]
  have h1 : ∑ j : Fin k,(v j p * ∑ q : Fin r,w i q * ω j q) -
    ∑ j : Fin k,((∑ q : Fin r,w i q * v j q) * ω j p) = 0 := by
   rw [← hsum]
   calc ∑ j : Fin k,(v j p * ∑ q : Fin r,w i q * ω j q) -
         ∑ j : Fin k,((∑ q : Fin r,w i q * v j q) * ω j p)
       = ∑ j : Fin k,(v j p * ∑ q : Fin r,w i q * ω j q -
           (∑ q : Fin r,w i q * v j q) * ω j p) := by
           rw [Finset.sum_sub_distrib]
     _ = ∑ j : Fin k,∑ q : Fin r,w i q * (v j p * ω j q - v j q * ω j p) := by
           refine Finset.sum_congr rfl fun j _ => ?_
           rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
           refine Finset.sum_congr rfl fun q _ => by ring
     _ = ∑ q : Fin r,∑ j : Fin k,w i q * (v j p * ω j q - v j q * ω j p) := Finset.sum_comm
     _ = ∑ q : Fin r,w i q * ∑ j : Fin k,(v j p * ω j q - v j q * ω j p) := by
           refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
  have h2 : ∑ j : Fin k,v j p * ∑ q : Fin r,w i q * ω j q = v i p := by
   simp [hdual]
  rw [h2] at h1
  exact sub_eq_zero.1 h1
 calc ∑ p : Fin r,u p * inc (v i p)
     = ∑ p : Fin r,u p * inc (∑ j : Fin k,(∑ q : Fin r,w i q * v j q) * ω j p) := by
         refine Finset.sum_congr rfl fun p _ => by rw [hvi p]
   _ = ∑ p : Fin r,∑ j : Fin k,u p * (inc (∑ q : Fin r,w i q * v j q) * inc (ω j p)) := by
         refine Finset.sum_congr rfl fun p _ => ?_
         rw [map_sum,Finset.mul_sum]
         refine Finset.sum_congr rfl fun j _ => by rw [map_mul]
   _ = ∑ j : Fin k,∑ p : Fin r,inc (∑ q : Fin r,w i q * v j q) * (u p * inc (ω j p)) := by
         rw [Finset.sum_comm]
         refine Finset.sum_congr rfl fun j _ =>
           Finset.sum_congr rfl fun p _ => by ring
   _ = ∑ j : Fin k,inc (∑ q : Fin r,w i q * v j q) * ∑ p : Fin r,u p * inc (ω j p) := by
         refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
   _ = 0 := by simp [horth]
end PureTranscendental
section MatrixTraceNorm
lemma deriv_det_eq_trace {E : Type*} [Field E] (D : FDeriv E) {d : ℕ}
  (A Ainv : Matrix (Fin d) (Fin d) E) (hAA : A * Ainv = 1) (hAinvA : Ainv * A = 1) :
  let Ad : Matrix (Fin d) (Fin d) E := Matrix.of fun i j => D (A i j)
  D A.det = A.det * Matrix.trace (Ainv * Ad) := by
 intro Ad
 have hdet_deriv : D A.det = ∑ k : Fin d,(A.updateCol k (fun i => D (A i k))).det := by
  simp only [Matrix.det_apply]
  rw [D.map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin d),
    D (Equiv.Perm.sign σ • ∏ i : Fin d,A (σ i) i) =
     ∑ k : Fin d,Equiv.Perm.sign σ • ∏ i : Fin d,
      (A.updateCol k (fun r => D (A r k))) (σ i) i := by
   intro σ
   rw [Units.smul_def,zsmul_eq_mul,D.map_mul,D.map_intCast,zero_mul,add_zero,
    D.map_prod,Finset.mul_sum]
   refine Finset.sum_congr rfl fun k _ => ?_
   rw [Units.smul_def,zsmul_eq_mul]
   congr 1
   rw [← Finset.mul_prod_erase Finset.univ (fun i => (A.updateCol k (fun r => D (A r k))) (σ i) i)
    (Finset.mem_univ k)]
   congr 1
   · simp [Matrix.updateCol_self]
   ·
    refine Finset.prod_congr rfl fun i hi => ?_
    have hik : i ≠ k := (Finset.mem_erase.1 hi).1
    simp [Matrix.updateCol_ne hik]
  calc ∑ σ : Equiv.Perm (Fin d),D (Equiv.Perm.sign σ • ∏ i : Fin d,A (σ i) i)
      = ∑ σ : Equiv.Perm (Fin d),∑ k : Fin d,
          Equiv.Perm.sign σ • ∏ i : Fin d,(A.updateCol k (fun r => D (A r k))) (σ i) i :=
        Finset.sum_congr rfl fun σ _ => hterm σ
    _ = ∑ k : Fin d,∑ σ : Equiv.Perm (Fin d),
          Equiv.Perm.sign σ • ∏ i : Fin d,(A.updateCol k (fun r => D (A r k))) (σ i) i :=
        Finset.sum_comm
 have hcol_det : ∀ k : Fin d,
   (Ainv * A.updateCol k (fun i => D (A i k))).det = (Ainv * Ad) k k := by
  intro k
  let M := Ainv * A.updateCol k (fun i => D (A i k))
  have hM_ne : ∀ i j,j ≠ k → M i j = (1 : Matrix (Fin d) (Fin d) E) i j := by
   intro i j hjk
   have h1 : M i j = (Ainv * A) i j := by
    simp only [M,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [Matrix.updateCol_ne hjk]
   rw [h1,hAinvA]
  have hM_eq : ∀ i,M i k = (Ainv * Ad) i k := by
   intro i
   simp only [M,Ad,Matrix.mul_apply]
   refine Finset.sum_congr rfl fun l _ => by simp [Matrix.updateCol_self]
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
  ·
   simp only [map_one,one_smul,Equiv.Perm.coe_one,id_eq]
   rw [← Finset.mul_prod_erase Finset.univ (fun j => M j j) (Finset.mem_univ k)]
   have hprod1 : ∏ j ∈ Finset.univ.erase k,M j j = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    rw [hM_ne j j (Finset.mem_erase.1 hj).1]
    simp [Matrix.one_apply_eq]
   rw [hprod1,mul_one,hM_eq]
  ·
   intro σ _ hσ
   have hex : ∃ j : Fin d,j ≠ k ∧ σ j ≠ j := by
    by_contra hall
    push Not at hall
    apply hσ
    refine Equiv.ext fun x => ?_
    change σ x = x
    by_cases hxk : x = k
    ·
     subst hxk
     by_contra hne
     have hfx := hall (σ x) hne
     exact hne (σ.injective hfx)
    · exact hall x hxk
   rcases hex with ⟨j,hjk,hσj⟩
   have hzero : M (σ j) j = 0 := by
    rw [hM_ne (σ j) j hjk,Matrix.one_apply_ne hσj]
   have hprod0 : ∏ i : Fin d,M (σ i) i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hzero
   rw [hprod0,smul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
 rw [hdet_deriv,Matrix.trace,Finset.mul_sum]
 refine Finset.sum_congr rfl fun k _ => ?_
 have hmul : A.det * (Ainv * A.updateCol k (fun i => D (A i k))).det =
   (A.updateCol k (fun i => D (A i k))).det := by
  rw [← Matrix.det_mul,← Matrix.mul_assoc,hAA,Matrix.one_mul]
 rw [Matrix.diag_apply,← hcol_det k,hmul]
lemma deriv_trace_and_norm {L : Type*} [Field L] {E K : Subfield L} (hEK : E ≤ K)
  (DE : FDeriv E) (DK : FDeriv K)
  (hExt : ∀ e : E,(DK ⟨e.1,hEK e.2⟩).1 = (DE e).1)
  [Algebra E K] (hAlg : algebraMap E K = Subfield.inclusion hEK)
  [Module.Finite E K] :
  (∀ x : K,DE (Algebra.trace E K x) = Algebra.trace E K (DK x)) ∧
  (∀ x : K,x ≠ 0 → DE (Algebra.norm E x) = Algebra.norm E x * Algebra.trace E K (DK x * x⁻¹)) ∧
  (∃ d : ℕ,1 ≤ d ∧ ∀ e : E,Algebra.norm E (algebraMap E K e) = e ^ d) := by
 classical
 let d := Module.finrank E K
 let b : Module.Basis (Fin d) E K := Module.finBasis E K
 let M : K → Matrix (Fin d) (Fin d) E := fun x => Algebra.leftMulMatrix b x
 let C : Matrix (Fin d) (Fin d) E := Matrix.of fun i j => b.repr (DK (b j)) i
 have hExt' : ∀ e : E,DK (algebraMap E K e) = algebraMap E K (DE e) := fun e => by
  apply Subtype.ext
  rw [hAlg]
  exact hExt e
 have hDK_smul : ∀ (e : E) (y : K),DK (e • y) = DE e • y + e • DK y := by
  intro e y
  rw [Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,DK.map_mul,hExt' e]
  ring
 have hM_apply : ∀ (x : K) (i j : Fin d),M x i j = b.repr (x * b j) i := fun x i j => by
  dsimp [M]
  rw [Algebra.leftMulMatrix_eq_repr_mul]
 have hcomm_mat : ∀ x : K,
   Matrix.of (fun i j => DE (M x i j)) = M (DK x) + M x * C - C * M x := by
  intro x
  refine Matrix.ext fun i j => ?_
  have hxb : x * b j = ∑ k : Fin d,M x k j • b k := by
   have hrepr := (b.sum_repr (x * b j)).symm
   convert hrepr using 1
   refine Finset.sum_congr rfl fun k _ => by rw [hM_apply]
  have hDK_b : ∀ k : Fin d,DK (b k) = ∑ l : Fin d,C l k • b l := by
   intro k
   exact (b.sum_repr (DK (b k))).symm
  have hlhs : DK (x * b j) = ∑ l : Fin d,(M (DK x) + M x * C) l j • b l := by
   rw [DK.map_mul,hDK_b j,Finset.mul_sum]
   have h1 : DK x * b j = ∑ l : Fin d,M (DK x) l j • b l := by
    have hrepr := (b.sum_repr (DK x * b j)).symm
    convert hrepr using 1
    refine Finset.sum_congr rfl fun l _ => by rw [hM_apply]
   have h2 : ∑ k : Fin d,x * (C k j • b k) = ∑ l : Fin d,(M x * C) l j • b l := by
    calc ∑ k : Fin d,x * (C k j • b k)
        = ∑ k : Fin d,C k j • (x * b k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Algebra.smul_def,Algebra.smul_def];ring
      _ = ∑ k : Fin d,C k j • ∑ l : Fin d,M x l k • b l := by
            refine Finset.sum_congr rfl fun k _ => by
              congr 1
              have hrepr := (b.sum_repr (x * b k)).symm
              convert hrepr using 1
              refine Finset.sum_congr rfl fun l _ => by rw [hM_apply]
      _ = ∑ l : Fin d,(∑ k : Fin d,M x l k * C k j) • b l := by
            simp_rw [Finset.smul_sum,smul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun k _ => by rw [mul_comm]
      _ = ∑ l : Fin d,(M x * C) l j • b l := by
            refine Finset.sum_congr rfl fun l _ => by simp [Matrix.mul_apply]
   rw [h1,h2,← Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun l _ => by
    rw [← add_smul,Matrix.add_apply,add_comm]
  have hrhs : DK (∑ k : Fin d,M x k j • b k) =
    ∑ l : Fin d,(DE (M x l j) + (C * M x) l j) • b l := by
   rw [DK.map_sum]
   simp_rw [hDK_smul,Finset.sum_add_distrib,hDK_b,Finset.smul_sum,smul_smul]
   rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k l => (M x k j * C l k) • b l)]
   rw [← Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun l _ => ?_
   rw [add_smul]
   congr 1
   rw [Matrix.mul_apply,Finset.sum_smul]
   refine Finset.sum_congr rfl fun k _ => by rw [mul_comm]
  have heq := hlhs.symm.trans ((congrArg DK hxb).trans hrhs)
  have hcoeff := congrArg (fun v => b.repr v i) heq
  simp only [map_sum,map_smul,Finsupp.coe_finsetSum,Finsupp.coe_smul,Finset.sum_apply,
   Pi.smul_apply,smul_eq_mul,Module.Basis.repr_self,Finsupp.single_apply,mul_ite,mul_one,
   mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at hcoeff
  simp only [Matrix.of_apply,Matrix.sub_apply]
  exact eq_sub_of_add_eq hcoeff.symm
 refine ⟨?_,?_,?_⟩
 ·
  intro x
  rw [Algebra.trace_eq_matrix_trace b x,Algebra.trace_eq_matrix_trace b (DK x)]
  change DE (Matrix.trace (M x)) = Matrix.trace (M (DK x))
  rw [Matrix.trace,DE.map_sum]
  have htr : ∑ i : Fin d,DE ((M x).diag i) = Matrix.trace (Matrix.of fun i j => DE (M x i j)) := rfl
  rw [htr,hcomm_mat x,Matrix.trace_sub,Matrix.trace_add,Matrix.trace_mul_comm (M x) C,
   add_sub_cancel_right]
 ·
  intro x hx
  rw [Algebra.norm_eq_matrix_det b x,Algebra.trace_eq_matrix_trace b (DK x * x⁻¹)]
  change DE (M x).det = (M x).det * Matrix.trace (M (DK x * x⁻¹))
  have hMM : M x * M x⁻¹ = 1 := by
   dsimp [M];rw [← map_mul,mul_inv_cancel₀ hx,map_one]
  have hMMinv : M x⁻¹ * M x = 1 := by
   dsimp [M];rw [← map_mul,inv_mul_cancel₀ hx,map_one]
  rw [deriv_det_eq_trace DE (M x) (M x⁻¹) hMM hMMinv,hcomm_mat x]
  congr 1
  rw [Matrix.mul_sub,Matrix.mul_add,Matrix.trace_sub,Matrix.trace_add]
  have h1 : Matrix.trace (M x⁻¹ * M (DK x)) = Matrix.trace (M (DK x * x⁻¹)) := by
   dsimp [M];rw [← map_mul,mul_comm]
  have h2 : Matrix.trace (M x⁻¹ * (M x * C)) = Matrix.trace C := by
   rw [← Matrix.mul_assoc,hMMinv,Matrix.one_mul]
  have h3 : Matrix.trace (M x⁻¹ * (C * M x)) = Matrix.trace C := by
   rw [← Matrix.mul_assoc,Matrix.trace_mul_comm (M x⁻¹ * C) (M x),← Matrix.mul_assoc,
    hMM,Matrix.one_mul]
  rw [h1,h2,h3,add_sub_cancel_right]
 ·
  refine ⟨d,?_,?_⟩
  · exact Module.finrank_pos
  ·
   intro e
   rw [Algebra.norm_eq_matrix_det b (algebraMap E K e)]
   have hMe : Algebra.leftMulMatrix b (algebraMap E K e) = e • (1 : Matrix (Fin d) (Fin d) E) := by
    refine Matrix.ext fun i j => ?_
    rw [Algebra.leftMulMatrix_eq_repr_mul,← Algebra.smul_def,map_smul,
     Finsupp.coe_smul,Pi.smul_apply,Module.Basis.repr_self,Finsupp.single_apply,
     Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,smul_eq_mul]
    by_cases hij : i = j
    · subst hij;simp
    · simp [hij,Ne.symm hij]
   rw [hMe,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin]
end MatrixTraceNorm
section PowerSeriesResidue
lemma coeff_d_X_mul_deriv_sub {F : Type*} [Field F] (p : PowerSeries F) (d : ℕ) :
  PowerSeries.coeff d (PowerSeries.X * PowerSeries.derivative F p - (d : F) • p) = 0 := by
 rw [map_sub,map_smul,smul_eq_mul]
 cases d with
 | zero =>
   simp [PowerSeries.coeff_zero_X_mul]
 | succ k =>
   rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative]
   push_cast
   ring
lemma poly_toPowerSeries_factor {F : Type*} [Field F] {P : Polynomial F} (hP : P ≠ 0) :
  ∃ (u : (PowerSeries F)ˣ),
   Polynomial.coeToPowerSeries.ringHom P =
    PowerSeries.X ^ P.natTrailingDegree * (u : PowerSeries F) := by
 let k := P.natTrailingDegree
 have hdvd : Polynomial.X ^ k ∣ P :=
  Polynomial.X_pow_dvd_iff.2 fun i hi => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi
 rcases hdvd with ⟨R,hR⟩
 have hR0 : R.coeff 0 ≠ 0 := by
  have hc := congrArg (fun f => f.coeff k) hR
  rw [Polynomial.coeff_X_pow_mul'] at hc
  simp only [le_refl,↓reduceIte,tsub_self] at hc
  rw [← hc]
  exact Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hP
 have hu : IsUnit (Polynomial.coeToPowerSeries.ringHom R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,← PowerSeries.coeff_zero_eq_constantCoeff]
  change IsUnit (PowerSeries.coeff 0 (R : PowerSeries F))
  rw [Polynomial.coeff_coe]
  exact isUnit_iff_ne_zero.2 hR0
 refine ⟨hu.unit,?_⟩
 have hcoe := congrArg (Polynomial.coeToPowerSeries.ringHom (R := F)) hR
 rw [map_mul,map_pow] at hcoe
 have hX : Polynomial.coeToPowerSeries.ringHom (Polynomial.X : Polynomial F) = PowerSeries.X :=
  Polynomial.coe_X
 rw [hX] at hcoe
 exact hcoe
lemma ps_quot_deriv_eq {F : Type*} [Field F] (p : PowerSeries F) (u : (PowerSeries F)ˣ) (d : ℕ) :
  let ι : PowerSeries F →+* FractionRing (PowerSeries F) := algebraMap _ _
  (ι (PowerSeries.derivative F (p * (u : PowerSeries F))) * ι (PowerSeries.X ^ d * (u : PowerSeries F)) -
   ι (p * (u : PowerSeries F)) * ι (PowerSeries.derivative F (PowerSeries.X ^ d * (u : PowerSeries F)))) /
   (ι (PowerSeries.X ^ d * (u : PowerSeries F))) ^ 2 =
  ι (PowerSeries.X * PowerSeries.derivative F p - (d : F) • p) / ι (PowerSeries.X ^ (d + 1)) := by
 intro ι
 have hι_inj : Function.Injective ι := IsFractionRing.injective (PowerSeries F) _
 have hX_ne : ι PowerSeries.X ≠ 0 := by
  intro h0
  have hX0 : (PowerSeries.X : PowerSeries F) = 0 := hι_inj (by simpa using h0)
  have hc := congrArg (PowerSeries.coeff 1) hX0
  simp at hc
 have hu_ne : ι (u : PowerSeries F) ≠ 0 := fun h0 => u.ne_zero (hι_inj (by simpa using h0))
 have hXd_ne : ι (PowerSeries.X ^ d) ≠ 0 := by rw [map_pow];exact pow_ne_zero d hX_ne
 have hX1_ne : ι (PowerSeries.X ^ (d + 1)) ≠ 0 := by rw [map_pow];exact pow_ne_zero (d + 1) hX_ne
 simp only [Derivation.leibniz,smul_eq_mul,PowerSeries.derivative_pow,PowerSeries.derivative_X,mul_one]
 rw [div_eq_div_iff (pow_ne_zero 2 (by rw [map_mul];exact mul_ne_zero hXd_ne hu_ne)) hX1_ne]
 cases d with
 | zero =>
   simp only [pow_zero,zero_add,pow_one,one_mul,Nat.cast_zero,zero_smul,sub_zero,
    map_zero,map_add,map_mul]
   ring
 | succ k =>
   simp only [Nat.add_sub_cancel,map_add,map_mul,map_sub,map_pow,Algebra.smul_def,map_natCast]
   push_cast
   rw [pow_succ,pow_succ]
   ring
lemma ps_logDeriv_X_pow_mul {F : Type*} [Field F] (n : ℕ) (w : (PowerSeries F)ˣ) :
  let ι : PowerSeries F →+* FractionRing (PowerSeries F) := algebraMap _ _
  ι (PowerSeries.derivative F (PowerSeries.X ^ n * (w : PowerSeries F))) /
   ι (PowerSeries.X ^ n * (w : PowerSeries F)) =
   (n : FractionRing (PowerSeries F)) / ι PowerSeries.X +
    ι (PowerSeries.derivative F (w : PowerSeries F) * ((w⁻¹ : (PowerSeries F)ˣ) : PowerSeries F)) := by
 intro ι
 have hι_inj : Function.Injective ι := IsFractionRing.injective (PowerSeries F) _
 have hX_ne : ι PowerSeries.X ≠ 0 := by
  intro h0
  have hX0 : (PowerSeries.X : PowerSeries F) = 0 := hι_inj (by simpa using h0)
  have hc := congrArg (PowerSeries.coeff 1) hX0
  simp at hc
 have hw_ne : ι (w : PowerSeries F) ≠ 0 := fun h0 => w.ne_zero (hι_inj (by simpa using h0))
 have hwinv : ι ((w⁻¹ : (PowerSeries F)ˣ) : PowerSeries F) = (ι (w : PowerSeries F))⁻¹ := by
  apply mul_left_cancel₀ hw_ne
  rw [← map_mul,Units.mul_inv,map_one,mul_inv_cancel₀ hw_ne]
 rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_pow,
  PowerSeries.derivative_X,mul_one]
 simp only [map_add,map_mul,map_pow,hwinv,map_natCast]
 cases n with
 | zero =>
   simp only [pow_zero,Nat.cast_zero,zero_mul,one_mul,zero_div,zero_add,mul_zero,add_zero]
   rw [div_eq_mul_inv]
 | succ n' =>
   simp only [Nat.add_sub_cancel]
   have hden1 : ι PowerSeries.X ^ (n' + 1) * ι (w : PowerSeries F) ≠ 0 :=
    mul_ne_zero (pow_ne_zero (n' + 1) hX_ne) hw_ne
   rw [div_eq_iff hden1,add_mul,div_mul_eq_mul_div,mul_assoc,pow_succ]
   have hcancel : (n' + 1 : FractionRing (PowerSeries F)) *
      (ι PowerSeries.X ^ n' * ι PowerSeries.X * ι (w : PowerSeries F)) / ι PowerSeries.X =
     (n' + 1 : FractionRing (PowerSeries F)) * ι PowerSeries.X ^ n' * ι (w : PowerSeries F) := by
    rw [show (n' + 1 : FractionRing (PowerSeries F)) *
      (ι PowerSeries.X ^ n' * ι PowerSeries.X * ι (w : PowerSeries F)) =
      ((n' + 1 : FractionRing (PowerSeries F)) * ι PowerSeries.X ^ n' *
       ι (w : PowerSeries F)) * ι PowerSeries.X by ring]
    exact mul_div_cancel_right₀ _ hX_ne
   have hcast : ((n' + 1 : ℕ) : FractionRing (PowerSeries F)) = (n' + 1 : FractionRing (PowerSeries F)) := by
    push_cast;rfl
   rw [hcast,hcancel]
   have hwinv_mul : (ι (w : PowerSeries F))⁻¹ * (ι PowerSeries.X ^ n' * ι PowerSeries.X * ι (w : PowerSeries F)) =
     ι PowerSeries.X ^ n' * ι PowerSeries.X := by
    rw [show (ι (w : PowerSeries F))⁻¹ * (ι PowerSeries.X ^ n' * ι PowerSeries.X * ι (w : PowerSeries F)) =
      ((ι (w : PowerSeries F))⁻¹ * ι (w : PowerSeries F)) * (ι PowerSeries.X ^ n' * ι PowerSeries.X) by ring,
     inv_mul_cancel₀ hw_ne,one_mul]
   rw [mul_assoc,hwinv_mul]
   ring
lemma ratfunc_residue_contradiction {L : Type*} [Field L] [CharZero L]
  (F : Subfield L) (T : L)
  (hT : ∀ P : Polynomial F,Polynomial.eval₂ F.subtype T P = 0 → P = 0)
  (DT : FDeriv (sfA F {T}))
  (hDT_rat : ∀ P Q : Polynomial F,Polynomial.eval₂ F.subtype T Q ≠ 0 →
   (DT ⟨Polynomial.eval₂ F.subtype T P / Polynomial.eval₂ F.subtype T Q,
    div_mem (by
     have : Polynomial.eval₂ F.subtype T P =
       ((Polynomial.eval₂ (Subfield.inclusion (le_sfA F {T}))
        (⟨T,sub_sfA F {T} (Set.mem_singleton T)⟩ : sfA F {T}) P :
         sfA F {T}) : L) :=
      (coe_eval₂_inclusion (le_sfA F {T})
       ⟨T,sub_sfA F {T} (Set.mem_singleton T)⟩ P).symm
     rw [this];exact SetLike.coe_mem _)
    (by
     have : Polynomial.eval₂ F.subtype T Q =
       ((Polynomial.eval₂ (Subfield.inclusion (le_sfA F {T}))
        (⟨T,sub_sfA F {T} (Set.mem_singleton T)⟩ : sfA F {T}) Q :
         sfA F {T}) : L) :=
      (coe_eval₂_inclusion (le_sfA F {T})
       ⟨T,sub_sfA F {T} (Set.mem_singleton T)⟩ Q).symm
     rw [this];exact SetLike.coe_mem _)⟩).1 =
   (Polynomial.eval₂ F.subtype T P.derivative * Polynomial.eval₂ F.subtype T Q -
    Polynomial.eval₂ F.subtype T P * Polynomial.eval₂ F.subtype T Q.derivative) /
    (Polynomial.eval₂ F.subtype T Q) ^ 2)
  (r : sfA F {T})
  {m : ℕ} (u : Fin m → F)
  (hu_ind : ∀ q : Fin m → ℚ,∑ a,(q a : F) * u a = 0 → ∀ a,q a = 0)
  (g : Fin m → sfA F {T})
  (hg_ne : ∀ a,g a ≠ 0)
  (a₀ : Fin m) (degPos : ℕ) (hdeg : 1 ≤ degPos)
  (hg0 : (g a₀).1 = T ^ degPos)
  (heq : DT r = ∑ a : Fin m,⟨(u a).1,le_sfA F {T} (u a).2⟩ * (DT (g a) / g a)) :
  False := by
 classical
 let E := sfA F {T}
 let PS := PowerSeries F
 let KPS := FractionRing PS
 let ι : PS →+* KPS := algebraMap PS KPS
 have hι_inj : Function.Injective ι := IsFractionRing.injective PS KPS
 let toPS : Polynomial F →+* PS := Polynomial.coeToPowerSeries.ringHom
 have htoPS_X : toPS Polynomial.X = PowerSeries.X := Polynomial.coe_X
 have htoPS_C : ∀ f : F,toPS (Polynomial.C f) = PowerSeries.C f := fun f => Polynomial.coe_C f
 have htoPS_inj : Function.Injective toPS := fun P Q h => by
  refine Polynomial.ext fun n => ?_
  have hc := congrArg (PowerSeries.coeff n) h
  change PowerSeries.coeff n (P : PS) = PowerSeries.coeff n (Q : PS) at hc
  rwa [Polynomial.coeff_coe,Polynomial.coeff_coe] at hc
 have htoPS_deriv : ∀ P : Polynomial F,
   toPS P.derivative = PowerSeries.derivative F (toPS P) := fun P => by
  refine PowerSeries.ext fun n => ?_
  change PowerSeries.coeff n (P.derivative : PS) =
   PowerSeries.coeff n (PowerSeries.derivative F (P : PS))
  rw [Polynomial.coeff_coe,PowerSeries.coeff_derivative,Polynomial.coeff_coe,
   Polynomial.coeff_derivative]
 let ev : Polynomial F →+* E :=
  Polynomial.eval₂RingHom (Subfield.inclusion (le_sfA F {T}))
   ⟨T,sub_sfA F {T} (Set.mem_singleton T)⟩
 have hev_val : ∀ P,(ev P).1 = Polynomial.eval₂ F.subtype T P := fun P =>
  coe_eval₂_inclusion (le_sfA F {T}) _ P
 have hev_inj : Function.Injective ev := by
  intro P₁ P₂ h
  have hsub : Polynomial.eval₂ F.subtype T (P₁ - P₂) = 0 := by
   rw [← hev_val,map_sub,h,sub_self,ZeroMemClass.coe_zero]
  exact sub_eq_zero.1 (hT _ hsub)
 have hrep : ∀ x : E,∃ pq : Polynomial F × Polynomial F,
   ev pq.2 ≠ 0 ∧ x = ev pq.1 / ev pq.2 := by
  intro x
  rcases mem_subfieldAdjoin_singleton_rat F T x.2 with ⟨P,Q,hQ,hx⟩
  refine ⟨(P,Q),?_,Subtype.ext ?_⟩
  · intro h0;apply hQ;rw [← hev_val,h0];rfl
  · simpa [hev_val] using hx
 let num : E → Polynomial F := fun x => (Classical.choose (hrep x)).1
 let den : E → Polynomial F := fun x => (Classical.choose (hrep x)).2
 have hden_ne : ∀ x : E,ev (den x) ≠ 0 := fun x => (Classical.choose_spec (hrep x)).1
 have hrep_eq : ∀ x : E,x = ev (num x) / ev (den x) := fun x => (Classical.choose_spec (hrep x)).2
 have hQ_ne_zero : ∀ Q : Polynomial F,ev Q ≠ 0 → ι (toPS Q) ≠ 0 := by
  intro Q hQ h0
  apply hQ
  have hQ0 : Q = 0 := htoPS_inj (hι_inj (by simpa using h0))
  simp [hQ0]
 let embFun : E → KPS := fun x => ι (toPS (num x)) / ι (toPS (den x))
 have hemb_wd : ∀ P₁ Q₁ P₂ Q₂,ev Q₁ ≠ 0 → ev Q₂ ≠ 0 →
   ev P₁ / ev Q₁ = ev P₂ / ev Q₂ →
   ι (toPS P₁) / ι (toPS Q₁) = ι (toPS P₂) / ι (toPS Q₂) := by
  intro P₁ Q₁ P₂ Q₂ hQ₁ hQ₂ hdiv
  have hcross : P₁ * Q₂ = P₂ * Q₁ := hev_inj (by
   rw [map_mul,map_mul]
   exact (div_eq_div_iff hQ₁ hQ₂).1 hdiv)
  rw [div_eq_div_iff (hQ_ne_zero Q₁ hQ₁) (hQ_ne_zero Q₂ hQ₂)]
  have := congrArg (fun p => ι (toPS p)) hcross
  simpa only [map_mul] using this
 have hemb_div : ∀ P Q,ev Q ≠ 0 → embFun (ev P / ev Q) = ι (toPS P) / ι (toPS Q) := by
  intro P Q hQ
  exact hemb_wd _ _ P Q (hden_ne _) hQ (hrep_eq (ev P / ev Q)).symm
 let emb : E →+* KPS :=
  {
   toFun := embFun
   map_one' := by
    have h1 : (1 : E) = ev 1 / ev 1 := by simp
    rw [h1,hemb_div 1 1 (by simp)]
    simp
   map_mul' := fun x y => by
    have hxy : x * y = ev (num x * num y) / ev (den x * den y) := by
     conv_lhs => rw [hrep_eq x,hrep_eq y]
     rw [map_mul,map_mul];ring
    rw [hxy,hemb_div _ _ (by rw [map_mul];exact mul_ne_zero (hden_ne x) (hden_ne y))]
    simp only [embFun,map_mul]
    ring
   map_zero' := by
    have h0 : (0 : E) = ev 0 / ev 1 := by simp
    rw [h0,hemb_div 0 1 (by simp)]
    simp
   map_add' := fun x y => by
    have hxy : x + y = ev (num x * den y + num y * den x) / ev (den x * den y) := by
     conv_lhs => rw [hrep_eq x,hrep_eq y]
     rw [map_add,map_mul,map_mul,map_mul]
     field_simp [hden_ne x,hden_ne y]
    rw [hxy,hemb_div _ _ (by rw [map_mul];exact mul_ne_zero (hden_ne x) (hden_ne y))]
    simp only [embFun,map_add,map_mul]
    have hx0 := hQ_ne_zero (den x) (hden_ne x)
    have hy0 := hQ_ne_zero (den y) (hden_ne y)
    rw [div_add_div _ _ hx0 hy0]
    ring }
 have hemb_F : ∀ f : F,emb ⟨f.1,le_sfA F {T} f.2⟩ = ι (PowerSeries.C f) := by
  intro f
  have hf : (⟨f.1,le_sfA F {T} f.2⟩ : E) = ev (Polynomial.C f) / ev 1 := by
   apply Subtype.ext;simp [ev];rfl
  change embFun _ = _
  rw [hf,hemb_div _ _ (by simp)]
  simp only [map_one,div_one,htoPS_C]
 have hemb_DT : ∀ P Q : Polynomial F,ev Q ≠ 0 →
   emb (DT (ev P / ev Q)) =
    (ι (PowerSeries.derivative F (toPS P)) * ι (toPS Q) -
     ι (toPS P) * ι (PowerSeries.derivative F (toPS Q))) / (ι (toPS Q)) ^ 2 := by
  intro P Q hQ
  have hQval : Polynomial.eval₂ F.subtype T Q ≠ 0 := by
   intro h0;apply hQ;apply Subtype.ext;rw [hev_val];exact h0
  have hDT_eq : DT (ev P / ev Q) =
    ev (P.derivative * Q - P * Q.derivative) / ev (Q ^ 2) := by
   apply Subtype.ext
   have hsub := hDT_rat P Q hQval
   have harg : (⟨Polynomial.eval₂ F.subtype T P / Polynomial.eval₂ F.subtype T Q,
     div_mem (by rw [← hev_val P];exact (ev P).2)
      (by rw [← hev_val Q];exact (ev Q).2)⟩ : E) =
     ev P / ev Q := by apply Subtype.ext;simp [hev_val]
   rw [harg] at hsub
   rw [hsub]
   simp [hev_val]
  rw [hDT_eq]
  change embFun _ = _
  rw [hemb_div _ _ (by rw [map_pow];exact pow_ne_zero 2 hQ)]
  simp only [map_sub,map_mul,map_pow,htoPS_deriv]
 have hX_ne : ι PowerSeries.X ≠ 0 := by
  intro h0
  have hX0 : (PowerSeries.X : PS) = 0 := hι_inj (by simpa using h0)
  have hc := congrArg (PowerSeries.coeff 1) hX0
  simp at hc
 let Pr := num r
 let Qr := den r
 have hQr_ev : ev Qr ≠ 0 := hden_ne r
 have hQr_ne : Qr ≠ 0 := fun h0 => hQr_ev (by simp [h0])
 rcases poly_toPowerSeries_factor hQr_ne with ⟨ur,hur⟩
 let d : ℕ := Qr.natTrailingDegree
 let p : PS := toPS Pr * ((ur⁻¹ : PSˣ) : PS)
 have hr_deriv : emb (DT r) =
   ι (PowerSeries.X * PowerSeries.derivative F p - (d : F) • p) / ι (PowerSeries.X ^ (d + 1)) := by
  rw [hrep_eq r,hemb_DT Pr Qr hQr_ev]
  have htoPr : toPS Pr = p * (ur : PS) := by
   dsimp [p];rw [mul_assoc,Units.inv_mul,mul_one]
  have htoQr : toPS Qr = PowerSeries.X ^ d * (ur : PS) := hur
  rw [htoPr,htoQr]
  exact ps_quot_deriv_eq p ur d
 have hg_log : ∀ a : Fin m,∃ (k : ℤ) (h : PS),
   emb (DT (g a) / g a) = ι (PowerSeries.C (k : F)) / ι PowerSeries.X + ι h ∧
   (a = a₀ → k = (degPos : ℤ)) := by
  intro a
  by_cases ha0 : a = a₀
  ·
   subst ha0
   refine ⟨(degPos : ℤ),0,?_,fun _ => rfl⟩
   have hga0 : g a = ev (Polynomial.X ^ degPos) / ev 1 := by
    apply Subtype.ext
    rw [hg0]
    simp [hev_val]
   rw [map_div₀,hga0,hemb_DT (Polynomial.X ^ degPos) 1 (by simp)]
   change _ / embFun _ = _
   rw [hemb_div (Polynomial.X ^ degPos) 1 (by simp)]
   simp only [map_one,mul_one,PowerSeries.derivative_one,map_zero,mul_zero,sub_zero,
    one_pow,div_one,add_zero]
   have htoX : toPS (Polynomial.X ^ degPos) = (PowerSeries.X : PS) ^ degPos := by
    rw [map_pow,htoPS_X]
   rw [htoX,PowerSeries.derivative_pow,PowerSeries.derivative_X,mul_one]
   have hXdeg : ι ((PowerSeries.X : PS) ^ degPos) ≠ 0 := by
    rw [map_pow];exact pow_ne_zero degPos hX_ne
   rw [div_eq_div_iff hXdeg hX_ne]
   have hdeg1 : degPos - 1 + 1 = degPos := Nat.sub_add_cancel hdeg
   simp only [map_mul,map_pow,Int.cast_natCast]
   have hCnat : ι (PowerSeries.C (degPos : F)) = (degPos : KPS) := by
    rw [show PowerSeries.C (degPos : F) = (degPos : PS) by simp,map_natCast]
   rw [map_natCast,hCnat]
   calc (degPos : KPS) * ι PowerSeries.X ^ (degPos - 1) * ι PowerSeries.X
       = (degPos : KPS) * (ι PowerSeries.X ^ (degPos - 1) * ι PowerSeries.X) := by ring
     _ = (degPos : KPS) * ι PowerSeries.X ^ (degPos - 1 + 1) := by rw [← pow_succ]
     _ = (degPos : KPS) * ι PowerSeries.X ^ degPos := by rw [hdeg1]
  ·
   let Pa := num (g a)
   let Qa := den (g a)
   have hQa_ev : ev Qa ≠ 0 := hden_ne (g a)
   have hQa_ne : Qa ≠ 0 := fun h0 => hQa_ev (by simp [h0])
   have hPa_ev : ev Pa ≠ 0 := by
    intro h0
    apply hg_ne a
    rw [hrep_eq (g a),h0,zero_div]
   have hPa_ne : Pa ≠ 0 := fun h0 => hPa_ev (by simp [h0])
   rcases poly_toPowerSeries_factor hPa_ne with ⟨up,hup⟩
   rcases poly_toPowerSeries_factor hQa_ne with ⟨uq,huq⟩
   let kp := Pa.natTrailingDegree
   let kq := Qa.natTrailingDegree
   let k : ℤ := (kp : ℤ) - (kq : ℤ)
   let h : PS := PowerSeries.derivative F (up : PS) * ((up⁻¹ : PSˣ) : PS) -
    PowerSeries.derivative F (uq : PS) * ((uq⁻¹ : PSˣ) : PS)
   refine ⟨k,h,?_,fun hcontra => absurd hcontra ha0⟩
   rw [map_div₀,hrep_eq (g a),hemb_DT Pa Qa hQa_ev]
   change _ / embFun _ = _
   rw [hemb_div Pa Qa hQa_ev]
   have hup_ne : ι (up : PS) ≠ 0 := fun h0 => up.ne_zero (hι_inj (by simpa using h0))
   have huq_ne : ι (uq : PS) ≠ 0 := fun h0 => uq.ne_zero (hι_inj (by simpa using h0))
   have hXkp : ι (PowerSeries.X ^ kp) ≠ 0 := by rw [map_pow];exact pow_ne_zero kp hX_ne
   have hXkq : ι (PowerSeries.X ^ kq) ≠ 0 := by rw [map_pow];exact pow_ne_zero kq hX_ne
   have htoP_ne : ι (toPS Pa) ≠ 0 := by rw [hup,map_mul];exact mul_ne_zero hXkp hup_ne
   have htoQ_ne : ι (toPS Qa) ≠ 0 := by rw [huq,map_mul];exact mul_ne_zero hXkq huq_ne
   have hsimp : (ι (PowerSeries.derivative F (toPS Pa)) * ι (toPS Qa) -
     ι (toPS Pa) * ι (PowerSeries.derivative F (toPS Qa))) / ι (toPS Qa) ^ 2 /
     (ι (toPS Pa) / ι (toPS Qa)) =
     ι (PowerSeries.derivative F (toPS Pa)) / ι (toPS Pa) -
     ι (PowerSeries.derivative F (toPS Qa)) / ι (toPS Qa) := by
    rw [div_div_div_eq,div_sub_div _ _ htoP_ne htoQ_ne]
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 htoQ_ne) htoP_ne) (mul_ne_zero htoP_ne htoQ_ne)]
    ring
   rw [hsimp,hup,huq,ps_logDeriv_X_pow_mul kp up,ps_logDeriv_X_pow_mul kq uq]
   dsimp [k,h]
   simp only [Int.cast_sub,Int.cast_natCast,map_sub]
   have hCkp : ι (PowerSeries.C (kp : F)) = (kp : KPS) := by
    rw [show PowerSeries.C (kp : F) = (kp : PS) by simp,map_natCast]
   have hCkq : ι (PowerSeries.C (kq : F)) = (kq : KPS) := by
    rw [show PowerSeries.C (kq : F) = (kq : PS) by simp,map_natCast]
   rw [hCkp,hCkq]
   ring
 choose k h hk_eq hk0 using hg_log
 have hemb_eq := congrArg emb heq
 rw [hr_deriv,map_sum] at hemb_eq
 have hrhs_eq : ∑ a : Fin m,emb (⟨(u a).1,le_sfA F {T} (u a).2⟩ * (DT (g a) / g a)) =
   ι (∑ a : Fin m,PowerSeries.C (u a) *
    (PowerSeries.C (k a : F) * PowerSeries.X ^ d + PowerSeries.X ^ (d + 1) * h a)) /
    ι (PowerSeries.X ^ (d + 1)) := by
  have hX1_ne : ι (PowerSeries.X ^ (d + 1)) ≠ 0 := by
   rw [map_pow];exact pow_ne_zero (d + 1) hX_ne
  rw [eq_div_iff hX1_ne,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul,hemb_F (u a),hk_eq a]
  simp only [map_mul,map_add,map_pow]
  rw [pow_succ,mul_add,add_mul]
  have hterm1 : ι (PowerSeries.C (u a)) * (ι (PowerSeries.C (k a : F)) / ι PowerSeries.X) *
    (ι PowerSeries.X ^ d * ι PowerSeries.X) =
    ι (PowerSeries.C (u a)) * (ι (PowerSeries.C (k a : F)) * ι PowerSeries.X ^ d) := by
   rw [show ι (PowerSeries.C (u a)) * (ι (PowerSeries.C (k a : F)) / ι PowerSeries.X) *
     (ι PowerSeries.X ^ d * ι PowerSeries.X) =
     ι (PowerSeries.C (u a)) * ι (PowerSeries.C (k a : F)) * ι PowerSeries.X ^ d *
     (ι PowerSeries.X / ι PowerSeries.X) by ring,div_self hX_ne,mul_one,mul_assoc]
  rw [hterm1]
  ring
 rw [hrhs_eq] at hemb_eq
 have hX1_ne : ι (PowerSeries.X ^ (d + 1)) ≠ 0 := by
  rw [map_pow];exact pow_ne_zero (d + 1) hX_ne
 have hps_eq : PowerSeries.X * PowerSeries.derivative F p - (d : F) • p =
   ∑ a : Fin m,PowerSeries.C (u a) *
    (PowerSeries.C (k a : F) * PowerSeries.X ^ d + PowerSeries.X ^ (d + 1) * h a) := by
  apply hι_inj
  exact (div_left_inj' hX1_ne).1 hemb_eq
 have hcoeff := congrArg (PowerSeries.coeff d) hps_eq
 rw [coeff_d_X_mul_deriv_sub,map_sum] at hcoeff
 have hsum_zero : ∑ a : Fin m,((k a : ℚ) : F) * u a = 0 := by
  rw [hcoeff]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_add,map_add,← mul_assoc,← map_mul,PowerSeries.coeff_C_mul_X_pow]
  simp only [↓reduceIte,Rat.cast_intCast]
  have hvan : PowerSeries.coeff d (PowerSeries.C (u a) * (PowerSeries.X ^ (d + 1) * h a)) = 0 := by
   rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
   simp [Nat.not_le.2 (Nat.lt_succ_self d)]
  rw [hvan,add_zero,mul_comm]
 have hka0 : (k a₀ : ℚ) = 0 := hu_ind (fun a => (k a : ℚ)) hsum_zero a₀
 rw [hk0 a₀ rfl] at hka0
 have hpos : (degPos : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
 exact hpos (by simpa using hka0)
end PowerSeriesResidue
section AlgElim
variable {L : Type*} [Field L]
noncomputable def splitVar {r : ℕ} {R : Type*} [CommRing R] (m : Fin r)
  (P : MvPolynomial (Fin r) R) : Polynomial (MvPolynomial (Fin r) R) :=
 ∑ e ∈ P.support,Polynomial.monomial (e m) (MvPolynomial.monomial (e.erase m) (P.coeff e))
lemma splitVar_vars_coeff {r : ℕ} {R : Type*} [CommRing R] (m : Fin r)
  (P : MvPolynomial (Fin r) R) (k : ℕ) :
  ((splitVar m P).coeff k).vars ⊆ P.vars.erase m := by
 classical
 intro j hj
 rw [MvPolynomial.mem_vars_iff_mem_support] at hj
 rcases hj with ⟨e',he',hj_e'⟩
 unfold splitVar at he'
 rw [Polynomial.finsetSum_coeff] at he'
 have hex : ∃ e ∈ P.support,
   (MvPolynomial.coeff e') ((Polynomial.monomial (e m) (MvPolynomial.monomial (e.erase m) (P.coeff e))).coeff k) ≠ 0 := by
  by_contra hall
  push Not at hall
  rw [MvPolynomial.mem_support_iff] at he'
  apply he'
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun e he => hall e he
 rcases hex with ⟨e,he,hne⟩
 rw [Polynomial.coeff_monomial] at hne
 split_ifs at hne with hmk
 ·
  rw [MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with heq
  ·
   subst heq
   have hjm : j ≠ m := by
    intro h;subst h
    simp [Finsupp.mem_support_iff] at hj_e'
   refine Finset.mem_erase.2 ⟨hjm,?_⟩
   rw [MvPolynomial.mem_vars_iff_mem_support]
   refine ⟨e,he,?_⟩
   simpa [Finsupp.mem_support_iff,hjm] using hj_e'
  · exact absurd rfl hne
 · simp at hne
lemma splitVar_eval {r : ℕ} (C : Subfield L) (t : Fin r → L) (m : Fin r)
  (P : MvPolynomial (Fin r) C) :
  Polynomial.eval₂ (MvPolynomial.eval₂Hom C.subtype t) (t m) (splitVar m P) =
   MvPolynomial.eval₂ C.subtype t P := by
 classical
 unfold splitVar
 rw [Polynomial.eval₂_finsetSum,MvPolynomial.eval₂_eq']
 refine Finset.sum_congr rfl fun e _ => ?_
 rw [Polynomial.eval₂_monomial,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_monomial]
 have hprod : (e.erase m).prod (fun i k => t i ^ k) * t m ^ e m = ∏ i : Fin r,t i ^ e i := by
  have hprod_fin : ∀ (f : Fin r →₀ ℕ),f.prod (fun i k => t i ^ k) = ∏ i : Fin r,t i ^ f i := by
   intro f
   rw [Finsupp.prod]
   exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
    rw [Finsupp.notMem_support_iff.1 hi,pow_zero]
  rw [hprod_fin]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => t i ^ (e.erase m) i) (Finset.mem_univ m),
   ← Finset.mul_prod_erase Finset.univ (fun i => t i ^ e i) (Finset.mem_univ m)]
  rw [Finsupp.erase_same,pow_zero,one_mul,mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finsupp.erase_ne (Finset.mem_erase.1 hi).1]
 rw [mul_assoc,hprod]
lemma splitVar_ne_zero {r : ℕ} {R : Type*} [CommRing R] (m : Fin r)
  {P : MvPolynomial (Fin r) R} (hP : P ≠ 0) : splitVar m P ≠ 0 := by
 classical
 rcases MvPolynomial.support_nonempty.2 hP with ⟨e,he⟩
 intro h0
 have hc := congrArg (fun q => MvPolynomial.coeff (e.erase m) (q.coeff (e m))) h0
 simp only [Polynomial.coeff_zero,MvPolynomial.coeff_zero] at hc
 unfold splitVar at hc
 rw [Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum] at hc
 have hsingle : ∑ e' ∈ P.support,
   MvPolynomial.coeff (e.erase m)
    ((Polynomial.monomial (e' m) (MvPolynomial.monomial (e'.erase m) (P.coeff e'))).coeff (e m)) =
   P.coeff e := by
  rw [Finset.sum_eq_single e]
  · simp
  ·
   intro e' _ hne
   rw [Polynomial.coeff_monomial]
   split_ifs with hmk
   ·
    rw [MvPolynomial.coeff_monomial]
    split_ifs with her
    ·
     exfalso
     apply hne
     ext i
     by_cases him : i = m
     · subst him;exact hmk
     ·
      have := congrArg (fun f => f i) her
      simpa [Finsupp.erase_ne him] using this
    · rfl
   · simp
  · intro h;exact absurd he h
 rw [hsingle] at hc
 exact (MvPolynomial.mem_support_iff.1 he) hc
lemma eval₂_mem_subfieldAdjoin_of_vars {r : ℕ} (C : Subfield L) (t : Fin r → L)
  (S : Set (Fin r)) {Q : MvPolynomial (Fin r) C} (hQ : ∀ i ∈ Q.vars,i ∈ S) :
  MvPolynomial.eval₂ C.subtype t Q ∈ sfA C (t '' S) := by
 classical
 rw [MvPolynomial.eval₂_eq']
 refine Subfield.sum_mem _ fun e he => ?_
 refine Subfield.mul_mem _ (le_sfA C _ (Q.coeff e).2) ?_
 refine Subfield.prod_mem _ fun i _ => ?_
 by_cases hei : e i = 0
 · rw [hei,pow_zero];exact one_mem _
 ·
  refine Subfield.pow_mem _ ?_ _
  have hiS : i ∈ S := hQ i ((MvPolynomial.mem_vars_iff_mem_support _).2
   ⟨e,he,Finsupp.mem_support_iff.2 hei⟩)
  exact sub_sfA C (t '' S) ⟨i,hiS,rfl⟩
lemma exists_elim_from_min_dep {r : ℕ} (C : Subfield L) (t : Fin r → L)
  (P : MvPolynomial (Fin r) C) (hP0 : P ≠ 0) (hPt : MvPolynomial.eval₂ C.subtype t P = 0)
  (hmin : ∀ Q : MvPolynomial (Fin r) C,Q ≠ 0 → MvPolynomial.eval₂ C.subtype t Q = 0 →
   P.vars.card ≤ Q.vars.card)
  {m : Fin r} (hm : m ∈ P.vars) :
  IAg (sfA C (t '' {m}ᶜ)) (t m) := by
 classical
 let E := sfA C (t '' {m}ᶜ)
 let Qs := splitVar m P
 have hcoeff_mem : ∀ k,MvPolynomial.eval₂ C.subtype t (Qs.coeff k) ∈ E := fun k => by
  apply eval₂_mem_subfieldAdjoin_of_vars C t {m}ᶜ
  intro i hi
  exact (Finset.mem_erase.1 (splitVar_vars_coeff m P k hi)).1
 let R : Polynomial E :=
  ∑ k ∈ Qs.support,Polynomial.monomial k ⟨MvPolynomial.eval₂ C.subtype t (Qs.coeff k),hcoeff_mem k⟩
 have hR_eval : Polynomial.eval₂ E.subtype (t m) R = 0 := by
  have heq : Polynomial.eval₂ E.subtype (t m) R =
    Polynomial.eval₂ (MvPolynomial.eval₂Hom C.subtype t) (t m) Qs := by
   dsimp [R]
   rw [Polynomial.eval₂_finsetSum,Polynomial.eval₂_eq_sum]
   refine Finset.sum_congr rfl fun k _ => ?_
   simp [Polynomial.eval₂_monomial]
  rw [heq,splitVar_eval,hPt]
 have hR_ne : R ≠ 0 := by
  have hQs_ne : Qs ≠ 0 := splitVar_ne_zero m hP0
  rcases Polynomial.support_nonempty.2 hQs_ne with ⟨k,hk⟩
  have hqk_ne : Qs.coeff k ≠ 0 := by simpa [Polynomial.mem_support_iff] using hk
  have hqk_eval_ne : MvPolynomial.eval₂ C.subtype t (Qs.coeff k) ≠ 0 := by
   intro h0
   have hcard_le := hmin (Qs.coeff k) hqk_ne h0
   have hsub := splitVar_vars_coeff m P k
   have hlt : (P.vars.erase m).card < P.vars.card := Finset.card_erase_lt_of_mem hm
   have hle2 : (Qs.coeff k).vars.card ≤ (P.vars.erase m).card := Finset.card_le_card hsub
   omega
  intro hR0
  have hc := congrArg (fun p => (p.coeff k).1) hR0
  simp only [Polynomial.coeff_zero,ZeroMemClass.coe_zero] at hc
  dsimp [R] at hc
  rw [Polynomial.finsetSum_coeff] at hc
  have hsum : (∑ n ∈ Qs.support,
    (Polynomial.monomial n (⟨MvPolynomial.eval₂ C.subtype t (Qs.coeff n),hcoeff_mem n⟩ : E)).coeff k).1 =
    MvPolynomial.eval₂ C.subtype t (Qs.coeff k) := by
   rw [Finset.sum_eq_single k]
   · simp
   · intro n _ hnk;simp [Polynomial.coeff_monomial,hnk]
   · intro h;exact absurd (by simpa [Polynomial.mem_support_iff] using hqk_ne) h
  rw [hsum] at hc
  exact hqk_eval_ne hc
 exact ⟨R,hR_ne,hR_eval⟩
end AlgElim
section MainTheorem
lemma ax_exchange_one {L : Type*} [Field L] (C : Subfield L) {r₀ : ℕ} (t : Fin r₀ → L)
  (T : L)
  (hT_trans_C : ∀ P : Polynomial C,Polynomial.eval₂ C.subtype T P = 0 → P = 0)
  (hT_alg_M : IAg (sfA C (Set.range t)) T) :
  ∃ idx : Fin r₀,IAg (sfA C (insert T (t '' {idx}ᶜ))) (t idx) := by
 classical
 let M := sfA C (Set.range t)
 let t' : Fin (r₀ + 1) → L := Fin.cons T t
 have hex_rel : ∃ P : MvPolynomial (Fin (r₀ + 1)) C,
   P ≠ 0 ∧ MvPolynomial.eval₂ C.subtype t' P = 0 := by
  rcases hT_alg_M with ⟨P,hP0,hPT⟩
  have hcoeff_rat : ∀ k : ℕ,∃ pq : MvPolynomial (Fin r₀) C × MvPolynomial (Fin r₀) C,
    MvPolynomial.eval₂ C.subtype t pq.2 ≠ 0 ∧
    (P.coeff k).1 = MvPolynomial.eval₂ C.subtype t pq.1 / MvPolynomial.eval₂ C.subtype t pq.2 :=
   fun k => by
    rcases mem_subfieldAdjoin_range C t (P.coeff k).2 with ⟨p,q,hq,heq⟩
    exact ⟨(p,q),hq,heq⟩
  let numP : ℕ → MvPolynomial (Fin r₀) C := fun k => (Classical.choose (hcoeff_rat k)).1
  let denP : ℕ → MvPolynomial (Fin r₀) C := fun k => (Classical.choose (hcoeff_rat k)).2
  have hdenP_ne : ∀ k,MvPolynomial.eval₂ C.subtype t (denP k) ≠ 0 :=
   fun k => (Classical.choose_spec (hcoeff_rat k)).1
  have hcoeff_eq : ∀ k,(P.coeff k).1 =
    MvPolynomial.eval₂ C.subtype t (numP k) / MvPolynomial.eval₂ C.subtype t (denP k) :=
   fun k => (Classical.choose_spec (hcoeff_rat k)).2
  let Dprod : MvPolynomial (Fin r₀) C := ∏ k ∈ P.support,denP k
  let lift : MvPolynomial (Fin r₀) C →+* MvPolynomial (Fin (r₀ + 1)) C :=
   (MvPolynomial.rename Fin.succ).toRingHom
  have hlift_eval : ∀ q : MvPolynomial (Fin r₀) C,
    MvPolynomial.eval₂ C.subtype t' (lift q) = MvPolynomial.eval₂ C.subtype t q := by
   intro q
   simp [lift,MvPolynomial.eval₂_rename,t']
  let Q : MvPolynomial (Fin (r₀ + 1)) C :=
   ∑ k ∈ P.support,
    lift (numP k * ∏ j ∈ P.support.erase k,denP j) * MvPolynomial.X 0 ^ k
  have hQ_eval : MvPolynomial.eval₂ C.subtype t' Q = 0 := by
   have hcalc : MvPolynomial.eval₂ C.subtype t' Q =
     MvPolynomial.eval₂ C.subtype t Dprod * Polynomial.eval₂ M.subtype T P := by
    dsimp [Q]
    rw [MvPolynomial.eval₂_sum,Polynomial.eval₂_eq_sum,Polynomial.sum_def,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [MvPolynomial.eval₂_mul,hlift_eval,MvPolynomial.eval₂_pow,MvPolynomial.eval₂_X]
    simp only [t',Fin.cons_zero,Subfield.coe_subtype,hcoeff_eq k,MvPolynomial.eval₂_mul,
     MvPolynomial.eval₂_prod]
    dsimp [Dprod]
    rw [MvPolynomial.eval₂_prod,← Finset.mul_prod_erase _ _ hk]
    have hdne := hdenP_ne k
    field_simp [hdne]
   rw [hcalc,hPT,mul_zero]
  have hQ_ne : Q ≠ 0 := by
   rcases Polynomial.support_nonempty.2 hP0 with ⟨k,hk⟩
   have hPk_ne : P.coeff k ≠ 0 := by simpa [Polynomial.mem_support_iff] using hk
   have hnum_ne : numP k ≠ 0 := by
    intro h0
    apply hPk_ne
    apply Subtype.ext
    have := hcoeff_eq k
    rw [h0,MvPolynomial.eval₂_zero,zero_div] at this
    exact this
   have hterm_ne : numP k * ∏ j ∈ P.support.erase k,denP j ≠ 0 := by
    refine mul_ne_zero hnum_ne ?_
    exact Finset.prod_ne_zero_iff.2 fun j _ h0 =>
     hdenP_ne j (by rw [h0,MvPolynomial.eval₂_zero])
   rcases MvPolynomial.support_nonempty.2 hterm_ne with ⟨e,he⟩
   let e' : Fin (r₀ + 1) →₀ ℕ := Finsupp.cons k e
   intro hQ0
   have hc := congrArg (MvPolynomial.coeff e') hQ0
   rw [MvPolynomial.coeff_zero] at hc
   dsimp [Q] at hc
   rw [MvPolynomial.coeff_sum] at hc
   have hsingle : ∑ n ∈ P.support,
     MvPolynomial.coeff e' (lift (numP n * ∏ j ∈ P.support.erase n,denP j) * MvPolynomial.X 0 ^ n) =
     MvPolynomial.coeff e (numP k * ∏ j ∈ P.support.erase k,denP j) := by
    have hcoeff_term : ∀ (n : ℕ) (p : MvPolynomial (Fin r₀) C),
      MvPolynomial.coeff e' (lift p * MvPolynomial.X 0 ^ n) =
       if n = k then MvPolynomial.coeff e p else 0 := by
     intro n p
     have hX : (MvPolynomial.X 0 : MvPolynomial (Fin (r₀ + 1)) C) ^ n =
       MvPolynomial.monomial (Finsupp.single 0 n) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
     rw [hX,MvPolynomial.coeff_mul_monomial']
     by_cases hle : Finsupp.single 0 n ≤ e'
     ·
      rw [if_pos hle]
      have h0le : n ≤ k := by simpa [e'] using hle 0
      by_cases hnk : n = k
      ·
       subst hnk
       have hsub : e' - Finsupp.single 0 n = Finsupp.mapDomain Fin.succ e := by
        ext i
        cases i using Fin.cases with
        | zero =>
          have h0 : (Finsupp.mapDomain Fin.succ e) 0 = 0 :=
           Finsupp.mapDomain_of_notMem_range _ _ (by simp)
          simp [e',h0]
        | succ j =>
          have : (Finsupp.mapDomain Fin.succ e) j.succ = e j :=
           Finsupp.mapDomain_apply (Fin.succ_injective r₀) e j
          simp [e',this]
       rw [if_pos rfl,hsub,mul_one]
       exact MvPolynomial.coeff_rename_mapDomain Fin.succ (Fin.succ_injective r₀) p e
      ·
       rw [if_neg hnk]
       have hpos : 0 < (e' - (Finsupp.single 0 n : Fin (r₀ + 1) →₀ ℕ)) 0 := by
        simp only [Finsupp.tsub_apply,e',Finsupp.cons_zero,Finsupp.single_eq_same]
        omega
       rw [mul_one]
       by_contra hne0
       have hmem : (e' - (Finsupp.single 0 n : Fin (r₀ + 1) →₀ ℕ)) ∈ (lift p).support :=
        MvPolynomial.mem_support_iff.2 hne0
       have hvar0 : (0 : Fin (r₀ + 1)) ∈ (lift p).vars :=
        (MvPolynomial.mem_vars_iff_mem_support _).2 ⟨_,hmem,
         Finsupp.mem_support_iff.2 (Nat.ne_of_gt hpos)⟩
       have hsubv := MvPolynomial.vars_rename Fin.succ p hvar0
       simp at hsubv
     ·
      rw [if_neg hle]
      have hnk : n ≠ k := by
       intro h;subst h;apply hle
       intro i;cases i using Fin.cases <;> simp [e']
      rw [if_neg hnk]
    rw [Finset.sum_eq_single k]
    · rw [hcoeff_term k,if_pos rfl]
    · intro n _ hnk;rw [hcoeff_term n,if_neg hnk]
    · intro h;exact absurd (by simpa [Polynomial.mem_support_iff] using hPk_ne) h
   rw [hsingle] at hc
   exact (MvPolynomial.mem_support_iff.1 he) hc
  exact ⟨Q,hQ_ne,hQ_eval⟩
 have hex_v : ∃ n : ℕ,∃ Q : MvPolynomial (Fin (r₀ + 1)) C,
   Q ≠ 0 ∧ MvPolynomial.eval₂ C.subtype t' Q = 0 ∧ Q.vars.card = n := by
  rcases hex_rel with ⟨P,hP0,hPt⟩
  exact ⟨P.vars.card,P,hP0,hPt,rfl⟩
 rcases Nat.find_spec hex_v with ⟨Q,hQ0,hQt,hQcard⟩
 have hQmin : ∀ Q' : MvPolynomial (Fin (r₀ + 1)) C,Q' ≠ 0 →
   MvPolynomial.eval₂ C.subtype t' Q' = 0 → Q.vars.card ≤ Q'.vars.card := fun Q' h0 ht' => by
  rw [hQcard];exact Nat.find_min' hex_v ⟨Q',h0,ht',rfl⟩
 have hex_succ : ∃ idx : Fin r₀,idx.succ ∈ Q.vars := by
  by_contra hno
  push Not at hno
  let R : Polynomial C := (splitVar 0 Q).map (MvPolynomial.constantCoeff)
  have hQ_eq : Q = Polynomial.eval₂ (MvPolynomial.C : C →+* MvPolynomial (Fin (r₀ + 1)) C)
    (MvPolynomial.X 0) R := by
   apply MvPolynomial.ext
   intro e
   by_cases hall0 : ∀ j : Fin r₀,e j.succ = 0
   ·
    have he_eq : e = Finsupp.single 0 (e 0) := by
     ext i;cases i using Fin.cases with
     | zero => simp
     | succ j => simp [hall0 j]
    have hRcoeff : R.coeff (e 0) = Q.coeff e := by
     dsimp [R,splitVar]
     rw [Polynomial.coeff_map,Polynomial.finsetSum_coeff,map_sum]
     by_cases heQ : e ∈ Q.support
     ·
      rw [Finset.sum_eq_single e]
      ·
       have her0 : e.erase 0 = 0 := by
        ext i;cases i using Fin.cases with
        | zero => simp
        | succ j => simp [hall0 j]
       simp [her0]
      ·
       intro e' he' hne
       rw [Polynomial.coeff_monomial]
       split_ifs with h0eq
       ·
        have hne0 : e'.erase 0 ≠ 0 := by
         intro h0;apply hne
         ext i;cases i using Fin.cases with
         | zero => exact h0eq
         | succ j =>
           have := congrArg (fun f => f j.succ) h0
           simpa [hall0 j] using this
        simp [MvPolynomial.constantCoeff_monomial,hne0]
       · simp
      · intro h;exact absurd heQ h
     ·
      have hc0 : Q.coeff e = 0 := MvPolynomial.notMem_support_iff.1 heQ
      rw [hc0]
      refine Finset.sum_eq_zero fun e' he' => ?_
      rw [Polynomial.coeff_monomial]
      split_ifs with h0eq
      ·
       have hne0 : e'.erase 0 ≠ 0 := by
        intro h0;apply heQ
        have heeq : e' = e := by
         ext i;cases i using Fin.cases with
         | zero => exact h0eq
         | succ j =>
           have := congrArg (fun f => f j.succ) h0
           simpa [hall0 j] using this
        exact heeq ▸ he'
       simp [MvPolynomial.constantCoeff_monomial,hne0]
      · simp
    rw [he_eq,Polynomial.eval₂_eq_sum,Polynomial.sum_def,MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single (e 0)]
    ·
     rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.C_mul_monomial,mul_one,
      MvPolynomial.coeff_monomial,if_pos rfl,hRcoeff,← he_eq]
    ·
     intro n _ hne
     rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.C_mul_monomial,mul_one,
      MvPolynomial.coeff_monomial,if_neg]
     intro h;exact hne (by simpa using congrArg (fun f => f 0) h)
    ·
     intro h
     have hc0 : R.coeff (e 0) = 0 := Polynomial.notMem_support_iff.1 h
     simp [hc0]
   ·
    push Not at hall0
    rcases hall0 with ⟨j,hj⟩
    have hQc0 : Q.coeff e = 0 := by
     by_contra hne
     exact hno j ((MvPolynomial.mem_vars_iff_mem_support _).2 ⟨e,MvPolynomial.mem_support_iff.2 hne,
      Finsupp.mem_support_iff.2 hj⟩)
    rw [hQc0,Polynomial.eval₂_eq_sum,Polynomial.sum_def,MvPolynomial.coeff_sum]
    symm
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.C_mul_monomial,mul_one,
     MvPolynomial.coeff_monomial,if_neg]
    intro h
    have := congrArg (fun f => f j.succ) h
    simp only [Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)] at this
    exact hj this.symm
  have hRT : Polynomial.eval₂ C.subtype T R = 0 := by
   have := congrArg (MvPolynomial.eval₂ C.subtype t') hQ_eq
   rw [hQt] at this
   have hevR : MvPolynomial.eval₂ C.subtype t'
     (Polynomial.eval₂ (MvPolynomial.C : C →+* MvPolynomial (Fin (r₀ + 1)) C)
      (MvPolynomial.X 0) R) = Polynomial.eval₂ C.subtype T R := by
    induction R using Polynomial.induction_on' with
    | add R₁ R₂ ih₁ ih₂ => simp [ih₁,ih₂]
    | monomial n c => simp [t']
   rw [hevR] at this
   exact this.symm
  have hR0 : R = 0 := hT_trans_C R hRT
  exact hQ0 (by rw [hQ_eq,hR0,Polynomial.eval₂_zero])
 rcases hex_succ with ⟨idx,hidx⟩
 have halg := exists_elim_from_min_dep C t' Q hQ0 hQt hQmin hidx
 refine ⟨idx,?_⟩
 have hset : t' '' ({idx.succ}ᶜ : Set (Fin (r₀ + 1))) = insert T (t '' {idx}ᶜ) := by
  ext y
  simp only [Set.mem_image,Set.mem_compl_iff,Set.mem_singleton_iff,Set.mem_insert_iff]
  constructor
  ·
   rintro ⟨i,hi,rfl⟩
   cases i using Fin.cases with
   | zero => exact Or.inl rfl
   | succ j => exact Or.inr ⟨j,fun h => hi (by rw [h]),rfl⟩
  ·
   rintro (rfl | ⟨j,hj,rfl⟩)
   · exact ⟨0,(Fin.succ_ne_zero idx).symm,rfl⟩
   · exact ⟨j.succ,fun h => hj (Fin.succ_injective _ h),rfl⟩
 rw [hset] at halg
 simpa [t'] using halg
lemma ax_const_comb {L : Type*} [Field L] [CharZero L]
  (D : FDeriv L) (C : Subfield L) (hC : ∀ x : L,x ∈ C ↔ D x = 0)
  {s r₀ : ℕ} (hs : 1 ≤ s) (hr₀_le : r₀ ≤ s)
  (α β : Fin s → L) (hβ_ne : ∀ j,β j ≠ 0)
  (hlog : ∀ j,D (β j) = β j * D (α j))
  (hQind : ∀ q : Fin s → ℚ,(∑ j,(q j : L) * α j) ∈ C → ∀ j,q j = 0)
  (t : Fin r₀ → L) (K : Subfield L) (hCK : C ≤ K)
  (hαK : ∀ j,α j ∈ K) (hβK : ∀ j,β j ∈ K)
  (pd : Fin r₀ → FDeriv K)
  (hpd_C : ∀ (p : Fin r₀) (c : C),pd p ⟨c.1,hCK c.2⟩ = 0)
  (hcomm : ∀ (p q : Fin r₀) (x : K),pd p (pd q x) = pd q (pd p x))
  (hD_chain : ∀ x : K,D x.1 = ∑ p : Fin r₀,D (t p) * (pd p x).1) :
  ∃ (m : ℕ) (u_b : Fin m → C) (A_tot : K) (B : Fin m → K) (a₀ : Fin m),
   (∀ q : Fin m → ℚ,∑ a : Fin m,(q a : C) * u_b a = 0 → ∀ a,q a = 0) ∧
   (∀ a,B a ≠ 0) ∧
   (B a₀).1 ∉ C ∧
   (∀ p : Fin r₀,pd p A_tot = ∑ a : Fin m,⟨(u_b a).1,hCK (u_b a).2⟩ * (pd p (B a) / B a)) := by
 classical
 let αK : Fin s → K := fun j => ⟨α j,hαK j⟩
 let βK : Fin s → K := fun j => ⟨β j,hβK j⟩
 have hβK_ne : ∀ j : Fin s,βK j ≠ 0 := fun j h => hβ_ne j (congrArg Subtype.val h)
 let ω : Fin s → Fin r₀ → K := fun j p => pd p (αK j) - pd p (βK j) / βK j
 have hω_closed : ∀ (j : Fin s) (p q : Fin r₀),pd p (ω j q) = pd q (ω j p) := by
  intro j p q
  dsimp [ω]
  rw [FDeriv.map_sub,FDeriv.map_sub,FDeriv.map_div _ (hβK_ne j),FDeriv.map_div _ (hβK_ne j),
   hcomm p q (αK j),hcomm p q (βK j)]
  field_simp [hβK_ne j]
 let u : Fin r₀ → L := fun p => D (t p)
 have horth : ∀ j : Fin s,∑ p : Fin r₀,u p * (ω j p).1 = 0 := by
  intro j
  have hsum : ∑ p : Fin r₀,u p * (ω j p).1 =
    (∑ p : Fin r₀,u p * (pd p (αK j)).1) - (∑ p : Fin r₀,u p * (pd p (βK j)).1) / β j := by
   dsimp [ω]
   simp only [mul_sub]
   rw [Finset.sum_sub_distrib,Finset.sum_div]
   congr 1
   refine Finset.sum_congr rfl fun p _ => by ring
  rw [hsum,← hD_chain (αK j),← hD_chain (βK j)]
  change D (α j) - D (β j) / β j = 0
  rw [hlog j]
  field_simp [hβ_ne j]
  ring
 have hu_ne : ∃ p : Fin r₀,u p ≠ 0 := by
  by_contra hall
  push Not at hall
  let j0 : Fin s := ⟨0,hs⟩
  have hDα0 : D (α j0) = 0 := by
   have := hD_chain (αK j0)
   simpa [u,hall] using this
  let q0 : Fin s → ℚ := Pi.single j0 (1 : ℚ)
  have hmem : (∑ j : Fin s,(q0 j : L) * α j) ∈ C := by
   dsimp [q0]
   simp only [Pi.single_apply,apply_ite (Rat.cast (K := L)),Rat.cast_one,Rat.cast_zero,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
   exact (hC (α j0)).2 hDα0
  have h0 := hQind q0 hmem j0
  simp [q0] at h0
 have hω_dep : ¬ LinearIndependent K ω := by
  intro hind
  have hle : s ≤ r₀ := by
   have hcard := LinearIndependent.fintype_card_le_finrank hind
   simpa [Module.finrank_pi] using hcard
  have heq_sr : r₀ = s := le_antisymm hr₀_le hle
  have _ : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  let bω : Module.Basis (Fin s) K (Fin r₀ → K) :=
   basisOfLinearIndependentOfCardEqFinrank hind (by simp [heq_sr])
  rcases hu_ne with ⟨p0,hp0⟩
  let e_p0 : Fin r₀ → K := Pi.single p0 (1 : K)
  have hcomb := (bω.sum_repr e_p0).symm
  have hdot : ∑ p : Fin r₀,u p * (e_p0 p).1 = 0 := by
   conv_lhs =>
    arg 2;ext p
    rw [congrFun hcomb p]
   simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,bω,
    coe_basisOfLinearIndependentOfCardEqFinrank]
   simp_rw [AddSubmonoidClass.coe_finsetSum,Subfield.coe_mul,Finset.mul_sum]
   rw [Finset.sum_comm]
   refine Finset.sum_eq_zero fun j _ => ?_
   have hpull : ∑ p : Fin r₀,u p * ((bω.repr e_p0 j).1 * (ω j p).1) =
     (bω.repr e_p0 j).1 * ∑ p : Fin r₀,u p * (ω j p).1 := by
    rw [Finset.mul_sum];refine Finset.sum_congr rfl fun p _ => by ring
   rw [hpull,horth j,mul_zero]
  dsimp [e_p0] at hdot
  simp only [Pi.single_apply,apply_ite Subtype.val,OneMemClass.coe_one,ZeroMemClass.coe_zero,
   mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at hdot
  exact hp0 hdot
 have hex_dep : ∃ n : ℕ,∃ I : Finset (Fin s),
   I.Nonempty ∧ ¬ LinearIndependent K (fun j : I => ω j.1) ∧ I.card = n := by
  refine ⟨s,Finset.univ,⟨⟨0,hs⟩,Finset.mem_univ _⟩,?_,Finset.card_fin s⟩
  intro hind
  apply hω_dep
  let heqv : Fin s → (Finset.univ : Finset (Fin s)) := fun j => ⟨j,Finset.mem_univ j⟩
  exact hind.comp heqv (fun a b h => congrArg Subtype.val h)
 rcases Nat.find_spec hex_dep with ⟨I,hI_ne,hI_dep,hI_card⟩
 rcases hI_ne with ⟨j₀,hj₀⟩
 let I' : Finset (Fin s) := I.erase j₀
 have hI'_ind : LinearIndependent K (fun j : I' => ω j.1) := by
  by_cases hI'e : I' = ∅
  ·
   rw [Fintype.linearIndependent_iff]
   intro c _ ⟨j,hj⟩
   rw [hI'e] at hj
   exact absurd hj (Finset.notMem_empty j)
  ·
   by_contra hdep'
   have hlt : I'.card < Nat.find hex_dep := by
    rw [← hI_card];exact Finset.card_erase_lt_of_mem hj₀
   exact Nat.find_min hex_dep hlt ⟨I',Finset.nonempty_iff_ne_empty.2 hI'e,hdep',rfl⟩
 have hrel_ex : ∃ f : I' → K,∀ p : Fin r₀,ω j₀ p + ∑ j : I',f j * ω j.1 p = 0 := by
  rw [Fintype.linearIndependent_iff] at hI_dep
  push Not at hI_dep
  rcases hI_dep with ⟨c,hcsum,⟨j1,hj1⟩,hcj1⟩
  have hcj0 : c ⟨j₀,hj₀⟩ ≠ 0 := by
   intro h0
   apply hcj1
   have hj1' : j1 ≠ j₀ := fun h => hcj1 (by subst h;exact h0)
   have hsum' : ∑ j : I',c ⟨j.1,Finset.mem_of_mem_erase j.2⟩ • ω j.1 = 0 := by
    rw [← hcsum]
    symm
    calc ∑ j : I,c j • ω j.1
        = ∑ j ∈ I.attach,c j • ω j.1 := rfl
      _ = c ⟨j₀,hj₀⟩ • ω j₀ + ∑ j ∈ I.attach.erase ⟨j₀,hj₀⟩,c j • ω j.1 :=
            (Finset.add_sum_erase I.attach (fun j => c j • ω j.1) (Finset.mem_attach _ _)).symm
      _ = ∑ j ∈ I.attach.erase ⟨j₀,hj₀⟩,c j • ω j.1 := by rw [h0,zero_smul,zero_add]
      _ = ∑ j : I',c ⟨j.1,Finset.mem_of_mem_erase j.2⟩ • ω j.1 := by
            refine Finset.sum_bij'
              (fun a ha => ⟨a.1,Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 ha).1 (Subtype.ext h),a.2⟩⟩)
              (fun b _ => ⟨b.1,Finset.mem_of_mem_erase b.2⟩) ?_ ?_ ?_ ?_ ?_
            · intro _ _;exact Finset.mem_univ _
            ·
              intro b _
              exact Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 b.2).1 (congrArg Subtype.val h),
                Finset.mem_attach _ _⟩
            · intro _ _;rfl
            · intro _ _;rfl
            · intro _ _;rfl
   exact Fintype.linearIndependent_iff.1 hI'_ind (fun j => c ⟨j.1,Finset.mem_of_mem_erase j.2⟩)
    hsum' ⟨j1,Finset.mem_erase.2 ⟨hj1',hj1⟩⟩
  refine ⟨fun j => c ⟨j.1,Finset.mem_of_mem_erase j.2⟩ / c ⟨j₀,hj₀⟩,fun p => ?_⟩
  have hp := congrFun hcsum p
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hp
  have hsplit : ∑ j : I,c j * ω j.1 p =
    c ⟨j₀,hj₀⟩ * ω j₀ p + ∑ j : I',c ⟨j.1,Finset.mem_of_mem_erase j.2⟩ * ω j.1 p := by
   calc ∑ j : I,c j * ω j.1 p
       = c ⟨j₀,hj₀⟩ * ω j₀ p + ∑ j ∈ I.attach.erase ⟨j₀,hj₀⟩,c j * ω j.1 p :=
           (Finset.add_sum_erase I.attach (fun j => c j * ω j.1 p) (Finset.mem_attach _ _)).symm
     _ = c ⟨j₀,hj₀⟩ * ω j₀ p + ∑ j : I',c ⟨j.1,Finset.mem_of_mem_erase j.2⟩ * ω j.1 p := by
           congr 1
           refine Finset.sum_bij'
             (fun a ha => ⟨a.1,Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 ha).1 (Subtype.ext h),a.2⟩⟩)
             (fun b _ => ⟨b.1,Finset.mem_of_mem_erase b.2⟩) ?_ ?_ ?_ ?_ ?_
           · intro _ _;exact Finset.mem_univ _
           ·
             intro b _
             exact Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 b.2).1 (congrArg Subtype.val h),
               Finset.mem_attach _ _⟩
           · intro _ _;rfl
           · intro _ _;rfl
           · intro _ _;rfl
  rw [hsplit] at hp
  have hdiv := congrArg (fun x => x / c ⟨j₀,hj₀⟩) hp
  simp only [add_div,zero_div,Finset.sum_div] at hdiv
  rw [mul_div_cancel_left₀ _ hcj0] at hdiv
  simpa [mul_div_assoc,div_mul_eq_mul_div] using hdiv
 rcases hrel_ex with ⟨f,hf_rel⟩
 have hf_const : ∀ j : I',(f j).1 ∈ C := by
  let eI' : Fin (Fintype.card I') ≃ I' := (Fintype.equivFin I').symm
  let ω' : Fin (Fintype.card I') → Fin r₀ → K := fun i => ω (eI' i).1
  let v' : Fin (Fintype.card I') → Fin r₀ → K := fun i p => pd p (f (eI' i))
  have hω'_ind : LinearIndependent K ω' := hI'_ind.comp eI' eI'.injective
  have hwedge : ∀ p q : Fin r₀,∑ i : Fin (Fintype.card I'),(v' i p * ω' i q - v' i q * ω' i p) = 0 := by
   intro p q
   have h1 := congrArg (pd p) (hf_rel q)
   have h2 := congrArg (pd q) (hf_rel p)
   rw [FDeriv.map_zero] at h1 h2
   have hdiff : pd p (ω j₀ q + ∑ j : I',f j * ω j.1 q) -
     pd q (ω j₀ p + ∑ j : I',f j * ω j.1 p) = 0 := by
    rw [h1,h2,sub_self]
   simp only [FDeriv.map_add,FDeriv.map_sum,FDeriv.map_mul] at hdiff
   have hrearr : ∑ j : I',(pd p (f j) * ω j.1 q - pd q (f j) * ω j.1 p) = 0 := by
    rw [← hdiff]
    have hcancel : pd p (ω j₀ q) + ∑ x : I',(f x * pd p (ω x.1 q) + pd p (f x) * ω x.1 q) -
      (pd q (ω j₀ p) + ∑ x : I',(f x * pd q (ω x.1 p) + pd q (f x) * ω x.1 p)) =
      ∑ x : I',(pd p (f x) * ω x.1 q - pd q (f x) * ω x.1 p) := by
     rw [hω_closed j₀ p q]
     have hsub_sum : (∑ x : I',(f x * pd p (ω x.1 q) + pd p (f x) * ω x.1 q)) -
       (∑ x : I',(f x * pd q (ω x.1 p) + pd q (f x) * ω x.1 p)) =
       ∑ x : I',(pd p (f x) * ω x.1 q - pd q (f x) * ω x.1 p) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by rw [hω_closed x.1 p q];ring
     rw [← hsub_sum];ring
    exact hcancel.symm
   rw [← Equiv.sum_comp eI'] at hrearr
   exact hrearr
  have hcart := cartan_lemma K.subtype ω' v' hω'_ind hwedge u (fun i => horth (eI' i).1)
  intro j
  rw [hC,hD_chain (f j)]
  simpa [v'] using hcart (eI'.symm j)
 let c : Fin s → C := fun j =>
  if hj : j = j₀ then 1
  else if hj' : j ∈ I' then ⟨(f ⟨j,hj'⟩).1,hf_const ⟨j,hj'⟩⟩
  else 0
 have hc_j0 : c j₀ = 1 := by simp [c]
 have hc_rel : ∀ p : Fin r₀,∑ j : Fin s,⟨(c j).1,hCK (c j).2⟩ * ω j p = 0 := by
  intro p
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hj0_term : (⟨(c j₀).1,hCK (c j₀).2⟩ : K) * ω j₀ p = ω j₀ p := by
   have h1 : (⟨(c j₀).1,hCK (c j₀).2⟩ : K) = 1 := Subtype.ext (by simp [hc_j0])
   rw [h1,one_mul]
  rw [hj0_term]
  have hrest' : ∑ j ∈ Finset.univ.erase j₀,(⟨(c j).1,hCK (c j).2⟩ : K) * ω j p =
    ∑ j : I',f j * ω j.1 p := by
   have hsub : I' ⊆ Finset.univ.erase j₀ := fun x hx =>
    Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1,Finset.mem_univ x⟩
   rw [← Finset.sum_subset hsub]
   ·
    rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : j.1 ≠ j₀ := (Finset.mem_erase.1 j.2).1
    congr 1
    apply Subtype.ext
    change (c j.1).1 = (f j).1
    dsimp [c]
    rw [if_neg hne,dif_pos j.2]
   ·
    intro x hx hxI'
    have hne : x ≠ j₀ := (Finset.mem_erase.1 hx).1
    have hcx : (⟨(c x).1,hCK (c x).2⟩ : K) = 0 := Subtype.ext (by simp [c,hne,hxI'])
    rw [hcx,zero_mul]
  rw [hrest',hf_rel p]
 let V : Submodule ℚ C := Submodule.span ℚ (Set.range c)
 have _ : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range c)
 let m := Module.finrank ℚ V
 let bV : Module.Basis (Fin m) ℚ V := Module.finBasis ℚ V
 let u_b : Fin m → C := fun a => (bV a).1
 have hub_ind : ∀ q : Fin m → ℚ,∑ a : Fin m,(q a : C) * u_b a = 0 → ∀ a,q a = 0 := by
  intro q hq
  have hlin : ∑ a : Fin m,q a • bV a = 0 := by
   apply Subtype.ext
   simpa [u_b,Algebra.smul_def,Rat.smul_def] using hq
  exact Fintype.linearIndependent_iff.1 bV.linearIndependent q hlin
 let q_mat : Fin s → Fin m → ℚ := fun j a =>
  bV.repr ⟨c j,Submodule.subset_span ⟨j,rfl⟩⟩ a
 have hc_expand : ∀ j : Fin s,c j = ∑ a : Fin m,(q_mat j a : C) * u_b a := by
  intro j
  have hsum := congrArg (fun v : V => (v : C)) (bV.sum_repr ⟨c j,Submodule.subset_span ⟨j,rfl⟩⟩)
  rw [AddSubmonoidClass.coe_finsetSum] at hsum
  exact hsum.symm.trans (Finset.sum_congr rfl fun a _ => by simp [q_mat,u_b,Rat.smul_def])
 let N : ℕ := ∏ j : Fin s,∏ a : Fin m,(q_mat j a).den
 have hN_pos : 0 < N := Finset.prod_pos fun j _ => Finset.prod_pos fun a _ => (q_mat j a).pos
 have hN_mul_int : ∀ j a,∃ n : ℤ,(N : ℚ) * q_mat j a = (n : ℚ) := by
  intro j a
  set q := q_mat j a
  have hdvd : q.den ∣ N :=
   (Finset.dvd_prod_of_mem _ (Finset.mem_univ a)).trans
    (Finset.dvd_prod_of_mem (fun j => ∏ a : Fin m,(q_mat j a).den) (Finset.mem_univ j))
  rcases hdvd with ⟨k,hk⟩
  refine ⟨(k : ℤ) * q.num,?_⟩
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have hq_mul : (q.den : ℚ) * q = (q.num : ℚ) := by
   calc (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [Rat.num_div_den]
     _ = (q.num : ℚ) := mul_div_cancel₀ _ hden_ne
  rw [hk,Nat.cast_mul,mul_comm (q.den : ℚ) (k : ℚ),mul_assoc,hq_mul]
  push_cast
  ring
 choose n_mat hn_mat using hN_mul_int
 have hNc_expand : ∀ j : Fin s,(N : C) * c j = ∑ a : Fin m,(n_mat j a : C) * u_b a := by
  intro j
  rw [hc_expand j,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc]
  congr 1
  have hq := congrArg (Rat.cast (K := C)) (hn_mat j a)
  simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] using hq
 let A_comp : Fin m → K := fun a => ∑ j : Fin s,(n_mat j a : K) * αK j
 let A_tot : K := ∑ a : Fin m,⟨(u_b a).1,hCK (u_b a).2⟩ * A_comp a
 let B : Fin m → K := fun a => ∏ j : Fin s,(βK j) ^ (n_mat j a)
 have hB_ne : ∀ a : Fin m,B a ≠ 0 := fun a =>
  Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hβK_ne j)
 have hpd_A_tot : ∀ p : Fin r₀,
   pd p A_tot = ∑ a : Fin m,⟨(u_b a).1,hCK (u_b a).2⟩ * (pd p (B a) / B a) := by
  intro p
  have hN0 := congrArg (fun x => (N : K) * x) (hc_rel p)
  rw [mul_zero,Finset.mul_sum] at hN0
  have hre : ∑ j : Fin s,(∑ a : Fin m,(n_mat j a : K) * ⟨(u_b a).1,hCK (u_b a).2⟩) * ω j p = 0 := by
   rw [← hN0]
   refine Finset.sum_congr rfl fun j _ => ?_
   rw [← mul_assoc]
   congr 1
   apply Subtype.ext
   have hval := congrArg (C.subtype) (hNc_expand j)
   simp only [map_mul,map_natCast,map_sum,map_intCast] at hval
   change (K.subtype (∑ a : Fin m,(n_mat j a : K) * ⟨(u_b a).1,hCK (u_b a).2⟩)) =
    (K.subtype ((N : K) * ⟨(c j).1,hCK (c j).2⟩))
   simp only [map_sum,map_mul,map_intCast,map_natCast]
   exact hval.symm
  have hsplit : (∑ a : Fin m,⟨(u_b a).1,hCK (u_b a).2⟩ * ∑ j : Fin s,(n_mat j a : K) * pd p (αK j)) -
    (∑ a : Fin m,⟨(u_b a).1,hCK (u_b a).2⟩ * ∑ j : Fin s,(n_mat j a : K) * (pd p (βK j) / βK j)) = 0 := by
   rw [← hre]
   calc (∑ a : Fin m,⟨(u_b a).1,hCK (u_b a).2⟩ * ∑ j : Fin s,(n_mat j a : K) * pd p (αK j)) -
         (∑ a : Fin m,⟨(u_b a).1,hCK (u_b a).2⟩ * ∑ j : Fin s,(n_mat j a : K) * (pd p (βK j) / βK j))
       = ∑ a : Fin m,∑ j : Fin s,(n_mat j a : K) * ⟨(u_b a).1,hCK (u_b a).2⟩ * ω j p := by
           rw [← Finset.sum_sub_distrib]
           refine Finset.sum_congr rfl fun a _ => ?_
           rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
           refine Finset.sum_congr rfl fun j _ => by dsimp [ω];ring
     _ = ∑ j : Fin s,∑ a : Fin m,(n_mat j a : K) * ⟨(u_b a).1,hCK (u_b a).2⟩ * ω j p := Finset.sum_comm
     _ = ∑ j : Fin s,(∑ a : Fin m,(n_mat j a : K) * ⟨(u_b a).1,hCK (u_b a).2⟩) * ω j p := by
           refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  have hlhs : pd p A_tot =
    ∑ a : Fin m,⟨(u_b a).1,hCK (u_b a).2⟩ * ∑ j : Fin s,(n_mat j a : K) * pd p (αK j) := by
   dsimp [A_tot,A_comp]
   rw [FDeriv.map_sum]
   refine Finset.sum_congr rfl fun a _ => ?_
   rw [FDeriv.map_mul,hpd_C p (u_b a),zero_mul,add_zero,FDeriv.map_sum]
   congr 1
   refine Finset.sum_congr rfl fun j _ => ?_
   rw [FDeriv.map_mul,FDeriv.map_intCast,zero_mul,add_zero]
  have hrhs : ∀ a : Fin m,pd p (B a) / B a = ∑ j : Fin s,(n_mat j a : K) * (pd p (βK j) / βK j) := by
   intro a
   dsimp [B]
   rw [FDeriv.logDeriv_prod _ _ _ (fun j _ => zpow_ne_zero _ (hβK_ne j))]
   refine Finset.sum_congr rfl fun j _ => FDeriv.logDeriv_zpow _ (hβK_ne j) _
  rw [hlhs,sub_eq_zero.1 hsplit]
  refine Finset.sum_congr rfl fun a _ => by rw [hrhs a]
 have hex_B_nc : ∃ a₀ : Fin m,(B a₀).1 ∉ C := by
  by_contra hall
  push Not at hall
  have hex_n : ∃ a₀ : Fin m,n_mat j₀ a₀ ≠ 0 := by
   by_contra h0
   push Not at h0
   have hNc0 := hNc_expand j₀
   rw [hc_j0,mul_one] at hNc0
   have hsum0 : (∑ a : Fin m,(n_mat j₀ a : C) * u_b a) = 0 := by
    refine Finset.sum_eq_zero fun a _ => by simp [h0 a]
   rw [hsum0] at hNc0
   exact (Nat.cast_ne_zero.2 (Nat.ne_of_gt hN_pos)) hNc0
  rcases hex_n with ⟨a₀,hna0⟩
  have hDB0 : D (B a₀).1 = 0 := (hC (B a₀).1).1 (hall a₀)
  have hDlin : D (∑ j : Fin s,((n_mat j a₀ : ℚ) : L) * α j) = 0 := by
   have hBval : (B a₀).1 = ∏ j : Fin s,(β j) ^ (n_mat j a₀) := by
    dsimp [B,βK]
    rw [show ((∏ j : Fin s,(⟨β j,hβK j⟩ : K) ^ n_mat j a₀ : K) : L) =
      K.subtype (∏ j : Fin s,(⟨β j,hβK j⟩ : K) ^ n_mat j a₀) from rfl,map_prod]
    refine Finset.prod_congr rfl fun j _ => by rw [map_zpow₀];rfl
   have hld : D (B a₀).1 / (B a₀).1 = 0 := by rw [hDB0,zero_div]
   rw [hBval,D.logDeriv_prod _ _ (fun j _ => zpow_ne_zero _ (hβ_ne j))] at hld
   rw [D.map_sum,← hld]
   refine Finset.sum_congr rfl fun j _ => ?_
   rw [D.logDeriv_zpow (hβ_ne j),hlog j,D.map_mul]
   have hq : ((n_mat j a₀ : ℚ) : L) = (n_mat j a₀ : L) := Rat.cast_intCast _
   rw [hq,D.map_intCast,zero_mul,add_zero]
   field_simp [hβ_ne j]
  have hzero := hQind (fun j => (n_mat j a₀ : ℚ)) ((hC _).2 hDlin) j₀
  exact hna0 (Int.cast_eq_zero.1 hzero)
 rcases hex_B_nc with ⟨a₀,hBa0_nc⟩
 exact ⟨m,u_b,A_tot,B,a₀,hub_ind,hB_ne,hBa0_nc,hpd_A_tot⟩
lemma deriv_eq_on_subfieldAdjoin
  {L : Type*} [Field L]
  {C K : Subfield L} (hCK : C ≤ K)
  {S : Set L} (hSK : S ⊆ (K : Set L))
  (δ₁ δ₂ : K → L)
  (hadd₁ : ∀ x y,δ₁ (x + y) = δ₁ x + δ₁ y)
  (hmul₁ : ∀ x y,δ₁ (x * y) = x.1 * δ₁ y + δ₁ x * y.1)
  (hadd₂ : ∀ x y,δ₂ (x + y) = δ₂ x + δ₂ y)
  (hmul₂ : ∀ x y,δ₂ (x * y) = x.1 * δ₂ y + δ₂ x * y.1)
  (hC : ∀ c : C,δ₁ ⟨c.1,hCK c.2⟩ = δ₂ ⟨c.1,hCK c.2⟩)
  (hS : ∀ s (hs : s ∈ S),δ₁ ⟨s,hSK hs⟩ = δ₂ ⟨s,hSK hs⟩) :
  ∀ x : sfA C S,
   δ₁ ⟨x.1,(sfA_le.2 ⟨hCK,hSK⟩) x.2⟩ =
   δ₂ ⟨x.1,(sfA_le.2 ⟨hCK,hSK⟩) x.2⟩ := by
 have hMK : sfA C S ≤ K := sfA_le.2 ⟨hCK,hSK⟩
 have hδ₁0 : δ₁ 0 = 0 := by
  have h := hadd₁ 0 0;rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
 have hδ₂0 : δ₂ 0 = 0 := by
  have h := hadd₂ 0 0;rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
 have hδ₁1 : δ₁ 1 = 0 := by
  have h := hmul₁ 1 1;simp only [one_mul,mul_one,OneMemClass.coe_one] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
 have hδ₂1 : δ₂ 1 = 0 := by
  have h := hmul₂ 1 1;simp only [one_mul,mul_one,OneMemClass.coe_one] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
 intro x
 have hx : ∀ y (hy : y ∈ sfA C S),δ₁ ⟨y,hMK hy⟩ = δ₂ ⟨y,hMK hy⟩ := by
  intro y hy
  refine Subfield.closure_induction (s := (C : Set L) ∪ S)
   (p := fun z hz => δ₁ ⟨z,hMK hz⟩ = δ₂ ⟨z,hMK hz⟩)
   (mem := fun z hz => by
    rcases hz with hzC | hzS
    · exact hC ⟨z,hzC⟩
    · exact hS z hzS)
   (one := hδ₁1.trans hδ₂1.symm)
   (add := fun a b ha hb iha ihb => by
    have heq : (⟨a + b,hMK (add_mem ha hb)⟩ : K) = ⟨a,hMK ha⟩ + ⟨b,hMK hb⟩ := rfl
    rw [heq,hadd₁,hadd₂,iha,ihb])
   (neg := fun a ha iha => by
    have heq : (⟨-a,hMK (neg_mem ha)⟩ : K) = -⟨a,hMK ha⟩ := rfl
    rw [heq]
    have hn₁ : δ₁ (-⟨a,hMK ha⟩) = -δ₁ ⟨a,hMK ha⟩ :=
     eq_neg_of_add_eq_zero_right (by rw [← hadd₁,add_neg_cancel,hδ₁0])
    have hn₂ : δ₂ (-⟨a,hMK ha⟩) = -δ₂ ⟨a,hMK ha⟩ :=
     eq_neg_of_add_eq_zero_right (by rw [← hadd₂,add_neg_cancel,hδ₂0])
    rw [hn₁,hn₂,iha])
   (mul := fun a b ha hb iha ihb => by
    have heq : (⟨a * b,hMK (mul_mem ha hb)⟩ : K) = ⟨a,hMK ha⟩ * ⟨b,hMK hb⟩ := rfl
    rw [heq,hmul₁,hmul₂,iha,ihb])
   (inv := fun a ha iha => by
    have heq : (⟨a⁻¹,hMK (inv_mem ha)⟩ : K) = (⟨a,hMK ha⟩ : K)⁻¹ := rfl
    rw [heq]
    by_cases ha0 : a = 0
    ·
     have h0 : (⟨a,hMK ha⟩ : K) = 0 := Subtype.ext ha0
     rw [h0,inv_zero];exact hδ₁0.trans hδ₂0.symm
    ·
     have hne : (⟨a,hMK ha⟩ : K) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
     have hm₁ : a * δ₁ (⟨a,hMK ha⟩ : K)⁻¹ + δ₁ ⟨a,hMK ha⟩ * a⁻¹ = 0 := by
      have := hmul₁ ⟨a,hMK ha⟩ (⟨a,hMK ha⟩ : K)⁻¹
      rw [mul_inv_cancel₀ hne,hδ₁1] at this;exact this.symm
     have hm₂ : a * δ₂ (⟨a,hMK ha⟩ : K)⁻¹ + δ₂ ⟨a,hMK ha⟩ * a⁻¹ = 0 := by
      have := hmul₂ ⟨a,hMK ha⟩ (⟨a,hMK ha⟩ : K)⁻¹
      rw [mul_inv_cancel₀ hne,hδ₂1] at this;exact this.symm
     apply mul_left_cancel₀ ha0
     rw [eq_neg_of_add_eq_zero_left hm₁,eq_neg_of_add_eq_zero_left hm₂,iha])
   hy
 exact hx x.1 x.2
lemma ax_chain_rule
  {L : Type*} [Field L] [CharZero L]
  (C : Subfield L)
  {r₀ : ℕ} (t : Fin r₀ → L)
  (K : Subfield L)
  (hMK : sfA C (Set.range t) ≤ K)
  (hK_alg_M : ∀ x : K,IAg (sfA C (Set.range t)) x.1)
  (pd : Fin r₀ → FDeriv K)
  (hpd_C : ∀ (p : Fin r₀) (c : C),pd p ⟨c.1,hMK (le_sfA C _ c.2)⟩ = 0)
  (hpd_t : ∀ (p q : Fin r₀),
   (pd p ⟨t q,hMK (sub_sfA C _ ⟨q,rfl⟩)⟩).1 = if p = q then 1 else 0)
  (δ : K → L)
  (hadd : ∀ x y,δ (x + y) = δ x + δ y)
  (hmul : ∀ x y,δ (x * y) = x.1 * δ y + δ x * y.1)
  (hCδ : ∀ c : C,δ ⟨c.1,hMK (le_sfA C _ c.2)⟩ = 0) :
  ∀ x : K,δ x = ∑ p : Fin r₀,
   δ ⟨t p,hMK (sub_sfA C _ ⟨p,rfl⟩)⟩ * (pd p x).1 := by
 have hCK : C ≤ K := (le_sfA C (Set.range t)).trans hMK
 have htK : ∀ q : Fin r₀,t q ∈ K := fun q => hMK (sub_sfA C _ ⟨q,rfl⟩)
 let δ' : K → L := fun x => ∑ p : Fin r₀,δ ⟨t p,htK p⟩ * (pd p x).1
 have hadd' : ∀ x y,δ' (x + y) = δ' x + δ' y := fun x y => by
  dsimp [δ'];rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by
   rw [(pd p).map_add,Subfield.coe_add,mul_add]
 have hmul' : ∀ x y,δ' (x * y) = x.1 * δ' y + δ' x * y.1 := fun x y => by
  dsimp [δ'];rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by
   rw [(pd p).map_mul,Subfield.coe_add,Subfield.coe_mul,Subfield.coe_mul];ring
 have hSK : Set.range t ⊆ (K : Set L) := by rintro _ ⟨q,rfl⟩;exact htK q
 have heq_M : ∀ e : sfA C (Set.range t),δ ⟨e.1,hMK e.2⟩ = δ' ⟨e.1,hMK e.2⟩ :=
  deriv_eq_on_subfieldAdjoin hCK hSK δ δ' hadd hmul hadd' hmul'
   (fun c => by rw [hCδ c];dsimp [δ'];simp [hpd_C])
   (fun s hs => by
    rcases hs with ⟨q,rfl⟩
    dsimp [δ'];simp [hpd_t])
 exact deriv_to_ambient_unique hMK hK_alg_M δ δ' hadd hmul hadd' hmul' heq_M
lemma ax_pderivs_comm
  {L : Type*} [Field L]
  (C K : Subfield L) (hCK : C ≤ K)
  {r₀ : ℕ} (t : Fin r₀ → L) (htK : ∀ i : Fin r₀,t i ∈ K)
  (pd : Fin r₀ → FDeriv K)
  (hpd_C : ∀ (p : Fin r₀) (c : C),pd p ⟨c.1,hCK c.2⟩ = 0)
  (hpd_t : ∀ (p q : Fin r₀),(pd p ⟨t q,htK q⟩).1 = if p = q then 1 else 0)
  (hchain : ∀ (δ : K → L),
   (∀ x y,δ (x + y) = δ x + δ y) →
   (∀ x y,δ (x * y) = x.1 * δ y + δ x * y.1) →
   (∀ c : C,δ ⟨c.1,hCK c.2⟩ = 0) →
   ∀ x : K,δ x = ∑ p : Fin r₀,δ ⟨t p,htK p⟩ * (pd p x).1) :
  ∀ (p q : Fin r₀) (x : K),pd p (pd q x) = pd q (pd p x) := by
 intro p q x
 let bracket : K → L := fun y => (pd p (pd q y)).1 - (pd q (pd p y)).1
 have hbr_add : ∀ y z,bracket (y + z) = bracket y + bracket z := fun y z => by
  simp only [bracket,FDeriv.map_add,Subfield.coe_add];ring
 have hbr_mul : ∀ y z,bracket (y * z) = y.1 * bracket z + bracket y * z.1 := fun y z => by
  simp only [bracket,FDeriv.map_mul,FDeriv.map_add,Subfield.coe_add,Subfield.coe_mul];ring
 have hbr_C : ∀ c : C,bracket ⟨c.1,hCK c.2⟩ = 0 := fun c => by
  simp only [bracket,hpd_C,FDeriv.map_zero,ZeroMemClass.coe_zero,sub_self]
 have hbr_t : ∀ i : Fin r₀,bracket ⟨t i,htK i⟩ = 0 := fun i => by
  dsimp [bracket]
  have h1 : pd q ⟨t i,htK i⟩ = if q = i then 1 else 0 := by
   apply Subtype.ext;rw [hpd_t q i];split_ifs <;> simp
  have h2 : pd p ⟨t i,htK i⟩ = if p = i then 1 else 0 := by
   apply Subtype.ext;rw [hpd_t p i];split_ifs <;> simp
  rw [h1,h2]
  split_ifs <;> simp [FDeriv.map_one,FDeriv.map_zero]
 have h0 := hchain bracket hbr_add hbr_mul hbr_C x
 simp only [hbr_t,zero_mul,Finset.sum_const_zero] at h0
 exact Subtype.ext (sub_eq_zero.1 h0)
lemma ax_build_pderivs
  {L : Type*} [Field L] [CharZero L]
  (C : Subfield L)
  {r₀ : ℕ} (t : Fin r₀ → L)
  (ht_ind : ∀ P : MvPolynomial (Fin r₀) C,MvPolynomial.eval₂ C.subtype t P = 0 → P = 0)
  (S_gen : Finset L)
  (hS_alg : ∀ a ∈ S_gen,IAg (sfA C (Set.range t)) a)
  (K : Subfield L)
  (hK_eq : K = sfA (sfA C (Set.range t)) (S_gen : Set L)) :
  ∃ pd : Fin r₀ → FDeriv K,
   (∀ (p : Fin r₀) (c : C),
    pd p ⟨c.1,(hK_eq ▸ ((le_sfA C (Set.range t)).trans (le_sfA _ _))) c.2⟩ = 0) ∧
   (∀ (p q : Fin r₀) (x : K),pd p (pd q x) = pd q (pd p x)) ∧
   (∀ (δ : K → L),
    (∀ x y,δ (x + y) = δ x + δ y) →
    (∀ x y,δ (x * y) = x.1 * δ y + δ x * y.1) →
    (∀ c : C,δ ⟨c.1,(hK_eq ▸ ((le_sfA C (Set.range t)).trans (le_sfA _ _))) c.2⟩ = 0) →
    ∀ x : K,δ x = ∑ p : Fin r₀,
     δ ⟨t p,(hK_eq ▸ (le_sfA _ _)) (sub_sfA C _ ⟨p,rfl⟩)⟩ * (pd p x).1) := by
 let M := sfA C (Set.range t)
 have hMK : M ≤ K := by rw [hK_eq];exact le_sfA M _
 have hCK : C ≤ K := (le_sfA C (Set.range t)).trans hMK
 have hK_alg_M : ∀ x : K,IAg M x.1 := fun x =>
  iAg_sfA S_gen hS_alg (hK_eq ▸ x.2)
 have htM : ∀ p : Fin r₀,t p ∈ M := fun p => sub_sfA C _ ⟨p,rfl⟩
 have htK : ∀ p : Fin r₀,t p ∈ K := fun p => hMK (htM p)
 have hpderiv_ex : ∀ p : Fin r₀,∃ Dp : FDeriv K,
   (∀ c : C,Dp ⟨c.1,hCK c.2⟩ = 0) ∧
   (∀ q : Fin r₀,(Dp ⟨t q,htK q⟩).1 = if p = q then 1 else 0) := by
  intro p
  rcases exists_pderiv_on_transcendental C t ht_ind p with ⟨DpM,hDpM_C,hDpM_t⟩
  rcases extend_deriv_finset M DpM S_gen hS_alg with ⟨DpK',hDpK'_ext⟩
  let DpK : FDeriv K := FDeriv.transport hK_eq.symm DpK'
  refine ⟨DpK,fun c => ?_,fun q => ?_⟩
  ·
   apply Subtype.ext
   have h1 : (DpK ⟨c.1,hCK c.2⟩).1 = (DpK' ⟨c.1,(le_sfA M _) (le_sfA C _ c.2)⟩).1 :=
    FDeriv.transport_apply hK_eq.symm DpK' ⟨c.1,hCK c.2⟩
   rw [h1,hDpK'_ext ⟨c.1,le_sfA C _ c.2⟩,hDpM_C c];rfl
  ·
   have h1 : (DpK ⟨t q,htK q⟩).1 = (DpK' ⟨t q,(le_sfA M _) (htM q)⟩).1 :=
    FDeriv.transport_apply hK_eq.symm DpK' ⟨t q,htK q⟩
   exact h1.trans ((hDpK'_ext ⟨t q,htM q⟩).trans (hDpM_t q))
 have hex_pd : ∃ pd : Fin r₀ → FDeriv K,
   (∀ (p : Fin r₀) (c : C),pd p ⟨c.1,hCK c.2⟩ = 0) ∧
   (∀ (p q : Fin r₀),(pd p ⟨t q,htK q⟩).1 = if p = q then 1 else 0) :=
  ⟨fun p => (hpderiv_ex p).choose,
   fun p => (hpderiv_ex p).choose_spec.1,
   fun p => (hpderiv_ex p).choose_spec.2⟩
 rcases hex_pd with ⟨pd,hpd_C,hpd_t⟩
 have hchain : ∀ (δ : K → L),
   (∀ x y,δ (x + y) = δ x + δ y) →
   (∀ x y,δ (x * y) = x.1 * δ y + δ x * y.1) →
   (∀ c : C,δ ⟨c.1,hCK c.2⟩ = 0) →
   ∀ x : K,δ x = ∑ p : Fin r₀,δ ⟨t p,htK p⟩ * (pd p x).1 :=
  fun δ hadd hmul hCδ => ax_chain_rule C t K hMK hK_alg_M pd hpd_C hpd_t δ hadd hmul hCδ
 exact ⟨pd,hpd_C,ax_pderivs_comm C K hCK t htK pd hpd_C hpd_t hchain,hchain⟩
lemma ax_trace_norm_contradiction
  {L : Type*} [Field L] [CharZero L]
  (C : Subfield L)
  {r₀ m : ℕ}
  (t : Fin r₀ → L)
  (F : Subfield L)
  (hCF : C ≤ F)
  (T : L)
  (hT_trans_F : ∀ P : Polynomial F,Polynomial.eval₂ F.subtype T P = 0 → P = 0)
  (K : Subfield L)
  (hCK : C ≤ K)
  (htK : ∀ p : Fin r₀,t p ∈ K)
  (S_K : Finset L)
  (hS_K_alg : ∀ a ∈ S_K,IAg (sfA F {T}) a)
  (hK_eq : K = sfA (sfA F {T}) (S_K : Set L))
  (pd : Fin r₀ → FDeriv K)
  (hchain : ∀ (δ : K → L),
   (∀ x y,δ (x + y) = δ x + δ y) →
   (∀ x y,δ (x * y) = x.1 * δ y + δ x * y.1) →
   (∀ c : C,δ ⟨c.1,hCK c.2⟩ = 0) →
   ∀ x : K,δ x = ∑ p : Fin r₀,δ ⟨t p,htK p⟩ * (pd p x).1)
  (u_b : Fin m → C)
  (hub_ind : ∀ q : Fin m → ℚ,∑ a : Fin m,(q a : C) * u_b a = 0 → ∀ a,q a = 0)
  (A_tot : K)
  (B : Fin m → K)
  (a₀ : Fin m)
  (hB_ne : ∀ a : Fin m,B a ≠ 0)
  (hBa0_eq_T : (B a₀).1 = T)
  (hpd_A_tot : ∀ p : Fin r₀,
   pd p A_tot = ∑ a : Fin m,⟨(u_b a).1,hCK (u_b a).2⟩ * (pd p (B a) / B a)) :
  False := by
 classical
 let E : Subfield L := sfA F {T}
 have hFE : F ≤ E := le_sfA F {T}
 have hEK : E ≤ K := by
  rw [hK_eq];exact le_sfA E (S_K : Set L)
 rcases exists_deriv_ratfunc F T hT_trans_F with ⟨DT_E,hDT_F,_,hDT_rat⟩
 rcases extend_deriv_finset E DT_E S_K hS_K_alg with ⟨DT_K',hDT_K'_ext⟩
 let DT_K : FDeriv K := FDeriv.transport hK_eq.symm DT_K'
 have hDT_K_ext : ∀ e : E,(DT_K ⟨e.1,hEK e.2⟩).1 = (DT_E e).1 := fun e => by
  dsimp [DT_K];rw [FDeriv.transport_apply];exact hDT_K'_ext e
 have hDT_C : ∀ c : C,(DT_K ⟨c.1,hCK c.2⟩).1 = 0 := fun c => by
  have h1 := hDT_K_ext ⟨c.1,hFE (hCF c.2)⟩
  rw [h1,hDT_F ⟨c.1,hCF c.2⟩];rfl
 have hDT_chain : ∀ x : K,(DT_K x).1 = ∑ p : Fin r₀,(DT_K ⟨t p,htK p⟩).1 * (pd p x).1 :=
  hchain (fun x => (DT_K x).1)
   (fun x y => by rw [DT_K.map_add];rfl)
   (fun x y => by rw [DT_K.map_mul];rfl)
   hDT_C
 have hDT_rel : DT_K A_tot = ∑ a : Fin m,⟨(u_b a).1,hCK (u_b a).2⟩ * (DT_K (B a) / B a) := by
  apply Subtype.ext
  rw [hDT_chain A_tot,AddSubmonoidClass.coe_finsetSum]
  have hlhs : ∑ p : Fin r₀,(DT_K ⟨t p,htK p⟩).1 * (pd p A_tot).1 =
    ∑ a : Fin m,(u_b a).1 * ((∑ p : Fin r₀,(DT_K ⟨t p,htK p⟩).1 * (pd p (B a)).1) / (B a).1) := by
   simp_rw [hpd_A_tot,AddSubmonoidClass.coe_finsetSum,Subfield.coe_mul,Subfield.coe_div,Finset.mul_sum]
   rw [Finset.sum_comm]
   refine Finset.sum_congr rfl fun a _ => ?_
   rw [Finset.sum_div,Finset.mul_sum]
   refine Finset.sum_congr rfl fun p _ => by ring
  rw [hlhs]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hDT_chain (B a)];rfl
 let _ : Algebra E K := RingHom.toAlgebra (Subfield.inclusion hEK)
 have _ : Module.Finite E K := by
  let _ : Algebra E (sfA E (S_K : Set L)) :=
   RingHom.toAlgebra (Subfield.inclusion (le_sfA E (S_K : Set L)))
  have _ : Module.Finite E (sfA E (S_K : Set L)) :=
   finiteDimensional_subfieldAdjoin S_K hS_K_alg
  let eAlg : sfA E (S_K : Set L) ≃ₐ[E] K :=
   {
    toFun := fun x => ⟨x.1,hK_eq.symm ▸ x.2⟩
    invFun := fun x => ⟨x.1,hK_eq ▸ x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }
  exact Module.Finite.equiv eAlg.toLinearEquiv
 rcases deriv_trace_and_norm hEK DT_E DT_K hDT_K_ext rfl with ⟨hTr_deriv,hNm_deriv,d_deg,hd_pos,hNm_alg⟩
 have hTr_eq : DT_E (Algebra.trace E K A_tot) =
   ∑ a : Fin m,⟨(u_b a).1,hFE (hCF (u_b a).2)⟩ *
    (DT_E (Algebra.norm E (B a)) / Algebra.norm E (B a)) := by
  rw [hTr_deriv A_tot,hDT_rel,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hBa_ne : B a ≠ 0 := hB_ne a
  have hNm_ne : Algebra.norm E (B a) ≠ 0 := fun h0 => hBa_ne (Algebra.norm_eq_zero_iff.1 h0)
  have hsmul : (⟨(u_b a).1,hCK (u_b a).2⟩ : K) * (DT_K (B a) / B a) =
    (⟨(u_b a).1,hFE (hCF (u_b a).2)⟩ : E) • (DT_K (B a) * (B a)⁻¹) := by
   rw [div_eq_mul_inv,Algebra.smul_def];rfl
  rw [hsmul,LinearMap.map_smul,smul_eq_mul,hNm_deriv (B a) hBa_ne,mul_div_cancel_left₀ _ hNm_ne]
 let uF : Fin m → F := fun a => ⟨(u_b a).1,hCF (u_b a).2⟩
 have huF_ind : ∀ q : Fin m → ℚ,∑ a : Fin m,(q a : F) * uF a = 0 → ∀ a,q a = 0 := by
  intro q hq
  apply hub_ind q
  apply Subtype.ext
  have := congrArg Subtype.val hq
  simpa [uF] using this
 have hNm_ne_all : ∀ a : Fin m,Algebra.norm E (B a) ≠ 0 := fun a h0 =>
  hB_ne a (Algebra.norm_eq_zero_iff.1 h0)
 have hNm_a0 : (Algebra.norm E (B a₀)).1 = T ^ d_deg := by
  have hBa0_eq : B a₀ = algebraMap E K ⟨T,sub_sfA F {T} (Set.mem_singleton T)⟩ :=
   Subtype.ext hBa0_eq_T
  rw [hBa0_eq,hNm_alg];rfl
 exact ratfunc_residue_contradiction F T hT_trans_F DT_E hDT_rat
  (Algebra.trace E K A_tot) uF huF_ind (fun a => Algebra.norm E (B a)) hNm_ne_all
  a₀ d_deg hd_pos hNm_a0 hTr_eq
theorem axS1
  {L : Type*} [Field L] [CharZero L]
  (D : FDeriv L)
  (C : Subfield L)
  (hC : ∀ x : L,x ∈ C ↔ D x = 0)
  {s : ℕ} (hs : 1 ≤ s)
  (α β : Fin s → L)
  (hβ_ne : ∀ j,β j ≠ 0)
  (hlog : ∀ j,D (β j) = β j * D (α j))
  (hQind : ∀ q : Fin s → ℚ,(∑ j,(q j : L) * α j) ∈ C → ∀ j,q j = 0)
  {r : ℕ} (hr : r ≤ s)
  (t_init : Fin r → L)
  (hα_alg_init : ∀ j,IAg (sfA C (Set.range t_init)) (α j))
  (hβ_alg_init : ∀ j,IAg (sfA C (Set.range t_init)) (β j)) :
  False := by
 classical
 let P_trdeg : ℕ → Prop := fun n =>
  ∃ t : Fin n → L,
   (∀ j,IAg (sfA C (Set.range t)) (α j)) ∧
   (∀ j,IAg (sfA C (Set.range t)) (β j))
 have hex_r : ∃ n,P_trdeg n := ⟨r,t_init,hα_alg_init,hβ_alg_init⟩
 let r₀ := Nat.find hex_r
 have hr₀_le : r₀ ≤ s := (Nat.find_min' hex_r ⟨t_init,hα_alg_init,hβ_alg_init⟩).trans hr
 rcases Nat.find_spec hex_r with ⟨t,hα_alg,hβ_alg⟩
 have ht_ind : ∀ P : MvPolynomial (Fin r₀) C,MvPolynomial.eval₂ C.subtype t P = 0 → P = 0 := by
  intro P hPt
  by_contra hP0
  have hex_v : ∃ n : ℕ,∃ Q : MvPolynomial (Fin r₀) C,
    Q ≠ 0 ∧ MvPolynomial.eval₂ C.subtype t Q = 0 ∧ Q.vars.card = n :=
   ⟨P.vars.card,P,hP0,hPt,rfl⟩
  rcases Nat.find_spec hex_v with ⟨Q,hQ0,hQt,hQcard⟩
  have hQmin : ∀ Q' : MvPolynomial (Fin r₀) C,Q' ≠ 0 → MvPolynomial.eval₂ C.subtype t Q' = 0 →
    Q.vars.card ≤ Q'.vars.card := fun Q' hQ'0 hQ't => by
   rw [hQcard];exact Nat.find_min' hex_v ⟨Q',hQ'0,hQ't,rfl⟩
  have hQvars_ne : Q.vars.Nonempty := by
   by_contra hempty
   rw [Finset.not_nonempty_iff_eq_empty] at hempty
   have hQconst : Q = MvPolynomial.C (MvPolynomial.coeff 0 Q) := by
    apply MvPolynomial.ext
    intro e
    by_cases he0 : e = 0
    · subst he0;simp
    ·
     rw [MvPolynomial.coeff_C,if_neg (Ne.symm he0)]
     by_contra hc
     rcases Finsupp.support_nonempty_iff.2 he0 with ⟨i,hi⟩
     have hiv : i ∈ Q.vars :=
      (MvPolynomial.mem_vars_iff_mem_support _).2 ⟨e,MvPolynomial.mem_support_iff.2 hc,hi⟩
     rw [hempty] at hiv
     exact Finset.notMem_empty i hiv
   rw [hQconst,MvPolynomial.eval₂_C] at hQt
   have hc0 : MvPolynomial.coeff 0 Q = 0 := C.subtype.injective (by simpa using hQt)
   exact hQ0 (by rw [hQconst,hc0,map_zero])
  rcases hQvars_ne with ⟨m,hm⟩
  have htm_alg : IAg (sfA C (t '' {m}ᶜ)) (t m) :=
   exists_elim_from_min_dep C t Q hQ0 hQt hQmin hm
  have hr₀_pos : 0 < r₀ := Fin.pos m
  let e_fin : Fin (r₀ - 1) ≃ {i : Fin r₀ // i ≠ m} := by
   have hcard : Fintype.card {i : Fin r₀ // i ≠ m} = r₀ - 1 := by
    rw [Fintype.card_subtype_compl,Fintype.card_fin];simp
   exact (Fintype.equivFinOfCardEq hcard).symm
  let t' : Fin (r₀ - 1) → L := fun i => t (e_fin i).1
  have hrange_t' : Set.range t' = t '' {m}ᶜ := by
   ext y
   constructor
   · rintro ⟨i,rfl⟩;exact ⟨(e_fin i).1,(e_fin i).2,rfl⟩
   · rintro ⟨j,hj,rfl⟩;exact ⟨e_fin.symm ⟨j,hj⟩,by simp [t']⟩
  have hM_eq : sfA C (Set.range t) =
    sfA (sfA C (Set.range t')) (({t m} : Finset L) : Set L) := by
   rw [subfieldAdjoin_union,hrange_t',Finset.coe_singleton]
   congr 1;ext y
   simp only [Set.mem_range,Set.mem_union,Set.mem_image,Set.mem_compl_iff,Set.mem_singleton_iff]
   constructor
   ·
    rintro ⟨i,rfl⟩
    by_cases him : i = m
    · exact Or.inr (by rw [him])
    · exact Or.inl ⟨i,him,rfl⟩
   ·
    rintro (⟨i,_,rfl⟩ | rfl)
    · exact ⟨i,rfl⟩
    · exact ⟨m,rfl⟩
  have htm_alg' : IAg (sfA C (Set.range t')) (t m) := by rwa [hrange_t']
  apply Nat.find_min hex_r (Nat.sub_lt hr₀_pos Nat.one_pos)
  refine ⟨t',fun j => ?_,fun j => ?_⟩
  ·
   exact isAlgOver_of_alg_sub ({t m} : Finset L) hM_eq
    (fun a ha => by rw [Finset.mem_singleton.1 ha];exact htm_alg') (hα_alg j)
  ·
   exact isAlgOver_of_alg_sub ({t m} : Finset L) hM_eq
    (fun a ha => by rw [Finset.mem_singleton.1 ha];exact htm_alg') (hβ_alg j)
 let M := sfA C (Set.range t)
 let S_gen : Finset L := Finset.univ.image α ∪ Finset.univ.image β
 let K := sfA M (S_gen : Set L)
 have hS_alg : ∀ a ∈ S_gen,IAg M a := by
  intro a ha
  rcases Finset.mem_union.1 ha with h1 | h2
  · rcases Finset.mem_image.1 h1 with ⟨j,_,rfl⟩;exact hα_alg j
  · rcases Finset.mem_image.1 h2 with ⟨j,_,rfl⟩;exact hβ_alg j
 have hCK : C ≤ K := (le_sfA C (Set.range t)).trans (le_sfA M _)
 have hMK : M ≤ K := le_sfA M _
 have hK_alg_M : ∀ x : K,IAg M x.1 := fun x => iAg_sfA S_gen hS_alg x.2
 have hαK : ∀ j : Fin s,α j ∈ K := fun j =>
  sub_sfA M _ (Finset.mem_union_left _ (Finset.mem_image_of_mem α (Finset.mem_univ j)))
 have hβK : ∀ j : Fin s,β j ∈ K := fun j =>
  sub_sfA M _ (Finset.mem_union_right _ (Finset.mem_image_of_mem β (Finset.mem_univ j)))
 have htK : ∀ p : Fin r₀,t p ∈ K := fun p => hMK (sub_sfA C _ ⟨p,rfl⟩)
 rcases ax_build_pderivs C t ht_ind S_gen hS_alg K rfl with ⟨pd,hpd_C,hcomm,hchain⟩
 have hD_chain : ∀ x : K,D x.1 = ∑ p : Fin r₀,D (t p) * (pd p x).1 :=
  hchain (fun x => D x.1) (fun x y => D.map_add x.1 y.1) (fun x y => D.map_mul x.1 y.1)
   (fun c => (hC c.1).1 c.2)
 rcases ax_const_comb D C hC hs hr₀_le α β hβ_ne hlog hQind t K hCK hαK hβK pd hpd_C hcomm hD_chain with
  ⟨m,u_b,A_tot,B,a₀,hub_ind,hB_ne,hBa0_nc,hpd_A_tot⟩
 let T : L := (B a₀).1
 have hT_trans_C : ∀ P : Polynomial C,Polynomial.eval₂ C.subtype T P = 0 → P = 0 := by
  intro P hPT
  by_contra hP0
  exact hBa0_nc (const_alg_closed D C hC ⟨P,hP0,hPT⟩)
 rcases ax_exchange_one C t T hT_trans_C (hK_alg_M (B a₀)) with ⟨idx,hidx_alg⟩
 let F : Subfield L := sfA C (t '' {idx}ᶜ)
 let E : Subfield L := sfA F {T}
 have hCF : C ≤ F := le_sfA C _
 have hFE : F ≤ E := le_sfA F {T}
 have hFK : F ≤ K := by
  rw [sfA_le]
  refine ⟨hCK,?_⟩
  rintro _ ⟨i,_,rfl⟩
  exact htK i
 have hEK : E ≤ K := sfA_le.2 ⟨hFK,Set.singleton_subset_iff.2 (B a₀).2⟩
 have hT_trans_F : ∀ P : Polynomial F,Polynomial.eval₂ F.subtype T P = 0 → P = 0 := by
  intro P hPT
  by_contra hP0
  have hT_alg_F : IAg F T := ⟨P,hP0,hPT⟩
  have hE_eq : E = sfA F (({T} : Finset L) : Set L) := by simp [E]
  have hidx_alg_E : IAg E (t idx) := by
   have hEeq2 : E = sfA C (insert T (t '' {idx}ᶜ)) := by
    dsimp [E,F];rw [subfieldAdjoin_union,Set.union_comm,Set.singleton_union]
   rwa [hEeq2]
  have hidx_alg_F : IAg F (t idx) :=
   isAlgOver_of_alg_sub ({T} : Finset L) hE_eq
    (fun a ha => by rw [Finset.mem_singleton.1 ha];exact hT_alg_F) hidx_alg_E
  have hM_eq : M = sfA F (({t idx} : Finset L) : Set L) := by
   dsimp [M,F]
   rw [subfieldAdjoin_union,Finset.coe_singleton]
   congr 1;ext y
   simp only [Set.mem_range,Set.mem_union,Set.mem_image,Set.mem_compl_iff,Set.mem_singleton_iff]
   constructor
   ·
    rintro ⟨i,rfl⟩
    by_cases hi : i = idx
    · exact Or.inr (by rw [hi])
    · exact Or.inl ⟨i,hi,rfl⟩
   ·
    rintro (⟨i,_,rfl⟩ | rfl)
    · exact ⟨i,rfl⟩
    · exact ⟨idx,rfl⟩
  have hr₀_pos : 0 < r₀ := Fin.pos idx
  let e_fin : Fin (r₀ - 1) ≃ {i : Fin r₀ // i ≠ idx} := by
   have hcard : Fintype.card {i : Fin r₀ // i ≠ idx} = r₀ - 1 := by
    rw [Fintype.card_subtype_compl,Fintype.card_fin];simp
   exact (Fintype.equivFinOfCardEq hcard).symm
  let t' : Fin (r₀ - 1) → L := fun i => t (e_fin i).1
  have hF_eq : F = sfA C (Set.range t') := by
   dsimp [F];congr 1;ext y
   constructor
   · rintro ⟨j,hj,rfl⟩;exact ⟨e_fin.symm ⟨j,hj⟩,by simp [t']⟩
   · rintro ⟨i,rfl⟩;exact ⟨(e_fin i).1,(e_fin i).2,rfl⟩
  apply Nat.find_min hex_r (Nat.sub_lt hr₀_pos Nat.one_pos)
  refine ⟨t',fun j => ?_,fun j => ?_⟩
  ·
   rw [← hF_eq]
   exact isAlgOver_of_alg_sub ({t idx} : Finset L) hM_eq
    (fun a ha => by rw [Finset.mem_singleton.1 ha];exact hidx_alg_F) (hα_alg j)
  ·
   rw [← hF_eq]
   exact isAlgOver_of_alg_sub ({t idx} : Finset L) hM_eq
    (fun a ha => by rw [Finset.mem_singleton.1 ha];exact hidx_alg_F) (hβ_alg j)
 let S_K : Finset L := insert (t idx) S_gen
 have hE_eq_ins : E = sfA C (insert T (t '' {idx}ᶜ)) := by
  dsimp [E,F];rw [subfieldAdjoin_union,Set.union_comm,Set.singleton_union]
 have hidx_alg_E : IAg E (t idx) := by rwa [hE_eq_ins]
 have hM_le_Eidx : M ≤ sfA E {t idx} := by
  rw [sfA_le]
  refine ⟨hCF.trans (hFE.trans (le_sfA E _)),?_⟩
  rintro _ ⟨i,rfl⟩
  by_cases hi : i = idx
  · subst hi;exact sub_sfA E _ (Set.mem_singleton _)
  · exact le_sfA E _ (hFE (sub_sfA C _ ⟨i,hi,rfl⟩))
 have hS_K_alg : ∀ a ∈ S_K,IAg E a := by
  intro a ha
  rcases Finset.mem_insert.1 ha with rfl | hS
  · exact hidx_alg_E
  ·
   have haM : IAg M a := hS_alg a hS
   have haEidx : IAg (sfA E (({t idx} : Finset L) : Set L)) a :=
    isAlgOver_mono (by simpa using hM_le_Eidx) haM
   exact isAlgOver_trans_finset ({t idx} : Finset L)
    (fun b hb => by rw [Finset.mem_singleton.1 hb];exact hidx_alg_E) haEidx
 have hK_eq_ESK : K = sfA E (S_K : Set L) := by
  apply le_antisymm
  ·
   rw [sfA_le]
   refine ⟨hM_le_Eidx.trans (sfA_mono le_rfl (by simp [S_K])),?_⟩
   exact (Finset.coe_subset.2 (Finset.subset_insert (t idx) S_gen)).trans
    (sub_sfA E _)
  ·
   rw [sfA_le]
   refine ⟨hEK,?_⟩
   intro a ha
   rcases Finset.mem_insert.1 ha with rfl | hS
   · exact htK idx
   · exact sub_sfA M _ hS
 exact ax_trace_norm_contradiction C t F hCF T hT_trans_F K hCK htK S_K hS_K_alg hK_eq_ESK
  pd hchain u_b hub_ind A_tot B a₀ hB_ne rfl hpd_A_tot
end MainTheorem
end MO440308.Ax
namespace MO440308.Puiseux
open scoped BigOperators
section SubstPow
noncomputable def substPowPos (N : ℕ) (hN : 1 ≤ N) : PowerSeries ℂ →+* PowerSeries ℂ where
 toFun f := PowerSeries.mk fun n => if N ∣ n then PowerSeries.coeff (n / N) f else 0
 map_one' := by
  ext n
  simp only [PowerSeries.coeff_mk,PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn;simp
  ·
   rw [if_neg hn]
   by_cases hdiv : N ∣ n
   ·
    rw [if_pos hdiv]
    have hpos : n / N ≠ 0 := by
     rcases hdiv with ⟨k,rfl⟩
     have hk : k ≠ 0 := fun h => hn (by simp [h])
     rw [Nat.mul_div_cancel_left _ hN]
     exact hk
    rw [if_neg hpos]
   · rw [if_neg hdiv]
 map_mul' f g := by
  ext n
  simp only [PowerSeries.coeff_mk,PowerSeries.coeff_mul]
  by_cases hdiv : N ∣ n
  ·
   rcases hdiv with ⟨m,rfl⟩
   rw [if_pos (dvd_mul_right N m),Nat.mul_div_cancel_left _ hN]
   symm
   rw [← Finset.sum_subset (s₁ := (Finset.HasAntidiagonal.antidiagonal m).image (fun p => (N * p.1,N * p.2)))
    (s₂ := Finset.HasAntidiagonal.antidiagonal (N * m))]
   ·
    rw [Finset.sum_image]
    ·
     refine Finset.sum_congr rfl fun p _ => ?_
     simp only [dvd_mul_right,↓reduceIte,Nat.mul_div_cancel_left _ hN]
    ·
     intro a _ b _ hab
     simp only [Prod.mk.injEq] at hab
     exact Prod.ext (Nat.eq_of_mul_eq_mul_left hN hab.1) (Nat.eq_of_mul_eq_mul_left hN hab.2)
   ·
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨q,hq,rfl⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
    rw [← mul_add,hq]
   ·
    intro p hp hnot
    by_cases h1 : N ∣ p.1
    ·
     by_cases h2 : N ∣ p.2
     ·
      exfalso
      apply hnot
      rcases h1 with ⟨a,ha⟩
      rcases h2 with ⟨b,hb⟩
      refine Finset.mem_image.2 ⟨(a,b),?_,Prod.ext ha.symm hb.symm⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      apply Nat.eq_of_mul_eq_mul_left hN
      rw [mul_add,← ha,← hb,hp]
     · simp [h2]
    · simp [h1]
  ·
   rw [if_neg hdiv]
   symm
   refine Finset.sum_eq_zero fun p hp => ?_
   by_cases h1 : N ∣ p.1
   ·
    by_cases h2 : N ∣ p.2
    ·
     exfalso
     apply hdiv
     rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
     exact dvd_add h1 h2
    · simp [h2]
   · simp [h1]
 map_zero' := by
  ext n;simp
 map_add' f g := by
  ext n
  simp only [PowerSeries.coeff_mk,map_add]
  split_ifs <;> simp
noncomputable def substPow (N : ℕ) : PowerSeries ℂ →+* PowerSeries ℂ :=
 if h : 1 ≤ N then substPowPos N h else PowerSeries.C.comp PowerSeries.constantCoeff
lemma coeff_substPow {N : ℕ} (hN : 1 ≤ N) (n : ℕ) (f : PowerSeries ℂ) :
  PowerSeries.coeff n (substPow N f) =
   if N ∣ n then PowerSeries.coeff (n / N) f else 0 := by
 simp [substPow,dif_pos hN,substPowPos]
lemma coeff_substPow_mul {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (f : PowerSeries ℂ) :
  PowerSeries.coeff (N * k) (substPow N f) = PowerSeries.coeff k f := by
 rw [coeff_substPow hN,if_pos (dvd_mul_right N k),Nat.mul_div_cancel_left _ hN]
lemma constantCoeff_substPow {N : ℕ} (hN : 1 ≤ N) (f : PowerSeries ℂ) :
  PowerSeries.constantCoeff (substPow N f) = PowerSeries.constantCoeff f := by
 rw [← PowerSeries.coeff_zero_eq_constantCoeff,coeff_substPow hN]
 simp
lemma substPow_C {N : ℕ} (hN : 1 ≤ N) (c : ℂ) :
  substPow N (PowerSeries.C c) = PowerSeries.C c := by
 ext n
 rw [coeff_substPow hN]
 cases n with
 | zero => simp
 | succ k =>
   simp only [PowerSeries.coeff_succ_C]
   split_ifs with hdiv
   ·
    have hpos : (k + 1) / N ≠ 0 := by
     rcases hdiv with ⟨m,hm⟩
     have hm0 : m ≠ 0 := by intro h;rw [h,mul_zero] at hm;exact Nat.succ_ne_zero k hm
     rw [hm,Nat.mul_div_cancel_left _ hN]
     exact hm0
    rw [PowerSeries.coeff_C,if_neg hpos]
   · rfl
lemma substPow_X {N : ℕ} (hN : 1 ≤ N) :
  substPow N PowerSeries.X = (PowerSeries.X : PowerSeries ℂ) ^ N := by
 ext n
 rw [coeff_substPow hN,PowerSeries.coeff_X_pow]
 by_cases hn : n = N
 · subst hn;simp [Nat.div_self hN]
 ·
  rw [if_neg hn]
  split_ifs with hdiv
  ·
   have hne1 : n / N ≠ 1 := by
    intro h1
    apply hn
    rcases hdiv with ⟨k,rfl⟩
    rw [Nat.mul_div_cancel_left _ hN] at h1
    simp [h1]
   rw [PowerSeries.coeff_X,if_neg hne1]
  · rfl
lemma substPow_one (f : PowerSeries ℂ) : substPow 1 f = f := by
 ext n
 rw [coeff_substPow le_rfl]
 simp
lemma substPow_comp {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (f : PowerSeries ℂ) :
  substPow M (substPow N f) = substPow (M * N) f := by
 have hMN : 1 ≤ M * N := Nat.mul_pos hM hN
 ext n
 rw [coeff_substPow hM,coeff_substPow hMN]
 by_cases hMdiv : M ∣ n
 ·
  rw [if_pos hMdiv,coeff_substPow hN]
  rcases hMdiv with ⟨k,rfl⟩
  rw [Nat.mul_div_cancel_left _ hM]
  by_cases hNdiv : N ∣ k
  ·
   rcases hNdiv with ⟨j,rfl⟩
   rw [if_pos (dvd_mul_right N j),Nat.mul_div_cancel_left _ hN]
   have hdiv' : M * N ∣ M * (N * j) := ⟨j,by ring⟩
   rw [if_pos hdiv',← mul_assoc,Nat.mul_div_cancel_left _ hMN]
  ·
   rw [if_neg hNdiv,if_neg]
   rintro ⟨j,hj⟩
   apply hNdiv
   refine ⟨j,Nat.eq_of_mul_eq_mul_left hM ?_⟩
   linarith
 ·
  rw [if_neg hMdiv,if_neg]
  intro hdiv
  exact hMdiv ((dvd_mul_right M N).trans hdiv)
lemma substPow_injective {N : ℕ} (hN : 1 ≤ N) : Function.Injective (substPow N) := by
 intro f g h
 ext k
 have hc := congrArg (PowerSeries.coeff (N * k)) h
 rwa [coeff_substPow_mul hN,coeff_substPow_mul hN] at hc
lemma substPow_eq_subst_X_pow {N : ℕ} (hN : 1 ≤ N) (f : PowerSeries ℂ) :
  substPow N f = PowerSeries.subst ((PowerSeries.X : PowerSeries ℂ) ^ N) f := by
 ext n
 rw [coeff_substPow hN,PowerSeries.coeff_subst_X_pow (Nat.ne_of_gt hN)]
 simp
lemma substPow_mvSubst {p : ℕ} {N : ℕ} (hN : 1 ≤ N)
  (η : Fin p → PowerSeries ℂ) (hη0 : ∀ i,PowerSeries.constantCoeff (η i) = 0)
  (F : MvPowerSeries (Fin p) ℂ) :
  substPow N (MvPowerSeries.subst η F) =
   MvPowerSeries.subst (fun i => substPow N (η i)) F := by
 have hhs_η : MvPowerSeries.HasSubst η :=
  MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i => by
   have h0 : MvPowerSeries.constantCoeff (η i) = 0 := hη0 i
   rw [h0];exact IsNilpotent.zero
 have hhs_X : MvPowerSeries.HasSubst (fun _ : Unit => (PowerSeries.X : PowerSeries ℂ) ^ N) :=
  MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun _ => by
   have h0 : MvPowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℂ) ^ N) = 0 := by
    change PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℂ) ^ N) = 0
    rw [map_pow,PowerSeries.constantCoeff_X,zero_pow (Nat.ne_of_gt hN)]
   rw [h0];exact IsNilpotent.zero
 rw [substPow_eq_subst_X_pow hN]
 have hcomp := congrFun (MvPowerSeries.subst_comp_subst hhs_η hhs_X) F
 simp only [Function.comp_apply] at hcomp
 change MvPowerSeries.subst (fun _ : Unit => (PowerSeries.X : PowerSeries ℂ) ^ N)
   (MvPowerSeries.subst η F) = _
 rw [hcomp]
 congr 1
 funext i
 exact (substPow_eq_subst_X_pow hN (η i)).symm
end SubstPow
section HenselLift
noncomputable def polySlice (W : Polynomial (PowerSeries ℂ)) (n : ℕ) : Polynomial ℂ :=
 ∑ j ∈ Finset.range (W.natDegree + 1),Polynomial.monomial j (PowerSeries.coeff n (W.coeff j))
lemma coeff_polySlice (W : Polynomial (PowerSeries ℂ)) (n j : ℕ) :
  (polySlice W n).coeff j = PowerSeries.coeff n (W.coeff j) := by
 unfold polySlice
 rw [Polynomial.finsetSum_coeff]
 by_cases hj : j < W.natDegree + 1
 ·
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij;simp [Polynomial.coeff_monomial,hij]
  · intro h;exact absurd (Finset.mem_range.2 hj) h
 ·
  have hzero : W.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hzero,map_zero]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hij : i ≠ j := by have := Finset.mem_range.1 hi;omega
  simp [Polynomial.coeff_monomial,hij]
lemma polySlice_zero (W : Polynomial (PowerSeries ℂ)) :
  polySlice W 0 = W.map PowerSeries.constantCoeff := by
 ext j
 rw [coeff_polySlice,Polynomial.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff]
noncomputable def henselSeq (W : Polynomial (PowerSeries ℂ)) (P₀ Q₀ V : Polynomial ℂ) :
  ℕ → Polynomial ℂ × Polynomial ℂ
 | 0 => (P₀,Q₀)
 | m + 1 =>
   let R := polySlice W (m + 1) -
    ∑ k ∈ (Finset.Ico 1 (m + 1)).attach,
     (henselSeq W P₀ Q₀ V k.1).1 * (henselSeq W P₀ Q₀ V (m + 1 - k.1)).2
   let p := (V * R) % P₀
   let q := (R - p * Q₀) / P₀
   (p,q)
termination_by n => n
decreasing_by
 · exact (Finset.mem_Ico.1 k.2).2
 · have := (Finset.mem_Ico.1 k.2).1;omega
lemma henselSeq_zero (W : Polynomial (PowerSeries ℂ)) (P₀ Q₀ V : Polynomial ℂ) :
  henselSeq W P₀ Q₀ V 0 = (P₀,Q₀) := by
 rw [henselSeq]
lemma henselSeq_succ (W : Polynomial (PowerSeries ℂ)) (P₀ Q₀ V : Polynomial ℂ) (m : ℕ) :
  henselSeq W P₀ Q₀ V (m + 1) =
   let R := polySlice W (m + 1) -
    ∑ k ∈ Finset.Ico 1 (m + 1),(henselSeq W P₀ Q₀ V k).1 * (henselSeq W P₀ Q₀ V (m + 1 - k)).2
   let p := (V * R) % P₀
   let q := (R - p * Q₀) / P₀
   (p,q) := by
 conv_lhs => rw [henselSeq]
 have hsum : ∑ k ∈ (Finset.Ico 1 (m + 1)).attach,
   (henselSeq W P₀ Q₀ V k.1).1 * (henselSeq W P₀ Q₀ V (m + 1 - k.1)).2 =
   ∑ k ∈ Finset.Ico 1 (m + 1),(henselSeq W P₀ Q₀ V k).1 * (henselSeq W P₀ Q₀ V (m + 1 - k)).2 :=
  Finset.sum_attach (Finset.Ico 1 (m + 1)) (fun k => (henselSeq W P₀ Q₀ V k).1 * (henselSeq W P₀ Q₀ V (m + 1 - k)).2)
 dsimp only
 rw [hsum]
theorem hensel_lift (W : Polynomial (PowerSeries ℂ)) (hW : W.Monic)
  (P₀ Q₀ : Polynomial ℂ) (hP₀ : P₀.Monic) (hQ₀ : Q₀.Monic)
  (hcop : IsCoprime P₀ Q₀)
  (hfac : W.map PowerSeries.constantCoeff = P₀ * Q₀) :
  ∃ P Q : Polynomial (PowerSeries ℂ),
   P.Monic ∧ Q.Monic ∧
   P.natDegree = P₀.natDegree ∧ Q.natDegree = Q₀.natDegree ∧
   W = P * Q := by
 classical
 rcases hcop with ⟨U,V,hUV⟩
 let d₁ := P₀.natDegree
 let d₂ := Q₀.natDegree
 have hWdeg : W.natDegree = d₁ + d₂ := by
  have hmap_deg : (W.map PowerSeries.constantCoeff).natDegree = W.natDegree :=
   hW.natDegree_map PowerSeries.constantCoeff
  rw [← hmap_deg,hfac,Polynomial.natDegree_mul hP₀.ne_zero hQ₀.ne_zero]
 let build : ℕ → Polynomial ℂ × Polynomial ℂ := henselSeq W P₀ Q₀ V
 have hbuild0 : build 0 = (P₀,Q₀) := henselSeq_zero W P₀ Q₀ V
 have hbuild_spec : ∀ n : ℕ,
   (∑ k ∈ Finset.range (n + 1),(build k).1 * (build (n - k)).2 = polySlice W n) ∧
   (n ≠ 0 → (∀ j ≥ d₁,(build n).1.coeff j = 0) ∧ (∀ j ≥ d₂,(build n).2.coeff j = 0)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨?_,fun h => absurd rfl h⟩
      simp [hbuild0,polySlice_zero,hfac]
    | succ m =>
      let R := polySlice W (m + 1) -
       ∑ k ∈ Finset.Ico 1 (m + 1),(build k).1 * (build (m + 1 - k)).2
      let p := (V * R) % P₀
      let q := (R - p * Q₀) / P₀
      have hbuild_eq : build (m + 1) = (p,q) := henselSeq_succ W P₀ Q₀ V m
      have hdvd : P₀ ∣ R - p * Q₀ := by
       have hdiv := EuclideanDomain.div_add_mod (V * R) P₀
       have hp_eq : p = V * R - P₀ * ((V * R) / P₀) := by
        calc p = P₀ * ((V * R) / P₀) + p - P₀ * ((V * R) / P₀) := by ring
          _ = V * R - P₀ * ((V * R) / P₀) := by rw [hdiv]
       have hcalc : R - p * Q₀ = P₀ * (U * R + ((V * R) / P₀) * Q₀) := by
        rw [hp_eq]
        calc R - (V * R - P₀ * ((V * R) / P₀)) * Q₀
            = (1 - V * Q₀) * R + P₀ * (((V * R) / P₀) * Q₀) := by ring
          _ = (U * P₀) * R + P₀ * (((V * R) / P₀) * Q₀) := by
                rw [show 1 - V * Q₀ = U * P₀ by linear_combination -hUV]
          _ = P₀ * (U * R + ((V * R) / P₀) * Q₀) := by ring
       exact ⟨U * R + ((V * R) / P₀) * Q₀,hcalc⟩
      have hlin : p * Q₀ + P₀ * q = R := by
       have hmul : P₀ * q = R - p * Q₀ := EuclideanDomain.mul_div_cancel' hP₀.ne_zero hdvd
       rw [hmul];ring
      have hR_deg : ∀ j ≥ d₁ + d₂,R.coeff j = 0 := by
       intro j hj
       dsimp [R]
       rw [Polynomial.coeff_sub,coeff_polySlice,Polynomial.finsetSum_coeff]
       have hWj : PowerSeries.coeff (m + 1) (W.coeff j) = 0 := by
        by_cases hjeq : j = d₁ + d₂
        ·
         subst hjeq
         rw [← hWdeg,hW.coeff_natDegree,PowerSeries.coeff_one,if_neg (Nat.succ_ne_zero m)]
        ·
         have hgt : W.natDegree < j := by omega
         rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt,map_zero]
       rw [hWj,zero_sub,neg_eq_zero]
       refine Finset.sum_eq_zero fun k hk => ?_
       have hk1 : 1 ≤ k := (Finset.mem_Ico.1 hk).1
       have hkm : k < m + 1 := (Finset.mem_Ico.1 hk).2
       have hk_ih := (ih k hkm).2 (by omega)
       have hmk_ih := (ih (m + 1 - k) (by omega)).2 (by omega)
       rw [Polynomial.coeff_mul]
       refine Finset.sum_eq_zero fun ab hab => ?_
       have hab_sum : ab.1 + ab.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
       by_cases h1 : d₁ ≤ ab.1
       · rw [hk_ih.1 ab.1 h1,zero_mul]
       ·
        have h2 : d₂ ≤ ab.2 := by omega
        rw [hmk_ih.2 ab.2 h2,mul_zero]
      have hp_deg : ∀ j ≥ d₁,p.coeff j = 0 := by
       intro j hj
       by_cases hd₁ : d₁ = 0
       ·
        have hP₀1 : P₀ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP₀ hd₁
        have hp0 : p = 0 := by dsimp [p];rw [hP₀1,EuclideanDomain.mod_one]
        rw [hp0,Polynomial.coeff_zero]
       ·
        have hlt : p.natDegree < d₁ := Polynomial.natDegree_mod_lt (V * R) (by
         intro h0;exact hd₁ (by simpa [d₁] using h0))
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hq_deg : ∀ j ≥ d₂,q.coeff j = 0 := by
       intro j hj
       by_contra hqne
       have hq_ne0 : q ≠ 0 := fun h0 => hqne (by rw [h0,Polynomial.coeff_zero])
       have hq_ge : d₂ ≤ q.natDegree := hj.trans (Polynomial.le_natDegree_of_ne_zero hqne)
       have hPq_deg : (P₀ * q).natDegree = d₁ + q.natDegree :=
        Polynomial.natDegree_mul hP₀.ne_zero hq_ne0
       have hPq_ge : d₁ + d₂ ≤ (P₀ * q).natDegree := by omega
       set degPq := (P₀ * q).natDegree
       have hPq_lc : (P₀ * q).coeff degPq ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.2 (mul_ne_zero hP₀.ne_zero hq_ne0)
       have hPq_eq : P₀ * q = R - p * Q₀ := EuclideanDomain.mul_div_cancel' hP₀.ne_zero hdvd
       apply hPq_lc
       rw [hPq_eq,Polynomial.coeff_sub,hR_deg degPq hPq_ge,zero_sub,neg_eq_zero,
        Polynomial.coeff_mul]
       refine Finset.sum_eq_zero fun ab hab => ?_
       have hab_sum : ab.1 + ab.2 = degPq := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
       by_cases h1 : d₁ ≤ ab.1
       · rw [hp_deg ab.1 h1,zero_mul]
       ·
        have h2 : d₂ < ab.2 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2,mul_zero]
      refine ⟨?_,fun _ => ⟨by rw [hbuild_eq];exact hp_deg,by rw [hbuild_eq];exact hq_deg⟩⟩
      rw [Finset.sum_range_succ,Nat.sub_self,Finset.sum_range_succ']
      simp only [Nat.sub_zero,hbuild0,hbuild_eq]
      have hIco : ∑ k ∈ Finset.range m,(build (k + 1)).1 * (build (m + 1 - (k + 1))).2 =
        ∑ k ∈ Finset.Ico 1 (m + 1),(build k).1 * (build (m + 1 - k)).2 := by
       refine Finset.sum_bij' (fun k _ => k + 1) (fun k _ => k - 1) ?_ ?_ ?_ ?_ ?_
       · intro k hk;rw [Finset.mem_range] at hk;rw [Finset.mem_Ico];omega
       · intro k hk;rw [Finset.mem_Ico] at hk;rw [Finset.mem_range];omega
       · intro k _;omega
       · intro k hk;rw [Finset.mem_Ico] at hk;omega
       · intro k _;rfl
      rw [hIco]
      change (∑ k ∈ Finset.Ico 1 (m + 1),(build k).1 * (build (m + 1 - k)).2) + P₀ * q + p * Q₀ =
       polySlice W (m + 1)
      linear_combination hlin
 let P : Polynomial (PowerSeries ℂ) :=
  ∑ j ∈ Finset.range (d₁ + 1),
   Polynomial.monomial j (PowerSeries.mk fun n => (build n).1.coeff j)
 let Q : Polynomial (PowerSeries ℂ) :=
  ∑ j ∈ Finset.range (d₂ + 1),
   Polynomial.monomial j (PowerSeries.mk fun n => (build n).2.coeff j)
 have hP_coeff : ∀ j n,PowerSeries.coeff n (P.coeff j) = (build n).1.coeff j := by
  intro j n
  dsimp [P]
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j < d₁ + 1
  ·
   rw [Finset.sum_eq_single j]
   · simp
   · intro i _ hij;simp [Polynomial.coeff_monomial,hij]
   · intro h;exact absurd (Finset.mem_range.2 hj) h
  ·
   have hzero : (∑ x ∈ Finset.range (d₁ + 1),
     (Polynomial.monomial x (PowerSeries.mk fun n => (build n).1.coeff x)).coeff j) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hij : i ≠ j := by have := Finset.mem_range.1 hi;omega
    simp [Polynomial.coeff_monomial,hij]
   rw [hzero,map_zero]
   cases n with
   | zero => rw [hbuild0];dsimp only;exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [d₁] at hj;omega)).symm
   | succ m => exact ((hbuild_spec (m + 1)).2 (Nat.succ_ne_zero m)).1 j (by omega) |>.symm
 have hQ_coeff : ∀ j n,PowerSeries.coeff n (Q.coeff j) = (build n).2.coeff j := by
  intro j n
  dsimp [Q]
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j < d₂ + 1
  ·
   rw [Finset.sum_eq_single j]
   · simp
   · intro i _ hij;simp [Polynomial.coeff_monomial,hij]
   · intro h;exact absurd (Finset.mem_range.2 hj) h
  ·
   have hzero : (∑ x ∈ Finset.range (d₂ + 1),
     (Polynomial.monomial x (PowerSeries.mk fun n => (build n).2.coeff x)).coeff j) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hij : i ≠ j := by have := Finset.mem_range.1 hi;omega
    simp [Polynomial.coeff_monomial,hij]
   rw [hzero,map_zero]
   cases n with
   | zero => rw [hbuild0];dsimp only;exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [d₂] at hj;omega)).symm
   | succ m => exact ((hbuild_spec (m + 1)).2 (Nat.succ_ne_zero m)).2 j (by omega) |>.symm
 have hP_top : P.coeff d₁ = 1 := by
  ext n
  rw [hP_coeff,PowerSeries.coeff_one]
  cases n with
  | zero => rw [hbuild0];dsimp only [d₁];simpa using hP₀.coeff_natDegree
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero m)]
    exact ((hbuild_spec (m + 1)).2 (Nat.succ_ne_zero m)).1 d₁ le_rfl
 have hQ_top : Q.coeff d₂ = 1 := by
  ext n
  rw [hQ_coeff,PowerSeries.coeff_one]
  cases n with
  | zero => rw [hbuild0];dsimp only [d₂];simpa using hQ₀.coeff_natDegree
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero m)]
    exact ((hbuild_spec (m + 1)).2 (Nat.succ_ne_zero m)).2 d₂ le_rfl
 have hP_deg : P.natDegree = d₁ := by
  apply le_antisymm
  ·
   rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
   intro j hj;ext n;rw [hP_coeff,map_zero]
   cases n with
   | zero => rw [hbuild0];exact Polynomial.coeff_eq_zero_of_natDegree_lt hj
   | succ m => exact ((hbuild_spec (m + 1)).2 (Nat.succ_ne_zero m)).1 j (by omega)
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [hP_top];exact one_ne_zero)
 have hQ_deg : Q.natDegree = d₂ := by
  apply le_antisymm
  ·
   rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
   intro j hj;ext n;rw [hQ_coeff,map_zero]
   cases n with
   | zero => rw [hbuild0];exact Polynomial.coeff_eq_zero_of_natDegree_lt hj
   | succ m => exact ((hbuild_spec (m + 1)).2 (Nat.succ_ne_zero m)).2 j (by omega)
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [hQ_top];exact one_ne_zero)
 refine ⟨P,Q,?_,?_,hP_deg,hQ_deg,?_⟩
 · rw [Polynomial.Monic,Polynomial.leadingCoeff,hP_deg,hP_top]
 · rw [Polynomial.Monic,Polynomial.leadingCoeff,hQ_deg,hQ_top]
 ·
  ext j n
  rw [Polynomial.coeff_mul,map_sum]
  simp_rw [PowerSeries.coeff_mul,hP_coeff,hQ_coeff]
  rw [Finset.sum_comm]
  have hsum_eq : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
    ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal j,(build ab.1).1.coeff pq.1 * (build ab.2).2.coeff pq.2 =
    (∑ k ∈ Finset.range (n + 1),(build k).1 * (build (n - k)).2).coeff j := by
   rw [Polynomial.finsetSum_coeff]
   simp_rw [Polynomial.coeff_mul]
   refine Finset.sum_bij' (fun ab _ => ab.1) (fun k _ => (k,n - k)) ?_ ?_ ?_ ?_ ?_
   · intro ab hab;rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab;rw [Finset.mem_range];omega
   · intro k hk;rw [Finset.mem_range] at hk;rw [Finset.HasAntidiagonal.mem_antidiagonal];omega
   · intro ab hab;rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab;exact Prod.ext rfl (by omega)
   · intro k _;rfl
   ·
    intro ab hab
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hsub : n - ab.1 = ab.2 := by omega
    rw [hsub]
  rw [hsum_eq,(hbuild_spec n).1,coeff_polySlice]
end HenselLift
section PuiseuxSplitting
noncomputable def scalePoly {R : Type*} [CommRing R] (s : R) (d : ℕ) (P : Polynomial R) :
  Polynomial R :=
 ∑ j ∈ Finset.range (d + 1),Polynomial.monomial j (s ^ (d - j) * P.coeff j)
lemma coeff_scalePoly {R : Type*} [CommRing R] (s : R) (d : ℕ) (P : Polynomial R) (j : ℕ) :
  (scalePoly s d P).coeff j = if j ≤ d then s ^ (d - j) * P.coeff j else 0 := by
 unfold scalePoly
 rw [Polynomial.finsetSum_coeff]
 by_cases hj : j ≤ d
 ·
  rw [if_pos hj,Finset.sum_eq_single j]
  · simp
  · intro i _ hij;simp [Polynomial.coeff_monomial,hij]
  · intro h;exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) h
 ·
  rw [if_neg hj]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hij : i ≠ j := by have := Finset.mem_range.1 hi;omega
  simp [Polynomial.coeff_monomial,hij]
lemma scalePoly_mul_linear {R : Type*} [CommRing R] (s r : R) (d : ℕ) (P : Polynomial R)
  (hP : P.natDegree ≤ d) :
  scalePoly s (d + 1) (P * (Polynomial.X - Polynomial.C r)) =
   scalePoly s d P * (Polynomial.X - Polynomial.C (s * r)) := by
 ext j
 rw [coeff_scalePoly]
 have hmul : ∀ (Q : Polynomial R) (a : R) (j : ℕ),
   (Q * (Polynomial.X - Polynomial.C a)).coeff j =
    (if j = 0 then 0 else Q.coeff (j - 1)) - a * Q.coeff j := by
  intro Q a j
  rw [mul_sub,Polynomial.coeff_sub,mul_comm Q Polynomial.X,Polynomial.coeff_mul_C]
  cases j with
  | zero => simp [mul_comm]
  | succ k => simp [mul_comm]
 rw [hmul,hmul]
 cases j with
 | zero =>
   simp only [Nat.zero_le,↓reduceIte,tsub_zero,zero_sub,coeff_scalePoly,mul_neg]
   ring
 | succ k =>
   simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
   by_cases hk : k ≤ d
   ·
    have hks : k + 1 ≤ d + 1 := Nat.succ_le_succ hk
    rw [if_pos hks,coeff_scalePoly,if_pos hk,coeff_scalePoly]
    by_cases hk1 : k + 1 ≤ d
    ·
     rw [if_pos hk1]
     have hpow : s ^ (d + 1 - (k + 1)) = s ^ (d - k) := by congr 1;omega
     have hpow2 : s * s ^ (d - (k + 1)) = s ^ (d - k) := by
      rw [← pow_succ'];congr 1;omega
     rw [hpow]
     calc s ^ (d - k) * (P.coeff k - r * P.coeff (k + 1))
         = s ^ (d - k) * P.coeff k - r * (s ^ (d - k) * P.coeff (k + 1)) := by ring
       _ = s ^ (d - k) * P.coeff k - r * ((s * s ^ (d - (k + 1))) * P.coeff (k + 1)) := by
             rw [hpow2]
       _ = s ^ (d - k) * P.coeff k - s * r * (s ^ (d - (k + 1)) * P.coeff (k + 1)) := by ring
    ·
     rw [if_neg hk1]
     have hP0 : P.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
     rw [hP0]
     have hpow : d + 1 - (k + 1) = d - k := by omega
     rw [hpow];ring
   ·
    have hks : ¬ (k + 1 ≤ d + 1) := by omega
    rw [if_neg hks,coeff_scalePoly,if_neg hk,coeff_scalePoly,if_neg (by omega)]
    ring
lemma scalePoly_prod_linear {R : Type*} [CommRing R] (s : R) (d : ℕ) (r : Fin d → R) :
  scalePoly s d (∏ i : Fin d,(Polynomial.X - Polynomial.C (r i))) =
   ∏ i : Fin d,(Polynomial.X - Polynomial.C (s * r i)) := by
 induction d with
 | zero =>
   ext j
   rw [Finset.univ_eq_empty,Finset.prod_empty,Finset.prod_empty,coeff_scalePoly]
   cases j with
   | zero => simp
   | succ k => simp [Polynomial.coeff_one]
 | succ d ih =>
   rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc]
   have hdeg : (∏ i : Fin d,(Polynomial.X - Polynomial.C (r i.castSucc))).natDegree ≤ d := by
    calc (∏ i : Fin d,(Polynomial.X - Polynomial.C (r i.castSucc))).natDegree
        ≤ ∑ i : Fin d,(Polynomial.X - Polynomial.C (r i.castSucc)).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin d,1 := Finset.sum_le_sum (f := fun i : Fin d => (Polynomial.X - Polynomial.C (r i.castSucc)).natDegree)
          fun _ _ => Polynomial.natDegree_X_sub_C_le _
      _ = d := by simp
   rw [scalePoly_mul_linear s (r (Fin.last d)) d _ hdeg,ih (fun i => r i.castSucc)]
noncomputable def shiftRight (k : ℕ) (f : PowerSeries ℂ) : PowerSeries ℂ :=
 PowerSeries.mk fun n => PowerSeries.coeff (n + k) f
lemma X_pow_mul_shiftRight (k : ℕ) (f : PowerSeries ℂ)
  (hf : ∀ n < k,PowerSeries.coeff n f = 0) :
  (PowerSeries.X : PowerSeries ℂ) ^ k * shiftRight k f = f := by
 ext n
 rw [PowerSeries.coeff_X_pow_mul']
 split_ifs with hle
 · simp [shiftRight,Nat.sub_add_cancel hle]
 · exact (hf n (Nat.lt_of_not_ge hle)).symm
lemma complex_monic_dichotomy (W₀ : Polynomial ℂ) (hW₀ : W₀.Monic) (hd : 2 ≤ W₀.natDegree) :
  (∃ P₀ Q₀ : Polynomial ℂ,P₀.Monic ∧ Q₀.Monic ∧ IsCoprime P₀ Q₀ ∧
   1 ≤ P₀.natDegree ∧ 1 ≤ Q₀.natDegree ∧ W₀ = P₀ * Q₀) ∨
  (∃ c : ℂ,W₀ = (Polynomial.X - Polynomial.C c) ^ W₀.natDegree) := by
 have hdeg_pos : 0 < W₀.natDegree := by omega
 rcases IsAlgClosed.exists_root W₀ (by rw [Polynomial.degree_eq_natDegree hW₀.ne_zero];exact_mod_cast (by omega : W₀.natDegree ≠ 0)) with ⟨c,hc⟩
 let m := W₀.rootMultiplicity c
 have hm_pos : 1 ≤ m := by
  have : 0 < m := (Polynomial.rootMultiplicity_pos hW₀.ne_zero).2 hc
  omega
 have hdvd : (Polynomial.X - Polynomial.C c) ^ m ∣ W₀ := Polynomial.pow_rootMultiplicity_dvd W₀ c
 rcases hdvd with ⟨Q₀,hQ₀_eq⟩
 have hP₀_mon : ((Polynomial.X - Polynomial.C c) ^ m).Monic := (Polynomial.monic_X_sub_C c).pow m
 have hQ₀_mon : Q₀.Monic := by
  have hlc := congrArg Polynomial.leadingCoeff hQ₀_eq
  rw [hW₀.leadingCoeff,Polynomial.leadingCoeff_mul,hP₀_mon.leadingCoeff,one_mul] at hlc
  exact hlc.symm
 have hP₀_deg : ((Polynomial.X - Polynomial.C c) ^ m).natDegree = m := by
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
 have hdeg_sum : W₀.natDegree = m + Q₀.natDegree := by
  rw [hQ₀_eq,Polynomial.natDegree_mul hP₀_mon.ne_zero hQ₀_mon.ne_zero,hP₀_deg]
 by_cases hQ₀_deg : Q₀.natDegree = 0
 ·
  right
  have hQ1 : Q₀ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ₀_mon hQ₀_deg
  refine ⟨c,?_⟩
  rw [hdeg_sum,hQ₀_deg,add_zero,hQ₀_eq,hQ1,mul_one]
 ·
  left
  have hQ₀_ne_root : Q₀.eval c ≠ 0 := by
   intro hQc
   have hdvd1 : Polynomial.X - Polynomial.C c ∣ Q₀ := Polynomial.dvd_iff_isRoot.2 hQc
   rcases hdvd1 with ⟨R,rfl⟩
   have hdvd_succ : (Polynomial.X - Polynomial.C c) ^ (m + 1) ∣ W₀ := by
    refine ⟨R,?_⟩
    rw [hQ₀_eq,pow_succ];ring
   have hle := (Polynomial.le_rootMultiplicity_iff hW₀.ne_zero).2 hdvd_succ
   omega
  have hcop : IsCoprime ((Polynomial.X - Polynomial.C c) ^ m) Q₀ := by
   refine IsCoprime.pow_left ?_
   have hrem : Q₀ = (Polynomial.X - Polynomial.C c) * (Q₀ /ₘ (Polynomial.X - Polynomial.C c)) +
     Polynomial.C (Q₀.eval c) := by
    have h := Polynomial.modByMonic_add_div Q₀ (Polynomial.X - Polynomial.C c)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h
    linear_combination -h
   refine ⟨-(Polynomial.C (Q₀.eval c)⁻¹ * (Q₀ /ₘ (Polynomial.X - Polynomial.C c))),
    Polynomial.C (Q₀.eval c)⁻¹,?_⟩
   calc -(Polynomial.C (Q₀.eval c)⁻¹ * (Q₀ /ₘ (Polynomial.X - Polynomial.C c))) *
           (Polynomial.X - Polynomial.C c) + Polynomial.C (Q₀.eval c)⁻¹ * Q₀
       = Polynomial.C (Q₀.eval c)⁻¹ * (Q₀ - (Polynomial.X - Polynomial.C c) *
           (Q₀ /ₘ (Polynomial.X - Polynomial.C c))) := by ring
     _ = Polynomial.C (Q₀.eval c)⁻¹ * Polynomial.C (Q₀.eval c) := by
           congr 1;linear_combination hrem
     _ = 1 := by rw [← map_mul,inv_mul_cancel₀ hQ₀_ne_root,map_one]
  exact ⟨(Polynomial.X - Polynomial.C c) ^ m,Q₀,hP₀_mon,hQ₀_mon,hcop,
   by rw [hP₀_deg];exact hm_pos,by omega,hQ₀_eq⟩
theorem puiseux_splits : ∀ (d : ℕ) (W : Polynomial (PowerSeries ℂ)),
  W.Monic → W.natDegree = d →
  ∃ (N : ℕ),1 ≤ N ∧ ∃ roots : Fin d → PowerSeries ℂ,
   W.map (substPow N) = ∏ j : Fin d,(Polynomial.X - Polynomial.C (roots j)) := by
 classical
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
   intro W hW hWdeg
   have hsplit_coprime : ∀ (W' : Polynomial (PowerSeries ℂ)),W'.Monic → W'.natDegree = d →
     (∃ P₀ Q₀ : Polynomial ℂ,P₀.Monic ∧ Q₀.Monic ∧ IsCoprime P₀ Q₀ ∧
      1 ≤ P₀.natDegree ∧ 1 ≤ Q₀.natDegree ∧ W'.map PowerSeries.constantCoeff = P₀ * Q₀) →
     ∃ (N : ℕ),1 ≤ N ∧ ∃ roots : Fin d → PowerSeries ℂ,
      W'.map (substPow N) = ∏ j : Fin d,(Polynomial.X - Polynomial.C (roots j)) := by
    intro W' hW' hW'deg ⟨P₀,Q₀,hP₀,hQ₀,hcop,hd₁_pos,hd₂_pos,hfac⟩
    rcases hensel_lift W' hW' P₀ Q₀ hP₀ hQ₀ hcop hfac with ⟨P,Q,hP,hQ,hPdeg,hQdeg,hW'eq⟩
    have hsum_deg : P.natDegree + Q.natDegree = d := by
     rw [← hW'deg,hW'eq,Polynomial.natDegree_mul hP.ne_zero hQ.ne_zero]
    have hP_lt : P.natDegree < d := by omega
    have hQ_lt : Q.natDegree < d := by omega
    rcases ih P.natDegree hP_lt P hP rfl with ⟨N₁,hN₁,r₁,hr₁⟩
    rcases ih Q.natDegree hQ_lt Q hQ rfl with ⟨N₂,hN₂,r₂,hr₂⟩
    refine ⟨N₁ * N₂,Nat.mul_pos hN₁ hN₂,?_⟩
    let e : Fin d ≃ Fin P.natDegree ⊕ Fin Q.natDegree :=
     (finCongr hsum_deg.symm).trans finSumFinEquiv.symm
    let roots : Fin d → PowerSeries ℂ := fun j =>
     match e j with
     | Sum.inl i => substPow N₂ (r₁ i)
     | Sum.inr i => substPow N₁ (r₂ i)
    refine ⟨roots,?_⟩
    have hPmap : P.map (substPow (N₁ * N₂)) =
      ∏ i : Fin P.natDegree,(Polynomial.X - Polynomial.C (substPow N₂ (r₁ i))) := by
     have hcomp : P.map (substPow (N₁ * N₂)) = (P.map (substPow N₁)).map (substPow N₂) := by
      rw [Polynomial.map_map]
      congr 1
      refine RingHom.ext fun f => ?_
      simp only [RingHom.comp_apply,substPow_comp hN₂ hN₁,mul_comm N₂ N₁]
     rw [hcomp,hr₁,Polynomial.map_prod]
     refine Finset.prod_congr rfl fun i _ => by simp
    have hQmap : Q.map (substPow (N₁ * N₂)) =
      ∏ i : Fin Q.natDegree,(Polynomial.X - Polynomial.C (substPow N₁ (r₂ i))) := by
     have hcomp : Q.map (substPow (N₁ * N₂)) = (Q.map (substPow N₂)).map (substPow N₁) := by
      rw [Polynomial.map_map]
      congr 1
      refine RingHom.ext fun f => ?_
      simp only [RingHom.comp_apply,substPow_comp hN₁ hN₂]
     rw [hcomp,hr₂,Polynomial.map_prod]
     refine Finset.prod_congr rfl fun i _ => by simp
    rw [hW'eq,Polynomial.map_mul,hPmap,hQmap]
    symm
    rw [Fintype.prod_equiv e (fun j => Polynomial.X - Polynomial.C (roots j))
     (fun s => match s with
      | Sum.inl i => Polynomial.X - Polynomial.C (substPow N₂ (r₁ i))
      | Sum.inr i => Polynomial.X - Polynomial.C (substPow N₁ (r₂ i)))
     (fun j => by dsimp [roots];cases e j <;> rfl)]
    exact Fintype.prod_sum_type _
   match d with
   | 0 =>
     have hW1 : W = 1 := Polynomial.eq_one_of_monic_natDegree_zero hW hWdeg
     refine ⟨1,le_rfl,Fin.elim0,?_⟩
     simp [hW1]
   | 1 =>
     have hW1 : W = Polynomial.X - Polynomial.C (-W.coeff 0) := by
      refine Polynomial.ext fun j => ?_
      cases j with
      | zero => simp
      | succ k =>
        cases k with
        | zero =>
          rw [Polynomial.coeff_sub,Polynomial.coeff_X_one,Polynomial.coeff_C_succ,sub_zero]
          simpa [hWdeg] using hW.coeff_natDegree
        | succ m =>
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
           Polynomial.coeff_sub,Polynomial.coeff_X,if_neg (by omega),
           Polynomial.coeff_C_succ,sub_zero]
     refine ⟨1,le_rfl,fun _ => -W.coeff 0,?_⟩
     rw [hW1]
     simp [substPow_one]
   | d' + 2 =>
     let W₀ := W.map PowerSeries.constantCoeff
     have hW₀_mon : W₀.Monic := hW.map PowerSeries.constantCoeff
     have hW₀_deg : W₀.natDegree = d' + 2 := (hW.natDegree_map PowerSeries.constantCoeff).trans hWdeg
     rcases complex_monic_dichotomy W₀ hW₀_mon (by omega) with hcop | ⟨c,hW₀_pow⟩
     · exact hsplit_coprime W hW hWdeg hcop
     ·
      let shift : PowerSeries ℂ := -(((d' + 2 : ℕ) : ℂ)⁻¹ • W.coeff (d' + 1))
      let W₁ : Polynomial (PowerSeries ℂ) := W.comp (Polynomial.X + Polynomial.C shift)
      have hXshift_eq : Polynomial.X + Polynomial.C shift = Polynomial.X - Polynomial.C (-shift) := by
       conv_rhs => rw [map_neg,sub_neg_eq_add]
      have hXshift_mon : (Polynomial.X + Polynomial.C shift).Monic := by
       rw [hXshift_eq];exact Polynomial.monic_X_sub_C _
      have hXshift_deg : (Polynomial.X + Polynomial.C shift).natDegree = 1 := by
       rw [hXshift_eq];exact Polynomial.natDegree_X_sub_C _
      have hW₁_mon : W₁.Monic := hW.comp hXshift_mon (by rw [hXshift_deg];exact one_ne_zero)
      have hW₁_deg : W₁.natDegree = d' + 2 := by
       rw [Polynomial.natDegree_comp,hWdeg,hXshift_deg,mul_one]
      have hshift0 : PowerSeries.constantCoeff shift = c := by
       have hcW₀ : W₀.coeff (d' + 1) = -((d' + 2 : ℕ) : ℂ) * c := by
        rw [hW₀_pow,hW₀_deg]
        have hbin : (Polynomial.X - Polynomial.C c) ^ (d' + 2) =
          ∑ k ∈ Finset.range (d' + 3),
           Polynomial.C (((d' + 2).choose k : ℂ) * (-c) ^ (d' + 2 - k)) * Polynomial.X ^ k := by
         rw [sub_eq_add_neg,add_pow]
         refine Finset.sum_congr rfl fun k _ => ?_
         rw [← map_neg,← map_pow,← map_natCast Polynomial.C,map_mul]
         ring
        rw [hbin,Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single (d' + 1)]
        ·
         rw [Polynomial.coeff_C_mul_X_pow,if_pos rfl,Nat.choose_succ_self_right]
         have hsub : d' + 2 - (d' + 1) = 1 := by omega
         rw [hsub,pow_one];ring
        · intro k _ hk;rw [Polynomial.coeff_C_mul_X_pow,if_neg hk.symm]
        · intro h;exact absurd (Finset.mem_range.2 (by omega)) h
       have hWcoeff : PowerSeries.constantCoeff (W.coeff (d' + 1)) = W₀.coeff (d' + 1) := by
        simp [W₀]
       dsimp [shift]
       rw [PowerSeries.smul_eq_C_mul,map_neg,map_mul,PowerSeries.constantCoeff_C,hWcoeff,hcW₀]
       have hd_ne : ((d' + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
       field_simp [hd_ne]
      have hW₁_0 : W₁.map PowerSeries.constantCoeff = Polynomial.X ^ (d' + 2) := by
       dsimp [W₁]
       rw [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,
        hshift0]
       change W₀.comp (Polynomial.X + Polynomial.C c) = _
       rw [hW₀_pow,hW₀_deg,Polynomial.pow_comp,Polynomial.sub_comp,Polynomial.X_comp,
        Polynomial.C_comp]
       ring
      have hW₁_subtop : W₁.coeff (d' + 1) = 0 := by
       have hexp : W₁ = ∑ k ∈ Finset.range (d' + 3),
         Polynomial.C (W.coeff k) * (Polynomial.X + Polynomial.C shift) ^ k := by
        dsimp [W₁]
        rw [Polynomial.comp_eq_sum_left,Polynomial.sum_def]
        rw [Finset.sum_subset (s₂ := Finset.range (d' + 3)) (fun k hk => Finset.mem_range.2 (by
         have := Polynomial.le_natDegree_of_mem_supp k hk;omega))]
        intro k _ hk
        rw [Polynomial.notMem_support_iff.1 hk,map_zero,zero_mul]
       rw [hexp,Polynomial.finsetSum_coeff]
       have hterm : ∀ k ∈ Finset.range (d' + 3),
         (Polynomial.C (W.coeff k) * (Polynomial.X + Polynomial.C shift) ^ k).coeff (d' + 1) =
          if k = d' + 1 then W.coeff (d' + 1)
          else if k = d' + 2 then ((d' + 2 : ℕ) : PowerSeries ℂ) * shift
          else 0 := by
        intro k hk
        rw [Polynomial.coeff_C_mul]
        have hbin : ((Polynomial.X + Polynomial.C shift) ^ k).coeff (d' + 1) =
          if d' + 1 ≤ k then (k.choose (d' + 1) : PowerSeries ℂ) * shift ^ (k - (d' + 1))
          else 0 := by
         rw [add_pow,Polynomial.finsetSum_coeff]
         by_cases hle : d' + 1 ≤ k
         ·
          rw [if_pos hle,Finset.sum_eq_single (d' + 1)]
          ·
           rw [show Polynomial.X ^ (d' + 1) * Polynomial.C shift ^ (k - (d' + 1)) *
             ↑(k.choose (d' + 1)) =
             Polynomial.C ((k.choose (d' + 1) : PowerSeries ℂ) * shift ^ (k - (d' + 1))) *
              Polynomial.X ^ (d' + 1) by
            rw [map_mul,map_pow,map_natCast];ring]
           rw [Polynomial.coeff_C_mul_X_pow,if_pos rfl]
          ·
           intro j _ hj
           rw [show Polynomial.X ^ j * Polynomial.C shift ^ (k - j) * ↑(k.choose j) =
             Polynomial.C ((k.choose j : PowerSeries ℂ) * shift ^ (k - j)) *
              Polynomial.X ^ j by
            rw [map_mul,map_pow,map_natCast];ring]
           rw [Polynomial.coeff_C_mul_X_pow,if_neg hj.symm]
          · intro h;exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hle)) h
         ·
          rw [if_neg hle]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne : d' + 1 ≠ j := by have := Finset.mem_range.1 hj;omega
          rw [show Polynomial.X ^ j * Polynomial.C shift ^ (k - j) * ↑(k.choose j) =
            Polynomial.C ((k.choose j : PowerSeries ℂ) * shift ^ (k - j)) *
             Polynomial.X ^ j by
           rw [map_mul,map_pow,map_natCast];ring]
          rw [Polynomial.coeff_C_mul_X_pow,if_neg hne]
        rw [hbin]
        have hk_lt : k < d' + 3 := Finset.mem_range.1 hk
        by_cases h1 : k = d' + 1
        · subst h1;simp
        ·
         by_cases h2 : k = d' + 2
         ·
          subst h2
          rw [if_neg h1,if_pos rfl,if_pos (by omega)]
          have hlc : W.coeff (d' + 2) = 1 := by rw [← hWdeg];exact hW.coeff_natDegree
          have hsub : d' + 2 - (d' + 1) = 1 := by omega
          rw [hlc,one_mul,Nat.choose_succ_self_right,hsub,pow_one]
         · rw [if_neg h1,if_neg h2,if_neg (by omega),mul_zero]
       rw [Finset.sum_congr rfl hterm]
       rw [Finset.sum_range_succ,Finset.sum_range_succ]
       have hrest : ∑ x ∈ Finset.range (d' + 1),
         (if x = d' + 1 then W.coeff (d' + 1)
          else if x = d' + 2 then ((d' + 2 : ℕ) : PowerSeries ℂ) * shift else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx' := Finset.mem_range.1 hx
        rw [if_neg (by omega),if_neg (by omega)]
       rw [hrest,zero_add,if_pos rfl,if_neg (by omega),if_pos rfl]
       dsimp [shift]
       have hmul_smul : ((d' + 2 : ℕ) : PowerSeries ℂ) * (-(((d' + 2 : ℕ) : ℂ)⁻¹ • W.coeff (d' + 1))) =
         -(W.coeff (d' + 1)) := by
        rw [PowerSeries.smul_eq_C_mul,(map_natCast PowerSeries.C (d' + 2)).symm,mul_neg,
         ← mul_assoc,← map_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by omega)),
         map_one,one_mul]
       rw [hmul_smul,add_neg_cancel]
      suffices hW₁_split : ∃ (N : ℕ),1 ≤ N ∧ ∃ roots : Fin (d' + 2) → PowerSeries ℂ,
        W₁.map (substPow N) = ∏ j : Fin (d' + 2),(Polynomial.X - Polynomial.C (roots j)) by
       rcases hW₁_split with ⟨N,hN,roots,hroots⟩
       refine ⟨N,hN,fun j => roots j + substPow N shift,?_⟩
       have hW_rec : W = W₁.comp (Polynomial.X - Polynomial.C shift) := by
        dsimp [W₁]
        rw [Polynomial.comp_assoc]
        have hid : (Polynomial.X + Polynomial.C shift).comp (Polynomial.X - Polynomial.C shift) =
          Polynomial.X := by
         rw [Polynomial.add_comp,Polynomial.X_comp,Polynomial.C_comp];ring
        rw [hid,Polynomial.comp_X]
       rw [hW_rec,Polynomial.map_comp,hroots,Polynomial.map_sub,Polynomial.map_X,
        Polynomial.map_C,Polynomial.prod_comp]
       refine Finset.prod_congr rfl fun j _ => ?_
       rw [Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp,map_add]
       ring
      by_cases hall0 : ∀ j : Fin (d' + 2),W₁.coeff j.1 = 0
      ·
       refine ⟨1,le_rfl,fun _ => 0,?_⟩
       have hW₁_pow : W₁ = Polynomial.X ^ (d' + 2) := by
        ext j
        by_cases hj : j < d' + 2
        · rw [hall0 ⟨j,hj⟩,Polynomial.coeff_X_pow,if_neg (by omega)]
        ·
         by_cases hjeq : j = d' + 2
         · subst hjeq;rw [← hW₁_deg,hW₁_mon.coeff_natDegree,Polynomial.coeff_X_pow,if_pos rfl]
         ·
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
           Polynomial.coeff_X_pow,if_neg (by omega)]
       rw [hW₁_pow]
       simp
      ·
       push Not at hall0
       let S : Finset (Fin (d' + 2)) := Finset.univ.filter fun j => W₁.coeff j.1 ≠ 0
       have hS_ne : S.Nonempty := by
        rcases hall0 with ⟨j,hj⟩
        exact ⟨j,Finset.mem_filter.2 ⟨Finset.mem_univ j,hj⟩⟩
       have hv_ex : ∀ j ∈ S,∃ n : ℕ,PowerSeries.coeff n (W₁.coeff j.1) ≠ 0 := by
        intro j hj
        have hne : W₁.coeff j.1 ≠ 0 := (Finset.mem_filter.1 hj).2
        by_contra hall
        push Not at hall
        apply hne;ext n;exact hall n
       let v : Fin (d' + 2) → ℕ := fun j =>
        if hj : j ∈ S then Nat.find (hv_ex j hj) else 0
       have hv_spec : ∀ j ∈ S,PowerSeries.coeff (v j) (W₁.coeff j.1) ≠ 0 := fun j hj => by
        dsimp [v];rw [dif_pos hj];exact Nat.find_spec (hv_ex j hj)
       have hv_min : ∀ j ∈ S,∀ n < v j,PowerSeries.coeff n (W₁.coeff j.1) = 0 := fun j hj n hn => by
        dsimp [v] at hn;rw [dif_pos hj] at hn
        by_contra hne
        exact Nat.find_min (hv_ex j hj) hn hne
       have hv_pos : ∀ j ∈ S,1 ≤ v j := by
        intro j hj
        by_contra h0
        have hv0 : v j = 0 := by omega
        have hne := hv_spec j hj
        rw [hv0,PowerSeries.coeff_zero_eq_constantCoeff] at hne
        have hc0 : PowerSeries.constantCoeff (W₁.coeff j.1) = (W₁.map PowerSeries.constantCoeff).coeff j.1 :=
         (Polynomial.coeff_map _ _).symm
        rw [hc0,hW₁_0,Polynomial.coeff_X_pow,if_neg (Nat.ne_of_lt j.2)] at hne
        exact hne rfl
       let slope : Fin (d' + 2) → ℚ := fun j => (v j : ℚ) / ((d' + 2 - j.1 : ℕ) : ℚ)
       rcases Finset.exists_min_image S slope hS_ne with ⟨j₀,hj₀,hmin_slope⟩
       let p : ℕ := v j₀
       let q : ℕ := d' + 2 - j₀.1
       have hp_pos : 1 ≤ p := hv_pos j₀ hj₀
       have hq_pos : 1 ≤ q := by omega
       have hslope_le : ∀ j ∈ S,p * (d' + 2 - j.1) ≤ q * v j := by
        intro j hj
        have hle := hmin_slope j hj
        dsimp [slope] at hle
        have hq0 : (0 : ℚ) < ((d' + 2 - j₀.1 : ℕ) : ℚ) := Nat.cast_pos.2 (by omega)
        have hdj0 : (0 : ℚ) < ((d' + 2 - j.1 : ℕ) : ℚ) := Nat.cast_pos.2 (by omega)
        rw [div_le_div_iff₀ hq0 hdj0] at hle
        dsimp [p,q]
        have hnat : v j₀ * (d' + 2 - j.1) ≤ v j * (d' + 2 - j₀.1) := by exact_mod_cast hle
        linarith
       let W₂ := W₁.map (substPow q)
       let c_tilde : Fin (d' + 2) → PowerSeries ℂ := fun j =>
        shiftRight (p * (d' + 2 - j.1)) (substPow q (W₁.coeff j.1))
       have hc_tilde_eq : ∀ j : Fin (d' + 2),
         (PowerSeries.X : PowerSeries ℂ) ^ (p * (d' + 2 - j.1)) * c_tilde j =
          substPow q (W₁.coeff j.1) := by
        intro j
        apply X_pow_mul_shiftRight
        intro n hn
        by_cases hjS : j ∈ S
        ·
         rw [coeff_substPow hq_pos]
         split_ifs with hdiv
         ·
          apply hv_min j hjS
          have hle := hslope_le j hjS
          rcases hdiv with ⟨m,rfl⟩
          rw [Nat.mul_div_cancel_left _ hq_pos]
          have : q * m < q * v j := lt_of_lt_of_le hn hle
          exact Nat.lt_of_mul_lt_mul_left this
         · rfl
        ·
         have h0 : W₁.coeff j.1 = 0 := by
          by_contra hne;exact hjS (Finset.mem_filter.2 ⟨Finset.mem_univ j,hne⟩)
         rw [h0,map_zero,map_zero]
       let Wt : Polynomial (PowerSeries ℂ) :=
        Polynomial.X ^ (d' + 2) + ∑ j : Fin (d' + 2),Polynomial.monomial j.1 (c_tilde j)
       have hWt_coeff : ∀ j : ℕ,Wt.coeff j =
         if hj : j < d' + 2 then c_tilde ⟨j,hj⟩
         else if j = d' + 2 then 1 else 0 := by
        intro j
        dsimp [Wt]
        rw [Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.finsetSum_coeff]
        by_cases hj : j < d' + 2
        ·
         rw [dif_pos hj,if_neg (Nat.ne_of_lt hj),zero_add]
         rw [Finset.sum_eq_single ⟨j,hj⟩]
         · simp
         ·
          intro i _ hij
          rw [Polynomial.coeff_monomial,if_neg (fun h => hij (Fin.ext h))]
         · intro h;exact absurd (Finset.mem_univ _) h
        ·
         rw [dif_neg hj]
         have hsum0 : ∑ i : Fin (d' + 2),(Polynomial.monomial i.1 (c_tilde i)).coeff j = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          simp [Polynomial.coeff_monomial,Nat.ne_of_lt (lt_of_lt_of_le i.2 (Nat.le_of_not_lt hj))]
         rw [hsum0,add_zero]
       have hWt_deg : Wt.natDegree = d' + 2 := by
        apply le_antisymm
        ·
         rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
         intro j hj;rw [hWt_coeff,dif_neg (by omega),if_neg (by omega)]
        ·
         exact Polynomial.le_natDegree_of_ne_zero (by
          rw [hWt_coeff,dif_neg (by omega),if_pos rfl];exact one_ne_zero)
       have hWt_mon : Wt.Monic := by
        rw [Polynomial.Monic,Polynomial.leadingCoeff,hWt_deg,hWt_coeff,
         dif_neg (by omega),if_pos rfl]
       have hWt0_cop : ∃ P₀ Q₀ : Polynomial ℂ,P₀.Monic ∧ Q₀.Monic ∧ IsCoprime P₀ Q₀ ∧
         1 ≤ P₀.natDegree ∧ 1 ≤ Q₀.natDegree ∧
         Wt.map PowerSeries.constantCoeff = P₀ * Q₀ := by
        have hWt0_mon : (Wt.map PowerSeries.constantCoeff).Monic :=
         hWt_mon.map PowerSeries.constantCoeff
        have hWt0_deg : (Wt.map PowerSeries.constantCoeff).natDegree = d' + 2 :=
         (hWt_mon.natDegree_map PowerSeries.constantCoeff).trans hWt_deg
        rcases complex_monic_dichotomy (Wt.map PowerSeries.constantCoeff) hWt0_mon (by omega) with
         hcop | ⟨c',hc'⟩
        · exact hcop
        ·
         exfalso
         have hsubtop : (Wt.map PowerSeries.constantCoeff).coeff (d' + 1) = 0 := by
          rw [Polynomial.coeff_map,hWt_coeff,dif_pos (by omega)]
          dsimp [c_tilde]
          rw [hW₁_subtop,map_zero]
          have : shiftRight (p * (d' + 2 - (d' + 1))) (0 : PowerSeries ℂ) = 0 := by
           ext n;simp [shiftRight]
          rw [this,map_zero]
         have hc'0 : c' = 0 := by
          have hbin : ((Polynomial.X - Polynomial.C c') ^ (d' + 2)).coeff (d' + 1) =
            -((d' + 2 : ℕ) : ℂ) * c' := by
           have h1 : (Polynomial.X - Polynomial.C c') ^ (d' + 2) =
             ∑ k ∈ Finset.range (d' + 3),
              Polynomial.C (((d' + 2).choose k : ℂ) * (-c') ^ (d' + 2 - k)) *
               Polynomial.X ^ k := by
            rw [sub_eq_add_neg,add_pow]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← map_neg,← map_pow,← map_natCast Polynomial.C,map_mul]
            ring
           rw [h1,Polynomial.finsetSum_coeff,Finset.sum_eq_single (d' + 1)]
           ·
            rw [Polynomial.coeff_C_mul_X_pow,if_pos rfl,Nat.choose_succ_self_right]
            have hsub : d' + 2 - (d' + 1) = 1 := by omega
            rw [hsub,pow_one];ring
           · intro k _ hk;rw [Polynomial.coeff_C_mul_X_pow,if_neg hk.symm]
           · intro h;exact absurd (Finset.mem_range.2 (by omega)) h
          rw [hc',hWt0_deg,hbin] at hsubtop
          have hd_ne : -((d' + 2 : ℕ) : ℂ) ≠ 0 := neg_ne_zero.2 (Nat.cast_ne_zero.2 (by omega))
          exact (mul_eq_zero.mp hsubtop).resolve_left hd_ne
         have hj0_ne : (Wt.map PowerSeries.constantCoeff).coeff j₀.1 ≠ 0 := by
          rw [Polynomial.coeff_map,hWt_coeff,dif_pos j₀.2,
           ← PowerSeries.coeff_zero_eq_constantCoeff]
          dsimp [c_tilde,shiftRight]
          rw [PowerSeries.coeff_mk,zero_add,show p * (d' + 2 - j₀.1) = q * v j₀ by
           dsimp [p,q];ring,coeff_substPow_mul hq_pos]
          exact hv_spec j₀ hj₀
         rw [hc',hc'0,map_zero,sub_zero,hWt0_deg,Polynomial.coeff_X_pow,
          if_neg (Nat.ne_of_lt j₀.2)] at hj0_ne
         exact hj0_ne rfl
       rcases hsplit_coprime Wt hWt_mon hWt_deg hWt0_cop with ⟨M,hM,r_t,hr_t⟩
       have hW₂_scale : W₂ = scalePoly ((PowerSeries.X : PowerSeries ℂ) ^ p) (d' + 2) Wt := by
        ext j
        rw [coeff_scalePoly]
        dsimp [W₂]
        rw [Polynomial.coeff_map]
        by_cases hj : j < d' + 2
        · rw [if_pos (Nat.le_of_lt hj),hWt_coeff,dif_pos hj,← pow_mul,hc_tilde_eq ⟨j,hj⟩]
        ·
         by_cases hjeq : j = d' + 2
         ·
          subst hjeq
          rw [if_pos le_rfl,hWt_coeff,dif_neg (by omega),if_pos rfl,tsub_self,pow_zero,
           mul_one,← hW₁_deg,hW₁_mon.coeff_natDegree,map_one]
         · rw [if_neg (by omega),Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
       refine ⟨q * M,Nat.mul_pos hq_pos hM,
        fun i => (PowerSeries.X : PowerSeries ℂ) ^ (M * p) * r_t i,?_⟩
       have hmap_comp : W₁.map (substPow (q * M)) = W₂.map (substPow M) := by
        dsimp [W₂]
        rw [Polynomial.map_map]
        congr 1
        refine RingHom.ext fun f => ?_
        simp only [RingHom.comp_apply,substPow_comp hM hq_pos,mul_comm M q]
       rw [hmap_comp,hW₂_scale]
       have hmap_scale : (scalePoly ((PowerSeries.X : PowerSeries ℂ) ^ p) (d' + 2) Wt).map (substPow M) =
         scalePoly ((PowerSeries.X : PowerSeries ℂ) ^ (M * p)) (d' + 2) (Wt.map (substPow M)) := by
        refine Polynomial.ext fun j => ?_
        rw [Polynomial.coeff_map,coeff_scalePoly,coeff_scalePoly]
        split_ifs with hj
        ·
         rw [map_mul,map_pow,map_pow,substPow_X hM,← pow_mul,← pow_mul,← pow_mul,
          mul_assoc,Polynomial.coeff_map]
        · simp
       rw [hmap_scale,hr_t,scalePoly_prod_linear]
end PuiseuxSplitting
section SylvesterResultant
variable {R : Type*} [CommRing R]
noncomputable def sylvesterMat (d e : ℕ) (P Q : Polynomial R) : Matrix (Fin (d + e)) (Fin (d + e)) R :=
 Matrix.of fun r c =>
  if r.1 < e then (Polynomial.X ^ r.1 * P).coeff c.1
  else (Polynomial.X ^ (r.1 - e) * Q).coeff c.1
noncomputable def sylvesterRes (d e : ℕ) (P Q : Polynomial R) : R :=
 (sylvesterMat d e P Q).det
lemma sylvesterRes_map {S : Type*} [CommRing S] (φ : R →+* S) (d e : ℕ) (P Q : Polynomial R) :
  φ (sylvesterRes d e P Q) = sylvesterRes d e (P.map φ) (Q.map φ) := by
 unfold sylvesterRes
 rw [RingHom.map_det]
 congr 1
 refine Matrix.ext fun r c => ?_
 simp only [RingHom.mapMatrix_apply,Matrix.map_apply,sylvesterMat,Matrix.of_apply]
 split_ifs
 · rw [← Polynomial.coeff_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
 · rw [← Polynomial.coeff_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
lemma sylvesterRes_zero_left (e : ℕ) (Q : Polynomial R) :
  sylvesterRes 0 e 1 Q = 1 := by
 unfold sylvesterRes
 have hId : sylvesterMat 0 e (1 : Polynomial R) Q = 1 := by
  refine Matrix.ext fun r c => ?_
  simp only [sylvesterMat,Matrix.of_apply,Matrix.one_apply]
  have hr : r.1 < e := by omega
  rw [if_pos hr,mul_one,Polynomial.coeff_X_pow]
  by_cases hrc : r = c
  · subst hrc;simp
  ·
   have hval : c.1 ≠ r.1 := fun h => hrc (Fin.ext h.symm)
   rw [if_neg hval,if_neg hrc]
 rw [hId,Matrix.det_one]
lemma sylvesterRes_mul_linear (d e : ℕ) (a : R) (P Q : Polynomial R)
  (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ e) :
  sylvesterRes (d + 1) e ((Polynomial.X - Polynomial.C a) * P) Q =
   (-1 : R) ^ e * Q.eval a * sylvesterRes d e P Q := by
 let N := d + 1 + e
 let M := sylvesterMat (d + 1) e ((Polynomial.X - Polynomial.C a) * P) Q
 let L_row : Matrix (Fin N) (Fin N) R := Matrix.of fun r s =>
  if r = s then 1 else if e < r.1 ∧ s.1 + 1 = r.1 then -a else 0
 have hL_tri : L_row.BlockTriangular OrderDual.toDual := by
  intro r s hrs
  have hlt : r.1 < s.1 := hrs
  simp only [L_row,Matrix.of_apply]
  rw [if_neg (Fin.ne_of_lt hlt),if_neg (by omega)]
 have hL_det : L_row.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular L_row hL_tri]
  refine Finset.prod_eq_one fun r _ => by simp [L_row]
 let R_col : Matrix (Fin N) (Fin N) R := Matrix.of fun k c =>
  if c.1 = 0 then a ^ k.1 else if c.1 - 1 < k.1 then a ^ (k.1 - c.1) else 0
 have hR_tri : R_col.BlockTriangular OrderDual.toDual := by
  intro k c hkc
  have hlt : k.1 < c.1 := hkc
  simp only [R_col,Matrix.of_apply]
  rw [if_neg (by omega),if_neg (by omega)]
 have hR_det : R_col.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular R_col hR_tri]
  refine Finset.prod_eq_one fun k _ => ?_
  simp only [R_col,Matrix.of_apply]
  by_cases hk : k.1 = 0
  · rw [if_pos hk,hk,pow_zero]
  · rw [if_neg hk,if_pos (by omega),tsub_self,pow_zero]
 let col0 : Fin N := ⟨0,by dsimp [N];omega⟩
 have hvec_R0 : ∀ F : Polynomial R,(∀ k ≥ N,F.coeff k = 0) →
   ∑ k : Fin N,F.coeff k.1 * R_col k col0 = F.eval a := by
  intro F hF
  rw [Polynomial.eval_eq_sum_range' (n := N) (by
   by_cases hF0 : F = 0
   · subst hF0;dsimp [N];omega
   ·
    by_contra hle
    exact Polynomial.leadingCoeff_ne_zero.2 hF0 (hF F.natDegree (by omega)))]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => by simp [R_col,col0]
 have hvec_Rsucc : ∀ (G : Polynomial R) (c : Fin (d + e)),
   (∀ k ≥ d + e,G.coeff k = 0) →
   ∑ k : Fin N,((Polynomial.X - Polynomial.C a) * G).coeff k.1 *
    R_col k ⟨c.1 + 1,by dsimp [N];omega⟩ = G.coeff c.1 := by
  intro G c hG
  have hcoeff_lin : ∀ k : ℕ,((Polynomial.X - Polynomial.C a) * G).coeff k =
    (if k = 0 then 0 else G.coeff (k - 1)) - a * G.coeff k := by
   intro k
   rw [sub_mul,Polynomial.coeff_sub,Polynomial.coeff_C_mul]
   cases k with
   | zero => simp
   | succ m => simp [Polynomial.coeff_X_mul]
  have hsum_split : ∑ k : Fin N,((Polynomial.X - Polynomial.C a) * G).coeff k.1 *
    R_col k ⟨c.1 + 1,by dsimp [N];omega⟩ =
    ∑ k ∈ Finset.Ico (c.1 + 1) N,
     ((G.coeff (k - 1) - a * G.coeff k) * a ^ (k - (c.1 + 1))) := by
   have hrew : ∑ k : Fin N,((Polynomial.X - Polynomial.C a) * G).coeff k.1 *
     R_col k ⟨c.1 + 1,by dsimp [N];omega⟩ =
     ∑ k : Fin N,((Polynomial.X - Polynomial.C a) * G).coeff k.1 *
      (if c.1 < k.1 then a ^ (k.1 - (c.1 + 1)) else 0) :=
    Finset.sum_congr rfl fun k _ => by
     simp only [R_col,Matrix.of_apply,Nat.add_eq_zero_iff,one_ne_zero,and_false,
      ↓reduceIte,Nat.add_sub_cancel]
   rw [hrew]
   have hrange : (∑ k : Fin N,((Polynomial.X - Polynomial.C a) * G).coeff k.1 *
     if c.1 < k.1 then a ^ (k.1 - (c.1 + 1)) else 0) =
     ∑ k ∈ Finset.range N,((Polynomial.X - Polynomial.C a) * G).coeff k *
      if c.1 < k then a ^ (k - (c.1 + 1)) else 0 :=
    Fin.sum_univ_eq_sum_range (fun m : ℕ => ((Polynomial.X - Polynomial.C a) * G).coeff m *
     if c.1 < m then a ^ (m - (c.1 + 1)) else 0) N
   rw [hrange]
   rw [← Finset.sum_subset (fun k hk => Finset.mem_range.2 (Finset.mem_Ico.1 hk).2)]
   ·
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlo := (Finset.mem_Ico.1 hk).1
    rw [hcoeff_lin k,if_neg (by omega),if_pos (by omega)]
   ·
    intro k hk hnot
    have hle : k ≤ c.1 := by
     have := Finset.mem_range.1 hk
     rw [Finset.mem_Ico] at hnot
     omega
    rw [if_neg (by omega),mul_zero]
  rw [hsum_split]
  have htele : ∀ k ∈ Finset.Ico (c.1 + 1) N,
    (G.coeff (k - 1) - a * G.coeff k) * a ^ (k - (c.1 + 1)) =
     G.coeff (k - 1) * a ^ (k - 1 - c.1) - G.coeff k * a ^ (k - c.1) := by
   intro k hk
   have hlo := (Finset.mem_Ico.1 hk).1
   have h1 : k - (c.1 + 1) = k - 1 - c.1 := by omega
   have h2 : a * a ^ (k - (c.1 + 1)) = a ^ (k - c.1) := by
    rw [← pow_succ'];congr 1;omega
   calc (G.coeff (k - 1) - a * G.coeff k) * a ^ (k - (c.1 + 1))
       = G.coeff (k - 1) * a ^ (k - (c.1 + 1)) - G.coeff k * (a * a ^ (k - (c.1 + 1))) := by ring
     _ = G.coeff (k - 1) * a ^ (k - 1 - c.1) - G.coeff k * a ^ (k - c.1) := by rw [h2,h1]
  rw [Finset.sum_congr rfl htele]
  let len := d + e - c.1
  have hlen : c.1 + 1 + len = N := by dsimp [len,N];omega
  have hreindex : ∑ k ∈ Finset.Ico (c.1 + 1) N,
     (G.coeff (k - 1) * a ^ (k - 1 - c.1) - G.coeff k * a ^ (k - c.1)) =
    ∑ t ∈ Finset.range len,
     (G.coeff (c.1 + t) * a ^ t - G.coeff (c.1 + (t + 1)) * a ^ (t + 1)) := by
   refine Finset.sum_bij' (fun k _ => k - (c.1 + 1)) (fun t _ => c.1 + 1 + t) ?_ ?_ ?_ ?_ ?_
   · intro k hk;rw [Finset.mem_Ico] at hk;rw [Finset.mem_range];omega
   · intro t ht;rw [Finset.mem_range] at ht;rw [Finset.mem_Ico];omega
   · intro k hk;rw [Finset.mem_Ico] at hk;omega
   · intro t _;omega
   ·
    intro k hk
    rw [Finset.mem_Ico] at hk
    have h1 : k - 1 = c.1 + (k - (c.1 + 1)) := by omega
    have h2 : k - 1 - c.1 = k - (c.1 + 1) := by omega
    have h3 : c.1 + (k - (c.1 + 1) + 1) = k := by omega
    have h4 : k - c.1 = k - (c.1 + 1) + 1 := by omega
    rw [h2,h1,h3,h4]
  rw [hreindex,Finset.sum_range_sub' (fun t => G.coeff (c.1 + t) * a ^ t) len]
  have hG_top : G.coeff (c.1 + len) = 0 := hG (c.1 + len) (by dsimp [len];omega)
  simp [hG_top]
 let B := L_row * M * R_col
 have hLM : ∀ (r k : Fin N),(L_row * M) r k =
   if r.1 < e then (Polynomial.X ^ r.1 * ((Polynomial.X - Polynomial.C a) * P)).coeff k.1
   else if r.1 = e then Q.coeff k.1
   else ((Polynomial.X - Polynomial.C a) * (Polynomial.X ^ (r.1 - e - 1) * Q)).coeff k.1 := by
  intro r k
  rw [Matrix.mul_apply]
  by_cases hre : r.1 < e
  ·
   rw [if_pos hre,Finset.sum_eq_single r]
   · simp [L_row,M,sylvesterMat,hre]
   ·
    intro s _ hsr
    simp only [L_row,Matrix.of_apply,if_neg hsr.symm]
    rw [if_neg (by omega),zero_mul]
   · intro h;exact absurd (Finset.mem_univ r) h
  ·
   by_cases hreq : r.1 = e
   ·
    rw [if_neg hre,if_pos hreq,Finset.sum_eq_single r]
    · simp [L_row,M,sylvesterMat,hreq]
    ·
     intro s _ hsr
     simp only [L_row,Matrix.of_apply,if_neg hsr.symm]
     rw [if_neg (by omega),zero_mul]
    · intro h;exact absurd (Finset.mem_univ r) h
   ·
    rw [if_neg hre,if_neg hreq]
    have hr_gt : e < r.1 := by omega
    let r_prev : Fin N := ⟨r.1 - 1,by omega⟩
    have hne_prev : r ≠ r_prev := by intro h;have := congrArg Fin.val h;dsimp [r_prev] at this;omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
     ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne_prev.symm,Finset.mem_univ r_prev⟩)]
    have hrest0 : ∑ s ∈ (Finset.univ.erase r).erase r_prev,L_row r s * M s k = 0 := by
     refine Finset.sum_eq_zero fun s hs => ?_
     have h1 : s ≠ r_prev := (Finset.mem_erase.1 hs).1
     have h2 : s ≠ r := (Finset.mem_erase.1 (Finset.mem_erase.1 hs).2).1
     have hval : s.1 + 1 ≠ r.1 := fun h => h1 (Fin.ext (by dsimp [r_prev];omega))
     simp [L_row,h2.symm,hval]
    rw [hrest0,add_zero]
    have hL1 : L_row r r = 1 := by simp [L_row]
    have hL2 : L_row r r_prev = -a := by
     simp only [L_row,Matrix.of_apply,if_neg hne_prev]
     rw [if_pos ⟨hr_gt,by dsimp [r_prev];omega⟩]
    rw [hL1,one_mul,hL2]
    have hM1 : M r k = (Polynomial.X ^ (r.1 - e) * Q).coeff k.1 := by
     simp [M,sylvesterMat,hre]
    have hM2 : M r_prev k = (Polynomial.X ^ (r.1 - e - 1) * Q).coeff k.1 := by
     simp only [M,sylvesterMat,Matrix.of_apply,r_prev]
     rw [if_neg (by omega)]
     have hsub : r.1 - 1 - e = r.1 - e - 1 := by omega
     rw [hsub]
    rw [hM1,hM2]
    have hpoly : (Polynomial.X - Polynomial.C a) * (Polynomial.X ^ (r.1 - e - 1) * Q) =
      Polynomial.X ^ (r.1 - e) * Q + Polynomial.C (-a) * (Polynomial.X ^ (r.1 - e - 1) * Q) := by
     have hexp : (Polynomial.X : Polynomial R) * Polynomial.X ^ (r.1 - e - 1) = Polynomial.X ^ (r.1 - e) := by
      rw [← pow_succ'];congr 1;omega
     calc (Polynomial.X - Polynomial.C a) * (Polynomial.X ^ (r.1 - e - 1) * Q)
         = (Polynomial.X * Polynomial.X ^ (r.1 - e - 1)) * Q -
             Polynomial.C a * (Polynomial.X ^ (r.1 - e - 1) * Q) := by ring
       _ = Polynomial.X ^ (r.1 - e) * Q + Polynomial.C (-a) * (Polynomial.X ^ (r.1 - e - 1) * Q) := by
             rw [hexp,map_neg];ring
    rw [hpoly,Polynomial.coeff_add,Polynomial.coeff_C_mul]
 let row_e : Fin N := ⟨e,by dsimp [N];omega⟩
 have hB_col0 : ∀ r : Fin N,B r col0 = if r = row_e then Q.eval a else 0 := by
  intro r
  dsimp [B]
  rw [Matrix.mul_apply]
  by_cases hre : r.1 < e
  ·
   rw [if_neg (by intro h;have := congrArg Fin.val h;dsimp [row_e] at this;omega)]
   have hdeg : ∀ k ≥ N,(Polynomial.X ^ r.1 * ((Polynomial.X - Polynomial.C a) * P)).coeff k = 0 := by
    intro k hk
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc (Polynomial.X ^ r.1 * ((Polynomial.X - Polynomial.C a) * P)).natDegree
        ≤ (Polynomial.X ^ r.1).natDegree + ((Polynomial.X - Polynomial.C a) * P).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ r.1 + ((Polynomial.X - Polynomial.C a).natDegree + P.natDegree) :=
          Nat.add_le_add (Polynomial.natDegree_X_pow_le r.1) Polynomial.natDegree_mul_le
      _ ≤ r.1 + (1 + d) :=
          Nat.add_le_add le_rfl (Nat.add_le_add (Polynomial.natDegree_X_sub_C_le a) hP)
      _ < k := by dsimp [N] at hk;omega
   have hcongr : ∑ k : Fin N,(L_row * M) r k * R_col k col0 =
     ∑ k : Fin N,(Polynomial.X ^ r.1 * ((Polynomial.X - Polynomial.C a) * P)).coeff k.1 *
      R_col k col0 :=
    Finset.sum_congr rfl fun k _ => by rw [hLM r k,if_pos hre]
   rw [hcongr,hvec_R0 _ hdeg]
   simp
  ·
   by_cases hreq : r.1 = e
   ·
    have hreq' : r = row_e := Fin.ext hreq
    rw [if_pos hreq']
    have hdeg : ∀ k ≥ N,Q.coeff k = 0 := fun k hk =>
     Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [N] at hk;omega)
    have hcongr : ∑ k : Fin N,(L_row * M) r k * R_col k col0 =
      ∑ k : Fin N,Q.coeff k.1 * R_col k col0 :=
     Finset.sum_congr rfl fun k _ => by rw [hLM r k,if_neg hre,if_pos hreq]
    rw [hcongr,hvec_R0 _ hdeg]
   ·
    rw [if_neg (by intro h;exact hreq (congrArg Fin.val h))]
    have hdeg : ∀ k ≥ N,
      ((Polynomial.X - Polynomial.C a) * (Polynomial.X ^ (r.1 - e - 1) * Q)).coeff k = 0 := by
     intro k hk
     apply Polynomial.coeff_eq_zero_of_natDegree_lt
     calc ((Polynomial.X - Polynomial.C a) * (Polynomial.X ^ (r.1 - e - 1) * Q)).natDegree
         ≤ (Polynomial.X - Polynomial.C a).natDegree + (Polynomial.X ^ (r.1 - e - 1) * Q).natDegree :=
           Polynomial.natDegree_mul_le
       _ ≤ 1 + ((Polynomial.X ^ (r.1 - e - 1)).natDegree + Q.natDegree) :=
           Nat.add_le_add (Polynomial.natDegree_X_sub_C_le a) Polynomial.natDegree_mul_le
       _ ≤ 1 + ((r.1 - e - 1) + e) :=
           Nat.add_le_add le_rfl (Nat.add_le_add (Polynomial.natDegree_X_pow_le _) hQ)
       _ < k := by dsimp [N] at hk;omega
    have hcongr : ∑ k : Fin N,(L_row * M) r k * R_col k col0 =
      ∑ k : Fin N,((Polynomial.X - Polynomial.C a) * (Polynomial.X ^ (r.1 - e - 1) * Q)).coeff k.1 *
       R_col k col0 :=
     Finset.sum_congr rfl fun k _ => by rw [hLM r k,if_neg hre,if_neg hreq]
    rw [hcongr,hvec_R0 _ hdeg]
    simp
 have hcast_eq : N = (d + e) + 1 := by dsimp [N];omega
 let eN : Fin ((d + e) + 1) ≃ Fin N := finCongr hcast_eq.symm
 let row_e' : Fin ((d + e) + 1) := eN.symm row_e
 have hsub : ∀ (r c : Fin (d + e)),
   B (eN (row_e'.succAbove r)) (eN c.succ) = sylvesterMat d e P Q r c := by
  intro r c
  dsimp [B]
  rw [Matrix.mul_apply]
  have hc_eq : eN c.succ = ⟨c.1 + 1,by dsimp [N];omega⟩ := by
   apply Fin.ext;rfl
  rw [hc_eq]
  by_cases hre : r.1 < e
  ·
   have hval : (eN (row_e'.succAbove r)).1 = r.1 := by
    change (row_e'.succAbove r).1 = r.1
    have hlt : r.castSucc < row_e' := Fin.lt_def.2 (show r.1 < e from hre)
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    rfl
   have hdeg : ∀ k ≥ d + e,(Polynomial.X ^ r.1 * P).coeff k = 0 := fun k hk => by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc (Polynomial.X ^ r.1 * P).natDegree
        ≤ (Polynomial.X ^ r.1).natDegree + P.natDegree := Polynomial.natDegree_mul_le
      _ ≤ r.1 + d := Nat.add_le_add (Polynomial.natDegree_X_pow_le r.1) hP
      _ < k := by omega
   have hcongr : ∑ k : Fin N,(L_row * M) (eN (row_e'.succAbove r)) k *
      R_col k ⟨c.1 + 1,by dsimp [N];omega⟩ =
     ∑ k : Fin N,((Polynomial.X - Polynomial.C a) * (Polynomial.X ^ r.1 * P)).coeff k.1 *
      R_col k ⟨c.1 + 1,by dsimp [N];omega⟩ := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hLM _ k,hval,if_pos hre,show Polynomial.X ^ r.1 * ((Polynomial.X - Polynomial.C a) * P) =
     (Polynomial.X - Polynomial.C a) * (Polynomial.X ^ r.1 * P) by ring]
   rw [hcongr,hvec_Rsucc _ c hdeg]
   simp [sylvesterMat,hre]
  ·
   have hval : (eN (row_e'.succAbove r)).1 = r.1 + 1 := by
    change (row_e'.succAbove r).1 = r.1 + 1
    have hle : row_e' ≤ r.castSucc := Fin.le_def.2 (show e ≤ r.1 by omega)
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    rfl
   have hdeg : ∀ k ≥ d + e,(Polynomial.X ^ (r.1 - e) * Q).coeff k = 0 := fun k hk => by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc (Polynomial.X ^ (r.1 - e) * Q).natDegree
        ≤ (Polynomial.X ^ (r.1 - e)).natDegree + Q.natDegree := Polynomial.natDegree_mul_le
      _ ≤ (r.1 - e) + e := Nat.add_le_add (Polynomial.natDegree_X_pow_le _) hQ
      _ < k := by omega
   have hcongr : ∑ k : Fin N,(L_row * M) (eN (row_e'.succAbove r)) k *
      R_col k ⟨c.1 + 1,by dsimp [N];omega⟩ =
     ∑ k : Fin N,((Polynomial.X - Polynomial.C a) * (Polynomial.X ^ (r.1 - e) * Q)).coeff k.1 *
      R_col k ⟨c.1 + 1,by dsimp [N];omega⟩ := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hLM _ k,hval,if_neg (by omega),if_neg (by omega),
     show r.1 + 1 - e - 1 = r.1 - e by omega]
   rw [hcongr,hvec_Rsucc _ c hdeg]
   simp [sylvesterMat,hre]
 have hB_det : B.det = M.det := by
  dsimp [B]
  rw [Matrix.det_mul,Matrix.det_mul,hL_det,hR_det,one_mul,mul_one]
 change M.det = _
 rw [← hB_det]
 let B' : Matrix (Fin ((d + e) + 1)) (Fin ((d + e) + 1)) R := B.submatrix eN eN
 have hB'_det : B'.det = B.det := Matrix.det_submatrix_equiv_self eN B
 rw [← hB'_det,Matrix.det_succ_column_zero]
 have heN0 : eN 0 = col0 := Fin.ext rfl
 rw [Finset.sum_eq_single row_e']
 ·
  have he_val : row_e'.1 = e := rfl
  have hentry : B' row_e' 0 = Q.eval a := by
   change B (eN (eN.symm row_e)) (eN 0) = Q.eval a
   rw [Equiv.apply_symm_apply,heN0]
   exact (hB_col0 row_e).trans (if_pos rfl)
  rw [he_val,hentry]
  congr 1
  unfold sylvesterRes
  congr 1
  refine Matrix.ext fun r c => ?_
  change B (eN (row_e'.succAbove r)) (eN c.succ) = sylvesterMat d e P Q r c
  exact hsub r c
 ·
  intro i _ hi
  have hzero : B' i 0 = 0 := by
   change B (eN i) (eN 0) = 0
   rw [heN0]
   have hne : eN i ≠ row_e := fun h => hi (eN.injective (by simpa [row_e'] using h))
   exact (hB_col0 (eN i)).trans (if_neg hne)
  simp [hzero]
 · intro h;exact absurd (Finset.mem_univ _) h
theorem sylvesterRes_prod_linear (d e : ℕ) (ξ : Fin d → R) (Q : Polynomial R) (hQ : Q.natDegree ≤ e) :
  sylvesterRes d e (∏ j : Fin d,(Polynomial.X - Polynomial.C (ξ j))) Q =
   (-1 : R) ^ (d * e) * ∏ j : Fin d,Q.eval (ξ j) := by
 induction d with
 | zero =>
   simp [sylvesterRes_zero_left]
 | succ d ih =>
   rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
   have hPdeg : (∏ j : Fin d,(Polynomial.X - Polynomial.C (ξ j.succ))).natDegree ≤ d := by
    calc (∏ j : Fin d,(Polynomial.X - Polynomial.C (ξ j.succ))).natDegree
        ≤ ∑ j : Fin d,(Polynomial.X - Polynomial.C (ξ j.succ)).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _j : Fin d,1 := Finset.sum_le_sum (f := fun j : Fin d => (Polynomial.X - Polynomial.C (ξ j.succ)).natDegree)
          fun _ _ => Polynomial.natDegree_X_sub_C_le _
      _ = d := by simp
   rw [sylvesterRes_mul_linear d e (ξ 0) _ Q hPdeg hQ,ih (fun j => ξ j.succ)]
   rw [Nat.succ_mul,pow_add]
   ring
lemma sylvesterRes_eq_zero_of_common_root {K : Type*} [Field K] {d e : ℕ}
  {P Q : Polynomial K} (hd : 1 ≤ d) (hP_deg : P.natDegree = d) (hQ_deg : Q.natDegree ≤ e)
  {w : K} (hPw : P.eval w = 0) (hQw : Q.eval w = 0) :
  sylvesterRes d e P Q = 0 := by
 rcases Polynomial.dvd_iff_isRoot.2 hPw with ⟨P',hP'⟩
 have hP'_ne : P' ≠ 0 := by
  intro h0;rw [h0,mul_zero] at hP';subst hP';simp at hP_deg;omega
 have hP'_deg : P'.natDegree ≤ d - 1 := by
  have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero w) hP'_ne
  rw [← hP',hP_deg,Polynomial.natDegree_X_sub_C] at hmul
  omega
 have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
 rw [hd_eq,hP',sylvesterRes_mul_linear (d - 1) e w P' Q hP'_deg hQ_deg,hQw,mul_zero,zero_mul]
end SylvesterResultant
end MO440308.Puiseux
namespace MO440308.PA
open scoped BigOperators
def mvMk {p : ℕ} (f : (Fin p →₀ ℕ) → ℂ) : MvPowerSeries (Fin p) ℂ := f
@[simp] lemma coeff_mvMk {p : ℕ} (f : (Fin p →₀ ℕ) → ℂ) (e : Fin p →₀ ℕ) :
  MvPowerSeries.coeff e (mvMk f) = f e := rfl
section MultiIndex
def mdeg {p : ℕ} (e : Fin p →₀ ℕ) : ℕ :=
 ∑ i : Fin p,e i
@[simp] lemma mdeg_zero (p : ℕ) : mdeg (0 : Fin p →₀ ℕ) = 0 := by
 simp [mdeg]
lemma mdeg_add {p : ℕ} (a b : Fin p →₀ ℕ) : mdeg (a + b) = mdeg a + mdeg b := by
 simp [mdeg,Finset.sum_add_distrib]
lemma mdeg_eq_zero_iff {p : ℕ} (e : Fin p →₀ ℕ) : mdeg e = 0 ↔ e = 0 := by
 constructor
 ·
  intro h
  ext i
  have h0 : ∀ j ∈ (Finset.univ : Finset (Fin p)),e j = 0 :=
   (Finset.sum_eq_zero_iff.1 h)
  exact h0 i (Finset.mem_univ i)
 · rintro rfl;simp
lemma prod_pow_const {p : ℕ} (r : ℝ) (e : Fin p →₀ ℕ) :
  (∏ i : Fin p,r ^ e i) = r ^ mdeg e := by
 rw [Finset.prod_pow_eq_pow_sum];rfl
noncomputable def sFs {q : ℕ} (e' : Fin q →₀ ℕ) (n : ℕ) : Fin (q + 1) →₀ ℕ :=
 Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => e' i) n)
noncomputable def initFinsupp {q : ℕ} (e : Fin (q + 1) →₀ ℕ) : Fin q →₀ ℕ :=
 Finsupp.equivFunOnFinite.symm (fun i => e i.castSucc)
@[simp] lemma snocFinsupp_castSucc {q : ℕ} (e' : Fin q →₀ ℕ) (n : ℕ) (i : Fin q) :
  sFs e' n i.castSucc = e' i := by
 simp [sFs]
@[simp] lemma snocFinsupp_last {q : ℕ} (e' : Fin q →₀ ℕ) (n : ℕ) :
  sFs e' n (Fin.last q) = n := by
 simp [sFs]
@[simp] lemma initFinsupp_apply {q : ℕ} (e : Fin (q + 1) →₀ ℕ) (i : Fin q) :
  initFinsupp e i = e i.castSucc := by
 simp [initFinsupp]
noncomputable def finsuppSnocEquiv (q : ℕ) : (Fin (q + 1) →₀ ℕ) ≃ (Fin q →₀ ℕ) × ℕ where
 toFun e := (initFinsupp e,e (Fin.last q))
 invFun p := sFs p.1 p.2
 left_inv e := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j;simp
 right_inv p := by
  rcases p with ⟨e',n⟩
  apply Prod.ext
  · ext i;simp
  · simp
@[simp] lemma finsuppSnocEquiv_symm_apply {q : ℕ} (p : (Fin q →₀ ℕ) × ℕ) :
  (finsuppSnocEquiv q).symm p = sFs p.1 p.2 := rfl
lemma snoc_norm_le {q : ℕ} {r : ℝ} {z' : Fin q → ℂ} {w : ℂ}
  (hz' : ∀ i,‖z' i‖ ≤ r) (hw : ‖w‖ ≤ r) :
  ∀ i : Fin (q + 1),‖(Fin.snoc z' w : Fin (q + 1) → ℂ) i‖ ≤ r := by
 intro i
 refine Fin.lastCases ?_ ?_ i
 · simpa using hw
 · intro j;simpa using hz' j
lemma mdeg_snocFinsupp {q : ℕ} (e' : Fin q →₀ ℕ) (n : ℕ) :
  mdeg (sFs e' n) = mdeg e' + n := by
 simp [mdeg,Fin.sum_univ_castSucc]
lemma prod_snoc_pow {q : ℕ} (z' : Fin q → ℂ) (w : ℂ) (e' : Fin q →₀ ℕ) (n : ℕ) :
  (∏ i : Fin (q + 1),(Fin.snoc z' w i) ^ (sFs e' n i)) =
   (∏ i : Fin q,z' i ^ e' i) * w ^ n := by
 rw [Fin.prod_univ_castSucc]
 simp
lemma summable_geom_mdeg : ∀ (p : ℕ) {θ : ℝ},0 ≤ θ → θ < 1 →
  Summable (fun e : Fin p →₀ ℕ => θ ^ mdeg e)
 | 0,θ,_,_ => by
   have : Finite (Fin 0 →₀ ℕ) := Finite.of_equiv (Fin 0 → ℕ) Finsupp.equivFunOnFinite.symm
   exact Summable.of_finite
 | q + 1,θ,hθ0,hθ1 => by
   rw [← (finsuppSnocEquiv q).symm.summable_iff]
   have h1 : Summable (fun e' : Fin q →₀ ℕ => θ ^ mdeg e') := summable_geom_mdeg q hθ0 hθ1
   have h2 : Summable (fun n : ℕ => θ ^ n) := summable_geometric_of_lt_one hθ0 hθ1
   have hprod := h1.mul_of_nonneg h2 (fun e' => pow_nonneg hθ0 _) (fun n => pow_nonneg hθ0 _)
   refine hprod.congr fun p => ?_
   simp [finsuppSnocEquiv,mdeg_snocFinsupp,pow_add]
lemma tsum_geom_mdeg : ∀ (p : ℕ) {θ : ℝ},0 ≤ θ → θ < 1 →
  (∑' e : Fin p →₀ ℕ,θ ^ mdeg e) = (1 - θ)⁻¹ ^ p
 | 0,θ,_,_ => by
   have huniq : ∀ e : Fin 0 →₀ ℕ,e = 0 := fun e => by ext i;exact Fin.elim0 i
   rw [tsum_eq_single (0 : Fin 0 →₀ ℕ) (fun e he => absurd (huniq e) he)]
   simp
 | q + 1,θ,hθ0,hθ1 => by
   rw [← (finsuppSnocEquiv q).symm.tsum_eq]
   have h1 : Summable (fun e' : Fin q →₀ ℕ => θ ^ mdeg e') := summable_geom_mdeg q hθ0 hθ1
   have h2 : Summable (fun n : ℕ => θ ^ n) := summable_geometric_of_lt_one hθ0 hθ1
   have heq : (fun p : (Fin q →₀ ℕ) × ℕ => θ ^ mdeg ((finsuppSnocEquiv q).symm p)) =
     (fun p : (Fin q →₀ ℕ) × ℕ => θ ^ mdeg p.1 * θ ^ p.2) := by
    ext ⟨e',n⟩;simp [finsuppSnocEquiv,mdeg_snocFinsupp,pow_add]
   rw [heq,tsum_mul_tsum_of_summable_norm (h1.norm) (h2.norm) |>.symm]
   · rw [tsum_geom_mdeg q hθ0 hθ1,tsum_geometric_of_lt_one hθ0 hθ1,pow_succ]
end MultiIndex
section CoreDefinition
def HL1 {p : ℕ} (r M : ℝ) (f : (Fin p → ℂ) → ℂ) (F : MvPowerSeries (Fin p) ℂ) : Prop :=
 0 < r ∧ 0 ≤ M ∧
 Summable (fun e : Fin p →₀ ℕ => ‖MvPowerSeries.coeff e F‖ * r ^ mdeg e) ∧
 (∑' e : Fin p →₀ ℕ,‖MvPowerSeries.coeff e F‖ * r ^ mdeg e) ≤ M ∧
 ∀ z : Fin p → ℂ,(∀ i,‖z i‖ ≤ r) →
  HasSum (fun e : Fin p →₀ ℕ => MvPowerSeries.coeff e F * ∏ i : Fin p,z i ^ e i) (f z)
def PAn {p : ℕ} (f : (Fin p → ℂ) → ℂ) (F : MvPowerSeries (Fin p) ℂ) : Prop :=
 ∃ r M,HL1 r M f F
lemma HL1.polyAnalytic {p : ℕ} {r M : ℝ} {f : (Fin p → ℂ) → ℂ}
  {F : MvPowerSeries (Fin p) ℂ} (h : HL1 r M f F) : PAn f F :=
 ⟨r,M,h⟩
lemma HL1.mono {p : ℕ} {r r' M M' : ℝ} {f : (Fin p → ℂ) → ℂ}
  {F : MvPowerSeries (Fin p) ℂ} (h : HL1 r M f F)
  (hr' : 0 < r') (hrr' : r' ≤ r) (hMM' : M ≤ M') :
  HL1 r' M' f F := by
 rcases h with ⟨hr,hM,hsum_r,hle_M,hval⟩
 have hle_term : ∀ e : Fin p →₀ ℕ,
   ‖MvPowerSeries.coeff e F‖ * r' ^ mdeg e ≤ ‖MvPowerSeries.coeff e F‖ * r ^ mdeg e := fun e =>
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr'.le hrr' _) (norm_nonneg _)
 have hsum_r' : Summable (fun e : Fin p →₀ ℕ => ‖MvPowerSeries.coeff e F‖ * r' ^ mdeg e) :=
  Summable.of_nonneg_of_le (fun e => mul_nonneg (norm_nonneg _) (pow_nonneg hr'.le _))
   hle_term hsum_r
 refine ⟨hr',hM.trans hMM',hsum_r',?_,fun z hz => hval z (fun i => (hz i).trans hrr')⟩
 exact (hsum_r'.tsum_le_tsum hle_term hsum_r).trans (hle_M.trans hMM')
lemma HL1.summable_term_norm {p : ℕ} {r M : ℝ} {f : (Fin p → ℂ) → ℂ}
  {F : MvPowerSeries (Fin p) ℂ} (h : HL1 r M f F)
  {z : Fin p → ℂ} (hz : ∀ i,‖z i‖ ≤ r) :
  Summable (fun e : Fin p →₀ ℕ => ‖MvPowerSeries.coeff e F * ∏ i : Fin p,z i ^ e i‖) := by
 rcases h with ⟨hr,_,hsum_r,_,_⟩
 refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e => ?_) hsum_r
 rw [norm_mul,norm_prod,← prod_pow_const]
 refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
 refine Finset.prod_le_prod (fun i _ => by rw [norm_pow];exact pow_nonneg (norm_nonneg _) _)
  fun i _ => ?_
 rw [norm_pow]
 exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _
lemma HL1.norm_le {p : ℕ} {r M : ℝ} {f : (Fin p → ℂ) → ℂ}
  {F : MvPowerSeries (Fin p) ℂ} (h : HL1 r M f F)
  {z : Fin p → ℂ} (hz : ∀ i,‖z i‖ ≤ r) :
  ‖f z‖ ≤ M := by
 have hhs := h.2.2.2.2 z hz
 have hsn := h.summable_term_norm hz
 have hle1 : ‖f z‖ ≤ ∑' e : Fin p →₀ ℕ,‖MvPowerSeries.coeff e F * ∏ i : Fin p,z i ^ e i‖ := by
  rw [← hhs.tsum_eq]
  exact norm_tsum_le_tsum_norm hsn
 have hle2 : (∑' e : Fin p →₀ ℕ,‖MvPowerSeries.coeff e F * ∏ i : Fin p,z i ^ e i‖) ≤
   ∑' e : Fin p →₀ ℕ,‖MvPowerSeries.coeff e F‖ * r ^ mdeg e := by
  refine hsn.tsum_le_tsum (fun e => ?_) h.2.2.1
  rw [norm_mul,norm_prod,← prod_pow_const]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine Finset.prod_le_prod (fun i _ => by rw [norm_pow];exact pow_nonneg (norm_nonneg _) _)
   fun i _ => by rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _
 exact hle1.trans (hle2.trans h.2.2.2.1)
lemma HL1.coeff_le {p : ℕ} {r M : ℝ} {f : (Fin p → ℂ) → ℂ}
  {F : MvPowerSeries (Fin p) ℂ} (h : HL1 r M f F) (e : Fin p →₀ ℕ) :
  ‖MvPowerSeries.coeff e F‖ * r ^ mdeg e ≤ M := by
 have hle := h.2.2.1.le_tsum e (fun a _ => mul_nonneg (norm_nonneg _) (pow_nonneg h.1.le _))
 exact hle.trans h.2.2.2.1
lemma HL1.eval_zero {p : ℕ} {r M : ℝ} {f : (Fin p → ℂ) → ℂ}
  {F : MvPowerSeries (Fin p) ℂ} (h : HL1 r M f F) :
  f 0 = MvPowerSeries.coeff 0 F := by
 have hhs := h.2.2.2.2 0 (fun _ => by simpa using h.1.le)
 have hsingle : HasSum (fun e : Fin p →₀ ℕ => MvPowerSeries.coeff e F * ∏ i : Fin p,(0 : ℂ) ^ e i)
   (MvPowerSeries.coeff 0 F) := by
  have h0 : MvPowerSeries.coeff 0 F = MvPowerSeries.coeff 0 F * ∏ i : Fin p,(0 : ℂ) ^ (0 : Fin p →₀ ℕ) i := by
   simp
  rw [h0]
  refine hasSum_single (0 : Fin p →₀ ℕ) fun e he => ?_
  have hex : ∃ i : Fin p,e i ≠ 0 := by
   by_contra hall
   push Not at hall
   exact he (Finsupp.ext hall)
  rcases hex with ⟨i,hi⟩
  have hprod0 : (∏ j : Fin p,(0 : ℂ) ^ e j) = 0 :=
   Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
  rw [hprod0,mul_zero]
 exact hhs.unique hsingle
lemma HL1.of_coeff_bound {p : ℕ} {r r' M : ℝ} (hr' : 0 < r') (hr'r : r' < r) (hM : 0 ≤ M)
  {f : (Fin p → ℂ) → ℂ} {F : MvPowerSeries (Fin p) ℂ}
  (hbound : ∀ e : Fin p →₀ ℕ,‖MvPowerSeries.coeff e F‖ * r ^ mdeg e ≤ M)
  (hval : ∀ z : Fin p → ℂ,(∀ i,‖z i‖ ≤ r') →
   HasSum (fun e : Fin p →₀ ℕ => MvPowerSeries.coeff e F * ∏ i : Fin p,z i ^ e i) (f z)) :
  HL1 r' (M * (1 - r' / r)⁻¹ ^ p) f F := by
 have hr : 0 < r := hr'.trans hr'r
 have hθ0 : 0 ≤ r' / r := div_nonneg hr'.le hr.le
 have hθ1 : r' / r < 1 := (div_lt_one hr).2 hr'r
 have hgeom := summable_geom_mdeg p hθ0 hθ1
 have hle : ∀ e : Fin p →₀ ℕ,
   ‖MvPowerSeries.coeff e F‖ * r' ^ mdeg e ≤ M * (r' / r) ^ mdeg e := fun e => by
  have hpow : r' ^ mdeg e = r ^ mdeg e * (r' / r) ^ mdeg e := by
   rw [div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')]
  rw [hpow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound e) (pow_nonneg hθ0 _)
 have hsum : Summable (fun e : Fin p →₀ ℕ => ‖MvPowerSeries.coeff e F‖ * r' ^ mdeg e) :=
  Summable.of_nonneg_of_le (fun e => mul_nonneg (norm_nonneg _) (pow_nonneg hr'.le _))
   hle (hgeom.mul_left M)
 have htsum : (∑' e : Fin p →₀ ℕ,‖MvPowerSeries.coeff e F‖ * r' ^ mdeg e) ≤
   M * (1 - r' / r)⁻¹ ^ p := by
  calc (∑' e : Fin p →₀ ℕ,‖MvPowerSeries.coeff e F‖ * r' ^ mdeg e)
      ≤ ∑' e : Fin p →₀ ℕ,M * (r' / r) ^ mdeg e := hsum.tsum_le_tsum hle (hgeom.mul_left M)
    _ = M * ∑' e : Fin p →₀ ℕ,(r' / r) ^ mdeg e := tsum_mul_left
    _ = M * (1 - r' / r)⁻¹ ^ p := by rw [tsum_geom_mdeg p hθ0 hθ1]
 have hM' : 0 ≤ M * (1 - r' / r)⁻¹ ^ p :=
  mul_nonneg hM (pow_nonneg (inv_nonneg.2 (sub_nonneg.2 hθ1.le)) _)
 exact ⟨hr',hM',hsum,htsum,hval⟩
lemma HL1.continuousOn {p : ℕ} {r M : ℝ} {f : (Fin p → ℂ) → ℂ}
  {F : MvPowerSeries (Fin p) ℂ} (h : HL1 r M f F) :
  ContinuousOn f {z : Fin p → ℂ | ∀ i,‖z i‖ ≤ r} := by
 let S : Set (Fin p → ℂ) := {z | ∀ i,‖z i‖ ≤ r}
 have hcont_sub : Continuous (fun z : S => f z.1) := by
  have hfun : (fun z : S => f z.1) =
    fun z : S => ∑' e : Fin p →₀ ℕ,MvPowerSeries.coeff e F * ∏ i : Fin p,z.1 i ^ e i := by
   ext z;exact (h.2.2.2.2 z.1 z.2).tsum_eq.symm
  rw [hfun]
  refine continuous_tsum
   (f := fun (e : Fin p →₀ ℕ) (z : S) => MvPowerSeries.coeff e F * ∏ i : Fin p,z.1 i ^ e i)
   (u := fun e : Fin p →₀ ℕ => ‖MvPowerSeries.coeff e F‖ * r ^ mdeg e)
   (fun e => by
    refine continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
    exact ((continuous_apply i).comp continuous_subtype_val).pow (e i))
   h.2.2.1
   (fun e z => by
    rw [norm_mul,norm_prod,← prod_pow_const]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine Finset.prod_le_prod (fun i _ => by rw [norm_pow];exact pow_nonneg (norm_nonneg _) _)
     fun i _ => by rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) (z.2 i) _)
 exact continuousOn_iff_continuous_domRestrict.2 hcont_sub
lemma HL1.tail_bound {p : ℕ} {r M δ : ℝ} {f : (Fin p → ℂ) → ℂ}
  {F : MvPowerSeries (Fin p) ℂ} (h : HL1 r M f F)
  (hF0 : MvPowerSeries.coeff 0 F = 0) (hδ0 : 0 < δ) (hδr : δ ≤ r) :
  HL1 δ (δ / r * M) f F := by
 have hle_term : ∀ e : Fin p →₀ ℕ,
   ‖MvPowerSeries.coeff e F‖ * δ ^ mdeg e ≤ (δ / r) * (‖MvPowerSeries.coeff e F‖ * r ^ mdeg e) := by
  intro e
  by_cases he : e = 0
  · subst he;simp [hF0]
  ·
   have hpos : 1 ≤ mdeg e := Nat.one_le_iff_ne_zero.2 fun h0 => he ((mdeg_eq_zero_iff e).1 h0)
   have hθ1 : δ / r ≤ 1 := (div_le_one h.1).2 hδr
   have hθ0 : 0 ≤ δ / r := div_nonneg hδ0.le h.1.le
   have hpow_le : (δ / r) ^ mdeg e ≤ δ / r := by
    calc (δ / r) ^ mdeg e ≤ (δ / r) ^ 1 := pow_le_pow_of_le_one hθ0 hθ1 hpos
      _ = δ / r := pow_one _
   have hpow_eq : δ ^ mdeg e = (δ / r) ^ mdeg e * r ^ mdeg e := by
    rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ h.1.ne')]
   rw [hpow_eq]
   calc ‖MvPowerSeries.coeff e F‖ * ((δ / r) ^ mdeg e * r ^ mdeg e)
       = (δ / r) ^ mdeg e * (‖MvPowerSeries.coeff e F‖ * r ^ mdeg e) := by ring
     _ ≤ (δ / r) * (‖MvPowerSeries.coeff e F‖ * r ^ mdeg e) :=
         mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (norm_nonneg _) (pow_nonneg h.1.le _))
 have hsum_δ : Summable (fun e : Fin p →₀ ℕ => ‖MvPowerSeries.coeff e F‖ * δ ^ mdeg e) :=
  Summable.of_nonneg_of_le (fun e => mul_nonneg (norm_nonneg _) (pow_nonneg hδ0.le _))
   hle_term (h.2.2.1.mul_left (δ / r))
 refine ⟨hδ0,mul_nonneg (div_nonneg hδ0.le h.1.le) h.2.1,hsum_δ,?_,
  fun z hz => h.2.2.2.2 z (fun i => (hz i).trans hδr)⟩
 calc (∑' e : Fin p →₀ ℕ,‖MvPowerSeries.coeff e F‖ * δ ^ mdeg e)
     ≤ ∑' e : Fin p →₀ ℕ,(δ / r) * (‖MvPowerSeries.coeff e F‖ * r ^ mdeg e) :=
       hsum_δ.tsum_le_tsum hle_term (h.2.2.1.mul_left (δ / r))
   _ = (δ / r) * ∑' e : Fin p →₀ ℕ,‖MvPowerSeries.coeff e F‖ * r ^ mdeg e := tsum_mul_left
   _ ≤ (δ / r) * M := mul_le_mul_of_nonneg_left h.2.2.2.1 (div_nonneg hδ0.le h.1.le)
end CoreDefinition
section RingOperations
lemma HL1.const {p : ℕ} {r : ℝ} (hr : 0 < r) (c : ℂ) :
  HL1 r ‖c‖ (fun _ : Fin p → ℂ => c) (MvPowerSeries.C c) := by
 have hterm : ∀ e : Fin p →₀ ℕ,
   ‖MvPowerSeries.coeff e (MvPowerSeries.C c)‖ * r ^ mdeg e = if e = 0 then ‖c‖ else 0 := by
  intro e
  by_cases he : e = 0
  · subst he;simp
  · rw [MvPowerSeries.coeff_C,if_neg he,norm_zero,zero_mul,if_neg he]
 refine ⟨hr,norm_nonneg c,?_,?_,?_⟩
 ·
  simp_rw [hterm]
  exact summable_of_ne_finset_zero (s := {0}) fun e he => if_neg (by simpa using he)
 ·
  simp_rw [hterm]
  rw [tsum_ite_eq]
 ·
  intro z _
  have hterm_z : ∀ e : Fin p →₀ ℕ,
    MvPowerSeries.coeff e (MvPowerSeries.C c) * ∏ i : Fin p,z i ^ e i =
     if e = 0 then c else 0 := by
   intro e
   by_cases he : e = 0
   · subst he;simp
   · rw [MvPowerSeries.coeff_C,if_neg he,zero_mul]
  simp_rw [hterm_z]
  exact hasSum_ite_eq (0 : Fin p →₀ ℕ) c
lemma HL1.zero {p : ℕ} {r : ℝ} (hr : 0 < r) :
  HL1 r 0 (fun _ : Fin p → ℂ => (0 : ℂ)) (0 : MvPowerSeries (Fin p) ℂ) := by
 simpa using HL1.const (p := p) hr 0
lemma HL1.var {p : ℕ} {r : ℝ} (hr : 0 < r) (k : Fin p) :
  HL1 r r (fun z : Fin p → ℂ => z k) (MvPowerSeries.X k) := by
 let e₀ : Fin p →₀ ℕ := Finsupp.single k 1
 have hmdeg : mdeg e₀ = 1 := by
  dsimp [mdeg,e₀]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik;simp [Finsupp.single_eq_of_ne hik]
  · intro h;exact absurd (Finset.mem_univ k) h
 have hterm : ∀ e : Fin p →₀ ℕ,
   ‖MvPowerSeries.coeff e (MvPowerSeries.X k : MvPowerSeries (Fin p) ℂ)‖ * r ^ mdeg e =
    if e = e₀ then r else 0 := by
  intro e
  by_cases he : e = e₀
  · subst he;simp [e₀,MvPowerSeries.coeff_X,hmdeg]
  · rw [MvPowerSeries.coeff_X,if_neg he,norm_zero,zero_mul,if_neg he]
 refine ⟨hr,hr.le,?_,?_,?_⟩
 ·
  simp_rw [hterm]
  exact summable_of_ne_finset_zero (s := {e₀}) fun e he => if_neg (by simpa using he)
 ·
  simp_rw [hterm]
  rw [tsum_ite_eq]
 ·
  intro z _
  have hterm_z : ∀ e : Fin p →₀ ℕ,
    MvPowerSeries.coeff e (MvPowerSeries.X k : MvPowerSeries (Fin p) ℂ) * ∏ i : Fin p,z i ^ e i =
     if e = e₀ then z k else 0 := by
   intro e
   by_cases he : e = e₀
   ·
    subst he
    rw [if_pos rfl,MvPowerSeries.coeff_X,if_pos rfl,one_mul]
    rw [Finset.prod_eq_single k]
    · simp [e₀]
    · intro i _ hik;simp [e₀,Finsupp.single_eq_of_ne hik]
    · intro h;exact absurd (Finset.mem_univ k) h
   · rw [MvPowerSeries.coeff_X,if_neg he,zero_mul,if_neg he]
  simp_rw [hterm_z]
  exact hasSum_ite_eq e₀ (z k)
lemma HL1.neg {p : ℕ} {r M : ℝ} {f : (Fin p → ℂ) → ℂ}
  {F : MvPowerSeries (Fin p) ℂ} (h : HL1 r M f F) :
  HL1 r M (fun z => -f z) (-F) := by
 rcases h with ⟨hr,hM,hsum,hle,hval⟩
 refine ⟨hr,hM,?_,?_,?_⟩
 · simpa [map_neg,norm_neg] using hsum
 · simpa [map_neg,norm_neg] using hle
 ·
  intro z hz
  simpa [map_neg,neg_mul] using (hval z hz).neg
lemma HL1.add {p : ℕ} {r M₁ M₂ : ℝ} {f₁ f₂ : (Fin p → ℂ) → ℂ}
  {F₁ F₂ : MvPowerSeries (Fin p) ℂ}
  (h₁ : HL1 r M₁ f₁ F₁) (h₂ : HL1 r M₂ f₂ F₂) :
  HL1 r (M₁ + M₂) (fun z => f₁ z + f₂ z) (F₁ + F₂) := by
 have hle_t : ∀ e : Fin p →₀ ℕ,
   ‖MvPowerSeries.coeff e (F₁ + F₂)‖ * r ^ mdeg e ≤
    ‖MvPowerSeries.coeff e F₁‖ * r ^ mdeg e + ‖MvPowerSeries.coeff e F₂‖ * r ^ mdeg e := fun e => by
  rw [map_add,← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg h₁.1.le _)
 have hsum : Summable (fun e : Fin p →₀ ℕ => ‖MvPowerSeries.coeff e (F₁ + F₂)‖ * r ^ mdeg e) :=
  Summable.of_nonneg_of_le (fun e => mul_nonneg (norm_nonneg _) (pow_nonneg h₁.1.le _))
   hle_t (h₁.2.2.1.add h₂.2.2.1)
 refine ⟨h₁.1,add_nonneg h₁.2.1 h₂.2.1,hsum,?_,fun z hz => ?_⟩
 ·
  calc (∑' e,‖MvPowerSeries.coeff e (F₁ + F₂)‖ * r ^ mdeg e)
      ≤ ∑' e,(‖MvPowerSeries.coeff e F₁‖ * r ^ mdeg e + ‖MvPowerSeries.coeff e F₂‖ * r ^ mdeg e) :=
        hsum.tsum_le_tsum hle_t (h₁.2.2.1.add h₂.2.2.1)
    _ = (∑' e,‖MvPowerSeries.coeff e F₁‖ * r ^ mdeg e) +
          (∑' e,‖MvPowerSeries.coeff e F₂‖ * r ^ mdeg e) := h₁.2.2.1.tsum_add h₂.2.2.1
    _ ≤ M₁ + M₂ := add_le_add h₁.2.2.2.1 h₂.2.2.2.1
 · simpa [map_add,add_mul] using (h₁.2.2.2.2 z hz).add (h₂.2.2.2.2 z hz)
lemma HL1.sub {p : ℕ} {r M₁ M₂ : ℝ} {f₁ f₂ : (Fin p → ℂ) → ℂ}
  {F₁ F₂ : MvPowerSeries (Fin p) ℂ}
  (h₁ : HL1 r M₁ f₁ F₁) (h₂ : HL1 r M₂ f₂ F₂) :
  HL1 r (M₁ + M₂) (fun z => f₁ z - f₂ z) (F₁ - F₂) := by
 simpa [sub_eq_add_neg] using h₁.add h₂.neg
lemma HL1.smul {p : ℕ} {r M : ℝ} (c : ℂ) {f : (Fin p → ℂ) → ℂ}
  {F : MvPowerSeries (Fin p) ℂ} (h : HL1 r M f F) :
  HL1 r (‖c‖ * M) (fun z => c * f z) (MvPowerSeries.C c * F) := by
 have hcoeff : ∀ e : Fin p →₀ ℕ,
   MvPowerSeries.coeff e (MvPowerSeries.C c * F) = c * MvPowerSeries.coeff e F := fun e => by
  rw [MvPowerSeries.coeff_C_mul]
 refine ⟨h.1,mul_nonneg (norm_nonneg c) h.2.1,?_,?_,fun z hz => ?_⟩
 ·
  have heq : (fun e : Fin p →₀ ℕ => ‖MvPowerSeries.coeff e (MvPowerSeries.C c * F)‖ * r ^ mdeg e) =
    fun e => ‖c‖ * (‖MvPowerSeries.coeff e F‖ * r ^ mdeg e) := by
   ext e;rw [hcoeff,norm_mul,mul_assoc]
  rw [heq];exact h.2.2.1.mul_left ‖c‖
 ·
  have heq : (fun e : Fin p →₀ ℕ => ‖MvPowerSeries.coeff e (MvPowerSeries.C c * F)‖ * r ^ mdeg e) =
    fun e => ‖c‖ * (‖MvPowerSeries.coeff e F‖ * r ^ mdeg e) := by
   ext e;rw [hcoeff,norm_mul,mul_assoc]
  rw [heq,tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h.2.2.2.1 (norm_nonneg c)
 ·
  have heq : (fun e : Fin p →₀ ℕ => MvPowerSeries.coeff e (MvPowerSeries.C c * F) * ∏ i : Fin p,z i ^ e i) =
    fun e => c * (MvPowerSeries.coeff e F * ∏ i : Fin p,z i ^ e i) := by
   ext e;rw [hcoeff,mul_assoc]
  rw [heq]
  exact (h.2.2.2.2 z hz).mul_left c
lemma HL1.mul_summable_le {p : ℕ} {r M₁ M₂ : ℝ} {f₁ f₂ : (Fin p → ℂ) → ℂ}
  {F₁ F₂ : MvPowerSeries (Fin p) ℂ}
  (h₁ : HL1 r M₁ f₁ F₁) (h₂ : HL1 r M₂ f₂ F₂) :
  Summable (fun e : Fin p →₀ ℕ => ‖MvPowerSeries.coeff e (F₁ * F₂)‖ * r ^ mdeg e) ∧
  (∑' e : Fin p →₀ ℕ,‖MvPowerSeries.coeff e (F₁ * F₂)‖ * r ^ mdeg e) ≤ M₁ * M₂ := by
 let u₁ : (Fin p →₀ ℕ) → ℝ := fun a => ‖MvPowerSeries.coeff a F₁‖ * r ^ mdeg a
 let u₂ : (Fin p →₀ ℕ) → ℝ := fun b => ‖MvPowerSeries.coeff b F₂‖ * r ^ mdeg b
 have hu₁ : Summable u₁ := h₁.2.2.1
 have hu₂ : Summable u₂ := h₂.2.2.1
 have hu₁_nn : ∀ a,0 ≤ u₁ a := fun a => mul_nonneg (norm_nonneg _) (pow_nonneg h₁.1.le _)
 have hu₂_nn : ∀ b,0 ≤ u₂ b := fun b => mul_nonneg (norm_nonneg _) (pow_nonneg h₂.1.le _)
 have hprod_sum : Summable (fun ab : (Fin p →₀ ℕ) × (Fin p →₀ ℕ) => u₁ ab.1 * u₂ ab.2) :=
  hu₁.mul_of_nonneg hu₂ hu₁_nn hu₂_nn
 have hprod_tsum : (∑' ab : (Fin p →₀ ℕ) × (Fin p →₀ ℕ),u₁ ab.1 * u₂ ab.2) ≤ M₁ * M₂ := by
  rw [← tsum_mul_tsum_of_summable_norm hu₁.norm hu₂.norm]
  exact mul_le_mul h₁.2.2.2.1 h₂.2.2.2.1 (tsum_nonneg hu₂_nn) h₁.2.1
 have hfin_le : ∀ s : Finset (Fin p →₀ ℕ),
   ∑ e ∈ s,‖MvPowerSeries.coeff e (F₁ * F₂)‖ * r ^ mdeg e ≤ M₁ * M₂ := by
  intro s
  have hstep1 : ∑ e ∈ s,‖MvPowerSeries.coeff e (F₁ * F₂)‖ * r ^ mdeg e ≤
    ∑ e ∈ s,∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e,u₁ ab.1 * u₂ ab.2 := by
   refine Finset.sum_le_sum fun e _ => ?_
   rw [MvPowerSeries.coeff_mul]
   calc ‖∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e,MvPowerSeries.coeff ab.1 F₁ * MvPowerSeries.coeff ab.2 F₂‖ * r ^ mdeg e
       ≤ (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e,‖MvPowerSeries.coeff ab.1 F₁ * MvPowerSeries.coeff ab.2 F₂‖) * r ^ mdeg e :=
         mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg h₁.1.le _)
     _ = ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e,‖MvPowerSeries.coeff ab.1 F₁ * MvPowerSeries.coeff ab.2 F₂‖ * r ^ mdeg e :=
         Finset.sum_mul _ _ _
     _ = ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e,u₁ ab.1 * u₂ ab.2 := by
         refine Finset.sum_congr rfl fun ab hab => ?_
         have hsum_ab : ab.1 + ab.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
         rw [← hsum_ab,mdeg_add,pow_add,norm_mul]
         dsimp [u₁,u₂];ring
  have hstep2 : ∑ e ∈ s,∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e,u₁ ab.1 * u₂ ab.2 =
    ∑ ab ∈ s.biUnion Finset.HasAntidiagonal.antidiagonal,u₁ ab.1 * u₂ ab.2 := by
   rw [Finset.sum_biUnion]
   intro e₁ _ e₂ _ hne
   change Disjoint (Finset.HasAntidiagonal.antidiagonal e₁) (Finset.HasAntidiagonal.antidiagonal e₂)
   rw [Finset.disjoint_left]
   intro ab h1 h2
   rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1 h2
   exact hne (h1.symm.trans h2)
  have hstep3 : ∑ ab ∈ s.biUnion Finset.HasAntidiagonal.antidiagonal,u₁ ab.1 * u₂ ab.2 ≤
    ∑' ab : (Fin p →₀ ℕ) × (Fin p →₀ ℕ),u₁ ab.1 * u₂ ab.2 :=
   hprod_sum.sum_le_tsum _ fun ab _ => mul_nonneg (hu₁_nn ab.1) (hu₂_nn ab.2)
  exact hstep1.trans (hstep2.le.trans (hstep3.trans hprod_tsum))
 have hsum_mul : Summable (fun e : Fin p →₀ ℕ => ‖MvPowerSeries.coeff e (F₁ * F₂)‖ * r ^ mdeg e) :=
  summable_of_sum_le (fun e => mul_nonneg (norm_nonneg _) (pow_nonneg h₁.1.le _)) hfin_le
 exact ⟨hsum_mul,hsum_mul.tsum_le_of_sum_le hfin_le⟩
lemma HL1.mul_hasSum {p : ℕ} {r M₁ M₂ : ℝ} {f₁ f₂ : (Fin p → ℂ) → ℂ}
  {F₁ F₂ : MvPowerSeries (Fin p) ℂ}
  (h₁ : HL1 r M₁ f₁ F₁) (h₂ : HL1 r M₂ f₂ F₂)
  {z : Fin p → ℂ} (hz : ∀ i,‖z i‖ ≤ r) :
  HasSum (fun e : Fin p →₀ ℕ => MvPowerSeries.coeff e (F₁ * F₂) * ∏ i : Fin p,z i ^ e i)
   (f₁ z * f₂ z) := by
 let t₁ : (Fin p →₀ ℕ) → ℂ := fun a => MvPowerSeries.coeff a F₁ * ∏ i : Fin p,z i ^ a i
 let t₂ : (Fin p →₀ ℕ) → ℂ := fun b => MvPowerSeries.coeff b F₂ * ∏ i : Fin p,z i ^ b i
 have ht₁_n : Summable (fun a => ‖t₁ a‖) := h₁.summable_term_norm hz
 have ht₂_n : Summable (fun b => ‖t₂ b‖) := h₂.summable_term_norm hz
 have hprod_t : Summable (fun ab : (Fin p →₀ ℕ) × (Fin p →₀ ℕ) => t₁ ab.1 * t₂ ab.2) := by
  refine Summable.of_norm ?_
  have heq : (fun ab : (Fin p →₀ ℕ) × (Fin p →₀ ℕ) => ‖t₁ ab.1 * t₂ ab.2‖) =
    fun ab => ‖t₁ ab.1‖ * ‖t₂ ab.2‖ := by ext ab;exact norm_mul _ _
  rw [heq]
  exact ht₁_n.mul_of_nonneg ht₂_n (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
 have hhs_prod : HasSum (fun ab : (Fin p →₀ ℕ) × (Fin p →₀ ℕ) => t₁ ab.1 * t₂ ab.2) (f₁ z * f₂ z) := by
  have hval1 : f₁ z = ∑' a,t₁ a := (h₁.2.2.2.2 z hz).tsum_eq.symm
  have hval2 : f₂ z = ∑' b,t₂ b := (h₂.2.2.2.2 z hz).tsum_eq.symm
  rw [hval1,hval2,tsum_mul_tsum_of_summable_norm ht₁_n ht₂_n]
  exact hprod_t.hasSum
 let eqv : ((e : Fin p →₀ ℕ) × { ab : (Fin p →₀ ℕ) × (Fin p →₀ ℕ) // ab.1 + ab.2 = e }) ≃
   (Fin p →₀ ℕ) × (Fin p →₀ ℕ) :=
  {
   toFun := fun x => x.2.1
   invFun := fun ab => ⟨ab.1 + ab.2,⟨ab,rfl⟩⟩
   left_inv := fun ⟨e,⟨ab,hab⟩⟩ => by subst hab;rfl
   right_inv := fun _ => rfl }
 have hhs_sig_raw := eqv.hasSum_iff.2 hhs_prod
 have hhs_sig : HasSum (fun x : (e : Fin p →₀ ℕ) × { ab : (Fin p →₀ ℕ) × (Fin p →₀ ℕ) // ab.1 + ab.2 = e } =>
   t₁ x.2.1.1 * t₂ x.2.1.2) (f₁ z * f₂ z) := hhs_sig_raw.congr_fun fun _ => rfl
 refine hhs_sig.sigma fun e => ?_
 let eFib : { ab : (Fin p →₀ ℕ) × (Fin p →₀ ℕ) // ab.1 + ab.2 = e } ≃
   Finset.HasAntidiagonal.antidiagonal e :=
  {
   toFun := fun x => ⟨x.1,Finset.HasAntidiagonal.mem_antidiagonal.2 x.2⟩
   invFun := fun x => ⟨x.1,Finset.HasAntidiagonal.mem_antidiagonal.1 x.2⟩
   left_inv := fun _ => rfl
   right_inv := fun _ => rfl }
 have hfin : HasSum (fun x : Finset.HasAntidiagonal.antidiagonal e => t₁ x.1.1 * t₂ x.1.2)
   (∑ x : Finset.HasAntidiagonal.antidiagonal e,t₁ x.1.1 * t₂ x.1.2) :=
  hasSum_fintype _
 have hsum_eq : (∑ x : Finset.HasAntidiagonal.antidiagonal e,t₁ x.1.1 * t₂ x.1.2) =
   MvPowerSeries.coeff e (F₁ * F₂) * ∏ i : Fin p,z i ^ e i := by
  rw [Finset.univ_eq_attach,Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal e)
   (fun ab => t₁ ab.1 * t₂ ab.2),MvPowerSeries.coeff_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun ab hab => ?_
  dsimp [t₁,t₂]
  have hx : ab.1 + ab.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
  have hprod_z : (∏ i : Fin p,z i ^ ab.1 i) * (∏ i : Fin p,z i ^ ab.2 i) =
    ∏ i : Fin p,z i ^ e i := by
   rw [← Finset.prod_mul_distrib]
   refine Finset.prod_congr rfl fun i _ => ?_
   rw [← pow_add,← hx,Finsupp.add_apply]
  calc MvPowerSeries.coeff ab.1 F₁ * (∏ i,z i ^ ab.1 i) *
          (MvPowerSeries.coeff ab.2 F₂ * ∏ i,z i ^ ab.2 i)
      = (MvPowerSeries.coeff ab.1 F₁ * MvPowerSeries.coeff ab.2 F₂) *
          ((∏ i,z i ^ ab.1 i) * (∏ i,z i ^ ab.2 i)) := by ring
    _ = MvPowerSeries.coeff ab.1 F₁ * MvPowerSeries.coeff ab.2 F₂ *
          ∏ i,z i ^ e i := by rw [hprod_z]
 rw [← hsum_eq]
 have hfib_raw := eFib.hasSum_iff.2 hfin
 exact hfib_raw.congr_fun fun _ => rfl
lemma HL1.mul {p : ℕ} {r M₁ M₂ : ℝ} {f₁ f₂ : (Fin p → ℂ) → ℂ}
  {F₁ F₂ : MvPowerSeries (Fin p) ℂ}
  (h₁ : HL1 r M₁ f₁ F₁) (h₂ : HL1 r M₂ f₂ F₂) :
  HL1 r (M₁ * M₂) (fun z => f₁ z * f₂ z) (F₁ * F₂) :=
 let hm := h₁.mul_summable_le h₂
 ⟨h₁.1,mul_nonneg h₁.2.1 h₂.2.1,hm.1,hm.2,fun _ hz => h₁.mul_hasSum h₂ hz⟩
lemma HL1.pow {p : ℕ} {r M : ℝ} {f : (Fin p → ℂ) → ℂ}
  {F : MvPowerSeries (Fin p) ℂ} (h : HL1 r M f F) (n : ℕ) :
  HL1 r (M ^ n) (fun z => f z ^ n) (F ^ n) := by
 induction n with
 | zero =>
   simpa using HL1.const (p := p) h.1 (1 : ℂ)
 | succ n ih =>
   have hm := ih.mul h
   simpa [pow_succ] using hm
lemma HL1.finset_sum {p : ℕ} {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 0 < r)
  {M : ι → ℝ} {f : ι → (Fin p → ℂ) → ℂ} {F : ι → MvPowerSeries (Fin p) ℂ}
  (h : ∀ i ∈ s,HL1 r (M i) (f i) (F i)) :
  HL1 r (∑ i ∈ s,M i) (fun z => ∑ i ∈ s,f i z) (∑ i ∈ s,F i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using HL1.zero (p := p) hr
 | insert a s ha ih =>
   have h1 := h a (Finset.mem_insert_self a s)
   have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
   simpa [Finset.sum_insert ha] using h1.add h2
lemma HL1.finset_prod {p : ℕ} {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 0 < r)
  {M : ι → ℝ} {f : ι → (Fin p → ℂ) → ℂ} {F : ι → MvPowerSeries (Fin p) ℂ}
  (h : ∀ i ∈ s,HL1 r (M i) (f i) (F i)) :
  HL1 r (∏ i ∈ s,M i) (fun z => ∏ i ∈ s,f i z) (∏ i ∈ s,F i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using HL1.const (p := p) hr (1 : ℂ)
 | insert a s ha ih =>
   have h1 := h a (Finset.mem_insert_self a s)
   have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
   simpa [Finset.prod_insert ha] using h1.mul h2
lemma PAn.const {p : ℕ} (c : ℂ) :
  PAn (fun _ : Fin p → ℂ => c) (MvPowerSeries.C c) :=
 ⟨1,‖c‖,HL1.const zero_lt_one c⟩
lemma PAn.add {p : ℕ} {f₁ f₂ : (Fin p → ℂ) → ℂ}
  {F₁ F₂ : MvPowerSeries (Fin p) ℂ} (h₁ : PAn f₁ F₁) (h₂ : PAn f₂ F₂) :
  PAn (fun z => f₁ z + f₂ z) (F₁ + F₂) := by
 rcases h₁ with ⟨r₁,M₁,h₁⟩
 rcases h₂ with ⟨r₂,M₂,h₂⟩
 let r := min r₁ r₂
 have hr : 0 < r := lt_min h₁.1 h₂.1
 exact ⟨r,M₁ + M₂,(h₁.mono hr (min_le_left _ _) le_rfl).add (h₂.mono hr (min_le_right _ _) le_rfl)⟩
lemma PAn.sub {p : ℕ} {f₁ f₂ : (Fin p → ℂ) → ℂ}
  {F₁ F₂ : MvPowerSeries (Fin p) ℂ} (h₁ : PAn f₁ F₁) (h₂ : PAn f₂ F₂) :
  PAn (fun z => f₁ z - f₂ z) (F₁ - F₂) := by
 rcases h₁ with ⟨r₁,M₁,h₁⟩
 rcases h₂ with ⟨r₂,M₂,h₂⟩
 let r := min r₁ r₂
 have hr : 0 < r := lt_min h₁.1 h₂.1
 exact ⟨r,M₁ + M₂,(h₁.mono hr (min_le_left _ _) le_rfl).sub (h₂.mono hr (min_le_right _ _) le_rfl)⟩
lemma PAn.mul {p : ℕ} {f₁ f₂ : (Fin p → ℂ) → ℂ}
  {F₁ F₂ : MvPowerSeries (Fin p) ℂ} (h₁ : PAn f₁ F₁) (h₂ : PAn f₂ F₂) :
  PAn (fun z => f₁ z * f₂ z) (F₁ * F₂) := by
 rcases h₁ with ⟨r₁,M₁,h₁⟩
 rcases h₂ with ⟨r₂,M₂,h₂⟩
 let r := min r₁ r₂
 have hr : 0 < r := lt_min h₁.1 h₂.1
 exact ⟨r,M₁ * M₂,(h₁.mono hr (min_le_left _ _) le_rfl).mul (h₂.mono hr (min_le_right _ _) le_rfl)⟩
lemma PAn.smul {p : ℕ} (c : ℂ) {f : (Fin p → ℂ) → ℂ}
  {F : MvPowerSeries (Fin p) ℂ} (h : PAn f F) :
  PAn (fun z => c * f z) (MvPowerSeries.C c * F) := by
 rcases h with ⟨r,M,h⟩
 exact ⟨r,‖c‖ * M,h.smul c⟩
lemma PAn.neg {p : ℕ} {f : (Fin p → ℂ) → ℂ}
  {F : MvPowerSeries (Fin p) ℂ} (h : PAn f F) :
  PAn (fun z => -f z) (-F) := by
 rcases h with ⟨r,M,h⟩
 exact ⟨r,M,h.neg⟩
lemma PAn.finset_sum {p : ℕ} {ι : Type*} (s : Finset ι)
  {f : ι → (Fin p → ℂ) → ℂ} {F : ι → MvPowerSeries (Fin p) ℂ}
  (h : ∀ i ∈ s,PAn (f i) (F i)) :
  PAn (fun z => ∑ i ∈ s,f i z) (∑ i ∈ s,F i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using PAn.const (p := p) 0
 | insert a s ha ih =>
   simpa [Finset.sum_insert ha] using
    (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma PAn.finset_prod {p : ℕ} {ι : Type*} (s : Finset ι)
  {f : ι → (Fin p → ℂ) → ℂ} {F : ι → MvPowerSeries (Fin p) ℂ}
  (h : ∀ i ∈ s,PAn (f i) (F i)) :
  PAn (fun z => ∏ i ∈ s,f i z) (∏ i ∈ s,F i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using PAn.const (p := p) 1
 | insert a s ha ih =>
   simpa [Finset.prod_insert ha] using
    (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
noncomputable def eIn {q : ℕ} (G : MvPowerSeries (Fin q) ℂ) : MvPowerSeries (Fin (q + 1)) ℂ :=
 mvMk fun e => if e (Fin.last q) = 0 then MvPowerSeries.coeff (initFinsupp e) G else 0
lemma coeff_embedInit {q : ℕ} (G : MvPowerSeries (Fin q) ℂ) (e : Fin (q + 1) →₀ ℕ) :
  MvPowerSeries.coeff e (eIn G) =
   if e (Fin.last q) = 0 then MvPowerSeries.coeff (initFinsupp e) G else 0 := rfl
lemma HL1.eIn {q : ℕ} {r M : ℝ} {g : (Fin q → ℂ) → ℂ}
  {G : MvPowerSeries (Fin q) ℂ} (h : HL1 r M g G) :
  HL1 r M (fun z => g (fun i => z i.castSucc)) (MO440308.PA.eIn G) := by
 let inj : (Fin q →₀ ℕ) → (Fin (q + 1) →₀ ℕ) := fun e' => sFs e' 0
 have hinj : Function.Injective inj := fun a b hab => by
  ext i
  have hi := congrArg (fun f : Fin (q + 1) →₀ ℕ => f i.castSucc) hab
  simpa [inj] using hi
 have hsupp : ∀ e : Fin (q + 1) →₀ ℕ,e ∉ Set.range inj →
   MvPowerSeries.coeff e (MO440308.PA.eIn G) = 0 := by
  intro e he
  rw [coeff_embedInit,if_neg]
  intro hlast
  apply he
  refine ⟨initFinsupp e,?_⟩
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simpa [inj] using hlast.symm
  · intro j;simp [inj]
 have hhs_norm : HasSum (fun e' : Fin q →₀ ℕ =>
   ‖MvPowerSeries.coeff (inj e') (MO440308.PA.eIn G)‖ * r ^ mdeg (inj e'))
   (∑' e' : Fin q →₀ ℕ,‖MvPowerSeries.coeff e' G‖ * r ^ mdeg e') := by
  refine h.2.2.1.hasSum.congr_fun fun e' => ?_
  have hinit : initFinsupp (sFs e' 0) = e' := by ext i;simp
  simp only [inj,coeff_embedInit,snocFinsupp_last,↓reduceIte,hinit,mdeg_snocFinsupp,add_zero]
 have hhs_all : HasSum (fun e : Fin (q + 1) →₀ ℕ =>
   ‖MvPowerSeries.coeff e (MO440308.PA.eIn G)‖ * r ^ mdeg e)
   (∑' e' : Fin q →₀ ℕ,‖MvPowerSeries.coeff e' G‖ * r ^ mdeg e') :=
  (Function.Injective.hasSum_iff hinj fun e he => by rw [hsupp e he,norm_zero,zero_mul]).1 hhs_norm
 refine ⟨h.1,h.2.1,hhs_all.summable,hhs_all.tsum_eq.le.trans h.2.2.2.1,?_⟩
 intro z hz
 have hhs := h.2.2.2.2 (fun i => z i.castSucc) (fun i => hz i.castSucc)
 have hhs_inj : HasSum (fun e' : Fin q →₀ ℕ =>
   MvPowerSeries.coeff (inj e') (MO440308.PA.eIn G) *
    ∏ i : Fin (q + 1),z i ^ (inj e') i) (g (fun i => z i.castSucc)) := by
  refine hhs.congr_fun fun e' => ?_
  have hinit : initFinsupp (sFs e' 0) = e' := by ext i;simp
  rw [coeff_embedInit,if_pos (by simp [inj]),hinit,Fin.prod_univ_castSucc]
  simp [inj]
 exact (Function.Injective.hasSum_iff hinj fun e he => by rw [hsupp e he,zero_mul]).1 hhs_inj
end RingOperations
section SlicesAndUniqueness
noncomputable def sliceSeries {q : ℕ} (F : MvPowerSeries (Fin (q + 1)) ℂ) (n : ℕ) :
  MvPowerSeries (Fin q) ℂ :=
 mvMk fun e' => MvPowerSeries.coeff (sFs e' n) F
lemma coeff_sliceSeries {q : ℕ} (F : MvPowerSeries (Fin (q + 1)) ℂ) (n : ℕ) (e' : Fin q →₀ ℕ) :
  MvPowerSeries.coeff e' (sliceSeries F n) = MvPowerSeries.coeff (sFs e' n) F := rfl
noncomputable def sCf {q : ℕ} (F : MvPowerSeries (Fin (q + 1)) ℂ) (n : ℕ) (z' : Fin q → ℂ) : ℂ :=
 ∑' e' : Fin q →₀ ℕ,MvPowerSeries.coeff (sFs e' n) F * ∏ i : Fin q,z' i ^ e' i
lemma HL1.slice_hasL1 {q : ℕ} {r M : ℝ} {f : (Fin (q + 1) → ℂ) → ℂ}
  {F : MvPowerSeries (Fin (q + 1)) ℂ} (h : HL1 r M f F) (n : ℕ) :
  HL1 r (M * r⁻¹ ^ n) (sCf F n) (sliceSeries F n) := by
 have hinj : Function.Injective (fun e' : Fin q →₀ ℕ => sFs e' n) := fun a b hab => by
  have := congrArg initFinsupp hab
  ext i
  have h1 := congrArg (fun x : Fin q →₀ ℕ => x i) this
  simpa using h1
 have hfin_le : ∀ s : Finset (Fin q →₀ ℕ),
   ∑ e' ∈ s,‖MvPowerSeries.coeff e' (sliceSeries F n)‖ * r ^ mdeg e' ≤ M * r⁻¹ ^ n := by
  intro s
  have h1 : (∑ e' ∈ s,‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ mdeg e' * r ^ n) ≤ M := by
   have heq : (∑ e' ∈ s,‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ mdeg e' * r ^ n) =
     ∑ e ∈ s.image (fun e' => sFs e' n),‖MvPowerSeries.coeff e F‖ * r ^ mdeg e := by
    rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [mdeg_snocFinsupp,pow_add,mul_assoc]
   rw [heq]
   exact (h.2.2.1.sum_le_tsum _ fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg h.1.le _)).trans h.2.2.2.1
  calc (∑ e' ∈ s,‖MvPowerSeries.coeff e' (sliceSeries F n)‖ * r ^ mdeg e')
      = (∑ e' ∈ s,‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ mdeg e' * r ^ n) * r⁻¹ ^ n := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e' _ => ?_
        rw [coeff_sliceSeries,mul_assoc,← mul_pow,mul_inv_cancel₀ h.1.ne',one_pow,mul_one]
    _ ≤ M * r⁻¹ ^ n := mul_le_mul_of_nonneg_right h1 (pow_nonneg (inv_nonneg.2 h.1.le) _)
 have hsum_e' : Summable (fun e' : Fin q →₀ ℕ =>
   ‖MvPowerSeries.coeff e' (sliceSeries F n)‖ * r ^ mdeg e') :=
  summable_of_sum_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg h.1.le _)) hfin_le
 refine ⟨h.1,mul_nonneg h.2.1 (pow_nonneg (inv_nonneg.2 h.1.le) _),
  hsum_e',hsum_e'.tsum_le_of_sum_le hfin_le,?_⟩
 intro z' hz'
 have hsn : Summable (fun e' : Fin q →₀ ℕ =>
   ‖MvPowerSeries.coeff (sFs e' n) F * ∏ i : Fin q,z' i ^ e' i‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e' => ?_) hsum_e'
  rw [norm_mul,norm_prod,← prod_pow_const,coeff_sliceSeries]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine Finset.prod_le_prod (fun i _ => by rw [norm_pow];exact pow_nonneg (norm_nonneg _) _)
   fun i _ => by rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) (hz' i) _
 exact (Summable.of_norm hsn).hasSum
lemma HL1.slice_hasSum {q : ℕ} {r M : ℝ} {f : (Fin (q + 1) → ℂ) → ℂ}
  {F : MvPowerSeries (Fin (q + 1)) ℂ} (h : HL1 r M f F)
  {z' : Fin q → ℂ} (hz' : ∀ i,‖z' i‖ ≤ r) {w : ℂ} (hw : ‖w‖ ≤ r) :
  HasSum (fun n : ℕ => sCf F n z' * w ^ n) (f (Fin.snoc z' w)) := by
 have hz : ∀ i : Fin (q + 1),‖(Fin.snoc z' w : Fin (q + 1) → ℂ) i‖ ≤ r := snoc_norm_le hz' hw
 have hhs_all := h.2.2.2.2 (Fin.snoc z' w) hz
 have hhs_prod : HasSum (fun p : (Fin q →₀ ℕ) × ℕ =>
   (MvPowerSeries.coeff (sFs p.1 p.2) F * ∏ i : Fin q,z' i ^ p.1 i) * w ^ p.2)
   (f (Fin.snoc z' w)) := by
  have h1 := (finsuppSnocEquiv q).symm.hasSum_iff.2 hhs_all
  refine h1.congr_fun fun ⟨e',n⟩ => ?_
  simp [finsuppSnocEquiv,prod_snoc_pow,mul_assoc]
 have hhs_swap : HasSum (fun p : ℕ × (Fin q →₀ ℕ) =>
   (MvPowerSeries.coeff (sFs p.2 p.1) F * ∏ i : Fin q,z' i ^ p.2 i) * w ^ p.1)
   (f (Fin.snoc z' w)) :=
  (Equiv.prodComm ℕ (Fin q →₀ ℕ)).hasSum_iff.2 hhs_prod
 have hfib : ∀ n : ℕ,HasSum (fun e' : Fin q →₀ ℕ =>
   (MvPowerSeries.coeff (sFs e' n) F * ∏ i : Fin q,z' i ^ e' i) * w ^ n)
   (sCf F n z' * w ^ n) := fun n => by
  have hsl := (h.slice_hasL1 n).2.2.2.2 z' hz'
  simpa [coeff_sliceSeries] using hsl.mul_right (w ^ n)
 exact hhs_swap.prod_fiberwise hfib
lemma HL1.slice_norm_sum_le {q : ℕ} {r M : ℝ} {f : (Fin (q + 1) → ℂ) → ℂ}
  {F : MvPowerSeries (Fin (q + 1)) ℂ} (h : HL1 r M f F)
  {z' : Fin q → ℂ} (hz' : ∀ i,‖z' i‖ ≤ r) :
  Summable (fun n : ℕ => ‖sCf F n z'‖ * r ^ n) ∧
  (∑' n : ℕ,‖sCf F n z'‖ * r ^ n) ≤ M := by
 have hle_n : ∀ n : ℕ,‖sCf F n z'‖ * r ^ n ≤
   ∑' e' : Fin q →₀ ℕ,‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ mdeg e' * r ^ n := by
  intro n
  have hsl := h.slice_hasL1 n
  have h1 : ‖sCf F n z'‖ ≤
    ∑' e' : Fin q →₀ ℕ,‖MvPowerSeries.coeff e' (sliceSeries F n)‖ * r ^ mdeg e' := by
   have hhs := hsl.2.2.2.2 z' hz'
   have hsn := hsl.summable_term_norm hz'
   calc ‖sCf F n z'‖
       ≤ ∑' e',‖MvPowerSeries.coeff e' (sliceSeries F n) * ∏ i,z' i ^ e' i‖ := by
         rw [← hhs.tsum_eq];exact norm_tsum_le_tsum_norm hsn
     _ ≤ ∑' e',‖MvPowerSeries.coeff e' (sliceSeries F n)‖ * r ^ mdeg e' := by
         refine hsn.tsum_le_tsum (fun e' => ?_) hsl.2.2.1
         rw [norm_mul,norm_prod,← prod_pow_const]
         refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
         refine Finset.prod_le_prod (fun i _ => by rw [norm_pow];exact pow_nonneg (norm_nonneg _) _)
           fun i _ => by rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) (hz' i) _
  calc ‖sCf F n z'‖ * r ^ n
      ≤ (∑' e',‖MvPowerSeries.coeff e' (sliceSeries F n)‖ * r ^ mdeg e') * r ^ n :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg h.1.le _)
    _ = ∑' e',‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ mdeg e' * r ^ n := by
        rw [← tsum_mul_right];refine tsum_congr fun e' => by rw [coeff_sliceSeries]
 let eSwap : ℕ × (Fin q →₀ ℕ) ≃ (Fin (q + 1) →₀ ℕ) :=
  (Equiv.prodComm ℕ (Fin q →₀ ℕ)).trans (finsuppSnocEquiv q).symm
 have hsnoc_hs : HasSum (fun p : ℕ × (Fin q →₀ ℕ) =>
   ‖MvPowerSeries.coeff (sFs p.2 p.1) F‖ * r ^ mdeg p.2 * r ^ p.1)
   (∑' e : Fin (q + 1) →₀ ℕ,‖MvPowerSeries.coeff e F‖ * r ^ mdeg e) := by
  have h1 := eSwap.hasSum_iff.2 h.2.2.1.hasSum
  refine h1.congr_fun fun ⟨n,e'⟩ => ?_
  simp [eSwap,finsuppSnocEquiv,mdeg_snocFinsupp,pow_add,mul_assoc]
 have hrow_hs : HasSum (fun n : ℕ =>
   ∑' e' : Fin q →₀ ℕ,‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ mdeg e' * r ^ n)
   (∑' e : Fin (q + 1) →₀ ℕ,‖MvPowerSeries.coeff e F‖ * r ^ mdeg e) :=
  hsnoc_hs.prod_fiberwise fun n =>
   (hsnoc_hs.summable.comp_injective (fun a b hab => by simpa using congrArg Prod.snd hab)).hasSum
 have hrow_sum : Summable (fun n : ℕ =>
   ∑' e' : Fin q →₀ ℕ,‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ mdeg e' * r ^ n) :=
  hrow_hs.summable
 have hrow_tsum : (∑' n : ℕ,∑' e' : Fin q →₀ ℕ,
   ‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ mdeg e' * r ^ n) ≤ M :=
  hrow_hs.tsum_eq.le.trans h.2.2.2.1
 have hsum : Summable (fun n : ℕ => ‖sCf F n z'‖ * r ^ n) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg h.1.le _)) hle_n hrow_sum
 exact ⟨hsum,(hsum.tsum_le_tsum hle_n hrow_sum).trans hrow_tsum⟩
lemma summable_nat_sq_mul_geom {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
  Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ 2 * θ ^ n) := by
 have hg : Summable (fun n : ℕ => θ ^ n) := summable_geometric_of_lt_one hθ0 hθ1
 have hg_nn : ∀ n : ℕ,0 ≤ θ ^ n := fun n => pow_nonneg hθ0 n
 have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * θ ^ n) := by
  have hprod := hg.mul_of_nonneg hg hg_nn hg_nn
  refine summable_of_sum_le (c := ∑' ab : ℕ × ℕ,θ ^ ab.1 * θ ^ ab.2)
   (fun n => mul_nonneg (Nat.cast_nonneg _) (hg_nn n)) (fun s => ?_)
  have hstep1 : ∑ n ∈ s,((n + 1 : ℕ) : ℝ) * θ ^ n =
    ∑ n ∈ s,∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,θ ^ ab.1 * θ ^ ab.2 := by
   refine Finset.sum_congr rfl fun n _ => ?_
   have hconst : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,θ ^ ab.1 * θ ^ ab.2 =
     ∑ _ab ∈ Finset.HasAntidiagonal.antidiagonal n,θ ^ n :=
    Finset.sum_congr rfl fun ab hab => by rw [← pow_add,Finset.HasAntidiagonal.mem_antidiagonal.1 hab]
   rw [hconst,Finset.sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul]
  rw [hstep1,← Finset.sum_biUnion (fun n₁ _ n₂ _ hne => by
   change Disjoint (Finset.HasAntidiagonal.antidiagonal n₁) (Finset.HasAntidiagonal.antidiagonal n₂)
   exact Finset.disjoint_left.2 fun ab h1 h2 =>
    hne ((Finset.HasAntidiagonal.mem_antidiagonal.1 h1).symm.trans (Finset.HasAntidiagonal.mem_antidiagonal.1 h2)))]
  exact hprod.sum_le_tsum _ fun ab _ => mul_nonneg (hg_nn ab.1) (hg_nn ab.2)
 have h2 : Summable (fun n : ℕ => (((n + 1) * (n + 2) : ℕ) : ℝ) * θ ^ n) := by
  have hprod := h1.mul_of_nonneg hg (fun n => mul_nonneg (Nat.cast_nonneg _) (hg_nn n)) hg_nn
  refine summable_of_sum_le (c := 2 * ∑' ab : ℕ × ℕ,(((ab.1 + 1 : ℕ) : ℝ) * θ ^ ab.1) * θ ^ ab.2)
   (fun n => mul_nonneg (Nat.cast_nonneg _) (hg_nn n)) (fun s => ?_)
  have hstep1 : ∑ n ∈ s,(((n + 1) * (n + 2) : ℕ) : ℝ) * θ ^ n ≤
    2 * ∑ n ∈ s,∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,(((ab.1 + 1 : ℕ) : ℝ) * θ ^ ab.1) * θ ^ ab.2 := by
   rw [Finset.mul_sum]
   refine Finset.sum_le_sum fun n _ => ?_
   have hanti : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,(((ab.1 + 1 : ℕ) : ℝ) * θ ^ ab.1) * θ ^ ab.2 =
     (∑ k ∈ Finset.range (n + 1),((k + 1 : ℕ) : ℝ)) * θ ^ n := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (((a + 1 : ℕ) : ℝ) * θ ^ a) * θ ^ b)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hle]
   rw [hanti]
   have htri : (2 : ℝ) * ∑ k ∈ Finset.range (n + 1),((k + 1 : ℕ) : ℝ) =
     (((n + 1) * (n + 2) : ℕ) : ℝ) := by
    have hnat : ∀ t : ℕ,2 * ∑ k ∈ Finset.range (t + 1),(k + 1) = (t + 1) * (t + 2) := by
     intro t
     induction t with
     | zero => rfl
     | succ m ihm =>
       rw [Finset.sum_range_succ,mul_add,ihm];ring
    exact_mod_cast hnat n
   rw [← mul_assoc,htri]
  have hstep2 : ∑ n ∈ s,∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,(((ab.1 + 1 : ℕ) : ℝ) * θ ^ ab.1) * θ ^ ab.2 ≤
    ∑' ab : ℕ × ℕ,(((ab.1 + 1 : ℕ) : ℝ) * θ ^ ab.1) * θ ^ ab.2 := by
   rw [← Finset.sum_biUnion (fun n₁ _ n₂ _ hne => by
    change Disjoint (Finset.HasAntidiagonal.antidiagonal n₁) (Finset.HasAntidiagonal.antidiagonal n₂)
    exact Finset.disjoint_left.2 fun ab h1 h2 =>
     hne ((Finset.HasAntidiagonal.mem_antidiagonal.1 h1).symm.trans (Finset.HasAntidiagonal.mem_antidiagonal.1 h2)))]
   exact hprod.sum_le_tsum _ fun ab _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hg_nn ab.1)) (hg_nn ab.2)
  exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by norm_num))
 refine Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (hg_nn n)) (fun n => ?_) (h2.mul_left 2)
 rw [← mul_assoc]
 refine mul_le_mul_of_nonneg_right ?_ (hg_nn n)
 have hnat : (n + 2) ^ 2 ≤ 2 * ((n + 1) * (n + 2)) := by nlinarith
 exact_mod_cast hnat
lemma power_diff_quot_sub_deriv (z w : ℂ) (hne : z ≠ w) (n : ℕ) :
  (z ^ (n + 2) - w ^ (n + 2)) / (z - w) - ((n + 2 : ℕ) : ℂ) * w ^ (n + 1) =
   (z - w) * ∑ k ∈ Finset.range (n + 1),
    (∑ j ∈ Finset.range (k + 1),z ^ j * w ^ (k - j)) * w ^ (n - k) := by
 have hzw : z - w ≠ 0 := sub_ne_zero.2 hne
 have hgeom : ∀ m : ℕ,(z - w) * ∑ k ∈ Finset.range m,z ^ k * w ^ (m - 1 - k) = z ^ m - w ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one,mul_add]
    have hshift : ∑ k ∈ Finset.range m,z ^ k * w ^ (m - k) =
      w * ∑ k ∈ Finset.range m,z ^ k * w ^ (m - 1 - k) := by
     rw [Finset.mul_sum]
     refine Finset.sum_congr rfl fun k hk => ?_
     have hkm : k < m := Finset.mem_range.1 hk
     have hexp : m - k = (m - 1 - k) + 1 := by omega
     rw [hexp,pow_succ];ring
    rw [hshift,show (z - w) * (w * ∑ k ∈ Finset.range m,z ^ k * w ^ (m - 1 - k)) =
      w * ((z - w) * ∑ k ∈ Finset.range m,z ^ k * w ^ (m - 1 - k)) by ring,ihm]
    ring
 have hquot : (z ^ (n + 2) - w ^ (n + 2)) / (z - w) =
   ∑ k ∈ Finset.range (n + 2),z ^ k * w ^ (n + 1 - k) := by
  rw [div_eq_iff hzw,mul_comm]
  exact (hgeom (n + 2)).symm
 rw [hquot]
 have hsub : ∑ k ∈ Finset.range (n + 2),z ^ k * w ^ (n + 1 - k) - ((n + 2 : ℕ) : ℂ) * w ^ (n + 1) =
   ∑ k ∈ Finset.range (n + 2),(z ^ k - w ^ k) * w ^ (n + 1 - k) := by
  have hw_sum : ((n + 2 : ℕ) : ℂ) * w ^ (n + 1) =
    ∑ k ∈ Finset.range (n + 2),w ^ k * w ^ (n + 1 - k) := by
   have hterm : ∀ k ∈ Finset.range (n + 2),w ^ k * w ^ (n + 1 - k) = w ^ (n + 1) := fun k hk => by
    rw [← pow_add,Nat.add_sub_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
   rw [Finset.sum_congr rfl hterm,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [hw_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring
 rw [hsub,Finset.sum_range_succ']
 simp only [pow_zero,sub_self,zero_mul,add_zero]
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl fun k _ => ?_
 have h1 := hgeom (k + 1)
 simp only [Nat.add_sub_cancel] at h1
 rw [← h1]
 have hexp : n + 1 - (k + 1) = n - k := by omega
 rw [hexp];ring
lemma power_series_1d_hasDerivAt {r : ℝ} (hr : 0 < r) {c : ℕ → ℂ}
  (hc : Summable (fun n : ℕ => ‖c n‖ * r ^ n))
  {g : ℂ → ℂ} (hg : ∀ w : ℂ,‖w‖ ≤ r → HasSum (fun n : ℕ => c n * w ^ n) (g w))
  {w : ℂ} (hw : ‖w‖ < r) :
  HasDerivAt g (∑' n : ℕ,((n + 1 : ℕ) : ℂ) * c (n + 1) * w ^ n) w := by
 obtain ⟨ρ,hρ_def⟩ : ∃ ρ : ℝ,ρ = (‖w‖ + r) / 2 := ⟨_,rfl⟩
 have hρ_gt : ‖w‖ < ρ := by rw [hρ_def];linarith
 have hρ_lt : ρ < r := by rw [hρ_def];linarith
 have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg w) hρ_gt
 have hθ0 : 0 ≤ ρ / r := div_nonneg hρ0.le hr.le
 have hθ1 : ρ / r < 1 := (div_lt_one hr).2 hρ_lt
 let C := ∑' k : ℕ,‖c k‖ * r ^ k
 have hC_nn : 0 ≤ C := tsum_nonneg fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
 have hCbound : ∀ k : ℕ,‖c k‖ * r ^ k ≤ C := fun k =>
  hc.le_tsum k fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
 have hsq_sum := summable_nat_sq_mul_geom hθ0 hθ1
 have hD_norm : Summable (fun n : ℕ => ‖((n + 1 : ℕ) : ℂ) * c (n + 1) * w ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hsq_sum.mul_left (C / r))
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
  have hcn : ‖c (n + 1)‖ ≤ C / r ^ (n + 1) := (le_div_iff₀ (pow_pos hr _)).2 (hCbound (n + 1))
  have hwn : ‖w‖ ^ n ≤ ρ ^ n := pow_le_pow_left₀ (norm_nonneg w) hρ_gt.le n
  have hn_le : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
   have : n + 1 ≤ (n + 2) ^ 2 := by nlinarith
   exact_mod_cast this
  calc ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ * ‖w‖ ^ n
      ≤ ((n + 2 : ℕ) : ℝ) ^ 2 * (C / r ^ (n + 1)) * ρ ^ n :=
        mul_le_mul (mul_le_mul hn_le hcn (norm_nonneg _) (sq_nonneg _)) hwn
          (pow_nonneg (norm_nonneg _) _) (mul_nonneg (sq_nonneg _) (div_nonneg hC_nn (pow_nonneg hr.le _)))
    _ = C / r * (((n + 2 : ℕ) : ℝ) ^ 2 * (ρ / r) ^ n) := by
        rw [pow_succ,div_pow];field_simp [hr.ne'];ring
 let D : ℂ := ∑' n : ℕ,((n + 1 : ℕ) : ℂ) * c (n + 1) * w ^ n
 have hD_hs : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * c (n + 1) * w ^ n) D :=
  (Summable.of_norm hD_norm).hasSum
 let K : ℝ := C / r ^ 2 * ∑' n : ℕ,((n + 2 : ℕ) : ℝ) ^ 2 * (ρ / r) ^ n
 have hK_nn : 0 ≤ K := mul_nonneg (div_nonneg hC_nn (sq_nonneg r))
  (tsum_nonneg fun n => mul_nonneg (sq_nonneg _) (pow_nonneg hθ0 _))
 rw [hasDerivAt_iff_tendsto_slope]
 rw [Metric.tendsto_nhds]
 intro ε hε
 let δ : ℝ := min (ρ - ‖w‖) (ε / (K + 1))
 have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hε (by linarith))
 refine eventually_nhdsWithin_iff.2 ?_
 filter_upwards [Metric.ball_mem_nhds w hδ_pos] with z hz hzne
 have hzne' : z ≠ w := by simpa [Set.mem_compl_iff,Set.mem_singleton_iff] using hzne
 have hzw_lt : ‖z - w‖ < δ := by simpa [Metric.mem_ball,dist_eq_norm] using hz
 have hz_le_ρ : ‖z‖ ≤ ρ := by
  have h1 : ‖z - w‖ < ρ - ‖w‖ := hzw_lt.trans_le (min_le_left _ _)
  have h2 : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by simpa [add_comm] using norm_add_le (z - w) w
  linarith
 have hz_le_r : ‖z‖ ≤ r := hz_le_ρ.trans hρ_lt.le
 have hhs_z := hg z hz_le_r
 have hhs_w := hg w hw.le
 have hhs_sub : HasSum (fun n : ℕ => c n * (z ^ n - w ^ n)) (g z - g w) := by
  simpa [mul_sub] using hhs_z.sub hhs_w
 have hhs_div : HasSum (fun n : ℕ => c n * ((z ^ n - w ^ n) / (z - w))) ((g z - g w) / (z - w)) := by
  have h1 := hhs_sub.div_const (z - w)
  exact h1.congr_fun fun n => by rw [mul_div_assoc]
 have hhs_div1 : HasSum (fun n : ℕ => c (n + 1) * ((z ^ (n + 1) - w ^ (n + 1)) / (z - w)))
   ((g z - g w) / (z - w)) := by
  rw [← hasSum_nat_add_iff' 1] at hhs_div
  simpa using hhs_div
 have hhs_diff1 : HasSum (fun n : ℕ =>
   c (n + 1) * ((z ^ (n + 1) - w ^ (n + 1)) / (z - w) - ((n + 1 : ℕ) : ℂ) * w ^ n))
   ((g z - g w) / (z - w) - D) := by
  have h1 := hhs_div1.sub hD_hs
  refine h1.congr_fun fun n => by ring
 have hhs_diff2 : HasSum (fun n : ℕ =>
   c (n + 2) * ((z ^ (n + 2) - w ^ (n + 2)) / (z - w) - ((n + 2 : ℕ) : ℂ) * w ^ (n + 1)))
   ((g z - g w) / (z - w) - D) := by
  rw [← hasSum_nat_add_iff' 1] at hhs_diff1
  simp only [Finset.sum_range_one,zero_add,pow_one,pow_zero,Nat.cast_one,mul_one,
   div_self (sub_ne_zero.2 hzne'),sub_self,mul_zero,sub_zero] at hhs_diff1
  refine hhs_diff1.congr_fun fun n => ?_
  rfl
 have hterm_le : ∀ n : ℕ,
   ‖c (n + 2) * ((z ^ (n + 2) - w ^ (n + 2)) / (z - w) - ((n + 2 : ℕ) : ℂ) * w ^ (n + 1))‖ ≤
    ‖z - w‖ * (C / r ^ 2 * (((n + 2 : ℕ) : ℝ) ^ 2 * (ρ / r) ^ n)) := by
  intro n
  rw [power_diff_quot_sub_deriv z w hzne' n,norm_mul,norm_mul]
  have hsum_le : ‖∑ k ∈ Finset.range (n + 1),
    (∑ j ∈ Finset.range (k + 1),z ^ j * w ^ (k - j)) * w ^ (n - k)‖ ≤
    ((n + 2 : ℕ) : ℝ) ^ 2 * ρ ^ n := by
   calc ‖∑ k ∈ Finset.range (n + 1),
           (∑ j ∈ Finset.range (k + 1),z ^ j * w ^ (k - j)) * w ^ (n - k)‖
       ≤ ∑ k ∈ Finset.range (n + 1),
           ‖(∑ j ∈ Finset.range (k + 1),z ^ j * w ^ (k - j)) * w ^ (n - k)‖ :=
         norm_sum_le _ _
     _ ≤ ∑ k ∈ Finset.range (n + 1),((k + 1 : ℕ) : ℝ) * ρ ^ n := by
         refine Finset.sum_le_sum fun k hk => ?_
         have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
         rw [norm_mul,norm_pow]
         have hinner : ‖∑ j ∈ Finset.range (k + 1),z ^ j * w ^ (k - j)‖ ≤
             ((k + 1 : ℕ) : ℝ) * ρ ^ k := by
           calc ‖∑ j ∈ Finset.range (k + 1),z ^ j * w ^ (k - j)‖
               ≤ ∑ j ∈ Finset.range (k + 1),‖z ^ j * w ^ (k - j)‖ := norm_sum_le _ _
             _ ≤ ∑ _j ∈ Finset.range (k + 1),ρ ^ k := by
                 refine Finset.sum_le_sum fun j hj => ?_
                 have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
                 rw [norm_mul,norm_pow,norm_pow]
                 calc ‖z‖ ^ j * ‖w‖ ^ (k - j)
                     ≤ ρ ^ j * ρ ^ (k - j) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz_le_ρ _)
                       (pow_le_pow_left₀ (norm_nonneg _) hρ_gt.le _) (pow_nonneg (norm_nonneg _) _) (pow_nonneg hρ0.le _)
                   _ = ρ ^ k := by rw [← pow_add,Nat.add_sub_of_le hjk]
             _ = ((k + 1 : ℕ) : ℝ) * ρ ^ k := by simp
         calc ‖∑ j ∈ Finset.range (k + 1),z ^ j * w ^ (k - j)‖ * ‖w‖ ^ (n - k)
             ≤ (((k + 1 : ℕ) : ℝ) * ρ ^ k) * ρ ^ (n - k) :=
               mul_le_mul hinner (pow_le_pow_left₀ (norm_nonneg _) hρ_gt.le _)
                 (pow_nonneg (norm_nonneg _) _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0.le _))
           _ = ((k + 1 : ℕ) : ℝ) * ρ ^ n := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le hkn]
     _ ≤ ∑ _k ∈ Finset.range (n + 1),((n + 2 : ℕ) : ℝ) * ρ ^ n := by
         refine Finset.sum_le_sum fun k hk => ?_
         have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
         refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0.le _)
         exact_mod_cast (by omega : k + 1 ≤ n + 2)
     _ = ((n + 1 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) * ρ ^ n) := by simp
     _ ≤ ((n + 2 : ℕ) : ℝ) ^ 2 * ρ ^ n := by
         rw [← mul_assoc]
         refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0.le _)
         have : (n + 1) * (n + 2) ≤ (n + 2) ^ 2 := by nlinarith
         exact_mod_cast this
  have hcn : ‖c (n + 2)‖ ≤ C / r ^ (n + 2) := (le_div_iff₀ (pow_pos hr _)).2 (hCbound (n + 2))
  calc ‖c (n + 2)‖ * (‖z - w‖ * ‖∑ k ∈ Finset.range (n + 1),
          (∑ j ∈ Finset.range (k + 1),z ^ j * w ^ (k - j)) * w ^ (n - k)‖)
      ≤ (C / r ^ (n + 2)) * (‖z - w‖ * (((n + 2 : ℕ) : ℝ) ^ 2 * ρ ^ n)) :=
        mul_le_mul hcn (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (div_nonneg hC_nn (pow_nonneg hr.le _))
    _ = ‖z - w‖ * (C / r ^ 2 * (((n + 2 : ℕ) : ℝ) ^ 2 * (ρ / r) ^ n)) := by
        rw [pow_add,div_pow];field_simp [hr.ne']
 have hsn : Summable (fun n : ℕ =>
   ‖c (n + 2) * ((z ^ (n + 2) - w ^ (n + 2)) / (z - w) - ((n + 2 : ℕ) : ℂ) * w ^ (n + 1))‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
   ((hsq_sum.mul_left (C / r ^ 2)).mul_left ‖z - w‖)
 have hnorm_le : ‖(g z - g w) / (z - w) - D‖ ≤ ‖z - w‖ * K := by
  calc ‖(g z - g w) / (z - w) - D‖
      ≤ ∑' n : ℕ,‖c (n + 2) * ((z ^ (n + 2) - w ^ (n + 2)) / (z - w) - ((n + 2 : ℕ) : ℂ) * w ^ (n + 1))‖ := by
        rw [← hhs_diff2.tsum_eq];exact norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ,‖z - w‖ * (C / r ^ 2 * (((n + 2 : ℕ) : ℝ) ^ 2 * (ρ / r) ^ n)) :=
        hsn.tsum_le_tsum hterm_le ((hsq_sum.mul_left (C / r ^ 2)).mul_left ‖z - w‖)
    _ = ‖z - w‖ * K := by rw [tsum_mul_left,tsum_mul_left]
 have hslope_eq : slope g w z = (g z - g w) / (z - w) := by
  rw [slope_def_field]
 rw [dist_eq_norm,hslope_eq]
 have hzw_eps : ‖z - w‖ < ε / (K + 1) := hzw_lt.trans_le (min_le_right _ _)
 calc ‖(g z - g w) / (z - w) - D‖
     ≤ ‖z - w‖ * K := hnorm_le
   _ ≤ ‖z - w‖ * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
   _ < (ε / (K + 1)) * (K + 1) := mul_lt_mul_of_pos_right hzw_eps (by linarith)
   _ = ε := div_mul_cancel₀ ε (by linarith)
lemma HL1.slice_differentiableOn {q : ℕ} {r M : ℝ} {f : (Fin (q + 1) → ℂ) → ℂ}
  {F : MvPowerSeries (Fin (q + 1)) ℂ} (h : HL1 r M f F)
  {z' : Fin q → ℂ} (hz' : ∀ i,‖z' i‖ ≤ r) :
  DifferentiableOn ℂ (fun w => f (Fin.snoc z' w)) (Metric.ball 0 r) := by
 intro w hw
 have hwn : ‖w‖ < r := by simpa [Metric.mem_ball,dist_eq_norm] using hw
 have hderiv := power_series_1d_hasDerivAt h.1 (h.slice_norm_sum_le hz').1
  (fun u hu => h.slice_hasSum hz' hu) hwn
 exact hderiv.differentiableAt.differentiableWithinAt
noncomputable def derivLastSeries {q : ℕ} (F : MvPowerSeries (Fin (q + 1)) ℂ) :
  MvPowerSeries (Fin (q + 1)) ℂ :=
 mvMk fun e =>
  ((e (Fin.last q) + 1 : ℕ) : ℂ) * MvPowerSeries.coeff (e + Finsupp.single (Fin.last q) 1) F
lemma HL1.dLs {q : ℕ} {r r' M : ℝ} {f : (Fin (q + 1) → ℂ) → ℂ}
  {F : MvPowerSeries (Fin (q + 1)) ℂ} (h : HL1 r M f F)
  (hr' : 0 < r') (hr'r : r' < r) :
  ∃ M' : ℝ,HL1 r' M'
   (fun z => deriv (fun w => f (Fin.snoc (fun i => z i.castSucc) w)) (z (Fin.last q)))
   (derivLastSeries F) := by
 have hθ0 : 0 ≤ r' / r := div_nonneg hr'.le h.1.le
 have hθ1 : r' / r < 1 := (div_lt_one h.1).2 hr'r
 have hK_sum := summable_nat_sq_mul_geom hθ0 hθ1
 let K := ∑' n : ℕ,((n + 2 : ℕ) : ℝ) ^ 2 * (r' / r) ^ n
 have hK_nn : 0 ≤ K := tsum_nonneg fun n => mul_nonneg (sq_nonneg _) (pow_nonneg hθ0 _)
 have hK_le : ∀ n : ℕ,((n + 1 : ℕ) : ℝ) * (r' / r) ^ n ≤ K := fun n => by
  have h1 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
   have : n + 1 ≤ (n + 2) ^ 2 := by nlinarith
   exact_mod_cast this
  calc ((n + 1 : ℕ) : ℝ) * (r' / r) ^ n
      ≤ ((n + 2 : ℕ) : ℝ) ^ 2 * (r' / r) ^ n := mul_le_mul_of_nonneg_right h1 (pow_nonneg hθ0 _)
    _ ≤ K := hK_sum.le_tsum n fun k _ => mul_nonneg (sq_nonneg _) (pow_nonneg hθ0 _)
 have hinj : Function.Injective (fun e : Fin (q + 1) →₀ ℕ => e + Finsupp.single (Fin.last q) 1) :=
  fun a b hab => add_right_cancel hab
 have hmdeg_shift : ∀ e : Fin (q + 1) →₀ ℕ,mdeg (e + Finsupp.single (Fin.last q) 1) = mdeg e + 1 := by
  intro e
  rw [mdeg_add]
  congr 1
  dsimp [mdeg]
  rw [Finset.sum_eq_single (Fin.last q)]
  · simp
  · intro i _ hi;simp [Finsupp.single_eq_of_ne hi]
  · intro h;exact absurd (Finset.mem_univ _) h
 have hle_e : ∀ e : Fin (q + 1) →₀ ℕ,
   ‖MvPowerSeries.coeff e (derivLastSeries F)‖ * r' ^ mdeg e ≤
    (K / r) * (‖MvPowerSeries.coeff (e + Finsupp.single (Fin.last q) 1) F‖ *
     r ^ mdeg (e + Finsupp.single (Fin.last q) 1)) := by
  intro e
  simp only [derivLastSeries,coeff_mvMk,norm_mul,Complex.norm_natCast]
  rw [hmdeg_shift,pow_succ]
  have hpow_le : r' ^ mdeg e ≤ (r' / r) ^ e (Fin.last q) * r ^ mdeg e := by
   have he_snoc : sFs (initFinsupp e) (e (Fin.last q)) = e := (finsuppSnocEquiv q).left_inv e
   have he_eq : mdeg e = mdeg (initFinsupp e) + e (Fin.last q) :=
    calc mdeg e = mdeg (sFs (initFinsupp e) (e (Fin.last q))) := by rw [he_snoc]
      _ = mdeg (initFinsupp e) + e (Fin.last q) := mdeg_snocFinsupp _ _
   rw [he_eq,pow_add,pow_add]
   have hinit_le : r' ^ mdeg (initFinsupp e) ≤ r ^ mdeg (initFinsupp e) :=
    pow_le_pow_left₀ hr'.le hr'r.le _
   have hlast_eq : r' ^ e (Fin.last q) = (r' / r) ^ e (Fin.last q) * r ^ e (Fin.last q) := by
    rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ h.1.ne')]
   rw [hlast_eq]
   calc r' ^ mdeg (initFinsupp e) * ((r' / r) ^ e (Fin.last q) * r ^ e (Fin.last q))
       ≤ r ^ mdeg (initFinsupp e) * ((r' / r) ^ e (Fin.last q) * r ^ e (Fin.last q)) :=
         mul_le_mul_of_nonneg_right hinit_le (mul_nonneg (pow_nonneg hθ0 _) (pow_nonneg h.1.le _))
     _ = (r' / r) ^ e (Fin.last q) * (r ^ mdeg (initFinsupp e) * r ^ e (Fin.last q)) := by ring
  calc ((e (Fin.last q) + 1 : ℕ) : ℝ) * ‖MvPowerSeries.coeff (e + Finsupp.single (Fin.last q) 1) F‖ * r' ^ mdeg e
      ≤ ((e (Fin.last q) + 1 : ℕ) : ℝ) * ‖MvPowerSeries.coeff (e + Finsupp.single (Fin.last q) 1) F‖ *
          ((r' / r) ^ e (Fin.last q) * r ^ mdeg e) :=
        mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    _ = (((e (Fin.last q) + 1 : ℕ) : ℝ) * (r' / r) ^ e (Fin.last q)) *
          (‖MvPowerSeries.coeff (e + Finsupp.single (Fin.last q) 1) F‖ * r ^ mdeg e) := by ring
    _ ≤ K * (‖MvPowerSeries.coeff (e + Finsupp.single (Fin.last q) 1) F‖ * r ^ mdeg e) :=
        mul_le_mul_of_nonneg_right (hK_le (e (Fin.last q))) (mul_nonneg (norm_nonneg _) (pow_nonneg h.1.le _))
    _ = K / r * (‖MvPowerSeries.coeff (e + Finsupp.single (Fin.last q) 1) F‖ * (r ^ mdeg e * r)) := by
        field_simp [h.1.ne']
 have hfin_le : ∀ s : Finset (Fin (q + 1) →₀ ℕ),
   ∑ e ∈ s,‖MvPowerSeries.coeff e (derivLastSeries F)‖ * r' ^ mdeg e ≤ K / r * M := by
  intro s
  calc ∑ e ∈ s,‖MvPowerSeries.coeff e (derivLastSeries F)‖ * r' ^ mdeg e
      ≤ ∑ e ∈ s,(K / r) * (‖MvPowerSeries.coeff (e + Finsupp.single (Fin.last q) 1) F‖ *
          r ^ mdeg (e + Finsupp.single (Fin.last q) 1)) := Finset.sum_le_sum fun e _ => hle_e e
    _ = (K / r) * ∑ e ∈ s,‖MvPowerSeries.coeff (e + Finsupp.single (Fin.last q) 1) F‖ *
          r ^ mdeg (e + Finsupp.single (Fin.last q) 1) := (Finset.mul_sum _ _ _).symm
    _ = (K / r) * ∑ e ∈ s.image (fun e => e + Finsupp.single (Fin.last q) 1),
          ‖MvPowerSeries.coeff e F‖ * r ^ mdeg e := by
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
    _ ≤ (K / r) * M := mul_le_mul_of_nonneg_left
        ((h.2.2.1.sum_le_tsum _ fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg h.1.le _)).trans h.2.2.2.1)
        (div_nonneg hK_nn h.1.le)
 have hsum : Summable (fun e : Fin (q + 1) →₀ ℕ =>
   ‖MvPowerSeries.coeff e (derivLastSeries F)‖ * r' ^ mdeg e) :=
  summable_of_sum_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr'.le _)) hfin_le
 have htsum_le : (∑' e,‖MvPowerSeries.coeff e (derivLastSeries F)‖ * r' ^ mdeg e) ≤ K / r * M :=
  hsum.tsum_le_of_sum_le hfin_le
 refine ⟨K / r * M,hr',mul_nonneg (div_nonneg hK_nn h.1.le) h.2.1,hsum,htsum_le,?_⟩
 intro z hz
 let z' : Fin q → ℂ := fun i => z i.castSucc
 have hz'_r : ∀ i : Fin q,‖z' i‖ ≤ r := fun i => (hz i.castSucc).trans hr'r.le
 have hw_lt : ‖z (Fin.last q)‖ < r := (hz (Fin.last q)).trans_lt hr'r
 have hderiv := power_series_1d_hasDerivAt h.1 (h.slice_norm_sum_le hz'_r).1
  (fun w hw => h.slice_hasSum hz'_r hw) hw_lt
 change HasSum _ (deriv (fun w => f (Fin.snoc z' w)) (z (Fin.last q)))
 rw [hderiv.deriv]
 have hsn_all : Summable (fun e : Fin (q + 1) →₀ ℕ =>
   ‖MvPowerSeries.coeff e (derivLastSeries F) * ∏ i : Fin (q + 1),z i ^ e i‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e => ?_) hsum
  rw [norm_mul,norm_prod,← prod_pow_const]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine Finset.prod_le_prod (fun i _ => by rw [norm_pow];exact pow_nonneg (norm_nonneg _) _)
   fun i _ => by rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _
 have hhs_all := (Summable.of_norm hsn_all).hasSum
 let eSwap : ℕ × (Fin q →₀ ℕ) ≃ (Fin (q + 1) →₀ ℕ) :=
  (Equiv.prodComm ℕ (Fin q →₀ ℕ)).trans (finsuppSnocEquiv q).symm
 have hhs_swap_raw := eSwap.hasSum_iff.2 hhs_all
 have hhs_swap : HasSum (fun p : ℕ × (Fin q →₀ ℕ) =>
   MvPowerSeries.coeff (sFs p.2 p.1) (derivLastSeries F) *
    ∏ i : Fin (q + 1),z i ^ (sFs p.2 p.1 i))
   (∑' e : Fin (q + 1) →₀ ℕ,MvPowerSeries.coeff e (derivLastSeries F) * ∏ i : Fin (q + 1),z i ^ e i) :=
  hhs_swap_raw.congr_fun fun _ => rfl
 have hfib : ∀ n : ℕ,HasSum (fun e' : Fin q →₀ ℕ =>
   MvPowerSeries.coeff (sFs e' n) (derivLastSeries F) *
    ∏ i : Fin (q + 1),z i ^ (sFs e' n i))
   (((n + 1 : ℕ) : ℂ) * sCf F (n + 1) z' * z (Fin.last q) ^ n) := by
  intro n
  have hsl := (h.slice_hasL1 (n + 1)).2.2.2.2 z' hz'_r
  have hmul := (hsl.mul_left ((n + 1 : ℕ) : ℂ)).mul_right (z (Fin.last q) ^ n)
  refine hmul.congr_fun fun e' => ?_
  have hadd : sFs e' n + Finsupp.single (Fin.last q) 1 = sFs e' (n + 1) := by
   ext i
   refine Fin.lastCases ?_ ?_ i
   · simp
   · intro j;simp [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j)]
  have hz_snoc : Fin.snoc z' (z (Fin.last q)) = z := by
   ext i;refine Fin.lastCases ?_ ?_ i <;> simp [z']
  simp only [derivLastSeries,coeff_mvMk,snocFinsupp_last,hadd,coeff_sliceSeries]
  rw [← hz_snoc,prod_snoc_pow,Fin.snoc_last];ring
 have htsum_eq := (hhs_swap.prod_fiberwise hfib).tsum_eq
 rwa [htsum_eq]
noncomputable def evalLastSeries {q : ℕ} (F : MvPowerSeries (Fin (q + 1)) ℂ) (w : ℂ) :
  MvPowerSeries (Fin q) ℂ :=
 mvMk fun e' => ∑' n : ℕ,MvPowerSeries.coeff (sFs e' n) F * w ^ n
lemma HL1.evalLast_row_summable {q : ℕ} {r M : ℝ} {f : (Fin (q + 1) → ℂ) → ℂ}
  {F : MvPowerSeries (Fin (q + 1)) ℂ} (h : HL1 r M f F)
  {w : ℂ} (hw : ‖w‖ ≤ r) (e' : Fin q →₀ ℕ) :
  Summable (fun n : ℕ => ‖MvPowerSeries.coeff (sFs e' n) F * w ^ n‖) := by
 have hinj : Function.Injective (fun n : ℕ => sFs e' n) := fun a b hab => by
  have := congrArg (fun x : Fin (q + 1) →₀ ℕ => x (Fin.last q)) hab
  simpa using this
 have hrow_raw : Summable (fun n : ℕ => ‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ mdeg (sFs e' n)) :=
  h.2.2.1.comp_injective hinj
 refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hrow_raw.mul_right (r⁻¹ ^ mdeg e'))
 rw [norm_mul,norm_pow,mdeg_snocFinsupp,pow_add]
 have hcancel : ‖MvPowerSeries.coeff (sFs e' n) F‖ * (r ^ mdeg e' * r ^ n) * r⁻¹ ^ mdeg e' =
   ‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ n := by
  calc ‖MvPowerSeries.coeff (sFs e' n) F‖ * (r ^ mdeg e' * r ^ n) * r⁻¹ ^ mdeg e'
      = ‖MvPowerSeries.coeff (sFs e' n) F‖ * (r ^ mdeg e' * r⁻¹ ^ mdeg e') * r ^ n := by ring
    _ = ‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ n := by
        rw [← mul_pow,mul_inv_cancel₀ h.1.ne',one_pow,mul_one]
 rw [hcancel]
 exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw n) (norm_nonneg _)
lemma HL1.evalLast_summable_le {q : ℕ} {r M : ℝ} {f : (Fin (q + 1) → ℂ) → ℂ}
  {F : MvPowerSeries (Fin (q + 1)) ℂ} (h : HL1 r M f F)
  {w : ℂ} (hw : ‖w‖ ≤ r) :
  Summable (fun e' : Fin q →₀ ℕ => ‖MvPowerSeries.coeff e' (evalLastSeries F w)‖ * r ^ mdeg e') ∧
  (∑' e' : Fin q →₀ ℕ,‖MvPowerSeries.coeff e' (evalLastSeries F w)‖ * r ^ mdeg e') ≤ M := by
 have hsnoc_hs : HasSum (fun p : (Fin q →₀ ℕ) × ℕ =>
   ‖MvPowerSeries.coeff (sFs p.1 p.2) F‖ * r ^ mdeg p.1 * r ^ p.2)
   (∑' e : Fin (q + 1) →₀ ℕ,‖MvPowerSeries.coeff e F‖ * r ^ mdeg e) := by
  refine ((finsuppSnocEquiv q).symm.hasSum_iff.2 h.2.2.1.hasSum).congr_fun fun ⟨e',n⟩ => ?_
  dsimp only [Function.comp_apply]
  rw [finsuppSnocEquiv_symm_apply,mdeg_snocFinsupp,pow_add,mul_assoc]
 have hrow_n : ∀ e' : Fin q →₀ ℕ,Summable (fun n : ℕ =>
   ‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ mdeg e' * r ^ n) := fun e' => by
  have hinj : Function.Injective (fun n : ℕ => (e',n)) := fun a b hab => by
   simpa using congrArg Prod.snd hab
  have hraw := hsnoc_hs.summable.comp_injective hinj
  exact hraw.congr fun _ => rfl
 have hle_e' : ∀ e' : Fin q →₀ ℕ,
   ‖MvPowerSeries.coeff e' (evalLastSeries F w)‖ * r ^ mdeg e' ≤
    ∑' n : ℕ,‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ mdeg e' * r ^ n := by
  intro e'
  have hsn_w := h.evalLast_row_summable hw e'
  simp only [evalLastSeries,coeff_mvMk]
  calc ‖∑' n : ℕ,MvPowerSeries.coeff (sFs e' n) F * w ^ n‖ * r ^ mdeg e'
      ≤ (∑' n : ℕ,‖MvPowerSeries.coeff (sFs e' n) F * w ^ n‖) * r ^ mdeg e' :=
        mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hsn_w) (pow_nonneg h.1.le _)
    _ = ∑' n : ℕ,‖MvPowerSeries.coeff (sFs e' n) F * w ^ n‖ * r ^ mdeg e' :=
        tsum_mul_right.symm
    _ ≤ ∑' n : ℕ,‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ mdeg e' * r ^ n := by
        refine (hsn_w.mul_right (r ^ mdeg e')).tsum_le_tsum (fun n => ?_) (hrow_n e')
        rw [norm_mul,norm_pow]
        calc ‖MvPowerSeries.coeff (sFs e' n) F‖ * ‖w‖ ^ n * r ^ mdeg e'
            = ‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ mdeg e' * ‖w‖ ^ n := by ring
          _ ≤ ‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ mdeg e' * r ^ n :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw n)
                (mul_nonneg (norm_nonneg _) (pow_nonneg h.1.le _))
 have houter_hs := hsnoc_hs.prod_fiberwise fun e' => (hrow_n e').hasSum
 have hsum_e' := Summable.of_nonneg_of_le
  (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg h.1.le _)) hle_e' houter_hs.summable
 exact ⟨hsum_e',(hsum_e'.tsum_le_tsum hle_e' houter_hs.summable).trans (houter_hs.tsum_eq.le.trans h.2.2.2.1)⟩
lemma HL1.eLs {q : ℕ} {r M : ℝ} {f : (Fin (q + 1) → ℂ) → ℂ}
  {F : MvPowerSeries (Fin (q + 1)) ℂ} (h : HL1 r M f F)
  {w : ℂ} (hw : ‖w‖ ≤ r) :
  HL1 r M (fun z' => f (Fin.snoc z' w)) (evalLastSeries F w) := by
 have hbm := h.evalLast_summable_le hw
 refine ⟨h.1,h.2.1,hbm.1,hbm.2,?_⟩
 intro z' hz'
 have hhs_all := h.2.2.2.2 (Fin.snoc z' w) (snoc_norm_le hz' hw)
 have hhs_prod : HasSum (fun p : (Fin q →₀ ℕ) × ℕ =>
   (MvPowerSeries.coeff (sFs p.1 p.2) F * w ^ p.2) * ∏ i : Fin q,z' i ^ p.1 i)
   (f (Fin.snoc z' w)) := by
  refine ((finsuppSnocEquiv q).symm.hasSum_iff.2 hhs_all).congr_fun fun ⟨e',n⟩ => ?_
  dsimp only [Function.comp_apply]
  rw [finsuppSnocEquiv_symm_apply,prod_snoc_pow];ring
 refine hhs_prod.prod_fiberwise fun e' => ?_
 have hsn_w := h.evalLast_row_summable hw e'
 exact (Summable.of_norm hsn_w).hasSum.mul_right (∏ i : Fin q,z' i ^ e' i)
lemma HL1.continuousOn_coeff_evalLast {q : ℕ} {r M : ℝ} {f : (Fin (q + 1) → ℂ) → ℂ}
  {F : MvPowerSeries (Fin (q + 1)) ℂ} (h : HL1 r M f F) (e' : Fin q →₀ ℕ) :
  ContinuousOn (fun w : ℂ => MvPowerSeries.coeff e' (evalLastSeries F w)) (Metric.closedBall 0 r) := by
 have hsnoc_sum : Summable (fun p : (Fin q →₀ ℕ) × ℕ =>
   ‖MvPowerSeries.coeff (sFs p.1 p.2) F‖ * r ^ mdeg p.1 * r ^ p.2) := by
  have h1 := (finsuppSnocEquiv q).symm.summable_iff.2 h.2.2.1
  refine h1.congr fun ⟨a,n⟩ => ?_
  simp [finsuppSnocEquiv,mdeg_snocFinsupp,pow_add,mul_assoc]
 have hu : Summable (fun n : ℕ => ‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ n) := by
  have hrow := hsnoc_sum.comp_injective (fun a b hab => by simpa using congrArg Prod.snd hab :
   Function.Injective (fun n : ℕ => (e',n)))
  refine (hrow.mul_right (r⁻¹ ^ mdeg e')).congr fun n => ?_
  calc ‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ mdeg e' * r ^ n * r⁻¹ ^ mdeg e'
      = ‖MvPowerSeries.coeff (sFs e' n) F‖ * (r ^ mdeg e' * r⁻¹ ^ mdeg e') * r ^ n := by ring
    _ = ‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ n := by
        rw [← mul_pow,mul_inv_cancel₀ h.1.ne',one_pow,mul_one]
 refine continuousOn_iff_continuous_domRestrict.2 ?_
 change Continuous (fun w : Metric.closedBall (0 : ℂ) r =>
  ∑' n : ℕ,MvPowerSeries.coeff (sFs e' n) F * w.1 ^ n)
 refine continuous_tsum (u := fun n : ℕ => ‖MvPowerSeries.coeff (sFs e' n) F‖ * r ^ n)
  (fun n => continuous_const.mul (continuous_subtype_val.pow n)) hu fun n w => ?_
 rw [norm_mul,norm_pow]
 have hw : ‖w.1‖ ≤ r := by simpa [dist_zero_right] using Metric.mem_closedBall.1 w.2
 exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw n) (norm_nonneg _)
lemma power_series_1d_eq_zero {δ : ℝ} (hδ : 0 < δ) {c : ℕ → ℂ}
  (hc : Summable (fun n : ℕ => ‖c n‖ * δ ^ n))
  (h0 : ∀ w : ℂ,‖w‖ ≤ δ → HasSum (fun n : ℕ => c n * w ^ n) 0) :
  ∀ n : ℕ,c n = 0 := by
 by_contra hne
 push Not at hne
 classical
 let n₀ := Nat.find hne
 have hn₀_ne : c n₀ ≠ 0 := Nat.find_spec hne
 have hn₀_min : ∀ k < n₀,c k = 0 := fun k hk => by
  by_contra hck;exact Nat.find_min hne hk hck
 let M := ∑' k : ℕ,‖c k‖ * δ ^ k
 have hM_nn : 0 ≤ M := tsum_nonneg fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hδ.le _)
 let B := M / δ ^ n₀ + 1
 have hB_pos : 0 < B := by positivity
 let t : ℝ := min (δ / 2) (‖c n₀‖ * δ / (2 * B))
 have ht_pos : 0 < t := lt_min (by positivity) (by
  have hcn : 0 < ‖c n₀‖ := norm_pos_iff.2 hn₀_ne
  positivity)
 have ht_le : t ≤ δ := (min_le_left _ _).trans (by linarith)
 let w : ℂ := (t : ℂ)
 have hw_norm : ‖w‖ = t := by simp [w,Complex.norm_real,abs_of_pos ht_pos]
 have hhs := h0 w (by rw [hw_norm];exact ht_le)
 have hshift : HasSum (fun k : ℕ => c (n₀ + k) * w ^ (n₀ + k)) 0 := by
  have hfun : ∀ n : ℕ,n < n₀ → c n * w ^ n = 0 := fun n hn => by rw [hn₀_min n hn,zero_mul]
  rw [← hasSum_nat_add_iff' n₀] at hhs
  simpa [Finset.sum_eq_zero fun n hn => hfun n (Finset.mem_range.1 hn),add_comm] using hhs
 have hsplit : HasSum (fun k : ℕ => c (n₀ + (k + 1)) * w ^ (n₀ + (k + 1))) (-(c n₀ * w ^ n₀)) := by
  rw [← hasSum_nat_add_iff' 1] at hshift
  simpa [add_assoc] using hshift
 have hinj_shift : Function.Injective (fun k : ℕ => n₀ + (k + 1)) := fun a b h => by
  dsimp only at h;omega
 have hsn_tail : Summable (fun k : ℕ => ‖c (n₀ + (k + 1)) * w ^ (n₀ + (k + 1))‖) := by
  have h1 := hc.comp_injective hinj_shift
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) h1
  rw [norm_mul,norm_pow,hw_norm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht_le _) (norm_nonneg _)
 have hnorm_cn : ‖c n₀‖ * t ^ n₀ ≤ ∑' k : ℕ,‖c (n₀ + (k + 1))‖ * t ^ (n₀ + (k + 1)) := by
  have h1 : ‖-(c n₀ * w ^ n₀)‖ ≤ ∑' k : ℕ,‖c (n₀ + (k + 1)) * w ^ (n₀ + (k + 1))‖ := by
   rw [← hsplit.tsum_eq]
   exact norm_tsum_le_tsum_norm hsn_tail
  simpa [norm_neg,norm_mul,norm_pow,hw_norm] using h1
 have htail_le : (∑' k : ℕ,‖c (n₀ + (k + 1))‖ * t ^ (n₀ + (k + 1))) ≤
   (t / δ) ^ (n₀ + 1) * M := by
  have hterm : ∀ k : ℕ,‖c (n₀ + (k + 1))‖ * t ^ (n₀ + (k + 1)) ≤
    (t / δ) ^ (n₀ + 1) * (‖c (n₀ + (k + 1))‖ * δ ^ (n₀ + (k + 1))) := fun k => by
   have hθ1 : t / δ ≤ 1 := (div_le_one hδ).2 ht_le
   have hθ0 : 0 ≤ t / δ := div_nonneg ht_pos.le hδ.le
   have hpow_le : (t / δ) ^ (n₀ + (k + 1)) ≤ (t / δ) ^ (n₀ + 1) :=
    pow_le_pow_of_le_one hθ0 hθ1 (by omega)
   have heq : t ^ (n₀ + (k + 1)) = (t / δ) ^ (n₀ + (k + 1)) * δ ^ (n₀ + (k + 1)) := by
    rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hδ.ne')]
   rw [heq]
   calc ‖c (n₀ + (k + 1))‖ * ((t / δ) ^ (n₀ + (k + 1)) * δ ^ (n₀ + (k + 1)))
       = (t / δ) ^ (n₀ + (k + 1)) * (‖c (n₀ + (k + 1))‖ * δ ^ (n₀ + (k + 1))) := by ring
     _ ≤ (t / δ) ^ (n₀ + 1) * (‖c (n₀ + (k + 1))‖ * δ ^ (n₀ + (k + 1))) :=
         mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (norm_nonneg _) (pow_nonneg hδ.le _))
  have hcomp := hc.comp_injective hinj_shift
  have hcomp_le : (∑' k : ℕ,‖c (n₀ + (k + 1))‖ * δ ^ (n₀ + (k + 1))) ≤ M :=
   hcomp.tsum_le_tsum_of_inj (fun k => n₀ + (k + 1)) hinj_shift
    (fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hδ.le _)) (fun _ => le_rfl) hc
  have hsn_t : Summable (fun k : ℕ => ‖c (n₀ + (k + 1))‖ * t ^ (n₀ + (k + 1))) := by
   simpa [norm_mul,norm_pow,hw_norm] using hsn_tail
  calc (∑' k : ℕ,‖c (n₀ + (k + 1))‖ * t ^ (n₀ + (k + 1)))
      ≤ ∑' k : ℕ,(t / δ) ^ (n₀ + 1) * (‖c (n₀ + (k + 1))‖ * δ ^ (n₀ + (k + 1))) :=
        hsn_t.tsum_le_tsum hterm (hcomp.mul_left _)
    _ = (t / δ) ^ (n₀ + 1) * ∑' k : ℕ,‖c (n₀ + (k + 1))‖ * δ ^ (n₀ + (k + 1)) := tsum_mul_left
    _ ≤ (t / δ) ^ (n₀ + 1) * M :=
        mul_le_mul_of_nonneg_left hcomp_le (pow_nonneg (div_nonneg ht_pos.le hδ.le) _)
 have hcontr : ‖c n₀‖ * t ^ n₀ < ‖c n₀‖ * t ^ n₀ := by
  have hle_rhs : (t / δ) ^ (n₀ + 1) * M ≤ (t / δ) * (M / δ ^ n₀) * t ^ n₀ := by
   have heq : (t / δ) ^ (n₀ + 1) * M = (t / δ) * (M / δ ^ n₀) * t ^ n₀ := by
    rw [pow_succ,div_pow];ring
   exact heq.le
  have hlt_c : (t / δ) * (M / δ ^ n₀) < ‖c n₀‖ := by
   have ht_bd : t ≤ ‖c n₀‖ * δ / (2 * B) := min_le_right _ _
   have hMB : M / δ ^ n₀ < B := by dsimp [B];linarith
   calc (t / δ) * (M / δ ^ n₀)
       ≤ (‖c n₀‖ * δ / (2 * B) / δ) * (M / δ ^ n₀) := by
         refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht_bd hδ.le)
           (div_nonneg hM_nn (pow_nonneg hδ.le _))
     _ = ‖c n₀‖ / (2 * B) * (M / δ ^ n₀) := by
         have : ‖c n₀‖ * δ / (2 * B) / δ = ‖c n₀‖ / (2 * B) := by field_simp [hδ.ne']
         rw [this]
     _ < ‖c n₀‖ / (2 * B) * B := by
         have hcn : 0 < ‖c n₀‖ := norm_pos_iff.2 hn₀_ne
         exact mul_lt_mul_of_pos_left hMB (by positivity)
     _ = ‖c n₀‖ / 2 := by field_simp [hB_pos.ne']
     _ < ‖c n₀‖ := by have hcn : 0 < ‖c n₀‖ := norm_pos_iff.2 hn₀_ne;linarith
  calc ‖c n₀‖ * t ^ n₀
      ≤ (t / δ) ^ (n₀ + 1) * M := hnorm_cn.trans htail_le
    _ ≤ (t / δ) * (M / δ ^ n₀) * t ^ n₀ := hle_rhs
    _ < ‖c n₀‖ * t ^ n₀ := mul_lt_mul_of_pos_right hlt_c (pow_pos ht_pos n₀)
 exact lt_irrefl _ hcontr
theorem HL1.eq_zero_of_eq_zero : ∀ {p : ℕ} {r M δ : ℝ} {f : (Fin p → ℂ) → ℂ}
  {F : MvPowerSeries (Fin p) ℂ},HL1 r M f F → 0 < δ → δ ≤ r →
  (∀ z : Fin p → ℂ,(∀ i,‖z i‖ ≤ δ) → f z = 0) → F = 0
 | 0,r,M,δ,f,F,h,hδ,hδr,h0 => by
   ext e
   have he : e = 0 := by ext i;exact Fin.elim0 i
   subst he
   rw [map_zero,← h.eval_zero]
   exact h0 0 (fun i => Fin.elim0 i)
 | q + 1,r,M,δ,f,F,h,hδ,hδr,h0 => by
   have hδ_l1 := h.mono hδ hδr le_rfl
   have hslice_0 : ∀ (n : ℕ) (z' : Fin q → ℂ),(∀ i,‖z' i‖ ≤ δ) → sCf F n z' = 0 := by
    intro n z' hz'
    have hsn := (hδ_l1.slice_norm_sum_le hz').1
    exact power_series_1d_eq_zero hδ hsn (fun w hw => by
     have hz : ∀ i : Fin (q + 1),‖(Fin.snoc z' w : Fin (q + 1) → ℂ) i‖ ≤ δ := snoc_norm_le hz' hw
     have hhs := hδ_l1.slice_hasSum hz' hw
     rwa [h0 _ hz] at hhs) n
   ext e
   rw [map_zero]
   have he_eq : e = sFs (initFinsupp e) (e (Fin.last q)) :=
    ((finsuppSnocEquiv q).left_inv e).symm
   rw [he_eq,← coeff_sliceSeries]
   have hser0 : sliceSeries F (e (Fin.last q)) = 0 :=
    HL1.eq_zero_of_eq_zero (hδ_l1.slice_hasL1 (e (Fin.last q))) hδ le_rfl
     (hslice_0 (e (Fin.last q)))
   rw [hser0,map_zero]
lemma PAn.eq_of_eventually_eq {p : ℕ} {f₁ f₂ : (Fin p → ℂ) → ℂ}
  {F₁ F₂ : MvPowerSeries (Fin p) ℂ} (h₁ : PAn f₁ F₁) (h₂ : PAn f₂ F₂)
  {δ : ℝ} (hδ : 0 < δ) (heq : ∀ z : Fin p → ℂ,(∀ i,‖z i‖ ≤ δ) → f₁ z = f₂ z) :
  F₁ = F₂ := by
 rcases h₁ with ⟨r₁,M₁,h₁⟩
 rcases h₂ with ⟨r₂,M₂,h₂⟩
 let r := min r₁ r₂
 have hr : 0 < r := lt_min h₁.1 h₂.1
 let δ' := min r δ
 have hδ' : 0 < δ' := lt_min hr hδ
 have hdiff := (h₁.mono hr (min_le_left _ _) le_rfl).sub (h₂.mono hr (min_le_right _ _) le_rfl)
 have hsub0 : F₁ - F₂ = 0 := hdiff.eq_zero_of_eq_zero hδ' (min_le_left _ _) fun z hz => by
  rw [sub_eq_zero]
  exact heq z fun i => (hz i).trans (min_le_right _ _)
 exact sub_eq_zero.1 hsub0
end SlicesAndUniqueness
section UniformReciprocal
lemma coeff_pow_eq_zero_of_mdeg_lt {p : ℕ} {U : MvPowerSeries (Fin p) ℂ}
  (hU0 : MvPowerSeries.coeff 0 U = 0) :
  ∀ (n : ℕ) (e : Fin p →₀ ℕ),mdeg e < n → MvPowerSeries.coeff e (U ^ n) = 0
 | 0,_,h => absurd h (Nat.not_lt_zero _)
 | n + 1,e,h => by
   rw [pow_succ,MvPowerSeries.coeff_mul]
   refine Finset.sum_eq_zero fun ab hab => ?_
   have hsum : ab.1 + ab.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
   by_cases hb : ab.2 = 0
   · rw [hb,hU0,mul_zero]
   ·
    have hb_pos : 1 ≤ mdeg ab.2 :=
     Nat.one_le_iff_ne_zero.2 fun h0 => hb ((mdeg_eq_zero_iff ab.2).1 h0)
    have ha_lt : mdeg ab.1 < n := by
     have := mdeg_add ab.1 ab.2;rw [hsum] at this;omega
    rw [coeff_pow_eq_zero_of_mdeg_lt hU0 n ab.1 ha_lt,zero_mul]
noncomputable def invSeries {p : ℕ} (g0 : ℂ) (G : MvPowerSeries (Fin p) ℂ) :
  MvPowerSeries (Fin p) ℂ :=
 let U := 1 - MvPowerSeries.C g0⁻¹ * G
 MvPowerSeries.C g0⁻¹ * mvMk fun e =>
  ∑ n ∈ Finset.range (mdeg e + 1),MvPowerSeries.coeff e (U ^ n)
lemma mul_invSeries {p : ℕ} {g0 : ℂ} (hg0 : g0 ≠ 0) {G : MvPowerSeries (Fin p) ℂ}
  (hG0 : MvPowerSeries.coeff 0 G = g0) :
  G * invSeries g0 G = 1 := by
 let U := 1 - MvPowerSeries.C g0⁻¹ * G
 have hU0 : MvPowerSeries.coeff 0 U = 0 := by
  dsimp [U]
  rw [map_sub,map_one,map_mul,MvPowerSeries.constantCoeff_C,
   ← MvPowerSeries.coeff_zero_eq_constantCoeff,hG0,inv_mul_cancel₀ hg0,sub_self]
 let V' : MvPowerSeries (Fin p) ℂ :=
  mvMk fun e => ∑ n ∈ Finset.range (mdeg e + 1),MvPowerSeries.coeff e (U ^ n)
 have h1UV : (1 - U) * V' = 1 := by
  ext e
  let N := mdeg e + 1
  let S_N : MvPowerSeries (Fin p) ℂ := ∑ n ∈ Finset.range N,U ^ n
  have hcoeff_V' : ∀ a : Fin p →₀ ℕ,mdeg a ≤ mdeg e →
    MvPowerSeries.coeff a V' = MvPowerSeries.coeff a S_N := by
   intro a ha
   dsimp [V',S_N]
   rw [map_sum]
   symm
   rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ ha))]
   intro n hn hnot
   have hlt : mdeg a < n := by
    rw [Finset.mem_range] at hnot;omega
   exact coeff_pow_eq_zero_of_mdeg_lt hU0 n a hlt
  have hmul_eq : MvPowerSeries.coeff e ((1 - U) * V') = MvPowerSeries.coeff e ((1 - U) * S_N) := by
   rw [MvPowerSeries.coeff_mul,MvPowerSeries.coeff_mul]
   refine Finset.sum_congr rfl fun ab hab => ?_
   have hab_le : mdeg ab.2 ≤ mdeg e := by
    have := mdeg_add ab.1 ab.2;rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hab] at this;omega
   rw [hcoeff_V' ab.2 hab_le]
  have hgeom : (1 - U) * S_N = 1 - U ^ N := by
   dsimp [S_N]
   have h := geom_sum_mul U N
   calc (1 - U) * ∑ n ∈ Finset.range N,U ^ n
       = -((∑ n ∈ Finset.range N,U ^ n) * (U - 1)) := by ring
     _ = -(U ^ N - 1) := by rw [h]
     _ = 1 - U ^ N := by ring
  rw [hmul_eq,hgeom,map_sub,coeff_pow_eq_zero_of_mdeg_lt hU0 N e (by dsimp [N];omega),sub_zero]
 have h1U : 1 - U = MvPowerSeries.C g0⁻¹ * G := by dsimp [U];ring
 calc G * invSeries g0 G
     = G * (MvPowerSeries.C g0⁻¹ * V') := rfl
   _ = (MvPowerSeries.C g0⁻¹ * G) * V' := by ring
   _ = (1 - U) * V' := by rw [h1U]
   _ = 1 := h1UV
theorem HL1.inv_uniform {p : ℕ} {r M c₀ : ℝ} {g : (Fin p → ℂ) → ℂ}
  {G : MvPowerSeries (Fin p) ℂ} (h : HL1 r M g G)
  (hc₀ : 0 < c₀) (hg0 : c₀ ≤ ‖g 0‖) :
  let δ := min r (r * c₀ / (2 * (M + c₀)))
  0 < δ ∧ δ ≤ r ∧
  (∀ z : Fin p → ℂ,(∀ i,‖z i‖ ≤ δ) → g z ≠ 0) ∧
  HL1 δ (2 / c₀) (fun z => (g z)⁻¹) (invSeries (g 0) G) := by
 have hg0_ne : g 0 ≠ 0 := by intro h0;rw [h0,norm_zero] at hg0;linarith
 let δ := min r (r * c₀ / (2 * (M + c₀)))
 have hδ_pos : 0 < δ := lt_min h.1 (div_pos (mul_pos h.1 hc₀) (by linarith [h.2.1]))
 have hδ_le : δ ≤ r := min_le_left _ _
 let U := 1 - MvPowerSeries.C (g 0)⁻¹ * G
 let u : (Fin p → ℂ) → ℂ := fun z => 1 - (g 0)⁻¹ * g z
 have hU0 : MvPowerSeries.coeff 0 U = 0 := by
  dsimp [U]
  rw [map_sub,map_one,map_mul,MvPowerSeries.constantCoeff_C,
   ← MvPowerSeries.coeff_zero_eq_constantCoeff,← h.eval_zero,inv_mul_cancel₀ hg0_ne,sub_self]
 have hM_nn : 0 ≤ M := h.2.1
 have hU_r : HL1 r (1 + M / c₀) u U := by
  have h1 := HL1.const (p := p) h.1 (1 : ℂ)
  have h2 := h.smul (g 0)⁻¹
  have hsub := h1.sub h2
  refine hsub.mono h.1 le_rfl ?_
  simp only [norm_one,norm_inv]
  have hinv_le : ‖g 0‖⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀ hg0
  calc 1 + ‖g 0‖⁻¹ * M ≤ 1 + c₀⁻¹ * M := by gcongr
    _ = 1 + M / c₀ := by rw [div_eq_inv_mul]
 have hU_δ : HL1 δ (1 / 2) u U := by
  have ht := hU_r.tail_bound hU0 hδ_pos hδ_le
  refine ht.mono hδ_pos le_rfl ?_
  have hδ2 : δ ≤ r * c₀ / (2 * (M + c₀)) := min_le_right _ _
  have hMc : 0 < M + c₀ := by linarith
  have h1Mc_nn : 0 ≤ 1 + M / c₀ := add_nonneg zero_le_one (div_nonneg hM_nn hc₀.le)
  calc δ / r * (1 + M / c₀)
      ≤ (r * c₀ / (2 * (M + c₀))) / r * (1 + M / c₀) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδ2 h.1.le) h1Mc_nn
    _ = 1 / 2 := by field_simp [h.1.ne',hc₀.ne',hMc.ne'];ring
 let V := invSeries (g 0) G
 have hfin_le : ∀ s : Finset (Fin p →₀ ℕ),
   ∑ e ∈ s,‖MvPowerSeries.coeff e V‖ * δ ^ mdeg e ≤ 2 / c₀ := by
  intro s
  let N := s.sup mdeg + 1
  have hstep1 : ∑ e ∈ s,‖MvPowerSeries.coeff e V‖ * δ ^ mdeg e ≤
    c₀⁻¹ * ∑ n ∈ Finset.range N,∑ e ∈ s,‖MvPowerSeries.coeff e (U ^ n)‖ * δ ^ mdeg e := by
   rw [Finset.sum_comm,Finset.mul_sum]
   refine Finset.sum_le_sum fun e he => ?_
   have heN : mdeg e + 1 ≤ N := Nat.succ_le_succ (Finset.le_sup he)
   dsimp [V,invSeries]
   rw [MvPowerSeries.coeff_C_mul,coeff_mvMk,norm_mul,norm_inv]
   have hinv_le : ‖g 0‖⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀ hg0
   calc ‖g 0‖⁻¹ * ‖∑ n ∈ Finset.range (mdeg e + 1),MvPowerSeries.coeff e (U ^ n)‖ * δ ^ mdeg e
       ≤ c₀⁻¹ * (∑ n ∈ Finset.range (mdeg e + 1),‖MvPowerSeries.coeff e (U ^ n)‖) * δ ^ mdeg e := by
         refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hδ_pos.le _)
         exact mul_le_mul hinv_le (norm_sum_le _ _) (norm_nonneg _) (inv_nonneg.2 hc₀.le)
     _ = c₀⁻¹ * ∑ n ∈ Finset.range (mdeg e + 1),‖MvPowerSeries.coeff e (U ^ n)‖ * δ ^ mdeg e := by
         rw [mul_assoc,Finset.sum_mul]
     _ ≤ c₀⁻¹ * ∑ n ∈ Finset.range N,‖MvPowerSeries.coeff e (U ^ n)‖ * δ ^ mdeg e := by
         refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hc₀.le)
         exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono heN)
           fun _ _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hδ_pos.le _)
  have hstep2 : ∑ n ∈ Finset.range N,∑ e ∈ s,‖MvPowerSeries.coeff e (U ^ n)‖ * δ ^ mdeg e ≤
    ∑ n ∈ Finset.range N,((1 / 2 : ℝ) ^ n) := by
   refine Finset.sum_le_sum fun n _ => ?_
   have hUn := hU_δ.pow n
   exact (hUn.2.2.1.sum_le_tsum s fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hδ_pos.le _)).trans
    hUn.2.2.2.1
  have hstep3 : ∑ n ∈ Finset.range N,((1 / 2 : ℝ) ^ n) ≤ 2 := by
   have hhg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
   calc ∑ n ∈ Finset.range N,((1 / 2 : ℝ) ^ n)
       ≤ ∑' n : ℕ,((1 / 2 : ℝ) ^ n) := hhg.sum_le_tsum _ fun _ _ => by positivity
     _ = (1 - (1 / 2 : ℝ))⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
     _ = 2 := by norm_num
  calc ∑ e ∈ s,‖MvPowerSeries.coeff e V‖ * δ ^ mdeg e
      ≤ c₀⁻¹ * ∑ n ∈ Finset.range N,∑ e ∈ s,‖MvPowerSeries.coeff e (U ^ n)‖ * δ ^ mdeg e := hstep1
    _ ≤ c₀⁻¹ * 2 := mul_le_mul_of_nonneg_left (hstep2.trans hstep3) (inv_nonneg.2 hc₀.le)
    _ = 2 / c₀ := by ring
 have hsum_V : Summable (fun e : Fin p →₀ ℕ => ‖MvPowerSeries.coeff e V‖ * δ ^ mdeg e) :=
  summable_of_sum_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hδ_pos.le _)) hfin_le
 have htsum_V : (∑' e : Fin p →₀ ℕ,‖MvPowerSeries.coeff e V‖ * δ ^ mdeg e) ≤ 2 / c₀ :=
  hsum_V.tsum_le_of_sum_le hfin_le
 let v : (Fin p → ℂ) → ℂ := fun z => ∑' e : Fin p →₀ ℕ,MvPowerSeries.coeff e V * ∏ i : Fin p,z i ^ e i
 have hv_l1 : HL1 δ (2 / c₀) v V := by
  refine ⟨hδ_pos,div_nonneg (by norm_num) hc₀.le,hsum_V,htsum_V,fun z hz => ?_⟩
  have hsn : Summable (fun e : Fin p →₀ ℕ => ‖MvPowerSeries.coeff e V * ∏ i : Fin p,z i ^ e i‖) := by
   refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e => ?_) hsum_V
   rw [norm_mul,norm_prod,← prod_pow_const]
   refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
   refine Finset.prod_le_prod (fun i _ => by rw [norm_pow];exact pow_nonneg (norm_nonneg _) _)
    fun i _ => by rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _
  exact (Summable.of_norm hsn).hasSum
 have hgv : HL1 δ (M * (2 / c₀)) (fun z => g z * v z) (G * V) :=
  (h.mono hδ_pos hδ_le le_rfl).mul hv_l1
 have hGV1 : G * V = 1 := mul_invSeries hg0_ne h.eval_zero.symm
 have hgv1 : ∀ z : Fin p → ℂ,(∀ i,‖z i‖ ≤ δ) → g z * v z = 1 := by
  intro z hz
  have hhs1 := hgv.2.2.2.2 z hz
  rw [hGV1] at hhs1
  have hhs_one := (HL1.const (p := p) hδ_pos (1 : ℂ)).2.2.2.2 z hz
  exact hhs1.unique (by simpa using hhs_one)
 have hne : ∀ z : Fin p → ℂ,(∀ i,‖z i‖ ≤ δ) → g z ≠ 0 := fun z hz h0 => by
  have := hgv1 z hz;rw [h0,zero_mul] at this;exact zero_ne_one this
 have hv_eq : ∀ z : Fin p → ℂ,(∀ i,‖z i‖ ≤ δ) → v z = (g z)⁻¹ := fun z hz =>
  eq_inv_of_mul_eq_one_right (hgv1 z hz)
 refine ⟨hδ_pos,hδ_le,hne,hδ_pos,div_nonneg (by norm_num) hc₀.le,hsum_V,htsum_V,?_⟩
 intro z hz
 dsimp only
 rw [← hv_eq z hz]
 exact hv_l1.2.2.2.2 z hz
lemma continuousOn_coeff_pow {p : ℕ} {S : Set ℂ} {G : ℂ → MvPowerSeries (Fin p) ℂ}
  (hcont : ∀ e : Fin p →₀ ℕ,ContinuousOn (fun w => MvPowerSeries.coeff e (G w)) S) :
  ∀ (n : ℕ) (e : Fin p →₀ ℕ),ContinuousOn (fun w => MvPowerSeries.coeff e ((G w) ^ n)) S
 | 0,e => by
   simp only [pow_zero]
   exact continuousOn_const
 | n + 1,e => by
   have heq : (fun w => MvPowerSeries.coeff e ((G w) ^ (n + 1))) =
     fun w => ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e,
      MvPowerSeries.coeff ab.1 ((G w) ^ n) * MvPowerSeries.coeff ab.2 (G w) := by
    ext w;rw [pow_succ,MvPowerSeries.coeff_mul]
   rw [heq]
   exact continuousOn_finsetSum _ fun ab _ =>
    (continuousOn_coeff_pow hcont n ab.1).mul (hcont ab.2)
lemma continuousOn_coeff_invSeries {p : ℕ} {S : Set ℂ} {G : ℂ → MvPowerSeries (Fin p) ℂ}
  (hcont : ∀ e : Fin p →₀ ℕ,ContinuousOn (fun w => MvPowerSeries.coeff e (G w)) S)
  (hne : ∀ w ∈ S,MvPowerSeries.coeff 0 (G w) ≠ 0) (e : Fin p →₀ ℕ) :
  ContinuousOn (fun w => MvPowerSeries.coeff e (invSeries (MvPowerSeries.coeff 0 (G w)) (G w))) S := by
 let U : ℂ → MvPowerSeries (Fin p) ℂ := fun w => 1 - MvPowerSeries.C (MvPowerSeries.coeff 0 (G w))⁻¹ * G w
 have hU_cont : ∀ a : Fin p →₀ ℕ,ContinuousOn (fun w => MvPowerSeries.coeff a (U w)) S := by
  intro a
  have heq : (fun w => MvPowerSeries.coeff a (U w)) =
    fun w => MvPowerSeries.coeff a (1 : MvPowerSeries (Fin p) ℂ) -
     (MvPowerSeries.coeff 0 (G w))⁻¹ * MvPowerSeries.coeff a (G w) := by
   ext w;simp [U,MvPowerSeries.coeff_C_mul]
  rw [heq]
  exact continuousOn_const.sub (((hcont 0).inv₀ hne).mul (hcont a))
 have heq : (fun w => MvPowerSeries.coeff e (invSeries (MvPowerSeries.coeff 0 (G w)) (G w))) =
   fun w => (MvPowerSeries.coeff 0 (G w))⁻¹ *
    ∑ n ∈ Finset.range (mdeg e + 1),MvPowerSeries.coeff e ((U w) ^ n) := by
  ext w
  dsimp [invSeries,U]
  rw [MvPowerSeries.coeff_C_mul,coeff_mvMk]
 rw [heq]
 exact ((hcont 0).inv₀ hne).mul (continuousOn_finsetSum _ fun n _ => continuousOn_coeff_pow hU_cont n e)
end UniformReciprocal
section MatrixSubst
noncomputable def matSubstVec {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
  Fin p → MvPowerSeries (Fin p) ℂ :=
 fun i => ∑ j : Fin p,MvPowerSeries.C (A i j) * MvPowerSeries.X j
lemma constantCoeff_matSubstVec {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) (i : Fin p) :
  MvPowerSeries.constantCoeff (matSubstVec A i) = 0 := by
 simp [matSubstVec]
lemma hasSubst_matSubstVec {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
  MvPowerSeries.HasSubst (matSubstVec A) :=
 MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i => by
  rw [constantCoeff_matSubstVec A i];exact IsNilpotent.zero
lemma coeff_prod_matSubstVec_eq_zero_of_ne {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ)
  (e a : Fin p →₀ ℕ) (hne : mdeg a ≠ mdeg e) :
  MvPowerSeries.coeff a (∏ i : Fin p,(matSubstVec A i) ^ e i) = 0 := by
 have hhom : ∀ (k : ℕ) (F G : MvPowerSeries (Fin p) ℂ) (d₁ d₂ : ℕ),
   (∀ x,mdeg x ≠ d₁ → MvPowerSeries.coeff x F = 0) →
   (∀ y,mdeg y ≠ d₂ → MvPowerSeries.coeff y G = 0) →
   ∀ z,mdeg z ≠ d₁ + d₂ → MvPowerSeries.coeff z (F * G) = 0 := by
  intro _ F G d₁ d₂ hF hG z hz
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun xy hxy => ?_
  have hsum : mdeg xy.1 + mdeg xy.2 = mdeg z := by rw [← mdeg_add,Finset.HasAntidiagonal.mem_antidiagonal.1 hxy]
  by_cases h1 : mdeg xy.1 = d₁
  · rw [hG xy.2 (by omega),mul_zero]
  · rw [hF xy.1 h1,zero_mul]
 have hlin : ∀ (i : Fin p) (x : Fin p →₀ ℕ),mdeg x ≠ 1 → MvPowerSeries.coeff x (matSubstVec A i) = 0 := by
  intro i x hx
  dsimp [matSubstVec]
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [MvPowerSeries.coeff_C_mul,MvPowerSeries.coeff_X]
  have hne_s : x ≠ Finsupp.single j 1 := by
   intro h;subst h;apply hx
   dsimp [mdeg];rw [Finset.sum_eq_single j] <;> simp (config := { contextual := true }) [Finsupp.single_eq_of_ne]
  rw [if_neg hne_s,mul_zero]
 have hpow : ∀ (i : Fin p) (n : ℕ) (x : Fin p →₀ ℕ),mdeg x ≠ n →
   MvPowerSeries.coeff x ((matSubstVec A i) ^ n) = 0 := by
  intro i n
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero,MvPowerSeries.coeff_one,if_neg (fun h => hx (by rw [h,mdeg_zero]))]
  | succ n ih =>
    intro x hx
    rw [pow_succ]
    exact hhom 0 _ _ n 1 ih (hlin i) x hx
 have hfin : ∀ (s : Finset (Fin p)) (x : Fin p →₀ ℕ),mdeg x ≠ ∑ i ∈ s,e i →
   MvPowerSeries.coeff x (∏ i ∈ s,(matSubstVec A i) ^ e i) = 0 := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    simp only [Finset.prod_empty,Finset.sum_empty] at hx ⊢
    rw [MvPowerSeries.coeff_one,if_neg (fun h => hx (by rw [h,mdeg_zero]))]
  | insert i s hi ih =>
    intro x hx
    rw [Finset.prod_insert hi]
    rw [Finset.sum_insert hi] at hx
    exact hhom 0 _ _ (e i) (∑ j ∈ s,e j) (hpow i (e i)) ih x hx
 exact hfin Finset.univ a hne
theorem HL1.subst_matrix {p : ℕ} {r M : ℝ} {f : (Fin p → ℂ) → ℂ}
  {F : MvPowerSeries (Fin p) ℂ} (h : HL1 r M f F)
  (A : Matrix (Fin p) (Fin p) ℂ) :
  let B := 1 + ∑ i : Fin p,∑ j : Fin p,‖A i j‖
  HL1 (r / B) M (fun z => f (A.mulVec z)) (MvPowerSeries.subst (matSubstVec A) F) := by
 let B := 1 + ∑ i : Fin p,∑ j : Fin p,‖A i j‖
 have hB_ge1 : 1 ≤ B := by
  dsimp [B]
  have hnn : 0 ≤ ∑ i : Fin p,∑ j : Fin p,‖A i j‖ :=
   Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith
 have hB_pos : 0 < B := by linarith
 let r' := r / B
 have hr' : 0 < r' := div_pos h.1 hB_pos
 have hrow_l1 : ∀ i : Fin p,HL1 r' r (fun z => (A.mulVec z) i) (matSubstVec A i) := by
  intro i
  have hsum_j : HL1 r' (∑ j : Fin p,‖A i j‖ * r')
    (fun z => ∑ j : Fin p,A i j * z j) (matSubstVec A i) := by
   refine HL1.finset_sum Finset.univ hr' fun j _ => ?_
   exact (HL1.var hr' j).smul (A i j)
  refine hsum_j.mono hr' le_rfl ?_
  rw [← Finset.sum_mul]
  have hle_B : (∑ j : Fin p,‖A i j‖) ≤ B := by
   dsimp [B]
   have h1 : (∑ j : Fin p,‖A i j‖) ≤ ∑ i' : Fin p,∑ j : Fin p,‖A i' j‖ :=
    Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
   linarith
  calc (∑ j : Fin p,‖A i j‖) * r' ≤ B * (r / B) := mul_le_mul_of_nonneg_right hle_B hr'.le
    _ = r := mul_div_cancel₀ r hB_pos.ne'
 have hmon_l1 : ∀ e : Fin p →₀ ℕ,
   HL1 r' (r ^ mdeg e) (fun z => ∏ i : Fin p,(A.mulVec z i) ^ e i)
    (∏ i : Fin p,(matSubstVec A i) ^ e i) := by
  intro e
  have hp := HL1.finset_prod (p := p) Finset.univ hr' fun i _ => (hrow_l1 i).pow (e i)
  rwa [prod_pow_const] at hp
 have hcoeff_subst : ∀ a : Fin p →₀ ℕ,
   MvPowerSeries.coeff a (MvPowerSeries.subst (matSubstVec A) F) =
    ∑' e : Fin p →₀ ℕ,MvPowerSeries.coeff e F *
     MvPowerSeries.coeff a (∏ i : Fin p,(matSubstVec A i) ^ e i) := by
  intro a
  rw [MvPowerSeries.coeff_subst (hasSubst_matSubstVec A) F a]
  have hfin : (Function.support fun e : Fin p →₀ ℕ =>
    MvPowerSeries.coeff e F * MvPowerSeries.coeff a (∏ i : Fin p,(matSubstVec A i) ^ e i)).Finite := by
   have hsub : (Function.support fun e : Fin p →₀ ℕ =>
     MvPowerSeries.coeff e F * MvPowerSeries.coeff a (∏ i : Fin p,(matSubstVec A i) ^ e i)) ⊆
     {e : Fin p →₀ ℕ | ∀ i : Fin p,e i ≤ mdeg a} := by
    intro e he i
    simp only [Function.mem_support] at he
    have hdeg_eq : mdeg e = mdeg a := by
     by_contra hne
     apply he
     rw [coeff_prod_matSubstVec_eq_zero_of_ne A e a (Ne.symm hne),mul_zero]
    have hle : e i ≤ mdeg e := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
   refine Set.Finite.subset ?_ hsub
   have hbox : ({e : Fin p →₀ ℕ | ∀ i : Fin p,e i ≤ mdeg a}) =
     Finsupp.equivFunOnFinite.symm '' {g : Fin p → ℕ | ∀ i : Fin p,g i ≤ mdeg a} := by
    ext e
    simp only [Set.mem_ofPred_eq,Set.mem_image]
    exact ⟨fun h => ⟨fun i => e i,h,by ext i;simp⟩,fun ⟨g,hg,hge⟩ i => by rw [← hge];simpa using hg i⟩
   rw [hbox]
   refine Set.Finite.image _ ?_
   have hpi : {g : Fin p → ℕ | ∀ i : Fin p,g i ≤ mdeg a} =
     Set.pi Set.univ (fun _ : Fin p => Set.Iic (mdeg a)) := by
    ext g;simp [Set.mem_Iic,Pi.le_def]
   rw [hpi]
   exact Set.Finite.pi fun _ => Set.finite_Iic _
  have hprod_eq : ∀ e : Fin p →₀ ℕ,
    (e.prod fun i k => matSubstVec A i ^ k) = ∏ i : Fin p,matSubstVec A i ^ e i :=
   fun e => Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
  simp_rw [hprod_eq]
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)]
  exact (tsum_eq_sum fun e he => by
   by_contra hne
   exact he (hfin.mem_toFinset.2 hne)).symm
 have hfin_le : ∀ s : Finset (Fin p →₀ ℕ),
   ∑ a ∈ s,‖MvPowerSeries.coeff a (MvPowerSeries.subst (matSubstVec A) F)‖ * r' ^ mdeg a ≤ M := by
  intro s
  let dmax := s.sup mdeg
  let E_fin : Finset (Fin p →₀ ℕ) :=
   ((Finset.univ : Finset (Fin p)).pi fun _ => Finset.range (dmax + 1)).image
    (fun g => Finsupp.equivFunOnFinite.symm fun i => g i (Finset.mem_univ i))
  have hE_mem : ∀ a ∈ s,∀ e : Fin p →₀ ℕ,mdeg e = mdeg a → e ∈ E_fin := by
   intro a ha e heq
   refine Finset.mem_image.2 ⟨fun i _ => e i,?_,by ext i;simp⟩
   rw [Finset.mem_pi]
   intro i _
   rw [Finset.mem_range]
   have h1 : e i ≤ mdeg e := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
   have h2 : mdeg a ≤ dmax := Finset.le_sup ha
   omega
  have hstep1 : ∑ a ∈ s,‖MvPowerSeries.coeff a (MvPowerSeries.subst (matSubstVec A) F)‖ * r' ^ mdeg a ≤
    ∑ e ∈ E_fin,‖MvPowerSeries.coeff e F‖ *
     (∑ a ∈ s,‖MvPowerSeries.coeff a (∏ i : Fin p,(matSubstVec A i) ^ e i)‖ * r' ^ mdeg a) := by
   have hinner_eq : ∀ a ∈ s,
     MvPowerSeries.coeff a (MvPowerSeries.subst (matSubstVec A) F) =
      ∑ e ∈ E_fin,MvPowerSeries.coeff e F *
       MvPowerSeries.coeff a (∏ i : Fin p,(matSubstVec A i) ^ e i) := by
    intro a ha
    rw [hcoeff_subst a,tsum_eq_sum]
    intro e he
    by_cases hdeg : mdeg e = mdeg a
    · exact absurd (hE_mem a ha e hdeg) he
    · rw [coeff_prod_matSubstVec_eq_zero_of_ne A e a (Ne.symm hdeg),mul_zero]
   have hrew : ∑ a ∈ s,∑ e ∈ E_fin,‖MvPowerSeries.coeff e F‖ *
      (‖MvPowerSeries.coeff a (∏ i : Fin p,(matSubstVec A i) ^ e i)‖ * r' ^ mdeg a) =
     ∑ e ∈ E_fin,‖MvPowerSeries.coeff e F‖ *
      (∑ a ∈ s,‖MvPowerSeries.coeff a (∏ i : Fin p,(matSubstVec A i) ^ e i)‖ * r' ^ mdeg a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
   rw [← hrew]
   refine Finset.sum_le_sum fun a ha => ?_
   rw [hinner_eq a ha]
   calc ‖∑ e ∈ E_fin,MvPowerSeries.coeff e F * MvPowerSeries.coeff a (∏ i,(matSubstVec A i) ^ e i)‖ * r' ^ mdeg a
       ≤ (∑ e ∈ E_fin,‖MvPowerSeries.coeff e F * MvPowerSeries.coeff a (∏ i,(matSubstVec A i) ^ e i)‖) * r' ^ mdeg a :=
         mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr'.le _)
     _ = ∑ e ∈ E_fin,‖MvPowerSeries.coeff e F‖ *
           (‖MvPowerSeries.coeff a (∏ i,(matSubstVec A i) ^ e i)‖ * r' ^ mdeg a) := by
         rw [Finset.sum_mul]
         refine Finset.sum_congr rfl fun e _ => by rw [norm_mul,mul_assoc]
  have hstep2 : ∑ e ∈ E_fin,‖MvPowerSeries.coeff e F‖ *
     (∑ a ∈ s,‖MvPowerSeries.coeff a (∏ i : Fin p,(matSubstVec A i) ^ e i)‖ * r' ^ mdeg a) ≤
    ∑ e ∈ E_fin,‖MvPowerSeries.coeff e F‖ * r ^ mdeg e := by
   refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
   exact ((hmon_l1 e).2.2.1.sum_le_tsum s fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr'.le _)).trans
    (hmon_l1 e).2.2.2.1
  have hstep3 : ∑ e ∈ E_fin,‖MvPowerSeries.coeff e F‖ * r ^ mdeg e ≤ M :=
   (h.2.2.1.sum_le_tsum E_fin fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg h.1.le _)).trans h.2.2.2.1
  exact hstep1.trans (hstep2.trans hstep3)
 have hsum_sub : Summable (fun a : Fin p →₀ ℕ =>
   ‖MvPowerSeries.coeff a (MvPowerSeries.subst (matSubstVec A) F)‖ * r' ^ mdeg a) :=
  summable_of_sum_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr'.le _)) hfin_le
 have htsum_sub : (∑' a,‖MvPowerSeries.coeff a (MvPowerSeries.subst (matSubstVec A) F)‖ * r' ^ mdeg a) ≤ M :=
  hsum_sub.tsum_le_of_sum_le hfin_le
 refine ⟨hr',h.2.1,hsum_sub,htsum_sub,?_⟩
 intro z hz
 have hAz : ∀ i : Fin p,‖(A.mulVec z) i‖ ≤ r := fun i => (hrow_l1 i).norm_le hz
 have hdouble_norm : Summable (fun ea : (Fin p →₀ ℕ) × (Fin p →₀ ℕ) =>
   ‖MvPowerSeries.coeff ea.1 F * MvPowerSeries.coeff ea.2 (∏ i : Fin p,(matSubstVec A i) ^ ea.1 i) *
    ∏ j : Fin p,z j ^ ea.2 j‖) := by
  refine summable_of_sum_le (c := M) (fun _ => norm_nonneg _) (fun s => ?_)
  let s1 : Finset (Fin p →₀ ℕ) := s.image Prod.fst
  let s2 : Finset (Fin p →₀ ℕ) := s.image Prod.snd
  calc ∑ ea ∈ s,‖MvPowerSeries.coeff ea.1 F * MvPowerSeries.coeff ea.2 (∏ i,(matSubstVec A i) ^ ea.1 i) *
          ∏ j,z j ^ ea.2 j‖
      ≤ ∑ ea ∈ s1 ×ˢ s2,‖MvPowerSeries.coeff ea.1 F * MvPowerSeries.coeff ea.2 (∏ i,(matSubstVec A i) ^ ea.1 i) *
          ∏ j,z j ^ ea.2 j‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun ea hea => Finset.mem_product.2
          ⟨Finset.mem_image_of_mem _ hea,Finset.mem_image_of_mem _ hea⟩) (fun _ _ _ => norm_nonneg _)
    _ = ∑ e ∈ s1,∑ a ∈ s2,‖MvPowerSeries.coeff e F * MvPowerSeries.coeff a (∏ i,(matSubstVec A i) ^ e i) *
          ∏ j,z j ^ a j‖ := Finset.sum_product _ _ _
    _ ≤ ∑ e ∈ s1,‖MvPowerSeries.coeff e F‖ * r ^ mdeg e := by
        refine Finset.sum_le_sum fun e _ => ?_
        calc ∑ a ∈ s2,‖MvPowerSeries.coeff e F * MvPowerSeries.coeff a (∏ i,(matSubstVec A i) ^ e i) *
                ∏ j,z j ^ a j‖
            ≤ ∑ a ∈ s2,‖MvPowerSeries.coeff e F‖ *
                (‖MvPowerSeries.coeff a (∏ i,(matSubstVec A i) ^ e i)‖ * r' ^ mdeg a) := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [norm_mul,norm_mul,mul_assoc,norm_prod,← prod_pow_const]
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
              refine Finset.prod_le_prod (fun j _ => by rw [norm_pow];exact pow_nonneg (norm_nonneg _) _)
                fun j _ => by rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) (hz j) _
          _ = ‖MvPowerSeries.coeff e F‖ *
                ∑ a ∈ s2,‖MvPowerSeries.coeff a (∏ i,(matSubstVec A i) ^ e i)‖ * r' ^ mdeg a :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ ‖MvPowerSeries.coeff e F‖ * r ^ mdeg e := mul_le_mul_of_nonneg_left
              (((hmon_l1 e).2.2.1.sum_le_tsum s2 fun _ _ =>
                mul_nonneg (norm_nonneg _) (pow_nonneg hr'.le _)).trans (hmon_l1 e).2.2.2.1)
              (norm_nonneg _)
    _ ≤ M := (h.2.2.1.sum_le_tsum s1 fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg h.1.le _)).trans h.2.2.2.1
 have hdouble_sum : Summable (fun ea : (Fin p →₀ ℕ) × (Fin p →₀ ℕ) =>
   MvPowerSeries.coeff ea.1 F * MvPowerSeries.coeff ea.2 (∏ i : Fin p,(matSubstVec A i) ^ ea.1 i) *
    ∏ j : Fin p,z j ^ ea.2 j) := Summable.of_norm hdouble_norm
 have hsum_e_a : HasSum (fun ea : (Fin p →₀ ℕ) × (Fin p →₀ ℕ) =>
   MvPowerSeries.coeff ea.1 F * MvPowerSeries.coeff ea.2 (∏ i : Fin p,(matSubstVec A i) ^ ea.1 i) *
    ∏ j : Fin p,z j ^ ea.2 j) (f (A.mulVec z)) := by
  have hhs_f := h.2.2.2.2 (A.mulVec z) hAz
  have hfib_e : ∀ e : Fin p →₀ ℕ,HasSum (fun a : Fin p →₀ ℕ =>
    MvPowerSeries.coeff e F * MvPowerSeries.coeff a (∏ i : Fin p,(matSubstVec A i) ^ e i) *
     ∏ j : Fin p,z j ^ a j)
    (MvPowerSeries.coeff e F * ∏ i : Fin p,(A.mulVec z i) ^ e i) := fun e => by
   have hm := ((hmon_l1 e).2.2.2.2 z hz).mul_left (MvPowerSeries.coeff e F)
   exact hm.congr_fun fun a => by ring
  have hhs_all := hdouble_sum.hasSum
  have heq := (hhs_all.prod_fiberwise hfib_e).unique hhs_f
  rwa [heq] at hhs_all
 have hswap := (Equiv.prodComm (Fin p →₀ ℕ) (Fin p →₀ ℕ)).hasSum_iff.2 hsum_e_a
 have hfib_a : ∀ a : Fin p →₀ ℕ,HasSum (fun e : Fin p →₀ ℕ =>
   MvPowerSeries.coeff e F * MvPowerSeries.coeff a (∏ i : Fin p,(matSubstVec A i) ^ e i) *
    ∏ j : Fin p,z j ^ a j)
   (MvPowerSeries.coeff a (MvPowerSeries.subst (matSubstVec A) F) * ∏ j : Fin p,z j ^ a j) := by
  intro a
  rw [hcoeff_subst a]
  have hsn_a : Summable (fun e : Fin p →₀ ℕ =>
    MvPowerSeries.coeff e F * MvPowerSeries.coeff a (∏ i : Fin p,(matSubstVec A i) ^ e i)) := by
   refine summable_of_ne_finset_zero (s := ((Finset.univ : Finset (Fin p)).pi fun _ =>
    Finset.range (mdeg a + 1)).image
     (fun g => Finsupp.equivFunOnFinite.symm fun i => g i (Finset.mem_univ i))) ?_
   intro e he
   by_cases hdeg : mdeg e = mdeg a
   ·
    exfalso;apply he
    refine Finset.mem_image.2 ⟨fun i _ => e i,?_,by ext i;simp⟩
    rw [Finset.mem_pi];intro i _;rw [Finset.mem_range]
    have h1 : e i ≤ mdeg e := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
   · rw [coeff_prod_matSubstVec_eq_zero_of_ne A e a (Ne.symm hdeg),mul_zero]
  exact hsn_a.hasSum.mul_right _
 exact hswap.prod_fiberwise hfib_a
end MatrixSubst
section ParametricCircleIntegral
theorem HL1.circleIntegral {q : ℕ} {ρ r r' M : ℝ}
  (hρ : 0 < ρ) (hr' : 0 < r') (hr'r : r' < r) (hM : 0 ≤ M)
  {g : ℂ → (Fin q → ℂ) → ℂ} {G : ℂ → MvPowerSeries (Fin q) ℂ}
  (hL1 : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,HL1 r M (g w) (G w))
  (hcont : ∀ e : Fin q →₀ ℕ,ContinuousOn (fun w => MvPowerSeries.coeff e (G w)) (Metric.sphere (0 : ℂ) ρ)) :
  HL1 r' (ρ * M * (1 - r' / r)⁻¹ ^ q)
   (fun z' => (2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(0,ρ),g w z')
   (mvMk fun e => (2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(0,ρ),MvPowerSeries.coeff e (G w)) := by
 let I_ser : MvPowerSeries (Fin q) ℂ :=
  mvMk fun e => (2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(0,ρ),MvPowerSeries.coeff e (G w)
 have h2piI_norm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat,
   Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
 have hr_pos : 0 < r := hr'.trans hr'r
 have hbound : ∀ e : Fin q →₀ ℕ,‖MvPowerSeries.coeff e I_ser‖ * r ^ mdeg e ≤ ρ * M := by
  intro e
  simp only [I_ser,coeff_mvMk,norm_mul,norm_inv,h2piI_norm]
  have hcoeff_bd : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
    ‖MvPowerSeries.coeff e (G w)‖ ≤ M / r ^ mdeg e := fun w hw =>
   (le_div_iff₀ (pow_pos hr_pos _)).2 ((hL1 w hw).coeff_le e)
  have hint_bd : ‖∮ w in C(0,ρ),MvPowerSeries.coeff e (G w)‖ ≤
    2 * Real.pi * ρ * (M / r ^ mdeg e) :=
   circleIntegral.norm_integral_le_of_norm_le_const (c := 0) (R := ρ) hρ.le
    (f := fun w => MvPowerSeries.coeff e (G w)) (C := M / r ^ mdeg e) hcoeff_bd
  have hr_ne : r ^ mdeg e ≠ 0 := pow_ne_zero _ hr_pos.ne'
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0,ρ),MvPowerSeries.coeff e (G w)‖ * r ^ mdeg e
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * (M / r ^ mdeg e)) * r ^ mdeg e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hint_bd (by positivity))
          (pow_nonneg hr_pos.le _)
    _ = ρ * M := by field_simp [hpi_pos.ne',hr_ne]
 refine HL1.of_coeff_bound hr' hr'r (mul_nonneg hρ.le hM) hbound ?_
 intro z' hz'
 let F_int : (Fin q →₀ ℕ) → ℝ → ℂ := fun e θ =>
  deriv (circleMap 0 ρ) θ • (MvPowerSeries.coeff e (G (circleMap 0 ρ θ)) * ∏ i : Fin q,z' i ^ e i)
 have hθ0 : 0 ≤ r' / r := div_nonneg hr'.le hr_pos.le
 have hθ1 : r' / r < 1 := (div_lt_one hr_pos).2 hr'r
 have hgeom := summable_geom_mdeg q hθ0 hθ1
 have hmap_mem : ∀ θ : ℝ,circleMap 0 ρ θ ∈ Metric.sphere (0 : ℂ) ρ := fun θ =>
  circleMap_mem_sphere 0 hρ.le θ
 have hnorm_F : ∀ (e : Fin q →₀ ℕ) (θ : ℝ),‖F_int e θ‖ ≤ ρ * M * (r' / r) ^ mdeg e := by
  intro e θ
  dsimp [F_int]
  rw [norm_mul,deriv_circleMap,norm_mul,Complex.norm_I,mul_one,
   norm_circleMap_zero,abs_of_pos hρ]
  have hc := (hL1 (circleMap 0 ρ θ) (hmap_mem θ)).coeff_le e
  have hprod_le : ‖∏ i : Fin q,z' i ^ e i‖ ≤ r' ^ mdeg e := by
   rw [norm_prod,← prod_pow_const]
   refine Finset.prod_le_prod (fun i _ => by rw [norm_pow];exact pow_nonneg (norm_nonneg _) _)
    fun i _ => by rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) (hz' i) _
  calc ρ * ‖MvPowerSeries.coeff e (G (circleMap 0 ρ θ)) * ∏ i,z' i ^ e i‖
      = ρ * (‖MvPowerSeries.coeff e (G (circleMap 0 ρ θ))‖ * ‖∏ i,z' i ^ e i‖) := by rw [norm_mul]
    _ ≤ ρ * ((M / r ^ mdeg e) * r' ^ mdeg e) := by
        gcongr
        exact (le_div_iff₀ (pow_pos hr_pos _)).2 hc
    _ = ρ * M * (r' / r) ^ mdeg e := by rw [div_pow];field_simp [hr_pos.ne']
 have hF_cont : ∀ e : Fin q →₀ ℕ,Continuous (F_int e) := by
  intro e
  have h1 : Continuous (fun θ : ℝ => deriv (circleMap 0 ρ) θ) := by
   simp_rw [deriv_circleMap]
   exact (continuous_circleMap 0 ρ).mul continuous_const
  have h2 : Continuous (fun θ : ℝ => MvPowerSeries.coeff e (G (circleMap 0 ρ θ))) :=
   (hcont e).comp_continuous (continuous_circleMap 0 ρ) hmap_mem
  exact h1.smul (h2.mul continuous_const)
 have hF_int : ∀ e : Fin q →₀ ℕ,
   MeasureTheory.Integrable (F_int e) (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun e =>
  (hF_cont e).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
 have hsum_int_norm : Summable (fun e : Fin q →₀ ℕ =>
   ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),‖F_int e θ‖) := by
  refine Summable.of_nonneg_of_le (fun e => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
   (fun e => ?_) (hgeom.mul_left (2 * Real.pi * (ρ * M)))
  calc (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),‖F_int e θ‖)
      ≤ ∫ _θ in Set.Ioc (0 : ℝ) (2 * Real.pi),(ρ * M * (r' / r) ^ mdeg e) := by
        refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top))
          (Filter.Eventually.of_forall fun θ => hnorm_F e θ)
    _ = 2 * Real.pi * (ρ * M) * (r' / r) ^ mdeg e := by
        rw [MeasureTheory.setIntegral_const,MeasureTheory.measureReal_def,Real.volume_Ioc,sub_zero,
          ENNReal.toReal_ofReal (by positivity),smul_eq_mul];ring
 have hhs_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hsum_int_norm
 have htsum_pt : ∀ θ : ℝ,(∑' e : Fin q →₀ ℕ,F_int e θ) =
   deriv (circleMap 0 ρ) θ • g (circleMap 0 ρ θ) z' := by
  intro θ
  have hz'_r : ∀ i : Fin q,‖z' i‖ ≤ r := fun i => (hz' i).trans hr'r.le
  have hhs := ((hL1 (circleMap 0 ρ θ) (hmap_mem θ)).2.2.2.2 z' hz'_r).const_smul
   (deriv (circleMap 0 ρ) θ)
  exact hhs.tsum_eq
 simp_rw [htsum_pt] at hhs_int
 have hhs_scaled := hhs_int.mul_left (2 * Real.pi * Complex.I)⁻¹
 have hci : (∮ w in C(0,ρ),g w z') =
   ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),deriv (circleMap 0 ρ) θ • g (circleMap 0 ρ θ) z' :=
  intervalIntegral.integral_of_le (by positivity)
 rw [hci]
 refine hhs_scaled.congr_fun fun e => ?_
 have hci_e : (∮ w in C(0,ρ),MvPowerSeries.coeff e (G w)) =
   ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),deriv (circleMap 0 ρ) θ • MvPowerSeries.coeff e (G (circleMap 0 ρ θ)) :=
  intervalIntegral.integral_of_le (by positivity)
 simp only [coeff_mvMk,hci_e,F_int]
 have hpull : (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
   deriv (circleMap 0 ρ) θ • (MvPowerSeries.coeff e (G (circleMap 0 ρ θ)) * ∏ i : Fin q,z' i ^ e i)) =
   (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
    deriv (circleMap 0 ρ) θ • MvPowerSeries.coeff e (G (circleMap 0 ρ θ))) * ∏ i : Fin q,z' i ^ e i := by
  rw [← MeasureTheory.integral_mul_const]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp [smul_eq_mul,mul_assoc]
 rw [hpull];ring
end ParametricCircleIntegral
end MO440308.PA
namespace MO440308.WeierstrassCurve
open scoped BigOperators
open MO440308.Puiseux MO440308.PA
section ZeroFactorization1D
lemma finite_zeros_closedBall {R ρ : ℝ} (hρ0 : 0 < ρ) (hρR : ρ < R)
  {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
  (hne : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,h w ≠ 0) :
  {w ∈ Metric.closedBall (0 : ℂ) ρ | h w = 0}.Finite := by
 by_contra hinf
 have hcomp : IsCompact (Metric.closedBall (0 : ℂ) ρ) := isCompact_closedBall 0 ρ
 have hsub : {w ∈ Metric.closedBall (0 : ℂ) ρ | h w = 0} ⊆ Metric.closedBall 0 ρ :=
  fun _ hw => hw.1
 rcases Set.Infinite.exists_accPt_of_subset_isCompact hinf hcomp hsub with ⟨w₀,hw₀_cb,hacc⟩
 have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) R := by
  rw [Metric.mem_ball,dist_zero_right]
  have : ‖w₀‖ ≤ ρ := by simpa [Metric.mem_closedBall,dist_zero_right] using hw₀_cb
  exact this.trans_lt hρR
 have han_on : AnalyticOnNhd ℂ h (Metric.ball 0 R) :=
  hh.analyticOnNhd Metric.isOpen_ball
 have han_w₀ : AnalyticAt ℂ h w₀ := han_on w₀ hw₀_ball
 rcases han_w₀.eventually_eq_zero_or_eventually_ne_zero with hev0 | hevne
 ·
  have hpre : IsPreconnected (Metric.ball (0 : ℂ) R) := (convex_ball (0 : ℂ) R).isPreconnected
  have heq0 : Set.EqOn h 0 (Metric.ball 0 R) :=
   han_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hw₀_ball hev0
  have hρ_sph : (ρ : ℂ) ∈ Metric.sphere (0 : ℂ) ρ := by
   simp [Complex.norm_real,abs_of_pos hρ0]
  have hρ_ball : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) R := by
   simp [Metric.mem_ball,Complex.norm_real,abs_of_pos hρ0,hρR]
  exact hne (ρ : ℂ) hρ_sph (heq0 hρ_ball)
 ·
  rw [eventually_nhdsWithin_iff] at hevne
  rw [accPt_iff_frequently_nhdsNE] at hacc
  have hfreq : ∃ᶠ z in nhdsWithin w₀ {w₀}ᶜ,h z = 0 :=
   hacc.mono fun z hz => hz.2
  have hfreq' : ∃ᶠ z in nhdsWithin w₀ {w₀}ᶜ,False :=
   (hfreq.and_eventually (eventually_nhdsWithin_iff.2 hevne)).mono fun z ⟨h0,hne'⟩ => hne' h0
  exact hfreq'.exists.elim fun _ hf => hf
lemma exists_not_div_pow {R : ℝ} {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
  {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.ball 0 R) (hnot0 : ∃ w ∈ Metric.ball 0 R,h w ≠ 0) :
  ∃ m : ℕ,¬ (∃ g : ℂ → ℂ,DifferentiableOn ℂ g (Metric.ball 0 R) ∧
   ∀ w ∈ Metric.ball 0 R,h w = (w - w₀) ^ m * g w) := by
 by_contra hall
 push Not at hall
 have hdist : ‖w₀‖ < R := by simpa [Metric.mem_ball,dist_zero_right] using hw₀
 obtain ⟨r₁,hr₁_def⟩ : ∃ r₁ : ℝ,r₁ = (R - ‖w₀‖) / 2 := ⟨_,rfl⟩
 have hr₁_pos : 0 < r₁ := by rw [hr₁_def];linarith
 have hcb_sub : Metric.closedBall w₀ r₁ ⊆ Metric.ball 0 R := by
  intro w hw
  have hww₀ : ‖w - w₀‖ ≤ r₁ := by simpa [Metric.mem_closedBall,dist_eq_norm] using hw
  rw [Metric.mem_ball,dist_zero_right]
  have htri : ‖w‖ ≤ ‖w₀‖ + ‖w - w₀‖ := by simpa [add_comm] using norm_add_le (w - w₀) w₀
  linarith [hr₁_def]
 have hsph_comp : IsCompact (Metric.sphere w₀ r₁) := isCompact_sphere w₀ r₁
 have hh_cont_sph : ContinuousOn (fun w => ‖h w‖) (Metric.sphere w₀ r₁) :=
  (hh.continuousOn.mono (Metric.sphere_subset_closedBall.trans hcb_sub)).norm
 have hsph_ne : (Metric.sphere w₀ r₁).Nonempty := ⟨w₀ + (r₁ : ℂ),by
  simp [Complex.norm_real,abs_of_pos hr₁_pos]⟩
 rcases hsph_comp.exists_isMaxOn hsph_ne hh_cont_sph with ⟨w_max,_,hmax⟩
 let M := ‖h w_max‖
 have hM_nn : 0 ≤ M := norm_nonneg _
 have hzero_ball : ∀ w ∈ Metric.ball w₀ (r₁ / 2),h w = 0 := by
  intro w hw
  have hww₀ : ‖w - w₀‖ < r₁ / 2 := by simpa [Metric.mem_ball,dist_eq_norm] using hw
  have hw_r₁ : w ∈ Metric.ball w₀ r₁ := by
   rw [Metric.mem_ball,dist_eq_norm];linarith
  have hbound_m : ∀ m : ℕ,‖h w‖ ≤ (1 / 2 : ℝ) ^ m * (2 * M) := by
   intro m
   rcases hall m with ⟨g,hg_diff,hhg⟩
   have hg_cb : DifferentiableOn ℂ g (Metric.closedBall w₀ r₁) := hg_diff.mono hcb_sub
   have hcauchy : (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(w₀,r₁),(ζ - w)⁻¹ * g ζ = g w := by
    have h1 := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
     (c := w₀) (R := r₁) (s := ∅) Set.countable_empty hw_r₁
     hg_cb.continuousOn (fun ζ hζ =>
      hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hcb_sub (Metric.ball_subset_closedBall hζ.1))))
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
     simp [Real.pi_ne_zero,Complex.I_ne_zero]
    simpa [smul_eq_mul] using (congrArg (fun x => (2 * Real.pi * Complex.I)⁻¹ * x) h1).trans
     (by rw [smul_eq_mul,← mul_assoc,inv_mul_cancel₀ h2pi,one_mul])
   have hg_sph : ∀ ζ ∈ Metric.sphere w₀ r₁,‖(ζ - w)⁻¹ * g ζ‖ ≤ (2 / r₁) * (M / r₁ ^ m) := by
    intro ζ hζ
    have hζ_norm : ‖ζ - w₀‖ = r₁ := by simpa [Metric.mem_sphere,dist_eq_norm] using hζ
    have hζ_ball : ζ ∈ Metric.ball 0 R := hcb_sub (Metric.sphere_subset_closedBall hζ)
    have hζw : r₁ / 2 ≤ ‖ζ - w‖ := by
     have htri : ‖ζ - w₀‖ ≤ ‖ζ - w‖ + ‖w - w₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (ζ - w) (w - w₀)
     linarith
    have hinv_le : ‖(ζ - w)⁻¹‖ ≤ 2 / r₁ := by
     rw [norm_inv]
     calc ‖ζ - w‖⁻¹ ≤ (r₁ / 2)⁻¹ := inv_anti₀ (by positivity) hζw
       _ = 2 / r₁ := by field_simp [hr₁_pos.ne']
    have hg_le : ‖g ζ‖ ≤ M / r₁ ^ m := by
     have hmul := congrArg norm (hhg ζ hζ_ball)
     rw [norm_mul,norm_pow,hζ_norm] at hmul
     have hle_M : ‖h ζ‖ ≤ M := hmax hζ
     rw [hmul] at hle_M
     exact (le_div_iff₀' (pow_pos hr₁_pos m)).2 hle_M
    rw [norm_mul]
    exact mul_le_mul hinv_le hg_le (norm_nonneg _) (by positivity)
   have h2piI_norm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat,
     Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
   have hgw_le : ‖g w‖ ≤ 2 * M / r₁ ^ m := by
    rw [← hcauchy,norm_mul,norm_inv,h2piI_norm]
    have hint := circleIntegral.norm_integral_le_of_norm_le_const (c := w₀) (R := r₁) hr₁_pos.le
     hg_sph
    have hpi : 0 < 2 * Real.pi := by positivity
    calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(w₀,r₁),(ζ - w)⁻¹ * g ζ‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r₁ * (2 / r₁ * (M / r₁ ^ m))) := by gcongr
      _ = 2 * M / r₁ ^ m := by field_simp [hpi.ne',hr₁_pos.ne']
   have hw_ball : w ∈ Metric.ball 0 R := hcb_sub (Metric.ball_subset_closedBall hw_r₁)
   rw [hhg w hw_ball,norm_mul,norm_pow]
   have hpow_le : ‖w - w₀‖ ^ m ≤ (r₁ / 2) ^ m := pow_le_pow_left₀ (norm_nonneg _) hww₀.le m
   calc ‖w - w₀‖ ^ m * ‖g w‖
       ≤ (r₁ / 2) ^ m * (2 * M / r₁ ^ m) :=
         mul_le_mul hpow_le hgw_le (norm_nonneg _) (by positivity)
     _ = (1 / 2 : ℝ) ^ m * (2 * M) := by
         rw [div_pow,div_pow,one_pow]
         field_simp [pow_ne_zero m hr₁_pos.ne']
  by_contra hne0
  have hpos : 0 < ‖h w‖ := norm_pos_iff.2 hne0
  have htend : Filter.Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m * (2 * M)) Filter.atTop (nhds 0) := by
   simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (2 * M)
  rcases (Metric.tendsto_atTop.1 htend) (‖h w‖ / 2) (by positivity) with ⟨N,hN⟩
  have hlt := hN N le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hlt
  linarith [hbound_m N]
 have han_on : AnalyticOnNhd ℂ h (Metric.ball 0 R) := hh.analyticOnNhd Metric.isOpen_ball
 have hev0 : h =ᶠ[nhds w₀] 0 := by
  filter_upwards [Metric.ball_mem_nhds w₀ (by positivity : 0 < r₁ / 2)] with w hw
  exact hzero_ball w hw
 have heq0 := han_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero
  (convex_ball (0 : ℂ) R).isPreconnected hw₀ hev0
 rcases hnot0 with ⟨w,hw,hne⟩
 exact hne (heq0 hw)
theorem analytic_factor_zeros {R ρ : ℝ} (hρ0 : 0 < ρ) (hρR : ρ < R)
  {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
  (hne : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,h w ≠ 0) :
  ∃ (k : ℕ) (a : Fin k → ℂ) (u : ℂ → ℂ),
   (∀ j,‖a j‖ < ρ) ∧
   DifferentiableOn ℂ u (Metric.ball 0 R) ∧
   (∀ w ∈ Metric.closedBall (0 : ℂ) ρ,u w ≠ 0) ∧
   (∀ w ∈ Metric.ball 0 R,h w = (∏ j : Fin k,(w - a j)) * u w) := by
 classical
 have hfin : {w ∈ Metric.closedBall (0 : ℂ) ρ | h w = 0}.Finite :=
  finite_zeros_closedBall hρ0 hρR hh hne
 suffices hgen : ∀ (n : ℕ) (h : ℂ → ℂ),
   DifferentiableOn ℂ h (Metric.ball 0 R) →
   (∀ w ∈ Metric.sphere (0 : ℂ) ρ,h w ≠ 0) →
   ∀ (hf : {w ∈ Metric.closedBall (0 : ℂ) ρ | h w = 0}.Finite),
   hf.toFinset.card = n →
   ∃ (k : ℕ) (a : Fin k → ℂ) (u : ℂ → ℂ),
    (∀ j,‖a j‖ < ρ) ∧
    DifferentiableOn ℂ u (Metric.ball 0 R) ∧
    (∀ w ∈ Metric.closedBall (0 : ℂ) ρ,u w ≠ 0) ∧
    (∀ w ∈ Metric.ball 0 R,h w = (∏ j : Fin k,(w - a j)) * u w) by
  exact hgen hfin.toFinset.card h hh hne hfin rfl
 intro n
 induction n with
 | zero =>
   intro h hh hne hf hcard
   refine ⟨0,Fin.elim0,h,fun j => Fin.elim0 j,hh,?_,fun w _ => by simp⟩
   intro w hw h0
   have hmem : w ∈ hf.toFinset := hf.mem_toFinset.2 ⟨hw,h0⟩
   rw [Finset.card_eq_zero.1 hcard] at hmem
   exact Finset.notMem_empty w hmem
 | succ n ih =>
   intro h hh hne hf hcard
   have hne_set : hf.toFinset.Nonempty := Finset.card_pos.1 (by omega)
   rcases hne_set with ⟨w₀,hw₀_mem⟩
   have hw₀_cb : w₀ ∈ Metric.closedBall (0 : ℂ) ρ := (hf.mem_toFinset.1 hw₀_mem).1
   have hw₀_zero : h w₀ = 0 := (hf.mem_toFinset.1 hw₀_mem).2
   have hw₀_lt_ρ : ‖w₀‖ < ρ := by
    have hle : ‖w₀‖ ≤ ρ := by simpa [Metric.mem_closedBall,dist_zero_right] using hw₀_cb
    refine lt_of_le_of_ne hle fun heq => hne w₀ ?_ hw₀_zero
    simpa [Metric.mem_sphere,dist_zero_right] using heq
   have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball,dist_zero_right];exact hw₀_lt_ρ.trans hρR
   have hnot0 : ∃ w ∈ Metric.ball (0 : ℂ) R,h w ≠ 0 := by
    refine ⟨(ρ : ℂ),?_,hne (ρ : ℂ) ?_⟩
    · simp [Metric.mem_ball,Complex.norm_real,abs_of_pos hρ0,hρR]
    · simp [Complex.norm_real,abs_of_pos hρ0]
   have hnot_all := exists_not_div_pow hh hw₀_ball hnot0
   let M := Nat.find hnot_all
   have hM_pos : 1 ≤ M := by
    by_contra h0
    have hM0 : Nat.find hnot_all = 0 := by dsimp [M] at h0;omega
    apply Nat.find_spec hnot_all
    rw [hM0];exact ⟨h,hh,fun w _ => by simp⟩
   have hm_div : ∃ g : ℂ → ℂ,DifferentiableOn ℂ g (Metric.ball 0 R) ∧
     ∀ w ∈ Metric.ball 0 R,h w = (w - w₀) ^ (M - 1) * g w := by
    by_contra hnd
    exact Nat.find_min hnot_all (by omega : M - 1 < M) hnd
   rcases hm_div with ⟨g,hg_diff,hhg⟩
   have hg_w₀_ne : g w₀ ≠ 0 := by
    intro hg0
    apply Nat.find_spec hnot_all
    refine ⟨dslope g w₀,(Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds hw₀_ball)).2 hg_diff,?_⟩
    intro w hw
    have hd : (w - w₀) * dslope g w₀ w = g w := by
     simpa [smul_eq_mul,hg0] using sub_smul_dslope g w₀ w
    rw [hhg w hw,← hd]
    have hM_eq : Nat.find hnot_all = (M - 1) + 1 := (Nat.sub_add_cancel hM_pos).symm
    conv_rhs => rw [hM_eq,pow_succ]
    ring
   have hg_sph_ne : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,g w ≠ 0 := by
    intro w hw hg0
    have hw_ball : w ∈ Metric.ball (0 : ℂ) R := by
     rw [Metric.mem_ball,dist_zero_right]
     have : ‖w‖ = ρ := by simpa [Metric.mem_sphere,dist_zero_right] using hw
     linarith
    exact hne w hw (by rw [hhg w hw_ball,hg0,mul_zero])
   have hg_fin : {w ∈ Metric.closedBall (0 : ℂ) ρ | g w = 0}.Finite :=
    finite_zeros_closedBall hρ0 hρR hg_diff hg_sph_ne
   have hg_zeros : hg_fin.toFinset = hf.toFinset.erase w₀ := by
    ext w
    simp only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq,Finset.mem_erase]
    constructor
    ·
     rintro ⟨hw_cb,hgw⟩
     have hw_ne : w ≠ w₀ := fun heq => hg_w₀_ne (heq ▸ hgw)
     have hw_ball : w ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball,dist_zero_right]
      have : ‖w‖ ≤ ρ := by simpa [Metric.mem_closedBall,dist_zero_right] using hw_cb
      exact this.trans_lt hρR
     exact ⟨hw_ne,hw_cb,by rw [hhg w hw_ball,hgw,mul_zero]⟩
    ·
     rintro ⟨hw_ne,hw_cb,hhw⟩
     refine ⟨hw_cb,?_⟩
     have hw_ball : w ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball,dist_zero_right]
      have : ‖w‖ ≤ ρ := by simpa [Metric.mem_closedBall,dist_zero_right] using hw_cb
      exact this.trans_lt hρR
     rw [hhg w hw_ball] at hhw
     exact (mul_eq_zero.1 hhw).resolve_left (pow_ne_zero _ (sub_ne_zero.2 hw_ne))
   have hg_card : hg_fin.toFinset.card = n := by
    rw [hg_zeros,Finset.card_erase_of_mem hw₀_mem,hcard];omega
   rcases ih g hg_diff hg_sph_ne hg_fin hg_card with ⟨k,a,u,ha_lt,hu_diff,hu_ne,hgu⟩
   let m := M - 1
   let e : Fin (m + k) ≃ Fin m ⊕ Fin k := finSumFinEquiv.symm
   let a' : Fin (m + k) → ℂ := fun j =>
    match e j with
    | Sum.inl _ => w₀
    | Sum.inr i => a i
   refine ⟨m + k,a',u,?_,hu_diff,hu_ne,?_⟩
   ·
    intro j
    dsimp [a']
    cases e j with
    | inl _ => exact hw₀_lt_ρ
    | inr i => exact ha_lt i
   ·
    intro w hw
    rw [hhg w hw,hgu w hw,← mul_assoc]
    congr 1
    rw [Fintype.prod_equiv e (fun j => w - a' j)
     (fun s => match s with | Sum.inl _ => w - w₀ | Sum.inr i => w - a i)
     (fun j => by dsimp [a'];cases e j <;> rfl)]
    rw [Fintype.prod_sum_type]
    simp [m]
end ZeroFactorization1D
section ArgumentPrincipleAndNewton
lemma circleIntegrable_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {c : ℂ} {R : ℝ}
  (hR : 0 ≤ R) (hf : ∀ i ∈ s,CircleIntegrable (f i) c R) :
  CircleIntegrable (fun w => ∑ i ∈ s,f i w) c R := by
 classical
 induction s using Finset.induction_on with
 | empty =>
   have h0 : (fun w : ℂ => ∑ i ∈ (∅ : Finset ι),f i w) = fun _ => 0 := by ext w;simp
   rw [h0]
   exact (continuousOn_const (c := (0 : ℂ))).circleIntegrable hR
 | insert a s ha ih =>
   have heq : (fun w => ∑ i ∈ insert a s,f i w) = fun w => f a w + ∑ i ∈ s,f i w := by
    ext w;exact Finset.sum_insert ha
   rw [heq]
   exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
lemma circleIntegral_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {c : ℂ} {R : ℝ}
  (hR : 0 ≤ R) (hf : ∀ i ∈ s,CircleIntegrable (f i) c R) :
  (∮ w in C(c,R),∑ i ∈ s,f i w) = ∑ i ∈ s,∮ w in C(c,R),f i w := by
 classical
 induction s using Finset.induction_on with
 | empty => simp [circleIntegral]
 | insert a s ha ih =>
   have heq : (fun w => ∑ i ∈ insert a s,f i w) = fun w => f a w + ∑ i ∈ s,f i w := by
    ext w;exact Finset.sum_insert ha
   rw [heq,Finset.sum_insert ha,
    circleIntegral.integral_add (hf a (Finset.mem_insert_self a s))
     (circleIntegrable_finsetSum s hR fun i hi => hf i (Finset.mem_insert_of_mem hi)),
    ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
theorem circleIntegral_logDeriv_mul_pow {R ρ : ℝ} (hρ0 : 0 < ρ) (hρR : ρ < R)
  {h : ℂ → ℂ} (_hh : DifferentiableOn ℂ h (Metric.ball 0 R))
  {k : ℕ} {a : Fin k → ℂ} {u : ℂ → ℂ}
  (ha : ∀ j,‖a j‖ < ρ)
  (hu_diff : DifferentiableOn ℂ u (Metric.ball 0 R))
  (hu_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ,u w ≠ 0)
  (hfac : ∀ w ∈ Metric.ball 0 R,h w = (∏ j : Fin k,(w - a j)) * u w)
  (m : ℕ) :
  (2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(0,ρ),w ^ m * (deriv h w / h w) =
   ∑ j : Fin k,a j ^ m := by
 have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero,Complex.I_ne_zero]
 have hlog_eq : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
   w ^ m * (deriv h w / h w) =
    (∑ j : Fin k,w ^ m * (w - a j)⁻¹) + w ^ m * (deriv u w / u w) := by
  intro w hw
  have hw_norm : ‖w‖ = ρ := by simpa [Metric.mem_sphere,dist_zero_right] using hw
  have hw_cb : w ∈ Metric.closedBall (0 : ℂ) ρ := Metric.sphere_subset_closedBall hw
  have hw_ball : w ∈ Metric.ball (0 : ℂ) R := by
   rw [Metric.mem_ball,dist_zero_right];linarith
  have huw : u w ≠ 0 := hu_ne w hw_cb
  have hwa_ne : ∀ j : Fin k,w - a j ≠ 0 := fun j h0 => by
   have heq : w = a j := sub_eq_zero.1 h0
   linarith [ha j,hw_norm,congrArg norm heq]
  have hprod_ne : (∏ j : Fin k,(w - a j)) ≠ 0 :=
   Finset.prod_ne_zero_iff.2 fun j _ => hwa_ne j
  have hhd_u : HasDerivAt u (deriv u w) w :=
   (hu_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw_ball)).hasDerivAt
  have hhd_prod : HasDerivAt (fun z => ∏ j : Fin k,(z - a j))
    (∑ j : Fin k,∏ i ∈ Finset.univ.erase j,(w - a i)) w := by
   have h1 := HasDerivAt.finsetProd (u := Finset.univ)
    (f := fun j z => z - a j) (f' := fun _ => (1 : ℂ)) (x := w)
    (fun j _ => (hasDerivAt_id w).sub_const (a j))
   have hfun : (∏ i : Fin k,fun z : ℂ => z - a i) = fun z : ℂ => ∏ j : Fin k,(z - a j) := by
    ext z;simp [Finset.prod_apply]
   rw [hfun] at h1
   simpa using h1
  have hhd_mul : HasDerivAt (fun z => (∏ j : Fin k,(z - a j)) * u z)
    ((∑ j : Fin k,∏ i ∈ Finset.univ.erase j,(w - a i)) * u w +
     (∏ j : Fin k,(w - a j)) * deriv u w) w := hhd_prod.mul hhd_u
  have hev : h =ᶠ[nhds w] fun z => (∏ j : Fin k,(z - a j)) * u z := by
   filter_upwards [Metric.isOpen_ball.mem_nhds hw_ball] with z hz
   exact hfac z hz
  have hderiv_h : deriv h w =
    (∑ j : Fin k,∏ i ∈ Finset.univ.erase j,(w - a i)) * u w +
     (∏ j : Fin k,(w - a j)) * deriv u w := by
   rw [hev.deriv_eq,hhd_mul.deriv]
  have hhw : h w = (∏ j : Fin k,(w - a j)) * u w := hfac w hw_ball
  rw [hderiv_h,hhw,← Finset.mul_sum,← mul_add]
  congr 1
  rw [add_div,mul_div_mul_right _ _ huw,mul_div_mul_left _ _ hprod_ne]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsplit : (∏ i : Fin k,(w - a i)) = (w - a j) * ∏ i ∈ Finset.univ.erase j,(w - a i) :=
   (Finset.mul_prod_erase Finset.univ (fun i => w - a i) (Finset.mem_univ j)).symm
  have herase_ne : (∏ i ∈ Finset.univ.erase j,(w - a i)) ≠ 0 :=
   Finset.prod_ne_zero_iff.2 fun i _ => hwa_ne i
  rw [hsplit]
  field_simp [hwa_ne j,herase_ne]
 have hint_congr : ∮ w in C(0,ρ),w ^ m * (deriv h w / h w) =
   ∮ w in C(0,ρ),((∑ j : Fin k,w ^ m * (w - a j)⁻¹) + w ^ m * (deriv u w / u w)) :=
  circleIntegral.integral_congr hρ0.le hlog_eq
 rw [hint_congr]
 have hu_cont_cb : ContinuousOn u (Metric.closedBall 0 ρ) :=
  hu_diff.continuousOn.mono (Metric.closedBall_subset_ball hρR)
 have hdu_diff_cb : DifferentiableOn ℂ (deriv u) (Metric.ball 0 R) :=
  (hu_diff.analyticOnNhd Metric.isOpen_ball).deriv.differentiableOn
 have hu_term_diff : DifferentiableOn ℂ (fun w => w ^ m * (deriv u w / u w)) (Metric.closedBall 0 ρ) := by
  intro w hw
  have hw_ball : w ∈ Metric.ball 0 R := Metric.closedBall_subset_ball hρR hw
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => z ^ m) w := differentiableAt_id.pow m
  have hd2 : DifferentiableAt ℂ (deriv u) w :=
   hdu_diff_cb.differentiableAt (Metric.isOpen_ball.mem_nhds hw_ball)
  have hd3 : DifferentiableAt ℂ u w :=
   hu_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw_ball)
  exact (hd1.mul (hd2.div hd3 (hu_ne w hw))).differentiableWithinAt
 have hu_int0 : ∮ w in C(0,ρ),w ^ m * (deriv u w / u w) = 0 :=
  Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ0.le Set.countable_empty
   hu_term_diff.continuousOn
   (fun w hw => by
    have hw_ball : w ∈ Metric.ball 0 R := Metric.closedBall_subset_ball hρR (Metric.ball_subset_closedBall hw.1)
    exact ((differentiableAt_id.pow m).mul
     ((hdu_diff_cb.differentiableAt (Metric.isOpen_ball.mem_nhds hw_ball)).div
      (hu_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw_ball))
      (hu_ne w (Metric.ball_subset_closedBall hw.1)))))
 have hterm_int : ∀ j : Fin k,
   CircleIntegrable (fun w : ℂ => w ^ m * (w - a j)⁻¹) 0 ρ := by
  intro j
  refine ContinuousOn.circleIntegrable hρ0.le ?_
  refine (continuousOn_pow m).mul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_)
  intro w hw
  have hw_norm : ‖w‖ = ρ := by simpa [Metric.mem_sphere,dist_zero_right] using hw
  intro h0;linarith [ha j,hw_norm,congrArg norm (sub_eq_zero.1 h0)]
 have hsum_int : CircleIntegrable (fun w : ℂ => ∑ j : Fin k,w ^ m * (w - a j)⁻¹) 0 ρ :=
  circleIntegrable_finsetSum Finset.univ hρ0.le fun j _ => hterm_int j
 have hu_int : CircleIntegrable (fun w : ℂ => w ^ m * (deriv u w / u w)) 0 ρ :=
  (hu_term_diff.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable hρ0.le
 rw [circleIntegral.integral_add hsum_int hu_int,hu_int0,add_zero,
  circleIntegral_finsetSum Finset.univ hρ0.le (fun j _ => hterm_int j),Finset.mul_sum]
 refine Finset.sum_congr rfl fun j _ => ?_
 have haj_ball : a j ∈ Metric.ball (0 : ℂ) ρ := by
  simpa [Metric.mem_ball,dist_zero_right] using ha j
 have hcauchy := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
  (c := 0) (R := ρ) (s := ∅) Set.countable_empty haj_ball
  (f := fun w : ℂ => w ^ m) (continuousOn_pow m)
  (fun w _ => differentiableAt_id.pow m)
 have hcomm : (∮ w in C(0,ρ),w ^ m * (w - a j)⁻¹) = ∮ w in C(0,ρ),(w - a j)⁻¹ • w ^ m := by
  refine circleIntegral.integral_congr hρ0.le fun w _ => by simp [smul_eq_mul,mul_comm]
 rw [hcomm,hcauchy,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ h2pi_ne,one_mul]
noncomputable def newtonCoeff (s : ℕ → ℂ) : ℕ → ℂ
 | 0 => 1
 | k + 1 => -(((k + 1 : ℕ) : ℂ)⁻¹) * ∑ m ∈ Finset.range (k + 1),newtonCoeff s (k - m) * s (m + 1)
theorem newton_poly_eq_prod {d : ℕ} (α : Fin d → ℂ) {s : ℕ → ℂ}
  (hs : ∀ m : ℕ,1 ≤ m → s m = ∑ j : Fin d,α j ^ m) :
  (∑ k ∈ Finset.range (d + 1),Polynomial.C (newtonCoeff s k) * Polynomial.X ^ (d - k)) =
   ∏ j : Fin d,(Polynomial.X - Polynomial.C (α j)) := by
 let P : PowerSeries ℂ := ∏ j : Fin d,(1 - PowerSeries.C (α j) * PowerSeries.X)
 let S : PowerSeries ℂ := PowerSeries.mk fun r => s (r + 1)
 have hPS : PowerSeries.derivative ℂ P + P * S = 0 := by
  have hgen : ∀ (n : ℕ) (β : Fin n → ℂ),
    PowerSeries.derivative ℂ (∏ j : Fin n,(1 - PowerSeries.C (β j) * PowerSeries.X)) +
     (∏ j : Fin n,(1 - PowerSeries.C (β j) * PowerSeries.X)) *
      PowerSeries.mk (fun r => ∑ j : Fin n,β j ^ (r + 1)) = 0 := by
   intro n
   induction n with
   | zero =>
     intro β
     ext r;simp
   | succ n ih =>
     intro β
     rw [Fin.prod_univ_succ]
     let F₁ : PowerSeries ℂ := 1 - PowerSeries.C (β 0) * PowerSeries.X
     let F₂ : PowerSeries ℂ := ∏ j : Fin n,(1 - PowerSeries.C (β j.succ) * PowerSeries.X)
     let G₁ : PowerSeries ℂ := PowerSeries.mk fun r => β 0 ^ (r + 1)
     let G₂ : PowerSeries ℂ := PowerSeries.mk fun r => ∑ j : Fin n,β j.succ ^ (r + 1)
     have hS_split : PowerSeries.mk (fun r => ∑ j : Fin (n + 1),β j ^ (r + 1)) = G₁ + G₂ := by
      ext r;simp [G₁,G₂,Fin.sum_univ_succ]
     have hF₁G₁ : F₁ * G₁ = PowerSeries.C (β 0) := by
      ext r
      rw [show F₁ * G₁ = G₁ - PowerSeries.C (β 0) * (PowerSeries.X * G₁) by dsimp [F₁];ring]
      rw [map_sub,PowerSeries.coeff_C_mul]
      cases r with
      | zero => simp [G₁]
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_succ_C]
        simp [G₁,pow_succ']
     have hdF₁ : PowerSeries.derivative ℂ F₁ = -PowerSeries.C (β 0) := by
      dsimp [F₁];simp [PowerSeries.derivative_C,PowerSeries.derivative_X]
     rw [hS_split,Derivation.leibniz (PowerSeries.derivative ℂ),smul_eq_mul,smul_eq_mul,hdF₁]
     have hih := ih (fun j => β j.succ)
     calc F₁ * PowerSeries.derivative ℂ F₂ + F₂ * (-PowerSeries.C (β 0)) +
           F₁ * F₂ * (G₁ + G₂)
         = F₁ * (PowerSeries.derivative ℂ F₂ + F₂ * G₂) + (F₁ * G₁ - PowerSeries.C (β 0)) * F₂ := by ring
       _ = F₁ * 0 + (PowerSeries.C (β 0) - PowerSeries.C (β 0)) * F₂ := by rw [hih,hF₁G₁]
       _ = 0 := by ring
  have hS_eq : S = PowerSeries.mk fun r => ∑ j : Fin d,α j ^ (r + 1) := by
   ext r;simp [S,hs (r + 1) (Nat.succ_le_succ (Nat.zero_le r))]
  rw [hS_eq]
  exact hgen d α
 have hP_coeff : ∀ k : ℕ,PowerSeries.coeff k P = newtonCoeff s k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    cases k with
    | zero =>
      simp only [newtonCoeff,PowerSeries.coeff_zero_eq_constantCoeff,P,map_prod,
       map_sub,map_one,map_mul,PowerSeries.constantCoeff_X,mul_zero,sub_zero,
       Finset.prod_const_one]
    | succ m =>
      have hc := congrArg (PowerSeries.coeff m) hPS
      rw [map_zero,map_add,PowerSeries.coeff_derivative,PowerSeries.coeff_mul] at hc
      have hanti : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m,PowerSeries.coeff ab.1 P * PowerSeries.coeff ab.2 S =
        ∑ r ∈ Finset.range (m + 1),newtonCoeff s (m - r) * s (r + 1) := by
       rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a P * PowerSeries.coeff b S)]
       rw [← Finset.sum_range_reflect (fun r => PowerSeries.coeff r P * PowerSeries.coeff (m - r) S) (m + 1)]
       refine Finset.sum_congr rfl fun r hr => ?_
       have hrm : r ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
       have hsub1 : m + 1 - 1 - r = m - r := by omega
       have hsub2 : m - (m - r) = r := by omega
       rw [hsub1,hsub2,ihk (m - r) (by omega)]
       simp [S]
      rw [hanti] at hc
      have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
      rw [newtonCoeff]
      apply mul_left_cancel₀ hm_ne
      calc ((m + 1 : ℕ) : ℂ) * PowerSeries.coeff (m + 1) P
          = -(∑ r ∈ Finset.range (m + 1),newtonCoeff s (m - r) * s (r + 1)) := by
            push_cast;linear_combination hc
        _ = ((m + 1 : ℕ) : ℂ) * (-((m + 1 : ℕ) : ℂ)⁻¹ *
              ∑ r ∈ Finset.range (m + 1),newtonCoeff s (m - r) * s (r + 1)) := by
            field_simp [hm_ne]
 have hrev : ∀ (n : ℕ) (β : Fin n → ℂ) (j : ℕ),j ≤ n →
   (∏ i : Fin n,(Polynomial.X - Polynomial.C (β i))).coeff (n - j) =
    PowerSeries.coeff j (∏ i : Fin n,(1 - PowerSeries.C (β i) * PowerSeries.X)) := by
  intro n
  induction n with
  | zero =>
    intro β j hj
    have hj0 : j = 0 := by omega
    subst hj0;simp
  | succ n ih =>
    intro β j hj
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
    let Q : Polynomial ℂ := ∏ i : Fin n,(Polynomial.X - Polynomial.C (β i.succ))
    let R : PowerSeries ℂ := ∏ i : Fin n,(1 - PowerSeries.C (β i.succ) * PowerSeries.X)
    have hQdeg : Q.natDegree ≤ n := by
     calc Q.natDegree ≤ ∑ i : Fin n,(Polynomial.X - Polynomial.C (β i.succ)).natDegree :=
           Polynomial.natDegree_prod_le _ _
       _ = ∑ _i : Fin n,1 := Finset.sum_congr rfl fun _ _ => Polynomial.natDegree_X_sub_C _
       _ = n := by simp
    rw [sub_mul,Polynomial.coeff_sub,Polynomial.coeff_C_mul]
    rw [sub_mul,one_mul,map_sub,mul_assoc,PowerSeries.coeff_C_mul]
    cases j with
    | zero =>
      simp only [Nat.sub_zero,Polynomial.coeff_X_mul,PowerSeries.coeff_zero_X_mul,mul_zero,sub_zero]
      have hQ0 : Q.coeff (n + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      change Q.coeff n - β 0 * Q.coeff (n + 1) = _
      rw [hQ0,mul_zero,sub_zero]
      simpa using ih (fun i => β i.succ) 0 (Nat.zero_le n)
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul]
      by_cases hkn : k = n
      ·
       rw [hkn]
       simp only [Nat.sub_self,Polynomial.coeff_X_mul_zero,zero_sub]
       have hRtop : PowerSeries.coeff (n + 1) R = 0 := by
        have hRdeg : ∀ (m : ℕ) (γ : Fin m → ℂ) (r : ℕ),m < r →
          PowerSeries.coeff r (∏ i : Fin m,(1 - PowerSeries.C (γ i) * PowerSeries.X)) = 0 := by
         intro m
         induction m with
         | zero => intro γ r hr;simp [PowerSeries.coeff_one,Nat.ne_of_gt hr]
         | succ m ihm =>
           intro γ r hr
           rw [Fin.prod_univ_succ,sub_mul,one_mul,map_sub,mul_assoc,
            PowerSeries.coeff_C_mul]
           cases r with
           | zero => omega
           | succ s =>
             rw [PowerSeries.coeff_succ_X_mul,ihm _ (s + 1) (by omega),
              ihm _ s (by omega),mul_zero,sub_zero]
        exact hRdeg n (fun i => β i.succ) (n + 1) (Nat.lt_succ_self n)
       rw [hRtop,zero_sub]
       congr 1
       have hih := ih (fun i => β i.succ) n le_rfl
       rw [Nat.sub_self] at hih
       exact congrArg (β 0 * ·) hih
      ·
       have hk_lt : k < n := by omega
       have hsucc : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
       have h2 : n + 1 - (k + 1) = n - k := by omega
       rw [hsucc,Polynomial.coeff_X_mul,← hsucc,h2,
        ih (fun i => β i.succ) (k + 1) (by omega),ih (fun i => β i.succ) k (by omega)]
 ext i
 rw [Polynomial.finsetSum_coeff]
 by_cases hi : i ≤ d
 ·
  rw [Finset.sum_eq_single (d - i)]
  ·
   rw [Polynomial.coeff_C_mul_X_pow,if_pos (by omega),← hP_coeff (d - i),
    ← hrev d α (d - i) (Nat.sub_le d i),Nat.sub_sub_self hi]
  ·
   intro k hk hne
   have hkd : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
   rw [Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
  · intro h;exact absurd (Finset.mem_range.2 (by omega)) h
 ·
  have hsum0 : ∑ k ∈ Finset.range (d + 1),
    (Polynomial.C (newtonCoeff s k) * Polynomial.X ^ (d - k)).coeff i = 0 := by
   refine Finset.sum_eq_zero fun k hk => ?_
   have hkd : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
   rw [Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
  rw [hsum0]
  symm
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  calc (∏ j : Fin d,(Polynomial.X - Polynomial.C (α j))).natDegree
      ≤ ∑ j : Fin d,(Polynomial.X - Polynomial.C (α j)).natDegree := Polynomial.natDegree_prod_le _ _
    _ = ∑ _j : Fin d,1 := Finset.sum_congr rfl fun _ _ => Polynomial.natDegree_X_sub_C _
    _ = d := by simp
    _ < i := by omega
noncomputable def newtonSeries {q : ℕ} (S : ℕ → MvPowerSeries (Fin q) ℂ) :
  ℕ → MvPowerSeries (Fin q) ℂ
 | 0 => 1
 | k + 1 =>
   MvPowerSeries.C (-(((k + 1 : ℕ) : ℂ)⁻¹)) *
    ∑ m ∈ Finset.range (k + 1),newtonSeries S (k - m) * S (m + 1)
lemma polyAnalytic_newtonCoeff {q : ℕ} {s : ℕ → (Fin q → ℂ) → ℂ}
  {S : ℕ → MvPowerSeries (Fin q) ℂ} (hS : ∀ m,PAn (s m) (S m)) :
  ∀ k : ℕ,PAn (fun z' => newtonCoeff (fun m => s m z') k) (newtonSeries S k)
 | 0 => by simpa [newtonCoeff,newtonSeries] using PAn.const (p := q) 1
 | k + 1 => by
   have hsum : PAn
     (fun z' => ∑ m ∈ Finset.range (k + 1),newtonCoeff (fun n => s n z') (k - m) * s (m + 1) z')
     (∑ m ∈ Finset.range (k + 1),newtonSeries S (k - m) * S (m + 1)) :=
    PAn.finset_sum (Finset.range (k + 1)) fun m _ =>
     (polyAnalytic_newtonCoeff hS (k - m)).mul (hS (m + 1))
   simpa [newtonCoeff,newtonSeries] using hsum.smul (-(((k + 1 : ℕ) : ℂ)⁻¹))
end ArgumentPrincipleAndNewton
section WeierstrassPrepAndDiv
lemma nat_valued_continuous_const {q : ℕ} {δ : ℝ} (_hδ : 0 < δ)
  {g : (Fin q → ℂ) → ℂ} (hcont : ContinuousOn g {z' | ∀ i,‖z' i‖ ≤ δ})
  (hnat : ∀ z',(∀ i,‖z' i‖ ≤ δ) → ∃ k : ℕ,g z' = (k : ℂ))
  {z' : Fin q → ℂ} (hz' : ∀ i,‖z' i‖ ≤ δ) :
  g z' = g 0 := by
 let γ : ℝ → (Fin q → ℂ) := fun t i => (t : ℂ) * z' i
 have hγ_mem : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) {w' | ∀ i,‖w' i‖ ≤ δ} := by
  intro t ht i
  dsimp [γ]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
  calc t * ‖z' i‖ ≤ 1 * δ := mul_le_mul ht.2 (hz' i) (norm_nonneg _) zero_le_one
    _ = δ := one_mul δ
 have hγ_cont : Continuous γ :=
  continuous_pi fun i => Complex.continuous_ofReal.mul continuous_const
 let φ : ℝ → ℝ := fun t => (g (γ t)).re
 have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
  Complex.continuous_re.comp_continuousOn (hcont.comp hγ_cont.continuousOn hγ_mem)
 have hφ_nat : ∀ t ∈ Set.Icc (0 : ℝ) 1,∃ k : ℕ,φ t = (k : ℝ) := fun t ht => by
  rcases hnat (γ t) (hγ_mem ht) with ⟨k,hk⟩
  exact ⟨k,by simp [φ,hk]⟩
 rcases hnat z' hz' with ⟨k₁,hk₁⟩
 rcases hnat 0 (fun _ => by simp [_hδ.le]) with ⟨k₀,hk₀⟩
 have hγ0 : γ 0 = 0 := by ext i;simp [γ]
 have hγ1 : γ 1 = z' := by ext i;simp [γ]
 have hφ0 : φ 0 = (k₀ : ℝ) := by simp [φ,hγ0,hk₀]
 have hφ1 : φ 1 = (k₁ : ℝ) := by simp [φ,hγ1,hk₁]
 have hk_eq : k₁ = k₀ := by
  by_contra hne
  have hno_half : ∀ n : ℕ,∀ t ∈ Set.Icc (0 : ℝ) 1,φ t ≠ (n : ℝ) + 1 / 2 := by
   intro n t ht heq
   rcases hφ_nat t ht with ⟨k,hk⟩
   rw [hk] at heq
   have h2 : (2 * k : ℝ) = (2 * n + 1 : ℝ) := by linarith
   have h2nat : 2 * k = 2 * n + 1 := by exact_mod_cast h2
   omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  ·
   have hmem : ((k₁ : ℝ) + 1 / 2) ∈ Set.Icc (φ 1) (φ 0) := by
    rw [hφ0,hφ1];constructor <;> linarith [show (k₁ : ℝ) + 1 ≤ (k₀ : ℝ) by exact_mod_cast hlt]
   rcases intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hφ_cont hmem with ⟨t,ht,hft⟩
   exact hno_half k₁ t ht hft
  ·
   have hmem : ((k₀ : ℝ) + 1 / 2) ∈ Set.Icc (φ 0) (φ 1) := by
    rw [hφ0,hφ1];constructor <;> linarith [show (k₀ : ℝ) + 1 ≤ (k₁ : ℝ) by exact_mod_cast hgt]
   rcases intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hφ_cont hmem with ⟨t,ht,hft⟩
   exact hno_half k₀ t ht hft
 rw [hk₁,hk₀,hk_eq]
noncomputable def weierstrassFormal {q d : ℕ} (A : Fin d → MvPowerSeries (Fin q) ℂ) :
  MvPowerSeries (Fin (q + 1)) ℂ :=
 (MvPowerSeries.X (Fin.last q)) ^ d +
  ∑ i : Fin d,eIn (A i) * (MvPowerSeries.X (Fin.last q)) ^ i.1
def wEv {q d : ℕ} (a : Fin d → (Fin q → ℂ) → ℂ) (z' : Fin q → ℂ) (w : ℂ) : ℂ :=
 w ^ d + ∑ i : Fin d,a i z' * w ^ i.1
lemma polyAnalytic_weierstrass {q d : ℕ} {a : Fin d → (Fin q → ℂ) → ℂ}
  {A : Fin d → MvPowerSeries (Fin q) ℂ} (ha : ∀ i : Fin d,PAn (a i) (A i)) :
  PAn (fun z : Fin (q + 1) → ℂ => wEv a (fun i => z i.castSucc) (z (Fin.last q)))
   (weierstrassFormal A) := by
 have hX : PAn (fun z : Fin (q + 1) → ℂ => z (Fin.last q)) (MvPowerSeries.X (Fin.last q)) :=
  ⟨1,1,HL1.var zero_lt_one (Fin.last q)⟩
 have hXpow : ∀ n : ℕ,PAn (fun z : Fin (q + 1) → ℂ => z (Fin.last q) ^ n)
   ((MvPowerSeries.X (Fin.last q)) ^ n) := fun n =>
  ⟨1,1 ^ n,(HL1.var zero_lt_one (Fin.last q)).pow n⟩
 have hsum : PAn
   (fun z : Fin (q + 1) → ℂ => ∑ i : Fin d,a i (fun j => z j.castSucc) * z (Fin.last q) ^ i.1)
   (∑ i : Fin d,eIn (A i) * (MvPowerSeries.X (Fin.last q)) ^ i.1) := by
  refine PAn.finset_sum Finset.univ fun i _ => ?_
  rcases ha i with ⟨r,M,hL1⟩
  exact (hL1.eIn.polyAnalytic).mul (hXpow i.1)
 exact (hXpow d).add hsum
theorem wPrep {q d : ℕ} (_hd : 1 ≤ d) {r M : ℝ}
  {f₀ : (Fin (q + 1) → ℂ) → ℂ} {F₀ : MvPowerSeries (Fin (q + 1)) ℂ}
  (hf₀ : HL1 r M f₀ F₀)
  (hvan : ∀ j < d,MvPowerSeries.coeff (sFs 0 j) F₀ = 0)
  (hne_d : MvPowerSeries.coeff (sFs 0 d) F₀ ≠ 0) :
  ∃ (ρ δ : ℝ) (a : Fin d → (Fin q → ℂ) → ℂ) (A : Fin d → MvPowerSeries (Fin q) ℂ),
   0 < ρ ∧ ρ < r / 2 ∧ 0 < δ ∧ δ ≤ r / 2 ∧
   (∀ i : Fin d,PAn (a i) (A i)) ∧
   (∀ i : Fin d,a i 0 = 0) ∧
   (∀ z' : Fin q → ℂ,(∀ i,‖z' i‖ ≤ δ) →
    ∀ w ∈ Metric.ball (0 : ℂ) ρ,f₀ (Fin.snoc z' w) = 0 ↔ wEv a z' w = 0) ∧
   (∀ z' : Fin q → ℂ,(∀ i,‖z' i‖ ≤ δ) →
    ∀ w ∈ Metric.sphere (0 : ℂ) ρ,wEv a z' w ≠ 0) := by
 let c : ℕ → ℂ := fun n => sCf F₀ n 0
 have hc_eq : ∀ n : ℕ,c n = MvPowerSeries.coeff (sFs 0 n) F₀ := fun n => by
  dsimp [c]
  have h1 := (hf₀.slice_hasL1 n).eval_zero
  simpa [coeff_sliceSeries] using h1
 have hc_sum : Summable (fun n : ℕ => ‖c n‖ * r ^ n) :=
  (hf₀.slice_norm_sum_le (fun _ => by simpa using hf₀.1.le)).1
 have hc_le : (∑' n : ℕ,‖c n‖ * r ^ n) ≤ M :=
  (hf₀.slice_norm_sum_le (fun _ => by simpa using hf₀.1.le)).2
 have hcd_ne : c d ≠ 0 := by rwa [hc_eq d]
 have hcd_pos : 0 < ‖c d‖ := norm_pos_iff.2 hcd_ne
 let u₀ : ℂ → ℂ := fun w => ∑' n : ℕ,c (n + d) * w ^ n
 have hu₀_fin_le : ∀ s : Finset ℕ,∑ n ∈ s,‖c (n + d)‖ * r ^ n ≤ M / r ^ d := by
  intro s
  have h1 : (∑ n ∈ s,‖c (n + d)‖ * r ^ (n + d)) ≤ M := by
   have hinj : Function.Injective (fun n : ℕ => n + d) := fun a b h => by dsimp only at h;omega
   rw [← Finset.sum_image (f := fun k => ‖c k‖ * r ^ k) (g := fun n => n + d) (fun a _ b _ hab => hinj hab)]
   exact (hc_sum.sum_le_tsum _ fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hf₀.1.le _)).trans hc_le
  have hmul : (∑ n ∈ s,‖c (n + d)‖ * r ^ n) * r ^ d = ∑ n ∈ s,‖c (n + d)‖ * r ^ (n + d) := by
   rw [Finset.sum_mul]
   refine Finset.sum_congr rfl fun n _ => by rw [pow_add];ring
  exact (le_div_iff₀ (pow_pos hf₀.1 d)).2 (hmul.le.trans h1)
 have hu₀_sum_r : Summable (fun n : ℕ => ‖c (n + d)‖ * r ^ n) :=
  summable_of_sum_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hf₀.1.le _)) hu₀_fin_le
 have hu₀_tsum_le : (∑' n : ℕ,‖c (n + d)‖ * r ^ n) ≤ M / r ^ d :=
  hu₀_sum_r.tsum_le_of_sum_le hu₀_fin_le
 have hu₀_hs : ∀ w : ℂ,‖w‖ ≤ r → HasSum (fun n : ℕ => c (n + d) * w ^ n) (u₀ w) := by
  intro w hw
  have hsn : Summable (fun n : ℕ => ‖c (n + d) * w ^ n‖) := by
   refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hu₀_sum_r
   rw [norm_mul,norm_pow]
   exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw n) (norm_nonneg _)
  exact (Summable.of_norm hsn).hasSum
 have hf₀_0_fac : ∀ w : ℂ,‖w‖ ≤ r → f₀ (Fin.snoc 0 w) = w ^ d * u₀ w := by
  intro w hw
  have h1 := hf₀.slice_hasSum (z' := (0 : Fin q → ℂ)) (fun _ => by simp [hf₀.1.le]) hw
  have h2 : HasSum (fun n : ℕ => c (n + d) * w ^ (n + d)) (f₀ (Fin.snoc 0 w)) := by
   rw [← hasSum_nat_add_iff' d] at h1
   have hfin0 : ∑ n ∈ Finset.range d,c n * w ^ n = 0 :=
    Finset.sum_eq_zero fun n hn => by rw [hc_eq n,hvan n (Finset.mem_range.1 hn),zero_mul]
   simpa [c,hfin0] using h1
  have h3 : HasSum (fun n : ℕ => c (n + d) * w ^ (n + d)) (w ^ d * u₀ w) := by
   have hm := (hu₀_hs w hw).mul_left (w ^ d)
   exact hm.congr_fun fun n => by rw [pow_add];ring
  exact h2.unique h3
 have hu₀_diff : DifferentiableOn ℂ u₀ (Metric.ball 0 r) := fun w hw =>
  (power_series_1d_hasDerivAt hf₀.1 hu₀_sum_r hu₀_hs
   (by simpa [Metric.mem_ball,dist_zero_right] using hw)).differentiableAt.differentiableWithinAt
 let B₀ := M / r ^ d + 1
 have hB₀_pos : 0 < B₀ := add_pos_of_nonneg_of_pos (div_nonneg hf₀.2.1 (pow_nonneg hf₀.1.le _)) zero_lt_one
 let ρ : ℝ := min (r / 4) (r * ‖c d‖ / (2 * B₀))
 have hρ_pos : 0 < ρ := lt_min (by linarith [hf₀.1]) (div_pos (mul_pos hf₀.1 hcd_pos) (by linarith))
 have hρ_lt : ρ < r / 2 := (min_le_left _ _).trans_lt (by linarith [hf₀.1])
 have hρ_le_r : ρ ≤ r := hρ_lt.le.trans (by linarith [hf₀.1])
 have hu₀_lb : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ,‖c d‖ / 2 ≤ ‖u₀ w‖ := by
  intro w hw
  have hwn : ‖w‖ ≤ ρ := by simpa [Metric.mem_closedBall,dist_zero_right] using hw
  have hhs := hu₀_hs w (hwn.trans hρ_le_r)
  have hshift : HasSum (fun n : ℕ => c (n + 1 + d) * w ^ (n + 1)) (u₀ w - c d) := by
   rw [← hasSum_nat_add_iff' 1] at hhs
   simpa [add_assoc,add_comm] using hhs
  have htail_le : ‖u₀ w - c d‖ ≤ ‖c d‖ / 2 := by
   have hterm : ∀ n : ℕ,‖c (n + 1 + d) * w ^ (n + 1)‖ ≤
     (ρ / r) * (‖c (n + 1 + d)‖ * r ^ (n + 1)) := fun n => by
    rw [norm_mul,norm_pow]
    have hθ1 : ρ / r ≤ 1 := (div_le_one hf₀.1).2 hρ_le_r
    have hθ0 : 0 ≤ ρ / r := div_nonneg hρ_pos.le hf₀.1.le
    have hpow : ‖w‖ ^ (n + 1) ≤ (ρ / r) * r ^ (n + 1) := by
     calc ‖w‖ ^ (n + 1) ≤ ρ ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) hwn _
       _ = (ρ / r) ^ (n + 1) * r ^ (n + 1) := by rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hf₀.1.ne')]
       _ ≤ (ρ / r) ^ 1 * r ^ (n + 1) :=
           mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ0 hθ1 (by omega)) (pow_nonneg hf₀.1.le _)
       _ = (ρ / r) * r ^ (n + 1) := by rw [pow_one]
    calc ‖c (n + 1 + d)‖ * ‖w‖ ^ (n + 1)
        ≤ ‖c (n + 1 + d)‖ * ((ρ / r) * r ^ (n + 1)) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = (ρ / r) * (‖c (n + 1 + d)‖ * r ^ (n + 1)) := by ring
   have hcomp_fin : ∀ s : Finset ℕ,∑ n ∈ s,‖c (n + 1 + d)‖ * r ^ (n + 1) ≤ M / r ^ d := by
    intro s
    have hinj : Function.Injective (fun n : ℕ => n + 1) := fun a b h => by dsimp only at h;omega
    rw [← Finset.sum_image (f := fun k => ‖c (k + d)‖ * r ^ k) (g := fun n => n + 1) (fun a _ b _ hab => hinj hab)]
    exact (hu₀_sum_r.sum_le_tsum _ fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hf₀.1.le _)).trans hu₀_tsum_le
   have hcomp : Summable (fun n : ℕ => ‖c (n + 1 + d)‖ * r ^ (n + 1)) :=
    summable_of_sum_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hf₀.1.le _)) hcomp_fin
   have hsn : Summable (fun n : ℕ => ‖c (n + 1 + d) * w ^ (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hcomp.mul_left (ρ / r))
   have hcomp_le : (∑' n : ℕ,‖c (n + 1 + d)‖ * r ^ (n + 1)) ≤ M / r ^ d :=
    hcomp.tsum_le_of_sum_le hcomp_fin
   have hρ_bd : ρ ≤ r * ‖c d‖ / (2 * B₀) := min_le_right _ _
   calc ‖u₀ w - c d‖
       ≤ ∑' n : ℕ,‖c (n + 1 + d) * w ^ (n + 1)‖ := by rw [← hshift.tsum_eq];exact norm_tsum_le_tsum_norm hsn
     _ ≤ ∑' n : ℕ,(ρ / r) * (‖c (n + 1 + d)‖ * r ^ (n + 1)) := hsn.tsum_le_tsum hterm (hcomp.mul_left _)
     _ = (ρ / r) * ∑' n : ℕ,‖c (n + 1 + d)‖ * r ^ (n + 1) := tsum_mul_left
     _ ≤ (r * ‖c d‖ / (2 * B₀) / r) * B₀ := by
         have h1 : ρ / r ≤ r * ‖c d‖ / (2 * B₀) / r := div_le_div_of_nonneg_right hρ_bd hf₀.1.le
         have h2 : (∑' n : ℕ,‖c (n + 1 + d)‖ * r ^ (n + 1)) ≤ B₀ := hcomp_le.trans (by dsimp [B₀];linarith)
         exact mul_le_mul h1 h2 (tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hf₀.1.le _))
           (div_nonneg (div_nonneg (mul_nonneg hf₀.1.le hcd_pos.le) (by linarith)) hf₀.1.le)
     _ = ‖c d‖ / 2 := by field_simp [hf₀.1.ne',hB₀_pos.ne']
  have htri : ‖c d‖ ≤ ‖u₀ w‖ + ‖u₀ w - c d‖ := by
   have := norm_sub_le (u₀ w) (u₀ w - c d)
   simpa [sub_sub_cancel] using this
  linarith
 have hu₀_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ,u₀ w ≠ 0 := fun w hw h0 => by
  have := hu₀_lb w hw;rw [h0,norm_zero] at this;linarith
 let c₀ : ℝ := ρ ^ d * (‖c d‖ / 2)
 have hc₀_pos : 0 < c₀ := mul_pos (pow_pos hρ_pos d) (by positivity)
 have hf₀_sph_lb : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,c₀ ≤ ‖f₀ (Fin.snoc 0 w)‖ := by
  intro w hw
  have hwn : ‖w‖ = ρ := by simpa [Metric.mem_sphere,dist_zero_right] using hw
  rw [hf₀_0_fac w (hwn.le.trans hρ_le_r),norm_mul,norm_pow,hwn]
  exact mul_le_mul_of_nonneg_left (hu₀_lb w (Metric.sphere_subset_closedBall hw)) (pow_nonneg hρ_pos.le d)
 let r₁ : ℝ := (r + r / 2) / 2
 have hr₁_gt : r / 2 < r₁ := by dsimp [r₁];linarith [hf₀.1]
 have hr₁_lt : r₁ < r := by dsimp [r₁];linarith [hf₀.1]
 have hρ_le_r₁ : ρ ≤ r₁ := hρ_lt.le.trans hr₁_gt.le
 have hr₁_pos : 0 < r₁ := hρ_pos.trans_le hρ_le_r₁
 rcases hf₀.dLs hr₁_pos hr₁_lt with ⟨M_d,hderiv_l1⟩
 let δ₁ : ℝ := min r (r * c₀ / (2 * (M + c₀)))
 have hinv_all : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
   0 < δ₁ ∧ δ₁ ≤ r ∧
   (∀ z' : Fin q → ℂ,(∀ i,‖z' i‖ ≤ δ₁) → f₀ (Fin.snoc z' w) ≠ 0) ∧
   HL1 δ₁ (2 / c₀) (fun z' => (f₀ (Fin.snoc z' w))⁻¹)
    (invSeries (f₀ (Fin.snoc 0 w)) (evalLastSeries F₀ w)) := fun w hw => by
  have hwn : ‖w‖ ≤ r := by
   have : ‖w‖ = ρ := by simpa [Metric.mem_sphere,dist_zero_right] using hw
   linarith
  exact (hf₀.eLs hwn).inv_uniform hc₀_pos (hf₀_sph_lb w hw)
 have hρ_mem : (ρ : ℂ) ∈ Metric.sphere (0 : ℂ) ρ := by
  simp [Complex.norm_real,abs_of_pos hρ_pos]
 have hδ₁_pos : 0 < δ₁ := (hinv_all (ρ : ℂ) hρ_mem).1
 let δ_rad : ℝ := min δ₁ (r / 2)
 have hδ_rad_pos : 0 < δ_rad := lt_min hδ₁_pos (by linarith [hf₀.1])
 let δ : ℝ := δ_rad / 2
 have hδ_pos : 0 < δ := by positivity
 have hδ_lt_rad : δ < δ_rad := by dsimp [δ];linarith
 have hδ_le_half : δ ≤ r / 2 := (hδ_lt_rad.le).trans (min_le_right _ _)
 let s : ℕ → (Fin q → ℂ) → ℂ := fun m z' =>
  (2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(0,ρ),
   w ^ m * (deriv (fun u => f₀ (Fin.snoc z' u)) w / f₀ (Fin.snoc z' w))
 let G_int : ℕ → ℂ → MvPowerSeries (Fin q) ℂ := fun m w =>
  MvPowerSeries.C (w ^ m) *
   (evalLastSeries (derivLastSeries F₀) w * invSeries (f₀ (Fin.snoc 0 w)) (evalLastSeries F₀ w))
 let S : ℕ → MvPowerSeries (Fin q) ℂ := fun m =>
  mvMk fun e => (2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(0,ρ),MvPowerSeries.coeff e (G_int m w)
 have hs_l1 : ∀ m : ℕ,∃ Ms : ℝ,HL1 δ Ms (s m) (S m) := by
  intro m
  let M_m : ℝ := ρ ^ m * (M_d * (2 / c₀))
  have hMm_nn : 0 ≤ M_m := mul_nonneg (pow_nonneg hρ_pos.le m)
   (mul_nonneg hderiv_l1.2.1 (div_nonneg (by norm_num) hc₀_pos.le))
  have hL1_w : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
    HL1 δ_rad M_m
     (fun z' => w ^ m * (deriv (fun u => f₀ (Fin.snoc z' u)) w / f₀ (Fin.snoc z' w)))
     (G_int m w) := by
   intro w hw
   have hwn : ‖w‖ = ρ := by simpa [Metric.mem_sphere,dist_zero_right] using hw
   have h1 := (hderiv_l1.eLs (hwn.le.trans hρ_le_r₁)).mono hδ_rad_pos
    ((min_le_right _ _).trans hr₁_gt.le) le_rfl
   have h2 := (hinv_all w hw).2.2.2.mono hδ_rad_pos (min_le_left _ _) le_rfl
   have hmul := (h1.mul h2).smul (w ^ m)
   have hfn_eq : (fun z' : Fin q → ℂ =>
     w ^ m * (deriv (fun u => f₀ (Fin.snoc (fun i => (Fin.snoc z' w : Fin (q + 1) → ℂ) i.castSucc) u))
      ((Fin.snoc z' w : Fin (q + 1) → ℂ) (Fin.last q)) * (f₀ (Fin.snoc z' w))⁻¹)) =
     fun z' : Fin q → ℂ => w ^ m * (deriv (fun u => f₀ (Fin.snoc z' u)) w / f₀ (Fin.snoc z' w)) := by
    ext z'
    have hinit : (fun i : Fin q => (Fin.snoc z' w : Fin (q + 1) → ℂ) i.castSucc) = z' := by
     ext i;simp
    simp only [hinit,Fin.snoc_last,div_eq_mul_inv]
   have hL1' := hmul.mono hδ_rad_pos le_rfl (by rw [norm_pow,hwn])
   rwa [hfn_eq] at hL1'
  have hcont_w : ∀ e : Fin q →₀ ℕ,
    ContinuousOn (fun w => MvPowerSeries.coeff e (G_int m w)) (Metric.sphere (0 : ℂ) ρ) := by
   intro e
   have heq_f0 : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
     f₀ (Fin.snoc 0 w) = MvPowerSeries.coeff 0 (evalLastSeries F₀ w) := fun w hw => by
    have hwn : ‖w‖ ≤ r := by
     have : ‖w‖ = ρ := by simpa [Metric.mem_sphere,dist_zero_right] using hw
     linarith
    exact (hf₀.eLs hwn).eval_zero
   have hcont_inv : ContinuousOn (fun w => MvPowerSeries.coeff e (invSeries (f₀ (Fin.snoc 0 w)) (evalLastSeries F₀ w)))
     (Metric.sphere (0 : ℂ) ρ) := by
    have h1 := continuousOn_coeff_invSeries
     (fun a => (hf₀.continuousOn_coeff_evalLast a).mono
      (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall hρ_le_r)))
     (fun w hw => by
      rw [← heq_f0 w hw]
      intro h0;have := hf₀_sph_lb w hw;rw [h0,norm_zero] at this;linarith) e
    refine h1.congr fun w hw => by rw [heq_f0 w hw]
   have hcont_d : ∀ a : Fin q →₀ ℕ,ContinuousOn (fun w => MvPowerSeries.coeff a (evalLastSeries (derivLastSeries F₀) w))
     (Metric.sphere (0 : ℂ) ρ) := fun a =>
    (hderiv_l1.continuousOn_coeff_evalLast a).mono
     (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall hρ_le_r₁))
   have hcont_inv_all : ∀ a : Fin q →₀ ℕ,ContinuousOn
     (fun w => MvPowerSeries.coeff a (invSeries (f₀ (Fin.snoc 0 w)) (evalLastSeries F₀ w)))
     (Metric.sphere (0 : ℂ) ρ) := fun a => by
    have h1 := continuousOn_coeff_invSeries
     (fun b => (hf₀.continuousOn_coeff_evalLast b).mono
      (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall hρ_le_r)))
     (fun w hw => by
      rw [← heq_f0 w hw]
      intro h0;have := hf₀_sph_lb w hw;rw [h0,norm_zero] at this;linarith) a
    exact h1.congr fun w hw => by rw [heq_f0 w hw]
   have heq_G : (fun w => MvPowerSeries.coeff e (G_int m w)) =
     fun w => w ^ m * ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e,
      MvPowerSeries.coeff ab.1 (evalLastSeries (derivLastSeries F₀) w) *
       MvPowerSeries.coeff ab.2 (invSeries (f₀ (Fin.snoc 0 w)) (evalLastSeries F₀ w)) := by
    ext w;dsimp only [G_int];rw [MvPowerSeries.coeff_C_mul,MvPowerSeries.coeff_mul]
   rw [heq_G]
   exact (continuousOn_pow m).mul (continuousOn_finsetSum _ fun ab _ =>
    (hcont_d ab.1).mul (hcont_inv_all ab.2))
  exact ⟨_,HL1.circleIntegral hρ_pos hδ_pos hδ_lt_rad hMm_nn hL1_w hcont_w⟩
 have hs_poly : ∀ m : ℕ,PAn (s m) (S m) := fun m => by
  rcases hs_l1 m with ⟨Ms,hMs⟩;exact ⟨δ,Ms,hMs⟩
 have hfac_z' : ∀ z' : Fin q → ℂ,(∀ i,‖z' i‖ ≤ δ) →
   ∃ (k : ℕ) (α : Fin k → ℂ) (u : ℂ → ℂ),
    (∀ j,‖α j‖ < ρ) ∧
    DifferentiableOn ℂ u (Metric.ball 0 r) ∧
    (∀ w ∈ Metric.closedBall (0 : ℂ) ρ,u w ≠ 0) ∧
    (∀ w ∈ Metric.ball 0 r,f₀ (Fin.snoc z' w) = (∏ j : Fin k,(w - α j)) * u w) ∧
    (∀ m : ℕ,s m z' = ∑ j : Fin k,α j ^ m) := by
  intro z' hz'
  have hz'_r : ∀ i,‖z' i‖ ≤ r := fun i => (hz' i).trans (hδ_le_half.trans (by linarith [hf₀.1]))
  have hz'_δ₁ : ∀ i,‖z' i‖ ≤ δ₁ := fun i => (hz' i).trans (hδ_lt_rad.le.trans (min_le_left _ _))
  have hdiff := hf₀.slice_differentiableOn hz'_r
  have hne : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,f₀ (Fin.snoc z' w) ≠ 0 := fun w hw =>
   (hinv_all w hw).2.2.1 z' hz'_δ₁
  rcases analytic_factor_zeros hρ_pos (hρ_lt.trans (by linarith [hf₀.1])) hdiff hne with
   ⟨k,α,u,hα,hu_diff,hu_ne,hfac⟩
  refine ⟨k,α,u,hα,hu_diff,hu_ne,hfac,fun m => ?_⟩
  exact circleIntegral_logDeriv_mul_pow hρ_pos (hρ_lt.trans (by linarith [hf₀.1]))
   hdiff hα hu_diff hu_ne hfac m
 have hs0_0 : s 0 0 = (d : ℂ) := by
  have hdiff0 := hf₀.slice_differentiableOn (z' := (0 : Fin q → ℂ)) (fun _ => by simp [hf₀.1.le])
  have hfac0 : ∀ w ∈ Metric.ball (0 : ℂ) r,f₀ (Fin.snoc 0 w) =
    (∏ _j : Fin d,(w - (0 : ℂ))) * u₀ w := fun w hw => by
   have hwn : ‖w‖ ≤ r := (by simpa [Metric.mem_ball,dist_zero_right] using hw : ‖w‖ < r).le
   simpa using hf₀_0_fac w hwn
  have hcalc := circleIntegral_logDeriv_mul_pow hρ_pos (hρ_lt.trans (by linarith [hf₀.1]))
   hdiff0 (fun _ : Fin d => by simpa using hρ_pos) hu₀_diff hu₀_ne hfac0 0
  simpa [s] using hcalc
 have hs_m_0 : ∀ m : ℕ,1 ≤ m → s m 0 = 0 := by
  intro m hm
  have hdiff0 := hf₀.slice_differentiableOn (z' := (0 : Fin q → ℂ)) (fun _ => by simp [hf₀.1.le])
  have hfac0 : ∀ w ∈ Metric.ball (0 : ℂ) r,f₀ (Fin.snoc 0 w) =
    (∏ _j : Fin d,(w - (0 : ℂ))) * u₀ w := fun w hw => by
   have hwn : ‖w‖ ≤ r := (by simpa [Metric.mem_ball,dist_zero_right] using hw : ‖w‖ < r).le
   simpa using hf₀_0_fac w hwn
  have hcalc := circleIntegral_logDeriv_mul_pow hρ_pos (hρ_lt.trans (by linarith [hf₀.1]))
   hdiff0 (fun _ : Fin d => by simpa using hρ_pos) hu₀_diff hu₀_ne hfac0 m
  have hpow0 : (0 : ℂ) ^ m = 0 := zero_pow (by omega)
  simpa [s,hpow0] using hcalc
 have hs0_const : ∀ z' : Fin q → ℂ,(∀ i,‖z' i‖ ≤ δ) → s 0 z' = (d : ℂ) := by
  intro z' hz'
  rcases hs_l1 0 with ⟨M₀,hM₀⟩
  have hconst := nat_valued_continuous_const hδ_pos hM₀.continuousOn
   (fun w' hw' => by
    rcases hfac_z' w' hw' with ⟨k,α,_,_,_,_,_,hsm⟩
    exact ⟨k,by simpa using hsm 0⟩) hz'
  rw [hconst,hs0_0]
 let a : Fin d → (Fin q → ℂ) → ℂ := fun i z' => newtonCoeff (fun m => s m z') (d - i.1)
 let A : Fin d → MvPowerSeries (Fin q) ℂ := fun i => newtonSeries S (d - i.1)
 have ha_poly : ∀ i : Fin d,PAn (a i) (A i) := fun i =>
  polyAnalytic_newtonCoeff hs_poly (d - i.1)
 have ha_zero : ∀ i : Fin d,a i 0 = 0 := by
  have hnewt0 : ∀ k : ℕ,1 ≤ k → newtonCoeff (fun m => s m 0) k = 0 := by
   intro k
   induction k using Nat.strong_induction_on with
   | h k ihk =>
     intro hk
     cases k with
     | zero => omega
     | succ m =>
       rw [newtonCoeff]
       have hsum0 : ∑ r ∈ Finset.range (m + 1),newtonCoeff (fun n => s n 0) (m - r) * s (r + 1) 0 = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [hs_m_0 (r + 1) (Nat.succ_le_succ (Nat.zero_le r)),mul_zero]
       rw [hsum0,mul_zero]
  intro i
  exact hnewt0 (d - i.1) (by omega)
 have hW_eq_prod : ∀ z' : Fin q → ℂ,(∀ i,‖z' i‖ ≤ δ) →
   ∃ (α : Fin d → ℂ) (u : ℂ → ℂ),
    (∀ j,‖α j‖ < ρ) ∧
    (∀ w ∈ Metric.closedBall (0 : ℂ) ρ,u w ≠ 0) ∧
    (∀ w ∈ Metric.ball 0 r,f₀ (Fin.snoc z' w) = (∏ j : Fin d,(w - α j)) * u w) ∧
    (∀ w : ℂ,wEv a z' w = ∏ j : Fin d,(w - α j)) := by
  intro z' hz'
  rcases hfac_z' z' hz' with ⟨k,α,u,hα,_,hu_ne,hfac,hsm⟩
  have hkd : k = d := by
   have h0 : (k : ℂ) = (d : ℂ) := by
    have := hsm 0;simp only [pow_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
     nsmul_eq_mul,mul_one] at this
    rw [← this,hs0_const z' hz']
   exact Nat.cast_injective h0
  subst k
  refine ⟨α,u,hα,hu_ne,hfac,fun w => ?_⟩
  have hpoly := newton_poly_eq_prod α (s := fun m => s m z') (fun m _ => hsm m)
  have hev := congrArg (Polynomial.eval w) hpoly
  rw [Polynomial.eval_finsetSum,Polynomial.eval_prod] at hev
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
   Polynomial.eval_sub] at hev
  rw [← hev]
  dsimp [wEv,a]
  rw [Finset.sum_range_succ']
  simp only [newtonCoeff,tsub_zero,one_mul,add_comm]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => newtonCoeff (fun m => s m z') (d - i) * w ^ i)]
  rw [← Finset.sum_range_reflect (fun k => newtonCoeff (fun m => s m z') (d - k) * w ^ k) d]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k < d := Finset.mem_range.1 hk
  have h1 : d - (d - 1 - k) = k + 1 := by omega
  have h2 : d - (k + 1) = d - 1 - k := by omega
  rw [h1,h2,newtonCoeff]
 refine ⟨ρ,δ,a,A,hρ_pos,hρ_lt,hδ_pos,hδ_le_half,ha_poly,ha_zero,?_,?_⟩
 ·
  intro z' hz' w hw
  rcases hW_eq_prod z' hz' with ⟨α,u,_,hu_ne,hfac,hW⟩
  have hw_ball_r : w ∈ Metric.ball (0 : ℂ) r := by
   rw [Metric.mem_ball,dist_zero_right] at hw ⊢
   linarith [hρ_lt,hf₀.1]
  rw [hfac w hw_ball_r,hW w]
  have huw : u w ≠ 0 := hu_ne w (Metric.ball_subset_closedBall hw)
  exact ⟨fun h => (mul_eq_zero.1 h).resolve_right huw,fun h => by rw [h,zero_mul]⟩
 ·
  intro z' hz' w hw
  rcases hW_eq_prod z' hz' with ⟨α,_,hα,_,_,hW⟩
  rw [hW w]
  have hwn : ‖w‖ = ρ := by simpa [Metric.mem_sphere,dist_zero_right] using hw
  exact Finset.prod_ne_zero_iff.2 fun j _ h0 => by
   linarith [hα j,hwn,congrArg norm (sub_eq_zero.1 h0)]
theorem weierstrass_div {q d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
  {a : Fin d → (Fin q → ℂ) → ℂ} {A : Fin d → MvPowerSeries (Fin q) ℂ}
  (ha_poly : ∀ i : Fin d,PAn (a i) (A i))
  (ha_zero : ∀ i : Fin d,a i 0 = 0)
  {f : (Fin (q + 1) → ℂ) → ℂ} {F : MvPowerSeries (Fin (q + 1)) ℂ}
  (hf : PAn f F) :
  ∃ (c : Fin d → (Fin q → ℂ) → ℂ) (C : Fin d → MvPowerSeries (Fin q) ℂ)
   (Q : MvPowerSeries (Fin (q + 1)) ℂ) (δ_div ρ_div : ℝ),
   0 < δ_div ∧ 0 < ρ_div ∧
   (∀ i : Fin d,PAn (c i) (C i)) ∧
   (∀ z' : Fin q → ℂ,(∀ i,‖z' i‖ ≤ δ_div) → ∀ w : ℂ,‖w‖ ≤ ρ_div →
    wEv a z' w = 0 → f (Fin.snoc z' w) = 0 →
    ∑ i : Fin d,c i z' * w ^ i.1 = 0) ∧
   F = weierstrassFormal A * Q +
    ∑ i : Fin d,eIn (C i) * (MvPowerSeries.X (Fin.last q)) ^ i.1 := by
 classical
 rcases hf with ⟨r_f,M_f,hf_l1⟩
 let ρ' : ℝ := min ρ (r_f / 2)
 have hρ'_pos : 0 < ρ' := lt_min hρ (by linarith [hf_l1.1])
 have hρ'_lt_rf : ρ' < r_f := (min_le_right _ _).trans_lt (by linarith [hf_l1.1])
 have hρ'_le_ρ : ρ' ≤ ρ := min_le_left _ _
 have ha_common : ∃ (r_a M_a : ℝ),0 < r_a ∧ 0 ≤ M_a ∧
   ∀ i : Fin d,HL1 r_a M_a (a i) (A i) := by
  choose r_i M_i h_i using ha_poly
  have hne_d : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩,Finset.mem_univ _⟩
  let r_a : ℝ := Finset.univ.inf' hne_d r_i
  let M_a : ℝ := Finset.univ.sup' hne_d M_i
  have hr_a : 0 < r_a := by
   rw [Finset.lt_inf'_iff];intro i _;exact (h_i i).1
  have hM_a : 0 ≤ M_a := by
   have i0 : Fin d := ⟨0,hd⟩
   exact (h_i i0).2.1.trans (Finset.le_sup' M_i (Finset.mem_univ i0))
  refine ⟨r_a,M_a,hr_a,hM_a,fun i =>
   (h_i i).mono hr_a (Finset.inf'_le r_i (Finset.mem_univ i)) (Finset.le_sup' M_i (Finset.mem_univ i))⟩
 rcases ha_common with ⟨r_a,M_a,hr_a,hM_a,ha_l1⟩
 let r_base : ℝ := min r_a r_f
 have hr_base : 0 < r_base := lt_min hr_a hf_l1.1
 let M_W : ℝ := ρ' ^ d + ∑ i : Fin d,M_a * ρ' ^ i.1
 have hMW_nn : 0 ≤ M_W := add_nonneg (pow_nonneg hρ'_pos.le d)
  (Finset.sum_nonneg fun i _ => mul_nonneg hM_a (pow_nonneg hρ'_pos.le _))
 let W_ser : ℂ → MvPowerSeries (Fin q) ℂ := fun ζ =>
  MvPowerSeries.C (ζ ^ d) + ∑ i : Fin d,MvPowerSeries.C (ζ ^ i.1) * A i
 have hW_l1 : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ',
   HL1 r_base M_W (fun z' => wEv a z' ζ) (W_ser ζ) := by
  intro ζ hζ
  have hζn : ‖ζ‖ = ρ' := by simpa [Metric.mem_sphere,dist_zero_right] using hζ
  have h1 := HL1.const (p := q) hr_base (ζ ^ d)
  have h2 : HL1 r_base (∑ i : Fin d,M_a * ρ' ^ i.1)
    (fun z' => ∑ i : Fin d,a i z' * ζ ^ i.1)
    (∑ i : Fin d,MvPowerSeries.C (ζ ^ i.1) * A i) := by
   have hs := HL1.finset_sum (p := q) Finset.univ hr_base fun i _ =>
    ((ha_l1 i).mono hr_base (min_le_left _ _) le_rfl).smul (ζ ^ i.1)
   have hM_eq : (∑ i : Fin d,‖ζ ^ i.1‖ * M_a) = ∑ i : Fin d,M_a * ρ' ^ i.1 :=
    Finset.sum_congr rfl fun i _ => by rw [norm_pow,hζn,mul_comm]
   have hfn_eq : (fun z' => ∑ i : Fin d,ζ ^ i.1 * a i z') = (fun z' => ∑ i : Fin d,a i z' * ζ ^ i.1) := by
    ext z';refine Finset.sum_congr rfl fun i _ => mul_comm _ _
   rw [hM_eq,hfn_eq] at hs
   exact hs
  have hadd := h1.add h2
  simpa [wEv,W_ser,norm_pow,hζn] using hadd
 have hW_0 : ∀ ζ : ℂ,wEv a 0 ζ = ζ ^ d := fun ζ => by
  simp [wEv,ha_zero]
 have hW_cont : ∀ e : Fin q →₀ ℕ,ContinuousOn (fun ζ => MvPowerSeries.coeff e (W_ser ζ)) (Metric.sphere 0 ρ') := by
  intro e
  have heq : (fun ζ => MvPowerSeries.coeff e (W_ser ζ)) =
    fun ζ => MvPowerSeries.coeff e (MvPowerSeries.C (ζ ^ d)) +
     ∑ i : Fin d,ζ ^ i.1 * MvPowerSeries.coeff e (A i) := by
   ext ζ;simp only [W_ser,map_add,map_sum,MvPowerSeries.coeff_C_mul]
  rw [heq]
  have h1 : ContinuousOn (fun ζ : ℂ => MvPowerSeries.coeff e (MvPowerSeries.C (ζ ^ d))) (Metric.sphere 0 ρ') := by
   by_cases he : e = 0
   · subst he;simpa using continuousOn_pow d
   ·
    have h0 : (fun ζ : ℂ => MvPowerSeries.coeff e (MvPowerSeries.C (ζ ^ d))) = fun _ => 0 := by
     ext ζ;simp only [MvPowerSeries.coeff_C,if_neg he]
    rw [h0];exact continuousOn_const
  exact h1.add (continuousOn_finsetSum _ fun i _ => (continuousOn_pow i.1).mul continuousOn_const)
 let c_W : ℝ := ρ' ^ d
 have hcW_pos : 0 < c_W := pow_pos hρ'_pos d
 let δ_W : ℝ := min r_base (r_base * c_W / (2 * (M_W + c_W)))
 have hWinv_all : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ',
   0 < δ_W ∧ δ_W ≤ r_base ∧
   (∀ z' : Fin q → ℂ,(∀ i,‖z' i‖ ≤ δ_W) → wEv a z' ζ ≠ 0) ∧
   HL1 δ_W (2 / c_W) (fun z' => (wEv a z' ζ)⁻¹)
    (invSeries (ζ ^ d) (W_ser ζ)) := fun ζ hζ => by
  have hζn : ‖ζ‖ = ρ' := by simpa [Metric.mem_sphere,dist_zero_right] using hζ
  have hlb : c_W ≤ ‖wEv a 0 ζ‖ := by rw [hW_0,norm_pow,hζn]
  have hinv := (hW_l1 ζ hζ).inv_uniform hcW_pos hlb
  dsimp only at hinv
  rwa [hW_0] at hinv
 have hρ'_mem : (ρ' : ℂ) ∈ Metric.sphere (0 : ℂ) ρ' := by
  simp [Complex.norm_real,abs_of_pos hρ'_pos]
 have hδW_pos : 0 < δ_W := (hWinv_all (ρ' : ℂ) hρ'_mem).1
 have hδW_le : δ_W ≤ r_base := (hWinv_all (ρ' : ℂ) hρ'_mem).2.1
 let aExt : ℕ → (Fin q → ℂ) → ℂ := fun j z' =>
  if hj : j < d then a ⟨j,hj⟩ z' else if j = d then 1 else 0
 let AExt : ℕ → MvPowerSeries (Fin q) ℂ := fun j =>
  if hj : j < d then A ⟨j,hj⟩ else if j = d then 1 else 0
 let B_fn : Fin d → ℂ → (Fin q → ℂ) → ℂ := fun i ζ z' =>
  ∑ j ∈ Finset.Ico (i.1 + 1) (d + 1),aExt j z' * ζ ^ (j - 1 - i.1)
 let B_ser : Fin d → ℂ → MvPowerSeries (Fin q) ℂ := fun i ζ =>
  ∑ j ∈ Finset.Ico (i.1 + 1) (d + 1),MvPowerSeries.C (ζ ^ (j - 1 - i.1)) * AExt j
 have hW_diff_id : ∀ (z' : Fin q → ℂ) (ζ w : ℂ),
   wEv a z' ζ - wEv a z' w =
    (ζ - w) * ∑ i : Fin d,B_fn i ζ z' * w ^ i.1 := by
  intro z' ζ w
  have hW_ext : ∀ u : ℂ,wEv a z' u = ∑ j ∈ Finset.range (d + 1),aExt j z' * u ^ j := by
   intro u
   rw [Finset.sum_range_succ,add_comm]
   have htop : aExt d z' = 1 := by simp [aExt]
   rw [htop,one_mul]
   dsimp [wEv]
   congr 1
   have hrew : (∑ i : Fin d,a i z' * u ^ i.1) = ∑ i : Fin d,aExt i.1 z' * u ^ i.1 :=
    Finset.sum_congr rfl fun i _ => by simp [aExt,i.2]
   rw [hrew,Fin.sum_univ_eq_sum_range (fun j => aExt j z' * u ^ j)]
  have hpow_diff : ∀ j : ℕ,ζ ^ j - w ^ j = (ζ - w) * ∑ i ∈ Finset.range j,ζ ^ (j - 1 - i) * w ^ i := by
   intro j
   induction j with
   | zero => simp
   | succ j ihj =>
     rw [Finset.sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,pow_zero,one_mul,mul_add]
     have hsh : ∑ i ∈ Finset.range j,ζ ^ (j - i) * w ^ i =
       ζ * ∑ i ∈ Finset.range j,ζ ^ (j - 1 - i) * w ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i < j := Finset.mem_range.1 hi
      have hexp : j - i = (j - 1 - i) + 1 := by omega
      rw [hexp,pow_succ];ring
     rw [hsh,show (ζ - w) * (ζ * ∑ i ∈ Finset.range j,ζ ^ (j - 1 - i) * w ^ i) =
       ζ * ((ζ - w) * ∑ i ∈ Finset.range j,ζ ^ (j - 1 - i) * w ^ i) by ring,← ihj]
     ring
  rw [hW_ext ζ,hW_ext w,← Finset.sum_sub_distrib]
  have h1 : ∑ j ∈ Finset.range (d + 1),(aExt j z' * ζ ^ j - aExt j z' * w ^ j) =
    (ζ - w) * ∑ j ∈ Finset.range (d + 1),∑ i ∈ Finset.range j,
     (aExt j z' * ζ ^ (j - 1 - i)) * w ^ i := by
   rw [Finset.mul_sum]
   refine Finset.sum_congr rfl fun j _ => ?_
   rw [← mul_sub,hpow_diff j,← mul_assoc,mul_comm (aExt j z'),mul_assoc,Finset.mul_sum]
   congr 1
   refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i =>
   (∑ j ∈ Finset.Ico (i + 1) (d + 1),aExt j z' * ζ ^ (j - 1 - i)) * w ^ i)]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2,p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  ·
   intro ⟨j,i⟩ hp
   simp only [Finset.mem_sigma,Finset.mem_range,Finset.mem_Ico] at hp ⊢
   omega
  ·
   intro ⟨j₁,i₁⟩ _ ⟨j₂,i₂⟩ _ h
   simp only [Sigma.mk.inj_iff,heq_eq_eq] at h
   exact Sigma.ext h.2 (heq_of_eq h.1)
  ·
   intro ⟨i,j⟩ hp
   simp only [Finset.mem_sigma,Finset.mem_range,Finset.mem_Ico] at hp
   exact ⟨⟨j,i⟩,by simp only [Finset.mem_sigma,Finset.mem_range];omega,rfl⟩
 let c : Fin d → (Fin q → ℂ) → ℂ := fun i z' =>
  (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(0,ρ'),
   f (Fin.snoc z' ζ) * B_fn i ζ z' * (wEv a z' ζ)⁻¹
 let G_rem : Fin d → ℂ → MvPowerSeries (Fin q) ℂ := fun i ζ =>
  evalLastSeries F ζ * B_ser i ζ * invSeries (ζ ^ d) (W_ser ζ)
 let C : Fin d → MvPowerSeries (Fin q) ℂ := fun i =>
  mvMk fun e => (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(0,ρ'),MvPowerSeries.coeff e (G_rem i ζ)
 let δ_half : ℝ := δ_W / 2
 have hδ_half_pos : 0 < δ_half := by positivity
 have hδ_half_lt : δ_half < δ_W := by dsimp [δ_half];linarith
 have hc_poly : ∀ i : Fin d,PAn (c i) (C i) := by
  intro i
  let M_Bi : ℝ := ∑ j ∈ Finset.Ico (i.1 + 1) (d + 1),(M_a + 1) * ρ' ^ (j - 1 - i.1)
  have hMBi_nn : 0 ≤ M_Bi := Finset.sum_nonneg fun _ _ => mul_nonneg (by linarith) (pow_nonneg hρ'_pos.le _)
  have hL1_w : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ',
    HL1 δ_W (M_f * M_Bi * (2 / c_W))
     (fun z' => f (Fin.snoc z' ζ) * B_fn i ζ z' * (wEv a z' ζ)⁻¹) (G_rem i ζ) := by
   intro ζ hζ
   have hζn : ‖ζ‖ = ρ' := by simpa [Metric.mem_sphere,dist_zero_right] using hζ
   have hf_ζ := (hf_l1.eLs (hζn.le.trans hρ'_lt_rf.le)).mono hδW_pos (hδW_le.trans (min_le_right _ _)) le_rfl
   have hB_ζ : HL1 δ_W M_Bi (B_fn i ζ) (B_ser i ζ) := by
    have hs := HL1.finset_sum (p := q) (Finset.Ico (i.1 + 1) (d + 1)) hδW_pos fun j hj => by
     have hj_le : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hj).2
     have hA_j : HL1 δ_W (M_a + 1) (aExt j) (AExt j) := by
      by_cases hjd : j < d
      ·
       simp only [aExt,AExt,dif_pos hjd]
       exact (ha_l1 ⟨j,hjd⟩).mono hδW_pos (hδW_le.trans (min_le_left _ _)) (by linarith)
      ·
       have hjeq : j = d := by omega
       simp only [aExt,AExt,dif_neg hjd,if_pos hjeq]
       exact (HL1.const (p := q) hδW_pos 1).mono hδW_pos le_rfl (by simp;linarith)
     have hsm := hA_j.smul (ζ ^ (j - 1 - i.1))
     have hfn : (fun z' => ζ ^ (j - 1 - i.1) * aExt j z') = (fun z' => aExt j z' * ζ ^ (j - 1 - i.1)) := by
      ext z';ring
     have hMj : ‖ζ ^ (j - 1 - i.1)‖ * (M_a + 1) = (M_a + 1) * ρ' ^ (j - 1 - i.1) := by
      rw [norm_pow,hζn,mul_comm]
     rw [hfn,hMj] at hsm
     exact hsm
    exact hs
   exact (hf_ζ.mul hB_ζ).mul (hWinv_all ζ hζ).2.2.2
  have hcont_w : ∀ e : Fin q →₀ ℕ,
    ContinuousOn (fun ζ => MvPowerSeries.coeff e (G_rem i ζ)) (Metric.sphere 0 ρ') := by
   intro e
   have hcont_f : ∀ a : Fin q →₀ ℕ,ContinuousOn (fun ζ => MvPowerSeries.coeff a (evalLastSeries F ζ))
     (Metric.sphere 0 ρ') := fun a =>
    (hf_l1.continuousOn_coeff_evalLast a).mono
     (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall hρ'_lt_rf.le))
   have hcont_B : ∀ a : Fin q →₀ ℕ,ContinuousOn (fun ζ => MvPowerSeries.coeff a (B_ser i ζ))
     (Metric.sphere 0 ρ') := fun a => by
    have heq : (fun ζ => MvPowerSeries.coeff a (B_ser i ζ)) =
      fun ζ => ∑ j ∈ Finset.Ico (i.1 + 1) (d + 1),ζ ^ (j - 1 - i.1) * MvPowerSeries.coeff a (AExt j) := by
     ext ζ;simp only [B_ser,map_sum,MvPowerSeries.coeff_C_mul]
    rw [heq]
    exact continuousOn_finsetSum _ fun j _ => (continuousOn_pow _).mul continuousOn_const
   have hcont_inv : ∀ a : Fin q →₀ ℕ,ContinuousOn
     (fun ζ => MvPowerSeries.coeff a (invSeries (ζ ^ d) (W_ser ζ))) (Metric.sphere 0 ρ') := fun a => by
    have hW0_c : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ',MvPowerSeries.coeff 0 (W_ser ζ) = ζ ^ d := fun ζ hζ =>
     ((hW_l1 ζ hζ).eval_zero.symm).trans (hW_0 ζ)
    have h1 := continuousOn_coeff_invSeries hW_cont (fun ζ hζ => by
     rw [hW0_c ζ hζ]
     have hζn : ‖ζ‖ = ρ' := by simpa [Metric.mem_sphere,dist_zero_right] using hζ
     exact pow_ne_zero d fun h0 => by rw [h0,norm_zero] at hζn;linarith) a
    exact h1.congr fun ζ hζ => by dsimp only;rw [hW0_c ζ hζ]
   have heq_G : (fun ζ => MvPowerSeries.coeff e (G_rem i ζ)) =
     fun ζ => ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e,
      (∑ cd ∈ Finset.HasAntidiagonal.antidiagonal ab.1,
       MvPowerSeries.coeff cd.1 (evalLastSeries F ζ) * MvPowerSeries.coeff cd.2 (B_ser i ζ)) *
      MvPowerSeries.coeff ab.2 (invSeries (ζ ^ d) (W_ser ζ)) := by
    ext ζ;simp [G_rem,MvPowerSeries.coeff_mul]
   rw [heq_G]
   exact continuousOn_finsetSum _ fun ab _ =>
    (continuousOn_finsetSum _ fun cd _ => (hcont_f cd.1).mul (hcont_B cd.2)).mul (hcont_inv ab.2)
  exact (HL1.circleIntegral hρ'_pos hδ_half_pos hδ_half_lt
   (mul_nonneg (mul_nonneg hf_l1.2.1 hMBi_nn) (div_nonneg (by norm_num) hcW_pos.le))
   hL1_w hcont_w).polyAnalytic
 let r_q : ℝ := min δ_W (ρ' / 2)
 have hr_q_pos : 0 < r_q := lt_min hδW_pos (by positivity)
 have hlin_l1 : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ',
   HL1 r_q (ρ' + r_q)
    (fun z : Fin (q + 1) → ℂ => ζ - z (Fin.last q))
    (MvPowerSeries.C ζ - MvPowerSeries.X (Fin.last q)) := by
  intro ζ hζ
  have hζn : ‖ζ‖ = ρ' := by simpa [Metric.mem_sphere,dist_zero_right] using hζ
  simpa [hζn] using (HL1.const (p := q + 1) hr_q_pos ζ).sub (HL1.var hr_q_pos (Fin.last q))
 let δ_q : ℝ := min r_q (r_q * ρ' / (2 * ((ρ' + r_q) + ρ')))
 have hlin_inv_all : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ',
   0 < δ_q ∧ δ_q ≤ r_q ∧
   (∀ z : Fin (q + 1) → ℂ,(∀ i,‖z i‖ ≤ δ_q) → ζ - z (Fin.last q) ≠ 0) ∧
   HL1 δ_q (2 / ρ')
    (fun z : Fin (q + 1) → ℂ => (ζ - z (Fin.last q))⁻¹)
    (invSeries ζ (MvPowerSeries.C ζ - MvPowerSeries.X (Fin.last q))) := fun ζ hζ => by
  have hζn : ‖ζ‖ = ρ' := by simpa [Metric.mem_sphere,dist_zero_right] using hζ
  have h0 : ζ - (0 : Fin (q + 1) → ℂ) (Fin.last q) = ζ := by simp
  have hinv := (hlin_l1 ζ hζ).inv_uniform hρ'_pos (by rw [h0,hζn])
  dsimp only at hinv
  rwa [h0] at hinv
 have hδq_pos : 0 < δ_q := (hlin_inv_all (ρ' : ℂ) hρ'_mem).1
 have hδq_le : δ_q ≤ r_q := (hlin_inv_all (ρ' : ℂ) hρ'_mem).2.1
 let G_q : ℂ → MvPowerSeries (Fin (q + 1)) ℂ := fun ζ =>
  eIn (evalLastSeries F ζ * invSeries (ζ ^ d) (W_ser ζ)) *
   invSeries ζ (MvPowerSeries.C ζ - MvPowerSeries.X (Fin.last q))
 let q_fn : (Fin (q + 1) → ℂ) → ℂ := fun z =>
  (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(0,ρ'),
   f (Fin.snoc (fun i => z i.castSucc) ζ) *
    (wEv a (fun i => z i.castSucc) ζ)⁻¹ * (ζ - z (Fin.last q))⁻¹
 let Q : MvPowerSeries (Fin (q + 1)) ℂ :=
  mvMk fun e => (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(0,ρ'),MvPowerSeries.coeff e (G_q ζ)
 have hq_poly : PAn q_fn Q := by
  have hL1_q : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ',
    HL1 δ_q (M_f * (2 / c_W) * (2 / ρ'))
     (fun z => f (Fin.snoc (fun i => z i.castSucc) ζ) *
      (wEv a (fun i => z i.castSucc) ζ)⁻¹ * (ζ - z (Fin.last q))⁻¹)
     (G_q ζ) := by
   intro ζ hζ
   have hζn : ‖ζ‖ = ρ' := by simpa [Metric.mem_sphere,dist_zero_right] using hζ
   have hf_ζ := (hf_l1.eLs (hζn.le.trans hρ'_lt_rf.le)).mono hδq_pos
    (hδq_le.trans ((min_le_left _ _).trans (hδW_le.trans (min_le_right _ _)))) le_rfl
   have hW_ζ := (hWinv_all ζ hζ).2.2.2.mono hδq_pos (hδq_le.trans (min_le_left _ _)) le_rfl
   exact (hf_ζ.mul hW_ζ).eIn.mul (hlin_inv_all ζ hζ).2.2.2
  have hcont_q : ∀ e : Fin (q + 1) →₀ ℕ,
    ContinuousOn (fun ζ => MvPowerSeries.coeff e (G_q ζ)) (Metric.sphere 0 ρ') := by
   intro e
   have hcont_f : ∀ a : Fin q →₀ ℕ,ContinuousOn (fun ζ => MvPowerSeries.coeff a (evalLastSeries F ζ))
     (Metric.sphere 0 ρ') := fun a =>
    (hf_l1.continuousOn_coeff_evalLast a).mono
     (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall hρ'_lt_rf.le))
   have hcont_invW : ∀ a : Fin q →₀ ℕ,ContinuousOn
     (fun ζ => MvPowerSeries.coeff a (invSeries (ζ ^ d) (W_ser ζ))) (Metric.sphere 0 ρ') := fun a => by
    have hW0_c : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ',MvPowerSeries.coeff 0 (W_ser ζ) = ζ ^ d := fun ζ hζ =>
     ((hW_l1 ζ hζ).eval_zero.symm).trans (hW_0 ζ)
    have h1 := continuousOn_coeff_invSeries hW_cont (fun ζ hζ => by
     rw [hW0_c ζ hζ]
     have hζn : ‖ζ‖ = ρ' := by simpa [Metric.mem_sphere,dist_zero_right] using hζ
     exact pow_ne_zero d fun h0 => by rw [h0,norm_zero] at hζn;linarith) a
    exact h1.congr fun ζ hζ => by dsimp only;rw [hW0_c ζ hζ]
   have hcont_lin : ∀ a : Fin (q + 1) →₀ ℕ,ContinuousOn
     (fun ζ => MvPowerSeries.coeff a (MvPowerSeries.C ζ - MvPowerSeries.X (Fin.last q) : MvPowerSeries (Fin (q + 1)) ℂ))
     (Metric.sphere 0 ρ') := by
    intro a
    have heq : (fun ζ => MvPowerSeries.coeff a (MvPowerSeries.C ζ - MvPowerSeries.X (Fin.last q) : MvPowerSeries (Fin (q + 1)) ℂ)) =
      fun ζ => (if a = 0 then ζ else 0) - MvPowerSeries.coeff a (MvPowerSeries.X (Fin.last q)) := by
     ext ζ;rw [map_sub,MvPowerSeries.coeff_C]
    rw [heq]
    by_cases ha0 : a = 0
    · simp only [if_pos ha0];exact continuousOn_id.sub continuousOn_const
    · simp only [if_neg ha0];exact continuousOn_const
   have hcont_invL : ∀ a : Fin (q + 1) →₀ ℕ,ContinuousOn
     (fun ζ => MvPowerSeries.coeff a (invSeries ζ (MvPowerSeries.C ζ - MvPowerSeries.X (Fin.last q))))
     (Metric.sphere 0 ρ') := fun a => by
    have h0c : ∀ ζ : ℂ,MvPowerSeries.coeff 0 (MvPowerSeries.C ζ - MvPowerSeries.X (Fin.last q) : MvPowerSeries (Fin (q + 1)) ℂ) = ζ := by
     intro ζ;simp
    have h1 := continuousOn_coeff_invSeries hcont_lin (fun ζ hζ => by
     rw [h0c ζ]
     have hζn : ‖ζ‖ = ρ' := by simpa [Metric.mem_sphere,dist_zero_right] using hζ
     intro h0;rw [h0,norm_zero] at hζn;linarith) a
    exact h1.congr fun ζ _ => by dsimp only;rw [h0c ζ]
   have hcont_emb : ∀ a : Fin (q + 1) →₀ ℕ,ContinuousOn
     (fun ζ => MvPowerSeries.coeff a (eIn (evalLastSeries F ζ * invSeries (ζ ^ d) (W_ser ζ))))
     (Metric.sphere 0 ρ') := fun a => by
    by_cases hlast : a (Fin.last q) = 0
    ·
     have heq : (fun ζ => MvPowerSeries.coeff a (eIn (evalLastSeries F ζ * invSeries (ζ ^ d) (W_ser ζ)))) =
       fun ζ => ∑ cd ∈ Finset.HasAntidiagonal.antidiagonal (initFinsupp a),
        MvPowerSeries.coeff cd.1 (evalLastSeries F ζ) *
         MvPowerSeries.coeff cd.2 (invSeries (ζ ^ d) (W_ser ζ)) := by
      ext ζ;simp [coeff_embedInit,hlast,MvPowerSeries.coeff_mul]
     rw [heq]
     exact continuousOn_finsetSum _ fun cd _ => (hcont_f cd.1).mul (hcont_invW cd.2)
    · simp [coeff_embedInit,hlast];exact continuousOn_const
   have heq_Gq : (fun ζ => MvPowerSeries.coeff e (G_q ζ)) =
     fun ζ => ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e,
      MvPowerSeries.coeff ab.1 (eIn (evalLastSeries F ζ * invSeries (ζ ^ d) (W_ser ζ))) *
       MvPowerSeries.coeff ab.2 (invSeries ζ (MvPowerSeries.C ζ - MvPowerSeries.X (Fin.last q))) := by
    ext ζ;simp [G_q,MvPowerSeries.coeff_mul]
   rw [heq_Gq]
   exact continuousOn_finsetSum _ fun ab _ => (hcont_emb ab.1).mul (hcont_invL ab.2)
  exact (HL1.circleIntegral hρ'_pos (by positivity : 0 < δ_q / 2)
   (by linarith : δ_q / 2 < δ_q)
   (mul_nonneg (mul_nonneg hf_l1.2.1 (div_nonneg (by norm_num) hcW_pos.le))
    (div_nonneg (by norm_num) hρ'_pos.le))
   hL1_q hcont_q).polyAnalytic
 have hdiv_pt : ∀ (z' : Fin q → ℂ),(∀ i,‖z' i‖ ≤ δ_W) → ∀ w : ℂ,‖w‖ < ρ' →
   f (Fin.snoc z' w) = wEv a z' w * q_fn (Fin.snoc z' w) +
    ∑ i : Fin d,c i z' * w ^ i.1 := by
  intro z' hz' w hw
  have hz'_rf : ∀ i,‖z' i‖ ≤ r_f := fun i => (hz' i).trans (hδW_le.trans (min_le_right _ _))
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
   simp [Real.pi_ne_zero,Complex.I_ne_zero]
  have hdiff_f := hf_l1.slice_differentiableOn hz'_rf
  have hcauchy : (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(0,ρ'),(ζ - w)⁻¹ * f (Fin.snoc z' ζ) =
    f (Fin.snoc z' w) := by
   have hw_ball : w ∈ Metric.ball (0 : ℂ) ρ' := by simpa [Metric.mem_ball,dist_zero_right] using hw
   have hcb_sub : Metric.closedBall (0 : ℂ) ρ' ⊆ Metric.ball (0 : ℂ) r_f :=
    Metric.closedBall_subset_ball hρ'_lt_rf
   have h1 := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (c := 0) (R := ρ') (s := ∅) Set.countable_empty hw_ball
    (hdiff_f.continuousOn.mono hcb_sub)
    (fun ζ hζ => hdiff_f.differentiableAt (Metric.isOpen_ball.mem_nhds (hcb_sub (Metric.ball_subset_closedBall hζ.1))))
   have h2 := congrArg (fun x => (2 * Real.pi * Complex.I)⁻¹ * x) h1
   simpa [smul_eq_mul,← mul_assoc,inv_mul_cancel₀ h2pi_ne] using h2
  have hint_id : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ',
    (ζ - w)⁻¹ * f (Fin.snoc z' ζ) =
     wEv a z' w * (f (Fin.snoc z' ζ) * (wEv a z' ζ)⁻¹ * (ζ - w)⁻¹) +
     ∑ i : Fin d,(f (Fin.snoc z' ζ) * B_fn i ζ z' * (wEv a z' ζ)⁻¹) * w ^ i.1 := by
   intro ζ hζ
   have hζn : ‖ζ‖ = ρ' := by simpa [Metric.mem_sphere,dist_zero_right] using hζ
   have hζw : ζ - w ≠ 0 := fun h0 => by linarith [hw,hζn,congrArg norm (sub_eq_zero.1 h0)]
   have hWne : wEv a z' ζ ≠ 0 := (hWinv_all ζ hζ).2.2.1 z' hz'
   have hdiff := hW_diff_id z' ζ w
   have hsum_rew : ∑ i : Fin d,f (Fin.snoc z' ζ) * B_fn i ζ z' * (wEv a z' ζ)⁻¹ * w ^ i.1 =
     f (Fin.snoc z' ζ) * (wEv a z' ζ)⁻¹ * ∑ i : Fin d,B_fn i ζ z' * w ^ i.1 := by
    rw [Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => by ring
   rw [hsum_rew]
   have hB_eq : ∑ i : Fin d,B_fn i ζ z' * w ^ i.1 =
     (wEv a z' ζ - wEv a z' w) * (ζ - w)⁻¹ := by
    rw [hdiff,mul_comm (ζ - w),mul_assoc,mul_inv_cancel₀ hζw,mul_one]
   rw [hB_eq]
   field_simp [hWne,hζw]
   ring
  have hf_cont_sph : ContinuousOn (fun ζ => f (Fin.snoc z' ζ)) (Metric.sphere 0 ρ') :=
   hdiff_f.continuousOn.mono (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hρ'_lt_rf))
  have hW_cont_sph : ContinuousOn (fun ζ => wEv a z' ζ) (Metric.sphere 0 ρ') :=
   (continuousOn_pow d).add (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (continuousOn_pow i.1))
  have hWinv_cont_sph : ContinuousOn (fun ζ => (wEv a z' ζ)⁻¹) (Metric.sphere 0 ρ') :=
   hW_cont_sph.inv₀ fun ζ hζ => (hWinv_all ζ hζ).2.2.1 z' hz'
  have hζw_cont_sph : ContinuousOn (fun ζ => (ζ - w)⁻¹) (Metric.sphere 0 ρ') :=
   (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ h0 => by
    dsimp only [Pi.sub_apply,id_eq] at h0
    have hζn : ‖ζ‖ = ρ' := by simpa [Metric.mem_sphere,dist_zero_right] using hζ
    linarith [hw,hζn,congrArg norm (sub_eq_zero.1 h0)]
  have hB_cont_sph : ∀ i : Fin d,ContinuousOn (fun ζ => B_fn i ζ z') (Metric.sphere 0 ρ') := fun i =>
   continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (continuousOn_pow _)
  have hint_q : CircleIntegrable
    (fun ζ => wEv a z' w * (f (Fin.snoc z' ζ) * (wEv a z' ζ)⁻¹ * (ζ - w)⁻¹)) 0 ρ' :=
   (continuousOn_const.mul ((hf_cont_sph.mul hWinv_cont_sph).mul hζw_cont_sph)).circleIntegrable hρ'_pos.le
  have hint_rem : ∀ i : Fin d,CircleIntegrable
    (fun ζ => (f (Fin.snoc z' ζ) * B_fn i ζ z' * (wEv a z' ζ)⁻¹) * w ^ i.1) 0 ρ' := fun i =>
   (((hf_cont_sph.mul (hB_cont_sph i)).mul hWinv_cont_sph).mul continuousOn_const).circleIntegrable hρ'_pos.le
  rw [← hcauchy,circleIntegral.integral_congr hρ'_pos.le hint_id,
   circleIntegral.integral_add hint_q (circleIntegrable_finsetSum Finset.univ hρ'_pos.le fun i _ => hint_rem i),
   circleIntegral_finsetSum Finset.univ hρ'_pos.le (fun i _ => hint_rem i),
   mul_add,Finset.mul_sum]
  congr 1
  ·
   rw [circleIntegral.integral_const_mul]
   have hsnoc_init : (fun i : Fin q => (Fin.snoc z' w : Fin (q + 1) → ℂ) i.castSucc) = z' := by
    ext i;simp
   dsimp [q_fn]
   simp only [hsnoc_init,Fin.snoc_last];ring
  ·
   refine Finset.sum_congr rfl fun i _ => ?_
   have hcomm : (∮ ζ in C(0,ρ'),(f (Fin.snoc z' ζ) * B_fn i ζ z' * (wEv a z' ζ)⁻¹) * w ^ i.1) =
     w ^ i.1 * ∮ ζ in C(0,ρ'),f (Fin.snoc z' ζ) * B_fn i ζ z' * (wEv a z' ζ)⁻¹ := by
    rw [← circleIntegral.integral_const_mul]
    exact circleIntegral.integral_congr hρ'_pos.le fun ζ _ => by ring
   rw [hcomm]
   dsimp [c];ring
 let R_formal : MvPowerSeries (Fin (q + 1)) ℂ :=
  ∑ i : Fin d,eIn (C i) * (MvPowerSeries.X (Fin.last q)) ^ i.1
 let r_fn : (Fin (q + 1) → ℂ) → ℂ := fun z =>
  ∑ i : Fin d,c i (fun j => z j.castSucc) * z (Fin.last q) ^ i.1
 have hr_poly : PAn r_fn R_formal := by
  refine PAn.finset_sum Finset.univ fun i _ => ?_
  rcases hc_poly i with ⟨r_i,M_i,hL1_i⟩
  exact hL1_i.eIn.polyAnalytic.mul ⟨1,1 ^ i.1,(HL1.var zero_lt_one (Fin.last q)).pow i.1⟩
 have hRHS_poly : PAn
   (fun z => wEv a (fun i => z i.castSucc) (z (Fin.last q)) * q_fn z + r_fn z)
   (weierstrassFormal A * Q + R_formal) :=
  ((polyAnalytic_weierstrass ha_poly).mul hq_poly).add hr_poly
 let δ_eq : ℝ := min δ_W (ρ' / 2)
 have hδ_eq_pos : 0 < δ_eq := lt_min hδW_pos (by positivity)
 have hF_eq : F = weierstrassFormal A * Q + R_formal :=
  PAn.eq_of_eventually_eq hf_l1.polyAnalytic hRHS_poly hδ_eq_pos fun z hz => by
   have hz' : ∀ i : Fin q,‖z i.castSucc‖ ≤ δ_W := fun i => (hz i.castSucc).trans (min_le_left _ _)
   have hw : ‖z (Fin.last q)‖ < ρ' :=
    ((hz (Fin.last q)).trans (min_le_right _ _)).trans_lt (by linarith)
   have hz_snoc : Fin.snoc (fun i : Fin q => z i.castSucc) (z (Fin.last q)) = z := by
    ext i;refine Fin.lastCases ?_ ?_ i <;> simp
   have h := hdiv_pt (fun i => z i.castSucc) hz' (z (Fin.last q)) hw
   rwa [hz_snoc] at h
 refine ⟨c,C,Q,δ_W,ρ' / 2,hδW_pos,by positivity,hc_poly,?_,hF_eq⟩
 intro z' hz' w hw hW0 hf0
 have hdiv := hdiv_pt z' hz' w (hw.trans_lt (by linarith))
 rw [hf0,hW0,zero_mul,zero_add] at hdiv
 exact hdiv.symm
end WeierstrassPrepAndDiv
section FindGoodDirection
lemma mvPolynomial_exists_eval_ne_zero : ∀ {p : ℕ} (P : MvPolynomial (Fin p) ℂ),
  P ≠ 0 → ∃ v : Fin p → ℂ,MvPolynomial.eval v P ≠ 0
 | 0,P,hP => by
   refine ⟨Fin.elim0,?_⟩
   intro h0
   apply hP
   apply MvPolynomial.ext
   intro e
   have he : e = 0 := by ext i;exact Fin.elim0 i
   subst he
   have hP_eq : P = MvPolynomial.C (MvPolynomial.coeff 0 P) := by
    apply MvPolynomial.ext
    intro a
    have ha : a = 0 := by ext i;exact Fin.elim0 i
    subst ha;simp
   rw [hP_eq,MvPolynomial.eval_C] at h0
   rw [h0,MvPolynomial.coeff_zero]
 | q + 1,P,hP => by
   let Q : Polynomial (MvPolynomial (Fin q) ℂ) := MvPolynomial.finSuccEquiv ℂ q P
   have hQ0 : Q ≠ 0 := fun h => hP ((MvPolynomial.finSuccEquiv ℂ q).injective (by simpa [Q] using h))
   have hcoeff_ne : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hQ0
   rcases mvPolynomial_exists_eval_ne_zero (Q.coeff Q.natDegree) hcoeff_ne with ⟨v',hv'⟩
   let R : Polynomial ℂ := Q.map (MvPolynomial.eval v')
   have hR0 : R ≠ 0 := fun h => hv' (by
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff Q.natDegree) h
    simpa [R] using hc)
   rcases (Set.infinite_univ : (Set.univ : Set ℂ).Infinite).exists_notMem_finset R.roots.toFinset with
    ⟨w,_,hw⟩
   have hRw : R.eval w ≠ 0 := by
    intro h0
    apply hw
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hR0]
    exact h0
   refine ⟨Fin.cons w v',?_⟩
   have hev : MvPolynomial.eval (Fin.cons w v') P = R.eval w := by
    have hgen : ∀ p : MvPolynomial (Fin (q + 1)) ℂ,
      MvPolynomial.eval (Fin.cons w v') p =
       ((MvPolynomial.finSuccEquiv ℂ q p).map (MvPolynomial.eval v')).eval w := by
     intro p
     induction p using MvPolynomial.induction_on with
     | C a => simp [MvPolynomial.finSuccEquiv_apply]
     | add p₁ p₂ h₁ h₂ => simp [map_add,Polynomial.eval_add,h₁,h₂]
     | mul_X p i ih =>
       rw [map_mul,map_mul,Polynomial.map_mul,Polynomial.eval_mul,ih]
       congr 1
       refine Fin.cases ?_ ?_ i
       · simp [MvPolynomial.finSuccEquiv_apply]
       · intro j;simp [MvPolynomial.finSuccEquiv_apply]
    exact hgen P
   rw [hev]
   exact hRw
lemma coeff_snoc_zero_prod_matSubstVec {q : ℕ} (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ)
  (e : Fin (q + 1) →₀ ℕ) :
  MvPowerSeries.coeff (sFs 0 (mdeg e)) (∏ i : Fin (q + 1),(matSubstVec A i) ^ e i) =
   ∏ i : Fin (q + 1),(A i (Fin.last q)) ^ e i := by
 have hsingle_lin : ∀ i : Fin (q + 1),
   MvPowerSeries.coeff (sFs 0 1) (matSubstVec A i) = A i (Fin.last q) := by
  intro i
  dsimp [matSubstVec]
  rw [map_sum,Finset.sum_eq_single (Fin.last q)]
  ·
   rw [MvPowerSeries.coeff_C_mul,MvPowerSeries.coeff_X,if_pos,mul_one]
   ext k;refine Fin.lastCases ?_ ?_ k
   · simp
   · intro j;simp [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j)]
  ·
   intro j _ hj
   rw [MvPowerSeries.coeff_C_mul,MvPowerSeries.coeff_X,if_neg,mul_zero]
   intro heq
   have h1 := congrArg (fun f : Fin (q + 1) →₀ ℕ => f (Fin.last q)) heq
   simp [Finsupp.single_eq_of_ne hj.symm] at h1
  · intro h;exact absurd (Finset.mem_univ _) h
 have hmul_hom : ∀ (F G : MvPowerSeries (Fin (q + 1)) ℂ) (d₁ d₂ : ℕ),
   (∀ x,mdeg x ≠ d₁ → MvPowerSeries.coeff x F = 0) →
   (∀ y,mdeg y ≠ d₂ → MvPowerSeries.coeff y G = 0) →
   MvPowerSeries.coeff (sFs 0 (d₁ + d₂)) (F * G) =
    MvPowerSeries.coeff (sFs 0 d₁) F * MvPowerSeries.coeff (sFs 0 d₂) G := by
  intro F G d₁ d₂ hF hG
  rw [MvPowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (sFs 0 d₁,sFs 0 d₂)]
  ·
   intro ab hab hne
   have hsum : ab.1 + ab.2 = sFs 0 (d₁ + d₂) := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
   by_cases h1 : mdeg ab.1 = d₁
   ·
    by_cases h2 : mdeg ab.2 = d₂
    ·
     exfalso;apply hne
     have hzero1 : ∀ j : Fin q,ab.1 j.castSucc = 0 := fun j => by
      have := congrArg (fun f : Fin (q + 1) →₀ ℕ => f j.castSucc) hsum
      simp only [Finsupp.add_apply,snocFinsupp_castSucc,Finsupp.coe_zero,Pi.zero_apply] at this
      omega
     have hzero2 : ∀ j : Fin q,ab.2 j.castSucc = 0 := fun j => by
      have := congrArg (fun f : Fin (q + 1) →₀ ℕ => f j.castSucc) hsum
      simp only [Finsupp.add_apply,snocFinsupp_castSucc,Finsupp.coe_zero,Pi.zero_apply] at this
      omega
     have hl1 : ab.1 (Fin.last q) = d₁ := by
      have hd := h1;simp only [mdeg,Fin.sum_univ_castSucc,hzero1,Finset.sum_const_zero,zero_add] at hd;exact hd
     have hl2 : ab.2 (Fin.last q) = d₂ := by
      have hd := h2;simp only [mdeg,Fin.sum_univ_castSucc,hzero2,Finset.sum_const_zero,zero_add] at hd;exact hd
     apply Prod.ext
     · ext k;refine Fin.lastCases (by simp [hl1]) (fun j => by simp [hzero1 j]) k
     · ext k;refine Fin.lastCases (by simp [hl2]) (fun j => by simp [hzero2 j]) k
    · rw [hG ab.2 h2,mul_zero]
   · rw [hF ab.1 h1,zero_mul]
  ·
   intro hnot
   exfalso;apply hnot
   rw [Finset.HasAntidiagonal.mem_antidiagonal]
   ext k;refine Fin.lastCases (by simp) (fun j => by simp) k
 have hlin_hom : ∀ (i : Fin (q + 1)) (x : Fin (q + 1) →₀ ℕ),mdeg x ≠ 1 →
   MvPowerSeries.coeff x (matSubstVec A i) = 0 := by
  intro i x hx
  dsimp [matSubstVec];rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [MvPowerSeries.coeff_C_mul,MvPowerSeries.coeff_X,if_neg,mul_zero]
  intro heq;subst heq;apply hx
  dsimp [mdeg];rw [Finset.sum_eq_single j] <;> simp +contextual [Finsupp.single_eq_of_ne]
 have hpow_hom : ∀ (i : Fin (q + 1)) (n : ℕ),
   (∀ x,mdeg x ≠ n → MvPowerSeries.coeff x ((matSubstVec A i) ^ n) = 0) ∧
   MvPowerSeries.coeff (sFs 0 n) ((matSubstVec A i) ^ n) = (A i (Fin.last q)) ^ n := by
  intro i n
  induction n with
  | zero =>
    refine ⟨fun x hx => by rw [pow_zero,MvPowerSeries.coeff_one,if_neg (fun h => hx (by rw [h,mdeg_zero]))],?_⟩
    have h0 : sFs (0 : Fin q →₀ ℕ) 0 = 0 := by ext k;refine Fin.lastCases (by simp) (fun j => by simp) k
    simp [h0]
  | succ n ih =>
    refine ⟨fun x hx => ?_,?_⟩
    ·
     rw [pow_succ,MvPowerSeries.coeff_mul]
     refine Finset.sum_eq_zero fun ab hab => ?_
     have hsum : mdeg ab.1 + mdeg ab.2 = mdeg x := by rw [← mdeg_add,Finset.HasAntidiagonal.mem_antidiagonal.1 hab]
     by_cases h1 : mdeg ab.1 = n
     · rw [hlin_hom i ab.2 (by omega),mul_zero]
     · rw [ih.1 ab.1 h1,zero_mul]
    · rw [pow_succ,hmul_hom _ _ n 1 ih.1 (hlin_hom i),ih.2,hsingle_lin i,pow_succ]
 have hfin : ∀ s : Finset (Fin (q + 1)),
   (∀ x,mdeg x ≠ ∑ i ∈ s,e i → MvPowerSeries.coeff x (∏ i ∈ s,(matSubstVec A i) ^ e i) = 0) ∧
   MvPowerSeries.coeff (sFs 0 (∑ i ∈ s,e i)) (∏ i ∈ s,(matSubstVec A i) ^ e i) =
    ∏ i ∈ s,(A i (Fin.last q)) ^ e i := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun x hx => by
     simp only [Finset.prod_empty,Finset.sum_empty] at hx ⊢
     rw [MvPowerSeries.coeff_one,if_neg (fun h => hx (by rw [h,mdeg_zero]))],?_⟩
    have h0 : sFs (0 : Fin q →₀ ℕ) 0 = 0 := by ext k;refine Fin.lastCases (by simp) (fun j => by simp) k
    simp [h0]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    refine ⟨fun x hx => ?_,?_⟩
    ·
     rw [MvPowerSeries.coeff_mul]
     refine Finset.sum_eq_zero fun ab hab => ?_
     have hsum : mdeg ab.1 + mdeg ab.2 = mdeg x := by rw [← mdeg_add,Finset.HasAntidiagonal.mem_antidiagonal.1 hab]
     by_cases h1 : mdeg ab.1 = e i
     · rw [ih.1 ab.2 (by omega),mul_zero]
     · rw [(hpow_hom i (e i)).1 ab.1 h1,zero_mul]
    ·
     rw [hmul_hom _ _ (e i) (∑ j ∈ s,e j) (hpow_hom i (e i)).1 ih.1,
      (hpow_hom i (e i)).2,ih.2]
 exact (hfin Finset.univ).2
theorem find_good_matrix {q : ℕ} (F : MvPowerSeries (Fin (q + 1)) ℂ)
  (hF : F ≠ 0) (hF0 : MvPowerSeries.coeff 0 F = 0) :
  ∃ (d : ℕ) (A A_inv : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ),
   1 ≤ d ∧ A * A_inv = 1 ∧ A_inv * A = 1 ∧
   (∀ j < d,MvPowerSeries.coeff (sFs 0 j) (MvPowerSeries.subst (matSubstVec A) F) = 0) ∧
   MvPowerSeries.coeff (sFs 0 d) (MvPowerSeries.subst (matSubstVec A) F) ≠ 0 := by
 classical
 have hex : ∃ n : ℕ,∃ e : Fin (q + 1) →₀ ℕ,mdeg e = n ∧ MvPowerSeries.coeff e F ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hF
  ext e
  exact hall (mdeg e) e rfl
 let d := Nat.find hex
 rcases Nat.find_spec hex with ⟨e₀,he₀_deg,he₀_ne⟩
 have hd_min : ∀ e : Fin (q + 1) →₀ ℕ,mdeg e < d → MvPowerSeries.coeff e F = 0 := by
  intro e he
  by_contra hne
  exact Nat.find_min hex he ⟨e,rfl,hne⟩
 have hd_pos : 1 ≤ d := by
  by_contra h0
  have hd0 : Nat.find hex = 0 := by dsimp [d] at h0;omega
  rw [hd0] at he₀_deg
  have he0 : e₀ = 0 := (mdeg_eq_zero_iff e₀).1 he₀_deg
  exact he₀_ne (he0 ▸ hF0)
 let E_d : Finset (Fin (q + 1) →₀ ℕ) :=
  (((Finset.univ : Finset (Fin (q + 1))).pi fun _ => Finset.range (d + 1)).image
   (fun g => Finsupp.equivFunOnFinite.symm fun i => g i (Finset.mem_univ i))).filter
   fun e => mdeg e = d
 have hEd_iff : ∀ e : Fin (q + 1) →₀ ℕ,e ∈ E_d ↔ mdeg e = d := by
  intro e
  simp only [E_d,Finset.mem_filter,Finset.mem_image,Finset.mem_pi,Finset.mem_range,
   and_iff_right_iff_imp]
  intro he
  refine ⟨fun i _ => e i,fun i _ => ?_,by ext i;simp⟩
  have hle : e i ≤ mdeg e := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  dsimp only;omega
 let P_d : MvPolynomial (Fin (q + 1)) ℂ :=
  ∑ e ∈ E_d,MvPolynomial.monomial e (MvPowerSeries.coeff e F)
 have hPd_ne : P_d ≠ 0 := by
  intro h0
  have hc := congrArg (MvPolynomial.coeff e₀) h0
  rw [MvPolynomial.coeff_zero,MvPolynomial.coeff_sum] at hc
  rw [Finset.sum_eq_single e₀] at hc
  · rw [MvPolynomial.coeff_monomial,if_pos rfl] at hc;exact he₀_ne hc
  · intro e _ hne;rw [MvPolynomial.coeff_monomial,if_neg hne]
  · intro hnot;exact absurd ((hEd_iff e₀).2 he₀_deg) hnot
 rcases mvPolynomial_exists_eval_ne_zero P_d hPd_ne with ⟨v,hv⟩
 have hv_ne : ∃ i₀ : Fin (q + 1),v i₀ ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hv
  dsimp [P_d]
  rw [map_sum]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [MvPolynomial.eval_monomial]
  have hdeg : mdeg e = d := (hEd_iff e).1 he
  have hex_i : ∃ i,e i ≠ 0 := by
   by_contra h0;push Not at h0
   have : mdeg e = 0 := Finset.sum_eq_zero fun i _ => h0 i
   omega
  rcases hex_i with ⟨i,hi⟩
  have hprod0 : (e.prod fun j k => v j ^ k) = 0 := by
   rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
   exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hall i,zero_pow hi])
  rw [hprod0,mul_zero]
 rcases hv_ne with ⟨i₀,hi₀⟩
 let σ : Equiv.Perm (Fin (q + 1)) := Equiv.swap i₀ (Fin.last q)
 let u : Fin (q + 1) → ℂ := fun i => (v i₀)⁻¹ * v (σ i)
 have hu_last : u (Fin.last q) = 1 := by
  dsimp [u,σ];rw [Equiv.swap_apply_right,inv_mul_cancel₀ hi₀]
 let P_mat : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ := Matrix.of fun i j => if σ i = j then 1 else 0
 let S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ := Matrix.of fun i j =>
  (if i = j then 1 else 0) + (if i ≠ Fin.last q ∧ j = Fin.last q then u i else 0)
 let S_inv : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ := Matrix.of fun i j =>
  (if i = j then 1 else 0) - (if i ≠ Fin.last q ∧ j = Fin.last q then u i else 0)
 have hPP : P_mat * P_mat = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply,Finset.sum_eq_single (σ i)]
  · simp [P_mat,σ]
  · intro k _ hk;simp [P_mat,Ne.symm hk]
  · intro h;exact absurd (Finset.mem_univ _) h
 have hSS : S * S_inv = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  by_cases hj : j = Fin.last q
  ·
   subst hj
   by_cases hi : i = Fin.last q
   ·
    subst hi
    rw [if_pos rfl,Finset.sum_eq_single (Fin.last q)]
    · simp [S,S_inv]
    · intro k _ hk;simp [S,Ne.symm hk]
    · intro h;exact absurd (Finset.mem_univ _) h
   ·
    rw [if_neg hi]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
     ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hi,Finset.mem_univ (Fin.last q)⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase (Fin.last q),S i k * S_inv k (Fin.last q) = 0 :=
     Finset.sum_eq_zero fun k hk => by
      have hk1 : k ≠ Fin.last q := (Finset.mem_erase.1 hk).1
      have hk2 : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
      simp [S,Ne.symm hk2,hk1]
    rw [hrest,add_zero]
    simp [S,S_inv,hi]
  ·
   rw [Finset.sum_eq_single i]
   · simp [S,S_inv,hj]
   ·
    intro k _ hk
    have hjk : ¬(k ≠ Fin.last q ∧ j = Fin.last q) := fun h => hj h.2
    dsimp only [S,S_inv,Matrix.of_apply]
    rw [if_neg hk.symm,if_neg hjk,sub_zero,zero_add]
    by_cases hkj : k = j
    · subst hkj;rw [if_pos rfl,mul_one,if_neg (fun h => hj h.2)]
    · rw [if_neg hkj,mul_zero]
   · intro h;exact absurd (Finset.mem_univ _) h
 have hSinvS : S_inv * S = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  by_cases hj : j = Fin.last q
  ·
   subst hj
   by_cases hi : i = Fin.last q
   ·
    subst hi
    rw [if_pos rfl,Finset.sum_eq_single (Fin.last q)]
    · simp [S,S_inv]
    · intro k _ hk;simp [S_inv,Ne.symm hk]
    · intro h;exact absurd (Finset.mem_univ _) h
   ·
    rw [if_neg hi]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
     ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hi,Finset.mem_univ (Fin.last q)⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase (Fin.last q),S_inv i k * S k (Fin.last q) = 0 :=
     Finset.sum_eq_zero fun k hk => by
      have hk1 : k ≠ Fin.last q := (Finset.mem_erase.1 hk).1
      have hk2 : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
      simp [S_inv,Ne.symm hk2,hk1]
    rw [hrest,add_zero]
    simp [S,S_inv,hi]
  ·
   rw [Finset.sum_eq_single i]
   · simp [S,S_inv,hj]
   ·
    intro k _ hk
    have hjk : ¬(k ≠ Fin.last q ∧ j = Fin.last q) := fun h => hj h.2
    dsimp only [S,S_inv,Matrix.of_apply]
    rw [if_neg hk.symm,if_neg hjk,add_zero,zero_sub]
    by_cases hkj : k = j
    · subst hkj;rw [if_pos rfl,mul_one,if_neg (fun h => hj h.2),neg_zero]
    · rw [if_neg hkj,mul_zero]
   · intro h;exact absurd (Finset.mem_univ _) h
 let A := P_mat * S
 let A_inv := S_inv * P_mat
 have hAA : A * A_inv = 1 := by
  dsimp [A,A_inv];rw [Matrix.mul_assoc,← Matrix.mul_assoc S,hSS,Matrix.one_mul,hPP]
 have hAinvA : A_inv * A = 1 := by
  dsimp [A,A_inv];rw [Matrix.mul_assoc,← Matrix.mul_assoc P_mat,hPP,Matrix.one_mul,hSinvS]
 have hA_last : ∀ i : Fin (q + 1),A i (Fin.last q) = (v i₀)⁻¹ * v i := by
  intro i
  dsimp [A]
  rw [Matrix.mul_apply,Finset.sum_eq_single (σ i)]
  ·
   dsimp only [P_mat,S,Matrix.of_apply]
   rw [if_pos rfl,one_mul]
   by_cases hsi : σ i = Fin.last q
   ·
    rw [if_pos hsi,if_neg (by intro h;exact h.1 hsi),add_zero]
    have hi_eq : i = i₀ := by
     have := congrArg σ hsi
     simpa [σ] using this
    rw [hi_eq,inv_mul_cancel₀ hi₀]
   ·
    rw [if_neg hsi,if_pos ⟨hsi,rfl⟩,zero_add]
    dsimp [u,σ];simp
  · intro k _ hk;simp [P_mat,Ne.symm hk]
  · intro h;exact absurd (Finset.mem_univ _) h
 have hcoeff_j : ∀ j : ℕ,
   MvPowerSeries.coeff (sFs 0 j) (MvPowerSeries.subst (matSubstVec A) F) =
    ∑' e : Fin (q + 1) →₀ ℕ,MvPowerSeries.coeff e F *
     MvPowerSeries.coeff (sFs 0 j) (∏ i : Fin (q + 1),(matSubstVec A i) ^ e i) := by
  intro j
  rw [MvPowerSeries.coeff_subst (hasSubst_matSubstVec A) F (sFs 0 j)]
  have hfin : (Function.support fun e : Fin (q + 1) →₀ ℕ =>
    MvPowerSeries.coeff e F *
     MvPowerSeries.coeff (sFs 0 j) (∏ i : Fin (q + 1),(matSubstVec A i) ^ e i)).Finite := by
   have hsub : (Function.support fun e : Fin (q + 1) →₀ ℕ =>
     MvPowerSeries.coeff e F *
      MvPowerSeries.coeff (sFs 0 j) (∏ i : Fin (q + 1),(matSubstVec A i) ^ e i)) ⊆
     {e : Fin (q + 1) →₀ ℕ | ∀ i,e i ≤ j} := by
    intro e he i
    simp only [Function.mem_support] at he
    have hdeg : mdeg e = j := by
     by_contra hne
     apply he
     have hm : mdeg (sFs (0 : Fin q →₀ ℕ) j) = j := by simp [mdeg_snocFinsupp]
     rw [coeff_prod_matSubstVec_eq_zero_of_ne A e (sFs 0 j) (by rw [hm];exact Ne.symm hne),mul_zero]
    have hle : e i ≤ mdeg e := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
   refine Set.Finite.subset ?_ hsub
   have hbox : ({e : Fin (q + 1) →₀ ℕ | ∀ i,e i ≤ j}) =
     Finsupp.equivFunOnFinite.symm '' Set.pi Set.univ (fun _ : Fin (q + 1) => Set.Iic j) := by
    ext e;simp only [Set.mem_ofPred_eq,Set.mem_image,Set.mem_pi,Set.mem_univ,Set.mem_Iic,true_implies]
    exact ⟨fun h => ⟨fun i => e i,h,by ext i;simp⟩,fun ⟨g,hg,hge⟩ i => by rw [← hge];simpa using hg i⟩
   rw [hbox]
   exact (Set.Finite.pi fun _ => Set.finite_Iic j).image _
  have hprod_eq : ∀ e : Fin (q + 1) →₀ ℕ,
    (e.prod fun i k => matSubstVec A i ^ k) = ∏ i : Fin (q + 1),matSubstVec A i ^ e i :=
   fun e => Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
  simp_rw [hprod_eq]
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)]
  exact (tsum_eq_sum fun e he => by
   by_contra hne
   exact he (hfin.mem_toFinset.2 hne)).symm
 refine ⟨d,A,A_inv,hd_pos,hAA,hAinvA,?_,?_⟩
 ·
  intro j hj
  rw [hcoeff_j j]
  have hzero_all : ∀ e : Fin (q + 1) →₀ ℕ,MvPowerSeries.coeff e F *
    MvPowerSeries.coeff (sFs 0 j) (∏ i : Fin (q + 1),(matSubstVec A i) ^ e i) = 0 := fun e => by
   by_cases hdeg : mdeg e = j
   · rw [hd_min e (by omega),zero_mul]
   ·
    have hm : mdeg (sFs (0 : Fin q →₀ ℕ) j) = j := by simp [mdeg_snocFinsupp]
    rw [coeff_prod_matSubstVec_eq_zero_of_ne A e (sFs 0 j) (by rw [hm];exact Ne.symm hdeg),mul_zero]
  simp_rw [hzero_all];exact tsum_zero
 ·
  rw [hcoeff_j d,tsum_eq_sum (s := E_d)]
  ·
   have hcalc : ∑ e ∈ E_d,MvPowerSeries.coeff e F *
     MvPowerSeries.coeff (sFs 0 d) (∏ i : Fin (q + 1),(matSubstVec A i) ^ e i) =
     (v i₀)⁻¹ ^ d * MvPolynomial.eval v P_d := by
    dsimp [P_d]
    rw [map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hdeg : mdeg e = d := (hEd_iff e).1 he
    rw [← hdeg,coeff_snoc_zero_prod_matSubstVec A e,MvPolynomial.eval_monomial,
     Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hprod_eq : (∏ i : Fin (q + 1),(A i (Fin.last q)) ^ e i) =
      (v i₀)⁻¹ ^ mdeg e * ∏ i : Fin (q + 1),v i ^ e i := by
     simp_rw [hA_last,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum];rfl
    rw [hprod_eq];ring
   rw [hcalc]
   exact mul_ne_zero (pow_ne_zero d (inv_ne_zero hi₀)) hv
  ·
   intro e he
   have hne : mdeg e ≠ d := fun h => he ((hEd_iff e).2 h)
   have hm : mdeg (sFs (0 : Fin q →₀ ℕ) d) = d := by simp [mdeg_snocFinsupp]
   rw [coeff_prod_matSubstVec_eq_zero_of_ne A e (sFs 0 d) (by rw [hm];exact Ne.symm hne),mul_zero]
end FindGoodDirection
section CurveSelection
def MPAn {q m : ℕ} (P_fn : (Fin q → ℂ) → MvPolynomial (Fin m) ℂ)
  (P_ser : MvPolynomial (Fin m) (MvPowerSeries (Fin q) ℂ)) : Prop :=
 ∀ α : Fin m →₀ ℕ,PAn (fun z' => (P_fn z').coeff α) (P_ser.coeff α)
lemma MPAn.zero {q m : ℕ} :
  MPAn (fun _ : Fin q → ℂ => (0 : MvPolynomial (Fin m) ℂ)) 0 := fun _ => by
 simpa using PAn.const (p := q) 0
lemma MPAn.const {q m : ℕ} {f : (Fin q → ℂ) → ℂ} {F : MvPowerSeries (Fin q) ℂ}
  (h : PAn f F) :
  MPAn (fun z' => (MvPolynomial.C (f z') : MvPolynomial (Fin m) ℂ))
   (MvPolynomial.C F : MvPolynomial (Fin m) (MvPowerSeries (Fin q) ℂ)) := fun α => by
 by_cases hα : α = 0
 · subst hα;simpa using h
 · simpa [MvPolynomial.coeff_C,Ne.symm hα] using PAn.const (p := q) 0
lemma MPAn.var {q m : ℕ} (k : Fin m) :
  MPAn (fun _ : Fin q → ℂ => (MvPolynomial.X k : MvPolynomial (Fin m) ℂ))
   (MvPolynomial.X k) := fun α => by
 by_cases hα : α = Finsupp.single k 1
 · subst hα;simpa [MvPolynomial.coeff_X] using PAn.const (p := q) 1
 · simpa [MvPolynomial.coeff_X,Ne.symm hα] using PAn.const (p := q) 0
lemma MPAn.add {q m : ℕ} {P₁ P₂ : (Fin q → ℂ) → MvPolynomial (Fin m) ℂ}
  {S₁ S₂ : MvPolynomial (Fin m) (MvPowerSeries (Fin q) ℂ)}
  (h₁ : MPAn P₁ S₁) (h₂ : MPAn P₂ S₂) :
  MPAn (fun z' => P₁ z' + P₂ z') (S₁ + S₂) := fun α => by
 simpa [MvPolynomial.coeff_add] using (h₁ α).add (h₂ α)
lemma MPAn.neg {q m : ℕ} {P : (Fin q → ℂ) → MvPolynomial (Fin m) ℂ}
  {S : MvPolynomial (Fin m) (MvPowerSeries (Fin q) ℂ)} (h : MPAn P S) :
  MPAn (fun z' => -P z') (-S) := fun α => by
 simpa [MvPolynomial.coeff_neg] using (h α).neg
lemma MPAn.mul {q m : ℕ} {P₁ P₂ : (Fin q → ℂ) → MvPolynomial (Fin m) ℂ}
  {S₁ S₂ : MvPolynomial (Fin m) (MvPowerSeries (Fin q) ℂ)}
  (h₁ : MPAn P₁ S₁) (h₂ : MPAn P₂ S₂) :
  MPAn (fun z' => P₁ z' * P₂ z') (S₁ * S₂) := fun α => by
 simp only [MvPolynomial.coeff_mul]
 exact PAn.finset_sum (Finset.HasAntidiagonal.antidiagonal α) fun ab _ => (h₁ ab.1).mul (h₂ ab.2)
lemma MPAn.finset_sum {q m : ℕ} {ι : Type*} (s : Finset ι)
  {P : ι → (Fin q → ℂ) → MvPolynomial (Fin m) ℂ}
  {S : ι → MvPolynomial (Fin m) (MvPowerSeries (Fin q) ℂ)}
  (h : ∀ i ∈ s,MPAn (P i) (S i)) :
  MPAn (fun z' => ∑ i ∈ s,P i z') (∑ i ∈ s,S i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using MPAn.zero (q := q) (m := m)
 | insert a s ha ih =>
   simpa [Finset.sum_insert ha] using
    (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma MPAn.finset_prod {q m : ℕ} {ι : Type*} (s : Finset ι)
  {P : ι → (Fin q → ℂ) → MvPolynomial (Fin m) ℂ}
  {S : ι → MvPolynomial (Fin m) (MvPowerSeries (Fin q) ℂ)}
  (h : ∀ i ∈ s,MPAn (P i) (S i)) :
  MPAn (fun z' => ∏ i ∈ s,P i z') (∏ i ∈ s,S i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using MPAn.const (q := q) (m := m) (PAn.const 1)
 | insert a s ha ih =>
   simpa [Finset.prod_insert ha] using
    (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma MPAn.det {q m n : ℕ}
  {M_fn : (Fin q → ℂ) → Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) ℂ)}
  {M_ser : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) (MvPowerSeries (Fin q) ℂ))}
  (h : ∀ r c : Fin n,MPAn (fun z' => M_fn z' r c) (M_ser r c)) :
  MPAn (fun z' => (M_fn z').det) M_ser.det := by
 have heq_fn : (fun z' => (M_fn z').det) =
   fun z' => ∑ σ : Equiv.Perm (Fin n),((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) ℂ) *
    ∏ r : Fin n,M_fn z' (σ r) r := by
  funext z';rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def,zsmul_eq_mul]
 have heq_ser : M_ser.det =
   ∑ σ : Equiv.Perm (Fin n),((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) (MvPowerSeries (Fin q) ℂ)) *
    ∏ r : Fin n,M_ser (σ r) r := by
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def,zsmul_eq_mul]
 rw [heq_fn,heq_ser]
 refine MPAn.finset_sum Finset.univ fun σ _ => ?_
 have hsign : MPAn
   (fun _ : Fin q → ℂ => ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) ℂ))
   ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) (MvPowerSeries (Fin q) ℂ)) := by
  have h1 : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) ℂ) =
    MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) := by simp
  have h2 : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) (MvPowerSeries (Fin q) ℂ)) =
    MvPolynomial.C (MvPowerSeries.C ((Equiv.Perm.sign σ : ℤ) : ℂ)) := by simp
  rw [h1,h2]
  exact MPAn.const (PAn.const _)
 exact hsign.mul (MPAn.finset_prod Finset.univ fun r _ => h (σ r) r)
lemma mvX_pow_eq_monomial {p : ℕ} (i : Fin p) (k : ℕ) :
  (MvPowerSeries.X i : MvPowerSeries (Fin p) ℂ) ^ k = MvPowerSeries.monomial (Finsupp.single i k) 1 := by
 induction k with
 | zero => simp [pow_zero]
 | succ k ih =>
   rw [pow_succ,ih]
   change MvPowerSeries.monomial (Finsupp.single i k) (1 : ℂ) *
    MvPowerSeries.monomial (Finsupp.single i 1) 1 = _
   rw [MvPowerSeries.monomial_mul_monomial,← Finsupp.single_add,one_mul]
lemma mvSubst_snoc_embedInit {q : ℕ} (γ : Fin q → PowerSeries ℂ) (ψ : PowerSeries ℂ)
  (hγ0 : ∀ i,PowerSeries.constantCoeff (γ i) = 0) (hψ0 : PowerSeries.constantCoeff ψ = 0)
  (G : MvPowerSeries (Fin q) ℂ) :
  MvPowerSeries.subst (Fin.snoc γ ψ) (eIn G) = MvPowerSeries.subst γ G := by
 have hhs1 : MvPowerSeries.HasSubst (Fin.snoc γ ψ) :=
  MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i => by
   have h0 : MvPowerSeries.constantCoeff ((Fin.snoc γ ψ : Fin (q + 1) → PowerSeries ℂ) i) = 0 := by
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last];exact hψ0
    · intro j;simp only [Fin.snoc_castSucc];exact hγ0 j
   rw [h0];exact IsNilpotent.zero
 have hhs2 : MvPowerSeries.HasSubst γ :=
  MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i => by
   have h0 : MvPowerSeries.constantCoeff (γ i) = 0 := hγ0 i
   rw [h0];exact IsNilpotent.zero
 have hhs_emb : MvPowerSeries.HasSubst (fun i : Fin q => (MvPowerSeries.X i.castSucc : MvPowerSeries (Fin (q + 1)) ℂ)) :=
  MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun _ => by
   rw [MvPowerSeries.constantCoeff_X];exact IsNilpotent.zero
 have hprod_mon : ∀ e' : Fin q →₀ ℕ,
   (e'.prod fun i k => (MvPowerSeries.X i.castSucc : MvPowerSeries (Fin (q + 1)) ℂ) ^ k) =
    MvPowerSeries.monomial (sFs e' 0) 1 := by
  intro e'
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hgen : ∀ s : Finset (Fin q),
    (∏ i ∈ s,(MvPowerSeries.X i.castSucc : MvPowerSeries (Fin (q + 1)) ℂ) ^ (e' i)) =
     MvPowerSeries.monomial (∑ i ∈ s,Finsupp.single i.castSucc (e' i)) 1 := by
   classical
   intro s
   induction s using Finset.induction_on with
   | empty => simp
   | insert i s hi ih =>
     rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,mvX_pow_eq_monomial,
      MvPowerSeries.monomial_mul_monomial,one_mul]
  rw [hgen Finset.univ]
  refine congrArg (fun d => MvPowerSeries.monomial d (1 : ℂ)) ?_
  ext k
  refine Fin.lastCases ?_ ?_ k
  · simp [Finset.sum_apply]
  ·
   intro j
   simp only [Finsupp.finsetSum_apply,snocFinsupp_castSucc]
   rw [Finset.sum_eq_single j]
   · simp
   · intro i _ hij;exact Finsupp.single_eq_of_ne (fun h => hij (Fin.castSucc_inj.1 h.symm))
   · intro h;exact absurd (Finset.mem_univ j) h
 have hemb_eq : eIn G = MvPowerSeries.subst (fun i : Fin q => MvPowerSeries.X i.castSucc) G := by
  ext e
  rw [coeff_embedInit,MvPowerSeries.coeff_subst hhs_emb G e]
  by_cases hlast : e (Fin.last q) = 0
  ·
   rw [if_pos hlast]
   symm
   rw [finsum_eq_single (a := initFinsupp e)]
   ·
    rw [hprod_mon (initFinsupp e)]
    have he_eq : sFs (initFinsupp e) 0 = e := by
     ext k;refine Fin.lastCases ?_ ?_ k
     · simpa using hlast.symm
     · intro j;simp
    rw [he_eq,MvPowerSeries.coeff_monomial,if_pos rfl,smul_eq_mul,mul_one]
   ·
    intro e' he'
    rw [hprod_mon e',MvPowerSeries.coeff_monomial,if_neg,smul_zero]
    intro hEq;apply he'
    ext j
    have := congrArg (fun f : Fin (q + 1) →₀ ℕ => f j.castSucc) hEq
    simpa using this.symm
  ·
   rw [if_neg hlast]
   symm
   refine finsum_eq_zero_of_forall_eq_zero fun e' => ?_
   rw [hprod_mon e',MvPowerSeries.coeff_monomial,if_neg,smul_zero]
   intro hEq
   have := congrArg (fun f : Fin (q + 1) →₀ ℕ => f (Fin.last q)) hEq
   simp [hlast] at this
 rw [hemb_eq]
 have hcomp := congrFun (MvPowerSeries.subst_comp_subst hhs_emb hhs1) G
 simp only [Function.comp_apply] at hcomp
 rw [hcomp]
 congr 1
 ext i
 rw [MvPowerSeries.subst_X hhs1]
 simp
theorem wCSel : ∀ {p m : ℕ}
  (f : Fin m → (Fin p → ℂ) → ℂ) (F : Fin m → MvPowerSeries (Fin p) ℂ)
  (_hA : ∀ k,PAn (f k) (F k))
  (z : ℕ → Fin p → ℂ)
  (_hz_lim : Filter.Tendsto z Filter.atTop (nhds 0))
  (_hz_ne : ∀ r,z r ≠ 0)
  (_hz_zero : ∀ k r,f k (z r) = 0),
  ∃ η : Fin p → PowerSeries ℂ,
   (∀ i,PowerSeries.constantCoeff (η i) = 0) ∧
   (∃ i,η i ≠ 0) ∧
   (∀ k,MvPowerSeries.subst η (F k) = 0)
 | 0,_,_,_,_,z,_,hz_ne,_ => by
   exfalso
   apply hz_ne 0
   ext i;exact Fin.elim0 i
 | q + 1,m,f,F,hA,z,hz_lim,hz_ne,hz_zero => by
   classical
   by_cases hall0 : ∀ k : Fin m,F k = 0
   ·
    refine ⟨fun i => if i = Fin.last q then PowerSeries.X else 0,?_,?_,?_⟩
    · intro i;dsimp only;split_ifs <;> simp
    · exact ⟨Fin.last q,by simp [PowerSeries.X_ne_zero]⟩
    ·
     intro k
     have hhs0 : MvPowerSeries.HasSubst (fun i : Fin (q + 1) =>
       if i = Fin.last q then (PowerSeries.X : PowerSeries ℂ) else 0) :=
      MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i => by
       split_ifs
       ·
        change IsNilpotent (PowerSeries.constantCoeff (PowerSeries.X : PowerSeries ℂ))
        rw [PowerSeries.constantCoeff_X];exact IsNilpotent.zero
       · simp
     rw [← MvPowerSeries.substAlgHom_apply hhs0,hall0 k,map_zero]
   ·
    push Not at hall0
    rcases hall0 with ⟨k₀,hk₀_ne⟩
    have hF0_zero : MvPowerSeries.coeff 0 (F k₀) = 0 := by
     rcases hA k₀ with ⟨r₀,M₀,hf₀⟩
     rw [← hf₀.eval_zero]
     have hev_r₀ : ∀ᶠ r in Filter.atTop,∀ i : Fin (q + 1),‖z r i‖ ≤ r₀ := by
      have h1 : ∀ i : Fin (q + 1),∀ᶠ r in Filter.atTop,‖z r i‖ < r₀ := fun i => by
       have ht := (continuous_apply i).tendsto 0 |>.comp hz_lim
       exact (Metric.tendsto_nhds.1 ht) r₀ hf₀.1 |>.mono fun r hr => by simpa [dist_zero_right] using hr
      filter_upwards [Filter.eventually_all.2 h1] with r hr i using (hr i).le
     have htend_f : Filter.Tendsto (fun r => f k₀ (z r)) Filter.atTop (nhds (f k₀ 0)) := by
      have hcont0 : ContinuousWithinAt (f k₀) {w | ∀ i,‖w i‖ ≤ r₀} 0 :=
       hf₀.continuousOn 0 (fun _ => by simpa using hf₀.1.le)
      have htend_w : Filter.Tendsto z Filter.atTop (nhdsWithin 0 {w | ∀ i,‖w i‖ ≤ r₀}) :=
       tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_lim hev_r₀
      exact hcont0.tendsto.comp htend_w
     have htend_0 : Filter.Tendsto (fun r => f k₀ (z r)) Filter.atTop (nhds (0 : ℂ)) := by
      simp_rw [hz_zero k₀];exact tendsto_const_nhds
     exact tendsto_nhds_unique htend_f htend_0
    rcases find_good_matrix (F k₀) hk₀_ne hF0_zero with
     ⟨d,A,A_inv,hd_pos,hAA,hAinvA,hvan,hne_d⟩
    let f' : Fin m → (Fin (q + 1) → ℂ) → ℂ := fun k w => f k (A.mulVec w)
    let F' : Fin m → MvPowerSeries (Fin (q + 1)) ℂ := fun k => MvPowerSeries.subst (matSubstVec A) (F k)
    let w : ℕ → Fin (q + 1) → ℂ := fun r => A_inv.mulVec (z r)
    have hA' : ∀ k : Fin m,PAn (f' k) (F' k) := fun k => by
     rcases hA k with ⟨rk,Mk,hk⟩
     exact (hk.subst_matrix A).polyAnalytic
    have hw_lim : Filter.Tendsto w Filter.atTop (nhds 0) := by
     have hcont : Continuous (fun v : Fin (q + 1) → ℂ => A_inv.mulVec v) :=
      continuous_pi fun i => by
       change Continuous (fun v : Fin (q + 1) → ℂ => ∑ j : Fin (q + 1),A_inv i j * v j)
       exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
     have h0 : A_inv.mulVec (0 : Fin (q + 1) → ℂ) = 0 := Matrix.mulVec_zero _
     simpa [w,Function.comp_def,h0] using (hcont.tendsto 0).comp hz_lim
    have hw_ne : ∀ r,w r ≠ 0 := fun r h0 => by
     apply hz_ne r
     calc z r = (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ).mulVec (z r) := (Matrix.one_mulVec _).symm
       _ = (A * A_inv).mulVec (z r) := by rw [hAA]
       _ = A.mulVec (w r) := (Matrix.mulVec_mulVec _ _ _).symm
       _ = 0 := by rw [h0,Matrix.mulVec_zero]
    have hw_zero : ∀ k r,f' k (w r) = 0 := fun k r => by
     dsimp [f',w]
     rw [Matrix.mulVec_mulVec,hAA,Matrix.one_mulVec]
     exact hz_zero k r
    rcases hA' k₀ with ⟨r₀,M₀,hf'₀⟩
    rcases wPrep hd_pos hf'₀ hvan hne_d with
     ⟨ρ,δ_W,a,A_coef,hρ_pos,_,hδW_pos,_,ha_poly,ha_zero,hW_iff,_⟩
    have hdiv_ex : ∀ k : Fin m,∃ (c : Fin d → (Fin q → ℂ) → ℂ)
      (C : Fin d → MvPowerSeries (Fin q) ℂ)
      (Q : MvPowerSeries (Fin (q + 1)) ℂ) (δ_k ρ_k : ℝ),
      0 < δ_k ∧ 0 < ρ_k ∧
      (∀ i : Fin d,PAn (c i) (C i)) ∧
      (∀ z' : Fin q → ℂ,(∀ i,‖z' i‖ ≤ δ_k) → ∀ u : ℂ,‖u‖ ≤ ρ_k →
       wEv a z' u = 0 → f' k (Fin.snoc z' u) = 0 →
       ∑ i : Fin d,c i z' * u ^ i.1 = 0) ∧
      F' k = weierstrassFormal A_coef * Q +
       ∑ i : Fin d,eIn (C i) * (MvPowerSeries.X (Fin.last q)) ^ i.1 :=
     fun k => weierstrass_div hd_pos hρ_pos ha_poly ha_zero (hA' k)
    choose c_rem C_rem Q_div δ_k ρ_k hδk_pos hρk_pos hc_poly hrem_zero hF'_div using hdiv_ex
    have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨k₀,Finset.mem_univ k₀⟩
    let δ_all : ℝ := min δ_W (Finset.univ.inf' hne_m δ_k)
    let ρ_all : ℝ := min (ρ / 2) (Finset.univ.inf' hne_m ρ_k)
    have hδall_pos : 0 < δ_all := lt_min hδW_pos (by
     rw [Finset.lt_inf'_iff];intro k _;exact hδk_pos k)
    have hρall_pos : 0 < ρ_all := lt_min (by positivity) (by
     rw [Finset.lt_inf'_iff];intro k _;exact hρk_pos k)
    have hev_box : ∀ᶠ r in Filter.atTop,
      (∀ i : Fin q,‖w r i.castSucc‖ ≤ δ_all) ∧ ‖w r (Fin.last q)‖ ≤ ρ_all := by
     have h1 : ∀ i : Fin q,∀ᶠ r in Filter.atTop,‖w r i.castSucc‖ < δ_all := fun i => by
      have ht := (continuous_apply i.castSucc).tendsto 0 |>.comp hw_lim
      exact (Metric.tendsto_nhds.1 ht) δ_all hδall_pos |>.mono fun r hr => by simpa [dist_zero_right] using hr
     have h2 : ∀ᶠ r in Filter.atTop,‖w r (Fin.last q)‖ < ρ_all := by
      have ht := (continuous_apply (Fin.last q)).tendsto 0 |>.comp hw_lim
      exact (Metric.tendsto_nhds.1 ht) ρ_all hρall_pos |>.mono fun r hr => by simpa [dist_zero_right] using hr
     filter_upwards [Filter.eventually_all.2 h1,h2] with r hr1 hr2
     exact ⟨fun i => (hr1 i).le,hr2.le⟩
    rcases Filter.eventually_atTop.1 hev_box with ⟨N₀,hN₀⟩
    let z' : ℕ → Fin q → ℂ := fun r i => w (r + N₀) i.castSucc
    let wlast : ℕ → ℂ := fun r => w (r + N₀) (Fin.last q)
    have hz'_lim : Filter.Tendsto z' Filter.atTop (nhds 0) := by
     have hcont : Continuous (fun v : Fin (q + 1) → ℂ => fun i : Fin q => v i.castSucc) :=
      continuous_pi fun i => continuous_apply i.castSucc
     have hshift : Filter.Tendsto (fun r => w (r + N₀)) Filter.atTop (nhds 0) :=
      hw_lim.comp (Filter.tendsto_add_atTop_nat N₀)
     have h0_eq : (fun _ : Fin q => (0 : ℂ)) = 0 := rfl
     simpa [z',Function.comp_def,h0_eq] using (hcont.tendsto 0).comp hshift
    have hW_zero_r : ∀ r : ℕ,wEv a (z' r) (wlast r) = 0 := by
     intro r
     have hbox := hN₀ (r + N₀) (Nat.le_add_left N₀ r)
     have hz'_δW : ∀ i : Fin q,‖z' r i‖ ≤ δ_W := fun i => (hbox.1 i).trans (min_le_left _ _)
     have hwl_ρ : wlast r ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball,dist_zero_right]
      exact hbox.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
     have hsnoc : Fin.snoc (z' r) (wlast r) = w (r + N₀) := by
      ext i;refine Fin.lastCases (by simp [wlast]) (fun j => by simp [z']) i
     rw [← hW_iff (z' r) hz'_δW (wlast r) hwl_ρ,hsnoc]
     exact hw_zero k₀ (r + N₀)
    have hz'_ne : ∀ r : ℕ,z' r ≠ 0 := by
     intro r h0
     have hW0 := hW_zero_r r
     rw [h0] at hW0
     simp only [wEv,ha_zero,zero_mul,Finset.sum_const_zero,add_zero] at hW0
     have hwl0 : wlast r = 0 := eq_zero_of_pow_eq_zero hW0
     apply hw_ne (r + N₀)
     ext i
     refine Fin.lastCases ?_ ?_ i
     · exact hwl0
     · intro j;exact congrFun h0 j
    have hrem_zero_r : ∀ (k : Fin m) (r : ℕ),∑ i : Fin d,c_rem k i (z' r) * (wlast r) ^ i.1 = 0 := by
     intro k r
     have hbox := hN₀ (r + N₀) (Nat.le_add_left N₀ r)
     have hz'_δk : ∀ i : Fin q,‖z' r i‖ ≤ δ_k k := fun i =>
      (hbox.1 i).trans ((min_le_right _ _).trans (Finset.inf'_le δ_k (Finset.mem_univ k)))
     have hwl_ρk : ‖wlast r‖ ≤ ρ_k k :=
      hbox.2.trans ((min_le_right _ _).trans (Finset.inf'_le ρ_k (Finset.mem_univ k)))
     have hsnoc : Fin.snoc (z' r) (wlast r) = w (r + N₀) := by
      ext i;refine Fin.lastCases (by simp [wlast]) (fun j => by simp [z']) i
     exact hrem_zero k (z' r) hz'_δk (wlast r) hwl_ρk (hW_zero_r r) (by rw [hsnoc];exact hw_zero k (r + N₀))
    let W_mv_fn : (Fin q → ℂ) → Polynomial (MvPolynomial (Fin m) ℂ) := fun v =>
     Polynomial.X ^ d + ∑ i : Fin d,Polynomial.monomial i.1 (MvPolynomial.C (a i v))
    let W_mv_ser : Polynomial (MvPolynomial (Fin m) (MvPowerSeries (Fin q) ℂ)) :=
     Polynomial.X ^ d + ∑ i : Fin d,Polynomial.monomial i.1 (MvPolynomial.C (A_coef i))
    let R_mv_fn : (Fin q → ℂ) → Polynomial (MvPolynomial (Fin m) ℂ) := fun v =>
     ∑ i : Fin d,Polynomial.monomial i.1 (∑ k : Fin m,MvPolynomial.C (c_rem k i v) * MvPolynomial.X k)
    let R_mv_ser : Polynomial (MvPolynomial (Fin m) (MvPowerSeries (Fin q) ℂ)) :=
     ∑ i : Fin d,Polynomial.monomial i.1 (∑ k : Fin m,MvPolynomial.C (C_rem k i) * MvPolynomial.X k)
    let Res_fn : (Fin q → ℂ) → MvPolynomial (Fin m) ℂ := fun v =>
     sylvesterRes d (d - 1) (W_mv_fn v) (R_mv_fn v)
    let Res_formal : MvPolynomial (Fin m) (MvPowerSeries (Fin q) ℂ) :=
     sylvesterRes d (d - 1) W_mv_ser R_mv_ser
    have hRes_mvpa : MPAn Res_fn Res_formal := by
     refine MPAn.det fun r col => ?_
     by_cases hr : r.1 < d - 1
     ·
      have hcoeff_W : ∀ (S : Type) [CommRing S] (coef : Fin d → S) (r_i col_i : ℕ),
        ((Polynomial.X ^ r_i : Polynomial S) *
         (Polynomial.X ^ d + ∑ i : Fin d,Polynomial.monomial i.1 (coef i))).coeff col_i =
        if r_i ≤ col_i then
         (if col_i - r_i = d then 1 else if hlt : col_i - r_i < d then coef ⟨col_i - r_i,hlt⟩ else 0)
        else 0 := by
       intro S _ coef r_i col_i
       rw [Polynomial.coeff_X_pow_mul']
       by_cases hle : r_i ≤ col_i
       ·
        rw [if_pos hle,if_pos hle,Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.finsetSum_coeff]
        by_cases hdeq : col_i - r_i = d
        ·
         rw [if_pos hdeq,if_pos hdeq]
         have hsum0 : ∑ i : Fin d,(Polynomial.monomial i.1 (coef i)).coeff (col_i - r_i) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [Polynomial.coeff_monomial,if_neg (by omega)]
         rw [hsum0,add_zero]
        ·
         rw [if_neg hdeq,if_neg hdeq,zero_add]
         by_cases hlt : col_i - r_i < d
         ·
          rw [dif_pos hlt,Finset.sum_eq_single ⟨col_i - r_i,hlt⟩]
          · simp
          · intro i _ hi;rw [Polynomial.coeff_monomial,if_neg (fun h => hi (Fin.ext h))]
          · intro h;exact absurd (Finset.mem_univ _) h
         ·
          rw [dif_neg hlt]
          exact Finset.sum_eq_zero fun i _ => by rw [Polynomial.coeff_monomial,if_neg (by omega)]
       · rw [if_neg hle,if_neg hle]
      have hfn_eq : (fun z' => sylvesterMat d (d - 1) (W_mv_fn z') (R_mv_fn z') r col) =
        fun z' => if r.1 ≤ col.1 then
         (if col.1 - r.1 = d then (1 : MvPolynomial (Fin m) ℂ)
          else if hlt : col.1 - r.1 < d then MvPolynomial.C (a ⟨col.1 - r.1,hlt⟩ z') else 0) else 0 := by
       funext z'
       dsimp only [sylvesterMat,Matrix.of_apply,W_mv_fn]
       rw [if_pos hr,hcoeff_W]
      have hser_eq : sylvesterMat d (d - 1) W_mv_ser R_mv_ser r col =
        if r.1 ≤ col.1 then
         (if col.1 - r.1 = d then (1 : MvPolynomial (Fin m) (MvPowerSeries (Fin q) ℂ))
          else if hlt : col.1 - r.1 < d then MvPolynomial.C (A_coef ⟨col.1 - r.1,hlt⟩) else 0) else 0 := by
       dsimp only [sylvesterMat,Matrix.of_apply,W_mv_ser]
       rw [if_pos hr,hcoeff_W]
      rw [hfn_eq,hser_eq]
      split_ifs with hle hdeq hlt
      · exact MPAn.const (PAn.const 1)
      · exact MPAn.const (ha_poly ⟨col.1 - r.1,hlt⟩)
      · exact MPAn.zero
      · exact MPAn.zero
     ·
      have hcoeff_R : ∀ (S : Type) [CommRing S] (coef : Fin d → S) (r_i col_i : ℕ),
        ((Polynomial.X ^ r_i : Polynomial S) *
         (∑ i : Fin d,Polynomial.monomial i.1 (coef i))).coeff col_i =
        if r_i ≤ col_i then
         (if hlt : col_i - r_i < d then coef ⟨col_i - r_i,hlt⟩ else 0)
        else 0 := by
       intro S _ coef r_i col_i
       rw [Polynomial.coeff_X_pow_mul']
       by_cases hle : r_i ≤ col_i
       ·
        rw [if_pos hle,if_pos hle,Polynomial.finsetSum_coeff]
        by_cases hlt : col_i - r_i < d
        ·
         rw [dif_pos hlt,Finset.sum_eq_single ⟨col_i - r_i,hlt⟩]
         · simp
         · intro i _ hi;rw [Polynomial.coeff_monomial,if_neg (fun h => hi (Fin.ext h))]
         · intro h;exact absurd (Finset.mem_univ _) h
        ·
         rw [dif_neg hlt]
         exact Finset.sum_eq_zero fun i _ => by rw [Polynomial.coeff_monomial,if_neg (by omega)]
       · rw [if_neg hle,if_neg hle]
      have hfn_eq : (fun z' => sylvesterMat d (d - 1) (W_mv_fn z') (R_mv_fn z') r col) =
        fun z' => if r.1 - (d - 1) ≤ col.1 then
         (if hlt : col.1 - (r.1 - (d - 1)) < d then
          ∑ k : Fin m,MvPolynomial.C (c_rem k ⟨col.1 - (r.1 - (d - 1)),hlt⟩ z') * MvPolynomial.X k
          else 0) else 0 := by
       funext z'
       dsimp only [sylvesterMat,Matrix.of_apply,R_mv_fn]
       rw [if_neg hr,hcoeff_R]
      have hser_eq : sylvesterMat d (d - 1) W_mv_ser R_mv_ser r col =
        if r.1 - (d - 1) ≤ col.1 then
         (if hlt : col.1 - (r.1 - (d - 1)) < d then
          ∑ k : Fin m,MvPolynomial.C (C_rem k ⟨col.1 - (r.1 - (d - 1)),hlt⟩) * MvPolynomial.X k
          else 0) else 0 := by
       dsimp only [sylvesterMat,Matrix.of_apply,R_mv_ser]
       rw [if_neg hr,hcoeff_R]
      rw [hfn_eq,hser_eq]
      split_ifs with hle hlt
      ·
       exact MPAn.finset_sum Finset.univ fun k _ =>
        (MPAn.const (hc_poly k ⟨col.1 - (r.1 - (d - 1)),hlt⟩)).mul (MPAn.var k)
      · exact MPAn.zero
      · exact MPAn.zero
    have hRes_zero_r : ∀ r : ℕ,Res_fn (z' r) = 0 := by
     intro r
     by_contra hne
     rcases mvPolynomial_exists_eval_ne_zero (Res_fn (z' r)) hne with ⟨u,hu⟩
     apply hu
     dsimp [Res_fn]
     rw [sylvesterRes_map (MvPolynomial.eval u)]
     have hW_deg : ((W_mv_fn (z' r)).map (MvPolynomial.eval u)).natDegree = d := by
      have hmon : (Polynomial.X ^ d + ∑ i : Fin d,Polynomial.monomial i.1 (a i (z' r)) : Polynomial ℂ).Monic := by
       rw [Polynomial.Monic,Polynomial.leadingCoeff]
       have hdeg_le : (Polynomial.X ^ d + ∑ i : Fin d,Polynomial.monomial i.1 (a i (z' r)) : Polynomial ℂ).natDegree ≤ d := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro j hj
        rw [Polynomial.coeff_add,Polynomial.coeff_X_pow,if_neg (by omega),zero_add,Polynomial.finsetSum_coeff]
        exact Finset.sum_eq_zero fun i _ => by rw [Polynomial.coeff_monomial,if_neg (by omega)]
       have htop : (Polynomial.X ^ d + ∑ i : Fin d,Polynomial.monomial i.1 (a i (z' r)) : Polynomial ℂ).coeff d = 1 := by
        rw [Polynomial.coeff_add,Polynomial.coeff_X_pow,if_pos rfl,Polynomial.finsetSum_coeff]
        have h0 : ∑ i : Fin d,(Polynomial.monomial i.1 (a i (z' r))).coeff d = 0 :=
         Finset.sum_eq_zero fun i _ => by rw [Polynomial.coeff_monomial,if_neg (Nat.ne_of_lt i.2)]
        rw [h0,add_zero]
       have hdeg : (Polynomial.X ^ d + ∑ i : Fin d,Polynomial.monomial i.1 (a i (z' r)) : Polynomial ℂ).natDegree = d :=
        le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [htop];exact one_ne_zero))
       rw [hdeg,htop]
      have hmapW : (W_mv_fn (z' r)).map (MvPolynomial.eval u) =
        Polynomial.X ^ d + ∑ i : Fin d,Polynomial.monomial i.1 (a i (z' r)) := by
       dsimp [W_mv_fn]
       simp [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_sum,
        Polynomial.map_monomial,MvPolynomial.eval_C]
      rw [hmapW]
      have htop : (Polynomial.X ^ d + ∑ i : Fin d,Polynomial.monomial i.1 (a i (z' r)) : Polynomial ℂ).coeff d = 1 := by
       rw [Polynomial.coeff_add,Polynomial.coeff_X_pow,if_pos rfl,Polynomial.finsetSum_coeff]
       have h0 : ∑ i : Fin d,(Polynomial.monomial i.1 (a i (z' r))).coeff d = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [Polynomial.coeff_monomial,if_neg (Nat.ne_of_lt i.2)]
       rw [h0,add_zero]
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [htop];exact one_ne_zero))
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [Polynomial.coeff_add,Polynomial.coeff_X_pow,if_neg (by omega),zero_add,Polynomial.finsetSum_coeff]
      exact Finset.sum_eq_zero fun i _ => by rw [Polynomial.coeff_monomial,if_neg (by omega)]
     have hR_deg : ((R_mv_fn (z' r)).map (MvPolynomial.eval u)).natDegree ≤ d - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      dsimp [R_mv_fn]
      rw [Polynomial.coeff_map,Polynomial.finsetSum_coeff]
      have h0 : ∑ i : Fin d,(Polynomial.monomial i.1
        (∑ k : Fin m,MvPolynomial.C (c_rem k i (z' r)) * MvPolynomial.X k)).coeff j = 0 :=
       Finset.sum_eq_zero fun i _ => by rw [Polynomial.coeff_monomial,if_neg (by omega)]
      rw [h0,map_zero]
     have hW_root : ((W_mv_fn (z' r)).map (MvPolynomial.eval u)).eval (wlast r) = 0 := by
      dsimp [W_mv_fn]
      simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_sum,
       Polynomial.map_monomial,MvPolynomial.eval_C,Polynomial.eval_add,Polynomial.eval_pow,
       Polynomial.eval_X,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
      exact hW_zero_r r
     have hR_root : ((R_mv_fn (z' r)).map (MvPolynomial.eval u)).eval (wlast r) = 0 := by
      dsimp [R_mv_fn]
      simp only [Polynomial.map_sum,Polynomial.map_monomial,Polynomial.eval_finsetSum,
       Polynomial.eval_monomial,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
      have hswap : ∑ i : Fin d,∑ k : Fin m,c_rem k i (z' r) * u k * (wlast r) ^ i.1 =
        ∑ k : Fin m,u k * ∑ i : Fin d,c_rem k i (z' r) * (wlast r) ^ i.1 := by
       rw [Finset.sum_comm]
       refine Finset.sum_congr rfl fun k _ => ?_
       rw [Finset.mul_sum]
       refine Finset.sum_congr rfl fun i _ => by ring
      rw [hswap]
      exact Finset.sum_eq_zero fun k _ => by rw [hrem_zero_r k r,mul_zero]
     exact sylvesterRes_eq_zero_of_common_root hd_pos hW_deg hR_deg hW_root hR_root
    let S_idx := Res_formal.support
    let eIdx : Fin S_idx.card ≃ S_idx := (Fintype.equivFinOfCardEq (Fintype.card_coe S_idx)).symm
    let g_ih : Fin S_idx.card → (Fin q → ℂ) → ℂ := fun t v => (Res_fn v).coeff (eIdx t).1
    let G_ih : Fin S_idx.card → MvPowerSeries (Fin q) ℂ := fun t => Res_formal.coeff (eIdx t).1
    rcases wCSel g_ih G_ih (fun t => hRes_mvpa (eIdx t).1)
     z' hz'_lim hz'_ne (fun t r => by dsimp [g_ih];rw [hRes_zero_r r,MvPolynomial.coeff_zero]) with
     ⟨γ,hγ0,hγ_ne,hγ_kill⟩
    have hhs_γ : MvPowerSeries.HasSubst γ :=
     MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i => by
      have h0 : MvPowerSeries.constantCoeff (γ i) = 0 := hγ0 i
      rw [h0];exact IsNilpotent.zero
    let sub_γ : MvPowerSeries (Fin q) ℂ →+* PowerSeries ℂ := (MvPowerSeries.substAlgHom hhs_γ).toRingHom
    have hRes_γ_zero : MvPolynomial.map sub_γ Res_formal = 0 := by
     apply MvPolynomial.ext
     intro α
     rw [MvPolynomial.coeff_map,MvPolynomial.coeff_zero]
     by_cases hα : α ∈ S_idx
     ·
      exact hγ_kill (eIdx.symm ⟨α,hα⟩) |> fun h => by
       simpa [G_ih,sub_γ,MvPowerSeries.substAlgHom_apply] using h
     · rw [MvPolynomial.notMem_support_iff.1 hα,map_zero]
    let W_γ : Polynomial (PowerSeries ℂ) :=
     Polynomial.X ^ d + ∑ i : Fin d,Polynomial.monomial i.1 (MvPowerSeries.subst γ (A_coef i))
    have hWγ_deg : W_γ.natDegree = d := by
     have htop : W_γ.coeff d = 1 := by
      dsimp [W_γ]
      rw [Polynomial.coeff_add,Polynomial.coeff_X_pow,if_pos rfl,Polynomial.finsetSum_coeff]
      have h0 : ∑ i : Fin d,(Polynomial.monomial i.1 (MvPowerSeries.subst γ (A_coef i))).coeff d = 0 :=
       Finset.sum_eq_zero fun i _ => by rw [Polynomial.coeff_monomial,if_neg (Nat.ne_of_lt i.2)]
      rw [h0,add_zero]
     refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [htop];exact one_ne_zero))
     rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
     intro j hj
     dsimp [W_γ]
     rw [Polynomial.coeff_add,Polynomial.coeff_X_pow,if_neg (by omega),zero_add,Polynomial.finsetSum_coeff]
     exact Finset.sum_eq_zero fun i _ => by rw [Polynomial.coeff_monomial,if_neg (by omega)]
    have hWγ_mon : W_γ.Monic := by
     rw [Polynomial.Monic,Polynomial.leadingCoeff,hWγ_deg]
     dsimp [W_γ]
     rw [Polynomial.coeff_add,Polynomial.coeff_X_pow,if_pos rfl,Polynomial.finsetSum_coeff]
     have h0 : ∑ i : Fin d,(Polynomial.monomial i.1 (MvPowerSeries.subst γ (A_coef i))).coeff d = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [Polynomial.coeff_monomial,if_neg (Nat.ne_of_lt i.2)]
     rw [h0,add_zero]
    rcases puiseux_splits d W_γ hWγ_mon hWγ_deg with ⟨N,hN_pos,roots,hroots⟩
    let γ_N : Fin q → PowerSeries ℂ := fun i => substPow N (γ i)
    have hγN0 : ∀ i : Fin q,PowerSeries.constantCoeff (γ_N i) = 0 := fun i => by
     dsimp [γ_N];rw [constantCoeff_substPow hN_pos,hγ0 i]
    have hγN_ne : ∃ i : Fin q,γ_N i ≠ 0 := by
     rcases hγ_ne with ⟨i,hi⟩
     exact ⟨i,fun h0 => hi (substPow_injective hN_pos (by simpa [γ_N] using h0))⟩
    have hA_c0 : ∀ i : Fin d,PowerSeries.constantCoeff (MvPowerSeries.subst γ_N (A_coef i)) = 0 := by
     intro i
     have hhs_γN : MvPowerSeries.HasSubst γ_N :=
      MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun j => by
       have h0 : MvPowerSeries.constantCoeff (γ_N j) = 0 := hγN0 j
       rw [h0];exact IsNilpotent.zero
     change MvPowerSeries.constantCoeff (MvPowerSeries.subst γ_N (A_coef i)) = 0
     rw [MvPowerSeries.constantCoeff_subst hhs_γN]
     rcases ha_poly i with ⟨r_i,M_i,hL1_i⟩
     have hc0 : MvPowerSeries.coeff 0 (A_coef i) = 0 := by
      rw [← hL1_i.eval_zero,ha_zero i]
     refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
     by_cases he : e = 0
     · subst he;rw [hc0,zero_smul]
     ·
      have hex : ∃ j : Fin q,e j ≠ 0 := by
       by_contra hall;push Not at hall;exact he (Finsupp.ext hall)
      rcases hex with ⟨j,hj⟩
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),map_prod]
      have hprod0 : (∏ s : Fin q,MvPowerSeries.constantCoeff (γ_N s ^ e s)) = 0 :=
       Finset.prod_eq_zero (Finset.mem_univ j) (by
        rw [map_pow];change (PowerSeries.constantCoeff (γ_N j)) ^ e j = 0;rw [hγN0 j,zero_pow hj])
      rw [hprod0,smul_zero]
    have hroots0 : ∀ j : Fin d,PowerSeries.constantCoeff (roots j) = 0 := by
     intro j
     have hmap0 := congrArg (Polynomial.map PowerSeries.constantCoeff) hroots
     have hlhs : (W_γ.map (substPow N)).map PowerSeries.constantCoeff = Polynomial.X ^ d := by
      dsimp [W_γ]
      rw [Polynomial.map_map,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
       Polynomial.map_sum]
      have hsum0 : ∑ i : Fin d,(Polynomial.monomial i.1 (MvPowerSeries.subst γ (A_coef i))).map
        (PowerSeries.constantCoeff.comp (substPow N)) = 0 := by
       refine Finset.sum_eq_zero fun i _ => ?_
       rw [Polynomial.map_monomial]
       simp only [RingHom.comp_apply,substPow_mvSubst hN_pos γ hγ0 (A_coef i)]
       change Polynomial.monomial i.1 (PowerSeries.constantCoeff (MvPowerSeries.subst γ_N (A_coef i))) = 0
       rw [hA_c0 i,map_zero]
      rw [hsum0,add_zero]
     rw [hlhs,Polynomial.map_prod] at hmap0
     have heval := congrArg (Polynomial.eval (PowerSeries.constantCoeff (roots j))) hmap0
     rw [Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_prod] at heval
     have hr0 : (∏ i : Fin d,((Polynomial.X - Polynomial.C (roots i)).map PowerSeries.constantCoeff).eval
       (PowerSeries.constantCoeff (roots j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
     rw [hr0] at heval
     exact eq_zero_of_pow_eq_zero heval
    have hhs_γN : MvPowerSeries.HasSubst γ_N :=
     MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun j => by
      have h0 : MvPowerSeries.constantCoeff (γ_N j) = 0 := hγN0 j
      rw [h0];exact IsNilpotent.zero
    let sub_γN : MvPowerSeries (Fin q) ℂ →+* PowerSeries ℂ := (MvPowerSeries.substAlgHom hhs_γN).toRingHom
    let φ_sub : MvPolynomial (Fin m) (MvPowerSeries (Fin q) ℂ) →+*
      MvPolynomial (Fin m) (PowerSeries ℂ) :=
     MvPolynomial.map sub_γN
    have hφ_comp : φ_sub = (MvPolynomial.map (substPow N)).comp (MvPolynomial.map sub_γ) := by
     refine MvPolynomial.ringHom_ext (fun c => ?_) (fun k => ?_)
     ·
      simp only [φ_sub,sub_γN,sub_γ,RingHom.comp_apply,MvPolynomial.map_C,
       AlgHom.toRingHom_eq_coe,RingHom.coe_coe,MvPowerSeries.substAlgHom_apply]
      congr 1
      exact (substPow_mvSubst hN_pos γ hγ0 c).symm
     · simp [φ_sub]
    have hRes_γN_zero : φ_sub Res_formal = 0 := by
     rw [hφ_comp,RingHom.comp_apply,hRes_γ_zero,map_zero]
    dsimp [Res_formal] at hRes_γN_zero
    rw [sylvesterRes_map φ_sub] at hRes_γN_zero
    have hW_split_mv : W_mv_ser.map φ_sub =
      ∏ j : Fin d,(Polynomial.X - Polynomial.C (MvPolynomial.C (roots j))) := by
     have h1 : W_mv_ser.map φ_sub = (W_γ.map (substPow N)).map MvPolynomial.C := by
      dsimp [W_mv_ser,W_γ,φ_sub,sub_γN]
      simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_sum,
       Polynomial.map_monomial,MvPolynomial.map_C,RingHom.coe_coe,
       MvPowerSeries.substAlgHom_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      exact (substPow_mvSubst hN_pos γ hγ0 (A_coef i)).symm
     rw [h1,hroots,Polynomial.map_prod]
     refine Finset.prod_congr rfl fun j _ => by simp
    have hR_deg_mv : (R_mv_ser.map φ_sub).natDegree ≤ d - 1 := by
     rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
     intro j hj
     dsimp [R_mv_ser]
     rw [Polynomial.coeff_map,Polynomial.finsetSum_coeff]
     have h0 : ∑ i : Fin d,(Polynomial.monomial i.1
       (∑ k : Fin m,MvPolynomial.C (C_rem k i) * MvPolynomial.X k)).coeff j = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [Polynomial.coeff_monomial,if_neg (by omega)]
     rw [h0,map_zero]
    rw [hW_split_mv,sylvesterRes_prod_linear d (d - 1) (fun j => MvPolynomial.C (roots j)) _ hR_deg_mv] at hRes_γN_zero
    have hsign_ne : ((-1 : MvPolynomial (Fin m) (PowerSeries ℂ)) ^ (d * (d - 1))) ≠ 0 :=
     pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
    have hprod0 : (∏ j : Fin d,(R_mv_ser.map φ_sub).eval (MvPolynomial.C (roots j))) = 0 :=
     (mul_eq_zero.1 hRes_γN_zero).resolve_left hsign_ne
    rcases Finset.prod_eq_zero_iff.1 hprod0 with ⟨j₀,_,hj₀_zero⟩
    let ψ : PowerSeries ℂ := roots j₀
    have hψ0 : PowerSeries.constantCoeff ψ = 0 := hroots0 j₀
    let η_t : Fin (q + 1) → PowerSeries ℂ := Fin.snoc γ_N ψ
    have hη_t0 : ∀ i : Fin (q + 1),PowerSeries.constantCoeff (η_t i) = 0 := fun i => by
     refine Fin.lastCases ?_ ?_ i
     · simpa [η_t] using hψ0
     · intro j;simpa [η_t] using hγN0 j
    have hhs_η_t : MvPowerSeries.HasSubst η_t :=
     MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i => by
      have h0 : MvPowerSeries.constantCoeff (η_t i) = 0 := hη_t0 i
      rw [h0];exact IsNilpotent.zero
    have hη_t_ne : ∃ i : Fin (q + 1),η_t i ≠ 0 := by
     rcases hγN_ne with ⟨i,hi⟩
     exact ⟨i.castSucc,by simpa [η_t] using hi⟩
    have hW_kill : MvPowerSeries.subst η_t (weierstrassFormal A_coef) = 0 := by
     dsimp [weierstrassFormal]
     rw [← MvPowerSeries.substAlgHom_apply hhs_η_t,map_add,map_pow,map_sum]
     simp only [MvPowerSeries.substAlgHom_apply,MvPowerSeries.subst_X hhs_η_t]
     have hterm : ∀ i : Fin d,
       MvPowerSeries.subst η_t (eIn (A_coef i) * (MvPowerSeries.X (Fin.last q)) ^ i.1) =
        MvPowerSeries.subst γ_N (A_coef i) * ψ ^ i.1 := fun i => by
      rw [← MvPowerSeries.substAlgHom_apply hhs_η_t,map_mul,map_pow,
       MvPowerSeries.substAlgHom_apply,MvPowerSeries.substAlgHom_apply,
       MvPowerSeries.subst_X hhs_η_t,mvSubst_snoc_embedInit γ_N ψ hγN0 hψ0]
      simp [η_t]
     simp_rw [hterm,η_t,Fin.snoc_last]
     have hev_W : (W_γ.map (substPow N)).eval ψ = 0 := by
      rw [hroots,Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [ψ])
     rw [← hev_W]
     dsimp [W_γ]
     simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_sum,
      Polynomial.map_monomial,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_finsetSum,Polynomial.eval_monomial]
     congr 1
     refine Finset.sum_congr rfl fun i _ => ?_
     rw [substPow_mvSubst hN_pos γ hγ0 (A_coef i)]
    have hR_kill : ∀ k : Fin m,
      MvPowerSeries.subst η_t (∑ i : Fin d,eIn (C_rem k i) * (MvPowerSeries.X (Fin.last q)) ^ i.1) = 0 := by
     intro k
     rw [← MvPowerSeries.substAlgHom_apply hhs_η_t,map_sum]
     simp only [MvPowerSeries.substAlgHom_apply]
     have hterm : ∀ i : Fin d,
       MvPowerSeries.subst η_t (eIn (C_rem k i) * (MvPowerSeries.X (Fin.last q)) ^ i.1) =
        MvPowerSeries.subst γ_N (C_rem k i) * ψ ^ i.1 := fun i => by
      rw [← MvPowerSeries.substAlgHom_apply hhs_η_t,map_mul,map_pow,
       MvPowerSeries.substAlgHom_apply,MvPowerSeries.substAlgHom_apply,
       MvPowerSeries.subst_X hhs_η_t,mvSubst_snoc_embedInit γ_N ψ hγN0 hψ0]
      simp [η_t]
     simp_rw [hterm]
     have hc := congrArg (MvPolynomial.coeff (Finsupp.single k 1)) hj₀_zero
     rw [MvPolynomial.coeff_zero] at hc
     dsimp [R_mv_ser,φ_sub,sub_γN] at hc
     simp only [Polynomial.map_sum,Polynomial.map_monomial,Polynomial.eval_finsetSum,
      Polynomial.eval_monomial,map_sum,map_mul,MvPolynomial.map_C,MvPolynomial.map_X,
      RingHom.coe_coe,MvPowerSeries.substAlgHom_apply] at hc
     rw [MvPolynomial.coeff_sum] at hc
     rw [← hc]
     refine Finset.sum_congr rfl fun i _ => ?_
     rw [MvPolynomial.coeff_sum,Finset.sum_eq_single k]
     ·
      rw [← map_pow MvPolynomial.C,mul_comm _ (MvPolynomial.C (roots j₀ ^ i.1)),← mul_assoc,
       ← map_mul,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X,if_pos rfl,mul_one]
      dsimp [ψ];ring
     ·
      intro k' _ hk'
      rw [← map_pow MvPolynomial.C,mul_comm _ (MvPolynomial.C (roots j₀ ^ i.1)),← mul_assoc,
       ← map_mul,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X,if_neg,mul_zero]
      intro hEq
      have := congrArg (fun f : Fin m →₀ ℕ => f k) hEq
      simp [Finsupp.single_eq_of_ne hk'.symm] at this
     · intro h;exact absurd (Finset.mem_univ k) h
    have hF'_kill : ∀ k : Fin m,MvPowerSeries.subst η_t (F' k) = 0 := fun k => by
     rw [hF'_div k,← MvPowerSeries.substAlgHom_apply hhs_η_t,map_add,map_mul]
     simp only [MvPowerSeries.substAlgHom_apply,hW_kill,zero_mul,zero_add,hR_kill k]
    let η : Fin (q + 1) → PowerSeries ℂ := fun i => ∑ j : Fin (q + 1),PowerSeries.C (A i j) * η_t j
    have hη0 : ∀ i : Fin (q + 1),PowerSeries.constantCoeff (η i) = 0 := fun i => by
     dsimp [η];simp [hη_t0]
    have hη_ne : ∃ i : Fin (q + 1),η i ≠ 0 := by
     rcases hη_t_ne with ⟨i,hi⟩
     by_contra hall
     push Not at hall
     apply hi
     have hrec : η_t i = ∑ j : Fin (q + 1),PowerSeries.C (A_inv i j) * η j := by
      dsimp [η]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ l : Fin (q + 1),
        ∑ j : Fin (q + 1),PowerSeries.C (A_inv i j) * (PowerSeries.C (A j l) * η_t l) =
         PowerSeries.C ((A_inv * A) i l) * η_t l := fun l => by
       rw [Matrix.mul_apply,map_sum,Finset.sum_mul]
       refine Finset.sum_congr rfl fun j _ => by rw [map_mul,mul_assoc]
      simp_rw [hinner,hAinvA,Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl;simp [Ne.symm hl]
      · intro h;exact absurd (Finset.mem_univ i) h
     rw [hrec]
     exact Finset.sum_eq_zero fun j _ => by rw [hall j,mul_zero]
    have hη_kill : ∀ k : Fin m,MvPowerSeries.subst η (F k) = 0 := by
     intro k
     have hcomp := congrFun (MvPowerSeries.subst_comp_subst (hasSubst_matSubstVec A) hhs_η_t) (F k)
     simp only [Function.comp_apply] at hcomp
     have hvec : (fun i => MvPowerSeries.subst η_t (matSubstVec A i)) = η := by
      funext i
      dsimp [matSubstVec,η]
      rw [← MvPowerSeries.substAlgHom_apply hhs_η_t,map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul,MvPowerSeries.substAlgHom_apply,MvPowerSeries.substAlgHom_apply,
       MvPowerSeries.subst_C,MvPowerSeries.subst_X hhs_η_t]
      rfl
     rw [← hvec,← hcomp]
     exact hF'_kill k
    exact ⟨η,hη0,hη_ne,hη_kill⟩
end CurveSelection
end MO440308.WeierstrassCurve
namespace MO440308.Main
open scoped BigOperators
open MO440308.Ax MO440308.PA MO440308.WeierstrassCurve
section PowerSeriesFieldDeriv
noncomputable def pqDF : FractionRing (PowerSeries ℂ) → FractionRing (PowerSeries ℂ) :=
 fun x => Localization.liftOn x (fun (f : PowerSeries ℂ) (g : nonZeroDivisors (PowerSeries ℂ)) =>
  Localization.mk (PowerSeries.derivative ℂ f * g.1 - f * PowerSeries.derivative ℂ g.1) (g * g))
 (by
  intro f₁ f₂ g₁ g₂ hrel
  rw [Localization.r_iff_exists] at hrel
  rcases hrel with ⟨c,hc⟩
  have hc_ne : c.1 ≠ 0 := nonZeroDivisors.ne_zero c.2
  have hfg : f₁ * g₂.1 = f₂ * g₁.1 := mul_left_cancel₀ hc_ne (by linear_combination hc)
  rw [Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  refine ⟨1,?_⟩
  simp only [OneMemClass.coe_one,Submonoid.coe_mul,one_mul]
  have hd := congrArg (PowerSeries.derivative ℂ) hfg
  rw [Derivation.leibniz (PowerSeries.derivative ℂ),Derivation.leibniz (PowerSeries.derivative ℂ),
   smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hd
  calc (g₂.1 * g₂.1) * (PowerSeries.derivative ℂ f₁ * g₁.1 - f₁ * PowerSeries.derivative ℂ g₁.1)
      = (PowerSeries.derivative ℂ f₁ * g₂.1) * (g₁.1 * g₂.1) -
          (f₁ * g₂.1) * (PowerSeries.derivative ℂ g₁.1 * g₂.1) := by ring
    _ = (PowerSeries.derivative ℂ f₂ * g₁.1 + f₂ * PowerSeries.derivative ℂ g₁.1 -
          f₁ * PowerSeries.derivative ℂ g₂.1) * (g₁.1 * g₂.1) -
          (f₂ * g₁.1) * (PowerSeries.derivative ℂ g₁.1 * g₂.1) := by
          rw [hfg,show PowerSeries.derivative ℂ f₁ * g₂.1 =
            PowerSeries.derivative ℂ f₂ * g₁.1 + f₂ * PowerSeries.derivative ℂ g₁.1 -
              f₁ * PowerSeries.derivative ℂ g₂.1 by linear_combination hd]
    _ = PowerSeries.derivative ℂ f₂ * g₂.1 * (g₁.1 * g₁.1) -
          (f₁ * g₂.1) * (PowerSeries.derivative ℂ g₂.1 * g₁.1) := by ring
    _ = PowerSeries.derivative ℂ f₂ * g₂.1 * (g₁.1 * g₁.1) -
          (f₂ * g₁.1) * (PowerSeries.derivative ℂ g₂.1 * g₁.1) := by rw [hfg]
    _ = (g₁.1 * g₁.1) * (PowerSeries.derivative ℂ f₂ * g₂.1 - f₂ * PowerSeries.derivative ℂ g₂.1) := by ring)
lemma psQuotDerivFun_mk (f : PowerSeries ℂ) (g : nonZeroDivisors (PowerSeries ℂ)) :
  pqDF (Localization.mk f g) =
   Localization.mk (PowerSeries.derivative ℂ f * g.1 - f * PowerSeries.derivative ℂ g.1) (g * g) :=
 Localization.liftOn_mk _ _ f g
lemma psQuotDerivFun_algebraMap (f : PowerSeries ℂ) :
  pqDF (algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) f) =
   algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) (PowerSeries.derivative ℂ f) := by
 change pqDF (Localization.mk f 1) = Localization.mk (PowerSeries.derivative ℂ f) 1
 rw [psQuotDerivFun_mk]
 simp
noncomputable def D_ps : FDeriv (FractionRing (PowerSeries ℂ)) where
 toFun := pqDF
 map_add' x y := by
  refine Localization.induction_on₂ x y fun ⟨f₁,g₁⟩ ⟨f₂,g₂⟩ => ?_
  rw [Localization.add_mk,psQuotDerivFun_mk,psQuotDerivFun_mk,psQuotDerivFun_mk,
   Localization.add_mk,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  refine ⟨1,?_⟩
  simp only [OneMemClass.coe_one,Submonoid.coe_mul,one_mul,map_add,
   Derivation.leibniz (PowerSeries.derivative ℂ),smul_eq_mul]
  ring
 map_mul' x y := by
  refine Localization.induction_on₂ x y fun ⟨f₁,g₁⟩ ⟨f₂,g₂⟩ => ?_
  rw [Localization.mk_mul,psQuotDerivFun_mk,psQuotDerivFun_mk,psQuotDerivFun_mk,
   Localization.mk_mul,Localization.mk_mul,Localization.add_mk,
   Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  refine ⟨1,?_⟩
  simp only [OneMemClass.coe_one,Submonoid.coe_mul,one_mul,
   Derivation.leibniz (PowerSeries.derivative ℂ),smul_eq_mul]
  ring
noncomputable def C_ps : Subfield (FractionRing (PowerSeries ℂ)) :=
 ((algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ))).comp PowerSeries.C).fieldRange
lemma mem_C_ps_iff (x : FractionRing (PowerSeries ℂ)) : x ∈ C_ps ↔ D_ps x = 0 := by
 constructor
 ·
  rintro ⟨c,rfl⟩
  change pqDF (algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ)) (PowerSeries.C c)) = 0
  rw [psQuotDerivFun_algebraMap,PowerSeries.derivative_C,map_zero]
 ·
  intro hDx
  refine Localization.induction_on x (fun ⟨f,g⟩ hDx => ?_) hDx
  change pqDF (Localization.mk f g) = 0 at hDx
  rw [psQuotDerivFun_mk] at hDx
  have hzero : Localization.mk (PowerSeries.derivative ℂ f * g.1 - f * PowerSeries.derivative ℂ g.1) (g * g) =
    Localization.mk 0 1 := hDx.trans (Localization.mk_zero 1).symm
  rw [Localization.mk_eq_mk_iff,Localization.r_iff_exists] at hzero
  rcases hzero with ⟨c,hc⟩
  have hc_ne : c.1 ≠ 0 := nonZeroDivisors.ne_zero c.2
  have hrel : PowerSeries.derivative ℂ f * g.1 = f * PowerSeries.derivative ℂ g.1 := by
   have h0 : PowerSeries.derivative ℂ f * g.1 - f * PowerSeries.derivative ℂ g.1 = 0 :=
    mul_left_cancel₀ hc_ne (by simpa using hc)
   exact sub_eq_zero.1 h0
  by_cases hf0 : f = 0
  ·
   refine ⟨0,?_⟩
   simp only [map_zero]
   rw [hf0];exact (Localization.mk_zero g).symm
  ·
   have hg0 : g.1 ≠ 0 := nonZeroDivisors.ne_zero g.2
   classical
   have hex_f : ∃ n,PowerSeries.coeff n f ≠ 0 := by
    by_contra h;push Not at h;exact hf0 (PowerSeries.ext h)
   have hex_g : ∃ n,PowerSeries.coeff n g.1 ≠ 0 := by
    by_contra h;push Not at h;exact hg0 (PowerSeries.ext h)
   let ord_f := Nat.find hex_f
   let ord_g := Nat.find hex_g
   let k := min ord_f ord_g
   let f₁ : PowerSeries ℂ := PowerSeries.mk fun n => PowerSeries.coeff (n + k) f
   let g₁ : PowerSeries ℂ := PowerSeries.mk fun n => PowerSeries.coeff (n + k) g.1
   have hf_eq : (PowerSeries.X : PowerSeries ℂ) ^ k * f₁ = f := by
    ext n
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · simp [f₁,Nat.sub_add_cancel hle]
    ·
     have hlt : n < ord_f := lt_of_lt_of_le (Nat.lt_of_not_ge hle) (min_le_left _ _)
     by_contra hne;exact Nat.find_min hex_f hlt (Ne.symm hne)
   have hg_eq : (PowerSeries.X : PowerSeries ℂ) ^ k * g₁ = g.1 := by
    ext n
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · simp [g₁,Nat.sub_add_cancel hle]
    ·
     have hlt : n < ord_g := lt_of_lt_of_le (Nat.lt_of_not_ge hle) (min_le_right _ _)
     by_contra hne;exact Nat.find_min hex_g hlt (Ne.symm hne)
   have hrel1 : PowerSeries.derivative ℂ f₁ * g₁ = f₁ * PowerSeries.derivative ℂ g₁ := by
    have hXne : ((PowerSeries.X : PowerSeries ℂ) ^ (2 * k)) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    apply mul_left_cancel₀ hXne
    have hstep := hrel
    rw [← hf_eq,← hg_eq,Derivation.leibniz (PowerSeries.derivative ℂ),
     Derivation.leibniz (PowerSeries.derivative ℂ),smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hstep
    have hpow : (PowerSeries.X : PowerSeries ℂ) ^ (2 * k) =
      (PowerSeries.X : PowerSeries ℂ) ^ k * (PowerSeries.X : PowerSeries ℂ) ^ k := by
     rw [two_mul,pow_add]
    rw [hpow]
    linear_combination hstep
   have hg1_0 : PowerSeries.coeff 0 g₁ ≠ 0 := by
    intro hg1_z
    have hk_lt_g : k < ord_g := by
     have hk_le : k ≤ ord_g := min_le_right _ _
     refine lt_of_le_of_ne hk_le fun heq => ?_
     apply Nat.find_spec hex_g
     dsimp [ord_g] at heq
     rw [← heq];simpa [g₁] using hg1_z
    have hk_eq_f : k = ord_f := by
     have : k = ord_f ∨ k = ord_g := min_choice ord_f ord_g
     omega
    have hf1_0 : PowerSeries.coeff 0 f₁ ≠ 0 := by
     simpa [f₁,hk_eq_f] using Nat.find_spec hex_f
    let m := ord_g - k
    have hm_pos : 1 ≤ m := by omega
    have hg1_min : ∀ n < m,PowerSeries.coeff n g₁ = 0 := fun n hn => by
     simp only [g₁,PowerSeries.coeff_mk]
     by_contra hne;exact Nat.find_min hex_g (by omega) hne
    have hg1_m : PowerSeries.coeff m g₁ ≠ 0 := by
     simp only [g₁,PowerSeries.coeff_mk,show m + k = ord_g by omega]
     exact Nat.find_spec hex_g
    have hc_eq := congrArg (PowerSeries.coeff (m - 1)) hrel1
    rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul] at hc_eq
    have hlhs0 : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (m - 1),
      PowerSeries.coeff ab.1 (PowerSeries.derivative ℂ f₁) * PowerSeries.coeff ab.2 g₁ = 0 :=
     Finset.sum_eq_zero fun ab hab => by
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
      rw [hg1_min ab.2 (by omega),mul_zero]
    have hrhs : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (m - 1),
      PowerSeries.coeff ab.1 f₁ * PowerSeries.coeff ab.2 (PowerSeries.derivative ℂ g₁) =
      PowerSeries.coeff 0 f₁ * ((m : ℂ) * PowerSeries.coeff m g₁) := by
     rw [Finset.sum_eq_single (0,m - 1)]
     ·
      dsimp only
      rw [PowerSeries.coeff_derivative,show m - 1 + 1 = m by omega]
      have hm1 : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by exact_mod_cast Nat.sub_add_cancel hm_pos
      rw [hm1];ring
     ·
      intro ab hab hne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
      have hb_lt : ab.2 + 1 < m := by
       by_contra hge
       apply hne;apply Prod.ext <;> omega
      rw [PowerSeries.coeff_derivative,hg1_min (ab.2 + 1) hb_lt,zero_mul,mul_zero]
     · intro h;exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h
    rw [hlhs0,hrhs] at hc_eq
    have hne_rhs : PowerSeries.coeff 0 f₁ * ((m : ℂ) * PowerSeries.coeff m g₁) ≠ 0 :=
     mul_ne_zero hf1_0 (mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) hg1_m)
    exact hne_rhs hc_eq.symm
   let c₀ : ℂ := PowerSeries.coeff 0 f₁ / PowerSeries.coeff 0 g₁
   let h : PowerSeries ℂ := f₁ - PowerSeries.C c₀ * g₁
   have hh_rel : PowerSeries.derivative ℂ h * g₁ = h * PowerSeries.derivative ℂ g₁ := by
    dsimp [h]
    rw [map_sub,Derivation.leibniz (PowerSeries.derivative ℂ),smul_eq_mul,smul_eq_mul,
     PowerSeries.derivative_C,mul_zero,add_zero]
    linear_combination hrel1
   have hh0 : PowerSeries.coeff 0 h = 0 := by
    simp only [h,map_sub,PowerSeries.coeff_C_mul,c₀,div_mul_cancel₀ _ hg1_0,sub_self]
   have hh_all : ∀ n : ℕ,PowerSeries.coeff n h = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact hh0
      | succ m =>
        have hc_eq := congrArg (PowerSeries.coeff m) hh_rel
        rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul] at hc_eq
        have hrhs0 : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m,
          PowerSeries.coeff ab.1 h * PowerSeries.coeff ab.2 (PowerSeries.derivative ℂ g₁) = 0 :=
         Finset.sum_eq_zero fun ab hab => by
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
          rw [ih ab.1 (by omega),zero_mul]
        have hlhs : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m,
          PowerSeries.coeff ab.1 (PowerSeries.derivative ℂ h) * PowerSeries.coeff ab.2 g₁ =
          ((m + 1 : ℕ) : ℂ) * PowerSeries.coeff (m + 1) h * PowerSeries.coeff 0 g₁ := by
         rw [Finset.sum_eq_single (m,0)]
         · dsimp only;rw [PowerSeries.coeff_derivative];push_cast;ring
         ·
          intro ab hab hne
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
          have ha_lt : ab.1 + 1 < m + 1 := by
           by_contra hge
           apply hne;apply Prod.ext <;> omega
          rw [PowerSeries.coeff_derivative,ih (ab.1 + 1) ha_lt,zero_mul,zero_mul]
         · intro hnot;exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) hnot
        rw [hlhs,hrhs0] at hc_eq
        have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
        exact ((mul_eq_zero.1 ((mul_eq_zero.1 hc_eq).resolve_right hg1_0)).resolve_left hm_ne)
   have hf1_eq : f₁ = PowerSeries.C c₀ * g₁ := sub_eq_zero.1 (PowerSeries.ext hh_all)
   have hf_eq_cg : f = PowerSeries.C c₀ * g.1 := by
    rw [← hf_eq,← hg_eq,hf1_eq];ring
   refine ⟨c₀,?_⟩
   change Localization.mk (PowerSeries.C c₀) 1 = Localization.mk f g
   rw [Localization.mk_eq_mk_iff,Localization.r_iff_exists]
   refine ⟨1,?_⟩
   simp [hf_eq_cg,mul_comm]
lemma ps_deriv_subst_exp (u : PowerSeries ℂ) (hu0 : PowerSeries.constantCoeff u = 0) :
  PowerSeries.derivative ℂ (PowerSeries.subst u (PowerSeries.exp ℂ)) =
   PowerSeries.subst u (PowerSeries.exp ℂ) * PowerSeries.derivative ℂ u := by
 have hhs : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu0
 rw [PowerSeries.derivative_subst hhs,PowerSeries.derivative_exp]
end PowerSeriesFieldDeriv
section ExpLinearPolyAnalytic
noncomputable def eSS {p : ℕ} (j : Fin p) (a : ℂ) : MvPowerSeries (Fin p) ℂ :=
 mvMk fun e =>
  if e = Finsupp.single j (e j) then a ^ (e j) / ((e j).factorial : ℂ) else 0
lemma hasL1Radius_expSingle {p : ℕ} (j : Fin p) (a : ℂ) :
  HL1 1 (Real.exp ‖a‖) (fun z : Fin p → ℂ => Complex.exp (a * z j))
   (eSS j a) := by
 let inj : ℕ → (Fin p →₀ ℕ) := fun k => Finsupp.single j k
 have hinj : Function.Injective inj := fun k₁ k₂ h => by
  have := congrArg (fun f : Fin p →₀ ℕ => f j) h
  simpa [inj] using this
 have hsupp : ∀ e : Fin p →₀ ℕ,e ∉ Set.range inj → MvPowerSeries.coeff e (eSS j a) = 0 := by
  intro e he
  simp only [eSS,coeff_mvMk]
  rw [if_neg]
  intro heq
  exact he ⟨e j,heq.symm⟩
 have hcoeff_inj : ∀ k : ℕ,MvPowerSeries.coeff (inj k) (eSS j a) = a ^ k / (k.factorial : ℂ) := by
  intro k
  simp [eSS,inj]
 have hreal_exp : HasSum (fun k : ℕ => ‖a‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖a‖) := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]
  exact (NormedSpace.expSeries_div_summable (𝔸 := ℝ) ‖a‖).hasSum
 refine ⟨zero_lt_one,(Real.exp_pos _).le,?_,?_,?_⟩
 ·
  have hcomp : Summable (fun k : ℕ => ‖MvPowerSeries.coeff (inj k) (eSS j a)‖ * (1 : ℝ) ^ mdeg (inj k)) := by
   refine hreal_exp.summable.congr fun k => ?_
   rw [hcoeff_inj k,one_pow,mul_one,norm_div,norm_pow,Complex.norm_natCast]
  exact (Function.Injective.summable_iff hinj fun e he => by rw [hsupp e he];simp).1 hcomp
 ·
  have hsum_all : HasSum (fun e : Fin p →₀ ℕ => ‖MvPowerSeries.coeff e (eSS j a)‖ * (1 : ℝ) ^ mdeg e)
    (Real.exp ‖a‖) := by
   have hcomp : HasSum (fun k : ℕ => ‖MvPowerSeries.coeff (inj k) (eSS j a)‖ * (1 : ℝ) ^ mdeg (inj k))
     (Real.exp ‖a‖) := by
    refine hreal_exp.congr_fun fun k => ?_
    rw [hcoeff_inj k,one_pow,mul_one,norm_div,norm_pow,Complex.norm_natCast]
   exact (Function.Injective.hasSum_iff hinj fun e he => by rw [hsupp e he];simp).1 hcomp
  exact hsum_all.tsum_eq.le
 ·
  intro z _
  have hcexp : HasSum (fun k : ℕ => (a * z j) ^ k / (k.factorial : ℂ)) (Complex.exp (a * z j)) := by
   rw [Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)]
   exact (NormedSpace.expSeries_div_summable (𝔸 := ℂ) (a * z j)).hasSum
  have hcomp : HasSum (fun k : ℕ => MvPowerSeries.coeff (inj k) (eSS j a) *
    ∏ i : Fin p,z i ^ (inj k) i) (Complex.exp (a * z j)) := by
   refine hcexp.congr_fun fun k => ?_
   rw [hcoeff_inj k]
   have hprod : (∏ i : Fin p,z i ^ (inj k) i) = z j ^ k := by
    rw [Finset.prod_eq_single j]
    · simp [inj]
    · intro i _ hij;simp [inj,Finsupp.single_eq_of_ne hij]
    · intro h;exact absurd (Finset.mem_univ j) h
   rw [hprod,mul_pow,div_mul_eq_mul_div]
  exact (Function.Injective.hasSum_iff hinj fun e he => by rw [hsupp e he,zero_mul]).1 hcomp
lemma polyAnalytic_exp_linear {p : ℕ} (a : Fin p → ℂ) :
  PAn (fun z : Fin p → ℂ => Complex.exp (∑ j : Fin p,a j * z j))
   (∏ j : Fin p,eSS j (a j)) := by
 have hprod : PAn (fun z : Fin p → ℂ => ∏ j : Fin p,Complex.exp (a j * z j))
   (∏ j : Fin p,eSS j (a j)) :=
  PAn.finset_prod Finset.univ fun j _ => (hasL1Radius_expSingle j (a j)).polyAnalytic
 have hfun : (fun z : Fin p → ℂ => ∏ j : Fin p,Complex.exp (a j * z j)) =
   fun z : Fin p → ℂ => Complex.exp (∑ j : Fin p,a j * z j) := by
  ext z;exact (Complex.exp_sum Finset.univ (fun j => a j * z j)).symm
 rwa [hfun] at hprod
lemma mvSubst_expSingleSeries {p : ℕ} (j : Fin p) (a : ℂ) (η : Fin p → PowerSeries ℂ)
  (hη0 : ∀ i,PowerSeries.constantCoeff (η i) = 0) :
  MvPowerSeries.subst η (eSS j a) =
   PowerSeries.subst (PowerSeries.C a * η j) (PowerSeries.exp ℂ) := by
 have hhs_η : MvPowerSeries.HasSubst η :=
  MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i => by
   have h0 : MvPowerSeries.constantCoeff (η i) = 0 := hη0 i
   rw [h0];exact IsNilpotent.zero
 have hhs_j : PowerSeries.HasSubst (PowerSeries.C a * η j) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (by
   have h0 : MvPowerSeries.constantCoeff (η j) = 0 := hη0 j
   rw [map_mul,h0,mul_zero])
 have hhs_1 : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.C a * MvPowerSeries.X j : MvPowerSeries (Fin p) ℂ)) :=
  MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun _ => by
   simp [MvPowerSeries.constantCoeff_X]
 have hexp_eq : eSS j a =
   MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.C a * MvPowerSeries.X j : MvPowerSeries (Fin p) ℂ))
    (PowerSeries.exp ℂ) := by
  ext e
  rw [MvPowerSeries.coeff_subst hhs_1 (PowerSeries.exp ℂ) e]
  simp only [eSS,coeff_mvMk]
  have hpow_single : ∀ k : ℕ,
    ((Finsupp.single () k).prod fun _ n => (MvPowerSeries.C a * MvPowerSeries.X j : MvPowerSeries (Fin p) ℂ) ^ n) =
     MvPowerSeries.monomial (Finsupp.single j k) (a ^ k) := by
   intro k
   rw [Finsupp.prod_single_index (h := fun _ n => (MvPowerSeries.C a * MvPowerSeries.X j : MvPowerSeries (Fin p) ℂ) ^ n)
     (pow_zero _),
    mul_pow,← map_pow MvPowerSeries.C,mvX_pow_eq_monomial]
   ext e'
   rw [MvPowerSeries.coeff_C_mul,MvPowerSeries.coeff_monomial,MvPowerSeries.coeff_monomial]
   split_ifs <;> simp
  have hunit : ∀ d : Unit →₀ ℕ,d = Finsupp.single () (d ()) := fun d => by
   ext;simp
  by_cases he : e = Finsupp.single j (e j)
  ·
   rw [if_pos he]
   symm
   rw [finsum_eq_single (a := Finsupp.single () (e j))]
   ·
    rw [hpow_single (e j),MvPowerSeries.coeff_monomial,if_pos he,smul_eq_mul]
    have hexp_c : MvPowerSeries.coeff (Finsupp.single () (e j)) (PowerSeries.exp ℂ) =
      ((e j).factorial : ℂ)⁻¹ := by
     change PowerSeries.coeff (e j) (PowerSeries.exp ℂ) = _
     rw [PowerSeries.coeff_exp];simp
    rw [hexp_c];ring
   ·
    intro d hd
    rw [hunit d,hpow_single (d ()),MvPowerSeries.coeff_monomial,if_neg,smul_zero]
    intro hEq;apply hd
    have hj_eq : d () = e j := by
     have := congrArg (fun f : Fin p →₀ ℕ => f j) hEq
     simpa using this.symm
    rw [hunit d,hj_eq]
  ·
   rw [if_neg he]
   symm
   refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
   rw [hunit d,hpow_single (d ()),MvPowerSeries.coeff_monomial,if_neg,smul_zero]
   intro hEq;apply he
   have hj_eq : d () = e j := by
    have := congrArg (fun f : Fin p →₀ ℕ => f j) hEq
    simpa using this.symm
   exact hEq.trans (by rw [hj_eq])
 rw [hexp_eq]
 have hcomp := congrFun (MvPowerSeries.subst_comp_subst hhs_1 hhs_η) (PowerSeries.exp ℂ)
 simp only [Function.comp_apply] at hcomp
 rw [hcomp]
 change MvPowerSeries.subst (fun _ : Unit => MvPowerSeries.subst η (MvPowerSeries.C a * MvPowerSeries.X j))
   (PowerSeries.exp ℂ) =
  MvPowerSeries.subst (fun _ : Unit => PowerSeries.C a * η j) (PowerSeries.exp ℂ)
 congr 1;funext _
 rw [← MvPowerSeries.substAlgHom_apply hhs_η,map_mul,
  MvPowerSeries.substAlgHom_apply,MvPowerSeries.substAlgHom_apply,
  MvPowerSeries.subst_C,MvPowerSeries.subst_X hhs_η]
 rfl
end ExpLinearPolyAnalytic
section CriticalPointsAndMain
def CritSet {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) : Set (EuclideanSpace ℝ (Fin p)) :=
 {y | ∀ k : Fin p,∑ i : Fin n,Real.exp (-‖y - x i‖ ^ 2) * (y k - x i k) = 0}
lemma isLocalMax_mem_critSet {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
  {y : EuclideanSpace ℝ (Fin p)} (hmax : IsLocalMax (OMA.S_mo_440308.gaussSum x) y) :
  y ∈ CritSet x := by
 intro k
 let e_k : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single k (1 : ℝ)
 let γ : ℝ → EuclideanSpace ℝ (Fin p) := fun t => y + t • e_k
 have hγ0 : γ 0 = y := by simp [γ]
 have hγ_cont : ContinuousAt γ 0 :=
  (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
 have hmax_1d : IsLocalMax (fun t : ℝ => OMA.S_mo_440308.gaussSum x (γ t)) 0 := by
  have hmax0 : IsLocalMax (OMA.S_mo_440308.gaussSum x) (γ 0) := hγ0.symm ▸ hmax
  exact hmax0.comp_tendsto hγ_cont.tendsto
 have hterm_deriv : ∀ i : Fin n,
   HasDerivAt (fun t : ℝ => Real.exp (-‖γ t - x i‖ ^ 2))
    (Real.exp (-‖y - x i‖ ^ 2) * (-2 * (y k - x i k))) 0 := by
  intro i
  have hnorm_sq : ∀ t : ℝ,‖γ t - x i‖ ^ 2 = ‖y - x i‖ ^ 2 + 2 * (y k - x i k) * t + t ^ 2 := by
   intro t
   rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
   have hcoord : ∀ j : Fin p,‖(γ t - x i) j‖ ^ 2 =
     ‖(y - x i) j‖ ^ 2 + if j = k then 2 * (y k - x i k) * t + t ^ 2 else 0 := by
    intro j
    simp only [Real.norm_eq_abs,sq_abs,γ,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,
     smul_eq_mul,e_k,PiLp.single_apply]
    by_cases hjk : j = k
    · subst hjk;simp;ring
    · simp [hjk]
   simp_rw [hcoord,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ]
   simp only [↓reduceIte]
   ring
  have hfun : (fun t : ℝ => Real.exp (-‖γ t - x i‖ ^ 2)) =
    fun t : ℝ => Real.exp (-(‖y - x i‖ ^ 2 + 2 * (y k - x i k) * t + t ^ 2)) := by
   ext t;rw [hnorm_sq t]
  rw [hfun]
  have hpoly : HasDerivAt (fun t : ℝ => -(‖y - x i‖ ^ 2 + 2 * (y k - x i k) * t + t ^ 2))
    (-2 * (y k - x i k)) 0 := by
   have h1 : HasDerivAt (fun t : ℝ => 2 * (y k - x i k) * t) (2 * (y k - x i k)) 0 := by
    simpa [mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (2 * (y k - x i k))
   have h2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ))
   have h3 : HasDerivAt (fun t : ℝ => ‖y - x i‖ ^ 2 + 2 * (y k - x i k) * t + t ^ 2)
     (2 * (y k - x i k)) 0 := by
    have := ((hasDerivAt_const (0 : ℝ) (‖y - x i‖ ^ 2)).fun_add h1).fun_add h2
    simpa [zero_add,add_zero] using this
   have hval : -(2 * (y k - x i k)) = -2 * (y k - x i k) := by ring
   exact hval ▸ h3.fun_neg
  simpa using hpoly.exp
 have hsum_deriv : HasDerivAt (fun t : ℝ => OMA.S_mo_440308.gaussSum x (γ t))
   (∑ i : Fin n,Real.exp (-‖y - x i‖ ^ 2) * (-2 * (y k - x i k))) 0 := by
  exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm_deriv i
 have h0 := hmax_1d.hasDerivAt_eq_zero hsum_deriv
 have hfact : (∑ i : Fin n,Real.exp (-‖y - x i‖ ^ 2) * (-2 * (y k - x i k))) =
   (-2 : ℝ) * ∑ i : Fin n,Real.exp (-‖y - x i‖ ^ 2) * (y k - x i k) := by
  rw [Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => by ring
 rw [hfact] at h0
 exact (mul_eq_zero.1 h0).resolve_left (by norm_num)
lemma isCompact_critSet {p n : ℕ} (hn : 1 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin p)) :
  IsCompact (CritSet x) := by
 have hclosed : IsClosed (CritSet x) := by
  have heq : CritSet x = ⋂ k : Fin p,
    {y : EuclideanSpace ℝ (Fin p) | ∑ i : Fin n,Real.exp (-‖y - x i‖ ^ 2) * (y k - x i k) = 0} := by
   ext y;simp [CritSet]
  rw [heq]
  refine isClosed_iInter fun k => isClosed_eq ?_ continuous_const
  refine continuous_finsetSum _ fun i _ => ?_
  have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin p) => Real.exp (-‖y - x i‖ ^ 2)) :=
   Real.continuous_exp.comp (((continuous_id.sub continuous_const).norm.pow 2).neg)
  have h2 : Continuous (fun y : EuclideanSpace ℝ (Fin p) => y k - x i k) :=
   (EuclideanSpace.proj k).continuous.sub continuous_const
  exact h1.mul h2
 let R : ℝ := ∑ i : Fin n,‖x i‖
 have hsub : CritSet x ⊆ Metric.closedBall 0 R := by
  intro y hy
  rw [Metric.mem_closedBall,dist_zero_right]
  let w : Fin n → ℝ := fun i => Real.exp (-‖y - x i‖ ^ 2)
  have hw_pos : ∀ i : Fin n,0 < w i := fun i => Real.exp_pos _
  have hW_pos : 0 < ∑ i : Fin n,w i :=
   Finset.sum_pos (fun i _ => hw_pos i) ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have hvec : (∑ i : Fin n,w i) • y = ∑ i : Fin n,w i • x i := by
   ext k
   have hk := hy k
   have hrew : (∑ i : Fin n,w i * (y k - x i k)) = (∑ i : Fin n,w i) * y k - ∑ i : Fin n,w i * x i k := by
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
   have heq_k : (∑ i : Fin n,w i) * y k = ∑ i : Fin n,w i * x i k := sub_eq_zero.1 (hrew.symm.trans hk)
   simpa [PiLp.smul_apply,smul_eq_mul,Finset.sum_apply] using heq_k
  have hnorm_eq : (∑ i : Fin n,w i) * ‖y‖ ≤ (∑ i : Fin n,w i) * R := by
   have h1 : (∑ i : Fin n,w i) * ‖y‖ = ‖(∑ i : Fin n,w i) • y‖ := by
    rw [norm_smul,Real.norm_of_nonneg hW_pos.le]
   rw [h1,hvec]
   calc ‖∑ i : Fin n,w i • x i‖
       ≤ ∑ i : Fin n,‖w i • x i‖ := norm_sum_le _ _
     _ = ∑ i : Fin n,w i * ‖x i‖ := Finset.sum_congr rfl fun i _ => by
         rw [norm_smul,Real.norm_of_nonneg (hw_pos i).le]
     _ ≤ ∑ i : Fin n,w i * R := by
         refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw_pos i).le
         exact Finset.single_le_sum (fun j _ => norm_nonneg (x j)) (Finset.mem_univ i)
     _ = (∑ i : Fin n,w i) * R := (Finset.sum_mul _ _ _).symm
  exact le_of_mul_le_mul_left hnorm_eq hW_pos
 exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) R).of_isClosed_subset hclosed hsub
theorem critSet_finite {p n : ℕ} (hn : 1 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin p)) :
  (CritSet x).Finite := by
 classical
 by_contra hinf
 have hcomp := isCompact_critSet hn x
 rcases Set.Infinite.exists_accPt_of_subset_isCompact hinf hcomp Set.Subset.rfl with ⟨y_star,hy_star,hacc⟩
 rw [accPt_iff_frequently_nhdsNE] at hacc
 have hex_seq : ∀ r : ℕ,∃ y : EuclideanSpace ℝ (Fin p),
   y ∈ CritSet x ∧ y ≠ y_star ∧ dist y y_star < 1 / ((r + 1 : ℕ) : ℝ) := by
  intro r
  have hmem : Metric.ball y_star (1 / ((r + 1 : ℕ) : ℝ)) ∈ nhds y_star :=
   Metric.ball_mem_nhds y_star (by positivity)
  have hfreq2 := hacc.and_eventually (nhdsWithin_le_nhds hmem)
  rcases (hfreq2.and_eventually (eventually_nhdsWithin_of_forall fun _ h => h)).exists with
   ⟨y,⟨hy_crit,hy_ball⟩,hy_ne⟩
  exact ⟨y,hy_crit,by simpa [Set.mem_compl_iff,Set.mem_singleton_iff] using hy_ne,
   Metric.mem_ball.1 hy_ball⟩
 choose y_seq hy_crit hy_ne hy_dist using hex_seq
 let z : ℕ → Fin p → ℂ := fun r k => ((y_seq r k - y_star k : ℝ) : ℂ)
 have hz_lim : Filter.Tendsto z Filter.atTop (nhds 0) := by
  rw [tendsto_pi_nhds]
  intro k
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exists_nat_one_div_lt hε with ⟨N,hN⟩
  refine ⟨N,fun r hr => ?_⟩
  rw [Pi.zero_apply,dist_zero_right]
  have h1 : ‖z r k‖ = |y_seq r k - y_star k| := by
   dsimp only [z];rw [Complex.norm_real,Real.norm_eq_abs]
  have h2 : |y_seq r k - y_star k| ≤ ‖y_seq r - y_star‖ := by
   simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y_seq r - y_star) k
  have h3 : ‖y_seq r - y_star‖ < 1 / ((r + 1 : ℕ) : ℝ) := by
   simpa [dist_eq_norm] using hy_dist r
  have h4 : 1 / ((r + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) :=
   one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hr)
  have hN' : 1 / ((N + 1 : ℕ) : ℝ) < ε := by push_cast;exact hN
  linarith
 have hz_ne : ∀ r : ℕ,z r ≠ 0 := fun r h0 => by
  apply hy_ne r
  ext k
  have hk := congrFun h0 k
  have hreal : y_seq r k - y_star k = 0 := Complex.ofReal_eq_zero.1 hk
  linarith
 let b : Fin n → ℝ := fun i => Real.exp (-‖x i‖ ^ 2 + 2 * ∑ j : Fin p,y_star j * x i j)
 have hb_pos : ∀ i : Fin n,0 < b i := fun i => Real.exp_pos _
 let a_c : Fin n → Fin p → ℂ := fun i j => ((2 * x i j : ℝ) : ℂ)
 let Φ : Fin p → (Fin p → ℂ) → ℂ := fun k v =>
  ∑ i : Fin n,(b i : ℂ) * Complex.exp (∑ j : Fin p,a_c i j * v j) *
   (((y_star k - x i k : ℝ) : ℂ) + v k)
 let F_crit : Fin p → MvPowerSeries (Fin p) ℂ := fun k =>
  ∑ i : Fin n,MvPowerSeries.C (b i : ℂ) * (∏ j : Fin p,eSS j (a_c i j)) *
   (MvPowerSeries.C ((y_star k - x i k : ℝ) : ℂ) + MvPowerSeries.X k)
 have hΦ_poly : ∀ k : Fin p,PAn (Φ k) (F_crit k) := fun k => by
  refine PAn.finset_sum Finset.univ fun i _ => ?_
  have h1 := (polyAnalytic_exp_linear (a_c i)).smul (b i : ℂ)
  have h2 := (PAn.const (p := p) ((y_star k - x i k : ℝ) : ℂ)).add
   ⟨1,1,HL1.var zero_lt_one k⟩
  exact h1.mul h2
 have hΦ_zero : ∀ k r,Φ k (z r) = 0 := by
  intro k r
  have hcrit := hy_crit r k
  have hexp_split : ∀ i : Fin n,
    Real.exp (‖y_seq r‖ ^ 2) * Real.exp (-‖y_seq r - x i‖ ^ 2) =
     b i * Real.exp (∑ j : Fin p,(2 * x i j) * (y_seq r j - y_star j)) := by
   intro i
   rw [← Real.exp_add,← Real.exp_add]
   congr 1
   have hnorm : ‖y_seq r - x i‖ ^ 2 = ‖y_seq r‖ ^ 2 - 2 * ∑ j : Fin p,y_seq r j * x i j + ‖x i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
    have hsq : ∀ j : Fin p,(y_seq r j - x i j) ^ 2 =
      y_seq r j ^ 2 - 2 * (y_seq r j * x i j) + x i j ^ 2 := fun j => by ring
    simp_rw [hsq,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
   rw [hnorm]
   have hlin : ∑ j : Fin p,(2 * x i j) * (y_seq r j - y_star j) =
     2 * ∑ j : Fin p,y_seq r j * x i j - 2 * ∑ j : Fin p,y_star j * x i j := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
   rw [hlin];ring
  have hreal0 : ∑ i : Fin n,b i * Real.exp (∑ j : Fin p,(2 * x i j) * (y_seq r j - y_star j)) *
    ((y_star k - x i k) + (y_seq r k - y_star k)) = 0 := by
   have hmul := congrArg (fun t => Real.exp (‖y_seq r‖ ^ 2) * t) hcrit
   rw [mul_zero,Finset.mul_sum] at hmul
   rw [← hmul]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [← mul_assoc,hexp_split i]
   congr 1;ring
  have hcast := congrArg Complex.ofReal hreal0
  rw [Complex.ofReal_zero,Complex.ofReal_sum] at hcast
  rw [← hcast]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_exp,Complex.ofReal_sum,
   a_c,z]
 rcases wCSel Φ F_crit hΦ_poly z hz_lim hz_ne hΦ_zero with
  ⟨η,hη0,⟨j₀,hj₀_ne⟩,hη_kill⟩
 have hhs_η : MvPowerSeries.HasSubst η :=
  MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i => by
   have h0 : MvPowerSeries.constantCoeff (η i) = 0 := hη0 i
   rw [h0];exact IsNilpotent.zero
 let L := FractionRing (PowerSeries ℂ)
 let ι : PowerSeries ℂ →+* L := algebraMap (PowerSeries ℂ) L
 have : CharZero L := ⟨fun m n h => by
  have h1 : (m : PowerSeries ℂ) = (n : PowerSeries ℂ) :=
   IsFractionRing.injective (PowerSeries ℂ) L (by simpa only [map_natCast] using h)
  have h2 := congrArg PowerSeries.constantCoeff h1
  simp only [map_natCast] at h2
  exact Nat.cast_injective h2⟩
 let u_ps : Fin n → PowerSeries ℂ := fun i => ∑ j : Fin p,PowerSeries.C (a_c i j) * η j
 let w_ps : Fin n → PowerSeries ℂ := fun i =>
  PowerSeries.C (b i : ℂ) * ∏ j : Fin p,PowerSeries.subst (PowerSeries.C (a_c i j) * η j) (PowerSeries.exp ℂ)
 let u : Fin n → L := fun i => ι (u_ps i)
 let w : Fin n → L := fun i => ι (w_ps i)
 have hw_c0 : ∀ i : Fin n,PowerSeries.constantCoeff (w_ps i) = (b i : ℂ) := by
  intro i
  dsimp [w_ps]
  rw [map_mul,PowerSeries.constantCoeff_C,map_prod]
  have hprod1 : (∏ j : Fin p,PowerSeries.constantCoeff
    (PowerSeries.subst (PowerSeries.C (a_c i j) * η j) (PowerSeries.exp ℂ))) = 1 := by
   refine Finset.prod_eq_one fun j _ => ?_
   have hhs_j : MvPowerSeries.HasSubst (fun _ : Unit => PowerSeries.C (a_c i j) * η j) :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun _ => by
     have h0 : MvPowerSeries.constantCoeff (η j) = 0 := hη0 j
     rw [map_mul,h0,mul_zero];exact IsNilpotent.zero
   change MvPowerSeries.coeff (0 : Unit →₀ ℕ)
     (MvPowerSeries.subst (fun _ : Unit => PowerSeries.C (a_c i j) * η j) (PowerSeries.exp ℂ)) = 1
   rw [MvPowerSeries.coeff_subst hhs_j,finsum_eq_single (a := (0 : Unit →₀ ℕ))]
   ·
    simp only [Finsupp.prod_zero_index,MvPowerSeries.coeff_zero_eq_constantCoeff,map_one,
     smul_eq_mul,mul_one]
    change PowerSeries.constantCoeff (PowerSeries.exp ℂ) = 1
    rw [PowerSeries.constantCoeff_exp]
   ·
    intro d hd
    have hunit : d = Finsupp.single () (d ()) := by ext;simp
    have hd_pos : d () ≠ 0 := fun h0 => hd (by rw [hunit,h0,Finsupp.single_zero])
    rw [hunit,Finsupp.prod_single_index (h := fun _ n => (PowerSeries.C (a_c i j) * η j) ^ n) (pow_zero _),
     MvPowerSeries.coeff_zero_eq_constantCoeff]
    have hcpow : MvPowerSeries.constantCoeff ((PowerSeries.C (a_c i j) * η j) ^ d ()) =
      (MvPowerSeries.constantCoeff (PowerSeries.C (a_c i j) * η j)) ^ d () :=
     map_pow MvPowerSeries.constantCoeff _ _
    have ha0 : MvPowerSeries.constantCoeff (PowerSeries.C (a_c i j) * η j) = 0 := by
     have h0 : MvPowerSeries.constantCoeff (η j) = 0 := hη0 j
     rw [map_mul,h0,mul_zero]
    rw [hcpow,ha0,zero_pow hd_pos,smul_zero]
  rw [hprod1,mul_one]
 have hw_ne : ∀ i : Fin n,w i ≠ 0 := fun i h0 => by
  have hwps0 : w_ps i = 0 := IsFractionRing.injective (PowerSeries ℂ) L (by simpa [w,ι] using h0)
  have hc0 := congrArg PowerSeries.constantCoeff hwps0
  rw [hw_c0 i,map_zero] at hc0
  exact (hb_pos i).ne' (Complex.ofReal_eq_zero.1 hc0)
 have hsum_w_ne : (∑ i : Fin n,w i) ≠ 0 := by
  intro h0
  have hps0 : (∑ i : Fin n,w_ps i) = 0 :=
   IsFractionRing.injective (PowerSeries ℂ) L (by simpa [w,ι,map_sum] using h0)
  have hc0 := congrArg PowerSeries.constantCoeff hps0
  rw [map_sum,map_zero] at hc0
  simp_rw [hw_c0] at hc0
  rw [← Complex.ofReal_sum] at hc0
  have hpos : 0 < ∑ i : Fin n,b i :=
   Finset.sum_pos (fun i _ => hb_pos i) ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  exact hpos.ne' (Complex.ofReal_eq_zero.1 hc0)
 have hlog_all : ∀ i : Fin n,D_ps (w i) = w i * D_ps (u i) := by
  intro i
  change pqDF (ι (w_ps i)) = ι (w_ps i) * pqDF (ι (u_ps i))
  rw [psQuotDerivFun_algebraMap,psQuotDerivFun_algebraMap,← map_mul]
  congr 1
  dsimp [w_ps,u_ps]
  rw [Derivation.leibniz (PowerSeries.derivative ℂ),smul_eq_mul,smul_eq_mul,
   PowerSeries.derivative_C,mul_zero,add_zero]
  have hprod_deriv : ∀ (s : Finset (Fin p)),
    PowerSeries.derivative ℂ (∏ j ∈ s,PowerSeries.subst (PowerSeries.C (a_c i j) * η j) (PowerSeries.exp ℂ)) =
     (∏ j ∈ s,PowerSeries.subst (PowerSeries.C (a_c i j) * η j) (PowerSeries.exp ℂ)) *
      PowerSeries.derivative ℂ (∑ j ∈ s,PowerSeries.C (a_c i j) * η j) := by
   intro s
   induction s using Finset.induction_on with
   | empty => simp
   | insert j s hj ih =>
     rw [Finset.prod_insert hj,Finset.sum_insert hj,Derivation.leibniz (PowerSeries.derivative ℂ),
      smul_eq_mul,smul_eq_mul,map_add,ps_deriv_subst_exp _ (by rw [map_mul,hη0 j,mul_zero]),ih]
     ring
  rw [hprod_deriv Finset.univ];ring
 have hη_in_w : ∀ k : Fin p,ι (η k) ∈ sfA C_ps (Set.range w) := by
  intro k
  have hk0 := hη_kill k
  dsimp [F_crit] at hk0
  rw [← MvPowerSeries.substAlgHom_apply hhs_η,map_sum] at hk0
  have hterm : ∀ i : Fin n,
    MvPowerSeries.substAlgHom hhs_η (MvPowerSeries.C (b i : ℂ) * (∏ j : Fin p,eSS j (a_c i j)) *
     (MvPowerSeries.C ((y_star k - x i k : ℝ) : ℂ) + MvPowerSeries.X k)) =
     w_ps i * (PowerSeries.C ((y_star k - x i k : ℝ) : ℂ) + η k) := fun i => by
   rw [map_mul,map_mul,map_add,map_prod,
    MvPowerSeries.substAlgHom_apply,MvPowerSeries.substAlgHom_apply,MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.subst_C,MvPowerSeries.subst_C,MvPowerSeries.subst_X hhs_η]
   congr 1
   dsimp [w_ps]
   congr 1
   refine Finset.prod_congr rfl fun j _ => ?_
   rw [MvPowerSeries.substAlgHom_apply]
   exact mvSubst_expSingleSeries j (a_c i j) η hη0
  simp_rw [hterm] at hk0
  have hkL := congrArg ι hk0
  rw [map_sum,map_zero] at hkL
  have hlin : (∑ i : Fin n,w i) * ι (η k) =
    ∑ i : Fin n,ι (PowerSeries.C ((x i k - y_star k : ℝ) : ℂ)) * w i := by
   have h1 : ∑ i : Fin n,ι (w_ps i * (PowerSeries.C ((y_star k - x i k : ℝ) : ℂ) + η k)) =
     (∑ i : Fin n,w i) * ι (η k) -
      ∑ i : Fin n,ι (PowerSeries.C ((x i k - y_star k : ℝ) : ℂ)) * w i := by
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,map_add]
    have hneg : ι (PowerSeries.C ((y_star k - x i k : ℝ) : ℂ)) =
      -ι (PowerSeries.C ((x i k - y_star k : ℝ) : ℂ)) := by
     rw [← map_neg,← map_neg];congr 2;push_cast;ring
    rw [hneg];dsimp [w];ring
   exact sub_eq_zero.1 (h1.symm.trans hkL)
  have hsol : ι (η k) = (∑ i : Fin n,ι (PowerSeries.C ((x i k - y_star k : ℝ) : ℂ)) * w i) /
    (∑ i : Fin n,w i) := eq_div_of_mul_eq hsum_w_ne (by rw [mul_comm];exact hlin)
  rw [hsol]
  refine div_mem (sum_mem fun i _ => mul_mem ?_ (sub_sfA C_ps _ ⟨i,rfl⟩))
   (sum_mem fun i _ => sub_sfA C_ps _ ⟨i,rfl⟩)
  exact le_sfA C_ps _ ⟨((x i k - y_star k : ℝ) : ℂ),rfl⟩
 have hu_in_w : ∀ i : Fin n,u i ∈ sfA C_ps (Set.range w) := fun i => by
  dsimp [u,u_ps]
  rw [map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_mul]
  exact mul_mem (le_sfA C_ps _ ⟨a_c i j,rfl⟩) (hη_in_w j)
 let IndSet : Finset (Fin n) → Prop := fun S =>
  ∀ q : S → ℚ,(∑ i : S,(q i : L) * u i.1) ∈ C_ps → ∀ i : S,q i = 0
 have hex_max : ∃ I : Finset (Fin n),IndSet I ∧ ∀ S : Finset (Fin n),IndSet S → S.card ≤ I.card := by
  let valid : Finset (Finset (Fin n)) := Finset.univ.filter IndSet
  have hvalid_ne : valid.Nonempty := ⟨∅,Finset.mem_filter.2 ⟨Finset.mem_univ _,fun q _ i => (Finset.notMem_empty i.1 i.2).elim⟩⟩
  rcases Finset.exists_max_image valid Finset.card hvalid_ne with ⟨I,hI_mem,hI_max⟩
  exact ⟨I,(Finset.mem_filter.1 hI_mem).2,fun S hS => hI_max S (Finset.mem_filter.2 ⟨Finset.mem_univ _,hS⟩)⟩
 rcases hex_max with ⟨I,hI_ind,hI_max⟩
 have hI_pos : 1 ≤ I.card := by
  by_contra h0
  have hI0 : I = ∅ := Finset.card_eq_zero.1 (by omega)
  have hu_C : ∀ i : Fin n,u i ∈ C_ps := by
   intro i
   by_contra hnot
   have hsing : IndSet {i} := by
    intro q hq x
    have hx : x = ⟨i,Finset.mem_singleton_self i⟩ := Subtype.ext (Finset.mem_singleton.1 x.2)
    rw [hx]
    by_contra hqne
    have hsum_eq : (∑ y : ({i} : Finset (Fin n)),(q y : L) * u y.1) = (q ⟨i,Finset.mem_singleton_self i⟩ : L) * u i := by
     have hdef : (default : ({i} : Finset (Fin n))) = ⟨i,Finset.mem_singleton_self i⟩ :=
      Subtype.ext (Finset.mem_singleton.1 (default : ({i} : Finset (Fin n))).2)
     rw [Fintype.sum_unique,hdef]
    rw [hsum_eq] at hq
    have hqinv : ((q ⟨i,Finset.mem_singleton_self i⟩ : L)⁻¹) ∈ C_ps := by
     refine ⟨(q ⟨i,Finset.mem_singleton_self i⟩ : ℂ)⁻¹,?_⟩
     simp
    have hui : u i ∈ C_ps := by
     have hmul := mul_mem hqinv hq
     have hne : (q ⟨i,Finset.mem_singleton_self i⟩ : L) ≠ 0 := Rat.cast_ne_zero.2 hqne
     rwa [← mul_assoc,inv_mul_cancel₀ hne,one_mul] at hmul
    exact hnot hui
   have hle := hI_max {i} hsing
   rw [hI0,Finset.card_empty,Finset.card_singleton] at hle
   omega
  have hw_C : ∀ i : Fin n,w i ∈ C_ps := fun i => by
   rw [mem_C_ps_iff,hlog_all i,(mem_C_ps_iff _).1 (hu_C i),mul_zero]
  have hsub_C : sfA C_ps (Set.range w) ≤ C_ps := by
   rw [sfA_le]
   refine ⟨le_rfl,?_⟩
   rintro _ ⟨i,rfl⟩;exact hw_C i
  have hη_C : ι (η j₀) ∈ C_ps := hsub_C (hη_in_w j₀)
  have hD0 : D_ps (ι (η j₀)) = 0 := (mem_C_ps_iff _).1 hη_C
  change pqDF (ι (η j₀)) = 0 at hD0
  rw [psQuotDerivFun_algebraMap] at hD0
  have hd_ps0 : PowerSeries.derivative ℂ (η j₀) = 0 :=
   IsFractionRing.injective (PowerSeries ℂ) L (by simpa [ι] using hD0)
  apply hj₀_ne
  ext m
  cases m with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff,hη0 j₀,map_zero]
  | succ k =>
    have hc := congrArg (PowerSeries.coeff k) hd_ps0
    rw [PowerSeries.coeff_derivative,map_zero] at hc
    exact (mul_eq_zero.1 hc).resolve_right (by exact_mod_cast Nat.succ_ne_zero k)
 let s := I.card
 let eI : Fin s ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
 let α : Fin s → L := fun j => u (eI j).1
 let β : Fin s → L := fun j => w (eI j).1
 have hQind : ∀ q : Fin s → ℚ,(∑ j : Fin s,(q j : L) * α j) ∈ C_ps → ∀ j : Fin s,q j = 0 := by
  intro q hq j
  let q' : I → ℚ := fun x => q (eI.symm x)
  have hsum : (∑ x : I,(q' x : L) * u x.1) = ∑ j : Fin s,(q j : L) * α j := by
   rw [← Fintype.sum_equiv eI (fun j => (q j : L) * α j) (fun x => (q' x : L) * u x.1)
    (fun j => by simp [q',α])]
  have h0 := hI_ind q' (hsum.symm ▸ hq) (eI j)
  simpa [q'] using h0
 let M_β := sfA C_ps (Set.range β)
 have hw_alg : ∀ i : Fin n,IAg M_β (w i) := by
  intro i
  by_cases hi : i ∈ I
  · refine iAg_mem (sub_sfA C_ps _ ⟨eI.symm ⟨i,hi⟩,by simp [β]⟩)
  ·
   have hdep : ¬ IndSet (insert i I) := fun hind => by
    have hle := hI_max (insert i I) hind
    rw [Finset.card_insert_of_notMem hi] at hle
    omega
   dsimp [IndSet] at hdep
   push Not at hdep
   rcases hdep with ⟨q,hq_C,x₀,hqx₀⟩
   have hqi_ne : q ⟨i,Finset.mem_insert_self i I⟩ ≠ 0 := by
    intro hqi0
    have hsum_I : (∑ y : I,(q ⟨y.1,Finset.mem_insert_of_mem y.2⟩ : L) * u y.1) =
      ∑ y : (insert i I : Finset (Fin n)),(q y : L) * u y.1 := by
     let eIns : (insert i I : Finset (Fin n)) ≃ Unit ⊕ I :=
      {
       toFun := fun y => if hy : y.1 = i then Sum.inl () else
        Sum.inr ⟨y.1,(Finset.mem_insert.1 y.2).resolve_left hy⟩
       invFun := fun s => match s with
        | Sum.inl () => ⟨i,Finset.mem_insert_self i I⟩
        | Sum.inr y => ⟨y.1,Finset.mem_insert_of_mem y.2⟩
       left_inv := fun y => by
        dsimp;split_ifs with hy
        · exact Subtype.ext hy.symm
        · rfl
       right_inv := fun s => by
        cases s with
        | inl u => cases u;simp
        | inr y =>
          have hyi : y.1 ≠ i := fun h => hi (h ▸ y.2)
          simp [hyi] }
     symm
     rw [Fintype.sum_equiv eIns _ (fun s => match s with
      | Sum.inl () => (q ⟨i,Finset.mem_insert_self i I⟩ : L) * u i
      | Sum.inr y => (q ⟨y.1,Finset.mem_insert_of_mem y.2⟩ : L) * u y.1)
      (fun y => by
       dsimp [eIns];split_ifs with hy
       ·
        have hy_eq : y = ⟨i,Finset.mem_insert_self i I⟩ := Subtype.ext hy
        rw [hy_eq]
       · rfl)]
     rw [Fintype.sum_sum_type,Finset.univ_unique,Finset.sum_singleton]
     dsimp only
     rw [hqi0,Rat.cast_zero,zero_mul,zero_add]
    have hall0 := hI_ind (fun y => q ⟨y.1,Finset.mem_insert_of_mem y.2⟩) (hsum_I.symm ▸ hq_C)
    by_cases hx : x₀.1 = i
    · exact hqx₀ (by convert hqi0 using 2;exact Subtype.ext hx)
    · exact hqx₀ (hall0 ⟨x₀.1,(Finset.mem_insert.1 x₀.2).resolve_left hx⟩)
   let N : ℕ := ∏ y : (insert i I : Finset (Fin n)),(q y).den
   have hN_pos : 0 < N := Finset.prod_pos fun y _ => (q y).pos
   have hN_int : ∀ y : (insert i I : Finset (Fin n)),∃ k : ℤ,(N : ℚ) * q y = (k : ℚ) := by
    intro y
    have hdvd : (q y).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ y)
    rcases hdvd with ⟨t,ht⟩
    refine ⟨(t : ℤ) * (q y).num,?_⟩
    have hden_ne : ((q y).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (q y).den_nz
    have hmul : ((q y).den : ℚ) * q y = ((q y).num : ℚ) := by
     calc ((q y).den : ℚ) * q y = ((q y).den : ℚ) * (((q y).num : ℚ) / ((q y).den : ℚ)) := by rw [Rat.num_div_den]
       _ = ((q y).num : ℚ) := mul_div_cancel₀ _ hden_ne
    rw [ht,Nat.cast_mul,mul_comm ((q y).den : ℚ),mul_assoc,hmul];push_cast;ring
   choose k_int hk_int using hN_int
   let ki := k_int ⟨i,Finset.mem_insert_self i I⟩
   have hki_ne : ki ≠ 0 := by
    intro h0
    have h1 := hk_int ⟨i,Finset.mem_insert_self i I⟩
    rw [show k_int ⟨i,Finset.mem_insert_self i I⟩ = 0 from h0,Int.cast_zero] at h1
    exact hqi_ne ((mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hN_pos.ne'))
   let sgn : ℤ := if 0 < ki then 1 else -1
   let m_i : ℕ := ki.natAbs
   have hmi_pos : 1 ≤ m_i := Int.natAbs_pos.2 hki_ne
   have hsgn_ki : sgn * ki = (m_i : ℤ) := by
    dsimp [sgn,m_i]
    split_ifs with hpos
    · rw [one_mul,Int.natAbs_of_nonneg hpos.le]
    · rw [neg_one_mul,Int.ofNat_natAbs_of_nonpos (not_lt.1 hpos)]
   let c_j : Fin s → ℤ := fun j => -(sgn * k_int ⟨(eI j).1,Finset.mem_insert_of_mem (eI j).2⟩)
   have hlin_C : ((m_i : ℕ) : L) * u i - ∑ j : Fin s,(c_j j : L) * α j ∈ C_ps := by
    have hscale : ((sgn : L) * (N : L)) * (∑ y : (insert i I : Finset (Fin n)),(q y : L) * u y.1) ∈ C_ps :=
     mul_mem (mul_mem (intCast_mem C_ps sgn) (natCast_mem C_ps N)) hq_C
    have heq_sum : ((sgn : L) * (N : L)) * (∑ y : (insert i I : Finset (Fin n)),(q y : L) * u y.1) =
      ((m_i : ℕ) : L) * u i - ∑ j : Fin s,(c_j j : L) * α j := by
     rw [Finset.mul_sum]
     let eIns : (insert i I : Finset (Fin n)) ≃ Unit ⊕ Fin s :=
      {
       toFun := fun y => if hy : y.1 = i then Sum.inl () else
        Sum.inr (eI.symm ⟨y.1,(Finset.mem_insert.1 y.2).resolve_left hy⟩)
       invFun := fun x => match x with
        | Sum.inl () => ⟨i,Finset.mem_insert_self i I⟩
        | Sum.inr j => ⟨(eI j).1,Finset.mem_insert_of_mem (eI j).2⟩
       left_inv := fun y => by
        dsimp;split_ifs with hy
        · exact Subtype.ext hy.symm
        · simp
       right_inv := fun x => by
        cases x with
        | inl u => cases u;simp
        | inr j =>
          have hji : (eI j).1 ≠ i := fun h => hi (h ▸ (eI j).2)
          simp [hji] }
     rw [Fintype.sum_equiv eIns _ (fun x => match x with
      | Sum.inl () => ((sgn : L) * (N : L)) * ((q ⟨i,Finset.mem_insert_self i I⟩ : L) * u i)
      | Sum.inr j => ((sgn : L) * (N : L)) * ((q ⟨(eI j).1,Finset.mem_insert_of_mem (eI j).2⟩ : L) * α j))
      (fun y => by
       dsimp [eIns];split_ifs with hy
       ·
        have hy_eq : y = ⟨i,Finset.mem_insert_self i I⟩ := Subtype.ext hy
        rw [hy_eq]
       · simp [α])]
     rw [Fintype.sum_sum_type,Finset.univ_unique,Finset.sum_singleton]
     dsimp only
     have hterm_cast : ∀ y : (insert i I : Finset (Fin n)),
       ((sgn : L) * (N : L)) * (q y : L) = ((sgn * k_int y : ℤ) : L) := fun y => by
      have hq_L := congrArg (Rat.cast (K := L)) (hk_int y)
      simp only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] at hq_L
      rw [mul_assoc,hq_L,Int.cast_mul]
     rw [← mul_assoc,hterm_cast ⟨i,Finset.mem_insert_self i I⟩,hsgn_ki,Int.cast_natCast,
      sub_eq_add_neg,← Finset.sum_neg_distrib]
     congr 1
     refine Finset.sum_congr rfl fun j _ => ?_
     rw [← mul_assoc,hterm_cast ⟨(eI j).1,Finset.mem_insert_of_mem (eI j).2⟩]
     dsimp [c_j];push_cast;ring
    rwa [← heq_sum]
   let γ_i : L := (w i) ^ m_i * ∏ j : Fin s,(β j) ^ (-c_j j)
   have hD_γ : D_ps γ_i = 0 := by
    have hD_pow : D_ps ((w i) ^ m_i) = ((m_i : ℕ) : L) * (w i) ^ m_i * D_ps (u i) := by
     rw [D_ps.map_pow,hlog_all i]
     cases hm : m_i with
     | zero => rw [hm] at hmi_pos;omega
     | succ m =>
       rw [Nat.add_sub_cancel,pow_succ];ring
    have hD_prod : ∀ (S : Finset (Fin s)),
      D_ps (∏ j ∈ S,(β j) ^ (-c_j j)) =
       (∏ j ∈ S,(β j) ^ (-c_j j)) * ∑ j ∈ S,((-c_j j : ℤ) : L) * D_ps (α j) := by
     intro S
     induction S using Finset.induction_on with
     | empty => simp [D_ps.map_one]
     | insert j S hj ih =>
       rw [Finset.prod_insert hj,Finset.sum_insert hj,D_ps.map_mul,ih,
        D_ps.map_zpow (hw_ne (eI j).1) (-c_j j)]
       have hβ_log : D_ps (β j) = β j * D_ps (α j) := hlog_all (eI j).1
       rw [hβ_log]
       have hdiv : (β j * D_ps (α j)) / β j = D_ps (α j) :=
        mul_div_cancel_left₀ _ (hw_ne (eI j).1)
       change (β j) ^ (-c_j j) * ((∏ x ∈ S,(β x) ^ (-c_j x)) * ∑ x ∈ S,((-c_j x : ℤ) : L) * D_ps (α x)) +
         ((-c_j j : ℤ) : L) * (β j) ^ (-c_j j) * ((β j * D_ps (α j)) / β j) * ∏ x ∈ S,(β x) ^ (-c_j x) = _
       rw [hdiv];ring
    have hD_lin0 : ((m_i : ℕ) : L) * D_ps (u i) - ∑ j : Fin s,(c_j j : L) * D_ps (α j) = 0 := by
     have h0 := (mem_C_ps_iff _).1 hlin_C
     rw [D_ps.map_sub,D_ps.map_mul,D_ps.map_natCast,zero_mul,add_zero,D_ps.map_sum] at h0
     rw [← h0];congr 1
     refine Finset.sum_congr rfl fun j _ => by
      rw [D_ps.map_mul,D_ps.map_intCast,zero_mul,add_zero]
    dsimp [γ_i]
    rw [D_ps.map_mul,hD_pow,hD_prod Finset.univ]
    have hneg_sum : ∑ j : Fin s,((-c_j j : ℤ) : L) * D_ps (α j) =
      -(∑ j : Fin s,(c_j j : L) * D_ps (α j)) := by
     rw [← Finset.sum_neg_distrib]
     refine Finset.sum_congr rfl fun j _ => by push_cast;ring
    rw [hneg_sum]
    calc (w i) ^ m_i * ((∏ j,(β j) ^ (-c_j j)) * -(∑ j,(c_j j : L) * D_ps (α j))) +
          ((m_i : ℕ) : L) * (w i) ^ m_i * D_ps (u i) * ∏ j,(β j) ^ (-c_j j)
        = (w i) ^ m_i * (∏ j,(β j) ^ (-c_j j)) *
            (((m_i : ℕ) : L) * D_ps (u i) - ∑ j,(c_j j : L) * D_ps (α j)) := by ring
      _ = 0 := by rw [hD_lin0,mul_zero]
   have hγ_C : γ_i ∈ C_ps := (mem_C_ps_iff _).2 hD_γ
   have hwm_mem : (w i) ^ m_i ∈ M_β := by
    have heq : (w i) ^ m_i = γ_i * ∏ j : Fin s,(β j) ^ (c_j j) := by
     dsimp [γ_i]
     rw [mul_assoc,← Finset.prod_mul_distrib]
     have h1 : (∏ j : Fin s,(β j) ^ (-c_j j) * (β j) ^ (c_j j)) = 1 :=
      Finset.prod_eq_one fun j _ => by rw [← zpow_add₀ (hw_ne (eI j).1),neg_add_cancel,zpow_zero]
     rw [h1,mul_one]
    rw [heq]
    refine mul_mem (le_sfA C_ps _ hγ_C) (prod_mem fun j _ => ?_)
    exact zpow_mem (sub_sfA C_ps (Set.range β) ⟨j,rfl⟩) _
   refine ⟨(Polynomial.X ^ m_i - Polynomial.C (⟨(w i) ^ m_i,hwm_mem⟩ : M_β) : Polynomial M_β),?_,?_⟩
   ·
    intro h0
    have hc := congrArg (fun P : Polynomial M_β => P.coeff m_i) h0
    rw [Polynomial.coeff_sub,Polynomial.coeff_X_pow,if_pos rfl,
     Polynomial.coeff_C,if_neg (by omega),sub_zero,Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
   · simp
 have hα_alg : ∀ j : Fin s,IAg M_β (α j) := by
  intro j
  have hu_mem : α j ∈ sfA M_β ((Finset.univ.image w : Finset L) : Set L) := by
   have hle : sfA C_ps (Set.range w) ≤ sfA M_β ((Finset.univ.image w : Finset L) : Set L) := by
    rw [sfA_le]
    refine ⟨(le_sfA C_ps _).trans (le_sfA M_β _),?_⟩
    rintro _ ⟨i,rfl⟩
    exact sub_sfA M_β _ (Finset.mem_coe.2 (Finset.mem_image_of_mem w (Finset.mem_univ i)))
   exact hle (hu_in_w (eI j).1)
  exact iAg_sfA (Finset.univ.image w)
   (fun a ha => by rcases Finset.mem_image.1 ha with ⟨i,_,rfl⟩;exact hw_alg i) hu_mem
 have hβ_alg : ∀ j : Fin s,IAg M_β (β j) := fun j =>
  iAg_mem (sub_sfA C_ps _ ⟨j,rfl⟩)
 exact axS1 D_ps C_ps mem_C_ps_iff hI_pos α β
  (fun j => hw_ne (eI j).1) (fun j => hlog_all (eI j).1) hQind le_rfl β hα_alg hβ_alg
theorem main_proof : type_of% @OMA.S_mo_440308.main := by
 intro p n hn x y hmax
 have hfin : (CritSet x).Finite := critSet_finite hn x
 rcases mem_nhds_iff.1 hmax with ⟨U,hU_sub,hU_open,hyU⟩
 have hclosed_other : IsClosed (CritSet x \ {y}) := (hfin.subset Set.sdiff_subset).isClosed
 have hopen_avoid : IsOpen (U ∩ (CritSet x \ {y})ᶜ) := hU_open.inter hclosed_other.isOpen_compl
 have hy_mem : y ∈ U ∩ (CritSet x \ {y})ᶜ := ⟨hyU,fun h => h.2 rfl⟩
 rw [eventually_nhdsWithin_iff]
 filter_upwards [hopen_avoid.mem_nhds hy_mem] with z ⟨hzU,hz_avoid⟩ hzne
 have hzne' : z ≠ y := by simpa [Set.mem_compl_iff,Set.mem_singleton_iff] using hzne
 have hle : OMA.S_mo_440308.gaussSum x z ≤ OMA.S_mo_440308.gaussSum x y := hU_sub hzU
 refine lt_of_le_of_ne hle fun heq => ?_
 have hz_max : IsLocalMax (OMA.S_mo_440308.gaussSum x) z := by
  filter_upwards [hU_open.mem_nhds hzU] with w hw
  exact (hU_sub hw).trans heq.symm.le
 exact hz_avoid ⟨isLocalMax_mem_critSet x hz_max,hzne'⟩
end CriticalPointsAndMain
end MO440308.Main
theorem OMA.solution : type_of% @OMA.S_mo_440308.main := MO440308.Main.main_proof
