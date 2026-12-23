import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1_H1_R2

/-!
For distinct positive u,v with u*v square and u<v, write sqrt(u*v)=u+s.
Then u divides s^2, so u <= (v-u)^2. Once a>w^2, none of the three
pair products is square. If the full product is square, all three
entries are nonsquares, and odd valuations occur in pairs. A prime
with odd valuation in a powerful number divides it to at least the
third power. By taking an odd-valuation prime from the entry not
covered by the first pair, two distinct prime cubes divide different
gaps.

The two remaining locus hypotheses can use independent polynomials
and thresholds. Their equations become polynomial zero relations;
multiplying them combines their loci, with nonzero section given by
the product of the original sections. This refines @0thomas's
algebraic-locus hypothesis.
-/

namespace PowerfulGaps

theorem square_product_gap {u v : ℕ} (hu : 0 < u) (huv : u < v) (hs : IsSquare (u*v)) :
    u ≤ (v-u)^2 := by
  obtain ⟨t,ht⟩ := hs
  have ht' : t^2=u*v := by simpa [pow_two] using ht.symm
  have hut : u < t := by
    have hu2 : u^2 < u*v := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left huv hu
    exact (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp (ht' ▸ hu2)
  have htv : t < v := by
    have hv2 : u*v < v^2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_right huv (by omega)
    rw [← ht'] at hv2
    exact (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp hv2
  obtain ⟨s,hts⟩ := Nat.exists_eq_add_of_le hut.le
  obtain ⟨d,hvd⟩ := Nat.exists_eq_add_of_le huv.le
  have hpos : 0 < s := by omega
  have hsd : s ≤ d := by omega
  rw [hts,hvd] at ht'
  have hmul : 2*s*u + s^2 = d*u := by nlinarith only [ht']
  have hdiv : u ∣ s^2 := by
    have hd : u ∣ 2*s*u+s^2 := hmul.symm ▸ dvd_mul_left u d
    exact (Nat.dvd_add_iff_right (dvd_mul_left u (2*s))).mpr hd
  rw [hvd,Nat.add_sub_cancel_left]
  exact (Nat.le_of_dvd (by positivity) hdiv).trans (Nat.pow_le_pow_left hsd _)

theorem no_square_pairs {a h w : ℕ} (hh : 0<h) (hw : h<w) (ha : w^2<a) :
    ¬ IsSquare (a*(a+h)) ∧ ¬ IsSquare (a*(a+w)) ∧ ¬ IsSquare ((a+h)*(a+w)) := by
  have ha0 : 0<a := by omega
  have hpow : h^2 ≤ w^2 := Nat.pow_le_pow_left hw.le _
  have hpow' : (w-h)^2 ≤ w^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  refine ⟨fun hs => ?_,fun hs => ?_,fun hs => ?_⟩
  · have hb := square_product_gap ha0 (show a<a+h by omega) hs
    rw [Nat.add_sub_cancel_left] at hb
    omega
  · have hb := square_product_gap ha0 (show a<a+w by omega) hs
    rw [Nat.add_sub_cancel_left] at hb
    omega
  · have hb := square_product_gap (show 0<a+h by omega) (show a+h<a+w by omega) hs
    rw [Nat.add_sub_add_left] at hb
    omega

end PowerfulGaps

namespace PowerfulGaps

private theorem isSquare_iff_even_factors {n : ℕ} (hn : n≠0) :
    IsSquare n ↔ ∀ p : ℕ, Even (n.factorization p) := by
  constructor
  · rintro ⟨r,hr⟩ p
    have h : n=r^2 := by simpa [pow_two] using hr
    rw [h,Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul]
    exact ⟨r.factorization p,by omega⟩
  · intro h
    let r := Nat.floorRoot 2 n
    have hr : r≠0 := Nat.floorRoot_ne_zero.mpr ⟨by decide,hn⟩
    have heq : n=r^2 := by
      apply Nat.eq_of_factorization_eq hn (pow_ne_zero _ hr)
      intro p
      simp only [Nat.factorization_pow,Finsupp.smul_apply,r,Nat.factorization_floorRoot,
        Finsupp.floorDiv_apply,Nat.floorDiv_eq_div,nsmul_eq_mul]
      have hp := Nat.even_iff.mp (h p)
      omega
    exact ⟨r,by simpa [pow_two] using heq⟩

private theorem square_triple_parity {u v z : ℕ} (hu : u≠0) (hv : v≠0) (hz : z≠0)
    (hs : IsSquare (u*v*z)) (p : ℕ) :
    Even (u.factorization p+v.factorization p+z.factorization p) := by
  have ht := (isSquare_iff_even_factors (mul_ne_zero (mul_ne_zero hu hv) hz)).mp hs p
  simpa only [Nat.factorization_mul (mul_ne_zero hu hv) hz,Nat.factorization_mul hu hv,
    Finsupp.add_apply] using ht

private theorem even_left_square_pair {u v z : ℕ} (hu : u≠0) (hv : v≠0) (hz : z≠0)
    (hs : IsSquare (u*v*z)) (h : IsSquare u) : IsSquare (v*z) := by
  apply (isSquare_iff_even_factors (mul_ne_zero hv hz)).mpr
  intro p
  have ht := Nat.even_iff.mp (square_triple_parity hu hv hz hs p)
  have he := Nat.even_iff.mp ((isSquare_iff_even_factors hu).mp h p)
  rw [Nat.factorization_mul hv hz,Finsupp.add_apply,Nat.even_iff]
  omega

private theorem odd_valuation_of_nonsquare {n : ℕ} (hn : n≠0) (hs : ¬ IsSquare n) :
    ∃ p : ℕ, p.Prime ∧ Odd (n.factorization p) := by
  by_contra! h
  apply hs
  apply (isSquare_iff_even_factors hn).mpr
  intro p
  by_cases hp : p.Prime
  · exact Nat.not_odd_iff_even.mp (h p hp)
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]
    exact ⟨0,rfl⟩

private theorem cube_of_odd_valuation {n p : ℕ} (hn : n≠0) (hp : p.Prime) (hfull : n.Powerful)
    (hodd : Odd (n.factorization p)) : p^3 ∣ n := by
  have hpos := Nat.odd_iff.mp hodd
  have hmem : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have htwo := (hp.pow_dvd_iff_le_factorization hn).mp (hfull p hmem)
  exact (hp.pow_dvd_iff_le_factorization hn).mpr (by omega)

private theorem cube_gap_of_odd_pair {u v p : ℕ} (hu : u≠0) (hv : v≠0)
    (hp : p.Prime) (hfu : u.Powerful) (hfv : v.Powerful)
    (hpu : Odd (u.factorization p)) (hpv : Odd (v.factorization p)) :
    p^3 ∣ v-u :=
  Nat.dvd_sub (cube_of_odd_valuation hv hp hfv hpv) (cube_of_odd_valuation hu hp hfu hpu)

theorem triple_nonsquare_of_square_product {a h w : ℕ} (hh : 0<h) (hw : h<w)
    (ha : w^2<a) (hs : IsSquare (a*(a+h)*(a+w))) :
    ¬ IsSquare a ∧ ¬ IsSquare (a+h) ∧ ¬ IsSquare (a+w) := by
  have ⟨hab,hac,hbc⟩ := no_square_pairs hh hw ha
  have ha0 : a≠0 := by omega
  have hb0 : a+h≠0 := by omega
  have hc0 : a+w≠0 := by omega
  refine ⟨fun h => hbc (even_left_square_pair ha0 hb0 hc0 hs h),fun hs0 => ?_,fun hs0 => ?_⟩
  · have hs' : IsSquare ((a+h)*a*(a+w)) := by rwa [Nat.mul_comm (a+h) a]
    exact hac (even_left_square_pair hb0 ha0 hc0 hs' hs0)
  · have hs' : IsSquare ((a+w)*a*(a+h)) := by
      simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hs
    exact hab (even_left_square_pair hc0 ha0 hb0 hs' hs0)

theorem distinct_cubic_gap_primes {a h w : ℕ} (hh : 0<h) (hw : h<w) (ha : w^2<a)
    (hfa : a.Powerful) (hfb : (a+h).Powerful) (hfc : (a+w).Powerful)
    (hs : IsSquare (a*(a+h)*(a+w))) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p^3∣h ∧ (q^3∣w ∨ q^3∣w-h)) ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p^3∣w ∧ q^3∣w-h) := by
  have ha0 : a≠0 := by omega
  have hb0 : a+h≠0 := by omega
  have hc0 : a+w≠0 := by omega
  have ⟨hna,hnb,hnc⟩ := triple_nonsquare_of_square_product hh hw ha hs
  obtain ⟨p,hp,hpa⟩ := odd_valuation_of_nonsquare ha0 hna
  have parity (p : ℕ) := Nat.even_iff.mp (square_triple_parity ha0 hb0 hc0 hs p)
  by_cases hpb : Odd ((a+h).factorization p)
  · have hpno : ¬ Odd ((a+w).factorization p) := by
      intro hpc
      have ha' := Nat.odd_iff.mp hpa
      have hb' := Nat.odd_iff.mp hpb
      have hc' := Nat.odd_iff.mp hpc
      have h := parity p
      omega
    obtain ⟨q,hq,hqc⟩ := odd_valuation_of_nonsquare hc0 hnc
    have hpq : p≠q := fun e => hpno (e.symm ▸ hqc)
    have hph : p^3∣h := by
      simpa only [Nat.add_sub_cancel_left] using cube_gap_of_odd_pair ha0 hb0 hp hfa hfb hpa hpb
    refine Or.inl ⟨p,q,hp,hq,hpq,hph,?_⟩
    by_cases hqa : Odd (a.factorization q)
    · exact Or.inl (by
        simpa only [Nat.add_sub_cancel_left] using cube_gap_of_odd_pair ha0 hc0 hq hfa hfc hqa hqc)
    · have hqb : Odd ((a+h).factorization q) := by
        have hqa' := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hqa)
        have hqc' := Nat.odd_iff.mp hqc
        have h := parity q
        rw [Nat.odd_iff]
        omega
      exact Or.inr (by
        simpa only [Nat.add_sub_add_left] using cube_gap_of_odd_pair hb0 hc0 hq hfb hfc hqb hqc)
  · have hpc : Odd ((a+w).factorization p) := by
      have hpa' := Nat.odd_iff.mp hpa
      have hpb' := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hpb)
      have h := parity p
      rw [Nat.odd_iff]
      omega
    have hpw : p^3∣w := by
      simpa only [Nat.add_sub_cancel_left] using cube_gap_of_odd_pair ha0 hc0 hp hfa hfc hpa hpc
    obtain ⟨q,hq,hqb⟩ := odd_valuation_of_nonsquare hb0 hnb
    have hpq : p≠q := fun e => hpb (e.symm ▸ hqb)
    by_cases hqa : Odd (a.factorization q)
    · have hqh : q^3∣h := by
        simpa only [Nat.add_sub_cancel_left] using cube_gap_of_odd_pair ha0 hb0 hq hfa hfb hqa hqb
      exact Or.inl ⟨q,p,hq,hp,hpq.symm,hqh,Or.inl hpw⟩
    · have hqc : Odd ((a+w).factorization q) := by
        have hqa' := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hqa)
        have hqb' := Nat.odd_iff.mp hqb
        have h := parity q
        rw [Nat.odd_iff]
        omega
      have hqw : q^3∣w-h := by
        simpa only [Nat.add_sub_add_left] using cube_gap_of_odd_pair hb0 hc0 hq hfb hfc hqb hqc
      exact Or.inr ⟨p,q,hp,hq,hpq,hpw,hqw⟩

end PowerfulGaps

namespace PowerfulGaps

open Polynomial

private theorem scale_eval_as_mv (P : Polynomial ℤ) (d : ℕ) :
    ∃ F : MvPolynomial (Fin 3) ℤ, ∀ a h w : ℤ,
      MvPolynomial.eval ![a,h,w] F = w^d * (P.scaleRoots w).eval h := by
  let Xh : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let Xw : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  refine ⟨Xw^d * ∑ i ∈ P.support,
    MvPolynomial.C (P.coeff i) * Xw^(P.natDegree-i) * Xh^i, ?_⟩
  intro a h w
  rw [map_mul,map_pow,map_sum,Polynomial.eval_eq_sum,Polynomial.sum_def]
  simp only [Xh,Xw,MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_zero, map_mul, map_pow,MvPolynomial.eval_C]
  congr 1
  have hs : (P.scaleRoots w).support ⊆ P.support := Polynomial.support_scaleRoots_le _ _
  rw [Finset.sum_subset hs]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [Polynomial.coeff_scaleRoots]
      rfl
  · intro i _ hi
    have hz : (P.scaleRoots w).coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    rw [hz,zero_mul]

theorem join_locus_pieces (P₁ P₂ : Polynomial ℤ) (d₁ d₂ : ℕ)
    (Q₁ Q₂ : MvPolynomial (Fin 3) ℤ) :
    ∃ Q : MvPolynomial (Fin 3) ℤ, ∀ a h w : ℤ,
      (w^d₁*(P₁.scaleRoots w).eval h=a*MvPolynomial.eval ![a,h,w] Q₁ ∨
       w^d₂*(P₂.scaleRoots w).eval h=a*MvPolynomial.eval ![a,h,w] Q₂) →
      w^(d₁+d₂)*((P₁*P₂).scaleRoots w).eval h=a*MvPolynomial.eval ![a,h,w] Q := by
  obtain ⟨F₁,hF₁⟩ := scale_eval_as_mv P₁ d₁
  obtain ⟨F₂,hF₂⟩ := scale_eval_as_mv P₂ d₂
  refine ⟨Q₁*F₂ + Q₂*F₁ - MvPolynomial.X 0*Q₁*Q₂, ?_⟩
  intro a h w hgap
  simp only [map_sub,map_add,map_mul,MvPolynomial.eval_X,Matrix.cons_val_zero,hF₁,hF₂]
  rw [Polynomial.mul_scaleRoots_of_noZeroDivisors,Polynomial.eval_mul,pow_add]
  rcases hgap with hL | hR
  · have eq := congrArg (fun z : ℤ => z*(w^d₂*(P₂.scaleRoots w).eval h)) hL
    have eq' := congrArg (fun z : ℤ => z*(a*MvPolynomial.eval ![a,h,w] Q₂)) hL
    nlinarith only [eq,eq']
  · have eq := congrArg (fun z : ℤ => z*(w^d₁*(P₁.scaleRoots w).eval h)) hR
    have eq' := congrArg (fun z : ℤ => z*(a*MvPolynomial.eval ![a,h,w] Q₁)) hR
    nlinarith only [eq,eq']

end PowerfulGaps

namespace OMA.R_Erdos364_erdos_364_variants_strong_R1_H1_R2_H2_R1

open PowerfulGaps

def H1 : Prop :=
  ∃ K d : ℕ, ∃ (P : Polynomial ℤ) (Q : MvPolynomial (Fin 3) ℤ), P ≠ 0 ∧
    ∀ a h w : ℕ, 0 < h → h < w → w ≠ 2*h →
    Nat.Powerful a → Nat.Powerful (a+h) → Nat.Powerful (a+w) → w^K<a → w^2<a →
    IsSquare (a*(a+h)*(a+w)) →
    (¬ IsSquare a ∧ ¬ IsSquare (a+h) ∧ ¬ IsSquare (a+w)) →
    ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p^3∣h ∧ (q^3∣w ∨ q^3∣w-h)) ∨
     (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p^3∣w ∧ q^3∣w-h)) →
    (w : ℤ)^d * (P.scaleRoots (w : ℤ)).eval (h : ℤ) =
      (a : ℤ) * MvPolynomial.eval ![(a : ℤ),(h : ℤ),(w : ℤ)] Q

def H2 : Prop :=
  ∃ K d : ℕ, ∃ (P : Polynomial ℤ) (Q : MvPolynomial (Fin 3) ℤ), P ≠ 0 ∧
    ∀ a h w : ℕ, 0 < h → h < w → w ≠ 2*h →
    Nat.Powerful a → Nat.Powerful (a+h) → Nat.Powerful (a+w) → w^K<a → w^2<a →
    (¬ IsSquare (a*(a+h)*(a+w))) →
    (¬ IsSquare (a*(a+h)) ∧ ¬ IsSquare (a*(a+w)) ∧ ¬ IsSquare ((a+h)*(a+w))) →
    (w : ℤ)^d * (P.scaleRoots (w : ℤ)).eval (h : ℤ) =
      (a : ℤ) * MvPolynomial.eval ![(a : ℤ),(h : ℤ),(w : ℤ)] Q

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_variants_strong_R1_H1_R2.H2 := by
  rintro ⟨K₁,d₁,P₁,Q₁,hP₁,h₁⟩ ⟨K₂,d₂,P₂,Q₂,hP₂,h₂⟩
  obtain ⟨Q,hQ⟩ := join_locus_pieces P₁ P₂ d₁ d₂ Q₁ Q₂
  let K := max 2 (max K₁ K₂)
  refine ⟨K,d₁+d₂,P₁*P₂,Q,mul_ne_zero hP₁ hP₂,?_⟩
  intro a h w hh hw hnap hfa hfb hfc ha
  have hw0 : 0 < w := by omega
  have lower {j : ℕ} (hj : j≤K) : w^j<a := (Nat.pow_le_pow_right hw0 hj).trans_lt ha
  have ha2 := lower (le_max_left 2 (max K₁ K₂))
  apply hQ
  by_cases hs : IsSquare (a*(a+h)*(a+w))
  · exact Or.inl (h₁ a h w hh hw hnap hfa hfb hfc
      (lower ((le_max_left K₁ K₂).trans (le_max_right 2 _))) ha2 hs
      (triple_nonsquare_of_square_product hh hw ha2 hs)
      (distinct_cubic_gap_primes hh hw ha2 hfa hfb hfc hs))
  · exact Or.inr (h₂ a h w hh hw hnap hfa hfb hfc
      (lower ((le_max_right K₁ K₂).trans (le_max_right 2 _))) ha2 hs (no_square_pairs hh hw ha2))

end OMA.R_Erdos364_erdos_364_variants_strong_R1_H1_R2_H2_R1
