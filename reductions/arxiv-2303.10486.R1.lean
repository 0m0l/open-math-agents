import OMAStatements.S_arxiv_2303_10486
import Mathlib

/-!
# Testing the proposed core in two adjacent degrees

For a lex-segment ideal generated in degree δ, put e = d(δ−2)+g+1−δ and
D = δ+e, with the natural-number subtraction used in the statement. We reduce
Conjecture 6.1 of Fouli, Montaño, Polini and Ulrich to tests on monic monomials
of degrees D and D−1. For fixed d and D there are finitely many such monomials.

The core of a monomial ideal is monomial over the given characteristic-zero
field. We prove this by scaling one variable at a time by 2. For any two
different exponent vectors a and b, choose a coordinate j where they differ.
Subtracting 2^(b j) times the original polynomial from its rescaling kills b,
preserves a with nonzero coefficient, and introduces no new terms. Induction
on the support isolates the monomial at a in the core.

The product L times the e-th power of the homogeneous maximal ideal is
generated in degree D. Each higher-degree monomial of L belongs to that
product by factoring off a degree-δ generator. If any lower-degree monomial
belongs to the core, multiplication by a power of one variable produces a
core monomial in degree D−1. This accounts for all degrees and all polynomials.

Source: https://arxiv.org/abs/2303.10486
-/

namespace OMA.R_arxiv_2303_10486_R1

open OMA.S_arxiv_2303_10486 MvPolynomial Set
open scoped BigOperators Classical

private lemma core_rescale {R : Type*} [CommRing R] (I : Ideal R) (e : R ≃+* R)
    (hi : I.map e.symm = I) {p : R} (hp : p ∈ core I) : e p ∈ core I := by
  apply Ideal.mem_sInf.mpr
  rintro J ⟨hj,r,hr⟩
  have hle : J.map e.symm ≤ I := hi ▸ Ideal.map_mono (f := e.symm) hj
  have heq := congrArg (Ideal.map e.symm) hr
  simp only [Ideal.map_mul, Ideal.map_pow, hi] at heq
  have q := (Ideal.mem_sInf.mp hp) (I := J.map e.symm) ⟨hle,r,heq⟩
  rwa [Ideal.map_symm,Ideal.mem_comap] at q

private lemma coordinate_scaling {d : ℕ} {K : Type} [Field K] (j : Fin d) (w : K) (hw : w ≠ 0) :
    ∃ e : Poly d K ≃ₐ[K] Poly d K, ∀ (a : Fin d →₀ ℕ) (c : K),
      e (monomial a c) = monomial a (w^(a j) * c) := by
  let f (v : K) : Poly d K →ₐ[K] Poly d K :=
    aeval (fun i => C (if i = j then v else 1) * X i)
  have hx (v : K) (i : Fin d) : f v (X i) = C (if i = j then v else 1) * X i := by simp [f]
  have hc (v x : K) : f v (C x) = C x := (f v).commutes x
  have comp (u v : K) (huv : u*v=1) : (f v).comp (f u) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,hx,map_mul,hc,AlgHom.id_apply]
    by_cases h : i=j <;> simp [h,← mul_assoc,← map_mul,huv]
  let e := AlgEquiv.ofAlgHom (f w) (f w⁻¹) (comp _ _ (inv_mul_cancel₀ hw)) (comp _ _ (mul_inv_cancel₀ hw))
  refine ⟨e,?_⟩
  intro a c
  change f w (monomial a c) = _
  rw [monomial_eq (s := a) (a := c), map_mul, hc, a.prod_fintype _ (fun _ => pow_zero _),map_prod]
  simp only [map_pow,hx,mul_pow,Finset.prod_mul_distrib]
  have weights : (∏ i : Fin d, (if i = j then w else 1) ^ a i) = w ^ a j := by
    rw [Finset.prod_eq_single j] <;> simp_all
  rw [monomial_eq, a.prod_fintype _ (fun _ => pow_zero _)]
  simp_rw [← map_pow]
  rw [← map_prod,weights,← mul_assoc,← map_mul,mul_comm c]


private lemma term_eq_mono {d : ℕ} {K : Type} [Field K] (a : Fin d → ℕ) :
    (term a : Poly d K) = monomial (Finsupp.equivFunOnFinite.symm a) 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [term]

private lemma scalar_cancel {R : Type*} [Field R] {d : ℕ} (J : Ideal (Poly d R))
    {u : R} (hu : u ≠ 0) {p : Poly d R} (h : C u * p ∈ J) : p ∈ J := by
  have h' := J.mul_mem_left (C u⁻¹) h
  simpa [← mul_assoc,← map_mul,hu] using h'

private lemma core_scale_closed {d : ℕ} {K : Type} [Field K] {L : Ideal (Poly d K)}
    {δ : ℕ} (hL : IsLexSegment L δ) (j : Fin d) (w : K) (hw : w ≠ 0)
    (e : Poly d K ≃ₐ[K] Poly d K) (he : ∀ (a : Fin d →₀ ℕ) (c : K),
        e (monomial a c) = monomial a (w^(a j) * c)) {p : Poly d K} (hp : p ∈ core L) :
    e p ∈ core L := by
  have ht (a : Fin d → ℕ) : e (term a) = C (w ^ a j) * term a := by
    simp only [term_eq_mono,he,C_mul_monomial,mul_one]
    rfl
  have stable : L.map e.toRingEquiv = L := by
    apply le_antisymm
    · apply Ideal.map_le_iff_le_comap.mpr
      conv_lhs => rw [hL.1]
      apply Ideal.span_le.mpr
      rintro _ ⟨a,_,ha,rfl⟩
      change e (term a) ∈ L
      rw [ht]
      exact L.mul_mem_left _ ha
    · conv_lhs => rw [hL.1]
      apply Ideal.span_le.mpr
      rintro _ ⟨a,_,ha,rfl⟩
      apply scalar_cancel _ (pow_ne_zero (a j) hw)
      rw [← ht]
      exact Ideal.mem_map_of_mem _ ha
  have inv : L.map e.toRingEquiv.symm = L := by
    conv_lhs => arg 2; rw [← stable]
    exact Ideal.map_of_equiv _
  exact core_rescale L e.toRingEquiv inv hp

private lemma coeff_scaled {d : ℕ} {K : Type} [Field K] (j : Fin d) (w : K)
    (e : Poly d K ≃ₐ[K] Poly d K) (he : ∀ (a : Fin d →₀ ℕ) (c : K),
        e (monomial a c) = monomial a (w^(a j) * c)) (p : Poly d K) (a : Fin d →₀ ℕ) :
    (e p).coeff a = w^(a j) * p.coeff a := by
  conv_lhs => arg 2; arg 2; rw [p.as_sum]
  simp only [map_sum,he,coeff_sum,coeff_monomial]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ h; simp [h]
  · intro h; simp [notMem_support_iff.mp h]


/-- Isolate any chosen term of a core element. Scaling a coordinate where two
exponents differ, then subtracting a scalar multiple, deletes the other term. -/
private lemma term_in_core {d : ℕ} {K : Type} [Field K] [CharZero K] {L : Ideal (Poly d K)}
    {δ : ℕ} (hL : IsLexSegment L δ) (p : Poly d K) (hp : p ∈ core L)
    (a : Fin d →₀ ℕ) (ha : a ∈ p.support) : monomial a 1 ∈ core L := by
  classical
  generalize hN : p.support.card = N
  induction N using Nat.strong_induction_on generalizing p with
  | h N ih =>
    by_cases hb : ∃ b ∈ p.support, b ≠ a
    · obtain ⟨b,hb,hba⟩ := hb
      obtain ⟨j,hj⟩ : ∃ j, a j ≠ b j := by
        by_contra! h
        exact hba (Finsupp.ext h).symm
      obtain ⟨e,he⟩ := coordinate_scaling (K := K) j 2 (by norm_num)
      let q := e p - C ((2 : K) ^ (b j)) * p
      have hq : q ∈ core L := (core L).sub_mem (core_scale_closed hL j 2 (by norm_num) e he hp)
        ((core L).mul_mem_left _ hp)
      have qc (i : Fin d →₀ ℕ) : q.coeff i = ((2 : K)^(i j) - 2^(b j))*p.coeff i := by
        simp only [q, coeff_sub,coeff_scaled j 2 e he,coeff_C_mul,sub_mul]
      have pow_ne : (2 : K)^(a j) ≠ 2^(b j) := by
        intro h
        have hn : (2 : ℕ)^(a j) = 2^(b j) := by exact_mod_cast h
        exact hj ((Nat.pow_right_injective (by decide : 2 ≤ 2)) hn)
      have hqa : a ∈ q.support := mem_support_iff.mpr (qc a ▸ mul_ne_zero (sub_ne_zero.mpr pow_ne) (mem_support_iff.mp ha))
      have hs : q.support ⊆ p.support.erase b := by
        intro i hi
        have hn := mem_support_iff.mp hi
        rw [qc] at hn
        apply Finset.mem_erase.mpr
        exact ⟨fun h => by subst i; simp at hn, mem_support_iff.mpr (right_ne_zero_of_mul hn)⟩
      have lt : q.support.card < N := by
        have H := Finset.card_le_card hs
        have E := Finset.card_erase_add_one hb
        omega
      exact ih _ lt q hq hqa rfl
    · have eq : p = monomial a (p.coeff a) := by
        ext i
        by_cases hi : i = a
        · subst i; simp
        · have hn : i ∉ p.support := fun hh => hb ⟨i,hh,hi⟩
          simp [notMem_support_iff.mp hn,coeff_monomial,Ne.symm hi]
      apply scalar_cancel _ (mem_support_iff.mp ha)
      rwa [C_mul_monomial,mul_one,← eq]


private lemma generators {d : ℕ} {K : Type} [Field K] {L : Ideal (Poly d K)} {δ : ℕ}
    (hL : IsLexSegment L δ) :
    L = Ideal.span ((fun a : Fin d →₀ ℕ => monomial a 1) ''
      {a | Finsupp.degree a = δ ∧ monomial a 1 ∈ L}) := by
  calc
    L = _ := hL.1
    _ = _ := by
      congr 1
      ext p
      constructor
      · rintro ⟨a,ha,hm,rfl⟩
        refine ⟨Finsupp.equivFunOnFinite.symm a,⟨?_,?_⟩,?_⟩
        · simpa [Finsupp.degree_eq_sum] using ha
        · rwa [← term_eq_mono] 
        · exact (term_eq_mono a).symm
      · rintro ⟨a,⟨ha,hm⟩,rfl⟩
        exact ⟨a, (Finsupp.degree_eq_sum a).symm.trans ha, by simpa [term_eq_mono] using hm,
          by simp [term_eq_mono]⟩

private lemma cutoff {d : ℕ} {K : Type} [Field K] [CharZero K] {L : Ideal (Poly d K)}
    {δ e : ℕ} (hδ : 0 < δ) (hL : IsLexSegment L δ)
    (above : ∀ a : Fin d →₀ ℕ, a.degree = δ + e → monomial a 1 ∈ L → monomial a 1 ∈ core L)
    (below : ∀ a : Fin d →₀ ℕ, a.degree + 1 = δ + e → monomial a 1 ∈ L → monomial a 1 ∉ core L) :
    core L = L * homogeneousMaximal d K ^ e := by
  classical
  have incl : core L ≤ L := sInf_le (show L ∈ {J | J ≤ L ∧ ∃ n : ℕ, J * L ^ n = L ^ (n+1)}
    from ⟨le_rfl,0,by simp⟩)
  apply le_antisymm
  · intro p hp
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro a ha
    have hm := term_in_core hL p hp a ha
    have hML := incl hm
    rw [generators hL] at hML
    obtain ⟨b,⟨hb,bL⟩,hba⟩ := (mem_ideal_span_monomial_image.mp hML) a (by simp [mem_support_iff])
    obtain ⟨c,rfl⟩ := le_iff_exists_add.mp hba
    have large : δ + e ≤ (b+c).degree := by
      by_contra! small
      obtain ⟨j⟩ : Nonempty (Fin d) := by
        by_contra! H
        have : b = 0 := Finsupp.ext (fun i => isEmptyElim i)
        simp_all
      let k := δ + e - ((b+c).degree + 1)
      let z := Finsupp.single j k
      have hdeg : (b+c+z).degree + 1 = δ+e := by
        rw [map_add, show z.degree = k from Finsupp.degree_single _ _]
        dsimp [k]; omega
      have hz : monomial (b+c+z) (1 : K) ∈ core L := by
        simpa [monomial_mul] using (core L).mul_mem_right (monomial z 1) hm
      exact below _ hdeg (incl hz) hz
    have he : e ≤ c.degree := by rw [map_add,hb] at large; omega
    have hc : monomial c (p.coeff (b+c)) ∈ homogeneousMaximal d K ^ e :=
      (monomial_mem_pow_idealOfVars_iff e c (mem_support_iff.mp ha)).mpr he
    simpa [monomial_mul] using Ideal.mul_mem_mul bL hc
  · change L * idealOfVars (Fin d) K ^ e ≤ core L
    conv_lhs => arg 1; rw [generators hL]
    rw [pow_idealOfVars_eq_span, Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨_,⟨a,⟨ha,am⟩,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    change b.degree = e at hb
    change monomial a (1 : K) * monomial b 1 ∈ core L
    rw [monomial_mul,one_mul]
    apply above _ (by simp [ha,hb])
    simpa [monomial_mul] using L.mul_mem_right (monomial b 1) am


/-- At the proposed cutoff, every degree-D monomial of L belongs to every reduction. -/
def H1 : Prop := ∀ (d : ℕ) (K : Type) [Field K] [CharZero K] (L : Ideal (Poly d K))
    (δ g : ℕ), 2 ≤ δ → 2 ≤ g → L.height = g → IsLexSegment L δ →
    let D := δ + (d * (δ - 2) + g + 1 - δ)
    ∀ a : Fin d →₀ ℕ, a.degree = D → monomial a 1 ∈ L →
      ∀ J : Ideal (Poly d K), J ≤ L → ∀ r : ℕ, J * L ^ r = L ^ (r+1) → monomial a 1 ∈ J

/-- One degree lower, each monomial of L has a reduction excluding it.
The reduction may depend on the monomial. -/
def H2 : Prop := ∀ (d : ℕ) (K : Type) [Field K] [CharZero K] (L : Ideal (Poly d K))
    (δ g : ℕ), 2 ≤ δ → 2 ≤ g → L.height = g → IsLexSegment L δ →
    let D := δ + (d * (δ - 2) + g + 1 - δ)
    ∀ a : Fin d →₀ ℕ, a.degree + 1 = D → monomial a 1 ∈ L →
      ∃ J : Ideal (Poly d K), J ≤ L ∧ (∃ r : ℕ, J * L ^ r = L ^ (r+1)) ∧ monomial a 1 ∉ J

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_10486.main := by
  intro h1 h2 d K _ _ L δ g hd hg hheight hL
  apply cutoff (by omega : 0 < δ) hL
  · intro a ha hm
    apply Ideal.mem_sInf.mpr
    rintro J ⟨hj,r,hr⟩
    exact h1 d K L δ g hd hg hheight hL a ha hm J hj r hr
  · intro a ha hm hc
    obtain ⟨J,hj,hr,hn⟩ := h2 d K L δ g hd hg hheight hL a ha hm
    exact hn (Ideal.mem_sInf.mp hc (I := J) ⟨hj,hr⟩)

end OMA.R_arxiv_2303_10486_R1
