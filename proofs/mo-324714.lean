import OMAStatements.S_mo_324714

open OMA.S_mo_324714
open Polynomial LaurentPolynomial
open scoped Pointwise

namespace OMA.P_mo_324714

noncomputable section

abbrev P := Polynomial ℂ

def cardL (a : L) := a.coeff.support.card

lemma card_add (a b : L) : cardL (a + b) ≤ cardL a + cardL b := by
  classical
  exact (Finset.card_le_card (Finsupp.support_add (g₁ := a.coeff) (g₂ := b.coeff))).trans
    (Finset.card_union_le _ _)

lemma card_mul (a b : L) : cardL (a * b) ≤ cardL a * cardL b := by
  classical
  exact (Finset.card_le_card (AddMonoidAlgebra.support_coeff_mul_subset a b)).trans Finset.card_add_le

lemma card_C (c : ℂ) : cardL (LaurentPolynomial.C c) ≤ 1 := by
  classical
  simpa [cardL] using Finset.card_le_card (LaurentPolynomial.support_C_mul_T c 0)

lemma card_shift (a : L) (n : ℤ) : cardL (a * T n) = cardL a := by
  classical
  unfold cardL
  rw [LaurentPolynomial.T, AddMonoidAlgebra.support_coeff_mul_single a 1 (by simp), Finset.card_map]

lemma card_toLaurent (p : P) : cardL p.toLaurent = p.support.card := by
  rw [cardL, LaurentPolynomial.support_coeff_toLaurent, Finset.card_map]

lemma unit_degree (p : P) (hp : p.coeff 0 ≠ 0) (hu : IsUnit p.toLaurent) : p.natDegree = 0 := by
  by_contra hd
  have hdeg : p.degree ≠ 0 := by
    intro h
    exact hd (natDegree_eq_zero_iff_degree_le_zero.mpr h.le)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hdeg
  have ha0 : a ≠ 0 := by
    intro h
    subst a
    exact hp (by simpa [IsRoot, coeff_zero_eq_eval_zero] using ha)
  have hv := hu.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 a ha0))
  have he : LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 a ha0) p.toLaurent = 0 := by
    rw [LaurentPolynomial.eval₂_toLaurent]
    change p.eval₂ (RingHom.id ℂ) a = 0
    rw [Polynomial.eval₂_id]
    exact ha
  rw [he] at hv
  exact not_isUnit_zero hv

lemma irreducible_card (a : L) (ha : Irreducible a) : cardL a ≤ 2 := by
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow a
  have hi : Irreducible p.toLaurent := by
    rw [hp, irreducible_mul_isUnit (isUnit_T _)]
    exact ha
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hi
  obtain ⟨f, hf, hf0⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp0 0
  simp only [map_zero, sub_zero] at hf hf0
  have hfi : Irreducible f.toLaurent := by
    rwa [hf, map_mul, Polynomial.toLaurent_X_pow, irreducible_isUnit_mul (isUnit_T _)] at hi
  have hfc : f.coeff 0 ≠ 0 := fun h => hf0 (Polynomial.X_dvd_iff.mpr h)
  have hfir : Irreducible f := by
    refine ⟨fun h => hfi.not_isUnit (h.map Polynomial.toLaurent), ?_⟩
    intro b c he
    have hbc : b.coeff 0 ≠ 0 ∧ c.coeff 0 ≠ 0 := by
      rw [he, Polynomial.mul_coeff_zero, mul_ne_zero_iff] at hfc
      exact hfc
    have hh := hfi.isUnit_or_isUnit (by rw [he, map_mul])
    rcases hh with hb | hc
    · left
      rw [eq_C_of_natDegree_eq_zero (unit_degree b hbc.1 hb)]
      exact (isUnit_iff_ne_zero.mpr hbc.1).map Polynomial.C
    · right
      rw [eq_C_of_natDegree_eq_zero (unit_degree c hbc.2 hc)]
      exact (isUnit_iff_ne_zero.mpr hbc.2).map Polynomial.C
  have hd := (IsAlgClosed.splits f).natDegree_eq_one_of_irreducible hfir
  have hc := f.card_supp_le_succ_natDegree
  rw [← card_shift a n, ← hp, hf, map_mul, Polynomial.toLaurent_X_pow, mul_comm,
    card_shift, card_toLaurent]
  omega

lemma uniform_card {l : ℕ} (q : MvPolynomial (Fin l) ℂ) :
    ∃ B : ℕ, ∀ y : Fin l → L, (∀ i, cardL (y i) ≤ 2) →
      cardL (MvPolynomial.aeval y q) ≤ B := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    exact ⟨1, fun y hy => by simpa [← LaurentPolynomial.C_eq_algebraMap] using card_C c⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a+b, fun y hy => by rw [map_add]; exact (card_add _ _).trans (Nat.add_le_add (ha y hy) (hb y hy))⟩
  | mul_X p i hp =>
    obtain ⟨b, hb⟩ := hp
    exact ⟨b*2, fun y hy => by rw [map_mul, MvPolynomial.aeval_X]; exact (card_mul _ _).trans (Nat.mul_le_mul (hb y hy) (hy i))⟩

lemma sparse (z : ℂ) (hz : z ≠ 0) (n : ℕ) (p : P) (hp : p ≠ 0)
    (h : (X - Polynomial.C z)^n ∣ p) : n < p.support.card := by
  classical
  induction n generalizing p with
  | zero => exact Finset.card_pos.mpr (Polynomial.support_nonempty.mpr hp)
  | succ n ih =>
    let g := X * p.derivative - Polynomial.C (p.natDegree : ℂ) * p
    have hgcoeff (j : ℕ) : g.coeff j = ((j : ℂ) - (p.natDegree : ℂ)) * p.coeff j := by
      cases j with
      | zero => simp [g]
      | succ j => simp [g, coeff_X_mul, coeff_derivative, Nat.cast_succ]; ring
    have hdvd : (X - Polynomial.C z)^n ∣ g := by
      apply dvd_sub
      · exact dvd_mul_of_dvd_right (by simpa using Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd h) _
      · exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) h) _
    have hg0 : g ≠ 0 := by
      intro he
      have hmono : p = Polynomial.monomial p.natDegree p.leadingCoeff := by
        ext j
        by_cases hj : j = p.natDegree
        · subst j; rw [Polynomial.coeff_monomial_same]; rfl
        have hc := hgcoeff j
        rw [he, coeff_zero, zero_eq_mul] at hc
        rcases hc with hc | hc
        · exact (hj (by exact_mod_cast sub_eq_zero.mp hc)).elim
        · simp [hc, coeff_monomial, hj, Ne.symm hj]
      have hr : p.eval z = 0 := Polynomial.dvd_iff_isRoot.mp
        (dvd_trans (by simpa using (pow_dvd_pow (X - Polynomial.C z : P) (show 1 ≤ n+1 by omega))) h)
      rw [hmono, eval_monomial] at hr
      exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (pow_ne_zero _ hz)) hr
    have hlt : g.support.card < p.support.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [mem_support_iff, hgcoeff] at hj
        exact mem_support_iff.mpr (right_ne_zero_of_mul hj)
      · intro he
        have hh := natDegree_mem_support_of_nonzero hp
        rw [← he, mem_support_iff, hgcoeff, sub_self, zero_mul] at hh
        exact hh rfl
    have hi := ih g hg0 hdvd
    omega

def pq : ℕ → P × P
  | 0 => (X, 1)
  | n+1 => (2 * (pq n).1 * (pq n).2, (pq n).2^2 - (pq n).1^2)

abbrev A (n : ℕ) := (pq n).1
abbrev D (n : ℕ) := (pq n).2

lemma eval_zero_pair (n : ℕ) : (A n).eval 0 = 0 ∧ (D n).eval 0 = 1 := by
  induction n with
  | zero =>
    change (X : P).eval 0 = 0 ∧ (1 : P).eval 0 = 1
    simp
  | succ n ih =>
    change (2 * A n * D n).eval 0 = 0 ∧ ((D n)^2 - (A n)^2).eval 0 = 1
    simp [ih.1, ih.2]

lemma d_ne (n : ℕ) : D n ≠ 0 := by
  intro h
  have := (eval_zero_pair n).2
  simp [h] at this

lemma no_common (n : ℕ) (z : ℂ) : (D n).eval z = 0 → (A n).eval z ≠ 0 := by
  induction n with
  | zero =>
    change (1 : P).eval z = 0 → (X : P).eval z ≠ 0
    simp
  | succ n ih =>
    change ((D n)^2 - (A n)^2).eval z = 0 → (2*A n*D n).eval z ≠ 0
    simp only [eval_sub, eval_pow, eval_mul, eval_ofNat, sub_eq_zero]
    intro he ha
    rcases mul_eq_zero.mp ha with h | h
    · rcases mul_eq_zero.mp h with h | h
      · norm_num at h
      · rw [h, zero_pow (by decide)] at he
        exact ih (eq_zero_of_pow_eq_zero he) h
    · rw [h, zero_pow (by decide)] at he
      exact ih h (eq_zero_of_pow_eq_zero he.symm)

lemma orbit_eq (n : ℕ) : orbit n = algebraMap P (RatFunc ℂ) (A n) / algebraMap P (RatFunc ℂ) (D n) := by
  induction n with
  | zero =>
    change RatFunc.X = algebraMap P (RatFunc ℂ) X / algebraMap P (RatFunc ℂ) 1
    simp
  | succ n ih =>
    rw [orbit, Function.iterate_succ_apply', ← orbit, ih, step]
    have hd := RatFunc.algebraMap_ne_zero (d_ne n)
    have hs : algebraMap P (RatFunc ℂ) (D n)^2 - algebraMap P (RatFunc ℂ) (A n)^2 ≠ 0 := by
      have hh := RatFunc.algebraMap_ne_zero (d_ne (n+1))
      change algebraMap P (RatFunc ℂ) ((D n)^2 - (A n)^2) ≠ 0 at hh
      simpa only [map_sub, map_pow] using hh
    change 2 * (algebraMap P (RatFunc ℂ) (A n) / algebraMap P (RatFunc ℂ) (D n)) /
      (1 - (algebraMap P (RatFunc ℂ) (A n) / algebraMap P (RatFunc ℂ) (D n))^2) =
      algebraMap P (RatFunc ℂ) (2*A n*D n) / algebraMap P (RatFunc ℂ) ((D n)^2 - (A n)^2)
    simp only [map_mul, map_sub, map_pow, map_ofNat]
    field_simp
    <;> ring

lemma roots_eq (n : ℕ) (z : ℂ) : (orbit n).denom.eval z = 0 ↔ (D n).eval z = 0 := by
  have hcross := (RatFunc.num_mul_eq_mul_denom_iff (d_ne n)).mpr (orbit_eq n)
  have hc := congrArg (Polynomial.eval z) hcross
  simp only [eval_mul] at hc
  constructor
  · intro h
    have hh := RatFunc.isCoprime_num_denom (orbit n)
    obtain ⟨a,b,hab⟩ := hh
    have hh := congrArg (Polynomial.eval z) hab
    simp only [eval_add, eval_mul, eval_one, h, mul_zero, add_zero] at hh
    rw [h, mul_zero] at hc
    rcases mul_eq_zero.mp hc with hh' | hh'
    · rw [hh', mul_zero] at hh; exact (zero_ne_one hh).elim
    · exact hh'
  · intro h
    rw [h, mul_zero] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (no_common n z h)

def F (n : ℕ) : P := A n - Polynomial.C Complex.I * D n

lemma f_next (n : ℕ) : F (n+1) = Polynomial.C Complex.I * F n ^ 2 := by
  have hi : (Polynomial.C Complex.I : P)^2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  change 2 * A n * D n - Polynomial.C Complex.I * (D n ^ 2 - A n ^ 2) =
    Polynomial.C Complex.I * (A n - Polynomial.C Complex.I * D n) ^ 2
  linear_combination (-(Polynomial.C Complex.I) * (D n)^2 + 2 * A n * D n) * hi

lemma f_ne (n : ℕ) : F n ≠ 0 := by
  induction n with
  | zero =>
    change X - Polynomial.C Complex.I * 1 ≠ 0
    simpa only [mul_one] using (X_sub_C_ne_zero Complex.I)
  | succ n ih => rw [f_next]; exact mul_ne_zero (by simp) (pow_ne_zero _ ih)

lemma f_dvd (n : ℕ) : (X - Polynomial.C Complex.I : P) ^ (2^n) ∣ F n := by
  induction n with
  | zero =>
    change (X - Polynomial.C Complex.I : P) ^ 1 ∣ X - Polynomial.C Complex.I * 1
    simp
  | succ n ih =>
    rw [f_next, pow_succ (2 : ℕ), pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ih 2) _

lemma d_I (n : ℕ) : (D n).eval Complex.I ≠ 0 := by
  intro h
  have hf : (F n).eval Complex.I = 0 := Polynomial.dvd_iff_isRoot.mp
    (dvd_trans (by simpa using (pow_dvd_pow (X - Polynomial.C Complex.I : P) (show 1 ≤ 2^n by positivity))) (f_dvd n))
  simp [F, h] at hf
  exact no_common n Complex.I h hf

lemma map_la (p : P) : intoRat p.toLaurent = algebraMap P (RatFunc ℂ) p := by
  induction p using Polynomial.induction_on with
  | C a => simp [intoRat]
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_X_pow, intoRat, LaurentPolynomial.eval₂_C_mul_T_n]
    simp only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, Units.val_mk0]

lemma rat_ne {a : L} (ha : a ≠ 0) : intoRat a ≠ 0 := by
  intro h
  obtain ⟨n,p,hp⟩ := LaurentPolynomial.exists_T_pow a
  have hm := congrArg intoRat hp
  rw [map_la, map_mul, h, zero_mul] at hm
  have hz := (RatFunc.algebraMap_injective ℂ).eq_iff.mp (by simpa using hm : algebraMap P (RatFunc ℂ) p = algebraMap P (RatFunc ℂ) 0)
  exact ha ((mul_eq_zero.mp (by simpa [hz] using hp.symm)).resolve_right (isUnit_T n).ne_zero)

lemma orbit_sparse (n : ℕ) (a b : L) (hb : b ≠ 0) (h : orbit n = intoRat a / intoRat b) :
    2^n < cardL (a - LaurentPolynomial.C Complex.I * b) := by
  let c := a - LaurentPolynomial.C Complex.I * b
  have he : intoRat c * algebraMap P (RatFunc ℂ) (D n) =
      intoRat b * algebraMap P (RatFunc ℂ) (F n) := by
    have hx := (div_eq_div_iff (rat_ne hb) (RatFunc.algebraMap_ne_zero (d_ne n))).mp (h.symm.trans (orbit_eq n))
    simp only [c, F, map_sub, map_mul, intoRat, LaurentPolynomial.eval₂_C, RatFunc.algebraMap_C] at *
    linear_combination hx
  have hc : c ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at he
    exact (mul_ne_zero (rat_ne hb) (RatFunc.algebraMap_ne_zero (f_ne n))) he.symm
  obtain ⟨s,p,hp⟩ := LaurentPolynomial.exists_T_pow c
  obtain ⟨t,q,hq⟩ := LaurentPolynomial.exists_T_pow b
  have hpp : p ≠ 0 := by
    intro hh
    exact (mul_ne_zero hc (isUnit_T s).ne_zero) (by simpa [hh] using hp.symm)
  have hpoly : p * D n * X^t = q * F n * X^s := by
    apply RatFunc.algebraMap_injective ℂ
    have hp' := congrArg intoRat hp
    have hq' := congrArg intoRat hq
    rw [map_la, map_mul, intoRat, LaurentPolynomial.eval₂_T_n] at hp' hq'
    simp only [Units.val_mk0] at hp' hq'
    change algebraMap P (RatFunc ℂ) p = intoRat c * RatFunc.X^s at hp'
    change algebraMap P (RatFunc ℂ) q = intoRat b * RatFunc.X^t at hq'
    simp only [map_mul, map_pow, RatFunc.algebraMap_X]
    rw [hp', hq']
    change (intoRat c * RatFunc.X^s) * algebraMap P (RatFunc ℂ) (D n) * RatFunc.X^t =
      (intoRat b * RatFunc.X^t) * algebraMap P (RatFunc ℂ) (F n) * RatFunc.X^s
    linear_combination (RatFunc.X : RatFunc ℂ)^s * RatFunc.X^t * he
  have hdiv : (X - Polynomial.C Complex.I : P) ^ (2^n) ∣ p * D n * X^t := by
    rw [hpoly]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (f_dvd n) q) _
  have hmul : p * D n * X^t ≠ 0 := mul_ne_zero (mul_ne_zero hpp (d_ne n)) (pow_ne_zero _ X_ne_zero)
  have hm := (Polynomial.le_rootMultiplicity_iff hmul).mpr hdiv
  rw [rootMultiplicity_mul hmul, rootMultiplicity_mul (mul_ne_zero hpp (d_ne n)),
    rootMultiplicity_eq_zero (d_I n), rootMultiplicity_eq_zero (p := (X^t : P)) (x := Complex.I) (by simp [IsRoot, Complex.I_ne_zero])] at hm
  have hs := sparse Complex.I Complex.I_ne_zero (2^n) p hpp ((Polynomial.le_rootMultiplicity_iff hpp).mp (by simpa using hm))
  rwa [← card_shift c s, ← hp, card_toLaurent]

end
end OMA.P_mo_324714

open OMA.P_mo_324714

theorem OMA.solution : type_of% @OMA.S_mo_324714.main := by
  refine ⟨(roots_eq 1 1).mpr (by change (1^2 - (X : P)^2).eval 1 = 0; norm_num), ?_, ?_⟩
  · intro z n hn
    have h := (roots_eq n z).mp hn
    apply (roots_eq (n+1) z).not.mpr
    change ((D n)^2 - (A n)^2).eval z ≠ 0
    simp [h, no_common n z h]
  · rintro ⟨l,N,hl,hN,q,y,hy,_,hsub⟩
    obtain ⟨B,hB⟩ := uniform_card (IsFractionRing.num (MvPolynomial (Fin l) ℂ) q -
      MvPolynomial.C Complex.I * (IsFractionRing.den (MvPolynomial (Fin l) ℂ) q : MvPolynomial (Fin l) ℂ))
    let k := max N B
    let v : Fin l → L := fun i => y ((k-1)*l+i.val)
    obtain ⟨hb,he⟩ := hsub k (le_max_left _ _)
    have h := orbit_sparse k _ _ hb he
    have hh := hB v (fun i => irreducible_card _ (hy _))
    simp only [map_sub, map_mul, MvPolynomial.aeval_C, ← LaurentPolynomial.C_eq_algebraMap] at hh
    exact (Nat.lt_of_lt_of_le h hh).not_ge ((le_max_right N B).trans (Nat.lt_two_pow_self (n := k)).le)
