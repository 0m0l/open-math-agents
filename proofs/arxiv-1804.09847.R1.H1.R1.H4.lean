import OMAReductions.R_arxiv_1804_09847_R1_H1_R1
import Mathlib

namespace OMA.W8Proof

open OMA.S_arxiv_1804_09847 Polynomial

section Basic

variable {K : Type} [Field K] [Fintype K]

private noncomputable def irredOfDegree (K : Type) [Field K] [Fintype K] (d : ℕ) : Finset K[X] :=
  open Classical in (monicOfDegree K d).filter Irreducible

private lemma five_le_card (hq : Fintype.card K % 4 = 1) : 5 ≤ Fintype.card K := by
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  omega

private lemma mem_monicOfDegree_iff {m : ℕ} {f : K[X]} :
    f ∈ monicOfDegree K m ↔ f.Monic ∧ f.natDegree = m := by
  classical
  constructor
  · intro hf
    unfold monicOfDegree at hf
    rw [Finset.mem_image] at hf
    obtain ⟨c, -, rfl⟩ := hf
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hcoeff : ∀ k : ℕ, m ≤ k → (∑ i : Fin m, C (c i) * X ^ (i : ℕ)).coeff k = 0 := by
        intro k hk
        rw [Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro i _
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      have hdeg_lt : (∑ i : Fin m, C (c i) * X ^ (i : ℕ)).degree < (X ^ m : K[X]).degree := by
        rw [Polynomial.degree_X_pow]
        exact (Polynomial.degree_lt_iff_coeff_zero _ m).2 hcoeff
      have hmon : (X ^ m + ∑ i : Fin m, C (c i) * X ^ (i : ℕ)).Monic :=
        (Polynomial.monic_X_pow m).add_of_left hdeg_lt
      have hdeg : (X ^ m + ∑ i : Fin m, C (c i) * X ^ (i : ℕ)).natDegree = m := by
        have hlt_nat : (∑ i : Fin m, C (c i) * X ^ (i : ℕ)).natDegree < (X ^ m : K[X]).natDegree := by
          rw [Polynomial.natDegree_X_pow]
          by_cases h0 : (∑ i : Fin m, C (c i) * X ^ (i : ℕ)) = 0
          · rw [h0, Polynomial.natDegree_zero]; exact Nat.pos_of_ne_zero hm
          · rw [Polynomial.natDegree_lt_iff_degree_lt h0]
            simpa [Polynomial.degree_X_pow] using hdeg_lt
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt_nat, Polynomial.natDegree_X_pow]
      exact ⟨hmon, hdeg⟩
  · rintro ⟨hm, hd⟩
    exact OMA.R_arxiv_1804_09847_R1.mem_monicOfDegree hm hd

private lemma card_monicOfDegree (m : ℕ) :
    (monicOfDegree K m).card = (Fintype.card K) ^ m := by
  classical
  unfold monicOfDegree
  rw [Finset.card_image_of_injective]
  · simp
  · intro c₁ c₂ h
    ext j
    have hj := congr_arg (fun p : K[X] => p.coeff (j : ℕ)) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow] at hj
    have h1 : (j : ℕ) ≠ m := ne_of_lt j.isLt
    simp only [h1, ↓reduceIte, zero_add] at hj
    have hsum : ∀ c : Fin m → K,
        (∑ i : Fin m, if (j : ℕ) = (i : ℕ) then c i else 0) = c j := by
      intro c
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have : (j : ℕ) ≠ (i : ℕ) := fun h' => hij (Fin.ext h'.symm)
        simp [this]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    rw [hsum c₁, hsum c₂] at hj
    exact hj

private lemma mem_irredOfDegree_iff {d : ℕ} {P : K[X]} :
    P ∈ irredOfDegree K d ↔ P.Monic ∧ P.natDegree = d ∧ Irreducible P := by
  classical
  unfold irredOfDegree
  rw [Finset.mem_filter, mem_monicOfDegree_iff, and_assoc]

private lemma isInH_of_mem_irred {n : ℕ} {P : K[X]} (hP : P ∈ irredOfDegree K n) :
    IsInH n P := by
  rw [mem_irredOfDegree_iff] at hP
  exact ⟨hP.1, hP.2.2.squarefree, hP.2.1⟩

omit [Fintype K] in
private lemma chi_one (D : K[X]) : chi D 1 = 1 := by
  unfold chi
  simp

omit [Fintype K] in
private lemma chi_mul (D : K[X]) {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    chi D (f * g) = chi D f * chi D g := by
  classical
  unfold chi
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hf hg, Multiset.map_add, Multiset.prod_add]

omit [Fintype K] in
private lemma chi_pow (D : K[X]) {f : K[X]} (hf : f ≠ 0) (k : ℕ) :
    chi D (f ^ k) = (chi D f) ^ k := by
  induction k with
  | zero => simp [chi_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, chi_mul D (pow_ne_zero k hf) hf, ih]

omit [Fintype K] in
private lemma chi_prod {ι : Type*} (D : K[X]) (s : Finset ι) (f : ι → K[X])
    (hf : ∀ i ∈ s, f i ≠ 0) :
    chi D (∏ i ∈ s, f i) = ∏ i ∈ s, chi D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    rw [chi_mul D ha0 hs0, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

omit [Fintype K] in
private lemma abs_residueSymbol_le_one (D P : K[X]) : |(residueSymbol D P : ℝ)| ≤ 1 := by
  unfold residueSymbol
  split_ifs <;> norm_num

omit [Fintype K] in
private lemma abs_chi_le_one (D f : K[X]) : |(chi D f : ℝ)| ≤ 1 := by
  classical
  unfold chi
  rw [Int.cast_multiset_prod, Multiset.map_map]
  set m : Multiset ℝ :=
    (UniqueFactorizationMonoid.normalizedFactors f).map (fun P => (residueSymbol D P : ℝ))
  have hm : ∀ x ∈ m, |x| ≤ 1 := by
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨P, _, rfl⟩ := hx
    exact abs_residueSymbol_le_one D P
  change |m.prod| ≤ 1
  clear_value m
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, abs_mul]
    have ha : |a| ≤ 1 := hm a (Multiset.mem_cons_self a s)
    have hs : |s.prod| ≤ 1 := ih (fun x hx => hm x (Multiset.mem_cons_of_mem hx))
    calc |a| * |s.prod| ≤ 1 * 1 := mul_le_mul ha hs (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

omit [Fintype K] in
open Classical in
private lemma monic_of_mem_normalizedFactors {f P : K[X]}
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors f) : P.Monic := by
  have hnorm : normalize P = P :=
    UniqueFactorizationMonoid.normalize_normalized_factor P hP
  have hne : P ≠ 0 := (UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP).ne_zero
  rw [← hnorm]
  exact Polynomial.monic_normalize hne

omit [Fintype K] in
private lemma eq_of_associated_monic {P Q : K[X]} (hPM : P.Monic) (hQM : Q.Monic)
    (h : Associated P Q) : P = Q := by
  obtain ⟨u, hu⟩ := h
  have hu_deg : (u : K[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have hu_lc : (u : K[X]).leadingCoeff = 1 := by
    have := congr_arg Polynomial.leadingCoeff hu
    rw [Polynomial.leadingCoeff_mul, hPM.leadingCoeff, hQM.leadingCoeff, one_mul] at this
    exact this
  have hu1 : (u : K[X]) = 1 := Polynomial.eq_one_of_monic_natDegree_zero hu_lc hu_deg
  rw [hu1, mul_one] at hu
  exact hu

omit [Fintype K] in
private lemma chi_sq_eq_one_of_not_dvd {Q B : K[X]} (hQM : Q.Monic) (hQI : Irreducible Q)
    (hndvd : ¬ Q ∣ B) : (chi Q B) ^ 2 = 1 := by
  classical
  unfold chi
  rw [← Multiset.prod_map_pow]
  apply Multiset.prod_eq_one
  intro x hx
  rw [Multiset.mem_map] at hx
  obtain ⟨P, hP, rfl⟩ := hx
  have hPI : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
  have hPM : P.Monic := monic_of_mem_normalizedFactors hP
  have hPdvdB : P ∣ B := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
  have hPndvdQ : ¬ P ∣ Q := by
    intro hdvd
    have hassoc : Associated P Q := hPI.associated_of_dvd hQI hdvd
    have heq : P = Q := eq_of_associated_monic hPM hQM hassoc
    rw [heq] at hPdvdB
    exact hndvd hPdvdB
  unfold residueSymbol
  rw [if_neg hPndvdQ]
  split_ifs <;> norm_num

omit [Fintype K] in
open Classical in
private lemma normalizedFactors_prod_monic_irred (S : Finset K[X])
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    UniqueFactorizationMonoid.normalizedFactors (∏ P ∈ S, P) = S.val := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.insert_val_of_notMem ha]
    have haM : a.Monic := (hS a (Finset.mem_insert_self a s)).1
    have haI : Irreducible a := (hS a (Finset.mem_insert_self a s)).2
    have hs0 : (∏ P ∈ s, P) ≠ 0 :=
      (Polynomial.monic_prod_of_monic s id fun P hP => (hS P (Finset.mem_insert_of_mem hP)).1).ne_zero
    rw [UniqueFactorizationMonoid.normalizedFactors_mul haM.ne_zero hs0,
      UniqueFactorizationMonoid.normalizedFactors_irreducible haI,
      haM.normalize_eq_self, ih (fun P hP => hS P (Finset.mem_insert_of_mem hP))]
    rfl

omit [Fintype K] in
open Classical in
private lemma normalizedFactors_prod_pow_monic_irred (S : Finset K[X]) (e : K[X] → ℕ)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    UniqueFactorizationMonoid.normalizedFactors (∏ P ∈ S, P ^ e P) =
      ∑ P ∈ S, Multiset.replicate (e P) P := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have haM : a.Monic := (hS a (Finset.mem_insert_self a s)).1
    have haI : Irreducible a := (hS a (Finset.mem_insert_self a s)).2
    have ha0 : a ^ e a ≠ 0 := pow_ne_zero _ haM.ne_zero
    have hs0 : (∏ P ∈ s, P ^ e P) ≠ 0 :=
      (Polynomial.monic_prod_of_monic s (fun P => P ^ e P) fun P hP =>
        (hS P (Finset.mem_insert_of_mem hP)).1.pow _).ne_zero
    rw [UniqueFactorizationMonoid.normalizedFactors_mul ha0 hs0,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible haI,
      haM.normalize_eq_self, ih (fun P hP => hS P (Finset.mem_insert_of_mem hP))]
    simp [Multiset.nsmul_singleton]

omit [Fintype K] in
private lemma squarefree_prod_monic_irred (S : Finset K[X])
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    Squarefree (∏ P ∈ S, P) := by
  classical
  have h0 : (∏ P ∈ S, P) ≠ 0 :=
    (Polynomial.monic_prod_of_monic S id fun P hP => (hS P hP).1).ne_zero
  rw [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors h0,
    normalizedFactors_prod_monic_irred S hS]
  exact S.nodup

omit [Fintype K] in
private lemma monic_multiset_prod {m : Multiset K[X]} (hm : ∀ P ∈ m, P.Monic) :
    m.prod.Monic := by
  induction m using Multiset.induction_on with
  | empty => exact Polynomial.monic_one
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (hm a (Multiset.mem_cons_self a s)).mul
      (ih fun P hP => hm P (Multiset.mem_cons_of_mem hP))

omit [Fintype K] in
open Classical in
private lemma prod_normalizedFactors_of_monic {H : K[X]} (hH : H.Monic) :
    (UniqueFactorizationMonoid.normalizedFactors H).prod = H := by
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hH.ne_zero
  have hms : (UniqueFactorizationMonoid.normalizedFactors H).prod.Monic :=
    monic_multiset_prod fun P hP => monic_of_mem_normalizedFactors hP
  exact eq_of_associated_monic hms hH hassoc

omit [Fintype K] in
private lemma sqfree_part_decomp {H : K[X]} (hH : H.Monic) :
    ∃ G B : K[X], G.Monic ∧ B.Monic ∧ Squarefree G ∧ H = G * B ^ 2 := by
  classical
  set s := UniqueFactorizationMonoid.normalizedFactors H
  set S := s.toFinset
  let G : K[X] := ∏ P ∈ S.filter (fun P => s.count P % 2 = 1), P
  let B : K[X] := ∏ P ∈ S, P ^ (s.count P / 2)
  have hmonS : ∀ P ∈ S, P.Monic := fun P hP =>
    monic_of_mem_normalizedFactors (Multiset.mem_toFinset.1 hP)
  have hirrS : ∀ P ∈ S, Irreducible P := fun P hP =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor P (Multiset.mem_toFinset.1 hP)
  have hGM : G.Monic := Polynomial.monic_prod_of_monic _ _ (fun P hP =>
    hmonS P (Finset.mem_filter.1 hP).1)
  have hBM : B.Monic := Polynomial.monic_prod_of_monic _ _ (fun P hP =>
    (hmonS P hP).pow _)
  have hGsq : Squarefree G :=
    squarefree_prod_monic_irred _ fun P hP =>
      ⟨hmonS P (Finset.mem_filter.1 hP).1, hirrS P (Finset.mem_filter.1 hP).1⟩
  have hprod : s.prod = H := prod_normalizedFactors_of_monic hH
  have hEq : H = G * B ^ 2 := by
    rw [← hprod, Finset.prod_multiset_count]
    change (∏ P ∈ S, P ^ s.count P) =
      (∏ P ∈ S.filter (fun P => s.count P % 2 = 1), P) * (∏ P ∈ S, P ^ (s.count P / 2)) ^ 2
    rw [← Finset.prod_pow]
    have hGeq : (∏ P ∈ S.filter (fun P => s.count P % 2 = 1), P) =
        ∏ P ∈ S, P ^ (s.count P % 2) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun P => s.count P % 2 = 1)]
      have h1 : (∏ P ∈ S.filter (fun P => s.count P % 2 = 1), P ^ (s.count P % 2)) =
          ∏ P ∈ S.filter (fun P => s.count P % 2 = 1), P := by
        apply Finset.prod_congr rfl
        intro P hP
        rw [(Finset.mem_filter.1 hP).2, pow_one]
      have h2 : (∏ P ∈ S.filter (fun P => ¬ s.count P % 2 = 1), P ^ (s.count P % 2)) = 1 := by
        apply Finset.prod_eq_one
        intro P hP
        have hmod : s.count P % 2 = 0 := by
          have := (Finset.mem_filter.1 hP).2; omega
        rw [hmod, pow_zero]
      rw [h1, h2, mul_one]
    rw [hGeq, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro P _
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  exact ⟨G, B, hGM, hBM, hGsq, hEq⟩

private lemma card_irred_dvd_le {n : ℕ} {B : K[X]} (hB : B ≠ 0) :
    open Classical in ((irredOfDegree K n).filter (fun Q => Q ∣ B)).card * n ≤ B.natDegree := by
  classical
  set S := (irredOfDegree K n).filter (fun Q => Q ∣ B)
  have hS : ∀ Q ∈ S, Q.Monic ∧ Q.natDegree = n ∧ Irreducible Q ∧ Q ∣ B := by
    intro Q hQ
    rcases Finset.mem_filter.1 hQ with ⟨hQ1, hQ2⟩
    rw [mem_irredOfDegree_iff] at hQ1
    exact ⟨hQ1.1, hQ1.2.1, hQ1.2.2, hQ2⟩
  have hcop : (S : Set K[X]).Pairwise (Function.onFun IsCoprime id) := by
    intro P hP Q hQ hne
    have hPI := (hS P hP).2.2.1
    have hQI := (hS Q hQ).2.2.1
    have hPM := (hS P hP).1
    have hQM := (hS Q hQ).1
    have hndvd : ¬ P ∣ Q := fun hd =>
      hne (eq_of_associated_monic hPM hQM (hPI.associated_of_dvd hQI hd))
    have hg_dvd_P : EuclideanDomain.gcd P Q ∣ P := EuclideanDomain.gcd_dvd_left P Q
    have hg_dvd_Q : EuclideanDomain.gcd P Q ∣ Q := EuclideanDomain.gcd_dvd_right P Q
    rcases hg_dvd_P with ⟨t, ht⟩
    rcases hPI.isUnit_or_isUnit ht with hgU | htU
    · obtain ⟨u, hu⟩ := hgU
      refine ⟨EuclideanDomain.gcdA P Q * (u⁻¹ : K[X]ˣ),
        EuclideanDomain.gcdB P Q * (u⁻¹ : K[X]ˣ), ?_⟩
      have hab : EuclideanDomain.gcd P Q = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q :=
        EuclideanDomain.gcd_eq_gcd_ab P Q
      calc EuclideanDomain.gcdA P Q * ↑u⁻¹ * P + EuclideanDomain.gcdB P Q * ↑u⁻¹ * Q
          = (P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q) * ↑u⁻¹ := by ring
        _ = EuclideanDomain.gcd P Q * ↑u⁻¹ := by rw [← hab]
        _ = (u : K[X]) * ↑u⁻¹ := by rw [← hu]
        _ = 1 := Units.mul_inv u
    · obtain ⟨u, rfl⟩ := htU
      have hPg : P ∣ EuclideanDomain.gcd P Q :=
        ⟨(u⁻¹ : K[X]ˣ), by
          calc EuclideanDomain.gcd P Q
              = (EuclideanDomain.gcd P Q * ↑u) * ↑u⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
            _ = P * ↑u⁻¹ := by rw [← ht]⟩
      exact absurd (dvd_trans hPg hg_dvd_Q) hndvd
  have hdvd : (∏ Q ∈ S, Q) ∣ B :=
    Finset.prod_dvd_of_coprime hcop (fun Q hQ => (hS Q hQ).2.2.2)
  have hdeg : (∏ Q ∈ S, Q).natDegree = S.card * n := by
    rw [Polynomial.natDegree_prod S (fun Q => Q) (fun Q hQ => (hS Q hQ).1.ne_zero)]
    calc ∑ Q ∈ S, Q.natDegree = ∑ _Q ∈ S, n := Finset.sum_congr rfl (fun Q hQ => (hS Q hQ).2.1)
      _ = S.card * n := by simp
  rw [← hdeg]
  exact Polynomial.natDegree_le_of_dvd hdvd hB

end Basic

section PrimePoly

variable {K : Type} [Field K] [Fintype K]

private def frobIter (L : Type*) [CommSemiring L] (p : ℕ) [ExpChar L p] : ℕ → (L →+* L)
  | 0 => RingHom.id L
  | k + 1 => (frobenius L p).comp (frobIter L p k)

private lemma frobIter_apply {L : Type*} [CommSemiring L] (p : ℕ) [ExpChar L p] (k : ℕ) (x : L) :
    frobIter L p k x = x ^ (p ^ k) := by
  induction k with
  | zero => simp [frobIter]
  | succ k ih =>
    simp only [frobIter, RingHom.comp_apply, frobenius_def, ih, ← pow_mul, pow_succ]

private lemma irred_dvd_X_pow_card_pow_sub_X_iff {P : K[X]} {n : ℕ}
    (hPM : P.Monic) (hPI : Irreducible P) (hn : 0 < n) :
    P ∣ X ^ ((Fintype.card K) ^ n) - X ↔ P.natDegree ∣ n := by
  classical
  set q := Fintype.card K
  have hq_gt1 : 1 < q := Fintype.one_lt_card
  have : Fact (Irreducible P) := ⟨hPI⟩
  let L := AdjoinRoot P
  let pb := AdjoinRoot.powerBasis hPM.ne_zero
  let : Fintype L := Fintype.ofEquiv (Fin pb.dim → K) pb.basis.equivFun.symm
  have hcardL : Fintype.card L = q ^ P.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]
    rfl
  have hdeg_pos : 0 < P.natDegree := by
    by_contra h0
    have hd0 : P.natDegree = 0 := by omega
    exact not_irreducible_one (Polynomial.eq_one_of_monic_natDegree_zero hPM hd0 ▸ hPI)
  let α : L := AdjoinRoot.root P
  have hdvd_iff : P ∣ X ^ (q ^ n) - X ↔ α ^ (q ^ n) = α := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    simp [α, sub_eq_zero]
  rw [hdvd_iff]
  have hpow_d : ∀ (k : ℕ) (x : L), x ^ (q ^ (P.natDegree * k)) = x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Nat.mul_succ, pow_add, pow_mul, ih, ← hcardL, FiniteField.pow_card]
  constructor
  · intro hα
    obtain ⟨p, hp_char⟩ : ∃ p : ℕ, CharP K p := ⟨ringChar K, ringChar.charP K⟩
    have : CharP K p := hp_char
    obtain ⟨m, hp_prime, hq_eq⟩ := FiniteField.card K p
    have : Fact (Nat.Prime p) := ⟨hp_prime⟩
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    let frobq : L →+* L := frobIter L p ((m : ℕ) * n)
    have hfrobq_apply : ∀ x : L, frobq x = x ^ (q ^ n) := by
      intro x
      rw [show frobq x = x ^ (p ^ ((m : ℕ) * n)) from frobIter_apply p ((m : ℕ) * n) x,
        pow_mul, ← hq_eq]
    have hfix_K : ∀ c : K, frobq (algebraMap K L c) = algebraMap K L c := by
      intro c
      rw [hfrobq_apply, ← map_pow]
      congr 1
      clear * -
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_mul, ih, FiniteField.pow_card]
    have hfix_L : ∀ x : L, x ^ (q ^ n) = x := by
      intro x
      obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [← hfrobq_apply, ← AdjoinRoot.aeval_eq]
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ ih₁ ih₂ =>
        rw [map_add, map_add, ih₁, ih₂]
      | monomial k c =>
        rw [Polynomial.aeval_monomial, map_mul, map_pow, hfix_K]
        congr 1
        rw [hfrobq_apply]
        change (α ^ (q ^ n)) ^ k = α ^ k
        rw [hα]
    set d := P.natDegree
    set r := n % d
    have hrem : ∀ x : L, x ^ (q ^ r) = x := by
      intro x
      have hdiv : d * (n / d) + r = n := Nat.div_add_mod n d
      have h1 : x ^ (q ^ n) = (x ^ (q ^ r)) ^ (q ^ (d * (n / d))) := by
        rw [← pow_mul, ← pow_add, add_comm, hdiv]
      rw [hpow_d (n / d) (x ^ (q ^ r))] at h1
      rw [← h1, hfix_L x]
    by_contra hndvd
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    have hr_lt : r < d := Nat.mod_lt n hdeg_pos
    let g : L[X] := X ^ (q ^ r) - X
    have hqr_gt1 : 1 < q ^ r := one_lt_pow₀ hq_gt1 (Nat.ne_of_gt hr_pos)
    have hg_deg : g.natDegree = q ^ r := by
      have hlt : (X : L[X]).natDegree < (X ^ (q ^ r) : L[X]).natDegree := by
        simpa using hqr_gt1
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hg_ne0 : g ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hg_deg
      omega
    have hroots : ∀ x : L, x ∈ g.roots := by
      intro x
      rw [Polynomial.mem_roots hg_ne0]
      simp [g, hrem x]
    have hcard_le : Fintype.card L ≤ g.roots.card := by
      calc Fintype.card L = (Finset.univ : Finset L).card := rfl
        _ ≤ g.roots.toFinset.card := Finset.card_le_card fun x _ => Multiset.mem_toFinset.2 (hroots x)
        _ ≤ g.roots.card := Multiset.toFinset_card_le _
    have hlt_card : q ^ r < q ^ d := Nat.pow_lt_pow_right hq_gt1 hr_lt
    have hle_deg : g.roots.card ≤ g.natDegree := Polynomial.card_roots' g
    omega
  · rintro ⟨k, rfl⟩
    exact hpow_d k α

private lemma sum_divisors_mul_card_irred {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d * (irredOfDegree K d).card = (Fintype.card K) ^ n := by
  classical
  set q := Fintype.card K
  have hq_gt1 : 1 < q := Fintype.one_lt_card
  have hqn_gt1 : 1 < q ^ n := one_lt_pow₀ hq_gt1 (Nat.ne_of_gt hn)
  let F : K[X] := X ^ (q ^ n) - X
  have hF_mon : F.Monic := by
    have hlt : (X : K[X]).degree < (X ^ (q ^ n) : K[X]).degree := by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.2 hqn_gt1
    exact (Polynomial.monic_X_pow (q ^ n)).sub_of_left hlt
  have hF_deg : F.natDegree = q ^ n := by
    have hlt : (X : K[X]).natDegree < (X ^ (q ^ n) : K[X]).natDegree := by
      simpa using hqn_gt1
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hq_cast0 : ((q : ℕ) : K) = 0 := by
    obtain ⟨p, hp_char⟩ : ∃ p : ℕ, CharP K p := ⟨ringChar K, ringChar.charP K⟩
    have : CharP K p := hp_char
    obtain ⟨m, _, hq_eq⟩ := FiniteField.card K p
    rw [show q = p ^ (m : ℕ) from hq_eq, Nat.cast_pow, CharP.cast_eq_zero K p,
      zero_pow (Nat.ne_of_gt m.pos)]
  have hF_deriv : Polynomial.derivative F = -1 := by
    simp only [F, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      Nat.cast_pow, hq_cast0, zero_pow (Nat.ne_of_gt hn), map_zero, zero_mul, zero_sub]
  have hF_sq : Squarefree F := by
    have hsep : F.Separable := by
      rw [Polynomial.Separable, hF_deriv]
      exact ⟨0, -1, by ring⟩
    exact hsep.squarefree
  set S := (UniqueFactorizationMonoid.normalizedFactors F).toFinset
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors F).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hF_mon.ne_zero).1 hF_sq
  have hF_prod : ∏ P ∈ S, P = F := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_id', Multiset.toFinset_val,
      Multiset.dedup_eq_self.2 hnodup]
    exact prod_normalizedFactors_of_monic hF_mon
  have hS_eq : S = n.divisors.biUnion (irredOfDegree K) := by
    ext P
    rw [Multiset.mem_toFinset, Finset.mem_biUnion]
    constructor
    · intro hP
      have hPM : P.Monic := monic_of_mem_normalizedFactors hP
      have hPI : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
      have hPdvd : P ∣ F := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
      have hddvd : P.natDegree ∣ n :=
        (irred_dvd_X_pow_card_pow_sub_X_iff hPM hPI hn).1 hPdvd
      exact ⟨P.natDegree, Nat.mem_divisors.2 ⟨hddvd, Nat.ne_of_gt hn⟩,
        mem_irredOfDegree_iff.2 ⟨hPM, rfl, hPI⟩⟩
    · rintro ⟨d, hd, hP⟩
      rw [mem_irredOfDegree_iff] at hP
      rw [Nat.mem_divisors] at hd
      have hPdvd : P ∣ F :=
        (irred_dvd_X_pow_card_pow_sub_X_iff hP.1 hP.2.2 hn).2 (hP.2.1.symm ▸ hd.1)
      have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        hP.1.ne_zero hF_mon.ne_zero).1 hPdvd
      rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hP.2.2,
        hP.1.normalize_eq_self] at hle
      exact Multiset.mem_of_le hle (Multiset.mem_singleton_self P)
  have hdisj : Set.PairwiseDisjoint (n.divisors : Set ℕ) (irredOfDegree K) := by
    intro d₁ _ d₂ _ hne
    change Disjoint (irredOfDegree K d₁) (irredOfDegree K d₂)
    rw [Finset.disjoint_left]
    intro P h1 h2
    rw [mem_irredOfDegree_iff] at h1 h2
    exact hne (h1.2.1.symm.trans h2.2.1)
  calc ∑ d ∈ n.divisors, d * (irredOfDegree K d).card
      = ∑ d ∈ n.divisors, ∑ P ∈ irredOfDegree K d, P.natDegree := by
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_congr rfl (fun P hP => (mem_irredOfDegree_iff.1 hP).2.1)]
        simp [mul_comm]
    _ = ∑ P ∈ n.divisors.biUnion (irredOfDegree K), P.natDegree :=
        (Finset.sum_biUnion hdisj).symm
    _ = ∑ P ∈ S, P.natDegree := by rw [hS_eq]
    _ = (∏ P ∈ S, P).natDegree :=
        (Polynomial.natDegree_prod S (fun P => P) fun P hP =>
          (monic_of_mem_normalizedFactors (Multiset.mem_toFinset.1 hP)).ne_zero).symm
    _ = F.natDegree := by rw [hF_prod]
    _ = q ^ n := hF_deg

private lemma mul_card_irred_le {d : ℕ} (hd : 0 < d) :
    d * (irredOfDegree K d).card ≤ (Fintype.card K) ^ d := by
  have hmem : d ∈ d.divisors := Nat.mem_divisors.2 ⟨dvd_refl d, Nat.ne_of_gt hd⟩
  calc d * (irredOfDegree K d).card
      ≤ ∑ k ∈ d.divisors, k * (irredOfDegree K k).card :=
        Finset.single_le_sum (f := fun k => k * (irredOfDegree K k).card)
          (fun _ _ => Nat.zero_le _) hmem
    _ = (Fintype.card K) ^ d := sum_divisors_mul_card_irred hd

private lemma sum_geom_Icc_le (q : ℝ) (hq : 5 ≤ q) (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, q ^ d ≤ 2 * q ^ m := by
  have hq1 : (1 : ℝ) < q := by linarith
  have hsub : Finset.Icc 1 m ⊆ Finset.range (m + 1) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    rw [Finset.mem_range]
    omega
  calc ∑ d ∈ Finset.Icc 1 m, q ^ d
      ≤ ∑ d ∈ Finset.range (m + 1), q ^ d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (q ^ (m + 1) - 1) / (q - 1) := geom_sum_eq (ne_of_gt hq1) (m + 1)
    _ ≤ q ^ (m + 1) / (q - 1) := by
        gcongr
        linarith
    _ = (q / (q - 1)) * q ^ m := by rw [pow_succ]; ring
    _ ≤ 2 * q ^ m := by
        gcongr
        rw [div_le_iff₀ (by linarith)]
        linarith

private lemma sum_proper_divisors_le (hq : Fintype.card K % 4 = 1) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors.erase n, (d : ℝ) * ((irredOfDegree K d).card : ℝ) ≤
      2 * Real.sqrt (Fintype.card K) ^ n := by
  have hq5 : (5 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast five_le_card hq
  set q := (Fintype.card K : ℝ)
  have hsub : n.divisors.erase n ⊆ Finset.Icc 1 (n / 2) := by
    intro d hd
    rw [Finset.mem_erase, Nat.mem_divisors] at hd
    rcases hd with ⟨hne, ⟨k, hk⟩, -⟩
    rw [Finset.mem_Icc]
    have hd_pos : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp at hk; omega
      · exact hpos
    have hk_ge2 : 2 ≤ k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp at hk; omega
      · rcases eq_or_ne k 1 with rfl | hk1
        · simp at hk; exact absurd hk.symm hne
        · omega
    have h2d : 2 * d ≤ n := by nlinarith
    exact ⟨hd_pos, by omega⟩
  calc ∑ d ∈ n.divisors.erase n, (d : ℝ) * ((irredOfDegree K d).card : ℝ)
      ≤ ∑ d ∈ n.divisors.erase n, q ^ d := by
        apply Finset.sum_le_sum
        intro d hd
        have hd_pos : 0 < d := (Finset.mem_Icc.1 (hsub hd)).1
        have hnat := mul_card_irred_le (K := K) hd_pos
        change (d : ℝ) * ((irredOfDegree K d).card : ℝ) ≤ (Fintype.card K : ℝ) ^ d
        exact_mod_cast hnat
    _ ≤ ∑ d ∈ Finset.Icc 1 (n / 2), q ^ d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 * q ^ (n / 2) := sum_geom_Icc_le q hq5 (n / 2)
    _ = 2 * (Real.sqrt q ^ 2) ^ (n / 2) := by
        rw [Real.sq_sqrt (by linarith)]
    _ = 2 * Real.sqrt q ^ (2 * (n / 2)) := by rw [← pow_mul]
    _ ≤ 2 * Real.sqrt q ^ n := by
        gcongr
        · exact Real.one_le_sqrt.2 (by linarith)
        · omega

private lemma card_irred_ge (hq : Fintype.card K % 4 = 1) {n : ℕ} (hn : 2 ≤ n) :
    (Fintype.card K : ℝ) ^ n / (2 * (n : ℝ)) ≤ ((irredOfDegree K n).card : ℝ) := by
  have hq5 : (5 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast five_le_card hq
  set q := (Fintype.card K : ℝ)
  have hn_pos : 0 < n := by omega
  have hsum : (n : ℝ) * ((irredOfDegree K n).card : ℝ) +
      ∑ d ∈ n.divisors.erase n, (d : ℝ) * ((irredOfDegree K d).card : ℝ) = q ^ n := by
    have hmem : n ∈ n.divisors := Nat.mem_divisors.2 ⟨dvd_refl n, Nat.ne_of_gt hn_pos⟩
    have h1 := Finset.add_sum_erase n.divisors
      (fun d => (d : ℝ) * ((irredOfDegree K d).card : ℝ)) hmem
    rw [h1]
    have hnat := sum_divisors_mul_card_irred (K := K) hn_pos
    change ∑ d ∈ n.divisors, (d : ℝ) * ((irredOfDegree K d).card : ℝ) = (Fintype.card K : ℝ) ^ n
    exact_mod_cast hnat
  have hprop := sum_proper_divisors_le hq hn_pos
  have hsq_ge : (4 : ℝ) ≤ Real.sqrt q ^ n := by
    calc (4 : ℝ) ≤ q := by linarith
      _ = Real.sqrt q ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ ≤ Real.sqrt q ^ n := pow_le_pow_right₀ (Real.one_le_sqrt.2 (by linarith)) hn
  have h2sq : 2 * Real.sqrt q ^ n ≤ q ^ n / 2 := by
    have hsq_sq : Real.sqrt q ^ n * Real.sqrt q ^ n = q ^ n := by
      rw [← pow_two, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by linarith)]
    nlinarith
  have hmul : q ^ n / 2 ≤ (n : ℝ) * ((irredOfDegree K n).card : ℝ) := by linarith
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  rw [div_le_iff₀ (by positivity)]
  linarith

end PrimePoly

section CharSum

variable {K : Type} [Field K] [Fintype K]

open Classical in
private lemma sum_chi_irred_bound (hq : Fintype.card K % 4 = 1)
    {A : ℝ} (hA : 1 ≤ A)
    (hWeil : ∀ D : K[X], D.Monic → Squarefree D → 0 < D.natDegree → ∀ k : ℕ, 0 < k →
      |∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d)| ≤
        A * D.natDegree * Real.sqrt (Fintype.card K) ^ k)
    (hRecip : ∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A)
    {n : ℕ} (hn : 0 < n) {H G B : K[X]}
    (hGM : G.Monic) (hBM : B.Monic) (hGsq : Squarefree G) (hGdeg : 0 < G.natDegree)
    (hH : H = G * B ^ 2) :
    |∑ Q ∈ irredOfDegree K n, (chi Q H : ℝ)| ≤
      (((A + 1) * H.natDegree + 2) / (n : ℝ)) * Real.sqrt (Fintype.card K) ^ n := by
  have hq5 : (5 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast five_le_card hq
  set q := (Fintype.card K : ℝ)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hdiff1 : |∑ Q ∈ irredOfDegree K n, (chi Q H : ℝ) -
      ∑ Q ∈ irredOfDegree K n, (chi G Q : ℝ)| ≤ 2 * (B.natDegree : ℝ) / (n : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∑ Q ∈ irredOfDegree K n, ((chi Q H : ℝ) - (chi G Q : ℝ)) =
        ∑ Q ∈ (irredOfDegree K n).filter (fun Q => Q ∣ B), ((chi Q H : ℝ) - (chi G Q : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (irredOfDegree K n) (fun Q => Q ∣ B)]
      have hzero : ∑ Q ∈ (irredOfDegree K n).filter (fun Q => ¬ Q ∣ B),
          ((chi Q H : ℝ) - (chi G Q : ℝ)) = 0 := by
        apply Finset.sum_eq_zero
        intro Q hQ
        rcases Finset.mem_filter.1 hQ with ⟨hQmem, hndvd⟩
        rw [mem_irredOfDegree_iff] at hQmem
        have hchi : chi Q H = chi G Q := by
          rw [hH, chi_mul Q hGM.ne_zero (pow_ne_zero 2 hBM.ne_zero),
            chi_pow Q hBM.ne_zero 2,
            chi_sq_eq_one_of_not_dvd hQmem.1 hQmem.2.2 hndvd, mul_one,
            hRecip Q G hQmem.1 hGM]
        rw [hchi, sub_self]
      rw [hzero, add_zero]
    rw [hsplit]
    calc |∑ Q ∈ (irredOfDegree K n).filter (fun Q => Q ∣ B), ((chi Q H : ℝ) - (chi G Q : ℝ))|
        ≤ ∑ Q ∈ (irredOfDegree K n).filter (fun Q => Q ∣ B), |(chi Q H : ℝ) - (chi G Q : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _Q ∈ (irredOfDegree K n).filter (fun Q => Q ∣ B), (2 : ℝ) := by
          apply Finset.sum_le_sum
          intro Q _
          calc |(chi Q H : ℝ) - (chi G Q : ℝ)|
              ≤ |(chi Q H : ℝ)| + |(chi G Q : ℝ)| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (abs_chi_le_one Q H) (abs_chi_le_one G Q)
            _ = 2 := by norm_num
      _ = (((irredOfDegree K n).filter (fun Q => Q ∣ B)).card : ℝ) * 2 := by simp
      _ ≤ 2 * (B.natDegree : ℝ) / (n : ℝ) := by
          have hcard : (((irredOfDegree K n).filter (fun Q => Q ∣ B)).card : ℝ) * (n : ℝ) ≤
              (B.natDegree : ℝ) := by exact_mod_cast card_irred_dvd_le (K := K) (n := n) hBM.ne_zero
          rw [le_div_iff₀ hnR]
          linarith
  have hweilG := hWeil G hGM hGsq hGdeg n hn
  have hmem_n : n ∈ n.divisors := Nat.mem_divisors.2 ⟨dvd_refl n, Nat.ne_of_gt hn⟩
  have hsplit_weil :
      (∑ d ∈ n.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi G P : ℝ) ^ (n / d)) =
      (n : ℝ) * (∑ Q ∈ irredOfDegree K n, (chi G Q : ℝ)) +
      ∑ d ∈ n.divisors.erase n, ∑ P ∈ irredOfDegree K d,
          (d : ℝ) * (chi G P : ℝ) ^ (n / d) := by
    rw [← Finset.add_sum_erase _ _ hmem_n]
    congr 1
    · rw [Nat.div_self hn, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Q _
      simp
  have hprop_bound : |∑ d ∈ n.divisors.erase n, ∑ P ∈ irredOfDegree K d,
      (d : ℝ) * (chi G P : ℝ) ^ (n / d)| ≤ 2 * Real.sqrt q ^ n := by
    calc |∑ d ∈ n.divisors.erase n, ∑ P ∈ irredOfDegree K d,
            (d : ℝ) * (chi G P : ℝ) ^ (n / d)|
        ≤ ∑ d ∈ n.divisors.erase n, |∑ P ∈ irredOfDegree K d,
            (d : ℝ) * (chi G P : ℝ) ^ (n / d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ n.divisors.erase n, ∑ P ∈ irredOfDegree K d,
            |(d : ℝ) * (chi G P : ℝ) ^ (n / d)| :=
          Finset.sum_le_sum fun d _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ n.divisors.erase n, ∑ _P ∈ irredOfDegree K d, (d : ℝ) := by
          apply Finset.sum_le_sum; intro d _
          apply Finset.sum_le_sum; intro P _
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d), abs_pow]
          calc (d : ℝ) * |(chi G P : ℝ)| ^ (n / d)
              ≤ (d : ℝ) * 1 ^ (n / d) := by
                gcongr
                exact abs_chi_le_one G P
            _ = (d : ℝ) := by simp
      _ = ∑ d ∈ n.divisors.erase n, (d : ℝ) * ((irredOfDegree K d).card : ℝ) := by
          apply Finset.sum_congr rfl; intro d _; simp [mul_comm]
      _ ≤ 2 * Real.sqrt q ^ n := sum_proper_divisors_le hq hn
  have hG_bound : |∑ Q ∈ irredOfDegree K n, (chi G Q : ℝ)| ≤
      ((A * G.natDegree + 2) / (n : ℝ)) * Real.sqrt q ^ n := by
    have htri : (n : ℝ) * |∑ Q ∈ irredOfDegree K n, (chi G Q : ℝ)| ≤
        (A * G.natDegree + 2) * Real.sqrt q ^ n := by
      set X := (n : ℝ) * (∑ Q ∈ irredOfDegree K n, (chi G Q : ℝ))
      set Y := ∑ d ∈ n.divisors.erase n, ∑ P ∈ irredOfDegree K d,
        (d : ℝ) * (chi G P : ℝ) ^ (n / d)
      have h1 : |X| ≤ |X + Y| + |Y| := by
        simpa [add_sub_cancel_right] using abs_sub (X + Y) Y
      have hXabs : |X| = (n : ℝ) * |∑ Q ∈ irredOfDegree K n, (chi G Q : ℝ)| := by
        rw [abs_mul, abs_of_pos hnR]
      rw [hsplit_weil] at hweilG
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hnR]
    linarith
  have hdeg_eq : H.natDegree = G.natDegree + 2 * B.natDegree := by
    rw [hH, Polynomial.natDegree_mul hGM.ne_zero (pow_ne_zero 2 hBM.ne_zero),
      Polynomial.natDegree_pow]
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt q ^ n :=
    one_le_pow₀ (Real.one_le_sqrt.2 (by linarith))
  have hfinal : |∑ Q ∈ irredOfDegree K n, (chi Q H : ℝ)| ≤
      |∑ Q ∈ irredOfDegree K n, (chi Q H : ℝ) - ∑ Q ∈ irredOfDegree K n, (chi G Q : ℝ)| +
      |∑ Q ∈ irredOfDegree K n, (chi G Q : ℝ)| := by
    simpa [sub_add_cancel] using
      abs_add_le (∑ Q ∈ irredOfDegree K n, (chi Q H : ℝ) - ∑ Q ∈ irredOfDegree K n, (chi G Q : ℝ))
        (∑ Q ∈ irredOfDegree K n, (chi G Q : ℝ))
  have hG_le : (G.natDegree : ℝ) ≤ (H.natDegree : ℝ) := by exact_mod_cast (by omega : G.natDegree ≤ H.natDegree)
  have h2B_le : 2 * (B.natDegree : ℝ) ≤ (H.natDegree : ℝ) := by exact_mod_cast (by omega : 2 * B.natDegree ≤ H.natDegree)
  have h2B_bound : 2 * (B.natDegree : ℝ) / (n : ℝ) ≤
      ((H.natDegree : ℝ) / (n : ℝ)) * Real.sqrt q ^ n := by
    calc 2 * (B.natDegree : ℝ) / (n : ℝ)
        ≤ (H.natDegree : ℝ) / (n : ℝ) := by gcongr
      _ = ((H.natDegree : ℝ) / (n : ℝ)) * 1 := (mul_one _).symm
      _ ≤ ((H.natDegree : ℝ) / (n : ℝ)) * Real.sqrt q ^ n := by gcongr
  have hAG_le : ((A * G.natDegree + 2) / (n : ℝ)) * Real.sqrt q ^ n ≤
      ((A * H.natDegree + 2) / (n : ℝ)) * Real.sqrt q ^ n := by
    gcongr
  calc |∑ Q ∈ irredOfDegree K n, (chi Q H : ℝ)|
      ≤ 2 * (B.natDegree : ℝ) / (n : ℝ) + ((A * G.natDegree + 2) / (n : ℝ)) * Real.sqrt q ^ n := by
        linarith
    _ ≤ ((H.natDegree : ℝ) / (n : ℝ)) * Real.sqrt q ^ n +
        ((A * H.natDegree + 2) / (n : ℝ)) * Real.sqrt q ^ n := by linarith
    _ = (((A + 1) * H.natDegree + 2) / (n : ℝ)) * Real.sqrt q ^ n := by ring

end CharSum

section SmoothAndEuler

variable {K : Type} [Field K] [Fintype K]

private noncomputable def primesLE (K : Type) [Field K] [Fintype K] (M : ℕ) : Finset K[X] :=
  open Classical in (Finset.Icc 1 M).biUnion (irredOfDegree K)

private lemma mem_primesLE_iff {M : ℕ} {P : K[X]} :
    P ∈ primesLE K M ↔ P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ M := by
  classical
  unfold primesLE
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨d, hd, hP⟩
    rw [Finset.mem_Icc] at hd
    rw [mem_irredOfDegree_iff] at hP
    exact ⟨hP.1, hP.2.2, hP.2.1 ▸ hd.1, hP.2.1 ▸ hd.2⟩
  · rintro ⟨hM, hI, h1, h2⟩
    exact ⟨P.natDegree, Finset.mem_Icc.2 ⟨h1, h2⟩, mem_irredOfDegree_iff.2 ⟨hM, rfl, hI⟩⟩

private lemma pairwiseDisjoint_irred (s : Finset ℕ) :
    Set.PairwiseDisjoint (s : Set ℕ) (irredOfDegree K) := by
  intro d₁ _ d₂ _ hne
  change Disjoint (irredOfDegree K d₁) (irredOfDegree K d₂)
  rw [Finset.disjoint_left]
  intro P h1 h2
  rw [mem_irredOfDegree_iff] at h1 h2
  exact hne (h1.2.1.symm.trans h2.2.1)

private lemma sum_primesLE_eq {M : ℕ} {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ P ∈ primesLE K M, f P.natDegree =
      ∑ d ∈ Finset.Icc 1 M, (irredOfDegree K d).card • f d := by
  classical
  unfold primesLE
  rw [Finset.sum_biUnion (pairwiseDisjoint_irred (K := K) (Finset.Icc 1 M))]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_congr rfl fun P hP => congr_arg f (mem_irredOfDegree_iff.1 hP).2.1]
  simp

private lemma card_primesLE_eq (M : ℕ) :
    (primesLE K M).card = ∑ d ∈ Finset.Icc 1 M, (irredOfDegree K d).card := by
  have := sum_primesLE_eq (K := K) (M := M) (fun _ => (1 : ℕ))
  simpa using this

private lemma nat_le_five_pow (k : ℕ) : k ≤ 5 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by norm_num)
    rw [pow_succ]
    omega

private lemma card_primesLE_le (hq : Fintype.card K % 4 = 1) {M : ℕ} (hM : 1 ≤ M) :
    ((primesLE K M).card : ℝ) ≤ 8 * (Fintype.card K : ℝ) ^ M / (M : ℝ) := by
  have hq5 : (5 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast five_le_card hq
  set q := (Fintype.card K : ℝ)
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  rw [card_primesLE_eq, Nat.cast_sum]
  have hpart : Finset.Icc 1 M = Finset.Icc 1 (M / 2) ∪ Finset.Icc (M / 2 + 1) M := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (M / 2)) (Finset.Icc (M / 2 + 1) M) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    rw [Finset.mem_Icc] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  have hfirst : ∑ d ∈ Finset.Icc 1 (M / 2), ((irredOfDegree K d).card : ℝ) ≤ 4 * q ^ M / (M : ℝ) := by
    have h1 : ∑ d ∈ Finset.Icc 1 (M / 2), ((irredOfDegree K d).card : ℝ) ≤ 2 * q ^ (M / 2) := by
      calc ∑ d ∈ Finset.Icc 1 (M / 2), ((irredOfDegree K d).card : ℝ)
          ≤ ∑ d ∈ Finset.Icc 1 (M / 2), q ^ d := by
            apply Finset.sum_le_sum; intro d hd
            have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
            have hle := mul_card_irred_le (K := K) hd1
            have hle' : (irredOfDegree K d).card ≤ (Fintype.card K) ^ d :=
              le_trans (Nat.le_mul_of_pos_left _ hd1) hle
            change ((irredOfDegree K d).card : ℝ) ≤ (Fintype.card K : ℝ) ^ d
            exact_mod_cast hle'
        _ ≤ 2 * q ^ (M / 2) := sum_geom_Icc_le q hq5 (M / 2)
    have hM_le : (M : ℝ) ≤ 2 * q ^ (M - M / 2) := by
      have hnat : M ≤ 2 * 5 ^ (M - M / 2) := by
        have h1' : M ≤ 2 * (M - M / 2) := by omega
        exact le_trans h1' (Nat.mul_le_mul_left 2 (nat_le_five_pow (M - M / 2)))
      have hreal : (M : ℝ) ≤ 2 * (5 : ℝ) ^ (M - M / 2) := by exact_mod_cast hnat
      calc (M : ℝ) ≤ 2 * (5 : ℝ) ^ (M - M / 2) := hreal
        _ ≤ 2 * q ^ (M - M / 2) := by gcongr
    have hq_split : q ^ (M / 2) * q ^ (M - M / 2) = q ^ M := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self M 2)]
    calc ∑ d ∈ Finset.Icc 1 (M / 2), ((irredOfDegree K d).card : ℝ)
        ≤ 2 * q ^ (M / 2) := h1
      _ ≤ 4 * q ^ M / (M : ℝ) := by
          rw [le_div_iff₀ hMR]
          have : (2 * q ^ (M / 2)) * (M : ℝ) ≤ (2 * q ^ (M / 2)) * (2 * q ^ (M - M / 2)) :=
            mul_le_mul_of_nonneg_left hM_le (by positivity)
          linarith [show (2 * q ^ (M / 2)) * (2 * q ^ (M - M / 2)) = 4 * q ^ M by
            calc (2 * q ^ (M / 2)) * (2 * q ^ (M - M / 2))
                = 4 * (q ^ (M / 2) * q ^ (M - M / 2)) := by ring
              _ = 4 * q ^ M := by rw [hq_split]]
  have hsecond : ∑ d ∈ Finset.Icc (M / 2 + 1) M, ((irredOfDegree K d).card : ℝ) ≤ 4 * q ^ M / (M : ℝ) := by
    calc ∑ d ∈ Finset.Icc (M / 2 + 1) M, ((irredOfDegree K d).card : ℝ)
        ≤ ∑ d ∈ Finset.Icc (M / 2 + 1) M, (2 / (M : ℝ)) * q ^ d := by
          apply Finset.sum_le_sum; intro d hd
          have hd_mem := Finset.mem_Icc.1 hd
          have hd_pos : 0 < d := by omega
          have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd_pos
          have hM_le_2d : (M : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : M ≤ 2 * d)
          have hpi : (d : ℝ) * ((irredOfDegree K d).card : ℝ) ≤ q ^ d := by
            have := mul_card_irred_le (K := K) hd_pos
            change (d : ℝ) * ((irredOfDegree K d).card : ℝ) ≤ (Fintype.card K : ℝ) ^ d
            exact_mod_cast this
          have h1 : ((irredOfDegree K d).card : ℝ) ≤ q ^ d / (d : ℝ) := by
            rw [le_div_iff₀ hdR]; linarith
          have h2 : q ^ d / (d : ℝ) ≤ (2 / (M : ℝ)) * q ^ d := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hdR hMR]
            nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ q) d]
          exact le_trans h1 h2
      _ = (2 / (M : ℝ)) * ∑ d ∈ Finset.Icc (M / 2 + 1) M, q ^ d := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / (M : ℝ)) * ∑ d ∈ Finset.Icc 1 M, q ^ d := by
          gcongr; omega
      _ ≤ (2 / (M : ℝ)) * (2 * q ^ M) := by gcongr; exact sum_geom_Icc_le q hq5 M
      _ = 4 * q ^ M / (M : ℝ) := by ring
  calc ∑ d ∈ Finset.Icc 1 (M / 2), ((irredOfDegree K d).card : ℝ) +
          ∑ d ∈ Finset.Icc (M / 2 + 1) M, ((irredOfDegree K d).card : ℝ)
      ≤ 4 * q ^ M / (M : ℝ) + 4 * q ^ M / (M : ℝ) := add_le_add hfirst hsecond
    _ = 8 * q ^ M / (M : ℝ) := by ring

private lemma sum_deg_primesLE_le (hq : Fintype.card K % 4 = 1) (M : ℕ) :
    ((∑ P ∈ primesLE K M, P.natDegree : ℕ) : ℝ) ≤ 2 * (Fintype.card K : ℝ) ^ M := by
  have hq5 : (5 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast five_le_card hq
  set q := (Fintype.card K : ℝ)
  rw [sum_primesLE_eq (K := K) (M := M) (fun d => d)]
  simp only [smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  calc ∑ d ∈ Finset.Icc 1 M, ((irredOfDegree K d).card : ℝ) * (d : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 M, q ^ d := by
        apply Finset.sum_le_sum; intro d hd
        have hd_pos : 0 < d := (Finset.mem_Icc.1 hd).1
        have := mul_card_irred_le (K := K) hd_pos
        rw [mul_comm]
        change (d : ℝ) * ((irredOfDegree K d).card : ℝ) ≤ (Fintype.card K : ℝ) ^ d
        exact_mod_cast this
    _ ≤ 2 * q ^ M := sum_geom_Icc_le q hq5 M

private def isMSmooth (K : Type) [Field K] [Fintype K] (M : ℕ) (f : K[X]) : Prop :=
  open Classical in ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors f, P ∈ primesLE K M

private lemma exists_subset_sq_of_isMSmooth {M n : ℕ} {f : K[X]}
    (hfM : f.Monic) (hfdeg : f.natDegree < n) (hsm : isMSmooth K M f) :
    ∃ S ∈ (primesLE K M).powerset, ∃ B : K[X],
      B.Monic ∧ B.natDegree < n ∧ f * (∏ P ∈ S, P) = B ^ 2 := by
  classical
  set s := UniqueFactorizationMonoid.normalizedFactors f
  set T := s.toFinset
  let S : Finset K[X] := T.filter (fun P => s.count P % 2 = 1)
  let B : K[X] := ∏ P ∈ T, P ^ ((s.count P + 1) / 2)
  have hT_sub : T ⊆ primesLE K M := fun P hP => hsm P (Multiset.mem_toFinset.1 hP)
  have hS_mem : S ∈ (primesLE K M).powerset :=
    Finset.mem_powerset.2 (Finset.Subset.trans (Finset.filter_subset _ _) hT_sub)
  have hT_mon : ∀ P ∈ T, P.Monic := fun P hP =>
    monic_of_mem_normalizedFactors (Multiset.mem_toFinset.1 hP)
  have hBM : B.Monic := Polynomial.monic_prod_of_monic T _ fun P hP => (hT_mon P hP).pow _
  have hf_eq : f = ∏ P ∈ T, P ^ s.count P := by
    rw [← prod_normalizedFactors_of_monic hfM, Finset.prod_multiset_count]
  have hS_eq : ∏ P ∈ S, P = ∏ P ∈ T, P ^ (s.count P % 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun P => s.count P % 2 = 1)]
    have h1 : (∏ P ∈ S, P ^ (s.count P % 2)) = ∏ P ∈ S, P :=
      Finset.prod_congr rfl fun P hP => by rw [(Finset.mem_filter.1 hP).2, pow_one]
    have h2 : (∏ P ∈ T.filter (fun P => ¬ s.count P % 2 = 1), P ^ (s.count P % 2)) = 1 :=
      Finset.prod_eq_one fun P hP => by
        have := (Finset.mem_filter.1 hP).2
        have hmod : s.count P % 2 = 0 := by omega
        rw [hmod, pow_zero]
    rw [h1, h2, mul_one]
  have hmul : f * (∏ P ∈ S, P) = B ^ 2 := by
    rw [hf_eq, hS_eq, ← Finset.prod_mul_distrib]
    change (∏ P ∈ T, P ^ s.count P * P ^ (s.count P % 2)) = (∏ P ∈ T, P ^ ((s.count P + 1) / 2)) ^ 2
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro P _
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  have hBdeg : B.natDegree ≤ f.natDegree := by
    have hB_d : B.natDegree = ∑ P ∈ T, ((s.count P + 1) / 2) * P.natDegree := by
      rw [Polynomial.natDegree_prod T _ fun P hP => pow_ne_zero _ (hT_mon P hP).ne_zero]
      apply Finset.sum_congr rfl
      intro P _
      rw [Polynomial.natDegree_pow]
    have hf_d : f.natDegree = ∑ P ∈ T, s.count P * P.natDegree := by
      conv_lhs => rw [hf_eq]
      rw [Polynomial.natDegree_prod T _ fun P hP => pow_ne_zero _ (hT_mon P hP).ne_zero]
      apply Finset.sum_congr rfl
      intro P _
      rw [Polynomial.natDegree_pow]
    rw [hB_d, hf_d]
    apply Finset.sum_le_sum
    intro P hP
    have hpos : 1 ≤ s.count P := Multiset.count_pos.2 (Multiset.mem_toFinset.1 hP)
    exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨S, hS_mem, B, hBM, lt_of_le_of_lt hBdeg hfdeg, hmul⟩

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := (ha x (Finset.mem_insert_self x s)).1
    have hx1 : a x ≤ 1 := (ha x (Finset.mem_insert_self x s)).2
    have hs := ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi => (ha i (Finset.mem_insert_of_mem hi)).1
    have h1 : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hs (by linarith)
    nlinarith

private lemma log_inv_one_sub_diff {a b : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    -Real.log (1 - b) - -Real.log (1 - a) ≤ 2 * (b - a) := by
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hdiv : -Real.log (1 - b) - -Real.log (1 - a) = Real.log ((1 - a) / (1 - b)) := by
    rw [Real.log_div h1a.ne' h1b.ne']; ring
  rw [hdiv]
  calc Real.log ((1 - a) / (1 - b))
      ≤ (1 - a) / (1 - b) - 1 := Real.log_le_sub_one_of_pos (div_pos h1a h1b)
    _ = (b - a) / (1 - b) := by field_simp; ring
    _ ≤ (b - a) / (1 / 2) := by
        gcongr
        linarith
    _ = 2 * (b - a) := by ring

private lemma alpha_pow_sub_one_le {M d : ℕ} (hM : 1 ≤ M) (hd : d ≤ M) :
    (1 + (M : ℝ)⁻¹) ^ d - 1 ≤ 3 * (d : ℝ) / (M : ℝ) := by
  set α := 1 + (M : ℝ)⁻¹
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have hα1 : 1 ≤ α := by
    have : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
    linarith
  have hαM : α ^ M ≤ 3 := by
    have h1 : α ≤ Real.exp ((M : ℝ)⁻¹) := by
      simpa [α, add_comm] using Real.add_one_le_exp ((M : ℝ)⁻¹)
    calc α ^ M ≤ (Real.exp ((M : ℝ)⁻¹)) ^ M := pow_le_pow_left₀ (by linarith) h1 M
      _ = Real.exp ((M : ℝ) * (M : ℝ)⁻¹) := (Real.exp_nat_mul _ M).symm
      _ = Real.exp 1 := by rw [mul_inv_cancel₀ hMR.ne']
      _ ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hgeom : (∑ j ∈ Finset.range d, α ^ j) * (α - 1) = α ^ d - 1 :=
    geom_sum_mul α d
  have hsum_le : ∑ j ∈ Finset.range d, α ^ j ≤ (d : ℝ) * 3 := by
    calc ∑ j ∈ Finset.range d, α ^ j
        ≤ ∑ _j ∈ Finset.range d, (3 : ℝ) := by
          apply Finset.sum_le_sum; intro j hj
          have hjM : j ≤ M := le_trans (le_of_lt (Finset.mem_range.1 hj)) hd
          exact le_trans (pow_le_pow_right₀ hα1 hjM) hαM
      _ = (d : ℝ) * 3 := by simp
  have hαsub : α - 1 = (M : ℝ)⁻¹ := by simp [α]
  calc α ^ d - 1 = (∑ j ∈ Finset.range d, α ^ j) * (M : ℝ)⁻¹ := by rw [← hgeom, hαsub]
    _ ≤ ((d : ℝ) * 3) * (M : ℝ)⁻¹ := by gcongr
    _ = 3 * (d : ℝ) / (M : ℝ) := by ring

private lemma prod_shifted_le_exp6 (hq : Fintype.card K % 4 = 1) {M : ℕ} (hM : 4 ≤ M) :
    ∏ P ∈ primesLE K M, (1 - ((1 + (M : ℝ)⁻¹) / (Fintype.card K : ℝ)) ^ P.natDegree)⁻¹ ≤
      Real.exp 6 * ∏ P ∈ primesLE K M, (1 - ((Fintype.card K : ℝ) ^ P.natDegree)⁻¹)⁻¹ := by
  have hq5 : (5 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast five_le_card hq
  set q := (Fintype.card K : ℝ)
  set α := 1 + (M : ℝ)⁻¹
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by omega)
  have hα_ge1 : 1 ≤ α := by
    have : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
    linarith
  have hα_le : α ≤ 5 / 4 := by
    have h4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have : (M : ℝ)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h4
    linarith
  have hαq_le : α / q ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hαq_pos : 0 < α / q := div_pos (by linarith) (by linarith)
  have hterm_pos1 : ∀ P ∈ primesLE K M, 0 < 1 - (α / q) ^ P.natDegree := by
    intro P hP
    have hd1 : 1 ≤ P.natDegree := (mem_primesLE_iff.1 hP).2.2.1
    have hle : (α / q) ^ P.natDegree ≤ (α / q) ^ 1 :=
      pow_le_pow_of_le_one hαq_pos.le (by linarith) hd1
    rw [pow_one] at hle; linarith
  have hterm_pos2 : ∀ P ∈ primesLE K M, 0 < 1 - (q ^ P.natDegree)⁻¹ := by
    intro P hP
    have hd1 : 1 ≤ P.natDegree := (mem_primesLE_iff.1 hP).2.2.1
    have hqd : 1 < q ^ P.natDegree := one_lt_pow₀ (by linarith) (by omega)
    have : (q ^ P.natDegree)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hqd
    linarith
  have hP1_pos : 0 < ∏ P ∈ primesLE K M, (1 - (α / q) ^ P.natDegree)⁻¹ :=
    Finset.prod_pos fun P hP => inv_pos.2 (hterm_pos1 P hP)
  have hP2_pos : 0 < ∏ P ∈ primesLE K M, (1 - (q ^ P.natDegree)⁻¹)⁻¹ :=
    Finset.prod_pos fun P hP => inv_pos.2 (hterm_pos2 P hP)
  rw [← Real.log_le_log_iff hP1_pos (mul_pos (Real.exp_pos 6) hP2_pos),
    Real.log_mul (Real.exp_pos 6).ne' hP2_pos.ne', Real.log_exp]
  rw [Real.log_prod fun P hP => (inv_pos.2 (hterm_pos1 P hP)).ne',
    Real.log_prod fun P hP => (inv_pos.2 (hterm_pos2 P hP)).ne']
  have hdiff_le : ∑ P ∈ primesLE K M,
      (Real.log (1 - (α / q) ^ P.natDegree)⁻¹ - Real.log (1 - (q ^ P.natDegree)⁻¹)⁻¹) ≤ 6 := by
    calc ∑ P ∈ primesLE K M,
            (Real.log (1 - (α / q) ^ P.natDegree)⁻¹ - Real.log (1 - (q ^ P.natDegree)⁻¹)⁻¹)
        = ∑ P ∈ primesLE K M,
            (-Real.log (1 - (α / q) ^ P.natDegree) - -Real.log (1 - (q ^ P.natDegree)⁻¹)) := by
          apply Finset.sum_congr rfl; intro P _; simp [Real.log_inv]
      _ ≤ ∑ P ∈ primesLE K M, (6 * (P.natDegree : ℝ) / (M : ℝ)) * (q ^ P.natDegree)⁻¹ := by
          apply Finset.sum_le_sum; intro P hP
          have hd1 : 1 ≤ P.natDegree := (mem_primesLE_iff.1 hP).2.2.1
          have hdM : P.natDegree ≤ M := (mem_primesLE_iff.1 hP).2.2.2
          have ha_nn : 0 ≤ (q ^ P.natDegree)⁻¹ := by positivity
          have hab : (q ^ P.natDegree)⁻¹ ≤ (α / q) ^ P.natDegree := by
            rw [div_pow, div_eq_mul_inv]
            calc (q ^ P.natDegree)⁻¹ = 1 * (q ^ P.natDegree)⁻¹ := (one_mul _).symm
              _ ≤ α ^ P.natDegree * (q ^ P.natDegree)⁻¹ := by
                gcongr; exact one_le_pow₀ hα_ge1
          have hb_le : (α / q) ^ P.natDegree ≤ 1 / 2 :=
            le_trans (pow_le_pow_of_le_one hαq_pos.le (by linarith) hd1) (by simpa using hαq_le)
          have hlog := log_inv_one_sub_diff ha_nn hab hb_le
          have hsub : (α / q) ^ P.natDegree - (q ^ P.natDegree)⁻¹ =
              (α ^ P.natDegree - 1) * (q ^ P.natDegree)⁻¹ := by
            rw [div_pow, div_eq_mul_inv]; ring
          have hαd := alpha_pow_sub_one_le (by omega : 1 ≤ M) hdM
          calc -Real.log (1 - (α / q) ^ P.natDegree) - -Real.log (1 - (q ^ P.natDegree)⁻¹)
              ≤ 2 * ((α ^ P.natDegree - 1) * (q ^ P.natDegree)⁻¹) := by rwa [hsub] at hlog
            _ ≤ 2 * ((3 * (P.natDegree : ℝ) / (M : ℝ)) * (q ^ P.natDegree)⁻¹) := by gcongr
            _ = (6 * (P.natDegree : ℝ) / (M : ℝ)) * (q ^ P.natDegree)⁻¹ := by ring
      _ = ∑ d ∈ Finset.Icc 1 M, ((irredOfDegree K d).card : ℝ) *
            ((6 * (d : ℝ) / (M : ℝ)) * (q ^ d)⁻¹) := by
          rw [sum_primesLE_eq (K := K) (M := M) (fun d => (6 * (d : ℝ) / (M : ℝ)) * (q ^ d)⁻¹)]
          apply Finset.sum_congr rfl; intro d _; simp [nsmul_eq_mul]
      _ ≤ ∑ _d ∈ Finset.Icc 1 M, (6 / (M : ℝ)) := by
          apply Finset.sum_le_sum; intro d hd
          have hd_pos : 0 < d := (Finset.mem_Icc.1 hd).1
          have hpi : (d : ℝ) * ((irredOfDegree K d).card : ℝ) ≤ q ^ d := by
            have := mul_card_irred_le (K := K) hd_pos
            change (d : ℝ) * ((irredOfDegree K d).card : ℝ) ≤ (Fintype.card K : ℝ) ^ d
            exact_mod_cast this
          have hqd_pos : 0 < q ^ d := by positivity
          calc ((irredOfDegree K d).card : ℝ) * ((6 * (d : ℝ) / (M : ℝ)) * (q ^ d)⁻¹)
              = (6 / (M : ℝ)) * (((d : ℝ) * ((irredOfDegree K d).card : ℝ)) * (q ^ d)⁻¹) := by ring
            _ ≤ (6 / (M : ℝ)) * (q ^ d * (q ^ d)⁻¹) := by gcongr
            _ = 6 / (M : ℝ) := by rw [mul_inv_cancel₀ hqd_pos.ne', mul_one]
      _ = 6 := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          field_simp [hMR.ne']
  rw [Finset.sum_sub_distrib] at hdiff_le
  linarith

private noncomputable def polyOfExp (M n : ℕ) (e : primesLE K M → Fin n) : K[X] :=
  ∏ P : primesLE K M, (P : K[X]) ^ (e P : ℕ)

private lemma polyOfExp_monic {M n : ℕ} (e : primesLE K M → Fin n) :
    (polyOfExp (K := K) M n e).Monic := by
  unfold polyOfExp
  exact Polynomial.monic_prod_of_monic Finset.univ _ fun P _ =>
    (mem_primesLE_iff.1 P.2).1.pow _

private lemma polyOfExp_natDegree {M n : ℕ} (e : primesLE K M → Fin n) :
    (polyOfExp (K := K) M n e).natDegree =
      ∑ P : primesLE K M, (e P : ℕ) * (P : K[X]).natDegree := by
  unfold polyOfExp
  rw [Polynomial.natDegree_prod Finset.univ _ fun P _ =>
    pow_ne_zero _ (mem_primesLE_iff.1 P.2).1.ne_zero]
  apply Finset.sum_congr rfl
  intro P _
  rw [Polynomial.natDegree_pow]

private lemma polyOfExp_isMSmooth {M n : ℕ} (e : primesLE K M → Fin n) :
    isMSmooth K M (polyOfExp (K := K) M n e) := by
  classical
  let e' : K[X] → ℕ := fun P => if h : P ∈ primesLE K M then (e ⟨P, h⟩ : ℕ) else 0
  have hprod : polyOfExp (K := K) M n e = ∏ P ∈ primesLE K M, P ^ e' P := by
    unfold polyOfExp
    rw [← Finset.prod_coe_sort (primesLE K M) (fun P => P ^ e' P)]
    apply Finset.prod_congr rfl
    intro P _
    simp [e', P.2]
  intro Q hQ
  rw [hprod, normalizedFactors_prod_pow_monic_irred (primesLE K M) e'
    (fun P hP => ⟨(mem_primesLE_iff.1 hP).1, (mem_primesLE_iff.1 hP).2.1⟩)] at hQ
  rw [Multiset.mem_sum] at hQ
  obtain ⟨P, hP, hQP⟩ := hQ
  have heq : Q = P := Multiset.eq_of_mem_replicate hQP
  rwa [heq]

private lemma polyOfExp_injective (M n : ℕ) :
    Function.Injective (polyOfExp (K := K) M n) := by
  classical
  intro e₁ e₂ heq
  ext P₀
  let e₁' : K[X] → ℕ := fun P => if h : P ∈ primesLE K M then (e₁ ⟨P, h⟩ : ℕ) else 0
  let e₂' : K[X] → ℕ := fun P => if h : P ∈ primesLE K M then (e₂ ⟨P, h⟩ : ℕ) else 0
  have h1 : polyOfExp (K := K) M n e₁ = ∏ P ∈ primesLE K M, P ^ e₁' P := by
    unfold polyOfExp
    rw [← Finset.prod_coe_sort (primesLE K M) (fun P => P ^ e₁' P)]
    exact Finset.prod_congr rfl fun P _ => by simp [e₁', P.2]
  have h2 : polyOfExp (K := K) M n e₂ = ∏ P ∈ primesLE K M, P ^ e₂' P := by
    unfold polyOfExp
    rw [← Finset.prod_coe_sort (primesLE K M) (fun P => P ^ e₂' P)]
    exact Finset.prod_congr rfl fun P _ => by simp [e₂', P.2]
  have hnf := congr_arg (fun p => Multiset.count (P₀ : K[X])
    (UniqueFactorizationMonoid.normalizedFactors p)) heq
  rw [h1, h2,
    normalizedFactors_prod_pow_monic_irred (primesLE K M) e₁'
      (fun P hP => ⟨(mem_primesLE_iff.1 hP).1, (mem_primesLE_iff.1 hP).2.1⟩),
    normalizedFactors_prod_pow_monic_irred (primesLE K M) e₂'
      (fun P hP => ⟨(mem_primesLE_iff.1 hP).1, (mem_primesLE_iff.1 hP).2.1⟩)] at hnf
  have hcount : ∀ f : K[X] → ℕ,
      Multiset.count (P₀ : K[X]) (∑ P ∈ primesLE K M, Multiset.replicate (f P) P) = f (P₀ : K[X]) := by
    intro f
    rw [Multiset.count_sum']
    rw [Finset.sum_eq_single (P₀ : K[X])]
    · simp
    · intro P _ hne
      rw [Multiset.count_eq_zero]
      intro hmem
      exact hne (Multiset.eq_of_mem_replicate hmem).symm
    · intro hnot; exact absurd P₀.2 hnot
  rw [hcount e₁', hcount e₂'] at hnf
  simpa [e₁', e₂', P₀.2] using hnf

open Classical in
private lemma mertens_prod_bounds (hq : Fintype.card K % 4 = 1)
    {B : ℝ}
    (hMertens : ∀ M : ℕ, 0 < M →
      |(∑ d ∈ Finset.Icc 1 M, (((monicOfDegree K d).filter Irreducible).card : ℝ) *
          -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹)) - Real.log M -
          Real.eulerMascheroniConstant| ≤ B / M)
    {M : ℕ} (hM : 1 ≤ M) (hMB : B ≤ (M : ℝ)) :
    Real.exp Real.eulerMascheroniConstant * (M : ℝ) - Real.exp Real.eulerMascheroniConstant * B ≤
      ∏ P ∈ primesLE K M, (1 - ((Fintype.card K : ℝ) ^ P.natDegree)⁻¹)⁻¹ ∧
    ∏ P ∈ primesLE K M, (1 - ((Fintype.card K : ℝ) ^ P.natDegree)⁻¹)⁻¹ ≤
      3 * Real.exp Real.eulerMascheroniConstant * (M : ℝ) := by
  have hq5 : (5 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast five_le_card hq
  set q := (Fintype.card K : ℝ)
  set γ := Real.eulerMascheroniConstant
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  set P_M : ℝ := ∏ P ∈ primesLE K M, (1 - (q ^ P.natDegree)⁻¹)⁻¹
  have hterm_pos : ∀ P ∈ primesLE K M, 0 < 1 - (q ^ P.natDegree)⁻¹ := by
    intro P hP
    have hd1 : 1 ≤ P.natDegree := (mem_primesLE_iff.1 hP).2.2.1
    have hqd : 1 < q ^ P.natDegree := one_lt_pow₀ (by linarith) (by omega)
    have : (q ^ P.natDegree)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hqd
    linarith
  have hPM_pos : 0 < P_M := Finset.prod_pos fun P hP => inv_pos.2 (hterm_pos P hP)
  have hlogPM : Real.log P_M = ∑ d ∈ Finset.Icc 1 M,
      (((monicOfDegree K d).filter Irreducible).card : ℝ) * -Real.log (1 - (q ^ d)⁻¹) := by
    rw [Real.log_prod fun P hP => (inv_pos.2 (hterm_pos P hP)).ne']
    have h1 : ∑ P ∈ primesLE K M, Real.log (1 - (q ^ P.natDegree)⁻¹)⁻¹ =
        ∑ P ∈ primesLE K M, -Real.log (1 - (q ^ P.natDegree)⁻¹) :=
      Finset.sum_congr rfl fun P _ => Real.log_inv _
    rw [h1, sum_primesLE_eq (K := K) (M := M) (fun d => -Real.log (1 - (q ^ d)⁻¹))]
    apply Finset.sum_congr rfl; intro d _
    simp [nsmul_eq_mul, irredOfDegree]
  have hMert := hMertens M hM
  rw [← hlogPM, abs_le] at hMert
  constructor
  · have h1 : Real.log (M : ℝ) + γ - B / (M : ℝ) ≤ Real.log P_M := by linarith
    have h2 : Real.exp (Real.log (M : ℝ) + γ - B / (M : ℝ)) ≤ P_M := by
      rw [← Real.exp_log hPM_pos]
      exact Real.exp_le_exp.2 h1
    have h3 : Real.exp (Real.log (M : ℝ) + γ - B / (M : ℝ)) =
        (M : ℝ) * Real.exp γ * Real.exp (-(B / (M : ℝ))) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hMR]
    have h4 : 1 - B / (M : ℝ) ≤ Real.exp (-(B / (M : ℝ))) := by
      linarith [Real.add_one_le_exp (-(B / (M : ℝ)))]
    have h5 : (M : ℝ) * Real.exp γ * (1 - B / (M : ℝ)) ≤ P_M := by
      calc (M : ℝ) * Real.exp γ * (1 - B / (M : ℝ))
          ≤ (M : ℝ) * Real.exp γ * Real.exp (-(B / (M : ℝ))) := by gcongr
        _ = Real.exp (Real.log (M : ℝ) + γ - B / (M : ℝ)) := h3.symm
        _ ≤ P_M := h2
    have h6 : (M : ℝ) * Real.exp γ * (1 - B / (M : ℝ)) = Real.exp γ * (M : ℝ) - Real.exp γ * B := by
      field_simp [hMR.ne']
    linarith
  · have h1 : Real.log P_M ≤ Real.log (M : ℝ) + γ + 1 := by
      have hBM1 : B / (M : ℝ) ≤ 1 := (div_le_one hMR).2 hMB
      linarith
    have h2 : P_M ≤ Real.exp (Real.log (M : ℝ) + γ + 1) := by
      rw [← Real.exp_log hPM_pos]
      exact Real.exp_le_exp.2 h1
    rw [Real.exp_add, Real.exp_add, Real.exp_log hMR] at h2
    have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc P_M ≤ (M : ℝ) * Real.exp γ * Real.exp 1 := h2
      _ ≤ (M : ℝ) * Real.exp γ * 3 := by gcongr
      _ = 3 * Real.exp γ * (M : ℝ) := by ring

open Classical in
private lemma prod_geom_eq_sum_exp (M n : ℕ) (r : ℝ) :
    ∏ P : primesLE K M, ∑ j : Fin n, (r ^ (P : K[X]).natDegree) ^ (j : ℕ) =
      ∑ e : primesLE K M → Fin n,
        r ^ (∑ P : primesLE K M, (e P : ℕ) * (P : K[X]).natDegree) := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro e _
  calc ∏ P : primesLE K M, (r ^ (P : K[X]).natDegree) ^ (e P : ℕ)
      = ∏ P : primesLE K M, r ^ ((e P : ℕ) * (P : K[X]).natDegree) := by
        apply Finset.prod_congr rfl; intro P _; rw [← pow_mul, mul_comm]
    _ = r ^ (∑ P : primesLE K M, (e P : ℕ) * (P : K[X]).natDegree) := by
        rw [Finset.prod_pow_eq_pow_sum]

open Classical in
private lemma rankin_tail_le_one (hq : Fintype.card K % 4 = 1)
    {M n : ℕ} (hM4 : 4 ≤ M) (hM2_le : M * M ≤ n)
    (hPM_hi : ∏ P ∈ primesLE K M, (1 - ((Fintype.card K : ℝ) ^ P.natDegree)⁻¹)⁻¹ ≤
      3 * Real.exp Real.eulerMascheroniConstant * (M : ℝ))
    (htail2 : 3 * Real.exp 6 * Real.exp Real.eulerMascheroniConstant * (M : ℝ) ≤ (2 : ℝ) ^ M) :
    ∑ e ∈ Finset.univ.filter (fun e : primesLE K M → Fin n =>
        n ≤ ∑ P : primesLE K M, (e P : ℕ) * (P : K[X]).natDegree),
      ((Fintype.card K : ℝ) ^ (∑ P : primesLE K M, (e P : ℕ) * (P : K[X]).natDegree))⁻¹ ≤ 1 := by
  have hq5 : (5 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast five_le_card hq
  set q := (Fintype.card K : ℝ)
  set γ := Real.eulerMascheroniConstant
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by omega)
  let degFn : (primesLE K M → Fin n) → ℕ :=
    fun e => ∑ P : primesLE K M, (e P : ℕ) * (P : K[X]).natDegree
  set α := 1 + (M : ℝ)⁻¹
  have hα_pos : 0 < α := by positivity
  have hα_ge1 : 1 ≤ α := le_add_of_nonneg_right (by positivity)
  have hα_le : α ≤ 5 / 4 := by
    have h4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
    have : (M : ℝ)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h4
    linarith
  have hαq_lt1 : α / q < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hα_pow_M : (2 : ℝ) ≤ α ^ M := by
    have h := one_add_mul_le_pow (by linarith [inv_nonneg.2 hMR.le] : (-2 : ℝ) ≤ (M : ℝ)⁻¹) M
    have hMne : (M : ℝ) ≠ 0 := hMR.ne'
    have : 1 + (M : ℝ) * (M : ℝ)⁻¹ = 2 := by rw [mul_inv_cancel₀ hMne]; norm_num
    linarith
  have hα_pow_n : (2 : ℝ) ^ M ≤ α ^ n := by
    calc (2 : ℝ) ^ M ≤ (α ^ M) ^ M := pow_le_pow_left₀ (by norm_num) hα_pow_M M
      _ = α ^ (M * M) := (pow_mul α M M).symm
      _ ≤ α ^ n := pow_le_pow_right₀ hα_ge1 hM2_le
  have hrankin : ∑ e ∈ Finset.univ.filter (fun e => n ≤ degFn e), (q ^ degFn e)⁻¹ ≤
      (α ^ n)⁻¹ * ∑ e : primesLE K M → Fin n, (α / q) ^ degFn e := by
    rw [Finset.mul_sum]
    calc ∑ e ∈ Finset.univ.filter (fun e => n ≤ degFn e), (q ^ degFn e)⁻¹
        ≤ ∑ e ∈ Finset.univ.filter (fun e => n ≤ degFn e), (α ^ n)⁻¹ * (α / q) ^ degFn e := by
          apply Finset.sum_le_sum; intro e he
          have hle : n ≤ degFn e := (Finset.mem_filter.1 he).2
          have hαle : α ^ n ≤ α ^ degFn e := pow_le_pow_right₀ hα_ge1 hle
          rw [div_pow, div_eq_mul_inv, ← mul_assoc]
          have h1 : 1 ≤ (α ^ n)⁻¹ * α ^ degFn e := by
            rw [← div_eq_inv_mul, one_le_div (pow_pos hα_pos n)]
            exact hαle
          calc (q ^ degFn e)⁻¹ = 1 * (q ^ degFn e)⁻¹ := (one_mul _).symm
            _ ≤ ((α ^ n)⁻¹ * α ^ degFn e) * (q ^ degFn e)⁻¹ := by gcongr
      _ ≤ ∑ e : primesLE K M → Fin n, (α ^ n)⁻¹ * (α / q) ^ degFn e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  have hshift_prod : ∑ e : primesLE K M → Fin n, (α / q) ^ degFn e ≤
      ∏ P ∈ primesLE K M, (1 - (α / q) ^ P.natDegree)⁻¹ := by
    rw [← prod_geom_eq_sum_exp (K := K) M n (α / q)]
    rw [← Finset.prod_coe_sort (primesLE K M)]
    apply Finset.prod_le_prod
    · intro P _; exact Finset.sum_nonneg fun _ _ => by positivity
    · intro P _
      set r := (α / q) ^ (P : K[X]).natDegree
      rw [Fin.sum_univ_eq_sum_range (fun j => r ^ j) n]
      have hd1 : 1 ≤ (P : K[X]).natDegree := (mem_primesLE_iff.1 P.2).2.2.1
      have hr_nn : 0 ≤ r := by positivity
      have hr_lt1 : r < 1 := pow_lt_one₀ (by positivity) hαq_lt1 (by omega)
      rw [geom_sum_eq hr_lt1.ne n]
      have hpos : 0 < 1 - r := by linarith
      have hdiv : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hdiv, div_eq_mul_inv]
      calc (1 - r ^ n) * (1 - r)⁻¹
          ≤ 1 * (1 - r)⁻¹ := by gcongr; linarith [pow_nonneg hr_nn n]
        _ = (1 - r)⁻¹ := one_mul _
  have hshift_bound := prod_shifted_le_exp6 hq hM4
  have hshift_nn : 0 ≤ ∏ P ∈ primesLE K M, (1 - (α / q) ^ P.natDegree)⁻¹ :=
    Finset.prod_nonneg fun P hP => by
      have hd1 : 1 ≤ P.natDegree := (mem_primesLE_iff.1 hP).2.2.1
      have hr_lt1 : (α / q) ^ P.natDegree < 1 := pow_lt_one₀ (by positivity) hαq_lt1 (by omega)
      exact inv_nonneg.2 (by linarith)
  calc ∑ e ∈ Finset.univ.filter (fun e => n ≤ degFn e), (q ^ degFn e)⁻¹
      ≤ (α ^ n)⁻¹ * ∏ P ∈ primesLE K M, (1 - (α / q) ^ P.natDegree)⁻¹ :=
        le_trans hrankin (mul_le_mul_of_nonneg_left hshift_prod (by positivity))
    _ ≤ ((2 : ℝ) ^ M)⁻¹ * (Real.exp 6 * ∏ P ∈ primesLE K M, (1 - (q ^ P.natDegree)⁻¹)⁻¹) :=
        mul_le_mul (inv_anti₀ (by positivity) hα_pow_n) hshift_bound hshift_nn (by positivity)
    _ ≤ ((2 : ℝ) ^ M)⁻¹ * (Real.exp 6 * (3 * Real.exp γ * (M : ℝ))) := by gcongr
    _ = (3 * Real.exp 6 * Real.exp γ * (M : ℝ)) / (2 : ℝ) ^ M := by ring
    _ ≤ 1 := (div_le_one (by positivity)).2 htail2

open Classical in
private lemma smooth_sum_lower_bound (hq : Fintype.card K % 4 = 1)
    {B : ℝ}
    (hMertens : ∀ M : ℕ, 0 < M →
      |(∑ d ∈ Finset.Icc 1 M, (((monicOfDegree K d).filter Irreducible).card : ℝ) *
          -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹)) - Real.log M -
          Real.eulerMascheroniConstant| ≤ B / M)
    {M n : ℕ} (hM4 : 4 ≤ M) (hMB : B ≤ (M : ℝ))
    (hR_le : ((primesLE K M).card : ℝ) ≤ (n : ℝ))
    (hM2_le : M * M ≤ n)
    (htail1 : 3 * Real.exp Real.eulerMascheroniConstant * (M : ℝ) * ((n : ℝ) / (5 : ℝ) ^ n) ≤ 1)
    (htail2 : 3 * Real.exp 6 * Real.exp Real.eulerMascheroniConstant * (M : ℝ) ≤ (2 : ℝ) ^ M) :
    Real.exp Real.eulerMascheroniConstant * (M : ℝ) - Real.exp Real.eulerMascheroniConstant * B - 2 ≤
      ∑ k ∈ Finset.range n, ∑ _f ∈ (monicOfDegree K k).filter (isMSmooth K M),
        ((Fintype.card K : ℝ) ^ k)⁻¹ := by
  have hq5 : (5 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast five_le_card hq
  set q := (Fintype.card K : ℝ)
  set γ := Real.eulerMascheroniConstant
  set P_M : ℝ := ∏ P ∈ primesLE K M, (1 - (q ^ P.natDegree)⁻¹)⁻¹
  obtain ⟨hPM_lo, hPM_hi⟩ := mertens_prod_bounds hq hMertens (by omega : 1 ≤ M) hMB
  have hterm_pos : ∀ P ∈ primesLE K M, 0 < 1 - (q ^ P.natDegree)⁻¹ := by
    intro P hP
    have hd1 : 1 ≤ P.natDegree := (mem_primesLE_iff.1 hP).2.2.1
    have hqd : 1 < q ^ P.natDegree := one_lt_pow₀ (by linarith) (by omega)
    have : (q ^ P.natDegree)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hqd
    linarith
  have hPM_pos : 0 < P_M := Finset.prod_pos fun P hP => inv_pos.2 (hterm_pos P hP)
  let degFn : (primesLE K M → Fin n) → ℕ :=
    fun e => ∑ P : primesLE K M, (e P : ℕ) * (P : K[X]).natDegree
  have htotal_eq : ∑ e : primesLE K M → Fin n, (q ^ degFn e)⁻¹ =
      P_M * ∏ P ∈ primesLE K M, (1 - (q ^ P.natDegree)⁻¹ ^ n) := by
    have h1 := prod_geom_eq_sum_exp (K := K) M n q⁻¹
    have h1' : ∑ e : primesLE K M → Fin n, (q ^ degFn e)⁻¹ =
        ∏ P : primesLE K M, ∑ j : Fin n, ((q ^ (P : K[X]).natDegree)⁻¹) ^ (j : ℕ) := by
      have hlhs : ∑ e : primesLE K M → Fin n, (q ^ degFn e)⁻¹ =
          ∑ e : primesLE K M → Fin n, q⁻¹ ^ degFn e :=
        Finset.sum_congr rfl fun e _ => (inv_pow q (degFn e)).symm
      rw [hlhs, ← h1]
      apply Finset.prod_congr rfl; intro P _
      apply Finset.sum_congr rfl; intro j _
      rw [inv_pow]
    rw [h1']
    have h2 : ∏ P : primesLE K M, ∑ j : Fin n, ((q ^ (P : K[X]).natDegree)⁻¹) ^ (j : ℕ) =
        ∏ P ∈ primesLE K M, ((1 - (q ^ P.natDegree)⁻¹)⁻¹ * (1 - (q ^ P.natDegree)⁻¹ ^ n)) := by
      rw [← Finset.prod_coe_sort (primesLE K M)]
      apply Finset.prod_congr rfl; intro P _
      set r := (q ^ (P : K[X]).natDegree)⁻¹
      rw [Fin.sum_univ_eq_sum_range (fun j => r ^ j) n]
      have hpos : 0 < 1 - r := hterm_pos P.1 P.2
      have hne : r ≠ 1 := by linarith
      rw [geom_sum_eq hne n]
      have hdiv : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hdiv, div_eq_inv_mul]
    rw [h2, Finset.prod_mul_distrib]
  have htotal_ge : P_M - 1 ≤ ∑ e : primesLE K M → Fin n, (q ^ degFn e)⁻¹ := by
    rw [htotal_eq]
    have hfactor : 1 - ((primesLE K M).card : ℝ) / q ^ n ≤
        ∏ P ∈ primesLE K M, (1 - (q ^ P.natDegree)⁻¹ ^ n) := by
      have ha : ∀ P ∈ primesLE K M, 0 ≤ (q ^ P.natDegree)⁻¹ ^ n ∧ (q ^ P.natDegree)⁻¹ ^ n ≤ 1 := by
        intro P hP
        constructor
        · positivity
        · have h1 := hterm_pos P hP
          exact pow_le_one₀ (by positivity) (by linarith)
      have h1 := one_sub_sum_le_prod_one_sub (primesLE K M)
        (fun P => (q ^ P.natDegree)⁻¹ ^ n) ha
      have h2 : ∑ P ∈ primesLE K M, (q ^ P.natDegree)⁻¹ ^ n ≤
          ((primesLE K M).card : ℝ) / q ^ n := by
        calc ∑ P ∈ primesLE K M, (q ^ P.natDegree)⁻¹ ^ n
            ≤ ∑ _P ∈ primesLE K M, (q ^ n)⁻¹ := by
              apply Finset.sum_le_sum; intro P hP
              have hd1 : 1 ≤ P.natDegree := (mem_primesLE_iff.1 hP).2.2.1
              rw [inv_pow, ← pow_mul]
              gcongr
              · linarith
              · exact Nat.le_mul_of_pos_left n hd1
          _ = ((primesLE K M).card : ℝ) / q ^ n := by simp [div_eq_mul_inv]
      linarith
    have herr : P_M * (((primesLE K M).card : ℝ) / q ^ n) ≤ 1 := by
      calc P_M * (((primesLE K M).card : ℝ) / q ^ n)
          ≤ (3 * Real.exp γ * (M : ℝ)) * ((n : ℝ) / (5 : ℝ) ^ n) := by gcongr
        _ ≤ 1 := htail1
    calc P_M - 1 ≤ P_M - P_M * (((primesLE K M).card : ℝ) / q ^ n) := by linarith
      _ = P_M * (1 - ((primesLE K M).card : ℝ) / q ^ n) := by ring
      _ ≤ P_M * ∏ P ∈ primesLE K M, (1 - (q ^ P.natDegree)⁻¹ ^ n) := by gcongr
  have htail_le : ∑ e ∈ Finset.univ.filter (fun e => n ≤ degFn e), (q ^ degFn e)⁻¹ ≤ 1 :=
    rankin_tail_le_one hq hM4 hM2_le hPM_hi htail2
  have hlt_le : ∑ e ∈ Finset.univ.filter (fun e => ¬ n ≤ degFn e), (q ^ degFn e)⁻¹ ≤
      ∑ k ∈ Finset.range n, ∑ _f ∈ (monicOfDegree K k).filter (isMSmooth K M), (q ^ k)⁻¹ := by
    let target : Finset K[X] :=
      (Finset.range n).biUnion fun k => (monicOfDegree K k).filter (isMSmooth K M)
    have hdisj : Set.PairwiseDisjoint (Finset.range n : Set ℕ)
        (fun k => (monicOfDegree K k).filter (isMSmooth K M)) := by
      intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f h1 h2
      have hd1 := (mem_monicOfDegree_iff.1 (Finset.mem_filter.1 h1).1).2
      have hd2 := (mem_monicOfDegree_iff.1 (Finset.mem_filter.1 h2).1).2
      exact hne (hd1.symm.trans hd2)
    have htarget_sum : ∑ k ∈ Finset.range n,
        ∑ _f ∈ (monicOfDegree K k).filter (isMSmooth K M), (q ^ k)⁻¹ =
        ∑ f ∈ target, (q ^ f.natDegree)⁻¹ := by
      rw [Finset.sum_biUnion hdisj]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro f hf
      rw [(mem_monicOfDegree_iff.1 (Finset.mem_filter.1 hf).1).2]
    rw [htarget_sum]
    have himg_sub : (Finset.univ.filter (fun e => ¬ n ≤ degFn e)).image (polyOfExp (K := K) M n) ⊆
        target := by
      intro f hf
      rw [Finset.mem_image] at hf
      obtain ⟨e, he, rfl⟩ := hf
      have hdeg : (polyOfExp (K := K) M n e).natDegree < n := by
        rw [polyOfExp_natDegree]
        exact lt_of_not_ge (Finset.mem_filter.1 he).2
      rw [Finset.mem_biUnion]
      refine ⟨(polyOfExp (K := K) M n e).natDegree, Finset.mem_range.2 hdeg,
        Finset.mem_filter.2 ⟨mem_monicOfDegree_iff.2 ⟨polyOfExp_monic e, rfl⟩,
          polyOfExp_isMSmooth e⟩⟩
    have himg_eq : ∑ f ∈ (Finset.univ.filter (fun e => ¬ n ≤ degFn e)).image (polyOfExp (K := K) M n),
        (q ^ f.natDegree)⁻¹ =
        ∑ e ∈ Finset.univ.filter (fun e => ¬ n ≤ degFn e), (q ^ (polyOfExp (K := K) M n e).natDegree)⁻¹ :=
      Finset.sum_image fun e₁ _ e₂ _ h => polyOfExp_injective M n h
    calc ∑ e ∈ Finset.univ.filter (fun e => ¬ n ≤ degFn e), (q ^ degFn e)⁻¹
        = ∑ e ∈ Finset.univ.filter (fun e => ¬ n ≤ degFn e),
            (q ^ (polyOfExp (K := K) M n e).natDegree)⁻¹ := by
          apply Finset.sum_congr rfl; intro e _; rw [polyOfExp_natDegree]
      _ = ∑ f ∈ (Finset.univ.filter (fun e => ¬ n ≤ degFn e)).image (polyOfExp (K := K) M n),
            (q ^ f.natDegree)⁻¹ := himg_eq.symm
      _ ≤ ∑ f ∈ target, (q ^ f.natDegree)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
  have hsplit : ∑ e ∈ Finset.univ.filter (fun e => n ≤ degFn e), (q ^ degFn e)⁻¹ +
      ∑ e ∈ Finset.univ.filter (fun e => ¬ n ≤ degFn e), (q ^ degFn e)⁻¹ =
      ∑ e : primesLE K M → Fin n, (q ^ degFn e)⁻¹ :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => n ≤ degFn e) (fun e => (q ^ degFn e)⁻¹)
  have hstep : ∀ {a b c d e : ℝ}, a ≤ b → b - 1 ≤ c → d ≤ 1 → d + e = c → a - 2 ≤ e := by
    intro a b c d e h1 h2 h3 h4; linarith
  exact le_trans (hstep hPM_lo htotal_ge htail_le hsplit) hlt_le

end SmoothAndEuler

section Asymptotics

private lemma exists_const_mul_pow_le_pow (C : ℝ) (k : ℕ) {b : ℝ} (hb : 1 < b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * (n : ℝ) ^ k ≤ b ^ n := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k hb
  set ε : ℝ := (max |C| 1)⁻¹
  have hε : 0 < ε := inv_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (Metric.ball_mem_nhds 0 hε))
  refine ⟨N, fun n hn => ?_⟩
  have hbn : 0 < b ^ n := pow_pos (by linarith) n
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hle : (n : ℝ) ^ k / b ^ n ≤ ε := hdist.le
  have h1 : (max |C| 1) * ((n : ℝ) ^ k / b ^ n) ≤ 1 := by
    calc (max |C| 1) * ((n : ℝ) ^ k / b ^ n)
        ≤ (max |C| 1) * ε := by gcongr
      _ = 1 := mul_inv_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
  have h2 : C * (n : ℝ) ^ k ≤ (max |C| 1) * (n : ℝ) ^ k := by
    gcongr; exact le_trans (le_abs_self C) (le_max_left _ _)
  rw [← mul_div_assoc, div_le_one hbn] at h1
  linarith

private lemma four_mul_log_sq_le_self {n : ℕ} (hn : 4096 ≤ n) :
    4 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hrt1 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hrt2 : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.2 hrt1
  have hlog : Real.log (Real.sqrt (Real.sqrt (n : ℝ))) = Real.log (n : ℝ) / 4 := by
    rw [Real.log_sqrt hrt1.le, Real.log_sqrt hn_pos.le]; ring
  have hle1 : Real.log (n : ℝ) / 4 ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
    rw [← hlog]
    linarith [Real.log_le_sub_one_of_pos hrt2]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hsq1 : (Real.log (n : ℝ)) ^ 2 ≤ 16 * Real.sqrt (n : ℝ) := by
    have h1 : (Real.log (n : ℝ) / 4) ^ 2 ≤ (Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hle1 2
    rw [Real.sq_sqrt hrt1.le] at h1
    linarith
  have h64 : (64 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    have : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt hn_pos.le
  nlinarith

end Asymptotics

section Resonator

variable {K : Type} [Field K] [Fintype K]

private noncomputable def resWeight (K : Type) [Field K] [Fintype K] (M : ℕ) (Q : K[X]) : ℝ :=
  ∏ P ∈ primesLE K M, (1 + (chi Q P : ℝ))

private lemma resWeight_nonneg (M : ℕ) (Q : K[X]) : 0 ≤ resWeight K M Q :=
  Finset.prod_nonneg fun P _ => by linarith [(abs_le.1 (abs_chi_le_one Q P)).1]

private lemma resWeight_expand (M : ℕ) (Q : K[X]) :
    resWeight K M Q = ∑ S ∈ (primesLE K M).powerset, (chi Q (∏ P ∈ S, P) : ℝ) := by
  unfold resWeight
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl; intro S hS
  rw [chi_prod Q S (fun P => P) fun P hP =>
    (mem_primesLE_iff.1 (Finset.mem_powerset.1 hS hP)).1.ne_zero]
  simp

open Classical in
private lemma sum_resWeight_diff_le (hq : Fintype.card K % 4 = 1)
    {A : ℝ} (hA1 : 1 ≤ A)
    (hWeil : ∀ D : K[X], D.Monic → Squarefree D → 0 < D.natDegree → ∀ k : ℕ, 0 < k →
      |∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d)| ≤
        A * D.natDegree * Real.sqrt (Fintype.card K) ^ k)
    (hRecip : ∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A)
    {M n : ℕ} (hn_pos : 0 < n)
    (hdeg_sum_le : ((∑ P ∈ primesLE K M, P.natDegree : ℕ) : ℝ) ≤ (n : ℝ) ^ 2)
    (hmaster : (2 * A + 4) * (n : ℝ) ^ 2 * (2 : ℝ) ^ (primesLE K M).card *
        Real.sqrt (Fintype.card K) ^ n ≤ ((irredOfDegree K n).card : ℝ)) :
    |∑ Q ∈ irredOfDegree K n, resWeight K M Q - ((irredOfDegree K n).card : ℝ)| ≤
      ((irredOfDegree K n).card : ℝ) / (n : ℝ) := by
  set q := (Fintype.card K : ℝ)
  set πn := ((irredOfDegree K n).card : ℝ)
  set R := (primesLE K M).card
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hexp : ∑ Q ∈ irredOfDegree K n, resWeight K M Q =
      ∑ S ∈ (primesLE K M).powerset, ∑ Q ∈ irredOfDegree K n, (chi Q (∏ P ∈ S, P) : ℝ) := by
    simp_rw [resWeight_expand]; rw [Finset.sum_comm]
  have hempty : ∅ ∈ (primesLE K M).powerset := Finset.empty_mem_powerset _
  rw [hexp, ← Finset.add_sum_erase _ _ hempty]
  have h0 : ∑ Q ∈ irredOfDegree K n, (chi Q (∏ P ∈ (∅ : Finset K[X]), P) : ℝ) = πn := by
    simp [chi_one, πn]
  rw [h0, add_sub_cancel_left]
  calc |∑ S ∈ (primesLE K M).powerset.erase ∅, ∑ Q ∈ irredOfDegree K n, (chi Q (∏ P ∈ S, P) : ℝ)|
      ≤ ∑ S ∈ (primesLE K M).powerset.erase ∅,
          |∑ Q ∈ irredOfDegree K n, (chi Q (∏ P ∈ S, P) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ (primesLE K M).powerset.erase ∅,
          ((2 * A + 4) * (n : ℝ) * Real.sqrt q ^ n) := by
        apply Finset.sum_le_sum; intro S hS
        rcases Finset.mem_erase.1 hS with ⟨hSne, hSpow⟩
        have hSsub := Finset.mem_powerset.1 hSpow
        have hS_mon : ∀ P ∈ S, P.Monic := fun P hP => (mem_primesLE_iff.1 (hSsub hP)).1
        have hS_irr : ∀ P ∈ S, Irreducible P := fun P hP => (mem_primesLE_iff.1 (hSsub hP)).2.1
        set F := ∏ P ∈ S, P
        have hFM : F.Monic := Polynomial.monic_prod_of_monic S (fun P => P) hS_mon
        have hFsq : Squarefree F := squarefree_prod_monic_irred S fun P hP => ⟨hS_mon P hP, hS_irr P hP⟩
        have hFdeg_pos : 0 < F.natDegree := by
          obtain ⟨P₀, hP₀⟩ := Finset.nonempty_iff_ne_empty.2 hSne
          rw [Polynomial.natDegree_prod S (fun P => P) fun P hP => (hS_mon P hP).ne_zero]
          have h1 : 1 ≤ P₀.natDegree := (mem_primesLE_iff.1 (hSsub hP₀)).2.2.1
          exact lt_of_lt_of_le (by omega)
            (Finset.single_le_sum (f := Polynomial.natDegree) (fun _ _ => Nat.zero_le _) hP₀)
        have hFdeg_le : (F.natDegree : ℝ) ≤ (n : ℝ) ^ 2 := by
          have h1 : F.natDegree ≤ ∑ P ∈ primesLE K M, P.natDegree := by
            rw [Polynomial.natDegree_prod S (fun P => P) fun P hP => (hS_mon P hP).ne_zero]
            exact Finset.sum_le_sum_of_subset hSsub
          exact le_trans (by exact_mod_cast h1) hdeg_sum_le
        have hbd := sum_chi_irred_bound hq hA1 hWeil hRecip hn_pos hFM Polynomial.monic_one hFsq hFdeg_pos
          (by ring : F = F * 1 ^ 2)
        have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        calc |∑ Q ∈ irredOfDegree K n, (chi Q F : ℝ)|
            ≤ (((A + 1) * F.natDegree + 2) / (n : ℝ)) * Real.sqrt q ^ n := hbd
          _ ≤ (((A + 1) * (n : ℝ) ^ 2 + 2 * (n : ℝ) ^ 2) / (n : ℝ)) * Real.sqrt q ^ n := by
              gcongr; linarith
          _ = (A + 3) * (n : ℝ) * Real.sqrt q ^ n := by field_simp [hnR.ne']; ring
          _ ≤ (2 * A + 4) * (n : ℝ) * Real.sqrt q ^ n := by
              have hA_le : A + 3 ≤ 2 * A + 4 := by linarith
              gcongr
    _ ≤ (2 : ℝ) ^ R * ((2 * A + 4) * (n : ℝ) * Real.sqrt q ^ n) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        gcongr
        have hcard : ((primesLE K M).powerset.erase ∅).card ≤ 2 ^ R :=
          le_trans Finset.card_erase_le (by rw [Finset.card_powerset])
        exact_mod_cast hcard
    _ ≤ πn / (n : ℝ) := by
        rw [le_div_iff₀ hnR]
        linarith [show (2 : ℝ) ^ R * ((2 * A + 4) * (n : ℝ) * Real.sqrt q ^ n) * (n : ℝ) =
          (2 * A + 4) * (n : ℝ) ^ 2 * (2 : ℝ) ^ R * Real.sqrt q ^ n by ring]

open Classical in
private lemma sum_L1_mul_resWeight_ge (hq : Fintype.card K % 4 = 1)
    {A : ℝ} (hA1 : 1 ≤ A)
    (hWeil : ∀ D : K[X], D.Monic → Squarefree D → 0 < D.natDegree → ∀ k : ℕ, 0 < k →
      |∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d)| ≤
        A * D.natDegree * Real.sqrt (Fintype.card K) ^ k)
    (hRecip : ∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A)
    {M n : ℕ} (hn_pos : 0 < n)
    (hdeg_sum_le : ((∑ P ∈ primesLE K M, P.natDegree : ℕ) : ℝ) ≤ (n : ℝ) ^ 2)
    (hmaster : (2 * A + 4) * (n : ℝ) ^ 2 * (2 : ℝ) ^ (primesLE K M).card *
        Real.sqrt (Fintype.card K) ^ n ≤ ((irredOfDegree K n).card : ℝ)) :
    ((irredOfDegree K n).card : ℝ) *
        ((∑ k ∈ Finset.range n, ∑ _f ∈ (monicOfDegree K k).filter (isMSmooth K M),
          ((Fintype.card K : ℝ) ^ k)⁻¹) - 1) ≤
      ∑ Q ∈ irredOfDegree K n, L1 Q * resWeight K M Q := by
  have hq5 : (5 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast five_le_card hq
  set q := (Fintype.card K : ℝ)
  set πn := ((irredOfDegree K n).card : ℝ)
  set R := (primesLE K M).card
  set smoothSum := ∑ k ∈ Finset.range n, ∑ _f ∈ (monicOfDegree K k).filter (isMSmooth K M), (q ^ k)⁻¹
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hexp : ∑ Q ∈ irredOfDegree K n, L1 Q * resWeight K M Q =
      ∑ k ∈ Finset.range n, (q ^ k)⁻¹ * ∑ f ∈ monicOfDegree K k,
        ∑ S ∈ (primesLE K M).powerset,
          ∑ Q ∈ irredOfDegree K n, (chi Q (f * ∏ P ∈ S, P) : ℝ) := by
    have h1 : ∀ Q ∈ irredOfDegree K n, L1 Q * resWeight K M Q =
        ∑ k ∈ Finset.range n, (q ^ k)⁻¹ * ∑ f ∈ monicOfDegree K k,
          ∑ S ∈ (primesLE K M).powerset, (chi Q (f * ∏ P ∈ S, P) : ℝ) := by
      intro Q hQ
      have hQdeg : Q.natDegree = n := (mem_irredOfDegree_iff.1 hQ).2.1
      unfold L1
      rw [hQdeg, resWeight_expand M Q, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro f hf
      have hfM : f.Monic := (mem_monicOfDegree_iff.1 hf).1
      rw [div_eq_inv_mul, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro S hS
      have hFM : (∏ P ∈ S, P).Monic := Polynomial.monic_prod_of_monic S (fun P => P)
        fun P hP => (mem_primesLE_iff.1 (Finset.mem_powerset.1 hS hP)).1
      rw [chi_mul Q hfM.ne_zero hFM.ne_zero, Int.cast_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl; intro f _
    rw [Finset.sum_comm]
  rw [hexp]
  let isSq : K[X] → Prop := fun H => ∃ B : K[X], B.Monic ∧ H = B ^ 2
  have hsplit_inner : ∀ k ∈ Finset.range n, ∀ f ∈ monicOfDegree K k,
      (if isMSmooth K M f then πn else 0) -
        (2 : ℝ) ^ R * ((2 * A + 4) * (n : ℝ) * Real.sqrt q ^ n) ≤
      ∑ S ∈ (primesLE K M).powerset,
        ∑ Q ∈ irredOfDegree K n, (chi Q (f * ∏ P ∈ S, P) : ℝ) := by
    intro k hk f hf
    have hfM : f.Monic := (mem_monicOfDegree_iff.1 hf).1
    have hfdeg : f.natDegree = k := (mem_monicOfDegree_iff.1 hf).2
    have hklt : k < n := Finset.mem_range.1 hk
    rw [← Finset.sum_filter_add_sum_filter_not (primesLE K M).powerset
      (fun S => isSq (f * ∏ P ∈ S, P))]
    have hdiag : (if isMSmooth K M f then πn else 0) ≤
        ∑ S ∈ (primesLE K M).powerset.filter (fun S => isSq (f * ∏ P ∈ S, P)),
          ∑ Q ∈ irredOfDegree K n, (chi Q (f * ∏ P ∈ S, P) : ℝ) := by
      have hterm_nn : ∀ S ∈ (primesLE K M).powerset.filter (fun S => isSq (f * ∏ P ∈ S, P)),
          0 ≤ ∑ Q ∈ irredOfDegree K n, (chi Q (f * ∏ P ∈ S, P) : ℝ) := by
        intro S hS
        obtain ⟨B, hBM, hEq⟩ := (Finset.mem_filter.1 hS).2
        apply Finset.sum_nonneg; intro Q _
        rw [hEq, chi_pow Q hBM.ne_zero 2, Int.cast_pow]
        exact sq_nonneg _
      split_ifs with hsm
      · obtain ⟨S₀, hS₀pow, B₀, hB₀M, hB₀deg, hEq₀⟩ :=
          exists_subset_sq_of_isMSmooth hfM (hfdeg.symm ▸ hklt) hsm
        have hS₀mem : S₀ ∈ (primesLE K M).powerset.filter (fun S => isSq (f * ∏ P ∈ S, P)) :=
          Finset.mem_filter.2 ⟨hS₀pow, ⟨B₀, hB₀M, hEq₀⟩⟩
        have hval₀ : ∑ Q ∈ irredOfDegree K n, (chi Q (f * ∏ P ∈ S₀, P) : ℝ) = πn := by
          have h1 : ∀ Q ∈ irredOfDegree K n, (chi Q (f * ∏ P ∈ S₀, P) : ℝ) = 1 := by
            intro Q hQ
            have hQM := (mem_irredOfDegree_iff.1 hQ).1
            have hQdeg := (mem_irredOfDegree_iff.1 hQ).2.1
            have hQI := (mem_irredOfDegree_iff.1 hQ).2.2
            have hndvd : ¬ Q ∣ B₀ := fun hd => by
              have := Polynomial.natDegree_le_of_dvd hd hB₀M.ne_zero
              omega
            rw [hEq₀, chi_pow Q hB₀M.ne_zero 2,
              chi_sq_eq_one_of_not_dvd hQM hQI hndvd]
            norm_num
          rw [Finset.sum_congr rfl h1]
          simp [πn]
        rw [← hval₀]
        exact Finset.single_le_sum hterm_nn hS₀mem
      · exact Finset.sum_nonneg hterm_nn
    have hoff : |∑ S ∈ (primesLE K M).powerset.filter (fun S => ¬ isSq (f * ∏ P ∈ S, P)),
          ∑ Q ∈ irredOfDegree K n, (chi Q (f * ∏ P ∈ S, P) : ℝ)| ≤
        (2 : ℝ) ^ R * ((2 * A + 4) * (n : ℝ) * Real.sqrt q ^ n) := by
      calc |∑ S ∈ (primesLE K M).powerset.filter (fun S => ¬ isSq (f * ∏ P ∈ S, P)),
              ∑ Q ∈ irredOfDegree K n, (chi Q (f * ∏ P ∈ S, P) : ℝ)|
          ≤ ∑ S ∈ (primesLE K M).powerset.filter (fun S => ¬ isSq (f * ∏ P ∈ S, P)),
              |∑ Q ∈ irredOfDegree K n, (chi Q (f * ∏ P ∈ S, P) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _S ∈ (primesLE K M).powerset.filter (fun S => ¬ isSq (f * ∏ P ∈ S, P)),
              ((2 * A + 4) * (n : ℝ) * Real.sqrt q ^ n) := by
            apply Finset.sum_le_sum; intro S hS
            rcases Finset.mem_filter.1 hS with ⟨hSpow, hnsq⟩
            have hSsub := Finset.mem_powerset.1 hSpow
            have hS_mon : ∀ P ∈ S, P.Monic := fun P hP => (mem_primesLE_iff.1 (hSsub hP)).1
            set H := f * ∏ P ∈ S, P
            have hFM : (∏ P ∈ S, P).Monic := Polynomial.monic_prod_of_monic S (fun P => P) hS_mon
            have hHM : H.Monic := hfM.mul hFM
            obtain ⟨G, B, hGM, hBM, hGsq, hEq⟩ := sqfree_part_decomp hHM
            have hGdeg_pos : 0 < G.natDegree := by
              by_contra h0
              have hd0 : G.natDegree = 0 := by omega
              have hG1 : G = 1 := Polynomial.eq_one_of_monic_natDegree_zero hGM hd0
              rw [hG1, one_mul] at hEq
              exact hnsq ⟨B, hBM, hEq⟩
            have hHdeg_le : (H.natDegree : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
              have h1 : H.natDegree = f.natDegree + (∏ P ∈ S, P).natDegree :=
                Polynomial.natDegree_mul hfM.ne_zero hFM.ne_zero
              have h2 : (∏ P ∈ S, P).natDegree ≤ ∑ P ∈ primesLE K M, P.natDegree := by
                rw [Polynomial.natDegree_prod S (fun P => P) fun P hP => (hS_mon P hP).ne_zero]
                exact Finset.sum_le_sum_of_subset hSsub
              have h3 : (f.natDegree : ℝ) ≤ (n : ℝ) ^ 2 := by
                have : (f.natDegree : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : f.natDegree ≤ n)
                nlinarith
              have h4 : ((∏ P ∈ S, P).natDegree : ℝ) ≤ (n : ℝ) ^ 2 :=
                le_trans (by exact_mod_cast h2) hdeg_sum_le
              rw [h1, Nat.cast_add]; linarith
            have hbd := sum_chi_irred_bound hq hA1 hWeil hRecip hn_pos hGM hBM hGsq hGdeg_pos hEq
            have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
            calc |∑ Q ∈ irredOfDegree K n, (chi Q H : ℝ)|
                ≤ (((A + 1) * H.natDegree + 2) / (n : ℝ)) * Real.sqrt q ^ n := hbd
              _ ≤ (((A + 1) * (2 * (n : ℝ) ^ 2) + 2 * (n : ℝ) ^ 2) / (n : ℝ)) * Real.sqrt q ^ n := by
                  gcongr; linarith
              _ = (2 * A + 4) * (n : ℝ) * Real.sqrt q ^ n := by field_simp [hnR.ne']; ring
        _ ≤ (2 : ℝ) ^ R * ((2 * A + 4) * (n : ℝ) * Real.sqrt q ^ n) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            gcongr
            have hcard : ((primesLE K M).powerset.filter (fun S => ¬ isSq (f * ∏ P ∈ S, P))).card ≤ 2 ^ R :=
              le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_powerset])
            exact_mod_cast hcard
    linarith [(abs_le.1 hoff).1]
  calc πn * (smoothSum - 1)
      ≤ πn * smoothSum - (2 * A + 4) * (n : ℝ) ^ 2 * (2 : ℝ) ^ R * Real.sqrt q ^ n := by linarith
    _ = ∑ k ∈ Finset.range n, (q ^ k)⁻¹ * ∑ f ∈ monicOfDegree K k,
          ((if isMSmooth K M f then πn else 0) -
            (2 : ℝ) ^ R * ((2 * A + 4) * (n : ℝ) * Real.sqrt q ^ n)) := by
        have h1 : ∀ k ∈ Finset.range n,
            (q ^ k)⁻¹ * ∑ f ∈ monicOfDegree K k,
              ((if isMSmooth K M f then πn else 0) -
                (2 : ℝ) ^ R * ((2 * A + 4) * (n : ℝ) * Real.sqrt q ^ n)) =
            πn * (∑ _f ∈ (monicOfDegree K k).filter (isMSmooth K M), (q ^ k)⁻¹) -
              (2 : ℝ) ^ R * ((2 * A + 4) * (n : ℝ) * Real.sqrt q ^ n) := by
          intro k _
          rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
            card_monicOfDegree, Nat.cast_pow]
          have hqk : q ^ k ≠ 0 := by positivity
          simp only [Finset.sum_const, nsmul_eq_mul]
          field_simp [hqk]
          ring
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        change πn * smoothSum - (2 * A + 4) * (n : ℝ) ^ 2 * (2 : ℝ) ^ R * Real.sqrt q ^ n =
          πn * smoothSum - (n : ℝ) * ((2 : ℝ) ^ R * ((2 * A + 4) * (n : ℝ) * Real.sqrt q ^ n))
        ring
    _ ≤ ∑ k ∈ Finset.range n, (q ^ k)⁻¹ * ∑ f ∈ monicOfDegree K k,
          ∑ S ∈ (primesLE K M).powerset,
            ∑ Q ∈ irredOfDegree K n, (chi Q (f * ∏ P ∈ S, P) : ℝ) := by
        apply Finset.sum_le_sum; intro k hk
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro f hf
        exact hsplit_inner k hk f hf

end Resonator

section MainProof

variable {K : Type} [Field K] [Fintype K]

private lemma master_err_bound (hq : Fintype.card K % 4 = 1)
    {A : ℝ} (hA1 : 1 ≤ A) {M n : ℕ} (hn2 : 2 ≤ n)
    (hR_le_div8 : (primesLE K M).card ≤ n / 8)
    (hpoly : 2 * (2 * A + 4) * (n : ℝ) ^ 3 ≤ (5 : ℝ) ^ (n / 4)) :
    (2 * A + 4) * (n : ℝ) ^ 2 * (2 : ℝ) ^ (primesLE K M).card *
      Real.sqrt (Fintype.card K) ^ n ≤ ((irredOfDegree K n).card : ℝ) := by
  have hq5 : (5 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast five_le_card hq
  set q := (Fintype.card K : ℝ)
  set R := (primesLE K M).card
  set πn := ((irredOfDegree K n).card : ℝ)
  have hπn_ge : q ^ n / (2 * (n : ℝ)) ≤ πn := card_irred_ge hq hn2
  have h2R_le : (2 : ℝ) ^ R ≤ Real.sqrt q ^ (2 * (n / 8)) := by
    calc (2 : ℝ) ^ R ≤ q ^ R := pow_le_pow_left₀ (by norm_num) (by linarith) R
      _ ≤ q ^ (n / 8) := pow_le_pow_right₀ (by linarith) hR_le_div8
      _ = (Real.sqrt q ^ 2) ^ (n / 8) := by rw [Real.sq_sqrt (by linarith)]
      _ = Real.sqrt q ^ (2 * (n / 8)) := (pow_mul _ 2 _).symm
  have h5_le : (5 : ℝ) ^ (n / 4) ≤ Real.sqrt q ^ (n / 2) := by
    calc (5 : ℝ) ^ (n / 4) ≤ q ^ (n / 4) := pow_le_pow_left₀ (by norm_num) hq5 (n / 4)
      _ = (Real.sqrt q ^ 2) ^ (n / 4) := by rw [Real.sq_sqrt (by linarith)]
      _ = Real.sqrt q ^ (2 * (n / 4)) := (pow_mul _ 2 _).symm
      _ ≤ Real.sqrt q ^ (n / 2) :=
          pow_le_pow_right₀ (Real.one_le_sqrt.2 (by linarith)) (by omega)
  have hprod_le_qn : (2 : ℝ) ^ R * Real.sqrt q ^ n * (5 : ℝ) ^ (n / 4) ≤ q ^ n := by
    calc (2 : ℝ) ^ R * Real.sqrt q ^ n * (5 : ℝ) ^ (n / 4)
        ≤ Real.sqrt q ^ (2 * (n / 8)) * Real.sqrt q ^ n * Real.sqrt q ^ (n / 2) := by gcongr
      _ = Real.sqrt q ^ (2 * (n / 8) + n + n / 2) := by rw [← pow_add, ← pow_add]
      _ ≤ Real.sqrt q ^ (2 * n) :=
          pow_le_pow_right₀ (Real.one_le_sqrt.2 (by linarith)) (by omega)
      _ = (Real.sqrt q ^ 2) ^ n := by rw [pow_mul]
      _ = q ^ n := by rw [Real.sq_sqrt (by linarith)]
  have hqn_le : q ^ n ≤ 2 * (n : ℝ) * πn := by
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    rw [div_le_iff₀ (by positivity)] at hπn_ge; linarith
  have hmul5 : (2 * A + 4) * (n : ℝ) ^ 2 * (2 : ℝ) ^ R * Real.sqrt q ^ n * (5 : ℝ) ^ (n / 4) ≤
      πn * (5 : ℝ) ^ (n / 4) := by
    have hπn_nn : 0 ≤ πn := Nat.cast_nonneg _
    calc (2 * A + 4) * (n : ℝ) ^ 2 * (2 : ℝ) ^ R * Real.sqrt q ^ n * (5 : ℝ) ^ (n / 4)
        = (2 * A + 4) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ R * Real.sqrt q ^ n * (5 : ℝ) ^ (n / 4)) := by ring
      _ ≤ (2 * A + 4) * (n : ℝ) ^ 2 * q ^ n := by gcongr
      _ ≤ (2 * A + 4) * (n : ℝ) ^ 2 * (2 * (n : ℝ) * πn) := by gcongr
      _ = (2 * (2 * A + 4) * (n : ℝ) ^ 3) * πn := by ring
      _ ≤ (5 : ℝ) ^ (n / 4) * πn := by gcongr
      _ = πn * (5 : ℝ) ^ (n / 4) := mul_comm _ _
  exact le_of_mul_le_mul_right hmul5 (by positivity)

private lemma main_omega_bound (hq : Fintype.card K % 4 = 1)
    {A₀ B₀ : ℝ}
    (hWeil₀ : ∀ D : K[X], D.Monic → Squarefree D → 0 < D.natDegree → ∀ k : ℕ, 0 < k →
      open Classical in
      |∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d)| ≤
        A₀ * D.natDegree * Real.sqrt (Fintype.card K) ^ k)
    (hMertens₀ : ∀ M : ℕ, 0 < M →
      open Classical in
      |(∑ d ∈ Finset.Icc 1 M, (((monicOfDegree K d).filter Irreducible).card : ℝ) *
          -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹)) - Real.log M -
          Real.eulerMascheroniConstant| ≤ B₀ / M)
    (hRecip : ∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ D : K[X], IsInH n D ∧
      Real.exp Real.eulerMascheroniConstant * logPlusLogLog K n - C ≤ L1 D := by
  classical
  set qN := Fintype.card K
  have hq5N : 5 ≤ qN := five_le_card hq
  have hq5 : (5 : ℝ) ≤ (qN : ℝ) := by exact_mod_cast hq5N
  set q := (qN : ℝ)
  set γ := Real.eulerMascheroniConstant
  set A := max A₀ 1
  set B := max B₀ 1
  have hA1 : 1 ≤ A := le_max_right _ _
  have hB1 : 1 ≤ B := le_max_right _ _
  have hWeil : ∀ D : K[X], D.Monic → Squarefree D → 0 < D.natDegree → ∀ k : ℕ, 0 < k →
      |∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d)| ≤
        A * D.natDegree * Real.sqrt q ^ k := by
    intro D hM hsq hdeg k hk
    refine le_trans (hWeil₀ D hM hsq hdeg k hk) ?_
    gcongr
    exact le_max_left _ _
  have hMertens : ∀ M : ℕ, 0 < M →
      |(∑ d ∈ Finset.Icc 1 M, (((monicOfDegree K d).filter Irreducible).card : ℝ) *
          -Real.log (1 - (q ^ d)⁻¹)) - Real.log M - γ| ≤ B / M := by
    intro M hM
    refine le_trans (hMertens₀ M hM) ?_
    gcongr
    exact le_max_left _ _
  set C₁ : ℝ := (5 + B) * Real.exp γ + 3
  set C : ℝ := C₁ + Real.exp γ
  obtain ⟨N_weil, hN_weil⟩ :=
    exists_const_mul_pow_le_pow (2 * (2 * A + 4) * 512) 3 (by norm_num : (1 : ℝ) < 5)
  obtain ⟨N_tail1, hN_tail1⟩ :=
    exists_const_mul_pow_le_pow (3 * Real.exp γ) 2 (by norm_num : (1 : ℝ) < 5)
  obtain ⟨N_tail2, hN_tail2⟩ :=
    exists_const_mul_pow_le_pow (3 * Real.exp 6 * Real.exp γ) 1 (by norm_num : (1 : ℝ) < 2)
  let K₀ : ℕ := max 20 (max (Nat.ceil B + 6) (max (Nat.ceil (C / Real.exp γ) + 6) (N_tail2 + 6)))
  let N₀ : ℕ := max 4096 (max (qN ^ K₀) (max (4 * N_weil + 4) N_tail1))
  refine ⟨C, N₀, fun n hn => ?_⟩
  have hn_4096 : 4096 ≤ n := le_trans (le_max_left _ _) hn
  have hn_qK0 : qN ^ K₀ ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_weil : 4 * N_weil + 4 ≤ n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hn
  have hn_tail1 : N_tail1 ≤ n :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hn
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  have hlogq_gt1 : 1 < Real.log q := by
    have h1 : Real.exp 1 < q := lt_trans Real.exp_one_lt_d9 (by linarith)
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h1
  have hlogbn_ge : (K₀ : ℝ) ≤ Real.logb q (n : ℝ) := by
    have hqK : (qN : ℝ) ^ K₀ ≤ (n : ℝ) := by exact_mod_cast hn_qK0
    calc (K₀ : ℝ) = Real.logb q (q ^ K₀) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by linarith), mul_one]
      _ ≤ Real.logb q (n : ℝ) :=
          Real.logb_le_logb_of_le (by linarith) (by positivity) hqK
  have hlogbn_ge20 : (20 : ℝ) ≤ Real.logb q (n : ℝ) :=
    le_trans (by exact_mod_cast le_max_left 20 _) hlogbn_ge
  have hlogbn_le_log : Real.logb q (n : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.logb]
    exact div_le_self (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) hlogq_gt1.le
  have hloglog_nn : 0 ≤ Real.logb q (Real.logb q (n : ℝ)) :=
    Real.logb_nonneg (by linarith) (by linarith)
  have hloglog_le : Real.logb q (Real.logb q (n : ℝ)) ≤ Real.logb q (n : ℝ) := by
    rw [Real.logb]
    calc Real.log (Real.logb q (n : ℝ)) / Real.log q
        ≤ Real.log (Real.logb q (n : ℝ)) :=
          div_le_self (Real.log_nonneg (by linarith)) hlogq_gt1.le
      _ ≤ Real.logb q (n : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
      _ ≤ Real.logb q (n : ℝ) := by linarith
  set ℓ := logPlusLogLog K n
  have hℓ_ge : Real.logb q (n : ℝ) ≤ ℓ := by unfold ℓ logPlusLogLog; linarith
  have hℓ_le : ℓ ≤ 2 * Real.logb q (n : ℝ) := by unfold ℓ logPlusLogLog; linarith
  set M : ℕ := Nat.floor (ℓ - 4)
  have hM_le : (M : ℝ) ≤ ℓ - 4 := Nat.floor_le (by linarith)
  have hM_gt : ℓ - 5 < (M : ℝ) := by
    have := Nat.lt_floor_add_one (ℓ - 4); linarith
  have hM_ge_half : Real.logb q (n : ℝ) / 2 ≤ (M : ℝ) := by linarith
  have hM_le_two : (M : ℝ) ≤ 2 * Real.logb q (n : ℝ) := by linarith
  have hM4 : 4 ≤ M := by
    have : (4 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have hMB : B ≤ (M : ℝ) := by
    have hK : (Nat.ceil B + 6 : ℝ) ≤ (K₀ : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_max_right 20 _)
    have hBc : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    linarith
  have hM_ge_Ntail2 : N_tail2 ≤ M := by
    have hK : (N_tail2 + 6 : ℝ) ≤ (K₀ : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right 20 _)
    have : (N_tail2 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have hM2_le : M * M ≤ n := by
    have h1 := four_mul_log_sq_le_self hn_4096
    have h2 : (M : ℝ) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by
      have hM_log : (M : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
      nlinarith
    have h3 : ((M * M : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  have hℓ_le_n : ℓ ≤ (n : ℝ) := by
    have h1 := four_mul_log_sq_le_self hn_4096
    have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by linarith
    nlinarith
  have hqM_le : q ^ M ≤ (n : ℝ) * Real.logb q (n : ℝ) / q ^ 4 := by
    have hqpos : 0 < q := by linarith
    have hqne1 : q ≠ 1 := by linarith
    have hrpow : q ^ (M : ℝ) ≤ q ^ (ℓ - 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) hM_le
    rw [Real.rpow_natCast] at hrpow
    have hval : q ^ (ℓ - 4) = (n : ℝ) * Real.logb q (n : ℝ) / q ^ 4 := by
      unfold ℓ logPlusLogLog
      rw [Real.rpow_sub hqpos, Real.rpow_add hqpos,
        Real.rpow_logb hqpos hqne1 hnR,
        Real.rpow_logb hqpos hqne1 (by linarith),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [hval] at hrpow
  have hR_le_div8 : (primesLE K M).card ≤ n / 8 := by
    have h1 := card_primesLE_le hq (by omega : 1 ≤ M)
    have h2 : ((primesLE K M).card : ℝ) ≤ 16 * (n : ℝ) / q ^ 4 := by
      calc ((primesLE K M).card : ℝ) ≤ 8 * q ^ M / (M : ℝ) := h1
        _ ≤ 8 * ((n : ℝ) * Real.logb q (n : ℝ) / q ^ 4) / (Real.logb q (n : ℝ) / 2) := by gcongr
        _ = 16 * (n : ℝ) / q ^ 4 := by
            have hne : Real.logb q (n : ℝ) ≠ 0 := by linarith
            field_simp [hne]; ring
    have hq4 : (625 : ℝ) ≤ q ^ 4 := by
      have : (5 : ℝ) ^ 4 ≤ q ^ 4 := pow_le_pow_left₀ (by norm_num) hq5 4
      linarith [show (5 : ℝ) ^ 4 = 625 by norm_num]
    have h3 : ((primesLE K M).card : ℝ) ≤ (n : ℝ) / 8 := by
      have : 16 * (n : ℝ) / q ^ 4 ≤ 16 * (n : ℝ) / 625 := by gcongr
      linarith
    have h4 : ((8 * (primesLE K M).card : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    have h5 : 8 * (primesLE K M).card ≤ n := by exact_mod_cast h4
    omega
  have hR_le_n : ((primesLE K M).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (primesLE K M).card ≤ n)
  have hdeg_sum_le : ((∑ P ∈ primesLE K M, P.natDegree : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 := sum_deg_primesLE_le hq M
    have hlog_le_n : Real.logb q (n : ℝ) ≤ (n : ℝ) := by linarith
    have hq4_ge : (2 : ℝ) ≤ q ^ 4 := by
      have : (5 : ℝ) ^ 4 ≤ q ^ 4 := pow_le_pow_left₀ (by norm_num) hq5 4
      linarith [show (5 : ℝ) ^ 4 = 625 by norm_num]
    calc ((∑ P ∈ primesLE K M, P.natDegree : ℕ) : ℝ)
        ≤ 2 * q ^ M := h1
      _ ≤ 2 * ((n : ℝ) * Real.logb q (n : ℝ) / q ^ 4) := by gcongr
      _ ≤ 2 * ((n : ℝ) * (n : ℝ) / 2) := by gcongr
      _ = (n : ℝ) ^ 2 := by ring
  have hpoly_le : 2 * (2 * A + 4) * (n : ℝ) ^ 3 ≤ (5 : ℝ) ^ (n / 4) := by
    have h1 := hN_weil (n / 4) (by omega)
    have hn_le8 : (n : ℝ) ≤ 8 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 8 * (n / 4))
    have hn3 : (n : ℝ) ^ 3 ≤ 512 * ((n / 4 : ℕ) : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ hnR.le hn_le8 3
      linarith [show (8 * ((n / 4 : ℕ) : ℝ)) ^ 3 = 512 * ((n / 4 : ℕ) : ℝ) ^ 3 by ring]
    have hposA : 0 ≤ 2 * (2 * A + 4) := by linarith
    calc 2 * (2 * A + 4) * (n : ℝ) ^ 3
        ≤ 2 * (2 * A + 4) * (512 * ((n / 4 : ℕ) : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hn3 hposA
      _ = (2 * (2 * A + 4) * 512) * ((n / 4 : ℕ) : ℝ) ^ 3 := by ring
      _ ≤ (5 : ℝ) ^ (n / 4) := h1
  have hmaster := master_err_bound hq hA1 (by omega : 2 ≤ n) hR_le_div8 hpoly_le
  have hsumW_diff := sum_resWeight_diff_le hq hA1 hWeil hRecip hn_pos hdeg_sum_le hmaster
  have hL1W_lo := sum_L1_mul_resWeight_ge hq hA1 hWeil hRecip hn_pos hdeg_sum_le hmaster
  have htail1 : 3 * Real.exp γ * (M : ℝ) * ((n : ℝ) / (5 : ℝ) ^ n) ≤ 1 := by
    have h1 := hN_tail1 n hn_tail1
    have hM_le_n : (M : ℝ) ≤ (n : ℝ) := by linarith
    calc 3 * Real.exp γ * (M : ℝ) * ((n : ℝ) / (5 : ℝ) ^ n)
        ≤ 3 * Real.exp γ * (n : ℝ) * ((n : ℝ) / (5 : ℝ) ^ n) := by gcongr
      _ = (3 * Real.exp γ * (n : ℝ) ^ 2) / (5 : ℝ) ^ n := by ring
      _ ≤ 1 := (div_le_one (by positivity)).2 h1
  have htail2 : 3 * Real.exp 6 * Real.exp γ * (M : ℝ) ≤ (2 : ℝ) ^ M := by
    simpa using hN_tail2 M hM_ge_Ntail2
  have hsmooth_lo := smooth_sum_lower_bound hq hMertens hM4 hMB hR_le_n hM2_le htail1 htail2
  -- Final averaging
  have hπn_pos : 0 < ((irredOfDegree K n).card : ℝ) :=
    lt_of_lt_of_le (by positivity) (card_irred_ge hq (by omega))
  have hsumW_le : ∑ Q ∈ irredOfDegree K n, resWeight K M Q ≤
      ((irredOfDegree K n).card : ℝ) * (1 + 1 / (n : ℝ)) := by
    have h1 := (abs_le.1 hsumW_diff).2
    have hstep : ∀ {w p r : ℝ}, w - p ≤ p / r → w ≤ p * (1 + 1 / r) := by
      intro w p r h; linarith [show p + p / r = p * (1 + 1 / r) by ring]
    exact hstep h1
  have hsumW_pos : 0 < ∑ Q ∈ irredOfDegree K n, resWeight K M Q := by
    have h1 := (abs_le.1 hsumW_diff).1
    have h2 : ((irredOfDegree K n).card : ℝ) / (n : ℝ) < ((irredOfDegree K n).card : ℝ) := by
      rw [div_lt_iff₀ hnR]
      have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      nlinarith only [hπn_pos, hn2R]
    have hstep : ∀ {w p d : ℝ}, -d ≤ w - p → d < p → 0 < w := by intro w p d h h'; linarith
    exact hstep h1 h2
  have hT_le_smooth : Real.exp γ * ℓ - C₁ ≤
      (∑ k ∈ Finset.range n, ∑ _f ∈ (monicOfDegree K k).filter (isMSmooth K M), (q ^ k)⁻¹) - 1 := by
    have hM_lo : Real.exp γ * (ℓ - 5) ≤ Real.exp γ * (M : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hM_gt]) (Real.exp_pos γ).le
    have hstep : ∀ {e l m b s : ℝ}, e * (l - 5) ≤ e * m → e * m - e * b - 2 ≤ s →
        e * l - ((5 + b) * e + 3) ≤ s - 1 := by intro e l m b s h1 h2; linarith
    exact hstep hM_lo hsmooth_lo
  have hT_lo : ((irredOfDegree K n).card : ℝ) * (Real.exp γ * ℓ - C₁) ≤
      ∑ Q ∈ irredOfDegree K n, L1 Q * resWeight K M Q :=
    le_trans (mul_le_mul_of_nonneg_left hT_le_smooth hπn_pos.le) hL1W_lo
  have hL_nn : 0 ≤ Real.exp γ * ℓ - C := by
    have hK : (Nat.ceil (C / Real.exp γ) + 6 : ℝ) ≤ (K₀ : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right 20 _)
    have hCc : C / Real.exp γ ≤ (Nat.ceil (C / Real.exp γ) : ℝ) := Nat.le_ceil _
    have h1 : C / Real.exp γ ≤ ℓ := by linarith only [hK, hCc, hlogbn_ge, hℓ_ge]
    have h2 : C ≤ Real.exp γ * ℓ := by
      rw [div_le_iff₀ (Real.exp_pos γ)] at h1; linarith only [h1]
    linarith only [h2]
  have hL_le : Real.exp γ * ℓ - C ≤ Real.exp γ * (n : ℝ) := by
    have hC_nn : 0 ≤ C := by
      have : 0 ≤ Real.exp γ := (Real.exp_pos γ).le
      have : 0 ≤ C₁ := by dsimp only [C₁]; nlinarith only [hB1, this]
      dsimp only [C]; linarith only [this, Real.exp_pos γ]
    have h1 : Real.exp γ * ℓ ≤ Real.exp γ * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hℓ_le_n (Real.exp_pos γ).le
    linarith only [hC_nn, h1]
  have havg : (Real.exp γ * ℓ - C) * ∑ Q ∈ irredOfDegree K n, resWeight K M Q ≤
      ∑ Q ∈ irredOfDegree K n, L1 Q * resWeight K M Q := by
    have hstep : ∀ {L e nR p w s : ℝ}, 0 < nR → 0 < p → 0 ≤ L → L ≤ e * nR →
        w ≤ p * (1 + 1 / nR) → p * (L + e) ≤ s → L * w ≤ s := by
      intro L e nR p w s hnR' hp' hLnn hLle hw hs
      calc L * w ≤ L * (p * (1 + 1 / nR)) := mul_le_mul_of_nonneg_left hw hLnn
        _ = p * (L + L / nR) := by ring
        _ ≤ p * (L + (e * nR) / nR) := by gcongr
        _ = p * (L + e) := by rw [mul_div_cancel_right₀ _ hnR'.ne']
        _ ≤ s := hs
    have hLeq : (Real.exp γ * ℓ - C) + Real.exp γ = Real.exp γ * ℓ - C₁ := by
      dsimp only [C]; ring
    exact hstep hnR hπn_pos hL_nn hL_le hsumW_le (hLeq.symm ▸ hT_lo)
  have hex : ∃ Q ∈ irredOfDegree K n, Real.exp γ * ℓ - C ≤ L1 Q := by
    by_contra h
    push Not at h
    have hexW : ∃ Q ∈ irredOfDegree K n, 0 < resWeight K M Q := by
      by_contra h0
      push Not at h0
      exact not_le_of_gt hsumW_pos (Finset.sum_nonpos fun Q hQ => h0 Q hQ)
    obtain ⟨Q₀, hQ₀, hWQ₀⟩ := hexW
    have hlt : ∑ Q ∈ irredOfDegree K n, L1 Q * resWeight K M Q <
        (Real.exp γ * ℓ - C) * ∑ Q ∈ irredOfDegree K n, resWeight K M Q := by
      rw [Finset.mul_sum]
      exact Finset.sum_lt_sum
        (fun Q hQ => mul_le_mul_of_nonneg_right (h Q hQ).le (resWeight_nonneg M Q))
        ⟨Q₀, hQ₀, mul_lt_mul_of_pos_right (h Q₀ hQ₀) hWQ₀⟩
    exact not_lt_of_ge havg hlt
  obtain ⟨Q, hQ, hLQ⟩ := hex
  exact ⟨Q, isInH_of_mem_irred hQ, hLQ⟩

end MainProof

end OMA.W8Proof

theorem OMA.solution : OMA.R_arxiv_1804_09847_R1_H1_R1.H4 := by
  intro K _ _ hq ⟨A₀, hWeil₀⟩ ⟨B₀, hMertens₀⟩ hRecip
  exact OMA.W8Proof.main_omega_bound hq hWeil₀ hMertens₀ hRecip
