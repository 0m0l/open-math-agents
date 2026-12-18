import OMAStatements.S_mo_365680
import Mathlib

open OMA.S_mo_365680 Polynomial

namespace OMA.P_mo_365680

private def esymmFinset {ι R : Type*} [CommRing R] (s : Finset ι) (x : ι → R) (k : ℕ) : R :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i

private lemma esymmFinset_zero {ι R : Type*} [CommRing R] (s : Finset ι) (x : ι → R) :
    esymmFinset s x 0 = 1 := by
  simp [esymmFinset]

private lemma esymmFinset_gt {ι R : Type*} [CommRing R] (s : Finset ι) (x : ι → R)
    {k : ℕ} (hk : s.card < k) : esymmFinset s x k = 0 := by
  simp [esymmFinset, Finset.powersetCard_eq_empty.mpr hk]

private lemma esymmFinset_insert {ι R : Type*} [CommRing R] [DecidableEq ι]
    {a : ι} {s : Finset ι} (ha : a ∉ s) (x : ι → R) (k : ℕ) :
    esymmFinset (insert a s) x (k + 1) =
      x a * esymmFinset s x k + esymmFinset s x (k + 1) := by
  unfold esymmFinset
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      have hat : a ∉ t := fun h => ha (Finset.mem_powersetCard.mp ht |>.1 h)
      rw [Finset.prod_insert hat]
    · intro t₁ ht₁ t₂ ht₂ h
      have h₁ : a ∉ t₁ := fun hmem => ha (Finset.mem_powersetCard.mp ht₁ |>.1 hmem)
      have h₂ : a ∉ t₂ := fun hmem => ha (Finset.mem_powersetCard.mp ht₂ |>.1 hmem)
      have := congrArg (fun u => u.erase a) h
      simpa [Finset.erase_insert h₁, Finset.erase_insert h₂] using this
  · rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rw [Finset.mem_image] at ht₂
    rcases ht₂ with ⟨u, _, rfl⟩
    exact ha (Finset.mem_powersetCard.mp ht₁ |>.1 (Finset.mem_insert_self a u))

private lemma esymmFinset_univ_eq_aeval {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (x : ι → R) (k : ℕ) :
    esymmFinset Finset.univ x k = MvPolynomial.aeval x (MvPolynomial.esymm ι ℤ k) := by
  unfold esymmFinset MvPolynomial.esymm
  simp [map_sum, map_prod]

private lemma prod_X_sub_C_eq_esymmFinset {ι R : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (x : ι → R) :
    ∏ i ∈ s, (Polynomial.X - Polynomial.C (x i)) =
      ∑ j ∈ Finset.range (s.card + 1),
        (-1 : R[X]) ^ j * (Polynomial.C (esymmFinset s x j) * Polynomial.X ^ (s.card - j)) := by
  induction s using Finset.induction_on with
  | empty => simp [esymmFinset_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, ih]
    rw [sub_mul, sub_eq_add_neg]
    have h1 : Polynomial.X * ∑ j ∈ Finset.range (s.card + 1),
        (-1 : R[X]) ^ j * (Polynomial.C (esymmFinset s x j) * Polynomial.X ^ (s.card - j)) =
        ∑ j ∈ Finset.range (s.card + 1),
          (-1 : R[X]) ^ j * (Polynomial.C (esymmFinset s x j) * Polynomial.X ^ (s.card + 1 - j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hpow : (Polynomial.X : R[X]) * Polynomial.X ^ (s.card - j) = Polynomial.X ^ (s.card + 1 - j) := by
        rw [← pow_succ' (Polynomial.X : R[X]), show s.card - j + 1 = s.card + 1 - j by omega]
      calc Polynomial.X * ((-1 : R[X]) ^ j * (Polynomial.C (esymmFinset s x j) * Polynomial.X ^ (s.card - j)))
          = (-1 : R[X]) ^ j * (Polynomial.C (esymmFinset s x j) * ((Polynomial.X : R[X]) * Polynomial.X ^ (s.card - j))) := by ring
        _ = (-1 : R[X]) ^ j * (Polynomial.C (esymmFinset s x j) * Polynomial.X ^ (s.card + 1 - j)) := by rw [hpow]
    have h2 : Polynomial.C (x a) * ∑ j ∈ Finset.range (s.card + 1),
        (-1 : R[X]) ^ j * (Polynomial.C (esymmFinset s x j) * Polynomial.X ^ (s.card - j)) =
        ∑ j ∈ Finset.range (s.card + 1),
          (-1 : R[X]) ^ j * (Polynomial.C (x a * esymmFinset s x j) * Polynomial.X ^ (s.card - j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      ring
    rw [h1, h2]
    have h1' : ∑ j ∈ Finset.range (s.card + 1),
        (-1 : R[X]) ^ j * (Polynomial.C (esymmFinset s x j) * Polynomial.X ^ (s.card + 1 - j)) =
        ∑ j ∈ Finset.range (s.card + 2),
          (-1 : R[X]) ^ j * (Polynomial.C (esymmFinset s x j) * Polynomial.X ^ (s.card + 1 - j)) := by
      symm
      rw [Finset.sum_range_succ, esymmFinset_gt s x (Nat.lt_succ_self s.card)]
      simp
    have h2' : -(∑ j ∈ Finset.range (s.card + 1),
        (-1 : R[X]) ^ j * (Polynomial.C (x a * esymmFinset s x j) * Polynomial.X ^ (s.card - j))) =
        ∑ j ∈ Finset.range (s.card + 1),
          (-1 : R[X]) ^ (j + 1) * (Polynomial.C (x a * esymmFinset s x j) * Polynomial.X ^ (s.card + 1 - (j + 1))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show s.card + 1 - (j + 1) = s.card - j by omega, pow_succ' (-1 : R[X])]
      ring
    rw [h1', h2', Finset.sum_range_succ' (fun j => (-1 : R[X]) ^ j *
      (Polynomial.C (esymmFinset s x j) * Polynomial.X ^ (s.card + 1 - j)))]
    rw [Finset.sum_range_succ' (fun j => (-1 : R[X]) ^ j *
      (Polynomial.C (esymmFinset (insert a s) x j) * Polynomial.X ^ (s.card + 1 - j)))]
    simp only [Nat.sub_zero, pow_zero, one_mul, esymmFinset_zero]
    rw [add_right_comm]
    congr 1
    rw [show s.card + 1 = 1 + s.card by omega, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [esymmFinset_insert ha x j, map_add]
    ring

private lemma prod_X_sub_C_eq_fromElementary {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)) =
      fromElementary (n := n)
        (fun j => Fin.cases 1 (fun i => MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) ℤ (i + 1))) j) := by
  rw [prod_X_sub_C_eq_esymmFinset]
  simp only [Finset.card_univ, Fintype.card_fin]
  unfold fromElementary
  rw [← Fin.sum_univ_eq_sum_range (n := n + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · simp [esymmFinset_zero]
  · simp [esymmFinset_univ_eq_aeval]

private lemma shiftedResultant_prod_eq {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (x : Fin n → R) :
    shiftedResultant n (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))) =
      ∏ i : Fin n, ∏ j : Fin n, (Polynomial.X + Polynomial.C (x i - x j)) := by
  let P : R[X] := ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))
  let PY : R[X][X] := P.map (Polynomial.C : R →+* R[X])
  let QY : R[X][X] := PY.comp (Polynomial.X + Polynomial.C Polynomial.X)
  change PY.resultant QY n n = _
  have hPY : PY = ∏ i : Fin n, (Polynomial.X - Polynomial.C (Polynomial.C (x i))) := by
    simp [PY, P, Polynomial.map_prod]
  have hQY : QY = ∏ i : Fin n, (Polynomial.X - Polynomial.C (Polynomial.C (x i) - Polynomial.X)) := by
    simp only [QY, hPY]
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]
    ring
  let K := FractionRing (R[X])
  let ι : R[X] →+* K := algebraMap (R[X]) K
  have hinj : Function.Injective ι := IsFractionRing.injective (R[X]) K
  apply hinj
  rw [← Polynomial.resultant_map_map]
  have hL : PY.map ι = ∏ i : Fin n, (Polynomial.X - Polynomial.C (ι (Polynomial.C (x i)))) := by
    rw [hPY, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => by simp
  have hR : QY.map ι = ∏ i : Fin n, (Polynomial.X - Polynomial.C (ι (Polynomial.C (x i) - Polynomial.X))) := by
    rw [hQY, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => by simp
  have hL_monic : (PY.map ι).Monic := by
    rw [hL]; exact Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hL_deg : (PY.map ι).natDegree = n := by
    rw [hL, Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp
  have hR_deg : (QY.map ι).natDegree ≤ n := by
    rw [hR, Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    have h1 : ∀ i : Fin n,
        (Polynomial.X - Polynomial.C (ι (Polynomial.C (x i) - Polynomial.X))).natDegree = 1 :=
      fun i => Polynomial.natDegree_X_sub_C _
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    simp
  have hL_splits : (PY.map ι).Splits := by
    rw [hL]
    exact Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C _
  have hL_roots : (PY.map ι).roots = (Finset.univ : Finset (Fin n)).val.map (fun i => ι (Polynomial.C (x i))) := by
    rw [hL, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C]
  have hres := Polynomial.resultant_eq_prod_eval (PY.map ι) (QY.map ι) n hR_deg hL_splits
  rw [hL_deg, hL_monic.leadingCoeff, one_pow, one_mul, hL_roots, Multiset.map_map] at hres
  rw [hres]
  simp only [Function.comp_def, Finset.prod_map_val]
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hR, Polynomial.eval_prod, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← map_sub]
  congr 1
  rw [map_sub]
  ring

private lemma double_prod_eq_pow_mul_lowerPair {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    (∏ i : Fin n, ∏ j : Fin n, (Polynomial.X + Polynomial.C (x i - x j))) =
      Polynomial.X ^ n * ∏ p : LowerPair n, (Polynomial.X ^ 2 - Polynomial.C ((x p.val.1 - x p.val.2) ^ 2)) := by
  have hprod : (∏ i : Fin n, ∏ j : Fin n, (Polynomial.X + Polynomial.C (x i - x j))) =
      ∏ p : Fin n × Fin n, (Polynomial.X + Polynomial.C (x p.1 - x p.2)) :=
    (Fintype.prod_prod_type (fun p : Fin n × Fin n => Polynomial.X + Polynomial.C (x p.1 - x p.2))).symm
  rw [hprod]
  let diag : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 = p.2)
  let lower : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 < p.1)
  let upper : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  have hunion : Finset.univ = diag ∪ (lower ∪ upper) := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, diag, lower, upper]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  have hd1 : Disjoint diag (lower ∪ upper) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, diag, lower, upper] at hp1 hp2
    omega
  have hd2 : Disjoint lower upper := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lower, upper] at hp1 hp2
    omega
  rw [hunion, Finset.prod_union hd1, Finset.prod_union hd2]
  have hdiag : ∏ p ∈ diag, (Polynomial.X + Polynomial.C (x p.1 - x p.2)) = Polynomial.X ^ n := by
    have hcard : diag.card = n := by
      have : diag = Finset.univ.image (fun i : Fin n => (i, i)) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, diag]
        constructor
        · intro h; exact ⟨p.1, Prod.ext rfl h⟩
        · rintro ⟨a, rfl⟩; rfl
      rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
      simp
    calc ∏ p ∈ diag, (Polynomial.X + Polynomial.C (x p.1 - x p.2))
        = ∏ _p ∈ diag, Polynomial.X := by
          refine Finset.prod_congr rfl fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, diag] at hp
          simp [hp]
      _ = Polynomial.X ^ diag.card := Finset.prod_const _
      _ = Polynomial.X ^ n := by rw [hcard]
  have hupper : ∏ p ∈ upper, (Polynomial.X + Polynomial.C (x p.1 - x p.2)) =
      ∏ p ∈ lower, (Polynomial.X + Polynomial.C (x p.2 - x p.1)) := by
    refine Finset.prod_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, upper, lower] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, upper, lower] at hq ⊢; exact hq
    · intro p _; rfl
  rw [hdiag]
  congr 1
  rw [hupper, ← Finset.prod_mul_distrib]
  have hpair : ∏ p ∈ lower, ((Polynomial.X + Polynomial.C (x p.1 - x p.2)) * (Polynomial.X + Polynomial.C (x p.2 - x p.1))) =
      ∏ p ∈ lower, (Polynomial.X ^ 2 - Polynomial.C ((x p.1 - x p.2) ^ 2)) := by
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [show (x p.2 - x p.1) = -(x p.1 - x p.2) by ring, map_neg, map_pow]
    ring
  rw [hpair]
  exact Finset.prod_subtype lower (p := fun p : Fin n × Fin n => p.2 < p.1)
    (fun p => by simp [lower]) (fun p => Polynomial.X ^ 2 - Polynomial.C ((x p.1 - x p.2) ^ 2))

private lemma coeff_pow_mul_prod_X_sq_sub_C {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (n k : ℕ) (hk : k ≤ Fintype.card ι) (d : ι → R) :
    (Polynomial.X ^ n * ∏ p : ι, (Polynomial.X ^ 2 - Polynomial.C (d p))).coeff
        (n + 2 * (Fintype.card ι - k)) =
      (-1 : R) ^ k * MvPolynomial.aeval d (MvPolynomial.esymm ι ℤ k) := by
  let m := Fintype.card ι
  have hvieta : ∏ p : ι, (Polynomial.X - Polynomial.C (d p)) =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : R[X]) ^ j * (Polynomial.C (esymmFinset Finset.univ d j) * Polynomial.X ^ (m - j)) := by
    simpa [m] using prod_X_sub_C_eq_esymmFinset (Finset.univ : Finset ι) d
  have hcomp := congrArg (Polynomial.aeval (Polynomial.X ^ 2 : R[X])) hvieta
  simp only [map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    algebraMap_eq] at hcomp
  have hcomp' : ∏ p : ι, (Polynomial.X ^ 2 - Polynomial.C (d p)) =
      ∑ j ∈ Finset.range (m + 1),
        Polynomial.C ((-1 : R) ^ j * esymmFinset Finset.univ d j) * Polynomial.X ^ (2 * (m - j)) := by
    rw [hcomp]
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X,
      Polynomial.aeval_C, algebraMap_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hcomp', Finset.mul_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (Polynomial.X ^ n * (Polynomial.C ((-1 : R) ^ j * esymmFinset Finset.univ d j) *
        Polynomial.X ^ (2 * (m - j)))).coeff (n + 2 * (m - k)) =
      if j = k then (-1 : R) ^ k * esymmFinset Finset.univ d k else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have heq : Polynomial.X ^ n * (Polynomial.C ((-1 : R) ^ j * esymmFinset Finset.univ d j) *
        Polynomial.X ^ (2 * (m - j))) =
        Polynomial.C ((-1 : R) ^ j * esymmFinset Finset.univ d j) *
          Polynomial.X ^ (n + 2 * (m - j)) := by
      rw [pow_add]; ring
    rw [heq, Polynomial.coeff_C_mul_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp only [hjk, ↓reduceIte]
      rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hk_mem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  rw [if_pos hk_mem, esymmFinset_univ_eq_aeval]

end OMA.P_mo_365680

theorem OMA.solution : type_of% @OMA.S_mo_365680.main := by
  intro n _ k hk
  let A := MvPolynomial (Fin n) ℤ
  let φ : A →+* A :=
    (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i + 1))).toRingHom
  let f : A[X] := fromElementary (n := n) (fun j => Fin.cases 1 MvPolynomial.X j)
  let P : A[X] := ∏ i : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X i : A))
  have hfP : f.map φ = P := by
    symm
    dsimp only [P, f]
    rw [OMA.P_mo_365680.prod_X_sub_C_eq_fromElementary]
    unfold fromElementary
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
      Polynomial.map_C, Polynomial.map_X]
    congr 3
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · simp [φ]
    · have hid : ∀ p : MvPolynomial (Fin n) ℤ, (MvPolynomial.aeval (MvPolynomial.X : Fin n → A)) p = p := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p q _ _ => simp
        | mul_X p a _ => simp
      simp only [Fin.cases_succ]
      erw [hid, MvPolynomial.aeval_X]
  have hshift : (shiftedResultant n f).map φ = shiftedResultant n P := by
    unfold shiftedResultant
    dsimp only
    change (Polynomial.mapRingHom φ) ((f.map Polynomial.C).resultant
      ((f.map Polynomial.C).comp (Polynomial.X + Polynomial.C Polynomial.X)) n n) = _
    rw [← Polynomial.resultant_map_map]
    have hm1 : (f.map Polynomial.C).map (Polynomial.mapRingHom φ) = P.map Polynomial.C := by
      rw [← hfP, Polynomial.map_map, Polynomial.map_map]
      congr 1
      exact RingHom.ext fun a => by simp
    have hm2 : ((f.map Polynomial.C).comp (Polynomial.X + Polynomial.C Polynomial.X)).map
        (Polynomial.mapRingHom φ) =
        (P.map Polynomial.C).comp (Polynomial.X + Polynomial.C Polynomial.X) := by
      rw [Polynomial.map_comp, hm1]
      simp [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    rw [hm1, hm2]
  have hres : shiftedResultant n P =
      Polynomial.X ^ n * ∏ p : LowerPair n,
        (Polynomial.X ^ 2 - Polynomial.C (((MvPolynomial.X p.val.1 - MvPolynomial.X p.val.2) : A) ^ 2)) := by
    dsimp only [P]
    rw [OMA.P_mo_365680.shiftedResultant_prod_eq, OMA.P_mo_365680.double_prod_eq_pow_mul_lowerPair]
  unfold expression
  change φ ((-1) ^ k * (shiftedResultant n f).coeff (n + 2 * (Fintype.card (LowerPair n) - k))) = _
  rw [map_mul, map_pow, map_neg, map_one, ← Polynomial.coeff_map, hshift, hres]
  rw [OMA.P_mo_365680.coeff_pow_mul_prod_X_sq_sub_C n k hk]
  have hsign : (-1 : A) ^ k * ((-1 : A) ^ k *
      MvPolynomial.aeval (fun p : LowerPair n => (MvPolynomial.X p.val.1 - MvPolynomial.X p.val.2 : A) ^ 2)
        (MvPolynomial.esymm (LowerPair n) ℤ k)) =
      MvPolynomial.aeval (fun p : LowerPair n => (MvPolynomial.X p.val.1 - MvPolynomial.X p.val.2 : A) ^ 2)
        (MvPolynomial.esymm (LowerPair n) ℤ k) := by
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  exact hsign
