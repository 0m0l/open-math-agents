import OMAStatements.S_arxiv_2302_05295
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

namespace OMA.S_arxiv_2302_05295_Proof

open OMA.S_arxiv_2302_05295
open scoped BigOperators

/-!
## Part 1: Inversion Signs and the Even Exterior Commutative Ring `EvenExt n R`
-/

def invCount {n : ℕ} (I J : Finset (Fin n)) : ℕ :=
  ((I ×ˢ J).filter fun p => p.2 < p.1).card

def wSign {n : ℕ} (R : Type*) [CommRing R] (I J : Finset (Fin n)) : R :=
  (-1 : R) ^ invCount I J

def bitSign {n : ℕ} (R : Type*) [CommRing R] (i : Fin n) (I : Finset (Fin n)) : R :=
  (-1 : R) ^ (I.filter fun j => j < i).card

lemma invCount_empty_left {n : ℕ} (J : Finset (Fin n)) : invCount ∅ J = 0 := by
  simp [invCount]

lemma invCount_empty_right {n : ℕ} (I : Finset (Fin n)) : invCount I ∅ = 0 := by
  simp [invCount]

lemma invCount_union_right {n : ℕ} (I J K : Finset (Fin n)) (h : Disjoint J K) :
    invCount I (J ∪ K) = invCount I J + invCount I K := by
  unfold invCount
  rw [Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
  refine Finset.disjoint_filter_filter ?_
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [Finset.mem_product] at hp1 hp2
  exact Finset.disjoint_left.mp h hp1.2 hp2.2

lemma invCount_union_left {n : ℕ} (I J K : Finset (Fin n)) (h : Disjoint I J) :
    invCount (I ∪ J) K = invCount I K + invCount J K := by
  unfold invCount
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  refine Finset.disjoint_filter_filter ?_
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [Finset.mem_product] at hp1 hp2
  exact Finset.disjoint_left.mp h hp1.1 hp2.1

lemma invCount_assoc {n : ℕ} {I J K : Finset (Fin n)}
    (hIJ : Disjoint I J) (hJK : Disjoint J K) :
    invCount I (J ∪ K) + invCount J K = invCount I J + invCount (I ∪ J) K := by
  rw [invCount_union_right I J K hJK, invCount_union_left I J K hIJ]
  omega

lemma invCount_comm {n : ℕ} {I J : Finset (Fin n)} (h : Disjoint I J) :
    invCount I J + invCount J I = I.card * J.card := by
  unfold invCount
  have hswap : ((J ×ˢ I).filter fun p => p.2 < p.1).card =
      ((I ×ˢ J).filter fun p => p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p1 _ p2 _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), by simp [hq.1.1, hq.1.2, hq.2], rfl⟩
  rw [hswap]
  have hdisj : Disjoint ((I ×ˢ J).filter fun p => p.2 < p.1)
      ((I ×ˢ J).filter fun p => p.1 < p.2) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    exact lt_asymm hp1.2 hp2.2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : ((I ×ˢ J).filter fun p => p.2 < p.1) ∪
      ((I ×ˢ J).filter fun p => p.1 < p.2) = I ×ˢ J := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hne : p.1 ≠ p.2 := fun heq => Finset.disjoint_left.mp h hp.1 (heq ▸ hp.2)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hp, hlt⟩
      · exact Or.inl ⟨hp, hgt⟩
  rw [hunion, Finset.card_product]

lemma neg_one_pow_eq_of_even_add {R : Type*} [CommRing R] {a b : ℕ} (h : Even (a + b)) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  have hmul : (-1 : R) ^ a * (-1 : R) ^ b = 1 := by
    rw [← pow_add]
    exact h.neg_one_pow
  calc (-1 : R) ^ a = (-1 : R) ^ a * ((-1 : R) ^ b * (-1 : R) ^ b) := by
        rw [← pow_add, Even.neg_one_pow ⟨b, rfl⟩, mul_one]
    _ = ((-1 : R) ^ a * (-1 : R) ^ b) * (-1 : R) ^ b := by ring
    _ = (-1 : R) ^ b := by rw [hmul, one_mul]

lemma wSign_comm_of_even {n : ℕ} (R : Type*) [CommRing R] {I J : Finset (Fin n)}
    (h : Disjoint I J) (he : Even I.card ∨ Even J.card) :
    wSign R I J = wSign R J I := by
  unfold wSign
  apply neg_one_pow_eq_of_even_add
  rw [invCount_comm h]
  rcases he with hI | hJ
  · exact hI.mul_right J.card
  · exact hJ.mul_left I.card

lemma wSign_empty_left {n : ℕ} (R : Type*) [CommRing R] (J : Finset (Fin n)) :
    wSign R ∅ J = 1 := by simp [wSign, invCount_empty_left]

lemma wSign_empty_right {n : ℕ} (R : Type*) [CommRing R] (I : Finset (Fin n)) :
    wSign R I ∅ = 1 := by simp [wSign, invCount_empty_right]

lemma wSign_assoc {n : ℕ} (R : Type*) [CommRing R] {I J K : Finset (Fin n)}
    (hIJ : Disjoint I J) (hJK : Disjoint J K) :
    wSign R I (J ∪ K) * wSign R J K = wSign R I J * wSign R (I ∪ J) K := by
  unfold wSign
  rw [← pow_add, ← pow_add, invCount_assoc hIJ hJK]

lemma even_sdiff {n : ℕ} {M I : Finset (Fin n)} (hIM : I ⊆ M)
    (hM : Even M.card) (hI : Even I.card) : Even (M \ I).card := by
  have hsum := Finset.card_sdiff_add_card_eq_card hIM
  rcases hM with ⟨a, ha⟩
  rcases hI with ⟨b, hb⟩
  refine ⟨a - b, ?_⟩
  omega

/-- The commutative ring of even exterior forms over a commutative ring `R`. -/
structure EvenExt (n : ℕ) (R : Type*) where
  coeff : EvenIndex n → R

lemma EvenExt.ext {n : ℕ} {R : Type*} {x y : EvenExt n R} (h : ∀ I, x.coeff I = y.coeff I) :
    x = y := by
  cases x; cases y; congr; funext I; exact h I

def evenCoeff {n : ℕ} {R : Type*} [Zero R] (x : EvenExt n R) (I : Finset (Fin n)) : R :=
  if h : Even I.card then x.coeff ⟨I, h⟩ else 0

lemma evenCoeff_of_even {n : ℕ} {R : Type*} [Zero R] (x : EvenExt n R) (I : EvenIndex n) :
    evenCoeff x I.val = x.coeff I := by
  simp [evenCoeff, I.property]

lemma evenCoeff_of_not_even {n : ℕ} {R : Type*} [Zero R] (x : EvenExt n R) {I : Finset (Fin n)}
    (h : ¬ Even I.card) : evenCoeff x I = 0 := by
  simp [evenCoeff, h]

instance {n : ℕ} {R : Type*} [CommRing R] : Zero (EvenExt n R) :=
  ⟨⟨fun _ => 0⟩⟩

instance {n : ℕ} {R : Type*} [CommRing R] : One (EvenExt n R) :=
  ⟨⟨fun I => if I.val = ∅ then 1 else 0⟩⟩

instance {n : ℕ} {R : Type*} [CommRing R] : Add (EvenExt n R) :=
  ⟨fun x y => ⟨fun I => x.coeff I + y.coeff I⟩⟩

instance {n : ℕ} {R : Type*} [CommRing R] : Neg (EvenExt n R) :=
  ⟨fun x => ⟨fun I => -x.coeff I⟩⟩

instance {n : ℕ} {R : Type*} [CommRing R] : Sub (EvenExt n R) :=
  ⟨fun x y => ⟨fun I => x.coeff I - y.coeff I⟩⟩

instance {n : ℕ} {R : Type*} [CommRing R] : Mul (EvenExt n R) :=
  ⟨fun x y => ⟨fun M =>
    ∑ I ∈ M.val.powerset, wSign R I (M.val \ I) * evenCoeff x I * evenCoeff y (M.val \ I)⟩⟩

instance {n : ℕ} {R : Type*} [CommRing R] : SMul R (EvenExt n R) :=
  ⟨fun c x => ⟨fun I => c * x.coeff I⟩⟩

lemma evenMul_coeff_eq {n : ℕ} {R : Type*} [CommRing R] (x y : EvenExt n R) (M : EvenIndex n) :
    (x * y).coeff M =
      ∑ I ∈ M.val.powerset, wSign R I (M.val \ I) * evenCoeff x I * evenCoeff y (M.val \ I) :=
  rfl

lemma evenCoeff_mul {n : ℕ} {R : Type*} [CommRing R] (x y : EvenExt n R) (M : Finset (Fin n)) :
    evenCoeff (x * y) M =
      ∑ I ∈ M.powerset, wSign R I (M \ I) * evenCoeff x I * evenCoeff y (M \ I) := by
  by_cases hM : Even M.card
  · rw [evenCoeff_of_even (x * y) ⟨M, hM⟩]; rfl
  · rw [evenCoeff_of_not_even (x * y) hM]
    symm
    apply Finset.sum_eq_zero
    intro I hI
    have hIM : I ⊆ M := Finset.mem_powerset.mp hI
    by_cases hIev : Even I.card
    · have hnot : ¬ Even (M \ I).card := by
        intro hdiff
        have hc : M.card = I.card + (M \ I).card := by
          have := Finset.card_sdiff_add_card_eq_card hIM
          omega
        exact hM (hc ▸ hIev.add hdiff)
      rw [evenCoeff_of_not_even y hnot, mul_zero]
    · rw [evenCoeff_of_not_even x hIev, mul_zero, zero_mul]

lemma evenExt_mul_comm {n : ℕ} {R : Type*} [CommRing R] (x y : EvenExt n R) : x * y = y * x := by
  apply EvenExt.ext
  intro M
  rw [evenMul_coeff_eq, evenMul_coeff_eq]
  refine Finset.sum_bij (fun I _ => M.val \ I) ?_ ?_ ?_ ?_
  · intro I hI
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro I1 hI1 I2 hI2 heq
    have h1 : I1 ⊆ M.val := Finset.mem_powerset.mp hI1
    have h2 : I2 ⊆ M.val := Finset.mem_powerset.mp hI2
    have := congrArg (M.val \ ·) heq
    simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using this
  · intro J hJ
    have hJM : J ⊆ M.val := Finset.mem_powerset.mp hJ
    exact ⟨M.val \ J, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hJM⟩
  · intro I hI
    have hIM : I ⊆ M.val := Finset.mem_powerset.mp hI
    rw [Finset.sdiff_sdiff_eq_self hIM]
    by_cases hIev : Even I.card
    · have hdisj : Disjoint I (M.val \ I) := Finset.disjoint_sdiff
      rw [wSign_comm_of_even R hdisj (Or.inl hIev)]
      ring
    · rw [evenCoeff_of_not_even x hIev, mul_zero, zero_mul, mul_zero]

lemma evenExt_mul_assoc {n : ℕ} {R : Type*} [CommRing R] (x y z : EvenExt n R) :
    x * y * z = x * (y * z) := by
  apply EvenExt.ext
  intro M
  rw [evenMul_coeff_eq, evenMul_coeff_eq]
  simp_rw [evenCoeff_mul, Finset.mul_sum, Finset.sum_mul]
  -- Left: sum over K in M.powerset, sum over I in K.powerset
  -- Right: sum over I in M.powerset, sum over J in (M \ I).powerset
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p _ => ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
    exact ⟨hp.2.trans hp.1, Finset.sdiff_subset_sdiff hp.1 subset_rfl⟩
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp1 hp2
    cases p1 with | mk K1 I1 =>
    cases p2 with | mk K2 I2 =>
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hdiff⟩
    dsimp only at hp1 hp2
    congr 1
    rw [← Finset.sdiff_union_of_subset hp1.2, ← Finset.sdiff_union_of_subset hp2.2, hdiff]
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hq
    refine ⟨⟨q.1 ∪ q.2, q.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powerset]
      exact ⟨Finset.union_subset hq.1 (hq.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · have hdisj : Disjoint q.1 q.2 :=
        Finset.disjoint_of_subset_right hq.2 Finset.disjoint_sdiff
      simp [Finset.union_sdiff_cancel_left hdisj]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    rcases p with ⟨K, I⟩
    dsimp only
    have hIK : I ⊆ K := hp.2
    have hKM : K ⊆ M.val := hp.1
    have hJ : K \ I ⊆ M.val \ I := Finset.sdiff_subset_sdiff hKM subset_rfl
    have hMK : (M.val \ I) \ (K \ I) = M.val \ K := by
      ext a
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨haM, haI⟩, hnot⟩
        refine ⟨haM, fun haK => hnot ⟨haK, haI⟩⟩
      · rintro ⟨haM, haK⟩
        exact ⟨⟨haM, fun haI => haK (hIK haI)⟩, fun h => haK h.1⟩
    rw [hMK]
    have hdisj1 : Disjoint I (K \ I) := Finset.disjoint_sdiff
    have hdisj2 : Disjoint (K \ I) (M.val \ K) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.disjoint_sdiff
    have hunion1 : I ∪ (K \ I) = K := Finset.union_sdiff_of_subset hIK
    have hunion2 : (K \ I) ∪ (M.val \ K) = M.val \ I := by
      ext a
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨haK, haI⟩ | ⟨haM, haK⟩)
        · exact ⟨hKM haK, haI⟩
        · exact ⟨haM, fun haI => haK (hIK haI)⟩
      · rintro ⟨haM, haI⟩
        by_cases haK : a ∈ K
        · exact Or.inl ⟨haK, haI⟩
        · exact Or.inr ⟨haM, haK⟩
    have hsign := wSign_assoc R hdisj1 hdisj2
    rw [hunion1, hunion2] at hsign
    calc wSign R K (M.val \ K) * (wSign R I (K \ I) * evenCoeff x I * evenCoeff y (K \ I)) *
            evenCoeff z (M.val \ K)
        = (wSign R I (K \ I) * wSign R K (M.val \ K)) *
            (evenCoeff x I * evenCoeff y (K \ I) * evenCoeff z (M.val \ K)) := by ring
      _ = (wSign R I (M.val \ I) * wSign R (K \ I) (M.val \ K)) *
            (evenCoeff x I * evenCoeff y (K \ I) * evenCoeff z (M.val \ K)) := by rw [← hsign]
      _ = wSign R I (M.val \ I) * evenCoeff x I *
            (wSign R (K \ I) (M.val \ K) * evenCoeff y (K \ I) * evenCoeff z (M.val \ K)) := by
          ring

lemma evenExt_one_mul {n : ℕ} {R : Type*} [CommRing R] (x : EvenExt n R) : 1 * x = x := by
  apply EvenExt.ext
  intro M
  rw [evenMul_coeff_eq]
  rw [Finset.sum_eq_single ∅]
  · simp only [Finset.sdiff_empty, wSign_empty_left, one_mul, evenCoeff, dite_true,
      M.property]
    change (if (∅ : Finset (Fin n)) = ∅ then (1 : R) else 0) * x.coeff M = x.coeff M
    simp
  · intro I _ hne
    have h0 : evenCoeff (1 : EvenExt n R) I = 0 := by
      unfold evenCoeff
      split_ifs with h
      · change (if I = ∅ then (1 : R) else 0) = 0
        simp [hne]
      · rfl
    rw [h0, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.empty_mem_powerset M.val) h

lemma evenExt_left_distrib {n : ℕ} {R : Type*} [CommRing R] (x y z : EvenExt n R) :
    x * (y + z) = x * y + x * z := by
  apply EvenExt.ext
  intro M
  change (x * (y + z)).coeff M = (x * y).coeff M + (x * z).coeff M
  rw [evenMul_coeff_eq, evenMul_coeff_eq, evenMul_coeff_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hyz : evenCoeff (y + z) (M.val \ I) = evenCoeff y (M.val \ I) + evenCoeff z (M.val \ I) := by
    unfold evenCoeff
    split_ifs
    · rfl
    · simp
  rw [hyz]; ring

instance {n : ℕ} {R : Type*} [CommRing R] : CommRing (EvenExt n R) where
  add := (· + ·)
  add_assoc a b c := by apply EvenExt.ext; intro I; exact add_assoc _ _ _
  zero := 0
  zero_add a := by apply EvenExt.ext; intro I; exact zero_add _
  add_zero a := by apply EvenExt.ext; intro I; exact add_zero _
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by apply EvenExt.ext; intro I; exact sub_eq_add_neg _ _
  zsmul := zsmulRec
  neg_add_cancel a := by apply EvenExt.ext; intro I; exact neg_add_cancel _
  add_comm a b := by apply EvenExt.ext; intro I; exact add_comm _ _
  mul := (· * ·)
  mul_assoc := evenExt_mul_assoc
  one := 1
  one_mul := evenExt_one_mul
  mul_one a := by rw [evenExt_mul_comm, evenExt_one_mul]
  left_distrib := evenExt_left_distrib
  right_distrib a b c := by
    rw [evenExt_mul_comm, evenExt_left_distrib, evenExt_mul_comm c a, evenExt_mul_comm c b]
  zero_mul a := by
    apply EvenExt.ext; intro M; rw [evenMul_coeff_eq]
    apply Finset.sum_eq_zero; intro I _
    have h0 : evenCoeff (0 : EvenExt n R) I = 0 := by unfold evenCoeff; split_ifs <;> rfl
    rw [h0, mul_zero, zero_mul]
  mul_zero a := by
    rw [evenExt_mul_comm]
    apply EvenExt.ext; intro M; rw [evenMul_coeff_eq]
    apply Finset.sum_eq_zero; intro I _
    have h0 : evenCoeff (0 : EvenExt n R) I = 0 := by unfold evenCoeff; split_ifs <;> rfl
    rw [h0, mul_zero, zero_mul]
  mul_comm := evenExt_mul_comm

/-- Scalar embedding `R →+* EvenExt n R`. -/
def evenScalar {n : ℕ} {R : Type*} [CommRing R] : R →+* EvenExt n R where
  toFun c := ⟨fun I => if I.val = ∅ then c else 0⟩
  map_one' := rfl
  map_mul' a b := by
    apply EvenExt.ext
    intro M
    rw [evenMul_coeff_eq]
    rw [Finset.sum_eq_single ∅]
    · simp only [Finset.sdiff_empty, wSign_empty_left, one_mul, evenCoeff, dite_true,
        M.property]
      by_cases hM : M.val = ∅ <;> simp [hM]
    · intro I _ hne
      have h0 : evenCoeff (⟨fun J => if J.val = ∅ then a else 0⟩ : EvenExt n R) I = 0 := by
        unfold evenCoeff
        split_ifs <;> simp [hne]
      rw [h0, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.empty_mem_powerset M.val) h
  map_zero' := by apply EvenExt.ext; intro I; change (if I.val = ∅ then (0 : R) else 0) = 0; simp
  map_add' a b := by
    apply EvenExt.ext; intro I
    change (if I.val = ∅ then a + b else 0) =
      (if I.val = ∅ then a else 0) + (if I.val = ∅ then b else 0)
    split_ifs <;> ring

lemma evenScalar_mul_eq_smul {n : ℕ} {R : Type*} [CommRing R] (c : R) (x : EvenExt n R) :
    evenScalar c * x = c • x := by
  apply EvenExt.ext
  intro M
  rw [evenMul_coeff_eq]
  rw [Finset.sum_eq_single ∅]
  · simp [evenScalar, evenCoeff, Even.zero, wSign_empty_left, M.property, HSMul.hSMul, SMul.smul]
  · intro I _ hne
    have h0 : evenCoeff (evenScalar c : EvenExt n R) I = 0 := by
      unfold evenCoeff evenScalar; dsimp
      by_cases hI : Even I.card
      · rw [dif_pos hI, if_neg hne]
      · rw [dif_neg hI]
    rw [h0, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.empty_mem_powerset M.val) h

instance {n : ℕ} {R : Type*} [CommRing R] : Algebra R (EvenExt n R) where
  smul := (· • ·)
  algebraMap := evenScalar
  commutes' _ _ := mul_comm _ _
  smul_def' c x := (evenScalar_mul_eq_smul c x).symm

/-- Functorial ring homomorphism `EvenExt n R →+* EvenExt n S` induced by `f : R →+* S`. -/
def mapEvenExt {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    EvenExt n R →+* EvenExt n S where
  toFun x := ⟨fun I => f (x.coeff I)⟩
  map_one' := by
    apply EvenExt.ext; intro I
    change f (if I.val = ∅ then 1 else 0) = if I.val = ∅ then 1 else 0
    split_ifs <;> simp
  map_mul' x y := by
    apply EvenExt.ext; intro M
    change f (∑ I ∈ M.val.powerset, wSign R I (M.val \ I) * evenCoeff x I * evenCoeff y (M.val \ I)) =
      ∑ I ∈ M.val.powerset, wSign S I (M.val \ I) * evenCoeff ⟨fun I => f (x.coeff I)⟩ I *
        evenCoeff ⟨fun I => f (y.coeff I)⟩ (M.val \ I)
    rw [map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_mul]
    have hws : f (wSign R I (M.val \ I)) = wSign S I (M.val \ I) := by
      simp [wSign]
    have hx : f (evenCoeff x I) = evenCoeff ⟨fun J => f (x.coeff J)⟩ I := by
      unfold evenCoeff; split_ifs <;> simp
    have hy : f (evenCoeff y (M.val \ I)) = evenCoeff ⟨fun J => f (y.coeff J)⟩ (M.val \ I) := by
      unfold evenCoeff; split_ifs <;> simp
    rw [hws, hx, hy]
  map_zero' := by apply EvenExt.ext; intro I; exact map_zero f
  map_add' x y := by apply EvenExt.ext; intro I; exact map_add f _ _

/-!
## Part 2: Full Exterior Space `Ext n` and Clifford Operators
-/

abbrev Ext (n : ℕ) := Finset (Fin n) → ℂ

noncomputable def extOf {n : ℕ} (s : HalfSpin n) : Ext n := coefficient s

def evenOf {n : ℕ} (x : Ext n) : HalfSpin n := fun I => x I.val

def isEvenExt {n : ℕ} (x : Ext n) : Prop := ∀ I : Finset (Fin n), ¬ Even I.card → x I = 0

lemma extOf_isEven {n : ℕ} (s : HalfSpin n) : isEvenExt (extOf s) := by
  intro I hI; simp [extOf, coefficient, hI]

lemma evenOf_extOf {n : ℕ} (s : HalfSpin n) : evenOf (extOf s) = s := by
  funext I; simp [evenOf, extOf, coefficient, I.property]

lemma extOf_evenOf {n : ℕ} {x : Ext n} (hx : isEvenExt x) : extOf (evenOf x) = x := by
  funext I
  unfold extOf coefficient evenOf
  split_ifs with h
  · rfl
  · exact (hx I h).symm

/-- Single-element exterior multiplication `e_i ∧ ·` on `Ext n`. -/
def wedge1 {n : ℕ} (i : Fin n) (x : Ext n) : Ext n :=
  fun I => if i ∈ I then bitSign ℂ i I * x (I.erase i) else 0

/-- Single-element contraction `f_i ⌟ ·` on `Ext n`. -/
def contract1 {n : ℕ} (i : Fin n) (x : Ext n) : Ext n :=
  fun I => if i ∉ I then bitSign ℂ i I * x (insert i I) else 0

/-- Clifford action of `v ∈ SplitSpace n` on `x ∈ Ext n`. -/
def cliffordAct {n : ℕ} (v : SplitSpace n) (x : Ext n) : Ext n :=
  fun I => ∑ i : Fin n, (v.1 i * wedge1 i x I + v.2 i * contract1 i x I)

lemma cliffordAct_eq_cliffordCoefficient {n : ℕ} (s : HalfSpin n) (v : SplitSpace n)
    (I : OddIndex n) :
    cliffordAct v (extOf s) I.val = cliffordCoefficient s v I := by
  unfold cliffordAct cliffordCoefficient wedge1 contract1 bitSign extOf
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I.val <;> simp [hi] <;> ring

lemma bitSign_erase_self {n : ℕ} (i : Fin n) (I : Finset (Fin n)) :
    bitSign ℂ i (I.erase i) = bitSign ℂ i I := by
  unfold bitSign
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hjI⟩, hlt⟩ => ⟨hjI, hlt⟩, fun ⟨hjI, hlt⟩ => ⟨⟨ne_of_lt hlt, hjI⟩, hlt⟩⟩

lemma bitSign_insert_self {n : ℕ} (i : Fin n) (I : Finset (Fin n)) :
    bitSign ℂ i (insert i I) = bitSign ℂ i I := by
  unfold bitSign
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨h, hlt⟩ => ⟨h.resolve_left (ne_of_lt hlt), hlt⟩, fun ⟨hjI, hlt⟩ => ⟨Or.inr hjI, hlt⟩⟩

lemma bitSign_erase_of_ne {n : ℕ} {i j : Fin n} (_hne : i ≠ j) {I : Finset (Fin n)} (hj : j ∈ I) :
    bitSign ℂ i (I.erase j) = if j < i then -bitSign ℂ i I else bitSign ℂ i I := by
  unfold bitSign
  split_ifs with hlt
  · have hmem : j ∈ I.filter (fun k => k < i) := Finset.mem_filter.mpr ⟨hj, hlt⟩
    have hfilt : (I.erase j).filter (fun k => k < i) = (I.filter (fun k => k < i)).erase j := by
      ext k; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [hfilt, Finset.card_erase_of_mem hmem]
    have hpos : 0 < (I.filter (fun k => k < i)).card := Finset.card_pos.mpr ⟨j, hmem⟩
    cases hcard : (I.filter (fun k => k < i)).card with
    | zero => omega
    | succ m => simp [pow_succ]
  · congr 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hkI⟩, hki⟩ => ⟨hkI, hki⟩,
      fun ⟨hkI, hki⟩ => ⟨⟨fun heq => hlt (heq ▸ hki), hkI⟩, hki⟩⟩

lemma bitSign_insert_of_ne {n : ℕ} {i j : Fin n} (hne : i ≠ j) {I : Finset (Fin n)} (hj : j ∉ I) :
    bitSign ℂ i (insert j I) = if j < i then -bitSign ℂ i I else bitSign ℂ i I := by
  have h := bitSign_erase_of_ne hne (Finset.mem_insert_self j I)
  rw [Finset.erase_insert hj] at h
  split_ifs at h ⊢
  · rw [h]; ring
  · exact h.symm

lemma wedge1_wedge1_self {n : ℕ} (i : Fin n) (x : Ext n) :
    wedge1 i (wedge1 i x) = 0 := by
  funext I
  simp [wedge1]

lemma contract1_contract1_self {n : ℕ} (i : Fin n) (x : Ext n) :
    contract1 i (contract1 i x) = 0 := by
  funext I
  simp [contract1]

lemma wedge1_wedge1_anticomm {n : ℕ} {i j : Fin n} (hne : i ≠ j) (x : Ext n) :
    wedge1 i (wedge1 j x) = -wedge1 j (wedge1 i x) := by
  funext I
  change wedge1 i (wedge1 j x) I = -(wedge1 j (wedge1 i x) I)
  unfold wedge1
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
  · have hji : j ∈ I.erase i := Finset.mem_erase.mpr ⟨hne.symm, hj⟩
    have hij : i ∈ I.erase j := Finset.mem_erase.mpr ⟨hne, hi⟩
    simp only [hi, hj, hji, hij, ↓reduceIte, Finset.erase_right_comm]
    rw [bitSign_erase_of_ne hne.symm hi, bitSign_erase_of_ne hne hj]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, not_lt_of_gt hlt]; ring
    · simp [hgt, not_lt_of_gt hgt]; ring
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

lemma contract1_contract1_anticomm {n : ℕ} {i j : Fin n} (hne : i ≠ j) (x : Ext n) :
    contract1 i (contract1 j x) = -contract1 j (contract1 i x) := by
  funext I
  change contract1 i (contract1 j x) I = -(contract1 j (contract1 i x) I)
  unfold contract1
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · have hji : j ∉ insert i I := by simp [hne.symm, hj]
    have hij : i ∉ insert j I := by simp [hne, hi]
    simp only [hi, hj, hji, hij, not_false_eq_true, ↓reduceIte, Finset.insert_comm]
    rw [bitSign_insert_of_ne hne.symm hi, bitSign_insert_of_ne hne hj]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, not_lt_of_gt hlt]; ring
    · simp [hgt, not_lt_of_gt hgt]; ring

lemma wedge1_contract1_self {n : ℕ} (i : Fin n) (x : Ext n) :
    wedge1 i (contract1 i x) + contract1 i (wedge1 i x) = x := by
  funext I
  change wedge1 i (contract1 i x) I + contract1 i (wedge1 i x) I = x I
  unfold wedge1 contract1
  by_cases hi : i ∈ I
  · have h1 : i ∉ I.erase i := Finset.notMem_erase i I
    simp only [hi, h1, not_false_eq_true, ↓reduceIte, not_true_eq_false, add_zero,
      Finset.insert_erase hi, bitSign_erase_self]
    unfold bitSign
    rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
  · have h1 : i ∈ insert i I := Finset.mem_insert_self i I
    simp only [hi, h1, not_false_eq_true, ↓reduceIte, zero_add,
      Finset.erase_insert hi, bitSign_insert_self]
    unfold bitSign
    rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]

lemma wedge1_contract1_anticomm {n : ℕ} {i j : Fin n} (hne : i ≠ j) (x : Ext n) :
    wedge1 i (contract1 j x) + contract1 j (wedge1 i x) = 0 := by
  funext I
  change wedge1 i (contract1 j x) I + contract1 j (wedge1 i x) I = 0
  unfold wedge1 contract1
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
  · simp [hi, hj, hne.symm]
  · have hji : j ∉ I.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    have hij : i ∈ insert j I := Finset.mem_insert_of_mem hi
    have hcomm : insert j (I.erase i) = (insert j I).erase i :=
      (Finset.erase_insert_of_ne hne.symm).symm
    simp only [hi, hj, hji, hij, not_false_eq_true, ↓reduceIte, hcomm]
    rw [bitSign_erase_of_ne hne.symm hi, bitSign_insert_of_ne hne hj]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, not_lt_of_gt hlt]; ring
    · simp [hgt, not_lt_of_gt hgt]; ring
  · simp [hi, hj]
  · simp [hi, hj, hne]

/-!
## Part 3: Membership Lemmas, Derivations, and `CliffordSym`
-/

lemma cliffordAct_even_of_even {n : ℕ} (s : HalfSpin n) (v : SplitSpace n)
    {I : Finset (Fin n)} (hI : Even I.card) :
    cliffordAct v (extOf s) I = 0 := by
  unfold cliffordAct wedge1 contract1 extOf coefficient
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ I
  · have hnot : ¬ Even (I.erase i).card := by
      rw [Finset.card_erase_of_mem hi]
      rcases hI with ⟨k, hk⟩
      have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
      intro ⟨m, hm⟩
      omega
    rw [if_pos hi, if_neg (not_not.mpr hi), dif_neg hnot]
    ring
  · have hnot : ¬ Even (insert i I).card := by
      rw [Finset.card_insert_of_notMem hi]
      rcases hI with ⟨k, hk⟩
      intro ⟨m, hm⟩
      omega
    rw [if_neg hi, if_pos hi, dif_neg hnot]
    ring

lemma mem_annihilator_iff {n : ℕ} (s : HalfSpin n) (v : SplitSpace n) :
    v ∈ annihilator s ↔ ∀ I : OddIndex n, cliffordCoefficient s v I = 0 := by
  let S : Submodule ℂ (SplitSpace n) :=
    { carrier := {w | ∀ I : OddIndex n, cliffordCoefficient s w I = 0}
      zero_mem' := by
        intro I; unfold cliffordCoefficient
        apply Finset.sum_eq_zero; intro i _; split_ifs <;> simp
      add_mem' := by
        intro w1 w2 hw1 hw2 I
        have h1 := hw1 I
        have h2 := hw2 I
        unfold cliffordCoefficient at h1 h2 ⊢
        have hlin : ∀ i : Fin n,
            (-1 : ℂ) ^ (I.val.filter fun j => j < i).card *
              (if i ∈ I.val then (w1 + w2).1 i * coefficient s (I.val.erase i)
               else (w1 + w2).2 i * coefficient s (insert i I.val)) =
            (-1 : ℂ) ^ (I.val.filter fun j => j < i).card *
              (if i ∈ I.val then w1.1 i * coefficient s (I.val.erase i)
               else w1.2 i * coefficient s (insert i I.val)) +
            (-1 : ℂ) ^ (I.val.filter fun j => j < i).card *
              (if i ∈ I.val then w2.1 i * coefficient s (I.val.erase i)
               else w2.2 i * coefficient s (insert i I.val)) := by
          intro i; split_ifs <;> simp [Prod.fst_add, Prod.snd_add] <;> ring
        simp_rw [hlin, Finset.sum_add_distrib, h1, h2, add_zero]
      smul_mem' := by
        intro c w hw I
        have h1 := hw I
        unfold cliffordCoefficient at h1 ⊢
        have hlin : ∀ i : Fin n,
            (-1 : ℂ) ^ (I.val.filter fun j => j < i).card *
              (if i ∈ I.val then (c • w).1 i * coefficient s (I.val.erase i)
               else (c • w).2 i * coefficient s (insert i I.val)) =
            c * ((-1 : ℂ) ^ (I.val.filter fun j => j < i).card *
              (if i ∈ I.val then w.1 i * coefficient s (I.val.erase i)
               else w.2 i * coefficient s (insert i I.val))) := by
          intro i; split_ifs <;> simp [Prod.smul_fst, Prod.smul_snd] <;> ring
        simp_rw [hlin, ← Finset.mul_sum, h1, mul_zero] }
  have hspan : annihilator s = S := by
    unfold annihilator
    exact Submodule.span_eq S
  rw [hspan]
  rfl

lemma mem_annihilator_iff_cliffordAct {n : ℕ} (s : HalfSpin n) (v : SplitSpace n) :
    v ∈ annihilator s ↔ cliffordAct v (extOf s) = 0 := by
  rw [mem_annihilator_iff]
  constructor
  · intro h
    funext I
    by_cases hI : Even I.card
    · exact cliffordAct_even_of_even s v hI
    · have hodd : Odd I.card := Nat.not_even_iff_odd.mp hI
      rw [cliffordAct_eq_cliffordCoefficient s v ⟨I, hodd⟩]
      exact h ⟨I, hodd⟩
  · intro h I
    rw [← cliffordAct_eq_cliffordCoefficient s v I, h]
    rfl

/-- Directional derivative of a coordinate polynomial at `s` in direction `v`. -/
noncomputable def derivAt {n : ℕ} (s v : HalfSpin n) (p : MvPolynomial (EvenIndex n) ℂ) : ℂ :=
  ∑ i : EvenIndex n, MvPolynomial.eval s (MvPolynomial.pderiv i p) * v i

lemma mem_tangentSpace_iff {n : ℕ} (S : Set (HalfSpin n)) (s v : HalfSpin n) :
    v ∈ tangentSpace S s ↔
      ∀ p : MvPolynomial (EvenIndex n) ℂ,
        (∀ t ∈ S, MvPolynomial.eval t p = 0) → derivAt s v p = 0 := by
  let T : Submodule ℂ (HalfSpin n) :=
    { carrier := {w | ∀ p : MvPolynomial (EvenIndex n) ℂ,
        (∀ t ∈ S, MvPolynomial.eval t p = 0) → derivAt s w p = 0}
      zero_mem' := by intro p _; simp [derivAt]
      add_mem' := by
        intro w1 w2 hw1 hw2 p hp
        change ∑ i : EvenIndex n, MvPolynomial.eval s (MvPolynomial.pderiv i p) * (w1 i + w2 i) = 0
        simp_rw [mul_add, Finset.sum_add_distrib]
        change derivAt s w1 p + derivAt s w2 p = 0
        rw [hw1 p hp, hw2 p hp, add_zero]
      smul_mem' := by
        intro c w hw p hp
        have hlin : ∀ i : EvenIndex n,
            MvPolynomial.eval s (MvPolynomial.pderiv i p) * (c • w) i =
            c * (MvPolynomial.eval s (MvPolynomial.pderiv i p) * w i) := by
          intro i; simp [Pi.smul_apply]; ring
        change ∑ i : EvenIndex n, MvPolynomial.eval s (MvPolynomial.pderiv i p) * (c • w) i = 0
        simp_rw [hlin, ← Finset.mul_sum]
        change c * derivAt s w p = 0
        rw [hw p hp, mul_zero] }
  have hspan : tangentSpace S s = T := by
    unfold tangentSpace
    exact Submodule.span_eq T
  rw [hspan]
  rfl

lemma derivAt_C {n : ℕ} (s v : HalfSpin n) (c : ℂ) :
    derivAt s v (MvPolynomial.C c) = 0 := by
  simp [derivAt]

lemma derivAt_X {n : ℕ} (s v : HalfSpin n) (i : EvenIndex n) :
    derivAt s v (MvPolynomial.X i) = v i := by
  unfold derivAt
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne
    simp [MvPolynomial.pderiv_X_of_ne hne.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma derivAt_add {n : ℕ} (s v : HalfSpin n) (p q : MvPolynomial (EvenIndex n) ℂ) :
    derivAt s v (p + q) = derivAt s v p + derivAt s v q := by
  unfold derivAt
  simp_rw [map_add, add_mul, Finset.sum_add_distrib]

lemma derivAt_sub {n : ℕ} (s v : HalfSpin n) (p q : MvPolynomial (EvenIndex n) ℂ) :
    derivAt s v (p - q) = derivAt s v p - derivAt s v q := by
  unfold derivAt
  simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib]

lemma derivAt_neg {n : ℕ} (s v : HalfSpin n) (p : MvPolynomial (EvenIndex n) ℂ) :
    derivAt s v (-p) = -derivAt s v p := by
  unfold derivAt
  simp_rw [map_neg, neg_mul, Finset.sum_neg_distrib]

lemma derivAt_mul {n : ℕ} (s v : HalfSpin n) (p q : MvPolynomial (EvenIndex n) ℂ) :
    derivAt s v (p * q) =
      MvPolynomial.eval s p * derivAt s v q + MvPolynomial.eval s q * derivAt s v p := by
  unfold derivAt
  have hstep : ∀ i : EvenIndex n,
      MvPolynomial.eval s (MvPolynomial.pderiv i (p * q)) * v i =
      MvPolynomial.eval s p * (MvPolynomial.eval s (MvPolynomial.pderiv i q) * v i) +
      MvPolynomial.eval s q * (MvPolynomial.eval s (MvPolynomial.pderiv i p) * v i) := by
    intro i
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
    ring
  simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma derivAt_smul {n : ℕ} (s v : HalfSpin n) (c : ℂ) (p : MvPolynomial (EvenIndex n) ℂ) :
    derivAt s v (c • p) = c * derivAt s v p := by
  rw [MvPolynomial.smul_eq_C_mul, derivAt_mul, derivAt_C, MvPolynomial.eval_C, mul_zero, add_zero]

lemma derivAt_sum {n : ℕ} {ι : Type*} (s v : HalfSpin n) (t : Finset ι)
    (f : ι → MvPolynomial (EvenIndex n) ℂ) :
    derivAt s v (∑ a ∈ t, f a) = ∑ a ∈ t, derivAt s v (f a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [derivAt]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, derivAt_add, ih, Finset.sum_insert ha]

lemma derivAt_pow {n : ℕ} (s v : HalfSpin n) (p : MvPolynomial (EvenIndex n) ℂ) :
    ∀ k : ℕ, derivAt s v (p ^ k) = (k : ℂ) * (MvPolynomial.eval s p) ^ (k - 1) * derivAt s v p
  | 0 => by simp [derivAt]
  | 1 => by simp
  | k + 2 => by
    rw [pow_succ, derivAt_mul, derivAt_pow s v p (k + 1)]
    have hev : MvPolynomial.eval s (p ^ (k + 1)) = (MvPolynomial.eval s p) ^ (k + 1) := by
      simp
    rw [hev]
    push_cast
    ring

/-- Polynomial pullback along a linear map `L : HalfSpin n →ₗ[ℂ] HalfSpin n`. -/
noncomputable def polyPullback {n : ℕ} (L : HalfSpin n →ₗ[ℂ] HalfSpin n) :
    MvPolynomial (EvenIndex n) ℂ →ₐ[ℂ] MvPolynomial (EvenIndex n) ℂ :=
  MvPolynomial.aeval fun i =>
    ∑ j : EvenIndex n, MvPolynomial.C (L (Pi.single j 1) i) * MvPolynomial.X j

lemma eval_polyPullback {n : ℕ} (L : HalfSpin n →ₗ[ℂ] HalfSpin n)
    (s : HalfSpin n) (p : MvPolynomial (EvenIndex n) ℂ) :
    MvPolynomial.eval s (polyPullback L p) = MvPolynomial.eval (L s) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [polyPullback]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, polyPullback, MvPolynomial.aeval_X, MvPolynomial.eval_X,
      map_sum, MvPolynomial.eval_C]
    rw [← hp]
    congr 1
    have hs : s = ∑ j : EvenIndex n, s j • Pi.single j (1 : ℂ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hs]
    rw [map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => by ring

lemma derivAt_polyPullback_X {n : ℕ} (L : HalfSpin n →ₗ[ℂ] HalfSpin n)
    (s v : HalfSpin n) (i : EvenIndex n) :
    derivAt s v (polyPullback L (MvPolynomial.X i)) = L v i := by
  unfold polyPullback
  rw [MvPolynomial.aeval_X, derivAt_sum]
  have hv : v = ∑ j : EvenIndex n, v j • Pi.single j (1 : ℂ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derivAt_mul, derivAt_C, derivAt_X, MvPolynomial.eval_C, mul_zero, add_zero]
  ring

lemma derivAt_polyPullback {n : ℕ} (L : HalfSpin n →ₗ[ℂ] HalfSpin n)
    (s v : HalfSpin n) (p : MvPolynomial (EvenIndex n) ℂ) :
    derivAt s v (polyPullback L p) = derivAt (L s) (L v) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [polyPullback, derivAt_C]
  | add p q hp hq => simp [map_add, derivAt_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, derivAt_mul, derivAt_mul, eval_polyPullback, eval_polyPullback,
      hp, derivAt_polyPullback_X, derivAt_X]

/-- A parity-preserving linear automorphism of `Ext n` intertwining the Clifford action. -/
structure CliffordSym (n : ℕ) where
  act : Ext n ≃ₗ[ℂ] Ext n
  even_pres : ∀ x, isEvenExt x → isEvenExt (act x)
  even_pres_inv : ∀ x, isEvenExt x → isEvenExt (act.symm x)
  vecMap : SplitSpace n ≃ₗ[ℂ] SplitSpace n
  equivar : ∀ v x, act (cliffordAct v x) = cliffordAct (vecMap v) (act x)

def CliffordSym.id (n : ℕ) : CliffordSym n where
  act := LinearEquiv.refl ℂ (Ext n)
  even_pres _ hx := hx
  even_pres_inv _ hx := hx
  vecMap := LinearEquiv.refl ℂ (SplitSpace n)
  equivar _ _ := rfl

def CliffordSym.symm {n : ℕ} (G : CliffordSym n) : CliffordSym n where
  act := G.act.symm
  even_pres := G.even_pres_inv
  even_pres_inv := G.even_pres
  vecMap := G.vecMap.symm
  equivar v x := by
    apply G.act.injective
    rw [G.act.apply_symm_apply, G.equivar, G.vecMap.apply_symm_apply, G.act.apply_symm_apply]

def CliffordSym.trans {n : ℕ} (G1 G2 : CliffordSym n) : CliffordSym n where
  act := G1.act.trans G2.act
  even_pres x hx := G2.even_pres _ (G1.even_pres x hx)
  even_pres_inv x hx := G1.even_pres_inv _ (G2.even_pres_inv x hx)
  vecMap := G1.vecMap.trans G2.vecMap
  equivar v x := by
    simp only [LinearEquiv.trans_apply]
    rw [G1.equivar, G2.equivar]

noncomputable def CliffordSym.halfEquiv {n : ℕ} (G : CliffordSym n) : HalfSpin n ≃ₗ[ℂ] HalfSpin n where
  toFun s := evenOf (G.act (extOf s))
  invFun s := evenOf (G.act.symm (extOf s))
  map_add' s1 s2 := by
    funext I
    have hext : extOf (s1 + s2) = extOf s1 + extOf s2 := by
      funext J; unfold extOf coefficient
      by_cases h : Even J.card
      · simp [h]
      · simp [h]
    rw [hext, map_add]; rfl
  map_smul' c s := by
    funext I
    have hext : extOf (c • s) = c • extOf s := by
      funext J; unfold extOf coefficient
      by_cases h : Even J.card
      · simp [h]
      · simp [h]
    rw [hext, map_smul]; rfl
  left_inv s := by
    dsimp only
    rw [extOf_evenOf (G.even_pres _ (extOf_isEven s)), G.act.symm_apply_apply, evenOf_extOf]
  right_inv s := by
    dsimp only
    rw [extOf_evenOf (G.even_pres_inv _ (extOf_isEven s)), G.act.apply_symm_apply, evenOf_extOf]

lemma CliffordSym.extOf_halfEquiv {n : ℕ} (G : CliffordSym n) (s : HalfSpin n) :
    extOf (G.halfEquiv s) = G.act (extOf s) :=
  extOf_evenOf (G.even_pres _ (extOf_isEven s))

lemma CliffordSym.mem_annihilator_iff {n : ℕ} (G : CliffordSym n) (s : HalfSpin n)
    (v : SplitSpace n) :
    G.vecMap v ∈ annihilator (G.halfEquiv s) ↔ v ∈ annihilator s := by
  rw [mem_annihilator_iff_cliffordAct, mem_annihilator_iff_cliffordAct,
    G.extOf_halfEquiv, ← G.equivar]
  exact ⟨fun h => G.act.injective (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩

lemma CliffordSym.finrank_annihilator {n : ℕ} (G : CliffordSym n) (s : HalfSpin n) :
    Module.finrank ℂ (annihilator (G.halfEquiv s)) = Module.finrank ℂ (annihilator s) := by
  let e : annihilator s ≃ₗ[ℂ] annihilator (G.halfEquiv s) :=
    { toFun := fun x => ⟨G.vecMap x.1, (G.mem_annihilator_iff s x.1).mpr x.2⟩
      invFun := fun y => ⟨G.vecMap.symm y.1,
        (G.mem_annihilator_iff s (G.vecMap.symm y.1)).mp (by simpa using y.2)⟩
      map_add' := fun x y => Subtype.ext (map_add G.vecMap x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul G.vecMap c x.1)
      left_inv := fun x => Subtype.ext (G.vecMap.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (G.vecMap.apply_symm_apply y.1) }
  exact e.symm.finrank_eq

lemma CliffordSym.finrank_annihilator_inf {n : ℕ} (G : CliffordSym n) (a b : HalfSpin n) :
    Module.finrank ℂ ↥(annihilator (G.halfEquiv a) ⊓ annihilator (G.halfEquiv b)) =
      Module.finrank ℂ ↥(annihilator a ⊓ annihilator b) := by
  let e : ↥(annihilator a ⊓ annihilator b) ≃ₗ[ℂ]
      ↥(annihilator (G.halfEquiv a) ⊓ annihilator (G.halfEquiv b)) :=
    { toFun := fun x =>
        ⟨G.vecMap x.1, (G.mem_annihilator_iff a x.1).mpr x.2.1,
          (G.mem_annihilator_iff b x.1).mpr x.2.2⟩
      invFun := fun y =>
        ⟨G.vecMap.symm y.1,
          (G.mem_annihilator_iff a (G.vecMap.symm y.1)).mp (by simpa using y.2.1),
          (G.mem_annihilator_iff b (G.vecMap.symm y.1)).mp (by simpa using y.2.2)⟩
      map_add' := fun x y => Subtype.ext (map_add G.vecMap x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul G.vecMap c x.1)
      left_inv := fun x => Subtype.ext (G.vecMap.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (G.vecMap.apply_symm_apply y.1) }
  exact e.symm.finrank_eq

lemma CliffordSym.mem_pureCone_iff {n : ℕ} (G : CliffordSym n) (s : HalfSpin n) :
    G.halfEquiv s ∈ pureCone n ↔ s ∈ pureCone n := by
  change (G.halfEquiv s = 0 ∨ Module.finrank ℂ (annihilator (G.halfEquiv s)) = n) ↔
    (s = 0 ∨ Module.finrank ℂ (annihilator s) = n)
  rw [G.finrank_annihilator]
  constructor
  · rintro (h | h)
    · exact Or.inl (G.halfEquiv.injective (by rw [h, map_zero]))
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inl (map_zero _)
    · exact Or.inr h

lemma zariskiClosure_linearEquiv {n : ℕ} (e : HalfSpin n ≃ₗ[ℂ] HalfSpin n)
    {S : Set (HalfSpin n)} (hS : ∀ s, e s ∈ S ↔ s ∈ S) (s : HalfSpin n) :
    e s ∈ zariskiClosure S ↔ s ∈ zariskiClosure S := by
  constructor
  · intro hes p hp
    have hq : ∀ t ∈ S, MvPolynomial.eval t (polyPullback e.symm.toLinearMap p) = 0 := by
      intro t ht
      rw [eval_polyPullback]
      exact hp _ ((hS _).mp (by simpa using ht))
    have h1 := hes (polyPullback e.symm.toLinearMap p) hq
    rw [eval_polyPullback] at h1
    simpa using h1
  · intro hs p hp
    have hq : ∀ t ∈ S, MvPolynomial.eval t (polyPullback e.toLinearMap p) = 0 := by
      intro t ht
      rw [eval_polyPullback]
      exact hp _ ((hS _).mpr ht)
    have h1 := hs (polyPullback e.toLinearMap p) hq
    rw [eval_polyPullback] at h1
    exact h1

lemma CliffordSym.mem_secantCone_iff {n : ℕ} (G : CliffordSym n) (s : HalfSpin n) :
    G.halfEquiv s ∈ secantCone n ↔ s ∈ secantCone n := by
  apply zariskiClosure_linearEquiv G.halfEquiv
  intro t
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    refine ⟨G.halfEquiv.symm a, (G.mem_pureCone_iff _).mp (by simpa using ha),
      G.halfEquiv.symm b, (G.mem_pureCone_iff _).mp (by simpa using hb), ?_⟩
    apply G.halfEquiv.injective
    simp [h]
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨G.halfEquiv a, (G.mem_pureCone_iff a).mpr ha,
      G.halfEquiv b, (G.mem_pureCone_iff b).mpr hb, map_add _ _ _⟩

lemma CliffordSym.mem_distanceTwoCone_iff {n : ℕ} (G : CliffordSym n) (s : HalfSpin n) :
    G.halfEquiv s ∈ distanceTwoCone n ↔ s ∈ distanceTwoCone n := by
  apply zariskiClosure_linearEquiv G.halfEquiv
  intro t
  constructor
  · rintro ⟨a, ha, b, hb, ha0, hb0, hdim, h⟩
    refine ⟨G.halfEquiv.symm a, (G.mem_pureCone_iff _).mp (by simpa using ha),
      G.halfEquiv.symm b, (G.mem_pureCone_iff _).mp (by simpa using hb),
      fun h0 => ha0 (by simpa using congrArg G.halfEquiv h0),
      fun h0 => hb0 (by simpa using congrArg G.halfEquiv h0), ?_, ?_⟩
    · have h1 := G.finrank_annihilator_inf (G.halfEquiv.symm a) (G.halfEquiv.symm b)
      rw [G.halfEquiv.apply_symm_apply, G.halfEquiv.apply_symm_apply] at h1
      exact h1.symm.trans hdim
    · apply G.halfEquiv.injective; simp [h]
  · rintro ⟨a, ha, b, hb, ha0, hb0, hdim, rfl⟩
    refine ⟨G.halfEquiv a, (G.mem_pureCone_iff a).mpr ha,
      G.halfEquiv b, (G.mem_pureCone_iff b).mpr hb,
      fun h0 => ha0 (G.halfEquiv.injective (by simpa using h0)),
      fun h0 => hb0 (G.halfEquiv.injective (by simpa using h0)),
      (G.finrank_annihilator_inf a b).trans hdim, map_add _ _ _⟩

lemma CliffordSym.finrank_tangentSpace {n : ℕ} (G : CliffordSym n) (s : HalfSpin n) :
    Module.finrank ℂ (tangentSpace (secantCone n) (G.halfEquiv s)) =
      Module.finrank ℂ (tangentSpace (secantCone n) s) := by
  have hmem : ∀ v, G.halfEquiv v ∈ tangentSpace (secantCone n) (G.halfEquiv s) ↔
      v ∈ tangentSpace (secantCone n) s := by
    intro v
    rw [mem_tangentSpace_iff, mem_tangentSpace_iff]
    constructor
    · intro hv p hp
      have hq : ∀ t ∈ secantCone n,
          MvPolynomial.eval t (polyPullback G.halfEquiv.symm.toLinearMap p) = 0 := by
        intro t ht
        rw [eval_polyPullback]
        exact hp _ ((G.mem_secantCone_iff _).mp (by simpa using ht))
      have h1 := hv (polyPullback G.halfEquiv.symm.toLinearMap p) hq
      rw [derivAt_polyPullback] at h1
      simp at h1
      exact h1
    · intro hv p hp
      have hq : ∀ t ∈ secantCone n,
          MvPolynomial.eval t (polyPullback G.halfEquiv.toLinearMap p) = 0 := by
        intro t ht
        rw [eval_polyPullback]
        exact hp _ ((G.mem_secantCone_iff _).mpr ht)
      have h1 := hv (polyPullback G.halfEquiv.toLinearMap p) hq
      rw [derivAt_polyPullback] at h1
      exact h1
  let e : tangentSpace (secantCone n) s ≃ₗ[ℂ]
      tangentSpace (secantCone n) (G.halfEquiv s) :=
    { toFun := fun x => ⟨G.halfEquiv x.1, (hmem x.1).mpr x.2⟩
      invFun := fun y => ⟨G.halfEquiv.symm y.1, (hmem _).mp (by simpa using y.2)⟩
      map_add' := fun x y => Subtype.ext (map_add G.halfEquiv x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul G.halfEquiv c x.1)
      left_inv := fun x => Subtype.ext (G.halfEquiv.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (G.halfEquiv.apply_symm_apply y.1) }
  exact e.symm.finrank_eq

/-!
## Part 4: Concrete `CliffordSym` Generators (`symScale`, `symWedge`, `symContract`, `symTransv`, `symDiag`, `symFlipSet`)
-/

def wedge1LM {n : ℕ} (i : Fin n) : Ext n →ₗ[ℂ] Ext n where
  toFun := wedge1 i
  map_add' x y := by funext I; by_cases hi : i ∈ I <;> simp [wedge1, hi, mul_add]
  map_smul' c x := by funext I; by_cases hi : i ∈ I <;> simp [wedge1, hi] <;> ring

def contract1LM {n : ℕ} (i : Fin n) : Ext n →ₗ[ℂ] Ext n where
  toFun := contract1 i
  map_add' x y := by funext I; by_cases hi : i ∈ I <;> simp [contract1, hi, mul_add]
  map_smul' c x := by funext I; by_cases hi : i ∈ I <;> simp [contract1, hi] <;> ring

lemma wedge1_zero {n : ℕ} (i : Fin n) : wedge1 i 0 = 0 := (wedge1LM i).map_zero
lemma wedge1_add {n : ℕ} (i : Fin n) (x y : Ext n) : wedge1 i (x + y) = wedge1 i x + wedge1 i y := (wedge1LM i).map_add x y
lemma wedge1_sub {n : ℕ} (i : Fin n) (x y : Ext n) : wedge1 i (x - y) = wedge1 i x - wedge1 i y := (wedge1LM i).map_sub x y
lemma wedge1_neg {n : ℕ} (i : Fin n) (x : Ext n) : wedge1 i (-x) = -wedge1 i x := (wedge1LM i).map_neg x
lemma wedge1_smul {n : ℕ} (i : Fin n) (c : ℂ) (x : Ext n) : wedge1 i (c • x) = c • wedge1 i x := (wedge1LM i).map_smul c x

lemma contract1_zero {n : ℕ} (i : Fin n) : contract1 i 0 = 0 := (contract1LM i).map_zero
lemma contract1_add {n : ℕ} (i : Fin n) (x y : Ext n) : contract1 i (x + y) = contract1 i x + contract1 i y := (contract1LM i).map_add x y
lemma contract1_sub {n : ℕ} (i : Fin n) (x y : Ext n) : contract1 i (x - y) = contract1 i x - contract1 i y := (contract1LM i).map_sub x y
lemma contract1_neg {n : ℕ} (i : Fin n) (x : Ext n) : contract1 i (-x) = -contract1 i x := (contract1LM i).map_neg x
lemma contract1_smul {n : ℕ} (i : Fin n) (c : ℂ) (x : Ext n) : contract1 i (c • x) = c • contract1 i x := (contract1LM i).map_smul c x

lemma cliffordAct_eq_sum_LM {n : ℕ} (v : SplitSpace n) (x : Ext n) :
    cliffordAct v x = ∑ i : Fin n, (v.1 i • wedge1LM i x + v.2 i • contract1LM i x) := by
  funext I
  unfold cliffordAct
  simp [Finset.sum_apply, wedge1LM, contract1LM]

lemma wedge1_wedge1_isEven {n : ℕ} (a b : Fin n) {x : Ext n} (hx : isEvenExt x) :
    isEvenExt (wedge1 a (wedge1 b x)) := by
  intro I hI
  unfold wedge1
  by_cases ha : a ∈ I
  · by_cases hb : b ∈ I.erase a
    · have hnot : ¬ Even ((I.erase a).erase b).card := by
        have hc1 := Finset.card_erase_of_mem ha
        have hc2 := Finset.card_erase_of_mem hb
        have hpos1 : 0 < I.card := Finset.card_pos.mpr ⟨a, ha⟩
        have hpos2 : 0 < (I.erase a).card := Finset.card_pos.mpr ⟨b, hb⟩
        have hodd : Odd I.card := Nat.not_even_iff_odd.mp hI
        rcases hodd with ⟨k, hk⟩
        intro ⟨m, hm⟩; omega
      simp [ha, hb, hx _ hnot]
    · simp [ha, hb]
  · simp [ha]

lemma contract1_contract1_isEven {n : ℕ} (a b : Fin n) {x : Ext n} (hx : isEvenExt x) :
    isEvenExt (contract1 a (contract1 b x)) := by
  intro I hI
  unfold contract1
  by_cases ha : a ∉ I
  · by_cases hb : b ∉ insert a I
    · have hnot : ¬ Even (insert b (insert a I)).card := by
        rw [Finset.card_insert_of_notMem hb, Finset.card_insert_of_notMem ha]
        have hodd : Odd I.card := Nat.not_even_iff_odd.mp hI
        rcases hodd with ⟨k, hk⟩
        intro ⟨m, hm⟩; omega
      simp [ha, hb, hx _ hnot]
    · rw [if_pos ha, if_neg hb, mul_zero]
  · rw [if_neg ha]

lemma wedge1_contract1_isEven {n : ℕ} (a r : Fin n) {x : Ext n} (hx : isEvenExt x) :
    isEvenExt (wedge1 a (contract1 r x)) := by
  intro I hI
  unfold wedge1 contract1
  by_cases ha : a ∈ I
  · by_cases hr : r ∉ I.erase a
    · have hnot : ¬ Even (insert r (I.erase a)).card := by
        rw [Finset.card_insert_of_notMem hr, Finset.card_erase_of_mem ha]
        have hodd : Odd I.card := Nat.not_even_iff_odd.mp hI
        rcases hodd with ⟨k, hk⟩
        have hpos : 0 < I.card := Finset.card_pos.mpr ⟨a, ha⟩
        intro ⟨m, hm⟩; omega
      simp [ha, hr, hx _ hnot]
    · rw [if_pos ha, if_neg hr, mul_zero]
  · rw [if_neg ha]

noncomputable def symScale {n : ℕ} (c : ℂ) (hc : c ≠ 0) : CliffordSym n where
  act :=
    { toFun := fun x => c • x
      invFun := fun x => c⁻¹ • x
      map_add' := fun x y => smul_add c x y
      map_smul' := fun d x => by rw [smul_comm]; rfl
      left_inv := fun x => by simp [smul_smul, hc]
      right_inv := fun x => by simp [smul_smul, hc] }
  even_pres x hx I hI := by simp [hx I hI]
  even_pres_inv x hx I hI := by simp [hx I hI]
  vecMap := LinearEquiv.refl ℂ (SplitSpace n)
  equivar v x := by
    funext I
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.refl_apply,
      Pi.smul_apply, smul_eq_mul, cliffordAct, Finset.mul_sum, wedge1, contract1]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

/-! ### Pair wedge exponential `symWedge` -/

lemma wedge1_wedge1_sq_zero {n : ℕ} (a b : Fin n) (x : Ext n) :
    wedge1 a (wedge1 b (wedge1 a (wedge1 b x))) = 0 := by
  by_cases h : a = b
  · subst h; exact wedge1_wedge1_self a _
  · rw [wedge1_wedge1_anticomm (Ne.symm h), wedge1_neg, wedge1_wedge1_self, neg_zero]

lemma wedge1_wedge1_comm_wedge1 {n : ℕ} (a b k : Fin n) (x : Ext n) :
    wedge1 a (wedge1 b (wedge1 k x)) = wedge1 k (wedge1 a (wedge1 b x)) := by
  by_cases hbk : b = k
  · subst hbk
    rw [wedge1_wedge1_self, wedge1_zero]
    by_cases hab : a = b
    · subst hab; rw [wedge1_wedge1_self]
    · rw [wedge1_wedge1_anticomm hab, wedge1_neg, wedge1_wedge1_self, neg_zero]
  · rw [wedge1_wedge1_anticomm hbk, wedge1_neg]
    by_cases hak : a = k
    · subst hak; rw [wedge1_wedge1_self, neg_zero]
    · rw [wedge1_wedge1_anticomm hak, neg_neg]

lemma wedge1_wedge1_comm_contract1 {n : ℕ} {a b k : Fin n} (hab : a ≠ b) (x : Ext n) :
    wedge1 a (wedge1 b (contract1 k x)) =
      contract1 k (wedge1 a (wedge1 b x)) +
      (if k = a then -wedge1 b x else 0) +
      (if k = b then wedge1 a x else 0) := by
  by_cases hka : k = a
  · subst hka
    simp only [↓reduceIte, hab, add_zero]
    have h1 : wedge1 b (contract1 k x) = -contract1 k (wedge1 b x) :=
      eq_neg_of_add_eq_zero_left (wedge1_contract1_anticomm hab.symm x)
    rw [h1, wedge1_neg]
    have h2 : wedge1 k (contract1 k (wedge1 b x)) =
        wedge1 b x - contract1 k (wedge1 k (wedge1 b x)) :=
      eq_sub_of_add_eq (wedge1_contract1_self k (wedge1 b x))
    rw [h2]; abel
  · by_cases hkb : k = b
    · subst hkb
      simp only [hka, ↓reduceIte, add_zero]
      have h1 : wedge1 k (contract1 k x) = x - contract1 k (wedge1 k x) :=
        eq_sub_of_add_eq (wedge1_contract1_self k x)
      rw [h1, wedge1_sub]
      have h2 : wedge1 a (contract1 k (wedge1 k x)) = -contract1 k (wedge1 a (wedge1 k x)) :=
        eq_neg_of_add_eq_zero_left (wedge1_contract1_anticomm hab _)
      rw [h2]; abel
    · simp only [hka, hkb, ↓reduceIte, add_zero]
      have h1 : wedge1 b (contract1 k x) = -contract1 k (wedge1 b x) :=
        eq_neg_of_add_eq_zero_left (wedge1_contract1_anticomm (Ne.symm hkb) x)
      rw [h1, wedge1_neg]
      have h2 : wedge1 a (contract1 k (wedge1 b x)) = -contract1 k (wedge1 a (wedge1 b x)) :=
        eq_neg_of_add_eq_zero_left (wedge1_contract1_anticomm (Ne.symm hka) _)
      rw [h2, neg_neg]

def symWedge {n : ℕ} (a b : Fin n) (hab : a ≠ b) (c : ℂ) : CliffordSym n where
  act :=
    { toFun := fun x => x + c • wedge1 a (wedge1 b x)
      invFun := fun x => x - c • wedge1 a (wedge1 b x)
      map_add' := fun x y => by
        rw [wedge1_add, wedge1_add, smul_add]; abel
      map_smul' := fun d x => by
        change d • x + c • wedge1 a (wedge1 b (d • x)) = d • (x + c • wedge1 a (wedge1 b x))
        rw [wedge1_smul, wedge1_smul, smul_add, smul_comm]
      left_inv := fun x => by
        dsimp only
        rw [wedge1_add, wedge1_add, wedge1_smul, wedge1_smul, wedge1_wedge1_sq_zero, smul_zero,
          add_zero]
        abel
      right_inv := fun x => by
        dsimp only
        rw [wedge1_sub, wedge1_sub, wedge1_smul, wedge1_smul, wedge1_wedge1_sq_zero, smul_zero,
          sub_zero]
        abel }
  even_pres x hx I hI := by
    change x I + c * wedge1 a (wedge1 b x) I = 0
    rw [hx I hI, wedge1_wedge1_isEven a b hx I hI]; ring
  even_pres_inv x hx I hI := by
    change x I - c * wedge1 a (wedge1 b x) I = 0
    rw [hx I hI, wedge1_wedge1_isEven a b hx I hI]; ring
  vecMap :=
    { toFun := fun v =>
        (fun i => v.1 i + (if i = b then -c * v.2 a else 0) + (if i = a then c * v.2 b else 0),
         v.2)
      invFun := fun v =>
        (fun i => v.1 i - (if i = b then -c * v.2 a else 0) - (if i = a then c * v.2 b else 0),
         v.2)
      map_add' := fun u v => by
        ext i
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> ring
        · rfl
      map_smul' := fun d v => by
        ext i
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring
        · rfl
      left_inv := fun v => by ext i <;> dsimp only <;> ring
      right_inv := fun v => by ext i <;> dsimp only <;> ring }
  equivar v x := by
    let F : Ext n →ₗ[ℂ] Ext n := LinearMap.id + c • ((wedge1LM a).comp (wedge1LM b))
    change F (cliffordAct v x) = cliffordAct _ (F x)
    rw [cliffordAct_eq_sum_LM, cliffordAct_eq_sum_LM, map_sum]
    have hF_w : ∀ k, F (wedge1LM k x) = wedge1LM k (F x) := by
      intro k
      simp only [F, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, map_add, map_smul]
      change wedge1 k x + c • wedge1 a (wedge1 b (wedge1 k x)) =
        wedge1 k x + c • wedge1 k (wedge1 a (wedge1 b x))
      rw [wedge1_wedge1_comm_wedge1]
    have hF_c : ∀ k, F (contract1LM k x) =
        contract1LM k (F x) +
        (if k = a then (-c) • wedge1LM b (F x) else 0) +
        (if k = b then c • wedge1LM a (F x) else 0) := by
      intro k
      have hwb : wedge1LM b (F x) = wedge1 b x := by
        change wedge1 b (x + c • wedge1 a (wedge1 b x)) = wedge1 b x
        rw [wedge1_add, wedge1_smul, ← wedge1_wedge1_comm_wedge1, wedge1_wedge1_self,
          wedge1_zero, smul_zero, add_zero]
      have hwa : wedge1LM a (F x) = wedge1 a x := by
        change wedge1 a (x + c • wedge1 a (wedge1 b x)) = wedge1 a x
        rw [wedge1_add, wedge1_smul, wedge1_wedge1_self, smul_zero, add_zero]
      rw [hwb, hwa]
      change contract1 k x + c • wedge1 a (wedge1 b (contract1 k x)) =
        contract1 k (x + c • wedge1 a (wedge1 b x)) +
        (if k = a then (-c) • wedge1 b x else 0) +
        (if k = b then c • wedge1 a x else 0)
      rw [contract1_add, contract1_smul, wedge1_wedge1_comm_contract1 hab]
      split_ifs <;> simp [smul_add, neg_smul] <;> abel
    simp only [map_add, map_smul, hF_w, hF_c]
    simp only [Finset.sum_add_distrib, smul_add]
    have hsum1 : ∑ i : Fin n, v.2 i • (if i = a then (-c) • wedge1LM b (F x) else 0) =
        (-c * v.2 a) • wedge1LM b (F x) := by
      rw [Finset.sum_eq_single a]
      · simp [smul_smul, mul_comm]
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hsum2 : ∑ i : Fin n, v.2 i • (if i = b then c • wedge1LM a (F x) else 0) =
        (c * v.2 b) • wedge1LM a (F x) := by
      rw [Finset.sum_eq_single b]
      · simp [smul_smul, mul_comm]
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ b) h
    have hsum3 : ∑ i : Fin n, (if i = b then -c * v.2 a else 0) • wedge1LM i (F x) =
        (-c * v.2 a) • wedge1LM b (F x) := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ b) h
    have hsum4 : ∑ i : Fin n, (if i = a then c * v.2 b else 0) • wedge1LM i (F x) =
        (c * v.2 b) • wedge1LM a (F x) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, add_smul,
      Finset.sum_add_distrib, hsum1, hsum2, hsum3, hsum4]
    abel

/-! ### Pair contraction exponential `symContract` -/

lemma contract1_contract1_sq_zero {n : ℕ} (a b : Fin n) (x : Ext n) :
    contract1 a (contract1 b (contract1 a (contract1 b x))) = 0 := by
  by_cases h : a = b
  · subst h; exact contract1_contract1_self a _
  · rw [contract1_contract1_anticomm (Ne.symm h), contract1_neg, contract1_contract1_self, neg_zero]

lemma contract1_contract1_comm_contract1 {n : ℕ} (a b k : Fin n) (x : Ext n) :
    contract1 a (contract1 b (contract1 k x)) = contract1 k (contract1 a (contract1 b x)) := by
  by_cases hbk : b = k
  · subst hbk
    rw [contract1_contract1_self, contract1_zero]
    by_cases hab : a = b
    · subst hab; rw [contract1_contract1_self]
    · rw [contract1_contract1_anticomm hab, contract1_neg, contract1_contract1_self, neg_zero]
  · rw [contract1_contract1_anticomm hbk, contract1_neg]
    by_cases hak : a = k
    · subst hak; rw [contract1_contract1_self, neg_zero]
    · rw [contract1_contract1_anticomm hak, neg_neg]

lemma contract1_contract1_comm_wedge1 {n : ℕ} {a b k : Fin n} (hab : a ≠ b) (x : Ext n) :
    contract1 a (contract1 b (wedge1 k x)) =
      wedge1 k (contract1 a (contract1 b x)) +
      (if k = a then -contract1 b x else 0) +
      (if k = b then contract1 a x else 0) := by
  by_cases hka : k = a
  · subst hka
    simp only [↓reduceIte, hab, add_zero]
    have h1 : contract1 b (wedge1 k x) = -wedge1 k (contract1 b x) :=
      eq_neg_of_add_eq_zero_right (wedge1_contract1_anticomm hab x)
    rw [h1, contract1_neg]
    have h2 : contract1 k (wedge1 k (contract1 b x)) =
        contract1 b x - wedge1 k (contract1 k (contract1 b x)) :=
      eq_sub_of_add_eq' (wedge1_contract1_self k (contract1 b x))
    rw [h2]; abel
  · by_cases hkb : k = b
    · subst hkb
      simp only [hka, ↓reduceIte, add_zero]
      have h1 : contract1 k (wedge1 k x) = x - wedge1 k (contract1 k x) :=
        eq_sub_of_add_eq' (wedge1_contract1_self k x)
      rw [h1, contract1_sub]
      have h2 : contract1 a (wedge1 k (contract1 k x)) = -wedge1 k (contract1 a (contract1 k x)) :=
        eq_neg_of_add_eq_zero_right (wedge1_contract1_anticomm hab.symm _)
      rw [h2]; abel
    · simp only [hka, hkb, ↓reduceIte, add_zero]
      have h1 : contract1 b (wedge1 k x) = -wedge1 k (contract1 b x) :=
        eq_neg_of_add_eq_zero_right (wedge1_contract1_anticomm hkb x)
      rw [h1, contract1_neg]
      have h2 : contract1 a (wedge1 k (contract1 b x)) = -wedge1 k (contract1 a (contract1 b x)) :=
        eq_neg_of_add_eq_zero_right (wedge1_contract1_anticomm hka _)
      rw [h2, neg_neg]

def symContract {n : ℕ} (a b : Fin n) (hab : a ≠ b) (c : ℂ) : CliffordSym n where
  act :=
    { toFun := fun x => x + c • contract1 a (contract1 b x)
      invFun := fun x => x - c • contract1 a (contract1 b x)
      map_add' := fun x y => by
        rw [contract1_add, contract1_add, smul_add]; abel
      map_smul' := fun d x => by
        change d • x + c • contract1 a (contract1 b (d • x)) =
          d • (x + c • contract1 a (contract1 b x))
        rw [contract1_smul, contract1_smul, smul_add, smul_comm]
      left_inv := fun x => by
        dsimp only
        rw [contract1_add, contract1_add, contract1_smul, contract1_smul,
          contract1_contract1_sq_zero, smul_zero, add_zero]
        abel
      right_inv := fun x => by
        dsimp only
        rw [contract1_sub, contract1_sub, contract1_smul, contract1_smul,
          contract1_contract1_sq_zero, smul_zero, sub_zero]
        abel }
  even_pres x hx I hI := by
    change x I + c * contract1 a (contract1 b x) I = 0
    rw [hx I hI, contract1_contract1_isEven a b hx I hI]; ring
  even_pres_inv x hx I hI := by
    change x I - c * contract1 a (contract1 b x) I = 0
    rw [hx I hI, contract1_contract1_isEven a b hx I hI]; ring
  vecMap :=
    { toFun := fun v =>
        (v.1,
         fun i => v.2 i + (if i = b then -c * v.1 a else 0) + (if i = a then c * v.1 b else 0))
      invFun := fun v =>
        (v.1,
         fun i => v.2 i - (if i = b then -c * v.1 a else 0) - (if i = a then c * v.1 b else 0))
      map_add' := fun u v => by
        ext i
        · rfl
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun d v => by
        ext i
        · rfl
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring
      left_inv := fun v => by ext i <;> dsimp only <;> ring
      right_inv := fun v => by ext i <;> dsimp only <;> ring }
  equivar v x := by
    let F : Ext n →ₗ[ℂ] Ext n := LinearMap.id + c • ((contract1LM a).comp (contract1LM b))
    change F (cliffordAct v x) = cliffordAct _ (F x)
    rw [cliffordAct_eq_sum_LM, cliffordAct_eq_sum_LM, map_sum]
    have hF_c : ∀ k, F (contract1LM k x) = contract1LM k (F x) := by
      intro k
      simp only [F, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, map_add, map_smul]
      change contract1 k x + c • contract1 a (contract1 b (contract1 k x)) =
        contract1 k x + c • contract1 k (contract1 a (contract1 b x))
      rw [contract1_contract1_comm_contract1]
    have hF_w : ∀ k, F (wedge1LM k x) =
        wedge1LM k (F x) +
        (if k = a then (-c) • contract1LM b (F x) else 0) +
        (if k = b then c • contract1LM a (F x) else 0) := by
      intro k
      have hcb : contract1LM b (F x) = contract1 b x := by
        change contract1 b (x + c • contract1 a (contract1 b x)) = contract1 b x
        rw [contract1_add, contract1_smul, ← contract1_contract1_comm_contract1,
          contract1_contract1_self, contract1_zero, smul_zero, add_zero]
      have hca : contract1LM a (F x) = contract1 a x := by
        change contract1 a (x + c • contract1 a (contract1 b x)) = contract1 a x
        rw [contract1_add, contract1_smul, contract1_contract1_self, smul_zero, add_zero]
      rw [hcb, hca]
      change wedge1 k x + c • contract1 a (contract1 b (wedge1 k x)) =
        wedge1 k (x + c • contract1 a (contract1 b x)) +
        (if k = a then (-c) • contract1 b x else 0) +
        (if k = b then c • contract1 a x else 0)
      rw [wedge1_add, wedge1_smul, contract1_contract1_comm_wedge1 hab]
      split_ifs <;> simp [smul_add, neg_smul] <;> abel
    simp only [map_add, map_smul, hF_w, hF_c]
    simp only [Finset.sum_add_distrib, smul_add]
    have hsum1 : ∑ i : Fin n, v.1 i • (if i = a then (-c) • contract1LM b (F x) else 0) =
        (-c * v.1 a) • contract1LM b (F x) := by
      rw [Finset.sum_eq_single a]
      · simp [smul_smul, mul_comm]
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hsum2 : ∑ i : Fin n, v.1 i • (if i = b then c • contract1LM a (F x) else 0) =
        (c * v.1 b) • contract1LM a (F x) := by
      rw [Finset.sum_eq_single b]
      · simp [smul_smul, mul_comm]
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ b) h
    have hsum3 : ∑ i : Fin n, (if i = b then -c * v.1 a else 0) • contract1LM i (F x) =
        (-c * v.1 a) • contract1LM b (F x) := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ b) h
    have hsum4 : ∑ i : Fin n, (if i = a then c * v.1 b else 0) • contract1LM i (F x) =
        (c * v.1 b) • contract1LM a (F x) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, add_smul,
      Finset.sum_add_distrib, hsum1, hsum2, hsum3, hsum4]
    abel

/-! ### Elementary `GL(n)` transvection `symTransv` (`e_r ↦ e_r + c e_a`) and diagonal `symDiag` -/

lemma wedge1_contract1_sq_zero {n : ℕ} {a r : Fin n} (har : a ≠ r) (x : Ext n) :
    wedge1 a (contract1 r (wedge1 a (contract1 r x))) = 0 := by
  have h1 : contract1 r (wedge1 a (contract1 r x)) = -wedge1 a (contract1 r (contract1 r x)) :=
    eq_neg_of_add_eq_zero_right (wedge1_contract1_anticomm har _)
  rw [h1, contract1_contract1_self, wedge1_zero, neg_zero, wedge1_zero]

lemma wedge1_contract1_comm_wedge1 {n : ℕ} {a r k : Fin n} (har : a ≠ r) (x : Ext n) :
    wedge1 a (contract1 r (wedge1 k x)) =
      wedge1 k (wedge1 a (contract1 r x)) + (if k = r then wedge1 a x else 0) := by
  by_cases hkr : k = r
  · subst hkr
    simp only [↓reduceIte]
    have h1 : contract1 k (wedge1 k x) = x - wedge1 k (contract1 k x) :=
      eq_sub_of_add_eq' (wedge1_contract1_self k x)
    rw [h1, wedge1_sub, wedge1_wedge1_anticomm har]
    abel
  · simp only [hkr, ↓reduceIte, add_zero]
    have h1 : contract1 r (wedge1 k x) = -wedge1 k (contract1 r x) :=
      eq_neg_of_add_eq_zero_right (wedge1_contract1_anticomm hkr x)
    rw [h1, wedge1_neg]
    by_cases hak : a = k
    · subst hak; rw [wedge1_wedge1_self, neg_zero]
    · rw [wedge1_wedge1_anticomm hak, neg_neg]

lemma wedge1_contract1_comm_contract1 {n : ℕ} {a r k : Fin n} (har : a ≠ r) (x : Ext n) :
    wedge1 a (contract1 r (contract1 k x)) =
      contract1 k (wedge1 a (contract1 r x)) + (if k = a then -contract1 r x else 0) := by
  by_cases hka : k = a
  · subst hka
    simp only [↓reduceIte]
    rw [contract1_contract1_anticomm har.symm, wedge1_neg]
    have h1 : wedge1 k (contract1 k (contract1 r x)) =
        contract1 r x - contract1 k (wedge1 k (contract1 r x)) :=
      eq_sub_of_add_eq (wedge1_contract1_self k (contract1 r x))
    rw [h1]; abel
  · simp only [hka, ↓reduceIte, add_zero]
    by_cases hrk : r = k
    · subst hrk
      rw [contract1_contract1_self, wedge1_zero]
      have h1 : contract1 r (wedge1 a (contract1 r x)) =
          -wedge1 a (contract1 r (contract1 r x)) :=
        eq_neg_of_add_eq_zero_right (wedge1_contract1_anticomm har _)
      rw [h1, contract1_contract1_self, wedge1_zero, neg_zero]
    · rw [contract1_contract1_anticomm hrk, wedge1_neg]
      have h1 : wedge1 a (contract1 k (contract1 r x)) =
          -contract1 k (wedge1 a (contract1 r x)) :=
        eq_neg_of_add_eq_zero_left (wedge1_contract1_anticomm (Ne.symm hka) _)
      rw [h1, neg_neg]

def symTransv {n : ℕ} (r a : Fin n) (hra : r ≠ a) (c : ℂ) : CliffordSym n where
  act :=
    { toFun := fun x => x + c • wedge1 a (contract1 r x)
      invFun := fun x => x - c • wedge1 a (contract1 r x)
      map_add' := fun x y => by
        rw [contract1_add, wedge1_add, smul_add]; abel
      map_smul' := fun d x => by
        change d • x + c • wedge1 a (contract1 r (d • x)) =
          d • (x + c • wedge1 a (contract1 r x))
        rw [contract1_smul, wedge1_smul, smul_add, smul_comm]
      left_inv := fun x => by
        dsimp only
        rw [contract1_add, wedge1_add, contract1_smul, wedge1_smul,
          wedge1_contract1_sq_zero hra.symm, smul_zero, add_zero]
        abel
      right_inv := fun x => by
        dsimp only
        rw [contract1_sub, wedge1_sub, contract1_smul, wedge1_smul,
          wedge1_contract1_sq_zero hra.symm, smul_zero, sub_zero]
        abel }
  even_pres x hx I hI := by
    change x I + c * wedge1 a (contract1 r x) I = 0
    rw [hx I hI, wedge1_contract1_isEven a r hx I hI]; ring
  even_pres_inv x hx I hI := by
    change x I - c * wedge1 a (contract1 r x) I = 0
    rw [hx I hI, wedge1_contract1_isEven a r hx I hI]; ring
  vecMap :=
    { toFun := fun v =>
        (fun i => v.1 i + (if i = a then c * v.1 r else 0),
         fun i => v.2 i + (if i = r then -c * v.2 a else 0))
      invFun := fun v =>
        (fun i => v.1 i - (if i = a then c * v.1 r else 0),
         fun i => v.2 i - (if i = r then -c * v.2 a else 0))
      map_add' := fun u v => by
        ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> ring
      map_smul' := fun d v => by
        ext i <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply] <;> split_ifs <;> ring
      left_inv := fun v => by
        ext i <;> dsimp only
        · simp [hra]
        · simp [hra.symm]
      right_inv := fun v => by
        ext i <;> dsimp only
        · simp [hra]
        · simp [hra.symm] }
  equivar v x := by
    let F : Ext n →ₗ[ℂ] Ext n := LinearMap.id + c • ((wedge1LM a).comp (contract1LM r))
    change F (cliffordAct v x) = cliffordAct _ (F x)
    rw [cliffordAct_eq_sum_LM, cliffordAct_eq_sum_LM, map_sum]
    have hwa : wedge1LM a (F x) = wedge1 a x := by
      change wedge1 a (x + c • wedge1 a (contract1 r x)) = wedge1 a x
      rw [wedge1_add, wedge1_smul, wedge1_wedge1_self, smul_zero, add_zero]
    have hcr : contract1LM r (F x) = contract1 r x := by
      change contract1 r (x + c • wedge1 a (contract1 r x)) = contract1 r x
      rw [contract1_add, contract1_smul]
      have h1 : contract1 r (wedge1 a (contract1 r x)) = -wedge1 a (contract1 r (contract1 r x)) :=
        eq_neg_of_add_eq_zero_right (wedge1_contract1_anticomm hra.symm _)
      rw [h1, contract1_contract1_self, wedge1_zero, neg_zero, smul_zero, add_zero]
    have hF_w : ∀ k, F (wedge1LM k x) =
        wedge1LM k (F x) + (if k = r then c • wedge1LM a (F x) else 0) := by
      intro k
      rw [hwa]
      change wedge1 k x + c • wedge1 a (contract1 r (wedge1 k x)) =
        wedge1 k (x + c • wedge1 a (contract1 r x)) +
        (if k = r then c • wedge1 a x else 0)
      rw [wedge1_add, wedge1_smul, wedge1_contract1_comm_wedge1 hra.symm]
      split_ifs <;> simp [smul_add] <;> abel
    have hF_c : ∀ k, F (contract1LM k x) =
        contract1LM k (F x) + (if k = a then (-c) • contract1LM r (F x) else 0) := by
      intro k
      rw [hcr]
      change contract1 k x + c • wedge1 a (contract1 r (contract1 k x)) =
        contract1 k (x + c • wedge1 a (contract1 r x)) +
        (if k = a then (-c) • contract1 r x else 0)
      rw [contract1_add, contract1_smul, wedge1_contract1_comm_contract1 hra.symm]
      split_ifs <;> simp [smul_add, neg_smul] <;> abel
    simp only [map_add, map_smul, hF_w, hF_c]
    simp only [Finset.sum_add_distrib, smul_add]
    have hsum1 : ∑ i : Fin n, v.1 i • (if i = r then c • wedge1LM a (F x) else 0) =
        (c * v.1 r) • wedge1LM a (F x) := by
      rw [Finset.sum_eq_single r]
      · simp [smul_smul, mul_comm]
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ r) h
    have hsum2 : ∑ i : Fin n, v.2 i • (if i = a then (-c) • contract1LM r (F x) else 0) =
        (-c * v.2 a) • contract1LM r (F x) := by
      rw [Finset.sum_eq_single a]
      · simp [smul_smul, mul_comm]
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hsum3 : ∑ i : Fin n, (if i = a then c * v.1 r else 0) • wedge1LM i (F x) =
        (c * v.1 r) • wedge1LM a (F x) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hsum4 : ∑ i : Fin n, (if i = r then -c * v.2 a else 0) • contract1LM i (F x) =
        (-c * v.2 a) • contract1LM r (F x) := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ r) h
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, add_smul,
      Finset.sum_add_distrib, hsum1, hsum2, hsum3, hsum4]

noncomputable def symDiag {n : ℕ} (r : Fin n) (c : ℂ) (hc : c ≠ 0) : CliffordSym n where
  act :=
    { toFun := fun x I => if r ∈ I then c * x I else x I
      invFun := fun x I => if r ∈ I then c⁻¹ * x I else x I
      map_add' := fun x y => by funext I; by_cases hr : r ∈ I <;> simp [hr, mul_add]
      map_smul' := fun d x => by funext I; by_cases hr : r ∈ I <;> simp [hr] <;> ring
      left_inv := fun x => by funext I; dsimp only; by_cases hr : r ∈ I <;> simp [hr, hc]
      right_inv := fun x => by funext I; dsimp only; by_cases hr : r ∈ I <;> simp [hr, hc] }
  even_pres x hx I hI := by
    change (if r ∈ I then c * x I else x I) = 0
    rw [hx I hI]; split_ifs <;> ring
  even_pres_inv x hx I hI := by
    change (if r ∈ I then c⁻¹ * x I else x I) = 0
    rw [hx I hI]; split_ifs <;> ring
  vecMap :=
    { toFun := fun v => (fun i => if i = r then c * v.1 i else v.1 i,
                         fun i => if i = r then c⁻¹ * v.2 i else v.2 i)
      invFun := fun v => (fun i => if i = r then c⁻¹ * v.1 i else v.1 i,
                          fun i => if i = r then c * v.2 i else v.2 i)
      map_add' := fun u v => by
        ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> ring
      map_smul' := fun d v => by
        ext i <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply] <;> split_ifs <;> ring
      left_inv := fun v => by ext i <;> dsimp only <;> split_ifs <;> simp [hc]
      right_inv := fun v => by ext i <;> dsimp only <;> split_ifs <;> simp [hc] }
  equivar v x := by
    funext I
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, cliffordAct, wedge1, contract1]
    split_ifs with hr
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hir : i = r
      · subst hir
        simp only [hr, ↓reduceIte, Finset.notMem_erase, not_true_eq_false]
        ring
      · by_cases hi : i ∈ I
        · have hr' : r ∈ I.erase i := Finset.mem_erase.mpr ⟨Ne.symm hir, hr⟩
          simp [hi, hir, hr']; ring
        · have hr' : r ∈ insert i I := Finset.mem_insert_of_mem hr
          simp [hi, hir, hr']; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hir : i = r
      · subst hir
        have hr' : i ∈ insert i I := Finset.mem_insert_self i I
        simp only [hr, hr', ↓reduceIte, not_false_eq_true]
        field_simp [hc]; ring
      · by_cases hi : i ∈ I
        · have hr' : r ∉ I.erase i := fun h => hr (Finset.mem_of_mem_erase h)
          simp [hi, hir, hr']
        · have hr' : r ∉ insert i I := by simp [Ne.symm hir, hr]
          simp [hi, hir, hr']

/-! ### Single-element Clifford flip `flip1LM` and even-set flip `symFlipSet` -/

def flip1LM {n : ℕ} (i : Fin n) : Ext n →ₗ[ℂ] Ext n :=
  wedge1LM i + contract1LM i

lemma flip1LM_apply {n : ℕ} (i : Fin n) (x : Ext n) (I : Finset (Fin n)) :
    flip1LM i x I = bitSign ℂ i I * x (symmDiff {i} I) := by
  change wedge1 i x I + contract1 i x I = bitSign ℂ i I * x (symmDiff {i} I)
  unfold wedge1 contract1
  by_cases hi : i ∈ I
  · have hsd : symmDiff ({i} : Finset (Fin n)) I = I.erase i := by
      ext j; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨hj, hne⟩)
        · exact absurd hi h
        · exact ⟨hne, hj⟩
      · rintro ⟨hne, hj⟩; exact Or.inr ⟨hj, hne⟩
    simp [hi, hsd]
  · have hsd : symmDiff ({i} : Finset (Fin n)) I = insert i I := by
      ext j; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨hj, _⟩)
        · exact Or.inl rfl
        · exact Or.inr hj
      · rintro (rfl | hj)
        · exact Or.inl ⟨rfl, hi⟩
        · exact Or.inr ⟨hj, fun h => hi (h ▸ hj)⟩
    simp [hi, hsd]

lemma flip1LM_involutive {n : ℕ} (i : Fin n) (x : Ext n) :
    flip1LM i (flip1LM i x) = x := by
  change wedge1 i (wedge1 i x + contract1 i x) + contract1 i (wedge1 i x + contract1 i x) = x
  rw [wedge1_add, contract1_add, wedge1_wedge1_self, contract1_contract1_self, zero_add, add_zero,
    wedge1_contract1_self]

lemma flip1LM_wedge1_self {n : ℕ} (i : Fin n) (x : Ext n) :
    flip1LM i (wedge1 i x) = contract1 i (flip1LM i x) := by
  unfold flip1LM
  simp only [LinearMap.add_apply, wedge1LM, contract1LM, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : contract1 i (wedge1 i x + contract1 i x) =
      contract1 i (wedge1 i x) + contract1 i (contract1 i x) := (contract1LM i).map_add _ _
  rw [h1, wedge1_wedge1_self, contract1_contract1_self, zero_add, add_zero]

lemma flip1LM_contract1_self {n : ℕ} (i : Fin n) (x : Ext n) :
    flip1LM i (contract1 i x) = wedge1 i (flip1LM i x) := by
  unfold flip1LM
  simp only [LinearMap.add_apply, wedge1LM, contract1LM, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : wedge1 i (wedge1 i x + contract1 i x) =
      wedge1 i (wedge1 i x) + wedge1 i (contract1 i x) := (wedge1LM i).map_add _ _
  rw [h1, wedge1_wedge1_self, contract1_contract1_self, zero_add, add_zero]

lemma flip1LM_wedge1_ne {n : ℕ} {i j : Fin n} (hne : i ≠ j) (x : Ext n) :
    flip1LM i (wedge1 j x) = -wedge1 j (flip1LM i x) := by
  unfold flip1LM
  simp only [LinearMap.add_apply, wedge1LM, contract1LM, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : wedge1 j (wedge1 i x + contract1 i x) =
      wedge1 j (wedge1 i x) + wedge1 j (contract1 i x) := (wedge1LM j).map_add _ _
  rw [h1, wedge1_wedge1_anticomm hne, neg_add]
  have h3 : contract1 i (wedge1 j x) = -wedge1 j (contract1 i x) :=
    eq_neg_of_add_eq_zero_right (wedge1_contract1_anticomm hne.symm x)
  rw [h3]

lemma flip1LM_contract1_ne {n : ℕ} {i j : Fin n} (hne : i ≠ j) (x : Ext n) :
    flip1LM i (contract1 j x) = -contract1 j (flip1LM i x) := by
  unfold flip1LM
  simp only [LinearMap.add_apply, wedge1LM, contract1LM, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : contract1 j (wedge1 i x + contract1 i x) =
      contract1 j (wedge1 i x) + contract1 j (contract1 i x) := (contract1LM j).map_add _ _
  rw [h1, contract1_contract1_anticomm hne, neg_add]
  have h3 : wedge1 i (contract1 j x) = -contract1 j (wedge1 i x) :=
    eq_neg_of_add_eq_zero_left (wedge1_contract1_anticomm hne x)
  rw [h3]

def flipVec1 {n : ℕ} (i : Fin n) : SplitSpace n ≃ₗ[ℂ] SplitSpace n where
  toFun v := (fun j => if j = i then v.2 i else -v.1 j,
              fun j => if j = i then v.1 i else -v.2 j)
  invFun v := (fun j => if j = i then v.2 i else -v.1 j,
               fun j => if j = i then v.1 i else -v.2 j)
  map_add' u v := by
    ext j <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> ring
  map_smul' d v := by
    ext j <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply] <;> split_ifs <;> ring
  left_inv v := by ext j <;> dsimp only <;> by_cases h : j = i <;> simp [h]
  right_inv v := by ext j <;> dsimp only <;> by_cases h : j = i <;> simp [h]

lemma flip1LM_cliffordAct {n : ℕ} (i : Fin n) (v : SplitSpace n) (x : Ext n) :
    flip1LM i (cliffordAct v x) = cliffordAct (flipVec1 i v) (flip1LM i x) := by
  rw [cliffordAct_eq_sum_LM, cliffordAct_eq_sum_LM, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_add, map_smul, flipVec1, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte]
    change v.1 j • flip1LM j (wedge1 j x) + v.2 j • flip1LM j (contract1 j x) =
      v.2 j • wedge1 j (flip1LM j x) + v.1 j • contract1 j (flip1LM j x)
    rw [flip1LM_wedge1_self, flip1LM_contract1_self, add_comm]
  · simp only [hji, ↓reduceIte]
    change v.1 j • flip1LM i (wedge1 j x) + v.2 j • flip1LM i (contract1 j x) =
      (-v.1 j) • wedge1 j (flip1LM i x) + (-v.2 j) • contract1 j (flip1LM i x)
    rw [flip1LM_wedge1_ne (Ne.symm hji), flip1LM_contract1_ne (Ne.symm hji), smul_neg, smul_neg,
      neg_smul, neg_smul]

lemma flip1LM_pair_isEven {n : ℕ} (a b : Fin n) {x : Ext n} (hx : isEvenExt x) :
    isEvenExt (flip1LM a (flip1LM b x)) := by
  intro I hI
  rw [flip1LM_apply, flip1LM_apply]
  have hcard1 : Odd (symmDiff ({a} : Finset (Fin n)) I).card ↔ Even I.card := by
    by_cases ha : a ∈ I
    · have hsd : symmDiff ({a} : Finset (Fin n)) I = I.erase a := by
        ext j; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · rintro (⟨rfl, h⟩ | ⟨hj, hne⟩); exact absurd ha h; exact ⟨hne, hj⟩
        · rintro ⟨hne, hj⟩; exact Or.inr ⟨hj, hne⟩
      rw [hsd, Finset.card_erase_of_mem ha]
      have hpos : 0 < I.card := Finset.card_pos.mpr ⟨a, ha⟩
      constructor <;> intro h <;> rcases h with ⟨k, hk⟩
      · exact ⟨k + 1, by omega⟩
      · exact ⟨k - 1, by omega⟩
    · have hsd : symmDiff ({a} : Finset (Fin n)) I = insert a I := by
        ext j; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨hj, _⟩); exact Or.inl rfl; exact Or.inr hj
        · rintro (rfl | hj); exact Or.inl ⟨rfl, ha⟩; exact Or.inr ⟨hj, fun h => ha (h ▸ hj)⟩
      rw [hsd, Finset.card_insert_of_notMem ha]
      constructor <;> intro h <;> rcases h with ⟨k, hk⟩
      · exact ⟨k, by omega⟩
      · exact ⟨k, by omega⟩
  have hcard2 : Odd (symmDiff ({b} : Finset (Fin n)) (symmDiff {a} I)).card ↔
      Even (symmDiff ({a} : Finset (Fin n)) I).card := by
    let J := symmDiff ({a} : Finset (Fin n)) I
    change Odd (symmDiff ({b} : Finset (Fin n)) J).card ↔ Even J.card
    by_cases hb : b ∈ J
    · have hsd : symmDiff ({b} : Finset (Fin n)) J = J.erase b := by
        ext j; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · rintro (⟨rfl, h⟩ | ⟨hj, hne⟩); exact absurd hb h; exact ⟨hne, hj⟩
        · rintro ⟨hne, hj⟩; exact Or.inr ⟨hj, hne⟩
      rw [hsd, Finset.card_erase_of_mem hb]
      have hpos : 0 < J.card := Finset.card_pos.mpr ⟨b, hb⟩
      constructor <;> intro h <;> rcases h with ⟨k, hk⟩
      · exact ⟨k + 1, by omega⟩
      · exact ⟨k - 1, by omega⟩
    · have hsd : symmDiff ({b} : Finset (Fin n)) J = insert b J := by
        ext j; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨hj, _⟩); exact Or.inl rfl; exact Or.inr hj
        · rintro (rfl | hj); exact Or.inl ⟨rfl, hb⟩; exact Or.inr ⟨hj, fun h => hb (h ▸ hj)⟩
      rw [hsd, Finset.card_insert_of_notMem hb]
      constructor <;> intro h <;> rcases h with ⟨k, hk⟩
      · exact ⟨k, by omega⟩
      · exact ⟨k, by omega⟩
  have hnot1 : ¬ Odd (symmDiff ({a} : Finset (Fin n)) I).card := fun h => hI (hcard1.mp h)
  have hev1 : Even (symmDiff ({a} : Finset (Fin n)) I).card := Nat.not_odd_iff_even.mp hnot1
  have hodd2 : Odd (symmDiff ({b} : Finset (Fin n)) (symmDiff {a} I)).card := hcard2.mpr hev1
  have hnot2 : ¬ Even (symmDiff ({b} : Finset (Fin n)) (symmDiff {a} I)).card :=
    Nat.not_even_iff_odd.mpr hodd2
  rw [hx _ hnot2, mul_zero, mul_zero]

def symFlipPair {n : ℕ} (a b : Fin n) : CliffordSym n where
  act :=
    { toFun := fun x => flip1LM a (flip1LM b x)
      invFun := fun x => flip1LM b (flip1LM a x)
      map_add' := fun x y => by simp
      map_smul' := fun d x => by simp
      left_inv := fun x => by dsimp only; rw [flip1LM_involutive, flip1LM_involutive]
      right_inv := fun x => by dsimp only; rw [flip1LM_involutive, flip1LM_involutive] }
  even_pres x hx := flip1LM_pair_isEven a b hx
  even_pres_inv x hx := flip1LM_pair_isEven b a hx
  vecMap := (flipVec1 b).trans (flipVec1 a)
  equivar v x := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.trans_apply]
    rw [flip1LM_cliffordAct, flip1LM_cliffordAct]

/-- Ordered flip symmetry for any list of even length. -/
def symFlipList {n : ℕ} : (L : List (Fin n)) → Even L.length → CliffordSym n
  | [], _ => CliffordSym.id n
  | [_], h => absurd h (by simp)
  | a :: b :: rest, h =>
    have hrest : Even rest.length := by
      rcases h with ⟨k, hk⟩
      simp only [List.length_cons] at hk
      exact ⟨k - 1, by omega⟩
    (symFlipList rest hrest).trans (symFlipPair a b)

/-- Sign of `symFlipList` acting on a basis element `J`. -/
def flipListSign {n : ℕ} : List (Fin n) → Finset (Fin n) → ℂ
  | [], _ => 1
  | a :: rest, J => bitSign ℂ a J * flipListSign rest (symmDiff {a} J)

def listSymmDiff {n : ℕ} : List (Fin n) → Finset (Fin n) → Finset (Fin n)
  | [], J => J
  | a :: rest, J => listSymmDiff rest (symmDiff {a} J)

lemma flipListSign_sq {n : ℕ} (L : List (Fin n)) (J : Finset (Fin n)) :
    flipListSign L J * flipListSign L J = 1 := by
  induction L generalizing J with
  | nil => simp [flipListSign]
  | cons a rest ih =>
    simp only [flipListSign]
    have hb : bitSign ℂ a J * bitSign ℂ a J = 1 := by
      unfold bitSign; rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
    calc (bitSign ℂ a J * flipListSign rest (symmDiff {a} J)) *
          (bitSign ℂ a J * flipListSign rest (symmDiff {a} J))
        = (bitSign ℂ a J * bitSign ℂ a J) *
          (flipListSign rest (symmDiff {a} J) * flipListSign rest (symmDiff {a} J)) := by ring
      _ = 1 := by rw [hb, ih, mul_one]

lemma flipListSign_ne_zero {n : ℕ} (L : List (Fin n)) (J : Finset (Fin n)) :
    flipListSign L J ≠ 0 := by
  intro h
  have h1 := flipListSign_sq L J
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

lemma symFlipList_act_apply {n : ℕ} :
    ∀ (L : List (Fin n)) (h : Even L.length) (x : Ext n) (J : Finset (Fin n)),
      (symFlipList L h).act x J = flipListSign L J * x (listSymmDiff L J)
  | [], _, x, J => by simp [symFlipList, CliffordSym.id, flipListSign, listSymmDiff]
  | [_], h, _, _ => absurd h (by simp)
  | a :: b :: rest, h, x, J => by
    have hrest : Even rest.length := by
      rcases h with ⟨k, hk⟩; simp only [List.length_cons] at hk; exact ⟨k - 1, by omega⟩
    simp only [symFlipList, CliffordSym.trans, LinearEquiv.trans_apply, symFlipPair,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [flip1LM_apply, flip1LM_apply, symFlipList_act_apply rest hrest]
    simp only [flipListSign, listSymmDiff]
    ring

lemma listSymmDiff_eq_symmDiff_of_nodup {n : ℕ} :
    ∀ (L : List (Fin n)) (_hnd : L.Nodup) (J : Finset (Fin n)),
      listSymmDiff L J = symmDiff L.toFinset J
  | [], _, J => by simp [listSymmDiff, symmDiff]
  | a :: rest, hnd, J => by
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    rw [listSymmDiff, listSymmDiff_eq_symmDiff_of_nodup rest hnd_r, List.toFinset_cons]
    have hinsert : insert a rest.toFinset = symmDiff rest.toFinset {a} := by
      have ha : a ∉ rest.toFinset := by
        simp [(List.nodup_cons.mp hnd).1]
      ext x; simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
      constructor
      · rintro (rfl | hx)
        · exact Or.inr ⟨rfl, ha⟩
        · exact Or.inl ⟨hx, fun h => ha (h ▸ hx)⟩
      · rintro (⟨hx, _⟩ | ⟨rfl, _⟩)
        · exact Or.inr hx
        · exact Or.inl rfl
    rw [hinsert, symmDiff_assoc]

/-- Given any `K : Finset (Fin n)` with `Even K.card`, the signed coordinate flip symmetry `S_K`. -/
noncomputable def symFlipSet {n : ℕ} (K : Finset (Fin n)) (hK : Even K.card) : CliffordSym n :=
  symFlipList K.toList (by simpa [Finset.length_toList] using hK)

noncomputable def flipSetSign {n : ℕ} (K : Finset (Fin n)) (J : Finset (Fin n)) : ℂ :=
  flipListSign K.toList J

lemma flipSetSign_ne_zero {n : ℕ} (K J : Finset (Fin n)) : flipSetSign K J ≠ 0 :=
  flipListSign_ne_zero K.toList J

lemma symFlipSet_act_apply {n : ℕ} (K : Finset (Fin n)) (hK : Even K.card)
    (x : Ext n) (J : Finset (Fin n)) :
    (symFlipSet K hK).act x J = flipSetSign K J * x (symmDiff K J) := by
  unfold symFlipSet flipSetSign
  rw [symFlipList_act_apply, listSymmDiff_eq_symmDiff_of_nodup K.toList (Finset.nodup_toList K)]
  simp

/-!
## Part 5: Degree Projections, `expEven`, `symExp`, Pure Spinor Normal Form, and Contraction Density
-/

def evenEmpty (n : ℕ) : EvenIndex n := ⟨∅, Even.zero⟩

def degPart {n : ℕ} {R : Type*} [CommRing R] (k : ℕ) (x : EvenExt n R) : EvenExt n R :=
  ⟨fun I => if I.val.card = 2 * k then x.coeff I else 0⟩

def isDeg {n : ℕ} {R : Type*} [CommRing R] (k : ℕ) (x : EvenExt n R) : Prop :=
  ∀ I : EvenIndex n, I.val.card ≠ 2 * k → x.coeff I = 0

lemma degPart_isDeg {n : ℕ} {R : Type*} [CommRing R] (k : ℕ) (x : EvenExt n R) :
    isDeg k (degPart k x) := by
  intro I hI; simp [degPart, hI]

lemma isDeg_mul {n : ℕ} {R : Type*} [CommRing R] {j k : ℕ} {x y : EvenExt n R}
    (hx : isDeg j x) (hy : isDeg k y) : isDeg (j + k) (x * y) := by
  intro M hM
  rw [evenMul_coeff_eq]
  apply Finset.sum_eq_zero
  intro I hI
  have hIM : I ⊆ M.val := Finset.mem_powerset.mp hI
  by_cases hIev : Even I.card
  · by_cases hIcard : I.card = 2 * j
    · have hdiff_ev : Even (M.val \ I).card := even_sdiff hIM M.property hIev
      have hdiff_ne : (M.val \ I).card ≠ 2 * k := by
        have hc := Finset.card_sdiff_add_card_eq_card hIM
        omega
      rw [evenCoeff_of_even y ⟨M.val \ I, hdiff_ev⟩, hy ⟨M.val \ I, hdiff_ev⟩ hdiff_ne, mul_zero]
    · rw [evenCoeff_of_even x ⟨I, hIev⟩, hx ⟨I, hIev⟩ hIcard, mul_zero, zero_mul]
  · rw [evenCoeff_of_not_even x hIev, mul_zero, zero_mul]

lemma isDeg_pow {n : ℕ} {R : Type*} [CommRing R] {k : ℕ} {x : EvenExt n R}
    (hx : isDeg k x) : ∀ m : ℕ, isDeg (m * k) (x ^ m)
  | 0 => by
    intro I hI
    change (if I.val = ∅ then (1 : R) else 0) = 0
    have hne : I.val ≠ ∅ := fun h => hI (by simp [h])
    simp [hne]
  | m + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact isDeg_mul (isDeg_pow hx m) hx

lemma isDeg_eq_zero_of_gt {n : ℕ} {R : Type*} [CommRing R] {k : ℕ} {x : EvenExt n R}
    (hx : isDeg k x) (hk : n < 2 * k) : x = 0 := by
  apply EvenExt.ext
  intro I
  have hle : I.val.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ I.val
  exact hx I (by omega)

lemma isDeg_deg2_pow_zero {n : ℕ} {R : Type*} [CommRing R] {A : EvenExt n R}
    (hA : isDeg 1 A) {m : ℕ} (hm : n / 2 < m) : A ^ m = 0 := by
  apply isDeg_eq_zero_of_gt (k := m)
  · simpa using isDeg_pow hA m
  · omega

/-- Degree-2 basis element `e_a ∧ e_b` (`a < b`) in `EvenExt n R`. -/
def ePair {n : ℕ} {R : Type*} [CommRing R] (a b : Fin n) (_hab : a < b) : EvenExt n R :=
  ⟨fun I => if I.val = {a, b} then 1 else 0⟩

lemma ePair_isDeg {n : ℕ} {R : Type*} [CommRing R] {a b : Fin n} (hab : a < b) :
    isDeg 1 (ePair (R := R) a b hab) := by
  intro I hI
  unfold ePair; dsimp only
  have hne : I.val ≠ {a, b} := by
    intro h
    apply hI
    rw [h, Finset.card_pair (ne_of_lt hab)]
  simp [hne]

lemma ePair_sq_zero {n : ℕ} {R : Type*} [CommRing R] {a b : Fin n} (hab : a < b) :
    ePair (R := R) a b hab * ePair (R := R) a b hab = 0 := by
  apply EvenExt.ext
  intro M
  rw [evenMul_coeff_eq]
  apply Finset.sum_eq_zero
  intro I hI
  by_cases h1 : I = {a, b}
  · subst h1
    have h2 : M.val \ {a, b} ≠ {a, b} := by
      intro heq
      have ha : a ∈ M.val \ {a, b} := by rw [heq]; exact Finset.mem_insert_self a {b}
      exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_insert_self a {b})
    have h0 : evenCoeff (ePair (R := R) a b hab) (M.val \ {a, b}) = 0 := by
      unfold evenCoeff ePair; split_ifs <;> simp [h2]
    rw [h0, mul_zero]
  · have h0 : evenCoeff (ePair (R := R) a b hab) I = 0 := by
      unfold evenCoeff ePair; split_ifs <;> simp [h1]
    rw [h0, mul_zero, zero_mul]

lemma ePair_mul_eq_wedge1 {n : ℕ} {a b : Fin n} (hab : a < b) (s : HalfSpin n) :
    ((ePair (R := ℂ) a b hab) * ⟨s⟩).coeff = evenOf (wedge1 a (wedge1 b (extOf s))) := by
  funext M
  rw [evenMul_coeff_eq]
  change ∑ I ∈ M.val.powerset, wSign ℂ I (M.val \ I) * evenCoeff (ePair a b hab) I *
      evenCoeff (⟨s⟩ : EvenExt n ℂ) (M.val \ I) = wedge1 a (wedge1 b (extOf s)) M.val
  by_cases habM : ({a, b} : Finset (Fin n)) ⊆ M.val
  · have haM : a ∈ M.val := habM (Finset.mem_insert_self a {b})
    have hbM : b ∈ M.val := habM (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hbMa : b ∈ M.val.erase a := Finset.mem_erase.mpr ⟨(ne_of_lt hab).symm, hbM⟩
    rw [Finset.sum_eq_single ({a, b} : Finset (Fin n))]
    · have hev_ab : Even ({a, b} : Finset (Fin n)).card := by
        rw [Finset.card_pair (ne_of_lt hab)]; exact ⟨1, rfl⟩
      have he1 : evenCoeff (ePair (R := ℂ) a b hab) {a, b} = 1 := by
        simp [evenCoeff, ePair, hev_ab]
      have hdiff : (M.val.erase a).erase b = M.val \ {a, b} := by
        ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton]; tauto
      have hev_diff : Even (M.val \ {a, b}).card := even_sdiff habM M.property hev_ab
      have hinv : invCount ({a, b} : Finset (Fin n)) (M.val \ {a, b}) =
          (M.val.filter fun j => j < a).card + ((M.val.erase a).filter fun j => j < b).card := by
        have hdisj : Disjoint ({a} : Finset (Fin n)) ({b} : Finset (Fin n)) :=
          Finset.disjoint_singleton.mpr (ne_of_lt hab)
        have hunion : ({a, b} : Finset (Fin n)) = {a} ∪ {b} := by ext x; simp
        have hinv1 : invCount ({a, b} : Finset (Fin n)) (M.val \ {a, b}) =
            invCount ({a} : Finset (Fin n)) (M.val \ {a, b}) +
            invCount ({b} : Finset (Fin n)) (M.val \ {a, b}) := by
          conv_lhs => rw [hunion]
          exact invCount_union_left _ _ _ hdisj
        rw [hinv1]
        have hca : invCount ({a} : Finset (Fin n)) (M.val \ {a, b}) =
            (M.val.filter fun j => j < a).card := by
          unfold invCount
          refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
              Finset.mem_sdiff] at hp ⊢
            exact ⟨hp.1.2.1, hp.1.1 ▸ hp.2⟩
          · intro p1 hp1 p2 hp2 heq
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp1 hp2
            exact Prod.ext (hp1.1.1.trans hp2.1.1.symm) heq
          · intro j hj
            simp only [Finset.mem_filter] at hj
            refine ⟨(a, j), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
              Finset.mem_sdiff, Finset.mem_insert]
            refine ⟨⟨trivial, hj.1, ?_⟩, hj.2⟩
            rintro (h1 | h2)
            · exact lt_irrefl _ (h1 ▸ hj.2)
            · exact not_lt_of_gt hab (h2 ▸ hj.2)
        have hcb : invCount ({b} : Finset (Fin n)) (M.val \ {a, b}) =
            ((M.val.erase a).filter fun j => j < b).card := by
          unfold invCount
          refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
              Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hp ⊢
            refine ⟨⟨fun h => hp.1.2.2 (Or.inl h), hp.1.2.1⟩, hp.1.1 ▸ hp.2⟩
          · intro p1 hp1 p2 hp2 heq
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp1 hp2
            exact Prod.ext (hp1.1.1.trans hp2.1.1.symm) heq
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_erase] at hj
            refine ⟨(b, j), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
              Finset.mem_sdiff, Finset.mem_insert]
            refine ⟨⟨trivial, hj.1.2, ?_⟩, hj.2⟩
            rintro (h1 | h2)
            · exact hj.1.1 h1
            · exact lt_irrefl _ (h2 ▸ hj.2)
        rw [hca, hcb]
      rw [he1, mul_one, evenCoeff_of_even ⟨s⟩ ⟨M.val \ {a, b}, hev_diff⟩]
      unfold wedge1 extOf coefficient
      rw [if_pos haM, if_pos hbMa, hdiff, dif_pos hev_diff]
      unfold wSign bitSign
      rw [hinv, pow_add]
      ring
    · intro I _ hne
      have h0 : evenCoeff (ePair (R := ℂ) a b hab) I = 0 := by
        unfold evenCoeff ePair; split_ifs <;> simp [hne]
      rw [h0, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_powerset.mpr habM) h
  · have hlhs : ∑ I ∈ M.val.powerset, wSign ℂ I (M.val \ I) * evenCoeff (ePair a b hab) I *
        evenCoeff (⟨s⟩ : EvenExt n ℂ) (M.val \ I) = 0 := by
      apply Finset.sum_eq_zero
      intro I hI
      have hne : I ≠ {a, b} := fun heq => habM (heq ▸ Finset.mem_powerset.mp hI)
      have h0 : evenCoeff (ePair (R := ℂ) a b hab) I = 0 := by
        unfold evenCoeff ePair; split_ifs <;> simp [hne]
      rw [h0, mul_zero, zero_mul]
    rw [hlhs]
    symm
    unfold wedge1
    by_cases haM : a ∈ M.val
    · have hbMa : b ∉ M.val.erase a := by
        intro hb
        apply habM
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact haM
        · exact Finset.mem_of_mem_erase hb
      simp [haM, hbMa]
    · simp [haM]

lemma symWedge_halfEquiv_eq_mul {n : ℕ} {a b : Fin n} (hab : a < b) (c : ℂ) (s : HalfSpin n) :
    (symWedge a b (ne_of_lt hab) c).halfEquiv s =
      ((1 + c • ePair (R := ℂ) a b hab) * ⟨s⟩).coeff := by
  rw [add_mul, one_mul]
  funext M
  have hlhs : (symWedge a b (ne_of_lt hab) c).halfEquiv s M =
      s M + c * wedge1 a (wedge1 b (extOf s)) M.val := by
    simp only [symWedge, CliffordSym.halfEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, evenOf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, extOf, coefficient,
      M.property, dite_true]
  rw [hlhs]
  change s M + c * wedge1 a (wedge1 b (extOf s)) M.val =
    s M + (c • ePair (R := ℂ) a b hab * ⟨s⟩).coeff M
  have hsmul : (c • ePair (R := ℂ) a b hab * ⟨s⟩).coeff M =
      c * (ePair (R := ℂ) a b hab * ⟨s⟩).coeff M := by
    rw [smul_mul_assoc]; rfl
  rw [hsmul, ePair_mul_eq_wedge1 hab s]
  rfl

/-- Exponential of a degree-2 element in `EvenExt n R` (valid for any `ℂ`-algebra `R`). -/
noncomputable def expEven {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (A : EvenExt n R) : EvenExt n R :=
  ∑ k ∈ Finset.range (n / 2 + 1), (algebraMap ℂ R (k.factorial : ℂ)⁻¹) • (A ^ k)

lemma expEven_zero {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] :
    expEven (n := n) (R := R) 0 = 1 := by
  unfold expEven
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; rw [zero_pow hk, smul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

lemma expEven_add {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    {A B : EvenExt n R} (hA : isDeg 1 A) (hB : isDeg 1 B) :
    expEven (A + B) = expEven A * expEven B := by
  unfold expEven
  rw [Finset.sum_mul_sum]
  let N := n / 2
  have hzero : ∀ i j : ℕ, N < i + j → A ^ i * B ^ j = 0 := by
    intro i j hij
    have hdeg : isDeg (i + j) (A ^ i * B ^ j) := by
      have hi : isDeg i (A ^ i) := by simpa using isDeg_pow hA i
      have hj : isDeg j (B ^ j) := by simpa using isDeg_pow hB j
      exact isDeg_mul hi hj
    exact isDeg_eq_zero_of_gt hdeg (by omega)
  have hterm : ∀ k ∈ Finset.range (N + 1),
      (algebraMap ℂ R (k.factorial : ℂ)⁻¹) • ((A + B) ^ k) =
      ∑ i ∈ Finset.range (k + 1),
        (algebraMap ℂ R (i.factorial : ℂ)⁻¹ • A ^ i) *
        (algebraMap ℂ R ((k - i).factorial : ℂ)⁻¹ • B ^ (k - i)) := by
    intro k _
    rw [add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcoeff : ((k.factorial : ℂ)⁻¹ * (k.choose i : ℂ)) =
        (i.factorial : ℂ)⁻¹ * ((k - i).factorial : ℂ)⁻¹ := by
      have hch := Nat.choose_mul_factorial_mul_factorial hik
      have hchC : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
          (k.factorial : ℂ) := by exact_mod_cast hch
      have hf1 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hf2 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hf3 : ((k - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
      field_simp [hf1, hf2, hf3]
      rw [← hchC]
    have hmul : (algebraMap ℂ R (i.factorial : ℂ)⁻¹ • A ^ i) *
        (algebraMap ℂ R ((k - i).factorial : ℂ)⁻¹ • B ^ (k - i)) =
        (algebraMap ℂ R ((i.factorial : ℂ)⁻¹ * ((k - i).factorial : ℂ)⁻¹)) •
          (A ^ i * B ^ (k - i)) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, map_mul]
    rw [hmul, ← hcoeff, map_mul, ← smul_smul]
    have hnat : (k.choose i : EvenExt n R) = algebraMap ℂ R (k.choose i : ℂ) • (1 : EvenExt n R) := by
      rw [Algebra.smul_def, mul_one, map_natCast, map_natCast]
    rw [hnat, mul_smul_comm, mul_one]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_sigma', ← Finset.sum_product']
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1) ×ˢ Finset.range (N + 1))
    (fun p => p.1 + p.2 ≤ N)]
  have htail : ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      (fun p => ¬ p.1 + p.2 ≤ N),
      (algebraMap ℂ R (p.1.factorial : ℂ)⁻¹ • A ^ p.1) *
      (algebraMap ℂ R (p.2.factorial : ℂ)⁻¹ • B ^ p.2) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hgt : N < p.1 + p.2 := by
      have := (Finset.mem_filter.mp hp).2; omega
    rw [smul_mul_assoc, mul_smul_comm, hzero p.1 p.2 hgt, smul_zero, smul_zero]
  rw [htail, add_zero]
  refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_sigma] at hp ⊢
    exact ⟨by omega, by omega⟩
  · intro p1 hp1 p2 hp2 heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    exact Prod.ext heq.2 (by omega)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨(q.2, q.1 - q.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · have hle : q.2 ≤ q.1 := Nat.lt_succ_iff.mp hq.2
      exact Sigma.ext (Nat.add_sub_of_le hle) (heq_of_eq rfl)
  · intro p _
    simp only [Nat.add_sub_cancel_left]

lemma expEven_mul_neg {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    {A : EvenExt n R} (hA : isDeg 1 A) :
    expEven A * expEven (-A) = 1 := by
  have hneg : isDeg 1 (-A) := fun I hI => by
    change -A.coeff I = 0; rw [hA I hI, neg_zero]
  rw [← expEven_add hA hneg, add_neg_cancel, expEven_zero]

lemma expEven_smul_ePair {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    {a b : Fin n} (hab : a < b) (c : R) :
    expEven (c • ePair (R := R) a b hab) = 1 + c • ePair (R := R) a b hab := by
  by_cases hn : 2 ≤ n
  · unfold expEven
    have h0 : 0 ∈ Finset.range (n / 2 + 1) := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ Finset.range (n / 2 + 1) := Finset.mem_range.mpr (by omega)
    have hsq : (c • ePair (R := R) a b hab) ^ 2 = 0 := by
      rw [pow_two, smul_mul_assoc, mul_smul_comm, ePair_sq_zero, smul_zero, smul_zero]
    have hge2 : ∀ k ≥ 2, (c • ePair (R := R) a b hab) ^ k = 0 := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [pow_add, hsq, mul_zero]
    have hsplit : Finset.range (n / 2 + 1) = insert 0 (insert 1 ((Finset.range (n / 2 + 1)).filter (· ≥ 2))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hrest : ∑ k ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2),
        algebraMap ℂ R (k.factorial : ℂ)⁻¹ • (c • ePair (R := R) a b hab) ^ k = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      rw [hge2 k (Finset.mem_filter.mp hk).2, smul_zero]
    rw [hrest, add_zero]
    simp
  · exfalso
    have := a.isLt
    have := b.isLt
    have : a.val < b.val := hab
    omega

/-- Any degree-2 element `A : EvenExt n ℂ` induces a `CliffordSym n` acting by `expEven A * ·`. -/
lemma exists_symExp {n : ℕ} (A : EvenExt n ℂ) (hA : isDeg 1 A) :
    ∃ G : CliffordSym n, ∀ s : HalfSpin n, G.halfEquiv s = (expEven A * ⟨s⟩).coeff := by
  let pairs : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 < p.2
  have hA_sum : A = ∑ p ∈ pairs,
      if h : p.1 < p.2 then (A.coeff ⟨{p.1, p.2}, by rw [Finset.card_pair (ne_of_lt h)]; exact ⟨1, rfl⟩⟩) •
        ePair (R := ℂ) p.1 p.2 h else 0 := by
    apply EvenExt.ext
    intro I
    have hsum_coeff : (∑ p ∈ pairs,
        if h : p.1 < p.2 then (A.coeff ⟨{p.1, p.2}, by rw [Finset.card_pair (ne_of_lt h)]; exact ⟨1, rfl⟩⟩) •
          ePair (R := ℂ) p.1 p.2 h else 0).coeff I =
        ∑ p ∈ pairs,
          (if h : p.1 < p.2 then (A.coeff ⟨{p.1, p.2}, by rw [Finset.card_pair (ne_of_lt h)]; exact ⟨1, rfl⟩⟩) •
            ePair (R := ℂ) p.1 p.2 h else 0).coeff I := by
      classical
      induction pairs using Finset.induction_on with
      | empty => rfl
      | insert q s hq ih =>
        rw [Finset.sum_insert hq, Finset.sum_insert hq]
        change _ + _ = _
        rw [ih]
    rw [hsum_coeff]
    by_cases hcard : I.val.card = 2
    · obtain ⟨x, y, hxy, hIeq⟩ := Finset.card_eq_two.mp hcard
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · rw [Finset.sum_eq_single (x, y)]
        · simp only [hlt, ↓reduceDIte, ePair, HSMul.hSMul, SMul.smul]
          have hI1 : I = ⟨{x, y}, by rw [Finset.card_pair (ne_of_lt hlt)]; exact ⟨1, rfl⟩⟩ :=
            Subtype.ext hIeq
          simp [hI1]
        · intro p hp hne
          have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          simp only [hplt, ↓reduceDIte, ePair, HSMul.hSMul, SMul.smul]
          have hne_set : I.val ≠ {p.1, p.2} := by
            intro heq
            rw [hIeq] at heq
            have hx_mem : x ∈ ({p.1, p.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self x {y}
            have hy_mem : y ∈ ({p.1, p.2} : Finset (Fin n)) :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
            rcases hx_mem with rfl | rfl <;> rcases hy_mem with h1 | h2
            · exact hxy h1.symm
            · exact hne (Prod.ext rfl h2.symm)
            · exact not_lt_of_gt hlt (h1 ▸ hplt)
            · exact hxy h2.symm
          simp [hne_set]
        · intro h
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩) h
      · have hIeq' : I.val = {y, x} := by rw [hIeq, Finset.pair_comm]
        rw [Finset.sum_eq_single (y, x)]
        · simp only [hgt, ↓reduceDIte, ePair, HSMul.hSMul, SMul.smul]
          have hI1 : I = ⟨{y, x}, by rw [Finset.card_pair (ne_of_lt hgt)]; exact ⟨1, rfl⟩⟩ :=
            Subtype.ext hIeq'
          simp [hI1]
        · intro p hp hne
          have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          simp only [hplt, ↓reduceDIte, ePair, HSMul.hSMul, SMul.smul]
          have hne_set : I.val ≠ {p.1, p.2} := by
            intro heq
            rw [hIeq'] at heq
            have hy_mem : y ∈ ({p.1, p.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self y {x}
            have hx_mem : x ∈ ({p.1, p.2} : Finset (Fin n)) :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem hx_mem
            rcases hy_mem with rfl | rfl <;> rcases hx_mem with h1 | h2
            · exact hxy h1
            · exact hne (Prod.ext rfl h2.symm)
            · exact not_lt_of_gt hgt (h1 ▸ hplt)
            · exact hxy h2
          simp [hne_set]
        · intro h
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hgt⟩) h
    · rw [hA I (by omega)]
      symm
      apply Finset.sum_eq_zero
      intro p hp
      have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      simp only [hplt, ↓reduceDIte, ePair, HSMul.hSMul, SMul.smul]
      have hne_set : I.val ≠ {p.1, p.2} := fun heq => hcard (by rw [heq, Finset.card_pair (ne_of_lt hplt)])
      simp [hne_set]
  -- Build symmetry by induction on any subset `S ⊆ pairs`
  suffices hsub : ∀ S : Finset (Fin n × Fin n), (∀ p ∈ S, p.1 < p.2) →
      ∃ G : CliffordSym n, ∀ s : HalfSpin n, G.halfEquiv s =
        (expEven (∑ p ∈ S,
          if h : p.1 < p.2 then (A.coeff ⟨{p.1, p.2}, by rw [Finset.card_pair (ne_of_lt h)]; exact ⟨1, rfl⟩⟩) •
            ePair (R := ℂ) p.1 p.2 h else 0) * ⟨s⟩).coeff by
    obtain ⟨G, hG⟩ := hsub pairs (fun p hp => (Finset.mem_filter.mp hp).2)
    exact ⟨G, fun s => by rw [hG s, ← hA_sum]⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨CliffordSym.id n, fun s => ?_⟩
    simp [Finset.sum_empty, expEven_zero, CliffordSym.halfEquiv, CliffordSym.id, evenOf_extOf]
  | insert p S hp ih =>
    intro hlt
    have hp_lt : p.1 < p.2 := hlt p (Finset.mem_insert_self p S)
    have hS_lt : ∀ q ∈ S, q.1 < q.2 := fun q hq => hlt q (Finset.mem_insert_of_mem hq)
    obtain ⟨G_S, hG_S⟩ := ih hS_lt
    let c := A.coeff ⟨{p.1, p.2}, by rw [Finset.card_pair (ne_of_lt hp_lt)]; exact ⟨1, rfl⟩⟩
    refine ⟨G_S.trans (symWedge p.1 p.2 (ne_of_lt hp_lt) c), fun s => ?_⟩
    have htr : (G_S.trans (symWedge p.1 p.2 (ne_of_lt hp_lt) c)).halfEquiv s =
        (symWedge p.1 p.2 (ne_of_lt hp_lt) c).halfEquiv (G_S.halfEquiv s) := by
      funext I
      simp only [CliffordSym.halfEquiv, CliffordSym.trans, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, LinearEquiv.trans_apply]
      rw [extOf_evenOf (G_S.even_pres _ (extOf_isEven s))]
    rw [htr, symWedge_halfEquiv_eq_mul hp_lt c, hG_S s, ← expEven_smul_ePair hp_lt c, Finset.sum_insert hp]
    rw [dif_pos hp_lt]
    have hd1 : isDeg 1 (c • ePair (R := ℂ) p.1 p.2 hp_lt) := fun I hI => by
      change c * (ePair (R := ℂ) p.1 p.2 hp_lt).coeff I = 0
      rw [ePair_isDeg hp_lt I hI, mul_zero]
    have hd2 : isDeg 1 (∑ q ∈ S,
        if h : q.1 < q.2 then (A.coeff ⟨{q.1, q.2}, by rw [Finset.card_pair (ne_of_lt h)]; exact ⟨1, rfl⟩⟩) •
          ePair (R := ℂ) q.1 q.2 h else 0) := by
      intro I hI
      classical
      have hgen : ∀ T : Finset (Fin n × Fin n),
          (∑ q ∈ T,
            if h : q.1 < q.2 then (A.coeff ⟨{q.1, q.2}, by rw [Finset.card_pair (ne_of_lt h)]; exact ⟨1, rfl⟩⟩) •
              ePair (R := ℂ) q.1 q.2 h else 0).coeff I = 0 := by
        intro T
        induction T using Finset.induction_on with
        | empty => rfl
        | insert q T' hq ihT =>
          rw [Finset.sum_insert hq]
          change (if h : q.1 < q.2 then _ else (0 : EvenExt n ℂ)).coeff I + _ = 0
          rw [ihT, add_zero]
          split_ifs with hqlt
          · change _ * (ePair (R := ℂ) q.1 q.2 hqlt).coeff I = 0
            rw [ePair_isDeg hqlt I hI, mul_zero]
          · rfl
      exact hgen S
    rw [expEven_add hd1 hd2, mul_assoc]

/-! ### Pure Spinor Big-Cell Normal Form -/

def oneHalfSpin (n : ℕ) : HalfSpin n := (1 : EvenExt n ℂ).coeff

def zeroFstSub (n : ℕ) : Submodule ℂ (SplitSpace n) where
  carrier := {v : SplitSpace n | v.1 = 0}
  zero_mem' := rfl
  add_mem' := fun {u v} hu hv => by change u.1 + v.1 = 0; rw [hu, hv, add_zero]
  smul_mem' := fun c {u} hu => by change c • u.1 = 0; rw [hu, smul_zero]

lemma finrank_zeroFstSub (n : ℕ) : Module.finrank ℂ (zeroFstSub n) = n := by
  let e : zeroFstSub n ≃ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x => x.1.2
      invFun := fun w => ⟨(0, w), rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Subtype.ext (Prod.ext (by simpa using x.2.symm) rfl)
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

lemma oneHalfSpin_mem_pureCone (n : ℕ) : oneHalfSpin n ∈ pureCone n := by
  right
  have hann : annihilator (oneHalfSpin n) = zeroFstSub n := by
    ext v
    rw [mem_annihilator_iff]
    change (∀ I : OddIndex n, cliffordCoefficient (oneHalfSpin n) v I = 0) ↔ v.1 = 0
    constructor
    · intro h
      funext i
      have hi := h ⟨{i}, by simp⟩
      unfold cliffordCoefficient oneHalfSpin coefficient at hi
      rw [Finset.sum_eq_single i] at hi
      · simp only [Finset.mem_singleton_self, ↓reduceIte, Finset.erase_singleton,
          Finset.filter_singleton, lt_irrefl, Finset.card_empty, pow_zero,
          one_mul, Even.zero, dite_true] at hi
        change v.1 i * (if (∅ : Finset (Fin n)) = ∅ then (1 : ℂ) else 0) = 0 at hi
        simpa using hi
      · intro j _ hne
        have hj : j ∉ ({i} : Finset (Fin n)) := by simp [hne]
        have hcard : (insert j ({i} : Finset (Fin n))).card = 2 := Finset.card_pair hne
        have hev : Even (insert j ({i} : Finset (Fin n))).card := by rw [hcard]; exact ⟨1, rfl⟩
        have hne_emp : insert j ({i} : Finset (Fin n)) ≠ ∅ := Finset.insert_ne_empty j {i}
        simp only [hj, ↓reduceIte, hev, dite_true]
        change (-1 : ℂ) ^ _ * (v.2 j * (if insert j ({i} : Finset (Fin n)) = ∅ then 1 else 0)) = 0
        simp [hne_emp]
      · intro h'; exact absurd (Finset.mem_univ i) h'
    · intro hv1 I
      unfold cliffordCoefficient oneHalfSpin coefficient
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ I.val
      · simp [hi, hv1]
      · have hne_emp : insert i I.val ≠ ∅ := Finset.insert_ne_empty i I.val
        by_cases hev : Even (insert i I.val).card
        · simp only [hi, ↓reduceIte, hev, dite_true]
          change (-1 : ℂ) ^ _ * (v.2 i * (if insert i I.val = ∅ then 1 else 0)) = 0
          simp [hne_emp]
        · rw [if_neg hi, dif_neg hev]; ring
  rw [hann, finrank_zeroFstSub]

lemma expEven_mem_pureCone {n : ℕ} (c : ℂ) (A : EvenExt n ℂ) (hA : isDeg 1 A) :
    (c • expEven A).coeff ∈ pureCone n := by
  by_cases hc : c = 0
  · subst hc; left; funext I; change (0 : ℂ) * _ = 0; ring
  · obtain ⟨G, hG⟩ := exists_symExp A hA
    have h1 : ((symScale c hc).halfEquiv (G.halfEquiv (oneHalfSpin n))) ∈ pureCone n :=
      ((symScale c hc).mem_pureCone_iff _).mpr ((G.mem_pureCone_iff _).mpr (oneHalfSpin_mem_pureCone n))
    have heq : (symScale c hc).halfEquiv (G.halfEquiv (oneHalfSpin n)) = (c • expEven A).coeff := by
      rw [hG, show (⟨oneHalfSpin n⟩ : EvenExt n ℂ) = 1 from rfl, mul_one]
      funext I
      simp only [symScale, CliffordSym.halfEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, evenOf, Pi.smul_apply, smul_eq_mul, extOf, coefficient, I.property, dite_true]
      rfl
    rwa [heq] at h1

lemma pureCone_of_scalar_one_deg2_zero {n : ℕ} {a : HalfSpin n} (ha : a ∈ pureCone n)
    (h0 : a (evenEmpty n) = 1) (h2 : ∀ I : EvenIndex n, I.val.card = 2 → a I = 0) :
    a = oneHalfSpin n := by
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at h0; exact zero_ne_one h0
  have hfin : Module.finrank ℂ (annihilator a) = n := ha.resolve_left ha0
  have hle : annihilator a ≤ zeroFstSub n := by
    intro v hv
    rw [mem_annihilator_iff] at hv
    change v.1 = 0
    funext i
    have hi := hv ⟨{i}, by simp⟩
    unfold cliffordCoefficient coefficient at hi
    rw [Finset.sum_eq_single i] at hi
    · simp only [Finset.mem_singleton_self, ↓reduceIte, Finset.erase_singleton,
        Finset.filter_singleton, lt_irrefl, Finset.card_empty, pow_zero,
        one_mul, Even.zero, dite_true] at hi
      change v.1 i * a (evenEmpty n) = 0 at hi
      rw [h0, mul_one] at hi
      exact hi
    · intro j _ hne
      have hj : j ∉ ({i} : Finset (Fin n)) := by simp [hne]
      have hcard : (insert j ({i} : Finset (Fin n))).card = 2 := Finset.card_pair hne
      have hev : Even (insert j ({i} : Finset (Fin n))).card := by rw [hcard]; exact ⟨1, rfl⟩
      simp only [hj, ↓reduceIte, hev, dite_true]
      rw [h2 ⟨insert j {i}, hev⟩ hcard, mul_zero, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ i) h'
  have heq_sub : annihilator a = zeroFstSub n :=
    Submodule.eq_of_le_of_finrank_eq hle (hfin.trans (finrank_zeroFstSub n).symm)
  funext I
  by_cases hI : I.val = ∅
  · have hIeq : I = evenEmpty n := Subtype.ext hI
    rw [hIeq, h0]
    change (1 : ℂ) = if (∅ : Finset (Fin n)) = ∅ then 1 else 0
    simp
  · change a I = if I.val = ∅ then 1 else 0
    rw [if_neg hI]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hI
    have hv_mem : ((0 : Fin n → ℂ), Pi.single i (1 : ℂ)) ∈ annihilator a := by
      rw [heq_sub]; rfl
    rw [mem_annihilator_iff_cliffordAct] at hv_mem
    have hact := congrFun hv_mem (I.val.erase i)
    unfold cliffordAct at hact
    rw [Finset.sum_eq_single i] at hact
    · simp only [Pi.zero_apply, zero_mul, zero_add, Pi.single_eq_same, one_mul, contract1,
        Finset.notMem_erase, not_false_eq_true, ↓reduceIte, Finset.insert_erase hi, extOf,
        coefficient, I.property, dite_true] at hact
      have hbs : bitSign ℂ i (I.val.erase i) ≠ 0 := by
        unfold bitSign; exact pow_ne_zero _ (by norm_num)
      exact (mul_eq_zero.mp hact).resolve_left hbs
    · intro j _ hne
      simp [Pi.single_eq_of_ne hne]
    · intro h'; exact absurd (Finset.mem_univ i) h'

lemma evenCoeff_empty {n : ℕ} {R : Type*} [CommRing R] (x : EvenExt n R) :
    evenCoeff x ∅ = x.coeff (evenEmpty n) :=
  evenCoeff_of_even x (evenEmpty n)

/-- Big-cell normal form: every pure spinor `a` with `a_∅ ≠ 0` equals `a_∅ • expEven (a_∅⁻¹ • a_2)`. -/
lemma pureCone_bigCell {n : ℕ} {a : HalfSpin n} (ha : a ∈ pureCone n)
    (h0 : a (evenEmpty n) ≠ 0) :
    (⟨a⟩ : EvenExt n ℂ) = a (evenEmpty n) • expEven ((a (evenEmpty n))⁻¹ • degPart 1 ⟨a⟩) := by
  let A : EvenExt n ℂ := (a (evenEmpty n))⁻¹ • degPart 1 ⟨a⟩
  have hA : isDeg 1 A := fun I hI => by
    change (a (evenEmpty n))⁻¹ * (degPart 1 ⟨a⟩).coeff I = 0
    rw [degPart_isDeg 1 ⟨a⟩ I hI, mul_zero]
  have hnegA : isDeg 1 (-A) := fun I hI => by
    change -A.coeff I = 0; rw [hA I hI, neg_zero]
  obtain ⟨G, hG⟩ := exists_symExp (-A) hnegA
  let a' : HalfSpin n := (symScale (a (evenEmpty n))⁻¹ (inv_ne_zero h0)).halfEquiv (G.halfEquiv a)
  have ha'_pure : a' ∈ pureCone n :=
    ((symScale _ _).mem_pureCone_iff _).mpr ((G.mem_pureCone_iff _).mpr ha)
  have ha'_eq : (⟨a'⟩ : EvenExt n ℂ) = (a (evenEmpty n))⁻¹ • (expEven (-A) * ⟨a⟩) := by
    apply EvenExt.ext; intro I
    change (symScale (a (evenEmpty n))⁻¹ (inv_ne_zero h0)).halfEquiv (G.halfEquiv a) I =
      (a (evenEmpty n))⁻¹ * (expEven (-A) * ⟨a⟩).coeff I
    rw [hG]
    simp only [symScale, CliffordSym.halfEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, evenOf, Pi.smul_apply, smul_eq_mul, extOf, coefficient, I.property, dite_true]
  have hexp0 : (expEven (-A)).coeff (evenEmpty n) = 1 := by
    unfold expEven
    have hsum : (∑ k ∈ Finset.range (n / 2 + 1),
        algebraMap ℂ ℂ (k.factorial : ℂ)⁻¹ • (-A) ^ k).coeff (evenEmpty n) =
        ∑ k ∈ Finset.range (n / 2 + 1),
          (algebraMap ℂ ℂ (k.factorial : ℂ)⁻¹ • (-A) ^ k).coeff (evenEmpty n) := by
      generalize Finset.range (n / 2 + 1) = S
      induction S using Finset.induction_on with
      | empty => rfl
      | insert k T hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk]; change _ + _ = _; rw [ih]
    rw [hsum, Finset.sum_eq_single 0]
    · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero, one_smul]
      change (if (∅ : Finset (Fin n)) = ∅ then (1 : ℂ) else 0) = 1; simp
    · intro k _ hk
      have hdeg := isDeg_pow hnegA k (evenEmpty n) (by simp [evenEmpty]; omega)
      change _ * ((-A) ^ k).coeff (evenEmpty n) = 0
      rw [hdeg, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  have ha'_0 : a' (evenEmpty n) = 1 := by
    have := congrArg (fun x : EvenExt n ℂ => x.coeff (evenEmpty n)) ha'_eq
    dsimp only at this
    rw [this]
    change (a (evenEmpty n))⁻¹ * (expEven (-A) * ⟨a⟩).coeff (evenEmpty n) = 1
    rw [evenMul_coeff_eq]
    have hp : (evenEmpty n).val.powerset = {∅} := by simp [evenEmpty]
    rw [hp, Finset.sum_singleton]
    have hsdiff : (evenEmpty n).val \ ∅ = ∅ := by simp [evenEmpty]
    rw [hsdiff, wSign_empty_left, one_mul, evenCoeff_empty, evenCoeff_empty, hexp0, one_mul]
    exact inv_mul_cancel₀ h0
  have ha'_2 : ∀ I : EvenIndex n, I.val.card = 2 → a' I = 0 := by
    intro I hI
    have := congrArg (fun x : EvenExt n ℂ => x.coeff I) ha'_eq
    dsimp only at this
    rw [this]
    change (a (evenEmpty n))⁻¹ * (expEven (-A) * ⟨a⟩).coeff I = 0
    rw [evenMul_coeff_eq]
    have hpow : ∑ J ∈ I.val.powerset, wSign ℂ J (I.val \ J) * evenCoeff (expEven (-A)) J *
        evenCoeff (⟨a⟩ : EvenExt n ℂ) (I.val \ J) =
        (expEven (-A)).coeff (evenEmpty n) * a I + (expEven (-A)).coeff I * a (evenEmpty n) := by
      have hne : I.val ≠ ∅ := fun h => by rw [h] at hI; simp at hI
      have hsub : ({∅, I.val} : Finset (Finset (Fin n))) ⊆ I.val.powerset := by
        intro J hJ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
        rcases hJ with rfl | rfl
        · exact Finset.empty_mem_powerset _
        · exact Finset.mem_powerset_self _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne.symm]
        simp only [Finset.sdiff_empty, Finset.sdiff_self, wSign_empty_left, wSign_empty_right,
          one_mul, evenCoeff_of_even _ I, evenCoeff_empty]
      · intro J hJ hnot
        have hJM : J ⊆ I.val := Finset.mem_powerset.mp hJ
        have hJne0 : J ≠ ∅ := fun h => hnot (by simp [h])
        have hJneI : J ≠ I.val := fun h => hnot (by simp [h])
        have hlt : J.card < 2 := by
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hJM, hJneI⟩)
          omega
        have hpos : 0 < J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJne0)
        have hnot_ev : ¬ Even J.card := by intro ⟨k, hk⟩; omega
        rw [evenCoeff_of_not_even _ hnot_ev, mul_zero, zero_mul]
    rw [hpow]
    have hexp2 : (expEven (-A)).coeff I = -A.coeff I := by
      unfold expEven
      have hsum : (∑ k ∈ Finset.range (n / 2 + 1),
          algebraMap ℂ ℂ (k.factorial : ℂ)⁻¹ • (-A) ^ k).coeff I =
          ∑ k ∈ Finset.range (n / 2 + 1),
            (algebraMap ℂ ℂ (k.factorial : ℂ)⁻¹ • (-A) ^ k).coeff I := by
        generalize Finset.range (n / 2 + 1) = S
        induction S using Finset.induction_on with
        | empty => rfl
        | insert k T hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk]; change _ + _ = _; rw [ih]
      have hn2 : 2 ≤ n := by
        have := Finset.card_le_univ I.val; simp [Fintype.card_fin] at this; omega
      rw [hsum, Finset.sum_eq_single 1]
      · simp; rfl
      · intro k _ hk
        have hdeg := isDeg_pow hnegA k I (by omega)
        change _ * ((-A) ^ k).coeff I = 0
        rw [hdeg, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hexp0, hexp2]
    have hAI : A.coeff I = (a (evenEmpty n))⁻¹ * a I := by
      change (a (evenEmpty n))⁻¹ * (if I.val.card = 2 * 1 then a I else 0) = _
      simp [hI]
    rw [hAI]
    field_simp [h0]
    ring
  have ha'_one : (⟨a'⟩ : EvenExt n ℂ) = 1 := by
    have := pureCone_of_scalar_one_deg2_zero ha'_pure ha'_0 ha'_2
    rw [this]; rfl
  rw [ha'_one] at ha'_eq
  have hmul : a (evenEmpty n) • expEven A * (1 : EvenExt n ℂ) =
      a (evenEmpty n) • expEven A * ((a (evenEmpty n))⁻¹ • (expEven (-A) * ⟨a⟩)) := by
    rw [← ha'_eq]
  rw [mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ h0, one_smul,
    ← mul_assoc, expEven_mul_neg hA, one_mul] at hmul
  exact hmul.symm

/-!
### Generic Contraction Families and Density on `secantCone`
-/

lemma CliffordSym.trans_halfEquiv {n : ℕ} (G1 G2 : CliffordSym n) (s : HalfSpin n) :
    (G1.trans G2).halfEquiv s = G2.halfEquiv (G1.halfEquiv s) := by
  funext I
  change G2.act (G1.act (extOf s)) I.val = G2.act (extOf (G1.halfEquiv s)) I.val
  rw [G1.extOf_halfEquiv]

lemma CliffordSym.id_halfEquiv {n : ℕ} (s : HalfSpin n) :
    (CliffordSym.id n).halfEquiv s = s := by
  funext I
  change (extOf s) I.val = s I
  unfold extOf coefficient
  simp [I.property]

lemma exists_poly_sym_for_index {n : ℕ} :
    ∀ (k : ℕ) (I : EvenIndex n), I.val.card = 2 * k →
      ∃ (F : ℂ → CliffordSym n) (c : ℂ), c ≠ 0 ∧
        (∀ x : HalfSpin n, (F 0).halfEquiv x = x) ∧
        (∀ (x : HalfSpin n) (J : EvenIndex n),
          ∃ p : Polynomial ℂ, (∀ d > k, p.coeff d = 0) ∧
            ∀ t : ℂ, p.eval t = (F t).halfEquiv x J) ∧
        (∀ x : HalfSpin n,
          ∃ p : Polynomial ℂ, (∀ d > k, p.coeff d = 0) ∧
            p.coeff k = c * x I ∧
            ∀ t : ℂ, p.eval t = (F t).halfEquiv x (evenEmpty n)) := by
  intro k
  induction k with
  | zero =>
    intro I hI
    have hIempty : I = evenEmpty n := Subtype.ext (Finset.card_eq_zero.mp (by omega))
    refine ⟨fun _ => CliffordSym.id n, 1, one_ne_zero, ?_, ?_, ?_⟩
    · intro x; exact CliffordSym.id_halfEquiv x
    · intro x J
      refine ⟨Polynomial.C (x J), ?_, ?_⟩
      · intro d hd; rw [Polynomial.coeff_C]; simp [Nat.ne_of_gt hd]
      · intro t; rw [Polynomial.eval_C, CliffordSym.id_halfEquiv]
    · intro x
      refine ⟨Polynomial.C (x (evenEmpty n)), ?_, ?_, ?_⟩
      · intro d hd; rw [Polynomial.coeff_C]; simp [Nat.ne_of_gt hd]
      · rw [Polynomial.coeff_C_zero, one_mul, hIempty]
      · intro t; rw [Polynomial.eval_C, CliffordSym.id_halfEquiv]
  | succ k ih =>
    intro I hI
    have hpos : 0 < I.val.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    have hpos2 : 0 < (I.val.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos2
    have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hbI : b ∈ I.val := (Finset.mem_erase.mp hb).2
    let I'set : Finset (Fin n) := (I.val.erase b).erase a
    have ha_eb : a ∈ I.val.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
    have hI'card : I'set.card = 2 * k := by
      rw [Finset.card_erase_of_mem ha_eb, Finset.card_erase_of_mem hbI]; omega
    let I' : EvenIndex n := ⟨I'set, ⟨k, by omega⟩⟩
    obtain ⟨F', c', hc', hF'0, hF'poly, hF'lead⟩ := ih I' hI'card
    let C_ab : HalfSpin n → HalfSpin n := fun x J => contract1 a (contract1 b (extOf x)) J.val
    have hstep : ∀ (t : ℂ) (x : HalfSpin n),
        (symContract a b hab t).halfEquiv x = x + t • C_ab x := by
      intro t x
      funext J
      change (extOf x J.val + t * contract1 a (contract1 b (extOf x)) J.val) =
        x J + t * contract1 a (contract1 b (extOf x)) J.val
      have hxe : extOf x J.val = x J := by unfold extOf coefficient; simp [J.property]
      rw [hxe]
    let F : ℂ → CliffordSym n := fun t => (symContract a b hab t).trans (F' t)
    have hF_apply : ∀ (t : ℂ) (x : HalfSpin n) (J : EvenIndex n),
        (F t).halfEquiv x J = (F' t).halfEquiv x J + t * (F' t).halfEquiv (C_ab x) J := by
      intro t x J
      rw [CliffordSym.trans_halfEquiv, hstep, map_add, map_smul]
      rfl
    have ha_not : a ∉ I'set := Finset.notMem_erase a _
    have hb_not : b ∉ I'set := fun h => (Finset.notMem_erase b I.val) (Finset.mem_of_mem_erase h)
    have hb_not_ins : b ∉ insert a I'set := by
      simp [Finset.mem_insert, hab.symm, hb_not]
    have hins : insert b (insert a I'set) = I.val := by
      rw [Finset.insert_erase ha_eb, Finset.insert_erase hbI]
    have hCab_I' : ∀ x : HalfSpin n,
        C_ab x I' = bitSign ℂ a I'set * bitSign ℂ b (insert a I'set) * x I := by
      intro x
      change contract1 a (contract1 b (extOf x)) I'set = _
      unfold contract1
      simp only [ha_not, hb_not_ins, not_false_eq_true, ↓reduceIte, hins]
      have hxe : extOf x I.val = x I := by unfold extOf coefficient; simp [I.property]
      rw [hxe]; ring
    have hsign_ne : bitSign ℂ a I'set * bitSign ℂ b (insert a I'set) ≠ 0 := by
      apply mul_ne_zero <;> (unfold bitSign; exact pow_ne_zero _ (by norm_num))
    refine ⟨F, c' * (bitSign ℂ a I'set * bitSign ℂ b (insert a I'set)), mul_ne_zero hc' hsign_ne, ?_, ?_, ?_⟩
    · intro x
      funext J
      rw [hF_apply, zero_mul, add_zero, hF'0]
    · intro x J
      obtain ⟨p1, hp1deg, hp1eval⟩ := hF'poly x J
      obtain ⟨p2, hp2deg, hp2eval⟩ := hF'poly (C_ab x) J
      refine ⟨p1 + Polynomial.X * p2, ?_, ?_⟩
      · intro d hd
        cases d with
        | zero => omega
        | succ d' =>
          rw [Polynomial.coeff_add, Polynomial.coeff_X_mul,
            hp1deg (d' + 1) (by omega), hp2deg d' (by omega), zero_add]
      · intro t
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, hp1eval, hp2eval, hF_apply]
    · intro x
      obtain ⟨p1, hp1deg, _, hp1eval⟩ := hF'lead x
      obtain ⟨p2, hp2deg, hp2lead, hp2eval⟩ := hF'lead (C_ab x)
      refine ⟨p1 + Polynomial.X * p2, ?_, ?_, ?_⟩
      · intro d hd
        cases d with
        | zero => omega
        | succ d' =>
          rw [Polynomial.coeff_add, Polynomial.coeff_X_mul,
            hp1deg (d' + 1) (by omega), hp2deg d' (by omega), zero_add]
      · rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, hp1deg (k + 1) (by omega), zero_add,
          hp2lead, hCab_I']
        ring
      · intro t
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, hp1eval, hp2eval, hF_apply]

lemma exists_poly_sym_nonzero_empty {n : ℕ} (s : HalfSpin n) (hs : s ≠ 0) :
    ∃ F : ℂ → CliffordSym n,
      (∀ x : HalfSpin n, (F 0).halfEquiv x = x) ∧
      (∀ (x : HalfSpin n) (J : EvenIndex n),
        ∃ p : Polynomial ℂ, ∀ t : ℂ, p.eval t = (F t).halfEquiv x J) ∧
      (∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ t : ℂ, p.eval t = (F t).halfEquiv s (evenEmpty n)) := by
  have hex : ∃ I : EvenIndex n, s I ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (funext h)
  obtain ⟨I, hI⟩ := hex
  obtain ⟨k, hk⟩ := I.property
  have hcard : I.val.card = 2 * k := by omega
  obtain ⟨F, c, hc, hF0, hFpoly, hFlead⟩ := exists_poly_sym_for_index k I hcard
  obtain ⟨p, _, hplead, hpeval⟩ := hFlead s
  have hpne : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hplead
    exact mul_ne_zero hc hI hplead.symm
  refine ⟨F, hF0, fun x J => ?_, ⟨p, hpne, hpeval⟩⟩
  obtain ⟨q, _, hqeval⟩ := hFpoly x J
  exact ⟨q, hqeval⟩

lemma exists_mvPoly_eval_polyCurve {n : ℕ} (γ : ℂ → HalfSpin n)
    (hγ : ∀ J : EvenIndex n, ∃ p : Polynomial ℂ, ∀ t : ℂ, p.eval t = γ t J)
    (P : MvPolynomial (EvenIndex n) ℂ) :
    ∃ q : Polynomial ℂ, ∀ t : ℂ, q.eval t = MvPolynomial.eval (γ t) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact ⟨Polynomial.C c, fun t => by simp⟩
  | add p1 p2 ih1 ih2 =>
    obtain ⟨q1, hq1⟩ := ih1
    obtain ⟨q2, hq2⟩ := ih2
    exact ⟨q1 + q2, fun t => by simp [hq1 t, hq2 t]⟩
  | mul_X p i ih =>
    obtain ⟨q1, hq1⟩ := ih
    obtain ⟨q2, hq2⟩ := hγ i
    exact ⟨q1 * q2, fun t => by simp [hq1 t, hq2 t]⟩

lemma poly_eq_zero_of_mul_ne_zero_imp {q r : Polynomial ℂ} (hr : r ≠ 0)
    (h : ∀ t : ℂ, r.eval t ≠ 0 → q.eval t = 0) : q = 0 := by
  have hqr : q * r = 0 := by
    by_contra hne
    have hinf : Set.Infinite {t : ℂ | (q * r).IsRoot t} := by
      refine Set.infinite_univ.mono fun t _ => ?_
      change (q * r).eval t = 0
      rw [Polynomial.eval_mul]
      by_cases hrt : r.eval t = 0
      · rw [hrt, mul_zero]
      · rw [h t hrt, zero_mul]
    exact hinf (Polynomial.finite_setOfPred_isRoot hne)
  exact (mul_eq_zero.mp hqr).resolve_right hr

/-- Three-step contraction peel-off: any `MvPolynomial` vanishing on `a + b` for all `CliffordSym`-invariant
    pairs `(a, b)` with `a_∅, b_∅, (a+b)_∅ ≠ 0` vanishes on `a + b` for all pairs with `a, b, a+b ≠ 0`. -/
lemma eval_zero_on_pair_of_generic {n : ℕ}
    (S : HalfSpin n → HalfSpin n → Prop)
    (hS : ∀ (G : CliffordSym n) (a b : HalfSpin n), S a b → S (G.halfEquiv a) (G.halfEquiv b))
    (P : MvPolynomial (EvenIndex n) ℂ)
    (hP : ∀ a b : HalfSpin n, S a b →
      a (evenEmpty n) ≠ 0 → b (evenEmpty n) ≠ 0 → (a + b) (evenEmpty n) ≠ 0 →
      MvPolynomial.eval (a + b) P = 0) :
    ∀ a b : HalfSpin n, S a b → a ≠ 0 → b ≠ 0 → a + b ≠ 0 →
      MvPolynomial.eval (a + b) P = 0 := by
  -- Step A: assume a_∅ ≠ 0 and b_∅ ≠ 0 and a + b ≠ 0
  have stepA : ∀ a b : HalfSpin n, S a b →
      a (evenEmpty n) ≠ 0 → b (evenEmpty n) ≠ 0 → a + b ≠ 0 →
      MvPolynomial.eval (a + b) P = 0 := by
    intro a b hSab ha0 hb0 hab_ne
    obtain ⟨F, hF0, hFpoly, ⟨pab, hpab_ne, hpab_eval⟩⟩ := exists_poly_sym_nonzero_empty (a + b) hab_ne
    obtain ⟨pa, hpa_eval⟩ := hFpoly a (evenEmpty n)
    obtain ⟨pb, hpb_eval⟩ := hFpoly b (evenEmpty n)
    have hpa_ne : pa ≠ 0 := by
      intro h0
      have := hpa_eval 0
      rw [h0, Polynomial.eval_zero, hF0] at this
      exact ha0 this.symm
    have hpb_ne : pb ≠ 0 := by
      intro h0
      have := hpb_eval 0
      rw [h0, Polynomial.eval_zero, hF0] at this
      exact hb0 this.symm
    obtain ⟨q, hq_eval⟩ := exists_mvPoly_eval_polyCurve
      (fun t => (F t).halfEquiv (a + b)) (fun J => hFpoly (a + b) J) P
    have hq0 : q = 0 := poly_eq_zero_of_mul_ne_zero_imp (mul_ne_zero (mul_ne_zero hpa_ne hpb_ne) hpab_ne) <| by
      intro t ht
      rw [Polynomial.eval_mul, Polynomial.eval_mul] at ht
      have h1 : pa.eval t ≠ 0 := fun h => ht (by simp [h])
      have h2 : pb.eval t ≠ 0 := fun h => ht (by simp [h])
      have h3 : pab.eval t ≠ 0 := fun h => ht (by simp [h])
      rw [hpa_eval] at h1
      rw [hpb_eval] at h2
      rw [hpab_eval, map_add] at h3
      rw [hq_eval, map_add]
      exact hP _ _ (hS (F t) a b hSab) h1 h2 h3
    have := hq_eval 0
    rw [hq0, Polynomial.eval_zero, hF0] at this
    exact this.symm
  -- Step B: assume a_∅ ≠ 0, b ≠ 0, a + b ≠ 0
  have stepB : ∀ a b : HalfSpin n, S a b →
      a (evenEmpty n) ≠ 0 → b ≠ 0 → a + b ≠ 0 →
      MvPolynomial.eval (a + b) P = 0 := by
    intro a b hSab ha0 hb_ne hab_ne
    obtain ⟨F, hF0, hFpoly, ⟨pb, hpb_ne, hpb_eval⟩⟩ := exists_poly_sym_nonzero_empty b hb_ne
    obtain ⟨pa, hpa_eval⟩ := hFpoly a (evenEmpty n)
    have hpa_ne : pa ≠ 0 := by
      intro h0
      have := hpa_eval 0
      rw [h0, Polynomial.eval_zero, hF0] at this
      exact ha0 this.symm
    obtain ⟨q, hq_eval⟩ := exists_mvPoly_eval_polyCurve
      (fun t => (F t).halfEquiv (a + b)) (fun J => hFpoly (a + b) J) P
    have hq0 : q = 0 := poly_eq_zero_of_mul_ne_zero_imp (mul_ne_zero hpa_ne hpb_ne) <| by
      intro t ht
      rw [Polynomial.eval_mul] at ht
      have h1 : pa.eval t ≠ 0 := fun h => ht (by simp [h])
      have h2 : pb.eval t ≠ 0 := fun h => ht (by simp [h])
      rw [hpa_eval] at h1
      rw [hpb_eval] at h2
      have h3 : (F t).halfEquiv a + (F t).halfEquiv b ≠ 0 := by
        rw [← map_add]
        intro h0
        exact hab_ne ((F t).halfEquiv.injective (by rw [h0, map_zero]))
      rw [hq_eval, map_add]
      exact stepA _ _ (hS (F t) a b hSab) h1 h2 h3
    have := hq_eval 0
    rw [hq0, Polynomial.eval_zero, hF0] at this
    exact this.symm
  -- Step C: assume a ≠ 0, b ≠ 0, a + b ≠ 0
  intro a b hSab ha_ne hb_ne hab_ne
  obtain ⟨F, hF0, hFpoly, ⟨pa, hpa_ne, hpa_eval⟩⟩ := exists_poly_sym_nonzero_empty a ha_ne
  obtain ⟨q, hq_eval⟩ := exists_mvPoly_eval_polyCurve
    (fun t => (F t).halfEquiv (a + b)) (fun J => hFpoly (a + b) J) P
  have hq0 : q = 0 := poly_eq_zero_of_mul_ne_zero_imp hpa_ne <| by
    intro t ht
    rw [hpa_eval] at ht
    have h2 : (F t).halfEquiv b ≠ 0 := fun h0 =>
      hb_ne ((F t).halfEquiv.injective (by rw [h0, map_zero]))
    have h3 : (F t).halfEquiv a + (F t).halfEquiv b ≠ 0 := by
      rw [← map_add]
      intro h0
      exact hab_ne ((F t).halfEquiv.injective (by rw [h0, map_zero]))
    rw [hq_eval, map_add]
    exact stepB _ _ (hS (F t) a b hSab) ht h2 h3
  have := hq_eval 0
  rw [hq0, Polynomial.eval_zero, hF0] at this
  exact this.symm

/-- Any polynomial vanishing on normalized honest secants `λ • expEven A + μ • expEven B`
    with `λ + μ = 1` (and `λ, μ ≠ 0`, or all `a, b ∈ pureCone n` with `a_∅, b_∅, (a+b)_∅ ≠ 0`)
    vanishes on the entire `secantCone n`. -/
lemma eval_zero_on_secantCone_of_generic {n : ℕ} (P : MvPolynomial (EvenIndex n) ℂ)
    (hP : ∀ a b : HalfSpin n, a ∈ pureCone n → b ∈ pureCone n →
      a (evenEmpty n) ≠ 0 → b (evenEmpty n) ≠ 0 → (a + b) (evenEmpty n) ≠ 0 →
      MvPolynomial.eval (a + b) P = 0) :
    ∀ s ∈ secantCone n, MvPolynomial.eval s P = 0 := by
  have hpair : ∀ a b : HalfSpin n, a ∈ pureCone n → b ∈ pureCone n →
      a ≠ 0 → b ≠ 0 → a + b ≠ 0 → MvPolynomial.eval (a + b) P = 0 := by
    intro a b ha hb ha_ne hb_ne hab_ne
    exact eval_zero_on_pair_of_generic (fun x y => x ∈ pureCone n ∧ y ∈ pureCone n)
      (fun G x y ⟨hx, hy⟩ => ⟨(G.mem_pureCone_iff x).mpr hx, (G.mem_pureCone_iff y).mpr hy⟩)
      P (fun x y ⟨hx, hy⟩ => hP x y hx hy) a b ⟨ha, hb⟩ ha_ne hb_ne hab_ne
  have hpure_ne : ∀ a : HalfSpin n, a ∈ pureCone n → a ≠ 0 → MvPolynomial.eval a P = 0 := by
    intro a ha ha_ne
    have hhalf_ne : ((2 : ℂ)⁻¹ • a) ≠ 0 := smul_ne_zero (inv_ne_zero two_ne_zero) ha_ne
    have hhalf_pure : ((2 : ℂ)⁻¹ • a) ∈ pureCone n := by
      have := (symScale (2 : ℂ)⁻¹ (inv_ne_zero two_ne_zero)).mem_pureCone_iff a
      have heq : (symScale (2 : ℂ)⁻¹ (inv_ne_zero two_ne_zero)).halfEquiv a = (2 : ℂ)⁻¹ • a := by
        funext J
        simp only [symScale, CliffordSym.halfEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, evenOf, Pi.smul_apply, smul_eq_mul, extOf, coefficient, J.property, dite_true]
      rw [← heq]; exact this.mpr ha
    have hsum : ((2 : ℂ)⁻¹ • a) + ((2 : ℂ)⁻¹ • a) = a := by
      rw [← add_smul]; norm_num
    have := hpair _ _ hhalf_pure hhalf_pure hhalf_ne hhalf_ne (by rw [hsum]; exact ha_ne)
    rwa [hsum] at this
  have hzero : MvPolynomial.eval (0 : HalfSpin n) P = 0 := by
    obtain ⟨q, hq_eval⟩ := exists_mvPoly_eval_polyCurve
      (fun t => t • oneHalfSpin n)
      (fun J => ⟨Polynomial.X * Polynomial.C (oneHalfSpin n J), fun t => by
        simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          Pi.smul_apply, smul_eq_mul]⟩) P
    have hq0 : q = 0 := poly_eq_zero_of_mul_ne_zero_imp (Polynomial.X_ne_zero (R := ℂ)) <| by
      intro t ht
      rw [Polynomial.eval_X] at ht
      rw [hq_eval]
      have hne : t • oneHalfSpin n ≠ 0 := by
        intro h0
        have := congrFun h0 (evenEmpty n)
        change t * (if (∅ : Finset (Fin n)) = ∅ then (1 : ℂ) else 0) = 0 at this
        simp [ht] at this
      have hpure : t • oneHalfSpin n ∈ pureCone n := by
        have := (symScale t ht).mem_pureCone_iff (oneHalfSpin n)
        have heq : (symScale t ht).halfEquiv (oneHalfSpin n) = t • oneHalfSpin n := by
          funext J
          simp only [symScale, CliffordSym.halfEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk, evenOf, Pi.smul_apply, smul_eq_mul, extOf, coefficient, J.property, dite_true]
        rw [← heq]; exact this.mpr (oneHalfSpin_mem_pureCone n)
      exact hpure_ne _ hpure hne
    have := hq_eval 0
    rw [hq0, Polynomial.eval_zero, zero_smul] at this
    exact this.symm
  have hgen : ∀ s ∈ {s : HalfSpin n | ∃ a ∈ pureCone n, ∃ b ∈ pureCone n, s = a + b},
      MvPolynomial.eval s P = 0 := by
    intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    by_cases ha0 : a = 0
    · rw [ha0, zero_add]
      by_cases hb0 : b = 0
      · rw [hb0]; exact hzero
      · exact hpure_ne b hb hb0
    · by_cases hb0 : b = 0
      · rw [hb0, add_zero]; exact hpure_ne a ha ha0
      · by_cases hab0 : a + b = 0
        · rw [hab0]; exact hzero
        · exact hpair a b ha hb ha0 hb0 hab0
  intro s hs
  exact hs P hgen

/-!
## Part 6: Cumulant Parametrization, Projected Pure-Spinor Chart, and Tangent Upper Bound
-/

lemma even_symmDiff {n : ℕ} {A B : Finset (Fin n)} (hA : Even A.card) (hB : Even B.card) :
    Even (symmDiff A B).card := by
  have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  have hdisj : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [hsd, Finset.card_union_of_disjoint hdisj]
  have h1 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have h2 : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
  have hcomm : (B ∩ A).card = (A ∩ B).card := by rw [Finset.inter_comm]
  rcases hA with ⟨a, ha⟩
  rcases hB with ⟨b, hb⟩
  exact ⟨a + b - (A ∩ B).card, by omega⟩

lemma card_le_card_symmDiff {n : ℕ} (K J : Finset (Fin n)) :
    K.card - J.card ≤ (symmDiff K J).card := by
  have h1 : K \ J ⊆ symmDiff K J := fun x hx => Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx))
  exact le_trans (Finset.le_card_sdiff J K) (Finset.card_le_card h1)

/-- Degree-weighted scaling ring homomorphism `x_I ↦ u^(|I|/2) * x_I` on `EvenExt n R`. -/
def scaleDeg {n : ℕ} {R : Type*} [CommRing R] (u : R) : EvenExt n R →+* EvenExt n R where
  toFun x := ⟨fun I => u ^ (I.val.card / 2) * x.coeff I⟩
  map_one' := by
    apply EvenExt.ext; intro I
    change u ^ (I.val.card / 2) * (if I.val = ∅ then (1 : R) else 0) = if I.val = ∅ then 1 else 0
    by_cases h : I.val = ∅
    · simp [h]
    · simp [h]
  map_mul' x y := by
    apply EvenExt.ext; intro M
    change u ^ (M.val.card / 2) * (x * y).coeff M = _
    rw [evenMul_coeff_eq, evenMul_coeff_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hIM : I ⊆ M.val := Finset.mem_powerset.mp hI
    by_cases hIev : Even I.card
    · have hdev : Even (M.val \ I).card := even_sdiff hIM M.property hIev
      rw [evenCoeff_of_even x ⟨I, hIev⟩, evenCoeff_of_even y ⟨M.val \ I, hdev⟩,
        evenCoeff_of_even _ ⟨I, hIev⟩, evenCoeff_of_even _ ⟨M.val \ I, hdev⟩]
      have hcard : I.card / 2 + (M.val \ I).card / 2 = M.val.card / 2 := by
        have hc := Finset.card_sdiff_add_card_eq_card hIM
        rcases hIev with ⟨a, ha⟩
        rcases hdev with ⟨b, hb⟩
        omega
      change u ^ (M.val.card / 2) * (wSign R I (M.val \ I) * x.coeff ⟨I, hIev⟩ * y.coeff ⟨M.val \ I, hdev⟩) =
        wSign R I (M.val \ I) * (u ^ (I.card / 2) * x.coeff ⟨I, hIev⟩) *
          (u ^ ((M.val \ I).card / 2) * y.coeff ⟨M.val \ I, hdev⟩)
      rw [← hcard, pow_add]; ring
    · rw [evenCoeff_of_not_even x hIev, evenCoeff_of_not_even _ hIev]; ring
  map_zero' := by apply EvenExt.ext; intro I; change u ^ (I.val.card / 2) * 0 = 0; ring
  map_add' x y := by
    apply EvenExt.ext; intro I
    change u ^ (I.val.card / 2) * (x.coeff I + y.coeff I) =
      u ^ (I.val.card / 2) * x.coeff I + u ^ (I.val.card / 2) * y.coeff I
    ring

lemma scaleDeg_coeff {n : ℕ} {R : Type*} [CommRing R] (u : R) (x : EvenExt n R) (I : EvenIndex n) :
    (scaleDeg u x).coeff I = u ^ (I.val.card / 2) * x.coeff I := rfl

lemma scaleDeg_smul {n : ℕ} {R : Type*} [CommRing R] (u c : R) (x : EvenExt n R) :
    scaleDeg u (c • x) = c • scaleDeg u x := by
  apply EvenExt.ext; intro I
  change u ^ (I.val.card / 2) * (c * x.coeff I) = c * (u ^ (I.val.card / 2) * x.coeff I); ring

lemma scaleDeg_degPart {n : ℕ} {R : Type*} [CommRing R] (u : R) (k : ℕ) (x : EvenExt n R) :
    scaleDeg u (degPart k x) = u ^ k • degPart k x := by
  apply EvenExt.ext; intro I
  change u ^ (I.val.card / 2) * (if I.val.card = 2 * k then x.coeff I else 0) =
    u ^ k * (if I.val.card = 2 * k then x.coeff I else 0)
  by_cases h : I.val.card = 2 * k
  · have hdiv : I.val.card / 2 = k := by omega
    simp [h, hdiv]
  · simp [h]

lemma scaleDeg_expEven {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (u : R) (A : EvenExt n R) (hA : isDeg 1 A) :
    scaleDeg u (expEven A) = expEven (u • A) := by
  unfold expEven
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [scaleDeg_smul, map_pow]
  have h1 : scaleDeg u A = u • A := by
    apply EvenExt.ext; intro I
    change u ^ (I.val.card / 2) * A.coeff I = u * A.coeff I
    by_cases hI : I.val.card = 2
    · have hdiv : I.val.card / 2 = 1 := by omega
      rw [hdiv, pow_one]
    · rw [hA I hI, mul_zero, mul_zero]
  rw [h1]

lemma mapEvenExt_smul {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (c : R) (x : EvenExt n R) :
    mapEvenExt f (c • x) = f c • mapEvenExt f x := by
  apply EvenExt.ext; intro I
  change f (c * x.coeff I) = f c * f (x.coeff I)
  exact map_mul f _ _

lemma mapEvenExt_degPart {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (k : ℕ) (x : EvenExt n R) :
    mapEvenExt f (degPart k x) = degPart k (mapEvenExt f x) := by
  apply EvenExt.ext; intro I
  change f (if I.val.card = 2 * k then x.coeff I else 0) = if I.val.card = 2 * k then f (x.coeff I) else 0
  split_ifs <;> simp

lemma mapEvenExt_scaleDeg {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u : R) (x : EvenExt n R) :
    mapEvenExt f (scaleDeg u x) = scaleDeg (f u) (mapEvenExt f x) := by
  apply EvenExt.ext; intro I
  change f (u ^ (I.val.card / 2) * x.coeff I) = (f u) ^ (I.val.card / 2) * f (x.coeff I)
  rw [map_mul, map_pow]

lemma mapEvenExt_expEven {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (f : R →+* S)
    (hf : ∀ c : ℂ, f (algebraMap ℂ R c) = algebraMap ℂ S c) (A : EvenExt n R) :
    mapEvenExt f (expEven A) = expEven (mapEvenExt f A) := by
  unfold expEven
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mapEvenExt_smul, hf, map_pow]

lemma coeff_sum_evenExt {n : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    (S : Finset ι) (f : ι → EvenExt n R) (I : EvenIndex n) :
    (∑ i ∈ S, f i).coeff I = ∑ i ∈ S, (f i).coeff I := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a).coeff I + (∑ i ∈ s, f i).coeff I = _
    rw [ih]

lemma degPart_add {n : ℕ} {R : Type*} [CommRing R] (k : ℕ) (x y : EvenExt n R) :
    degPart k (x + y) = degPart k x + degPart k y := by
  apply EvenExt.ext; intro I
  change (if I.val.card = 2 * k then x.coeff I + y.coeff I else 0) =
    (if I.val.card = 2 * k then x.coeff I else 0) + (if I.val.card = 2 * k then y.coeff I else 0)
  split_ifs <;> ring

lemma degPart_smul {n : ℕ} {R : Type*} [CommRing R] (k : ℕ) (c : R) (x : EvenExt n R) :
    degPart k (c • x) = c • degPart k x := by
  apply EvenExt.ext; intro I
  change (if I.val.card = 2 * k then c * x.coeff I else 0) =
    c * (if I.val.card = 2 * k then x.coeff I else 0)
  split_ifs <;> ring

lemma degPart_sum {n : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    (k : ℕ) (S : Finset ι) (f : ι → EvenExt n R) :
    degPart k (∑ i ∈ S, f i) = ∑ i ∈ S, degPart k (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    apply EvenExt.ext; intro I
    change (if I.val.card = 2 * k then (0 : R) else 0) = 0
    split_ifs <;> rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, degPart_add, ih]

lemma degPart_of_isDeg {n : ℕ} {R : Type*} [CommRing R] {k j : ℕ} {x : EvenExt n R}
    (hx : isDeg k x) : degPart j x = if j = k then x else 0 := by
  apply EvenExt.ext; intro I
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, degPart]
    by_cases hI : I.val.card = 2 * j
    · simp [hI]
    · simp [hI, hx I hI]
  · simp only [hjk, ↓reduceIte, degPart]
    by_cases hI : I.val.card = 2 * j
    · simp [hI, hx I (by omega)]; rfl
    · simp [hI]; rfl

lemma degPart_expEven {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    {A : EvenExt n R} (hA : isDeg 1 A) (k : ℕ) :
    degPart k (expEven A) = algebraMap ℂ R (k.factorial : ℂ)⁻¹ • A ^ k := by
  unfold expEven
  rw [degPart_sum]
  by_cases hk : k ≤ n / 2
  · rw [Finset.sum_eq_single k]
    · rw [degPart_smul, degPart_of_isDeg (by simpa using isDeg_pow hA k), if_pos rfl]
    · intro j _ hj
      rw [degPart_smul, degPart_of_isDeg (by simpa using isDeg_pow hA j), if_neg (Ne.symm hj), smul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · have hzero : A ^ k = 0 := isDeg_deg2_pow_zero hA (by omega)
    rw [hzero, smul_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hjlt : j < n / 2 + 1 := Finset.mem_range.mp hj
    rw [degPart_smul, degPart_of_isDeg (by simpa using isDeg_pow hA j), if_neg (by omega), smul_zero]

/-- Elements of `EvenExt n R` with zero scalar component are nilpotent of order `n / 2 + 1`. -/
lemma pow_coeff_eq_zero_of_scalar_zero {n : ℕ} {R : Type*} [CommRing R]
    {x : EvenExt n R} (hx0 : x.coeff (evenEmpty n) = 0) :
    ∀ (m : ℕ) (I : EvenIndex n), I.val.card < 2 * m → (x ^ m).coeff I = 0 := by
  intro m
  induction m with
  | zero => intro I hI; omega
  | succ m ih =>
    intro I hI
    rw [pow_succ, evenMul_coeff_eq]
    apply Finset.sum_eq_zero
    intro J hJ
    have hJI : J ⊆ I.val := Finset.mem_powerset.mp hJ
    by_cases hJev : Even J.card
    · by_cases hJeq : J = I.val
      · subst hJeq
        rw [Finset.sdiff_self, evenCoeff_empty, hx0, mul_zero]
      · have hlt : J.card < I.val.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hJI, hJeq⟩)
        rcases hJev with ⟨a, ha⟩
        rcases I.property with ⟨b, hb⟩
        have hJlt : (⟨J, ⟨a, ha⟩⟩ : EvenIndex n).val.card < 2 * m := by
          dsimp only; omega
        rw [evenCoeff_of_even (x ^ m) ⟨J, ⟨a, ha⟩⟩, ih ⟨J, ⟨a, ha⟩⟩ hJlt, mul_zero, zero_mul]
    · rw [evenCoeff_of_not_even (x ^ m) hJev, mul_zero, zero_mul]

lemma pow_eq_zero_of_scalar_zero {n : ℕ} {R : Type*} [CommRing R]
    {x : EvenExt n R} (hx0 : x.coeff (evenEmpty n) = 0) :
    x ^ (n / 2 + 1) = 0 := by
  apply EvenExt.ext; intro I
  have hle : I.val.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ I.val
  exact pow_coeff_eq_zero_of_scalar_zero hx0 (n / 2 + 1) I (by omega)

lemma mul_geom_sum_eq_one {n : ℕ} {R : Type*} [CommRing R]
    {Y : EvenExt n R} (hY : Y.coeff (evenEmpty n) = 1) :
    Y * (∑ j ∈ Finset.range (n / 2 + 1), (1 - Y) ^ j) = 1 := by
  have h0 : (1 - Y).coeff (evenEmpty n) = 0 := by
    change (if (∅ : Finset (Fin n)) = ∅ then (1 : R) else 0) - Y.coeff (evenEmpty n) = 0
    simp [hY]
  have hpow : (1 - Y) ^ (n / 2 + 1) = 0 := pow_eq_zero_of_scalar_zero h0
  have hgeom := geom_sum_mul (1 - Y) (n / 2 + 1)
  have h1 : (1 - (1 - Y)) * (∑ j ∈ Finset.range (n / 2 + 1), (1 - Y) ^ j) = 1 - (1 - Y) ^ (n / 2 + 1) := by
    calc (1 - (1 - Y)) * (∑ j ∈ Finset.range (n / 2 + 1), (1 - Y) ^ j)
        = -((∑ j ∈ Finset.range (n / 2 + 1), (1 - Y) ^ j) * ((1 - Y) - 1)) := by ring
      _ = -((1 - Y) ^ (n / 2 + 1) - 1) := by rw [hgeom]
      _ = 1 - (1 - Y) ^ (n / 2 + 1) := by ring
  rw [sub_sub_cancel, hpow, sub_zero] at h1
  exact h1

lemma coeff_pow_eq_zero_of_deg0_deg2_zero {n : ℕ} {R : Type*} [CommRing R]
    {x : EvenExt n R} (hx0 : x.coeff (evenEmpty n) = 0)
    (hx2 : ∀ I : EvenIndex n, I.val.card = 2 → x.coeff I = 0) :
    ∀ (m : ℕ), 1 ≤ m → ∀ I : EvenIndex n, I.val.card < 4 → (x ^ m).coeff I = 0 := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro I hI
    by_cases hm0 : m = 0
    · subst hm0
      rw [pow_one]
      rcases I.property with ⟨k, hk⟩
      have hklt : k < 2 := by omega
      interval_cases k
      · have hIe : I = evenEmpty n := Subtype.ext (Finset.card_eq_zero.mp (by omega))
        rw [hIe]; exact hx0
      · exact hx2 I (by omega)
    · rw [pow_succ, evenMul_coeff_eq]
      apply Finset.sum_eq_zero
      intro J hJ
      have hJI : J ⊆ I.val := Finset.mem_powerset.mp hJ
      by_cases hJev : Even J.card
      · have hJlt : J.card < 4 := lt_of_le_of_lt (Finset.card_le_card hJI) hI
        rw [evenCoeff_of_even (x ^ m) ⟨J, hJev⟩, ih (by omega) ⟨J, hJev⟩ hJlt, mul_zero, zero_mul]
      · rw [evenCoeff_of_not_even (x ^ m) hJev, mul_zero, zero_mul]

/-- Polynomial-form (denominator-free) cumulant construction on `EvenExt n R`. -/
noncomputable def yTil {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (s : EvenExt n R) : EvenExt n R :=
  expEven (-(degPart 1 s)) * scaleDeg (s.coeff (evenEmpty n)) s

noncomputable def YTil {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (s : EvenExt n R) : EvenExt n R :=
  1 + ∑ k ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2),
    (algebraMap ℂ R (k.factorial : ℂ)) • ((s.coeff (evenEmpty n)) ^ (k - 1) • degPart k (yTil s))

noncomputable def YTilInv {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (s : EvenExt n R) : EvenExt n R :=
  ∑ j ∈ Finset.range (n / 2 + 1), (1 - YTil s) ^ j

noncomputable def zTil {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (s : EvenExt n R) : EvenExt n R :=
  ∑ k ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2),
    (algebraMap ℂ R (k.factorial : ℂ)⁻¹) • degPart k (1 - YTilInv s)

/-- Unscaled cumulants over `ℂ` (valid on `s_∅ ≠ 0`). -/
noncomputable def yVal {n : ℕ} (s : EvenExt n ℂ) : EvenExt n ℂ :=
  expEven (-((s.coeff (evenEmpty n))⁻¹ • degPart 1 s)) * ((s.coeff (evenEmpty n))⁻¹ • s)

noncomputable def YVal {n : ℕ} (s : EvenExt n ℂ) : EvenExt n ℂ :=
  1 + ∑ k ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2),
    (k.factorial : ℂ) • degPart k (yVal s)

noncomputable def YValInv {n : ℕ} (s : EvenExt n ℂ) : EvenExt n ℂ :=
  ∑ j ∈ Finset.range (n / 2 + 1), (1 - YVal s) ^ j

noncomputable def zVal {n : ℕ} (s : EvenExt n ℂ) : EvenExt n ℂ :=
  ∑ k ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2),
    ((k.factorial : ℂ)⁻¹) • degPart k (1 - YValInv s)

lemma mapEvenExt_yTil {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (f : R →+* S)
    (hf : ∀ c : ℂ, f (algebraMap ℂ R c) = algebraMap ℂ S c) (s : EvenExt n R) :
    mapEvenExt f (yTil s) = yTil (mapEvenExt f s) := by
  unfold yTil
  rw [map_mul, mapEvenExt_expEven f hf, map_neg, mapEvenExt_degPart, mapEvenExt_scaleDeg]
  rfl

lemma mapEvenExt_YTil {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (f : R →+* S)
    (hf : ∀ c : ℂ, f (algebraMap ℂ R c) = algebraMap ℂ S c) (s : EvenExt n R) :
    mapEvenExt f (YTil s) = YTil (mapEvenExt f s) := by
  unfold YTil
  rw [map_add, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mapEvenExt_smul, mapEvenExt_smul, hf, map_pow, mapEvenExt_degPart, mapEvenExt_yTil f hf]
  rfl

lemma mapEvenExt_YTilInv {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (f : R →+* S)
    (hf : ∀ c : ℂ, f (algebraMap ℂ R c) = algebraMap ℂ S c) (s : EvenExt n R) :
    mapEvenExt f (YTilInv s) = YTilInv (mapEvenExt f s) := by
  unfold YTilInv
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_pow, map_sub, map_one, mapEvenExt_YTil f hf]

lemma mapEvenExt_zTil {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (f : R →+* S)
    (hf : ∀ c : ℂ, f (algebraMap ℂ R c) = algebraMap ℂ S c) (s : EvenExt n R) :
    mapEvenExt f (zTil s) = zTil (mapEvenExt f s) := by
  unfold zTil
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mapEvenExt_smul, hf, mapEvenExt_degPart, map_sub, map_one, mapEvenExt_YTilInv f hf]

lemma YTil_coeff_empty {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (s : EvenExt n R) :
    (YTil s).coeff (evenEmpty n) = 1 := by
  unfold YTil
  change (1 : EvenExt n R).coeff (evenEmpty n) + _ = 1
  rw [coeff_sum_evenExt]
  have hsum : ∑ k ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2),
      ((algebraMap ℂ R (k.factorial : ℂ)) • ((s.coeff (evenEmpty n)) ^ (k - 1) • degPart k (yTil s))).coeff (evenEmpty n) = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
    change (algebraMap ℂ R (k.factorial : ℂ)) *
      ((s.coeff (evenEmpty n)) ^ (k - 1) *
        (if (∅ : Finset (Fin n)).card = 2 * k then (yTil s).coeff (evenEmpty n) else 0)) = 0
    have hne : (∅ : Finset (Fin n)).card ≠ 2 * k := by simp; omega
    rw [if_neg hne, mul_zero, mul_zero]
  rw [hsum, add_zero]
  change (if (∅ : Finset (Fin n)) = ∅ then (1 : R) else 0) = 1; simp

lemma YTil_coeff_deg2 {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (s : EvenExt n R)
    (I : EvenIndex n) (hI : I.val.card = 2) : (YTil s).coeff I = 0 := by
  unfold YTil
  change (1 : EvenExt n R).coeff I + _ = 0
  have h1 : (1 : EvenExt n R).coeff I = 0 := by
    change (if I.val = ∅ then (1 : R) else 0) = 0
    have hne : I.val ≠ ∅ := fun h => by rw [h] at hI; simp at hI
    simp [hne]
  rw [h1, zero_add, coeff_sum_evenExt]
  apply Finset.sum_eq_zero; intro k hk
  have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
  change _ * (_ * (if I.val.card = 2 * k then _ else 0)) = 0
  have hne : I.val.card ≠ 2 * k := by omega
  simp [hne]

lemma YTil_mul_YTilInv {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (s : EvenExt n R) :
    YTil s * YTilInv s = 1 :=
  mul_geom_sum_eq_one (YTil_coeff_empty s)

lemma one_sub_YTilInv_coeff_lt4 {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (s : EvenExt n R)
    (I : EvenIndex n) (hI : I.val.card < 4) : (1 - YTilInv s).coeff I = 0 := by
  unfold YTilInv
  have hsplit : Finset.range (n / 2 + 1) = insert 0 ((Finset.range (n / 2 + 1)).filter (· ≥ 1)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
  rw [hsplit, Finset.sum_insert (by simp), pow_zero, sub_add_eq_sub_sub, sub_self, zero_sub]
  change -(∑ j ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 1), (1 - YTil s) ^ j).coeff I = 0
  rw [coeff_sum_evenExt]
  have hx0 : (1 - YTil s).coeff (evenEmpty n) = 0 := by
    change (if (∅ : Finset (Fin n)) = ∅ then (1 : R) else 0) - (YTil s).coeff (evenEmpty n) = 0
    simp [YTil_coeff_empty]
  have hx2 : ∀ J : EvenIndex n, J.val.card = 2 → (1 - YTil s).coeff J = 0 := by
    intro J hJ
    change (if J.val = ∅ then (1 : R) else 0) - (YTil s).coeff J = 0
    have hne : J.val ≠ ∅ := fun h => by rw [h] at hJ; simp at hJ
    simp [hne, YTil_coeff_deg2 s J hJ]
  have hsum : ∑ j ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 1), ((1 - YTil s) ^ j).coeff I = 0 := by
    apply Finset.sum_eq_zero; intro j hj
    exact coeff_pow_eq_zero_of_deg0_deg2_zero hx0 hx2 j (Finset.mem_filter.mp hj).2 I hI
  rw [hsum, neg_zero]

lemma zTil_coeff_eq {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (s : EvenExt n R)
    (I : EvenIndex n) :
    (zTil s).coeff I =
      if 4 ≤ I.val.card then
        algebraMap ℂ R ((I.val.card / 2).factorial : ℂ)⁻¹ * (1 - YTilInv s).coeff I
      else 0 := by
  unfold zTil
  rw [coeff_sum_evenExt]
  by_cases h4 : 4 ≤ I.val.card
  · simp only [h4, ↓reduceIte]
    have hle : I.val.card / 2 ≤ n / 2 := by
      have := Finset.card_le_univ I.val; simp [Fintype.card_fin] at this; omega
    have hmem : I.val.card / 2 ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2) := by
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_eq_single (I.val.card / 2)]
    · change algebraMap ℂ R ((I.val.card / 2).factorial : ℂ)⁻¹ *
        (if I.val.card = 2 * (I.val.card / 2) then (1 - YTilInv s).coeff I else 0) = _
      rcases I.property with ⟨k, hk⟩
      have hdiv : I.val.card = 2 * (I.val.card / 2) := by omega
      rw [if_pos hdiv]
    · intro k _ hk
      change algebraMap ℂ R (k.factorial : ℂ)⁻¹ *
        (if I.val.card = 2 * k then (1 - YTilInv s).coeff I else 0) = 0
      rcases I.property with ⟨m, hm⟩
      have hne : I.val.card ≠ 2 * k := by omega
      rw [if_neg hne, mul_zero]
    · intro h; exact absurd hmem h
  · simp only [h4, ↓reduceIte]
    apply Finset.sum_eq_zero; intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
    change algebraMap ℂ R (k.factorial : ℂ)⁻¹ *
      (if I.val.card = 2 * k then (1 - YTilInv s).coeff I else 0) = 0
    have hne : I.val.card ≠ 2 * k := by omega
    rw [if_neg hne, mul_zero]

lemma yTil_coeff_empty {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (s : EvenExt n R) :
    (yTil s).coeff (evenEmpty n) = s.coeff (evenEmpty n) := by
  unfold yTil
  rw [evenMul_coeff_eq]
  have hp : (evenEmpty n).val.powerset = {∅} := by simp [evenEmpty]
  rw [hp, Finset.sum_singleton]
  have hsdiff : (evenEmpty n).val \ ∅ = ∅ := by simp [evenEmpty]
  rw [hsdiff, wSign_empty_left, one_mul, evenCoeff_empty, evenCoeff_empty]
  have hneg : isDeg 1 (-(degPart 1 s)) := fun I hI => by
    change -(if I.val.card = 2 * 1 then s.coeff I else 0) = 0
    simp [show I.val.card ≠ 2 * 1 by omega]
  have hexp0 : (expEven (-(degPart 1 s))).coeff (evenEmpty n) = 1 := by
    have h1 := congrArg (fun x : EvenExt n R => x.coeff (evenEmpty n)) (degPart_expEven hneg 0)
    change (if (∅ : Finset (Fin n)).card = 2 * 0 then (expEven (-(degPart 1 s))).coeff (evenEmpty n) else 0) = _ at h1
    simp only [Finset.card_empty, Nat.mul_zero, ↓reduceIte, Nat.factorial_zero, Nat.cast_one,
      inv_one, map_one, pow_zero, one_smul] at h1
    rw [h1]
    change (if (∅ : Finset (Fin n)) = ∅ then (1 : R) else 0) = 1; simp
  rw [hexp0, one_mul, scaleDeg_coeff]
  simp [evenEmpty]

lemma yTil_coeff_deg2 {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] (s : EvenExt n R)
    (I : EvenIndex n) (hI : I.val.card = 2) : (yTil s).coeff I = 0 := by
  unfold yTil
  rw [evenMul_coeff_eq]
  have hne : I.val ≠ ∅ := fun h => by rw [h] at hI; simp at hI
  have hsub : ({∅, I.val} : Finset (Finset (Fin n))) ⊆ I.val.powerset := by
    intro J hJ; simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl
    · exact Finset.empty_mem_powerset _
    · exact Finset.mem_powerset_self _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne.symm]
    simp only [Finset.sdiff_empty, Finset.sdiff_self, wSign_empty_left, wSign_empty_right,
      one_mul, evenCoeff_of_even _ I, evenCoeff_empty]
    have hneg : isDeg 1 (-(degPart 1 s)) := fun J hJ => by
      change -(if J.val.card = 2 * 1 then s.coeff J else 0) = 0
      simp [show J.val.card ≠ 2 * 1 by omega]
    have hexp0 : (expEven (-(degPart 1 s))).coeff (evenEmpty n) = 1 := by
      have h1 := congrArg (fun x : EvenExt n R => x.coeff (evenEmpty n)) (degPart_expEven hneg 0)
      change (if (∅ : Finset (Fin n)).card = 2 * 0 then (expEven (-(degPart 1 s))).coeff (evenEmpty n) else 0) = _ at h1
      simp only [Finset.card_empty, Nat.mul_zero, ↓reduceIte, Nat.factorial_zero, Nat.cast_one,
        inv_one, map_one, pow_zero, one_smul] at h1
      rw [h1]
      change (if (∅ : Finset (Fin n)) = ∅ then (1 : R) else 0) = 1; simp
    have hexp2 : (expEven (-(degPart 1 s))).coeff I = -s.coeff I := by
      have h1 := congrArg (fun x : EvenExt n R => x.coeff I) (degPart_expEven hneg 1)
      change (if I.val.card = 2 * 1 then (expEven (-(degPart 1 s))).coeff I else 0) = _ at h1
      simp only [hI, Nat.mul_one, ↓reduceIte, Nat.factorial_one, Nat.cast_one, inv_one,
        map_one, pow_one, one_smul] at h1
      rw [h1]
      change -(if I.val.card = 2 * 1 then s.coeff I else 0) = -s.coeff I
      simp [hI]
    rw [hexp0, hexp2, scaleDeg_coeff, scaleDeg_coeff]
    have hdiv : I.val.card / 2 = 1 := by omega
    simp only [evenEmpty, Finset.card_empty, Nat.zero_div, pow_zero, one_mul, hdiv, pow_one]
    ring
  · intro J hJ hnot
    have hJM : J ⊆ I.val := Finset.mem_powerset.mp hJ
    have hJne0 : J ≠ ∅ := fun h => hnot (by simp [h])
    have hJneI : J ≠ I.val := fun h => hnot (by simp [h])
    have hlt : J.card < 2 := by
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hJM, hJneI⟩); omega
    have hpos : 0 < J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJne0)
    have hnot_ev : ¬ Even J.card := by intro ⟨k, hk⟩; omega
    rw [evenCoeff_of_not_even _ hnot_ev, mul_zero, zero_mul]

/-- Scaling relation between `yTil/YTil/YTilInv/zTil` and `yVal/YVal/YValInv/zVal` over `ℂ`. -/
lemma yTil_eq_scaleDeg_yVal {n : ℕ} {s : EvenExt n ℂ} (hs0 : s.coeff (evenEmpty n) ≠ 0) :
    yTil s = s.coeff (evenEmpty n) • scaleDeg (s.coeff (evenEmpty n)) (yVal s) := by
  unfold yTil yVal
  rw [map_mul, scaleDeg_smul, mul_smul_comm]
  have h1 : isDeg 1 (-((s.coeff (evenEmpty n))⁻¹ • degPart 1 s)) := fun I hI => by
    change -((s.coeff (evenEmpty n))⁻¹ * (if I.val.card = 2 * 1 then s.coeff I else 0)) = 0
    simp [show I.val.card ≠ 2 * 1 by omega]
  rw [scaleDeg_expEven _ _ h1]
  have h2 : s.coeff (evenEmpty n) • (-((s.coeff (evenEmpty n))⁻¹ • degPart 1 s)) = -(degPart 1 s) := by
    rw [smul_neg, smul_smul, mul_inv_cancel₀ hs0, one_smul]
  rw [h2, smul_smul, mul_inv_cancel₀ hs0, one_smul]

lemma YTil_eq_scaleDeg_YVal {n : ℕ} {s : EvenExt n ℂ} (hs0 : s.coeff (evenEmpty n) ≠ 0) :
    YTil s = scaleDeg ((s.coeff (evenEmpty n)) ^ 2) (YVal s) := by
  unfold YTil YVal
  rw [map_add, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
  rw [yTil_eq_scaleDeg_yVal hs0, degPart_smul, scaleDeg_smul, scaleDeg_degPart,
    show degPart k (scaleDeg (s.coeff (evenEmpty n)) (yVal s)) =
      (s.coeff (evenEmpty n)) ^ k • degPart k (yVal s) by
      apply EvenExt.ext; intro I
      change (if I.val.card = 2 * k then (s.coeff (evenEmpty n)) ^ (I.val.card / 2) * (yVal s).coeff I else 0) =
        (s.coeff (evenEmpty n)) ^ k * (if I.val.card = 2 * k then (yVal s).coeff I else 0)
      by_cases hI : I.val.card = 2 * k
      · have hdiv : I.val.card / 2 = k := by omega
        simp [hI, hdiv]
      · simp [hI]]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_smul]
  congr 1
  have hexp : k - 1 + (1 + k) = 2 * k := by omega
  calc (k.factorial : ℂ) * ((s.coeff (evenEmpty n)) ^ (k - 1) * (s.coeff (evenEmpty n) * (s.coeff (evenEmpty n)) ^ k))
      = (k.factorial : ℂ) * ((s.coeff (evenEmpty n)) ^ (k - 1) * ((s.coeff (evenEmpty n)) ^ 1 * (s.coeff (evenEmpty n)) ^ k)) := by ring
    _ = (k.factorial : ℂ) * (s.coeff (evenEmpty n)) ^ (k - 1 + (1 + k)) := by rw [← pow_add, ← pow_add]
    _ = (k.factorial : ℂ) * ((s.coeff (evenEmpty n)) ^ 2) ^ k := by rw [hexp, pow_mul]

lemma YTilInv_eq_scaleDeg_YValInv {n : ℕ} {s : EvenExt n ℂ} (hs0 : s.coeff (evenEmpty n) ≠ 0) :
    YTilInv s = scaleDeg ((s.coeff (evenEmpty n)) ^ 2) (YValInv s) := by
  unfold YTilInv YValInv
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_pow, map_sub, map_one, YTil_eq_scaleDeg_YVal hs0]

lemma zTil_eq_scaleDeg_zVal {n : ℕ} {s : EvenExt n ℂ} (hs0 : s.coeff (evenEmpty n) ≠ 0) :
    zTil s = scaleDeg ((s.coeff (evenEmpty n)) ^ 2) (zVal s) := by
  have hsub : 1 - YTilInv s = scaleDeg ((s.coeff (evenEmpty n)) ^ 2) (1 - YValInv s) := by
    rw [map_sub, map_one, YTilInv_eq_scaleDeg_YValInv hs0]
  unfold zTil zVal
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [scaleDeg_smul, hsub]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  apply EvenExt.ext; intro I
  change (if I.val.card = 2 * k then ((s.coeff (evenEmpty n)) ^ 2) ^ (I.val.card / 2) * (1 - YValInv s).coeff I else 0) =
    ((s.coeff (evenEmpty n)) ^ 2) ^ (I.val.card / 2) * (if I.val.card = 2 * k then (1 - YValInv s).coeff I else 0)
  split_ifs <;> ring

/-- Exact cumulant formula on a normalized honest secant `s = λ • expEven A + μ • expEven B` with `λ + μ = 1`. -/
lemma zVal_honest_secant {n : ℕ} {lam mu : ℂ} (hsum : lam + mu = 1)
    {A B : EvenExt n ℂ} (hA : isDeg 1 A) (hB : isDeg 1 B) :
    let s : EvenExt n ℂ := lam • expEven A + mu • expEven B
    let D : EvenExt n ℂ := A - B
    let a : ℂ := lam * mu
    let b : ℂ := mu - lam
    ∀ k : ℕ, 2 ≤ k →
      degPart k (zVal s) = (((k.factorial : ℂ)⁻¹ * a * b ^ (k - 2)) • D ^ k) := by
  intro s D a b
  have hD : isDeg 1 D := fun I hI => by change A.coeff I - B.coeff I = 0; rw [hA I hI, hB I hI, sub_zero]
  have hs0 : s.coeff (evenEmpty n) = 1 := by
    have hA0 : (expEven A).coeff (evenEmpty n) = 1 := by
      have h1 := congrArg (fun x : EvenExt n ℂ => x.coeff (evenEmpty n)) (degPart_expEven hA 0)
      change (if (∅ : Finset (Fin n)).card = 2 * 0 then (expEven A).coeff (evenEmpty n) else 0) = _ at h1
      simp only [Finset.card_empty, Nat.mul_zero, ↓reduceIte, Nat.factorial_zero, Nat.cast_one,
        inv_one, map_one, pow_zero, one_smul] at h1
      rw [h1]; change (if (∅ : Finset (Fin n)) = ∅ then (1 : ℂ) else 0) = 1; simp
    have hB0 : (expEven B).coeff (evenEmpty n) = 1 := by
      have h1 := congrArg (fun x : EvenExt n ℂ => x.coeff (evenEmpty n)) (degPart_expEven hB 0)
      change (if (∅ : Finset (Fin n)).card = 2 * 0 then (expEven B).coeff (evenEmpty n) else 0) = _ at h1
      simp only [Finset.card_empty, Nat.mul_zero, ↓reduceIte, Nat.factorial_zero, Nat.cast_one,
        inv_one, map_one, pow_zero, one_smul] at h1
      rw [h1]; change (if (∅ : Finset (Fin n)) = ∅ then (1 : ℂ) else 0) = 1; simp
    change lam * (expEven A).coeff (evenEmpty n) + mu * (expEven B).coeff (evenEmpty n) = 1
    rw [hA0, hB0]; linear_combination hsum
  have hs2 : degPart 1 s = lam • A + mu • B := by
    change degPart 1 (lam • expEven A + mu • expEven B) = _
    rw [degPart_add, degPart_smul, degPart_smul, degPart_expEven hA 1, degPart_expEven hB 1]
    simp
  have hy : yVal s = lam • expEven (mu • D) + mu • expEven ((-lam) • D) := by
    unfold yVal
    rw [hs0, inv_one, one_smul, one_smul, hs2]
    have hneg : isDeg 1 (-(lam • A + mu • B)) := fun I hI => by
      change -(lam * A.coeff I + mu * B.coeff I) = 0; rw [hA I hI, hB I hI]; ring
    change expEven (-(lam • A + mu • B)) * (lam • expEven A + mu • expEven B) = _
    rw [mul_add, mul_smul_comm, mul_smul_comm, ← expEven_add hneg hA, ← expEven_add hneg hB]
    have h1 : -(lam • A + mu • B) + A = mu • D := by
      apply EvenExt.ext; intro I
      change -(lam * A.coeff I + mu * B.coeff I) + A.coeff I = mu * (A.coeff I - B.coeff I)
      linear_combination A.coeff I * (-hsum)
    have h2 : -(lam • A + mu • B) + B = (-lam) • D := by
      apply EvenExt.ext; intro I
      change -(lam * A.coeff I + mu * B.coeff I) + B.coeff I = (-lam) * (A.coeff I - B.coeff I)
      linear_combination B.coeff I * (-hsum)
    rw [h1, h2]
  have hY : YVal s = lam • (∑ k ∈ Finset.range (n / 2 + 1), (mu • D) ^ k) +
      mu • (∑ k ∈ Finset.range (n / 2 + 1), ((-lam) • D) ^ k) := by
    unfold YVal
    rw [hy]
    have hmuD : isDeg 1 (mu • D) := fun I hI => by change mu * D.coeff I = 0; rw [hD I hI, mul_zero]
    have hlamD : isDeg 1 ((-lam) • D) := fun I hI => by change (-lam) * D.coeff I = 0; rw [hD I hI, mul_zero]
    have hterm : ∀ k ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2),
        (k.factorial : ℂ) • degPart k (lam • expEven (mu • D) + mu • expEven ((-lam) • D)) =
        lam • (mu • D) ^ k + mu • ((-lam) • D) ^ k := by
      intro k _
      rw [degPart_add, degPart_smul, degPart_smul, degPart_expEven hmuD k, degPart_expEven hlamD k]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_add, smul_smul]
      have hf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hc1 : (k.factorial : ℂ) * (lam * (k.factorial : ℂ)⁻¹) = lam := by field_simp [hf]
      have hc2 : (k.factorial : ℂ) * (mu * (k.factorial : ℂ)⁻¹) = mu := by field_simp [hf]
      rw [hc1, hc2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
    by_cases hn : 1 ≤ n / 2
    · have hsum_split : ∀ X : EvenExt n ℂ,
          ∑ k ∈ Finset.range (n / 2 + 1), X ^ k =
            1 + X + ∑ k ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2), X ^ k := by
        intro X
        have hsplit : Finset.range (n / 2 + 1) =
            insert 0 (insert 1 ((Finset.range (n / 2 + 1)).filter (· ≥ 2))) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
        conv_lhs => rw [hsplit]
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), pow_zero, pow_one, add_assoc]
      rw [hsum_split (mu • D), hsum_split ((-lam) • D), smul_add, smul_add, smul_add, smul_add]
      have h0 : lam • (1 : EvenExt n ℂ) + mu • (1 : EvenExt n ℂ) = 1 := by
        rw [← add_smul, hsum, one_smul]
      have h1 : lam • (mu • D) + mu • ((-lam) • D) = 0 := by
        rw [smul_smul, smul_smul, ← add_smul]; ring_nf; simp
      calc 1 + (lam • ∑ x ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2), (mu • D) ^ x +
              mu • ∑ x ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2), ((-lam) • D) ^ x)
          = (lam • (1 : EvenExt n ℂ) + mu • (1 : EvenExt n ℂ)) + (lam • (mu • D) + mu • ((-lam) • D)) +
              (lam • ∑ x ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2), (mu • D) ^ x +
              mu • ∑ x ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2), ((-lam) • D) ^ x) := by rw [h0, h1, add_zero]
        _ = _ := by abel
    · have hn0 : n / 2 = 0 := by omega
      have hfilt : (Finset.range (n / 2 + 1)).filter (· ≥ 2) = ∅ := by rw [hn0]; decide
      rw [hfilt, hn0, Finset.sum_empty, Finset.sum_empty, smul_zero, smul_zero, add_zero, add_zero]
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, ← add_smul, hsum, one_smul]
  have hY0 : (YVal s).coeff (evenEmpty n) = 1 := by
    unfold YVal
    change (1 : EvenExt n ℂ).coeff (evenEmpty n) + _ = 1
    rw [coeff_sum_evenExt]
    have hsum0 : ∑ k ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2),
        ((k.factorial : ℂ) • degPart k (yVal s)).coeff (evenEmpty n) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      change (k.factorial : ℂ) * (if (∅ : Finset (Fin n)).card = 2 * k then (yVal s).coeff (evenEmpty n) else 0) = 0
      have hne : (∅ : Finset (Fin n)).card ≠ 2 * k := by simp; omega
      rw [if_neg hne, mul_zero]
    rw [hsum0, add_zero]
    change (if (∅ : Finset (Fin n)) = ∅ then (1 : ℂ) else 0) = 1; simp
  have hYinv : YVal s * YValInv s = 1 := mul_geom_sum_eq_one hY0
  have hmu_inv : (1 - mu • D) * (∑ k ∈ Finset.range (n / 2 + 1), (mu • D) ^ k) = 1 := by
    have h0 : (1 - mu • D).coeff (evenEmpty n) = 1 := by
      change (if (∅ : Finset (Fin n)) = ∅ then (1 : ℂ) else 0) - mu * D.coeff (evenEmpty n) = 1
      rw [hD (evenEmpty n) (by simp [evenEmpty])]; simp
    have := mul_geom_sum_eq_one h0
    simpa [sub_sub_cancel] using this
  have hlam_inv : (1 + lam • D) * (∑ k ∈ Finset.range (n / 2 + 1), ((-lam) • D) ^ k) = 1 := by
    have h0 : (1 + lam • D).coeff (evenEmpty n) = 1 := by
      change (if (∅ : Finset (Fin n)) = ∅ then (1 : ℂ) else 0) + lam * D.coeff (evenEmpty n) = 1
      rw [hD (evenEmpty n) (by simp [evenEmpty])]; simp
    have := mul_geom_sum_eq_one h0
    have heq : 1 - (1 + lam • D) = (-lam) • D := by
      rw [neg_smul]; abel
    rwa [heq] at this
  have hb_inv : (1 - b • D) * (∑ k ∈ Finset.range (n / 2 + 1), (b • D) ^ k) = 1 := by
    have h0 : (1 - b • D).coeff (evenEmpty n) = 1 := by
      change (if (∅ : Finset (Fin n)) = ∅ then (1 : ℂ) else 0) - b * D.coeff (evenEmpty n) = 1
      rw [hD (evenEmpty n) (by simp [evenEmpty])]; simp
    have := mul_geom_sum_eq_one h0
    simpa [sub_sub_cancel] using this
  have hfac : (1 - mu • D) * (1 + lam • D) = 1 - b • D - a • D ^ 2 := by
    have h1 : (1 - mu • D) * (1 + lam • D) = 1 + (lam - mu) • D - (lam * mu) • D ^ 2 := by
      rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        smul_smul, ← pow_two, sub_smul]
      have hcomm : mu * lam = lam * mu := mul_comm mu lam
      rw [hcomm]; abel
    rw [h1]
    have hbm : lam - mu = -b := by dsimp only [b]; ring
    rw [hbm, neg_smul]; abel
  have hkey : (1 - b • D - a • D ^ 2) * YVal s = 1 - b • D := by
    rw [← hfac, hY, mul_add, mul_smul_comm, mul_smul_comm]
    have h1 : (1 - mu • D) * (1 + lam • D) * (∑ k ∈ Finset.range (n / 2 + 1), (mu • D) ^ k) =
        1 + lam • D := by
      calc (1 - mu • D) * (1 + lam • D) * (∑ k ∈ Finset.range (n / 2 + 1), (mu • D) ^ k)
          = (1 + lam • D) * ((1 - mu • D) * (∑ k ∈ Finset.range (n / 2 + 1), (mu • D) ^ k)) := by ring
        _ = 1 + lam • D := by rw [hmu_inv, mul_one]
    have h2 : (1 - mu • D) * (1 + lam • D) * (∑ k ∈ Finset.range (n / 2 + 1), ((-lam) • D) ^ k) =
        1 - mu • D := by
      rw [mul_assoc, hlam_inv, mul_one]
    rw [h1, h2]
    apply EvenExt.ext; intro I
    change lam * ((1 : EvenExt n ℂ).coeff I + lam * D.coeff I) +
        mu * ((1 : EvenExt n ℂ).coeff I - mu * D.coeff I) =
      (1 : EvenExt n ℂ).coeff I - b * D.coeff I
    dsimp only [b]
    linear_combination ((1 : EvenExt n ℂ).coeff I + (lam - mu) * D.coeff I) * hsum
  have h1sub : 1 - YValInv s = (a • D ^ 2) * (∑ m ∈ Finset.range (n / 2 + 1), (b • D) ^ m) := by
    have hmul : (1 - b • D) * (1 - YValInv s) = a • D ^ 2 := by
      have h1 : (1 - b • D - a • D ^ 2) * (YVal s * YValInv s) = (1 - b • D) * YValInv s := by
        rw [← mul_assoc, hkey]
      rw [hYinv, mul_one] at h1
      calc (1 - b • D) * (1 - YValInv s)
          = (1 - b • D) - (1 - b • D) * YValInv s := by ring
        _ = (1 - b • D) - (1 - b • D - a • D ^ 2) := by rw [← h1]
        _ = a • D ^ 2 := by abel
    calc 1 - YValInv s
        = (∑ m ∈ Finset.range (n / 2 + 1), (b • D) ^ m) * ((1 - b • D) * (1 - YValInv s)) := by
          rw [← mul_assoc, mul_comm (∑ m ∈ Finset.range (n / 2 + 1), (b • D) ^ m), hb_inv, one_mul]
      _ = (a • D ^ 2) * (∑ m ∈ Finset.range (n / 2 + 1), (b • D) ^ m) := by rw [hmul, mul_comm]
  intro k hk2
  unfold zVal
  rw [degPart_sum]
  by_cases hkn : k ≤ n / 2
  · have hmem : k ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2) := by
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_eq_single k]
    · rw [degPart_smul]
      have hdeg_idem : degPart k (degPart k (1 - YValInv s)) = degPart k (1 - YValInv s) := by
        apply EvenExt.ext; intro I
        change (if I.val.card = 2 * k then
          (if I.val.card = 2 * k then (1 - YValInv s).coeff I else 0) else 0) =
          if I.val.card = 2 * k then (1 - YValInv s).coeff I else 0
        split_ifs <;> rfl
      rw [hdeg_idem, h1sub, Finset.mul_sum, degPart_sum]
      have hmem2 : k - 2 ∈ Finset.range (n / 2 + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (k - 2)]
      · rw [smul_pow, smul_mul_assoc, mul_smul_comm, ← pow_add, show 2 + (k - 2) = k by omega]
        rw [degPart_smul, degPart_smul, degPart_of_isDeg (by simpa using isDeg_pow hD k), if_pos rfl]
        rw [smul_smul, smul_smul]
      · intro m _ hm
        rw [smul_pow, smul_mul_assoc, mul_smul_comm, ← pow_add, degPart_smul, degPart_smul,
          degPart_of_isDeg (by simpa using isDeg_pow hD (2 + m)), if_neg (by omega), smul_zero, smul_zero]
      · intro h; exact absurd hmem2 h
    · intro j _ hj
      rw [degPart_smul, degPart_of_isDeg (degPart_isDeg j _), if_neg (Ne.symm hj), smul_zero]
    · intro h; exact absurd hmem h
  · have hzero : D ^ k = 0 := isDeg_deg2_pow_zero hD (by omega)
    rw [hzero, smul_zero]
    apply Finset.sum_eq_zero; intro j hj
    have hjlt : j < n / 2 + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rw [degPart_smul, degPart_of_isDeg (degPart_isDeg j _), if_neg (by omega), smul_zero]

/-- Signed coordinate flip on `EvenExt n R` corresponding to `symFlipSet K.val K.property`. -/
noncomputable def flipEvenExt {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (K : EvenIndex n) (x : EvenExt n R) : EvenExt n R :=
  ⟨fun J => algebraMap ℂ R (flipSetSign K.val J.val) *
    x.coeff ⟨symmDiff K.val J.val, even_symmDiff K.property J.property⟩⟩

lemma mapEvenExt_flipEvenExt {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (f : R →+* S)
    (hf : ∀ c : ℂ, f (algebraMap ℂ R c) = algebraMap ℂ S c)
    (K : EvenIndex n) (x : EvenExt n R) :
    mapEvenExt f (flipEvenExt K x) = flipEvenExt K (mapEvenExt f x) := by
  apply EvenExt.ext; intro J
  change f (algebraMap ℂ R (flipSetSign K.val J.val) *
    x.coeff ⟨symmDiff K.val J.val, even_symmDiff K.property J.property⟩) = _
  rw [map_mul, hf]
  rfl

lemma flipEvenExt_eq_symFlipSet {n : ℕ} (K : EvenIndex n) (s : HalfSpin n) :
    (flipEvenExt K (⟨s⟩ : EvenExt n ℂ)).coeff = (symFlipSet K.val K.property).halfEquiv s := by
  funext J
  change flipSetSign K.val J.val * s ⟨symmDiff K.val J.val, even_symmDiff K.property J.property⟩ =
    (symFlipSet K.val K.property).act (extOf s) J.val
  rw [symFlipSet_act_apply]
  congr 1
  unfold extOf coefficient
  simp [even_symmDiff K.property J.property]

/-- Every pure spinor `p ∈ pureCone n` (even with `p_∅ = 0`) satisfies the graph identities
    `j! * p_∅^(j-1) * p_J = ((degPart 1 p)^j)_J` for `|J| = 2j ≥ 2`. -/
lemma pureCone_graph_eq {n : ℕ} {p : HalfSpin n} (hp : p ∈ pureCone n)
    (J : EvenIndex n) {j : ℕ} (hJ : J.val.card = 2 * j) (hj : 1 ≤ j) :
    (j.factorial : ℂ) * (p (evenEmpty n)) ^ (j - 1) * p J =
      ((degPart 1 (⟨p⟩ : EvenExt n ℂ)) ^ j).coeff J := by
  let XEven : EvenExt n (MvPolynomial (EvenIndex n) ℂ) := ⟨fun I => MvPolynomial.X I⟩
  let Q : MvPolynomial (EvenIndex n) ℂ :=
    MvPolynomial.C (j.factorial : ℂ) * (MvPolynomial.X (evenEmpty n)) ^ (j - 1) * MvPolynomial.X J -
      ((degPart 1 XEven) ^ j).coeff J
  have hevalQ : ∀ x : HalfSpin n, MvPolynomial.eval x Q =
      (j.factorial : ℂ) * (x (evenEmpty n)) ^ (j - 1) * x J -
      ((degPart 1 (⟨x⟩ : EvenExt n ℂ)) ^ j).coeff J := by
    intro x
    have hpow : MvPolynomial.eval x (((degPart 1 XEven) ^ j).coeff J) =
        ((degPart 1 (⟨x⟩ : EvenExt n ℂ)) ^ j).coeff J := by
      change (mapEvenExt (MvPolynomial.eval x) ((degPart 1 XEven) ^ j)).coeff J = _
      rw [map_pow, mapEvenExt_degPart]
      have hX : mapEvenExt (MvPolynomial.eval x) XEven = ⟨x⟩ := by
        apply EvenExt.ext; intro I; exact MvPolynomial.eval_X I
      rw [hX]
    simp only [Q, map_sub, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, hpow]
  have hQ_nonzero : ∀ x : HalfSpin n, x ∈ pureCone n → x (evenEmpty n) ≠ 0 →
      MvPolynomial.eval x Q = 0 := by
    intro x hx hx0
    rw [hevalQ]
    let A : EvenExt n ℂ := (x (evenEmpty n))⁻¹ • degPart 1 (⟨x⟩ : EvenExt n ℂ)
    have hA : isDeg 1 A := fun I hI => by
      change (x (evenEmpty n))⁻¹ * (degPart 1 ⟨x⟩).coeff I = 0
      rw [degPart_isDeg 1 ⟨x⟩ I hI, mul_zero]
    have hxeq : (⟨x⟩ : EvenExt n ℂ) = x (evenEmpty n) • expEven A := pureCone_bigCell hx hx0
    have hdegJ := congrArg (fun u : EvenExt n ℂ => u.coeff J) (congrArg (degPart j) hxeq)
    rw [degPart_smul, degPart_expEven hA j] at hdegJ
    simp only [degPart, hJ, ↓reduceIte, Algebra.algebraMap_self, RingHom.id_apply] at hdegJ
    change x J = x (evenEmpty n) * ((j.factorial : ℂ)⁻¹ * (A ^ j).coeff J) at hdegJ
    dsimp only [A] at hdegJ
    rw [smul_pow] at hdegJ
    change x J = x (evenEmpty n) * ((j.factorial : ℂ)⁻¹ *
      (((x (evenEmpty n))⁻¹) ^ j * ((degPart 1 (⟨x⟩ : EvenExt n ℂ)) ^ j).coeff J)) at hdegJ
    rw [hdegJ]
    have hf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hpow_eq : (x (evenEmpty n)) ^ (j - 1) * x (evenEmpty n) = (x (evenEmpty n)) ^ j := by
      rw [← pow_succ, Nat.sub_add_cancel hj]
    have hpow_inv : (x (evenEmpty n)) ^ j * ((x (evenEmpty n))⁻¹) ^ j = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
    calc (j.factorial : ℂ) * (x (evenEmpty n)) ^ (j - 1) *
          (x (evenEmpty n) * ((j.factorial : ℂ)⁻¹ *
            ((x (evenEmpty n))⁻¹ ^ j * ((degPart 1 ⟨x⟩) ^ j).coeff J))) -
          ((degPart 1 ⟨x⟩) ^ j).coeff J
        = ((j.factorial : ℂ) * (j.factorial : ℂ)⁻¹) *
          (((x (evenEmpty n)) ^ (j - 1) * x (evenEmpty n)) * (x (evenEmpty n))⁻¹ ^ j) *
          ((degPart 1 ⟨x⟩) ^ j).coeff J - ((degPart 1 ⟨x⟩) ^ j).coeff J := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hf, hpow_eq, hpow_inv]; ring
  suffices hQp : MvPolynomial.eval p Q = 0 by
    rw [hevalQ] at hQp; exact sub_eq_zero.mp hQp
  by_cases hp0 : p = 0
  · subst hp0
    rw [hevalQ]
    have hdeg0 : degPart 1 (⟨(0 : HalfSpin n)⟩ : EvenExt n ℂ) = 0 := by
      apply EvenExt.ext; intro I; simp [degPart]; rfl
    rw [hdeg0, zero_pow (by omega : j ≠ 0)]
    change (j.factorial : ℂ) * (0 : ℂ) ^ (j - 1) * 0 - 0 = 0; ring
  · obtain ⟨F, hF0, hFpoly, ⟨r, hr_ne, hr_eval⟩⟩ := exists_poly_sym_nonzero_empty p hp0
    obtain ⟨q, hq_eval⟩ := exists_mvPoly_eval_polyCurve
      (fun t => (F t).halfEquiv p) (fun I => hFpoly p I) Q
    have hq0 : q = 0 := poly_eq_zero_of_mul_ne_zero_imp hr_ne <| by
      intro t ht
      rw [hr_eval] at ht
      rw [hq_eval]
      exact hQ_nonzero _ (((F t).mem_pureCone_iff p).mpr hp) ht
    have := hq_eval 0
    rw [hq0, Polynomial.eval_zero, hF0] at this
    exact this.symm

lemma supp_subset_mul {n : ℕ} {R : Type*} [CommRing R] {K : Finset (Fin n)}
    {x y : EvenExt n R}
    (hx : ∀ I : EvenIndex n, ¬ I.val ⊆ K → x.coeff I = 0)
    (hy : ∀ I : EvenIndex n, ¬ I.val ⊆ K → y.coeff I = 0) :
    ∀ M : EvenIndex n, ¬ M.val ⊆ K → (x * y).coeff M = 0 := by
  intro M hM
  rw [evenMul_coeff_eq]
  apply Finset.sum_eq_zero; intro I hI
  have hIM : I ⊆ M.val := Finset.mem_powerset.mp hI
  by_cases hIev : Even I.card
  · by_cases hIK : I ⊆ K
    · have hdiff_not : ¬ M.val \ I ⊆ K := by
        intro hsub
        apply hM
        intro a ha
        by_cases haI : a ∈ I
        · exact hIK haI
        · exact hsub (Finset.mem_sdiff.mpr ⟨ha, haI⟩)
      have hdev : Even (M.val \ I).card := even_sdiff hIM M.property hIev
      rw [evenCoeff_of_even y ⟨M.val \ I, hdev⟩, hy ⟨M.val \ I, hdev⟩ hdiff_not, mul_zero]
    · rw [evenCoeff_of_even x ⟨I, hIev⟩, hx ⟨I, hIev⟩ hIK, mul_zero, zero_mul]
  · rw [evenCoeff_of_not_even x hIev, mul_zero, zero_mul]

lemma supp_subset_pow {n : ℕ} {R : Type*} [CommRing R] {K : Finset (Fin n)}
    {x : EvenExt n R} (hx : ∀ I : EvenIndex n, ¬ I.val ⊆ K → x.coeff I = 0) :
    ∀ (m : ℕ), 1 ≤ m → ∀ M : EvenIndex n, ¬ M.val ⊆ K → (x ^ m).coeff M = 0 := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simpa using hx
    · rw [pow_succ]; exact supp_subset_mul (ih (by omega)) hx

/-- The generic coordinate element `XEven` in `EvenExt n (MvPolynomial (EvenIndex n) ℂ)`. -/
noncomputable def XEven (n : ℕ) : EvenExt n (MvPolynomial (EvenIndex n) ℂ) :=
  ⟨fun I => MvPolynomial.X I⟩

noncomputable def zFlipPoly {n : ℕ} (K : EvenIndex n) :
    EvenExt n (MvPolynomial (EvenIndex n) ℂ) :=
  flipEvenExt K (zTil (XEven n))

noncomputable def rTilPoly {n : ℕ} (K : EvenIndex n) : MvPolynomial (EvenIndex n) ℂ :=
  (zFlipPoly K).coeff (evenEmpty n)

noncomputable def hTilPoly {n : ℕ} (K : EvenIndex n) :
    EvenExt n (MvPolynomial (EvenIndex n) ℂ) :=
  degPart 1 (zFlipPoly K)

noncomputable def graphPoly {n : ℕ} (K J : EvenIndex n) : MvPolynomial (EvenIndex n) ℂ :=
  MvPolynomial.C ((J.val.card / 2).factorial : ℂ) *
    (rTilPoly K) ^ (J.val.card / 2 - 1) * (zFlipPoly K).coeff J -
    ((hTilPoly K) ^ (J.val.card / 2)).coeff J

lemma eval_XEven {n : ℕ} (s : HalfSpin n) :
    mapEvenExt (MvPolynomial.eval s) (XEven n) = ⟨s⟩ := by
  apply EvenExt.ext; intro I; exact MvPolynomial.eval_X I

lemma eval_zFlipPoly {n : ℕ} (K : EvenIndex n) (s : HalfSpin n) :
    mapEvenExt (MvPolynomial.eval s) (zFlipPoly K) = flipEvenExt K (zTil (⟨s⟩ : EvenExt n ℂ)) := by
  unfold zFlipPoly
  have hC : ∀ c : ℂ, MvPolynomial.eval s (algebraMap ℂ (MvPolynomial (EvenIndex n) ℂ) c) =
      algebraMap ℂ ℂ c := fun c => by simp
  rw [mapEvenExt_flipEvenExt _ hC, mapEvenExt_zTil _ hC, eval_XEven]

lemma eval_graphPoly {n : ℕ} (K J : EvenIndex n) (s : HalfSpin n) :
    MvPolynomial.eval s (graphPoly K J) =
      ((J.val.card / 2).factorial : ℂ) *
        ((flipEvenExt K (zTil (⟨s⟩ : EvenExt n ℂ))).coeff (evenEmpty n)) ^ (J.val.card / 2 - 1) *
        (flipEvenExt K (zTil (⟨s⟩ : EvenExt n ℂ))).coeff J -
      ((degPart 1 (flipEvenExt K (zTil (⟨s⟩ : EvenExt n ℂ)))) ^ (J.val.card / 2)).coeff J := by
  unfold graphPoly rTilPoly hTilPoly
  have h1 : MvPolynomial.eval s ((zFlipPoly K).coeff (evenEmpty n)) =
      (flipEvenExt K (zTil (⟨s⟩ : EvenExt n ℂ))).coeff (evenEmpty n) := by
    change (mapEvenExt (MvPolynomial.eval s) (zFlipPoly K)).coeff (evenEmpty n) = _
    rw [eval_zFlipPoly]
  have h2 : MvPolynomial.eval s ((zFlipPoly K).coeff J) =
      (flipEvenExt K (zTil (⟨s⟩ : EvenExt n ℂ))).coeff J := by
    change (mapEvenExt (MvPolynomial.eval s) (zFlipPoly K)).coeff J = _
    rw [eval_zFlipPoly]
  have h3 : MvPolynomial.eval s (((degPart 1 (zFlipPoly K)) ^ (J.val.card / 2)).coeff J) =
      ((degPart 1 (flipEvenExt K (zTil (⟨s⟩ : EvenExt n ℂ)))) ^ (J.val.card / 2)).coeff J := by
    change (mapEvenExt (MvPolynomial.eval s) ((degPart 1 (zFlipPoly K)) ^ (J.val.card / 2))).coeff J = _
    rw [map_pow, mapEvenExt_degPart, eval_zFlipPoly]
  simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_C, h1, h2, h3]

/-- Every projected pure-spinor graph polynomial `graphPoly K J` (`|K| ≥ 6`, `|J| ≥ 2`, `|K △ J| ≥ 4`)
    vanishes identically on `secantCone n`. -/
lemma graphPoly_vanishes_on_secantCone {n : ℕ} (K J : EvenIndex n)
    (hK : 6 ≤ K.val.card) (hJ2 : 2 ≤ J.val.card) (hKJ : 4 ≤ (symmDiff K.val J.val).card) :
    ∀ s ∈ secantCone n, MvPolynomial.eval s (graphPoly K J) = 0 := by
  apply eval_zero_on_secantCone_of_generic
  intro a b ha hb ha0 hb0 hab0
  rw [eval_graphPoly]
  let A : EvenExt n ℂ := (a (evenEmpty n))⁻¹ • degPart 1 (⟨a⟩ : EvenExt n ℂ)
  have hA : isDeg 1 A := fun I hI => by
    change (a (evenEmpty n))⁻¹ * (degPart 1 ⟨a⟩).coeff I = 0
    rw [degPart_isDeg 1 ⟨a⟩ I hI, mul_zero]
  have ha_eq : (⟨a⟩ : EvenExt n ℂ) = a (evenEmpty n) • expEven A := pureCone_bigCell ha ha0
  let B : EvenExt n ℂ := (b (evenEmpty n))⁻¹ • degPart 1 (⟨b⟩ : EvenExt n ℂ)
  have hB : isDeg 1 B := fun I hI => by
    change (b (evenEmpty n))⁻¹ * (degPart 1 ⟨b⟩).coeff I = 0
    rw [degPart_isDeg 1 ⟨b⟩ I hI, mul_zero]
  have hb_eq : (⟨b⟩ : EvenExt n ℂ) = b (evenEmpty n) • expEven B := pureCone_bigCell hb hb0
  let s0 : ℂ := (a + b) (evenEmpty n)
  have hs0_eq : s0 = a (evenEmpty n) + b (evenEmpty n) := rfl
  let lam : ℂ := a (evenEmpty n) / s0
  let mu : ℂ := b (evenEmpty n) / s0
  have hsum : lam + mu = 1 := by
    dsimp only [lam, mu]; rw [← add_div, ← hs0_eq, div_self hab0]
  let snorm : EvenExt n ℂ := lam • expEven A + mu • expEven B
  have hsnorm_eq : snorm = s0⁻¹ • (⟨a + b⟩ : EvenExt n ℂ) := by
    apply EvenExt.ext; intro I
    have haI := congrArg (fun x : EvenExt n ℂ => x.coeff I) ha_eq
    have hbI := congrArg (fun x : EvenExt n ℂ => x.coeff I) hb_eq
    change lam * (expEven A).coeff I + mu * (expEven B).coeff I = s0⁻¹ * (a I + b I)
    change a I = a (evenEmpty n) * (expEven A).coeff I at haI
    change b I = b (evenEmpty n) * (expEven B).coeff I at hbI
    rw [haI, hbI]
    dsimp only [lam, mu]; field_simp [hab0]
  have hzVal_eq : zVal (⟨a + b⟩ : EvenExt n ℂ) = zVal snorm := by
    have hsn0 : snorm.coeff (evenEmpty n) = 1 := by
      rw [hsnorm_eq]; change s0⁻¹ * s0 = 1; exact inv_mul_cancel₀ hab0
    have hy_eq : yVal (⟨a + b⟩ : EvenExt n ℂ) = yVal snorm := by
      unfold yVal
      rw [hsn0, inv_one, one_smul, one_smul, hsnorm_eq, degPart_smul]
    unfold zVal YValInv YVal
    rw [hy_eq]
  let D : EvenExt n ℂ := A - B
  have hD : isDeg 1 D := fun I hI => by change A.coeff I - B.coeff I = 0; rw [hA I hI, hB I hI, sub_zero]
  let aC : ℂ := lam * mu
  let bC : ℂ := mu - lam
  have hzVal_deg := zVal_honest_secant hsum hA hB
  rcases J.property with ⟨j, hj_card⟩
  have hjdiv : J.val.card / 2 = j := by omega
  have hj1 : 1 ≤ j := by omega
  have hzTil_eq : zTil (⟨a + b⟩ : EvenExt n ℂ) = scaleDeg (s0 ^ 2) (zVal snorm) := by
    rw [zTil_eq_scaleDeg_zVal hab0, hzVal_eq]
  by_cases hbC : bC = 0
  · -- Balanced case `bC = 0`: `zTil` vanishes in all degrees ≥ 6!
    have hzTil_ge6 : ∀ I : EvenIndex n, 6 ≤ I.val.card → (zTil (⟨a + b⟩ : EvenExt n ℂ)).coeff I = 0 := by
      intro I hI
      rw [hzTil_eq, scaleDeg_coeff]
      rcases I.property with ⟨k, hk⟩
      have hk3 : 3 ≤ k := by omega
      have hdeg := congrArg (fun x : EvenExt n ℂ => x.coeff I) (hzVal_deg k (by omega))
      simp only [degPart, show I.val.card = 2 * k by omega, ↓reduceIte] at hdeg
      rw [hdeg]
      have hpow0 : bC ^ (k - 2) = 0 := by rw [hbC, zero_pow (by omega)]
      change (s0 ^ 2) ^ (I.val.card / 2) * (((k.factorial : ℂ)⁻¹ * aC * bC ^ (k - 2)) * (D ^ k).coeff I) = 0
      rw [hpow0]; ring
    have hr0 : (flipEvenExt K (zTil (⟨a + b⟩ : EvenExt n ℂ))).coeff (evenEmpty n) = 0 := by
      change flipSetSign K.val ∅ * (zTil (⟨a + b⟩ : EvenExt n ℂ)).coeff ⟨symmDiff K.val ∅, _⟩ = 0
      have hsd : symmDiff K.val ∅ = K.val := by ext x; simp [Finset.mem_symmDiff]
      have h6 : 6 ≤ (⟨symmDiff K.val ∅, even_symmDiff K.property Even.zero⟩ : EvenIndex n).val.card := by
        dsimp only; rw [hsd]; exact hK
      rw [hzTil_ge6 _ h6, mul_zero]
    by_cases hj_eq1 : j = 1
    · rw [hjdiv, hj_eq1]
      simp only [Nat.factorial_one, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul, pow_one]
      change (flipEvenExt K (zTil (⟨a + b⟩ : EvenExt n ℂ))).coeff J -
        (if J.val.card = 2 * 1 then (flipEvenExt K (zTil (⟨a + b⟩ : EvenExt n ℂ))).coeff J else 0) = 0
      simp [show J.val.card = 2 * 1 by omega]
    · have hj2 : 2 ≤ j := by omega
      rw [hjdiv, hr0, zero_pow (by omega), mul_zero, zero_mul, zero_sub]
      -- Show `((degPart 1 (flipEvenExt K (zTil ...))) ^ j).coeff J = 0`
      by_cases hK6 : K.val.card = 6
      · have hsupp : ∀ I : EvenIndex n, ¬ I.val ⊆ K.val →
            (degPart 1 (flipEvenExt K (zTil (⟨a + b⟩ : EvenExt n ℂ)))).coeff I = 0 := by
          intro I hnot
          change (if I.val.card = 2 * 1 then flipSetSign K.val I.val *
            (zTil (⟨a + b⟩ : EvenExt n ℂ)).coeff ⟨symmDiff K.val I.val, _⟩ else 0) = 0
          by_cases hI2 : I.val.card = 2
          · simp only [hI2, Nat.mul_one, ↓reduceIte]
            have hlt : (K.val ∩ I.val).card < 2 := by
              have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := K.val) (s₂ := I.val))
              by_contra hge
              have heq : (K.val ∩ I.val).card = I.val.card := by omega
              have hsub : I.val ⊆ K.val := by
                have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := K.val) (s₂ := I.val)) (by omega)
                rw [← this]; exact Finset.inter_subset_left
              exact hnot hsub
            have hsd_card : (symmDiff K.val I.val).card ≥ 6 := by
              have h1 : (K.val \ I.val).card + (K.val ∩ I.val).card = K.val.card :=
                Finset.card_sdiff_add_card_inter K.val I.val
              have h2 : (I.val \ K.val).card + (I.val ∩ K.val).card = I.val.card :=
                Finset.card_sdiff_add_card_inter I.val K.val
              have hcomm : (I.val ∩ K.val).card = (K.val ∩ I.val).card := by rw [Finset.inter_comm]
              have hsd : (symmDiff K.val I.val).card = (K.val \ I.val).card + (I.val \ K.val).card :=
                Finset.card_union_of_disjoint
                  (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
              omega
            rw [hzTil_ge6 _ hsd_card, mul_zero]
          · simp [show I.val.card ≠ 2 * 1 by omega]
        have hJnot : ¬ J.val ⊆ K.val := by
          intro hsub
          have hsd : symmDiff K.val J.val = K.val \ J.val := by
            ext x; simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
            constructor
            · rintro (h | ⟨hx, hnot⟩); exact h; exact absurd (hsub hx) hnot
            · intro h; exact Or.inl h
          have hc := Finset.card_sdiff_add_card_eq_card hsub
          rw [hsd] at hKJ; omega
        rw [supp_subset_pow hsupp j hj1 J hJnot, neg_zero]
      · -- `|K| ≥ 8`, so `degPart 1 (flipEvenExt K zTil) = 0`!
        have hK8 : 8 ≤ K.val.card := by rcases K.property with ⟨k, hk⟩; omega
        have hdeg1_zero : degPart 1 (flipEvenExt K (zTil (⟨a + b⟩ : EvenExt n ℂ))) = 0 := by
          apply EvenExt.ext; intro I
          change (if I.val.card = 2 * 1 then flipSetSign K.val I.val *
            (zTil (⟨a + b⟩ : EvenExt n ℂ)).coeff ⟨symmDiff K.val I.val, _⟩ else 0) = 0
          by_cases hI2 : I.val.card = 2
          · simp only [hI2, Nat.mul_one, ↓reduceIte]
            have hsd_card : 6 ≤ (symmDiff K.val I.val).card := by
              have := card_le_card_symmDiff K.val I.val; omega
            rw [hzTil_ge6 _ hsd_card, mul_zero]
          · simp [show I.val.card ≠ 2 * 1 by omega]
        rw [hdeg1_zero, zero_pow (by omega : j ≠ 0)]
        change -(0 : ℂ) = 0; ring
  · -- Generic case `bC ≠ 0`: `zTil` matches the pure spinor `qTil = (aC / bC^2) • expEven ((s0^2 * bC) • D)` in deg ≥ 4!
    let qTil : EvenExt n ℂ := (aC / bC ^ 2) • expEven ((s0 ^ 2 * bC) • D)
    have hqTil_pure : qTil.coeff ∈ pureCone n := by
      have hD' : isDeg 1 ((s0 ^ 2 * bC) • D) := fun I hI => by
        change (s0 ^ 2 * bC) * D.coeff I = 0; rw [hD I hI, mul_zero]
      exact expEven_mem_pureCone (aC / bC ^ 2) _ hD'
    have hagree : ∀ I : EvenIndex n, 4 ≤ I.val.card → (zTil (⟨a + b⟩ : EvenExt n ℂ)).coeff I = qTil.coeff I := by
      intro I hI
      rw [hzTil_eq, scaleDeg_coeff]
      rcases I.property with ⟨k, hk⟩
      have hk2 : 2 ≤ k := by omega
      have hdiv : I.val.card / 2 = k := by omega
      have hdeg := congrArg (fun x : EvenExt n ℂ => x.coeff I) (hzVal_deg k hk2)
      simp only [degPart, show I.val.card = 2 * k by omega, ↓reduceIte] at hdeg
      rw [hdeg, hdiv]
      have hD' : isDeg 1 ((s0 ^ 2 * bC) • D) := fun M hM => by
        change (s0 ^ 2 * bC) * D.coeff M = 0; rw [hD M hM, mul_zero]
      have hqdeg := congrArg (fun x : EvenExt n ℂ => x.coeff I) (degPart_expEven hD' k)
      simp only [degPart, show I.val.card = 2 * k by omega, ↓reduceIte, Algebra.algebraMap_self,
        RingHom.id_apply] at hqdeg
      change (s0 ^ 2) ^ k * (((k.factorial : ℂ)⁻¹ * aC * bC ^ (k - 2)) * (D ^ k).coeff I) =
        (aC / bC ^ 2) * (expEven ((s0 ^ 2 * bC) • D)).coeff I
      rw [hqdeg, smul_pow]
      change (s0 ^ 2) ^ k * (((k.factorial : ℂ)⁻¹ * aC * bC ^ (k - 2)) * (D ^ k).coeff I) =
        (aC / bC ^ 2) * ((k.factorial : ℂ)⁻¹ * ((s0 ^ 2 * bC) ^ k * (D ^ k).coeff I))
      rw [mul_pow]
      have hbpow : bC ^ k = bC ^ (k - 2) * bC ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hk2]
      rw [hbpow]
      field_simp [hbC]
    let p : HalfSpin n := (flipEvenExt K qTil).coeff
    have hp_pure : p ∈ pureCone n := by
      dsimp only [p]
      rw [flipEvenExt_eq_symFlipSet]
      exact ((symFlipSet K.val K.property).mem_pureCone_iff _).mpr hqTil_pure
    have hr_eq : (flipEvenExt K (zTil (⟨a + b⟩ : EvenExt n ℂ))).coeff (evenEmpty n) = p (evenEmpty n) := by
      change flipSetSign K.val ∅ * (zTil (⟨a + b⟩ : EvenExt n ℂ)).coeff ⟨symmDiff K.val ∅, _⟩ =
        flipSetSign K.val ∅ * qTil.coeff ⟨symmDiff K.val ∅, _⟩
      congr 1; apply hagree
      change 4 ≤ (symmDiff K.val ∅).card
      have hsd : symmDiff K.val ∅ = K.val := by ext x; simp [Finset.mem_symmDiff]
      rw [hsd]; omega
    have hJ_eq : (flipEvenExt K (zTil (⟨a + b⟩ : EvenExt n ℂ))).coeff J = p J := by
      change flipSetSign K.val J.val * (zTil (⟨a + b⟩ : EvenExt n ℂ)).coeff ⟨symmDiff K.val J.val, _⟩ =
        flipSetSign K.val J.val * qTil.coeff ⟨symmDiff K.val J.val, _⟩
      congr 1; exact hagree _ hKJ
    have hh_eq : degPart 1 (flipEvenExt K (zTil (⟨a + b⟩ : EvenExt n ℂ))) = degPart 1 (⟨p⟩ : EvenExt n ℂ) := by
      apply EvenExt.ext; intro I
      change (if I.val.card = 2 * 1 then flipSetSign K.val I.val *
        (zTil (⟨a + b⟩ : EvenExt n ℂ)).coeff ⟨symmDiff K.val I.val, _⟩ else 0) =
        (if I.val.card = 2 * 1 then flipSetSign K.val I.val * qTil.coeff ⟨symmDiff K.val I.val, _⟩ else 0)
      by_cases hI2 : I.val.card = 2
      · simp only [hI2, Nat.mul_one, ↓reduceIte]
        congr 1; apply hagree
        change 4 ≤ (symmDiff K.val I.val).card
        have := card_le_card_symmDiff K.val I.val; omega
      · simp [show I.val.card ≠ 2 * 1 by omega]
    rw [hr_eq, hJ_eq, hh_eq, hjdiv]
    rw [pureCone_graph_eq hp_pure J (by omega) hj1, sub_self]

/-!
### Coordinatewise Derivations on `EvenExt n (MvPolynomial (EvenIndex n) ℂ)` and Tangent Upper Bound
-/

lemma derivAt_zero {n : ℕ} (s v : HalfSpin n) : derivAt s v 0 = 0 := by
  simpa using derivAt_C s v 0

lemma derivAt_add_vec {n : ℕ} (s u v : HalfSpin n) (p : MvPolynomial (EvenIndex n) ℂ) :
    derivAt s (u + v) p = derivAt s u p + derivAt s v p := by
  unfold derivAt
  simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma derivAt_smul_vec {n : ℕ} (s : HalfSpin n) (c : ℂ) (v : HalfSpin n)
    (p : MvPolynomial (EvenIndex n) ℂ) :
    derivAt s (c • v) p = c * derivAt s v p := by
  unfold derivAt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

noncomputable def evalEvenExt {n : ℕ} (s : HalfSpin n) :
    EvenExt n (MvPolynomial (EvenIndex n) ℂ) →+* EvenExt n ℂ :=
  mapEvenExt (MvPolynomial.eval s)

noncomputable def derivEvenExt {n : ℕ} (s v : HalfSpin n)
    (A : EvenExt n (MvPolynomial (EvenIndex n) ℂ)) : EvenExt n ℂ :=
  ⟨fun I => derivAt s v (A.coeff I)⟩

lemma derivEvenExt_zero {n : ℕ} (s v : HalfSpin n) :
    derivEvenExt s v 0 = 0 := by
  apply EvenExt.ext; intro I; exact derivAt_zero s v

lemma derivEvenExt_one {n : ℕ} (s v : HalfSpin n) :
    derivEvenExt s v 1 = 0 := by
  apply EvenExt.ext; intro I
  change derivAt s v (if I.val = ∅ then 1 else 0) = 0
  split_ifs
  · exact derivAt_C s v 1
  · exact derivAt_zero s v

lemma derivEvenExt_add {n : ℕ} (s v : HalfSpin n)
    (A B : EvenExt n (MvPolynomial (EvenIndex n) ℂ)) :
    derivEvenExt s v (A + B) = derivEvenExt s v A + derivEvenExt s v B := by
  apply EvenExt.ext; intro I; exact derivAt_add s v (A.coeff I) (B.coeff I)

lemma derivEvenExt_sub {n : ℕ} (s v : HalfSpin n)
    (A B : EvenExt n (MvPolynomial (EvenIndex n) ℂ)) :
    derivEvenExt s v (A - B) = derivEvenExt s v A - derivEvenExt s v B := by
  apply EvenExt.ext; intro I; exact derivAt_sub s v (A.coeff I) (B.coeff I)

lemma derivEvenExt_neg {n : ℕ} (s v : HalfSpin n)
    (A : EvenExt n (MvPolynomial (EvenIndex n) ℂ)) :
    derivEvenExt s v (-A) = -(derivEvenExt s v A) := by
  apply EvenExt.ext; intro I; exact derivAt_neg s v (A.coeff I)

lemma derivEvenExt_sum {n : ℕ} {ι : Type*} (s v : HalfSpin n)
    (S : Finset ι) (f : ι → EvenExt n (MvPolynomial (EvenIndex n) ℂ)) :
    derivEvenExt s v (∑ i ∈ S, f i) = ∑ i ∈ S, derivEvenExt s v (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [derivEvenExt_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, derivEvenExt_add, ih]

lemma derivEvenExt_smul {n : ℕ} (s v : HalfSpin n)
    (p : MvPolynomial (EvenIndex n) ℂ) (A : EvenExt n (MvPolynomial (EvenIndex n) ℂ)) :
    derivEvenExt s v (p • A) =
      (derivAt s v p) • evalEvenExt s A + (MvPolynomial.eval s p) • derivEvenExt s v A := by
  apply EvenExt.ext; intro I
  change derivAt s v (p * A.coeff I) =
    derivAt s v p * MvPolynomial.eval s (A.coeff I) + MvPolynomial.eval s p * derivAt s v (A.coeff I)
  rw [derivAt_mul]; ring

lemma derivEvenExt_C_smul {n : ℕ} (s v : HalfSpin n) (c : ℂ)
    (A : EvenExt n (MvPolynomial (EvenIndex n) ℂ)) :
    derivEvenExt s v ((MvPolynomial.C (σ := EvenIndex n) c) • A) = c • derivEvenExt s v A := by
  rw [derivEvenExt_smul, derivAt_C, zero_smul, zero_add, MvPolynomial.eval_C]

lemma derivEvenExt_mul {n : ℕ} (s v : HalfSpin n)
    (A B : EvenExt n (MvPolynomial (EvenIndex n) ℂ)) :
    derivEvenExt s v (A * B) =
      derivEvenExt s v A * evalEvenExt s B + evalEvenExt s A * derivEvenExt s v B := by
  apply EvenExt.ext; intro M
  change derivAt s v ((A * B).coeff M) =
    (derivEvenExt s v A * evalEvenExt s B).coeff M + (evalEvenExt s A * derivEvenExt s v B).coeff M
  rw [evenMul_coeff_eq, evenMul_coeff_eq, evenMul_coeff_eq, derivAt_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hIM : I ⊆ M.val := Finset.mem_powerset.mp hI
  by_cases hIev : Even I.card
  · have hdev : Even (M.val \ I).card := even_sdiff hIM M.property hIev
    rw [evenCoeff_of_even A ⟨I, hIev⟩, evenCoeff_of_even B ⟨M.val \ I, hdev⟩,
      evenCoeff_of_even (derivEvenExt s v A) ⟨I, hIev⟩,
      evenCoeff_of_even (evalEvenExt s B) ⟨M.val \ I, hdev⟩,
      evenCoeff_of_even (evalEvenExt s A) ⟨I, hIev⟩,
      evenCoeff_of_even (derivEvenExt s v B) ⟨M.val \ I, hdev⟩]
    have hw : wSign (MvPolynomial (EvenIndex n) ℂ) I (M.val \ I) =
        MvPolynomial.C (wSign ℂ I (M.val \ I)) := by
      unfold wSign; rw [map_pow, map_neg, map_one]
    rw [hw, mul_assoc, derivAt_mul, derivAt_C, mul_zero, add_zero, MvPolynomial.eval_C, derivAt_mul]
    change wSign ℂ I (M.val \ I) *
        (MvPolynomial.eval s (A.coeff ⟨I, hIev⟩) * derivAt s v (B.coeff ⟨M.val \ I, hdev⟩) +
         MvPolynomial.eval s (B.coeff ⟨M.val \ I, hdev⟩) * derivAt s v (A.coeff ⟨I, hIev⟩)) =
      wSign ℂ I (M.val \ I) * derivAt s v (A.coeff ⟨I, hIev⟩) * MvPolynomial.eval s (B.coeff ⟨M.val \ I, hdev⟩) +
      wSign ℂ I (M.val \ I) * MvPolynomial.eval s (A.coeff ⟨I, hIev⟩) * derivAt s v (B.coeff ⟨M.val \ I, hdev⟩)
    ring
  · rw [evenCoeff_of_not_even A hIev, evenCoeff_of_not_even (derivEvenExt s v A) hIev,
      evenCoeff_of_not_even (evalEvenExt s A) hIev]
    simp [derivAt_zero]

lemma derivEvenExt_pow {n : ℕ} (s v : HalfSpin n)
    (A : EvenExt n (MvPolynomial (EvenIndex n) ℂ)) :
    ∀ m : ℕ, derivEvenExt s v (A ^ m) =
      if m = 0 then 0 else (m : ℂ) • (evalEvenExt s A ^ (m - 1) * derivEvenExt s v A)
  | 0 => by simp [derivEvenExt_one]
  | m + 1 => by
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [pow_succ, derivEvenExt_mul, derivEvenExt_pow s v A m]
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [hm, ↓reduceIte, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      rw [smul_mul_assoc]
      have hpow : evalEvenExt s A ^ (m - 1) * derivEvenExt s v A * evalEvenExt s A =
          evalEvenExt s A ^ m * derivEvenExt s v A := by
        calc evalEvenExt s A ^ (m - 1) * derivEvenExt s v A * evalEvenExt s A
            = (evalEvenExt s A ^ (m - 1) * evalEvenExt s A) * derivEvenExt s v A := by ring
          _ = evalEvenExt s A ^ m * derivEvenExt s v A := by
              rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]
      rw [hpow, map_pow, add_comm]

lemma derivEvenExt_degPart {n : ℕ} (s v : HalfSpin n) (k : ℕ)
    (A : EvenExt n (MvPolynomial (EvenIndex n) ℂ)) :
    derivEvenExt s v (degPart k A) = degPart k (derivEvenExt s v A) := by
  apply EvenExt.ext; intro I
  change derivAt s v (if I.val.card = 2 * k then A.coeff I else 0) =
    if I.val.card = 2 * k then derivAt s v (A.coeff I) else 0
  split_ifs
  · rfl
  · exact derivAt_zero s v

lemma derivEvenExt_XEven {n : ℕ} (s v : HalfSpin n) :
    derivEvenExt s v (XEven n) = ⟨v⟩ := by
  apply EvenExt.ext; intro I
  exact derivAt_X s v I

abbrev Deg2Index (n : ℕ) := {I : EvenIndex n // I.val.card = 2}

lemma card_Deg2Index (n : ℕ) : Fintype.card (Deg2Index n) = Nat.choose n 2 := by
  let e : Deg2Index n ≃ {S : Finset (Fin n) // S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n))} :=
    { toFun := fun I => ⟨I.1.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.2⟩⟩
      invFun := fun S => ⟨⟨S.1, ⟨1, by have := (Finset.mem_powersetCard.mp S.2).2; omega⟩⟩,
        (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  rcases Nat.even_mul_pred_self n with ⟨k, hk⟩
  rw [Nat.choose_two_right, hk]; omega

/-- Main Step 4 Theorem: On the projected pure-spinor chart `s_∅ ≠ 0` and `(zTil s)_K ≠ 0`
    (`|K| ≥ 6`), the tangent space to `secantCone n` at `s` has dimension at most `n*(n-1) + 2`. -/
theorem finrank_tangentSpace_le_on_chart {n : ℕ} {s : HalfSpin n}
    (_hs : s ∈ secantCone n) (hs0 : s (evenEmpty n) ≠ 0)
    (K : EvenIndex n) (hK : 6 ≤ K.val.card)
    (hzK : (zTil (⟨s⟩ : EvenExt n ℂ)).coeff K ≠ 0) :
    Module.finrank ℂ (tangentSpace (secantCone n) s) ≤ n * (n - 1) + 2 := by
  let Target := ℂ × (Deg2Index n → ℂ) × ℂ × (Deg2Index n → ℂ)
  let Phi : tangentSpace (secantCone n) s →ₗ[ℂ] Target :=
    { toFun := fun v =>
        (v.1 (evenEmpty n),
         fun I => v.1 I.1,
         derivAt s v.1 (rTilPoly K),
         fun I => derivAt s v.1 ((zFlipPoly K).coeff I.1))
      map_add' := fun u v => by
        ext
        · rfl
        · rfl
        · exact derivAt_add_vec s u.1 v.1 _
        · exact derivAt_add_vec s u.1 v.1 _
      map_smul' := fun c u => by
        ext
        · rfl
        · rfl
        · exact derivAt_smul_vec s c u.1 _
        · exact derivAt_smul_vec s c u.1 _ }
  have hinj : Function.Injective Phi := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv0 : v.1 (evenEmpty n) = 0 := congrArg Prod.fst hv
    have hv2 : ∀ I : EvenIndex n, I.val.card = 2 → v.1 I = 0 := fun I hI =>
      congrFun (congrArg (fun t : Target => t.2.1) hv) ⟨I, hI⟩
    have hdr : derivAt s v.1 (rTilPoly K) = 0 := congrArg (fun t : Target => t.2.2.1) hv
    have hdh : derivEvenExt s v.1 (hTilPoly K) = 0 := by
      apply EvenExt.ext; intro I
      change derivAt s v.1 (if I.val.card = 2 * 1 then (zFlipPoly K).coeff I else 0) = 0
      by_cases hI : I.val.card = 2
      · simp only [hI, Nat.mul_one, ↓reduceIte]
        exact congrFun (congrArg (fun t : Target => t.2.2.2) hv) ⟨I, hI⟩
      · simp only [show I.val.card ≠ 2 * 1 by omega, ↓reduceIte]
        exact derivAt_zero s v.1
    -- Domino 1: `derivAt s v ((zFlipPoly K).coeff J) = 0` whenever `4 ≤ |K △ J|`
    have hdom1 : ∀ J : EvenIndex n, 4 ≤ (symmDiff K.val J.val).card →
        derivAt s v.1 ((zFlipPoly K).coeff J) = 0 := by
      intro J hKJ
      rcases J.property with ⟨j, hj⟩
      by_cases hj0 : j = 0
      · have hJe : J = evenEmpty n := Subtype.ext (Finset.card_eq_zero.mp (by omega))
        rw [hJe]; exact hdr
      · by_cases hj1 : j = 1
        · exact congrFun (congrArg (fun t : Target => t.2.2.2) hv) ⟨J, by omega⟩
        · have hj2 : 2 ≤ j := by omega
          have hJ2 : 2 ≤ J.val.card := by omega
          have hgraph_zero : derivAt s v.1 (graphPoly K J) = 0 :=
            (mem_tangentSpace_iff (secantCone n) s v.1).mp v.2 (graphPoly K J)
              (graphPoly_vanishes_on_secantCone K J hK hJ2 hKJ)
          unfold graphPoly at hgraph_zero
          rw [derivAt_sub] at hgraph_zero
          have hpow_h : derivAt s v.1 (((hTilPoly K) ^ (J.val.card / 2)).coeff J) = 0 := by
            change (derivEvenExt s v.1 ((hTilPoly K) ^ (J.val.card / 2))).coeff J = 0
            rw [derivEvenExt_pow, hdh]
            split_ifs
            · rfl
            · simp; rfl
          rw [hpow_h, sub_zero] at hgraph_zero
          have hdiv : J.val.card / 2 = j := by omega
          rw [hdiv] at hgraph_zero
          rw [derivAt_mul, derivAt_mul, derivAt_C, mul_zero, add_zero,
            derivAt_pow, hdr, mul_zero, mul_zero, mul_zero, add_zero,
            MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_pow] at hgraph_zero
          have hr_val : MvPolynomial.eval s (rTilPoly K) ≠ 0 := by
            unfold rTilPoly
            change (evalEvenExt s (zFlipPoly K)).coeff (evenEmpty n) ≠ 0
            rw [evalEvenExt, eval_zFlipPoly]
            change flipSetSign K.val ∅ * (zTil (⟨s⟩ : EvenExt n ℂ)).coeff ⟨symmDiff K.val ∅, _⟩ ≠ 0
            have hKeq : (⟨symmDiff K.val ∅, even_symmDiff K.property Even.zero⟩ : EvenIndex n) = K :=
              Subtype.ext (by simp)
            rw [hKeq]
            exact mul_ne_zero (flipSetSign_ne_zero K.val ∅) hzK
          have hcoeff_ne : (j.factorial : ℂ) * (MvPolynomial.eval s (rTilPoly K)) ^ (j - 1) ≠ 0 :=
            mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)) (pow_ne_zero _ hr_val)
          exact (mul_eq_zero.mp hgraph_zero).resolve_left hcoeff_ne
    -- Domino 2: `derivEvenExt s v (zTil (XEven n)) = 0`
    have hdom2 : derivEvenExt s v.1 (zTil (XEven n)) = 0 := by
      apply EvenExt.ext; intro I
      by_cases h4 : 4 ≤ I.val.card
      · let J : EvenIndex n := ⟨symmDiff K.val I.val, even_symmDiff K.property I.property⟩
        have hsd : symmDiff K.val J.val = I.val := by
          change symmDiff K.val (symmDiff K.val I.val) = I.val
          rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff]
        have hKJ : 4 ≤ (symmDiff K.val J.val).card := by rw [hsd]; exact h4
        have h0 := hdom1 J hKJ
        have hJeq : (zFlipPoly K).coeff J =
            MvPolynomial.C (flipSetSign K.val J.val) * (zTil (XEven n)).coeff I := by
          change MvPolynomial.C (flipSetSign K.val J.val) *
            (zTil (XEven n)).coeff ⟨symmDiff K.val J.val, _⟩ = _
          congr 2; exact Subtype.ext hsd
        rw [hJeq, derivAt_mul, derivAt_C, mul_zero, add_zero, MvPolynomial.eval_C] at h0
        exact (mul_eq_zero.mp h0).resolve_left (flipSetSign_ne_zero K.val J.val)
      · change derivAt s v.1 ((zTil (XEven n)).coeff I) = 0
        rw [zTil_coeff_eq, if_neg h4, derivAt_zero]
    -- Domino 3: `derivEvenExt s v (YTilInv (XEven n)) = 0`
    have hdom3 : derivEvenExt s v.1 (YTilInv (XEven n)) = 0 := by
      have h1sub : derivEvenExt s v.1 (1 - YTilInv (XEven n)) = 0 := by
        apply EvenExt.ext; intro I
        by_cases h4 : 4 ≤ I.val.card
        · have hzI := congrArg (fun x : EvenExt n ℂ => x.coeff I) hdom2
          change derivAt s v.1 ((zTil (XEven n)).coeff I) = 0 at hzI
          rw [zTil_coeff_eq, if_pos h4] at hzI
          change derivAt s v.1 (MvPolynomial.C ((I.val.card / 2).factorial : ℂ)⁻¹ *
            (1 - YTilInv (XEven n)).coeff I) = 0 at hzI
          rw [derivAt_mul, derivAt_C, mul_zero, add_zero, MvPolynomial.eval_C] at hzI
          exact (mul_eq_zero.mp hzI).resolve_left
            (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
        · change derivAt s v.1 ((1 - YTilInv (XEven n)).coeff I) = 0
          rw [one_sub_YTilInv_coeff_lt4 _ I (by omega), derivAt_zero]
      rw [derivEvenExt_sub, derivEvenExt_one, zero_sub, neg_eq_zero] at h1sub
      exact h1sub
    -- Domino 4: `derivEvenExt s v (YTil (XEven n)) = 0`
    have hdom4 : derivEvenExt s v.1 (YTil (XEven n)) = 0 := by
      have hmul := congrArg (derivEvenExt s v.1) (YTil_mul_YTilInv (XEven n))
      rw [derivEvenExt_mul, derivEvenExt_one, hdom3, mul_zero, add_zero] at hmul
      have hinv : evalEvenExt s (YTilInv (XEven n)) * evalEvenExt s (YTil (XEven n)) = 1 := by
        rw [mul_comm, ← map_mul, YTil_mul_YTilInv, map_one]
      calc derivEvenExt s v.1 (YTil (XEven n))
          = derivEvenExt s v.1 (YTil (XEven n)) *
              (evalEvenExt s (YTilInv (XEven n)) * evalEvenExt s (YTil (XEven n))) := by
              rw [hinv, mul_one]
        _ = (derivEvenExt s v.1 (YTil (XEven n)) * evalEvenExt s (YTilInv (XEven n))) *
              evalEvenExt s (YTil (XEven n)) := by ring
        _ = 0 := by rw [hmul, zero_mul]
    -- Domino 5: `derivEvenExt s v (yTil (XEven n)) = 0`
    have hdom5 : derivEvenExt s v.1 (yTil (XEven n)) = 0 := by
      apply EvenExt.ext; intro I
      rcases I.property with ⟨k, hk⟩
      by_cases hk0 : k = 0
      · have hIe : I = evenEmpty n := Subtype.ext (Finset.card_eq_zero.mp (by omega))
        rw [hIe]
        change derivAt s v.1 ((yTil (XEven n)).coeff (evenEmpty n)) = 0
        rw [yTil_coeff_empty]
        change derivAt s v.1 (MvPolynomial.X (evenEmpty n)) = 0
        rw [derivAt_X]; exact hv0
      · by_cases hk1 : k = 1
        · change derivAt s v.1 ((yTil (XEven n)).coeff I) = 0
          rw [yTil_coeff_deg2 _ I (by omega), derivAt_zero]
        · have hk2 : 2 ≤ k := by omega
          have hkn : k ≤ n / 2 := by
            have := Finset.card_le_univ I.val; simp [Fintype.card_fin] at this; omega
          have hY_I : (YTil (XEven n)).coeff I =
              MvPolynomial.C (k.factorial : ℂ) * (MvPolynomial.X (evenEmpty n)) ^ (k - 1) *
              (yTil (XEven n)).coeff I := by
            unfold YTil
            change (1 : EvenExt n (MvPolynomial (EvenIndex n) ℂ)).coeff I + _ = _
            have h1 : (1 : EvenExt n (MvPolynomial (EvenIndex n) ℂ)).coeff I = 0 := by
              change (if I.val = ∅ then (1 : MvPolynomial (EvenIndex n) ℂ) else 0) = 0
              have hne : I.val ≠ ∅ := fun h => by rw [h] at hk; simp at hk; omega
              simp [hne]
            rw [h1, zero_add, coeff_sum_evenExt]
            have hmem : k ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2) := by
              simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [Finset.sum_eq_single k]
            · change MvPolynomial.C (k.factorial : ℂ) *
                ((MvPolynomial.X (evenEmpty n)) ^ (k - 1) *
                  (if I.val.card = 2 * k then (yTil (XEven n)).coeff I else 0)) = _
              simp only [show I.val.card = 2 * k by omega, ↓reduceIte]; ring
            · intro j _ hj
              change MvPolynomial.C (j.factorial : ℂ) *
                ((MvPolynomial.X (evenEmpty n)) ^ (j - 1) *
                  (if I.val.card = 2 * j then (yTil (XEven n)).coeff I else 0)) = 0
              simp [show I.val.card ≠ 2 * j by omega]
            · intro h; exact absurd hmem h
          have h0 := congrArg (fun x : EvenExt n ℂ => x.coeff I) hdom4
          change derivAt s v.1 ((YTil (XEven n)).coeff I) = 0 at h0
          rw [hY_I, derivAt_mul, derivAt_mul, derivAt_C, mul_zero, add_zero,
            derivAt_pow, derivAt_X, hv0, mul_zero, mul_zero, mul_zero, add_zero,
            MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_pow,
            MvPolynomial.eval_X] at h0
          have hne : (k.factorial : ℂ) * (s (evenEmpty n)) ^ (k - 1) ≠ 0 :=
            mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) (pow_ne_zero _ hs0)
          exact (mul_eq_zero.mp h0).resolve_left hne
    -- Domino 6: `v = 0`
    have hd_s2 : derivEvenExt s v.1 (-(degPart 1 (XEven n))) = 0 := by
      rw [derivEvenExt_neg, derivEvenExt_degPart, derivEvenExt_XEven]
      apply EvenExt.ext; intro I
      change -(if I.val.card = 2 * 1 then v.1 I else 0) = 0
      by_cases hI : I.val.card = 2
      · simp [hI, hv2 I hI]
      · simp [show I.val.card ≠ 2 * 1 by omega]
    have hd_exp : derivEvenExt s v.1 (expEven (-(degPart 1 (XEven n)))) = 0 := by
      unfold expEven
      rw [derivEvenExt_sum]
      apply Finset.sum_eq_zero; intro k _
      rw [MvPolynomial.algebraMap_eq, derivEvenExt_C_smul, derivEvenExt_pow, hd_s2]
      split_ifs <;> simp
    have hd_scale : derivEvenExt s v.1 (scaleDeg (MvPolynomial.X (evenEmpty n)) (XEven n)) = 0 := by
      have h0 : derivEvenExt s v.1 (yTil (XEven n)) = 0 := hdom5
      unfold yTil at h0
      rw [derivEvenExt_mul, hd_exp, zero_mul, zero_add] at h0
      have hneg : isDeg 1 (-(degPart 1 (⟨s⟩ : EvenExt n ℂ))) := fun I hI => by
        change -(if I.val.card = 2 * 1 then s I else 0) = 0
        simp [show I.val.card ≠ 2 * 1 by omega]
      have heval_exp : evalEvenExt s (expEven (-(degPart 1 (XEven n)))) =
          expEven (-(degPart 1 (⟨s⟩ : EvenExt n ℂ))) := by
        have hC : ∀ c : ℂ, MvPolynomial.eval s (algebraMap ℂ (MvPolynomial (EvenIndex n) ℂ) c) =
            algebraMap ℂ ℂ c := fun c => by simp
        rw [evalEvenExt, mapEvenExt_expEven _ hC, map_neg, mapEvenExt_degPart, eval_XEven]
      rw [heval_exp] at h0
      change expEven (-(degPart 1 (⟨s⟩ : EvenExt n ℂ))) *
        derivEvenExt s v.1 (scaleDeg (MvPolynomial.X (evenEmpty n)) (XEven n)) = 0 at h0
      have hpos : isDeg 1 (degPart 1 (⟨s⟩ : EvenExt n ℂ)) := degPart_isDeg 1 _
      calc derivEvenExt s v.1 (scaleDeg (MvPolynomial.X (evenEmpty n)) (XEven n))
          = (expEven (degPart 1 (⟨s⟩ : EvenExt n ℂ)) * expEven (-(degPart 1 (⟨s⟩ : EvenExt n ℂ)))) *
              derivEvenExt s v.1 (scaleDeg (MvPolynomial.X (evenEmpty n)) (XEven n)) := by
              rw [expEven_mul_neg hpos, one_mul]
        _ = expEven (degPart 1 (⟨s⟩ : EvenExt n ℂ)) *
              (expEven (-(degPart 1 (⟨s⟩ : EvenExt n ℂ))) *
                derivEvenExt s v.1 (scaleDeg (MvPolynomial.X (evenEmpty n)) (XEven n))) := by ring
        _ = 0 := by rw [h0, mul_zero]
    apply Subtype.ext; funext I
    have hI0 := congrArg (fun x : EvenExt n ℂ => x.coeff I) hd_scale
    change derivAt s v.1 ((MvPolynomial.X (evenEmpty n)) ^ (I.val.card / 2) * MvPolynomial.X I) = 0 at hI0
    rw [derivAt_mul, derivAt_pow, derivAt_X, derivAt_X, hv0, mul_zero, mul_zero, add_zero,
      MvPolynomial.eval_pow, MvPolynomial.eval_X] at hI0
    exact (mul_eq_zero.mp hI0).resolve_left (pow_ne_zero _ hs0)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have htarget : Module.finrank ℂ Target = n * (n - 1) + 2 := by
    dsimp only [Target]
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self, Module.finrank_pi_fintype]
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      card_Deg2Index]
    have h2 := two_mul_choose_two n
    omega
  omega

/-!
## Part 7: Global Detector `E`, Inclusion `distanceTwoCone ⊆ E`, and Orbit Classification
-/

/-- Global detector set `E`: all spinors whose `CliffordSym`-translates with nonzero scalar
    have vanishing `zTil` in all degrees ≥ 6. -/
def detectorE (n : ℕ) : Set (HalfSpin n) :=
  {s | ∀ (G : CliffordSym n), (G.halfEquiv s) (evenEmpty n) ≠ 0 →
    ∀ K : EvenIndex n, 6 ≤ K.val.card → (zTil (⟨G.halfEquiv s⟩ : EvenExt n ℂ)).coeff K = 0}

lemma detectorE_invariant {n : ℕ} (G : CliffordSym n) (s : HalfSpin n) :
    G.halfEquiv s ∈ detectorE n ↔ s ∈ detectorE n := by
  constructor
  · intro h H h0 K hK
    have h1 := h (G.symm.trans H)
    have heq : (G.symm.trans H).halfEquiv (G.halfEquiv s) = H.halfEquiv s := by
      rw [CliffordSym.trans_halfEquiv]
      congr 1
      change G.halfEquiv.symm (G.halfEquiv s) = s
      exact G.halfEquiv.symm_apply_apply s
    rw [heq] at h1
    exact h1 h0 K hK
  · intro h H h0 K hK
    have h1 := h (G.trans H)
    rw [CliffordSym.trans_halfEquiv] at h1
    exact h1 h0 K hK

lemma detectorE_zariskiClosed {n : ℕ} {S : Set (HalfSpin n)} (hS : S ⊆ detectorE n) :
    zariskiClosure S ⊆ detectorE n := by
  intro s hs G hG0 K hK
  let P : MvPolynomial (EvenIndex n) ℂ :=
    polyPullback G.halfEquiv.toLinearMap (MvPolynomial.X (evenEmpty n) * (zTil (XEven n)).coeff K)
  have hevalP : ∀ t : HalfSpin n, MvPolynomial.eval t P =
      (G.halfEquiv t) (evenEmpty n) * (zTil (⟨G.halfEquiv t⟩ : EvenExt n ℂ)).coeff K := by
    intro t
    dsimp only [P]
    rw [eval_polyPullback, map_mul, MvPolynomial.eval_X]
    congr 1
    have hC : ∀ c : ℂ, MvPolynomial.eval (G.halfEquiv t)
        (algebraMap ℂ (MvPolynomial (EvenIndex n) ℂ) c) = algebraMap ℂ ℂ c := fun c => by simp
    change (mapEvenExt (MvPolynomial.eval (G.halfEquiv t)) (zTil (XEven n))).coeff K = _
    rw [mapEvenExt_zTil _ hC, eval_XEven]
  have hvan : ∀ t ∈ S, MvPolynomial.eval t P = 0 := by
    intro t ht
    rw [hevalP]
    by_cases ht0 : (G.halfEquiv t) (evenEmpty n) = 0
    · rw [ht0, zero_mul]
    · rw [hS ht G ht0 K hK, mul_zero]
  have hs0 := hs P hvan
  rw [hevalP] at hs0
  exact (mul_eq_zero.mp hs0).resolve_left hG0

lemma mem_detectorE_of_finrank_gt {n : ℕ} {s : HalfSpin n}
    (hs : s ∈ secantCone n) (hgt : n * (n - 1) + 2 < Module.finrank ℂ (tangentSpace (secantCone n) s)) :
    s ∈ detectorE n := by
  intro G hG0 K hK
  by_contra hzK
  have hGs : G.halfEquiv s ∈ secantCone n := (G.mem_secantCone_iff s).mpr hs
  have hle := finrank_tangentSpace_le_on_chart hGs hG0 K hK hzK
  rw [G.finrank_tangentSpace s] at hle
  omega

/-!
### Part 7B: Exterior Contraction Derivation and `distanceTwoCone n ⊆ detectorE n`
-/

lemma bitSign_eq_wSign {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) (S : Finset (Fin n)) :
    bitSign R i S = wSign R {i} S := by
  unfold bitSign wSign invCount
  congr 1
  let e : {j : Fin n // j ∈ S.filter (· < i)} ≃
      {p : Fin n × Fin n // p ∈ (({i} : Finset (Fin n)) ×ˢ S).filter (fun p => p.2 < p.1)} :=
    { toFun := fun j => ⟨(i, j.1), by
        have hj := Finset.mem_filter.mp j.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self i, hj.1⟩, hj.2⟩⟩
      invFun := fun p => ⟨p.1.2, by
        have hp := Finset.mem_filter.mp p.2
        have hpr := Finset.mem_product.mp hp.1
        have hp1 : p.1.1 = i := Finset.mem_singleton.mp hpr.1
        exact Finset.mem_filter.mpr ⟨hpr.2, lt_of_lt_of_eq hp.2 hp1⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun p => by
        apply Subtype.ext
        have hp := Finset.mem_product.mp (Finset.mem_filter.mp p.2).1
        have hp1 : p.1.1 = i := Finset.mem_singleton.mp hp.1
        exact Prod.ext hp1.symm rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

lemma bitSign_mul_wSign_right {n : ℕ} {R : Type*} [CommRing R] {i : Fin n} {S : Finset (Fin n)}
    (hi : i ∉ S) :
    bitSign R i S * wSign R S {i} = (-1 : R) ^ S.card := by
  rw [bitSign_eq_wSign]
  unfold wSign
  rw [← pow_add]
  congr 1
  have h1 : invCount {i} S = (S.filter (· < i)).card := by
    unfold invCount
    let e : {p : Fin n × Fin n // p ∈ (({i} : Finset (Fin n)) ×ˢ S).filter (fun p => p.2 < p.1)} ≃
        {j : Fin n // j ∈ S.filter (· < i)} :=
      { toFun := fun p => ⟨p.1.2, by
          have hp := Finset.mem_filter.mp p.2
          have hpr := Finset.mem_product.mp hp.1
          have hp1 : p.1.1 = i := Finset.mem_singleton.mp hpr.1
          exact Finset.mem_filter.mpr ⟨hpr.2, lt_of_lt_of_eq hp.2 hp1⟩⟩
        invFun := fun j => ⟨(i, j.1), by
          have hj := Finset.mem_filter.mp j.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self i, hj.1⟩, hj.2⟩⟩
        left_inv := fun p => by
          apply Subtype.ext
          have hp := Finset.mem_product.mp (Finset.mem_filter.mp p.2).1
          exact Prod.ext (Finset.mem_singleton.mp hp.1).symm rfl
        right_inv := fun _ => rfl }
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  have h2 : invCount S {i} = (S.filter (i < ·)).card := by
    unfold invCount
    let e : {p : Fin n × Fin n // p ∈ (S ×ˢ ({i} : Finset (Fin n))).filter (fun p => p.2 < p.1)} ≃
        {j : Fin n // j ∈ S.filter (i < ·)} :=
      { toFun := fun p => ⟨p.1.1, by
          have hp := Finset.mem_filter.mp p.2
          have hpr := Finset.mem_product.mp hp.1
          have hp2 : p.1.2 = i := Finset.mem_singleton.mp hpr.2
          exact Finset.mem_filter.mpr ⟨hpr.1, lt_of_eq_of_lt hp2.symm hp.2⟩⟩
        invFun := fun j => ⟨(j.1, i), by
          have hj := Finset.mem_filter.mp j.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj.1, Finset.mem_singleton_self i⟩, hj.2⟩⟩
        left_inv := fun p => by
          apply Subtype.ext
          have hp := Finset.mem_product.mp (Finset.mem_filter.mp p.2).1
          exact Prod.ext rfl (Finset.mem_singleton.mp hp.2).symm
        right_inv := fun _ => rfl }
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  rw [h1, h2]
  have hdisj : Disjoint (S.filter (· < i)) (S.filter (i < ·)) :=
    Finset.disjoint_left.mpr fun x h1 h2 =>
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    have hne : x ≠ i := fun h => hi (h ▸ hx)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hx, hlt⟩
    · exact Or.inr ⟨hx, hgt⟩

lemma wSign_union_left {n : ℕ} {R : Type*} [CommRing R] {A B C : Finset (Fin n)}
    (hAB : Disjoint A B) :
    wSign R (A ∪ B) C = wSign R A C * wSign R B C := by
  unfold wSign; rw [invCount_union_left A B C hAB, pow_add]

lemma wSign_union_right {n : ℕ} {R : Type*} [CommRing R] {A B C : Finset (Fin n)}
    (hBC : Disjoint B C) :
    wSign R A (B ∪ C) = wSign R A B * wSign R A C := by
  unfold wSign; rw [invCount_union_right A B C hBC, pow_add]

lemma wSign_insert_left {n : ℕ} {R : Type*} [CommRing R] {i : Fin n} {A B : Finset (Fin n)}
    (hiA : i ∉ A) :
    wSign R (insert i A) B = bitSign R i B * wSign R A B := by
  rw [show insert i A = {i} ∪ A by ext x; simp, wSign_union_left (Finset.disjoint_singleton_left.mpr hiA),
    bitSign_eq_wSign]

lemma wSign_insert_right {n : ℕ} {R : Type*} [CommRing R] {i : Fin n} {A B : Finset (Fin n)}
    (hiB : i ∉ B) :
    wSign R A (insert i B) = wSign R A {i} * wSign R A B := by
  rw [show insert i B = {i} ∪ B by ext x; simp, wSign_union_right (Finset.disjoint_singleton_left.mpr hiB)]

lemma bitSign_union {n : ℕ} {R : Type*} [CommRing R] {i : Fin n} {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) :
    bitSign R i (A ∪ B) = bitSign R i A * bitSign R i B := by
  rw [bitSign_eq_wSign, bitSign_eq_wSign, bitSign_eq_wSign, wSign_union_right hdisj]

/-- Graded exterior multiplication on full `Ext n`. -/
def extMul {n : ℕ} (x y : Ext n) : Ext n :=
  fun M => ∑ I ∈ M.powerset, wSign ℂ I (M \ I) * x I * y (M \ I)

lemma extMul_add_left {n : ℕ} (x1 x2 y : Ext n) :
    extMul (x1 + x2) y = extMul x1 y + extMul x2 y := by
  funext M
  simp only [extMul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => by ring

lemma extMul_add_right {n : ℕ} (x y1 y2 : Ext n) :
    extMul x (y1 + y2) = extMul x y1 + extMul x y2 := by
  funext M
  simp only [extMul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => by ring

lemma extMul_smul_left {n : ℕ} (c : ℂ) (x y : Ext n) :
    extMul (c • x) y = c • extMul x y := by
  funext M
  simp only [extMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => by ring

lemma extMul_smul_right {n : ℕ} (c : ℂ) (x y : Ext n) :
    extMul x (c • y) = c • extMul x y := by
  funext M
  simp only [extMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => by ring

lemma extMul_zero_left {n : ℕ} (y : Ext n) : extMul 0 y = 0 := by
  funext M; simp [extMul]

lemma extMul_zero_right {n : ℕ} (x : Ext n) : extMul x 0 = 0 := by
  funext M; simp [extMul]

lemma extMul_sum_left {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → Ext n) (y : Ext n) :
    extMul (∑ i ∈ S, f i) y = ∑ i ∈ S, extMul (f i) y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [extMul_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, extMul_add_left, ih]

lemma extMul_sum_right {n : ℕ} {ι : Type*} (x : Ext n) (S : Finset ι) (f : ι → Ext n) :
    extMul x (∑ i ∈ S, f i) = ∑ i ∈ S, extMul x (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [extMul_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, extMul_add_right, ih]

lemma extOf_evenMul {n : ℕ} (A B : EvenExt n ℂ) :
    extOf (A * B).coeff = extMul (extOf A.coeff) (extOf B.coeff) := by
  funext M
  by_cases hM : Even M.card
  · unfold extOf coefficient extMul
    simp only [hM, dite_true]
    rw [evenMul_coeff_eq]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hI : Even I.card
    · by_cases hMI : Even (M \ I).card
      · simp [hI, hMI, evenCoeff_of_even _ ⟨I, hI⟩, evenCoeff_of_even _ ⟨M \ I, hMI⟩]
      · simp [hI, hMI, evenCoeff_of_not_even _ hMI]
    · simp [hI, evenCoeff_of_not_even _ hI]
  · unfold extOf coefficient extMul
    simp only [hM, dite_false]
    symm
    apply Finset.sum_eq_zero; intro I hI
    have hIM : I ⊆ M := Finset.mem_powerset.mp hI
    by_cases hIev : Even I.card
    · have hnot : ¬ Even (M \ I).card := by
        intro hMI
        have hc := Finset.card_sdiff_add_card_eq_card hIM
        rcases hIev with ⟨a, ha⟩
        rcases hMI with ⟨b, hb⟩
        exact hM ⟨a + b, by omega⟩
      simp [hIev, hnot]
    · simp [hIev]

/-- Leibniz rule for `contract1 i` on products of even spinors `A * B`. -/
lemma contract1_evenMul {n : ℕ} (i : Fin n) (A B : EvenExt n ℂ) :
    contract1 i (extOf (A * B).coeff) =
      extMul (contract1 i (extOf A.coeff)) (extOf B.coeff) +
      extMul (extOf A.coeff) (contract1 i (extOf B.coeff)) := by
  funext M
  rw [extOf_evenMul]
  by_cases hiM : i ∈ M
  · -- LHS = 0; RHS cancels by bijection `J ↦ insert i J` between `i ∉ J` and `i ∈ I`
    have hlhs : contract1 i (extMul (extOf A.coeff) (extOf B.coeff)) M = 0 := by
      unfold contract1; simp [hiM]
    rw [hlhs]
    change 0 = extMul (contract1 i (extOf A.coeff)) (extOf B.coeff) M +
      extMul (extOf A.coeff) (contract1 i (extOf B.coeff)) M
    unfold extMul
    have h1 : ∑ J ∈ M.powerset, wSign ℂ J (M \ J) * contract1 i (extOf A.coeff) J * extOf B.coeff (M \ J) =
        ∑ J ∈ M.powerset.filter (fun J => i ∉ J),
          wSign ℂ J (M \ J) * bitSign ℂ i J * extOf A.coeff (insert i J) * extOf B.coeff (M \ J) := by
      rw [← Finset.sum_filter_add_sum_filter_not M.powerset (fun J => i ∉ J)]
      have hzero : ∑ J ∈ M.powerset.filter (fun J => ¬ i ∉ J),
          wSign ℂ J (M \ J) * contract1 i (extOf A.coeff) J * extOf B.coeff (M \ J) = 0 := by
        apply Finset.sum_eq_zero; intro J hJ
        have hiJ : i ∈ J := not_not.mp (Finset.mem_filter.mp hJ).2
        have hc0 : contract1 i (extOf A.coeff) J = 0 := by unfold contract1; simp [hiJ]
        rw [hc0, mul_zero, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun J hJ => ?_
      have hiJ : i ∉ J := (Finset.mem_filter.mp hJ).2
      unfold contract1; simp only [hiJ, not_false_eq_true, ↓reduceIte]; ring
    have h2 : ∑ I ∈ M.powerset, wSign ℂ I (M \ I) * extOf A.coeff I * contract1 i (extOf B.coeff) (M \ I) =
        ∑ I ∈ M.powerset.filter (fun I => i ∈ I),
          wSign ℂ I (M \ I) * extOf A.coeff I * (bitSign ℂ i (M \ I) * extOf B.coeff (insert i (M \ I))) := by
      rw [← Finset.sum_filter_add_sum_filter_not M.powerset (fun I => i ∈ I)]
      have hzero : ∑ I ∈ M.powerset.filter (fun I => i ∉ I),
          wSign ℂ I (M \ I) * extOf A.coeff I * contract1 i (extOf B.coeff) (M \ I) = 0 := by
        apply Finset.sum_eq_zero; intro I hI
        have hiI : i ∉ I := (Finset.mem_filter.mp hI).2
        have hiMI : i ∈ M \ I := Finset.mem_sdiff.mpr ⟨hiM, hiI⟩
        unfold contract1; simp [hiMI]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun I hI => ?_
      have hiI : i ∈ I := (Finset.mem_filter.mp hI).2
      have hiMI : i ∉ M \ I := fun h => (Finset.mem_sdiff.mp h).2 hiI
      unfold contract1; simp [hiMI]
    rw [h1, h2]
    have hbij : ∑ I ∈ M.powerset.filter (fun I => i ∈ I),
          wSign ℂ I (M \ I) * extOf A.coeff I * (bitSign ℂ i (M \ I) * extOf B.coeff (insert i (M \ I))) =
        ∑ J ∈ M.powerset.filter (fun J => i ∉ J),
          -(wSign ℂ J (M \ J) * bitSign ℂ i J * extOf A.coeff (insert i J) * extOf B.coeff (M \ J)) := by
      symm
      refine Finset.sum_bij (fun J _ => insert i J) ?_ ?_ ?_ ?_
      · intro J hJ
        have hJM : J ⊆ M := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiM hJM),
          Finset.mem_insert_self i J⟩
      · intro J1 hJ1 J2 hJ2 heq
        have h1' : i ∉ J1 := (Finset.mem_filter.mp hJ1).2
        have h2' : i ∉ J2 := (Finset.mem_filter.mp hJ2).2
        have := congrArg (fun S => S.erase i) heq
        simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
      · intro I hI
        have hIM : I ⊆ M := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
        have hiI : i ∈ I := (Finset.mem_filter.mp hI).2
        refine ⟨I.erase i, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.Subset.trans (Finset.erase_subset i I) hIM), Finset.notMem_erase i I⟩,
          Finset.insert_erase hiI⟩
      · intro J hJ
        have hiJ : i ∉ J := (Finset.mem_filter.mp hJ).2
        have hJM : J ⊆ M := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
        have hsdiff : insert i (M \ insert i J) = M \ J := by
          ext x; simp only [Finset.mem_insert, Finset.mem_sdiff]
          constructor
          · rintro (rfl | ⟨hxM, hxnot⟩)
            · exact ⟨hiM, hiJ⟩
            · exact ⟨hxM, fun hxJ => hxnot (Or.inr hxJ)⟩
          · rintro ⟨hxM, hxJ⟩
            by_cases hxi : x = i
            · exact Or.inl hxi
            · exact Or.inr ⟨hxM, by simp [hxi, hxJ]⟩
        rw [hsdiff]
        by_cases hAev : Even (insert i J).card
        · have hJodd : Odd J.card := by
            rw [Finset.card_insert_of_notMem hiJ] at hAev
            rcases hAev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
          have hiK : i ∉ M \ insert i J := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self i J)
          have hsign1 : wSign ℂ J (M \ J) * bitSign ℂ i J = -wSign ℂ J (M \ insert i J) := by
            rw [← hsdiff, wSign_insert_right hiK]
            calc wSign ℂ J {i} * wSign ℂ J (M \ insert i J) * bitSign ℂ i J
                = (bitSign ℂ i J * wSign ℂ J {i}) * wSign ℂ J (M \ insert i J) := by ring
              _ = (-1 : ℂ) ^ J.card * wSign ℂ J (M \ insert i J) := by rw [bitSign_mul_wSign_right hiJ]
              _ = -wSign ℂ J (M \ insert i J) := by rw [hJodd.neg_one_pow]; ring
          have hsign2 : wSign ℂ (insert i J) (M \ insert i J) * bitSign ℂ i (M \ insert i J) =
              wSign ℂ J (M \ insert i J) := by
            rw [wSign_insert_left hiJ]
            have hsq : bitSign ℂ i (M \ insert i J) * bitSign ℂ i (M \ insert i J) = 1 := by
              unfold bitSign; rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
            calc bitSign ℂ i (M \ insert i J) * wSign ℂ J (M \ insert i J) * bitSign ℂ i (M \ insert i J)
                = (bitSign ℂ i (M \ insert i J) * bitSign ℂ i (M \ insert i J)) * wSign ℂ J (M \ insert i J) := by ring
              _ = wSign ℂ J (M \ insert i J) := by rw [hsq, one_mul]
          calc -(wSign ℂ J (M \ J) * bitSign ℂ i J * extOf A.coeff (insert i J) * extOf B.coeff (M \ J))
              = -(-wSign ℂ J (M \ insert i J) * extOf A.coeff (insert i J) * extOf B.coeff (M \ J)) := by rw [hsign1]
            _ = wSign ℂ J (M \ insert i J) * extOf A.coeff (insert i J) * extOf B.coeff (M \ J) := by ring
            _ = (wSign ℂ (insert i J) (M \ insert i J) * bitSign ℂ i (M \ insert i J)) *
                  extOf A.coeff (insert i J) * extOf B.coeff (M \ J) := by rw [hsign2]
            _ = _ := by ring
        · have hA0 : extOf A.coeff (insert i J) = 0 := by unfold extOf coefficient; simp [hAev]
          rw [hA0]; ring
    rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
  · -- Case `i ∉ M`: split `(insert i M).powerset` into `i ∈ I` and `i ∉ I`
    have hlhs : contract1 i (extMul (extOf A.coeff) (extOf B.coeff)) M =
        bitSign ℂ i M * extMul (extOf A.coeff) (extOf B.coeff) (insert i M) := by
      unfold contract1; simp [hiM]
    rw [hlhs]
    change bitSign ℂ i M * extMul (extOf A.coeff) (extOf B.coeff) (insert i M) =
      extMul (contract1 i (extOf A.coeff)) (extOf B.coeff) M +
      extMul (extOf A.coeff) (contract1 i (extOf B.coeff)) M
    unfold extMul
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (insert i M).powerset (fun I => i ∈ I)]
    congr 1
    · -- `i ∈ I` matches `extMul (contract1 i A) B`
      refine Finset.sum_bij (fun I _ => I.erase i) ?_ ?_ ?_ ?_
      · intro I hI
        have hIM : I ⊆ insert i M := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
        refine Finset.mem_powerset.mpr fun x hx => ?_
        have hxne : x ≠ i := (Finset.mem_erase.mp hx).1
        exact (Finset.mem_insert.mp (hIM (Finset.mem_of_mem_erase hx))).resolve_left hxne
      · intro I1 hI1 I2 hI2 heq
        have h1 := (Finset.mem_filter.mp hI1).2
        have h2 := (Finset.mem_filter.mp hI2).2
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · intro J hJ
        have hJM : J ⊆ M := Finset.mem_powerset.mp hJ
        have hiJ : i ∉ J := fun h => hiM (hJM h)
        refine ⟨insert i J, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset_insert i hJM), Finset.mem_insert_self i J⟩, Finset.erase_insert hiJ⟩
      · intro I hI
        have hIM : I ⊆ insert i M := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
        have hiI : i ∈ I := (Finset.mem_filter.mp hI).2
        let J := I.erase i
        have hiJ : i ∉ J := Finset.notMem_erase i I
        have hJM : J ⊆ M := fun x hx =>
          (Finset.mem_insert.mp (hIM (Finset.mem_of_mem_erase hx))).resolve_left (Finset.mem_erase.mp hx).1
        have hMJ : (insert i M) \ I = M \ J := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, J, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | hxM, hxI⟩
            · exact absurd hiI hxI
            · exact ⟨hxM, fun ⟨_, hx⟩ => hxI hx⟩
          · rintro ⟨hxM, hxJ⟩
            refine ⟨Or.inr hxM, fun hxI => ?_⟩
            by_cases hxi : x = i
            · exact hiM (hxi ▸ hxM)
            · exact hxJ ⟨hxi, hxI⟩
        have hIeq : insert i J = I := Finset.insert_erase hiI
        have hdisj : Disjoint J (M \ J) := Finset.disjoint_sdiff
        have hunion : J ∪ (M \ J) = M := Finset.union_sdiff_of_subset hJM
        have hbit : bitSign ℂ i M = bitSign ℂ i J * bitSign ℂ i (M \ J) := by
          conv_lhs => rw [← hunion]
          exact bitSign_union hdisj
        have hw : wSign ℂ I (M \ J) = bitSign ℂ i (M \ J) * wSign ℂ J (M \ J) := by
          rw [← hIeq, wSign_insert_left hiJ]
        have hsq : bitSign ℂ i (M \ J) * bitSign ℂ i (M \ J) = 1 := by
          unfold bitSign; rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
        change bitSign ℂ i M * (wSign ℂ I (insert i M \ I) * extOf A.coeff I * extOf B.coeff (insert i M \ I)) =
          wSign ℂ J (M \ J) * contract1 i (extOf A.coeff) J * extOf B.coeff (M \ J)
        unfold contract1
        simp only [hiJ, not_false_eq_true, ↓reduceIte, hIeq, hMJ, hbit, hw]
        calc bitSign ℂ i J * bitSign ℂ i (M \ J) *
              (bitSign ℂ i (M \ J) * wSign ℂ J (M \ J) * extOf A.coeff I * extOf B.coeff (M \ J))
            = (bitSign ℂ i (M \ J) * bitSign ℂ i (M \ J)) *
              (wSign ℂ J (M \ J) * (bitSign ℂ i J * extOf A.coeff I) * extOf B.coeff (M \ J)) := by ring
          _ = wSign ℂ J (M \ J) * (bitSign ℂ i J * extOf A.coeff I) * extOf B.coeff (M \ J) := by
              rw [hsq, one_mul]
    · -- `i ∉ I` matches `extMul A (contract1 i B)`
      refine Finset.sum_bij (fun I _ => I) ?_ ?_ ?_ ?_
      · intro I hI
        have hIM : I ⊆ insert i M := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
        have hiI : i ∉ I := (Finset.mem_filter.mp hI).2
        refine Finset.mem_powerset.mpr fun x hx =>
          (Finset.mem_insert.mp (hIM hx)).resolve_left (fun h => hiI (h ▸ hx))
      · intro _ _ _ _ h; exact h
      · intro I hI
        have hIM : I ⊆ M := Finset.mem_powerset.mp hI
        have hiI : i ∉ I := fun h => hiM (hIM h)
        exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.Subset.trans hIM (Finset.subset_insert i M)), hiI⟩, rfl⟩
      · intro I hI
        have hIM : I ⊆ insert i M := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
        have hiI : i ∉ I := (Finset.mem_filter.mp hI).2
        have hIM' : I ⊆ M := fun x hx =>
          (Finset.mem_insert.mp (hIM hx)).resolve_left (fun h => hiI (h ▸ hx))
        have hiMI : i ∉ M \ I := fun h => hiM (Finset.mem_sdiff.mp h).1
        have hsd : (insert i M) \ I = insert i (M \ I) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxM, hxI⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxM, hxI⟩
          · rintro (rfl | ⟨hxM, hxI⟩)
            · exact ⟨Or.inl rfl, hiI⟩
            · exact ⟨Or.inr hxM, hxI⟩
        rw [hsd]
        unfold contract1
        simp only [hiMI, ↓reduceIte]
        by_cases hIev : Even I.card
        · have hdisj : Disjoint I (M \ I) := Finset.disjoint_sdiff
          have hunion : I ∪ (M \ I) = M := Finset.union_sdiff_of_subset hIM'
          have hbit : bitSign ℂ i M = bitSign ℂ i I * bitSign ℂ i (M \ I) := by
            conv_lhs => rw [← hunion]
            exact bitSign_union hdisj
          have hw : wSign ℂ I (insert i (M \ I)) = wSign ℂ I {i} * wSign ℂ I (M \ I) :=
            wSign_insert_right hiMI
          rw [hbit, hw]
          have hev1 : bitSign ℂ i I * wSign ℂ I {i} = 1 := by
            rw [bitSign_mul_wSign_right hiI, hIev.neg_one_pow]
          calc bitSign ℂ i I * bitSign ℂ i (M \ I) *
                (wSign ℂ I {i} * wSign ℂ I (M \ I) * extOf A.coeff I * extOf B.coeff (insert i (M \ I)))
              = (bitSign ℂ i I * wSign ℂ I {i}) *
                (wSign ℂ I (M \ I) * extOf A.coeff I * (bitSign ℂ i (M \ I) * extOf B.coeff (insert i (M \ I)))) := by ring
            _ = wSign ℂ I (M \ I) * extOf A.coeff I * (bitSign ℂ i (M \ I) * extOf B.coeff (insert i (M \ I))) := by
                rw [hev1, one_mul]
        · have hA0 : extOf A.coeff I = 0 := by unfold extOf coefficient; simp [hIev]
          rw [hA0]; ring

/-- Interior contraction map `M_A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)` of a degree-2 element `A`. -/
noncomputable def deg2ContractionMap {n : ℕ} (A : EvenExt n ℂ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun w i := - ∑ j : Fin n, w j * contract1 j (extOf A.coeff) {i}
  map_add' u v := by
    funext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add]
  map_smul' c w := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum, mul_neg]

lemma cliffordCoefficient_singleton {n : ℕ} (s : HalfSpin n) (v : SplitSpace n) (i : Fin n) :
    cliffordCoefficient s v ⟨{i}, by simp⟩ =
      v.1 i * s (evenEmpty n) + ∑ j : Fin n, v.2 j * contract1 j (extOf s) {i} := by
  unfold cliffordCoefficient
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hc0 : contract1 i (extOf s) {i} = 0 := by unfold contract1; simp
  rw [hc0, mul_zero, zero_add]
  congr 1
  · simp only [Finset.mem_singleton, ↓reduceIte, Finset.erase_singleton]
    have hfilt : ({i} : Finset (Fin n)).filter (· < i) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      intro hj; rw [hj]; exact lt_irrefl i
    have hcoef : coefficient s ∅ = s (evenEmpty n) := by unfold coefficient; simp [evenEmpty]
    rw [hfilt, Finset.card_empty, pow_zero, one_mul, hcoef]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hnot : j ∉ ({i} : Finset (Fin n)) := by simp [hne]
    unfold contract1 bitSign extOf
    simp only [hnot, not_false_eq_true, ↓reduceIte]; ring

lemma annihilator_expEven_fst_eq {n : ℕ} {c : ℂ} (hc : c ≠ 0) {A : EvenExt n ℂ} (hA : isDeg 1 A)
    {v : SplitSpace n} (hv : v ∈ annihilator (c • expEven A).coeff) :
    v.1 = deg2ContractionMap A v.2 := by
  funext i
  have hcl := (mem_annihilator_iff _ _).mp hv ⟨{i}, by simp⟩
  rw [cliffordCoefficient_singleton] at hcl
  have h0 : (c • expEven A).coeff (evenEmpty n) = c := by
    have h1 := congrArg (fun x : EvenExt n ℂ => x.coeff (evenEmpty n)) (degPart_expEven hA 0)
    change (if (∅ : Finset (Fin n)).card = 2 * 0 then (expEven A).coeff (evenEmpty n) else 0) = _ at h1
    simp only [Finset.card_empty, Nat.mul_zero, ↓reduceIte, Nat.factorial_zero, Nat.cast_one,
      inv_one, map_one, pow_zero, one_smul] at h1
    change c * (expEven A).coeff (evenEmpty n) = c
    rw [h1]; change c * (if (∅ : Finset (Fin n)) = ∅ then (1 : ℂ) else 0) = c; simp
  have hc_term : ∀ j : Fin n,
      contract1 j (extOf (c • expEven A).coeff) {i} = c * contract1 j (extOf A.coeff) {i} := by
    intro j
    unfold contract1
    by_cases hji : j ∈ ({i} : Finset (Fin n))
    · simp [hji]
    · simp only [hji, not_false_eq_true, ↓reduceIte]
      have hne : j ≠ i := by simpa using hji
      have hcard : (insert j ({i} : Finset (Fin n))).card = 2 := Finset.card_pair hne
      have hev : Even (insert j ({i} : Finset (Fin n))).card := ⟨1, by omega⟩
      have hdeg1 := congrArg (fun x : EvenExt n ℂ => x.coeff ⟨insert j {i}, hev⟩) (degPart_expEven hA 1)
      simp only [degPart, hcard, Nat.mul_one, ↓reduceIte, Nat.factorial_one, Nat.cast_one, inv_one,
        Algebra.algebraMap_self, RingHom.id_apply, pow_one, one_smul] at hdeg1
      unfold extOf coefficient
      simp only [hev, dite_true]
      change bitSign ℂ j {i} * (c * (expEven A).coeff ⟨insert j {i}, hev⟩) =
        c * (bitSign ℂ j {i} * A.coeff ⟨insert j {i}, hev⟩)
      rw [hdeg1]; ring
  simp_rw [h0, hc_term] at hcl
  have hfac : c * (v.1 i + ∑ j : Fin n, v.2 j * contract1 j (extOf A.coeff) {i}) = 0 := by
    calc c * (v.1 i + ∑ j : Fin n, v.2 j * contract1 j (extOf A.coeff) {i})
        = v.1 i * c + ∑ j : Fin n, v.2 j * (c * contract1 j (extOf A.coeff) {i}) := by
          rw [mul_add, Finset.mul_sum]; congr 1
          · ring
          · refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := hcl
  have hzero := (mul_eq_zero.mp hfac).resolve_left hc
  change v.1 i = - ∑ j : Fin n, v.2 j * contract1 j (extOf A.coeff) {i}
  exact eq_neg_of_add_eq_zero_left hzero

/-- If the contraction map of a degree-2 element `D` has rank at most `4`, then `D ^ 3 = 0`. -/
lemma deg2_cube_eq_zero_of_rank_le_four {n : ℕ} {D : EvenExt n ℂ} (hD : isDeg 1 D)
    (hrank : Module.finrank ℂ (LinearMap.range (deg2ContractionMap D)) ≤ 4) :
    D ^ 3 = 0 := by
  apply EvenExt.ext; intro I
  by_cases hcard : I.val.card = 6
  · -- Subspace `W_I` of vectors supported in `I` has finrank 6 > 4 ≥ rank(M_D)
    let W : Submodule ℂ (Fin n → ℂ) :=
      { carrier := {w | ∀ j, j ∉ I.val → w j = 0}
        zero_mem' := fun _ _ => rfl
        add_mem' := fun hu hv j hj => by simp [hu j hj, hv j hj]
        smul_mem' := fun c _ hu j hj => by simp [hu j hj] }
    have hW_dim : Module.finrank ℂ W = 6 := by
      let e : W ≃ₗ[ℂ] ({j : Fin n // j ∈ I.val} → ℂ) :=
        { toFun := fun w j => w.1 j.1
          invFun := fun f => ⟨fun j => if h : j ∈ I.val then f ⟨j, h⟩ else 0,
            fun j hj => by simp [hj]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun w => by
            apply Subtype.ext; funext j
            by_cases hj : j ∈ I.val
            · simp [hj]
            · simp [hj, w.2 j hj]
          right_inv := fun f => by funext j; simp [j.2] }
      rw [e.finrank_eq, Module.finrank_pi_fintype]
      simp [Module.finrank_self, Fintype.card_coe, hcard]
    let f : W →ₗ[ℂ] LinearMap.range (deg2ContractionMap D) :=
      (deg2ContractionMap D).rangeRestrict.comp W.subtype
    have hnot_inj : ¬ Function.Injective f := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    rw [injective_iff_map_eq_zero] at hnot_inj
    push Not at hnot_inj
    obtain ⟨⟨w, hwW⟩, hwker, hwne⟩ := hnot_inj
    have hw_ne : w ≠ 0 := fun h0 => hwne (Subtype.ext h0)
    have hMDw : deg2ContractionMap D w = 0 := congrArg Subtype.val hwker
    -- Hence `∑ j, w j • contract1 j (extOf D.coeff) = 0` on ALL subsets!
    have hcontrD : ∑ j : Fin n, w j • contract1 j (extOf D.coeff) = 0 := by
      funext M
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      by_cases hM1 : M.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hM1
        have hi := congrFun hMDw i
        change - ∑ j : Fin n, w j * contract1 j (extOf D.coeff) {i} = 0 at hi
        exact neg_eq_zero.mp hi
      · apply Finset.sum_eq_zero; intro j _
        unfold contract1
        by_cases hj : j ∈ M
        · simp [hj]
        · simp only [hj, not_false_eq_true, ↓reduceIte]
          have hcard_ins : (insert j M).card ≠ 2 := by
            rw [Finset.card_insert_of_notMem hj]; omega
          have hD0 : extOf D.coeff (insert j M) = 0 := by
            unfold extOf coefficient
            by_cases hev : Even (insert j M).card
            · simp only [hev, dite_true]; exact hD ⟨insert j M, hev⟩ (by omega)
            · simp [hev]
          rw [hD0, mul_zero, mul_zero]
    -- By Leibniz rule `contract1_evenMul`, `∑ j, w j • contract1 j (extOf (D ^ 3).coeff) = 0`!
    have hcontr_mul : ∀ A B : EvenExt n ℂ,
        (∑ j : Fin n, w j • contract1 j (extOf A.coeff) = 0) →
        (∑ j : Fin n, w j • contract1 j (extOf B.coeff) = 0) →
        ∑ j : Fin n, w j • contract1 j (extOf (A * B).coeff) = 0 := by
      intro A B hA0 hB0
      have h1 : ∑ j : Fin n, w j • contract1 j (extOf (A * B).coeff) =
          extMul (∑ j : Fin n, w j • contract1 j (extOf A.coeff)) (extOf B.coeff) +
          extMul (extOf A.coeff) (∑ j : Fin n, w j • contract1 j (extOf B.coeff)) := by
        simp_rw [contract1_evenMul, smul_add, Finset.sum_add_distrib,
          extMul_sum_left, extMul_sum_right, extMul_smul_left, extMul_smul_right]
      rw [h1, hA0, hB0, extMul_zero_left, extMul_zero_right, add_zero]
    have hcontrD3 : ∑ j : Fin n, w j • contract1 j (extOf (D ^ 3).coeff) = 0 := by
      rw [show D ^ 3 = D * (D * D) by ring]
      exact hcontr_mul D (D * D) hcontrD (hcontr_mul D D hcontrD hcontrD)
    -- Pick `i0 ∈ I` with `w i0 ≠ 0`, evaluate `hcontrD3` at `I.val.erase i0`!
    have hex : ∃ i0 : Fin n, w i0 ≠ 0 := by
      by_contra h; push Not at h; exact hw_ne (funext h)
    obtain ⟨i0, hi0_ne⟩ := hex
    have hi0_mem : i0 ∈ I.val := by
      by_contra hnot; exact hi0_ne (hwW i0 hnot)
    have hev := congrFun hcontrD3 (I.val.erase i0)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    rw [Finset.sum_eq_single i0] at hev
    · unfold contract1 at hev
      simp only [Finset.notMem_erase, not_false_eq_true, ↓reduceIte, Finset.insert_erase hi0_mem] at hev
      have hxe : extOf (D ^ 3).coeff I.val = (D ^ 3).coeff I := by
        unfold extOf coefficient; simp [I.property]
      rw [hxe] at hev
      have hbs : bitSign ℂ i0 (I.val.erase i0) ≠ 0 := by
        unfold bitSign; exact pow_ne_zero _ (by norm_num)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left hi0_ne)).resolve_left hbs
    · intro j _ hne
      by_cases hjI : j ∈ I.val
      · have hj_er : j ∈ I.val.erase i0 := Finset.mem_erase.mpr ⟨hne, hjI⟩
        unfold contract1; simp [hj_er]
      · rw [hwW j hjI, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i0) h
  · exact isDeg_pow hD 3 I (by omega)

/-- `distanceTwoCone n ⊆ detectorE n`. -/
lemma distanceTwoCone_subset_detectorE {n : ℕ} :
    distanceTwoCone n ⊆ detectorE n := by
  apply detectorE_zariskiClosed
  rintro s ⟨a, ha, b, hb, ha_ne, hb_ne, hdist, rfl⟩
  -- It suffices to prove for every `K` (`6 ≤ |K|`) and every `G` that
  -- `(G (a + b))_∅ * (zTil (G (a + b)))_K = 0`
  intro G hG0 K hK
  let P : MvPolynomial (EvenIndex n) ℂ :=
    MvPolynomial.X (evenEmpty n) * (zTil (XEven n)).coeff K
  have hevalP : ∀ x : HalfSpin n, MvPolynomial.eval x P =
      x (evenEmpty n) * (zTil (⟨x⟩ : EvenExt n ℂ)).coeff K := by
    intro x
    dsimp only [P]
    rw [map_mul, MvPolynomial.eval_X]
    congr 1
    have hC : ∀ c : ℂ, MvPolynomial.eval x (algebraMap ℂ (MvPolynomial (EvenIndex n) ℂ) c) =
        algebraMap ℂ ℂ c := fun c => by simp
    change (mapEvenExt (MvPolynomial.eval x) (zTil (XEven n))).coeff K = _
    rw [mapEvenExt_zTil _ hC, eval_XEven]
  -- Apply `eval_zero_on_pair_of_generic` to the `CliffordSym`-invariant predicate `S`
  let S : HalfSpin n → HalfSpin n → Prop := fun x y =>
    x ∈ pureCone n ∧ y ∈ pureCone n ∧ Module.finrank ℂ ↥(annihilator x ⊓ annihilator y) = n - 4
  have hS_inv : ∀ (H : CliffordSym n) (x y : HalfSpin n), S x y → S (H.halfEquiv x) (H.halfEquiv y) := by
    intro H x y ⟨hx, hy, hd⟩
    refine ⟨(H.mem_pureCone_iff x).mpr hx, (H.mem_pureCone_iff y).mpr hy, ?_⟩
    rw [H.finrank_annihilator_inf, hd]
  have hgeneric : ∀ x y : HalfSpin n, S x y →
      x (evenEmpty n) ≠ 0 → y (evenEmpty n) ≠ 0 → (x + y) (evenEmpty n) ≠ 0 →
      MvPolynomial.eval (x + y) P = 0 := by
    intro x y ⟨hx, hy, hd⟩ hx0 hy0 hxy0
    rw [hevalP]
    let A : EvenExt n ℂ := (x (evenEmpty n))⁻¹ • degPart 1 (⟨x⟩ : EvenExt n ℂ)
    have hA : isDeg 1 A := fun I hI => by
      change (x (evenEmpty n))⁻¹ * (degPart 1 ⟨x⟩).coeff I = 0
      rw [degPart_isDeg 1 ⟨x⟩ I hI, mul_zero]
    have hx_eq : (⟨x⟩ : EvenExt n ℂ) = x (evenEmpty n) • expEven A := pureCone_bigCell hx hx0
    let B : EvenExt n ℂ := (y (evenEmpty n))⁻¹ • degPart 1 (⟨y⟩ : EvenExt n ℂ)
    have hB : isDeg 1 B := fun I hI => by
      change (y (evenEmpty n))⁻¹ * (degPart 1 ⟨y⟩).coeff I = 0
      rw [degPart_isDeg 1 ⟨y⟩ I hI, mul_zero]
    have hy_eq : (⟨y⟩ : EvenExt n ℂ) = y (evenEmpty n) • expEven B := pureCone_bigCell hy hy0
    let D : EvenExt n ℂ := A - B
    have hD : isDeg 1 D := fun I hI => by
      change A.coeff I - B.coeff I = 0; rw [hA I hI, hB I hI, sub_zero]
    -- Project `annihilator x ⊓ annihilator y` injectively into `ker (deg2ContractionMap D)`
    have hker : ∀ v : SplitSpace n, v ∈ annihilator x ⊓ annihilator y →
        v.1 = deg2ContractionMap A v.2 ∧ v.2 ∈ LinearMap.ker (deg2ContractionMap D) := by
      intro v ⟨hvx, hvy⟩
      have hx_fun : x = (x (evenEmpty n) • expEven A).coeff := congrArg EvenExt.coeff hx_eq
      have hy_fun : y = (y (evenEmpty n) • expEven B).coeff := congrArg EvenExt.coeff hy_eq
      have hv1A : v.1 = deg2ContractionMap A v.2 := annihilator_expEven_fst_eq hx0 hA (hx_fun ▸ hvx)
      have hv1B : v.1 = deg2ContractionMap B v.2 := annihilator_expEven_fst_eq hy0 hB (hy_fun ▸ hvy)
      refine ⟨hv1A, ?_⟩
      rw [LinearMap.mem_ker]
      funext i
      have heq := congrFun (hv1A.symm.trans hv1B) i
      change - ∑ j : Fin n, v.2 j * contract1 j (extOf D.coeff) {i} = 0
      have hsub : ∀ j : Fin n, contract1 j (extOf D.coeff) {i} =
          contract1 j (extOf A.coeff) {i} - contract1 j (extOf B.coeff) {i} := by
        intro j
        have hext : extOf D.coeff = extOf A.coeff - extOf B.coeff := by
          funext M; unfold extOf coefficient
          simp only [Pi.sub_apply]
          by_cases h : Even M.card
          · simp only [h, dite_true]; rfl
          · simp [h]
        rw [hext, contract1_sub]; rfl
      simp_rw [hsub, mul_sub, Finset.sum_sub_distrib]
      change - ∑ j : Fin n, v.2 j * contract1 j (extOf A.coeff) {i} =
        - ∑ j : Fin n, v.2 j * contract1 j (extOf B.coeff) {i} at heq
      linear_combination heq
    let proj : ↥(annihilator x ⊓ annihilator y) →ₗ[ℂ] LinearMap.ker (deg2ContractionMap D) :=
      { toFun := fun v => ⟨v.1.2, (hker v.1 v.2).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hproj_inj : Function.Injective proj := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv2 : v.1.2 = 0 := congrArg Subtype.val hv
      have hv1 : v.1.1 = 0 := by
        rw [(hker v.1 v.2).1, hv2, map_zero]
      exact Subtype.ext (Prod.ext hv1 hv2)
    have hle_ker : n - 4 ≤ Module.finrank ℂ (LinearMap.ker (deg2ContractionMap D)) := by
      rw [← hd]; exact LinearMap.finrank_le_finrank_of_injective hproj_inj
    have hrn := LinearMap.finrank_range_add_finrank_ker (deg2ContractionMap D)
    have hdom : Module.finrank ℂ (Fin n → ℂ) = n := by
      rw [Module.finrank_pi_fintype]; simp [Module.finrank_self]
    rw [hdom] at hrn
    have hrank : Module.finrank ℂ (LinearMap.range (deg2ContractionMap D)) ≤ 4 := by omega
    have hD3 : D ^ 3 = 0 := deg2_cube_eq_zero_of_rank_le_four hD hrank
    -- Now compute `(zTil ⟨x + y⟩).coeff K = 0` using `zVal_honest_secant` and `D ^ 3 = 0`
    let s0 : ℂ := (x + y) (evenEmpty n)
    let lam : ℂ := x (evenEmpty n) / s0
    let mu : ℂ := y (evenEmpty n) / s0
    have hsum : lam + mu = 1 := by
      dsimp only [lam, mu]; rw [← add_div]; exact div_self hxy0
    let snorm : EvenExt n ℂ := lam • expEven A + mu • expEven B
    have hsnorm_eq : snorm = s0⁻¹ • (⟨x + y⟩ : EvenExt n ℂ) := by
      apply EvenExt.ext; intro I
      have hxI := congrArg (fun u : EvenExt n ℂ => u.coeff I) hx_eq
      have hyI := congrArg (fun u : EvenExt n ℂ => u.coeff I) hy_eq
      change lam * (expEven A).coeff I + mu * (expEven B).coeff I = s0⁻¹ * (x I + y I)
      change x I = x (evenEmpty n) * (expEven A).coeff I at hxI
      change y I = y (evenEmpty n) * (expEven B).coeff I at hyI
      rw [hxI, hyI]; dsimp only [lam, mu]; field_simp [hxy0]
    have hzVal_eq : zVal (⟨x + y⟩ : EvenExt n ℂ) = zVal snorm := by
      have hsn0 : snorm.coeff (evenEmpty n) = 1 := by
        rw [hsnorm_eq]; change s0⁻¹ * s0 = 1; exact inv_mul_cancel₀ hxy0
      have hy_eq' : yVal (⟨x + y⟩ : EvenExt n ℂ) = yVal snorm := by
        unfold yVal; rw [hsn0, inv_one, one_smul, one_smul, hsnorm_eq, degPart_smul]
      unfold zVal YValInv YVal; rw [hy_eq']
    rcases K.property with ⟨k, hk⟩
    have hk3 : 3 ≤ k := by omega
    have hDk : D ^ k = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk3
      rw [pow_add, hD3, mul_zero]
    have hzK0 : (zTil (⟨x + y⟩ : EvenExt n ℂ)).coeff K = 0 := by
      rw [zTil_eq_scaleDeg_zVal hxy0, scaleDeg_coeff, hzVal_eq]
      have hdeg := congrArg (fun u : EvenExt n ℂ => u.coeff K) (zVal_honest_secant hsum hA hB k (by omega))
      simp only [degPart, show K.val.card = 2 * k by omega, ↓reduceIte] at hdeg
      rw [hdeg]
      change (s0 ^ 2) ^ (K.val.card / 2) * (_ * (D ^ k).coeff K) = 0
      rw [hDk]; change _ * (_ * (0 : ℂ)) = 0; ring
    rw [hzK0, mul_zero]
  have hGa_ne : G.halfEquiv a ≠ 0 := fun h0 => ha_ne (G.halfEquiv.injective (by rw [h0, map_zero]))
  have hGb_ne : G.halfEquiv b ≠ 0 := fun h0 => hb_ne (G.halfEquiv.injective (by rw [h0, map_zero]))
  have hGab_ne : G.halfEquiv a + G.halfEquiv b ≠ 0 := by
    rw [← map_add]; intro h0; rw [h0] at hG0; exact hG0 rfl
  have hP0 := eval_zero_on_pair_of_generic S hS_inv P hgeneric
    (G.halfEquiv a) (G.halfEquiv b) (hS_inv G a b ⟨ha, hb, hdist⟩) hGa_ne hGb_ne hGab_ne
  rw [← map_add, hevalP] at hP0
  exact (mul_eq_zero.mp hP0).resolve_left hG0

/-!
### Part 7C: Orbit Classification of `detectorE n` (`E \ {0} = G · 1 ∪ G · (1 + e_U)`)
-/

/-- Basis half-spinor supported on a single even subset `U`. -/
def eBasis {n : ℕ} (U : EvenIndex n) : HalfSpin n :=
  fun I => if I = U then 1 else 0

/-- Pair contraction operator on `EvenExt n ℂ`. -/
noncomputable def contractPair {n : ℕ} (a b : Fin n) (x : EvenExt n ℂ) : EvenExt n ℂ :=
  ⟨fun I => contract1 a (contract1 b (extOf x.coeff)) I.val⟩

lemma contractPair_apply {n : ℕ} (a b : Fin n) (hab : a ≠ b) (x : EvenExt n ℂ) (I : EvenIndex n) :
    (contractPair a b x).coeff I =
      if h : a ∉ I.val ∧ b ∉ I.val then
        bitSign ℂ a I.val * bitSign ℂ b (insert a I.val) *
          x.coeff ⟨insert b (insert a I.val), by
            have hb_not : b ∉ insert a I.val := by simp [hab.symm, h.2]
            rw [Finset.card_insert_of_notMem hb_not, Finset.card_insert_of_notMem h.1]
            rcases I.property with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩⟩
      else 0 := by
  change contract1 a (contract1 b (extOf x.coeff)) I.val = _
  unfold contract1
  by_cases ha : a ∈ I.val
  · simp [ha]
  · by_cases hb : b ∈ I.val
    · have hb' : b ∈ insert a I.val := Finset.mem_insert_of_mem hb
      simp [ha, hb, hb']
    · have hb' : b ∉ insert a I.val := by simp [hab.symm, hb]
      simp only [ha, hb, hb', not_false_eq_true, and_self, ↓reduceIte, ↓reduceDIte]
      have hev : Even (insert b (insert a I.val)).card := by
        rw [Finset.card_insert_of_notMem hb', Finset.card_insert_of_notMem ha]
        rcases I.property with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
      unfold extOf coefficient
      simp only [hev, dite_true]; ring

lemma contractPair_isDeg {n : ℕ} (a b : Fin n) (hab : a ≠ b) {k : ℕ} {x : EvenExt n ℂ}
    (hx : isDeg (k + 1) x) : isDeg k (contractPair a b x) := by
  intro I hI
  rw [contractPair_apply a b hab]
  split_ifs with h
  · have hb' : b ∉ insert a I.val := by simp [hab.symm, h.2]
    have hcard : (insert b (insert a I.val)).card ≠ 2 * (k + 1) := by
      rw [Finset.card_insert_of_notMem hb', Finset.card_insert_of_notMem h.1]; omega
    rw [hx _ hcard, mul_zero]
  · rfl

lemma symContract_halfEquiv_eq {n : ℕ} (a b : Fin n) (hab : a ≠ b) (t : ℂ) (s : HalfSpin n) :
    (⟨(symContract a b hab t).halfEquiv s⟩ : EvenExt n ℂ) = ⟨s⟩ + t • contractPair a b ⟨s⟩ := by
  apply EvenExt.ext; intro I
  change (extOf s I.val + t * contract1 a (contract1 b (extOf s)) I.val) =
    s I + t * contract1 a (contract1 b (extOf s)) I.val
  have hxe : extOf s I.val = s I := by unfold extOf coefficient; simp [I.property]
  rw [hxe]

/-- For `x` with `x_∅ = 1`, `zTil x` and `yTil x` agree in degree 4 and degree 6. -/
lemma zTil_coeff_deg4_deg6_of_scalar_one {n : ℕ} {x : EvenExt n ℂ}
    (hx0 : x.coeff (evenEmpty n) = 1) (I : EvenIndex n) (hI : I.val.card = 4 ∨ I.val.card = 6) :
    (zTil x).coeff I = (yTil x).coeff I := by
  have hI4 : 4 ≤ I.val.card := by omega
  rw [zTil_coeff_eq, if_pos hI4]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hY_lt4 : ∀ J : EvenIndex n, J.val.card < 4 → (1 - YTil x).coeff J = 0 := by
    intro J hJ
    rcases J.property with ⟨k, hk⟩
    have hk2 : k < 2 := by omega
    interval_cases k
    · have hJe : J = evenEmpty n := Subtype.ext (Finset.card_eq_zero.mp (by omega))
      rw [hJe]
      change (if (∅ : Finset (Fin n)) = ∅ then (1 : ℂ) else 0) - (YTil x).coeff (evenEmpty n) = 0
      simp [YTil_coeff_empty]
    · change (if J.val = ∅ then (1 : ℂ) else 0) - (YTil x).coeff J = 0
      have hne : J.val ≠ ∅ := fun h => by rw [h] at hk; simp at hk
      simp [hne, YTil_coeff_deg2 x J (by omega)]
  have hpow_ge2 : ∀ j : ℕ, 2 ≤ j → ((1 - YTil x) ^ j).coeff I = 0 := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [pow_add, pow_two, mul_assoc, evenMul_coeff_eq]
    apply Finset.sum_eq_zero; intro J hJ
    have hJI : J ⊆ I.val := Finset.mem_powerset.mp hJ
    by_cases hJev : Even J.card
    · by_cases hJ4 : J.card < 4
      · rw [evenCoeff_of_even _ ⟨J, hJev⟩, hY_lt4 ⟨J, hJev⟩ hJ4, mul_zero, zero_mul]
      · have hdiff_lt4 : (I.val \ J).card < 4 := by
          have hc := Finset.card_sdiff_add_card_eq_card hJI; omega
        have hdev : Even (I.val \ J).card := even_sdiff hJI I.property hJev
        have hright0 : ((1 - YTil x) * (1 - YTil x) ^ m).coeff ⟨I.val \ J, hdev⟩ = 0 := by
          rw [← pow_succ']
          exact coeff_pow_eq_zero_of_deg0_deg2_zero
            (hY_lt4 (evenEmpty n) (by simp [evenEmpty]))
            (fun M hM => hY_lt4 M (by omega)) (m + 1) (by omega) ⟨I.val \ J, hdev⟩ hdiff_lt4
        rw [evenCoeff_of_even _ ⟨I.val \ J, hdev⟩, hright0, mul_zero]
    · rw [evenCoeff_of_not_even _ hJev, mul_zero, zero_mul]
  have h1sub : (1 - YTilInv x).coeff I = (YTil x).coeff I := by
    unfold YTilInv
    have hn_ge : 1 ≤ n / 2 := by
      have := Finset.card_le_univ I.val; simp [Fintype.card_fin] at this; omega
    have hsplit : Finset.range (n / 2 + 1) =
        insert 0 (insert 1 ((Finset.range (n / 2 + 1)).filter (· ≥ 2))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), pow_zero, pow_one]
    have hrest : (∑ j ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2), (1 - YTil x) ^ j).coeff I = 0 := by
      rw [coeff_sum_evenExt]
      apply Finset.sum_eq_zero; intro j hj
      exact hpow_ge2 j (Finset.mem_filter.mp hj).2
    have h1I : (1 : EvenExt n ℂ).coeff I = 0 := by
      change (if I.val = ∅ then (1 : ℂ) else 0) = 0
      have hne : I.val ≠ ∅ := fun h => by rw [h] at hI4; simp at hI4
      simp [hne]
    change (1 : EvenExt n ℂ).coeff I - ((1 : EvenExt n ℂ).coeff I +
      (((1 : EvenExt n ℂ).coeff I - (YTil x).coeff I) +
        (∑ j ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2), (1 - YTil x) ^ j).coeff I)) = (YTil x).coeff I
    rw [h1I, hrest]; ring
  rw [h1sub]
  let k := I.val.card / 2
  have hk_eq : I.val.card = 2 * k := by omega
  have hk2 : 2 ≤ k := by omega
  have hkn : k ≤ n / 2 := by
    have := Finset.card_le_univ I.val; simp [Fintype.card_fin] at this; omega
  have hY_I : (YTil x).coeff I = (k.factorial : ℂ) * (yTil x).coeff I := by
    unfold YTil
    have h1I : (1 : EvenExt n ℂ).coeff I = 0 := by
      change (if I.val = ∅ then (1 : ℂ) else 0) = 0
      have hne : I.val ≠ ∅ := fun h => by rw [h] at hI4; simp at hI4
      simp [hne]
    change (1 : EvenExt n ℂ).coeff I + _ = _
    rw [h1I, zero_add, coeff_sum_evenExt]
    have hmem : k ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2) := by
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_eq_single k]
    · change (k.factorial : ℂ) * ((x.coeff (evenEmpty n)) ^ (k - 1) *
        (if I.val.card = 2 * k then (yTil x).coeff I else 0)) = _
      rw [hx0, one_pow, one_mul, if_pos hk_eq]
    · intro j _ hj
      change (j.factorial : ℂ) * ((x.coeff (evenEmpty n)) ^ (j - 1) *
        (if I.val.card = 2 * j then (yTil x).coeff I else 0)) = 0
      rw [if_neg (by omega), mul_zero, mul_zero]
    · intro h; exact absurd hmem h
  rw [hY_I]
  have hf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  change (k.factorial : ℂ)⁻¹ * ((k.factorial : ℂ) * (yTil x).coeff I) = (yTil x).coeff I
  field_simp [hf]

/-- Key quadratic identity on `E`: for `s ∈ detectorE n` with `s_∅ = 1, s_2 = 0`,
    `C_{ab}(s_8) = C_{ab}(s_4) * s_4` for all `a ≠ b`. -/
lemma detectorE_contract_quad_eq {n : ℕ} {s : HalfSpin n}
    (hsE : s ∈ detectorE n) (hs0 : s (evenEmpty n) = 1)
    (hs2 : ∀ I : EvenIndex n, I.val.card = 2 → s I = 0)
    (a b : Fin n) (hab : a ≠ b) (I : EvenIndex n) (hI : I.val.card = 6) :
    (contractPair a b (degPart 4 (⟨s⟩ : EvenExt n ℂ))).coeff I =
      (contractPair a b (degPart 2 (⟨s⟩ : EvenExt n ℂ)) * degPart 2 (⟨s⟩ : EvenExt n ℂ)).coeff I := by
  let ω : EvenExt n ℂ := degPart 2 (⟨s⟩ : EvenExt n ℂ)
  let η : EvenExt n ℂ := degPart 4 (⟨s⟩ : EvenExt n ℂ)
  let B : EvenExt n ℂ := contractPair a b ω
  have hB_deg : isDeg 1 B := contractPair_isDeg a b hab (degPart_isDeg 2 _)
  -- First, `s_6 = 0` from `s ∈ detectorE n` with `G = id`
  have hs6 : ∀ J : EvenIndex n, J.val.card = 6 → s J = 0 := by
    intro J hJ
    have h0 := hsE (CliffordSym.id n) (by rw [CliffordSym.id_halfEquiv, hs0]; exact one_ne_zero) J (by omega)
    rw [CliffordSym.id_halfEquiv] at h0
    rw [zTil_coeff_deg4_deg6_of_scalar_one hs0 J (Or.inr hJ)] at h0
    have hy_eq : yTil (⟨s⟩ : EvenExt n ℂ) = ⟨s⟩ := by
      unfold yTil
      have hd1 : degPart 1 (⟨s⟩ : EvenExt n ℂ) = 0 := by
        apply EvenExt.ext; intro M
        change (if M.val.card = 2 * 1 then s M else 0) = 0
        by_cases hM : M.val.card = 2
        · simp [hM, hs2 M hM]
        · simp [show M.val.card ≠ 2 * 1 by omega]
      have hsc : scaleDeg (1 : ℂ) (⟨s⟩ : EvenExt n ℂ) = ⟨s⟩ := by
        apply EvenExt.ext; intro M; change (1 : ℂ) ^ _ * s M = s M; simp
      rw [hd1, neg_zero, expEven_zero, one_mul]
      change scaleDeg (s (evenEmpty n)) (⟨s⟩ : EvenExt n ℂ) = ⟨s⟩
      rw [hs0, hsc]
    rw [hy_eq] at h0
    exact h0
  -- For any `t : ℂ`, apply `symContract a b hab t` to `s`
  have hu_eq : ∀ t : ℂ,
      t * ((contractPair a b η).coeff I - (B * ω).coeff I) +
        (t ^ 3 / 3) * (B ^ 3).coeff I = 0 := by
    intro t
    let u : HalfSpin n := (symContract a b hab t).halfEquiv s
    have hu_vec : (⟨u⟩ : EvenExt n ℂ) = ⟨s⟩ + t • contractPair a b ⟨s⟩ :=
      symContract_halfEquiv_eq a b hab t s
    have hu0 : u (evenEmpty n) = 1 := by
      have h := congrArg (fun x : EvenExt n ℂ => x.coeff (evenEmpty n)) hu_vec
      change u (evenEmpty n) = s (evenEmpty n) + t * (contractPair a b ⟨s⟩).coeff (evenEmpty n) at h
      rw [h, hs0, contractPair_apply a b hab]
      split_ifs with hcond
      · have hcard2 : (insert b (insert a (evenEmpty n).val)).card = 2 := by
          have hb' : b ∉ insert a (∅ : Finset (Fin n)) := by simp [hab.symm]
          change (insert b (insert a (∅ : Finset (Fin n)))).card = 2
          rw [Finset.card_insert_of_notMem hb', Finset.card_insert_of_notMem (by simp)]; simp
        have hs_zero : (⟨s⟩ : EvenExt n ℂ).coeff ⟨insert b (insert a (evenEmpty n).val), by
            have hb' : b ∉ insert a (evenEmpty n).val := by simp [hab.symm, hcond.2]
            rw [Finset.card_insert_of_notMem hb', Finset.card_insert_of_notMem hcond.1]
            exact ⟨1, by simp [evenEmpty]⟩⟩ = 0 := hs2 _ hcard2
        rw [hs_zero]; ring
      · ring
    have hu2 : degPart 1 (⟨u⟩ : EvenExt n ℂ) = t • B := by
      apply EvenExt.ext; intro J
      have h := congrArg (fun x : EvenExt n ℂ => x.coeff J) hu_vec
      change u J = s J + t * (contractPair a b ⟨s⟩).coeff J at h
      change (if J.val.card = 2 * 1 then u J else 0) = t * B.coeff J
      by_cases hJ : J.val.card = 2
      · simp only [hJ, Nat.mul_one, ↓reduceIte, h, hs2 J hJ, zero_add]
        congr 1
        rw [contractPair_apply a b hab, contractPair_apply a b hab]
        split_ifs with hcond
        · congr 1
          have hb' : b ∉ insert a J.val := by simp [hab.symm, hcond.2]
          have hcard4 : (insert b (insert a J.val)).card = 4 := by
            rw [Finset.card_insert_of_notMem hb', Finset.card_insert_of_notMem hcond.1]; omega
          change s _ = if (insert b (insert a J.val)).card = 2 * 2 then s _ else 0
          simp [hcard4]
        · rfl
      · simp only [show J.val.card ≠ 2 * 1 by omega, ↓reduceIte]
        rw [hB_deg J (by omega), mul_zero]
    have hu4 : ∀ J : EvenIndex n, J.val.card = 4 → u J = ω.coeff J := by
      intro J hJ
      have h := congrArg (fun x : EvenExt n ℂ => x.coeff J) hu_vec
      change u J = s J + t * (contractPair a b ⟨s⟩).coeff J at h
      rw [h, contractPair_apply a b hab]
      split_ifs with hcond
      · have hb' : b ∉ insert a J.val := by simp [hab.symm, hcond.2]
        have hcard6 : (insert b (insert a J.val)).card = 6 := by
          rw [Finset.card_insert_of_notMem hb', Finset.card_insert_of_notMem hcond.1]; omega
        have hs6_zero : (⟨s⟩ : EvenExt n ℂ).coeff ⟨insert b (insert a J.val), by
            rw [Finset.card_insert_of_notMem hb', Finset.card_insert_of_notMem hcond.1]
            rcases J.property with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩⟩ = 0 := hs6 _ hcard6
        rw [hs6_zero, mul_zero, mul_zero, add_zero]
        change s J = if J.val.card = 2 * 2 then s J else 0; simp [hJ]
      · rw [mul_zero, add_zero]
        change s J = if J.val.card = 2 * 2 then s J else 0; simp [hJ]
    have hu6 : u I = t * (contractPair a b η).coeff I := by
      have h := congrArg (fun x : EvenExt n ℂ => x.coeff I) hu_vec
      change u I = s I + t * (contractPair a b ⟨s⟩).coeff I at h
      rw [h, hs6 I hI, zero_add]
      congr 1
      rw [contractPair_apply a b hab, contractPair_apply a b hab]
      split_ifs with hcond
      · congr 1
        have hb' : b ∉ insert a I.val := by simp [hab.symm, hcond.2]
        have hcard8 : (insert b (insert a I.val)).card = 8 := by
          rw [Finset.card_insert_of_notMem hb', Finset.card_insert_of_notMem hcond.1]; omega
        change s _ = if (insert b (insert a I.val)).card = 2 * 4 then s _ else 0
        simp [hcard8]
      · rfl
    have hu0_ne : (symContract a b hab t).halfEquiv s (evenEmpty n) ≠ 0 := by
      change u (evenEmpty n) ≠ 0; rw [hu0]; exact one_ne_zero
    have hz0 : (zTil (⟨u⟩ : EvenExt n ℂ)).coeff I = 0 :=
      hsE (symContract a b hab t) hu0_ne I (by omega)
    rw [zTil_coeff_deg4_deg6_of_scalar_one hu0 I (Or.inr hI)] at hz0
    -- Compute `(yTil ⟨u⟩).coeff I` directly from `expEven (-(t • B)) * ⟨u⟩`
    have hyu : yTil (⟨u⟩ : EvenExt n ℂ) = expEven (-(t • B)) * ⟨u⟩ := by
      unfold yTil
      have hsc : scaleDeg (1 : ℂ) (⟨u⟩ : EvenExt n ℂ) = ⟨u⟩ := by
        apply EvenExt.ext; intro M; change (1 : ℂ) ^ _ * u M = u M; simp
      rw [hu2]
      change expEven (-(t • B)) * scaleDeg (u (evenEmpty n)) ⟨u⟩ = _
      rw [hu0, hsc]
    rw [hyu, evenMul_coeff_eq] at hz0
    have hnegB : isDeg 1 (-(t • B)) := fun M hM => by
      change -(t * B.coeff M) = 0; rw [hB_deg M hM]; ring
    -- Group terms in `I.val.powerset` by `J.card = 0, 2, 4, 6`
    have hsplit : ∑ J ∈ I.val.powerset, wSign ℂ J (I.val \ J) *
        evenCoeff (expEven (-(t • B))) J * evenCoeff (⟨u⟩ : EvenExt n ℂ) (I.val \ J) =
      (expEven (-(t • B))).coeff (evenEmpty n) * u I +
      (degPart 1 (expEven (-(t • B))) * ω).coeff I +
      (degPart 2 (expEven (-(t • B))) * degPart 1 ⟨u⟩).coeff I +
      (expEven (-(t • B))).coeff I * u (evenEmpty n) := by
      -- Expand the middle two products as powerset sums over `I.val.powerset`
      have hmid1 : (degPart 1 (expEven (-(t • B))) * ω).coeff I =
          ∑ J ∈ I.val.powerset, if J.card = 2 then
            wSign ℂ J (I.val \ J) * evenCoeff (expEven (-(t • B))) J * evenCoeff (⟨u⟩ : EvenExt n ℂ) (I.val \ J)
          else 0 := by
        rw [evenMul_coeff_eq]
        refine Finset.sum_congr rfl fun J hJ => ?_
        have hJI : J ⊆ I.val := Finset.mem_powerset.mp hJ
        by_cases hJ2 : J.card = 2
        · have hJev : Even J.card := ⟨1, by omega⟩
          have hdev : Even (I.val \ J).card := even_sdiff hJI I.property hJev
          have hdcard : (I.val \ J).card = 4 := by
            have := Finset.card_sdiff_add_card_eq_card hJI; omega
          simp only [hJ2, ↓reduceIte, evenCoeff_of_even _ ⟨J, hJev⟩, evenCoeff_of_even _ ⟨I.val \ J, hdev⟩]
          change wSign ℂ J (I.val \ J) * (if J.card = 2 * 1 then _ else 0) * ω.coeff ⟨I.val \ J, hdev⟩ =
            wSign ℂ J (I.val \ J) * _ * u ⟨I.val \ J, hdev⟩
          rw [if_pos (by omega), hu4 _ hdcard]
        · simp only [hJ2, ↓reduceIte]
          by_cases hJev : Even J.card
          · rw [evenCoeff_of_even _ ⟨J, hJev⟩, degPart_isDeg 1 _ ⟨J, hJev⟩ (by omega), mul_zero, zero_mul]
          · rw [evenCoeff_of_not_even _ hJev, mul_zero, zero_mul]
      have hmid2 : (degPart 2 (expEven (-(t • B))) * degPart 1 ⟨u⟩).coeff I =
          ∑ J ∈ I.val.powerset, if J.card = 4 then
            wSign ℂ J (I.val \ J) * evenCoeff (expEven (-(t • B))) J * evenCoeff (⟨u⟩ : EvenExt n ℂ) (I.val \ J)
          else 0 := by
        rw [evenMul_coeff_eq]
        refine Finset.sum_congr rfl fun J hJ => ?_
        have hJI : J ⊆ I.val := Finset.mem_powerset.mp hJ
        by_cases hJ4 : J.card = 4
        · have hJev : Even J.card := ⟨2, by omega⟩
          have hdev : Even (I.val \ J).card := even_sdiff hJI I.property hJev
          have hdcard : (I.val \ J).card = 2 := by
            have := Finset.card_sdiff_add_card_eq_card hJI; omega
          simp only [hJ4, ↓reduceIte, evenCoeff_of_even _ ⟨J, hJev⟩, evenCoeff_of_even _ ⟨I.val \ J, hdev⟩]
          change wSign ℂ J (I.val \ J) * (if J.card = 2 * 2 then _ else 0) *
              (if (I.val \ J).card = 2 * 1 then u ⟨I.val \ J, hdev⟩ else 0) = _
          rw [if_pos (by omega), if_pos (by omega)]
        · simp only [hJ4, ↓reduceIte]
          by_cases hJev : Even J.card
          · rw [evenCoeff_of_even _ ⟨J, hJev⟩, degPart_isDeg 2 _ ⟨J, hJev⟩ (by omega), mul_zero, zero_mul]
          · rw [evenCoeff_of_not_even _ hJev, mul_zero, zero_mul]
      have h0_sum : (expEven (-(t • B))).coeff (evenEmpty n) * u I =
          ∑ J ∈ I.val.powerset, if J.card = 0 then
            wSign ℂ J (I.val \ J) * evenCoeff (expEven (-(t • B))) J * evenCoeff (⟨u⟩ : EvenExt n ℂ) (I.val \ J)
          else 0 := by
        rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
        · simp only [Finset.card_empty, ↓reduceIte, Finset.sdiff_empty, wSign_empty_left, one_mul,
            evenCoeff_empty, evenCoeff_of_even _ I]
        · intro J _ hne; simp [Finset.card_eq_zero.not.mpr hne]
        · intro h; exact absurd (Finset.empty_mem_powerset I.val) h
      have h6_sum : (expEven (-(t • B))).coeff I * u (evenEmpty n) =
          ∑ J ∈ I.val.powerset, if J.card = 6 then
            wSign ℂ J (I.val \ J) * evenCoeff (expEven (-(t • B))) J * evenCoeff (⟨u⟩ : EvenExt n ℂ) (I.val \ J)
          else 0 := by
        rw [Finset.sum_eq_single I.val]
        · simp only [hI, ↓reduceIte, Finset.sdiff_self, wSign_empty_right, one_mul,
            evenCoeff_of_even _ I, evenCoeff_empty]
        · intro J hJ hne
          have hlt : J.card < I.val.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hJ, hne⟩)
          simp [show J.card ≠ 6 by omega]
        · intro h; exact absurd (Finset.mem_powerset_self I.val) h
      rw [h0_sum, hmid1, hmid2, h6_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J hJ => ?_
      have hJle : J.card ≤ 6 := hI ▸ Finset.card_le_card (Finset.mem_powerset.mp hJ)
      by_cases hJev : Even J.card
      · rcases hJev with ⟨k, hk⟩
        have hk4 : k < 4 := by omega
        interval_cases k <;> simp [show J.card = _ by omega]
      · have hne0 : J.card ≠ 0 := fun h => hJev ⟨0, by omega⟩
        have hne2 : J.card ≠ 2 := fun h => hJev ⟨1, by omega⟩
        have hne4 : J.card ≠ 4 := fun h => hJev ⟨2, by omega⟩
        have hne6 : J.card ≠ 6 := fun h => hJev ⟨3, by omega⟩
        rw [if_neg hne0, if_neg hne2, if_neg hne4, if_neg hne6, evenCoeff_of_not_even _ hJev]
        ring
    rw [hsplit] at hz0
    -- Now substitute the exact `degPart` formulas of `expEven (-(t • B))`
    have he0 : (expEven (-(t • B))).coeff (evenEmpty n) = 1 := by
      have h1 := congrArg (fun x : EvenExt n ℂ => x.coeff (evenEmpty n)) (degPart_expEven hnegB 0)
      change (if (∅ : Finset (Fin n)).card = 2 * 0 then (expEven (-(t • B))).coeff (evenEmpty n) else 0) = _ at h1
      simp only [Finset.card_empty, Nat.mul_zero, ↓reduceIte, Nat.factorial_zero, Nat.cast_one,
        inv_one, map_one, pow_zero, one_smul] at h1
      rw [h1]; change (if (∅ : Finset (Fin n)) = ∅ then (1 : ℂ) else 0) = 1; simp
    have he1 : degPart 1 (expEven (-(t • B))) = (-t) • B := by
      rw [degPart_expEven hnegB 1]
      simp only [Nat.factorial_one, Nat.cast_one, inv_one, Algebra.algebraMap_self, RingHom.id_apply,
        pow_one, one_smul, neg_smul]
    have he2 : degPart 2 (expEven (-(t • B))) = ((t ^ 2 / 2 : ℂ)) • B ^ 2 := by
      rw [degPart_expEven hnegB 2]
      have hsq : (-(t • B)) ^ 2 = (t ^ 2) • B ^ 2 := by
        rw [neg_sq, smul_pow]
      rw [hsq, Algebra.algebraMap_self, RingHom.id_apply, smul_smul]
      congr 1; norm_num; ring
    have he3 : (expEven (-(t • B))).coeff I = (-(t ^ 3 / 6 : ℂ)) * (B ^ 3).coeff I := by
      have h1 := congrArg (fun x : EvenExt n ℂ => x.coeff I) (degPart_expEven hnegB 3)
      change (if I.val.card = 2 * 3 then (expEven (-(t • B))).coeff I else 0) = _ at h1
      rw [if_pos (by omega)] at h1
      rw [h1]
      have hcub : (-(t • B)) ^ 3 = (-(t ^ 3)) • B ^ 3 := by
        rw [show (-(t • B)) = (-t) • B by rw [neg_smul], smul_pow]
        congr 1; ring
      rw [hcub, Algebra.algebraMap_self, RingHom.id_apply, smul_smul]
      change ((3 : ℕ).factorial : ℂ)⁻¹ * (-t ^ 3) * (B ^ 3).coeff I = _
      have h3f : ((3 : ℕ).factorial : ℂ) = 6 := by norm_num [Nat.factorial]
      rw [h3f]; ring
    rw [he0, one_mul, hu6, he1, smul_mul_assoc, he2, hu2, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← pow_succ, he3, hu0, mul_one] at hz0
    change t * (contractPair a b η).coeff I + (-t) * (B * ω).coeff I +
      (t ^ 2 / 2 * t) * (B ^ 3).coeff I + -(t ^ 3 / 6) * (B ^ 3).coeff I = 0 at hz0
    linear_combination hz0
  have h1 := hu_eq 1
  have h2 := hu_eq 2
  have hsub : (contractPair a b η).coeff I - (B * ω).coeff I = 0 := by
    linear_combination (4 / 3 : ℂ) * h1 - (1 / 6 : ℂ) * h2
  exact sub_eq_zero.mp hsub

/-- Key sign identity for the 2-inside elimination on `U ∪ {a, b}`. -/
lemma contract_pair_wSign {n : ℕ} {i j : Fin n} (hij : i ≠ j) {B C : Finset (Fin n)}
    (hBe : Even B.card) (hCe : Even C.card)
    (hiB : i ∉ B) (hjB : j ∉ B) (hiC : i ∉ C) (hjC : j ∉ C) (hBC : Disjoint B C) :
    let A : Finset (Fin n) := {i, j}
    wSign ℂ B (A ∪ C) * (bitSign ℂ i B * bitSign ℂ j (insert i B)) =
      wSign ℂ C (A ∪ B) * (bitSign ℂ i C * bitSign ℂ j (insert i C)) := by
  intro A
  have hAe : Even A.card := by rw [Finset.card_pair hij]; exact ⟨1, rfl⟩
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro x hx hxC
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hiC hxC
    · exact hjC hxC
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hx hxB
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hiB hxB
    · exact hjB hxB
  have hterm : ∀ X : Finset (Fin n), Even X.card → i ∉ X → j ∉ X → Disjoint A X →
      bitSign ℂ i X * bitSign ℂ j (insert i X) = wSign ℂ {j} {i} * wSign ℂ A X := by
    intro X _ hiX _ _
    rw [bitSign_eq_wSign, bitSign_eq_wSign, wSign_insert_right hiX]
    have hAeq : A = {i} ∪ {j} := by ext x; simp [A]
    rw [hAeq, wSign_union_left (Finset.disjoint_singleton.mpr hij)]
    ring
  have hB_side : wSign ℂ B (A ∪ C) * (bitSign ℂ i B * bitSign ℂ j (insert i B)) =
      wSign ℂ {j} {i} * wSign ℂ B C := by
    rw [hterm B hBe hiB hjB hAB, wSign_union_right hAC, wSign_comm_of_even ℂ hAB.symm (Or.inl hBe)]
    have hsq : wSign ℂ A B * wSign ℂ A B = 1 := by
      unfold wSign; rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
    calc wSign ℂ A B * wSign ℂ B C * (wSign ℂ {j} {i} * wSign ℂ A B)
        = (wSign ℂ A B * wSign ℂ A B) * (wSign ℂ {j} {i} * wSign ℂ B C) := by ring
      _ = wSign ℂ {j} {i} * wSign ℂ B C := by rw [hsq, one_mul]
  have hC_side : wSign ℂ C (A ∪ B) * (bitSign ℂ i C * bitSign ℂ j (insert i C)) =
      wSign ℂ {j} {i} * wSign ℂ B C := by
    rw [hterm C hCe hiC hjC hAC, wSign_union_right hAB,
      wSign_comm_of_even ℂ hAC.symm (Or.inl hCe), wSign_comm_of_even ℂ hBC.symm (Or.inl hCe)]
    have hsq : wSign ℂ A C * wSign ℂ A C = 1 := by
      unfold wSign; rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
    calc wSign ℂ A C * wSign ℂ B C * (wSign ℂ {j} {i} * wSign ℂ A C)
        = (wSign ℂ A C * wSign ℂ A C) * (wSign ℂ {j} {i} * wSign ℂ B C) := by ring
      _ = wSign ℂ {j} {i} * wSign ℂ B C := by rw [hsq, one_mul]
  rw [hB_side, hC_side]

/-- Action of `symTransv r a hra c` on a coordinate `M`. -/
lemma symTransv_halfEquiv_apply {n : ℕ} (r a : Fin n) (hra : r ≠ a) (c : ℂ)
    (s : HalfSpin n) (M : EvenIndex n) :
    (symTransv r a hra c).halfEquiv s M =
      s M + if h : a ∈ M.val ∧ r ∉ M.val then
        c * bitSign ℂ a (M.val.erase a) * bitSign ℂ r (M.val.erase a) *
          s ⟨insert r (M.val.erase a), by
            have hr_not : r ∉ M.val.erase a := fun hr => h.2 (Finset.mem_of_mem_erase hr)
            rw [Finset.card_insert_of_notMem hr_not, Finset.card_erase_of_mem h.1]
            have hpos : 0 < M.val.card := Finset.card_pos.mpr ⟨a, h.1⟩
            rcases M.property with ⟨k, hk⟩; exact ⟨k, by omega⟩⟩
      else 0 := by
  change (extOf s M.val + c * wedge1 a (contract1 r (extOf s)) M.val) = _
  have hxe : extOf s M.val = s M := by unfold extOf coefficient; simp [M.property]
  rw [hxe]
  congr 1
  unfold wedge1 contract1
  by_cases ha : a ∈ M.val
  · by_cases hr : r ∈ M.val
    · have hr_er : r ∈ M.val.erase a := Finset.mem_erase.mpr ⟨hra, hr⟩
      simp [ha, hr, hr_er]
    · have hr_er : r ∉ M.val.erase a := fun h => hr (Finset.mem_of_mem_erase h)
      simp only [ha, hr, hr_er, not_false_eq_true, and_self, ↓reduceIte, ↓reduceDIte]
      have hev : Even (insert r (M.val.erase a)).card := by
        rw [Finset.card_insert_of_notMem hr_er, Finset.card_erase_of_mem ha]
        have hpos : 0 < M.val.card := Finset.card_pos.mpr ⟨a, ha⟩
        rcases M.property with ⟨k, hk⟩; exact ⟨k, by omega⟩
      unfold extOf coefficient
      simp only [hev, dite_true]
      rw [bitSign_erase_self]; ring
  · simp [ha]

/-- Helper (Step 2): 2-inside degree-4 coefficients vanish once 3-inside vanish. -/
lemma detectorE_kill2 {n : ℕ} {x : HalfSpin n} {U : EvenIndex n}
    (hU4 : U.val.card = 4) (hxU_ne : x U ≠ 0)
    (hquad : ∀ (a b : Fin n), a ≠ b → ∀ I : EvenIndex n, I.val.card = 6 →
      (contractPair a b (degPart 4 (⟨x⟩ : EvenExt n ℂ))).coeff I =
        (contractPair a b (degPart 2 (⟨x⟩ : EvenExt n ℂ)) * degPart 2 (⟨x⟩ : EvenExt n ℂ)).coeff I)
    (h3in : ∀ M : EvenIndex n, M.val.card = 4 → (M.val ∩ U.val).card = 3 → x M = 0) :
    ∀ M : EvenIndex n, M.val.card = 4 → (M.val ∩ U.val).card = 2 → x M = 0 := by
  let ω : EvenExt n ℂ := degPart 2 (⟨x⟩ : EvenExt n ℂ)
  let η : EvenExt n ℂ := degPart 4 (⟨x⟩ : EvenExt n ℂ)
  intro M hM4 hMU2
  obtain ⟨i, j, hij, hA_eq⟩ := Finset.card_eq_two.mp hMU2
  have hMdiff2 : (M.val \ U.val).card = 2 := by
    have := Finset.card_sdiff_add_card_inter M.val U.val; omega
  obtain ⟨a, b, hab, hC_eq⟩ := Finset.card_eq_two.mp hMdiff2
  have hUdiff2 : (U.val \ M.val).card = 2 := by
    have := Finset.card_sdiff_add_card_inter U.val M.val
    have hcomm : (U.val ∩ M.val).card = (M.val ∩ U.val).card := by rw [Finset.inter_comm]
    omega
  let A : Finset (Fin n) := {i, j}
  let B : Finset (Fin n) := U.val \ M.val
  let C : Finset (Fin n) := {a, b}
  have hB2 : B.card = 2 := hUdiff2
  have hC2 : C.card = 2 := Finset.card_pair hab
  have hUeq : U.val = A ∪ B := by
    ext y; simp only [Finset.mem_union, A, B, Finset.mem_sdiff]
    constructor
    · intro hyU
      by_cases hyM : y ∈ M.val
      · left; rw [← hA_eq]; exact Finset.mem_inter.mpr ⟨hyM, hyU⟩
      · right; exact ⟨hyU, hyM⟩
    · rintro (hyA | ⟨hyU, _⟩)
      · rw [← hA_eq] at hyA; exact (Finset.mem_inter.mp hyA).2
      · exact hyU
  have hMeq : M.val = A ∪ C := by
    ext y; simp only [Finset.mem_union, A, C]
    constructor
    · intro hyM
      by_cases hyU : y ∈ U.val
      · left; rw [← hA_eq]; exact Finset.mem_inter.mpr ⟨hyM, hyU⟩
      · right; rw [← hC_eq]; exact Finset.mem_sdiff.mpr ⟨hyM, hyU⟩
    · rintro (hyA | hyC)
      · rw [← hA_eq] at hyA; exact (Finset.mem_inter.mp hyA).1
      · rw [← hC_eq] at hyC; exact (Finset.mem_sdiff.mp hyC).1
  have hUC_disj : Disjoint U.val C := by
    dsimp only [C]; rw [← hC_eq]; exact Finset.disjoint_sdiff
  have hiU : i ∈ U.val := by rw [hUeq]; exact Finset.mem_union_left _ (Finset.mem_insert_self i _)
  have hjU : j ∈ U.val := by rw [hUeq]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
  have hiB : i ∉ B := fun h => (Finset.mem_sdiff.mp h).2 (by rw [hMeq]; exact Finset.mem_union_left _ (Finset.mem_insert_self i _))
  have hjB : j ∉ B := fun h => (Finset.mem_sdiff.mp h).2 (by rw [hMeq]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))
  have hiC : i ∉ C := fun h => Finset.disjoint_left.mp hUC_disj hiU h
  have hjC : j ∉ C := fun h => Finset.disjoint_left.mp hUC_disj hjU h
  have hBC : Disjoint B C := Finset.disjoint_left.mpr fun y hyB hyC =>
    Finset.disjoint_left.mp hUC_disj (Finset.mem_sdiff.mp hyB).1 hyC
  have hNcard : (U.val ∪ C).card = 6 := by
    rw [Finset.card_union_of_disjoint hUC_disj, hU4, Finset.card_pair hab]
  let N : EvenIndex n := ⟨U.val ∪ C, ⟨3, by omega⟩⟩
  have hqN := hquad i j hij N hNcard
  have hlhs : (contractPair i j η).coeff N = 0 := by
    rw [contractPair_apply i j hij]
    have hiN : i ∈ N.val := Finset.mem_union_left _ hiU
    simp [hiN]
  rw [hlhs, evenMul_coeff_eq] at hqN
  have hB_mem : B ∈ N.val.powerset := Finset.mem_powerset.mpr
    (Finset.Subset.trans Finset.sdiff_subset Finset.subset_union_left)
  have hC_mem : C ∈ N.val.powerset := Finset.mem_powerset.mpr Finset.subset_union_right
  have hBC_ne : B ≠ C := fun h => by
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y, hy⟩ := hne
    exact Finset.disjoint_left.mp hBC hy (h ▸ hy)
  have hsub : ({B, C} : Finset (Finset (Fin n))) ⊆ N.val.powerset := by
    intro P hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl <;> assumption
  rw [← Finset.sum_subset hsub] at hqN
  · rw [Finset.sum_pair hBC_ne] at hqN
    have hBe : Even B.card := ⟨1, by omega⟩
    have hCe : Even C.card := ⟨1, by omega⟩
    have hNB : N.val \ B = M.val := by
      ext y
      constructor
      · intro hy
        rw [Finset.mem_sdiff] at hy
        rcases Finset.mem_union.mp hy.1 with hyU | hyC
        · by_contra hyM
          exact hy.2 (Finset.mem_sdiff.mpr ⟨hyU, hyM⟩)
        · rw [hMeq]; exact Finset.mem_union_right _ hyC
      · intro hyM
        rw [Finset.mem_sdiff]
        refine ⟨?_, fun h => (Finset.mem_sdiff.mp h).2 hyM⟩
        rw [hMeq] at hyM
        rcases Finset.mem_union.mp hyM with hyA | hyC
        · exact Finset.mem_union_left _ (by rw [hUeq]; exact Finset.mem_union_left _ hyA)
        · exact Finset.mem_union_right _ hyC
    have hNC : N.val \ C = U.val := by
      ext y; simp only [N, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hyU | hyC, hnot⟩; exact hyU; exact absurd hyC hnot
      · intro hyU; exact ⟨Or.inl hyU, fun hyC => Finset.disjoint_left.mp hUC_disj hyU hyC⟩
    have hinsB : insert j (insert i B) = U.val := by
      rw [hUeq]; ext y; simp only [A, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto
    have hinsC : insert j (insert i C) = M.val := by
      rw [hMeq]; ext y; simp only [A, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto
    have htermB : wSign ℂ B (N.val \ B) * evenCoeff (contractPair i j ω) B * evenCoeff ω (N.val \ B) =
        (wSign ℂ B (A ∪ C) * (bitSign ℂ i B * bitSign ℂ j (insert i B))) * (x U * x M) := by
      rw [hNB, evenCoeff_of_even _ ⟨B, hBe⟩, evenCoeff_of_even _ M, contractPair_apply i j hij, dif_pos ⟨hiB, hjB⟩]
      have h1 : ∀ h, (⟨insert j (insert i B), h⟩ : EvenIndex n) = U := fun _ => Subtype.ext hinsB
      rw [h1]
      have hωU : ω.coeff U = x U := by change (if U.val.card = 2 * 2 then x U else 0) = x U; simp [hU4]
      have hωM : ω.coeff M = x M := by change (if M.val.card = 2 * 2 then x M else 0) = x M; simp [hM4]
      rw [hωU, hωM, hMeq]; ring
    have htermC : wSign ℂ C (N.val \ C) * evenCoeff (contractPair i j ω) C * evenCoeff ω (N.val \ C) =
        (wSign ℂ C (A ∪ B) * (bitSign ℂ i C * bitSign ℂ j (insert i C))) * (x U * x M) := by
      rw [hNC, evenCoeff_of_even _ ⟨C, hCe⟩, evenCoeff_of_even _ U, contractPair_apply i j hij, dif_pos ⟨hiC, hjC⟩]
      have h1 : ∀ h, (⟨insert j (insert i C), h⟩ : EvenIndex n) = M := fun _ => Subtype.ext hinsC
      rw [h1]
      have hωU : ω.coeff U = x U := by change (if U.val.card = 2 * 2 then x U else 0) = x U; simp [hU4]
      have hωM : ω.coeff M = x M := by change (if M.val.card = 2 * 2 then x M else 0) = x M; simp [hM4]
      rw [hωU, hωM, hUeq]; ring
    rw [htermB, htermC, ← contract_pair_wSign hij hBe hCe hiB hjB hiC hjC hBC] at hqN
    have hsign_ne : wSign ℂ B (A ∪ C) * (bitSign ℂ i B * bitSign ℂ j (insert i B)) ≠ 0 := by
      apply mul_ne_zero
      · unfold wSign; exact pow_ne_zero _ (by norm_num)
      · apply mul_ne_zero <;> (unfold bitSign; exact pow_ne_zero _ (by norm_num))
    have hfac : (2 : ℂ) * (wSign ℂ B (A ∪ C) * (bitSign ℂ i B * bitSign ℂ j (insert i B))) * x U * x M = 0 := by
      linear_combination -hqN
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hsign_ne) hxU_ne)
  · intro P hP hnot
    have hPN : P ⊆ N.val := Finset.mem_powerset.mp hP
    by_cases hP2 : P.card = 2
    · have hPev : Even P.card := ⟨1, by omega⟩
      rw [evenCoeff_of_even _ ⟨P, hPev⟩, contractPair_apply i j hij]
      by_cases hijP : i ∉ P ∧ j ∉ P
      · rw [dif_pos hijP]
        have hPBC : P ⊆ B ∪ C := by
          intro y hy
          have hyN := hPN hy
          simp only [N, Finset.mem_union, hUeq] at hyN
          rcases hyN with (hyA | hyB) | hyC
          · simp only [A, Finset.mem_insert, Finset.mem_singleton] at hyA
            rcases hyA with rfl | rfl
            · exact absurd hy hijP.1
            · exact absurd hy hijP.2
          · exact Finset.mem_union_left _ hyB
          · exact Finset.mem_union_right _ hyC
        have hPB_lt : (P ∩ B).card ≠ 2 := by
          intro h2
          have hPeq : P = B := by
            have h1 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := P) (s₂ := B)) (by omega)
            have h2' := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := P) (s₂ := B)) (by omega)
            exact h1.symm.trans h2'
          exact hnot (by simp [hPeq])
        have hPB_pos : (P ∩ B).card ≠ 0 := by
          intro h0
          have hPsubC : P ⊆ C := fun y hy => by
            rcases Finset.mem_union.mp (hPBC hy) with hyB | hyC
            · exfalso
              have hPB0 : P ∩ B = ∅ := Finset.card_eq_zero.mp h0
              have hyPB : y ∈ P ∩ B := Finset.mem_inter.mpr ⟨hy, hyB⟩
              rw [hPB0] at hyPB; exact Finset.notMem_empty y hyPB
            · exact hyC
          have hPeq : P = C := Finset.eq_of_subset_of_card_le hPsubC (by omega)
          exact hnot (by simp [hPeq])
        have hPB1 : (P ∩ B).card = 1 := by
          have hle : (P ∩ B).card ≤ 2 := hP2 ▸ Finset.card_le_card Finset.inter_subset_left
          omega
        let Q_set : Finset (Fin n) := insert j (insert i P)
        have hj_not : j ∉ insert i P := by simp [hij.symm, hijP.2]
        have hQ4 : Q_set.card = 4 := by
          rw [Finset.card_insert_of_notMem hj_not, Finset.card_insert_of_notMem hijP.1, hP2]
        have hQU : Q_set ∩ U.val = insert j (insert i (P ∩ B)) := by
          ext y; simp only [Q_set, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl | hyP, hyU⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · right; right; refine ⟨hyP, ?_⟩
              rcases Finset.mem_union.mp (hPBC hyP) with hyB | hyC
              · exact hyB
              · exact absurd hyC (Finset.disjoint_left.mp hUC_disj hyU)
          · rintro (rfl | rfl | ⟨hyP, hyB⟩)
            · exact ⟨Or.inl rfl, hjU⟩
            · exact ⟨Or.inr (Or.inl rfl), hiU⟩
            · exact ⟨Or.inr (Or.inr hyP), (Finset.mem_sdiff.mp hyB).1⟩
        have hQU3 : (Q_set ∩ U.val).card = 3 := by
          rw [hQU, Finset.card_insert_of_notMem (by simp [hij.symm, hjB]),
            Finset.card_insert_of_notMem (fun h => hiB (Finset.mem_inter.mp h).2), hPB1]
        have hω0 : (degPart 2 (⟨x⟩ : EvenExt n ℂ)).coeff ⟨insert j (insert i P), ⟨2, by omega⟩⟩ = 0 := by
          change (if Q_set.card = 2 * 2 then x ⟨Q_set, ⟨2, by omega⟩⟩ else 0) = 0
          rw [if_pos (by omega), h3in _ hQ4 hQU3]
        rw [hω0, mul_zero, mul_zero, zero_mul]
      · rw [dif_neg hijP, mul_zero, zero_mul]
    · by_cases hPev : Even P.card
      · rw [evenCoeff_of_even _ ⟨P, hPev⟩, contractPair_isDeg i j hij (degPart_isDeg 2 _) ⟨P, hPev⟩ (by omega),
          mul_zero, zero_mul]
      · rw [evenCoeff_of_not_even _ hPev, mul_zero, zero_mul]

/-- Helper: once 3-inside and 2-inside vanish, `contractPair i j ω` (`i ≠ j ∈ U`) is supported only on `U \ {i, j}`. -/
lemma detectorE_Cij_supp {n : ℕ} {x : HalfSpin n} {U : EvenIndex n}
    (hU4 : U.val.card = 4)
    (h3in : ∀ M : EvenIndex n, M.val.card = 4 → (M.val ∩ U.val).card = 3 → x M = 0)
    (h2in : ∀ M : EvenIndex n, M.val.card = 4 → (M.val ∩ U.val).card = 2 → x M = 0)
    (i j : Fin n) (hij : i ≠ j) (hiU : i ∈ U.val) (hjU : j ∈ U.val)
    (P : EvenIndex n) (hPne : P.val ≠ U.val \ {i, j}) :
    (contractPair i j (degPart 2 (⟨x⟩ : EvenExt n ℂ))).coeff P = 0 := by
  by_cases hP2 : P.val.card = 2
  · rw [contractPair_apply i j hij]
    split_ifs with hijP
    · let Q_set : Finset (Fin n) := insert j (insert i P.val)
      have hj_not : j ∉ insert i P.val := by simp [hij.symm, hijP.2]
      have hQ4 : Q_set.card = 4 := by
        rw [Finset.card_insert_of_notMem hj_not, Finset.card_insert_of_notMem hijP.1, hP2]
      have hQneU : Q_set ≠ U.val := by
        intro hQU
        apply hPne
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hyP
          have hyQ : y ∈ Q_set := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyP)
          refine ⟨hQU ▸ hyQ, ?_⟩
          rintro (rfl | rfl)
          · exact hijP.1 hyP
          · exact hijP.2 hyP
        · rintro ⟨hyU, hnot⟩
          rw [← hQU] at hyU
          rcases Finset.mem_insert.mp hyU with rfl | h1
          · exact absurd (Or.inr rfl) hnot
          · rcases Finset.mem_insert.mp h1 with rfl | hyP
            · exact absurd (Or.inl rfl) hnot
            · exact hyP
      have hQU_lt : (Q_set ∩ U.val).card < 4 := by
        have hle : (Q_set ∩ U.val).card ≤ 4 := hQ4 ▸ Finset.card_le_card Finset.inter_subset_left
        by_contra hge
        have h1 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := Q_set) (s₂ := U.val)) (by omega)
        have h2 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := Q_set) (s₂ := U.val)) (by omega)
        exact hQneU (h1.symm.trans h2)
      have hQU_ge2 : 2 ≤ (Q_set ∩ U.val).card := by
        have hsub : ({i, j} : Finset (Fin n)) ⊆ Q_set ∩ U.val := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hyi | hyj
          · rw [hyi]; exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self i _), hiU⟩
          · rw [hyj]; exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self j _, hjU⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hij] at this; exact this
      have hωQ : (degPart 2 (⟨x⟩ : EvenExt n ℂ)).coeff ⟨insert j (insert i P.val), ⟨2, by omega⟩⟩ = 0 := by
        change (if Q_set.card = 2 * 2 then x ⟨Q_set, ⟨2, by omega⟩⟩ else 0) = 0
        rw [if_pos (by omega)]
        have hcases : (Q_set ∩ U.val).card = 2 ∨ (Q_set ∩ U.val).card = 3 := by omega
        rcases hcases with h2 | h3
        · exact h2in _ hQ4 h2
        · exact h3in _ hQ4 h3
      rw [hωQ, mul_zero]
    · rfl
  · exact contractPair_isDeg i j hij (degPart_isDeg 2 _) P (by omega)

/-- Helper (Step 3): 1-inside degree-4 coefficients vanish once 3-inside and 2-inside vanish. -/
lemma detectorE_kill1 {n : ℕ} {x : HalfSpin n} {U : EvenIndex n}
    (hU4 : U.val.card = 4) (hxU_ne : x U ≠ 0)
    (hquad : ∀ (a b : Fin n), a ≠ b → ∀ I : EvenIndex n, I.val.card = 6 →
      (contractPair a b (degPart 4 (⟨x⟩ : EvenExt n ℂ))).coeff I =
        (contractPair a b (degPart 2 (⟨x⟩ : EvenExt n ℂ)) * degPart 2 (⟨x⟩ : EvenExt n ℂ)).coeff I)
    (h3in : ∀ M : EvenIndex n, M.val.card = 4 → (M.val ∩ U.val).card = 3 → x M = 0)
    (h2in : ∀ M : EvenIndex n, M.val.card = 4 → (M.val ∩ U.val).card = 2 → x M = 0) :
    ∀ M : EvenIndex n, M.val.card = 4 → (M.val ∩ U.val).card = 1 → x M = 0 := by
  let ω : EvenExt n ℂ := degPart 2 (⟨x⟩ : EvenExt n ℂ)
  let η : EvenExt n ℂ := degPart 4 (⟨x⟩ : EvenExt n ℂ)
  intro M hM4 hMU1
  obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hMU1
  have hiM : i ∈ M.val := (Finset.mem_inter.mp (hi_eq ▸ Finset.mem_singleton_self i)).1
  have hiU : i ∈ U.val := (Finset.mem_inter.mp (hi_eq ▸ Finset.mem_singleton_self i)).2
  have hUer_pos : 0 < (U.val.erase i).card := by rw [Finset.card_erase_of_mem hiU, hU4]; omega
  obtain ⟨j, hj_er⟩ := Finset.card_pos.mp hUer_pos
  have hij : i ≠ j := (Finset.mem_erase.mp hj_er).1.symm
  have hjU : j ∈ U.val := (Finset.mem_erase.mp hj_er).2
  let B : Finset (Fin n) := U.val \ {i, j}
  have hB2 : B.card = 2 := by
    have hsub : ({i, j} : Finset (Fin n)) ⊆ U.val := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hyi | hyj
      · rw [hyi]; exact hiU
      · rw [hyj]; exact hjU
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair hij, hU4] at hc
    change (U.val \ {i, j}).card = 2; omega
  have hBM_disj : Disjoint B M.val := by
    rw [Finset.disjoint_left]; intro y hyB hyM
    have hyU : y ∈ U.val := (Finset.mem_sdiff.mp hyB).1
    have hy_inter : y ∈ M.val ∩ U.val := Finset.mem_inter.mpr ⟨hyM, hyU⟩
    rw [hi_eq, Finset.mem_singleton] at hy_inter
    exact (Finset.mem_sdiff.mp hyB).2 (by simp [hy_inter])
  let N_set : Finset (Fin n) := B ∪ M.val
  have hN6 : N_set.card = 6 := by rw [Finset.card_union_of_disjoint hBM_disj, hB2, hM4]
  let N : EvenIndex n := ⟨N_set, ⟨3, by omega⟩⟩
  have hqN := hquad i j hij N hN6
  have hiN : i ∈ N.val := Finset.mem_union_right _ hiM
  have hlhs : (contractPair i j η).coeff N = 0 := by rw [contractPair_apply i j hij]; simp [hiN]
  rw [hlhs, evenMul_coeff_eq] at hqN
  rw [Finset.sum_eq_single B] at hqN
  · have hBe : Even B.card := ⟨1, by omega⟩
    have hNB : N_set \ B = M.val := Finset.union_sdiff_cancel_left hBM_disj
    have hiB : i ∉ B := fun h => (Finset.mem_sdiff.mp h).2 (by simp)
    have hjB : j ∉ B := fun h => (Finset.mem_sdiff.mp h).2 (by simp)
    rw [hNB, evenCoeff_of_even _ ⟨B, hBe⟩, evenCoeff_of_even _ M, contractPair_apply i j hij, dif_pos ⟨hiB, hjB⟩] at hqN
    have hins : insert j (insert i B) = U.val := by
      ext y; simp only [B, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | ⟨hyU, _⟩); exact hjU; exact hiU; exact hyU
      · intro hyU
        by_cases hyj : y = j; exact Or.inl hyj
        by_cases hyi : y = i; exact Or.inr (Or.inl hyi)
        exact Or.inr (Or.inr ⟨hyU, by simp [hyi, hyj]⟩)
    have h1 : ∀ h, (⟨insert j (insert i B), h⟩ : EvenIndex n) = U := fun _ => Subtype.ext hins
    rw [h1] at hqN
    have hωU : ω.coeff U = x U := by change (if U.val.card = 2 * 2 then x U else 0) = x U; simp [hU4]
    have hωM : ω.coeff M = x M := by change (if M.val.card = 2 * 2 then x M else 0) = x M; simp [hM4]
    rw [hωU, hωM] at hqN
    have hcoeff_ne : wSign ℂ B M.val * (bitSign ℂ i B * bitSign ℂ j (insert i B) * x U) ≠ 0 := by
      apply mul_ne_zero
      · unfold wSign; exact pow_ne_zero _ (by norm_num)
      · apply mul_ne_zero (mul_ne_zero (by unfold bitSign; exact pow_ne_zero _ (by norm_num))
          (by unfold bitSign; exact pow_ne_zero _ (by norm_num))) hxU_ne
    exact (mul_eq_zero.mp hqN.symm).resolve_left hcoeff_ne
  · intro P _ hPne
    by_cases hPev : Even P.card
    · rw [evenCoeff_of_even _ ⟨P, hPev⟩, detectorE_Cij_supp hU4 h3in h2in i j hij hiU hjU ⟨P, hPev⟩ hPne,
        mul_zero, zero_mul]
    · rw [evenCoeff_of_not_even _ hPev, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_powerset.mpr Finset.subset_union_left) h

/-- Helper (Step 4): 0-inside degree-4 coefficients vanish once 3-, 2-, 1-inside vanish. -/
lemma detectorE_kill0 {n : ℕ} {x : HalfSpin n} {U : EvenIndex n}
    (hU4 : U.val.card = 4) (hxU_ne : x U ≠ 0)
    (hquad : ∀ (a b : Fin n), a ≠ b → ∀ I : EvenIndex n, I.val.card = 6 →
      (contractPair a b (degPart 4 (⟨x⟩ : EvenExt n ℂ))).coeff I =
        (contractPair a b (degPart 2 (⟨x⟩ : EvenExt n ℂ)) * degPart 2 (⟨x⟩ : EvenExt n ℂ)).coeff I)
    (h3in : ∀ M : EvenIndex n, M.val.card = 4 → (M.val ∩ U.val).card = 3 → x M = 0)
    (h2in : ∀ M : EvenIndex n, M.val.card = 4 → (M.val ∩ U.val).card = 2 → x M = 0)
    (h1in : ∀ M : EvenIndex n, M.val.card = 4 → (M.val ∩ U.val).card = 1 → x M = 0) :
    ∀ M : EvenIndex n, M.val.card = 4 → Disjoint M.val U.val → x M = 0 := by
  let ω : EvenExt n ℂ := degPart 2 (⟨x⟩ : EvenExt n ℂ)
  let η : EvenExt n ℂ := degPart 4 (⟨x⟩ : EvenExt n ℂ)
  intro M hM4 hMU_disj
  obtain ⟨i, hiU⟩ := Finset.card_pos.mp (by omega : 0 < U.val.card)
  obtain ⟨j, hj_er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hiU, hU4]; omega)
  have hij : i ≠ j := (Finset.mem_erase.mp hj_er).1.symm
  have hjU : j ∈ U.val := (Finset.mem_erase.mp hj_er).2
  obtain ⟨a, haM⟩ := Finset.card_pos.mp (by omega : 0 < M.val.card)
  have haU : a ∉ U.val := fun h => Finset.disjoint_left.mp hMU_disj haM h
  have hia : i ≠ a := fun h => haU (h ▸ hiU)
  have hCia_ω : contractPair i a ω = 0 := by
    apply EvenExt.ext; intro P
    by_cases hP2 : P.val.card = 2
    · rw [contractPair_apply i a hia]
      split_ifs with hiaP
      · let Q_set : Finset (Fin n) := insert a (insert i P.val)
        have ha_not : a ∉ insert i P.val := by simp [hia.symm, hiaP.2]
        have hQ4 : Q_set.card = 4 := by
          rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hiaP.1, hP2]
        have hQU_ge1 : 1 ≤ (Q_set ∩ U.val).card := Finset.card_pos.mpr
          ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self i _), hiU⟩⟩
        have hQU_le3 : (Q_set ∩ U.val).card ≤ 3 := by
          have hsub : Q_set ∩ U.val ⊆ Q_set.erase a := by
            intro y hy; exact Finset.mem_erase.mpr
              ⟨fun h => haU (h ▸ (Finset.mem_inter.mp hy).2), (Finset.mem_inter.mp hy).1⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_insert_self a _), hQ4] at this; exact this
        have hω0 : ω.coeff ⟨insert a (insert i P.val), ⟨2, by omega⟩⟩ = 0 := by
          change (if Q_set.card = 2 * 2 then x ⟨Q_set, ⟨2, by omega⟩⟩ else 0) = 0
          rw [if_pos (by omega)]
          have hcases : (Q_set ∩ U.val).card = 1 ∨ (Q_set ∩ U.val).card = 2 ∨ (Q_set ∩ U.val).card = 3 := by omega
          rcases hcases with h1 | h2 | h3
          · exact h1in _ hQ4 h1
          · exact h2in _ hQ4 h2
          · exact h3in _ hQ4 h3
        rw [hω0, mul_zero]; rfl
      · rfl
    · exact contractPair_isDeg i a hia (degPart_isDeg 2 _) P (by omega)
  have hUM8 : (U.val ∪ M.val).card = 8 := by
    rw [Finset.card_union_of_disjoint hMU_disj.symm, hU4, hM4]
  let UM : EvenIndex n := ⟨U.val ∪ M.val, ⟨4, by omega⟩⟩
  have hηUM : η.coeff UM = 0 := by
    let N1_set : Finset (Fin n) := (U.val ∪ M.val).erase i |>.erase a
    have hi_UM : i ∈ U.val ∪ M.val := Finset.mem_union_left _ hiU
    have ha_er : a ∈ (U.val ∪ M.val).erase i := Finset.mem_erase.mpr ⟨hia.symm, Finset.mem_union_right _ haM⟩
    have hN1_card : N1_set.card = 6 := by
      rw [Finset.card_erase_of_mem ha_er, Finset.card_erase_of_mem hi_UM, hUM8]
    let N1 : EvenIndex n := ⟨N1_set, ⟨3, by omega⟩⟩
    have hq := hquad i a hia N1 hN1_card
    rw [hCia_ω, zero_mul, contractPair_apply i a hia] at hq
    have hi_not : i ∉ N1.val := fun h => (Finset.notMem_erase i _) (Finset.mem_of_mem_erase h)
    have ha_not : a ∉ N1.val := Finset.notMem_erase a _
    rw [dif_pos ⟨hi_not, ha_not⟩] at hq
    have hins : insert a (insert i N1.val) = U.val ∪ M.val := by
      have : insert i N1.val = (U.val ∪ M.val).erase a := by
        ext y; simp only [N1, N1_set, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hya, hyi, hyUM⟩)
          · exact ⟨hia, hi_UM⟩
          · exact ⟨hya, hyUM⟩
        · rintro ⟨hya, hyUM⟩
          by_cases hyi : y = i
          · exact Or.inl hyi
          · exact Or.inr ⟨hya, hyi, hyUM⟩
      rw [this, Finset.insert_erase (Finset.mem_union_right _ haM)]
    have h1 : ∀ h, (⟨insert a (insert i N1.val), h⟩ : EvenIndex n) = UM := fun _ => Subtype.ext hins
    rw [h1] at hq
    have hsign_ne : bitSign ℂ i N1.val * bitSign ℂ a (insert i N1.val) ≠ 0 :=
      mul_ne_zero (by unfold bitSign; exact pow_ne_zero _ (by norm_num))
        (by unfold bitSign; exact pow_ne_zero _ (by norm_num))
    exact (mul_eq_zero.mp hq).resolve_left hsign_ne
  let B : Finset (Fin n) := U.val \ {i, j}
  have hB2 : B.card = 2 := by
    have hsub : ({i, j} : Finset (Fin n)) ⊆ U.val := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hyi | hyj
      · rw [hyi]; exact hiU
      · rw [hyj]; exact hjU
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair hij, hU4] at hc
    change (U.val \ {i, j}).card = 2; omega
  have hBM_disj : Disjoint B M.val :=
    Finset.disjoint_left.mpr fun y hyB hyM => Finset.disjoint_left.mp hMU_disj hyM (Finset.mem_sdiff.mp hyB).1
  let N2_set : Finset (Fin n) := B ∪ M.val
  have hN2_card : N2_set.card = 6 := by rw [Finset.card_union_of_disjoint hBM_disj, hB2, hM4]
  let N2 : EvenIndex n := ⟨N2_set, ⟨3, by omega⟩⟩
  have hq2 := hquad i j hij N2 hN2_card
  have hiN2 : i ∉ N2.val := by
    simp only [N2, N2_set, Finset.mem_union, not_or]
    exact ⟨fun h => (Finset.mem_sdiff.mp h).2 (by simp), fun h => Finset.disjoint_left.mp hMU_disj h hiU⟩
  have hjN2 : j ∉ N2.val := by
    simp only [N2, N2_set, Finset.mem_union, not_or]
    exact ⟨fun h => (Finset.mem_sdiff.mp h).2 (by simp), fun h => Finset.disjoint_left.mp hMU_disj h hjU⟩
  have hlhs2 : (contractPair i j η).coeff N2 = 0 := by
    rw [contractPair_apply i j hij, dif_pos ⟨hiN2, hjN2⟩]
    have hins : insert j (insert i N2.val) = U.val ∪ M.val := by
      ext y; simp only [N2, N2_set, B, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | ⟨hyU, _⟩ | hyM)
        · exact Or.inl hjU
        · exact Or.inl hiU
        · exact Or.inl hyU
        · exact Or.inr hyM
      · rintro (hyU | hyM)
        · by_cases hyj : y = j; exact Or.inl hyj
          by_cases hyi : y = i; exact Or.inr (Or.inl hyi)
          exact Or.inr (Or.inr (Or.inl ⟨hyU, by simp [hyi, hyj]⟩))
        · exact Or.inr (Or.inr (Or.inr hyM))
    have h1 : ∀ h, (⟨insert j (insert i N2.val), h⟩ : EvenIndex n) = UM := fun _ => Subtype.ext hins
    rw [h1, hηUM, mul_zero]
  rw [hlhs2, evenMul_coeff_eq] at hq2
  rw [Finset.sum_eq_single B] at hq2
  · have hBe : Even B.card := ⟨1, by omega⟩
    have hNB : N2_set \ B = M.val := Finset.union_sdiff_cancel_left hBM_disj
    have hiB : i ∉ B := fun h => (Finset.mem_sdiff.mp h).2 (by simp)
    have hjB : j ∉ B := fun h => (Finset.mem_sdiff.mp h).2 (by simp)
    rw [hNB, evenCoeff_of_even _ ⟨B, hBe⟩, evenCoeff_of_even _ M, contractPair_apply i j hij, dif_pos ⟨hiB, hjB⟩] at hq2
    have hins : insert j (insert i B) = U.val := by
      ext y; simp only [B, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | ⟨hyU, _⟩); exact hjU; exact hiU; exact hyU
      · intro hyU
        by_cases hyj : y = j; exact Or.inl hyj
        by_cases hyi : y = i; exact Or.inr (Or.inl hyi)
        exact Or.inr (Or.inr ⟨hyU, by simp [hyi, hyj]⟩)
    have h1 : ∀ h, (⟨insert j (insert i B), h⟩ : EvenIndex n) = U := fun _ => Subtype.ext hins
    rw [h1] at hq2
    have hωU : ω.coeff U = x U := by change (if U.val.card = 2 * 2 then x U else 0) = x U; simp [hU4]
    have hωM : ω.coeff M = x M := by change (if M.val.card = 2 * 2 then x M else 0) = x M; simp [hM4]
    rw [hωU, hωM] at hq2
    have hcoeff_ne : wSign ℂ B M.val * (bitSign ℂ i B * bitSign ℂ j (insert i B) * x U) ≠ 0 := by
      apply mul_ne_zero
      · unfold wSign; exact pow_ne_zero _ (by norm_num)
      · apply mul_ne_zero (mul_ne_zero (by unfold bitSign; exact pow_ne_zero _ (by norm_num))
          (by unfold bitSign; exact pow_ne_zero _ (by norm_num))) hxU_ne
    exact (mul_eq_zero.mp hq2.symm).resolve_left hcoeff_ne
  · intro P _ hPne
    by_cases hPev : Even P.card
    · rw [evenCoeff_of_even _ ⟨P, hPev⟩, detectorE_Cij_supp hU4 h3in h2in i j hij hiU hjU ⟨P, hPev⟩ hPne,
        mul_zero, zero_mul]
    · rw [evenCoeff_of_not_even _ hPev, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_powerset.mpr Finset.subset_union_left) h

/-- Orbit classification of `detectorE n`: every nonzero `s ∈ detectorE n` is `CliffordSym`-equivalent
    to either `oneHalfSpin n` or `oneHalfSpin n + eBasis U` for some 4-element `U : EvenIndex n`. -/
theorem detectorE_orbit_classification {n : ℕ} {s : HalfSpin n}
    (hsE : s ∈ detectorE n) (hs_ne : s ≠ 0) :
    ∃ G : CliffordSym n, G.halfEquiv s = oneHalfSpin n ∨
      ∃ U : EvenIndex n, U.val.card = 4 ∧ G.halfEquiv s = oneHalfSpin n + eBasis U := by
  -- Step 0: normalize to `s0_∅ = 1` and `degPart 1 s0 = 0`
  obtain ⟨F, _, _, ⟨p, hp_ne, hp_eval⟩⟩ := exists_poly_sym_nonzero_empty s hs_ne
  have hex_t : ∃ t : ℂ, (F t).halfEquiv s (evenEmpty n) ≠ 0 := by
    by_contra h
    push Not at h
    have hp0 : p = 0 := poly_eq_zero_of_mul_ne_zero_imp (one_ne_zero : (1 : Polynomial ℂ) ≠ 0)
      fun t _ => by rw [hp_eval]; exact h t
    exact hp_ne hp0
  obtain ⟨t0, ht0⟩ := hex_t
  let G1 : CliffordSym n := (F t0).trans (symScale ((F t0).halfEquiv s (evenEmpty n))⁻¹ (inv_ne_zero ht0))
  let s1 : HalfSpin n := G1.halfEquiv s
  have hs1_0 : s1 (evenEmpty n) = 1 := by
    dsimp only [s1, G1]
    rw [CliffordSym.trans_halfEquiv]
    simp only [symScale, CliffordSym.halfEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, evenOf, Pi.smul_apply, smul_eq_mul, extOf, coefficient, Even.zero, dite_true]
    exact inv_mul_cancel₀ ht0
  let A1 : EvenExt n ℂ := -(degPart 1 (⟨s1⟩ : EvenExt n ℂ))
  have hA1 : isDeg 1 A1 := fun I hI => by
    change -(if I.val.card = 2 * 1 then s1 I else 0) = 0; simp [show I.val.card ≠ 2 * 1 by omega]
  obtain ⟨Gexp, hGexp⟩ := exists_symExp A1 hA1
  let G2 : CliffordSym n := G1.trans Gexp
  let s2 : HalfSpin n := G2.halfEquiv s
  have hs2_eq : (⟨s2⟩ : EvenExt n ℂ) = yTil (⟨s1⟩ : EvenExt n ℂ) := by
    have h1 : s2 = Gexp.halfEquiv s1 := CliffordSym.trans_halfEquiv G1 Gexp s
    rw [h1, hGexp]
    unfold yTil
    have hsc : scaleDeg (s1 (evenEmpty n)) (⟨s1⟩ : EvenExt n ℂ) = ⟨s1⟩ := by
      rw [hs1_0]; apply EvenExt.ext; intro M; change (1 : ℂ) ^ _ * s1 M = s1 M; simp
    rw [hsc]
  have hs2_0 : s2 (evenEmpty n) = 1 := by
    have := congrArg (fun x : EvenExt n ℂ => x.coeff (evenEmpty n)) hs2_eq
    change s2 (evenEmpty n) = (yTil ⟨s1⟩).coeff (evenEmpty n) at this
    rw [this, yTil_coeff_empty]
    exact hs1_0
  have hs2_deg2 : ∀ I : EvenIndex n, I.val.card = 2 → s2 I = 0 := by
    intro I hI
    have := congrArg (fun x : EvenExt n ℂ => x.coeff I) hs2_eq
    change s2 I = (yTil ⟨s1⟩).coeff I at this
    rw [this, yTil_coeff_deg2 _ I hI]
  have hs2_E : s2 ∈ detectorE n := (detectorE_invariant G2 s).mpr hsE
  -- Helper: if `x ∈ detectorE n`, `x_∅ = 1`, `x_2 = 0`, and `ω = degPart 2 x` satisfies `ω * ω = 0`,
  -- then `x = oneHalfSpin n + ω.coeff`!
  have hrecon : ∀ x : HalfSpin n, x ∈ detectorE n → x (evenEmpty n) = 1 →
      (∀ I : EvenIndex n, I.val.card = 2 → x I = 0) →
      degPart 2 (⟨x⟩ : EvenExt n ℂ) * degPart 2 (⟨x⟩ : EvenExt n ℂ) = 0 →
      x = oneHalfSpin n + (degPart 2 (⟨x⟩ : EvenExt n ℂ)).coeff := by
    intro x hxE hx0 hx2 hωsq
    let ωx : EvenExt n ℂ := degPart 2 (⟨x⟩ : EvenExt n ℂ)
    have hyx : yTil (⟨x⟩ : EvenExt n ℂ) = ⟨x⟩ := by
      unfold yTil
      have hd1 : degPart 1 (⟨x⟩ : EvenExt n ℂ) = 0 := by
        apply EvenExt.ext; intro M
        change (if M.val.card = 2 * 1 then x M else 0) = 0
        by_cases hM : M.val.card = 2
        · simp [hM, hx2 M hM]
        · simp [show M.val.card ≠ 2 * 1 by omega]
      have hsc : scaleDeg (x (evenEmpty n)) (⟨x⟩ : EvenExt n ℂ) = ⟨x⟩ := by
        rw [hx0]; apply EvenExt.ext; intro M; change (1 : ℂ) ^ _ * x M = x M; simp
      rw [hd1, neg_zero, expEven_zero, one_mul, hsc]
    have h1sub : 1 - YTilInv (⟨x⟩ : EvenExt n ℂ) = (2 : ℂ) • ωx := by
      apply EvenExt.ext; intro I
      by_cases hI4 : I.val.card < 4
      · rw [one_sub_YTilInv_coeff_lt4 _ I hI4]
        change 0 = 2 * (if I.val.card = 2 * 2 then x I else 0)
        rw [if_neg (by omega), mul_zero]
      · by_cases hIeq4 : I.val.card = 4
        · have hz4 := zTil_coeff_deg4_deg6_of_scalar_one hx0 I (Or.inl hIeq4)
          rw [zTil_coeff_eq, if_pos (by omega), hyx] at hz4
          simp only [Algebra.algebraMap_self, RingHom.id_apply, hIeq4, show 4 / 2 = 2 by rfl] at hz4
          change (1 - YTilInv ⟨x⟩).coeff I = 2 * (if I.val.card = 2 * 2 then x I else 0)
          rw [if_pos (by omega)]
          have h2f : ((2 : ℕ).factorial : ℂ) = 2 := by norm_num [Nat.factorial]
          rw [h2f] at hz4
          linear_combination 2 * hz4
        · have hI6 : 6 ≤ I.val.card := by rcases I.property with ⟨k, hk⟩; omega
          have hz0 := hxE (CliffordSym.id n) (by rw [CliffordSym.id_halfEquiv, hx0]; exact one_ne_zero) I hI6
          rw [CliffordSym.id_halfEquiv, zTil_coeff_eq, if_pos (by omega)] at hz0
          simp only [Algebra.algebraMap_self, RingHom.id_apply] at hz0
          have h0 := (mul_eq_zero.mp hz0).resolve_left
            (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
          rw [h0]
          change 0 = 2 * (if I.val.card = 2 * 2 then x I else 0)
          rw [if_neg (by omega), mul_zero]
    have hYTilInv_eq : YTilInv (⟨x⟩ : EvenExt n ℂ) = 1 - (2 : ℂ) • ωx := by
      calc YTilInv (⟨x⟩ : EvenExt n ℂ) = 1 - (1 - YTilInv ⟨x⟩) := by abel
        _ = 1 - (2 : ℂ) • ωx := by rw [h1sub]
    have hprod : (1 - (2 : ℂ) • ωx) * (1 + (2 : ℂ) • ωx) = 1 := by
      rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hωsq,
        smul_zero, smul_zero]; abel
    have hYTil_eq : YTil (⟨x⟩ : EvenExt n ℂ) = 1 + (2 : ℂ) • ωx := by
      calc YTil (⟨x⟩ : EvenExt n ℂ)
          = YTil (⟨x⟩ : EvenExt n ℂ) * ((1 - (2 : ℂ) • ωx) * (1 + (2 : ℂ) • ωx)) := by rw [hprod, mul_one]
        _ = (YTil (⟨x⟩ : EvenExt n ℂ) * YTilInv ⟨x⟩) * (1 + (2 : ℂ) • ωx) := by rw [hYTilInv_eq]; ring
        _ = 1 + (2 : ℂ) • ωx := by rw [YTil_mul_YTilInv, one_mul]
    funext I
    rcases I.property with ⟨k, hk⟩
    by_cases hk0 : k = 0
    · have hIe : I = evenEmpty n := Subtype.ext (Finset.card_eq_zero.mp (by omega))
      rw [hIe, hx0]
      change 1 = (if (∅ : Finset (Fin n)) = ∅ then (1 : ℂ) else 0) +
        (if (∅ : Finset (Fin n)).card = 2 * 2 then x (evenEmpty n) else 0)
      simp
    · by_cases hk1 : k = 1
      · rw [hx2 I (by omega)]
        have hne : I.val ≠ ∅ := fun h => by rw [h] at hk; simp at hk; omega
        change 0 = (if I.val = ∅ then (1 : ℂ) else 0) + (if I.val.card = 2 * 2 then x I else 0)
        simp [hne, show I.val.card ≠ 2 * 2 by omega]
      · by_cases hk2 : k = 2
        · have hne : I.val ≠ ∅ := fun h => by rw [h] at hk; simp at hk; omega
          change x I = (if I.val = ∅ then (1 : ℂ) else 0) + (if I.val.card = 2 * 2 then x I else 0)
          simp [hne, show I.val.card = 2 * 2 by omega]
        · have hk3 : 3 ≤ k := by omega
          have hkn : k ≤ n / 2 := by
            have := Finset.card_le_univ I.val; simp [Fintype.card_fin] at this; omega
          have hY_I := congrArg (fun u : EvenExt n ℂ => u.coeff I) hYTil_eq
          have hlhs : (YTil (⟨x⟩ : EvenExt n ℂ)).coeff I = (k.factorial : ℂ) * x I := by
            unfold YTil
            have h1I : (1 : EvenExt n ℂ).coeff I = 0 := by
              change (if I.val = ∅ then (1 : ℂ) else 0) = 0
              have hne : I.val ≠ ∅ := fun h => by rw [h] at hk; simp at hk; omega
              simp [hne]
            change (1 : EvenExt n ℂ).coeff I + _ = _
            rw [h1I, zero_add, coeff_sum_evenExt, hyx]
            have hmem : k ∈ (Finset.range (n / 2 + 1)).filter (· ≥ 2) := by
              simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [Finset.sum_eq_single k]
            · change (k.factorial : ℂ) * ((x (evenEmpty n)) ^ (k - 1) *
                (if I.val.card = 2 * k then x I else 0)) = _
              rw [hx0, one_pow, one_mul, if_pos (by omega)]
            · intro j _ hj
              change (j.factorial : ℂ) * ((x (evenEmpty n)) ^ (j - 1) *
                (if I.val.card = 2 * j then x I else 0)) = 0
              rw [if_neg (by omega), mul_zero, mul_zero]
            · intro h; exact absurd hmem h
          have hrhs : (1 + (2 : ℂ) • ωx).coeff I = 0 := by
            have hne : I.val ≠ ∅ := fun h => by rw [h] at hk; simp at hk; omega
            change (if I.val = ∅ then (1 : ℂ) else 0) + 2 * (if I.val.card = 2 * 2 then x I else 0) = 0
            simp [hne, show I.val.card ≠ 2 * 2 by omega]
          rw [hlhs, hrhs] at hY_I
          have hxI : x I = 0 :=
            (mul_eq_zero.mp hY_I).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
          have hne : I.val ≠ ∅ := fun h => by rw [h] at hk; simp at hk; omega
          rw [hxI]
          change 0 = (if I.val = ∅ then (1 : ℂ) else 0) + (if I.val.card = 2 * 2 then x I else 0)
          simp [hne, show I.val.card ≠ 2 * 2 by omega]
  -- Case split on whether `degPart 2 s2 = 0`!
  by_cases hω0 : ∀ U : EvenIndex n, U.val.card = 4 → s2 U = 0
  · refine ⟨G2, Or.inl ?_⟩
    have hd2 : degPart 2 (⟨s2⟩ : EvenExt n ℂ) = 0 := by
      apply EvenExt.ext; intro I
      change (if I.val.card = 2 * 2 then s2 I else 0) = 0
      by_cases hI : I.val.card = 4
      · simp [hI, hω0 I hI]
      · simp [show I.val.card ≠ 2 * 2 by omega]
    have hsq : degPart 2 (⟨s2⟩ : EvenExt n ℂ) * degPart 2 (⟨s2⟩ : EvenExt n ℂ) = 0 := by
      rw [hd2, zero_mul]
    have h1 := hrecon s2 hs2_E hs2_0 hs2_deg2 hsq
    have h0c : (0 : EvenExt n ℂ).coeff = 0 := rfl
    rw [hd2, h0c, add_zero] at h1
    exact h1
  · -- Pick `U` with `|U| = 4` and `s2 U ≠ 0`
    push Not at hω0
    obtain ⟨U, hU4, hs2U⟩ := hω0
    -- Step 1: Kill all 3-inside coefficients `M` (`|M| = 4`, `|M ∩ U| = 3`) via non-interfering `symTransv`!
    let allPairs : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 ∈ U.val ∧ p.2 ∉ U.val)
    have hkill3 : ∀ S : Finset (Fin n × Fin n), S ⊆ allPairs →
        ∃ H : CliffordSym n,
          let x := H.halfEquiv s2
          x (evenEmpty n) = 1 ∧
          (∀ I : EvenIndex n, I.val.card = 2 → x I = 0) ∧
          x U = s2 U ∧
          (∀ p ∈ S, ∀ M : EvenIndex n, M.val = insert p.2 (U.val.erase p.1) → x M = 0) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty =>
        intro _
        refine ⟨CliffordSym.id n, ?_, ?_, ?_, ?_⟩
        · rw [CliffordSym.id_halfEquiv]; exact hs2_0
        · intro I hI; rw [CliffordSym.id_halfEquiv]; exact hs2_deg2 I hI
        · rw [CliffordSym.id_halfEquiv]
        · intro p hp; exact absurd hp (Finset.notMem_empty p)
      | insert q T hqT ih =>
        intro hsub
        have hTsub : T ⊆ allPairs := Finset.Subset.trans (Finset.subset_insert q T) hsub
        obtain ⟨H, hx0, hx2, hxU, hxT⟩ := ih hTsub
        let x := H.halfEquiv s2
        have hq_mem := Finset.mem_filter.mp (hsub (Finset.mem_insert_self q T))
        have hrU : q.1 ∈ U.val := hq_mem.2.1
        have haU : q.2 ∉ U.val := hq_mem.2.2
        have hra : q.1 ≠ q.2 := fun h => haU (h ▸ hrU)
        let Mq_set : Finset (Fin n) := insert q.2 (U.val.erase q.1)
        have ha_er : q.2 ∉ U.val.erase q.1 := fun h => haU (Finset.mem_of_mem_erase h)
        have hMq_card : Mq_set.card = 4 := by
          rw [Finset.card_insert_of_notMem ha_er, Finset.card_erase_of_mem hrU, hU4]
        let Mq : EvenIndex n := ⟨Mq_set, ⟨2, by omega⟩⟩
        have hsign_ne : bitSign ℂ q.2 (Mq_set.erase q.2) * bitSign ℂ q.1 (Mq_set.erase q.2) ≠ 0 := by
          apply mul_ne_zero <;> (unfold bitSign; exact pow_ne_zero _ (by norm_num))
        let c : ℂ := -(x Mq) / (bitSign ℂ q.2 (Mq_set.erase q.2) * bitSign ℂ q.1 (Mq_set.erase q.2) * s2 U)
        refine ⟨H.trans (symTransv q.1 q.2 hra c), ?_, ?_, ?_, ?_⟩
        · rw [CliffordSym.trans_halfEquiv, symTransv_halfEquiv_apply]
          have hnot : ¬ (q.2 ∈ (evenEmpty n).val ∧ q.1 ∉ (evenEmpty n).val) := by simp [evenEmpty]
          rw [dif_neg hnot, add_zero]; exact hx0
        · intro I hI
          rw [CliffordSym.trans_halfEquiv, symTransv_halfEquiv_apply]
          rw [hx2 I hI, zero_add]
          split_ifs with hcond
          · have hr_not : q.1 ∉ I.val.erase q.2 := fun hr => hcond.2 (Finset.mem_of_mem_erase hr)
            have hcard2 : (insert q.1 (I.val.erase q.2)).card = 2 := by
              rw [Finset.card_insert_of_notMem hr_not, Finset.card_erase_of_mem hcond.1, hI]
            rw [hx2 _ hcard2, mul_zero]
          · rfl
        · rw [CliffordSym.trans_halfEquiv, symTransv_halfEquiv_apply]
          simp [haU, hxU]
        · intro p hp M hM
          rw [CliffordSym.trans_halfEquiv, symTransv_halfEquiv_apply]
          rcases Finset.mem_insert.mp hp with hpq | hpT
          · rw [hpq] at hM
            have hMeq : M = Mq := Subtype.ext hM
            rw [hMeq]
            have haM : q.2 ∈ Mq.val := Finset.mem_insert_self q.2 _
            have hrM : q.1 ∉ Mq.val := by
              simp [Mq, Mq_set, hra, Finset.notMem_erase]
            simp only [haM, hrM, not_false_eq_true, and_self, ↓reduceDIte]
            have hins : insert q.1 (Mq_set.erase q.2) = U.val := by
              rw [Finset.erase_insert ha_er, Finset.insert_erase hrU]
            have hUsub : ∀ h, (⟨insert q.1 (Mq.val.erase q.2), h⟩ : EvenIndex n) = U := fun _ => Subtype.ext hins
            rw [hUsub, hxU]
            change x Mq + c * bitSign ℂ q.2 (Mq_set.erase q.2) * bitSign ℂ q.1 (Mq_set.erase q.2) * s2 U = 0
            dsimp only [c]
            have hb1 : bitSign ℂ q.2 (Mq_set.erase q.2) ≠ 0 := by unfold bitSign; exact pow_ne_zero _ (by norm_num)
            have hb2 : bitSign ℂ q.1 (Mq_set.erase q.2) ≠ 0 := by unfold bitSign; exact pow_ne_zero _ (by norm_num)
            field_simp [hb1, hb2, hs2U]; ring
          · have hp_mem := Finset.mem_filter.mp (hTsub hpT)
            have hxM : H.halfEquiv s2 M = 0 := hxT p hpT M hM
            rw [hxM, zero_add]
            have hnot : ¬ (q.2 ∈ M.val ∧ q.1 ∉ M.val) := by
              rintro ⟨haM, hrM⟩
              rw [hM] at haM hrM
              have hq2p2 : q.2 = p.2 := by
                rcases Finset.mem_insert.mp haM with h | h
                · exact h
                · exact absurd (Finset.mem_of_mem_erase h) haU
              have hq1p1 : q.1 = p.1 := by
                by_contra hne
                exact hrM (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hrU⟩))
              exact hqT (Prod.ext hq1p1 hq2p2 ▸ hpT)
            simp [hnot]
    obtain ⟨H3, hx0, hx2, hxU, hxT⟩ := hkill3 allPairs (Finset.Subset.refl _)
    let G3 : CliffordSym n := G2.trans H3
    let x : HalfSpin n := G3.halfEquiv s
    have hx_eq : x = H3.halfEquiv s2 := CliffordSym.trans_halfEquiv G2 H3 s
    rw [← hx_eq] at hx0 hx2 hxU hxT
    have hxE : x ∈ detectorE n := (detectorE_invariant G3 s).mpr hsE
    have hxU_ne : x U ≠ 0 := hxU ▸ hs2U
    let ω : EvenExt n ℂ := degPart 2 (⟨x⟩ : EvenExt n ℂ)
    let η : EvenExt n ℂ := degPart 4 (⟨x⟩ : EvenExt n ℂ)
    have hquad := detectorE_contract_quad_eq hxE hx0 hx2
    -- 3-inside coefficients of `x` vanish
    have h3in : ∀ M : EvenIndex n, M.val.card = 4 → (M.val ∩ U.val).card = 3 → x M = 0 := by
      intro M hM4 hMU3
      have hUdiff : (U.val \ M.val).card = 1 := by
        have := Finset.card_sdiff_add_card_inter U.val M.val
        have hcomm : (U.val ∩ M.val).card = (M.val ∩ U.val).card := by rw [Finset.inter_comm]
        omega
      have hMdiff : (M.val \ U.val).card = 1 := by
        have := Finset.card_sdiff_add_card_inter M.val U.val; omega
      obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hUdiff
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hMdiff
      have hr : r ∈ U.val \ M.val := hr_eq ▸ Finset.mem_singleton_self r
      have ha : a ∈ M.val \ U.val := ha_eq ▸ Finset.mem_singleton_self a
      have hrU : r ∈ U.val := (Finset.mem_sdiff.mp hr).1
      have haU : a ∉ U.val := (Finset.mem_sdiff.mp ha).2
      have hMeq : M.val = insert a (U.val.erase r) := by
        ext y; simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro hyM
          by_cases hyU : y ∈ U.val
          · right
            refine ⟨?_, hyU⟩
            intro hyeq; subst hyeq; exact (Finset.mem_sdiff.mp hr).2 hyM
          · left
            have : y ∈ M.val \ U.val := Finset.mem_sdiff.mpr ⟨hyM, hyU⟩
            rw [ha_eq, Finset.mem_singleton] at this; exact this
        · rintro (rfl | ⟨hne, hyU⟩)
          · exact (Finset.mem_sdiff.mp ha).1
          · by_contra hyM
            have : y ∈ U.val \ M.val := Finset.mem_sdiff.mpr ⟨hyU, hyM⟩
            rw [hr_eq, Finset.mem_singleton] at this; exact hne this
      exact hxT (r, a) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hrU, haU⟩) M hMeq
    -- Steps 2, 3, 4 via standalone helpers
    have h2in := detectorE_kill2 hU4 hxU_ne hquad h3in
    have h1in := detectorE_kill1 hU4 hxU_ne hquad h3in h2in
    have h0in := detectorE_kill0 hU4 hxU_ne hquad h3in h2in h1in
    -- Step 5: `ω` is supported ONLY on `U`, hence `ω * ω = 0`, so `x = 1 + x U • eBasis U`!
    have hω_onlyU : ∀ M : EvenIndex n, M ≠ U → ω.coeff M = 0 := by
      intro M hMne
      change (if M.val.card = 2 * 2 then x M else 0) = 0
      by_cases hM4 : M.val.card = 4
      · rw [if_pos (by omega)]
        have hlt : (M.val ∩ U.val).card < 4 := by
          have hle : (M.val ∩ U.val).card ≤ 4 := hM4 ▸ Finset.card_le_card Finset.inter_subset_left
          by_contra hge
          have h1 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := M.val) (s₂ := U.val)) (by omega)
          have h2 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := M.val) (s₂ := U.val)) (by omega)
          exact hMne (Subtype.ext (h1.symm.trans h2))
        have hcases : (M.val ∩ U.val).card = 0 ∨ (M.val ∩ U.val).card = 1 ∨
            (M.val ∩ U.val).card = 2 ∨ (M.val ∩ U.val).card = 3 := by omega
        rcases hcases with h0 | h1 | h2 | h3
        · exact h0in M hM4 (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0))
        · exact h1in M hM4 h1
        · exact h2in M hM4 h2
        · exact h3in M hM4 h3
      · rw [if_neg (by omega)]
    have hωsq : ω * ω = 0 := by
      apply EvenExt.ext; intro M
      rw [evenMul_coeff_eq]
      apply Finset.sum_eq_zero; intro I hI
      have hIM : I ⊆ M.val := Finset.mem_powerset.mp hI
      by_cases hIev : Even I.card
      · by_cases hIU : I = U.val
        · have hdev : Even (M.val \ I).card := even_sdiff hIM M.property hIev
          have hne : (⟨M.val \ I, hdev⟩ : EvenIndex n) ≠ U := by
            intro heq
            have hset : M.val \ I = U.val := congrArg Subtype.val heq
            obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < U.val.card)
            have : u0 ∈ M.val \ I := hset.symm ▸ hu0
            exact (Finset.mem_sdiff.mp this).2 (hIU.symm ▸ hu0)
          rw [evenCoeff_of_even ω ⟨M.val \ I, hdev⟩, hω_onlyU _ hne, mul_zero]
        · rw [evenCoeff_of_even ω ⟨I, hIev⟩, hω_onlyU ⟨I, hIev⟩ (fun h => hIU (congrArg Subtype.val h)),
            mul_zero, zero_mul]
      · rw [evenCoeff_of_not_even ω hIev, mul_zero, zero_mul]
    have hx_form : x = oneHalfSpin n + x U • eBasis U := by
      have h1 := hrecon x hxE hx0 hx2 hωsq
      conv_lhs => rw [h1]
      funext M
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eBasis]
      congr 1
      by_cases hMU : M = U
      · rw [hMU]; simp only [↓reduceIte, mul_one]
        change (if U.val.card = 2 * 2 then x U else 0) = x U; simp [hU4]
      · simp only [hMU, ↓reduceIte, mul_zero]
        exact hω_onlyU M hMU
    -- Scale one index `u0 ∈ U` by `(x U)⁻¹` via `symDiag` to turn `1 + x U • e_U` into `1 + e_U`!
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < U.val.card)
    refine ⟨G3.trans (symDiag u0 (x U)⁻¹ (inv_ne_zero hxU_ne)), Or.inr ⟨U, hU4, ?_⟩⟩
    rw [CliffordSym.trans_halfEquiv]
    change (symDiag u0 (x U)⁻¹ (inv_ne_zero hxU_ne)).halfEquiv x = oneHalfSpin n + eBasis U
    funext M
    have hM_form : x M = oneHalfSpin n M + x U * eBasis U M := congrFun hx_form M
    simp only [symDiag, CliffordSym.halfEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, evenOf, extOf, coefficient, M.property, dite_true, hM_form, Pi.add_apply]
    by_cases hM0 : M = evenEmpty n
    · rw [hM0]
      have hne : evenEmpty n ≠ U := fun h => by
        have := congrArg (fun I : EvenIndex n => I.val.card) h; simp [evenEmpty, hU4] at this
      have hu0_not : u0 ∉ (evenEmpty n).val := Finset.notMem_empty u0
      simp [hu0_not, eBasis, hne]
    · by_cases hMU : M = U
      · rw [hMU]
        have h1 : oneHalfSpin n U = 0 := by
          change (if U.val = ∅ then (1 : ℂ) else 0) = 0
          have : U.val ≠ ∅ := fun h => hM0 (hMU.trans (Subtype.ext h))
          simp [this]
        rw [if_pos hu0, h1, zero_add]
        simp only [eBasis, ↓reduceIte, mul_one, inv_mul_cancel₀ hxU_ne, zero_add]
      · have h1 : oneHalfSpin n M = 0 := by
          change (if M.val = ∅ then (1 : ℂ) else 0) = 0
          have : M.val ≠ ∅ := fun h => hM0 (Subtype.ext h)
          simp [this]
        simp [h1, eBasis, hMU]

/-!
### Part 7D: `oneHalfSpin n` and `oneHalfSpin n + eBasis U` belong to `distanceTwoCone n`
-/

lemma oneHalfSpin_empty (n : ℕ) : oneHalfSpin n (evenEmpty n) = 1 := by
  change (if (∅ : Finset (Fin n)) = ∅ then (1 : ℂ) else 0) = 1; simp

lemma oneHalfSpin_ne_zero (n : ℕ) : oneHalfSpin n ≠ 0 := by
  intro h0
  have := congrFun h0 (evenEmpty n)
  rw [oneHalfSpin_empty] at this
  exact one_ne_zero this

lemma eBasis_mem_pureCone {n : ℕ} (U : EvenIndex n) : eBasis U ∈ pureCone n := by
  have h1 := ((symFlipSet U.val U.property).mem_pureCone_iff (oneHalfSpin n)).mpr (oneHalfSpin_mem_pureCone n)
  have hsc := (symScale (n := n) (flipSetSign U.val U.val)⁻¹
    (inv_ne_zero (flipSetSign_ne_zero U.val U.val))).mem_pureCone_iff
      ((symFlipSet U.val U.property).halfEquiv (oneHalfSpin n))
  have heq : (symScale (n := n) (flipSetSign U.val U.val)⁻¹
      (inv_ne_zero (flipSetSign_ne_zero U.val U.val))).halfEquiv
      ((symFlipSet U.val U.property).halfEquiv (oneHalfSpin n)) = eBasis U := by
    funext M
    simp only [symScale, CliffordSym.halfEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, evenOf, Pi.smul_apply, smul_eq_mul, extOf, coefficient, M.property, dite_true]
    rw [symFlipSet_act_apply]
    have hxe : coefficient (oneHalfSpin n) (symmDiff U.val M.val) = if M = U then 1 else 0 := by
      unfold coefficient
      by_cases hMU : M = U
      · rw [hMU]
        have hsd : symmDiff U.val U.val = ∅ := symmDiff_self U.val
        simp only [hsd, Finset.card_empty, Even.zero, dite_true, ↓reduceIte]
        exact oneHalfSpin_empty n
      · have hne : symmDiff U.val M.val ≠ ∅ := by
          intro h0
          have hsub : U.val = M.val := symmDiff_eq_bot.mp h0
          exact hMU (Subtype.ext hsub.symm)
        simp only [hMU, ↓reduceIte]
        by_cases hev : Even (symmDiff U.val M.val).card
        · simp only [hev, dite_true]
          change (if symmDiff U.val M.val = ∅ then (1 : ℂ) else 0) = 0; simp [hne]
        · simp [hev]
    rw [hxe]
    by_cases hMU : M = U
    · rw [hMU]; simp [eBasis, inv_mul_cancel₀ (flipSetSign_ne_zero U.val U.val)]
    · simp [eBasis, hMU]
  rw [← heq]; exact hsc.mpr h1

lemma eBasis_ne_zero {n : ℕ} (U : EvenIndex n) : eBasis U ≠ 0 := by
  intro h0
  have := congrFun h0 U
  simp [eBasis] at this

lemma finrank_annihilator_inf_one_eBasis {n : ℕ} (U : EvenIndex n) (hU : U.val.card = 4) :
    Module.finrank ℂ ↥(annihilator (oneHalfSpin n) ⊓ annihilator (eBasis U)) = n - 4 := by
  let S : Submodule ℂ (SplitSpace n) :=
    { carrier := {v | v.1 = 0 ∧ ∀ i ∈ U.val, v.2 i = 0}
      zero_mem' := ⟨rfl, fun _ _ => rfl⟩
      add_mem' := fun hu hv => ⟨by simp [hu.1, hv.1], fun i hi => by simp [hu.2 i hi, hv.2 i hi]⟩
      smul_mem' := fun c _ hu => ⟨by simp [hu.1], fun i hi => by simp [hu.2 i hi]⟩ }
  have heq : annihilator (oneHalfSpin n) ⊓ annihilator (eBasis U) = S := by
    ext v
    simp only [Submodule.mem_inf, mem_annihilator_iff, S, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hv1, hvU⟩
      have hfst : v.1 = 0 := by
        funext i
        have h := hv1 ⟨{i}, by simp⟩
        rw [cliffordCoefficient_singleton] at h
        have h10 : oneHalfSpin n (evenEmpty n) = 1 := oneHalfSpin_empty n
        have hc0 : ∀ j : Fin n, contract1 j (extOf (oneHalfSpin n)) {i} = 0 := by
          intro j; unfold contract1
          split_ifs with hji
          · rfl
          · have hne : insert j ({i} : Finset (Fin n)) ≠ ∅ := Finset.insert_ne_empty _ _
            unfold extOf coefficient
            split_ifs with hev
            · change bitSign ℂ j {i} * (if insert j {i} = ∅ then (1 : ℂ) else 0) = 0; simp [hne]
            · simp
        simp [h10, hc0] at h
        exact h
      refine ⟨hfst, fun i hi => ?_⟩
      have hcard : (U.val.erase i).card = 3 := by rw [Finset.card_erase_of_mem hi, hU]
      have hodd : Odd (U.val.erase i).card := ⟨1, by omega⟩
      have h := hvU ⟨U.val.erase i, hodd⟩
      unfold cliffordCoefficient at h
      rw [Finset.sum_eq_single i] at h
      · simp only [Finset.notMem_erase, ↓reduceIte, Finset.insert_erase hi] at h
        have hcoef : coefficient (eBasis U) U.val = 1 := by
          unfold coefficient; simp [U.property, eBasis]
        rw [hcoef, mul_one] at h
        have hpow : (-1 : ℂ) ^ ({j ∈ U.val.erase i | j < i}).card ≠ 0 := pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp h).resolve_left hpow
      · intro j _ hji
        by_cases hj : j ∈ U.val.erase i
        · simp [hj, hfst]
        · simp only [hj, ↓reduceIte]
          have hne : insert j (U.val.erase i) ≠ U.val := by
            intro heq'
            have hjU : j ∈ U.val := heq' ▸ Finset.mem_insert_self j _
            exact hj (Finset.mem_erase.mpr ⟨hji, hjU⟩)
          have hcoef : coefficient (eBasis U) (insert j (U.val.erase i)) = 0 := by
            unfold coefficient
            by_cases hev : Even (insert j (U.val.erase i)).card
            · simp only [hev, dite_true, eBasis]
              have hne' : (⟨insert j (U.val.erase i), hev⟩ : EvenIndex n) ≠ U := fun h => hne (congrArg Subtype.val h)
              simp [hne']
            · simp [hev]
          rw [hcoef, mul_zero, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ i) h'
    · rintro ⟨hfst, hv2⟩
      constructor
      · intro I
        unfold cliffordCoefficient
        apply Finset.sum_eq_zero; intro i _
        by_cases hi : i ∈ I.val
        · simp [hi, hfst]
        · simp only [hi, ↓reduceIte]
          have hne : insert i I.val ≠ ∅ := Finset.insert_ne_empty _ _
          have hcoef : coefficient (oneHalfSpin n) (insert i I.val) = 0 := by
            unfold coefficient
            split_ifs with hev
            · change (if insert i I.val = ∅ then (1 : ℂ) else 0) = 0; simp [hne]
            · rfl
          rw [hcoef, mul_zero, mul_zero]
      · intro I
        unfold cliffordCoefficient
        apply Finset.sum_eq_zero; intro i _
        by_cases hi : i ∈ I.val
        · simp [hi, hfst]
        · simp only [hi, ↓reduceIte]
          by_cases heq' : insert i I.val = U.val
          · have hiU : i ∈ U.val := heq' ▸ Finset.mem_insert_self i _
            rw [hv2 i hiU, zero_mul, mul_zero]
          · have hcoef : coefficient (eBasis U) (insert i I.val) = 0 := by
              unfold coefficient
              by_cases hev : Even (insert i I.val).card
              · simp only [hev, dite_true, eBasis]
                have hne' : (⟨insert i I.val, hev⟩ : EvenIndex n) ≠ U := fun h => heq' (congrArg Subtype.val h)
                simp [hne']
              · simp [hev]
            rw [hcoef, mul_zero, mul_zero]
  rw [heq]
  let e : S ≃ₗ[ℂ] ({i : Fin n // i ∉ U.val} → ℂ) :=
    { toFun := fun v i => v.1.2 i.1
      invFun := fun f => ⟨(0, fun i => if h : i ∉ U.val then f ⟨i, h⟩ else 0),
        ⟨rfl, fun i hi => by simp [hi]⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by
        apply Subtype.ext; apply Prod.ext
        · exact v.2.1.symm
        · funext i
          by_cases hi : i ∈ U.val
          · simp [hi, v.2.2 i hi]
          · simp [hi]
      right_inv := fun f => by funext i; simp [i.2] }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have hcard : Fintype.card {i : Fin n // i ∉ U.val} = (U.valᶜ : Finset (Fin n)).card := by
    rw [Fintype.card_subtype]
    congr 1; ext i; simp
  rw [hcard, Finset.card_compl, Fintype.card_fin, hU]

lemma oneAddEBasis_mem_distanceTwoCone {n : ℕ} (U : EvenIndex n) (hU : U.val.card = 4) :
    oneHalfSpin n + eBasis U ∈ distanceTwoCone n := by
  intro p hp
  apply hp
  refine ⟨oneHalfSpin n, oneHalfSpin_mem_pureCone n, eBasis U, eBasis_mem_pureCone U,
    oneHalfSpin_ne_zero n, eBasis_ne_zero U, finrank_annihilator_inf_one_eBasis U hU, rfl⟩

lemma oneHalfSpin_mem_distanceTwoCone {n : ℕ} (hn : 4 ≤ n) :
    oneHalfSpin n ∈ distanceTwoCone n := by
  -- Pick `U = {0, 1, 2, 3}` inside `Fin n`
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  let f3 : Fin n := ⟨3, by omega⟩
  let Uset : Finset (Fin n) := {f0, f1, f2, f3}
  have hU4 : Uset.card = 4 := by
    have h01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
    have h02 : f0 ≠ f2 := by simp [f0, f2, Fin.ext_iff]
    have h03 : f0 ≠ f3 := by simp [f0, f3, Fin.ext_iff]
    have h12 : f1 ≠ f2 := by simp [f1, f2, Fin.ext_iff]
    have h13 : f1 ≠ f3 := by simp [f1, f3, Fin.ext_iff]
    have h23 : f2 ≠ f3 := by simp [f2, f3, Fin.ext_iff]
    simp [Uset, Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
  let U : EvenIndex n := ⟨Uset, ⟨2, by omega⟩⟩
  intro p hp
  obtain ⟨q, hq_eval⟩ := exists_mvPoly_eval_polyCurve
    (fun t => oneHalfSpin n + t • eBasis U)
    (fun I => ⟨Polynomial.C (oneHalfSpin n I) + Polynomial.X * Polynomial.C (eBasis U I), fun t => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]⟩) p
  have hq0 : q = 0 := poly_eq_zero_of_mul_ne_zero_imp (Polynomial.X_ne_zero (R := ℂ)) <| by
    intro t ht
    rw [Polynomial.eval_X] at ht
    rw [hq_eval]
    apply hp
    have ht_pure : t • eBasis U ∈ pureCone n := by
      have hsc := (symScale t ht).mem_pureCone_iff (eBasis U)
      have heq : (symScale t ht).halfEquiv (eBasis U) = t • eBasis U := by
        funext J
        simp only [symScale, CliffordSym.halfEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, evenOf, Pi.smul_apply, smul_eq_mul, extOf, coefficient, J.property, dite_true]
      rw [← heq]; exact hsc.mpr (eBasis_mem_pureCone U)
    have ht_ann : annihilator (t • eBasis U) = annihilator (eBasis U) := by
      ext v
      simp only [mem_annihilator_iff]
      constructor <;> intro h I
      · have h1 := h I
        have hlin : cliffordCoefficient (t • eBasis U) v I = t * cliffordCoefficient (eBasis U) v I := by
          unfold cliffordCoefficient
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hcoef : ∀ S : Finset (Fin n), coefficient (t • eBasis U) S = t * coefficient (eBasis U) S := by
            intro S; unfold coefficient; split_ifs <;> simp
          split_ifs <;> simp [hcoef] <;> ring
        rw [hlin] at h1
        exact (mul_eq_zero.mp h1).resolve_left ht
      · have hlin : cliffordCoefficient (t • eBasis U) v I = t * cliffordCoefficient (eBasis U) v I := by
          unfold cliffordCoefficient
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hcoef : ∀ S : Finset (Fin n), coefficient (t • eBasis U) S = t * coefficient (eBasis U) S := by
            intro S; unfold coefficient; split_ifs <;> simp
          split_ifs <;> simp [hcoef] <;> ring
        rw [hlin, h I, mul_zero]
    refine ⟨oneHalfSpin n, oneHalfSpin_mem_pureCone n, t • eBasis U, ht_pure,
      oneHalfSpin_ne_zero n, smul_ne_zero ht (eBasis_ne_zero U), ?_, rfl⟩
    rw [ht_ann]; exact finrank_annihilator_inf_one_eBasis U hU4
  have := hq_eval 0
  rw [hq0, Polynomial.eval_zero, zero_smul, add_zero] at this
  exact this.symm

/-- Complete Step 5 characterization: for `4 ≤ n`, `detectorE n = distanceTwoCone n`! -/
theorem detectorE_eq_distanceTwoCone {n : ℕ} (hn : 4 ≤ n) :
    detectorE n = distanceTwoCone n := by
  ext s
  constructor
  · intro hsE
    by_cases hs0 : s = 0
    · subst hs0
      -- `0 ∈ distanceTwoCone n` as limit `t • oneHalfSpin n` as `t → 0`
      intro p hp
      obtain ⟨q, hq_eval⟩ := exists_mvPoly_eval_polyCurve
        (fun t => t • oneHalfSpin n)
        (fun I => ⟨Polynomial.X * Polynomial.C (oneHalfSpin n I), fun t => by
          simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
            Pi.smul_apply, smul_eq_mul]⟩) p
      have hq0 : q = 0 := poly_eq_zero_of_mul_ne_zero_imp (Polynomial.X_ne_zero (R := ℂ)) <| by
        intro t ht
        rw [Polynomial.eval_X] at ht
        rw [hq_eval]
        have hmem : t • oneHalfSpin n ∈ distanceTwoCone n := by
          have heq : (symScale t ht).halfEquiv (oneHalfSpin n) = t • oneHalfSpin n := by
            funext J
            simp only [symScale, CliffordSym.halfEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
              AddHom.coe_mk, evenOf, Pi.smul_apply, smul_eq_mul, extOf, coefficient, J.property, dite_true]
          rw [← heq]
          exact ((symScale t ht).mem_distanceTwoCone_iff (oneHalfSpin n)).mpr (oneHalfSpin_mem_distanceTwoCone hn)
        exact hmem p hp
      have := hq_eval 0
      rw [hq0, Polynomial.eval_zero, zero_smul] at this
      exact this.symm
    · obtain ⟨G, hG⟩ := detectorE_orbit_classification hsE hs0
      rw [← G.mem_distanceTwoCone_iff s]
      rcases hG with h1 | ⟨U, hU4, h2⟩
      · rw [h1]; exact oneHalfSpin_mem_distanceTwoCone hn
      · rw [h2]; exact oneAddEBasis_mem_distanceTwoCone U hU4
  · exact fun h => distanceTwoCone_subset_detectorE h

/-!
## Part 8: Elementary Tangent Lower Bounds on Both Nonzero Orbits and Final Proof
-/

/-- Purely algebraic polynomial-curve tangent lemma: if `t ↦ (p I).eval t` stays in `S`,
    then its velocity `I ↦ (p I).coeff 1` lies in `tangentSpace S` at `I ↦ (p I).coeff 0`. -/
lemma mem_tangentSpace_of_polyCurve {n : ℕ} {S : Set (HalfSpin n)}
    (p : EvenIndex n → Polynomial ℂ)
    (hmem : ∀ t : ℂ, (fun I => (p I).eval t) ∈ S) :
    (fun I => (p I).coeff 1) ∈ tangentSpace S (fun I => (p I).coeff 0) := by
  let s : HalfSpin n := fun I => (p I).coeff 0
  let v : HalfSpin n := fun I => (p I).coeff 1
  let phi : MvPolynomial (EvenIndex n) ℂ →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom (Polynomial.C (R := ℂ)) p
  have heval_phi : ∀ (Q : MvPolynomial (EvenIndex n) ℂ) (t : ℂ),
      (phi Q).eval t = MvPolynomial.eval (fun I => (p I).eval t) Q := by
    intro Q t
    induction Q using MvPolynomial.induction_on with
    | C c => simp [phi]
    | add q1 q2 ih1 ih2 => simp [map_add, ih1, ih2]
    | mul_X q i ih =>
      rw [map_mul, Polynomial.eval_mul, MvPolynomial.eval_mul, ih]
      simp [phi]
  have hcoeff0_phi : ∀ Q : MvPolynomial (EvenIndex n) ℂ,
      (phi Q).coeff 0 = MvPolynomial.eval s Q := by
    intro Q
    rw [Polynomial.coeff_zero_eq_eval_zero, heval_phi Q 0]
    have hs_eq : (fun I => (p I).eval 0) = s := funext fun I => (Polynomial.coeff_zero_eq_eval_zero (p I)).symm
    rw [hs_eq]
  have hcoeff1_phi : ∀ Q : MvPolynomial (EvenIndex n) ℂ,
      (phi Q).coeff 1 = derivAt s v Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      simp only [phi, MvPolynomial.eval₂Hom_C, Polynomial.coeff_C, Nat.one_ne_zero, ↓reduceIte,
        derivAt_C]
    | add q1 q2 ih1 ih2 =>
      rw [map_add, Polynomial.coeff_add, derivAt_add, ih1, ih2]
    | mul_X q i ih =>
      rw [map_mul, derivAt_mul, derivAt_X, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
      simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, phi, MvPolynomial.eval₂Hom_X',
        hcoeff0_phi, ih]
      change MvPolynomial.eval s q * v i + derivAt s v q * s i = _
      rw [MvPolynomial.eval_X]; ring
  rw [mem_tangentSpace_iff]
  intro Q hQ
  have hphi0 : phi Q = 0 := poly_eq_zero_of_mul_ne_zero_imp (one_ne_zero : (1 : Polynomial ℂ) ≠ 0) <| by
    intro t _
    rw [heval_phi Q t]
    exact hQ _ (hmem t)
  rw [← hcoeff1_phi Q, hphi0, Polynomial.coeff_zero]

/-- Special case for linear curves `t ↦ s + t • v` lying in `S`. -/
lemma mem_tangentSpace_of_line {n : ℕ} {S : Set (HalfSpin n)} (s v : HalfSpin n)
    (hmem : ∀ t : ℂ, s + t • v ∈ S) :
    v ∈ tangentSpace S s := by
  let p : EvenIndex n → Polynomial ℂ := fun I => Polynomial.C (s I) + Polynomial.X * Polynomial.C (v I)
  have hp0 : (fun I => (p I).coeff 0) = s := by
    funext I; simp [p]
  have hp1 : (fun I => (p I).coeff 1) = v := by
    funext I; simp [p]
  have hcurve : ∀ t : ℂ, (fun I => (p I).eval t) ∈ S := by
    intro t
    have heq : (fun I => (p I).eval t) = s + t • v := by
      funext I
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]; exact hmem t
  have := mem_tangentSpace_of_polyCurve p hcurve
  rwa [hp0, hp1] at this

lemma sum_pure_mem_secantCone {n : ℕ} {a b : HalfSpin n} (ha : a ∈ pureCone n) (hb : b ∈ pureCone n) :
    a + b ∈ secantCone n := fun p hp => hp (a + b) ⟨a, ha, b, hb, rfl⟩

lemma smul_mem_pureCone {n : ℕ} (c : ℂ) {a : HalfSpin n} (ha : a ∈ pureCone n) :
    c • a ∈ pureCone n := by
  by_cases hc : c = 0
  · subst hc; left; simp
  · have hsc := ((symScale c hc).mem_pureCone_iff a).mpr ha
    have heq : (symScale c hc).halfEquiv a = c • a := by
      funext I
      simp only [symScale, CliffordSym.halfEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, evenOf, Pi.smul_apply, smul_eq_mul, extOf, coefficient, I.property, dite_true]
    rwa [heq] at hsc

lemma card_EvenIndex_succ (m : ℕ) : Fintype.card (EvenIndex (m + 1)) = 2 ^ m := by
  let e : Finset (Fin m) ≃ EvenIndex (m + 1) :=
    { toFun := fun S =>
        if h : Even S.card then
          ⟨S.map Fin.castSuccEmb, by simpa [Finset.card_map] using h⟩
        else
          ⟨insert (Fin.last m) (S.map Fin.castSuccEmb), by
            have hnot : Fin.last m ∉ S.map Fin.castSuccEmb := by
              simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
              intro x _ hx; exact Fin.castSucc_ne_last x hx
            rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
            rcases Nat.not_even_iff_odd.mp h with ⟨k, hk⟩
            exact ⟨k + 1, by omega⟩⟩
      invFun := fun I => (I.val.erase (Fin.last m)).preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h)
      left_inv := fun S => by
        dsimp only
        split_ifs with h
        · have hnot : Fin.last m ∉ S.map Fin.castSuccEmb := by
            simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
            intro x _ hx; exact Fin.castSucc_ne_last x hx
          ext x
          simp [Finset.erase_eq_of_notMem hnot]
        · have hnot : Fin.last m ∉ S.map Fin.castSuccEmb := by
            simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
            intro x _ hx; exact Fin.castSucc_ne_last x hx
          ext x
          simp [Finset.erase_insert hnot]
      right_inv := fun I => by
        apply Subtype.ext; dsimp only
        let T : Finset (Fin m) :=
          (I.val.erase (Fin.last m)).preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h)
        have hmap : T.map Fin.castSuccEmb = I.val.erase (Fin.last m) := by
          ext y
          simp only [Finset.mem_map, Fin.castSuccEmb_apply]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact Finset.mem_preimage.mp hx
          · intro hy
            have hne : y ≠ Fin.last m := (Finset.mem_erase.mp hy).1
            obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
            exact ⟨x, Finset.mem_preimage.mpr hy, rfl⟩
        have hTcard : T.card = (I.val.erase (Fin.last m)).card := by
          rw [← hmap, Finset.card_map]
        by_cases hlast : Fin.last m ∈ I.val
        · have hodd : ¬ Even T.card := by
            rw [hTcard, Finset.card_erase_of_mem hlast]
            have hpos : 0 < I.val.card := Finset.card_pos.mpr ⟨Fin.last m, hlast⟩
            rcases I.property with ⟨k, hk⟩
            intro ⟨j, hj⟩; omega
          rw [dif_neg hodd]; dsimp only; rw [hmap, Finset.insert_erase hlast]
        · have hev : Even T.card := by
            rw [hTcard, Finset.erase_eq_of_notMem hlast]; exact I.property
          rw [dif_pos hev]; dsimp only; rw [hmap, Finset.erase_eq_of_notMem hlast] }
  rw [← Fintype.card_congr e, Fintype.card_finset, Fintype.card_fin]

/-- Tangent lower bound at `oneHalfSpin n`: the tangent space is all of `HalfSpin n`,
    of dimension `2^(n-1) > n*(n-1) + 2` for `7 ≤ n`. -/
theorem finrank_tangentSpace_oneHalfSpin_gt {n : ℕ} (hn : 7 ≤ n) :
    n * (n - 1) + 2 < Module.finrank ℂ (tangentSpace (secantCone n) (oneHalfSpin n)) := by
  have htop : tangentSpace (secantCone n) (oneHalfSpin n) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hsum : v = ∑ I : EvenIndex n, v I • eBasis I := by
      funext J
      rw [Finset.sum_apply, Finset.sum_eq_single J]
      · simp [eBasis]
      · intro I _ hne; simp [eBasis, hne.symm]
      · intro h; exact absurd (Finset.mem_univ J) h
    rw [hsum]
    refine Submodule.sum_mem _ fun I _ => Submodule.smul_mem _ _ ?_
    exact mem_tangentSpace_of_line (oneHalfSpin n) (eBasis I) fun t =>
      sum_pure_mem_secantCone (oneHalfSpin_mem_pureCone n) (smul_mem_pureCone t (eBasis_mem_pureCone I))
  rw [htop, finrank_top, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [card_EvenIndex_succ, Nat.add_sub_cancel]
  have hm : 6 ≤ m := by omega
  clear hn htop
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2k : 2 * (k + 1) ≤ 2 ^ k := by
      clear ih
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ r hr ihr =>
        calc 2 * (r + 1 + 1) ≤ 2 * (r + 1) + 2 * (r + 1) := by omega
          _ ≤ 2 ^ r + 2 ^ r := Nat.add_le_add ihr ihr
          _ = 2 ^ (r + 1) := by ring
    calc (k + 1 + 1) * (k + 1) + 2
        = ((k + 1) * k + 2) + 2 * (k + 1) := by ring
      _ < 2 ^ k + 2 ^ k := Nat.add_lt_add_of_lt_of_le ih h2k
      _ = 2 ^ (k + 1) := by ring

/-- Product of two disjoint `ePair` elements in `EvenExt n ℂ` is a signed basis element. -/
lemma ePair_mul_ePair_disjoint {n : ℕ} {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (hdisj : Disjoint ({a, b} : Finset (Fin n)) ({c, d} : Finset (Fin n))) :
    let U : EvenIndex n := ⟨({a, b} : Finset (Fin n)) ∪ {c, d}, by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair (ne_of_lt hab), Finset.card_pair (ne_of_lt hcd)]
      exact ⟨2, rfl⟩⟩
    (ePair (R := ℂ) a b hab * ePair (R := ℂ) c d hcd).coeff =
      wSign ℂ ({a, b} : Finset (Fin n)) ({c, d} : Finset (Fin n)) • eBasis U := by
  intro U
  funext M
  rw [evenMul_coeff_eq]
  simp only [Pi.smul_apply, smul_eq_mul, eBasis]
  by_cases hMU : M = U
  · rw [hMU, if_pos rfl, mul_one]
    have hsub : ({a, b} : Finset (Fin n)) ∈ U.val.powerset := Finset.mem_powerset.mpr Finset.subset_union_left
    rw [Finset.sum_eq_single ({a, b} : Finset (Fin n))]
    · have hdiff : U.val \ {a, b} = {c, d} := Finset.union_sdiff_cancel_left hdisj
      have hev1 : Even ({a, b} : Finset (Fin n)).card := by rw [Finset.card_pair (ne_of_lt hab)]; exact ⟨1, rfl⟩
      have hev2 : Even ({c, d} : Finset (Fin n)).card := by rw [Finset.card_pair (ne_of_lt hcd)]; exact ⟨1, rfl⟩
      rw [hdiff, evenCoeff_of_even _ ⟨{a, b}, hev1⟩, evenCoeff_of_even _ ⟨{c, d}, hev2⟩]
      simp [ePair]
    · intro I _ hne
      by_cases hIev : Even I.card
      · rw [evenCoeff_of_even _ ⟨I, hIev⟩]
        change wSign ℂ I _ * (if I = {a, b} then (1 : ℂ) else 0) * _ = 0
        simp [hne]
      · rw [evenCoeff_of_not_even _ hIev, mul_zero, zero_mul]
    · intro h; exact absurd hsub h
  · rw [if_neg hMU, mul_zero]
    apply Finset.sum_eq_zero; intro I hI
    have hIM : I ⊆ M.val := Finset.mem_powerset.mp hI
    by_cases hIev : Even I.card
    · by_cases hIeq : I = {a, b}
      · have hdev : Even (M.val \ I).card := even_sdiff hIM M.property hIev
        have hne2 : M.val \ I ≠ {c, d} := by
          intro hcd_eq
          apply hMU; apply Subtype.ext
          rw [← Finset.union_sdiff_of_subset hIM, hcd_eq, hIeq]
        rw [evenCoeff_of_even _ ⟨M.val \ I, hdev⟩]
        change _ * (if M.val \ I = {c, d} then (1 : ℂ) else 0) = 0
        simp [hne2]
      · rw [evenCoeff_of_even _ ⟨I, hIev⟩]
        change wSign ℂ I _ * (if I = {a, b} then (1 : ℂ) else 0) * _ = 0
        simp [hIeq]
    · rw [evenCoeff_of_not_even _ hIev, mul_zero, zero_mul]

/-- Product `ePair a b * eBasis U` when `{a, b}` is disjoint from `U`. -/
lemma ePair_mul_eBasis_disjoint {n : ℕ} {a b : Fin n} (hab : a < b) (U : EvenIndex n)
    (hdisj : Disjoint ({a, b} : Finset (Fin n)) U.val) :
    let V : EvenIndex n := ⟨({a, b} : Finset (Fin n)) ∪ U.val, by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair (ne_of_lt hab)]
      rcases U.property with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩⟩
    (ePair (R := ℂ) a b hab * ⟨eBasis U⟩).coeff =
      wSign ℂ ({a, b} : Finset (Fin n)) U.val • eBasis V := by
  intro V
  funext M
  rw [evenMul_coeff_eq]
  simp only [Pi.smul_apply, smul_eq_mul, eBasis]
  by_cases hMV : M = V
  · rw [hMV, if_pos rfl, mul_one]
    have hsub : ({a, b} : Finset (Fin n)) ∈ V.val.powerset := Finset.mem_powerset.mpr Finset.subset_union_left
    rw [Finset.sum_eq_single ({a, b} : Finset (Fin n))]
    · have hdiff : V.val \ {a, b} = U.val := Finset.union_sdiff_cancel_left hdisj
      have hev1 : Even ({a, b} : Finset (Fin n)).card := by rw [Finset.card_pair (ne_of_lt hab)]; exact ⟨1, rfl⟩
      rw [hdiff, evenCoeff_of_even _ ⟨{a, b}, hev1⟩, evenCoeff_of_even _ U]
      simp [ePair, eBasis]
    · intro I _ hne
      by_cases hIev : Even I.card
      · rw [evenCoeff_of_even _ ⟨I, hIev⟩]
        change wSign ℂ I _ * (if I = {a, b} then (1 : ℂ) else 0) * _ = 0
        simp [hne]
      · rw [evenCoeff_of_not_even _ hIev, mul_zero, zero_mul]
    · intro h; exact absurd hsub h
  · rw [if_neg hMV, mul_zero]
    apply Finset.sum_eq_zero; intro I hI
    have hIM : I ⊆ M.val := Finset.mem_powerset.mp hI
    by_cases hIev : Even I.card
    · by_cases hIeq : I = {a, b}
      · have hdev : Even (M.val \ I).card := even_sdiff hIM M.property hIev
        have hne2 : (⟨M.val \ I, hdev⟩ : EvenIndex n) ≠ U := by
          intro hU_eq
          apply hMV; apply Subtype.ext
          have hset : M.val \ I = U.val := congrArg Subtype.val hU_eq
          rw [← Finset.union_sdiff_of_subset hIM, hset, hIeq]
        rw [evenCoeff_of_even _ ⟨M.val \ I, hdev⟩]
        change _ * (if (⟨M.val \ I, hdev⟩ : EvenIndex n) = U then (1 : ℂ) else 0) = 0
        simp [hne2]
      · rw [evenCoeff_of_even _ ⟨I, hIev⟩]
        change wSign ℂ I _ * (if I = {a, b} then (1 : ℂ) else 0) * _ = 0
        simp [hIeq]
    · rw [evenCoeff_of_not_even _ hIev, mul_zero, zero_mul]

/-- Tangent lower bound at `oneHalfSpin n + eBasis U` (`|U| = 4`, `7 ≤ n`):
    contains all `eBasis I` with `|I \ U| ≤ 2`, giving dimension at least
    `8 * (1 + (n - 4) + choose (n - 4) 2) > n*(n-1) + 2`. -/
theorem finrank_tangentSpace_oneAddEBasis_gt {n : ℕ} (hn : 7 ≤ n)
    (U : EvenIndex n) (hU4 : U.val.card = 4) :
    n * (n - 1) + 2 < Module.finrank ℂ (tangentSpace (secantCone n) (oneHalfSpin n + eBasis U)) := by
  let p0 : HalfSpin n := oneHalfSpin n + eBasis U
  -- Case A: `eBasis (evenEmpty n) = oneHalfSpin n ∈ T`
  have hCaseA : eBasis (evenEmpty n) ∈ tangentSpace (secantCone n) p0 := by
    have heq : eBasis (evenEmpty n) = oneHalfSpin n := by
      funext M
      change (if M = evenEmpty n then (1 : ℂ) else 0) = if M.val = ∅ then 1 else 0
      by_cases h : M = evenEmpty n
      · subst h; simp [evenEmpty]
      · have hne : M.val ≠ ∅ := fun h0 => h (Subtype.ext h0)
        simp [h, hne]
    rw [heq]
    exact mem_tangentSpace_of_line p0 (oneHalfSpin n) fun t => by
      have h1 : p0 + t • oneHalfSpin n = (1 + t) • oneHalfSpin n + eBasis U := by
        funext M; simp [p0]; ring
      rw [h1]
      exact sum_pure_mem_secantCone (smul_mem_pureCone (1 + t) (oneHalfSpin_mem_pureCone n))
        (eBasis_mem_pureCone U)
  -- Case B: every degree-2 basis vector `eBasis I` (`|I| = 2`) lies in `T`
  have hCaseB : ∀ I : EvenIndex n, I.val.card = 2 → eBasis I ∈ tangentSpace (secantCone n) p0 := by
    intro I hI2
    obtain ⟨x, y, hxy, hIeq⟩ := Finset.card_eq_two.mp hI2
    have hpair : ∀ (a b : Fin n) (hab : a < b), I.val = {a, b} →
        eBasis I ∈ tangentSpace (secantCone n) p0 := by
      intro a b hab hIab
      have hI_epair : eBasis I = (ePair (R := ℂ) a b hab).coeff := by
        funext M
        change (if M = I then (1 : ℂ) else 0) = if M.val = {a, b} then 1 else 0
        by_cases h : M = I
        · rw [h, hIab]; simp
        · have hne : M.val ≠ {a, b} := fun h0 => h (Subtype.ext (h0.trans hIab.symm))
          simp [h, hne]
      rw [hI_epair]
      exact mem_tangentSpace_of_line p0 (ePair (R := ℂ) a b hab).coeff fun t => by
        have h1 : p0 + t • (ePair (R := ℂ) a b hab).coeff =
            (symWedge a b (ne_of_lt hab) t).halfEquiv (oneHalfSpin n) + eBasis U := by
          rw [symWedge_halfEquiv_eq_mul hab t (oneHalfSpin n)]
          funext M
          change oneHalfSpin n M + eBasis U M + t * (ePair (R := ℂ) a b hab).coeff M =
            ((1 + t • ePair (R := ℂ) a b hab) * (1 : EvenExt n ℂ)).coeff M + eBasis U M
          rw [mul_one]
          change oneHalfSpin n M + eBasis U M + t * (ePair (R := ℂ) a b hab).coeff M =
            (oneHalfSpin n M + t * (ePair (R := ℂ) a b hab).coeff M) + eBasis U M
          ring
        rw [h1]
        exact sum_pure_mem_secantCone
          (((symWedge a b (ne_of_lt hab) t).mem_pureCone_iff _).mpr (oneHalfSpin_mem_pureCone n))
          (eBasis_mem_pureCone U)
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hpair x y hlt hIeq
    · exact hpair y x hgt (by rw [hIeq, Finset.pair_comm])
  -- Case C: `eBasis U ∈ T`
  have hCaseC : eBasis U ∈ tangentSpace (secantCone n) p0 :=
    mem_tangentSpace_of_line p0 (eBasis U) fun t => by
      have h1 : p0 + t • eBasis U = oneHalfSpin n + (1 + t) • eBasis U := by
        funext M; simp [p0]; ring
      rw [h1]
      exact sum_pure_mem_secantCone (oneHalfSpin_mem_pureCone n)
        (smul_mem_pureCone (1 + t) (eBasis_mem_pureCone U))
  -- Case D: `|I| = 4` and `|I \ U| = 1`
  have hCaseD : ∀ I : EvenIndex n, I.val.card = 4 → (I.val \ U.val).card = 1 →
      eBasis I ∈ tangentSpace (secantCone n) p0 := by
    intro I hI4 hIU1
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hIU1
    have haI : a ∈ I.val := (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)).1
    have haU : a ∉ U.val := (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)).2
    have hUI1 : (U.val \ I.val).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_inter I.val U.val
      have h2 := Finset.card_sdiff_add_card_inter U.val I.val
      have hcomm : (U.val ∩ I.val).card = (I.val ∩ U.val).card := by rw [Finset.inter_comm]
      omega
    obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hUI1
    have hrU : r ∈ U.val := (Finset.mem_sdiff.mp (hr_eq ▸ Finset.mem_singleton_self r)).1
    have hrI : r ∉ I.val := (Finset.mem_sdiff.mp (hr_eq ▸ Finset.mem_singleton_self r)).2
    have hra : r ≠ a := fun h => haU (h ▸ hrU)
    have hIeq : insert r (I.val.erase a) = U.val := by
      ext y; simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hya, hyI⟩)
        · exact hrU
        · by_contra hyU
          have : y ∈ I.val \ U.val := Finset.mem_sdiff.mpr ⟨hyI, hyU⟩
          rw [ha_eq, Finset.mem_singleton] at this; exact hya this
      · intro hyU
        by_cases hyr : y = r
        · exact Or.inl hyr
        · right
          refine ⟨fun h => haU (h ▸ hyU), ?_⟩
          by_contra hyI
          have : y ∈ U.val \ I.val := Finset.mem_sdiff.mpr ⟨hyU, hyI⟩
          rw [hr_eq, Finset.mem_singleton] at this; exact hyr this
    let sgn : ℂ := bitSign ℂ a (I.val.erase a) * bitSign ℂ r (I.val.erase a)
    have hsgn_ne : sgn ≠ 0 :=
      mul_ne_zero (by unfold bitSign; exact pow_ne_zero _ (by norm_num))
        (by unfold bitSign; exact pow_ne_zero _ (by norm_num))
    have hmem_sgn : sgn • eBasis I ∈ tangentSpace (secantCone n) p0 :=
      mem_tangentSpace_of_line p0 (sgn • eBasis I) fun t => by
        have h1 : p0 + t • (sgn • eBasis I) =
            oneHalfSpin n + (symTransv r a hra t).halfEquiv (eBasis U) := by
          funext M
          rw [Pi.add_apply, Pi.add_apply, symTransv_halfEquiv_apply]
          simp only [p0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eBasis]
          suffices h2 : t * (sgn * if M = I then 1 else 0) =
              if h : a ∈ M.val ∧ r ∉ M.val then
                t * bitSign ℂ a (M.val.erase a) * bitSign ℂ r (M.val.erase a) *
                  (if (⟨insert r (M.val.erase a), _⟩ : EvenIndex n) = U then 1 else 0)
              else 0 by
            linear_combination h2
          by_cases hMI : M = I
          · rw [hMI, if_pos rfl, mul_one, dif_pos ⟨haI, hrI⟩]
            have hUsub : ∀ h, (⟨insert r (I.val.erase a), h⟩ : EvenIndex n) = U := fun _ => Subtype.ext hIeq
            rw [hUsub, if_pos rfl]; dsimp only [sgn]; ring
          · rw [if_neg hMI, mul_zero, mul_zero]
            symm
            by_cases hcond : a ∈ M.val ∧ r ∉ M.val
            · rw [dif_pos hcond]
              have hneU : ∀ h, (⟨insert r (M.val.erase a), h⟩ : EvenIndex n) ≠ U := by
                intro h heq
                apply hMI; apply Subtype.ext
                have hset : insert r (M.val.erase a) = U.val := congrArg Subtype.val heq
                rw [← hIeq] at hset
                have h1' := congrArg (fun S => S.erase r) hset
                have hr_M : r ∉ M.val.erase a := fun hh => hcond.2 (Finset.mem_of_mem_erase hh)
                have hr_I : r ∉ I.val.erase a := fun hh => hrI (Finset.mem_of_mem_erase hh)
                rw [Finset.erase_insert hr_M, Finset.erase_insert hr_I] at h1'
                rw [← Finset.insert_erase hcond.1, ← Finset.insert_erase haI, h1']
              rw [if_neg (hneU _), mul_zero]
            · rw [dif_neg hcond]
        rw [h1]
        exact sum_pure_mem_secantCone (oneHalfSpin_mem_pureCone n)
          (((symTransv r a hra t).mem_pureCone_iff _).mpr (eBasis_mem_pureCone U))
    have := Submodule.smul_mem _ sgn⁻¹ hmem_sgn
    rwa [smul_smul, inv_mul_cancel₀ hsgn_ne, one_smul] at this
  -- Case E: `|I| = 6` and `U ⊆ I` (equivalently `|I \ U| = 2`)
  have hCaseE : ∀ I : EvenIndex n, I.val.card = 6 → (I.val \ U.val).card = 2 →
      eBasis I ∈ tangentSpace (secantCone n) p0 := by
    intro I hI6 hIU2
    have hUI : U.val ⊆ I.val := by
      have h1 := Finset.card_sdiff_add_card_inter I.val U.val
      have hle : (I.val ∩ U.val).card = U.val.card := by omega
      have heq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := I.val) (s₂ := U.val)) (by omega)
      rw [← heq]; exact Finset.inter_subset_left
    obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp hIU2
    have hpair : ∀ (a b : Fin n) (hab : a < b), I.val \ U.val = {a, b} →
        eBasis I ∈ tangentSpace (secantCone n) p0 := by
      intro a b hab hdiff_eq
      have hdisj : Disjoint ({a, b} : Finset (Fin n)) U.val := by
        rw [← hdiff_eq]; exact Finset.disjoint_sdiff.symm
      have hIeq : ({a, b} : Finset (Fin n)) ∪ U.val = I.val := by
        rw [← hdiff_eq, Finset.sdiff_union_of_subset hUI]
      let sgn : ℂ := wSign ℂ ({a, b} : Finset (Fin n)) U.val
      have hsgn_ne : sgn ≠ 0 := by unfold sgn wSign; exact pow_ne_zero _ (by norm_num)
      have hmem_sgn : sgn • eBasis I ∈ tangentSpace (secantCone n) p0 :=
        mem_tangentSpace_of_line p0 (sgn • eBasis I) fun t => by
          have h1 : p0 + t • (sgn • eBasis I) =
              oneHalfSpin n + (symWedge a b (ne_of_lt hab) t).halfEquiv (eBasis U) := by
            rw [symWedge_halfEquiv_eq_mul hab t (eBasis U), add_mul, one_mul, smul_mul_assoc]
            have hmul := ePair_mul_eBasis_disjoint hab U hdisj
            have hV : ∀ h, (⟨({a, b} : Finset (Fin n)) ∪ U.val, h⟩ : EvenIndex n) = I := fun _ => Subtype.ext hIeq
            funext M
            change oneHalfSpin n M + eBasis U M + t * (sgn * eBasis I M) =
              oneHalfSpin n M + (eBasis U M + t * (ePair (R := ℂ) a b hab * ⟨eBasis U⟩).coeff M)
            rw [hmul]
            simp only [Pi.smul_apply, smul_eq_mul, hV]; dsimp only [sgn]; ring
          rw [h1]
          exact sum_pure_mem_secantCone (oneHalfSpin_mem_pureCone n)
            (((symWedge a b (ne_of_lt hab) t).mem_pureCone_iff _).mpr (eBasis_mem_pureCone U))
      have := Submodule.smul_mem _ sgn⁻¹ hmem_sgn
      rwa [smul_smul, inv_mul_cancel₀ hsgn_ne, one_smul] at this
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hpair x y hlt hxy_eq
    · exact hpair y x hgt (by rw [hxy_eq, Finset.pair_comm])
  -- Case F: `|I| = 4` and `|I \ U| = 2` (Reviewer A's decomposition `1 + e_U = (1 + P) + (e_U - P)`)
  have hCaseF : ∀ I : EvenIndex n, I.val.card = 4 → (I.val \ U.val).card = 2 →
      eBasis I ∈ tangentSpace (secantCone n) p0 := by
    intro I hI4 hIU2
    have hIint2 : (I.val ∩ U.val).card = 2 := by
      have := Finset.card_sdiff_add_card_inter I.val U.val; omega
    have hUdiff2 : (U.val \ I.val).card = 2 := by
      have := Finset.card_sdiff_add_card_inter U.val I.val
      have hcomm : (U.val ∩ I.val).card = (I.val ∩ U.val).card := by rw [Finset.inter_comm]
      omega
    obtain ⟨i', j', hij', hA_eq⟩ := Finset.card_eq_two.mp hIint2
    obtain ⟨k', l', hkl', hB_eq⟩ := Finset.card_eq_two.mp hUdiff2
    obtain ⟨a', b', hab', hC_eq⟩ := Finset.card_eq_two.mp hIU2
    -- Order each pair `(i < j)`, `(k < l)`, `(a < b)`
    have hordered : ∀ (i j k l a b : Fin n) (hij : i < j) (hkl : k < l) (hab : a < b),
        I.val ∩ U.val = {i, j} → U.val \ I.val = {k, l} → I.val \ U.val = {a, b} →
        eBasis I ∈ tangentSpace (secantCone n) p0 := by
      intro i j k l a b hij hkl hab hA hB hC
      have hAB : Disjoint ({i, j} : Finset (Fin n)) ({k, l} : Finset (Fin n)) := by
        rw [← hA, ← hB]
        exact Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
      have hCA : Disjoint ({a, b} : Finset (Fin n)) ({i, j} : Finset (Fin n)) := by
        rw [← hC, ← hA]
        exact Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      have hU_eq : ({i, j} : Finset (Fin n)) ∪ {k, l} = U.val := by
        rw [← hA, ← hB]
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hI_eq : ({a, b} : Finset (Fin n)) ∪ {i, j} = I.val := by
        rw [← hC, ← hA]
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      let P : EvenExt n ℂ := ePair (R := ℂ) i j hij
      let Q : EvenExt n ℂ := ePair (R := ℂ) k l hkl
      let R : EvenExt n ℂ := ePair (R := ℂ) a b hab
      let c : ℂ := wSign ℂ ({i, j} : Finset (Fin n)) ({k, l} : Finset (Fin n))
      have hc_sq : c * c = 1 := by unfold c wSign; rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
      have hPQ : c • (P * Q) = ⟨eBasis U⟩ := by
        apply EvenExt.ext; intro M
        change c * (P * Q).coeff M = eBasis U M
        rw [ePair_mul_ePair_disjoint hij hkl hAB]
        have hU' : ∀ h, (⟨({i, j} : Finset (Fin n)) ∪ {k, l}, h⟩ : EvenIndex n) = U := fun _ => Subtype.ext hU_eq
        simp only [Pi.smul_apply, smul_eq_mul, hU']
        calc c * (c * eBasis U M) = (c * c) * eBasis U M := by ring
          _ = eBasis U M := by rw [hc_sq, one_mul]
      let a1 : HalfSpin n := (1 + P).coeff
      let b1 : HalfSpin n := (⟨eBasis U⟩ - P).coeff
      have ha1_pure : a1 ∈ pureCone n := by
        have h1 : (symWedge i j (ne_of_lt hij) 1).halfEquiv (oneHalfSpin n) = a1 := by
          rw [symWedge_halfEquiv_eq_mul hij 1 (oneHalfSpin n), one_smul]
          change ((1 + P) * (1 : EvenExt n ℂ)).coeff = (1 + P).coeff
          rw [mul_one]
        rw [← h1]
        exact ((symWedge i j (ne_of_lt hij) 1).mem_pureCone_iff _).mpr (oneHalfSpin_mem_pureCone n)
      have hb1_pure : b1 ∈ pureCone n := by
        let Pidx : EvenIndex n := ⟨{i, j}, by rw [Finset.card_pair (ne_of_lt hij)]; exact ⟨1, rfl⟩⟩
        have hP_basis : P.coeff = eBasis Pidx := by
          funext M
          change (if M.val = {i, j} then (1 : ℂ) else 0) = if M = Pidx then 1 else 0
          by_cases h : M = Pidx
          · rw [h]; simp [Pidx]
          · have hne : M.val ≠ {i, j} := fun h0 => h (Subtype.ext h0)
            simp [h, hne]
        have hnegP_pure : (-P).coeff ∈ pureCone n := by
          have heq : (-P).coeff = (-1 : ℂ) • eBasis Pidx := by
            funext M; change -P.coeff M = (-1 : ℂ) * eBasis Pidx M; rw [hP_basis]; ring
          rw [heq]; exact smul_mem_pureCone (-1) (eBasis_mem_pureCone Pidx)
        have h1 : (symWedge k l (ne_of_lt hkl) (-c)).halfEquiv (-P).coeff = b1 := by
          rw [symWedge_halfEquiv_eq_mul hkl (-c) (-P).coeff]
          change ((1 + (-c) • Q) * (-P)).coeff = (⟨eBasis U⟩ - P).coeff
          congr 1
          calc (1 + (-c) • Q) * (-P)
              = -P + c • (P * Q) := by
                rw [add_mul, one_mul, mul_neg, neg_smul, neg_mul, neg_neg, smul_mul_assoc, mul_comm Q P]
            _ = ⟨eBasis U⟩ - P := by rw [hPQ]; abel
        rw [← h1]
        exact ((symWedge k l (ne_of_lt hkl) (-c)).mem_pureCone_iff _).mpr hnegP_pure
      let sgn : ℂ := wSign ℂ ({a, b} : Finset (Fin n)) ({i, j} : Finset (Fin n))
      have hsgn_ne : sgn ≠ 0 := by unfold sgn wSign; exact pow_ne_zero _ (by norm_num)
      let Ridx : EvenIndex n := ⟨{a, b}, by rw [Finset.card_pair (ne_of_lt hab)]; exact ⟨1, rfl⟩⟩
      have hR_basis : R.coeff = eBasis Ridx := by
        funext M
        change (if M.val = {a, b} then (1 : ℂ) else 0) = if M = Ridx then 1 else 0
        by_cases h : M = Ridx
        · rw [h]; simp [Ridx]
        · have hne : M.val ≠ {a, b} := fun h0 => h (Subtype.ext h0)
          simp [h, hne]
      have hmem_sum : eBasis Ridx + sgn • eBasis I ∈ tangentSpace (secantCone n) p0 :=
        mem_tangentSpace_of_line p0 (eBasis Ridx + sgn • eBasis I) fun t => by
          have h1 : p0 + t • (eBasis Ridx + sgn • eBasis I) =
              (symWedge a b (ne_of_lt hab) t).halfEquiv a1 + b1 := by
            rw [symWedge_halfEquiv_eq_mul hab t a1]
            have hRP := ePair_mul_ePair_disjoint hab hij hCA
            have hI' : ∀ h, (⟨({a, b} : Finset (Fin n)) ∪ {i, j}, h⟩ : EvenIndex n) = I := fun _ => Subtype.ext hI_eq
            funext M
            change oneHalfSpin n M + eBasis U M + t * (eBasis Ridx M + sgn * eBasis I M) =
              ((1 + t • R) * (1 + P)).coeff M + (⟨eBasis U⟩ - P).coeff M
            have hexp : (1 + t • R) * (1 + P) = 1 + P + t • R + t • (R * P) := by
              rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_assoc]; abel
            rw [hexp]
            change oneHalfSpin n M + eBasis U M + t * (eBasis Ridx M + sgn * eBasis I M) =
              (oneHalfSpin n M + P.coeff M + t * R.coeff M + t * (R * P).coeff M) + (eBasis U M - P.coeff M)
            rw [hR_basis, hRP]
            simp only [Pi.smul_apply, smul_eq_mul, hI']; dsimp only [sgn]; ring
          rw [h1]
          exact sum_pure_mem_secantCone
            (((symWedge a b (ne_of_lt hab) t).mem_pureCone_iff _).mpr ha1_pure) hb1_pure
      have hR_mem : eBasis Ridx ∈ tangentSpace (secantCone n) p0 :=
        hCaseB Ridx (by simp [Ridx, Finset.card_pair (ne_of_lt hab)])
      have hsgn_mem : sgn • eBasis I ∈ tangentSpace (secantCone n) p0 := by
        have := Submodule.sub_mem _ hmem_sum hR_mem
        simpa using this
      have := Submodule.smul_mem _ sgn⁻¹ hsgn_mem
      rwa [smul_smul, inv_mul_cancel₀ hsgn_ne, one_smul] at this
    rcases lt_or_gt_of_ne hij' with hij | hji <;>
    rcases lt_or_gt_of_ne hkl' with hkl | hlk <;>
    rcases lt_or_gt_of_ne hab' with hab | hba
    · exact hordered i' j' k' l' a' b' hij hkl hab hA_eq hB_eq hC_eq
    · exact hordered i' j' k' l' b' a' hij hkl hba hA_eq hB_eq (by rw [hC_eq, Finset.pair_comm])
    · exact hordered i' j' l' k' a' b' hij hlk hab hA_eq (by rw [hB_eq, Finset.pair_comm]) hC_eq
    · exact hordered i' j' l' k' b' a' hij hlk hba hA_eq (by rw [hB_eq, Finset.pair_comm]) (by rw [hC_eq, Finset.pair_comm])
    · exact hordered j' i' k' l' a' b' hji hkl hab (by rw [hA_eq, Finset.pair_comm]) hB_eq hC_eq
    · exact hordered j' i' k' l' b' a' hji hkl hba (by rw [hA_eq, Finset.pair_comm]) hB_eq (by rw [hC_eq, Finset.pair_comm])
    · exact hordered j' i' l' k' a' b' hji hlk hab (by rw [hA_eq, Finset.pair_comm]) (by rw [hB_eq, Finset.pair_comm]) hC_eq
    · exact hordered j' i' l' k' b' a' hji hlk hba (by rw [hA_eq, Finset.pair_comm]) (by rw [hB_eq, Finset.pair_comm]) (by rw [hC_eq, Finset.pair_comm])
  -- Collect all `I : EvenIndex n` with `(I.val \ U.val).card ≤ 2`
  let GoodIndex := {I : EvenIndex n // (I.val \ U.val).card ≤ 2}
  have hGood_mem : ∀ I : GoodIndex, eBasis I.1 ∈ tangentSpace (secantCone n) p0 := by
    intro ⟨I, hI⟩
    dsimp only
    have hsplit := Finset.card_sdiff_add_card_inter I.val U.val
    have hleU : (I.val ∩ U.val).card ≤ 4 := hU4 ▸ Finset.card_le_card Finset.inter_subset_right
    have hIle6 : I.val.card ≤ 6 := by omega
    rcases I.property with ⟨k, hk⟩
    have hk4 : k < 4 := by omega
    interval_cases k
    · have hIe : I = evenEmpty n := Subtype.ext (Finset.card_eq_zero.mp (by omega))
      rw [hIe]; exact hCaseA
    · exact hCaseB I (by omega)
    · have hw : (I.val \ U.val).card = 0 ∨ (I.val \ U.val).card = 1 ∨ (I.val \ U.val).card = 2 := by omega
      rcases hw with h0 | h1 | h2
      · have hIU : I = U := by
          apply Subtype.ext
          have hsub : I.val ⊆ U.val := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
          exact Finset.eq_of_subset_of_card_le hsub (by omega)
        rw [hIU]; exact hCaseC
      · exact hCaseD I (by omega) h1
      · exact hCaseF I (by omega) h2
    · exact hCaseE I (by omega) (by omega)
  -- Inject `GoodIndex → ℂ` into `tangentSpace (secantCone n) p0`
  let inj : (GoodIndex → ℂ) →ₗ[ℂ] tangentSpace (secantCone n) p0 :=
    { toFun := fun f => ⟨∑ I : GoodIndex, f I • eBasis I.1,
        Submodule.sum_mem _ fun I _ => Submodule.smul_mem _ _ (hGood_mem I)⟩
      map_add' := fun f g => Subtype.ext <| by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rfl
      map_smul' := fun c f => Subtype.ext <| by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum]; rfl }
  have hinj : Function.Injective inj := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hval : (∑ I : GoodIndex, f I • eBasis I.1) = 0 := congrArg Subtype.val hf
    funext I
    have hI0 := congrFun hval I.1
    rw [Finset.sum_apply, Finset.sum_eq_single I] at hI0
    · simpa [eBasis] using hI0
    · intro J _ hne
      have hne1 : J.1 ≠ I.1 := fun h => hne (Subtype.ext h)
      simp [eBasis, hne1.symm]
    · intro h; exact absurd (Finset.mem_univ I) h
  have hle_fin : Fintype.card GoodIndex ≤ Module.finrank ℂ (tangentSpace (secantCone n) p0) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi_fintype] at h1
    simpa [Module.finrank_self] using h1
  -- Count `GoodIndex` via bijection with `{B ⊆ Uᶜ | |B| ≤ 2} × {A' ⊆ U.erase u0}`!
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < U.val.card)
  let Outer := {B : Finset (Fin n) // B ⊆ U.valᶜ ∧ B.card ≤ 2}
  let Inner := {A' : Finset (Fin n) // A' ⊆ U.val.erase u0}
  let e : GoodIndex ≃ Outer × Inner :=
    { toFun := fun I =>
        (⟨I.1.val \ U.val, ⟨fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, I.2⟩⟩,
         ⟨(I.1.val ∩ U.val).erase u0, fun x hx =>
           Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
             (Finset.mem_inter.mp (Finset.mem_of_mem_erase hx)).2⟩⟩)
      invFun := fun p =>
        let B := p.1.1
        let A' := p.2.1
        have hBA : Disjoint B A' := Finset.disjoint_left.mpr fun x hxB hxA =>
          (Finset.mem_compl.mp (p.1.2.1 hxB)) (Finset.mem_of_mem_erase (p.2.2 hxA))
        have hu0_not : u0 ∉ B ∪ A' := by
          simp only [Finset.mem_union, not_or]
          exact ⟨fun h => (Finset.mem_compl.mp (p.1.2.1 h)) hu0,
            fun h => (Finset.notMem_erase u0 U.val) (p.2.2 h)⟩
        if h : Even (B ∪ A').card then
          ⟨⟨B ∪ A', h⟩, by
            have hsdiff : (B ∪ A') \ U.val = B := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨hxB | hxA, hxU⟩
                · exact hxB
                · exact absurd (Finset.mem_of_mem_erase (p.2.2 hxA)) hxU
              · intro hxB; exact ⟨Or.inl hxB, Finset.mem_compl.mp (p.1.2.1 hxB)⟩
            rw [hsdiff]; exact p.1.2.2⟩
        else
          ⟨⟨insert u0 (B ∪ A'), by
            rw [Finset.card_insert_of_notMem hu0_not]
            rcases Nat.not_even_iff_odd.mp h with ⟨k, hk⟩
            exact ⟨k + 1, by omega⟩⟩, by
            have hsdiff : (insert u0 (B ∪ A')) \ U.val = B := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
              constructor
              · rintro ⟨rfl | hxB | hxA, hxU⟩
                · exact absurd hu0 hxU
                · exact hxB
                · exact absurd (Finset.mem_of_mem_erase (p.2.2 hxA)) hxU
              · intro hxB; exact ⟨Or.inr (Or.inl hxB), Finset.mem_compl.mp (p.1.2.1 hxB)⟩
            rw [hsdiff]; exact p.1.2.2⟩
      left_inv := fun I => by
        apply Subtype.ext; apply Subtype.ext; dsimp only
        let B := I.1.val \ U.val
        let A' := (I.1.val ∩ U.val).erase u0
        have hBA : B ∪ A' = I.1.val.erase u0 := by
          ext x; simp only [B, A', Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_inter]
          constructor
          · rintro (⟨hxI, hxU⟩ | ⟨hxu, hxI, _⟩)
            · exact ⟨fun h => hxU (h ▸ hu0), hxI⟩
            · exact ⟨hxu, hxI⟩
          · rintro ⟨hxu, hxI⟩
            by_cases hxU : x ∈ U.val
            · exact Or.inr ⟨hxu, hxI, hxU⟩
            · exact Or.inl ⟨hxI, hxU⟩
        by_cases huI : u0 ∈ I.1.val
        · have hodd : ¬ Even (B ∪ A').card := by
            rw [hBA, Finset.card_erase_of_mem huI]
            have hpos : 0 < I.1.val.card := Finset.card_pos.mpr ⟨u0, huI⟩
            rcases I.1.property with ⟨k, hk⟩
            intro ⟨j, hj⟩; omega
          rw [dif_neg hodd]; dsimp only; rw [hBA, Finset.insert_erase huI]
        · have hev : Even (B ∪ A').card := by
            rw [hBA, Finset.erase_eq_of_notMem huI]; exact I.1.property
          rw [dif_pos hev]; dsimp only; rw [hBA, Finset.erase_eq_of_notMem huI]
      right_inv := fun ⟨⟨B, hBsub, hB2⟩, ⟨A', hA'sub⟩⟩ => by
        dsimp only
        have hu0_notB : u0 ∉ B := fun h => (Finset.mem_compl.mp (hBsub h)) hu0
        have hu0_notA : u0 ∉ A' := fun h => (Finset.notMem_erase u0 U.val) (hA'sub h)
        split_ifs with h
        · apply Prod.ext <;> apply Subtype.ext <;> dsimp only
          · ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hxB | hxA, hxU⟩
              · exact hxB
              · exact absurd (Finset.mem_of_mem_erase (hA'sub hxA)) hxU
            · intro hxB; exact ⟨Or.inl hxB, Finset.mem_compl.mp (hBsub hxB)⟩
          · ext x; simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨_, hxB | hxA, hxU⟩
              · exact absurd hxU (Finset.mem_compl.mp (hBsub hxB))
              · exact hxA
            · intro hxA
              exact ⟨(Finset.mem_erase.mp (hA'sub hxA)).1, Or.inr hxA,
                Finset.mem_of_mem_erase (hA'sub hxA)⟩
        · apply Prod.ext <;> apply Subtype.ext <;> dsimp only
          · ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro ⟨rfl | hxB | hxA, hxU⟩
              · exact absurd hu0 hxU
              · exact hxB
              · exact absurd (Finset.mem_of_mem_erase (hA'sub hxA)) hxU
            · intro hxB; exact ⟨Or.inr (Or.inl hxB), Finset.mem_compl.mp (hBsub hxB)⟩
          · ext x; simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro ⟨hxu, rfl | hxB | hxA, hxU⟩
              · exact absurd rfl hxu
              · exact absurd hxU (Finset.mem_compl.mp (hBsub hxB))
              · exact hxA
            · intro hxA
              exact ⟨(Finset.mem_erase.mp (hA'sub hxA)).1, Or.inr (Or.inr hxA),
                Finset.mem_of_mem_erase (hA'sub hxA)⟩ }
  have hInner : Fintype.card Inner = 8 := by
    let eI : Inner ≃ {S : Finset (Fin n) // S ∈ (U.val.erase u0).powerset} :=
      { toFun := fun A => ⟨A.1, Finset.mem_powerset.mpr A.2⟩
        invFun := fun S => ⟨S.1, Finset.mem_powerset.mp S.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eI, Fintype.card_coe, Finset.card_powerset, Finset.card_erase_of_mem hu0, hU4]
    norm_num
  have hOuter : Fintype.card Outer = 1 + (n - 4) + Nat.choose (n - 4) 2 := by
    let S0 := Finset.powersetCard 0 U.valᶜ
    let S1 := Finset.powersetCard 1 U.valᶜ
    let S2 := Finset.powersetCard 2 U.valᶜ
    let eO : Outer ≃ {B : Finset (Fin n) // B ∈ S0 ∪ S1 ∪ S2} :=
      { toFun := fun B => ⟨B.1, by
          simp only [Finset.mem_union, S0, S1, S2, Finset.mem_powersetCard]
          have hcard := B.2.2
          have hsub := B.2.1
          have hcases : B.1.card = 0 ∨ B.1.card = 1 ∨ B.1.card = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · exact Or.inl (Or.inl ⟨hsub, h0⟩)
          · exact Or.inl (Or.inr ⟨hsub, h1⟩)
          · exact Or.inr ⟨hsub, h2⟩⟩
        invFun := fun B => ⟨B.1, by
          have hB := B.2
          simp only [Finset.mem_union, S0, S1, S2, Finset.mem_powersetCard] at hB
          rcases hB with (⟨hsub, h0⟩ | ⟨hsub, h1⟩) | ⟨hsub, h2⟩ <;> exact ⟨hsub, by omega⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hd01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun B h0 h1 => by
      have := (Finset.mem_powersetCard.mp h0).2
      have := (Finset.mem_powersetCard.mp h1).2
      omega
    have hd012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun B h01 h2 => by
      have hc2 := (Finset.mem_powersetCard.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have := (Finset.mem_powersetCard.mp h0).2; omega
      · have := (Finset.mem_powersetCard.mp h1).2; omega
    have hUc : U.valᶜ.card = n - 4 := by rw [Finset.card_compl, Fintype.card_fin, hU4]
    rw [Fintype.card_congr eO, Fintype.card_coe, Finset.card_union_of_disjoint hd012,
      Finset.card_union_of_disjoint hd01, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_powersetCard, hUc, Nat.choose_zero_right, Nat.choose_one_right]
  have hGood_card : Fintype.card GoodIndex = (1 + (n - 4) + Nat.choose (n - 4) 2) * 8 := by
    rw [Fintype.card_congr e, Fintype.card_prod, hOuter, hInner]
  have hch2 := two_mul_choose_two (n - 4)
  have hgt : n * (n - 1) + 2 < Fintype.card GoodIndex := by
    rw [hGood_card]
    have hmul : (1 + (n - 4) + Nat.choose (n - 4) 2) * 8 =
        8 + 8 * (n - 4) + 4 * (2 * Nat.choose (n - 4) 2) := by ring
    rw [hmul, hch2, show n - 4 - 1 = n - 5 by omega]
    zify [show 1 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega]
    have hdiff : (8 + 8 * ((n : ℤ) - 4) + 4 * (((n : ℤ) - 4) * ((n : ℤ) - 5))) -
        ((n : ℤ) * ((n : ℤ) - 1) + 2) = 3 * ((n : ℤ) - 3) * ((n : ℤ) - 6) := by ring
    have hpos : (0 : ℤ) < 3 * ((n : ℤ) - 3) * ((n : ℤ) - 6) := by
      have hnZ : (7 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      nlinarith
    linarith
  exact lt_of_lt_of_le hgt hle_fin

/-- Main theorem (Galgano Conjecture 8.4). -/
theorem main_proof :
    ∀ (n : ℕ), 7 ≤ n → ∀ s ∈ secantCone n, s ≠ 0 →
      (n * (n - 1) + 2 < Module.finrank ℂ (tangentSpace (secantCone n) s) ↔
        s ∈ distanceTwoCone n) := by
  intro n hn s hs hs_ne
  constructor
  · intro hgt
    have hsE : s ∈ detectorE n := mem_detectorE_of_finrank_gt hs hgt
    rw [detectorE_eq_distanceTwoCone (by omega)] at hsE
    exact hsE
  · intro hdist
    have hsE : s ∈ detectorE n := distanceTwoCone_subset_detectorE hdist
    obtain ⟨G, hG⟩ := detectorE_orbit_classification hsE hs_ne
    rw [← G.finrank_tangentSpace s]
    rcases hG with h1 | ⟨U, hU4, h2⟩
    · rw [h1]; exact finrank_tangentSpace_oneHalfSpin_gt hn
    · rw [h2]; exact finrank_tangentSpace_oneAddEBasis_gt hn U hU4

end OMA.S_arxiv_2302_05295_Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_05295.main :=
  OMA.S_arxiv_2302_05295_Proof.main_proof
