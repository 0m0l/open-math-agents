import OMAReductions.R_arxiv_2608_17771_R1_H3_R1

/-! # Proof of arxiv-2608.17771.R1.H3.R1.H1

We prove the attainment theorem for the affine largest-intersection formula over any finite field
K with q >= d + 1. Using a fixed enumeration e : Fin q ≃ K, we take the m - k univariate
vanishing polynomials on the first m - k coordinates together with the r - (m - k) lexicographically
largest falling-factorial polynomials indexed by exponentBox m d k.
-/

namespace OMA.Proof_arxiv_2608_17771_R1_H3_R1_H1

open OMA.S_arxiv_2608_17771
open scoped Classical

private lemma sum_range_add_choose (m d : ℕ) :
    (∑ s ∈ Finset.range (d + 1), Nat.choose (m + s) s) = Nat.choose (m + 1 + d) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + 1 + (d + 1) = (m + 1 + d) + 1 := by omega
    have h2 : m + (d + 1) = m + 1 + d := by omega
    rw [h1, h2, Nat.choose_succ_succ]

private def allExps (m d : ℕ) : Finset (Exponents m d) :=
  Finset.univ.filter fun a => (∑ j : Fin m, (a j).val) ≤ d

private lemma card_allExps (m d : ℕ) :
    (allExps m d).card = Nat.choose (m + d) d := by
  induction m generalizing d with
  | zero =>
    have hEq : allExps 0 d = Finset.univ := by
      ext a; simp [allExps]
    rw [hEq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    simp
  | succ m ih =>
    let fiber : Fin (d + 1) → Finset (Exponents (m + 1) d) := fun t =>
      (allExps (m + 1) d).filter (fun a => a 0 = t)
    have hpart : allExps (m + 1) d = Finset.univ.biUnion fiber := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
      exact ⟨fun ha => ⟨a 0, ha, rfl⟩, fun ⟨_, ha, _⟩ => ha⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (d + 1))) fiber := by
      intro t1 _ t2 _ hne
      refine Finset.disjoint_left.mpr fun a h1 h2 => hne ?_
      rw [← (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    rw [hpart, Finset.card_biUnion hdisj]
    have hfib : ∀ t : Fin (d + 1), (fiber t).card = Nat.choose (m + (d - t.val)) (d - t.val) := by
      intro t
      rw [← ih (d - t.val)]
      refine Finset.card_bij
        (fun (a : Exponents (m + 1) d) (ha : a ∈ fiber t) =>
          (fun i : Fin m =>
            ⟨(a i.succ).val, by
              have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
              have ha0 := (Finset.mem_filter.mp ha).2
              rw [Fin.sum_univ_succ, ha0] at hsum
              have hle : (a i.succ).val ≤ ∑ j : Fin m, (a j.succ).val :=
                Finset.single_le_sum (f := fun j : Fin m => (a j.succ).val)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega⟩ : Exponents m (d - t.val)))
        ?_ ?_ ?_
      · intro a ha
        simp only [allExps, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        have ha0 := (Finset.mem_filter.mp ha).2
        rw [Fin.sum_univ_succ, ha0] at hsum
        omega
      · intro a1 ha1 a2 ha2 heq
        funext i
        refine Fin.cases ?_ ?_ i
        · rw [(Finset.mem_filter.mp ha1).2, (Finset.mem_filter.mp ha2).2]
        · intro j
          have hj := congrArg (fun g : Exponents m (d - t.val) => (g j).val) heq
          exact Fin.ext hj
      · intro b hb
        have hbsum := (Finset.mem_filter.mp hb).2
        let a : Exponents (m + 1) d := Fin.cons t (fun i =>
          ⟨(b i).val, by have := (b i).isLt; omega⟩)
        refine ⟨a, ?_, ?_⟩
        · simp only [fiber, allExps, Finset.mem_filter, Finset.mem_univ, true_and, a,
            Fin.cons_zero, and_true]
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have := t.isLt
          omega
        · funext i
          exact Fin.ext rfl
    simp_rw [hfib]
    have hsum1 : (∑ t : Fin (d + 1), Nat.choose (m + (d - t.val)) (d - t.val)) =
        ∑ t ∈ Finset.range (d + 1), Nat.choose (m + (d - t)) (d - t) := by
      rw [← Fin.sum_univ_eq_sum_range (fun t => Nat.choose (m + (d - t)) (d - t))]
    rw [hsum1]
    have hrev : (∑ t ∈ Finset.range (d + 1), Nat.choose (m + (d - t)) (d - t)) =
        ∑ s ∈ Finset.range (d + 1), Nat.choose (m + s) s := by
      rw [← Finset.sum_range_reflect (fun s => Nat.choose (m + s) s) (d + 1)]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt := Finset.mem_range.mp ht
      have heq : d + 1 - 1 - t = d - t := by omega
      rw [heq]
    rw [hrev, sum_range_add_choose]

private def pureExp {m d k : ℕ} (j : Fin (m - k)) : Exponents m d :=
  fun i => if i.val = j.val then ⟨d, Nat.lt_succ_self d⟩ else ⟨0, Nat.zero_lt_succ d⟩

private lemma pureExp_inj {m d k : ℕ} (hd : 1 ≤ d) :
    Function.Injective (pureExp (m := m) (d := d) (k := k)) := by
  intro j1 j2 heq
  by_contra hne
  have hj1lt : j1.val < m := lt_of_lt_of_le j1.isLt (Nat.sub_le m k)
  have hval := congrArg (fun g : Exponents m d => (g ⟨j1.val, hj1lt⟩).val) heq
  simp only [pureExp, ↓reduceIte] at hval
  have hne' : j1.val ≠ j2.val := fun h => hne (Fin.ext h)
  rw [if_neg hne'] at hval
  dsimp only at hval
  omega

private lemma pureExp_mem_allExps {m d k : ℕ} (j : Fin (m - k)) :
    pureExp (m := m) (d := d) (k := k) j ∈ allExps m d := by
  simp only [allExps, Finset.mem_filter, Finset.mem_univ, true_and]
  have hjlt : j.val < m := lt_of_lt_of_le j.isLt (Nat.sub_le m k)
  let j' : Fin m := ⟨j.val, hjlt⟩
  have hsum : (∑ i : Fin m, (pureExp (m := m) (d := d) (k := k) j i).val) = d := by
    rw [Finset.sum_eq_single j']
    · simp [pureExp, j']
    · intro i _ hne
      have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      simp [pureExp, hne']
    · intro h; exact (h (Finset.mem_univ j')).elim
  omega

private lemma pureExp_not_mem_exponentBox {m d k : ℕ} (j : Fin (m - k)) :
    pureExp (m := m) (d := d) (k := k) j ∉ exponentBox m d k := by
  simp only [exponentBox, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall,
    not_lt]
  intro _
  have hjlt : j.val < m := lt_of_lt_of_le j.isLt (Nat.sub_le m k)
  refine ⟨⟨j.val, hjlt⟩, j.isLt, ?_⟩
  simp [pureExp]

private lemma exponentBox_subset_allExps (m d k : ℕ) :
    exponentBox m d k ⊆ allExps m d := by
  intro a ha
  simp only [exponentBox, allExps, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact ha.1

private lemma allExps_sdiff_exponentBox (m d k : ℕ) :
    allExps m d \ exponentBox m d k =
      Finset.univ.image (pureExp (m := m) (d := d) (k := k)) := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨haAll, haNotBox⟩
    simp only [allExps, Finset.mem_filter, Finset.mem_univ, true_and] at haAll
    simp only [exponentBox, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall,
      not_lt] at haNotBox
    obtain ⟨j, hjlt, hjd⟩ := haNotBox haAll
    have haj : (a j).val = d := by have := (a j).isLt; omega
    refine ⟨⟨j.val, hjlt⟩, ?_⟩
    funext i
    by_cases hij : i = j
    · subst hij
      simp only [pureExp, ↓reduceIte]
      exact Fin.ext haj.symm
    · have hvalne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [pureExp, if_neg hvalne]
      have hpair : (a i).val + (a j).val ≤ ∑ t : Fin m, (a t).val := by
        have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset (f := fun t : Fin m => (a t).val) hsub
        rw [Finset.sum_pair hij] at hle
        exact hle
      exact Fin.ext (show 0 = (a i).val by omega)
  · rintro ⟨j, rfl⟩
    exact ⟨pureExp_mem_allExps j, pureExp_not_mem_exponentBox j⟩

private lemma card_exponentBox {m d k : ℕ} (hd : 1 ≤ d) :
    (exponentBox m d k).card + (m - k) = Nat.choose (m + d) d := by
  have hsub := exponentBox_subset_allExps m d k
  have hsdiff : (allExps m d \ exponentBox m d k).card = m - k := by
    rw [allExps_sdiff_exponentBox, Finset.card_image_of_injective _ (pureExp_inj hd),
      Finset.card_univ, Fintype.card_fin]
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff, card_allExps] at hsum
  omega

private lemma lexGreater_irrefl {m d : ℕ} (a : Exponents m d) : ¬ lexGreater a a := by
  rintro ⟨j, _, hlt⟩
  exact lt_irrefl _ hlt

private lemma lexGreater_trans {m d : ℕ} {a b c : Exponents m d}
    (hab : lexGreater a b) (hbc : lexGreater b c) : lexGreater a c := by
  obtain ⟨j1, heq1, hlt1⟩ := hab
  obtain ⟨j2, heq2, hlt2⟩ := hbc
  by_cases h12 : j1 < j2
  · refine ⟨j1, fun i hi => (heq1 i hi).trans (heq2 i (lt_trans hi h12)), ?_⟩
    rw [← heq2 j1 h12]
    exact hlt1
  · by_cases h21 : j2 < j1
    · refine ⟨j2, fun i hi => (heq1 i (lt_trans hi h21)).trans (heq2 i hi), ?_⟩
      rw [heq1 j2 h21]
      exact hlt2
    · have hj : j1 = j2 := le_antisymm (not_lt.mp h21) (not_lt.mp h12)
      subst hj
      exact ⟨j1, fun i hi => (heq1 i hi).trans (heq2 i hi), lt_trans hlt2 hlt1⟩

private lemma lexGreater_trichotomy {m d : ℕ} (a b : Exponents m d) :
    a = b ∨ lexGreater a b ∨ lexGreater b a := by
  by_cases hab : a = b
  · exact Or.inl hab
  · right
    let D : Finset (Fin m) := Finset.univ.filter fun j => a j ≠ b j
    have hDne : D.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hab
      funext j
      by_contra hne
      have : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      rw [hempty] at this
      exact Finset.notMem_empty j this
    let j := D.min' hDne
    have hjD : j ∈ D := Finset.min'_mem D hDne
    have hjne : a j ≠ b j := (Finset.mem_filter.mp hjD).2
    have hpre : ∀ i : Fin m, i < j → a i = b i := by
      intro i hi
      by_contra hne
      have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      exact not_lt_of_ge (Finset.min'_le D i hiD) hi
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · exact Or.inr ⟨j, fun i hi => (hpre i hi).symm, hlt⟩
    · exact Or.inl ⟨j, hpre, hgt⟩

private lemma exists_unique_lex_rank {m d : ℕ} (A : Finset (Exponents m d))
    (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ A.card) :
    ∃ aStar ∈ A,
      (A.filter fun a => (A.filter fun b => lexGreater b a).card + 1 = t) = {aStar} ∧
      (A.filter fun b => lexGreater b aStar).card + 1 = t := by
  classical
  let rank : Exponents m d → ℕ := fun a => (A.filter fun b => lexGreater b a).card
  have hanti : ∀ a ∈ A, ∀ b ∈ A, lexGreater b a → rank b < rank a := by
    intro a _ b hb hba
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro c hc
      rw [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, lexGreater_trans hc.2 hba⟩
    · intro heq
      have hb_in : b ∈ A.filter fun c => lexGreater c a := Finset.mem_filter.mpr ⟨hb, hba⟩
      rw [← heq, Finset.mem_filter] at hb_in
      exact lexGreater_irrefl b hb_in.2
  have hinj : Set.InjOn rank (A : Set (Exponents m d)) := by
    intro a ha b hb heq
    rcases lexGreater_trichotomy a b with rfl | hab | hba
    · rfl
    · exact (ne_of_lt (hanti b hb a ha hab) heq).elim
    · exact (ne_of_gt (hanti a ha b hb hba) heq).elim
  have hsub : A.image rank ⊆ Finset.range A.card := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have ha_in : a ∈ A.filter fun b => lexGreater b a := by rw [heq]; exact ha
    exact lexGreater_irrefl a (Finset.mem_filter.mp ha_in).2
  have himg : A.image rank = Finset.range A.card := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have ht_mem : t - 1 ∈ A.image rank := by
    rw [himg, Finset.mem_range]; omega
  obtain ⟨aStar, haStar, hrank⟩ := Finset.mem_image.mp ht_mem
  refine ⟨aStar, haStar, ?_, by dsimp only [rank] at hrank; omega⟩
  ext a
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨ha, hta⟩
    have hreq : rank a = rank aStar := by dsimp only [rank] at hrank ⊢; omega
    exact hinj ha haStar hreq
  · rintro rfl
    exact ⟨haStar, by dsimp only [rank] at hrank; omega⟩

private noncomputable def uniFactor {K : Type} [Field K] {m q : ℕ} (hq : 0 < q)
    (e : Fin q ≃ K) (j : Fin m) (n : ℕ) : MvPolynomial (Fin m) K :=
  ∏ t ∈ Finset.range n,
    (MvPolynomial.X j - MvPolynomial.C (e ⟨t % q, Nat.mod_lt t hq⟩))

private lemma uniFactor_coeff {K : Type} [Field K] {m q : ℕ} (hq : 0 < q)
    (e : Fin q ≃ K) (j : Fin m) :
    ∀ n : ℕ,
      (∀ u : Fin m →₀ ℕ, (uniFactor hq e j n).coeff u ≠ 0 →
        u j ≤ n ∧ ∀ i : Fin m, i ≠ j → u i = 0) ∧
      (uniFactor hq e j n).coeff (Finsupp.single j n) = 1 := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro u hu
      simp only [uniFactor, Finset.range_zero, Finset.prod_empty, MvPolynomial.coeff_one] at hu
      have hu0 : u = 0 := by by_contra hne; exact hu (if_neg (Ne.symm hne))
      subst hu0; simp
    · simp [uniFactor]
  | succ n ih =>
    obtain ⟨hsupp, htop⟩ := ih
    let α : K := e ⟨n % q, Nat.mod_lt n hq⟩
    have hprod : uniFactor hq e j (n + 1) =
        uniFactor hq e j n * (MvPolynomial.X j - MvPolynomial.C α) := by
      simp only [uniFactor, Finset.prod_range_succ, α]
    have hmul : ∀ (P : MvPolynomial (Fin m) K) (u : Fin m →₀ ℕ),
        (P * (MvPolynomial.X j - MvPolynomial.C α)).coeff u =
          (if 1 ≤ u j then P.coeff (u - Finsupp.single j 1) else 0) - P.coeff u * α := by
      intro P u
      rw [mul_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_mul_X',
        mul_comm P (MvPolynomial.C α), MvPolynomial.coeff_C_mul, mul_comm α]
      congr 1
      by_cases hj : 1 ≤ u j
      · have hmem : j ∈ u.support := Finsupp.mem_support_iff.mpr (by omega)
        rw [if_pos hmem, if_pos hj]
      · have hmem : j ∉ u.support := by rw [Finsupp.mem_support_iff]; omega
        rw [if_neg hmem, if_neg hj]
    constructor
    · intro u hu
      rw [hprod, hmul] at hu
      by_cases h1 : (if 1 ≤ u j then (uniFactor hq e j n).coeff (u - Finsupp.single j 1)
          else 0) ≠ 0
      · by_cases hj : 1 ≤ u j
        · rw [if_pos hj] at h1
          obtain ⟨huj, hui⟩ := hsupp (u - Finsupp.single j 1) h1
          refine ⟨?_, ?_⟩
          · simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at huj; omega
          · intro i hij
            have hi := hui i hij
            rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij, tsub_zero] at hi
            exact hi
        · rw [if_neg hj] at h1; exact (h1 rfl).elim
      · push Not at h1
        rw [h1, zero_sub, neg_ne_zero] at hu
        have hP : (uniFactor hq e j n).coeff u ≠ 0 := fun h0 => hu (by simp [h0])
        obtain ⟨huj, hui⟩ := hsupp u hP
        exact ⟨by omega, hui⟩
    · rw [hprod, hmul]
      have hge : 1 ≤ (Finsupp.single j (n + 1)) j := by simp
      rw [if_pos hge]
      have hsub : Finsupp.single j (n + 1) - Finsupp.single j 1 = Finsupp.single j n := by
        ext i
        by_cases hij : i = j
        · subst hij; simp
        · rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij,
            Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hij, tsub_zero]
      have hzero : (uniFactor hq e j n).coeff (Finsupp.single j (n + 1)) = 0 := by
        by_contra hne
        have huj := (hsupp (Finsupp.single j (n + 1)) hne).1
        simp only [Finsupp.single_eq_same] at huj
        omega
      rw [hsub, htop, hzero, zero_mul, sub_zero]

private noncomputable def fallingPoly {K : Type} [Field K] {m d q : ℕ}
    (e : Fin q ≃ K) (hq : d + 1 ≤ q) (b : Exponents m d) : MvPolynomial (Fin m) K :=
  ∏ j : Fin m, uniFactor (show 0 < q by omega) e j (b j).val

private noncomputable def expToFinsupp {m d : ℕ} (b : Exponents m d) : Fin m →₀ ℕ :=
  ∑ j : Fin m, Finsupp.single j (b j).val

private lemma expToFinsupp_apply {m d : ℕ} (b : Exponents m d) (j : Fin m) :
    expToFinsupp b j = (b j).val := by
  dsimp [expToFinsupp]
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    exact Finsupp.single_eq_of_ne (Ne.symm hij)
  · intro h; exact (h (Finset.mem_univ j)).elim

private lemma fallingPoly_prod_coeff {K : Type} [Field K] {m d q : ℕ}
    (e : Fin q ≃ K) (hq : d + 1 ≤ q) (b : Exponents m d) (s : Finset (Fin m)) :
    (∀ u : Fin m →₀ ℕ,
      (∏ j ∈ s, uniFactor (show 0 < q by omega) e j (b j).val).coeff u ≠ 0 →
        (∀ j ∈ s, u j ≤ (b j).val) ∧ (∀ j ∉ s, u j = 0)) ∧
    (∏ j ∈ s, uniFactor (show 0 < q by omega) e j (b j).val).coeff
      (∑ j ∈ s, Finsupp.single j (b j).val) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · intro u hu
      simp only [Finset.prod_empty, MvPolynomial.coeff_one] at hu
      have hu0 : u = 0 := by by_contra hne; exact hu (if_neg (Ne.symm hne))
      subst hu0; simp
    · simp
  | @insert j s hj ih =>
    obtain ⟨hsupp_s, htop_s⟩ := ih
    obtain ⟨hsupp_j, htop_j⟩ := uniFactor_coeff (show 0 < q by omega) e j (b j).val
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    constructor
    · intro u hu
      rw [MvPolynomial.coeff_mul] at hu
      obtain ⟨⟨u1, u2⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      have hu12 : u1 + u2 = u := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
      have hne1 : (uniFactor (show 0 < q by omega) e j (b j).val).coeff u1 ≠ 0 :=
        left_ne_zero_of_mul hne
      have hne2 : (∏ i ∈ s, uniFactor (show 0 < q by omega) e i (b i).val).coeff u2 ≠ 0 :=
        right_ne_zero_of_mul hne
      obtain ⟨hu1j, hu1o⟩ := hsupp_j u1 hne1
      obtain ⟨hu2s, hu2o⟩ := hsupp_s u2 hne2
      constructor
      · intro i hi
        rw [← hu12, Finsupp.add_apply]
        rcases Finset.mem_insert.mp hi with rfl | his
        · rw [hu2o i hj, add_zero]; exact hu1j
        · have hij : i ≠ j := fun h => hj (h ▸ his)
          rw [hu1o i hij, zero_add]; exact hu2s i his
      · intro i hi
        rw [← hu12, Finsupp.add_apply]
        have hij : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self j s)
        have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
        rw [hu1o i hij, hu2o i his, add_zero]
    · rw [MvPolynomial.coeff_mul]
      let p1 := Finsupp.single j (b j).val
      let p2 := ∑ i ∈ s, Finsupp.single i (b i).val
      rw [Finset.sum_eq_single (p1, p2)]
      · rw [htop_j, htop_s, mul_one]
      · rintro ⟨u1, u2⟩ hmem hne_pair
        have hu12 : u1 + u2 = p1 + p2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
        by_contra hmul_ne
        have hne1 : (uniFactor (show 0 < q by omega) e j (b j).val).coeff u1 ≠ 0 :=
          left_ne_zero_of_mul hmul_ne
        have hne2 : (∏ i ∈ s, uniFactor (show 0 < q by omega) e i (b i).val).coeff u2 ≠ 0 :=
          right_ne_zero_of_mul hmul_ne
        obtain ⟨_, hu1o⟩ := hsupp_j u1 hne1
        obtain ⟨_, hu2o⟩ := hsupp_s u2 hne2
        apply hne_pair
        have hu1eq : u1 = p1 := by
          ext i
          by_cases hij : i = j
          · subst hij
            have hsum_j := congrArg (fun g : Fin m →₀ ℕ => g i) hu12
            simp only [Finsupp.add_apply, hu2o i hj, add_zero, p1, p2, Finsupp.finsetSum_apply] at hsum_j
            have hp2j : (∑ x ∈ s, Finsupp.single x (b x).val i) = 0 :=
              Finset.sum_eq_zero fun x hx => Finsupp.single_eq_of_ne (fun h => hj (h ▸ hx))
            rw [hp2j, add_zero] at hsum_j
            exact hsum_j
          · rw [hu1o i hij]; dsimp [p1]; rw [Finsupp.single_eq_of_ne hij]
        have hu2eq : u2 = p2 := by
          have := hu12
          rw [hu1eq] at this
          exact add_left_cancel this
        exact Prod.ext hu1eq hu2eq
      · intro hnot
        exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

private lemma fallingPoly_coeff_le {K : Type} [Field K] {m d q : ℕ}
    (e : Fin q ≃ K) (hq : d + 1 ≤ q) (b : Exponents m d)
    (u : Fin m →₀ ℕ) (hu : (fallingPoly e hq b).coeff u ≠ 0) :
    ∀ j : Fin m, u j ≤ (b j).val := fun j =>
  (fallingPoly_prod_coeff e hq b Finset.univ).1 u hu |>.1 j (Finset.mem_univ j)

private lemma fallingPoly_coeff_top {K : Type} [Field K] {m d q : ℕ}
    (e : Fin q ≃ K) (hq : d + 1 ≤ q) (b : Exponents m d) :
    (fallingPoly e hq b).coeff (expToFinsupp b) = 1 :=
  (fallingPoly_prod_coeff e hq b Finset.univ).2

private lemma fallingPoly_totalDegree_le {K : Type} [Field K] {m d q : ℕ}
    (e : Fin q ≃ K) (hq : d + 1 ≤ q) (b : Exponents m d) (hb : (∑ j : Fin m, (b j).val) ≤ d) :
    (fallingPoly e hq b).totalDegree ≤ d := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun u hu => ?_
  have hne : (fallingPoly e hq b).coeff u ≠ 0 := MvPolynomial.mem_support_iff.mp hu
  have hle := fallingPoly_coeff_le e hq b u hne
  have hsum : u.sum (fun _ n => n) = ∑ j : Fin m, u j := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [hsum]
  exact le_trans (Finset.sum_le_sum fun j _ => hle j) hb

private lemma fallingPoly_linearIndependent {K : Type} [Field K] {m d q : ℕ}
    (e : Fin q ≃ K) (hq : d + 1 ≤ q) (S : Finset (Exponents m d)) :
    LinearIndependent K (fun b : S => fallingPoly e hq b.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hnot
  push Not at hnot
  let T : Finset S := Finset.univ.filter fun b => c b ≠ 0
  have hTne : T.Nonempty := by
    obtain ⟨b, hb⟩ := hnot
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  obtain ⟨b0, hb0T, hmax⟩ := Finset.exists_max_image T (fun b => ∑ j : Fin m, (b.val j).val) hTne
  have hc0 : c b0 ≠ 0 := (Finset.mem_filter.mp hb0T).2
  have hcoeff := congrArg (MvPolynomial.coeff (expToFinsupp b0.val)) hsum
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
  have hzero : ∀ b : S, b ≠ b0 →
      (c b • fallingPoly e hq b.val).coeff (expToFinsupp b0.val) = 0 := by
    intro b hne
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hcb : c b = 0
    · rw [hcb, zero_mul]
    · have hbT : b ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcb⟩
      have hsumle : (∑ j : Fin m, (b.val j).val) ≤ ∑ j : Fin m, (b0.val j).val := hmax b hbT
      have hcz : (fallingPoly e hq b.val).coeff (expToFinsupp b0.val) = 0 := by
        by_contra hne'
        have hle := fallingPoly_coeff_le e hq b (expToFinsupp b0.val) hne'
        have hle' : ∀ j : Fin m, (b0.val j).val ≤ (b.val j).val := fun j => by
          simpa only [expToFinsupp_apply] using hle j
        have hsum_eq : (∑ j : Fin m, (b0.val j).val) = ∑ j : Fin m, (b.val j).val :=
          le_antisymm (Finset.sum_le_sum fun j _ => hle' j) hsumle
        have hpoint : ∀ j ∈ (Finset.univ : Finset (Fin m)), (b0.val j).val = (b.val j).val :=
          (Finset.sum_eq_sum_iff_of_le (fun j _ => hle' j)).mp hsum_eq
        apply hne
        apply Subtype.ext
        funext j
        exact Fin.ext (hpoint j (Finset.mem_univ j)).symm
      rw [hcz, mul_zero]
  rw [Finset.sum_eq_single b0 (fun b _ hne => hzero b hne) (fun h => (h (Finset.mem_univ b0)).elim),
    MvPolynomial.coeff_smul, smul_eq_mul, fallingPoly_coeff_top, mul_one] at hcoeff
  exact hc0 hcoeff

private lemma eval_fallingPoly_eq_zero_iff {K : Type} [Field K] {m d q : ℕ}
    (e : Fin q ≃ K) (hq : d + 1 ≤ q) (b : Exponents m d) (c : Fin m → Fin q) :
    MvPolynomial.eval (fun j => e (c j)) (fallingPoly e hq b) = 0 ↔
      ∃ j : Fin m, (c j).val < (b j).val := by
  simp only [fallingPoly, uniFactor, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, Finset.mem_range, sub_eq_zero]
  constructor
  · rintro ⟨j, t, ht, heq⟩
    have hmod : t % q = t := Nat.mod_eq_of_lt (by have := (b j).isLt; omega)
    have hcj : c j = ⟨t % q, Nat.mod_lt t (by omega)⟩ := e.injective heq
    have hval : (c j).val = t := by
      have := congrArg Fin.val hcj
      simpa only [hmod] using this
    exact ⟨j, by omega⟩
  · rintro ⟨j, hlt⟩
    refine ⟨j, (c j).val, hlt, ?_⟩
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt (c j).isLt).symm

private lemma fallingPoly_pureExp {K : Type} [Field K] {m d k q : ℕ}
    (e : Fin q ≃ K) (hq : d + 1 ≤ q) (j : Fin (m - k)) :
    fallingPoly e hq (pureExp (m := m) (d := d) (k := k) j) =
      uniFactor (show 0 < q by omega) e ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le m k)⟩ d := by
  let j' : Fin m := ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le m k)⟩
  dsimp only [fallingPoly]
  rw [Finset.prod_eq_single j']
  · simp only [pureExp, j', ↓reduceIte]
  · intro i _ hne
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    simp only [pureExp, if_neg hne', uniFactor, Finset.range_zero, Finset.prod_empty]
  · intro h; exact (h (Finset.mem_univ j')).elim

private lemma krullDim_le_k {K : Type} [Field K] {m d k r q : ℕ}
    (hk : k ≤ m) (e : Fin q ≃ K) (hq : d + 1 ≤ q)
    (f : Fin r → MvPolynomial (Fin m) K)
    (hpure : ∀ j : Fin (m - k), ∃ i : Fin r,
      f i = fallingPoly e hq (pureExp (m := m) (d := d) (k := k) j)) :
    ringKrullDim (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range f)) ≤
      ((k : ℕ∞) : WithBot ℕ∞) := by
  let I : Ideal (MvPolynomial (Fin m) K) := Ideal.span (Set.range f)
  let Q := MvPolynomial (Fin m) K ⧸ I
  let emb : Fin k → Fin m := fun l => ⟨m - k + l.val, by omega⟩
  let φ : MvPolynomial (Fin k) K →+* Q := (Ideal.Quotient.mk I).comp (MvPolynomial.rename emb).toRingHom
  let _ : Algebra (MvPolynomial (Fin k) K) Q := φ.toAlgebra
  have hInt : Algebra.IsIntegral (MvPolynomial (Fin k) K) Q := by
    refine ⟨fun x => ?_⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C a =>
      have hEq : Ideal.Quotient.mk I (MvPolynomial.C a) =
          algebraMap (MvPolynomial (Fin k) K) Q (MvPolynomial.C a) := by
        change Ideal.Quotient.mk I (MvPolynomial.C a) =
          Ideal.Quotient.mk I (MvPolynomial.rename emb (MvPolynomial.C a))
        rw [MvPolynomial.rename_C]
      rw [hEq]
      exact isIntegral_algebraMap
    | add p1 p2 ih1 ih2 =>
      rw [map_add]
      exact ih1.add ih2
    | mul_X p j ih =>
      rw [map_mul]
      refine ih.mul ?_
      by_cases hj : j.val < m - k
      · let j0 : Fin (m - k) := ⟨j.val, hj⟩
        let P : Polynomial (MvPolynomial (Fin k) K) :=
          ∏ t ∈ Finset.range d,
            (Polynomial.X - Polynomial.C (MvPolynomial.C (e ⟨t % q, Nat.mod_lt t (by omega)⟩)))
        refine ⟨P, ?_, ?_⟩
        · exact Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C _
        · have heval : Polynomial.eval₂ (algebraMap (MvPolynomial (Fin k) K) Q)
              (Ideal.Quotient.mk I (MvPolynomial.X j)) P =
              Ideal.Quotient.mk I (fallingPoly e hq (pureExp (m := m) (d := d) (k := k) j0)) := by
            rw [fallingPoly_pureExp e hq j0]
            have hjeq : (⟨j0.val, lt_of_lt_of_le j0.isLt (Nat.sub_le m k)⟩ : Fin m) = j := Fin.ext rfl
            rw [hjeq]
            dsimp only [P, uniFactor]
            rw [Polynomial.eval₂_finsetProd, map_prod]
            refine Finset.prod_congr rfl fun t _ => ?_
            rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, map_sub]
            congr 1
            change Ideal.Quotient.mk I (MvPolynomial.rename emb (MvPolynomial.C _)) = _
            rw [MvPolynomial.rename_C]
          rw [heval]
          obtain ⟨i, hi⟩ := hpure j0
          rw [← hi, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span ⟨i, rfl⟩
      · have hEq : Ideal.Quotient.mk I (MvPolynomial.X j) =
            algebraMap (MvPolynomial (Fin k) K) Q (MvPolynomial.X ⟨j.val - (m - k), by omega⟩) := by
          change Ideal.Quotient.mk I (MvPolynomial.X j) =
            Ideal.Quotient.mk I (MvPolynomial.rename emb (MvPolynomial.X ⟨j.val - (m - k), by omega⟩))
          rw [MvPolynomial.rename_X]
          congr 2
          exact Fin.ext (by dsimp [emb]; omega)
        rw [hEq]
        exact isIntegral_algebraMap
  have hstrict : StrictMono (PrimeSpectrum.comap φ) := by
    intro P1 P2 hlt
    exact Ideal.IsIntegral.comap_lt_comap hlt
  have hle : ringKrullDim Q ≤ ringKrullDim (MvPolynomial (Fin k) K) :=
    Order.krullDim_le_of_strictMono (PrimeSpectrum.comap φ) hstrict
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin] at hle
  exact hle

private lemma count_box_all (m k d q : ℕ) (hk : k < m) (hdq : d ≤ q) :
    (Finset.univ.filter fun c : Fin m → Fin q =>
      ∀ j : Fin m, j.val < m - k → (c j).val < d).card = d ^ (m - k) * q ^ k := by
  let P : Fin m → Finset (Fin q) := fun j =>
    if j.val < m - k then Finset.univ.filter fun x : Fin q => x.val < d else Finset.univ
  have hEq : (Finset.univ.filter fun c : Fin m → Fin q =>
      ∀ j : Fin m, j.val < m - k → (c j).val < d) = Fintype.piFinset P := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, P]
    constructor
    · intro hc j
      split_ifs with hj
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc j hj⟩
      · exact Finset.mem_univ _
    · intro hc j hj
      have h := hc j
      rw [if_pos hj, Finset.mem_filter] at h
      exact h.2
  rw [hEq, Fintype.card_piFinset]
  have hcardP : ∀ j : Fin m, (P j).card = if j.val < m - k then d else q := by
    intro j
    dsimp only [P]
    split_ifs
    · have hbij : (Finset.univ.filter fun x : Fin q => x.val < d).card =
          (Finset.range d).card := by
        refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
        · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
        · intro x1 _ x2 _ h; exact Fin.ext h
        · intro t ht
          have hlt := Finset.mem_range.mp ht
          exact ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    · rw [Finset.card_univ, Fintype.card_fin]
  simp_rw [hcardP]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hc1 : (Finset.univ.filter fun j : Fin m => j.val < m - k).card = m - k := by
    have hbij : (Finset.univ.filter fun j : Fin m => j.val < m - k).card =
        (Finset.range (m - k)).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j1 _ j2 _ h; exact Fin.ext h
      · intro t ht
        have hlt := Finset.mem_range.mp ht
        exact ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hc2 : (Finset.univ.filter fun j : Fin m => ¬ j.val < m - k).card = k := by
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin m => j.val < m - k)
        (Finset.univ.filter fun j : Fin m => ¬ j.val < m - k) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : (Finset.univ.filter fun j : Fin m => j.val < m - k) ∪
        (Finset.univ.filter fun j : Fin m => ¬ j.val < m - k) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; exact iff_true_intro (em _)
    have hsum : (Finset.univ.filter fun j : Fin m => j.val < m - k).card +
        (Finset.univ.filter fun j : Fin m => ¬ j.val < m - k).card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    rw [hc1] at hsum
    omega
  rw [hc1, hc2]

private lemma count_lex_lt (m k d q : ℕ) (hk : k < m) (hq : d + 1 ≤ q)
    (aStar : Exponents m d) (haStar : aStar ∈ exponentBox m d k) :
    (Finset.univ.filter fun c : Fin m → Fin q =>
      (∀ i : Fin m, i.val < m - k → (c i).val < d) ∧
      ∃ j : Fin m, (∀ i : Fin m, i < j → (c i).val = (aStar i).val) ∧
        (c j).val < (aStar j).val).card = mixedRadixValue k q aStar := by
  classical
  have haBox := (Finset.mem_filter.mp haStar).2
  let slice : Fin m → Finset (Fin m → Fin q) := fun j =>
    Finset.univ.filter fun c =>
      (∀ i : Fin m, i < j → (c i).val = (aStar i).val) ∧
      (c j).val < (aStar j).val ∧
      (∀ i : Fin m, j < i → i.val < m - k → (c i).val < d)
  have hpart : (Finset.univ.filter fun c : Fin m → Fin q =>
      (∀ i : Fin m, i.val < m - k → (c i).val < d) ∧
      ∃ j : Fin m, (∀ i : Fin m, i < j → (c i).val = (aStar i).val) ∧
        (c j).val < (aStar j).val) = Finset.univ.biUnion slice := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, slice]
    constructor
    · rintro ⟨hbox, j, hpre, hlt⟩
      exact ⟨j, hpre, hlt, fun i _ hilt => hbox i hilt⟩
    · rintro ⟨j, hpre, hlt, hpost⟩
      refine ⟨fun i hilt => ?_, j, hpre, hlt⟩
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [hpre i hij]; exact haBox.2 i hilt
      · exact lt_trans hlt (haBox.2 i hilt)
      · exact hpost i hji hilt
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) slice := by
    intro j1 _ j2 _ hne
    refine Finset.disjoint_left.mpr fun c h1 h2 => ?_
    obtain ⟨hpre1, hlt1, _⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨hpre2, hlt2, _⟩ := (Finset.mem_filter.mp h2).2
    rcases lt_or_gt_of_ne hne with h12 | h21
    · rw [hpre2 j1 h12] at hlt1; exact lt_irrefl _ hlt1
    · rw [hpre1 j2 h21] at hlt2; exact lt_irrefl _ hlt2
  rw [hpart, Finset.card_biUnion hdisj]
  dsimp only [mixedRadixValue]
  refine Finset.sum_congr rfl fun j _ => ?_
  let P : Fin m → Finset (Fin q) := fun i =>
    if i < j then {⟨(aStar i).val, by have := (aStar i).isLt; omega⟩}
    else if i = j then Finset.univ.filter fun x : Fin q => x.val < (aStar j).val
    else if i.val < m - k then Finset.univ.filter fun x : Fin q => x.val < d
    else Finset.univ
  have hslice_eq : slice j = Fintype.piFinset P := by
    ext c
    simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, P]
    constructor
    · rintro ⟨hpre, hlt, hpost⟩ i
      split_ifs with h1 h2 h3
      · rw [Finset.mem_singleton]; exact Fin.ext (hpre i h1)
      · subst h2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      · have hji : j < i := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpost i hji h3⟩
      · exact Finset.mem_univ _
    · intro hc
      refine ⟨fun i hi => ?_, ?_, fun i hji hilt => ?_⟩
      · have h := hc i
        rw [if_pos hi, Finset.mem_singleton] at h
        exact congrArg Fin.val h
      · have h := hc j
        rw [if_neg (lt_irrefl j), if_pos rfl, Finset.mem_filter] at h
        exact h.2
      · have h := hc i
        rw [if_neg (not_lt_of_gt hji), if_neg (ne_of_gt hji), if_pos hilt, Finset.mem_filter] at h
        exact h.2
  rw [hslice_eq, Fintype.card_piFinset]
  have card_lt : ∀ n ≤ q, (Finset.univ.filter fun x : Fin q => x.val < n).card = n := by
    intro n hnq
    have hbij : (Finset.univ.filter fun x : Fin q => x.val < n).card = (Finset.range n).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      · intro x1 _ x2 _ h; exact Fin.ext h
      · intro t ht
        have hlt := Finset.mem_range.mp ht
        exact ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hPcard : ∀ i : Fin m, (P i).card =
      if i < j then 1
      else if i = j then (aStar j).val
      else if i.val < m - k then d
      else q := by
    intro i
    dsimp only [P]
    split_ifs
    · exact Finset.card_singleton _
    · exact card_lt (aStar j).val (by have := (aStar j).isLt; omega)
    · exact card_lt d (by omega)
    · rw [Finset.card_univ, Fintype.card_fin]
  simp_rw [hPcard]
  have hsplit : (∏ i : Fin m, if i < j then 1
      else if i = j then (aStar j).val
      else if i.val < m - k then d else q) =
      (aStar j).val * ∏ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
        (if i.val < m - k then d else q) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    rw [if_neg (lt_irrefl j), if_pos rfl]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase j) (fun i : Fin m => j < i)]
    have hpre_one : (∏ i ∈ (Finset.univ.erase j).filter (fun i : Fin m => ¬ j < i),
        (if i < j then 1 else if i = j then (aStar j).val else if i.val < m - k then d else q)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      obtain ⟨her, hnot⟩ := Finset.mem_filter.mp hi
      have hne : i ≠ j := (Finset.mem_erase.mp her).1
      have hlt : i < j := lt_of_le_of_ne (not_lt.mp hnot) hne
      rw [if_pos hlt]
    rw [hpre_one, mul_one]
    have hfilt_eq : (Finset.univ.erase j).filter (fun i : Fin m => j < i) =
        Finset.univ.filter (fun i : Fin m => j < i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
    rw [hfilt_eq]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hji : j < i := (Finset.mem_filter.mp hi).2
    rw [if_neg (not_lt_of_gt hji), if_neg (ne_of_gt hji)]
  rw [hsplit]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcnt_lt : ∀ (a b : ℕ), b ≤ m →
      (Finset.univ.filter fun i : Fin m => a ≤ i.val ∧ i.val < b).card = b - a := by
    intro a b hbm
    have hbij : (Finset.univ.filter fun i : Fin m => a ≤ i.val ∧ i.val < b).card =
        (Finset.Ico a b).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
      · intro i1 _ i2 _ h; exact Fin.ext h
      · intro t ht
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
        exact ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  split_ifs with hjk
  · have hc_d : ((Finset.univ.filter fun i : Fin m => j < i).filter fun i : Fin m => i.val < m - k).card =
        m - k - (j.val + 1) := by
      have hEq : ((Finset.univ.filter fun i : Fin m => j < i).filter fun i : Fin m => i.val < m - k) =
          Finset.univ.filter fun i : Fin m => j.val + 1 ≤ i.val ∧ i.val < m - k := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
      rw [hEq, hcnt_lt (j.val + 1) (m - k) (by omega)]
    have hc_q : ((Finset.univ.filter fun i : Fin m => j < i).filter fun i : Fin m => ¬ i.val < m - k).card =
        k := by
      have hEq : ((Finset.univ.filter fun i : Fin m => j < i).filter fun i : Fin m => ¬ i.val < m - k) =
          Finset.univ.filter fun i : Fin m => m - k ≤ i.val ∧ i.val < m := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        have := i.isLt; omega
      rw [hEq, hcnt_lt (m - k) m le_rfl]; omega
    rw [hc_d, hc_q]
  · have hc_d : ((Finset.univ.filter fun i : Fin m => j < i).filter fun i : Fin m => i.val < m - k).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi
      have hji : j.val < i.val := (Finset.mem_filter.mp hi).2
      omega
    have hc_q : ((Finset.univ.filter fun i : Fin m => j < i).filter fun i : Fin m => ¬ i.val < m - k).card =
        m - (j.val + 1) := by
      have hEq : ((Finset.univ.filter fun i : Fin m => j < i).filter fun i : Fin m => ¬ i.val < m - k) =
          Finset.univ.filter fun i : Fin m => j.val + 1 ≤ i.val ∧ i.val < m := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        have := i.isLt; omega
      rw [hEq, hcnt_lt (j.val + 1) m le_rfl]
    rw [hc_d, hc_q, pow_zero, one_mul]

private lemma lex_zero_equiv {m d k q : ℕ} (hd : 2 ≤ d)
    (aStar : Exponents m d) (haStar : aStar ∈ exponentBox m d k)
    (c : Fin m → Fin q) (hcbox : ∀ i : Fin m, i.val < m - k → (c i).val < d) :
    (∀ b ∈ exponentBox m d k, (b = aStar ∨ lexGreater b aStar) →
      ∃ j : Fin m, (c j).val < (b j).val) ↔
    ∃ j : Fin m, (∀ i : Fin m, i < j → (c i).val = (aStar i).val) ∧
      (c j).val < (aStar j).val := by
  have haBox := (Finset.mem_filter.mp haStar).2
  constructor
  · intro hall
    by_contra hnot
    let D : Finset (Fin m) := Finset.univ.filter fun i => (c i).val ≠ (aStar i).val
    by_cases hDne : D.Nonempty
    · let j := D.min' hDne
      have hjD : j ∈ D := Finset.min'_mem D hDne
      have hjne : (c j).val ≠ (aStar j).val := (Finset.mem_filter.mp hjD).2
      have hpre : ∀ i : Fin m, i < j → (c i).val = (aStar i).val := by
        intro i hi
        by_contra hne
        have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        exact not_lt_of_ge (Finset.min'_le D i hiD) hi
      have hgt : (aStar j).val < (c j).val := by
        by_contra hle
        exact hnot ⟨j, hpre, lt_of_le_of_ne (not_lt.mp hle) hjne⟩
      let s := ∑ i ∈ Finset.univ.filter (fun i : Fin m => i ≤ j), (aStar i).val
      have hsle : s ≤ d := le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) haBox.1
      by_cases hsd : s = d
      · have hrest : ∀ i : Fin m, j < i → (aStar i).val = 0 := by
          intro i hji
          have hdisj : Disjoint (Finset.univ.filter fun t : Fin m => t ≤ j) {i} := by
            rw [Finset.disjoint_singleton_right, Finset.mem_filter]
            rintro ⟨_, hle⟩; exact not_lt_of_ge hle hji
          have hsub : (Finset.univ.filter fun t : Fin m => t ≤ j) ∪ {i} ⊆ Finset.univ :=
            Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset (f := fun t : Fin m => (aStar t).val) hsub
          rw [Finset.sum_union hdisj, Finset.sum_singleton] at hle
          have := haBox.1
          omega
        obtain ⟨i, hilt⟩ := hall aStar haStar (Or.inl rfl)
        rcases lt_trichotomy i j with hij | rfl | hji
        · rw [hpre i hij] at hilt; exact lt_irrefl _ hilt
        · omega
        · rw [hrest i hji] at hilt; exact Nat.not_lt_zero _ hilt
      · have hslt : s < d := lt_of_le_of_ne hsle hsd
        have haj_lt : (aStar j).val < d := by
          have hj_le : (aStar j).val ≤ s :=
            Finset.single_le_sum (f := fun i : Fin m => (aStar i).val) (fun _ _ => Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩)
          omega
        let b : Exponents m d := fun i =>
          if i < j then aStar i
          else if i = j then ⟨(aStar j).val + 1, by omega⟩
          else ⟨0, by omega⟩
        have hbBox : b ∈ exponentBox m d k := by
          simp only [exponentBox, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · have hsum_b : (∑ i : Fin m, (b i).val) = s + 1 := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i ≤ j)]
              have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i ≤ j), (b i).val) = 0 := by
                refine Finset.sum_eq_zero fun i hi => ?_
                have hji : j < i := not_le.mp (Finset.mem_filter.mp hi).2
                simp [b, not_lt_of_gt hji, ne_of_gt hji]
              rw [hzero, add_zero]
              have hjmem : j ∈ Finset.univ.filter (fun i : Fin m => i ≤ j) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩
              rw [← Finset.add_sum_erase _ _ hjmem]
              have hs_split : s = (aStar j).val +
                  ∑ i ∈ (Finset.univ.filter (fun i : Fin m => i ≤ j)).erase j, (aStar i).val :=
                (Finset.add_sum_erase _ (fun i => (aStar i).val) hjmem).symm
              rw [hs_split]
              have hbj : (b j).val = (aStar j).val + 1 := by simp [b]
              rw [hbj]
              have hrest_eq : (∑ i ∈ (Finset.univ.filter (fun i : Fin m => i ≤ j)).erase j, (b i).val) =
                  ∑ i ∈ (Finset.univ.filter (fun i : Fin m => i ≤ j)).erase j, (aStar i).val := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have hne : i ≠ j := (Finset.mem_erase.mp hi).1
                have hle : i ≤ j := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
                have hlt : i < j := lt_of_le_of_ne hle hne
                simp [b, hlt]
              rw [hrest_eq]
              omega
            omega
          · intro i hilt
            dsimp only [b]
            split_ifs with h1 h2
            · exact haBox.2 i hilt
            · rw [h2] at hilt
              have hcj : (c j).val < d := hcbox j hilt
              dsimp only
              omega
            · dsimp only; omega
        have hbg : lexGreater b aStar := by
          refine ⟨j, fun i hi => by simp [b, hi], ?_⟩
          simp only [b, lt_irrefl, ↓reduceIte, Fin.lt_def]
          omega
        obtain ⟨i, hilt⟩ := hall b hbBox (Or.inr hbg)
        dsimp only [b] at hilt
        split_ifs at hilt with h1 h2
        · rw [hpre i h1] at hilt; exact lt_irrefl _ hilt
        · subst h2; dsimp only at hilt; omega
        · exact Nat.not_lt_zero _ hilt
    · rw [Finset.not_nonempty_iff_eq_empty] at hDne
      have heq_all : ∀ i : Fin m, (c i).val = (aStar i).val := by
        intro i
        by_contra hne
        have : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hDne] at this
        exact Finset.notMem_empty i this
      obtain ⟨j, hlt⟩ := hall aStar haStar (Or.inl rfl)
      rw [heq_all j] at hlt
      exact lt_irrefl _ hlt
  · rintro ⟨j, hpre, hlt⟩ b _ hba
    rcases hba with rfl | ⟨j2, hpre2, hlt2⟩
    · exact ⟨j, hlt⟩
    · by_cases h12 : j < j2
      · refine ⟨j, ?_⟩
        have hbj := congrArg Fin.val (hpre2 j h12)
        omega
      · by_cases h21 : j2 < j
        · refine ⟨j2, ?_⟩
          have hcj := hpre j2 h21
          have hlt2' : (aStar j2).val < (b j2).val := hlt2
          omega
        · have hj : j = j2 := le_antisymm (not_lt.mp h21) (not_lt.mp h12)
          subst hj
          have hlt2' : (aStar j).val < (b j).val := hlt2
          exact ⟨j, lt_trans hlt hlt2'⟩

private lemma main_proof : OMA.R_arxiv_2608_17771_R1_H3_R1.H1 := by
  classical
  intro K _ _ d m k r hd hkm hkr hr hq
  let q := Fintype.card K
  have hq' : d + 1 ≤ q := hq
  let e : Fin q ≃ K := (Fintype.equivFin K).symm
  let pureSet : Finset (Exponents m d) := Finset.univ.image (pureExp (m := m) (d := d) (k := k))
  have hpure_card : pureSet.card = m - k := by
    dsimp [pureSet]
    rw [Finset.card_image_of_injective _ (pureExp_inj (by omega)), Finset.card_univ, Fintype.card_fin]
  have hpure_disj : Disjoint pureSet (exponentBox m d k) := by
    refine Finset.disjoint_left.mpr fun a ha1 ha2 => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha1
    exact pureExp_not_mem_exponentBox j ha2
  have hpure_zero : ∀ c : Fin m → Fin q,
      (∀ b ∈ pureSet, ∃ j : Fin m, (c j).val < (b j).val) ↔
      (∀ j : Fin m, j.val < m - k → (c j).val < d) := by
    intro c
    constructor
    · intro hall j hjlt
      have hbmem : pureExp (m := m) (d := d) (k := k) ⟨j.val, hjlt⟩ ∈ pureSet :=
        Finset.mem_image.mpr ⟨⟨j.val, hjlt⟩, Finset.mem_univ _, rfl⟩
      obtain ⟨i, hilt⟩ := hall _ hbmem
      dsimp only [pureExp] at hilt
      split_ifs at hilt with hij
      · have : i = j := Fin.ext hij
        subst this; exact hilt
      · exact (Nat.not_lt_zero _ hilt).elim
    · intro hbox b hb
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      have hjlt : j.val < m := lt_of_lt_of_le j.isLt (Nat.sub_le m k)
      refine ⟨⟨j.val, hjlt⟩, ?_⟩
      simp only [pureExp, ↓reduceIte]
      exact hbox ⟨j.val, hjlt⟩ j.isLt
  by_cases hreq : r = m - k
  · let eS : Fin r ≃ pureSet := (Finset.equivFinOfCardEq (by rw [hpure_card, hreq])).symm
    let f : Fin r → MvPolynomial (Fin m) K := fun i => fallingPoly e hq' (eS i).val
    refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (fallingPoly_linearIndependent e hq' pureSet).comp eS eS.injective
    · intro i
      have hmem := (eS i).property
      obtain ⟨j, _, hjEq⟩ := Finset.mem_image.mp hmem
      have hall := pureExp_mem_allExps (d := d) j
      rw [hjEq] at hall
      exact fallingPoly_totalDegree_le e hq' (eS i).val (Finset.mem_filter.mp hall).2
    · refine krullDim_le_k (le_of_lt hkm) e hq' f fun j => ?_
      have hjmem : pureExp (m := m) (d := d) (k := k) j ∈ pureSet :=
        Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      refine ⟨eS.symm ⟨_, hjmem⟩, ?_⟩
      dsimp only [f]
      rw [eS.apply_symm_apply]
    · simp only [predictedMaximum, if_pos hreq, rationalPointCount]
      let ePi : (Fin m → Fin q) ≃ (Fin m → K) := Equiv.piCongrRight fun _ => e
      have hcard : (Finset.univ.filter fun x : Fin m → K => ∀ i : Fin r, MvPolynomial.eval x (f i) = 0).card =
          (Finset.univ.filter fun c : Fin m → Fin q =>
            ∀ j : Fin m, j.val < m - k → (c j).val < d).card := by
        refine Finset.card_bij (fun x _ => ePi.symm x) ?_ ?_ ?_
        · intro x hx
          have hx0 := (Finset.mem_filter.mp hx).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpure_zero (ePi.symm x)).mp fun b hb => ?_⟩
          have hi := hx0 (eS.symm ⟨b, hb⟩)
          dsimp only [f] at hi
          rw [eS.apply_symm_apply] at hi
          have hxEq : x = fun j => e (ePi.symm x j) := by
            funext j; exact (e.apply_symm_apply (x j)).symm
          rw [hxEq] at hi
          exact (eval_fallingPoly_eq_zero_iff e hq' b (ePi.symm x)).mp hi
        · intro x1 _ x2 _ heq; exact ePi.symm.injective heq
        · intro c hc
          refine ⟨ePi c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ePi.symm_apply_apply c⟩
          exact (eval_fallingPoly_eq_zero_iff e hq' (eS i).val c).mpr
            ((hpure_zero c).mpr (Finset.mem_filter.mp hc).2 (eS i).val (eS i).property)
      rw [hcard, count_box_all m k d q hkm (by omega)]
  · have hAcard : (exponentBox m d k).card + (m - k) = Nat.choose (m + d) d :=
      card_exponentBox (by omega)
    obtain ⟨aStar, haStar, hfilt_eq, hrank_eq⟩ :=
      exists_unique_lex_rank (exponentBox m d k) (r - (m - k)) (by omega) (by omega)
    let tailSet : Finset (Exponents m d) :=
      (exponentBox m d k).filter fun b => b = aStar ∨ lexGreater b aStar
    have htail_eq : tailSet = insert aStar ((exponentBox m d k).filter fun b => lexGreater b aStar) := by
      ext b
      simp only [tailSet, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hb, rfl | hgt⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hb, hgt⟩
      · rintro (rfl | ⟨hb, hgt⟩)
        · exact ⟨haStar, Or.inl rfl⟩
        · exact ⟨hb, Or.inr hgt⟩
    have htail_card : tailSet.card = r - (m - k) := by
      rw [htail_eq, Finset.card_insert_of_notMem]
      · exact hrank_eq
      · intro h; exact lexGreater_irrefl aStar (Finset.mem_filter.mp h).2
    let S : Finset (Exponents m d) := pureSet ∪ tailSet
    have hST_disj : Disjoint pureSet tailSet :=
      Disjoint.mono_right (Finset.filter_subset _ _) hpure_disj
    have hScard : S.card = r := by
      dsimp only [S]
      rw [Finset.card_union_of_disjoint hST_disj, hpure_card, htail_card]
      omega
    let eS : Fin r ≃ S := (Finset.equivFinOfCardEq hScard).symm
    let f : Fin r → MvPolynomial (Fin m) K := fun i => fallingPoly e hq' (eS i).val
    refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (fallingPoly_linearIndependent e hq' S).comp eS eS.injective
    · intro i
      have hmem := (eS i).property
      have hall : (eS i).val ∈ allExps m d := by
        rcases Finset.mem_union.mp hmem with hp | ht
        · obtain ⟨j, _, hjEq⟩ := Finset.mem_image.mp hp
          rw [← hjEq]; exact pureExp_mem_allExps j
        · exact exponentBox_subset_allExps m d k (Finset.mem_filter.mp ht).1
      exact fallingPoly_totalDegree_le e hq' (eS i).val (Finset.mem_filter.mp hall).2
    · refine krullDim_le_k (le_of_lt hkm) e hq' f fun j => ?_
      have hjmem : pureExp (m := m) (d := d) (k := k) j ∈ S :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      refine ⟨eS.symm ⟨_, hjmem⟩, ?_⟩
      dsimp only [f]
      rw [eS.apply_symm_apply]
    · simp only [predictedMaximum, if_neg hreq, rationalPointCount]
      have hfilt_eq' : ((exponentBox m d k).filter fun a =>
          ((exponentBox m d k).filter fun b => lexGreater b a).card + 1 = r - (m - k)) = {aStar} := by
        convert hfilt_eq
      rw [hfilt_eq', Finset.sum_singleton]
      let ePi : (Fin m → Fin q) ≃ (Fin m → K) := Equiv.piCongrRight fun _ => e
      have hcard : (Finset.univ.filter fun x : Fin m → K => ∀ i : Fin r, MvPolynomial.eval x (f i) = 0).card =
          (Finset.univ.filter fun c : Fin m → Fin q =>
            (∀ i : Fin m, i.val < m - k → (c i).val < d) ∧
            ∃ j : Fin m, (∀ i : Fin m, i < j → (c i).val = (aStar i).val) ∧
              (c j).val < (aStar j).val).card := by
        refine Finset.card_bij (fun x _ => ePi.symm x) ?_ ?_ ?_
        · intro x hx
          have hx0 := (Finset.mem_filter.mp hx).2
          have hallS : ∀ b ∈ S, ∃ j : Fin m, (ePi.symm x j).val < (b j).val := by
            intro b hb
            have hi := hx0 (eS.symm ⟨b, hb⟩)
            dsimp only [f] at hi
            rw [eS.apply_symm_apply] at hi
            have hxEq : x = fun j => e (ePi.symm x j) := by
              funext j; exact (e.apply_symm_apply (x j)).symm
            rw [hxEq] at hi
            exact (eval_fallingPoly_eq_zero_iff e hq' b (ePi.symm x)).mp hi
          have hbox : ∀ j : Fin m, j.val < m - k → (ePi.symm x j).val < d :=
            (hpure_zero (ePi.symm x)).mp fun b hb => hallS b (Finset.mem_union_left _ hb)
          have hlex := (lex_zero_equiv hd aStar haStar (ePi.symm x) hbox).mp fun b hb hba =>
            hallS b (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hba⟩))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbox, hlex⟩
        · intro x1 _ x2 _ heq; exact ePi.symm.injective heq
        · intro c hc
          obtain ⟨hbox, hlex⟩ := (Finset.mem_filter.mp hc).2
          refine ⟨ePi c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ePi.symm_apply_apply c⟩
          change MvPolynomial.eval (fun j => e (c j)) (fallingPoly e hq' (eS i).val) = 0
          rw [eval_fallingPoly_eq_zero_iff e hq' (eS i).val c]
          rcases Finset.mem_union.mp (eS i).property with hp | ht
          · exact (hpure_zero c).mpr hbox (eS i).val hp
          · obtain ⟨hbBox, hba⟩ := Finset.mem_filter.mp ht
            exact (lex_zero_equiv hd aStar haStar c hbox).mpr hlex (eS i).val hbBox hba
      rw [hcard, count_lex_lt m k d q hkm hq' aStar haStar]

end OMA.Proof_arxiv_2608_17771_R1_H3_R1_H1

theorem OMA.solution : OMA.R_arxiv_2608_17771_R1_H3_R1.H1 :=
  OMA.Proof_arxiv_2608_17771_R1_H3_R1_H1.main_proof
