import OMAReductions.R_mo_511288_R1
import Mathlib

namespace OMA.Mo511288H2

open MvPolynomial OMA.S_mo_511288

section PartitionBasics

variable {n : ℕ}

lemma parts_card_le (p : Nat.Partition n) : p.parts.card ≤ n := by
  have haux : ∀ s : Multiset ℕ, (∀ r ∈ s, 0 < r) → s.card ≤ s.sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha : 0 < a := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ r ∈ s, 0 < r := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
      have := ih hs'
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  have := haux p.parts (fun r hr => p.parts_pos hr)
  rw [p.parts_sum] at this
  exact this

lemma sort_parts_length (p : Nat.Partition n) :
    (p.parts.sort (· ≥ ·)).length = p.parts.card := by
  simp [Multiset.length_sort]

lemma row_eq_zero_of_le (p : Nat.Partition n) {i : ℕ} (hi : p.parts.card ≤ i) :
    row p i = 0 := by
  unfold row
  have hlen : (p.parts.sort (· ≥ ·)).length ≤ i := by
    rw [sort_parts_length]; exact hi
  rw [List.getElem?_eq_none hlen]
  rfl

lemma row_le_n (p : Nat.Partition n) (i : ℕ) : row p i ≤ n := by
  unfold row
  set l := p.parts.sort (· ≥ ·)
  by_cases hi : i < l.length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]
    have hmem : l[i] ∈ p.parts := by
      rw [← Multiset.mem_sort (· ≥ ·)]
      exact List.getElem_mem hi
    have hle : l[i] ≤ p.parts.sum := Multiset.le_sum_of_mem hmem
    rw [p.parts_sum] at hle
    exact hle
  · rw [List.getElem?_eq_none (not_lt.mp hi), Option.getD_none]
    exact Nat.zero_le n

lemma col_le_card (p : Nat.Partition n) (j : ℕ) : col p j ≤ p.parts.card := by
  unfold col
  exact Multiset.card_le_card (Multiset.filter_le _ _)

lemma col_le_n (p : Nat.Partition n) (j : ℕ) : col p j ≤ n :=
  le_trans (col_le_card p j) (parts_card_le p)

lemma row_antitone (p : Nat.Partition n) : Antitone (row p) := by
  intro i j hij
  unfold row
  set l := p.parts.sort (· ≥ ·)
  have hpair : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.parts (· ≥ ·)
  by_cases hj : j < l.length
  · have hi : i < l.length := lt_of_le_of_lt hij hj
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some, Option.getD_some]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpair i j hi hj hlt
  · rw [List.getElem?_eq_none (not_lt.mp hj), Option.getD_none]
    exact Nat.zero_le _

lemma col_antitone (p : Nat.Partition n) : Antitone (col p) := by
  intro j₁ j₂ hj
  unfold col
  apply Multiset.card_le_card
  rw [Multiset.le_iff_count]
  intro r
  simp only [Multiset.count_filter]
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (lt_of_le_of_lt hj h1)).elim
  · exact Nat.zero_le _
  · exact le_rfl

lemma lt_row_iff_lt_col (p : Nat.Partition n) (i j : ℕ) :
    j < row p i ↔ i < col p j := by
  set l := p.parts.sort (· ≥ ·)
  have hcol : col p j = (l.filter (fun r => decide (j < r))).length := by
    unfold col
    have hcoe : (l : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≥ ·)
    rw [← hcoe, Multiset.filter_coe, Multiset.coe_card]
  have hcount : (l.filter (fun r => decide (j < r))).length =
      ((Finset.range l.length).filter (fun k => j < row p k)).card := by
    rw [← List.countP_eq_length_filter]
    have : ∀ (m : List ℕ), m.countP (fun r => decide (j < r)) =
        ((Finset.range m.length).filter (fun k => j < m[k]?.getD 0)).card := by
      intro m
      induction m with
      | nil => simp
      | cons a t ih =>
        rw [List.countP_cons, ih, List.length_cons]
        have hsplit : (Finset.range (t.length + 1)).filter (fun k => j < (a :: t)[k]?.getD 0) =
            (if j < a then {0} else ∅) ∪
            ((Finset.range t.length).filter (fun k => j < t[k]?.getD 0)).image Nat.succ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range]
          cases k with
          | zero =>
            simp only [Nat.succ_ne_zero, and_false, exists_false, or_false]
            split_ifs with h <;> simp [h]
          | succ k =>
            have h0 : ¬ k + 1 ∈ (if j < a then ({0} : Finset ℕ) else ∅) := by
              split_ifs <;> simp
            simp [h0]
        rw [hsplit, Finset.card_union_of_disjoint]
        · rw [Finset.card_image_of_injective _ Nat.succ_injective]
          by_cases h : j < a <;> simp [h, Nat.add_comm]
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_image] at hx2
          obtain ⟨y, _, rfl⟩ := hx2
          split_ifs at hx1 <;> simp at hx1
    exact this l
  have hcol_card : col p j = ((Finset.range l.length).filter (fun k => j < row p k)).card := by
    rw [hcol, hcount]
  have hset : (Finset.range l.length).filter (fun k => j < row p k) = Finset.range (col p j) := by
    set S := (Finset.range l.length).filter (fun k => j < row p k)
    have hdown : ∀ a b, b ∈ S → a ≤ b → a ∈ S := by
      intro a b hb hab
      simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
      exact ⟨lt_of_le_of_lt hab hb.1, lt_of_lt_of_le hb.2 (row_antitone p hab)⟩
    have hsub : S ⊆ Finset.range S.card → S = Finset.range S.card := by
      intro h
      exact Finset.eq_of_subset_of_card_le h (by simp)
    rw [hcol_card]
    apply hsub
    intro b hb
    rw [Finset.mem_range]
    have hrb : Finset.range (b + 1) ⊆ S := by
      intro a ha
      rw [Finset.mem_range] at ha
      exact hdown a b hb (Nat.lt_succ_iff.mp ha)
    have hle := Finset.card_le_card hrb
    rw [Finset.card_range] at hle
    omega
  constructor
  · intro hi
    have hil : i < l.length := by
      by_contra h
      have h0 : row p i = 0 := by
        rw [row_eq_zero_of_le p]
        rw [← sort_parts_length p]
        exact not_lt.mp h
      omega
    have hmem : i ∈ (Finset.range l.length).filter (fun k => j < row p k) := by
      simp [hil, hi]
    rw [hset, Finset.mem_range] at hmem
    exact hmem
  · intro hi
    rw [← Finset.mem_range, ← hset] at hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact hi.2

def beta (p : Nat.Partition n) (i : Fin n) : ℕ :=
  row p i.val + (n - 1 - i.val)

def alpha (p : Nat.Partition n) (j : ℕ) : ℕ :=
  j + n - col p j

lemma beta_strictAnti (p : Nat.Partition n) : StrictAnti (beta p) := by
  intro i j hij
  unfold beta
  have hrow : row p j.val ≤ row p i.val := row_antitone p (le_of_lt hij)
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  have hlt : i.val < j.val := hij
  omega

lemma beta_injective (p : Nat.Partition n) : Function.Injective (beta p) :=
  (beta_strictAnti p).injective

lemma beta_lt_two_mul (p : Nat.Partition n) (i : Fin n) : beta p i < 2 * n := by
  unfold beta
  have hr := row_le_n p i.val
  have hi := i.isLt
  omega

lemma alpha_strictMono (p : Nat.Partition n) : StrictMono (alpha p) := by
  intro j₁ j₂ hj
  unfold alpha
  have hcol : col p j₂ ≤ col p j₁ := col_antitone p (le_of_lt hj)
  have hle1 := col_le_n p j₁
  have hle2 := col_le_n p j₂
  omega

lemma alpha_ne_beta (p : Nat.Partition n) (j : ℕ) (k : Fin n) :
    alpha p j ≠ beta p k := by
  unfold alpha beta
  have hcol := col_le_n p j
  have hk := k.isLt
  intro heq
  by_cases h : k.val < col p j
  · have hr : j < row p k.val := (lt_row_iff_lt_col p k.val j).mpr h
    omega
  · have hr : ¬ (j < row p k.val) := by
      intro hlt
      exact h ((lt_row_iff_lt_col p k.val j).mp hlt)
    omega

lemma alpha_lt_beta_of_lt_row (p : Nat.Partition n) (i : Fin n) {j : ℕ} (hj : j < row p i.val) :
    alpha p j < beta p i := by
  unfold alpha beta
  have hic : i.val < col p j := (lt_row_iff_lt_col p i.val j).mp hj
  have hcol := col_le_n p j
  have hi := i.isLt
  omega

lemma alpha_lt_two_mul (p : Nat.Partition n) (j : Fin n) : alpha p j.val < 2 * n := by
  unfold alpha
  have hj := j.isLt
  omega

lemma hook_eq_beta_sub_alpha (p : Nat.Partition n) (i : Fin n) {j : ℕ} (hj : j < row p i.val) :
    (row p i.val - (j + 1)) + (col p j - (i.val + 1)) + 1 = beta p i - alpha p j := by
  unfold beta alpha
  have hic : i.val < col p j := (lt_row_iff_lt_col p i.val j).mp hj
  have hcol := col_le_n p j
  have hi := i.isLt
  omega

lemma image_alpha_eq_range_filter (p : Nat.Partition n) (i : Fin n) :
    (Finset.range (row p i.val)).image (alpha p) =
      (Finset.range (beta p i)).filter (fun x => x ∉ Finset.univ.image (beta p)) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
      true_and, not_exists]
    exact ⟨alpha_lt_beta_of_lt_row p i hj, fun k hk => alpha_ne_beta p j k hk.symm⟩
  · rw [Finset.card_image_of_injective _ (alpha_strictMono p).injective, Finset.card_range]
    have hsplit : (Finset.range (beta p i)).card =
        ((Finset.range (beta p i)).filter (fun x => x ∈ Finset.univ.image (beta p))).card +
        ((Finset.range (beta p i)).filter (fun x => x ∉ Finset.univ.image (beta p))).card := by
      rw [Finset.card_filter_add_card_filter_not]
    have hB_lt : (Finset.range (beta p i)).filter (fun x => x ∈ Finset.univ.image (beta p)) =
        (Finset.univ.filter (fun k : Fin n => i < k)).image (beta p) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, k, rfl⟩
        refine ⟨k, ?_, rfl⟩
        by_contra hle
        have hki : k ≤ i := not_lt.mp hle
        have : beta p i ≤ beta p k := (beta_strictAnti p).antitone hki
        omega
      · rintro ⟨k, hik, rfl⟩
        exact ⟨beta_strictAnti p hik, k, rfl⟩
    rw [hB_lt, Finset.card_image_of_injective _ (beta_injective p)] at hsplit
    have hcard_gt : (Finset.univ.filter (fun k : Fin n => i < k)).card = n - 1 - i.val := by
      have hbij : (Finset.univ.filter (fun k : Fin n => i < k)).card =
          (Finset.Ioo i.val n).card := by
        apply Finset.card_bij (fun k _ => k.val)
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp only [Finset.mem_Ioo]
          exact ⟨hk, k.isLt⟩
        · intro k₁ _ k₂ _ h
          exact Fin.ext h
        · intro m hm
          simp only [Finset.mem_Ioo] at hm
          exact ⟨⟨m, hm.2⟩, by simp; exact hm.1, rfl⟩
      rw [hbij, Nat.card_Ioo]
      have hi := i.isLt
      omega
    rw [Finset.card_range, hcard_gt] at hsplit
    have hbeta : beta p i = row p i.val + (n - 1 - i.val) := rfl
    omega

end PartitionBasics

section PolynomialBasics

variable {n : ℕ}

noncomputable def deltaPoly (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (X i - X j)

noncomputable def powerSumPoly (n : ℕ) (k : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ i : Fin n, X i ^ k

def IsAlternating (P : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), rename σ P = (Equiv.Perm.sign σ : ℤ) • P

lemma deltaPoly_eq_sign_mul_vandermonde (n : ℕ) :
    deltaPoly n =
      (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (-1 : ℤ)) •
        (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) ℤ)).det := by
  rw [Matrix.det_vandermonde]
  unfold deltaPoly
  have hfilt : ∀ i : Fin n, Finset.univ.filter (fun j : Fin n => i < j) = Finset.Ioi i := by
    intro i; ext j; simp
  simp_rw [hfilt]
  have hstep : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X i - X j : MvPolynomial (Fin n) ℤ)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((-1 : MvPolynomial (Fin n) ℤ) * (X j - X i)) := by
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    ring
  rw [hstep]
  simp only [Finset.prod_mul_distrib]
  rw [zsmul_eq_mul]
  congr 1
  rw [Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Int.cast_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [Int.cast_neg, Int.cast_one]

lemma rename_vandermonde_det (σ : Equiv.Perm (Fin n)) :
    rename σ (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) ℤ)).det =
      (Equiv.Perm.sign σ : ℤ) • (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) ℤ)).det := by
  have h1 : rename σ (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) ℤ)).det =
      ((Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) ℤ)).map (rename σ)).det := by
    exact RingHom.map_det (n := Fin n)
      (rename σ : MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ).toRingHom
      (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) ℤ))
  rw [h1]
  have h2 : (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) ℤ)).map (rename σ) =
      (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) ℤ)).submatrix σ id := by
    ext i j
    simp [Matrix.vandermonde]
  rw [h2, Matrix.det_permute, zsmul_eq_mul]

lemma isAlternating_deltaPoly (n : ℕ) : IsAlternating (deltaPoly n) := by
  intro σ
  rw [deltaPoly_eq_sign_mul_vandermonde, map_zsmul, rename_vandermonde_det, smul_comm]

lemma rename_powerSumPoly (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    rename σ (powerSumPoly n k) = powerSumPoly n k := by
  unfold powerSumPoly
  rw [map_sum]
  simp_rw [map_pow, rename_X]
  exact Equiv.sum_comp σ (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ) ^ k)

lemma rename_powerSum_prod (σ : Equiv.Perm (Fin n)) (m : Multiset ℕ) :
    rename σ (m.map (powerSumPoly n)).prod = (m.map (powerSumPoly n)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons k m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, rename_powerSumPoly, ih]

lemma isAlternating_mul_powerSum_prod (m : Multiset ℕ) :
    IsAlternating (deltaPoly n * (m.map (powerSumPoly n)).prod) := by
  intro σ
  rw [map_mul, isAlternating_deltaPoly n σ, rename_powerSum_prod, smul_mul_assoc]

lemma coeff_rename_perm (σ : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ) :
    coeff (Finsupp.mapDomain σ d) (rename σ P) = coeff d P :=
  coeff_rename_mapDomain σ σ.injective P d

lemma coeff_eq_zero_of_isAlternating_of_eq {P : MvPolynomial (Fin n) ℤ} (hP : IsAlternating P)
    {d : Fin n →₀ ℕ} {i j : Fin n} (hij : i ≠ j) (hd : d i = d j) :
    coeff d P = 0 := by
  set σ := Equiv.swap i j
  have hmap : Finsupp.mapDomain σ d = d := by
    ext k
    rw [Finsupp.mapDomain_equiv_apply]
    by_cases hki : k = i
    · subst hki; simp [σ, hd]
    · by_cases hkj : k = j
      · subst hkj; simp [σ, hd]
      · simp [σ, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have h1 : coeff d (rename σ P) = coeff d P := by
    conv_lhs => rw [← hmap]
    exact coeff_rename_perm σ P d
  rw [hP σ, Equiv.Perm.sign_swap hij] at h1
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, coeff_neg] at h1
  omega

lemma coeff_mul_X_pow (P : MvPolynomial (Fin n) ℤ) (j : Fin n) (k : ℕ) (d : Fin n →₀ ℕ) :
    coeff d (P * X j ^ k) =
      if k ≤ d j then coeff (d - Finsupp.single j k) P else 0 := by
  have hX : (X j : MvPolynomial (Fin n) ℤ) ^ k = monomial (Finsupp.single j k) 1 := by
    rw [X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hX, mul_comm, coeff_monomial_mul']
  by_cases hle : k ≤ d j
  · have hle_f : Finsupp.single j k ≤ d := by
      intro i
      by_cases hij : i = j
      · subst hij; simpa using hle
      · simp [Finsupp.single_eq_of_ne hij]
    simp [hle, hle_f]
  · have hnot : ¬ Finsupp.single j k ≤ d := by
      intro h
      have := h j
      simp at this
      exact hle this
    simp [hle, hnot]

end PolynomialBasics

section StanleyCriterion

lemma choose_two_le_sum (s : Finset ℕ) : s.card.choose 2 ≤ ∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha_not : a ∉ s := fun h => lt_irrefl a (hmax a h)
    rw [Finset.card_insert_of_notMem ha_not, Finset.sum_insert ha_not]
    have hch : (s.card + 1).choose 2 = s.card + s.card.choose 2 := by
      rw [Nat.choose_succ_succ s.card 1, Nat.choose_one_right]
    have hsub : s ⊆ Finset.range a := fun x hx => Finset.mem_range.mpr (hmax x hx)
    have hcard : s.card ≤ a := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_range] at this
    omega

lemma sum_card_lt_eq_choose_two (s : Finset ℕ) :
    ∑ a ∈ s, (s.filter (· < a)).card = s.card.choose 2 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha_not : a ∉ s := fun h => lt_irrefl a (hmax a h)
    rw [Finset.card_insert_of_notMem ha_not, Finset.sum_insert ha_not]
    have hch : (s.card + 1).choose 2 = s.card + s.card.choose 2 := by
      rw [Nat.choose_succ_succ s.card 1, Nat.choose_one_right]
    have h1 : ((insert a s).filter (· < a)) = s := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hlt⟩
        · exact (lt_irrefl x hlt).elim
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hmax x hx⟩
    have h2 : ∀ x ∈ s, ((insert a s).filter (· < x)) = s.filter (· < x) := by
      intro x hx
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hy, hlt⟩
        · exact (lt_asymm (hmax x hx) hlt).elim
        · exact ⟨hy, hlt⟩
      · rintro ⟨hy, hlt⟩
        exact ⟨Or.inr hy, hlt⟩
    rw [h1, Finset.sum_congr rfl (fun x hx => by rw [h2 x hx]), ih, hch]

lemma card_range_mod_eq {t : ℕ} (ht : 0 < t) (b : ℕ) :
    ((Finset.range b).filter (fun x => x % t = b % t)).card = b / t := by
  have hbij : ((Finset.range b).filter (fun x => x % t = b % t)) =
      (Finset.range (b / t)).image (fun q => q * t + b % t) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hxb, hmod⟩
      refine ⟨x / t, ?_, ?_⟩
      · have h1 := Nat.div_add_mod x t
        have h2 := Nat.div_add_mod b t
        rw [hmod] at h1
        have : t * (x / t) < t * (b / t) := by omega
        exact Nat.lt_of_mul_lt_mul_left this
      · rw [mul_comm, ← hmod]
        exact Nat.div_add_mod x t
    · rintro ⟨q, hq, rfl⟩
      have h2 := Nat.div_add_mod b t
      have hmod_lt : b % t < t := Nat.mod_lt b ht
      constructor
      · have hle : q + 1 ≤ b / t := hq
        have : (q + 1) * t ≤ (b / t) * t := Nat.mul_le_mul_right t hle
        nlinarith
      · rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
  rw [hbij, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro q₁ q₂ h
    dsimp only at h
    have : q₁ * t = q₂ * t := by omega
    exact Nat.eq_of_mul_eq_mul_right ht this

lemma hookCount_add_choose {n t : ℕ} (p : Nat.Partition n) (ht : 0 < t) :
    hookCount p t +
      ∑ c : Fin t, ((Finset.univ.filter (fun i : Fin n => beta p i % t = c.val)).card).choose 2 =
    ∑ i : Fin n, beta p i / t := by
  set B : Finset ℕ := Finset.univ.image (beta p)
  have hrow : ∀ i : Fin n,
      ((Finset.range (row p i.val)).filter fun j =>
        t ∣ (row p i.val - (j + 1)) + (col p j - (i.val + 1)) + 1).card =
      ((Finset.range (beta p i)).filter (fun x => x ∉ B ∧ x % t = beta p i % t)).card := by
    intro i
    have h1 : ((Finset.range (row p i.val)).filter fun j =>
        t ∣ (row p i.val - (j + 1)) + (col p j - (i.val + 1)) + 1).card =
      (((Finset.range (row p i.val)).filter fun j =>
        t ∣ beta p i - alpha p j).image (alpha p)).card := by
      rw [Finset.card_image_of_injective _ (alpha_strictMono p).injective]
      congr 1
      apply Finset.filter_congr
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hook_eq_beta_sub_alpha p i hj]
    rw [h1]
    congr 1
    have h2 : ((Finset.range (row p i.val)).filter fun j => t ∣ beta p i - alpha p j).image (alpha p) =
        ((Finset.range (row p i.val)).image (alpha p)).filter (fun x => t ∣ beta p i - x) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨j, ⟨hj, hd⟩, rfl⟩
        exact ⟨⟨j, hj, rfl⟩, hd⟩
      · rintro ⟨⟨j, hj, rfl⟩, hd⟩
        exact ⟨j, ⟨hj, hd⟩, rfl⟩
    rw [h2, image_alpha_eq_range_filter p i, Finset.filter_filter]
    apply Finset.filter_congr
    intro x hx
    rw [Finset.mem_range] at hx
    have hmod : t ∣ beta p i - x ↔ x % t = beta p i % t := by
      rw [Nat.dvd_iff_mod_eq_zero]
      constructor
      · intro h
        have hsub : beta p i = (beta p i - x) + x := by omega
        have := congrArg (· % t) hsub
        rw [Nat.add_mod, h, zero_add, Nat.mod_mod] at this
        exact this.symm
      · intro h
        have h1 := Nat.div_add_mod (beta p i) t
        have h2 := Nat.div_add_mod x t
        have hsub : beta p i - x = t * (beta p i / t - x / t) := by
          rw [Nat.mul_sub]
          omega
        rw [hsub, Nat.mul_mod_right]
    simp only [hmod, B]
  have hhc : hookCount p t =
      ∑ i : Fin n, ((Finset.range (beta p i)).filter (fun x => x ∉ B ∧ x % t = beta p i % t)).card := by
    unfold hookCount
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ => hrow i)
  have hsplit_i : ∀ i : Fin n,
      ((Finset.range (beta p i)).filter (fun x => x ∉ B ∧ x % t = beta p i % t)).card +
      ((Finset.range (beta p i)).filter (fun x => x ∈ B ∧ x % t = beta p i % t)).card =
      beta p i / t := by
    intro i
    rw [← card_range_mod_eq ht (beta p i)]
    have h1 : (Finset.range (beta p i)).filter (fun x => x ∉ B ∧ x % t = beta p i % t) =
        ((Finset.range (beta p i)).filter (fun x => x % t = beta p i % t)).filter (fun x => x ∉ B) := by
      ext x; simp [and_comm, and_assoc]
    have h2 : (Finset.range (beta p i)).filter (fun x => x ∈ B ∧ x % t = beta p i % t) =
        ((Finset.range (beta p i)).filter (fun x => x % t = beta p i % t)).filter (fun x => x ∈ B) := by
      ext x; simp [and_comm, and_assoc]
    rw [h1, h2, Nat.add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have hsum_eq : hookCount p t +
      ∑ i : Fin n, ((Finset.range (beta p i)).filter (fun x => x ∈ B ∧ x % t = beta p i % t)).card =
      ∑ i : Fin n, beta p i / t := by
    rw [hhc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hsplit_i i)
  rw [← hsum_eq]
  congr 1
  have hfib : ∑ i : Fin n, ((Finset.range (beta p i)).filter (fun x => x ∈ B ∧ x % t = beta p i % t)).card =
      ∑ c : Fin t, ∑ i ∈ Finset.univ.filter (fun i : Fin n => beta p i % t = c.val),
        ((Finset.range (beta p i)).filter (fun x => x ∈ B ∧ x % t = c.val)).card := by
    have hpart := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin t)))
      (g := fun i : Fin n => (⟨beta p i % t, Nat.mod_lt _ ht⟩ : Fin t))
      (f := fun i : Fin n => ((Finset.range (beta p i)).filter (fun x => x ∈ B ∧ x % t = beta p i % t)).card)
      (fun _ _ => Finset.mem_univ _)
    rw [← hpart]
    apply Finset.sum_congr rfl
    intro c _
    have hfilt : Finset.univ.filter (fun i : Fin n => (⟨beta p i % t, Nat.mod_lt _ ht⟩ : Fin t) = c) =
        Finset.univ.filter (fun i : Fin n => beta p i % t = c.val) := by
      ext i; simp [Fin.ext_iff]
    rw [hfilt]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hi]
  rw [hfib]
  apply Finset.sum_congr rfl
  intro c _
  set Sc : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => beta p i % t = c.val)
  set Bc : Finset ℕ := Sc.image (beta p)
  have hcard_Bc : Bc.card = Sc.card := Finset.card_image_of_injective Sc (beta_injective p)
  rw [← hcard_Bc, ← sum_card_lt_eq_choose_two Bc]
  rw [Finset.sum_image (fun x _ y _ h => beta_injective p h)]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Bc, Sc, B, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · intro h
    rcases h with ⟨⟨k, hmod, hk⟩, hxlt⟩
    refine ⟨hxlt, ⟨k, hk⟩, ?_⟩
    rw [← hk]; exact hmod
  · intro h
    rcases h with ⟨hxlt, ⟨k, hk⟩, hmod⟩
    refine ⟨⟨k, ?_, hk⟩, hxlt⟩
    rw [hk]; exact hmod

lemma sum_div_ge_of_injective {n t : ℕ} (ht : 0 < t) {d : Fin n → ℕ}
    (hd : Function.Injective d) :
    ∑ c : Fin t, ((Finset.univ.filter (fun i : Fin n => d i % t = c.val)).card).choose 2 ≤
      ∑ i : Fin n, d i / t := by
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin t)))
    (g := fun i : Fin n => (⟨d i % t, Nat.mod_lt _ ht⟩ : Fin t))
    (f := fun i : Fin n => d i / t)
    (fun _ _ => Finset.mem_univ _)
  rw [← hpart]
  apply Finset.sum_le_sum
  intro c _
  have hfilt : Finset.univ.filter (fun i : Fin n => (⟨d i % t, Nat.mod_lt _ ht⟩ : Fin t) = c) =
      Finset.univ.filter (fun i : Fin n => d i % t = c.val) := by
    ext i; simp [Fin.ext_iff]
  rw [hfilt]
  set Sc := Finset.univ.filter (fun i : Fin n => d i % t = c.val)
  have hinj_div : Set.InjOn (fun i : Fin n => d i / t) Sc := by
    intro i hi j hj hdiv
    dsimp only at hdiv
    simp only [Sc, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    apply hd
    have h1 := Nat.div_add_mod (d i) t
    have h2 := Nat.div_add_mod (d j) t
    rw [hdiv] at h1
    omega
  have hcard : (Sc.image (fun i : Fin n => d i / t)).card = Sc.card :=
    Finset.card_image_of_injOn hinj_div
  have hsum : ∑ i ∈ Sc, d i / t = ∑ q ∈ Sc.image (fun i : Fin n => d i / t), q := by
    rw [Finset.sum_image hinj_div]
  rw [← hcard, hsum]
  exact choose_two_le_sum _

lemma coeff_ne_zero_bound_step {n t : ℕ} (ht : 0 < t) {P : MvPolynomial (Fin n) ℤ} {B k : ℕ}
    (hk : t ∣ k)
    (hP : ∀ d : Fin n →₀ ℕ, coeff d P ≠ 0 →
      (∑ c : Fin t, ((Finset.univ.filter (fun i : Fin n => d i % t = c.val)).card).choose 2) + B ≤
        ∑ i : Fin n, d i / t) :
    ∀ d : Fin n →₀ ℕ, coeff d (P * powerSumPoly n k) ≠ 0 →
      (∑ c : Fin t, ((Finset.univ.filter (fun i : Fin n => d i % t = c.val)).card).choose 2) +
          (B + k / t) ≤
        ∑ i : Fin n, d i / t := by
  intro d hd
  unfold powerSumPoly at hd
  rw [Finset.mul_sum, coeff_sum] at hd
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [coeff_mul_X_pow] at hj
  split_ifs at hj with hle
  · set d' := d - Finsupp.single j k
    have hbound := hP d' hj
    have hmod_eq : ∀ i : Fin n, d' i % t = d i % t := by
      intro i
      by_cases hij : i = j
      · subst hij
        have hd' : d' i = d i - k := by simp [d']
        rw [hd']
        obtain ⟨m, rfl⟩ := hk
        have hsub : d i = (d i - t * m) + t * m := by omega
        conv_rhs => rw [hsub]
        rw [Nat.add_mul_mod_self_left]
      · have hd' : d' i = d i := by simp [d', Finsupp.single_eq_of_ne hij]
        rw [hd']
    have hrc_eq : ∀ c : Fin t,
        Finset.univ.filter (fun i : Fin n => d' i % t = c.val) =
        Finset.univ.filter (fun i : Fin n => d i % t = c.val) := by
      intro c; ext i; simp [hmod_eq i]
    have hsum_div : ∑ i : Fin n, d i / t = (∑ i : Fin n, d' i / t) + k / t := by
      have h1 : ∑ i : Fin n, d i / t =
          d j / t + ∑ i ∈ Finset.univ.erase j, d i / t :=
        (Finset.add_sum_erase Finset.univ (fun i : Fin n => d i / t) (Finset.mem_univ j)).symm
      have h2 : ∑ i : Fin n, d' i / t =
          d' j / t + ∑ i ∈ Finset.univ.erase j, d' i / t :=
        (Finset.add_sum_erase Finset.univ (fun i : Fin n => d' i / t) (Finset.mem_univ j)).symm
      have herase : ∑ i ∈ Finset.univ.erase j, d' i / t = ∑ i ∈ Finset.univ.erase j, d i / t := by
        apply Finset.sum_congr rfl
        intro i hi
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        simp [d', Finsupp.single_eq_of_ne hij]
      have hdj : d j / t = d' j / t + k / t := by
        have hd' : d' j = d j - k := by simp [d']
        obtain ⟨m, rfl⟩ := hk
        have hdj_eq : d j = d' j + t * m := by omega
        rw [hdj_eq, Nat.add_mul_div_left _ _ ht, Nat.mul_div_right _ ht]
      omega
    simp_rw [hrc_eq] at hbound
    omega
  · exact (hj rfl).elim

lemma coeff_ne_zero_bound_prod {n t : ℕ} (ht : 0 < t) {P : MvPolynomial (Fin n) ℤ}
    (hP : ∀ d : Fin n →₀ ℕ, coeff d P ≠ 0 →
      ∑ c : Fin t, ((Finset.univ.filter (fun i : Fin n => d i % t = c.val)).card).choose 2 ≤
        ∑ i : Fin n, d i / t)
    (m : Multiset ℕ) (hm : ∀ k ∈ m, t ∣ k) :
    ∀ d : Fin n →₀ ℕ, coeff d (P * (m.map (powerSumPoly n)).prod) ≠ 0 →
      (∑ c : Fin t, ((Finset.univ.filter (fun i : Fin n => d i % t = c.val)).card).choose 2) +
          (m.map (· / t)).sum ≤
        ∑ i : Fin n, d i / t := by
  induction m using Multiset.induction_on with
  | empty =>
    intro d hd
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, Multiset.sum_zero, add_zero] at hd ⊢
    exact hP d hd
  | cons k m ih =>
    have hk : t ∣ k := hm k (Multiset.mem_cons_self k m)
    have hm' : ∀ r ∈ m, t ∣ r := fun r hr => hm r (Multiset.mem_cons_of_mem hr)
    intro d hd
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] at hd ⊢
    have hmul : P * (powerSumPoly n k * (m.map (powerSumPoly n)).prod) =
        (P * (m.map (powerSumPoly n)).prod) * powerSumPoly n k := by ring
    rw [hmul] at hd
    have hstep := coeff_ne_zero_bound_step ht hk (ih hm') d hd
    omega

lemma chi_eq_zero_of_stanley {n : ℕ} (p q : Nat.Partition n) (hstan : stanley p q) :
    chi p q = 0 := by
  obtain ⟨t, ht, hlt⟩ := hstan
  by_contra hne
  set q_d := q.parts.filter (fun k => t ∣ k)
  set q_nd := q.parts.filter (fun k => ¬ (t ∣ k))
  have hq_split : q.parts = q_d + q_nd := (Multiset.filter_add_not (fun k => t ∣ k) q.parts).symm
  set F₀ : MvPolynomial (Fin n) ℤ := deltaPoly n * (q_nd.map (powerSumPoly n)).prod
  have hchi : chi p q =
      coeff (Finsupp.equivFunOnFinite.symm (beta p)) (F₀ * (q_d.map (powerSumPoly n)).prod) := by
    unfold chi
    dsimp only
    change coeff (Finsupp.equivFunOnFinite.symm (beta p))
      (deltaPoly n * (q.parts.map (powerSumPoly n)).prod) = _
    rw [hq_split, Multiset.map_add, Multiset.prod_add]
    congr 1
    simp only [F₀]
    ring
  rw [hchi] at hne
  have hF₀_alt : IsAlternating F₀ := isAlternating_mul_powerSum_prod q_nd
  have hF₀_bound : ∀ d : Fin n →₀ ℕ, coeff d F₀ ≠ 0 →
      ∑ c : Fin t, ((Finset.univ.filter (fun i : Fin n => d i % t = c.val)).card).choose 2 ≤
        ∑ i : Fin n, d i / t := by
    intro d hd
    apply sum_div_ge_of_injective ht
    intro i j hij
    by_contra hne_ij
    exact hd (coeff_eq_zero_of_isAlternating_of_eq hF₀_alt hne_ij hij)
  have hbound := coeff_ne_zero_bound_prod ht hF₀_bound q_d
    (fun k hk => (Multiset.mem_filter.mp hk).2) _ hne
  have hhook := hookCount_add_choose p ht
  have heq_beta : ∀ i : Fin n, (Finsupp.equivFunOnFinite.symm (beta p)) i = beta p i := by
    intro i; rfl
  simp_rw [heq_beta] at hbound
  have hle_hook : (q_d.map (· / t)).sum ≤ hookCount p t := by omega
  have hsum_mul : t * (q_d.map (· / t)).sum = q_d.sum := by
    have haux : ∀ (s : Multiset ℕ), (∀ k ∈ s, t ∣ k) → t * (s.map (· / t)).sum = s.sum := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        have ha := hs a (Multiset.mem_cons_self a s)
        have hs' : ∀ k ∈ s, t ∣ k := fun k hk => hs k (Multiset.mem_cons_of_mem hk)
        simp only [Multiset.map_cons, Multiset.sum_cons, mul_add]
        rw [Nat.mul_div_cancel' ha, ih hs']
    exact haux q_d (fun k hk => (Multiset.mem_filter.mp hk).2)
  have : q_d.sum ≤ t * hookCount p t := by
    rw [← hsum_mul]
    exact Nat.mul_le_mul_left t hle_hook
  omega

end StanleyCriterion

section SelfConjugateSignTwist

variable {n : ℕ}

def sortedVec (B : Finset ℕ) (hB : B.card = n) : Fin n → ℕ :=
  fun i => B.orderEmbOfFin hB (Fin.rev i)

lemma sortedVec_strictAnti (B : Finset ℕ) (hB : B.card = n) : StrictAnti (sortedVec B hB) := by
  intro i j hij
  unfold sortedVec
  exact (B.orderEmbOfFin hB).strictMono (Fin.rev_lt_rev.mpr hij)

lemma sortedVec_mem (B : Finset ℕ) (hB : B.card = n) (i : Fin n) : sortedVec B hB i ∈ B :=
  B.orderEmbOfFin_mem hB (Fin.rev i)

lemma image_sortedVec (B : Finset ℕ) (hB : B.card = n) :
    Finset.univ.image (sortedVec B hB) = B := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact sortedVec_mem B hB i
  · rw [Finset.card_image_of_injective _ (sortedVec_strictAnti B hB).injective, Finset.card_univ,
      Fintype.card_fin, hB]

lemma strictAnti_eq_sortedVec {f : Fin n → ℕ} (hf : StrictAnti f) {B : Finset ℕ}
    (hB : B.card = n) (himg : Finset.univ.image f = B) :
    f = sortedVec B hB := by
  have hmono : StrictMono (fun i : Fin n => f (Fin.rev i)) := fun i j hij =>
    hf (Fin.rev_lt_rev.mpr hij)
  let e : Fin n ↪o ℕ := OrderEmbedding.ofStrictMono (fun i => f (Fin.rev i)) hmono
  have hrange : ∀ i : Fin n, e i ∈ B := by
    intro i
    rw [← himg]
    exact Finset.mem_image_of_mem f (Finset.mem_univ _)
  have heq : (e : Fin n → ℕ) = B.orderEmbOfFin hB :=
    Finset.orderEmbOfFin_unique hB hrange e.strictMono
  funext i
  have := congrFun heq (Fin.rev i)
  simpa [e, sortedVec, Fin.rev_rev] using this

noncomputable def expOf (B : Finset ℕ) (hB : B.card = n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (sortedVec B hB)

lemma expOf_apply (B : Finset ℕ) (hB : B.card = n) (i : Fin n) :
    expOf B hB i = sortedVec B hB i := rfl

noncomputable def val (n : ℕ) (B : Finset ℕ) (m : Multiset ℕ) : ℤ :=
  if hB : B.card = n then
    coeff (expOf B hB) (deltaPoly n * (m.map (powerSumPoly n)).prod)
  else 0

lemma coeff_alternating_bubble {G : MvPolynomial (Fin n) ℤ} (hG : IsAlternating G)
    {B' : Finset ℕ} (hB' : B'.card = n) :
    ∀ (s : ℕ) (a : Fin n) (d : Fin n →₀ ℕ),
      Function.Injective d →
      Finset.univ.image d = B' →
      (∀ u v : Fin n, u < v → u ≠ a → v ≠ a → d v < d u) →
      (∀ u : Fin n, u < a → d a < d u) →
      (Finset.univ.filter (fun v : Fin n => a < v ∧ d a < d v)).card = s →
      coeff d G = (-1 : ℤ) ^ s * coeff (expOf B' hB') G := by
  intro s
  induction s with
  | zero =>
    intro a d hinj himg hanti hleft hs
    have hstrict : StrictAnti (fun i : Fin n => d i) := by
      intro u v huv
      by_cases hua : u = a
      · subst hua
        have hnot : ¬ d u < d v := by
          intro hlt
          have hmem : v ∈ Finset.univ.filter (fun v : Fin n => u < v ∧ d u < d v) := by
            simp [huv, hlt]
          have hpos := Finset.card_pos.mpr ⟨v, hmem⟩
          omega
        have hne : d v ≠ d u := fun h => ne_of_gt huv (hinj h)
        change d v < d u
        omega
      · by_cases hva : v = a
        · subst hva
          exact hleft u huv
        · exact hanti u v huv hua hva
    have hd_eq : (fun i : Fin n => d i) = sortedVec B' hB' :=
      strictAnti_eq_sortedVec hstrict hB' himg
    have hde : d = expOf B' hB' := by
      ext i
      exact congrFun hd_eq i
    rw [hde, pow_zero, one_mul]
  | succ s ih =>
    intro a d hinj himg hanti hleft hs
    have hne_empty : (Finset.univ.filter (fun v : Fin n => a < v ∧ d a < d v)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := hne_empty
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₀
    have ha_lt : a.val + 1 < n := by
      have hv0_lt := v₀.isLt
      have hav : a.val < v₀.val := hv₀.1
      omega
    let a' : Fin n := ⟨a.val + 1, ha_lt⟩
    have haa' : a < a' := by simp [a', Fin.lt_def]
    have hne_aa' : a ≠ a' := ne_of_lt haa'
    have hda_lt_da' : d a < d a' := by
      have ha'v₀ : a' ≤ v₀ := by
        change a.val + 1 ≤ v₀.val
        have hav : a.val < v₀.val := hv₀.1
        omega
      rcases eq_or_lt_of_le ha'v₀ with rfl | hlt
      · exact hv₀.2
      · have := hanti a' v₀ hlt hne_aa'.symm (ne_of_gt hv₀.1)
        omega
    set τ := Equiv.swap a a'
    set d₁ := Finsupp.mapDomain τ d
    have hd₁_apply : ∀ u : Fin n, d₁ u = d (τ u) := by
      intro u
      change (Finsupp.mapDomain τ d) u = d (τ u)
      rw [Finsupp.mapDomain_equiv_apply]
      simp [τ]
    have hd₁_a : d₁ a = d a' := by rw [hd₁_apply]; simp [τ]
    have hd₁_a' : d₁ a' = d a := by rw [hd₁_apply]; simp [τ]
    have hd₁_other : ∀ u : Fin n, u ≠ a → u ≠ a' → d₁ u = d u := by
      intro u hua hua'
      rw [hd₁_apply, Equiv.swap_apply_of_ne_of_ne hua hua']
    have hcoeff_swap : coeff d G = -coeff d₁ G := by
      have h1 : coeff d₁ (rename τ G) = coeff d G := coeff_rename_perm τ G d
      rw [hG τ, Equiv.Perm.sign_swap hne_aa'] at h1
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, coeff_neg] at h1
      omega
    have hinj₁ : Function.Injective d₁ := by
      intro u v huv
      rw [hd₁_apply, hd₁_apply] at huv
      exact τ.injective (hinj huv)
    have himg₁ : Finset.univ.image d₁ = B' := by
      rw [← himg]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨τ u, (hd₁_apply u).symm⟩
      · rintro ⟨u, rfl⟩
        exact ⟨τ u, by rw [hd₁_apply]; simp [τ]⟩
    have hanti₁ : ∀ u v : Fin n, u < v → u ≠ a' → v ≠ a' → d₁ v < d₁ u := by
      intro u v huv hua' hva'
      by_cases hua : u = a
      · subst hua
        have ha'v : a' < v := by
          change u.val + 1 < v.val
          have huv' : u.val < v.val := huv
          have hne' : v.val ≠ u.val + 1 := fun h => hva' (Fin.ext h)
          omega
        rw [hd₁_a, hd₁_other v (ne_of_gt huv) hva']
        exact hanti a' v ha'v hne_aa'.symm (ne_of_gt huv)
      · by_cases hva : v = a
        · subst hva
          have hua'_lt : u < a' := lt_trans huv haa'
          rw [hd₁_a, hd₁_other u hua hua']
          exact hanti u a' hua'_lt hua hne_aa'.symm
        · rw [hd₁_other u hua hua', hd₁_other v hva hva']
          exact hanti u v huv hua hva
    have hleft₁ : ∀ u : Fin n, u < a' → d₁ a' < d₁ u := by
      intro u hua'
      rw [hd₁_a']
      by_cases hua : u = a
      · subst hua; rw [hd₁_a]; exact hda_lt_da'
      · have hua_lt : u < a := by
          change u.val < a.val
          have h1 : u.val < a.val + 1 := hua'
          have h2 : u.val ≠ a.val := fun h => hua (Fin.ext h)
          omega
        rw [hd₁_other u hua (ne_of_lt hua')]
        exact hleft u hua_lt
    have hs₁ : (Finset.univ.filter (fun v : Fin n => a' < v ∧ d₁ a' < d₁ v)).card = s := by
      have hfilt_eq : Finset.univ.filter (fun v : Fin n => a < v ∧ d a < d v) =
          insert a' (Finset.univ.filter (fun v : Fin n => a' < v ∧ d₁ a' < d₁ v)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hav, hdv⟩
          by_cases hva' : v = a'
          · exact Or.inl hva'
          · right
            have ha'v : a' < v := by
              change a.val + 1 < v.val
              have h1 : a.val < v.val := hav
              have h2 : v.val ≠ a.val + 1 := fun h => hva' (Fin.ext h)
              omega
            rw [hd₁_a', hd₁_other v (ne_of_gt hav) hva']
            exact ⟨ha'v, hdv⟩
        · rintro (rfl | ⟨ha'v, hdv⟩)
          · exact ⟨haa', hda_lt_da'⟩
          · have hav : a < v := lt_trans haa' ha'v
            rw [hd₁_a', hd₁_other v (ne_of_gt hav) (ne_of_gt ha'v)] at hdv
            exact ⟨hav, hdv⟩
      have ha'_not : a' ∉ Finset.univ.filter (fun v : Fin n => a' < v ∧ d₁ a' < d₁ v) := by
        simp
      rw [hfilt_eq, Finset.card_insert_of_notMem ha'_not] at hs
      omega
    rw [hcoeff_swap, ih a' d₁ hinj₁ himg₁ hanti₁ hleft₁ hs₁, pow_succ]
    ring

lemma val_cons {n : ℕ} {B : Finset ℕ} (hB : B.card = n) {k : ℕ} (hk : 0 < k) (m : Multiset ℕ) :
    val n B (k ::ₘ m) =
      ∑ b ∈ B.filter (fun b => k ≤ b ∧ b - k ∉ B),
        (-1 : ℤ) ^ (B.filter (fun x => b - k < x ∧ x < b)).card *
          val n (insert (b - k) (B.erase b)) m := by
  unfold val
  rw [dif_pos hB]
  set G : MvPolynomial (Fin n) ℤ := deltaPoly n * (m.map (powerSumPoly n)).prod
  have hG_alt : IsAlternating G := isAlternating_mul_powerSum_prod m
  have hprod : deltaPoly n * ((k ::ₘ m).map (powerSumPoly n)).prod =
      ∑ i : Fin n, G * X i ^ k := by
    simp only [Multiset.map_cons, Multiset.prod_cons, G, powerSumPoly]
    rw [← mul_assoc, mul_comm (deltaPoly n) (∑ i : Fin n, X i ^ k), mul_assoc,
      mul_comm (∑ i : Fin n, X i ^ k), Finset.mul_sum]
  rw [hprod, coeff_sum]
  have hterm : ∀ i : Fin n,
      coeff (expOf B hB) (G * X i ^ k) =
        if k ≤ sortedVec B hB i ∧ sortedVec B hB i - k ∉ B then
          (-1 : ℤ) ^ (B.filter (fun x => sortedVec B hB i - k < x ∧ x < sortedVec B hB i)).card *
            val n (insert (sortedVec B hB i - k) (B.erase (sortedVec B hB i))) m
        else 0 := by
    intro i
    set b := sortedVec B hB i
    rw [coeff_mul_X_pow]
    change (if k ≤ b then coeff (expOf B hB - Finsupp.single i k) G else 0) = _
    by_cases hkb : k ≤ b
    · rw [if_pos hkb]
      set d' := expOf B hB - Finsupp.single i k
      have hd'_i : d' i = b - k := by simp [d', expOf_apply, b]
      have hd'_ne : ∀ u : Fin n, u ≠ i → d' u = sortedVec B hB u := by
        intro u hui
        simp [d', expOf_apply, Finsupp.single_eq_of_ne hui]
      by_cases hmem : b - k ∈ B
      · rw [if_neg (by tauto)]
        rw [← image_sortedVec B hB, Finset.mem_image] at hmem
        obtain ⟨j, _, hj⟩ := hmem
        have hij : i ≠ j := by
          intro h
          subst h
          have : b - k = b := hj.symm
          omega
        exact coeff_eq_zero_of_isAlternating_of_eq hG_alt hij (by rw [hd'_i, hd'_ne j hij.symm, hj])
      · rw [if_pos ⟨hkb, hmem⟩]
        set B' := insert (b - k) (B.erase b)
        have hb_mem : b ∈ B := sortedVec_mem B hB i
        have hbk_not_erase : b - k ∉ B.erase b := fun h => hmem (Finset.mem_of_mem_erase h)
        have hB'_card : B'.card = n := by
          rw [Finset.card_insert_of_notMem hbk_not_erase, Finset.card_erase_of_mem hb_mem, hB]
          have : 0 < B.card := Finset.card_pos.mpr ⟨b, hb_mem⟩
          omega
        unfold val
        rw [dif_pos hB'_card]
        have hinj : Function.Injective d' := by
          intro u v huv
          by_cases hui : u = i
          · subst hui
            by_cases hvi : v = u
            · exact hvi.symm
            · exfalso
              rw [hd'_i, hd'_ne v hvi] at huv
              exact hmem (huv ▸ sortedVec_mem B hB v)
          · by_cases hvi : v = i
            · subst hvi
              exfalso
              rw [hd'_ne u hui, hd'_i] at huv
              exact hmem (huv.symm ▸ sortedVec_mem B hB u)
            · rw [hd'_ne u hui, hd'_ne v hvi] at huv
              exact (sortedVec_strictAnti B hB).injective huv
        have himg : Finset.univ.image d' = B' := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, B', Finset.mem_insert,
            Finset.mem_erase]
          constructor
          · rintro ⟨u, rfl⟩
            by_cases hui : u = i
            · subst hui; left; exact hd'_i
            · right
              rw [hd'_ne u hui]
              exact ⟨fun h => hui ((sortedVec_strictAnti B hB).injective h), sortedVec_mem B hB u⟩
          · rintro (rfl | ⟨hxb, hxB⟩)
            · exact ⟨i, hd'_i⟩
            · rw [← image_sortedVec B hB, Finset.mem_image] at hxB
              obtain ⟨u, _, rfl⟩ := hxB
              have hui : u ≠ i := fun h => hxb (by subst h; rfl)
              exact ⟨u, hd'_ne u hui⟩
        have hanti : ∀ u v : Fin n, u < v → u ≠ i → v ≠ i → d' v < d' u := by
          intro u v huv hui hvi
          rw [hd'_ne u hui, hd'_ne v hvi]
          exact sortedVec_strictAnti B hB huv
        have hleft : ∀ u : Fin n, u < i → d' i < d' u := by
          intro u hui
          rw [hd'_i, hd'_ne u (ne_of_lt hui)]
          have : b < sortedVec B hB u := sortedVec_strictAnti B hB hui
          omega
        have hs : (Finset.univ.filter (fun v : Fin n => i < v ∧ d' i < d' v)).card =
            (B.filter (fun x => b - k < x ∧ x < b)).card := by
          apply Finset.card_bij (fun v _ => sortedVec B hB v)
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            rw [hd'_i, hd'_ne v (ne_of_gt hv.1)] at hv
            exact ⟨sortedVec_mem B hB v, hv.2, sortedVec_strictAnti B hB hv.1⟩
          · intro v₁ _ v₂ _ h
            exact (sortedVec_strictAnti B hB).injective h
          · intro x hx
            simp only [Finset.mem_filter] at hx
            have hxB := hx.1
            rw [← image_sortedVec B hB, Finset.mem_image] at hxB
            obtain ⟨v, _, rfl⟩ := hxB
            have hiv : i < v := by
              by_contra hle
              have hvi : v ≤ i := not_lt.mp hle
              have : b ≤ sortedVec B hB v := (sortedVec_strictAnti B hB).antitone hvi
              omega
            refine ⟨v, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hd'_i, hd'_ne v (ne_of_gt hiv)]
            exact ⟨hiv, hx.2.1⟩
        exact coeff_alternating_bubble hG_alt hB'_card _ i d' hinj himg hanti hleft hs
    · rw [if_neg hkb, if_neg (by tauto)]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun i _ => sortedVec B hB i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨sortedVec_mem B hB i, hi⟩
  · intro i₁ _ i₂ _ h
    exact (sortedVec_strictAnti B hB).injective h
  · intro b hb
    simp only [Finset.mem_filter] at hb
    have hbB := hb.1
    rw [← image_sortedVec B hB, Finset.mem_image] at hbB
    obtain ⟨i, _, rfl⟩ := hbB
    exact ⟨i, by simp [hb.2], rfl⟩
  · intro i _
    rfl

lemma val_zero {n : ℕ} {B : Finset ℕ} (hB : B.card = n) :
    val n B 0 = if B = Finset.range n then val n (Finset.range n) 0 else 0 := by
  by_cases hEq : B = Finset.range n
  · subst hEq; simp
  · rw [if_neg hEq]
    unfold val
    rw [dif_pos hB]
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one]
    rw [deltaPoly_eq_sign_mul_vandermonde, coeff_smul, smul_eq_mul]
    suffices h : coeff (expOf B hB)
        (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) ℤ)).det = 0 by
      rw [h, mul_zero]
    rw [Matrix.det_apply]
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro σ _
    rw [coeff_smul]
    suffices hterm : coeff (expOf B hB)
        (∏ i : Fin n, (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) ℤ)) (σ i) i) = 0 by
      rw [hterm, smul_zero]
    have hprod_eq : (∏ i : Fin n, (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) ℤ)) (σ i) i) =
        monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin n => (σ⁻¹ i).val)) 1 := by
      have hrew : (∏ i : Fin n, (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) ℤ)) (σ i) i) =
          ∏ i : Fin n, (X (σ i) : MvPolynomial (Fin n) ℤ) ^ i.val := by
        apply Finset.prod_congr rfl
        intro i _; rfl
      rw [hrew]
      have hreidx : (∏ i : Fin n, (X (σ i) : MvPolynomial (Fin n) ℤ) ^ i.val) =
          ∏ j : Fin n, (X j : MvPolynomial (Fin n) ℤ) ^ (σ⁻¹ j).val := by
        refine Fintype.prod_equiv σ _ _ ?_
        intro i; simp
      rw [hreidx]
      have hXpow : ∀ j : Fin n, (X j : MvPolynomial (Fin n) ℤ) ^ (σ⁻¹ j).val =
          monomial (Finsupp.single j (σ⁻¹ j).val) 1 := by
        intro j
        rw [X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp_rw [hXpow]
      have hprod_mon : ∀ (s : Finset (Fin n)) (f : Fin n → Fin n →₀ ℕ),
          ∏ j ∈ s, (monomial (f j) (1 : ℤ)) = monomial (∑ j ∈ s, f j) 1 := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [monomial_zero']
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul, one_mul]
      rw [hprod_mon]
      have hexp_eq : (∑ j : Fin n, Finsupp.single j (σ⁻¹ j).val) =
          Finsupp.equivFunOnFinite.symm (fun i : Fin n => (σ⁻¹ i).val) := by
        ext j
        rw [Finsupp.finsetSum_apply]
        simp [Finsupp.single_apply]
      rw [hexp_eq]
    rw [hprod_eq, coeff_monomial]
    rw [if_neg]
    intro heq
    apply hEq
    rw [← image_sortedVec B hB]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : (expOf B hB) i = (σ⁻¹ i).val := by
        rw [← heq]; rfl
      rw [expOf_apply] at hi
      rw [hi]
      exact (σ⁻¹ i).isLt
    · intro hx
      refine ⟨σ ⟨x, hx⟩, ?_⟩
      have hi : (expOf B hB) (σ ⟨x, hx⟩) = (σ⁻¹ (σ ⟨x, hx⟩)).val := by
        rw [← heq]; rfl
      rw [expOf_apply] at hi
      simpa using hi

def conjSet (n : ℕ) (B : Finset ℕ) : Finset ℕ :=
  ((Finset.range (2 * n)) \ B).image (fun x => 2 * n - 1 - x)

lemma mem_conjSet {n : ℕ} {B : Finset ℕ} {y : ℕ} :
    y ∈ conjSet n B ↔ y < 2 * n ∧ 2 * n - 1 - y ∉ B := by
  unfold conjSet
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_range]
  constructor
  · rintro ⟨x, ⟨hxlt, hxnot⟩, rfl⟩
    have h1 : 2 * n - 1 - x < 2 * n := by omega
    have h2 : 2 * n - 1 - (2 * n - 1 - x) = x := by omega
    rw [h2]
    exact ⟨h1, hxnot⟩
  · rintro ⟨hylt, hynot⟩
    exact ⟨2 * n - 1 - y, ⟨by omega, hynot⟩, by omega⟩

lemma conjSet_subset (n : ℕ) (B : Finset ℕ) : conjSet n B ⊆ Finset.range (2 * n) := by
  intro y hy
  rw [Finset.mem_range]
  exact (mem_conjSet.mp hy).1

lemma conjSet_card {n : ℕ} {B : Finset ℕ} (hsub : B ⊆ Finset.range (2 * n)) (hB : B.card = n) :
    (conjSet n B).card = n := by
  unfold conjSet
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range, hB]
    omega
  · intro x hx y hy h
    dsimp only at h
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_range] at hx hy
    omega

lemma conjSet_conjSet {n : ℕ} {B : Finset ℕ} (hsub : B ⊆ Finset.range (2 * n)) :
    conjSet n (conjSet n B) = B := by
  ext y
  rw [mem_conjSet, mem_conjSet]
  constructor
  · rintro ⟨hylt, hnot⟩
    by_contra hyB
    apply hnot
    exact ⟨by omega, by simpa [show 2 * n - 1 - (2 * n - 1 - y) = y by omega] using hyB⟩
  · intro hyB
    have hylt : y < 2 * n := Finset.mem_range.mp (hsub hyB)
    refine ⟨hylt, ?_⟩
    rintro ⟨_, hnot⟩
    exact hnot (by simpa [show 2 * n - 1 - (2 * n - 1 - y) = y by omega] using hyB)

lemma conjSet_range (n : ℕ) : conjSet n (Finset.range n) = Finset.range n := by
  ext y
  rw [mem_conjSet, Finset.mem_range, Finset.mem_range]
  omega

lemma conjSet_eq_range_iff {n : ℕ} {B : Finset ℕ} (hsub : B ⊆ Finset.range (2 * n)) :
    conjSet n B = Finset.range n ↔ B = Finset.range n := by
  constructor
  · intro h
    rw [← conjSet_conjSet hsub, h, conjSet_range]
  · intro h
    rw [h, conjSet_range]

lemma val_conjSet {n : ℕ} (m : Multiset ℕ) (hm : ∀ k ∈ m, 0 < k) :
    ∀ (B : Finset ℕ), B ⊆ Finset.range (2 * n) → B.card = n →
      val n (conjSet n B) m = (-1 : ℤ) ^ (m.sum - m.card) * val n B m := by
  induction m using Multiset.induction_on with
  | empty =>
    intro B hsub hB
    simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_self, pow_zero, one_mul]
    rw [val_zero (conjSet_card hsub hB), val_zero hB]
    simp only [conjSet_eq_range_iff hsub]
  | cons k m ih =>
    have hk : 0 < k := hm k (Multiset.mem_cons_self k m)
    have hm' : ∀ r ∈ m, 0 < r := fun r hr => hm r (Multiset.mem_cons_of_mem hr)
    have hcard_le_sum : m.card ≤ m.sum := by
      have haux : ∀ s : Multiset ℕ, (∀ r ∈ s, 0 < r) → s.card ≤ s.sum := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ihs =>
          have ha := hs a (Multiset.mem_cons_self a s)
          have := ihs (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
          simp only [Multiset.card_cons, Multiset.sum_cons]
          omega
      exact haux m hm'
    intro B hsub hB
    have hBstar_card : (conjSet n B).card = n := conjSet_card hsub hB
    rw [val_cons hBstar_card hk m, val_cons hB hk m, Finset.mul_sum]
    have hexp : (k ::ₘ m).sum - (k ::ₘ m).card = (k - 1) + (m.sum - m.card) := by
      simp only [Multiset.sum_cons, Multiset.card_cons]
      omega
    rw [hexp]
    apply Finset.sum_bij (fun a _ => 2 * n - 1 - (a - k))
    · intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      obtain ⟨ha_mem, hka, hak_not⟩ := ha
      rw [mem_conjSet] at ha_mem hak_not
      have ha_lt : a < 2 * n := ha_mem.1
      have h1 : 2 * n - 1 - (a - k) ∈ B := by
        by_contra hnot
        exact hak_not ⟨by omega, hnot⟩
      have h2 : k ≤ 2 * n - 1 - (a - k) := by omega
      have h3 : 2 * n - 1 - (a - k) - k ∉ B := by
        have : 2 * n - 1 - (a - k) - k = 2 * n - 1 - a := by omega
        rw [this]
        exact ha_mem.2
      exact ⟨h1, h2, h3⟩
    · intro a₁ ha₁ a₂ ha₂ h
      simp only [Finset.mem_filter] at ha₁ ha₂
      have h1 := (mem_conjSet.mp ha₁.1).1
      have h2 := (mem_conjSet.mp ha₂.1).1
      have hk1 := ha₁.2.1
      have hk2 := ha₂.2.1
      omega
    · intro b hb
      simp only [Finset.mem_filter] at hb
      obtain ⟨hb_mem, hkb, hbk_not⟩ := hb
      have hb_lt : b < 2 * n := Finset.mem_range.mp (hsub hb_mem)
      let a := 2 * n - 1 - (b - k)
      refine ⟨a, ?_, by omega⟩
      simp only [Finset.mem_filter]
      refine ⟨?_, by omega, ?_⟩
      · rw [mem_conjSet]
        exact ⟨by omega, by simpa [a, show 2 * n - 1 - (2 * n - 1 - (b - k)) = b - k by omega] using hbk_not⟩
      · rw [mem_conjSet]
        rintro ⟨_, hnot⟩
        exact hnot (by simpa [a, show 2 * n - 1 - (2 * n - 1 - (b - k) - k) = b by omega] using hb_mem)
    · intro a ha
      simp only [Finset.mem_filter] at ha
      obtain ⟨ha_mem, hka, hak_not⟩ := ha
      have ha_lt : a < 2 * n := (mem_conjSet.mp ha_mem).1
      have ha_notB : 2 * n - 1 - a ∉ B := (mem_conjSet.mp ha_mem).2
      set b := 2 * n - 1 - (a - k)
      have hb_mem : b ∈ B := by
        by_contra hnot
        exact hak_not (mem_conjSet.mpr ⟨by omega, hnot⟩)
      have hbk_eq : b - k = 2 * n - 1 - a := by omega
      have hbk_notB : b - k ∉ B := hbk_eq ▸ ha_notB
      set B' := insert (b - k) (B.erase b)
      have hB'_sub : B' ⊆ Finset.range (2 * n) := by
        intro x hx
        simp only [B', Finset.mem_insert, Finset.mem_erase] at hx
        rcases hx with rfl | ⟨_, hxB⟩
        · rw [Finset.mem_range]; omega
        · exact hsub hxB
      have hB'_card : B'.card = n := by
        have hnot : b - k ∉ B.erase b := fun h => hbk_notB (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hb_mem, hB]
        have : 0 < B.card := Finset.card_pos.mpr ⟨b, hb_mem⟩
        omega
      have hconj_eq : insert (a - k) ((conjSet n B).erase a) = conjSet n B' := by
        ext y
        simp only [Finset.mem_insert, Finset.mem_erase, mem_conjSet, B']
        constructor
        · rintro (rfl | ⟨hya, hylt, hynot⟩)
          · refine ⟨by omega, ?_⟩
            rintro (h1 | ⟨h2, _⟩)
            · omega
            · exact h2 (by omega)
          · refine ⟨hylt, ?_⟩
            rintro (h1 | ⟨_, h2⟩)
            · exact hya (by omega)
            · exact hynot h2
        · rintro ⟨hylt, hynot⟩
          by_cases hyak : y = a - k
          · exact Or.inl hyak
          · right
            refine ⟨?_, hylt, ?_⟩
            · intro hya
              apply hynot
              left; omega
            · intro hyB
              apply hynot
              right
              exact ⟨by omega, hyB⟩
      rw [hconj_eq, ih hm' B' hB'_sub hB'_card]
      have hsign_sum :
          ((conjSet n B).filter (fun y => a - k < y ∧ y < a)).card +
          (B.filter (fun x => b - k < x ∧ x < b)).card = k - 1 := by
        have hbij : ((conjSet n B).filter (fun y => a - k < y ∧ y < a)).card =
            ((Finset.Ioo (b - k) b).filter (fun x => x ∉ B)).card := by
          apply Finset.card_bij (fun y _ => 2 * n - 1 - y)
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_Ioo, mem_conjSet] at hy ⊢
            exact ⟨⟨by omega, by omega⟩, hy.1.2⟩
          · intro y₁ hy₁ y₂ hy₂ h
            simp only [Finset.mem_filter, mem_conjSet] at hy₁ hy₂
            have h1 := hy₁.1.1
            have h2 := hy₂.1.1
            omega
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_Ioo] at hx
            refine ⟨2 * n - 1 - x, ?_, by omega⟩
            simp only [Finset.mem_filter, mem_conjSet]
            refine ⟨⟨by omega, ?_⟩, by omega, by omega⟩
            simpa [show 2 * n - 1 - (2 * n - 1 - x) = x by omega] using hx.2
        have hB_filt : B.filter (fun x => b - k < x ∧ x < b) =
            (Finset.Ioo (b - k) b).filter (fun x => x ∈ B) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_Ioo]
          tauto
        rw [hbij, hB_filt, Nat.add_comm, Finset.card_filter_add_card_filter_not, Nat.card_Ioo]
        omega
      have hpow_rel :
          (-1 : ℤ) ^ ((conjSet n B).filter (fun y => a - k < y ∧ y < a)).card =
          (-1 : ℤ) ^ (k - 1) * (-1 : ℤ) ^ (B.filter (fun x => b - k < x ∧ x < b)).card := by
        have hmul : (-1 : ℤ) ^ ((conjSet n B).filter (fun y => a - k < y ∧ y < a)).card *
            (-1 : ℤ) ^ (B.filter (fun x => b - k < x ∧ x < b)).card = (-1 : ℤ) ^ (k - 1) := by
          rw [← pow_add, hsign_sum]
        calc (-1 : ℤ) ^ ((conjSet n B).filter (fun y => a - k < y ∧ y < a)).card
            = ((-1 : ℤ) ^ ((conjSet n B).filter (fun y => a - k < y ∧ y < a)).card *
                (-1 : ℤ) ^ (B.filter (fun x => b - k < x ∧ x < b)).card) *
                (-1 : ℤ) ^ (B.filter (fun x => b - k < x ∧ x < b)).card := by
              rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]
              simp
          _ = (-1 : ℤ) ^ (k - 1) * (-1 : ℤ) ^ (B.filter (fun x => b - k < x ∧ x < b)).card := by
              rw [hmul]
      rw [hpow_rel, pow_add]
      ring

lemma conjSet_beta_eq_self {n : ℕ} (p : Nat.Partition n)
    (hself : ∀ i : Fin n, row p i.val = col p i.val) :
    conjSet n (Finset.univ.image (beta p)) = Finset.univ.image (beta p) := by
  set B := Finset.univ.image (beta p)
  have hB_sub : B ⊆ Finset.range (2 * n) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact Finset.mem_range.mpr (beta_lt_two_mul p i)
  have hB_card : B.card = n := by
    rw [Finset.card_image_of_injective _ (beta_injective p), Finset.card_univ, Fintype.card_fin]
  have hA_eq : Finset.univ.image (fun j : Fin n => alpha p j.val) = Finset.range (2 * n) \ B := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, _, rfl⟩ := hx
      rw [Finset.mem_sdiff, Finset.mem_range]
      refine ⟨alpha_lt_two_mul p j, ?_⟩
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨k, _, hk⟩ := hmem
      exact alpha_ne_beta p j.val k hk.symm
    · have hinj : Function.Injective (fun j : Fin n => alpha p j.val) := fun j₁ j₂ h =>
        Fin.ext ((alpha_strictMono p).injective h)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        Finset.card_sdiff, Finset.inter_eq_left.mpr hB_sub, Finset.card_range, hB_card]
      omega
  unfold conjSet
  rw [← hA_eq, Finset.image_image]
  congr 1
  funext j
  change 2 * n - 1 - (j.val + n - col p j.val) = row p j.val + (n - 1 - j.val)
  have hcol := col_le_n p j.val
  have hj := j.isLt
  have hs := hself j
  omega

lemma chi_eq_zero_of_selfConj_odd {n : ℕ} (p q : Nat.Partition n)
    (hself : ∀ i : Fin n, row p i.val = col p i.val) (hodd : Odd (n - q.parts.card)) :
    chi p q = 0 := by
  set B := Finset.univ.image (beta p)
  have hB_sub : B ⊆ Finset.range (2 * n) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact Finset.mem_range.mpr (beta_lt_two_mul p i)
  have hB_card : B.card = n := by
    rw [Finset.card_image_of_injective _ (beta_injective p), Finset.card_univ, Fintype.card_fin]
  have hval_eq : val n B q.parts = chi p q := by
    unfold val chi
    rw [dif_pos hB_card]
    have hsort : beta p = sortedVec B hB_card :=
      strictAnti_eq_sortedVec (beta_strictAnti p) hB_card rfl
    have hexp : expOf B hB_card = Finsupp.equivFunOnFinite.symm (beta p) := by
      ext i
      exact (congrFun hsort i).symm
    rw [hexp]
    rfl
  have hconj := val_conjSet (n := n) q.parts (fun k hk => q.parts_pos hk) B hB_sub hB_card
  rw [conjSet_beta_eq_self p hself, hval_eq, q.parts_sum, hodd.neg_one_pow] at hconj
  omega

end SelfConjugateSignTwist

end OMA.Mo511288H2

theorem OMA.solution : OMA.R_mo_511288_R1.H2 := by
  intro n p q _ hdet
  rcases hdet with hstan | ⟨hself, hodd⟩
  · exact OMA.Mo511288H2.chi_eq_zero_of_stanley p q hstan
  · exact OMA.Mo511288H2.chi_eq_zero_of_selfConj_odd p q hself hodd

