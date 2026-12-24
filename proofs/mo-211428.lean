import OMAStatements.S_mo_211428
import Mathlib

namespace MO211428

universe u

/-- Weight assigned to a finite sequence `t : List ℕ`. -/
noncomputable def listWeight (t : List ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (t.length + 3)

lemma listWeight_pos (t : List ℕ) : 0 < listWeight t := by
  unfold listWeight
  positivity

lemma listWeight_lt_one (t : List ℕ) : listWeight t < 1 := by
  unfold listWeight
  have h1 : (2 : ℝ)⁻¹ < 1 := by norm_num
  have h0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := by norm_num
  have hpow : (2 : ℝ)⁻¹ ^ (t.length + 3) ≤ (2 : ℝ)⁻¹ ^ 1 :=
    pow_le_pow_of_le_one h0 h1.le (by omega)
  linarith

lemma one_sub_listWeight_pos (t : List ℕ) : 0 < 1 - listWeight t :=
  sub_pos.mpr (listWeight_lt_one t)

lemma one_sub_listWeight_le_one (t : List ℕ) : 1 - listWeight t ≤ 1 := by
  linarith [listWeight_pos t]

/-- Closed-form independent-union probability of a finite set of prefixes. -/
noncomputable def muFin (T : Finset (List ℕ)) : ℝ :=
  1 - ∏ t ∈ T, (1 - listWeight t)

lemma prod_one_sub_pos (T : Finset (List ℕ)) :
    0 < ∏ t ∈ T, (1 - listWeight t) :=
  Finset.prod_pos fun t _ => one_sub_listWeight_pos t

lemma prod_one_sub_le_one (T : Finset (List ℕ)) :
    ∏ t ∈ T, (1 - listWeight t) ≤ 1 :=
  Finset.prod_le_one (fun t _ => (one_sub_listWeight_pos t).le)
    (fun t _ => one_sub_listWeight_le_one t)

lemma muFin_nonneg (T : Finset (List ℕ)) : 0 ≤ muFin T := by
  unfold muFin
  linarith [prod_one_sub_le_one T]

lemma muFin_lt_one (T : Finset (List ℕ)) : muFin T < 1 := by
  unfold muFin
  linarith [prod_one_sub_pos T]

lemma muFin_empty : muFin ∅ = 0 := by
  simp [muFin]

lemma muFin_mono {T₁ T₂ : Finset (List ℕ)} (h : T₁ ⊆ T₂) :
    muFin T₁ ≤ muFin T₂ := by
  unfold muFin
  have hsplit : T₁ ∪ (T₂ \ T₁) = T₂ := Finset.union_sdiff_of_subset h
  have hdisj : Disjoint T₁ (T₂ \ T₁) := Finset.disjoint_sdiff
  have hprod : ∏ t ∈ T₂, (1 - listWeight t) =
      (∏ t ∈ T₁, (1 - listWeight t)) * (∏ t ∈ T₂ \ T₁, (1 - listWeight t)) := by
    conv_lhs => rw [← hsplit]
    rw [Finset.prod_union hdisj]
  rw [hprod]
  have ha : 0 < ∏ t ∈ T₁, (1 - listWeight t) := prod_one_sub_pos T₁
  have hb : ∏ t ∈ T₂ \ T₁, (1 - listWeight t) ≤ 1 := prod_one_sub_le_one (T₂ \ T₁)
  nlinarith

lemma muFin_union_le (T₁ T₂ : Finset (List ℕ)) :
    muFin (T₁ ∪ T₂) ≤ muFin T₁ + muFin (T₂ \ T₁) := by
  unfold muFin
  have hsplit : T₁ ∪ T₂ = T₁ ∪ (T₂ \ T₁) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint T₁ (T₂ \ T₁) := Finset.disjoint_sdiff
  rw [hsplit, Finset.prod_union hdisj]
  have ha0 : 0 ≤ ∏ t ∈ T₁, (1 - listWeight t) := (prod_one_sub_pos T₁).le
  have ha1 : ∏ t ∈ T₁, (1 - listWeight t) ≤ 1 := prod_one_sub_le_one T₁
  have hb0 : 0 ≤ ∏ t ∈ T₂ \ T₁, (1 - listWeight t) := (prod_one_sub_pos (T₂ \ T₁)).le
  have hb1 : ∏ t ∈ T₂ \ T₁, (1 - listWeight t) ≤ 1 := prod_one_sub_le_one (T₂ \ T₁)
  nlinarith

lemma muFin_le_sum (T : Finset (List ℕ)) :
    muFin T ≤ ∑ t ∈ T, listWeight t := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [muFin]
  | @insert a s ha ih =>
    unfold muFin at ih ⊢
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hw0 : 0 ≤ listWeight a := (listWeight_pos a).le
    have hw1 : listWeight a < 1 := listWeight_lt_one a
    have hp0 : 0 ≤ ∏ t ∈ s, (1 - listWeight t) := (prod_one_sub_pos s).le
    have hp1 : ∏ t ∈ s, (1 - listWeight t) ≤ 1 := prod_one_sub_le_one s
    nlinarith

/-- Length-`m` prefix of `y : ℕ → ℕ`. -/
def pref (y : ℕ → ℕ) (m : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin m => y i)

lemma pref_length (y : ℕ → ℕ) (m : ℕ) : (pref y m).length = m := by
  simp [pref]

lemma pref_getElem (y : ℕ → ℕ) (m j : ℕ) (hj : j < (pref y m).length) :
    (pref y m)[j] = y j := by
  simp [pref]

/-- Finite set of all prefixes of length `< M` of sequences in `F`. -/
noncomputable def prefSet (F : Finset (ℕ → ℕ)) (M : ℕ) : Finset (List ℕ) :=
  letI := Classical.decEq (ℕ → ℕ)
  F.biUnion (fun y => (Finset.range M).image (fun m => pref y m))

lemma mem_prefSet {F : Finset (ℕ → ℕ)} {M : ℕ} {t : List ℕ} :
    t ∈ prefSet F M ↔ ∃ y ∈ F, ∃ m < M, pref y m = t := by
  classical
  simp [prefSet]

lemma prefSet_mono_left {F₁ F₂ : Finset (ℕ → ℕ)} (h : F₁ ⊆ F₂) (M : ℕ) :
    prefSet F₁ M ⊆ prefSet F₂ M := by
  intro t ht
  rw [mem_prefSet] at ht ⊢
  rcases ht with ⟨y, hy, m, hm, rfl⟩
  exact ⟨y, h hy, m, hm, rfl⟩

lemma prefSet_mono_right (F : Finset (ℕ → ℕ)) {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    prefSet F M₁ ⊆ prefSet F M₂ := by
  intro t ht
  rw [mem_prefSet] at ht ⊢
  rcases ht with ⟨y, hy, m, hm, rfl⟩
  exact ⟨y, hy, m, lt_of_lt_of_le hm h, rfl⟩

lemma prefSet_union (F₁ F₂ : Finset (ℕ → ℕ)) (M : ℕ) :
    letI := Classical.decEq (ℕ → ℕ)
    prefSet (F₁ ∪ F₂) M = prefSet F₁ M ∪ prefSet F₂ M := by
  classical
  ext t
  simp only [mem_prefSet, Finset.mem_union]
  constructor
  · rintro ⟨y, hy | hy, m, hm, rfl⟩
    · left; exact ⟨y, hy, m, hm, rfl⟩
    · right; exact ⟨y, hy, m, hm, rfl⟩
  · rintro (⟨y, hy, m, hm, rfl⟩ | ⟨y, hy, m, hm, rfl⟩)
    · exact ⟨y, Or.inl hy, m, hm, rfl⟩
    · exact ⟨y, Or.inr hy, m, hm, rfl⟩

/-- Asymptotic union probability of a finite set of Baire sequences. -/
noncomputable def muSet (F : Finset (ℕ → ℕ)) : ℝ :=
  ⨆ M : ℕ, muFin (prefSet F M)

lemma bddAbove_muFin_prefSet (F : Finset (ℕ → ℕ)) :
    BddAbove (Set.range fun M : ℕ => muFin (prefSet F M)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨M, rfl⟩
  exact (muFin_lt_one _).le

lemma muFin_prefSet_le_muSet (F : Finset (ℕ → ℕ)) (M : ℕ) :
    muFin (prefSet F M) ≤ muSet F :=
  le_ciSup (bddAbove_muFin_prefSet F) M

lemma muSet_le_of_forall {F : Finset (ℕ → ℕ)} {c : ℝ}
    (h : ∀ M : ℕ, muFin (prefSet F M) ≤ c) : muSet F ≤ c :=
  ciSup_le h

lemma muSet_mono {F₁ F₂ : Finset (ℕ → ℕ)} (h : F₁ ⊆ F₂) :
    muSet F₁ ≤ muSet F₂ :=
  muSet_le_of_forall fun M =>
    (muFin_mono (prefSet_mono_left h M)).trans (muFin_prefSet_le_muSet F₂ M)

lemma muSet_empty_lt : muSet ∅ < 1 / 2 := by
  have h0 : muSet ∅ ≤ 0 := muSet_le_of_forall fun M => by
    have : prefSet ∅ M = ∅ := by
      ext t; simp [mem_prefSet]
    rw [this, muFin_empty]
  linarith

lemma geom_half_sum_le (k M : ℕ) :
    ∑ m ∈ Finset.Ico k M, (2 : ℝ)⁻¹ ^ (m + 3) ≤ (2 : ℝ)⁻¹ ^ (k + 2) := by
  induction M with
  | zero =>
    simp only [Finset.Ico_eq_empty_of_le (Nat.zero_le k), Finset.sum_empty]
    positivity
  | succ M ih =>
    by_cases hle : k ≤ M
    · have hge : ∀ n : ℕ, ∑ m ∈ Finset.Ico k (k + n), (2 : ℝ)⁻¹ ^ (m + 3) =
          (2 : ℝ)⁻¹ ^ (k + 2) - (2 : ℝ)⁻¹ ^ (k + n + 2) := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          have hIco : Finset.Ico k (k + (n + 1)) = insert (k + n) (Finset.Ico k (k + n)) := by
            ext x
            simp only [Finset.mem_Ico, Finset.mem_insert]
            omega
          have hnotmem : k + n ∉ Finset.Ico k (k + n) := by simp
          rw [hIco, Finset.sum_insert hnotmem, ihn]
          have hpow : (2 : ℝ)⁻¹ ^ (k + n + 2) =
              (2 : ℝ)⁻¹ ^ (k + n + 3) + (2 : ℝ)⁻¹ ^ (k + n + 3) := by
            have : (2 : ℝ)⁻¹ ^ (k + n + 3) = (2 : ℝ)⁻¹ ^ (k + n + 2) * (2 : ℝ)⁻¹ := by
              rw [show k + n + 3 = (k + n + 2) + 1 by omega, pow_succ]
            linarith
          have heq : k + (n + 1) + 2 = k + n + 3 := by omega
          rw [heq]
          linarith
      have hdiff : M + 1 = k + (M + 1 - k) := by omega
      rw [hdiff, hge (M + 1 - k)]
      have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + (M + 1 - k) + 2) := by positivity
      linarith
    · have hemp : Finset.Ico k (M + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      positivity

lemma muSet_singleton_lt (y : ℕ → ℕ) : muSet {y} < 1 / 2 := by
  have hle : muSet {y} ≤ 1 / 4 := by
    refine muSet_le_of_forall fun M => ?_
    calc
      muFin (prefSet {y} M) ≤ ∑ t ∈ prefSet {y} M, listWeight t := muFin_le_sum _
      _ ≤ ∑ m ∈ Finset.range M, listWeight (pref y m) := by
        have hsub : prefSet {y} M ⊆ (Finset.range M).image (fun m => pref y m) := by
          intro t ht
          rw [mem_prefSet] at ht
          rcases ht with ⟨z, hz, m, hm, rfl⟩
          rw [Finset.mem_singleton] at hz
          subst hz
          exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ =>
          (listWeight_pos t).le).trans
          (Finset.sum_image_le_of_nonneg fun m _ => (listWeight_pos _).le)
      _ = ∑ m ∈ Finset.Ico 0 M, (2 : ℝ)⁻¹ ^ (m + 3) := by
        rw [Nat.Ico_zero_eq_range]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [listWeight, pref_length]
      _ ≤ (2 : ℝ)⁻¹ ^ (0 + 2) := geom_half_sum_le 0 M
      _ = 1 / 4 := by norm_num
  linarith

/-- Base-universe Gaifman poset: finite sets of Baire sequences with `muSet F < 1/2`. -/
def GaifmanPoset0 : Type :=
  { F : Finset (ℕ → ℕ) // muSet F < 1 / 2 }

/-- Universe-polymorphic Gaifman poset. -/
abbrev GaifmanPoset : Type u :=
  ULift.{u} GaifmanPoset0

instance : PartialOrder GaifmanPoset.{u} where
  le p q := q.down.1 ⊆ p.down.1
  le_refl p := Finset.Subset.refl p.down.1
  le_trans _ _ _ h1 h2 := Finset.Subset.trans h2 h1
  le_antisymm p q h1 h2 := by
    cases p with
    | up p0 =>
      cases q with
      | up q0 =>
        congr 1
        exact Subtype.ext (Finset.Subset.antisymm h2 h1)

noncomputable def singletonPoset (y : ℕ → ℕ) : GaifmanPoset.{u} :=
  ULift.up ⟨{y}, muSet_singleton_lt y⟩

noncomputable def emptyPoset : GaifmanPoset.{u} :=
  ULift.up ⟨∅, muSet_empty_lt⟩

lemma gaifmanPoset_tail_bound (F : Finset (ℕ → ℕ)) (k M : ℕ) :
    ∑ t ∈ prefSet F M \ prefSet F k, listWeight t ≤
      (F.card : ℝ) * (2 : ℝ)⁻¹ ^ (k + 2) := by
  classical
  have hsub : prefSet F M \ prefSet F k ⊆
      F.biUnion (fun y => (Finset.Ico k M).image (fun m => pref y m)) := by
    intro t ht
    rw [Finset.mem_sdiff, mem_prefSet, mem_prefSet] at ht
    rcases ht.1 with ⟨y, hy, m, hm, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr ⟨m, ?_, rfl⟩⟩
    rw [Finset.mem_Ico]
    refine ⟨?_, hm⟩
    by_contra hlt
    push Not at hlt
    exact ht.2 ⟨y, hy, m, hlt, rfl⟩
  have hbi : ∑ t ∈ F.biUnion (fun y => (Finset.Ico k M).image (fun m => pref y m)),
        listWeight t ≤
      ∑ y ∈ F, ∑ t ∈ (Finset.Ico k M).image (fun m => pref y m), listWeight t := by
    clear hsub
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion : ∑ t ∈ ((Finset.Ico k M).image (fun m => pref a m)) ∪
            s.biUnion (fun y => (Finset.Ico k M).image (fun m => pref y m)), listWeight t ≤
          (∑ t ∈ (Finset.Ico k M).image (fun m => pref a m), listWeight t) +
          (∑ t ∈ s.biUnion (fun y => (Finset.Ico k M).image (fun m => pref y m)), listWeight t) := by
        have h1 := Finset.sum_union_inter
          (s₁ := (Finset.Ico k M).image (fun m => pref a m))
          (s₂ := s.biUnion (fun y => (Finset.Ico k M).image (fun m => pref y m)))
          (f := listWeight)
        have h2 : 0 ≤ ∑ t ∈ ((Finset.Ico k M).image (fun m => pref a m)) ∩
            s.biUnion (fun y => (Finset.Ico k M).image (fun m => pref y m)), listWeight t :=
          Finset.sum_nonneg fun t _ => (listWeight_pos t).le
        linarith
      linarith
  calc
    ∑ t ∈ prefSet F M \ prefSet F k, listWeight t
        ≤ ∑ t ∈ F.biUnion (fun y => (Finset.Ico k M).image (fun m => pref y m)),
            listWeight t :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => (listWeight_pos t).le
    _ ≤ ∑ y ∈ F, ∑ t ∈ (Finset.Ico k M).image (fun m => pref y m), listWeight t := hbi
    _ ≤ ∑ y ∈ F, ∑ m ∈ Finset.Ico k M, listWeight (pref y m) := by
          refine Finset.sum_le_sum fun y _ => ?_
          exact Finset.sum_image_le_of_nonneg fun m _ => (listWeight_pos _).le
    _ ≤ ∑ _y ∈ F, (2 : ℝ)⁻¹ ^ (k + 2) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have heq : ∑ m ∈ Finset.Ico k M, listWeight (pref y m) =
              ∑ m ∈ Finset.Ico k M, (2 : ℝ)⁻¹ ^ (m + 3) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp [listWeight, pref_length]
          rw [heq]
          exact geom_half_sum_le k M
    _ = (F.card : ℝ) * (2 : ℝ)⁻¹ ^ (k + 2) := by
          simp

/-- Every pairwise incompatible family in `GaifmanPoset` is countable (CCC). -/
theorem gaifmanPoset_ccc (A : Set GaifmanPoset.{u})
    (hA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ ∃ r : GaifmanPoset.{u}, r ≤ p ∧ r ≤ q) :
    A.Countable := by
  classical
  by_contra hunc
  let A₀ : Set GaifmanPoset0 := ULift.up ⁻¹' A
  have hunc0 : ¬ A₀.Countable := by
    intro hc
    have himg : A = ULift.up '' A₀ := by
      ext p
      cases p
      simp [A₀]
    rw [himg] at hunc
    exact hunc (hc.image ULift.up)
  let piece : ℕ × ℕ → Set GaifmanPoset0 := fun rd =>
    { p ∈ A₀ | p.1.card = rd.2 ∧ muSet p.1 < 1 / 2 - 1 / ((rd.1 : ℝ) + 1) }
  have hcov : A₀ ⊆ ⋃ rd : ℕ × ℕ, piece rd := by
    intro p hp
    have hpos : 0 < 1 / 2 - muSet p.1 := sub_pos.mpr p.2
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hpos
    refine Set.mem_iUnion.mpr ⟨(r, p.1.card), hp, rfl, ?_⟩
    linarith
  have hex : ∃ rd : ℕ × ℕ, ¬ (piece rd).Countable := by
    by_contra hall
    push Not at hall
    exact hunc0 ((Set.countable_iUnion hall).mono hcov)
  rcases hex with ⟨⟨r, d⟩, hSunc⟩
  let S : Set GaifmanPoset0 := piece (r, d)
  have hk_ex : ∃ k : ℕ, (d : ℝ) * (2 : ℝ)⁻¹ ^ (k + 2) < 1 / ((r : ℝ) + 1) := by
    refine ⟨d * (r + 1), ?_⟩
    have hpos_r : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hpow : (d : ℝ) * ((r : ℝ) + 1) < (2 : ℝ) ^ (d * (r + 1) + 2) := by
      have hnat : d * (r + 1) < 2 ^ (d * (r + 1) + 2) := by
        have h1 : d * (r + 1) < 2 ^ (d * (r + 1)) := Nat.lt_two_pow_self
        have h2 : 2 ^ (d * (r + 1)) ≤ 2 ^ (d * (r + 1) + 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact_mod_cast hnat
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (d * (r + 1) + 2) := by positivity
    rw [inv_pow, lt_div_iff₀ hpos_r]
    have hmul : (d : ℝ) * ((2 : ℝ) ^ (d * (r + 1) + 2))⁻¹ * ((r : ℝ) + 1) =
        ((d : ℝ) * ((r : ℝ) + 1)) / (2 : ℝ) ^ (d * (r + 1) + 2) := by ring
    rw [hmul, div_lt_one hpow_pos]
    exact hpow
  rcases hk_ex with ⟨k, hk⟩
  let φ : S → Finset (List ℕ) := fun p => prefSet p.1.1 k
  have hnotinj : ¬ Function.Injective φ := by
    intro hinj
    have : Countable S := hinj.countable
    exact hSunc (Set.countable_coe_iff.mp this)
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨⟨p, hpS⟩, ⟨q, hqS⟩, hφeq, hpq⟩
  have hne : p ≠ q := fun h => hpq (Subtype.ext h)
  have hpref_eq : prefSet p.1 k = prefSet q.1 k := hφeq
  have hunion_lt : muSet (p.1 ∪ q.1) < 1 / 2 := by
    have hle : muSet (p.1 ∪ q.1) ≤ muSet p.1 + (d : ℝ) * (2 : ℝ)⁻¹ ^ (k + 2) := by
      refine muSet_le_of_forall fun M => ?_
      rw [prefSet_union]
      by_cases hMk : M ≤ k
      · have hsub : prefSet p.1 M ∪ prefSet q.1 M ⊆ prefSet p.1 k := by
          refine Finset.union_subset (prefSet_mono_right p.1 hMk) ?_
          rw [hpref_eq]
          exact prefSet_mono_right q.1 hMk
        have hnonneg : 0 ≤ (d : ℝ) * (2 : ℝ)⁻¹ ^ (k + 2) := by positivity
        exact ((muFin_mono hsub).trans (muFin_prefSet_le_muSet p.1 k)).trans (by linarith)
      · have hkM : k ≤ M := by omega
        have hsdiff_sub : prefSet q.1 M \ prefSet p.1 M ⊆ prefSet q.1 M \ prefSet q.1 k := by
          intro t ht
          rw [Finset.mem_sdiff] at ht ⊢
          refine ⟨ht.1, fun htk => ht.2 ?_⟩
          rw [← hpref_eq] at htk
          exact prefSet_mono_right p.1 hkM htk
        calc
          muFin (prefSet p.1 M ∪ prefSet q.1 M)
              ≤ muFin (prefSet p.1 M) + muFin (prefSet q.1 M \ prefSet p.1 M) :=
                muFin_union_le _ _
          _ ≤ muSet p.1 + muFin (prefSet q.1 M \ prefSet q.1 k) := by
                gcongr
                · exact muFin_prefSet_le_muSet p.1 M
                · exact muFin_mono hsdiff_sub
          _ ≤ muSet p.1 + ∑ t ∈ prefSet q.1 M \ prefSet q.1 k, listWeight t := by
                gcongr
                exact muFin_le_sum _
          _ ≤ muSet p.1 + (q.1.card : ℝ) * (2 : ℝ)⁻¹ ^ (k + 2) := by
                gcongr
                exact gaifmanPoset_tail_bound q.1 k M
          _ = muSet p.1 + (d : ℝ) * (2 : ℝ)⁻¹ ^ (k + 2) := by
                rw [hqS.2.1]
    have hp_lt : muSet p.1 < 1 / 2 - 1 / ((r : ℝ) + 1) := hpS.2.2
    linarith
  let lb : GaifmanPoset.{u} := ULift.up ⟨p.1 ∪ q.1, hunion_lt⟩
  have hne' : (ULift.up p : GaifmanPoset.{u}) ≠ ULift.up q := fun h =>
    hne (congrArg ULift.down h)
  exact hA (ULift.up p) hpS.1 (ULift.up q) hqS.1 hne'
    ⟨lb, Finset.subset_union_left, Finset.subset_union_right⟩

/-- Elementary Baire category on `ℕ → ℕ`: some `Y n` is dense above some prefix `s`. -/
lemma baire_nat_seq (Y : ℕ → Set (ℕ → ℕ)) (hcov : ⋃ n, Y n = Set.univ) :
    ∃ n : ℕ, ∃ s : List ℕ, ∀ t : List ℕ, s <+: t → ∃ y ∈ Y n, pref y t.length = t := by
  by_contra hall
  push Not at hall
  have hstep : ∀ n : ℕ, ∀ s : List ℕ,
      ∃ t : List ℕ, s <+: t ∧ s.length < t.length ∧
        ∀ y ∈ Y n, pref y t.length ≠ t := by
    intro n s
    obtain ⟨t0, ht0_pre, ht0_avoid⟩ := hall n s
    refine ⟨t0 ++ [0], ht0_pre.trans (List.prefix_append t0 [0]), ?_, ?_⟩
    · have hlen := ht0_pre.length_le
      simp only [List.length_append, List.length_singleton]
      omega
    · intro y hy heq
      apply ht0_avoid y hy
      have htake : (pref y (t0 ++ [0]).length).take t0.length = pref y t0.length := by
        apply List.ext_getElem
        · simp [pref_length]
        · intro j hj1 hj2
          rw [List.getElem_take, pref_getElem, pref_getElem]
      rw [← htake, heq]
      simp
  let seq : ℕ → List ℕ := Nat.rec [] fun n prev => Classical.choose (hstep n prev)
  have hseq_pre : ∀ n : ℕ, seq n <+: seq (n + 1) := fun n =>
    (Classical.choose_spec (hstep n (seq n))).1
  have hseq_lt : ∀ n : ℕ, (seq n).length < (seq (n + 1)).length := fun n =>
    (Classical.choose_spec (hstep n (seq n))).2.1
  have hseq_avoid : ∀ n : ℕ, ∀ y ∈ Y n, pref y (seq (n + 1)).length ≠ seq (n + 1) := fun n =>
    (Classical.choose_spec (hstep n (seq n))).2.2
  have hseq_mono : ∀ m n : ℕ, m ≤ n → seq m <+: seq n := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (hseq_pre _)
  have hseq_len : ∀ n : ℕ, n ≤ (seq n).length := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hseq_lt n
      omega
  let y : ℕ → ℕ := fun j => (seq (j + 1))[j]'(by have := hseq_len (j + 1); omega)
  have hy_pref : ∀ n : ℕ, pref y (seq n).length = seq n := by
    intro n
    apply List.ext_getElem
    · simp [pref_length]
    · intro j hj1 hj2
      rw [pref_getElem]
      change (seq (j + 1))[j]'_ = (seq n)[j]'hj2
      by_cases hjn : j + 1 ≤ n
      · exact (hseq_mono (j + 1) n hjn).getElem (by have := hseq_len (j + 1); omega)
      · have hnj : n ≤ j + 1 := by omega
        exact ((hseq_mono n (j + 1) hnj).getElem hj2).symm
  have hy_mem : y ∈ ⋃ n, Y n := by
    rw [hcov]
    trivial
  rcases Set.mem_iUnion.mp hy_mem with ⟨n, hyn⟩
  exact hseq_avoid n y hyn (hy_pref (n + 1))

lemma bernoulli_one_sub_pow_le (M : ℕ) (hM : 0 < M) :
    (1 - (M : ℝ)⁻¹) ^ (2 * M) ≤ 1 / 3 := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1p : (0 : ℝ) < 1 + (M : ℝ)⁻¹ := by positivity
  have hstep : 1 - (M : ℝ)⁻¹ ≤ (1 + (M : ℝ)⁻¹)⁻¹ := by
    rw [show (1 + (M : ℝ)⁻¹)⁻¹ = 1 / (1 + (M : ℝ)⁻¹) from (one_div _).symm, le_div_iff₀ h1p]
    have hsq : (0 : ℝ) ≤ ((M : ℝ)⁻¹) ^ 2 := sq_nonneg _
    nlinarith
  have hnonneg : (0 : ℝ) ≤ 1 - (M : ℝ)⁻¹ := by
    have : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM)
    linarith
  have hpow1 : (1 - (M : ℝ)⁻¹) ^ (2 * M) ≤ ((1 + (M : ℝ)⁻¹)⁻¹) ^ (2 * M) :=
    pow_le_pow_left₀ hnonneg hstep (2 * M)
  have h0 : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
  have hbern : 1 + (2 * M : ℕ) * (M : ℝ)⁻¹ ≤ (1 + (M : ℝ)⁻¹) ^ (2 * M) :=
    one_add_mul_le_pow (by linarith) (2 * M)
  have hthree : (3 : ℝ) ≤ (1 + (M : ℝ)⁻¹) ^ (2 * M) := by
    have hcalc : (1 : ℝ) + ((2 * M : ℕ) : ℝ) * (M : ℝ)⁻¹ = 3 := by
      push_cast
      field_simp [hMp.ne']
      ring
    linarith
  have hpow2 : ((1 + (M : ℝ)⁻¹)⁻¹) ^ (2 * M) ≤ 1 / 3 := by
    rw [inv_pow, one_div]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 3) hthree
  exact hpow1.trans hpow2

/-- No countable cover of `ℕ → ℕ` can satisfy Kelley's intersection-number bound. -/
theorem gaifmanPoset_no_kelley_cover (Y : ℕ → Set (ℕ → ℕ)) (hcov : ⋃ n, Y n = Set.univ) :
    ∃ n : ℕ, ∃ N : ℕ, ∃ f : Fin N → (ℕ → ℕ),
      (∀ i, f i ∈ Y n) ∧
      Function.Injective f ∧
      ∀ G : Finset (Fin N), N ≤ G.card * (n + 1) →
        ¬ ∃ q : GaifmanPoset.{u}, ∀ i ∈ G, q ≤ singletonPoset (f i) := by
  classical
  obtain ⟨n, s, hdense⟩ := baire_nat_seq Y hcov
  let k : ℕ := s.length
  let M : ℕ := 2 ^ (k + 4)
  let N : ℕ := (n + 1) * (2 * M)
  have hchoice : ∀ i : Fin N, ∃ y ∈ Y n, pref y (k + 1) = s ++ [i.1] := fun i => by
    obtain ⟨y, hy, hpref⟩ := hdense (s ++ [i.1]) (List.prefix_append s [i.1])
    have hlen : (s ++ [i.1]).length = k + 1 := by simp [k]
    rw [hlen] at hpref
    exact ⟨y, hy, hpref⟩
  let f : Fin N → (ℕ → ℕ) := fun i => Classical.choose (hchoice i)
  have hf_mem : ∀ i : Fin N, f i ∈ Y n := fun i => (Classical.choose_spec (hchoice i)).1
  have hf_pref : ∀ i : Fin N, pref (f i) (k + 1) = s ++ [i.1] := fun i =>
    (Classical.choose_spec (hchoice i)).2
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1 : s ++ [i.1] = s ++ [j.1] := by
      rw [← hf_pref i, hij, hf_pref j]
    have h2 := List.append_cancel_left h1
    have h3 : i.1 = j.1 := by simpa using h2
    exact Fin.ext h3
  refine ⟨n, N, f, hf_mem, hf_inj, ?_⟩
  intro G hG ⟨q, hq⟩
  have hGcard : 2 * M ≤ G.card := by
    have h1 : (n + 1) * (2 * M) ≤ (n + 1) * G.card := by
      simpa [N, Nat.mul_comm] using hG
    exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos n)
  let S_G : Finset (List ℕ) := G.image (fun i : Fin N => s ++ [i.1])
  have hS_G_sub : S_G ⊆ prefSet q.down.1 (k + 2) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
    rw [mem_prefSet]
    have hfi_mem : f i ∈ q.down.1 := by
      have hsub : ({f i} : Finset (ℕ → ℕ)) ⊆ q.down.1 := hq i hi
      exact hsub (Finset.mem_singleton_self _)
    exact ⟨f i, hfi_mem, k + 1, by omega, hf_pref i⟩
  have hS_G_card : S_G.card = G.card := by
    refine Finset.card_image_of_injective G ?_
    intro i j hij
    have h2 := List.append_cancel_left hij
    have h3 : i.1 = j.1 := by simpa using h2
    exact Fin.ext h3
  have hprod_eq : ∏ t ∈ S_G, (1 - listWeight t) = (1 - (M : ℝ)⁻¹) ^ G.card := by
    have hconst : ∀ t ∈ S_G, 1 - listWeight t = 1 - (M : ℝ)⁻¹ := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
      unfold listWeight
      have hlen : (s ++ [i.1]).length + 3 = k + 4 := by simp [k]
      rw [hlen, inv_pow]
      have hMcast : (M : ℝ) = (2 : ℝ) ^ (k + 4) := by
        simp [M]
      rw [hMcast]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hS_G_card]
  have hMpos : 0 < M := by positivity
  have hbase_le : 1 - (M : ℝ)⁻¹ ≤ 1 := by
    have : (0 : ℝ) < (M : ℝ)⁻¹ := by positivity
    linarith
  have hbase_nonneg : 0 ≤ 1 - (M : ℝ)⁻¹ := by
    have : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hMpos)
    linarith
  have hprod_le : ∏ t ∈ S_G, (1 - listWeight t) ≤ 1 / 3 := by
    rw [hprod_eq]
    exact (pow_le_pow_of_le_one hbase_nonneg hbase_le hGcard).trans
      (bernoulli_one_sub_pow_le M hMpos)
  have hmu_ge : 2 / 3 ≤ muSet q.down.1 := by
    have h1 : 2 / 3 ≤ muFin S_G := by
      unfold muFin
      linarith
    exact h1.trans ((muFin_mono hS_G_sub).trans (muFin_prefSet_le_muSet q.down.1 (k + 2)))
  linarith [q.down.2]

/-- A subset of `GaifmanPoset` is regular open if it is downward closed and equals its
double-dense closure. -/
def IsRegularOpen (U : Set GaifmanPoset.{u}) : Prop :=
  (∀ p ∈ U, ∀ q ≤ p, q ∈ U) ∧
  ∀ p : GaifmanPoset.{u}, (∀ q ≤ p, ∃ r ≤ q, r ∈ U) → p ∈ U

/-- Complete regular-open Boolean algebra of `GaifmanPoset.{u}`. -/
def RegOpen : Type u :=
  { U : Set GaifmanPoset.{u} // IsRegularOpen U }

def roBot : RegOpen.{u} :=
  ⟨∅, ⟨fun _ h => h.elim, fun p h => by
    obtain ⟨r, _, hr⟩ := h p le_rfl
    exact hr⟩⟩

def roTop : RegOpen.{u} :=
  ⟨Set.univ, ⟨fun _ _ _ _ => trivial, fun _ _ => trivial⟩⟩

def roLe (a b : RegOpen.{u}) : Prop :=
  a.1 ⊆ b.1

def roInf (a b : RegOpen.{u}) : RegOpen.{u} :=
  ⟨a.1 ∩ b.1, ⟨fun _ hp _ hqp => ⟨a.2.1 _ hp.1 _ hqp, b.2.1 _ hp.2 _ hqp⟩,
    fun p h => ⟨a.2.2 p fun q hq => by
      obtain ⟨r, hrq, hrm⟩ := h q hq
      exact ⟨r, hrq, hrm.1⟩,
    b.2.2 p fun q hq => by
      obtain ⟨r, hrq, hrm⟩ := h q hq
      exact ⟨r, hrq, hrm.2⟩⟩⟩⟩

def roCompl (a : RegOpen.{u}) : RegOpen.{u} :=
  ⟨{ p | ∀ q ≤ p, q ∉ a.1 },
    ⟨fun _ hp _ hqp r hrq => hp r (hrq.trans hqp),
     fun p h q hqp hqa => by
      obtain ⟨r, hrq, hrc⟩ := h q hqp
      exact hrc r le_rfl (a.2.1 q hqa r hrq)⟩⟩

def roSup (a b : RegOpen.{u}) : RegOpen.{u} :=
  roCompl (roInf (roCompl a) (roCompl b))

def roSInf (S : Set RegOpen.{u}) : RegOpen.{u} :=
  ⟨⋂ a ∈ S, a.1,
    ⟨fun p hp q hqp => Set.mem_iInter₂.mpr fun a ha =>
      a.2.1 p (Set.mem_iInter₂.mp hp a ha) q hqp,
     fun p h => Set.mem_iInter₂.mpr fun a ha => a.2.2 p fun q hqp => by
      obtain ⟨r, hrq, hrm⟩ := h q hqp
      exact ⟨r, hrq, Set.mem_iInter₂.mp hrm a ha⟩⟩⟩

def roSSup (S : Set RegOpen.{u}) : RegOpen.{u} :=
  roCompl (roSInf (roCompl '' S))

lemma roCompl_roCompl (a : RegOpen.{u}) : roCompl (roCompl a) = a := by
  apply Subtype.ext
  ext p
  constructor
  · intro hp
    apply a.2.2 p
    intro q hqp
    by_contra hnone
    push Not at hnone
    exact hp q hqp hnone
  · intro hp q hqp hqc
    exact hqc q le_rfl (a.2.1 p hp q hqp)

lemma roInf_comm (a b : RegOpen.{u}) : roInf a b = roInf b a :=
  Subtype.ext (Set.inter_comm a.1 b.1)

lemma roInf_assoc (a b c : RegOpen.{u}) : roInf (roInf a b) c = roInf a (roInf b c) :=
  Subtype.ext (Set.inter_assoc a.1 b.1 c.1)

lemma roInf_top (a : RegOpen.{u}) : roInf a roTop = a :=
  Subtype.ext (Set.inter_univ a.1)

lemma roInf_bot (a : RegOpen.{u}) : roInf a roBot = roBot :=
  Subtype.ext (Set.inter_empty a.1)

lemma roInf_compl (a : RegOpen.{u}) : roInf a (roCompl a) = roBot := by
  apply Subtype.ext
  ext p
  simp only [roInf, roCompl, roBot, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hpa hpc
  exact hpc p le_rfl hpa

lemma roLe_compl_of_inf_eq_bot {a b : RegOpen.{u}} (h : roInf a b = roBot) :
    roLe a (roCompl b) := by
  intro p hpa q hqp hqb
  have hmem : q ∈ (roInf a b).1 := ⟨a.2.1 p hpa q hqp, hqb⟩
  rw [h] at hmem
  exact hmem

lemma roCompl_antitone {a b : RegOpen.{u}} (h : roLe a b) : roLe (roCompl b) (roCompl a) :=
  fun _ hp q hqp hqa => hp q hqp (h hqa)

lemma roLe_roSSup {S : Set RegOpen.{u}} {a : RegOpen.{u}} (ha : a ∈ S) :
    roLe a (roSSup S) := by
  have h1 : roLe (roSInf (roCompl '' S)) (roCompl a) := fun p hp =>
    Set.mem_iInter₂.mp hp (roCompl a) ⟨a, ha, rfl⟩
  have h2 := roCompl_antitone h1
  rwa [roCompl_roCompl] at h2

lemma roSSup_le {S : Set RegOpen.{u}} {c : RegOpen.{u}} (hc : ∀ a ∈ S, roLe a c) :
    roLe (roSSup S) c := by
  have h1 : roLe (roCompl c) (roSInf (roCompl '' S)) := by
    intro p hp
    refine Set.mem_iInter₂.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    exact roCompl_antitone (hc a ha) hp
  have h2 := roCompl_antitone h1
  rwa [roCompl_roCompl] at h2

/-- Dense embedding of `GaifmanPoset` into `RegOpen`. -/
def roEmbed (p : GaifmanPoset.{u}) : RegOpen.{u} :=
  ⟨{ q | ∀ r ≤ q, ∃ s ≤ r, s ≤ p },
    ⟨fun _ hq _ hrq s hsr => hq s (hsr.trans hrq),
     fun q h r hrq => by
      obtain ⟨t, htr, ht⟩ := h r hrq
      obtain ⟨s, hst, hsp⟩ := ht t le_rfl
      exact ⟨s, hst.trans htr, hsp⟩⟩⟩

lemma mem_roEmbed_self (p : GaifmanPoset.{u}) : p ∈ (roEmbed p).1 :=
  fun r hrp => ⟨r, le_rfl, hrp⟩

lemma roEmbed_ne_bot (p : GaifmanPoset.{u}) : roEmbed p ≠ roBot := by
  intro h
  have hm := mem_roEmbed_self p
  rw [h] at hm
  exact hm

/-- Finite meet in `RegOpen` over a `Finset`. -/
def roFinInf {ι : Type*} (s : Finset ι) (f : ι → RegOpen.{u}) : RegOpen.{u} :=
  ⟨⋂ i ∈ s, (f i).1,
    ⟨fun p hp q hqp => Set.mem_iInter₂.mpr fun i hi =>
      (f i).2.1 p (Set.mem_iInter₂.mp hp i hi) q hqp,
     fun p h => Set.mem_iInter₂.mpr fun i hi => (f i).2.2 p fun q hqp => by
      obtain ⟨r, hrq, hrm⟩ := h q hqp
      exact ⟨r, hrq, Set.mem_iInter₂.mp hrm i hi⟩⟩⟩

lemma roFinInf_embed_nonempty {ι : Type*} (s : Finset ι) (f : ι → GaifmanPoset.{u})
    (h : roFinInf s (fun i => roEmbed (f i)) ≠ roBot) :
    ∃ q : GaifmanPoset.{u}, ∀ i ∈ s, q ≤ f i := by
  classical
  have hne : (roFinInf s (fun i => roEmbed (f i))).1.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact h (Subtype.ext hemp)
  rcases hne with ⟨p0, hp0⟩
  have hgen : ∀ (t : Finset ι) (p : GaifmanPoset.{u}),
      (∀ i ∈ t, p ∈ (roEmbed (f i)).1) → ∃ q ≤ p, ∀ i ∈ t, q ≤ f i := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro p _
      exact ⟨p, le_rfl, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
    | @insert a t ha ih =>
      intro p hp
      obtain ⟨q1, hq1p, hq1t⟩ := ih p fun i hi => hp i (Finset.mem_insert_of_mem hi)
      have hq1a : q1 ∈ (roEmbed (f a)).1 :=
        (roEmbed (f a)).2.1 p (hp a (Finset.mem_insert_self a t)) q1 hq1p
      obtain ⟨q2, hq2q1, hq2a⟩ := hq1a q1 le_rfl
      refine ⟨q2, hq2q1.trans hq1p, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hit
      · exact hq2a
      · exact hq2q1.trans (hq1t i hit)
  obtain ⟨q, _, hq⟩ := hgen s p0 fun i hi => Set.mem_iInter₂.mp hp0 i hi
  exact ⟨q, hq⟩

/-- Boolean algebra homomorphisms `RegOpen → Bool` (ultrafilters). -/
def IsUltraHom (x : RegOpen.{u} → Bool) : Prop :=
  x roBot = false ∧
  x roTop = true ∧
  (∀ a b : RegOpen.{u}, x (roInf a b) = (x a && x b)) ∧
  (∀ a : RegOpen.{u}, x (roCompl a) = !(x a))

/-- Stone space of `RegOpen.{u}`, staying in `Type u`. -/
abbrev StoneSpace : Type u :=
  { x : RegOpen.{u} → Bool // IsUltraHom x }

lemma isClosed_isUltraHom : IsClosed { x : RegOpen.{u} → Bool | IsUltraHom x } := by
  have h1 : IsClosed { x : RegOpen.{u} → Bool | x roBot = false } :=
    isClosed_eq (continuous_apply roBot) continuous_const
  have h2 : IsClosed { x : RegOpen.{u} → Bool | x roTop = true } :=
    isClosed_eq (continuous_apply roTop) continuous_const
  have h3 : IsClosed (⋂ a : RegOpen.{u}, ⋂ b : RegOpen.{u},
      { x : RegOpen.{u} → Bool | x (roInf a b) = (x a && x b) }) := by
    refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    have hcont : Continuous (fun x : RegOpen.{u} → Bool => x a && x b) := by
      change Continuous ((fun p : Bool × Bool => p.1 && p.2) ∘
        fun x : RegOpen.{u} → Bool => (x a, x b))
      exact continuous_of_discreteTopology.comp ((continuous_apply a).prodMk (continuous_apply b))
    exact isClosed_eq (continuous_apply (roInf a b)) hcont
  have h4 : IsClosed (⋂ a : RegOpen.{u},
      { x : RegOpen.{u} → Bool | x (roCompl a) = !(x a) }) := by
    refine isClosed_iInter fun a => ?_
    have hcont : Continuous (fun x : RegOpen.{u} → Bool => !(x a)) := by
      change Continuous ((fun b : Bool => !b) ∘ fun x : RegOpen.{u} → Bool => x a)
      exact continuous_of_discreteTopology.comp (continuous_apply a)
    exact isClosed_eq (continuous_apply (roCompl a)) hcont
  have heq : { x : RegOpen.{u} → Bool | IsUltraHom x } =
      { x | x roBot = false } ∩ { x | x roTop = true } ∩
      (⋂ a, ⋂ b, { x | x (roInf a b) = (x a && x b) }) ∩
      (⋂ a, { x | x (roCompl a) = !(x a) }) := by
    ext x
    simp [IsUltraHom, and_assoc]
  rw [heq]
  exact ((h1.inter h2).inter h3).inter h4

instance : CompactSpace StoneSpace.{u} :=
  isCompact_iff_compactSpace.mp isClosed_isUltraHom.isCompact

/-- Basic clopen set associated to `a : RegOpen`. -/
def stoneClopen (a : RegOpen.{u}) : Set StoneSpace.{u} :=
  { x : StoneSpace.{u} | x.1 a = true }

lemma isClopen_stoneClopen (a : RegOpen.{u}) : IsClopen (stoneClopen a) := by
  have hcont : Continuous (fun x : StoneSpace.{u} => x.1 a) :=
    (continuous_apply a).comp continuous_subtype_val
  have heq : stoneClopen a = (fun x : StoneSpace.{u} => x.1 a) ⁻¹' {true} := rfl
  rw [heq]
  exact ⟨(isClosed_discrete {true}).preimage hcont, (isOpen_discrete {true}).preimage hcont⟩

lemma stoneClopen_bot : stoneClopen (roBot.{u}) = ∅ := by
  ext x
  simp [stoneClopen, x.2.1]

lemma stoneClopen_top : stoneClopen (roTop.{u}) = Set.univ := by
  ext x
  simp [stoneClopen, x.2.2.1]

lemma stoneClopen_inf (a b : RegOpen.{u}) :
    stoneClopen (roInf a b) = stoneClopen a ∩ stoneClopen b := by
  ext x
  simp [stoneClopen, x.2.2.2.1]

lemma stoneClopen_compl (a : RegOpen.{u}) :
    stoneClopen (roCompl a) = (stoneClopen a)ᶜ := by
  ext x
  simp [stoneClopen, x.2.2.2.2]

lemma stoneClopen_mono {a b : RegOpen.{u}} (h : roLe a b) :
    stoneClopen a ⊆ stoneClopen b := by
  intro x hxa
  have hinf : roInf a b = a := Subtype.ext (Set.inter_eq_left.mpr h)
  have hx := x.2.2.2.1 a b
  rw [hinf, hxa] at hx
  simpa [stoneClopen] using hx.symm

lemma stoneClopen_finInf {ι : Type*} (s : Finset ι) (f : ι → RegOpen.{u}) :
    stoneClopen (roFinInf s f) = ⋂ i ∈ s, stoneClopen (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have htop : roFinInf ∅ f = roTop := Subtype.ext (by simp [roFinInf, roTop])
    rw [htop, stoneClopen_top]
    simp
  | @insert a t ha ih =>
    have hstep : roFinInf (insert a t) f = roInf (f a) (roFinInf t f) := by
      apply Subtype.ext
      ext p
      simp [roFinInf, roInf]
    rw [hstep, stoneClopen_inf, ih]
    ext x
    simp

/-- Existence of an ultrafilter containing any nonzero `a : RegOpen`. -/
theorem exists_stone_mem_of_ne_bot {a : RegOpen.{u}} (ha : a ≠ roBot) :
    ∃ x : StoneSpace.{u}, x ∈ stoneClopen a := by
  classical
  let IsProperFilter : Set (Set RegOpen.{u}) :=
    { F | roBot ∉ F ∧ roTop ∈ F ∧
      (∀ u v, u ∈ F → roLe u v → v ∈ F) ∧
      (∀ u v, u ∈ F → v ∈ F → roInf u v ∈ F) }
  let F0 : Set RegOpen.{u} := { b | roLe a b }
  have hF0 : F0 ∈ IsProperFilter := by
    refine ⟨?_, fun _ _ => trivial, fun _ _ hu huv => hu.trans huv,
      fun _ _ hu hv p hp => ⟨hu hp, hv hp⟩⟩
    intro hbot
    apply ha
    apply Subtype.ext
    exact Set.subset_empty_iff.mp hbot
  have hchain : ∀ c ⊆ IsProperFilter, IsChain (fun s t => s ⊆ t) c → c.Nonempty →
      ∃ ub ∈ IsProperFilter, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch ⟨s0, hs0⟩
    refine ⟨⋃ s ∈ c, s, ?_, fun s hs _ hx => Set.mem_biUnion hs hx⟩
    refine ⟨?_, Set.mem_biUnion hs0 (hc hs0).2.1, ?_, ?_⟩
    · intro hbot
      rcases Set.mem_iUnion₂.mp hbot with ⟨s, hs, hsb⟩
      exact (hc hs).1 hsb
    · intro u v hu huv
      rcases Set.mem_iUnion₂.mp hu with ⟨s, hs, hus⟩
      exact Set.mem_biUnion hs ((hc hs).2.2.1 u v hus huv)
    · intro u v hu hv
      rcases Set.mem_iUnion₂.mp hu with ⟨s1, hs1, hu1⟩
      rcases Set.mem_iUnion₂.mp hv with ⟨s2, hs2, hv2⟩
      rcases hch.total hs1 hs2 with h12 | h21
      · exact Set.mem_biUnion hs2 ((hc hs2).2.2.2 u v (h12 hu1) hv2)
      · exact Set.mem_biUnion hs1 ((hc hs1).2.2.2 u v hu1 (h21 hv2))
  obtain ⟨U, hF0U, hUmax⟩ := zorn_subset_nonempty IsProperFilter hchain F0 hF0
  have hUprop : U ∈ IsProperFilter := hUmax.prop
  have hcompl_or : ∀ c : RegOpen.{u}, c ∈ U ∨ roCompl c ∈ U := by
    intro c
    by_cases hc : c ∈ U
    · exact Or.inl hc
    · right
      let V : Set RegOpen.{u} := { d | ∃ u ∈ U, roLe (roInf u c) d }
      have hUV : U ⊆ V := fun u hu => ⟨u, hu, fun _ hp => hp.1⟩
      have hcV : c ∈ V := ⟨roTop, hUprop.2.1, fun _ hp => hp.2⟩
      have hbotV : roBot ∈ V := by
        by_contra hnotbot
        have hVprop : V ∈ IsProperFilter := by
          refine ⟨hnotbot, ⟨roTop, hUprop.2.1, fun _ _ => trivial⟩, ?_, ?_⟩
          · rintro d1 d2 ⟨u, hu, hle⟩ hd
            exact ⟨u, hu, hle.trans hd⟩
          · rintro d1 d2 ⟨u1, hu1, h1⟩ ⟨u2, hu2, h2⟩
            refine ⟨roInf u1 u2, hUprop.2.2.2 u1 u2 hu1 hu2, fun p hp => ?_⟩
            exact ⟨h1 ⟨hp.1.1, hp.2⟩, h2 ⟨hp.1.2, hp.2⟩⟩
        have hVU : V ⊆ U := hUmax.le_of_ge hVprop hUV
        exact hc (hVU hcV)
      rcases hbotV with ⟨u, hu, hubot⟩
      have hinfbot : roInf u c = roBot := Subtype.ext (Set.subset_empty_iff.mp hubot)
      exact hUprop.2.2.1 u (roCompl c) hu (roLe_compl_of_inf_eq_bot hinfbot)
  have hnot_both : ∀ c : RegOpen.{u}, ¬ (c ∈ U ∧ roCompl c ∈ U) := by
    intro c ⟨hc, hcc⟩
    have hbot := hUprop.2.2.2 c (roCompl c) hc hcc
    rw [roInf_compl] at hbot
    exact hUprop.1 hbot
  let xfun : RegOpen.{u} → Bool := fun c => decide (c ∈ U)
  have hx : IsUltraHom xfun := by
    refine ⟨by simp [xfun, hUprop.1], by simp [xfun, hUprop.2.1], ?_, ?_⟩
    · intro b1 b2
      simp only [xfun]
      by_cases h1 : b1 ∈ U <;> by_cases h2 : b2 ∈ U
      · simp [h1, h2, hUprop.2.2.2 b1 b2 h1 h2]
      · have hnot : roInf b1 b2 ∉ U := fun h => h2 (hUprop.2.2.1 _ _ h fun _ hp => hp.2)
        simp [h1, h2, hnot]
      · have hnot : roInf b1 b2 ∉ U := fun h => h1 (hUprop.2.2.1 _ _ h fun _ hp => hp.1)
        simp [h1, h2, hnot]
      · have hnot : roInf b1 b2 ∉ U := fun h => h1 (hUprop.2.2.1 _ _ h fun _ hp => hp.1)
        simp [h1, h2, hnot]
    · intro c
      simp only [xfun]
      rcases hcompl_or c with hc | hcc
      · have hnc : roCompl c ∉ U := fun h => hnot_both c ⟨hc, h⟩
        simp [hc, hnc]
      · have hnc : c ∉ U := fun h => hnot_both c ⟨h, hcc⟩
        simp [hnc, hcc]
  refine ⟨⟨xfun, hx⟩, ?_⟩
  have haU : a ∈ U := hF0U (fun _ hp => hp)
  change decide (a ∈ U) = true
  simp [haU]

instance : Nonempty StoneSpace.{u} := by
  obtain ⟨x, _⟩ := exists_stone_mem_of_ne_bot (roEmbed_ne_bot (emptyPoset.{u}))
  exact ⟨x⟩

/-- Every open neighborhood in `StoneSpace` contains a basic clopen `stoneClopen a`. -/
lemma exists_stoneClopen_subset_of_isOpen {U : Set StoneSpace.{u}} (hU : IsOpen U)
    {x : StoneSpace.{u}} (hx : x ∈ U) :
    ∃ a : RegOpen.{u}, x ∈ stoneClopen a ∧ stoneClopen a ⊆ U := by
  classical
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨V, hVopen, rfl⟩
  rw [isOpen_pi_iff] at hVopen
  obtain ⟨I, W, hWopen, hWsub⟩ := hVopen x.1 hx
  let pick : RegOpen.{u} → RegOpen.{u} := fun c => if x.1 c = true then c else roCompl c
  let a : RegOpen.{u} := roFinInf I pick
  refine ⟨a, ?_, ?_⟩
  · rw [stoneClopen_finInf]
    refine Set.mem_iInter₂.mpr fun c _ => ?_
    dsimp only [pick]
    by_cases hxc : x.1 c = true
    · simp [stoneClopen, hxc]
    · simp only [hxc]
      change x.1 (roCompl c) = true
      rw [x.2.2.2.2 c]
      cases h : x.1 c <;> simp_all
  · intro y hy
    rw [stoneClopen_finInf] at hy
    apply hWsub
    intro c hcI
    have hyc := Set.mem_iInter₂.mp hy c hcI
    dsimp only [pick] at hyc
    have heq : y.1 c = x.1 c := by
      by_cases hxc : x.1 c = true
      · simp only [hxc] at hyc
        change y.1 c = true at hyc
        rw [hyc, hxc]
      · simp only [hxc] at hyc
        change y.1 (roCompl c) = true at hyc
        rw [y.2.2.2.2 c] at hyc
        cases hx1 : x.1 c <;> cases hy1 : y.1 c <;> simp_all
    rw [heq]
    exact (hWopen c hcI).2

/-- Extremal disconnectedness: closure of every open set in `StoneSpace` is clopen. -/
theorem isClopen_closure_of_isOpen {U : Set StoneSpace.{u}} (hU : IsOpen U) :
    IsClopen (closure U) := by
  let a : RegOpen.{u} := roSSup { b : RegOpen.{u} | stoneClopen b ⊆ U }
  have hcl : closure U = stoneClopen a := by
    apply Set.Subset.antisymm
    · refine closure_minimal ?_ (isClopen_stoneClopen a).isClosed
      intro x hx
      obtain ⟨b, hxb, hbU⟩ := exists_stoneClopen_subset_of_isOpen hU hx
      exact stoneClopen_mono (roLe_roSSup hbU) hxb
    · intro x hxa
      rw [mem_closure_iff]
      intro V hV hxV
      obtain ⟨c, hxc, hcV⟩ := exists_stoneClopen_subset_of_isOpen hV hxV
      have hac_ne : roInf a c ≠ roBot := by
        intro hbot
        have hmem : x ∈ stoneClopen (roInf a c) := by
          rw [stoneClopen_inf]
          exact ⟨hxa, hxc⟩
        rw [hbot, stoneClopen_bot] at hmem
        exact hmem
      have hex_b : ∃ b : RegOpen.{u}, stoneClopen b ⊆ U ∧ roInf b c ≠ roBot := by
        by_contra hnone
        push Not at hnone
        have hle : roLe a (roCompl c) :=
          roSSup_le fun b hbU => roLe_compl_of_inf_eq_bot (hnone b hbU)
        have hbot : roInf a c = roBot := by
          apply Subtype.ext
          ext p
          simp only [roInf, roBot, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hpa hpc
          exact (hle hpa) p le_rfl hpc
        exact hac_ne hbot
      rcases hex_b with ⟨b, hbU, hbc_ne⟩
      obtain ⟨y, hy⟩ := exists_stone_mem_of_ne_bot hbc_ne
      rw [stoneClopen_inf] at hy
      exact ⟨y, hcV hy.2, hbU hy.1⟩
  rw [hcl]
  exact isClopen_stoneClopen a

/-- `StoneSpace` satisfies the countable chain condition (CCC). -/
theorem stoneSpace_ccc (ι : Type*) (U : ι → Set StoneSpace.{u})
    (hopen : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j))) :
    Countable ι := by
  classical
  have hpick : ∀ i : ι, ∃ p : GaifmanPoset.{u}, ∃ a : RegOpen.{u},
      p ∈ a.1 ∧ stoneClopen a ⊆ U i := by
    intro i
    rcases hne i with ⟨x, hx⟩
    obtain ⟨a, hxa, haU⟩ := exists_stoneClopen_subset_of_isOpen (hopen i) hx
    have hane : a ≠ roBot := by
      intro hbot
      rw [hbot, stoneClopen_bot] at hxa
      exact hxa
    have hsetne : a.1.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hane (Subtype.ext hemp)
    rcases hsetne with ⟨p, hp⟩
    exact ⟨p, a, hp, haU⟩
  let pf : ι → GaifmanPoset.{u} := fun i => Classical.choose (hpick i)
  let af : ι → RegOpen.{u} := fun i => Classical.choose (Classical.choose_spec (hpick i))
  have hpf_mem : ∀ i, pf i ∈ (af i).1 := fun i =>
    (Classical.choose_spec (Classical.choose_spec (hpick i))).1
  have haf_sub : ∀ i, stoneClopen (af i) ⊆ U i := fun i =>
    (Classical.choose_spec (Classical.choose_spec (hpick i))).2
  have hincompat : ∀ i j, i ≠ j → ¬ ∃ r : GaifmanPoset.{u}, r ≤ pf i ∧ r ≤ pf j := by
    intro i j hij ⟨r, hri, hrj⟩
    have hr_in : r ∈ (roInf (af i) (af j)).1 :=
      ⟨(af i).2.1 (pf i) (hpf_mem i) r hri, (af j).2.1 (pf j) (hpf_mem j) r hrj⟩
    have hne_inf : roInf (af i) (af j) ≠ roBot := by
      intro hbot
      rw [hbot] at hr_in
      exact hr_in
    obtain ⟨y, hy⟩ := exists_stone_mem_of_ne_bot hne_inf
    rw [stoneClopen_inf] at hy
    exact Set.disjoint_left.mp (hdisj hij) (haf_sub i hy.1) (haf_sub j hy.2)
  have hinj : Function.Injective pf := by
    intro i j hij
    by_contra hne_ij
    exact hincompat i j hne_ij ⟨pf i, le_rfl, hij ▸ le_rfl⟩
  have hcnt : (Set.range pf).Countable := by
    refine gaifmanPoset_ccc (Set.range pf) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne_pq
    exact hincompat i j (fun h => hne_pq (congrArg pf h))
  have : Countable (Set.range pf) := Set.countable_coe_iff.mpr hcnt
  exact (Function.Injective.countable (f := fun i => (⟨pf i, ⟨i, rfl⟩⟩ : Set.range pf))
    fun i j h => hinj (congrArg Subtype.val h))

/-- Continuous indicator function of a clopen set `C ⊆ StoneSpace`. -/
noncomputable def clopenInd {C : Set StoneSpace.{u}} (hC : IsClopen C) :
    C(StoneSpace.{u}, ℝ) := by
  classical
  refine ⟨fun x => if x ∈ C then 1 else 0, ?_⟩
  refine continuous_def.mpr fun V _ => ?_
  have h1 : (fun x => if x ∈ C then (1 : ℝ) else 0) ⁻¹' V =
      (if (1 : ℝ) ∈ V then C else ∅) ∪ (if (0 : ℝ) ∈ V then Cᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ C <;> by_cases h1V : (1 : ℝ) ∈ V <;> by_cases h0V : (0 : ℝ) ∈ V <;>
      simp [hx, h1V, h0V]
  rw [h1]
  refine IsOpen.union ?_ ?_
  · split_ifs
    · exact hC.isOpen
    · exact isOpen_empty
  · split_ifs
    · exact hC.isClosed.isOpen_compl
    · exact isOpen_empty

lemma clopenInd_apply_of_mem {C : Set StoneSpace.{u}} (hC : IsClopen C)
    {x : StoneSpace.{u}} (hx : x ∈ C) : clopenInd hC x = 1 := by
  classical
  simp [clopenInd, hx]

lemma clopenInd_apply_of_notMem {C : Set StoneSpace.{u}} (hC : IsClopen C)
    {x : StoneSpace.{u}} (hx : x ∉ C) : clopenInd hC x = 0 := by
  classical
  simp [clopenInd, hx]

lemma clopenInd_nonneg {C : Set StoneSpace.{u}} (hC : IsClopen C) (x : StoneSpace.{u}) :
    0 ≤ clopenInd hC x := by
  classical
  by_cases hx : x ∈ C <;> simp [clopenInd, hx]

/-- `StoneSpace` carries NO strictly positive bounded positive linear functional on `C(StoneSpace, ℝ)`. -/
theorem stoneSpace_no_strictly_positive_functional
    (ν : C(StoneSpace.{u}, ℝ) →L[ℝ] ℝ)
    (hpos : ∀ f : C(StoneSpace.{u}, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ ν f)
    (hstrict : ∀ C : Set StoneSpace.{u}, (hC : IsClopen C) → C.Nonempty → 0 < ν (clopenInd hC)) :
    False := by
  classical
  have hC1 : 0 < ν (1 : C(StoneSpace.{u}, ℝ)) := by
    have huniv : (1 : C(StoneSpace.{u}, ℝ)) = clopenInd isClopen_univ := by
      ext x
      simp [clopenInd]
    rw [huniv]
    exact hstrict Set.univ isClopen_univ Set.univ_nonempty
  let Cval : ℝ := ν 1
  let Y : ℕ → Set (ℕ → ℕ) := fun n =>
    { y : ℕ → ℕ | Cval ≤ ((n : ℝ) + 1) *
        ν (clopenInd (isClopen_stoneClopen (roEmbed (singletonPoset y)))) }
  have hcov : ⋃ n, Y n = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Y, Set.mem_ofPred_eq]
    have hne : (stoneClopen (roEmbed (singletonPoset y))).Nonempty :=
      exists_stone_mem_of_ne_bot (roEmbed_ne_bot _)
    have hvy : 0 < ν (clopenInd (isClopen_stoneClopen (roEmbed (singletonPoset y)))) :=
      hstrict _ _ hne
    obtain ⟨n, hn⟩ := exists_nat_gt (Cval / ν (clopenInd (isClopen_stoneClopen (roEmbed (singletonPoset y)))))
    refine ⟨n, ?_⟩
    have hdiv := (div_lt_iff₀ hvy).mp hn
    nlinarith
  obtain ⟨n, N, f, hf_mem, _, hf_no_lb⟩ := gaifmanPoset_no_kelley_cover Y hcov
  let g : C(StoneSpace.{u}, ℝ) :=
    ∑ i : Fin N, clopenInd (isClopen_stoneClopen (roEmbed (singletonPoset (f i))))
  have hg_le : ∀ x : StoneSpace.{u},
      ((n : ℝ) + 1) * g x ≤ ((N : ℝ) - 1) * (1 : C(StoneSpace.{u}, ℝ)) x := by
    intro x
    let Gx : Finset (Fin N) :=
      Finset.univ.filter fun i => x ∈ stoneClopen (roEmbed (singletonPoset (f i)))
    have hgx : g x = (Gx.card : ℝ) := by
      have heval : g x = ∑ i : Fin N,
          clopenInd (isClopen_stoneClopen (roEmbed (singletonPoset (f i)))) x := by
        simp [g]
      rw [heval]
      have hterm : ∀ i : Fin N,
          clopenInd (isClopen_stoneClopen (roEmbed (singletonPoset (f i)))) x =
            if i ∈ Gx then (1 : ℝ) else 0 := by
        intro i
        by_cases hi : x ∈ stoneClopen (roEmbed (singletonPoset (f i)))
        · simp [Gx, hi, clopenInd_apply_of_mem]
        · simp [Gx, hi, clopenInd_apply_of_notMem]
      simp_rw [hterm, Finset.sum_boole]
      have hfilt : (Finset.univ.filter fun i : Fin N => i ∈ Gx) = Gx := by
        ext i; simp
      rw [hfilt]
    have hGx_lt : Gx.card * (n + 1) < N := by
      by_contra hge
      push Not at hge
      have hfin_ne : roFinInf Gx (fun i => roEmbed (singletonPoset (f i))) ≠ roBot := by
        intro hbot
        have hxmem : x ∈ stoneClopen (roFinInf Gx (fun i => roEmbed (singletonPoset (f i)))) := by
          rw [stoneClopen_finInf]
          refine Set.mem_iInter₂.mpr fun i hi => ?_
          exact (Finset.mem_filter.mp hi).2
        rw [hbot, stoneClopen_bot] at hxmem
        exact hxmem
      exact hf_no_lb Gx hge (roFinInf_embed_nonempty Gx (fun i => singletonPoset (f i)) hfin_ne)
    have hnat_le : Gx.card * (n + 1) + 1 ≤ N := hGx_lt
    have hreal_le : (Gx.card : ℝ) * ((n : ℝ) + 1) + 1 ≤ (N : ℝ) := by
      exact_mod_cast hnat_le
    rw [hgx]
    simp only [ContinuousMap.one_apply]
    linarith
  have hdiff_nonneg : ∀ x : StoneSpace.{u},
      0 ≤ ((((N : ℝ) - 1) • (1 : C(StoneSpace.{u}, ℝ))) - (((n : ℝ) + 1) • g)) x := by
    intro x
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
    linarith [hg_le x]
  have hupper : ((n : ℝ) + 1) * ν g ≤ ((N : ℝ) - 1) * Cval := by
    have h0 := hpos _ hdiff_nonneg
    rw [map_sub, map_smul, map_smul] at h0
    simp only [smul_eq_mul] at h0
    linarith
  have hlower : (N : ℝ) * Cval ≤ ((n : ℝ) + 1) * ν g := by
    have hmap : ν g = ∑ i : Fin N,
        ν (clopenInd (isClopen_stoneClopen (roEmbed (singletonPoset (f i))))) := by
      simp [g, map_sum]
    rw [hmap, Finset.mul_sum]
    calc
      (N : ℝ) * Cval = ∑ _i : Fin N, Cval := by simp
      _ ≤ ∑ i : Fin N, ((n : ℝ) + 1) *
            ν (clopenInd (isClopen_stoneClopen (roEmbed (singletonPoset (f i))))) :=
          Finset.sum_le_sum fun i _ => hf_mem i
  linarith

/-- A subset of `StoneSpace` is meager if it is covered by countably many closed sets with
empty interior. -/
def IsMeager (A : Set StoneSpace.{u}) : Prop :=
  ∃ f : ℕ → Set StoneSpace.{u}, (∀ n, IsClosed (f n) ∧ interior (f n) = ∅) ∧ A ⊆ ⋃ n, f n

lemma isMeager_empty : IsMeager (∅ : Set StoneSpace.{u}) :=
  ⟨fun _ => ∅, fun _ => ⟨isClosed_empty, interior_empty⟩, Set.empty_subset _⟩

lemma isMeager_mono {A B : Set StoneSpace.{u}} (hsub : A ⊆ B) (hB : IsMeager B) :
    IsMeager A := by
  rcases hB with ⟨f, hf, hBf⟩
  exact ⟨f, hf, hsub.trans hBf⟩

lemma isMeager_of_isClosed_interior_empty {A : Set StoneSpace.{u}}
    (hc : IsClosed A) (hi : interior A = ∅) : IsMeager A :=
  ⟨fun _ => A, fun _ => ⟨hc, hi⟩, fun _ hx => Set.mem_iUnion.mpr ⟨0, hx⟩⟩

lemma isMeager_iUnion {A : ℕ → Set StoneSpace.{u}} (hA : ∀ n, IsMeager (A n)) :
    IsMeager (⋃ n, A n) := by
  classical
  let f : ℕ → ℕ → Set StoneSpace.{u} := fun n => Classical.choose (hA n)
  have hf_prop : ∀ n m, IsClosed (f n m) ∧ interior (f n m) = ∅ := fun n =>
    (Classical.choose_spec (hA n)).1
  have hf_sub : ∀ n, A n ⊆ ⋃ m, f n m := fun n =>
    (Classical.choose_spec (hA n)).2
  refine ⟨fun k => f (Nat.unpair k).1 (Nat.unpair k).2,
    fun k => hf_prop (Nat.unpair k).1 (Nat.unpair k).2, ?_⟩
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
  rcases Set.mem_iUnion.mp (hf_sub n hxn) with ⟨m, hxnm⟩
  refine Set.mem_iUnion.mpr ⟨Nat.pair n m, ?_⟩
  simpa [Nat.unpair_pair] using hxnm

lemma isMeager_union {A B : Set StoneSpace.{u}} (hA : IsMeager A) (hB : IsMeager B) :
    IsMeager (A ∪ B) := by
  let seq : ℕ → Set StoneSpace.{u} := fun n => if n = 0 then A else B
  have hseq : ∀ n, IsMeager (seq n) := fun n => by
    dsimp only [seq]
    split_ifs
    · exact hA
    · exact hB
  refine isMeager_mono ?_ (isMeager_iUnion hseq)
  intro x hx
  rcases hx with hxA | hxB
  · exact Set.mem_iUnion.mpr ⟨0, by simpa [seq] using hxA⟩
  · exact Set.mem_iUnion.mpr ⟨1, by simpa [seq] using hxB⟩

lemma isMeager_closure_diff_of_isOpen {U : Set StoneSpace.{u}} (hU : IsOpen U) :
    IsMeager (closure U \ U) := by
  refine isMeager_of_isClosed_interior_empty (isClosed_closure.sdiff hU) ?_
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hsub : interior (closure U \ U) ⊆ closure U \ U := interior_subset
  have hxcl : x ∈ closure U := (hsub hx).1
  rw [mem_closure_iff] at hxcl
  obtain ⟨y, hy1, hy2⟩ := hxcl _ isOpen_interior hx
  exact (hsub hy1).2 hy2

/-- Baire Category Theorem on `StoneSpace`: no nonempty open set is meager. -/
theorem not_isMeager_of_isOpen_nonempty {U : Set StoneSpace.{u}}
    (hU : IsOpen U) (hne : U.Nonempty) : ¬ IsMeager U := by
  have : BaireSpace StoneSpace.{u} := BaireSpace.of_t2Space_locallyCompactSpace
  rintro ⟨f, hf, hUsub⟩
  have hopen : ∀ n, IsOpen (f n)ᶜ := fun n => (hf n).1.isOpen_compl
  have hdense : ∀ n, Dense (f n)ᶜ := fun n => by
    rw [dense_iff_closure_eq, closure_compl, (hf n).2, Set.compl_empty]
  have hd : Dense (⋂ n, (f n)ᶜ) := dense_iInter_of_isOpen hopen hdense
  obtain ⟨x, hxU, hxI⟩ := hd.inter_open_nonempty U hU hne
  rcases Set.mem_iUnion.mp (hUsub hxU) with ⟨n, hxn⟩
  exact (Set.mem_iInter.mp hxI n) hxn

lemma eq_empty_of_isClopen_isMeager {C : Set StoneSpace.{u}}
    (hC : IsClopen C) (hM : IsMeager C) : C = ∅ := by
  by_contra hne
  exact not_isMeager_of_isOpen_nonempty hC.isOpen (Set.nonempty_iff_ne_empty.mpr hne) hM

/-- The `σ`-algebra of sets equal to a clopen set modulo a meager set. -/
abbrev meagerMeasurableSpace : MeasurableSpace StoneSpace.{u} where
  MeasurableSet' A := ∃ C : Set StoneSpace.{u}, IsClopen C ∧ IsMeager (symmDiff A C)
  measurableSet_empty := ⟨∅, isClopen_empty, by simpa using isMeager_empty⟩
  measurableSet_compl := fun A ⟨C, hC, hM⟩ =>
    ⟨Cᶜ, hC.compl, by
      have hsd : symmDiff Aᶜ Cᶜ = symmDiff A C := by
        ext x
        simp [symmDiff]
        tauto
      rwa [hsd]⟩
  measurableSet_iUnion := fun A hA => by
    classical
    let C : ℕ → Set StoneSpace.{u} := fun n => Classical.choose (hA n)
    have hC_clopen : ∀ n, IsClopen (C n) := fun n => (Classical.choose_spec (hA n)).1
    have hC_meager : ∀ n, IsMeager (symmDiff (A n) (C n)) := fun n =>
      (Classical.choose_spec (hA n)).2
    let U : Set StoneSpace.{u} := ⋃ n, C n
    have hUopen : IsOpen U := isOpen_iUnion fun n => (hC_clopen n).isOpen
    refine ⟨closure U, isClopen_closure_of_isOpen hUopen, ?_⟩
    refine isMeager_mono ?_ (isMeager_union (isMeager_iUnion hC_meager)
      (isMeager_closure_diff_of_isOpen hUopen))
    intro x hx
    rcases hx with ⟨hxA, hxnotC⟩ | ⟨hxC, hxnotA⟩
    · left
      rcases Set.mem_iUnion.mp hxA with ⟨n, hxn⟩
      refine Set.mem_iUnion.mpr ⟨n, Or.inl ⟨hxn, fun hxc => hxnotC ?_⟩⟩
      exact subset_closure (Set.mem_iUnion.mpr ⟨n, hxc⟩)
    · by_cases hxU : x ∈ U
      · left
        rcases Set.mem_iUnion.mp hxU with ⟨n, hxc⟩
        refine Set.mem_iUnion.mpr ⟨n, Or.inr ⟨hxc, fun hxa => hxnotA ?_⟩⟩
        exact Set.mem_iUnion.mpr ⟨n, hxa⟩
      · right
        exact ⟨hxC, hxU⟩

lemma isMeager_measurableSet {A : Set StoneSpace.{u}} (hM : IsMeager A) :
    @MeasurableSet StoneSpace.{u} meagerMeasurableSpace A :=
  ⟨∅, isClopen_empty, by
    have hsd : symmDiff A ∅ = A := by ext x; simp [symmDiff]
    rwa [hsd]⟩

lemma isOpen_measurableSet {U : Set StoneSpace.{u}} (hU : IsOpen U) :
    @MeasurableSet StoneSpace.{u} meagerMeasurableSpace U := by
  refine ⟨closure U, isClopen_closure_of_isOpen hU, ?_⟩
  have hsd : symmDiff U (closure U) = closure U \ U := by
    ext x
    simp only [symmDiff, Set.mem_sdiff]
    constructor
    · rintro (⟨hxU, hxnotcl⟩ | h)
      · exact (hxnotcl (subset_closure hxU)).elim
      · exact h
    · exact Or.inr
  rw [hsd]
  exact isMeager_closure_diff_of_isOpen hU

/-- The `0 / ⊤` meager measure on `(StoneSpace, meagerMeasurableSpace)`. -/
noncomputable def meagerMeasure :
    @MeasureTheory.Measure StoneSpace.{u} meagerMeasurableSpace := by
  letI : MeasurableSpace StoneSpace.{u} := meagerMeasurableSpace
  classical
  refine MeasureTheory.Measure.ofMeasurable
    (fun s _ => if IsMeager s then (0 : ENNReal) else ⊤) ?_ ?_
  · simp [isMeager_empty]
  · intro f _ _
    by_cases hall : ∀ i, IsMeager (f i)
    · have hu : IsMeager (⋃ i, f i) := isMeager_iUnion hall
      simp [hu, hall]
    · push Not at hall
      rcases hall with ⟨i0, hi0⟩
      have hnu : ¬ IsMeager (⋃ i, f i) := fun hu =>
        hi0 (isMeager_mono (Set.subset_iUnion f i0) hu)
      simp only [hnu, ↓reduceIte]
      symm
      refine top_unique ?_
      have hle := ENNReal.le_tsum (f := fun i => if IsMeager (f i) then (0 : ENNReal) else ⊤) i0
      simpa [hi0] using hle

lemma meagerMeasure_apply_of_measurable {A : Set StoneSpace.{u}}
    (hA : @MeasurableSet StoneSpace.{u} meagerMeasurableSpace A) :
    letI := Classical.dec (IsMeager A)
    meagerMeasure A = if IsMeager A then (0 : ENNReal) else ⊤ := by
  let : MeasurableSpace StoneSpace.{u} := meagerMeasurableSpace
  classical
  have h := MeasureTheory.Measure.ofMeasurable_apply
    (m := fun s _ => if IsMeager s then (0 : ENNReal) else ⊤)
    (m0 := by simp [isMeager_empty])
    (mU := by
      intro f _ _
      by_cases hall : ∀ i, IsMeager (f i)
      · have hu : IsMeager (⋃ i, f i) := isMeager_iUnion hall
        simp [hu, hall]
      · push Not at hall
        rcases hall with ⟨i0, hi0⟩
        have hnu : ¬ IsMeager (⋃ i, f i) := fun hu =>
          hi0 (isMeager_mono (Set.subset_iUnion f i0) hu)
        simp only [hnu, ↓reduceIte]
        symm
        refine top_unique ?_
        have hle := ENNReal.le_tsum (f := fun i => if IsMeager (f i) then (0 : ENNReal) else ⊤) i0
        simpa [hi0] using hle)
    A hA
  exact h

lemma meagerMeasure_eq_zero_iff (A : Set StoneSpace.{u}) :
    meagerMeasure A = 0 ↔ IsMeager A := by
  let : MeasurableSpace StoneSpace.{u} := meagerMeasurableSpace
  classical
  constructor
  · intro h0
    obtain ⟨B, hAB, hBm, hB0⟩ := MeasureTheory.exists_measurable_superset_of_null h0
    rw [meagerMeasure_apply_of_measurable hBm] at hB0
    by_cases hBM : IsMeager B
    · exact isMeager_mono hAB hBM
    · simp [hBM] at hB0
  · intro hM
    rw [meagerMeasure_apply_of_measurable (isMeager_measurableSet hM)]
    simp [hM]

lemma ae_meagerMeasure_iff (p : StoneSpace.{u} → Prop) :
    (∀ᵐ x ∂meagerMeasure, p x) ↔ IsMeager { x | ¬ p x } := by
  let : MeasurableSpace StoneSpace.{u} := meagerMeasurableSpace
  rw [MeasureTheory.ae_iff]
  exact meagerMeasure_eq_zero_iff _

lemma continuous_meagerMeasurable (f : C(StoneSpace.{u}, ℝ)) :
    @Measurable StoneSpace.{u} ℝ meagerMeasurableSpace inferInstance f := by
  let : MeasurableSpace StoneSpace.{u} := meagerMeasurableSpace
  have hbr : (inferInstance : MeasurableSpace ℝ) = borel ℝ := BorelSpace.measurable_eq
  rw [hbr]
  refine measurable_generateFrom ?_
  intro s hs
  exact isOpen_measurableSet (hs.preimage f.continuous)

lemma lp_top_ae_norm_le :
    letI : MeasurableSpace StoneSpace.{u} := meagerMeasurableSpace
    ∀ g : MeasureTheory.Lp ℝ ⊤ meagerMeasure,
      ∀ᵐ x ∂meagerMeasure, ‖(g : StoneSpace.{u} → ℝ) x‖ ≤ ‖g‖ := by
  let : MeasurableSpace StoneSpace.{u} := meagerMeasurableSpace
  intro g
  have hfin : MeasureTheory.eLpNormEssSup (g : StoneSpace.{u} → ℝ) meagerMeasure ≠ ⊤ := by
    rw [← MeasureTheory.eLpNorm_exponent_top]
    exact (MeasureTheory.Lp.memLp g).eLpNorm_lt_top.ne
  filter_upwards [MeasureTheory.ae_le_eLpNormEssSup (f := (g : StoneSpace.{u} → ℝ))
    (μ := meagerMeasure)] with x hx
  rw [MeasureTheory.Lp.norm_def, MeasureTheory.eLpNorm_exponent_top]
  have h1 := ENNReal.toReal_mono hfin hx
  simpa [enorm_eq_nnnorm] using h1

lemma continuous_memLp (f : C(StoneSpace.{u}, ℝ)) :
    letI : MeasurableSpace StoneSpace.{u} := meagerMeasurableSpace
    MeasureTheory.MemLp f ⊤ meagerMeasure := by
  let : MeasurableSpace StoneSpace.{u} := meagerMeasurableSpace
  refine ⟨(continuous_meagerMeasurable f).aestronglyMeasurable, ?_⟩
  rw [MeasureTheory.eLpNorm_exponent_top]
  refine lt_of_le_of_lt (MeasureTheory.eLpNormEssSup_le_of_ae_bound
    (C := ‖f‖) (Filter.Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm f x)) ?_
  exact ENNReal.ofReal_lt_top

lemma norm_toLp_continuous (f : C(StoneSpace.{u}, ℝ)) :
    letI : MeasurableSpace StoneSpace.{u} := meagerMeasurableSpace
    ‖(continuous_memLp f).toLp f‖ = ‖f‖ := by
  let : MeasurableSpace StoneSpace.{u} := meagerMeasurableSpace
  have hle : ‖(continuous_memLp f).toLp f‖ ≤ ‖f‖ := by
    rw [MeasureTheory.Lp.norm_def, MeasureTheory.eLpNorm_exponent_top]
    have hae : (continuous_memLp f).toLp f =ᵐ[meagerMeasure] f :=
      MeasureTheory.MemLp.coeFn_toLp (continuous_memLp f)
    rw [MeasureTheory.eLpNormEssSup_congr_ae hae]
    have h1 : MeasureTheory.eLpNormEssSup f meagerMeasure ≤ ENNReal.ofReal ‖f‖ :=
      MeasureTheory.eLpNormEssSup_le_of_ae_bound
        (Filter.Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm f x)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg f))
  have hge : ‖f‖ ≤ ‖(continuous_memLp f).toLp f‖ := by
    let r : ℝ := ‖(continuous_memLp f).toLp f‖
    rw [ContinuousMap.norm_le f (norm_nonneg _)]
    intro x
    by_contra hgt
    push Not at hgt
    let U : Set StoneSpace.{u} := { y | r < ‖f y‖ }
    have hUopen : IsOpen U := isOpen_lt continuous_const f.continuous.norm
    have hUne : U.Nonempty := ⟨x, hgt⟩
    have hae : ∀ᵐ y ∂meagerMeasure, ‖f y‖ ≤ r := by
      have h1 : ∀ᵐ y ∂meagerMeasure, ‖((continuous_memLp f).toLp f : StoneSpace.{u} → ℝ) y‖ ≤ r :=
        lp_top_ae_norm_le _
      have h2 := MeasureTheory.MemLp.coeFn_toLp (continuous_memLp f)
      filter_upwards [h1, h2] with y hy1 hy2
      rwa [← hy2]
    have hM : IsMeager { y | ¬ ‖f y‖ ≤ r } := (ae_meagerMeasure_iff _).mp hae
    have heqU : { y : StoneSpace.{u} | ¬ ‖f y‖ ≤ r } = U := by
      ext y; simp [U]
    rw [heqU] at hM
    exact not_isMeager_of_isOpen_nonempty hUopen hUne hM
  exact le_antisymm hle hge

/-- Every element of `Lp ℝ ⊤ meagerMeasure` agrees a.e. with a unique continuous function. -/
lemma exists_continuous_toLp_eq :
    letI : MeasurableSpace StoneSpace.{u} := meagerMeasurableSpace
    ∀ g : MeasureTheory.Lp ℝ ⊤ meagerMeasure,
      ∃ f : C(StoneSpace.{u}, ℝ), (continuous_memLp f).toLp f = g := by
  let : MeasurableSpace StoneSpace.{u} := meagerMeasurableSpace
  classical
  intro g
  have haesm := MeasureTheory.Lp.aestronglyMeasurable g
  let h0 : StoneSpace.{u} → ℝ := haesm.mk (g : StoneSpace.{u} → ℝ)
  have hh0_meas : Measurable h0 := haesm.measurable_mk
  have hh0_ae : (g : StoneSpace.{u} → ℝ) =ᵐ[meagerMeasure] h0 := haesm.ae_eq_mk
  let M : ℝ := ‖g‖ + 1
  have hMpos : 0 < M := by positivity
  let h : StoneSpace.{u} → ℝ := fun x => max (-M) (min M (h0 x))
  have hh_meas : Measurable h :=
    measurable_const.max (measurable_const.min hh0_meas)
  have hh_bd : ∀ x, -M ≤ h x ∧ h x ≤ M := fun x => by
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hh_ae : (g : StoneSpace.{u} → ℝ) =ᵐ[meagerMeasure] h := by
    have hng : ∀ᵐ x ∂meagerMeasure, ‖(g : StoneSpace.{u} → ℝ) x‖ ≤ ‖g‖ :=
      lp_top_ae_norm_le g
    filter_upwards [hh0_ae, hng] with x hx1 hx2
    have hlt1 : -M ≤ h0 x := by
      rw [← hx1]
      have := neg_abs_le ((g : StoneSpace.{u} → ℝ) x)
      rw [Real.norm_eq_abs] at hx2
      linarith
    have hlt2 : h0 x ≤ M := by
      rw [← hx1]
      have := le_abs_self ((g : StoneSpace.{u} → ℝ) x)
      rw [Real.norm_eq_abs] at hx2
      linarith
    dsimp only [h]
    rw [min_eq_right hlt2, max_eq_right hlt1, hx1]
  have hmeas_q : ∀ q : ℚ, MeasurableSet { x : StoneSpace.{u} | h x < (q : ℝ) } :=
    fun q => hh_meas measurableSet_Iio
  let C : ℚ → Set StoneSpace.{u} := fun q => Classical.choose (hmeas_q q)
  have hC_clopen : ∀ q : ℚ, IsClopen (C q) := fun q => (Classical.choose_spec (hmeas_q q)).1
  have hC_meager : ∀ q : ℚ, IsMeager (symmDiff { x | h x < (q : ℝ) } (C q)) :=
    fun q => (Classical.choose_spec (hmeas_q q)).2
  have hC_mono : ∀ q1 q2 : ℚ, q1 ≤ q2 → C q1 ⊆ C q2 := by
    intro q1 q2 hq12
    have hdiff_clopen : IsClopen (C q1 \ C q2) := (hC_clopen q1).diff (hC_clopen q2)
    have hdiff_meager : IsMeager (C q1 \ C q2) := by
      refine isMeager_mono ?_ (isMeager_union (hC_meager q1) (hC_meager q2))
      intro x ⟨hx1, hx2⟩
      by_cases hlt : h x < (q1 : ℝ)
      · right
        exact Or.inl ⟨lt_of_lt_of_le hlt (by exact_mod_cast hq12), hx2⟩
      · left
        exact Or.inr ⟨hx1, hlt⟩
    have hemp := eq_empty_of_isClopen_isMeager hdiff_clopen hdiff_meager
    exact Set.sdiff_eq_empty.mp hemp
  have hC_top : ∀ q : ℚ, M < (q : ℝ) → C q = Set.univ := by
    intro q hq
    have hcompl_clopen : IsClopen (C q)ᶜ := (hC_clopen q).compl
    have hcompl_meager : IsMeager (C q)ᶜ := by
      refine isMeager_mono ?_ (hC_meager q)
      intro x hx
      exact Or.inl ⟨lt_of_le_of_lt (hh_bd x).2 hq, hx⟩
    have hemp := eq_empty_of_isClopen_isMeager hcompl_clopen hcompl_meager
    exact Set.compl_empty_iff.mp hemp
  have hC_bot : ∀ q : ℚ, (q : ℝ) < -M → C q = ∅ := by
    intro q hq
    have hM_cq : IsMeager (C q) := by
      refine isMeager_mono ?_ (hC_meager q)
      intro x hx
      refine Or.inr ⟨hx, ?_⟩
      simp only [Set.mem_ofPred_eq, not_lt]
      linarith [(hh_bd x).1]
    exact eq_empty_of_isClopen_isMeager (hC_clopen q) hM_cq
  let S : StoneSpace.{u} → Set ℝ := fun x => { r : ℝ | ∃ q : ℚ, (q : ℝ) = r ∧ x ∈ C q }
  have hS_ne : ∀ x, (S x).Nonempty := by
    intro x
    obtain ⟨q, hq⟩ := exists_rat_gt M
    exact ⟨(q : ℝ), q, rfl, by rw [hC_top q hq]; trivial⟩
  have hS_bdd : ∀ x, BddBelow (S x) := by
    intro x
    refine ⟨-M, ?_⟩
    rintro r ⟨q, rfl, hxq⟩
    by_contra hlt
    push Not at hlt
    rw [hC_bot q hlt] at hxq
    exact hxq
  let f0 : StoneSpace.{u} → ℝ := fun x => sInf (S x)
  have hf0_cont : Continuous f0 := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show f0 x - ε < f0 x by linarith)
    obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show f0 x < f0 x + ε by linarith)
    have hxq1 : x ∉ C q1 := by
      intro hmem
      have hle : f0 x ≤ (q1 : ℝ) := csInf_le (hS_bdd x) ⟨q1, rfl, hmem⟩
      linarith
    have hxq2 : x ∈ C q2 := by
      obtain ⟨r, ⟨q', rfl, hxq'⟩, hq'lt⟩ := exists_lt_of_csInf_lt (hS_ne x) hq2a
      have hqq : q' ≤ q2 := by exact_mod_cast hq'lt.le
      exact hC_mono q' q2 hqq hxq'
    let W : Set StoneSpace.{u} := C q2 \ C q1
    have hWopen : IsOpen W := (hC_clopen q2).isOpen.sdiff (hC_clopen q1).isClosed
    have hxW : x ∈ W := ⟨hxq2, hxq1⟩
    refine Filter.mem_of_superset (hWopen.mem_nhds hxW) ?_
    intro y ⟨hyq2, hyq1⟩
    have hy_le : f0 y ≤ (q2 : ℝ) := csInf_le (hS_bdd y) ⟨q2, rfl, hyq2⟩
    have hy_ge : (q1 : ℝ) ≤ f0 y := by
      refine le_csInf (hS_ne y) ?_
      rintro r ⟨q, rfl, hyq⟩
      by_contra hlt
      push Not at hlt
      have hqq : q ≤ q1 := by exact_mod_cast hlt.le
      exact hyq1 (hC_mono q q1 hqq hyq)
    change dist (f0 y) (f0 x) < ε
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  let f : C(StoneSpace.{u}, ℝ) := ⟨f0, hf0_cont⟩
  refine ⟨f, ?_⟩
  have hN_meager : IsMeager (⋃ q : ℚ, symmDiff { x | h x < (q : ℝ) } (C q)) := by
    have hcnt : Countable ℚ := inferInstance
    let e := (exists_surjective_nat ℚ).choose
    have he : Function.Surjective e := (exists_surjective_nat ℚ).choose_spec
    refine isMeager_mono ?_ (isMeager_iUnion (fun n => hC_meager (e n)))
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨q, hxq⟩
    rcases he q with ⟨n, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n, hxq⟩
  have hf_ae_h : (f : StoneSpace.{u} → ℝ) =ᵐ[meagerMeasure] h := by
    rw [Filter.EventuallyEq, ae_meagerMeasure_iff]
    refine isMeager_mono ?_ hN_meager
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    by_contra hnotN
    apply hx
    have hiff : ∀ q : ℚ, x ∈ C q ↔ h x < (q : ℝ) := by
      intro q
      have hnotq : x ∉ symmDiff { y | h y < (q : ℝ) } (C q) := fun hmem =>
        hnotN (Set.mem_iUnion.mpr ⟨q, hmem⟩)
      constructor
      · intro hxq
        by_contra hge
        exact hnotq (Or.inr ⟨hxq, hge⟩)
      · intro hlt
        by_contra hnotcq
        exact hnotq (Or.inl ⟨hlt, hnotcq⟩)
    change f0 x = h x
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
      have hxq : x ∈ C q := (hiff q).mpr hq1
      have hle : f0 x ≤ (q : ℝ) := csInf_le (hS_bdd x) ⟨q, rfl, hxq⟩
      linarith
    · refine le_csInf (hS_ne x) ?_
      rintro r ⟨q, rfl, hxq⟩
      exact ((hiff q).mp hxq).le
  have htoLp_ae : ((continuous_memLp f).toLp f : StoneSpace.{u} → ℝ) =ᵐ[meagerMeasure] g :=
    (MeasureTheory.MemLp.coeFn_toLp (continuous_memLp f)).trans (hf_ae_h.trans hh_ae.symm)
  exact MeasureTheory.Lp.ext htoLp_ae

/-- Isometric linear equivalence `C(StoneSpace, ℝ) ≃ₗᵢ[ℝ] Lp ℝ ⊤ meagerMeasure`. -/
noncomputable def meagerLpEquiv :
    letI : MeasurableSpace StoneSpace.{u} := meagerMeasurableSpace
    C(StoneSpace.{u}, ℝ) ≃ₗᵢ[ℝ] MeasureTheory.Lp ℝ ⊤ meagerMeasure := by
  letI : MeasurableSpace StoneSpace.{u} := meagerMeasurableSpace
  refine LinearIsometryEquiv.ofSurjective
    { toFun := fun f => (continuous_memLp f).toLp f
      map_add' := fun f1 f2 => by
        refine MeasureTheory.Lp.ext ?_
        have h1 := MeasureTheory.MemLp.coeFn_toLp (continuous_memLp (f1 + f2))
        have h2 := MeasureTheory.MemLp.coeFn_toLp (continuous_memLp f1)
        have h3 := MeasureTheory.MemLp.coeFn_toLp (continuous_memLp f2)
        have hadd := MeasureTheory.Lp.coeFn_add ((continuous_memLp f1).toLp f1)
          ((continuous_memLp f2).toLp f2)
        filter_upwards [h1, h2, h3, hadd] with x hx1 hx2 hx3 hxadd
        rw [hx1, hxadd, Pi.add_apply, hx2, hx3]
        rfl
      map_smul' := fun c f => by
        refine MeasureTheory.Lp.ext ?_
        have h1 := MeasureTheory.MemLp.coeFn_toLp (continuous_memLp (c • f))
        have h2 := MeasureTheory.MemLp.coeFn_toLp (continuous_memLp f)
        have hsmul := MeasureTheory.Lp.coeFn_smul c ((continuous_memLp f).toLp f)
        filter_upwards [h1, h2, hsmul] with x hx1 hx2 hxsmul
        simp only [RingHom.id_apply]
        rw [hx1, hxsmul, Pi.smul_apply, hx2]
        rfl
      norm_map' := fun f => norm_toLp_continuous f }
    exists_continuous_toLp_eq

/-- Dedekind completeness of `C(StoneSpace, ℝ)`: every nonempty subset bounded above has a
least upper bound in `C(StoneSpace, ℝ)`. -/
theorem continuousMap_exists_lub (S : Set C(StoneSpace.{u}, ℝ))
    (hne : S.Nonempty) (hbdd : ∃ u : C(StoneSpace.{u}, ℝ), ∀ f ∈ S, ∀ x, f x ≤ u x) :
    ∃ h : C(StoneSpace.{u}, ℝ),
      (∀ f ∈ S, ∀ x, f x ≤ h x) ∧
      (∀ v : C(StoneSpace.{u}, ℝ), (∀ f ∈ S, ∀ x, f x ≤ v x) → ∀ x, h x ≤ v x) := by
  classical
  rcases hne with ⟨f0, hf0⟩
  rcases hbdd with ⟨u, hu⟩
  let M : ℝ := max ‖f0‖ ‖u‖ + 1
  have hf0_ge : ∀ x, -M ≤ f0 x := fun x => by
    have h1 := neg_abs_le (f0 x)
    have h2 : |f0 x| ≤ ‖f0‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f0 x
    have h3 : ‖f0‖ ≤ M := le_trans (le_max_left _ _) (by linarith)
    linarith
  have hu_le : ∀ x, u x ≤ M := fun x => by
    have h1 := le_abs_self (u x)
    have h2 : |u x| ≤ ‖u‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm u x
    have h3 : ‖u‖ ≤ M := le_trans (le_max_right _ _) (by linarith)
    linarith
  let U : ℚ → Set StoneSpace.{u} := fun q => ⋃ f ∈ S, { x : StoneSpace.{u} | (q : ℝ) < f x }
  have hU_open : ∀ q : ℚ, IsOpen (U q) := fun q =>
    isOpen_biUnion fun f _ => isOpen_lt continuous_const f.continuous
  let C : ℚ → Set StoneSpace.{u} := fun q => closure (U q)
  have hC_clopen : ∀ q : ℚ, IsClopen (C q) := fun q => isClopen_closure_of_isOpen (hU_open q)
  have hC_anti : ∀ q1 q2 : ℚ, q1 ≤ q2 → C q2 ⊆ C q1 := fun q1 q2 h12 => by
    refine closure_mono ?_
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨f, hfS, hfx⟩
    have hq12 : (q1 : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast h12
    have hfx' : (q2 : ℝ) < f x := hfx
    exact Set.mem_iUnion₂.mpr ⟨f, hfS, lt_of_le_of_lt hq12 hfx'⟩
  have hC_bot : ∀ q : ℚ, (q : ℝ) < -M → C q = Set.univ := fun q hq => by
    have hUuniv : U q = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      exact Set.mem_iUnion₂.mpr ⟨f0, hf0, lt_of_lt_of_le hq (hf0_ge x)⟩
    simp [C, hUuniv]
  have hC_top : ∀ q : ℚ, M < (q : ℝ) → C q = ∅ := fun q hq => by
    have hUemp : U q = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      rcases Set.mem_iUnion₂.mp hx with ⟨f, hfS, hfx⟩
      have hfx' : (q : ℝ) < f x := hfx
      linarith [hu f hfS x, hu_le x]
    simp [C, hUemp]
  let T : StoneSpace.{u} → Set ℝ := fun x => { r : ℝ | ∃ q : ℚ, (q : ℝ) = r ∧ x ∈ C q }
  have hT_ne : ∀ x, (T x).Nonempty := fun x => by
    obtain ⟨q, hq⟩ := exists_rat_lt (-M)
    exact ⟨(q : ℝ), q, rfl, by rw [hC_bot q hq]; trivial⟩
  have hT_bdd : ∀ x, BddAbove (T x) := fun x => by
    refine ⟨M, ?_⟩
    rintro r ⟨q, rfl, hxq⟩
    by_contra hgt
    push Not at hgt
    rw [hC_top q hgt] at hxq
    exact hxq
  let h0 : StoneSpace.{u} → ℝ := fun x => sSup (T x)
  have hh0_cont : Continuous h0 := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show h0 x - ε < h0 x by linarith)
    obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show h0 x < h0 x + ε by linarith)
    have hxq1 : x ∈ C q1 := by
      obtain ⟨r, ⟨q', rfl, hxq'⟩, hq1lt⟩ := exists_lt_of_lt_csSup (hT_ne x) hq1b
      have hle : q1 ≤ q' := by exact_mod_cast hq1lt.le
      exact hC_anti q1 q' hle hxq'
    have hxq2 : x ∉ C q2 := by
      intro hmem
      have hle : (q2 : ℝ) ≤ h0 x := le_csSup (hT_bdd x) ⟨q2, rfl, hmem⟩
      linarith
    let W : Set StoneSpace.{u} := C q1 \ C q2
    have hWopen : IsOpen W := (hC_clopen q1).isOpen.sdiff (hC_clopen q2).isClosed
    have hxW : x ∈ W := ⟨hxq1, hxq2⟩
    refine Filter.mem_of_superset (hWopen.mem_nhds hxW) ?_
    intro y ⟨hyq1, hyq2⟩
    have hy_ge : (q1 : ℝ) ≤ h0 y := le_csSup (hT_bdd y) ⟨q1, rfl, hyq1⟩
    have hy_le : h0 y ≤ (q2 : ℝ) := by
      refine csSup_le (hT_ne y) ?_
      rintro r ⟨q, rfl, hyq⟩
      by_contra hgt
      push Not at hgt
      have hle : q2 ≤ q := by exact_mod_cast hgt.le
      exact hyq2 (hC_anti q2 q hle hyq)
    change dist (h0 y) (h0 x) < ε
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨⟨h0, hh0_cont⟩, ?_, ?_⟩
  · intro f hfS x
    change f x ≤ h0 x
    by_contra hlt
    push Not at hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hxq : x ∈ C q := subset_closure (Set.mem_iUnion₂.mpr ⟨f, hfS, hq2⟩)
    have hle : (q : ℝ) ≤ h0 x := le_csSup (hT_bdd x) ⟨q, rfl, hxq⟩
    linarith
  · intro v hv x
    change h0 x ≤ v x
    refine csSup_le (hT_ne x) ?_
    rintro r ⟨q, rfl, hxq⟩
    by_contra hgt
    push Not at hgt
    let V : Set StoneSpace.{u} := { y | v y < (q : ℝ) }
    have hVopen : IsOpen V := isOpen_lt v.continuous continuous_const
    have hxV : x ∈ V := hgt
    rw [mem_closure_iff] at hxq
    obtain ⟨y, hyV, hyU⟩ := hxq V hVopen hxV
    rcases Set.mem_iUnion₂.mp hyU with ⟨f, hfS, hfy⟩
    have hfy' : (q : ℝ) < f y := hfy
    have hyV' : v y < (q : ℝ) := hyV
    linarith [hv f hfS y]

/-- Kantorovich–Hahn–Banach extension: `C(StoneSpace, ℝ)` is a `1`-injective Banach space. -/
theorem continuousMap_injective
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Y : Submodule ℝ X) (T : Y →L[ℝ] C(StoneSpace.{u}, ℝ))
    (hT : ‖T‖ = 1) :
    ∃ S : X →L[ℝ] C(StoneSpace.{u}, ℝ), ‖S‖ = 1 ∧ ∀ y : Y, S (y : X) = T y := by
  classical
  -- Partial extensions represented as partial graphs `G : Set (X × C(StoneSpace, ℝ))`
  let IsExt (G : Set (X × C(StoneSpace.{u}, ℝ))) : Prop :=
    (∀ y : Y, ((y : X), T y) ∈ G) ∧
    (∀ x f1 f2, (x, f1) ∈ G → (x, f2) ∈ G → f1 = f2) ∧
    (∀ x1 f1 x2 f2, (x1, f1) ∈ G → (x2, f2) ∈ G → (x1 + x2, f1 + f2) ∈ G) ∧
    (∀ (c : ℝ) x f, (x, f) ∈ G → (c • x, c • f) ∈ G) ∧
    (∀ x f, (x, f) ∈ G → ‖f‖ ≤ ‖x‖)
  let G0 : Set (X × C(StoneSpace.{u}, ℝ)) := { p | ∃ y : Y, p = ((y : X), T y) }
  have hG0 : G0 ∈ { G | IsExt G } := by
    refine ⟨fun y => ⟨y, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro x f1 f2 ⟨y1, h1⟩ ⟨y2, h2⟩
      have hxy : y1 = y2 := Subtype.ext ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1)
      subst hxy
      exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
    · rintro x1 f1 x2 f2 ⟨y1, h1⟩ ⟨y2, h2⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨y1 + y2, by simp [map_add]⟩
    · rintro c x f ⟨y, h1⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      exact ⟨c • y, by simp [map_smul]⟩
    · rintro x f ⟨y, h1⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      have hle := T.le_opNorm y
      rw [hT, one_mul] at hle
      exact hle
  have hchain : ∀ c ⊆ { G | IsExt G }, IsChain (fun s t => s ⊆ t) c → c.Nonempty →
      ∃ ub ∈ { G | IsExt G }, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch ⟨G1, hG1⟩
    refine ⟨⋃ G ∈ c, G, ?_, fun s hs _ hx => Set.mem_biUnion hs hx⟩
    refine ⟨fun y => Set.mem_biUnion hG1 ((hc hG1).1 y), ?_, ?_, ?_, ?_⟩
    · intro x f1 f2 h1 h2
      rcases Set.mem_iUnion₂.mp h1 with ⟨s1, hs1, h1s⟩
      rcases Set.mem_iUnion₂.mp h2 with ⟨s2, hs2, h2s⟩
      rcases hch.total hs1 hs2 with h12 | h21
      · exact (hc hs2).2.1 x f1 f2 (h12 h1s) h2s
      · exact (hc hs1).2.1 x f1 f2 h1s (h21 h2s)
    · intro x1 f1 x2 f2 h1 h2
      rcases Set.mem_iUnion₂.mp h1 with ⟨s1, hs1, h1s⟩
      rcases Set.mem_iUnion₂.mp h2 with ⟨s2, hs2, h2s⟩
      rcases hch.total hs1 hs2 with h12 | h21
      · exact Set.mem_biUnion hs2 ((hc hs2).2.2.1 x1 f1 x2 f2 (h12 h1s) h2s)
      · exact Set.mem_biUnion hs1 ((hc hs1).2.2.1 x1 f1 x2 f2 h1s (h21 h2s))
    · intro r x f h1
      rcases Set.mem_iUnion₂.mp h1 with ⟨s1, hs1, h1s⟩
      exact Set.mem_biUnion hs1 ((hc hs1).2.2.2.1 r x f h1s)
    · intro x f h1
      rcases Set.mem_iUnion₂.mp h1 with ⟨s1, hs1, h1s⟩
      exact (hc hs1).2.2.2.2 x f h1s
  obtain ⟨M, _, hMmax⟩ := zorn_subset_nonempty { G | IsExt G } hchain G0 hG0
  have hM : IsExt M := hMmax.prop
  have hzero : ((0 : X), (0 : C(StoneSpace.{u}, ℝ))) ∈ M := by
    have h0 := hM.1 0
    simpa [map_zero] using h0
  have htot : ∀ x0 : X, ∃ f : C(StoneSpace.{u}, ℝ), (x0, f) ∈ M := by
    intro x0
    by_contra hnot
    let Low : Set C(StoneSpace.{u}, ℝ) :=
      { g | ∃ w : X, ∃ fw : C(StoneSpace.{u}, ℝ), (w, fw) ∈ M ∧
          g = fw - ‖w - x0‖ • (1 : C(StoneSpace.{u}, ℝ)) }
    have hLow_ne : Low.Nonempty := ⟨0 - ‖(0 : X) - x0‖ • 1, 0, 0, hzero, rfl⟩
    have hLow_bdd : ∀ w2 : X, ∀ fw2 : C(StoneSpace.{u}, ℝ), (w2, fw2) ∈ M →
        ∀ g ∈ Low, ∀ s : StoneSpace.{u}, g s ≤ (fw2 + ‖w2 - x0‖ • (1 : C(StoneSpace.{u}, ℝ))) s := by
      rintro w2 fw2 h2 g ⟨w1, fw1, h1, rfl⟩ s
      have hneg : (-w2, -fw2) ∈ M := by
        simpa using hM.2.2.2.1 (-1 : ℝ) w2 fw2 h2
      have hsub : (w1 - w2, fw1 - fw2) ∈ M := by
        simpa [sub_eq_add_neg] using hM.2.2.1 w1 fw1 (-w2) (-fw2) h1 hneg
      have hnorm : ‖fw1 - fw2‖ ≤ ‖w1 - w2‖ := hM.2.2.2.2 _ _ hsub
      have hpt : (fw1 - fw2) s ≤ ‖w1 - w2‖ :=
        (le_abs_self _).trans (by
          simpa [Real.norm_eq_abs] using (ContinuousMap.norm_coe_le_norm (fw1 - fw2) s).trans hnorm)
      have htri : ‖w1 - w2‖ ≤ ‖w1 - x0‖ + ‖w2 - x0‖ := by
        calc
          ‖w1 - w2‖ = ‖(w1 - x0) + (x0 - w2)‖ := by abel_nf
          _ ≤ ‖w1 - x0‖ + ‖x0 - w2‖ := norm_add_le _ _
          _ = ‖w1 - x0‖ + ‖w2 - x0‖ := by rw [norm_sub_rev x0 w2]
      simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.one_apply, smul_eq_mul, mul_one] at hpt ⊢
      linarith
    obtain ⟨z, hz_ge, hz_le⟩ :=
      continuousMap_exists_lub Low hLow_ne ⟨0 + ‖(0 : X) - x0‖ • 1, hLow_bdd 0 0 hzero⟩
    have hz_bounds : ∀ w fw, (w, fw) ∈ M → ∀ s : StoneSpace.{u},
        fw s - ‖w - x0‖ ≤ z s ∧ z s ≤ fw s + ‖w - x0‖ := by
      intro w fw hw s
      refine ⟨?_, ?_⟩
      · have h1 := hz_ge (fw - ‖w - x0‖ • 1) ⟨w, fw, hw, rfl⟩ s
        simpa [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply] using h1
      · have h2 := hz_le (fw + ‖w - x0‖ • 1) (hLow_bdd w fw hw) s
        simpa [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply] using h2
    let M' : Set (X × C(StoneSpace.{u}, ℝ)) :=
      { p | ∃ w fw, (w, fw) ∈ M ∧ ∃ t : ℝ, p = (w + t • x0, fw + t • z) }
    have hMM' : M ⊆ M' := fun ⟨w, fw⟩ hw => ⟨w, fw, hw, 0, by simp⟩
    have hM'ext : M' ∈ { G | IsExt G } := by
      refine ⟨fun y => hMM' (hM.1 y), ?_, ?_, ?_, ?_⟩
      · rintro x f1 f2 ⟨w1, fw1, h1, t1, hp1⟩ ⟨w2, fw2, h2, t2, hp2⟩
        rcases Prod.mk.inj hp1 with ⟨hx1, rfl⟩
        rcases Prod.mk.inj hp2 with ⟨hx2, rfl⟩
        have hteq : t1 = t2 := by
          by_contra hne
          have hsub_t : t1 - t2 ≠ 0 := sub_ne_zero.mpr hne
          have hneg : (-w1, -fw1) ∈ M := by simpa using hM.2.2.2.1 (-1 : ℝ) w1 fw1 h1
          have hw21 : (w2 - w1, fw2 - fw1) ∈ M := by
            simpa [sub_eq_add_neg] using hM.2.2.1 w2 fw2 (-w1) (-fw1) h2 hneg
          have hx0_eq : x0 = (t1 - t2)⁻¹ • (w2 - w1) := by
            have h12 : (t1 - t2) • x0 = w2 - w1 := by
              rw [sub_smul]
              calc
                t1 • x0 - t2 • x0 = (w1 + t1 • x0) - (w1 + t2 • x0) := by abel
                _ = (w2 + t2 • x0) - (w1 + t2 • x0) := by rw [hx1.symm.trans hx2]
                _ = w2 - w1 := by abel
            rw [← h12, inv_smul_smul₀ hsub_t]
          exact hnot ⟨(t1 - t2)⁻¹ • (fw2 - fw1),
            hx0_eq ▸ hM.2.2.2.1 (t1 - t2)⁻¹ (w2 - w1) (fw2 - fw1) hw21⟩
        subst hteq
        have hweq : w1 = w2 := add_right_cancel (hx1.symm.trans hx2)
        subst hweq
        rw [hM.2.1 w1 fw1 fw2 h1 h2]
      · rintro x1 f1 x2 f2 ⟨w1, fw1, h1, t1, hp1⟩ ⟨w2, fw2, h2, t2, hp2⟩
        rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
        refine ⟨w1 + w2, fw1 + fw2, hM.2.2.1 w1 fw1 w2 fw2 h1 h2, t1 + t2, ?_⟩
        refine Prod.ext ?_ ?_
        · change (w1 + t1 • x0) + (w2 + t2 • x0) = (w1 + w2) + (t1 + t2) • x0
          rw [add_smul]; abel
        · ext s
          simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
          ring
      · rintro c x f ⟨w, fw, h1, t, hp1⟩
        rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
        refine ⟨c • w, c • fw, hM.2.2.2.1 c w fw h1, c * t, ?_⟩
        ext1 <;> simp [smul_add, mul_smul]
      · rintro x f ⟨w, fw, hw, t, hp⟩
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        by_cases ht : t = 0
        · subst ht
          simpa using hM.2.2.2.2 w fw hw
        · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
          intro s
          rw [Real.norm_eq_abs, abs_le]
          have hwt : ((-t)⁻¹ • w, (-t)⁻¹ • fw) ∈ M := hM.2.2.2.1 (-t)⁻¹ w fw hw
          have hb := hz_bounds ((-t)⁻¹ • w) ((-t)⁻¹ • fw) hwt s
          have hnorm_eq : ‖(-t)⁻¹ • w - x0‖ = |t|⁻¹ * ‖w + t • x0‖ := by
            have h1 : (-t)⁻¹ • w - x0 = (-t)⁻¹ • (w + t • x0) := by
              rw [smul_add, smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ ht, neg_one_smul,
                sub_eq_add_neg]
            rw [h1, norm_smul, Real.norm_eq_abs, abs_inv, abs_neg]
          rw [hnorm_eq] at hb
          simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at hb ⊢
          rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
          · have habs : |t| = -t := abs_of_neg ht_neg
            have htp : 0 < -t := neg_pos.mpr ht_neg
            rw [habs] at hb
            have h1 := mul_le_mul_of_nonneg_left hb.1 htp.le
            have h2 := mul_le_mul_of_nonneg_left hb.2 htp.le
            have hmul1 : (-t) * ((-t)⁻¹ * fw s - (-t)⁻¹ * ‖w + t • x0‖) = fw s - ‖w + t • x0‖ := by
              field_simp [htp.ne']
              ring
            have hmul2 : (-t) * ((-t)⁻¹ * fw s + (-t)⁻¹ * ‖w + t • x0‖) = fw s + ‖w + t • x0‖ := by
              field_simp [htp.ne']
              ring
            rw [hmul1] at h1
            rw [hmul2] at h2
            constructor <;> linarith
          · have habs : |t| = t := abs_of_pos ht_pos
            rw [habs] at hb
            have h1 := mul_le_mul_of_nonneg_left hb.1 ht_pos.le
            have h2 := mul_le_mul_of_nonneg_left hb.2 ht_pos.le
            have hmul1 : t * ((-t)⁻¹ * fw s - t⁻¹ * ‖w + t • x0‖) = -fw s - ‖w + t • x0‖ := by
              field_simp [ht_pos.ne']
            have hmul2 : t * ((-t)⁻¹ * fw s + t⁻¹ * ‖w + t • x0‖) = -fw s + ‖w + t • x0‖ := by
              field_simp [ht_pos.ne']
            rw [hmul1] at h1
            rw [hmul2] at h2
            constructor <;> linarith
    have hM'M : M' ⊆ M := hMmax.le_of_ge hM'ext hMM'
    exact hnot ⟨z, hM'M ⟨0, 0, hzero, 1, by simp⟩⟩
  let Sfun : X → C(StoneSpace.{u}, ℝ) := fun x => Classical.choose (htot x)
  have hSmem : ∀ x, (x, Sfun x) ∈ M := fun x => Classical.choose_spec (htot x)
  let Slin : X →ₗ[ℝ] C(StoneSpace.{u}, ℝ) :=
    { toFun := Sfun
      map_add' := fun x1 x2 =>
        hM.2.1 (x1 + x2) (Sfun (x1 + x2)) (Sfun x1 + Sfun x2)
          (hSmem (x1 + x2)) (hM.2.2.1 x1 (Sfun x1) x2 (Sfun x2) (hSmem x1) (hSmem x2))
      map_smul' := fun c x =>
        hM.2.1 (c • x) (Sfun (c • x)) (c • Sfun x)
          (hSmem (c • x)) (hM.2.2.2.1 c x (Sfun x) (hSmem x)) }
  let S : X →L[ℝ] C(StoneSpace.{u}, ℝ) :=
    Slin.mkContinuous 1 fun x => by
      change ‖Sfun x‖ ≤ 1 * ‖x‖
      simpa using hM.2.2.2.2 x (Sfun x) (hSmem x)
  have hSext : ∀ y : Y, S (y : X) = T y := fun y =>
    hM.2.1 (y : X) (Sfun (y : X)) (T y) (hSmem (y : X)) (hM.1 y)
  have hSle : ‖S‖ ≤ 1 := LinearMap.mkContinuous_norm_le Slin zero_le_one _
  have hSge : 1 ≤ ‖S‖ := by
    rw [← hT]
    refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg S) fun y => ?_
    rw [← hSext y]
    exact S.le_opNorm (y : X)
  exact ⟨S, le_antisymm hSle hSge, hSext⟩

/-- Transfer `1`-injectivity along the isometric equivalence `meagerLpEquiv`. -/
theorem meagerLp_injective :
    letI : MeasurableSpace StoneSpace.{u} := meagerMeasurableSpace.{u}
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (Y : Submodule ℝ X) (T : Y →L[ℝ] MeasureTheory.Lp ℝ ⊤ meagerMeasure.{u}),
      ‖T‖ = 1 →
      ∃ S : X →L[ℝ] MeasureTheory.Lp ℝ ⊤ meagerMeasure.{u},
        ‖S‖ = 1 ∧ ∀ y : Y, S (y : X) = T y := by
  let : MeasurableSpace StoneSpace.{u} := meagerMeasurableSpace.{u}
  intro X _ _ _ Y T hT
  let Φ := meagerLpEquiv.{u}
  let T0 : Y →L[ℝ] C(StoneSpace.{u}, ℝ) :=
    Φ.symm.toLinearIsometry.toContinuousLinearMap.comp T
  have hT0 : ‖T0‖ = 1 := by
    have heq : ‖T0‖ = ‖T‖ := by
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound T0 (norm_nonneg T) fun y => ?_
        change ‖Φ.symm (T y)‖ ≤ ‖T‖ * ‖y‖
        rw [Φ.symm.norm_map]
        exact T.le_opNorm y
      · refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg T0) fun y => ?_
        have h1 := T0.le_opNorm y
        change ‖Φ.symm (T y)‖ ≤ ‖T0‖ * ‖y‖ at h1
        rwa [Φ.symm.norm_map] at h1
    rw [heq, hT]
  obtain ⟨S0, hS0_norm, hS0_ext⟩ := continuousMap_injective X Y T0 hT0
  let S : X →L[ℝ] MeasureTheory.Lp ℝ ⊤ meagerMeasure.{u} :=
    Φ.toLinearIsometry.toContinuousLinearMap.comp S0
  refine ⟨S, ?_, ?_⟩
  · have heq : ‖S‖ = ‖S0‖ := by
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound S (norm_nonneg S0) fun x => ?_
        change ‖Φ (S0 x)‖ ≤ ‖S0‖ * ‖x‖
        rw [Φ.norm_map]
        exact S0.le_opNorm x
      · refine ContinuousLinearMap.opNorm_le_bound S0 (norm_nonneg S) fun x => ?_
        have h1 := S.le_opNorm x
        change ‖Φ (S0 x)‖ ≤ ‖S‖ * ‖x‖ at h1
        rwa [Φ.norm_map] at h1
    rw [heq, hS0_norm]
  · intro y
    change Φ (S0 (y : X)) = T y
    rw [hS0_ext y]
    exact Φ.apply_symm_apply (T y)

private abbrev CS : Type u := C(StoneSpace.{u}, ℝ)
private abbrev CSDual : Type u := CS.{u} →L[ℝ] ℝ

private def IsNonneg (f : CS.{u}) : Prop := ∀ x, 0 ≤ f x
private def cLe (f g : CS.{u}) : Prop := ∀ x, f x ≤ g x

private def cPos (f : CS.{u}) : CS.{u} :=
  ⟨fun x => max (f x) 0, f.continuous.max continuous_const⟩

private def cNeg (f : CS.{u}) : CS.{u} :=
  ⟨fun x => max (-f x) 0, f.continuous.neg.max continuous_const⟩

private def cAbs (f : CS.{u}) : CS.{u} :=
  ⟨fun x => |f x|, f.continuous.abs⟩

private def cMin (f g : CS.{u}) : CS.{u} :=
  ⟨fun x => min (f x) (g x), f.continuous.min g.continuous⟩

private def cMax (f g : CS.{u}) : CS.{u} :=
  ⟨fun x => max (f x) (g x), f.continuous.max g.continuous⟩

private lemma isNonneg_zero : IsNonneg (0 : CS.{u}) := fun _ => le_rfl
private lemma isNonneg_one : IsNonneg (1 : CS.{u}) := fun _ => zero_le_one
private lemma isNonneg_cPos (f : CS.{u}) : IsNonneg (cPos f) := fun _ => le_max_right _ _
private lemma isNonneg_cNeg (f : CS.{u}) : IsNonneg (cNeg f) := fun _ => le_max_right _ _
private lemma isNonneg_cAbs (f : CS.{u}) : IsNonneg (cAbs f) := fun _ => abs_nonneg _

private lemma isNonneg_add {f g : CS.{u}} (hf : IsNonneg f) (hg : IsNonneg g) :
    IsNonneg (f + g) := fun x => add_nonneg (hf x) (hg x)

private lemma isNonneg_smul {r : ℝ} {f : CS.{u}} (hr : 0 ≤ r) (hf : IsNonneg f) :
    IsNonneg (r • f) := fun x => mul_nonneg hr (hf x)

private lemma isNonneg_sub_of_cLe {f g : CS.{u}} (h : cLe f g) : IsNonneg (g - f) :=
  fun x => sub_nonneg.mpr (h x)

private lemma cPos_sub_cNeg (f : CS.{u}) : cPos f - cNeg f = f := by
  ext x
  simp only [ContinuousMap.sub_apply, cPos, cNeg, ContinuousMap.coe_mk]
  by_cases hx : 0 ≤ f x
  · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

private lemma cPos_add_cNeg (f : CS.{u}) : cPos f + cNeg f = cAbs f := by
  ext x
  simp only [ContinuousMap.add_apply, cPos, cNeg, cAbs, ContinuousMap.coe_mk]
  by_cases hx : 0 ≤ f x
  · rw [max_eq_left hx, max_eq_right (by linarith), abs_of_nonneg hx]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_neg (lt_of_not_ge hx)]; ring

private lemma cPos_of_isNonneg {f : CS.{u}} (hf : IsNonneg f) : cPos f = f := by
  ext x
  exact max_eq_left (hf x)

private lemma cNeg_of_isNonneg {f : CS.{u}} (hf : IsNonneg f) : cNeg f = 0 := by
  ext x
  exact max_eq_right (neg_nonpos.mpr (hf x))

private lemma norm_cPos_le (f : CS.{u}) : ‖cPos f‖ ≤ ‖f‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg f)]
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (isNonneg_cPos f x)]
  have hx : |f x| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x
  exact max_le ((le_abs_self _).trans hx) (norm_nonneg f)

private lemma norm_cNeg_le (f : CS.{u}) : ‖cNeg f‖ ≤ ‖f‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg f)]
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (isNonneg_cNeg f x)]
  have hx : |f x| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x
  exact max_le ((neg_le_abs _).trans hx) (norm_nonneg f)

private lemma norm_one_le : ‖(1 : CS.{u})‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro x
  simp

private def IsPosFunc (μ : CSDual.{u}) : Prop :=
  ∀ f : CS.{u}, IsNonneg f → 0 ≤ μ f

private def funcLe (μ ν : CSDual.{u}) : Prop :=
  ∀ f : CS.{u}, IsNonneg f → μ f ≤ ν f

private lemma isPosFunc_mono {μ : CSDual.{u}} (hμ : IsPosFunc μ)
    {f g : CS.{u}} (hfg : cLe f g) : μ f ≤ μ g := by
  have h := hμ (g - f) (isNonneg_sub_of_cLe hfg)
  rw [map_sub] at h
  linarith

private lemma isPosFunc_add {μ ν : CSDual.{u}} (hμ : IsPosFunc μ) (hν : IsPosFunc ν) :
    IsPosFunc (μ + ν) := fun f hf => add_nonneg (hμ f hf) (hν f hf)

private lemma isPosFunc_smul {r : ℝ} {μ : CSDual.{u}} (hr : 0 ≤ r) (hμ : IsPosFunc μ) :
    IsPosFunc (r • μ) := fun f hf => mul_nonneg hr (hμ f hf)

private lemma isPosFunc_norm_eq_one {μ : CSDual.{u}} (hμ : IsPosFunc μ) :
    ‖μ‖ = μ 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound μ (hμ 1 isNonneg_one) fun f => ?_
    rw [Real.norm_eq_abs, abs_le]
    have hle1 : cLe f (‖f‖ • (1 : CS.{u})) := fun x => by
      simp only [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
      exact (le_abs_self (f x)).trans
        (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x)
    have hle2 : cLe (-(‖f‖ • (1 : CS.{u}))) f := fun x => by
      simp only [ContinuousMap.neg_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one]
      have hx : |f x| ≤ ‖f‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x
      linarith [neg_abs_le (f x)]
    have h1 := isPosFunc_mono hμ hle1
    have h2 := isPosFunc_mono hμ hle2
    rw [map_smul, smul_eq_mul] at h1
    rw [map_neg, map_smul, smul_eq_mul] at h2
    constructor <;> linarith
  · have h1 := μ.le_opNorm (1 : CS.{u})
    rw [Real.norm_eq_abs] at h1
    exact ((le_abs_self _).trans h1).trans
      (mul_le_of_le_one_right (norm_nonneg μ) norm_one_le)

private lemma isPosFunc_eq_zero_of_one {μ : CSDual.{u}} (hμ : IsPosFunc μ) (h1 : μ 1 = 0) :
    μ = 0 := by
  ext f
  have hbd := μ.le_opNorm f
  rw [isPosFunc_norm_eq_one hμ, h1, zero_mul, Real.norm_eq_abs] at hbd
  exact abs_nonpos_iff.mp hbd

private lemma csDual_norm_pos {φ : CSDual.{u}} (hφ : φ ≠ 0) : 0 < ‖φ‖ := by
  refine lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg φ) ?_
  intro h0
  apply hφ
  ext f
  have hbd := φ.le_opNorm f
  rw [← h0, zero_mul, Real.norm_eq_abs] at hbd
  exact abs_nonpos_iff.mp hbd

/-- Extend an additive, positively homogeneous, bounded functional on the positive cone of
`C(StoneSpace, ℝ)` to a bounded linear functional `CSDual`. -/
private noncomputable def mkPosDual (ψ : CS.{u} → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hnonneg : ∀ f, IsNonneg f → 0 ≤ ψ f)
    (hbdd : ∀ f, IsNonneg f → ψ f ≤ C * ‖f‖)
    (hadd : ∀ f g, IsNonneg f → IsNonneg g → ψ (f + g) = ψ f + ψ g)
    (hsmul : ∀ (r : ℝ) f, 0 ≤ r → IsNonneg f → ψ (r • f) = r * ψ f) :
    CSDual.{u} := by
  have hdiff : ∀ a1 b1 a2 b2 : CS.{u},
      IsNonneg a1 → IsNonneg b1 → IsNonneg a2 → IsNonneg b2 →
      a1 - b1 = a2 - b2 → ψ a1 - ψ b1 = ψ a2 - ψ b2 := by
    intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 heq
    have hsum : a1 + b2 = a2 + b1 := by
      have h1 := congrArg (fun x => x + (b1 + b2)) heq
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1
    have hval := congrArg ψ hsum
    rw [hadd a1 b2 ha1 hb2, hadd a2 b1 ha2 hb1] at hval
    linarith
  let lin : CS.{u} →ₗ[ℝ] ℝ :=
    { toFun := fun f => ψ (cPos f) - ψ (cNeg f)
      map_add' := fun f g => by
        have heq : cPos (f + g) - cNeg (f + g) = (cPos f + cPos g) - (cNeg f + cNeg g) := by
          rw [cPos_sub_cNeg]
          ext s
          have hf := congrArg (fun u : CS.{u} => u s) (cPos_sub_cNeg f)
          have hg := congrArg (fun u : CS.{u} => u s) (cPos_sub_cNeg g)
          simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply] at hf hg ⊢
          linarith
        have h := hdiff (cPos (f + g)) (cNeg (f + g)) (cPos f + cPos g) (cNeg f + cNeg g)
          (isNonneg_cPos _) (isNonneg_cNeg _)
          (isNonneg_add (isNonneg_cPos _) (isNonneg_cPos _))
          (isNonneg_add (isNonneg_cNeg _) (isNonneg_cNeg _)) heq
        rw [h, hadd _ _ (isNonneg_cPos f) (isNonneg_cPos g),
          hadd _ _ (isNonneg_cNeg f) (isNonneg_cNeg g)]
        ring
      map_smul' := fun r f => by
        simp only [RingHom.id_apply, smul_eq_mul]
        by_cases hr : 0 ≤ r
        · have heq : cPos (r • f) - cNeg (r • f) = r • cPos f - r • cNeg f := by
            rw [cPos_sub_cNeg, ← smul_sub, cPos_sub_cNeg]
          have h := hdiff _ _ _ _ (isNonneg_cPos _) (isNonneg_cNeg _)
            (isNonneg_smul hr (isNonneg_cPos f)) (isNonneg_smul hr (isNonneg_cNeg f)) heq
          rw [h, hsmul r _ hr (isNonneg_cPos f), hsmul r _ hr (isNonneg_cNeg f)]
          ring
        · have hr' : 0 ≤ -r := by linarith
          have heq : cPos (r • f) - cNeg (r • f) = (-r) • cNeg f - (-r) • cPos f := by
            rw [cPos_sub_cNeg, ← smul_sub, neg_smul, ← smul_neg, neg_sub, cPos_sub_cNeg]
          have h := hdiff _ _ _ _ (isNonneg_cPos _) (isNonneg_cNeg _)
            (isNonneg_smul hr' (isNonneg_cNeg f)) (isNonneg_smul hr' (isNonneg_cPos f)) heq
          rw [h, hsmul (-r) _ hr' (isNonneg_cNeg f), hsmul (-r) _ hr' (isNonneg_cPos f)]
          ring }
  refine lin.mkContinuous C fun f => ?_
  change |ψ (cPos f) - ψ (cNeg f)| ≤ C * ‖f‖
  have hp0 : 0 ≤ ψ (cPos f) := hnonneg _ (isNonneg_cPos f)
  have hn0 : 0 ≤ ψ (cNeg f) := hnonneg _ (isNonneg_cNeg f)
  have hp1 : ψ (cPos f) ≤ C * ‖f‖ :=
    (hbdd _ (isNonneg_cPos f)).trans (mul_le_mul_of_nonneg_left (norm_cPos_le f) hC)
  have hn1 : ψ (cNeg f) ≤ C * ‖f‖ :=
    (hbdd _ (isNonneg_cNeg f)).trans (mul_le_mul_of_nonneg_left (norm_cNeg_le f) hC)
  rw [abs_le]
  constructor <;> linarith

private lemma mkPosDual_apply_of_nonneg (ψ : CS.{u} → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hnonneg : ∀ f, IsNonneg f → 0 ≤ ψ f)
    (hbdd : ∀ f, IsNonneg f → ψ f ≤ C * ‖f‖)
    (hadd : ∀ f g, IsNonneg f → IsNonneg g → ψ (f + g) = ψ f + ψ g)
    (hsmul : ∀ (r : ℝ) f, 0 ≤ r → IsNonneg f → ψ (r • f) = r * ψ f)
    {f : CS.{u}} (hf : IsNonneg f) :
    mkPosDual ψ C hC hnonneg hbdd hadd hsmul f = ψ f := by
  change ψ (cPos f) - ψ (cNeg f) = ψ f
  have h0 : ψ 0 = 0 := by
    have := hsmul 0 0 le_rfl isNonneg_zero
    simpa using this
  rw [cPos_of_isNonneg hf, cNeg_of_isNonneg hf, h0, sub_zero]

private lemma mkPosDual_isPosFunc (ψ : CS.{u} → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hnonneg : ∀ f, IsNonneg f → 0 ≤ ψ f)
    (hbdd : ∀ f, IsNonneg f → ψ f ≤ C * ‖f‖)
    (hadd : ∀ f g, IsNonneg f → IsNonneg g → ψ (f + g) = ψ f + ψ g)
    (hsmul : ∀ (r : ℝ) f, 0 ≤ r → IsNonneg f → ψ (r • f) = r * ψ f) :
    IsPosFunc (mkPosDual ψ C hC hnonneg hbdd hadd hsmul) := fun f hf => by
  rw [mkPosDual_apply_of_nonneg ψ C hC hnonneg hbdd hadd hsmul hf]
  exact hnonneg f hf

/-! ### Jordan Decomposition of `CSDual` -/

private noncomputable def posVal (μ : CSDual.{u}) (f : CS.{u}) : ℝ :=
  sSup { r : ℝ | ∃ g : CS.{u}, IsNonneg g ∧ cLe g f ∧ μ g = r }

private lemma posVal_bddAbove (μ : CSDual.{u}) {f : CS.{u}} (_hf : IsNonneg f) :
    BddAbove { r : ℝ | ∃ g : CS.{u}, IsNonneg g ∧ cLe g f ∧ μ g = r } := by
  refine ⟨‖μ‖ * ‖f‖, ?_⟩
  rintro _ ⟨g, hg0, hgf, rfl⟩
  have hgn : ‖g‖ ≤ ‖f‖ := by
    rw [ContinuousMap.norm_le g (norm_nonneg f)]
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
    exact (hgf x).trans ((le_abs_self (f x)).trans
      (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x))
  exact ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using μ.le_opNorm g)).trans
    (mul_le_mul_of_nonneg_left hgn (norm_nonneg μ))

private lemma posVal_nonempty (μ : CSDual.{u}) {f : CS.{u}} (hf : IsNonneg f) :
    { r : ℝ | ∃ g : CS.{u}, IsNonneg g ∧ cLe g f ∧ μ g = r }.Nonempty :=
  ⟨0, 0, isNonneg_zero, hf, map_zero μ⟩

private lemma le_posVal (μ : CSDual.{u}) {f g : CS.{u}} (hf : IsNonneg f)
    (hg0 : IsNonneg g) (hgf : cLe g f) : μ g ≤ posVal μ f :=
  le_csSup (posVal_bddAbove μ hf) ⟨g, hg0, hgf, rfl⟩

private lemma posVal_nonneg (μ : CSDual.{u}) {f : CS.{u}} (hf : IsNonneg f) :
    0 ≤ posVal μ f := by
  simpa [map_zero] using le_posVal μ hf isNonneg_zero hf

private lemma posVal_le_norm (μ : CSDual.{u}) {f : CS.{u}} (hf : IsNonneg f) :
    posVal μ f ≤ ‖μ‖ * ‖f‖ := by
  refine csSup_le (posVal_nonempty μ hf) ?_
  rintro _ ⟨g, hg0, hgf, rfl⟩
  have hgn : ‖g‖ ≤ ‖f‖ := by
    rw [ContinuousMap.norm_le g (norm_nonneg f)]
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
    exact (hgf x).trans ((le_abs_self (f x)).trans
      (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x))
  exact ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using μ.le_opNorm g)).trans
    (mul_le_mul_of_nonneg_left hgn (norm_nonneg μ))

private lemma posVal_add (μ : CSDual.{u}) {f1 f2 : CS.{u}}
    (hf1 : IsNonneg f1) (hf2 : IsNonneg f2) :
    posVal μ (f1 + f2) = posVal μ f1 + posVal μ f2 := by
  apply le_antisymm
  · refine csSup_le (posVal_nonempty μ (isNonneg_add hf1 hf2)) ?_
    rintro _ ⟨g, hg0, hgf, rfl⟩
    let g1 : CS.{u} := cMin g f1
    let g2 : CS.{u} := g - g1
    have hg1_0 : IsNonneg g1 := fun x => le_min (hg0 x) (hf1 x)
    have hg1_le : cLe g1 f1 := fun x => min_le_right _ _
    have hg2_0 : IsNonneg g2 := fun x => sub_nonneg.mpr (min_le_left _ _)
    have hg2_le : cLe g2 f2 := fun x => by
      change g x - min (g x) (f1 x) ≤ f2 x
      by_cases h : g x ≤ f1 x
      · rw [min_eq_left h]; linarith [hf2 x]
      · rw [min_eq_right (le_of_not_ge h)]
        have := hgf x
        simp only [ContinuousMap.add_apply] at this
        linarith
    have hsum : g = g1 + g2 := by ext x; simp [g2]
    rw [hsum, map_add]
    exact add_le_add (le_posVal μ hf1 hg1_0 hg1_le) (le_posVal μ hf2 hg2_0 hg2_le)
  · have hstep : ∀ r1 ∈ { r | ∃ g, IsNonneg g ∧ cLe g f1 ∧ μ g = r },
        ∀ r2 ∈ { r | ∃ g, IsNonneg g ∧ cLe g f2 ∧ μ g = r },
        r1 + r2 ≤ posVal μ (f1 + f2) := by
      rintro _ ⟨g1, hg1_0, hg1_le, rfl⟩ _ ⟨g2, hg2_0, hg2_le, rfl⟩
      rw [← map_add]
      exact le_posVal μ (isNonneg_add hf1 hf2) (isNonneg_add hg1_0 hg2_0)
        fun x => add_le_add (hg1_le x) (hg2_le x)
    have h1 : ∀ r1 ∈ { r | ∃ g, IsNonneg g ∧ cLe g f1 ∧ μ g = r },
        r1 + posVal μ f2 ≤ posVal μ (f1 + f2) := fun r1 hr1 => by
      have : posVal μ f2 ≤ posVal μ (f1 + f2) - r1 :=
        csSup_le (posVal_nonempty μ hf2) fun r2 hr2 => by linarith [hstep r1 hr1 r2 hr2]
      linarith
    have : posVal μ f1 ≤ posVal μ (f1 + f2) - posVal μ f2 :=
      csSup_le (posVal_nonempty μ hf1) fun r1 hr1 => by linarith [h1 r1 hr1]
    linarith

private lemma posVal_smul (μ : CSDual.{u}) {r : ℝ} {f : CS.{u}}
    (hr : 0 ≤ r) (hf : IsNonneg f) :
    posVal μ (r • f) = r * posVal μ f := by
  rcases eq_or_lt_of_le hr with rfl | hrp
  · simp only [zero_smul, zero_mul]
    apply le_antisymm
    · refine csSup_le (posVal_nonempty μ isNonneg_zero) ?_
      rintro _ ⟨g, hg0, hgf, rfl⟩
      have hg : g = 0 := by ext x; exact le_antisymm (hgf x) (hg0 x)
      simp [hg]
    · exact posVal_nonneg μ isNonneg_zero
  · apply le_antisymm
    · refine csSup_le (posVal_nonempty μ (isNonneg_smul hr hf)) ?_
      rintro _ ⟨g, hg0, hgf, rfl⟩
      have h1 : μ (r⁻¹ • g) ≤ posVal μ f :=
        le_posVal μ hf (isNonneg_smul (inv_nonneg.mpr hr) hg0) fun x => by
          have := hgf x
          simp only [ContinuousMap.smul_apply, smul_eq_mul] at this ⊢
          rw [inv_mul_le_iff₀ hrp]
          exact this
      rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hrp] at h1
      exact h1
    · rw [← le_div_iff₀' hrp]
      refine csSup_le (posVal_nonempty μ hf) ?_
      rintro _ ⟨g, hg0, hgf, rfl⟩
      rw [le_div_iff₀' hrp]
      have h1 := le_posVal μ (isNonneg_smul hr hf) (isNonneg_smul hr hg0) fun x =>
        mul_le_mul_of_nonneg_left (hgf x) hr
      rwa [map_smul, smul_eq_mul] at h1

private noncomputable def dualPos (μ : CSDual.{u}) : CSDual.{u} :=
  mkPosDual (posVal μ) ‖μ‖ (norm_nonneg μ)
    (fun _ hf => posVal_nonneg μ hf)
    (fun _ hf => posVal_le_norm μ hf)
    (fun _ _ hf hg => posVal_add μ hf hg)
    (fun _ _ hr hf => posVal_smul μ hr hf)

private noncomputable def dualNeg (μ : CSDual.{u}) : CSDual.{u} :=
  dualPos μ - μ

private noncomputable def dualAbs (μ : CSDual.{u}) : CSDual.{u} :=
  dualPos μ + dualNeg μ

private lemma dualPos_isPosFunc (μ : CSDual.{u}) : IsPosFunc (dualPos μ) :=
  mkPosDual_isPosFunc _ _ _ _ _ _ _

private lemma dualPos_apply_of_nonneg (μ : CSDual.{u}) {f : CS.{u}} (hf : IsNonneg f) :
    dualPos μ f = posVal μ f :=
  mkPosDual_apply_of_nonneg _ _ _ _ _ _ _ hf

private lemma dualNeg_isPosFunc (μ : CSDual.{u}) : IsPosFunc (dualNeg μ) := fun f hf => by
  change dualPos μ f - μ f ≥ 0
  rw [dualPos_apply_of_nonneg μ hf]
  linarith [le_posVal μ hf hf (fun _ => le_rfl)]

private lemma dualAbs_isPosFunc (μ : CSDual.{u}) : IsPosFunc (dualAbs μ) :=
  isPosFunc_add (dualPos_isPosFunc μ) (dualNeg_isPosFunc μ)

private lemma dualPos_sub_dualNeg (μ : CSDual.{u}) : dualPos μ - dualNeg μ = μ := by
  unfold dualNeg
  abel

private lemma abs_apply_le_dualAbs (μ : CSDual.{u}) (f : CS.{u}) :
    |μ f| ≤ dualAbs μ (cAbs f) := by
  have h1 : μ f = dualPos μ (cPos f) - dualPos μ (cNeg f) - (dualNeg μ (cPos f) - dualNeg μ (cNeg f)) := by
    have hsub := dualPos_sub_dualNeg μ
    have hfg := cPos_sub_cNeg f
    conv_lhs => rw [← hsub, ← hfg]
    simp only [map_sub, sub_apply]
    ring
  have h2 : dualAbs μ (cAbs f) =
      dualPos μ (cPos f) + dualPos μ (cNeg f) + dualNeg μ (cPos f) + dualNeg μ (cNeg f) := by
    rw [← cPos_add_cNeg f]
    unfold dualAbs
    simp only [add_apply, map_add]
    ring
  have hp1 := dualPos_isPosFunc μ (cPos f) (isNonneg_cPos f)
  have hp2 := dualPos_isPosFunc μ (cNeg f) (isNonneg_cNeg f)
  have hn1 := dualNeg_isPosFunc μ (cPos f) (isNonneg_cPos f)
  have hn2 := dualNeg_isPosFunc μ (cNeg f) (isNonneg_cNeg f)
  rw [h1, h2, abs_le]
  constructor <;> linarith

private lemma dualAbs_one_eq_norm (μ : CSDual.{u}) : dualAbs μ 1 = ‖μ‖ := by
  apply le_antisymm
  · have hval : dualAbs μ 1 = 2 * posVal μ 1 - μ 1 := by
      unfold dualAbs dualNeg
      simp only [add_apply, sub_apply]
      rw [dualPos_apply_of_nonneg μ isNonneg_one]
      ring
    rw [hval]
    have hle : posVal μ 1 ≤ (‖μ‖ + μ 1) / 2 := by
      refine csSup_le (posVal_nonempty μ isNonneg_one) ?_
      rintro _ ⟨g, hg0, hg1, rfl⟩
      have hnorm : ‖(2 : ℝ) • g - (1 : CS.{u})‖ ≤ 1 := by
        rw [ContinuousMap.norm_le _ zero_le_one]
        intro x
        rw [Real.norm_eq_abs, abs_le]
        have hx0 := hg0 x
        have hx1 := hg1 x
        simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
          smul_eq_mul] at hx1 ⊢
        constructor <;> linarith
      have hbd := μ.le_opNorm ((2 : ℝ) • g - 1)
      rw [Real.norm_eq_abs] at hbd
      have hle' : μ ((2 : ℝ) • g - 1) ≤ ‖μ‖ :=
        ((le_abs_self _).trans hbd).trans (mul_le_of_le_one_right (norm_nonneg μ) hnorm)
      rw [map_sub, map_smul, smul_eq_mul] at hle'
      linarith
    linarith
  · refine ContinuousLinearMap.opNorm_le_bound μ (dualAbs_isPosFunc μ 1 isNonneg_one) fun f => ?_
    rw [Real.norm_eq_abs]
    have h1 := abs_apply_le_dualAbs μ f
    have hle : cLe (cAbs f) (‖f‖ • (1 : CS.{u})) := fun x => by
      simp only [cAbs, ContinuousMap.coe_mk, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one]
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x
    have h2 := isPosFunc_mono (dualAbs_isPosFunc μ) hle
    rw [map_smul, smul_eq_mul] at h2
    linarith

/-! ### Lattice Infimum & Disjointness on Positive Functionals -/

private noncomputable def infVal (μ ν : CSDual.{u}) (f : CS.{u}) : ℝ :=
  sInf { r : ℝ | ∃ g : CS.{u}, IsNonneg g ∧ cLe g f ∧ μ g + ν (f - g) = r }

private lemma infVal_bddBelow {μ ν : CSDual.{u}} (hμ : IsPosFunc μ) (hν : IsPosFunc ν)
    {f : CS.{u}} :
    BddBelow { r : ℝ | ∃ g : CS.{u}, IsNonneg g ∧ cLe g f ∧ μ g + ν (f - g) = r } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨g, hg0, hgf, rfl⟩
  exact add_nonneg (hμ g hg0) (hν (f - g) (isNonneg_sub_of_cLe hgf))

private lemma infVal_nonempty (μ ν : CSDual.{u}) {f : CS.{u}} (hf : IsNonneg f) :
    { r : ℝ | ∃ g : CS.{u}, IsNonneg g ∧ cLe g f ∧ μ g + ν (f - g) = r }.Nonempty :=
  ⟨ν f, 0, isNonneg_zero, hf, by simp⟩

private lemma infVal_le {μ ν : CSDual.{u}} (hμ : IsPosFunc μ) (hν : IsPosFunc ν)
    {f g : CS.{u}} (hg0 : IsNonneg g) (hgf : cLe g f) :
    infVal μ ν f ≤ μ g + ν (f - g) :=
  csInf_le (infVal_bddBelow hμ hν) ⟨g, hg0, hgf, rfl⟩

private lemma infVal_nonneg {μ ν : CSDual.{u}} (hμ : IsPosFunc μ) (hν : IsPosFunc ν)
    {f : CS.{u}} (hf : IsNonneg f) : 0 ≤ infVal μ ν f :=
  le_csInf (infVal_nonempty μ ν hf) fun _ ⟨g, hg0, hgf, hr⟩ =>
    hr ▸ add_nonneg (hμ g hg0) (hν (f - g) (isNonneg_sub_of_cLe hgf))

private lemma infVal_le_left {μ ν : CSDual.{u}} (hμ : IsPosFunc μ) (hν : IsPosFunc ν)
    {f : CS.{u}} (hf : IsNonneg f) : infVal μ ν f ≤ μ f := by
  simpa [sub_self, map_zero] using infVal_le hμ hν hf (fun _ => le_rfl)

private lemma infVal_le_right {μ ν : CSDual.{u}} (hμ : IsPosFunc μ) (hν : IsPosFunc ν)
    {f : CS.{u}} (hf : IsNonneg f) : infVal μ ν f ≤ ν f := by
  simpa [map_zero, sub_zero] using infVal_le hμ hν isNonneg_zero hf

private lemma infVal_add {μ ν : CSDual.{u}} (hμ : IsPosFunc μ) (hν : IsPosFunc ν)
    {f1 f2 : CS.{u}} (hf1 : IsNonneg f1) (hf2 : IsNonneg f2) :
    infVal μ ν (f1 + f2) = infVal μ ν f1 + infVal μ ν f2 := by
  apply le_antisymm
  · have hstep : ∀ r1 ∈ { r | ∃ g, IsNonneg g ∧ cLe g f1 ∧ μ g + ν (f1 - g) = r },
        ∀ r2 ∈ { r | ∃ g, IsNonneg g ∧ cLe g f2 ∧ μ g + ν (f2 - g) = r },
        infVal μ ν (f1 + f2) ≤ r1 + r2 := by
      rintro _ ⟨g1, hg1_0, hg1_le, rfl⟩ _ ⟨g2, hg2_0, hg2_le, rfl⟩
      have h := infVal_le hμ hν (f := f1 + f2) (isNonneg_add hg1_0 hg2_0)
        (fun x => add_le_add (hg1_le x) (hg2_le x))
      have heq : (f1 + f2) - (g1 + g2) = (f1 - g1) + (f2 - g2) := by abel
      rw [heq, map_add, map_add] at h
      linarith
    have h1 : ∀ r1 ∈ { r | ∃ g, IsNonneg g ∧ cLe g f1 ∧ μ g + ν (f1 - g) = r },
        infVal μ ν (f1 + f2) - r1 ≤ infVal μ ν f2 := fun r1 hr1 =>
      le_csInf (infVal_nonempty μ ν hf2) fun r2 hr2 => by linarith [hstep r1 hr1 r2 hr2]
    have : infVal μ ν (f1 + f2) - infVal μ ν f2 ≤ infVal μ ν f1 :=
      le_csInf (infVal_nonempty μ ν hf1) fun r1 hr1 => by linarith [h1 r1 hr1]
    linarith
  · refine le_csInf (infVal_nonempty μ ν (isNonneg_add hf1 hf2)) ?_
    rintro _ ⟨g, hg0, hgf, rfl⟩
    let g1 : CS.{u} := cMin g f1
    let g2 : CS.{u} := g - g1
    have hg1_0 : IsNonneg g1 := fun x => le_min (hg0 x) (hf1 x)
    have hg1_le : cLe g1 f1 := fun x => min_le_right _ _
    have hg2_0 : IsNonneg g2 := fun x => sub_nonneg.mpr (min_le_left _ _)
    have hg2_le : cLe g2 f2 := fun x => by
      change g x - min (g x) (f1 x) ≤ f2 x
      by_cases h : g x ≤ f1 x
      · rw [min_eq_left h]; linarith [hf2 x]
      · rw [min_eq_right (le_of_not_ge h)]
        have := hgf x
        simp only [ContinuousMap.add_apply] at this
        linarith
    have hsum : g = g1 + g2 := by ext x; simp [g2]
    have hsub : (f1 + f2) - g = (f1 - g1) + (f2 - g2) := by rw [hsum]; abel
    rw [hsub, hsum, map_add, map_add]
    have h1 := infVal_le hμ hν hg1_0 hg1_le
    have h2 := infVal_le hμ hν hg2_0 hg2_le
    linarith

private lemma infVal_smul {μ ν : CSDual.{u}} (hμ : IsPosFunc μ) (hν : IsPosFunc ν)
    {r : ℝ} {f : CS.{u}} (hr : 0 ≤ r) (hf : IsNonneg f) :
    infVal μ ν (r • f) = r * infVal μ ν f := by
  rcases eq_or_lt_of_le hr with rfl | hrp
  · simp only [zero_smul, zero_mul]
    apply le_antisymm
    · simpa [map_zero] using infVal_le_left hμ hν isNonneg_zero
    · exact infVal_nonneg hμ hν isNonneg_zero
  · apply le_antisymm
    · rw [← div_le_iff₀' hrp]
      refine le_csInf (infVal_nonempty μ ν hf) ?_
      rintro _ ⟨g, hg0, hgf, rfl⟩
      rw [div_le_iff₀' hrp]
      have h := infVal_le hμ hν (f := r • f) (isNonneg_smul hr hg0)
        (fun x => mul_le_mul_of_nonneg_left (hgf x) hr)
      rw [← smul_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
      linarith
    · refine le_csInf (infVal_nonempty μ ν (isNonneg_smul hr hf)) ?_
      rintro _ ⟨g, hg0, hgf, rfl⟩
      have h := infVal_le hμ hν (isNonneg_smul (inv_nonneg.mpr hr) hg0) fun x => by
        have := hgf x
        simp only [ContinuousMap.smul_apply, smul_eq_mul] at this ⊢
        rw [inv_mul_le_iff₀ hrp]
        exact this
      have hsub : f - r⁻¹ • g = r⁻¹ • (r • f - g) := by
        rw [smul_sub, inv_smul_smul₀ hrp.ne']
      rw [hsub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
      have hmul := mul_le_mul_of_nonneg_left h hr
      have hsimp : r * (r⁻¹ * μ g + r⁻¹ * ν (r • f - g)) = μ g + ν (r • f - g) := by
        field_simp [hrp.ne']
      linarith

private noncomputable def dualInf {μ ν : CSDual.{u}} (hμ : IsPosFunc μ) (hν : IsPosFunc ν) :
    CSDual.{u} :=
  mkPosDual (infVal μ ν) ‖μ‖ (norm_nonneg μ)
    (fun _ hf => infVal_nonneg hμ hν hf)
    (fun f hf => (infVal_le_left hμ hν hf).trans
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using μ.le_opNorm f)))
    (fun _ _ hf hg => infVal_add hμ hν hf hg)
    (fun _ _ hr hf => infVal_smul hμ hν hr hf)

private lemma dualInf_isPosFunc {μ ν : CSDual.{u}} (hμ : IsPosFunc μ) (hν : IsPosFunc ν) :
    IsPosFunc (dualInf hμ hν) :=
  mkPosDual_isPosFunc _ _ _ _ _ _ _

private lemma dualInf_apply_of_nonneg {μ ν : CSDual.{u}} (hμ : IsPosFunc μ) (hν : IsPosFunc ν)
    {f : CS.{u}} (hf : IsNonneg f) :
    dualInf hμ hν f = infVal μ ν f :=
  mkPosDual_apply_of_nonneg _ _ _ _ _ _ _ hf

private lemma dualInf_le_left {μ ν : CSDual.{u}} (hμ : IsPosFunc μ) (hν : IsPosFunc ν) :
    funcLe (dualInf hμ hν) μ := fun f hf => by
  rw [dualInf_apply_of_nonneg hμ hν hf]
  exact infVal_le_left hμ hν hf

private lemma dualInf_le_right {μ ν : CSDual.{u}} (hμ : IsPosFunc μ) (hν : IsPosFunc ν) :
    funcLe (dualInf hμ hν) ν := fun f hf => by
  rw [dualInf_apply_of_nonneg hμ hν hf]
  exact infVal_le_right hμ hν hf

private lemma le_dualInf {τ μ ν : CSDual.{u}} (hμ : IsPosFunc μ) (hν : IsPosFunc ν)
    (h1 : funcLe τ μ) (h2 : funcLe τ ν) : funcLe τ (dualInf hμ hν) := fun f hf => by
  rw [dualInf_apply_of_nonneg hμ hν hf]
  refine le_csInf (infVal_nonempty μ ν hf) ?_
  rintro _ ⟨g, hg0, hgf, rfl⟩
  have hsub : f = g + (f - g) := by abel
  conv_lhs => rw [hsub]
  rw [map_add]
  exact add_le_add (h1 g hg0) (h2 (f - g) (isNonneg_sub_of_cLe hgf))

private lemma dualInf_mono {μ1 μ2 ν1 ν2 : CSDual.{u}}
    (hμ1 : IsPosFunc μ1) (hμ2 : IsPosFunc μ2) (hν1 : IsPosFunc ν1) (hν2 : IsPosFunc ν2)
    (hμ : funcLe μ1 μ2) (hν : funcLe ν1 ν2) :
    funcLe (dualInf hμ1 hν1) (dualInf hμ2 hν2) :=
  le_dualInf hμ2 hν2
    (fun f hf => (dualInf_le_left hμ1 hν1 f hf).trans (hμ f hf))
    (fun f hf => (dualInf_le_right hμ1 hν1 f hf).trans (hν f hf))

private lemma dualInf_add_right_le {μ a b : CSDual.{u}}
    (hμ : IsPosFunc μ) (ha : IsPosFunc a) (hb : IsPosFunc b) :
    funcLe (dualInf hμ (isPosFunc_add ha hb)) (dualInf hμ ha + dualInf hμ hb) := by
  intro f hf
  rw [add_apply, dualInf_apply_of_nonneg hμ (isPosFunc_add ha hb) hf,
    dualInf_apply_of_nonneg hμ ha hf, dualInf_apply_of_nonneg hμ hb hf]
  have hstep : ∀ r1 ∈ { r | ∃ g, IsNonneg g ∧ cLe g f ∧ μ g + a (f - g) = r },
      ∀ r2 ∈ { r | ∃ g, IsNonneg g ∧ cLe g f ∧ μ g + b (f - g) = r },
      infVal μ (a + b) f ≤ r1 + r2 := by
    rintro _ ⟨g1, hg1_0, hg1_le, rfl⟩ _ ⟨g2, hg2_0, hg2_le, rfl⟩
    let g : CS.{u} := cMax g1 g2
    have hg0 : IsNonneg g := fun x => le_trans (hg1_0 x) (le_max_left _ _)
    have hgle : cLe g f := fun x => max_le (hg1_le x) (hg2_le x)
    have h1 := infVal_le hμ (isPosFunc_add ha hb) hg0 hgle
    have hμg : μ g ≤ μ g1 + μ g2 := by
      rw [← map_add]
      exact isPosFunc_mono hμ fun x => by
        change max (g1 x) (g2 x) ≤ g1 x + g2 x
        exact max_le (by linarith [hg2_0 x]) (by linarith [hg1_0 x])
    have hag : a (f - g) ≤ a (f - g1) := isPosFunc_mono ha fun x => by
      change f x - max (g1 x) (g2 x) ≤ f x - g1 x
      linarith [le_max_left (g1 x) (g2 x)]
    have hbg : b (f - g) ≤ b (f - g2) := isPosFunc_mono hb fun x => by
      change f x - max (g1 x) (g2 x) ≤ f x - g2 x
      linarith [le_max_right (g1 x) (g2 x)]
    simp only [add_apply] at h1
    linarith
  have h1 : ∀ r1 ∈ { r | ∃ g, IsNonneg g ∧ cLe g f ∧ μ g + a (f - g) = r },
      infVal μ (a + b) f - r1 ≤ infVal μ b f := fun r1 hr1 =>
    le_csInf (infVal_nonempty μ b hf) fun r2 hr2 => by linarith [hstep r1 hr1 r2 hr2]
  have : infVal μ (a + b) f - infVal μ b f ≤ infVal μ a f :=
    le_csInf (infVal_nonempty μ a hf) fun r1 hr1 => by linarith [h1 r1 hr1]
  linarith

private lemma dualInf_smul_both {μ ν : CSDual.{u}} (hμ : IsPosFunc μ) (hν : IsPosFunc ν)
    {c : ℝ} (hc : 0 ≤ c) :
    dualInf (isPosFunc_smul hc hμ) (isPosFunc_smul hc hν) = c • dualInf hμ hν := by
  have hpos1 := dualInf_isPosFunc (isPosFunc_smul hc hμ) (isPosFunc_smul hc hν)
  have hpos2 := isPosFunc_smul hc (dualInf_isPosFunc hμ hν)
  have hfn : ∀ f : CS.{u}, IsNonneg f →
      dualInf (isPosFunc_smul hc hμ) (isPosFunc_smul hc hν) f = (c • dualInf hμ hν) f := by
    intro f hf
    rw [dualInf_apply_of_nonneg _ _ hf, smul_apply, smul_eq_mul,
      dualInf_apply_of_nonneg _ _ hf]
    rcases eq_or_lt_of_le hc with rfl | hcp
    · simp only [zero_mul]
      apply le_antisymm
      · simpa using infVal_le_left (isPosFunc_smul le_rfl hμ) (isPosFunc_smul le_rfl hν) hf
      · exact infVal_nonneg (isPosFunc_smul le_rfl hμ) (isPosFunc_smul le_rfl hν) hf
    · apply le_antisymm
      · rw [← div_le_iff₀' hcp]
        refine le_csInf (infVal_nonempty μ ν hf) ?_
        rintro _ ⟨g, hg0, hgf, rfl⟩
        rw [div_le_iff₀' hcp]
        have h := infVal_le (isPosFunc_smul hc hμ) (isPosFunc_smul hc hν) hg0 hgf
        simp only [smul_apply, smul_eq_mul] at h
        linarith
      · refine le_csInf (infVal_nonempty (c • μ) (c • ν) hf) ?_
        rintro _ ⟨g, hg0, hgf, rfl⟩
        simp only [smul_apply, smul_eq_mul]
        have h := infVal_le hμ hν hg0 hgf
        nlinarith
  ext f
  rw [← cPos_sub_cNeg f, map_sub, map_sub, hfn _ (isNonneg_cPos f), hfn _ (isNonneg_cNeg f)]

private def IsDisj (μ ν : CSDual.{u}) : Prop :=
  ∃ (hμ : IsPosFunc μ) (hν : IsPosFunc ν), dualInf hμ hν 1 = 0

private lemma isDisj_symm {μ ν : CSDual.{u}} (h : IsDisj μ ν) : IsDisj ν μ := by
  rcases h with ⟨hμ, hν, h0⟩
  refine ⟨hν, hμ, ?_⟩
  apply le_antisymm
  · rw [dualInf_apply_of_nonneg hν hμ isNonneg_one]
    have hinf0 : infVal μ ν 1 = 0 := by
      rwa [dualInf_apply_of_nonneg hμ hν isNonneg_one] at h0
    have hle : infVal ν μ 1 ≤ infVal μ ν 1 := by
      refine le_csInf (infVal_nonempty μ ν isNonneg_one) ?_
      rintro _ ⟨g, hg0, hg1, rfl⟩
      have h := infVal_le hν hμ (f := 1) (isNonneg_sub_of_cLe hg1) fun x => by
        change 1 - g x ≤ 1; linarith [hg0 x]
      have hsub : (1 : CS.{u}) - (1 - g) = g := by abel
      rw [hsub] at h
      linarith
    linarith
  · exact dualInf_isPosFunc hν hμ 1 isNonneg_one

private lemma dualInf_eq_zero_of_isDisj {μ ν : CSDual.{u}} (hμ : IsPosFunc μ) (hν : IsPosFunc ν)
    (h : IsDisj μ ν) : dualInf hμ hν = 0 := by
  rcases h with ⟨_, _, h0⟩
  exact isPosFunc_eq_zero_of_one (dualInf_isPosFunc hμ hν) h0

private lemma isDisj_of_le {μ1 μ2 ν1 ν2 : CSDual.{u}}
    (hμ1 : IsPosFunc μ1) (hν1 : IsPosFunc ν1)
    (h1 : funcLe μ1 μ2) (h2 : funcLe ν1 ν2) (hdisj : IsDisj μ2 ν2) :
    IsDisj μ1 ν1 := by
  rcases hdisj with ⟨hμ2, hν2, h0⟩
  refine ⟨hμ1, hν1, le_antisymm ?_ (dualInf_isPosFunc hμ1 hν1 1 isNonneg_one)⟩
  rw [← h0]
  exact dualInf_mono hμ1 hμ2 hν1 hν2 h1 h2 1 isNonneg_one

private lemma dualPos_isDisj_dualNeg (μ : CSDual.{u}) : IsDisj (dualPos μ) (dualNeg μ) := by
  refine ⟨dualPos_isPosFunc μ, dualNeg_isPosFunc μ, le_antisymm ?_
    (dualInf_isPosFunc (dualPos_isPosFunc μ) (dualNeg_isPosFunc μ) 1 isNonneg_one)⟩
  rw [dualInf_apply_of_nonneg _ _ isNonneg_one]
  by_contra hpos
  push Not at hpos
  let ε : ℝ := infVal (dualPos μ) (dualNeg μ) 1
  have hε : 0 < ε := hpos
  have hlt : posVal μ 1 - ε < posVal μ 1 := by linarith
  obtain ⟨_, ⟨g, hg0, hg1, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup (posVal_nonempty μ isNonneg_one) hlt
  have h1 := infVal_le (dualPos_isPosFunc μ) (dualNeg_isPosFunc μ) (f := 1)
    (isNonneg_sub_of_cLe hg1) (fun x => by change 1 - g x ≤ 1; linarith [hg0 x])
  have hsub : (1 : CS.{u}) - (1 - g) = g := by abel
  rw [hsub] at h1
  have heq : dualPos μ (1 - g) + dualNeg μ g = posVal μ 1 - μ g := by
    unfold dualNeg
    simp only [map_sub, sub_apply]
    rw [dualPos_apply_of_nonneg μ isNonneg_one]
    ring
  rw [heq] at h1
  linarith

private lemma disj_add_le_of_le {a b η : CSDual.{u}}
    (ha : IsPosFunc a) (hb : IsPosFunc b) (_hη : IsPosFunc η)
    (hdisj : IsDisj a b) (haη : funcLe a η) (hbη : funcLe b η) :
    funcLe (a + b) η := by
  intro f hf
  rw [add_apply]
  have h0 : infVal a b f = 0 := by
    have heq := dualInf_eq_zero_of_isDisj ha hb hdisj
    have hval := congrArg (fun φ : CSDual.{u} => φ f) heq
    simpa [dualInf_apply_of_nonneg ha hb hf] using hval
  by_contra hgt
  push Not at hgt
  let ε : ℝ := a f + b f - η f
  have hε : 0 < ε := sub_pos.mpr hgt
  obtain ⟨_, ⟨g, hg0, hgf, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (infVal_nonempty a b hf) (show infVal a b f < ε by linarith)
  have hfg : IsNonneg (f - g) := isNonneg_sub_of_cLe hgf
  have hsplit : f = g + (f - g) := by abel
  have ha1 : a (f - g) ≤ η (f - g) := haη (f - g) hfg
  have hb1 : b g ≤ η g := hbη g hg0
  have hfa : a f = a g + a (f - g) := by conv_lhs => rw [hsplit]; rw [map_add]
  have hfb : b f = b g + b (f - g) := by conv_lhs => rw [hsplit]; rw [map_add]
  have hfη : η f = η g + η (f - g) := by conv_lhs => rw [hsplit]; rw [map_add]
  linarith

private lemma isDisj_add_right {μ a b : CSDual.{u}}
    (h1 : IsDisj μ a) (h2 : IsDisj μ b) : IsDisj μ (a + b) := by
  rcases h1 with ⟨hμ, ha, h0a⟩
  rcases h2 with ⟨_, hb, h0b⟩
  refine ⟨hμ, isPosFunc_add ha hb, le_antisymm ?_
    (dualInf_isPosFunc hμ (isPosFunc_add ha hb) 1 isNonneg_one)⟩
  have hle := dualInf_add_right_le hμ ha hb 1 isNonneg_one
  rw [add_apply, h0a, h0b, add_zero] at hle
  exact hle

private lemma finset_disj_sum_le {ι : Type*} (H : Finset ι) (a : ι → CSDual.{u})
    (η : CSDual.{u}) (hη : IsPosFunc η)
    (hpos : ∀ i ∈ H, IsPosFunc (a i))
    (hle : ∀ i ∈ H, funcLe (a i) η)
    (hdisj : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → IsDisj (a i) (a j)) :
    funcLe (∑ i ∈ H, a i) η := by
  classical
  induction H using Finset.induction_on with
  | empty =>
    intro f hf
    simp [hη f hf]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    have hpos_s : IsPosFunc (∑ i ∈ s, a i) := fun f hf => by
      simp only [FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_nonneg fun i hi => hpos i (Finset.mem_insert_of_mem hi) f hf
    have hle_s : funcLe (∑ i ∈ s, a i) η :=
      ih (fun i hi => hpos i (Finset.mem_insert_of_mem hi))
        (fun i hi => hle i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    have hdisj_ks : IsDisj (a k) (∑ i ∈ s, a i) := by
      have hsub : ∀ t : Finset ι, t ⊆ s → IsDisj (a k) (∑ i ∈ t, a i) := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          intro _
          have h0pos : IsPosFunc (0 : CSDual.{u}) := fun _ _ => le_rfl
          refine ⟨hpos k (Finset.mem_insert_self k s), h0pos, ?_⟩
          apply le_antisymm
          · have hle := dualInf_le_right (hpos k (Finset.mem_insert_self k s))
              h0pos 1 isNonneg_one
            exact hle.trans (by simp)
          · exact dualInf_isPosFunc _ _ 1 isNonneg_one
        | @insert j t' hj iht' =>
          intro hsub'
          rw [Finset.sum_insert hj]
          have hjs : j ∈ s := hsub' (Finset.mem_insert_self j t')
          have hkj : k ≠ j := fun h => hk (h ▸ hjs)
          exact isDisj_add_right
            (hdisj k (Finset.mem_insert_self k s) j (Finset.mem_insert_of_mem hjs) hkj)
            (iht' fun i hi => hsub' (Finset.mem_insert_of_mem hi))
      exact hsub s (Finset.Subset.refl s)
    exact disj_add_le_of_le (hpos k (Finset.mem_insert_self k s)) hpos_s hη hdisj_ks
      (hle k (Finset.mem_insert_self k s)) hle_s

/-! ### Band Projections `bandProjPos` and `bandProj` -/

private noncomputable def bandVal {μ η : CSDual.{u}} (hμ : IsPosFunc μ) (hη : IsPosFunc η)
    (f : CS.{u}) : ℝ :=
  ⨆ n : ℕ, dualInf (isPosFunc_smul (Nat.cast_nonneg n) hμ) hη f

private lemma bandVal_bddAbove {μ η : CSDual.{u}} (hμ : IsPosFunc μ) (hη : IsPosFunc η)
    {f : CS.{u}} (hf : IsNonneg f) :
    BddAbove (Set.range fun n : ℕ => dualInf (isPosFunc_smul (Nat.cast_nonneg n) hμ) hη f) := by
  refine ⟨η f, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact dualInf_le_right _ hη f hf

private lemma bandVal_mono_nat {μ η : CSDual.{u}} (hμ : IsPosFunc μ) (hη : IsPosFunc η)
    {f : CS.{u}} (hf : IsNonneg f) {m n : ℕ} (hmn : m ≤ n) :
    dualInf (isPosFunc_smul (Nat.cast_nonneg m) hμ) hη f ≤
      dualInf (isPosFunc_smul (Nat.cast_nonneg n) hμ) hη f := by
  refine dualInf_mono _ _ hη hη ?_ (fun _ _ => le_rfl) f hf
  intro g hg
  simp only [smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (hμ g hg)

private lemma bandVal_nonneg {μ η : CSDual.{u}} (hμ : IsPosFunc μ) (hη : IsPosFunc η)
    {f : CS.{u}} (hf : IsNonneg f) : 0 ≤ bandVal hμ hη f :=
  (dualInf_isPosFunc (isPosFunc_smul (Nat.cast_nonneg 0) hμ) hη f hf).trans
    (le_ciSup (bandVal_bddAbove hμ hη hf) 0)

private lemma bandVal_le {μ η : CSDual.{u}} (hμ : IsPosFunc μ) (hη : IsPosFunc η)
    {f : CS.{u}} (hf : IsNonneg f) : bandVal hμ hη f ≤ η f :=
  ciSup_le fun _n => dualInf_le_right _ hη f hf

private lemma bandVal_add {μ η : CSDual.{u}} (hμ : IsPosFunc μ) (hη : IsPosFunc η)
    {f1 f2 : CS.{u}} (hf1 : IsNonneg f1) (hf2 : IsNonneg f2) :
    bandVal hμ hη (f1 + f2) = bandVal hμ hη f1 + bandVal hμ hη f2 := by
  apply le_antisymm
  · refine ciSup_le fun n => ?_
    rw [map_add]
    exact add_le_add (le_ciSup (bandVal_bddAbove hμ hη hf1) n)
      (le_ciSup (bandVal_bddAbove hμ hη hf2) n)
  · have h1 : ∀ m n : ℕ,
        dualInf (isPosFunc_smul (Nat.cast_nonneg m) hμ) hη f1 +
        dualInf (isPosFunc_smul (Nat.cast_nonneg n) hμ) hη f2 ≤ bandVal hμ hη (f1 + f2) := by
      intro m n
      let k := max m n
      have hkm := bandVal_mono_nat hμ hη hf1 (le_max_left m n)
      have hkn := bandVal_mono_nat hμ hη hf2 (le_max_right m n)
      have hsum : dualInf (isPosFunc_smul (Nat.cast_nonneg k) hμ) hη f1 +
          dualInf (isPosFunc_smul (Nat.cast_nonneg k) hμ) hη f2 =
          dualInf (isPosFunc_smul (Nat.cast_nonneg k) hμ) hη (f1 + f2) := (map_add _ _ _).symm
      exact (add_le_add hkm hkn).trans (hsum.le.trans
        (le_ciSup (bandVal_bddAbove hμ hη (isNonneg_add hf1 hf2)) k))
    have h2 : ∀ m : ℕ,
        dualInf (isPosFunc_smul (Nat.cast_nonneg m) hμ) hη f1 + bandVal hμ hη f2 ≤
          bandVal hμ hη (f1 + f2) := fun m => by
      have : bandVal hμ hη f2 ≤ bandVal hμ hη (f1 + f2) -
          dualInf (isPosFunc_smul (Nat.cast_nonneg m) hμ) hη f1 :=
        ciSup_le fun n => by linarith [h1 m n]
      linarith
    have : bandVal hμ hη f1 ≤ bandVal hμ hη (f1 + f2) - bandVal hμ hη f2 :=
      ciSup_le fun m => by linarith [h2 m]
    linarith

private lemma bandVal_smul {μ η : CSDual.{u}} (hμ : IsPosFunc μ) (hη : IsPosFunc η)
    {r : ℝ} {f : CS.{u}} (hr : 0 ≤ r) (hf : IsNonneg f) :
    bandVal hμ hη (r • f) = r * bandVal hμ hη f := by
  rcases eq_or_lt_of_le hr with rfl | hrp
  · simp only [zero_smul, zero_mul]
    apply le_antisymm
    · simpa [map_zero] using bandVal_le hμ hη isNonneg_zero
    · exact bandVal_nonneg hμ hη isNonneg_zero
  · apply le_antisymm
    · refine ciSup_le fun n => ?_
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le_ciSup (bandVal_bddAbove hμ hη hf) n) hr
    · rw [← le_div_iff₀' hrp]
      refine ciSup_le fun n => ?_
      rw [le_div_iff₀' hrp]
      have h := le_ciSup (bandVal_bddAbove hμ hη (isNonneg_smul hr hf)) n
      rwa [map_smul, smul_eq_mul] at h

private noncomputable def bandProjPos {μ η : CSDual.{u}} (hμ : IsPosFunc μ) (hη : IsPosFunc η) :
    CSDual.{u} :=
  mkPosDual (bandVal hμ hη) ‖η‖ (norm_nonneg η)
    (fun _ hf => bandVal_nonneg hμ hη hf)
    (fun f hf => (bandVal_le hμ hη hf).trans
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using η.le_opNorm f)))
    (fun _ _ hf hg => bandVal_add hμ hη hf hg)
    (fun _ _ hr hf => bandVal_smul hμ hη hr hf)

private lemma bandProjPos_isPosFunc {μ η : CSDual.{u}} (hμ : IsPosFunc μ) (hη : IsPosFunc η) :
    IsPosFunc (bandProjPos hμ hη) :=
  mkPosDual_isPosFunc _ _ _ _ _ _ _

private lemma bandProjPos_apply_of_nonneg {μ η : CSDual.{u}} (hμ : IsPosFunc μ) (hη : IsPosFunc η)
    {f : CS.{u}} (hf : IsNonneg f) :
    bandProjPos hμ hη f = bandVal hμ hη f :=
  mkPosDual_apply_of_nonneg _ _ _ _ _ _ _ hf

private lemma bandProjPos_le {μ η : CSDual.{u}} (hμ : IsPosFunc μ) (hη : IsPosFunc η) :
    funcLe (bandProjPos hμ hη) η := fun f hf => by
  rw [bandProjPos_apply_of_nonneg hμ hη hf]
  exact bandVal_le hμ hη hf

private lemma bandProjPos_zero_of_zero {μ η : CSDual.{u}} (hμ : IsPosFunc μ) (hη : IsPosFunc η)
    {f : CS.{u}} (hf : IsNonneg f) (h0 : μ f = 0) :
    bandProjPos hμ hη f = 0 := by
  apply le_antisymm
  · rw [bandProjPos_apply_of_nonneg hμ hη hf]
    refine ciSup_le fun n => ?_
    have h := dualInf_le_left (isPosFunc_smul (Nat.cast_nonneg n) hμ) hη f hf
    simp only [smul_apply, smul_eq_mul, h0, mul_zero] at h
    exact h
  · exact bandProjPos_isPosFunc hμ hη f hf

private lemma sub_bandProjPos_isPosFunc {μ η : CSDual.{u}} (hμ : IsPosFunc μ) (hη : IsPosFunc η) :
    IsPosFunc (η - bandProjPos hμ hη) := fun f hf => by
  change η f - bandProjPos hμ hη f ≥ 0
  linarith [bandProjPos_le hμ hη f hf]

private lemma sub_bandProjPos_disj {μ η : CSDual.{u}} (hμ : IsPosFunc μ) (hη : IsPosFunc η) :
    IsDisj (η - bandProjPos hμ hη) μ := by
  have hsub := sub_bandProjPos_isPosFunc hμ hη
  refine ⟨hsub, hμ, ?_⟩
  let τ : CSDual.{u} := dualInf hsub hμ
  have hτ_le_μ : funcLe τ μ := dualInf_le_right hsub hμ
  have hτ_le_sub : funcLe τ (η - bandProjPos hμ hη) := dualInf_le_left hsub hμ
  have hstep : ∀ n : ℕ,
      dualInf (isPosFunc_smul (Nat.cast_nonneg n) hμ) hη 1 + τ 1 ≤ bandProjPos hμ hη 1 := by
    intro n
    have hle1 : funcLe (dualInf (isPosFunc_smul (Nat.cast_nonneg n) hμ) hη + τ)
        (((n + 1 : ℕ) : ℝ) • μ) := fun f hf => by
      rw [add_apply, smul_apply, smul_eq_mul]
      have ha := dualInf_le_left (isPosFunc_smul (Nat.cast_nonneg n) hμ) hη f hf
      have hb := hτ_le_μ f hf
      simp only [smul_apply, smul_eq_mul] at ha
      push_cast
      linarith
    have hle2 : funcLe (dualInf (isPosFunc_smul (Nat.cast_nonneg n) hμ) hη + τ) η := fun f hf => by
      rw [add_apply]
      have ha : dualInf (isPosFunc_smul (Nat.cast_nonneg n) hμ) hη f ≤ bandProjPos hμ hη f := by
        rw [bandProjPos_apply_of_nonneg hμ hη hf]
        exact le_ciSup (bandVal_bddAbove hμ hη hf) n
      have hb := hτ_le_sub f hf
      simp only [sub_apply] at hb
      linarith
    have hinf := le_dualInf (isPosFunc_smul (Nat.cast_nonneg (n + 1)) hμ) hη hle1 hle2 1 isNonneg_one
    rw [add_apply] at hinf
    rw [bandProjPos_apply_of_nonneg hμ hη isNonneg_one]
    exact hinf.trans (le_ciSup (bandVal_bddAbove hμ hη isNonneg_one) (n + 1))
  have hsup : bandProjPos hμ hη 1 + τ 1 ≤ bandProjPos hμ hη 1 := by
    have : bandVal hμ hη 1 ≤ bandProjPos hμ hη 1 - τ 1 :=
      ciSup_le fun n => by linarith [hstep n]
    rw [bandProjPos_apply_of_nonneg hμ hη isNonneg_one] at this ⊢
    linarith
  exact le_antisymm (by linarith) (dualInf_isPosFunc hsub hμ 1 isNonneg_one)

private lemma bandProjPos_disj_of_disj {μ1 μ2 η : CSDual.{u}}
    (hμ1 : IsPosFunc μ1) (hμ2 : IsPosFunc μ2) (hη : IsPosFunc η)
    (hdisj : IsDisj μ1 μ2) :
    IsDisj (bandProjPos hμ1 hη) (bandProjPos hμ2 hη) := by
  refine ⟨bandProjPos_isPosFunc hμ1 hη, bandProjPos_isPosFunc hμ2 hη,
    le_antisymm ?_ (dualInf_isPosFunc _ _ 1 isNonneg_one)⟩
  by_contra hpos
  push Not at hpos
  let δ : ℝ := dualInf (bandProjPos_isPosFunc hμ1 hη) (bandProjPos_isPosFunc hμ2 hη) 1
  have hδ : 0 < δ := hpos
  have h1 : ∃ n : ℕ, bandVal hμ1 hη 1 - δ / 4 <
      dualInf (isPosFunc_smul (Nat.cast_nonneg n) hμ1) hη 1 :=
    exists_lt_of_lt_ciSup (show bandVal hμ1 hη 1 - δ / 4 < bandVal hμ1 hη 1 by linarith)
  have h2 : ∃ m : ℕ, bandVal hμ2 hη 1 - δ / 4 <
      dualInf (isPosFunc_smul (Nat.cast_nonneg m) hμ2) hη 1 :=
    exists_lt_of_lt_ciSup (show bandVal hμ2 hη 1 - δ / 4 < bandVal hμ2 hη 1 by linarith)
  rcases h1 with ⟨n, hn⟩
  rcases h2 with ⟨m, hm⟩
  let k : ℕ := max n m
  let a1 := dualInf (isPosFunc_smul (Nat.cast_nonneg k) hμ1) hη
  let a2 := dualInf (isPosFunc_smul (Nat.cast_nonneg k) hμ2) hη
  have ha1 : IsPosFunc a1 := dualInf_isPosFunc _ _
  have ha2 : IsPosFunc a2 := dualInf_isPosFunc _ _
  have hrem1 : IsPosFunc (bandProjPos hμ1 hη - a1) := fun f hf => by
    change bandProjPos hμ1 hη f - a1 f ≥ 0
    rw [bandProjPos_apply_of_nonneg hμ1 hη hf]
    have hle : a1 f ≤ bandVal hμ1 hη f := le_ciSup (bandVal_bddAbove hμ1 hη hf) k
    linarith
  have hrem2 : IsPosFunc (bandProjPos hμ2 hη - a2) := fun f hf => by
    change bandProjPos hμ2 hη f - a2 f ≥ 0
    rw [bandProjPos_apply_of_nonneg hμ2 hη hf]
    have hle : a2 f ≤ bandVal hμ2 hη f := le_ciSup (bandVal_bddAbove hμ2 hη hf) k
    linarith
  have ha12_disj : IsDisj a1 a2 := by
    have hk_disj : IsDisj (((k : ℕ) : ℝ) • μ1) (((k : ℕ) : ℝ) • μ2) := by
      refine ⟨isPosFunc_smul (Nat.cast_nonneg k) hμ1, isPosFunc_smul (Nat.cast_nonneg k) hμ2, ?_⟩
      rw [dualInf_smul_both hμ1 hμ2 (Nat.cast_nonneg k), smul_apply,
        smul_eq_mul, dualInf_eq_zero_of_isDisj hμ1 hμ2 hdisj]
      simp
    exact isDisj_of_le ha1 ha2 (dualInf_le_left _ _) (dualInf_le_left _ _) hk_disj
  have hsplit1 : bandProjPos hμ1 hη = a1 + (bandProjPos hμ1 hη - a1) := by abel
  have hsplit2 : bandProjPos hμ2 hη = a2 + (bandProjPos hμ2 hη - a2) := by abel
  have hbd1 : δ ≤ (bandProjPos hμ1 hη - a1) 1 + (bandProjPos hμ2 hη - a2) 1 := by
    have hinf_le : dualInf (bandProjPos_isPosFunc hμ1 hη) (bandProjPos_isPosFunc hμ2 hη) 1 ≤
        dualInf (bandProjPos_isPosFunc hμ1 hη) ha2 1 +
        dualInf (bandProjPos_isPosFunc hμ1 hη) hrem2 1 := by
      have h := dualInf_add_right_le (bandProjPos_isPosFunc hμ1 hη) ha2 hrem2 1 isNonneg_one
      have heq : a2 + (bandProjPos hμ2 hη - a2) = bandProjPos hμ2 hη := by abel
      have hconv : dualInf (bandProjPos_isPosFunc hμ1 hη) (isPosFunc_add ha2 hrem2) 1 =
          dualInf (bandProjPos_isPosFunc hμ1 hη) (bandProjPos_isPosFunc hμ2 hη) 1 := by
        simp only [dualInf_apply_of_nonneg _ _ isNonneg_one, heq]
      rw [← hconv]
      simpa using h
    have hinf2 : dualInf (bandProjPos_isPosFunc hμ1 hη) ha2 1 ≤
        dualInf ha2 ha1 1 + dualInf ha2 hrem1 1 := by
      have hsymm : dualInf (bandProjPos_isPosFunc hμ1 hη) ha2 1 =
          dualInf ha2 (bandProjPos_isPosFunc hμ1 hη) 1 := by
        simp only [dualInf_apply_of_nonneg _ _ isNonneg_one]
        apply le_antisymm <;> refine le_csInf (infVal_nonempty _ _ isNonneg_one) ?_ <;>
          rintro _ ⟨g, hg0, hg1, rfl⟩
        · have h := infVal_le (bandProjPos_isPosFunc hμ1 hη) ha2 (f := 1)
            (isNonneg_sub_of_cLe hg1) (fun x => by change 1 - g x ≤ 1; linarith [hg0 x])
          have hsub : (1 : CS.{u}) - (1 - g) = g := by abel
          rw [hsub] at h; linarith
        · have h := infVal_le ha2 (bandProjPos_isPosFunc hμ1 hη) (f := 1)
            (isNonneg_sub_of_cLe hg1) (fun x => by change 1 - g x ≤ 1; linarith [hg0 x])
          have hsub : (1 : CS.{u}) - (1 - g) = g := by abel
          rw [hsub] at h; linarith
      rw [hsymm]
      have h := dualInf_add_right_le ha2 ha1 hrem1 1 isNonneg_one
      have heq : a1 + (bandProjPos hμ1 hη - a1) = bandProjPos hμ1 hη := by abel
      have hconv : dualInf ha2 (isPosFunc_add ha1 hrem1) 1 =
          dualInf ha2 (bandProjPos_isPosFunc hμ1 hη) 1 := by
        simp only [dualInf_apply_of_nonneg _ _ isNonneg_one, heq]
      rw [← hconv]
      simpa using h
    have hzero : dualInf ha2 ha1 1 = 0 := by
      rw [dualInf_eq_zero_of_isDisj ha2 ha1 (isDisj_symm ha12_disj)]
      simp
    have hr1 : dualInf ha2 hrem1 1 ≤ (bandProjPos hμ1 hη - a1) 1 :=
      dualInf_le_right ha2 hrem1 1 isNonneg_one
    have hr2 : dualInf (bandProjPos_isPosFunc hμ1 hη) hrem2 1 ≤ (bandProjPos hμ2 hη - a2) 1 :=
      dualInf_le_right _ hrem2 1 isNonneg_one
    linarith
  have hkm1 := bandVal_mono_nat hμ1 hη isNonneg_one (le_max_left n m)
  have hkm2 := bandVal_mono_nat hμ2 hη isNonneg_one (le_max_right n m)
  have hdiff1 : (bandProjPos hμ1 hη - a1) 1 < δ / 4 := by
    rw [sub_apply, bandProjPos_apply_of_nonneg hμ1 hη isNonneg_one]
    linarith
  have hdiff2 : (bandProjPos hμ2 hη - a2) 1 < δ / 4 := by
    rw [sub_apply, bandProjPos_apply_of_nonneg hμ2 hη isNonneg_one]
    linarith
  linarith

private lemma bandProjPos_add {μ a b : CSDual.{u}}
    (hμ : IsPosFunc μ) (ha : IsPosFunc a) (hb : IsPosFunc b) :
    bandProjPos hμ (isPosFunc_add ha hb) = bandProjPos hμ ha + bandProjPos hμ hb := by
  have hfn : ∀ f : CS.{u}, IsNonneg f →
      bandProjPos hμ (isPosFunc_add ha hb) f = (bandProjPos hμ ha + bandProjPos hμ hb) f := by
    intro f hf
    rw [add_apply, bandProjPos_apply_of_nonneg _ _ hf,
      bandProjPos_apply_of_nonneg _ _ hf, bandProjPos_apply_of_nonneg _ _ hf]
    apply le_antisymm
    · refine ciSup_le fun n => ?_
      have h := dualInf_add_right_le (isPosFunc_smul (Nat.cast_nonneg n) hμ) ha hb f hf
      rw [add_apply] at h
      exact h.trans (add_le_add (le_ciSup (bandVal_bddAbove hμ ha hf) n)
        (le_ciSup (bandVal_bddAbove hμ hb hf) n))
    · have hpair : ∀ m n : ℕ,
          dualInf (isPosFunc_smul (Nat.cast_nonneg m) hμ) ha f +
          dualInf (isPosFunc_smul (Nat.cast_nonneg n) hμ) hb f ≤
            bandVal hμ (isPosFunc_add ha hb) f := by
        intro m n
        have hle1 : funcLe (dualInf (isPosFunc_smul (Nat.cast_nonneg m) hμ) ha +
            dualInf (isPosFunc_smul (Nat.cast_nonneg n) hμ) hb) (((m + n : ℕ) : ℝ) • μ) := by
          intro g hg
          rw [add_apply, smul_apply, smul_eq_mul]
          have h1 := dualInf_le_left (isPosFunc_smul (Nat.cast_nonneg m) hμ) ha g hg
          have h2 := dualInf_le_left (isPosFunc_smul (Nat.cast_nonneg n) hμ) hb g hg
          simp only [smul_apply, smul_eq_mul] at h1 h2
          push_cast
          linarith
        have hle2 : funcLe (dualInf (isPosFunc_smul (Nat.cast_nonneg m) hμ) ha +
            dualInf (isPosFunc_smul (Nat.cast_nonneg n) hμ) hb) (a + b) := by
          intro g hg
          rw [add_apply, add_apply]
          exact add_le_add (dualInf_le_right _ ha g hg) (dualInf_le_right _ hb g hg)
        have hinf := le_dualInf (isPosFunc_smul (Nat.cast_nonneg (m + n)) hμ)
          (isPosFunc_add ha hb) hle1 hle2 f hf
        rw [add_apply] at hinf
        exact hinf.trans (le_ciSup (bandVal_bddAbove hμ (isPosFunc_add ha hb) hf) (m + n))
      have h1 : ∀ m : ℕ, dualInf (isPosFunc_smul (Nat.cast_nonneg m) hμ) ha f +
          bandVal hμ hb f ≤ bandVal hμ (isPosFunc_add ha hb) f := fun m => by
        have : bandVal hμ hb f ≤ bandVal hμ (isPosFunc_add ha hb) f -
            dualInf (isPosFunc_smul (Nat.cast_nonneg m) hμ) ha f :=
          ciSup_le fun n => by linarith [hpair m n]
        linarith
      have : bandVal hμ ha f ≤ bandVal hμ (isPosFunc_add ha hb) f - bandVal hμ hb f :=
        ciSup_le fun m => by linarith [h1 m]
      linarith
  ext f
  rw [← cPos_sub_cNeg f, map_sub, map_sub, hfn _ (isNonneg_cPos f), hfn _ (isNonneg_cNeg f)]

private lemma bandProjPos_smul {μ a : CSDual.{u}} (hμ : IsPosFunc μ) (ha : IsPosFunc a)
    {c : ℝ} (hc : 0 ≤ c) :
    bandProjPos hμ (isPosFunc_smul hc ha) = c • bandProjPos hμ ha := by
  have hfn : ∀ f : CS.{u}, IsNonneg f →
      bandProjPos hμ (isPosFunc_smul hc ha) f = (c • bandProjPos hμ ha) f := by
    intro f hf
    rw [smul_apply, smul_eq_mul,
      bandProjPos_apply_of_nonneg _ _ hf, bandProjPos_apply_of_nonneg _ _ hf]
    rcases eq_or_lt_of_le hc with rfl | hcp
    · simp only [zero_mul]
      apply le_antisymm
      · simpa using bandVal_le hμ (isPosFunc_smul le_rfl ha) hf
      · exact bandVal_nonneg hμ (isPosFunc_smul le_rfl ha) hf
    · apply le_antisymm
      · refine ciSup_le fun n => ?_
        obtain ⟨m, hm⟩ := exists_nat_ge ((n : ℝ) / c)
        have hnm : (n : ℝ) ≤ c * (m : ℝ) := by
          have := (div_le_iff₀ hcp).mp hm
          linarith
        have hle : funcLe (dualInf (isPosFunc_smul (Nat.cast_nonneg n) hμ) (isPosFunc_smul hc ha))
            (c • dualInf (isPosFunc_smul (Nat.cast_nonneg m) hμ) ha) := by
          rw [← dualInf_smul_both (isPosFunc_smul (Nat.cast_nonneg m) hμ) ha hc]
          refine dualInf_mono _ _ _ _ ?_ (fun _ _ => le_rfl)
          intro g hg
          simp only [smul_apply, smul_eq_mul]
          have := hμ g hg
          nlinarith
        have h1 := hle f hf
        rw [smul_apply, smul_eq_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (le_ciSup (bandVal_bddAbove hμ ha hf) m) hc)
      · rw [← le_div_iff₀' hcp]
        refine ciSup_le fun m => ?_
        rw [le_div_iff₀' hcp]
        obtain ⟨n, hn⟩ := exists_nat_ge (c * (m : ℝ))
        have hle : funcLe (c • dualInf (isPosFunc_smul (Nat.cast_nonneg m) hμ) ha)
            (dualInf (isPosFunc_smul (Nat.cast_nonneg n) hμ) (isPosFunc_smul hc ha)) := by
          rw [← dualInf_smul_both (isPosFunc_smul (Nat.cast_nonneg m) hμ) ha hc]
          refine dualInf_mono _ _ _ _ ?_ (fun _ _ => le_rfl)
          intro g hg
          simp only [smul_apply, smul_eq_mul]
          have := hμ g hg
          nlinarith
        have h1 := hle f hf
        rw [smul_apply, smul_eq_mul] at h1
        exact h1.trans (le_ciSup (bandVal_bddAbove hμ (isPosFunc_smul hc ha) hf) n)
  ext f
  rw [← cPos_sub_cNeg f, map_sub, map_sub, hfn _ (isNonneg_cPos f), hfn _ (isNonneg_cNeg f)]

private noncomputable def bandProj {μ : CSDual.{u}} (hμ : IsPosFunc μ) :
    CSDual.{u} →ₗ[ℝ] CSDual.{u} := by
  have hdiff : ∀ a1 b1 a2 b2 : CSDual.{u},
      (ha1 : IsPosFunc a1) → (hb1 : IsPosFunc b1) →
      (ha2 : IsPosFunc a2) → (hb2 : IsPosFunc b2) →
      a1 - b1 = a2 - b2 →
      bandProjPos hμ ha1 - bandProjPos hμ hb1 = bandProjPos hμ ha2 - bandProjPos hμ hb2 := by
    intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 heq
    have hsum : a1 + b2 = a2 + b1 := by
      have h1 := congrArg (fun x => x + (b1 + b2)) heq
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1
    have hp : bandProjPos hμ (isPosFunc_add ha1 hb2) =
        bandProjPos hμ (isPosFunc_add ha2 hb1) := by
      ext f
      rw [← cPos_sub_cNeg f, map_sub, map_sub]
      simp only [bandProjPos_apply_of_nonneg _ _ (isNonneg_cPos f),
        bandProjPos_apply_of_nonneg _ _ (isNonneg_cNeg f),
        bandVal, dualInf_apply_of_nonneg _ _ (isNonneg_cPos f),
        dualInf_apply_of_nonneg _ _ (isNonneg_cNeg f), hsum]
    rw [bandProjPos_add hμ ha1 hb2, bandProjPos_add hμ ha2 hb1] at hp
    exact sub_eq_sub_iff_add_eq_add.mpr hp
  refine
    { toFun := fun η => bandProjPos hμ (dualPos_isPosFunc η) - bandProjPos hμ (dualNeg_isPosFunc η)
      map_add' := fun η1 η2 => by
        have heq : dualPos (η1 + η2) - dualNeg (η1 + η2) =
            (dualPos η1 + dualPos η2) - (dualNeg η1 + dualNeg η2) := by
          rw [dualPos_sub_dualNeg]
          ext f
          have h1 := congrArg (fun φ : CSDual.{u} => φ f) (dualPos_sub_dualNeg η1)
          have h2 := congrArg (fun φ : CSDual.{u} => φ f) (dualPos_sub_dualNeg η2)
          simp only [add_apply, sub_apply] at h1 h2 ⊢
          linarith
        have h := hdiff _ _ _ _ (dualPos_isPosFunc _) (dualNeg_isPosFunc _)
          (isPosFunc_add (dualPos_isPosFunc η1) (dualPos_isPosFunc η2))
          (isPosFunc_add (dualNeg_isPosFunc η1) (dualNeg_isPosFunc η2)) heq
        rw [h, bandProjPos_add hμ (dualPos_isPosFunc η1) (dualPos_isPosFunc η2),
          bandProjPos_add hμ (dualNeg_isPosFunc η1) (dualNeg_isPosFunc η2)]
        abel
      map_smul' := fun r η => by
        simp only [RingHom.id_apply]
        by_cases hr : 0 ≤ r
        · have heq : dualPos (r • η) - dualNeg (r • η) = r • dualPos η - r • dualNeg η := by
            rw [dualPos_sub_dualNeg]
            ext f
            have h1 := congrArg (fun φ : CSDual.{u} => φ f) (dualPos_sub_dualNeg η)
            simp only [smul_apply, sub_apply, smul_eq_mul] at h1 ⊢
            rw [← h1]
            ring
          have h := hdiff _ _ _ _ (dualPos_isPosFunc _) (dualNeg_isPosFunc _)
            (isPosFunc_smul hr (dualPos_isPosFunc η)) (isPosFunc_smul hr (dualNeg_isPosFunc η)) heq
          rw [h, bandProjPos_smul hμ (dualPos_isPosFunc η) hr,
            bandProjPos_smul hμ (dualNeg_isPosFunc η) hr]
          ext f
          simp only [smul_apply, sub_apply, smul_eq_mul]
          ring
        · have hr' : 0 ≤ -r := by linarith
          have heq : dualPos (r • η) - dualNeg (r • η) = (-r) • dualNeg η - (-r) • dualPos η := by
            rw [dualPos_sub_dualNeg]
            ext f
            have h1 := congrArg (fun φ : CSDual.{u} => φ f) (dualPos_sub_dualNeg η)
            simp only [smul_apply, sub_apply, smul_eq_mul] at h1 ⊢
            rw [← h1]
            ring
          have h := hdiff _ _ _ _ (dualPos_isPosFunc _) (dualNeg_isPosFunc _)
            (isPosFunc_smul hr' (dualNeg_isPosFunc η)) (isPosFunc_smul hr' (dualPos_isPosFunc η)) heq
          rw [h, bandProjPos_smul hμ (dualNeg_isPosFunc η) hr',
            bandProjPos_smul hμ (dualPos_isPosFunc η) hr']
          ext f
          simp only [smul_apply, sub_apply, smul_eq_mul]
          ring }

private lemma norm_bandProj_le {μ : CSDual.{u}} (hμ : IsPosFunc μ) (η : CSDual.{u}) :
    ‖bandProj hμ η‖ ≤ bandProjPos hμ (dualAbs_isPosFunc η) 1 := by
  have heq : bandProjPos hμ (dualAbs_isPosFunc η) =
      bandProjPos hμ (dualPos_isPosFunc η) + bandProjPos hμ (dualNeg_isPosFunc η) :=
    bandProjPos_add hμ (dualPos_isPosFunc η) (dualNeg_isPosFunc η)
  rw [heq, add_apply]
  change ‖bandProjPos hμ (dualPos_isPosFunc η) - bandProjPos hμ (dualNeg_isPosFunc η)‖ ≤ _
  have h1 := norm_sub_le (bandProjPos hμ (dualPos_isPosFunc η))
    (bandProjPos hμ (dualNeg_isPosFunc η))
  rw [isPosFunc_norm_eq_one (bandProjPos_isPosFunc hμ (dualPos_isPosFunc η)),
    isPosFunc_norm_eq_one (bandProjPos_isPosFunc hμ (dualNeg_isPosFunc η))] at h1
  exact h1

private lemma bandProjPos_abs_eq_zero_of_bandProj_eq_zero {μ : CSDual.{u}} (hμ : IsPosFunc μ)
    {η : CSDual.{u}} (h0 : bandProj hμ η = 0) :
    bandProjPos hμ (dualAbs_isPosFunc η) = 0 := by
  have heq : bandProjPos hμ (dualPos_isPosFunc η) = bandProjPos hμ (dualNeg_isPosFunc η) :=
    sub_eq_zero.mp h0
  have hdisj : IsDisj (bandProjPos hμ (dualPos_isPosFunc η))
      (bandProjPos hμ (dualNeg_isPosFunc η)) :=
    isDisj_of_le (bandProjPos_isPosFunc hμ _) (bandProjPos_isPosFunc hμ _)
      (bandProjPos_le hμ _) (bandProjPos_le hμ _) (dualPos_isDisj_dualNeg η)
  have hp0 : bandProjPos hμ (dualPos_isPosFunc η) = 0 := by
    apply isPosFunc_eq_zero_of_one (bandProjPos_isPosFunc hμ _)
    have hinf0 := dualInf_eq_zero_of_isDisj (bandProjPos_isPosFunc hμ (dualPos_isPosFunc η))
      (bandProjPos_isPosFunc hμ (dualNeg_isPosFunc η)) hdisj
    have hle := le_dualInf (bandProjPos_isPosFunc hμ (dualPos_isPosFunc η))
      (bandProjPos_isPosFunc hμ (dualNeg_isPosFunc η))
      (fun _ _ => le_rfl) (fun f _ => by rw [heq]) 1 isNonneg_one
    rw [hinf0] at hle
    exact le_antisymm (by simpa using hle) (bandProjPos_isPosFunc hμ _ 1 isNonneg_one)
  have hn0 : bandProjPos hμ (dualNeg_isPosFunc η) = 0 := heq ▸ hp0
  have hadd : bandProjPos hμ (dualAbs_isPosFunc η) =
      bandProjPos hμ (dualPos_isPosFunc η) + bandProjPos hμ (dualNeg_isPosFunc η) :=
    bandProjPos_add hμ (dualPos_isPosFunc η) (dualNeg_isPosFunc η)
  rw [hadd, hp0, hn0, add_zero]

/-! ### Point-Finite Open Families in a CCC Space -/

/-- In a CCC space (`StoneSpace`), any family of nonempty open sets with uniformly bounded
pointwise overlap is countable. -/
private lemma ccc_countable_of_point_bounded (N : ℕ) :
    ∀ {α : Type*} (U : α → Set StoneSpace.{u}),
      (∀ i, IsOpen (U i) ∧ (U i).Nonempty) →
      (∀ (x : StoneSpace.{u}) (H : Finset α), (∀ i ∈ H, x ∈ U i) → H.card ≤ N) →
      Countable α := by
  induction N with
  | zero =>
    intro α U hU hbd
    have hEmpty : IsEmpty α := ⟨fun i => by
      rcases (hU i).2 with ⟨x, hx⟩
      have hle := hbd x {i} (by simpa using hx)
      simp at hle⟩
    exact inferInstance
  | succ N ih =>
    intro α U hU hbd
    classical
    let DisjFams : Set (Set α) :=
      { B | ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (U i) (U j) }
    have hchain : ∀ c ⊆ DisjFams, IsChain (fun s t => s ⊆ t) c →
        ∃ ub ∈ DisjFams, ∀ s ∈ c, s ⊆ ub := by
      intro c hc hch
      refine ⟨⋃ s ∈ c, s, ?_, fun s hs _ hx => Set.mem_biUnion hs hx⟩
      intro i hi j hj hij
      rcases Set.mem_iUnion₂.mp hi with ⟨s1, hs1, hi1⟩
      rcases Set.mem_iUnion₂.mp hj with ⟨s2, hs2, hj2⟩
      rcases hch.total hs1 hs2 with h12 | h21
      · exact hc hs2 i (h12 hi1) j hj2 hij
      · exact hc hs1 i hi1 j (h21 hj2) hij
    obtain ⟨B, hBmax⟩ := zorn_subset DisjFams hchain
    have hB : B ∈ DisjFams := hBmax.prop
    have hBcnt : Countable B := by
      refine stoneSpace_ccc B (fun i => U i.1) (fun i => (hU i.1).1) (fun i => (hU i.1).2) ?_
      intro i j hij
      exact hB i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h))
    have hcover : ∀ k : α, k ∈ B ∨ ∃ b : B, (U k ∩ U b.1).Nonempty := by
      intro k
      by_cases hk : k ∈ B
      · exact Or.inl hk
      · right
        by_contra hnone
        push Not at hnone
        have hBk : insert k B ∈ DisjFams := by
          intro i hi j hj hij
          rcases Set.mem_insert_iff.mp hi with rfl | hiB <;>
            rcases Set.mem_insert_iff.mp hj with rfl | hjB
          · exact (hij rfl).elim
          · exact Set.disjoint_iff_inter_eq_empty.mpr (hnone ⟨j, hjB⟩)
          · exact (Set.disjoint_iff_inter_eq_empty.mpr (hnone ⟨i, hiB⟩)).symm
          · exact hB i hiB j hjB hij
        have hsub : insert k B ⊆ B := hBmax.le_of_ge hBk (Set.subset_insert k B)
        exact hk (hsub (Set.mem_insert k B))
    have hslice_cnt : ∀ b : B, Countable { k : α // k ≠ b.1 ∧ (U k ∩ U b.1).Nonempty } := by
      intro b
      refine ih (fun k => U k.1 ∩ U b.1)
        (fun k => ⟨(hU k.1).1.inter (hU b.1).1, k.2.2⟩) ?_
      intro x H hxH
      let H' : Finset α := insert b.1 (H.image Subtype.val)
      have hbnot : b.1 ∉ H.image Subtype.val := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨k, _, hkb⟩
        exact k.2.1 hkb
      have hcard_img : (H.image Subtype.val).card = H.card :=
        Finset.card_image_of_injective H Subtype.val_injective
      have hH'_card : H'.card = H.card + 1 := by
        rw [Finset.card_insert_of_notMem hbnot, hcard_img]
      by_cases hHemp : H = ∅
      · simp [hHemp]
      · have hHne : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr hHemp
        have hxH'' : ∀ i ∈ H', x ∈ U i := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | himg
          · rcases hHne with ⟨k, hk⟩
            exact (hxH k hk).2
          · rcases Finset.mem_image.mp himg with ⟨k, hk, rfl⟩
            exact (hxH k hk).1
        have hle := hbd x H' hxH''
        omega
    let S : Set α := B ∪ ⋃ b : B, { k : α | k ≠ b.1 ∧ (U k ∩ U b.1).Nonempty }
    have hSuniv : S = Set.univ := by
      ext k
      simp only [Set.mem_univ, iff_true, S, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
      rcases hcover k with hk | ⟨b, hne⟩
      · exact Or.inl hk
      · by_cases hkb : k = b.1
        · exact Or.inl (hkb ▸ b.2)
        · exact Or.inr ⟨b, hkb, hne⟩
    have hScnt : S.Countable := by
      refine (Set.countable_coe_iff.mp hBcnt).union ?_
      have : Countable B := hBcnt
      refine Set.countable_iUnion fun b => ?_
      exact Set.countable_coe_iff.mp (hslice_cnt b)
    rw [hSuniv] at hScnt
    exact Set.countable_univ_iff.mp hScnt

/-! ### Rosenthal's Theorem 1.1 (1970, Acta Math. 124) for `StoneSpace` -/

/-- `C(StoneSpace, ℝ)` is NOT linearly homeomorphic to any dual Banach space `F →L[ℝ] ℝ`. -/
theorem continuousMap_not_equiv_dual
    (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : (F →L[ℝ] ℝ) ≃L[ℝ] CS.{u}) : False := by
  classical
  -- Canonical embedding `J : F → CSDual`, `(J x) f = (T.symm f) x`
  let Tinv : CS.{u} →L[ℝ] (F →L[ℝ] ℝ) := T.symm.toContinuousLinearMap
  let Tfwd : (F →L[ℝ] ℝ) →L[ℝ] CS.{u} := T.toContinuousLinearMap
  let J : F →ₗ[ℝ] CSDual.{u} :=
    { toFun := fun x =>
        (LinearMap.mk₂ ℝ (fun (x' : F) (f : CS.{u}) => Tinv f x')
          (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _)
          (fun _ _ _ => by simp [map_add]) (fun _ _ _ => by simp [map_smul]) x).mkContinuous
          (‖Tinv‖ * ‖x‖) fun f => by
            change |Tinv f x| ≤ ‖Tinv‖ * ‖x‖ * ‖f‖
            have h1 : |Tinv f x| ≤ ‖Tinv f‖ * ‖x‖ := by
              simpa [Real.norm_eq_abs] using (Tinv f).le_opNorm x
            have h2 : ‖Tinv f‖ ≤ ‖Tinv‖ * ‖f‖ := Tinv.le_opNorm f
            have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg x)
            nlinarith [norm_nonneg Tinv, norm_nonneg x, norm_nonneg f]
      map_add' := fun x1 x2 => by
        ext f
        change Tinv f (x1 + x2) = Tinv f x1 + Tinv f x2
        exact map_add _ _ _
      map_smul' := fun r x => by
        ext f
        change Tinv f (r • x) = r * Tinv f x
        exact map_smul _ _ _ }
  have hJ_apply : ∀ (x : F) (f : CS.{u}), J x f = T.symm f x := fun _ _ => rfl
  have hJ_norm_le : ∀ x : F, ‖J x‖ ≤ ‖Tinv‖ * ‖x‖ := fun x => by
    refine ContinuousLinearMap.opNorm_le_bound (J x) (mul_nonneg (norm_nonneg Tinv) (norm_nonneg x))
      fun f => ?_
    change |Tinv f x| ≤ ‖Tinv‖ * ‖x‖ * ‖f‖
    have h1 : |Tinv f x| ≤ ‖Tinv f‖ * ‖x‖ := by
      simpa [Real.norm_eq_abs] using (Tinv f).le_opNorm x
    have h2 : ‖Tinv f‖ ≤ ‖Tinv‖ * ‖f‖ := Tinv.le_opNorm f
    have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg x)
    nlinarith [norm_nonneg Tinv, norm_nonneg x, norm_nonneg f]
  have hnorm_x_le : ∀ x : F, ‖x‖ ≤ ‖Tfwd‖ * ‖J x‖ := fun x => by
    refine NormedSpace.norm_le_dual_bound ℝ x
      (mul_nonneg (norm_nonneg Tfwd) (norm_nonneg (J x))) fun φ => ?_
    have heq : φ x = J x (Tfwd φ) := by
      rw [hJ_apply]
      exact (congrArg (fun ψ : F →L[ℝ] ℝ => ψ x) (T.symm_apply_apply φ)).symm
    rw [heq]
    have h1 := (J x).le_opNorm (Tfwd φ)
    have h2 := Tfwd.le_opNorm φ
    nlinarith [norm_nonneg (J x), norm_nonneg φ]
  have hJ_sep : ∀ f : CS.{u}, f ≠ 0 → ∃ x : F, J x f ≠ 0 := by
    intro f hf
    have hne : T.symm f ≠ 0 := fun h => hf (by
      have := congrArg T h
      simpa using this)
    by_contra hall
    push Not at hall
    apply hne
    ext x
    exact hall x
  -- Maximal pairwise disjoint family `Γ` of nonzero positive functionals in `CSDual`
  let DisjPos : Set (Set CSDual.{u}) :=
    { S | (∀ μ ∈ S, IsPosFunc μ ∧ μ ≠ 0) ∧ ∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν → IsDisj μ ν }
  have hchain : ∀ c ⊆ DisjPos, IsChain (fun s t => s ⊆ t) c →
      ∃ ub ∈ DisjPos, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃ s ∈ c, s, ⟨?_, ?_⟩, fun s hs _ hx => Set.mem_biUnion hs hx⟩
    · intro μ hμ
      rcases Set.mem_iUnion₂.mp hμ with ⟨s, hs, hμs⟩
      exact (hc hs).1 μ hμs
    · intro μ hμ ν hν hne
      rcases Set.mem_iUnion₂.mp hμ with ⟨s1, hs1, hμ1⟩
      rcases Set.mem_iUnion₂.mp hν with ⟨s2, hs2, hν2⟩
      rcases hch.total hs1 hs2 with h12 | h21
      · exact (hc hs2).2 μ (h12 hμ1) ν hν2 hne
      · exact (hc hs1).2 μ hμ1 ν (h21 hν2) hne
  obtain ⟨Γ, hΓmax⟩ := zorn_subset DisjPos hchain
  have hΓ : Γ ∈ DisjPos := hΓmax.prop
  have hΓpos : ∀ γ : Γ, IsPosFunc γ.1 := fun γ => (hΓ.1 γ.1 γ.2).1
  have hΓne : ∀ γ : Γ, γ.1 ≠ 0 := fun γ => (hΓ.1 γ.1 γ.2).2
  -- Completeness of `Γ`: if `η ≥ 0` and `η f > 0` (`f ≥ 0`), then `∃ γ : Γ, bandProjPos γ η f > 0`
  have hΓ_complete : ∀ (η : CSDual.{u}) (hη : IsPosFunc η) (f : CS.{u}),
      IsNonneg f → 0 < η f → ∃ γ : Γ, 0 < bandProjPos (hΓpos γ) hη f := by
    intro η hη f hf hηf
    by_contra hall
    push Not at hall
    -- Build `S_η = sSup_{H : Finset Γ} ∑_{γ ∈ H} bandProjPos γ η`
    let sumVal : CS.{u} → ℝ := fun g =>
      sSup { r : ℝ | ∃ H : Finset Γ, (∑ γ ∈ H, bandProjPos (hΓpos γ) hη g) = r }
    have hsum_le : ∀ (H : Finset Γ) (g : CS.{u}), IsNonneg g →
        (∑ γ ∈ H, bandProjPos (hΓpos γ) hη g) ≤ η g := by
      intro H g hg
      have hfin := finset_disj_sum_le H (fun γ => bandProjPos (hΓpos γ) hη) η hη
        (fun γ _ => bandProjPos_isPosFunc _ _)
        (fun γ _ => bandProjPos_le _ _)
        (fun γ1 _ γ2 _ hne => bandProjPos_disj_of_disj (hΓpos γ1) (hΓpos γ2) hη
          (hΓ.2 γ1.1 γ1.2 γ2.1 γ2.2 (fun h => hne (Subtype.ext h))))
      simpa using hfin g hg
    have hsum_bdd : ∀ g, IsNonneg g →
        BddAbove { r : ℝ | ∃ H : Finset Γ, (∑ γ ∈ H, bandProjPos (hΓpos γ) hη g) = r } :=
      fun g hg => ⟨η g, fun _ ⟨H, hH⟩ => hH ▸ hsum_le H g hg⟩
    have hsum_ne : ∀ g,
        { r : ℝ | ∃ H : Finset Γ, (∑ γ ∈ H, bandProjPos (hΓpos γ) hη g) = r }.Nonempty :=
      fun _ => ⟨0, ∅, by simp⟩
    have hsum_nonneg : ∀ g, IsNonneg g → 0 ≤ sumVal g := fun g hg =>
      le_csSup (hsum_bdd g hg) ⟨∅, by simp⟩
    have hsum_le_η : ∀ g, IsNonneg g → sumVal g ≤ η g := fun g hg =>
      csSup_le (hsum_ne g) fun _ ⟨H, hH⟩ => hH ▸ hsum_le H g hg
    have hsum_add : ∀ g1 g2, IsNonneg g1 → IsNonneg g2 →
        sumVal (g1 + g2) = sumVal g1 + sumVal g2 := fun g1 g2 hg1 hg2 => by
      apply le_antisymm
      · refine csSup_le (hsum_ne (g1 + g2)) ?_
        rintro _ ⟨H, rfl⟩
        simp_rw [map_add, Finset.sum_add_distrib]
        exact add_le_add (le_csSup (hsum_bdd g1 hg1) ⟨H, rfl⟩)
          (le_csSup (hsum_bdd g2 hg2) ⟨H, rfl⟩)
      · have hpair : ∀ H1 H2 : Finset Γ,
            (∑ γ ∈ H1, bandProjPos (hΓpos γ) hη g1) + (∑ γ ∈ H2, bandProjPos (hΓpos γ) hη g2) ≤
              sumVal (g1 + g2) := fun H1 H2 => by
          have h1 : (∑ γ ∈ H1, bandProjPos (hΓpos γ) hη g1) ≤
              ∑ γ ∈ H1 ∪ H2, bandProjPos (hΓpos γ) hη g1 :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              fun γ _ _ => bandProjPos_isPosFunc _ _ g1 hg1
          have h2 : (∑ γ ∈ H2, bandProjPos (hΓpos γ) hη g2) ≤
              ∑ γ ∈ H1 ∪ H2, bandProjPos (hΓpos γ) hη g2 :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
              fun γ _ _ => bandProjPos_isPosFunc _ _ g2 hg2
          have h3 : (∑ γ ∈ H1 ∪ H2, bandProjPos (hΓpos γ) hη g1) +
              (∑ γ ∈ H1 ∪ H2, bandProjPos (hΓpos γ) hη g2) =
              ∑ γ ∈ H1 ∪ H2, bandProjPos (hΓpos γ) hη (g1 + g2) := by
            simp_rw [map_add, Finset.sum_add_distrib]
          exact (add_le_add h1 h2).trans (h3.le.trans
            (le_csSup (hsum_bdd (g1 + g2) (isNonneg_add hg1 hg2)) ⟨H1 ∪ H2, rfl⟩))
        have h1 : ∀ r1 ∈ { r | ∃ H : Finset Γ, (∑ γ ∈ H, bandProjPos (hΓpos γ) hη g1) = r },
            r1 + sumVal g2 ≤ sumVal (g1 + g2) := by
          rintro _ ⟨H1, rfl⟩
          have : sumVal g2 ≤ sumVal (g1 + g2) - ∑ γ ∈ H1, bandProjPos (hΓpos γ) hη g1 :=
            csSup_le (hsum_ne g2) fun _ ⟨H2, hH2⟩ => by linarith [hpair H1 H2]
          linarith
        have : sumVal g1 ≤ sumVal (g1 + g2) - sumVal g2 :=
          csSup_le (hsum_ne g1) fun r1 hr1 => by linarith [h1 r1 hr1]
        linarith
    have hsum_smul : ∀ (r : ℝ) g, 0 ≤ r → IsNonneg g → sumVal (r • g) = r * sumVal g := by
      intro r g hr hg
      rcases eq_or_lt_of_le hr with rfl | hrp
      · simp only [zero_smul, zero_mul]
        apply le_antisymm
        · simpa [map_zero] using hsum_le_η 0 isNonneg_zero
        · exact hsum_nonneg 0 isNonneg_zero
      · apply le_antisymm
        · refine csSup_le (hsum_ne (r • g)) ?_
          rintro _ ⟨H, rfl⟩
          simp_rw [map_smul, smul_eq_mul, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (le_csSup (hsum_bdd g hg) ⟨H, rfl⟩) hr
        · rw [← le_div_iff₀' hrp]
          refine csSup_le (hsum_ne g) ?_
          rintro _ ⟨H, rfl⟩
          rw [le_div_iff₀' hrp]
          have h := le_csSup (hsum_bdd (r • g) (isNonneg_smul hr hg)) ⟨H, rfl⟩
          have hmul : (∑ γ ∈ H, bandProjPos (hΓpos γ) hη (r • g)) =
              r * ∑ γ ∈ H, bandProjPos (hΓpos γ) hη g := by
            simp_rw [map_smul, smul_eq_mul, ← Finset.mul_sum]
          linarith
    let Sη : CSDual.{u} :=
      mkPosDual sumVal ‖η‖ (norm_nonneg η) hsum_nonneg
        (fun g hg => (hsum_le_η g hg).trans
          ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using η.le_opNorm g)))
        hsum_add hsum_smul
    let rem : CSDual.{u} := η - Sη
    have hrem_pos : IsPosFunc rem := fun g hg => by
      change η g - Sη g ≥ 0
      rw [mkPosDual_apply_of_nonneg _ _ _ _ _ _ _ hg]
      linarith [hsum_le_η g hg]
    have hrem_disj : ∀ γ : Γ, IsDisj rem γ.1 := fun γ => by
      have hle : funcLe rem (η - bandProjPos (hΓpos γ) hη) := fun g hg => by
        change η g - Sη g ≤ η g - bandProjPos (hΓpos γ) hη g
        rw [mkPosDual_apply_of_nonneg _ _ _ _ _ _ _ hg]
        have h1 : bandProjPos (hΓpos γ) hη g ≤ sumVal g :=
          le_csSup (hsum_bdd g hg) ⟨{γ}, by simp⟩
        linarith
      exact isDisj_of_le hrem_pos (hΓpos γ) hle (fun _ _ => le_rfl)
        (sub_bandProjPos_disj (hΓpos γ) hη)
    have hrem_zero : rem = 0 := by
      by_contra hne
      have hnotmem : rem ∉ Γ := fun hmem => by
        have hd := hrem_disj ⟨rem, hmem⟩
        rcases hd with ⟨hrp, _, h0⟩
        have hle := le_dualInf hrp hrp (fun _ _ => le_rfl) (fun _ _ => le_rfl) 1 isNonneg_one
        rw [h0] at hle
        exact hne (isPosFunc_eq_zero_of_one hrp (le_antisymm hle (hrp 1 isNonneg_one)))
      have hins : insert rem Γ ∈ DisjPos := by
        refine ⟨?_, ?_⟩
        · intro μ hμ
          rcases Set.mem_insert_iff.mp hμ with rfl | hμΓ
          · exact ⟨hrem_pos, hne⟩
          · exact hΓ.1 μ hμΓ
        · intro μ hμ ν hν hμν
          rcases Set.mem_insert_iff.mp hμ with rfl | hμΓ <;>
            rcases Set.mem_insert_iff.mp hν with rfl | hνΓ
          · exact (hμν rfl).elim
          · exact hrem_disj ⟨ν, hνΓ⟩
          · exact isDisj_symm (hrem_disj ⟨μ, hμΓ⟩)
          · exact hΓ.2 μ hμΓ ν hνΓ hμν
      have hsub := hΓmax.le_of_ge hins (Set.subset_insert rem Γ)
      exact hnotmem (hsub (Set.mem_insert rem Γ))
    have hSηf : Sη f = 0 := by
      rw [mkPosDual_apply_of_nonneg _ _ _ _ _ _ _ hf]
      apply le_antisymm
      · refine csSup_le (hsum_ne f) ?_
        rintro _ ⟨H, rfl⟩
        exact Finset.sum_nonpos fun γ _ => hall γ
      · exact hsum_nonneg f hf
    have hηf0 : η f = 0 := by
      have hval := congrArg (fun φ : CSDual.{u} => φ f) hrem_zero
      change η f - Sη f = 0 at hval
      linarith
    linarith
  -- Active coordinates `Γ0 := { γ : Γ | ∃ x : F, bandProj (hΓpos γ) (J x) ≠ 0 }`
  let Γ0 : Set Γ := { γ : Γ | ∃ x : F, bandProj (hΓpos γ) (J x) ≠ 0 }
  by_cases hΓ0_cnt : Γ0.Countable
  · -- Case 1: `Γ0` is countable -> build strictly positive bounded linear functional on `CS`
    have hΓ0_ne : Γ0.Nonempty := by
      have h1ne : (1 : CS.{u}) ≠ 0 := by
        intro h
        obtain ⟨s⟩ := (inferInstance : Nonempty StoneSpace.{u})
        have := congrArg (fun f : CS.{u} => f s) h
        norm_num at this
      obtain ⟨x, hx⟩ := hJ_sep 1 h1ne
      have habs : 0 < dualAbs (J x) 1 := by
        have h1 := abs_apply_le_dualAbs (J x) 1
        have hca : cAbs (1 : CS.{u}) = 1 := by ext s; simp [cAbs]
        rw [hca] at h1
        exact lt_of_lt_of_le (abs_pos.mpr hx) h1
      obtain ⟨γ, hγ⟩ := hΓ_complete (dualAbs (J x)) (dualAbs_isPosFunc (J x)) 1 isNonneg_one habs
      refine ⟨γ, x, fun hzero => ?_⟩
      have h0 := bandProjPos_abs_eq_zero_of_bandProj_eq_zero (hΓpos γ) hzero
      rw [h0] at hγ
      simp at hγ
    have : Nonempty Γ0 := hΓ0_ne.to_subtype
    have : Countable Γ0 := Set.countable_coe_iff.mpr hΓ0_cnt
    obtain ⟨enum, henum⟩ := exists_surjective_nat Γ0
    let w : ℕ → CSDual.{u} := fun n =>
      ((2 : ℝ)⁻¹ ^ (n + 1) / (enum n).1.1 1) • (enum n).1.1
    have hw_pos : ∀ n : ℕ, IsPosFunc (w n) := fun n => by
      have h1pos : 0 < (enum n).1.1 1 := by
        by_contra hle
        push Not at hle
        exact hΓne (enum n).1 (isPosFunc_eq_zero_of_one (hΓpos (enum n).1)
          (le_antisymm hle (hΓpos (enum n).1 1 isNonneg_one)))
      exact isPosFunc_smul (by positivity) (hΓpos (enum n).1)
    have hw_norm : ∀ n : ℕ, ‖w n‖ = (2 : ℝ)⁻¹ ^ (n + 1) := fun n => by
      have h1pos : 0 < (enum n).1.1 1 := by
        by_contra hle
        push Not at hle
        exact hΓne (enum n).1 (isPosFunc_eq_zero_of_one (hΓpos (enum n).1)
          (le_antisymm hle (hΓpos (enum n).1 1 isNonneg_one)))
      rw [isPosFunc_norm_eq_one (hw_pos n)]
      simp only [w, smul_apply, smul_eq_mul]
      field_simp [h1pos.ne']
    have hgeom_sum : Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1)) := by
      have hgeom : Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact (hgeom.mul_right (2 : ℝ)⁻¹).congr fun n => by rw [pow_succ]
    have hgeom_tsum : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) = 1 := by
      have h1 : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n) = (1 - (2 : ℝ)⁻¹)⁻¹ :=
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)
      have h2 : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) = (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n) * (2 : ℝ)⁻¹ := by
        rw [show (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1)) = fun n => (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹
          from funext fun n => pow_succ _ _, tsum_mul_right]
      rw [h2, h1]
      norm_num
    have hsumm_eval : ∀ f : CS.{u}, Summable (fun n : ℕ => w n f) := fun f => by
      refine Summable.of_norm_bounded (g := fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) * ‖f‖)
        (hgeom_sum.mul_right ‖f‖) fun n => ?_
      have h1 := (w n).le_opNorm f
      rwa [hw_norm n] at h1
    let ν : CSDual.{u} :=
      ({ toFun := fun f => ∑' n : ℕ, w n f
         map_add' := fun f1 f2 => by
           simp_rw [map_add]
           exact (hsumm_eval f1).tsum_add (hsumm_eval f2)
         map_smul' := fun r f => by
           simp only [RingHom.id_apply, smul_eq_mul]
           simp_rw [map_smul, smul_eq_mul]
           exact tsum_mul_left } : CS.{u} →ₗ[ℝ] ℝ).mkContinuous 1 fun f => by
        change |∑' n : ℕ, w n f| ≤ 1 * ‖f‖
        have h1 : |∑' n : ℕ, w n f| ≤ ∑' n : ℕ, |w n f| := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hsumm_eval f).norm
        have h2 : (∑' n : ℕ, |w n f|) ≤ ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * ‖f‖ := by
          refine Summable.tsum_le_tsum (fun n => ?_) (hsumm_eval f).abs
            (hgeom_sum.mul_right ‖f‖)
          have hb := (w n).le_opNorm f
          rw [Real.norm_eq_abs, hw_norm n] at hb
          exact hb
        have h3 : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * ‖f‖) = 1 * ‖f‖ := by
          rw [tsum_mul_right, hgeom_tsum]
        linarith
    have hν_apply : ∀ f : CS.{u}, ν f = ∑' n : ℕ, w n f := fun _ => rfl
    have hν_pos : ∀ f : CS.{u}, (∀ s, 0 ≤ f s) → 0 ≤ ν f := fun f hf => by
      rw [hν_apply f]
      exact tsum_nonneg fun n => hw_pos n f hf
    have hν_strict : ∀ C : Set StoneSpace.{u}, (hC : IsClopen C) → C.Nonempty →
        0 < ν (clopenInd hC) := fun C hC ⟨s0, hs0⟩ => by
      have hind_ne : clopenInd hC ≠ 0 := by
        intro h
        have hval := congrArg (fun f : CS.{u} => f s0) h
        rw [clopenInd_apply_of_mem hC hs0] at hval
        norm_num at hval
      obtain ⟨x, hx⟩ := hJ_sep (clopenInd hC) hind_ne
      have habs : 0 < dualAbs (J x) (clopenInd hC) := by
        have h1 := abs_apply_le_dualAbs (J x) (clopenInd hC)
        have hca : cAbs (clopenInd hC) = clopenInd hC := by
          ext s
          exact abs_of_nonneg (clopenInd_nonneg hC s)
        rw [hca] at h1
        exact lt_of_lt_of_le (abs_pos.mpr hx) h1
      obtain ⟨γ, hγ⟩ := hΓ_complete (dualAbs (J x)) (dualAbs_isPosFunc (J x))
        (clopenInd hC) (clopenInd_nonneg hC) habs
      have hγ_mem : γ ∈ Γ0 := ⟨x, fun hzero => by
        have h0 := bandProjPos_abs_eq_zero_of_bandProj_eq_zero (hΓpos γ) hzero
        rw [h0] at hγ
        simp at hγ⟩
      have hγ_ind_pos : 0 < γ.1 (clopenInd hC) := by
        by_contra hle
        push Not at hle
        have h0 : γ.1 (clopenInd hC) = 0 :=
          le_antisymm hle (hΓpos γ (clopenInd hC) (clopenInd_nonneg hC))
        have hbp0 := bandProjPos_zero_of_zero (hΓpos γ) (dualAbs_isPosFunc (J x))
          (clopenInd_nonneg hC) h0
        linarith
      obtain ⟨n, hn⟩ := henum ⟨γ, hγ_mem⟩
      have hwn_pos : 0 < w n (clopenInd hC) := by
        have h1pos : 0 < (enum n).1.1 1 := by
          by_contra hle
          push Not at hle
          exact hΓne (enum n).1 (isPosFunc_eq_zero_of_one (hΓpos (enum n).1)
            (le_antisymm hle (hΓpos (enum n).1 1 isNonneg_one)))
        have heq : (enum n).1 = γ := congrArg Subtype.val hn
        simp only [w, smul_apply, smul_eq_mul, heq]
        have h1pos' : 0 < γ.1 1 := heq ▸ h1pos
        positivity
      rw [hν_apply (clopenInd hC)]
      exact lt_of_lt_of_le hwn_pos ((hsumm_eval (clopenInd hC)).le_tsum n
        fun k _ => hw_pos k _ (clopenInd_nonneg hC))
    exact stoneSpace_no_strictly_positive_functional ν hν_pos hν_strict
  · -- Case 2: `Γ0` is uncountable -> build uniformly point-finite uncountable open family
    have hpick_x : ∀ γ : Γ0, ∃ x : F, ‖J x‖ = 1 ∧ bandProj (hΓpos γ.1) (J x) ≠ 0 := by
      intro γ
      rcases γ.2 with ⟨x0, hx0⟩
      have hJx0_ne : J x0 ≠ 0 := fun h => hx0 (by rw [h, map_zero])
      have hnorm_pos : 0 < ‖J x0‖ := csDual_norm_pos hJx0_ne
      refine ⟨‖J x0‖⁻¹ • x0, ?_, ?_⟩
      · rw [map_smul]
        apply le_antisymm
        · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
          rw [smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
            abs_of_pos (inv_pos.mpr hnorm_pos), one_mul]
          have hbd := (J x0).le_opNorm f
          rw [Real.norm_eq_abs] at hbd
          have hmul := mul_le_mul_of_nonneg_left hbd (inv_pos.mpr hnorm_pos).le
          have hsimp : ‖J x0‖⁻¹ * (‖J x0‖ * ‖f‖) = ‖f‖ := by
            rw [← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
          linarith
        · have hle : ‖J x0‖ ≤ ‖J x0‖ * ‖‖J x0‖⁻¹ • J x0‖ := by
            refine ContinuousLinearMap.opNorm_le_bound _
              (mul_nonneg hnorm_pos.le (ContinuousLinearMap.opNorm_nonneg _)) fun f => ?_
            have hbd := (‖J x0‖⁻¹ • J x0).le_opNorm f
            rw [smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
              abs_of_pos (inv_pos.mpr hnorm_pos)] at hbd
            have hmul := mul_le_mul_of_nonneg_left hbd hnorm_pos.le
            have hsimp : ‖J x0‖ * (‖J x0‖⁻¹ * |J x0 f|) = |J x0 f| := by
              rw [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
            rw [Real.norm_eq_abs]
            linarith
          nlinarith
      · rw [map_smul, map_smul]
        exact smul_ne_zero (inv_ne_zero hnorm_pos.ne') hx0
    let xfam : Γ0 → F := fun γ => Classical.choose (hpick_x γ)
    have hxfam_norm : ∀ γ : Γ0, ‖J (xfam γ)‖ = 1 := fun γ => (Classical.choose_spec (hpick_x γ)).1
    have hxfam_ne : ∀ γ : Γ0, bandProj (hΓpos γ.1) (J (xfam γ)) ≠ 0 :=
      fun γ => (Classical.choose_spec (hpick_x γ)).2
    -- Pigeonhole on `n : ℕ` for `‖bandProj γ (J (xfam γ))‖ > 1 / (n + 1)`
    let piece : ℕ → Set Γ0 := fun n =>
      { γ : Γ0 | 1 / ((n : ℝ) + 1) < ‖bandProj (hΓpos γ.1) (J (xfam γ))‖ }
    have hcov : (Set.univ : Set Γ0) ⊆ ⋃ n : ℕ, piece n := by
      intro γ _
      have hpos : 0 < ‖bandProj (hΓpos γ.1) (J (xfam γ))‖ := csDual_norm_pos (hxfam_ne γ)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    have hex_n : ∃ n : ℕ, ¬ (piece n).Countable := by
      by_contra hall
      push Not at hall
      have huniv : (Set.univ : Set Γ0).Countable := (Set.countable_iUnion hall).mono hcov
      have : Countable Γ0 := Set.countable_univ_iff.mp huniv
      exact hΓ0_cnt (Set.countable_coe_iff.mp this)
    rcases hex_n with ⟨n0, hA_unc⟩
    let A : Set Γ0 := piece n0
    let δ : ℝ := 1 / ((n0 : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    -- Pick `g_α ∈ CS` with `‖g_α‖ ≤ 1` and `(bandProj α (J (xfam α))) g_α > δ`
    have hpick_g : ∀ α : A, ∃ g : CS.{u}, ‖g‖ ≤ 1 ∧ δ < bandProj (hΓpos α.1.1) (J (xfam α.1)) g := by
      intro α
      have hgt : δ < ‖bandProj (hΓpos α.1.1) (J (xfam α.1))‖ := α.2
      by_contra hnone
      push Not at hnone
      have hle : ‖bandProj (hΓpos α.1.1) (J (xfam α.1))‖ ≤ δ := by
        refine ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun g => ?_
        by_cases hg0 : g = 0
        · simp [hg0]
        · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
          have h1 : ‖‖g‖⁻¹ • g‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgn),
              inv_mul_cancel₀ hgn.ne']
          have h2 : ‖-(‖g‖⁻¹ • g)‖ ≤ 1 := by rwa [norm_neg]
          have ha := hnone (‖g‖⁻¹ • g) h1
          have hb := hnone (-(‖g‖⁻¹ • g)) h2
          rw [map_smul, smul_eq_mul] at ha
          rw [map_neg, map_smul, smul_eq_mul] at hb
          rw [Real.norm_eq_abs, abs_le]
          constructor
          · have := mul_le_mul_of_nonneg_left hb hgn.le
            have hmul : ‖g‖ * -(‖g‖⁻¹ * bandProj (hΓpos α.1.1) (J (xfam α.1)) g) =
                -bandProj (hΓpos α.1.1) (J (xfam α.1)) g := by field_simp [hgn.ne']
            linarith
          · have := mul_le_mul_of_nonneg_left ha hgn.le
            have hmul : ‖g‖ * (‖g‖⁻¹ * bandProj (hΓpos α.1.1) (J (xfam α.1)) g) =
                bandProj (hΓpos α.1.1) (J (xfam α.1)) g := by field_simp [hgn.ne']
            linarith
      linarith
    let gfam : A → CS.{u} := fun α => Classical.choose (hpick_g α)
    have hgfam_norm : ∀ α : A, ‖gfam α‖ ≤ 1 := fun α => (Classical.choose_spec (hpick_g α)).1
    have hgfam_gt : ∀ α : A, δ < bandProj (hΓpos α.1.1) (J (xfam α.1)) (gfam α) :=
      fun α => (Classical.choose_spec (hpick_g α)).2
    -- Define `ψ_α : F →L[ℝ] ℝ` by `ψ_α x = bandProj α (J x) (gfam α)`
    let M_symm : ℝ := ‖Tinv‖
    let M_fwd : ℝ := ‖Tfwd‖
    have hM_fwd_pos : 0 < M_fwd := by
      by_contra hle
      push Not at hle
      have hnorm0 : ‖Tfwd‖ = 0 := le_antisymm hle (ContinuousLinearMap.opNorm_nonneg Tfwd)
      have h1ne : (1 : CS.{u}) ≠ 0 := by
        intro h
        obtain ⟨s⟩ := (inferInstance : Nonempty StoneSpace.{u})
        have := congrArg (fun f : CS.{u} => f s) h
        norm_num at this
      have hbd := Tfwd.le_opNorm (T.symm 1)
      rw [hnorm0, zero_mul] at hbd
      have hval0 : Tfwd (T.symm 1) = 0 := norm_eq_zero.mp (le_antisymm hbd (norm_nonneg _))
      have heq : (1 : CS.{u}) = Tfwd (T.symm 1) := (T.apply_symm_apply 1).symm
      exact h1ne (heq.trans hval0)
    have hM_symm_pos : 0 < M_symm := by
      by_contra hle
      push Not at hle
      have hnorm0 : ‖Tinv‖ = 0 := le_antisymm hle (ContinuousLinearMap.opNorm_nonneg Tinv)
      have h1ne : (1 : CS.{u}) ≠ 0 := by
        intro h
        obtain ⟨s⟩ := (inferInstance : Nonempty StoneSpace.{u})
        have := congrArg (fun f : CS.{u} => f s) h
        norm_num at this
      have hbd := Tinv.le_opNorm (1 : CS.{u})
      rw [hnorm0, zero_mul] at hbd
      have hts : T.symm (1 : CS.{u}) = 0 := by
        ext x
        have hx := (Tinv 1).le_opNorm x
        have h0' : ‖Tinv (1 : CS.{u})‖ = 0 :=
          le_antisymm hbd (ContinuousLinearMap.opNorm_nonneg (Tinv 1))
        rw [h0', zero_mul, Real.norm_eq_abs] at hx
        exact abs_nonpos_iff.mp hx
      exact h1ne (by rw [← T.apply_symm_apply 1, hts, map_zero])
    let ψ : A → (F →L[ℝ] ℝ) := fun α =>
      ({ toFun := fun x => bandProj (hΓpos α.1.1) (J x) (gfam α)
         map_add' := fun x1 x2 => by simp [map_add]
         map_smul' := fun r x => by simp [map_smul] } : F →ₗ[ℝ] ℝ).mkContinuous M_symm fun x => by
        change |bandProj (hΓpos α.1.1) (J x) (gfam α)| ≤ M_symm * ‖x‖
        have h1 : |bandProj (hΓpos α.1.1) (J x) (gfam α)| ≤
            ‖bandProj (hΓpos α.1.1) (J x)‖ * ‖gfam α‖ := by
          simpa [Real.norm_eq_abs] using (bandProj (hΓpos α.1.1) (J x)).le_opNorm (gfam α)
        have h2 : ‖bandProj (hΓpos α.1.1) (J x)‖ ≤ ‖J x‖ := by
          calc
            ‖bandProj (hΓpos α.1.1) (J x)‖
                ≤ bandProjPos (hΓpos α.1.1) (dualAbs_isPosFunc (J x)) 1 :=
                  norm_bandProj_le (hΓpos α.1.1) (J x)
            _ ≤ dualAbs (J x) 1 := bandProjPos_le _ _ 1 isNonneg_one
            _ = ‖J x‖ := dualAbs_one_eq_norm (J x)
        calc
          |bandProj (hΓpos α.1.1) (J x) (gfam α)|
              ≤ ‖bandProj (hΓpos α.1.1) (J x)‖ * ‖gfam α‖ := h1
          _ ≤ ‖bandProj (hΓpos α.1.1) (J x)‖ :=
                mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) (hgfam_norm α)
          _ ≤ ‖J x‖ := h2
          _ ≤ M_symm * ‖x‖ := hJ_norm_le x
    -- Define `f_α := T (ψ α) ∈ CS`
    let ffam : A → CS.{u} := fun α => T (ψ α)
    let η0 : ℝ := δ / (M_fwd * M_symm)
    have hη0_pos : 0 < η0 := by positivity
    have hffam_norm : ∀ α : A, η0 < ‖ffam α‖ := fun α => by
      have hx_le : ‖xfam α.1‖ ≤ M_fwd := by
        simpa [hxfam_norm α.1, M_fwd] using hnorm_x_le (xfam α.1)
      have hψ_gt : δ / M_fwd < ‖ψ α‖ := by
        rw [div_lt_iff₀ hM_fwd_pos]
        have h1 := (ψ α).le_opNorm (xfam α.1)
        rw [Real.norm_eq_abs] at h1
        have h2 : δ < ψ α (xfam α.1) := hgfam_gt α
        have h3 : ψ α (xfam α.1) ≤ ‖ψ α‖ * ‖xfam α.1‖ := (le_abs_self _).trans h1
        have h4 : ‖ψ α‖ * ‖xfam α.1‖ ≤ ‖ψ α‖ * M_fwd :=
          mul_le_mul_of_nonneg_left hx_le (norm_nonneg _)
        linarith
      have hT_le : ‖ψ α‖ ≤ M_symm * ‖ffam α‖ := by
        have h1 := (T.symm : CS.{u} →L[ℝ] (F →L[ℝ] ℝ)).le_opNorm (ffam α)
        simpa [ffam, M_symm] using h1
      have hmul : δ / M_fwd < M_symm * ‖ffam α‖ := lt_of_lt_of_le hψ_gt hT_le
      dsimp only [η0]
      rw [div_lt_iff₀ (mul_pos hM_fwd_pos hM_symm_pos)]
      have := (div_lt_iff₀ hM_fwd_pos).mp hmul
      linarith
    -- Uniform bound on every finite sum `‖∑_{α ∈ H} ffam α‖ ≤ M_fwd * M_symm`
    have hsum_ffam_le : ∀ H : Finset A, ‖∑ α ∈ H, ffam α‖ ≤ M_fwd * M_symm := fun H => by
      have hTsum : ∑ α ∈ H, ffam α = T (∑ α ∈ H, ψ α) := (map_sum T ψ H).symm
      rw [hTsum]
      have h1 := (T : (F →L[ℝ] ℝ) →L[ℝ] CS.{u}).le_opNorm (∑ α ∈ H, ψ α)
      have hψsum : ‖∑ α ∈ H, ψ α‖ ≤ M_symm := by
        refine ContinuousLinearMap.opNorm_le_bound _ hM_symm_pos.le fun x => ?_
        rw [Real.norm_eq_abs, FunLike.coe_sum, Finset.sum_apply]
        have htri : |∑ α ∈ H, ψ α x| ≤ ∑ α ∈ H, |ψ α x| := Finset.abs_sum_le_sum_abs _ _
        have hterm : ∑ α ∈ H, |ψ α x| ≤ ∑ α ∈ H, bandProjPos (hΓpos α.1.1) (dualAbs_isPosFunc (J x)) 1 := by
          refine Finset.sum_le_sum fun α _ => ?_
          have ha : |ψ α x| ≤ ‖bandProj (hΓpos α.1.1) (J x)‖ * ‖gfam α‖ := by
            simpa [Real.norm_eq_abs, ψ] using (bandProj (hΓpos α.1.1) (J x)).le_opNorm (gfam α)
          exact ha.trans ((mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) (hgfam_norm α)).trans
            (norm_bandProj_le (hΓpos α.1.1) (J x)))
        have hdisj_sum : (∑ α ∈ H, bandProjPos (hΓpos α.1.1) (dualAbs_isPosFunc (J x)) 1) ≤
            dualAbs (J x) 1 := by
          have hfin := finset_disj_sum_le H
            (fun α => bandProjPos (hΓpos α.1.1) (dualAbs_isPosFunc (J x)))
            (dualAbs (J x)) (dualAbs_isPosFunc (J x))
            (fun α _ => bandProjPos_isPosFunc _ _)
            (fun α _ => bandProjPos_le _ _)
            (fun α1 _ α2 _ hne => bandProjPos_disj_of_disj (hΓpos α1.1.1) (hΓpos α2.1.1)
              (dualAbs_isPosFunc (J x))
              (hΓ.2 α1.1.1.1 α1.1.1.2 α2.1.1.1 α2.1.1.2 fun h =>
                hne (Subtype.ext (Subtype.ext (Subtype.ext h)))))
          simpa using hfin 1 isNonneg_one
        rw [dualAbs_one_eq_norm] at hdisj_sum
        exact htri.trans (hterm.trans (hdisj_sum.trans (hJ_norm_le x)))
      exact h1.trans (mul_le_mul_of_nonneg_left hψsum (norm_nonneg _))
    -- Split `A` into `A+` (`∃ s, ffam α s > η0`) and `A-` (`∃ s, -ffam α s > η0`)
    let Apos : Set A := { α : A | ∃ s : StoneSpace.{u}, η0 < ffam α s }
    let Aneg : Set A := { α : A | ∃ s : StoneSpace.{u}, η0 < -(ffam α s) }
    have hsplit : (Set.univ : Set A) ⊆ Apos ∪ Aneg := by
      intro α _
      have hgt : η0 < ‖ffam α‖ := hffam_norm α
      have hex : ∃ s : StoneSpace.{u}, η0 < |ffam α s| := by
        by_contra hnone
        push Not at hnone
        have hle : ‖ffam α‖ ≤ η0 := by
          rw [ContinuousMap.norm_le (ffam α) hη0_pos.le]
          intro s
          simpa [Real.norm_eq_abs] using hnone s
        linarith
      rcases hex with ⟨s, hs⟩
      rcases lt_abs.mp hs with h1 | h2
      · exact Or.inl ⟨s, h1⟩
      · exact Or.inr ⟨s, h2⟩
    obtain ⟨Nbound, hNbound⟩ := exists_nat_gt (M_fwd * M_symm / η0)
    have hApos_cnt : Apos.Countable := by
      have : Countable Apos := by
        refine ccc_countable_of_point_bounded Nbound
          (fun α : Apos => { s : StoneSpace.{u} | η0 < ffam α.1 s })
          (fun α => ⟨isOpen_lt continuous_const (ffam α.1).continuous, α.2⟩) ?_
        intro s H hsH
        let H' : Finset A := H.image Subtype.val
        have hsum_gt : (H.card : ℝ) * η0 ≤ ∑ α ∈ H', ffam α s := by
          have h1 : (H.card : ℝ) * η0 = ∑ _α ∈ H, η0 := by simp
          rw [h1, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
          exact Finset.sum_le_sum fun α hα => (hsH α hα).le
        have hsum_le : ∑ α ∈ H', ffam α s ≤ M_fwd * M_symm := by
          have heval : (∑ α ∈ H', ffam α) s = ∑ α ∈ H', ffam α s := by simp
          rw [← heval]
          exact ((le_abs_self _).trans
            (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (∑ α ∈ H', ffam α) s)).trans
            (hsum_ffam_le H')
        have hlt' : (H.card : ℝ) * η0 < (Nbound : ℝ) * η0 :=
          lt_of_le_of_lt (hsum_gt.trans hsum_le) ((div_lt_iff₀ hη0_pos).mp hNbound)
        have hlt : (H.card : ℝ) < (Nbound : ℝ) := lt_of_mul_lt_mul_right hlt' hη0_pos.le
        exact Nat.le_of_lt (by exact_mod_cast hlt)
      exact Set.countable_coe_iff.mp this
    have hAneg_cnt : Aneg.Countable := by
      have : Countable Aneg := by
        refine ccc_countable_of_point_bounded Nbound
          (fun α : Aneg => { s : StoneSpace.{u} | η0 < -(ffam α.1 s) })
          (fun α => ⟨isOpen_lt continuous_const (ffam α.1).continuous.neg, α.2⟩) ?_
        intro s H hsH
        let H' : Finset A := H.image Subtype.val
        have hsum_gt : (H.card : ℝ) * η0 ≤ ∑ α ∈ H', -(ffam α s) := by
          have h1 : (H.card : ℝ) * η0 = ∑ _α ∈ H, η0 := by simp
          rw [h1, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
          exact Finset.sum_le_sum fun α hα => (hsH α hα).le
        have hsum_le : ∑ α ∈ H', -(ffam α s) ≤ M_fwd * M_symm := by
          have heval : -((∑ α ∈ H', ffam α) s) = ∑ α ∈ H', -(ffam α s) := by
            simp [Finset.sum_neg_distrib]
          rw [← heval]
          exact ((neg_le_abs _).trans
            (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (∑ α ∈ H', ffam α) s)).trans
            (hsum_ffam_le H')
        have hlt' : (H.card : ℝ) * η0 < (Nbound : ℝ) * η0 :=
          lt_of_le_of_lt (hsum_gt.trans hsum_le) ((div_lt_iff₀ hη0_pos).mp hNbound)
        have hlt : (H.card : ℝ) < (Nbound : ℝ) := lt_of_mul_lt_mul_right hlt' hη0_pos.le
        exact Nat.le_of_lt (by exact_mod_cast hlt)
      exact Set.countable_coe_iff.mp this
    have hAcnt : (Set.univ : Set A).Countable := (hApos_cnt.union hAneg_cnt).mono hsplit
    have : Countable A := Set.countable_univ_iff.mp hAcnt
    exact hA_unc (Set.countable_coe_iff.mp this)

theorem mo_211428_main :
    ∃ (Ω : Type u) (m : MeasurableSpace Ω) (μ : @MeasureTheory.Measure Ω m),
      let E := MeasureTheory.Lp ℝ ⊤ μ
      (¬ ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
        (_ : CompleteSpace F), Nonempty (E ≃L[ℝ] (F →L[ℝ] ℝ))) ∧
      OMA.S_mo_211428.IsInjectiveBanachSpace E := by
  refine ⟨StoneSpace.{u}, meagerMeasurableSpace.{u}, meagerMeasure.{u}, ?_, ?_⟩
  · rintro ⟨F, _, _, _, ⟨e⟩⟩
    let : MeasurableSpace StoneSpace.{u} := meagerMeasurableSpace.{u}
    let Φ := meagerLpEquiv.{u}
    let T : (F →L[ℝ] ℝ) ≃L[ℝ] C(StoneSpace.{u}, ℝ) :=
      e.symm.trans Φ.symm.toContinuousLinearEquiv
    exact continuousMap_not_equiv_dual F T
  · exact meagerLp_injective.{u}

end MO211428

theorem OMA.solution : type_of% @OMA.S_mo_211428.main :=
  MO211428.mo_211428_main
