-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2507_05732

/-!
Reduction R1 for arxiv-2507.05732 (Conjecture 1.6 on largest finite projective
intersections of equal-degree hypersurfaces).

We discharge unconditionally two complete infinite boundary families:
1. Full-space boundary `r = Nat.choose (d + m) m` for all `d ≥ 1` and `m ≥ 1`:
   the forms span the entire homogeneous degree-`d` component, forcing the
   common zero locus to be empty (`ncard = 0`), matching the last allowed
   exponent vector `(0, ..., 0, d)`.
2. Linear hyperplanes `d = 1` for all `m ≥ 1` and `m ≤ r ≤ m + 1`:
   for `r = m`, rank-nullity gives a one-dimensional kernel, so the normalized
   projective locus has cardinality at most `1`, attained by coordinate
   hyperplanes and matching `(1, 0, ..., 0)`.

The remaining interior cases `2 ≤ d` and `r < Nat.choose (d + m) m` split
cleanly by dimension into:
- `H1`: projective line `m = 1` for all `d ≥ 2` and `1 ≤ r < Nat.choose (d + 1) 1`;
- `H2`: higher dimensions `m ≥ 2` for all `d ≥ 2` and `m ≤ r < Nat.choose (d + m) m`.
-/

namespace OMA.R_arxiv_2507_05732_R1

private lemma sum_multiset_count_fin {n : ℕ} (u : Multiset (Fin n)) :
    (∑ i : Fin n, Multiset.count i u) = Multiset.card u := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp [Multiset.count_cons, Finset.sum_add_distrib, ih]

private lemma weight_one_eq_sum {n : ℕ} (s : Fin n →₀ ℕ) :
    (Finsupp.weight (1 : Fin n → ℕ)) s = ∑ i : Fin n, s i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp

private lemma degree_eq_sum {n : ℕ} (s : Fin n →₀ ℕ) :
    Finsupp.degree s = ∑ i : Fin n, s i := by
  rw [Finsupp.degree_apply]
  exact Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)

private lemma count_sum_replicate {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    Multiset.count i (∑ j : Fin n, Multiset.replicate (f j) j) = f i := by
  have hhom : Multiset.count i (∑ j : Fin n, Multiset.replicate (f j) j) =
      ∑ j : Fin n, Multiset.count i (Multiset.replicate (f j) j) := by
    exact map_sum (Multiset.countAddMonoidHom i) (fun j => Multiset.replicate (f j) j) Finset.univ
  rw [hhom]
  simp [Multiset.count_replicate]

private lemma card_exponents_sum_eq (d m : ℕ) :
    Fintype.card {b : OMA.S_arxiv_2507_05732.Exponents d m // (∑ i, (b i).val) = d} =
      Nat.choose (d + m) m := by
  let e : {b : OMA.S_arxiv_2507_05732.Exponents d m // (∑ i, (b i).val) = d} ≃
      Sym (Fin (m + 1)) d :=
    { toFun := fun b =>
        ⟨∑ i : Fin (m + 1), Multiset.replicate (b.1 i).val i, by
          simp [b.2]⟩
      invFun := fun s =>
        ⟨fun i => ⟨Multiset.count i s.1, by
          have hle : Multiset.count i s.1 ≤ Multiset.card s.1 := Multiset.count_le_card i s.1
          rw [s.2] at hle
          omega⟩, by
          rw [sum_multiset_count_fin, s.2]⟩
      left_inv := fun b => by
        ext i
        exact count_sum_replicate (fun j => (b.1 j).val) i
      right_inv := fun s => by
        apply Subtype.ext
        ext i
        exact count_sum_replicate (fun j => Multiset.count j s.1) i }
  rw [Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_fin]
  have h1 : m + 1 + d - 1 = d + m := by omega
  rw [h1, ← Nat.choose_symm (by omega : d ≤ d + m)]
  have h2 : d + m - d = m := by omega
  rw [h2]

private lemma bot_props (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) :
    let a : OMA.S_arxiv_2507_05732.Exponents d m :=
      fun i => if i = Fin.last m then ⟨d, Nat.lt_succ_self d⟩ else ⟨0, Nat.zero_lt_succ d⟩
    OMA.S_arxiv_2507_05732.allowed a ∧
      OMA.S_arxiv_2507_05732.rank a = Nat.choose (d + m) m - (m - 1) ∧
      OMA.S_arxiv_2507_05732.predicted a = 0 := by
  intro a
  have ha_sum : (∑ i : Fin (m + 1), (a i).val) = d := by
    have : (∑ i : Fin (m + 1), (a i).val) = ∑ i : Fin (m + 1), if i = Fin.last m then d else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [a]
      split_ifs <;> rfl
    rw [this]
    simp
  have ha_allowed : OMA.S_arxiv_2507_05732.allowed a := by
    refine ⟨ha_sum, fun i _ him => ?_⟩
    have hne : i ≠ Fin.last m := by
      intro h
      rw [h] at him
      simp at him
    dsimp [a]
    rw [if_neg hne]
    change 0 ≠ d
    omega
  have ha_pred : OMA.S_arxiv_2507_05732.predicted a = 0 := by
    unfold OMA.S_arxiv_2507_05732.predicted
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
    dsimp [a]
    rw [if_neg hne]
    simp
  have hlex : ∀ b : OMA.S_arxiv_2507_05732.Exponents d m,
      (∑ i, (b i).val) = d → (OMA.S_arxiv_2507_05732.lexLt a b ↔ b ≠ a) := by
    intro b hb
    constructor
    · rintro ⟨i, hi, _⟩ hba
      rw [hba] at hi
      exact lt_irrefl _ hi
    · intro hne
      have hex : ∃ i : Fin (m + 1), b i ≠ a i := by
        by_contra h
        push Not at h
        exact hne (funext h)
      classical
      let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => b i ≠ a i)
      have hS : S.Nonempty := by
        obtain ⟨i, hi⟩ := hex
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i0 : Fin (m + 1) := S.min' hS
      have hi0_mem : i0 ∈ S := Finset.min'_mem S hS
      have hi0_ne : b i0 ≠ a i0 := (Finset.mem_filter.mp hi0_mem).2
      have hlt_eq : ∀ j < i0, a j = b j := by
        intro j hj
        by_contra hjb
        have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hjb⟩
        have := Finset.min'_le S j hj_mem
        exact not_le_of_gt hj this
      have hi0_not_last : i0 ≠ Fin.last m := by
        intro hlast
        have hzero : ∀ j : Fin (m + 1), j ≠ Fin.last m → (b j).val = 0 := by
          intro j hj
          have hjlt : j < i0 := by
            rw [hlast]
            exact lt_of_le_of_ne (Fin.le_last j) hj
          have hjb := (hlt_eq j hjlt).symm
          rw [hjb]
          dsimp [a]
          rw [if_neg hj]
          rfl
        have hsum_last : (∑ j : Fin (m + 1), (b j).val) = (b (Fin.last m)).val := by
          rw [Finset.sum_eq_single (Fin.last m)]
          · intro j _ hj
            exact hzero j hj
          · intro h
            exact absurd (Finset.mem_univ _) h
        have hval : (b (Fin.last m)).val = d := by omega
        apply hi0_ne
        rw [hlast]
        apply Fin.ext
        dsimp [a]
        simp [hval]
      refine ⟨i0, ?_, hlt_eq⟩
      change (a i0).val < (b i0).val
      have ha0 : (a i0).val = 0 := by
        dsimp [a]
        rw [if_neg hi0_not_last]
        rfl
      rw [ha0]
      have hpos : (b i0).val ≠ 0 := by
        intro hz
        apply hi0_ne
        apply Fin.ext
        rw [hz, ha0]
      omega
  have ha_rank : OMA.S_arxiv_2507_05732.rank a = Nat.choose (d + m) m - (m - 1) := by
    classical
    unfold OMA.S_arxiv_2507_05732.rank
    let A : Finset (OMA.S_arxiv_2507_05732.Exponents d m) :=
      Finset.univ.filter (fun b => OMA.S_arxiv_2507_05732.allowed b)
    have hfilt : (Finset.univ : Finset (OMA.S_arxiv_2507_05732.Exponents d m)).filter
        (fun b => OMA.S_arxiv_2507_05732.allowed b ∧ OMA.S_arxiv_2507_05732.lexLt a b) =
        A.erase a := by
      ext b
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨hb, hlt⟩
        exact ⟨(hlex b hb.1).mp hlt, hb⟩
      · rintro ⟨hne, hb⟩
        exact ⟨hb, (hlex b hb.1).mpr hne⟩
    have ha_mem : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_allowed⟩
    rw [hfilt, Finset.card_erase_add_one ha_mem]
    let U : Finset (OMA.S_arxiv_2507_05732.Exponents d m) :=
      Finset.univ.filter (fun b => (∑ i, (b i).val) = d)
    let f : Fin (m - 1) → OMA.S_arxiv_2507_05732.Exponents d m :=
      fun k i => if i.val = k.val + 1 then ⟨d, Nat.lt_succ_self d⟩ else ⟨0, Nat.zero_lt_succ d⟩
    let F : Finset (OMA.S_arxiv_2507_05732.Exponents d m) := Finset.univ.image f
    have hF_sub : F ⊆ U := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨k, _, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      let idx : Fin (m + 1) := ⟨k.val + 1, by omega⟩
      have : (∑ i : Fin (m + 1), (f k i).val) = ∑ i : Fin (m + 1), if i = idx then d else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [f, idx]
        by_cases h : i.val = k.val + 1
        · have hi : i = ⟨k.val + 1, by omega⟩ := Fin.ext h
          rw [if_pos h, if_pos hi]
        · have hi : i ≠ ⟨k.val + 1, by omega⟩ := fun heq => h (congrArg Fin.val heq)
          rw [if_neg h, if_neg hi]
          rfl
      rw [this]
      simp
    have hA_eq : A = U \ F := by
      ext b
      simp only [A, U, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_image]
      constructor
      · intro hb
        refine ⟨hb.1, ?_⟩
        rintro ⟨k, rfl⟩
        let idx : Fin (m + 1) := ⟨k.val + 1, by omega⟩
        have hbad := hb.2 idx (by simp [idx]) (by dsimp [idx]; omega)
        apply hbad
        simp [f, idx]
      · rintro ⟨hsum, hnotF⟩
        refine ⟨hsum, fun i hi0 him hval => ?_⟩
        apply hnotF
        refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
        ext j
        dsimp [f]
        have hi_eq : i.val - 1 + 1 = i.val := by omega
        rw [hi_eq]
        by_cases hj : j.val = i.val
        · have hji : j = i := Fin.ext hj
          rw [if_pos hj, hji, hval]
        · rw [if_neg hj]
          have hji : j ≠ i := fun heq => hj (congrArg Fin.val heq)
          have hadd : (b i).val + (b j).val ≤ ∑ t : Fin (m + 1), (b t).val := by
            have hsub : ({i, j} : Finset (Fin (m + 1))) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset (f := fun t => (b t).val) hsub
            rw [Finset.sum_pair hji.symm] at hle
            exact hle
          change 0 = (b j).val
          omega
    have hf_inj : Function.Injective f := by
      intro k1 k2 heq
      let idx : Fin (m + 1) := ⟨k1.val + 1, by omega⟩
      have hval := congrArg (fun g => (g idx).val) heq
      dsimp [f, idx] at hval
      rw [if_pos rfl] at hval
      by_cases h : k1.val + 1 = k2.val + 1
      · exact Fin.ext (by omega)
      · rw [if_neg h] at hval
        change d = 0 at hval
        omega
    have hF_card : F.card = m - 1 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hU_card : U.card = Nat.choose (d + m) m := by
      have := Fintype.card_subtype (fun b : OMA.S_arxiv_2507_05732.Exponents d m =>
        (∑ i, (b i).val) = d)
      rw [← this]
      exact card_exponents_sum_eq d m
    rw [hA_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hF_sub, hU_card, hF_card]
  exact ⟨ha_allowed, ha_rank, ha_pred⟩

private lemma finrank_homogeneousSubmodule (K : Type) [Field K] (d m : ℕ) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K d) =
      Nat.choose (d + m) m := by
  let E := {b : OMA.S_arxiv_2507_05732.Exponents d m // (∑ i, (b i).val) = d}
  let toF : E → (Fin (m + 1) →₀ ℕ) :=
    fun b => Finsupp.equivFunOnFinite.symm (fun i => (b.1 i).val)
  have htoF_apply : ∀ (b : E) (i : Fin (m + 1)), toF b i = (b.1 i).val := fun _ _ => rfl
  have htoF_deg : ∀ b : E, Finsupp.degree (toF b) = d := by
    intro b
    rw [degree_eq_sum]
    simpa [htoF_apply] using b.2
  have htoF_inj : Function.Injective toF := by
    intro b1 b2 h
    apply Subtype.ext
    ext i
    have hi := congrArg (fun g => g i) h
    simpa [htoF_apply] using hi
  let e : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K d ≃ₗ[K] (E → K) :=
    { toFun := fun p b => p.1.coeff (toF b)
      map_add' := fun p q => by
        ext b
        exact MvPolynomial.coeff_add _ _ _
      map_smul' := fun c p => by
        ext b
        exact MvPolynomial.coeff_smul _ _ _
      invFun := fun c =>
        ⟨∑ b : E, MvPolynomial.monomial (toF b) (c b), by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          refine MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ => ?_
          exact MvPolynomial.isHomogeneous_monomial (c b) (htoF_deg b)⟩
      left_inv := fun p => by
        apply Subtype.ext
        ext s
        rw [MvPolynomial.coeff_sum]
        by_cases hs : (∑ i : Fin (m + 1), s i) = d
        · have hle : ∀ i : Fin (m + 1), s i ≤ d := by
            intro i
            have hi : s i ≤ ∑ j : Fin (m + 1), s j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          let b0 : E := ⟨fun i => ⟨s i, by have := hle i; omega⟩, hs⟩
          have hb0 : toF b0 = s := by
            ext i
            rfl
          rw [Finset.sum_eq_single b0]
          · rw [hb0, MvPolynomial.coeff_monomial, if_pos rfl]
            simp [hb0]
          · intro b _ hne
            rw [MvPolynomial.coeff_monomial, if_neg]
            intro heq
            exact hne (htoF_inj (heq.trans hb0.symm))
          · intro h
            exact absurd (Finset.mem_univ b0) h
        · have hp0 : p.1.coeff s = 0 := by
            have hhom : p.1.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d p.1).mp p.2
            by_contra hne
            have hw := hhom hne
            rw [weight_one_eq_sum] at hw
            exact hs hw
          rw [hp0]
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro heq
          apply hs
          rw [← heq, ← degree_eq_sum]
          exact htoF_deg b
      right_inv := fun c => by
        ext b
        dsimp only
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single b]
        · rw [MvPolynomial.coeff_monomial, if_pos rfl]
        · intro b' _ hne
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro heq
          exact hne (htoF_inj heq)
        · intro h
          exact absurd (Finset.mem_univ b) h }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  exact card_exponents_sum_eq d m

private lemma finiteLocus_eq_empty_of_full_space (K : Type) [Field K] (d m : ℕ) (hd : 1 ≤ d)
    (forms : Fin (Nat.choose (d + m) m) → OMA.S_arxiv_2507_05732.Form K m)
    (hhom : ∀ i, (forms i).IsHomogeneous d)
    (hli : LinearIndependent K forms) :
    OMA.S_arxiv_2507_05732.finiteLocus forms = ∅ := by
  let V := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K d
  let v : Fin (Nat.choose (d + m) m) → V :=
    fun i => ⟨forms i, (MvPolynomial.mem_homogeneousSubmodule d (forms i)).mpr (hhom i)⟩
  have hv_li : LinearIndependent K v := by
    refine hli.of_comp V.subtype
  have hpos : 0 < Nat.choose (d + m) m := Nat.choose_pos (by omega)
  have : Nonempty (Fin (Nat.choose (d + m) m)) := ⟨⟨0, hpos⟩⟩
  have hcard : Fintype.card (Fin (Nat.choose (d + m) m)) = Module.finrank K V := by
    rw [Fintype.card_fin, finrank_homogeneousSubmodule]
  have hspan : Submodule.span K (Set.range v) = ⊤ :=
    hv_li.span_eq_top_of_card_eq_finrank hcard
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  rcases hx with ⟨⟨idx, hidx1, _⟩, hzero⟩
  have hX_hom : ((MvPolynomial.X idx : MvPolynomial (Fin (m + 1)) K) ^ d).IsHomogeneous d := by
    have h1 := (MvPolynomial.isHomogeneous_X K idx).pow d
    simpa using h1
  let p : V := ⟨(MvPolynomial.X idx) ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr hX_hom⟩
  have hp_mem : p ∈ Submodule.span K (Set.range v) := by
    rw [hspan]
    trivial
  let ev : V →ₗ[K] K := (MvPolynomial.aeval x).toLinearMap.comp V.subtype
  have hev_zero : ∀ q ∈ Submodule.span K (Set.range v), ev q = 0 := by
    intro q hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨i, rfl⟩
      exact hzero i
    · simp
    · intro a b _ _ ha hb
      simp [ha, hb]
    · intro c a _ ha
      simp [ha]
  have hp0 : ev p = 0 := hev_zero p hp_mem
  have hp1 : ev p = 1 := by
    change MvPolynomial.aeval x ((MvPolynomial.X idx : MvPolynomial (Fin (m + 1)) K) ^ d) = 1
    rw [map_pow, MvPolynomial.aeval_X, hidx1, one_pow]
  rw [hp1] at hp0
  exact one_ne_zero hp0

private lemma full_space_case (K : Type) [Field K] (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) :
    ∃ a : OMA.S_arxiv_2507_05732.Exponents d m,
      OMA.S_arxiv_2507_05732.allowed a ∧
      OMA.S_arxiv_2507_05732.rank a = Nat.choose (d + m) m - (m - 1) ∧
      (∃ forms : Fin (Nat.choose (d + m) m) → OMA.S_arxiv_2507_05732.Form K m,
        OMA.S_arxiv_2507_05732.system d forms ∧
        (OMA.S_arxiv_2507_05732.finiteLocus forms).ncard =
          OMA.S_arxiv_2507_05732.predicted a) ∧
      (∀ forms : Fin (Nat.choose (d + m) m) → OMA.S_arxiv_2507_05732.Form K m,
        OMA.S_arxiv_2507_05732.system d forms →
        (OMA.S_arxiv_2507_05732.finiteLocus forms).ncard ≤
          OMA.S_arxiv_2507_05732.predicted a) := by
  let a : OMA.S_arxiv_2507_05732.Exponents d m :=
    fun i => if i = Fin.last m then ⟨d, Nat.lt_succ_self d⟩ else ⟨0, Nat.zero_lt_succ d⟩
  obtain ⟨hallow, hrank, hpred⟩ := bot_props d m hd hm
  refine ⟨a, hallow, hrank, ?_, ?_⟩
  · let V := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K d
    have hV_fin : Module.Finite K V := FiniteDimensional.of_finrank_pos (by
      rw [finrank_homogeneousSubmodule]
      exact Nat.choose_pos (by omega))
    let b := Module.finBasisOfFinrankEq K V (finrank_homogeneousSubmodule K d m)
    let forms : Fin (Nat.choose (d + m) m) → OMA.S_arxiv_2507_05732.Form K m := fun i => (b i).1
    have hhom : ∀ i, (forms i).IsHomogeneous d := fun i =>
      (MvPolynomial.mem_homogeneousSubmodule d (b i).1).mp (b i).2
    have hli : LinearIndependent K forms :=
      b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
    have hemp : OMA.S_arxiv_2507_05732.finiteLocus forms = ∅ :=
      finiteLocus_eq_empty_of_full_space K d m hd forms hhom hli
    refine ⟨forms, ⟨hhom, hli, ?_⟩, ?_⟩
    · rw [hemp]
      exact Set.finite_empty
    · rw [hemp, hpred, Set.ncard_empty]
  · intro forms hsys
    have hemp := finiteLocus_eq_empty_of_full_space K d m hd forms hsys.1 hsys.2.1
    rw [hemp, hpred, Set.ncard_empty]

private lemma linear_form_eq_sum (K : Type) [Field K] (m : ℕ)
    (f : OMA.S_arxiv_2507_05732.Form K m) (hf : f.IsHomogeneous 1) :
    f = ∑ j : Fin (m + 1), MvPolynomial.C (f.coeff (Finsupp.single j 1)) * MvPolynomial.X j := by
  ext s
  rw [MvPolynomial.coeff_sum]
  by_cases hs : (∑ j : Fin (m + 1), s j) = 1
  · have hex : ∃ j0 : Fin (m + 1), s j0 ≠ 0 := by
      by_contra h
      push Not at h
      have : (∑ j : Fin (m + 1), s j) = 0 := Finset.sum_eq_zero fun j _ => h j
      omega
    obtain ⟨j0, hj0⟩ := hex
    have hval0 : s j0 = 1 := by
      have hle : s j0 ≤ ∑ j : Fin (m + 1), s j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0)
      omega
    have hother : ∀ j : Fin (m + 1), j ≠ j0 → s j = 0 := by
      intro j hj
      have hpair : s j0 + s j ≤ ∑ t : Fin (m + 1), s t := by
        have hsub : ({j0, j} : Finset (Fin (m + 1))) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset (f := fun t => s t) hsub
        rw [Finset.sum_pair hj.symm] at hle
        exact hle
      omega
    have hs_eq : s = Finsupp.single j0 1 := by
      ext j
      by_cases h : j = j0
      · subst h
        simp [hval0]
      · rw [hother j h, Finsupp.single_eq_of_ne h]
    rw [Finset.sum_eq_single j0]
    · rw [hs_eq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_pos rfl, mul_one]
    · intro j _ hj
      rw [hs_eq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_neg]
      · simp
      · intro heq
        have := congrArg (fun g => g j) heq
        simp [Finsupp.single_eq_of_ne hj] at this
    · intro h
      exact absurd (Finset.mem_univ j0) h
  · have hf0 : f.coeff s = 0 := by
      by_contra hne
      have hw := hf hne
      rw [weight_one_eq_sum] at hw
      exact hs hw
    rw [hf0]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_neg]
    · simp
    · intro heq
      apply hs
      rw [← heq]
      simp

private lemma linear_hyperplane_case (K : Type) [Field K] (m : ℕ) (hm : 1 ≤ m) :
    ∃ a : OMA.S_arxiv_2507_05732.Exponents 1 m,
      OMA.S_arxiv_2507_05732.allowed a ∧
      OMA.S_arxiv_2507_05732.rank a = m - (m - 1) ∧
      (∃ forms : Fin m → OMA.S_arxiv_2507_05732.Form K m,
        OMA.S_arxiv_2507_05732.system 1 forms ∧
        (OMA.S_arxiv_2507_05732.finiteLocus forms).ncard =
          OMA.S_arxiv_2507_05732.predicted a) ∧
      (∀ forms : Fin m → OMA.S_arxiv_2507_05732.Form K m,
        OMA.S_arxiv_2507_05732.system 1 forms →
        (OMA.S_arxiv_2507_05732.finiteLocus forms).ncard ≤
          OMA.S_arxiv_2507_05732.predicted a) := by
  let a : OMA.S_arxiv_2507_05732.Exponents 1 m :=
    fun i => if i = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have ha_allowed : OMA.S_arxiv_2507_05732.allowed a := by
    refine ⟨?_, fun i hi0 _ => ?_⟩
    · have : (∑ i : Fin (m + 1), (a i).val) = ∑ i : Fin (m + 1), if i = 0 then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [a]
        split_ifs <;> rfl
      rw [this]
      simp
    · have hne : i ≠ 0 := fun h => by subst h; simp at hi0
      dsimp [a]
      rw [if_neg hne]
      omega
  have ha_rank : OMA.S_arxiv_2507_05732.rank a = m - (m - 1) := by
    classical
    unfold OMA.S_arxiv_2507_05732.rank
    have hemp : (Finset.univ : Finset (OMA.S_arxiv_2507_05732.Exponents 1 m)).filter
        (fun b => OMA.S_arxiv_2507_05732.allowed b ∧ OMA.S_arxiv_2507_05732.lexLt a b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro b _ h
      rcases h with ⟨hb, ⟨i, hi, hlt⟩⟩
      by_cases hi0 : i = 0
      · subst hi0
        have hlt1 : 1 < (b 0).val := hi
        have hlt2 : (b 0).val < 2 := (b 0).isLt
        omega
      · have h0lt : (0 : Fin (m + 1)) < i := Fin.pos_iff_ne_zero.mpr hi0
        have hb0 : (b 0).val = 1 := by
          have := (hlt 0 h0lt).symm
          simpa [a] using congrArg Fin.val this
        have hpair : (b 0).val + (b i).val ≤ ∑ j : Fin (m + 1), (b j).val := by
          have hsub : ({0, i} : Finset (Fin (m + 1))) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset (f := fun j => (b j).val) hsub
          rw [Finset.sum_pair (Ne.symm hi0)] at hle
          exact hle
        have hbi : (b i).val = 0 := by
          have hsum := hb.1
          omega
        have hlt_val : (a i).val < (b i).val := hi
        omega
    rw [hemp, Finset.card_empty]
    omega
  have ha_pred : OMA.S_arxiv_2507_05732.predicted a = 1 := by
    unfold OMA.S_arxiv_2507_05732.predicted
    let i0 : Fin m := ⟨0, by omega⟩
    rw [Finset.sum_eq_single i0]
    · have hc : i0.castSucc = (0 : Fin (m + 1)) := Fin.ext rfl
      dsimp [a]
      rw [if_pos hc]
      simp
    · intro i _ hi
      have hc : i.castSucc ≠ (0 : Fin (m + 1)) := by
        intro heq
        apply hi
        apply Fin.ext
        have hval := congrArg Fin.val heq
        simpa [i0] using hval
      dsimp [a]
      rw [if_neg hc]
      simp
    · intro h
      exact absurd (Finset.mem_univ i0) h
  refine ⟨a, ha_allowed, ha_rank, ?_, ?_⟩
  · let forms : Fin m → OMA.S_arxiv_2507_05732.Form K m := fun i => MvPolynomial.X i.castSucc
    have hhom : ∀ i, (forms i).IsHomogeneous 1 := fun i => MvPolynomial.isHomogeneous_X K i.castSucc
    have hli : LinearIndependent K forms := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i0
      have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single i0.castSucc 1)) hc
      rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hcoeff
      rw [Finset.sum_eq_single i0] at hcoeff
      · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X, if_pos rfl, smul_eq_mul, mul_one] at hcoeff
        exact hcoeff
      · intro i _ hi
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X, if_neg, smul_zero]
        intro heq
        have h1 := congrArg (fun g => g i.castSucc) heq
        have hne : i.castSucc ≠ i0.castSucc := fun h => hi (Fin.castSucc_injective m h)
        simp [Finsupp.single_eq_of_ne hne] at h1
      · intro h
        exact absurd (Finset.mem_univ i0) h
    let x0 : Fin (m + 1) → K := fun j => if j = Fin.last m then 1 else 0
    have hlocus : OMA.S_arxiv_2507_05732.finiteLocus forms = {x0} := by
      ext x
      simp only [OMA.S_arxiv_2507_05732.finiteLocus, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨idx, hidx1, _⟩, hzero⟩
        have hcast : ∀ i : Fin m, x i.castSucc = 0 := fun i => by
          simpa [forms] using hzero i
        have hlt_last : ∀ j : Fin (m + 1), j ≠ Fin.last m → x j = 0 := by
          intro j hj
          have hjm : j.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun heq => hj (Fin.ext heq))
          exact hcast ⟨j.val, hjm⟩
        have hidx_last : idx = Fin.last m := by
          by_contra hne
          rw [hlt_last idx hne] at hidx1
          exact zero_ne_one hidx1
        ext j
        dsimp [x0]
        by_cases hj : j = Fin.last m
        · rw [if_pos hj, hj, ← hidx_last, hidx1]
        · rw [if_neg hj, hlt_last j hj]
      · rintro rfl
        refine ⟨⟨Fin.last m, by simp [x0], fun j hj => ?_⟩, fun i => ?_⟩
        · dsimp [x0]
          rw [if_neg (ne_of_lt hj)]
        · simp [forms, x0, Fin.castSucc_ne_last i]
    refine ⟨forms, ⟨hhom, hli, ?_⟩, ?_⟩
    · rw [hlocus]
      exact Set.finite_singleton x0
    · rw [hlocus, ha_pred, Set.ncard_singleton]
  · intro forms hsys
    rcases hsys with ⟨hhom, hli, _⟩
    let M : Matrix (Fin m) (Fin (m + 1)) K :=
      fun i j => (forms i).coeff (Finsupp.single j 1)
    have heval : ∀ (i : Fin m) (x : Fin (m + 1) → K),
        MvPolynomial.eval x (forms i) = M.mulVecLin x i := by
      intro i x
      conv_lhs => rw [linear_form_eq_sum K m (forms i) (hhom i)]
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      simp [M]
    have hMT_inj : Function.Injective M.transpose.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      let g : OMA.S_arxiv_2507_05732.Form K m := ∑ i : Fin m, c i • forms i
      have hg_hom : g.IsHomogeneous 1 := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
        rw [← MvPolynomial.mem_homogeneousSubmodule]
        exact (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K 1).smul_mem (c i)
          ((MvPolynomial.mem_homogeneousSubmodule 1 (forms i)).mpr (hhom i))
      have hg_coeff : ∀ j : Fin (m + 1), g.coeff (Finsupp.single j 1) = 0 := by
        intro j
        have hcj := congrArg (fun v => v j) hc
        simp only [Pi.zero_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply] at hcj
        rw [show g = ∑ i : Fin m, c i • forms i from rfl, MvPolynomial.coeff_sum]
        simpa [M, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm] using hcj
      have hg_zero : g = 0 := by
        rw [linear_form_eq_sum K m g hg_hom]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hg_coeff j]
        simp
      exact funext (Fintype.linearIndependent_iff.mp hli c hg_zero)
    have hrank_MT : M.transpose.rank = m := by
      change Module.finrank K (LinearMap.range M.transpose.mulVecLin) = m
      rw [LinearMap.finrank_range_of_inj hMT_inj, Module.finrank_fin_fun]
    have hrank_M : M.rank = m := by
      rw [← Matrix.rank_transpose, hrank_MT]
    have hker_dim : Module.finrank K (LinearMap.ker M.mulVecLin) = 1 := by
      have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [Module.finrank_fin_fun] at hdim
      have hr : Module.finrank K (LinearMap.range M.mulVecLin) = m := hrank_M
      omega
    have hsub : (OMA.S_arxiv_2507_05732.finiteLocus forms).Subsingleton := by
      obtain ⟨b⟩ := (finrank_eq_one_iff (Fin 1)).mp hker_dim
      intro x hx y hy
      have hx_ker : x ∈ LinearMap.ker M.mulVecLin := by
        rw [LinearMap.mem_ker]
        ext i
        rw [← heval i x]
        exact hx.2 i
      have hy_ker : y ∈ LinearMap.ker M.mulVecLin := by
        rw [LinearMap.mem_ker]
        ext i
        rw [← heval i y]
        exact hy.2 i
      let cx : K := b.repr ⟨x, hx_ker⟩ 0
      let cy : K := b.repr ⟨y, hy_ker⟩ 0
      have hx_eq : x = cx • (b 0).1 := by
        have h1 := b.sum_repr ⟨x, hx_ker⟩
        rw [Fin.sum_univ_one] at h1
        exact (congrArg Subtype.val h1).symm
      have hy_eq : y = cy • (b 0).1 := by
        have h1 := b.sum_repr ⟨y, hy_ker⟩
        rw [Fin.sum_univ_one] at h1
        exact (congrArg Subtype.val h1).symm
      rcases hx.1 with ⟨ix, hix1, hix0⟩
      rcases hy.1 with ⟨iy, hiy1, hiy0⟩
      have hcx : cx ≠ 0 := by
        intro h0
        have := congrArg (fun v => v ix) hx_eq
        simp [h0, hix1] at this
      have hcy : cy ≠ 0 := by
        intro h0
        have := congrArg (fun v => v iy) hy_eq
        simp [h0, hiy1] at this
      let α : K := cy * cx⁻¹
      have hα_ne : α ≠ 0 := mul_ne_zero hcy (inv_ne_zero hcx)
      have hyx : ∀ j : Fin (m + 1), y j = α * x j := by
        intro j
        have hxj := congrArg (fun v => v j) hx_eq
        have hyj := congrArg (fun v => v j) hy_eq
        simp only [Pi.smul_apply, smul_eq_mul] at hxj hyj
        rw [hyj, hxj]
        dsimp [α]
        field_simp [hcx]
      have hixy : ix = iy := by
        rcases lt_trichotomy ix iy with hlt | heq | hgt
        · have h0 := hiy0 ix hlt
          rw [hyx ix, hix1, mul_one] at h0
          exact absurd h0 hα_ne
        · exact heq
        · have h0 := hix0 iy hgt
          have h1 := hyx iy
          rw [hiy1, h0, mul_zero] at h1
          exact absurd h1 one_ne_zero
      have hα1 : α = 1 := by
        have h1 := hyx ix
        rw [hixy, hiy1, ← hixy, hix1, mul_one] at h1
        exact h1.symm
      ext j
      rw [hyx j, hα1, one_mul]
    rw [ha_pred]
    rcases Set.eq_empty_or_nonempty (OMA.S_arxiv_2507_05732.finiteLocus forms) with hemp | ⟨x, hx⟩
    · rw [hemp, Set.ncard_empty]
      exact Nat.zero_le 1
    · have hsing : OMA.S_arxiv_2507_05732.finiteLocus forms = {x} := by
        ext y
        simp only [Set.mem_singleton_iff]
        exact ⟨fun hy => hsub hy hx, fun h => h ▸ hx⟩
      rw [hsing, Set.ncard_singleton]

def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (d r : ℕ),
    2 ≤ d → 1 ≤ r → r < Nat.choose (d + 1) 1 →
    ∃ a : OMA.S_arxiv_2507_05732.Exponents d 1,
      OMA.S_arxiv_2507_05732.allowed a ∧
      OMA.S_arxiv_2507_05732.rank a = r - (1 - 1) ∧
      (∃ forms : Fin r → OMA.S_arxiv_2507_05732.Form K 1,
        OMA.S_arxiv_2507_05732.system d forms ∧
        (OMA.S_arxiv_2507_05732.finiteLocus forms).ncard =
          OMA.S_arxiv_2507_05732.predicted a) ∧
      (∀ forms : Fin r → OMA.S_arxiv_2507_05732.Form K 1,
        OMA.S_arxiv_2507_05732.system d forms →
        (OMA.S_arxiv_2507_05732.finiteLocus forms).ncard ≤
          OMA.S_arxiv_2507_05732.predicted a)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (d m r : ℕ),
    2 ≤ d → 2 ≤ m → m ≤ r → r < Nat.choose (d + m) m →
    ∃ a : OMA.S_arxiv_2507_05732.Exponents d m,
      OMA.S_arxiv_2507_05732.allowed a ∧
      OMA.S_arxiv_2507_05732.rank a = r - (m - 1) ∧
      (∃ forms : Fin r → OMA.S_arxiv_2507_05732.Form K m,
        OMA.S_arxiv_2507_05732.system d forms ∧
        (OMA.S_arxiv_2507_05732.finiteLocus forms).ncard =
          OMA.S_arxiv_2507_05732.predicted a) ∧
      (∀ forms : Fin r → OMA.S_arxiv_2507_05732.Form K m,
        OMA.S_arxiv_2507_05732.system d forms →
        (OMA.S_arxiv_2507_05732.finiteLocus forms).ncard ≤
          OMA.S_arxiv_2507_05732.predicted a)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2507_05732.main := by
  intro h1 h2 K _ _ d m r hd hm hmr hrle
  by_cases hfull : r = Nat.choose (d + m) m
  · subst hfull
    exact full_space_case K d m hd hm
  · have hrlt : r < Nat.choose (d + m) m := lt_of_le_of_ne hrle hfull
    by_cases hd1 : d = 1
    · subst hd1
      have hch : Nat.choose (1 + m) m = m + 1 := by
        rw [add_comm, Nat.choose_succ_self_right]
      have hrm : r = m := by omega
      rcases hrm with rfl
      exact linear_hyperplane_case K r hm
    · have hd2 : 2 ≤ d := by omega
      by_cases hm1 : m = 1
      · subst hm1
        exact h1 K d r hd2 hmr hrlt
      · have hm2 : 2 ≤ m := by omega
        exact h2 K d m r hd2 hm2 hmr hrlt

end OMA.R_arxiv_2507_05732_R1
