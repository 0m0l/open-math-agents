import OMAReductions.R_CernyConjecture_cerny_conjecture_R3_H2_R2
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Dimension.Finrank

-- Step CernyConjecture.cerny_conjecture.R3.H2.R2.H1: hypothesis H1 of reduction CernyConjecture.cerny_conjecture.R3.H2.R2
-- Credit: @para1lel
-- Proves Pin-Frankl's cubic bound (n^3 - n)/6 (35 at n = 6) for any synchronizing height function
-- via Frankl's skew-Bollobas bound for pairs (size a = 2, b = n - k) using bivariate polynomials
-- of total degree at most b on the moment curve.

namespace CernyR3H2R2H1

open Finset MvPolynomial

/-- Bivariate degree pairs `(r, s)` with `r + s ≤ b`. -/
private def degPairs (b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (b + 1)).biUnion fun r =>
    (Finset.range (b + 1 - r)).image fun s => (r, s)

private lemma mem_degPairs {b r s : ℕ} : (r, s) ∈ degPairs b ↔ r + s ≤ b := by
  simp only [degPairs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨r', hr', s', hs', rfl, rfl⟩
    omega
  · intro h
    exact ⟨r, by omega, s, by omega, rfl, rfl⟩

private lemma card_degPairs (b : ℕ) : (degPairs b).card = (b + 2).choose 2 := by
  have hdisj : Set.PairwiseDisjoint (Finset.range (b + 1) : Set ℕ) (fun r =>
      (Finset.range (b + 1 - r)).image fun s => (r, s)) := by
    intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image, Finset.mem_range] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, h⟩
    exact hne (congrArg Prod.fst h).symm
  have hsum : (degPairs b).card = ∑ r ∈ Finset.range (b + 1), (b + 1 - r) := by
    rw [degPairs, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
  rw [hsum]
  clear hdisj hsum
  induction b with
  | zero => decide
  | succ b ih =>
    rw [Finset.sum_range_succ']
    have hshift : (∑ r ∈ Finset.range (b + 1), (b + 1 + 1 - (r + 1))) =
        ∑ r ∈ Finset.range (b + 1), (b + 1 - r) := by
      refine Finset.sum_congr rfl fun r _ => by omega
    rw [hshift, ih, show b + 1 + 1 - 0 = b + 2 by omega]
    have hch : (b + 1 + 2).choose 2 = (b + 2).choose 2 + (b + 2) := by
      rw [show b + 1 + 2 = (b + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
      exact add_comm _ _
    exact hch.symm

/-- Moment-curve linear factor in two variables: `X 0 + t * X 1 + t^2`. -/
private noncomputable def linFactor (c : ℚ) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 + MvPolynomial.C (c ^ 2)

private lemma totalDegree_linFactor (c : ℚ) : (linFactor c).totalDegree ≤ 1 := by
  unfold linFactor
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X (0 : Fin 2)).le
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_X (1 : Fin 2)).le
  · rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le 1

/-- Frankl's skew-Bollobas inequality for pairs (`|A_i| = 2`, `|B_j| ≤ b`): `L ≤ C(b + 2, 2)`. -/
private theorem skew_bollobas_two {Q : Type*} [Fintype Q] [DecidableEq Q] {L b : ℕ}
    (p q : Fin L → Q) (B : Fin L → Finset Q)
    (hcard : ∀ j, (B j).card ≤ b)
    (hdiag : ∀ i, p i ∉ B i ∧ q i ∉ B i)
    (hcross : ∀ i j : Fin L, j < i → p i ∈ B j ∨ q i ∈ B j) :
    L ≤ (b + 2).choose 2 := by
  classical
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let t : Q → ℚ := fun u => ((e u : ℕ) : ℚ)
  have ht_inj : Function.Injective t :=
    Nat.cast_injective.comp (Fin.val_injective.comp e.injective)
  let F : Fin L → MvPolynomial (Fin 2) ℚ := fun j => ∏ u ∈ B j, linFactor (t u)
  let ev : Fin L → MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ :=
    fun i => MvPolynomial.aeval ![t (p i) * t (q i), -(t (p i) + t (q i))]
  have hev_lin (i : Fin L) (u : Q) :
      ev i (linFactor (t u)) = (t u - t (p i)) * (t u - t (q i)) := by
    simp only [ev, linFactor, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hev_diag (i : Fin L) : ev i (F i) ≠ 0 := by
    change ev i (∏ u ∈ B i, linFactor (t u)) ≠ 0
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro u hu
    rw [hev_lin]
    refine mul_ne_zero (sub_ne_zero.mpr fun h => ?_) (sub_ne_zero.mpr fun h => ?_)
    · exact (hdiag i).1 (ht_inj h ▸ hu)
    · exact (hdiag i).2 (ht_inj h ▸ hu)
  have hev_cross {i j : Fin L} (hji : j < i) : ev i (F j) = 0 := by
    change ev i (∏ u ∈ B j, linFactor (t u)) = 0
    rw [map_prod]
    rcases hcross i j hji with hp | hq
    · exact Finset.prod_eq_zero hp (by rw [hev_lin, sub_self, zero_mul])
    · exact Finset.prod_eq_zero hq (by rw [hev_lin, sub_self, mul_zero])
  have hF_deg (j : Fin L) : (F j).totalDegree ≤ b := by
    calc (F j).totalDegree
        ≤ ∑ u ∈ B j, (linFactor (t u)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _u ∈ B j, 1 := Finset.sum_le_sum fun u _ => totalDegree_linFactor (t u)
      _ = (B j).card := by simp
      _ ≤ b := hcard j
  let mkMon : ℕ × ℕ → MvPolynomial (Fin 2) ℚ :=
    fun rs => MvPolynomial.monomial (Finsupp.single 0 rs.1 + Finsupp.single 1 rs.2) (1 : ℚ)
  let G : Finset (MvPolynomial (Fin 2) ℚ) := (degPairs b).image mkMon
  let W : Submodule ℚ (MvPolynomial (Fin 2) ℚ) := Submodule.span ℚ (G : Set (MvPolynomial (Fin 2) ℚ))
  have hmemW (P : MvPolynomial (Fin 2) ℚ) (hP : P.totalDegree ≤ b) : P ∈ W := by
    rw [P.as_sum]
    refine Submodule.sum_mem W fun d hd => ?_
    have hsum_d : d 0 + d 1 ≤ b := by
      have hle : d.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
      have hfin : d.sum (fun _ e => e) = d 0 + d 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    have hd_eq : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
      ext k
      fin_cases k <;> simp
    have hmon_mem : MvPolynomial.monomial d (1 : ℚ) ∈ W := by
      apply Submodule.subset_span
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(d 0, d 1), mem_degPairs.mpr hsum_d, ?_⟩)
      simp only [mkMon, ← hd_eq]
    have hsmul : MvPolynomial.monomial d (P.coeff d) = P.coeff d • MvPolynomial.monomial d (1 : ℚ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul]
    exact W.smul_mem (P.coeff d) hmon_mem
  let FW : Fin L → W := fun j => ⟨F j, hmemW (F j) (hF_deg j)⟩
  have hLI : LinearIndependent ℚ FW := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hall
    push Not at hall
    let S : Finset (Fin L) := Finset.univ.filter fun j => c j ≠ 0
    have hSne : S.Nonempty := by
      obtain ⟨j, hj⟩ := hall
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let i : Fin L := S.max' hSne
    have hi_mem : i ∈ S := Finset.max'_mem S hSne
    have hci : c i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
    have hval : (∑ j : Fin L, c j • F j) = 0 := by
      have hsub := congrArg Subtype.val hc
      simpa [FW] using hsub
    have hev0 : ev i (∑ j : Fin L, c j • F j) = 0 := by rw [hval, map_zero]
    rw [map_sum] at hev0
    have hsingle : (∑ j : Fin L, ev i (c j • F j)) = c i * ev i (F i) := by
      rw [Finset.sum_eq_single i]
      · simp [Algebra.smul_def]
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · rw [map_smul, hev_cross hlt, smul_zero]
        · have hj0 : c j = 0 := by
            by_contra hjne
            have hle : j ≤ i := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩)
            exact not_lt_of_ge hle hgt
          rw [hj0, zero_smul, map_zero]
      · intro hni; exact absurd (Finset.mem_univ i) hni
    rw [hsingle] at hev0
    exact (mul_ne_zero hci (hev_diag i)) hev0
  have : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Finset.finite_toSet G)
  have h1 : Fintype.card (Fin L) ≤ Module.finrank ℚ W := hLI.fintype_card_le_finrank
  have h2 : Module.finrank ℚ W ≤ G.card := by
    have hto : (G : Set (MvPolynomial (Fin 2) ℚ)).toFinset = G := by ext x; simp
    rw [← hto]
    exact finrank_span_le_card (R := ℚ) (s := (G : Set (MvPolynomial (Fin 2) ℚ)))
  have h3 : G.card ≤ (degPairs b).card := Finset.card_image_le
  have h4 : (degPairs b).card = (b + 2).choose 2 := card_degPairs b
  rw [Fintype.card_fin] at h1
  omega

/-- If `f` collides on two distinct elements of `S`, then `(S.image f).card < S.card`. -/
private lemma card_image_lt_of_coll {Q : Type*} [DecidableEq Q] (S : Finset Q) (f : Q → Q)
    {x y : Q} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hfeq : f x = f y) :
    (S.image f).card < S.card := by
  have hsub : S.image f ⊆ (S.erase x).image f := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    by_cases hux : u = x
    · subst hux
      exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, hy⟩, hfeq.symm⟩
    · exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hux, hu⟩, rfl⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_lt
    (Finset.card_erase_lt_of_mem hx)

/-- Pin-Frankl single-step subset compression: any subset `S` of size `k ≥ 2` in a synchronizing
DFA can be strictly compressed in at most `C(n - k + 2, 2)` steps. -/
private theorem short_subset_merge {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) (hsync : M.IsSynchronizing) (S : Finset Q) (hS : 2 ≤ S.card) :
    ∃ w : List α, (S.image (fun q => M.evalFrom q w)).card < S.card ∧
      w.length ≤ (Fintype.card Q - S.card + 2).choose 2 := by
  classical
  let P (m : ℕ) : Prop := ∃ w : List α, w.length = m ∧
    (S.image (fun q => M.evalFrom q w)).card < S.card
  have hex : ∃ m, P m := by
    obtain ⟨r, z, hr⟩ := hsync
    refine ⟨r.length, r, rfl, ?_⟩
    have hle : (S.image (fun q => M.evalFrom q r)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
      exact (hr x).trans (hr y).symm
    omega
  obtain ⟨w, hwl, hwlt⟩ := Nat.find_spec hex
  set L := w.length
  have hmin (u : List α) (hu : (S.image (fun q => M.evalFrom q u)).card < S.card) :
      L ≤ u.length := hwl ▸ Nat.find_min' hex ⟨u, rfl, hu⟩
  have hnotinj : ¬ Set.InjOn (fun q => M.evalFrom q w) (S : Set Q) := by
    intro hinj
    have heq := Finset.card_image_of_injOn hinj
    omega
  unfold Set.InjOn at hnotinj
  push Not at hnotinj
  obtain ⟨x₀, hx₀, y₀, hy₀, hcoll, hxy⟩ := hnotinj
  let Sat : Fin L → Finset Q := fun i => S.image (fun q => M.evalFrom q (w.take i.val))
  have hSat_card (i : Fin L) : (Sat i).card = S.card := by
    apply le_antisymm Finset.card_image_le
    by_contra hlt
    push Not at hlt
    have hle := hmin (w.take i.val) hlt
    rw [List.length_take, min_eq_left (le_of_lt i.isLt)] at hle
    exact not_lt_of_ge hle i.isLt
  let p : Fin L → Q := fun i => M.evalFrom x₀ (w.take i.val)
  let q : Fin L → Q := fun i => M.evalFrom y₀ (w.take i.val)
  let B : Fin L → Finset Q := fun i => Finset.univ \ Sat i
  have hp_mem (i : Fin L) : p i ∈ Sat i := Finset.mem_image_of_mem _ hx₀
  have hq_mem (i : Fin L) : q i ∈ Sat i := Finset.mem_image_of_mem _ hy₀
  have hpq (i : Fin L) : p i ≠ q i := by
    intro heq
    have hlt : (Sat i).card < S.card :=
      card_image_lt_of_coll S (fun z => M.evalFrom z (w.take i.val)) hx₀ hy₀ hxy heq
    have hcard := hSat_card i
    omega
  have hB_card (j : Fin L) : (B j).card ≤ Fintype.card Q - S.card := by
    rw [show B j = Finset.univ \ Sat j from rfl,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hSat_card j]
  have hdiag (i : Fin L) : p i ∉ B i ∧ q i ∉ B i := by
    simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    exact ⟨hp_mem i, hq_mem i⟩
  have hcross (i j : Fin L) (hji : j < i) : p i ∈ B j ∨ q i ∈ B j := by
    by_contra hneither
    simp only [not_or, B, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hneither
    obtain ⟨u, huS, hu⟩ := Finset.mem_image.mp hneither.1
    obtain ⟨v, hvS, hv⟩ := Finset.mem_image.mp hneither.2
    have huv : u ≠ v := by
      intro heq
      subst heq
      exact hpq i (hu.symm.trans hv)
    let w' : List α := w.take j.val ++ w.drop i.val
    have hw'_eq : M.evalFrom u w' = M.evalFrom v w' := by
      dsimp only [w']
      rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, hu, hv]
      dsimp only [p, q]
      rw [← DFA.evalFrom_of_append, ← DFA.evalFrom_of_append, List.take_append_drop]
      exact hcoll
    have hlt := card_image_lt_of_coll S (fun z => M.evalFrom z w') huS hvS huv hw'_eq
    have hle := hmin w' hlt
    have hlen' : w'.length < L := by
      simp only [w', List.length_append, List.length_take, List.length_drop]
      have hi := i.isLt
      have hlt' : j.val < i.val := hji
      omega
    exact not_lt_of_ge hle hlen'
  have hL : L ≤ (Fintype.card Q - S.card + 2).choose 2 :=
    skew_bollobas_two p q B hB_card hdiag hcross
  exact ⟨w, hwlt, hL⟩

/-- Pin-Frankl full subset synchronization bound: every subset `S` is synchronized in at most
`∑ k ∈ Icc 2 S.card, C(n - k + 2, 2)` steps. -/
private theorem pin_frankl_subset {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) (hsync : M.IsSynchronizing) (S : Finset Q) :
    ∃ w : List α, (S.image (fun q => M.evalFrom q w)).card ≤ 1 ∧
      w.length ≤ ∑ k ∈ Finset.Icc 2 S.card, (Fintype.card Q - k + 2).choose 2 := by
  induction hm : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    by_cases h1 : S.card ≤ 1
    · exact ⟨[], by simpa using h1, by simp⟩
    · have h2 : 2 ≤ S.card := by omega
      obtain ⟨u, hult, hulen⟩ := short_subset_merge M hsync S h2
      set S' := S.image (fun q => M.evalFrom q u) with hS'
      have hS'lt : S'.card < S.card := hult
      obtain ⟨v, hvcard, hvlen⟩ := ih S'.card (by omega) S' rfl
      refine ⟨u ++ v, ?_, ?_⟩
      · have him : S.image (fun q => M.evalFrom q (u ++ v)) =
            S'.image (fun q => M.evalFrom q v) := by
          simp only [S', Finset.image_image, Function.comp_def, DFA.evalFrom_of_append]
        rwa [him]
      · have hsplit : Finset.Icc 2 S.card = insert S.card (Finset.Icc 2 (S.card - 1)) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : S.card ∉ Finset.Icc 2 (S.card - 1) := by
          simp only [Finset.mem_Icc]
          omega
        have hsub : Finset.Icc 2 S'.card ⊆ Finset.Icc 2 (S.card - 1) := by
          intro k hk
          simp only [Finset.mem_Icc] at hk ⊢
          omega
        have hsum_le : ∑ k ∈ Finset.Icc 2 S'.card, (Fintype.card Q - k + 2).choose 2 ≤
            ∑ k ∈ Finset.Icc 2 (S.card - 1), (Fintype.card Q - k + 2).choose 2 :=
          Finset.sum_le_sum_of_subset hsub
        rw [← hm, hsplit, Finset.sum_insert hnotmem, List.length_append]
        omega

end CernyR3H2R2H1

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2.H1 := by
  classical
  intro Q _ _ hcard g hzero _ hdown _
  have : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  let A := {f : Q → Q // ∀ T, g T ≤ g (T.image f) + 1}
  let M : DFA A Q := ⟨fun q a => a.val q, Classical.arbitrary Q, ∅⟩
  have hstep (q : Q) (a : A) : M.step q a = a.val q := rfl
  obtain ⟨r, hr⟩ := OMA.R_CernyConjecture_cerny_conjecture_R3.canonical_word g M hstep hdown
    Finset.univ
  have hsync : M.IsSynchronizing :=
    ⟨r, OMA.R_CernyConjecture_cerny_conjecture_R3.sync_of_one M hr⟩
  obtain ⟨w, hwcard, hwlen⟩ := CernyR3H2R2H1.pin_frankl_subset M hsync Finset.univ
  have hbound := OMA.R_CernyConjecture_cerny_conjecture_R3.canonical_bound g M hstep Finset.univ w
  have hz : g (Finset.univ.image (fun q => M.evalFrom q w)) = 0 := (hzero _).2 hwcard
  rw [hz, zero_add] at hbound
  rw [Finset.card_univ, hcard] at hwlen
  have h35 : (∑ k ∈ Finset.Icc 2 6, (6 - k + 2).choose 2) = 35 := by decide
  rw [h35] at hwlen
  exact hbound.trans hwlen
