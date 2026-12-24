import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R4.H2.R2.H1.R1.H2.R3.H1
-- Credit: @fourthleaf987

/-!
Linear-component elimination and nonlinear irreducible factor pigeonholing
for `Erdos101.erdos_101.R4.H2.R2.H1.R1.H2.R3.H1`.

Given a nonzero polynomial `F : MvPolynomial (Fin 2) ℝ` of total degree at most `d`,
we factor `F` in the UFD `MvPolynomial (Fin 2) ℝ` into at most `d` irreducible factors
(using exact additivity of `totalDegree` on nonzero products).
- Every linear irreducible factor (`totalDegree = 1`) cuts out an affine line in `ℝ²`,
  which contains at most `4` points of `V` by `NonCollinearFor 5 (V : Set ℝ²)`.
  By `pencil_bound`, each point of `V` lies on at most `|V|` lines of `B`, so all
  linear factors together meet at most `4 * d * |V|` lines of `B`.
- For `|V| ≥ ⌈8 d / δ⌉₊ + 1`, at least `(δ / 2) * |V|²` lines of `B` meet some
  nonlinear irreducible factor (`2 ≤ totalDegree ≤ d`). Since there are at most
  `max d 1` such factors, pigeonhole yields a single nonlinear irreducible factor
  `P ∣ F` meeting at least `(δ / (2 * max d 1)) * |V|²` lines of `B`.
-/

namespace OMA.Erdos101R4H2R2H1R1H2R3H1

open EuclideanGeometry MvPolynomial
open scoped Classical Finset BigOperators

private lemma totalDegree_eq_zero_of_isUnit {σ R : Type*} [CommRing R] [IsDomain R]
    {u : MvPolynomial σ R} (hu : IsUnit u) : u.totalDegree = 0 := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  have hu0 : u ≠ 0 := hu.ne_zero
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hv
    exact zero_ne_one hv
  have h := MvPolynomial.totalDegree_mul_of_isDomain hu0 hv0
  rw [hv, MvPolynomial.totalDegree_one] at h
  omega

private lemma totalDegree_pos_of_irreducible {P : MvPolynomial (Fin 2) ℝ}
    (hP : Irreducible P) : 1 ≤ P.totalDegree := by
  by_contra hle
  have h0 : P.totalDegree = 0 := by omega
  have hPC : P = MvPolynomial.C (P.coeff 0) := by
    ext s
    rw [MvPolynomial.coeff_C]
    split_ifs with hs
    · subst hs; rfl
    · by_contra hc
      have hle' : s.sum (fun _ e => e) ≤ P.totalDegree :=
        MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
      have hpos : 0 < s.sum (fun _ e => e) := by
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr (Ne.symm hs)
        have hsi : 0 < s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hle_sum : s i ≤ s.sum (fun _ e => e) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        omega
      omega
  have hc0 : P.coeff 0 ≠ 0 := by
    intro hc
    apply hP.ne_zero
    rw [hPC, hc, map_zero]
  have hu : IsUnit P := by
    rw [hPC]
    exact (IsUnit.mk0 (P.coeff 0) hc0).map MvPolynomial.C
  exact hP.not_isUnit hu

private lemma multiset_prod_totalDegree {fs : Multiset (MvPolynomial (Fin 2) ℝ)}
    (hfs : ∀ P ∈ fs, P ≠ 0) :
    fs.prod ≠ 0 ∧ fs.prod.totalDegree = (fs.map MvPolynomial.totalDegree).sum := by
  induction fs using Multiset.induction_on with
  | empty =>
    simp [MvPolynomial.totalDegree_one]
  | cons a s ih =>
    have ha : a ≠ 0 := hfs a (Multiset.mem_cons_self a s)
    have hs : ∀ P ∈ s, P ≠ 0 := fun P hP => hfs P (Multiset.mem_cons_of_mem hP)
    obtain ⟨hs0, hsdeg⟩ := ih hs
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    exact ⟨mul_ne_zero ha hs0, by rw [MvPolynomial.totalDegree_mul_of_isDomain ha hs0, hsdeg]⟩

private lemma multiset_card_le_sum_totalDegree {fs : Multiset (MvPolynomial (Fin 2) ℝ)}
    (hirr : ∀ P ∈ fs, Irreducible P) :
    fs.card ≤ (fs.map MvPolynomial.totalDegree).sum := by
  induction fs using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    have ha1 : 1 ≤ a.totalDegree :=
      totalDegree_pos_of_irreducible (hirr a (Multiset.mem_cons_self a s))
    have ihs := ih (fun P hP => hirr P (Multiset.mem_cons_of_mem hP))
    omega

private lemma multiset_card_le_totalDegree {fs : Multiset (MvPolynomial (Fin 2) ℝ)}
    {F : MvPolynomial (Fin 2) ℝ}
    (hirr : ∀ P ∈ fs, Irreducible P) (hass : Associated fs.prod F) :
    fs.card ≤ F.totalDegree := by
  obtain ⟨u, hu⟩ := hass
  have hne : ∀ P ∈ fs, P ≠ 0 := fun P hP => (hirr P hP).ne_zero
  obtain ⟨hprod0, hproddeg⟩ := multiset_prod_totalDegree hne
  have hu0 : (u : MvPolynomial (Fin 2) ℝ) ≠ 0 := u.isUnit.ne_zero
  have hFdeg : F.totalDegree = fs.prod.totalDegree := by
    rw [← hu, MvPolynomial.totalDegree_mul_of_isDomain hprod0 hu0,
      totalDegree_eq_zero_of_isUnit u.isUnit, add_zero]
  have hcard : fs.card ≤ (fs.map MvPolynomial.totalDegree).sum :=
    multiset_card_le_sum_totalDegree hirr
  omega

private lemma eval_zero_exists_factor {fs : Multiset (MvPolynomial (Fin 2) ℝ)}
    {F : MvPolynomial (Fin 2) ℝ} (hass : Associated fs.prod F) {p : ℝ²}
    (hF : eval (fun i => p i) F = 0) :
    ∃ P ∈ fs, eval (fun i => p i) P = 0 := by
  obtain ⟨u, hu⟩ := hass
  have hprod_eval : eval (fun i => p i) fs.prod = 0 := by
    have hmul : eval (fun i => p i) fs.prod * eval (fun i => p i) (u : MvPolynomial (Fin 2) ℝ) = 0 := by
      rw [← map_mul, hu, hF]
    have hu_eval : eval (fun i => p i) (u : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
      intro h0
      have h1 : eval (fun i => p i) ((u : MvPolynomial (Fin 2) ℝ) * (↑u⁻¹ : MvPolynomial (Fin 2) ℝ)) = 1 := by
        simp
      rw [map_mul, h0, zero_mul] at h1
      exact zero_ne_one h1
    exact (mul_eq_zero.mp hmul).resolve_right hu_eval
  have hprod_list : (fs.map (eval (fun i => p i))).prod = 0 := by
    rw [← map_multiset_prod]
    exact hprod_eval
  have h0mem : (0 : ℝ) ∈ fs.map (eval (fun i => p i)) :=
    Multiset.prod_eq_zero_iff.mp hprod_list
  exact Multiset.mem_map.mp h0mem

private lemma finsupp_sum_fin2 (s : Fin 2 →₀ ℕ) :
    s.sum (fun _ e => e) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma support_linear_cases {P : MvPolynomial (Fin 2) ℝ}
    (hdeg : P.totalDegree = 1) {s : Fin 2 →₀ ℕ} (hs : s ∈ P.support) :
    s = 0 ∨ s = Finsupp.single 0 1 ∨ s = Finsupp.single 1 1 := by
  have hle : s 0 + s 1 ≤ 1 := by
    rw [← finsupp_sum_fin2]
    exact (MvPolynomial.le_totalDegree hs).trans hdeg.le
  have hcases : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1) := by omega
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    ext i
    fin_cases i <;> simp [h0, h1]
  · right; left
    ext i
    fin_cases i <;> simp [h0, h1]
  · right; right
    ext i
    fin_cases i <;> simp [h0, h1]

private lemma linear_eval_formula {P : MvPolynomial (Fin 2) ℝ}
    (hdeg : P.totalDegree = 1) (p : ℝ²) :
    eval (fun i => p i) P =
      P.coeff 0 + P.coeff (Finsupp.single 0 1) * p 0 + P.coeff (Finsupp.single 1 1) * p 1 := by
  let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have h0e0 : (0 : Fin 2 →₀ ℕ) ≠ e0 := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simp [e0] at this
  have h0e1 : (0 : Fin 2 →₀ ℕ) ≠ e1 := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp [e1] at this
  have he0e1 : e0 ≠ e1 := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simp [e0, e1] at this
  have hsub : P.support ⊆ ({0, e0, e1} : Finset (Fin 2 →₀ ℕ)) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact support_linear_cases hdeg hs
  rw [MvPolynomial.eval_eq']
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by simp [h0e0, h0e1]),
        Finset.sum_insert (by simp [he0e1]),
        Finset.sum_singleton]
    simp only [e0, e1, Fin.prod_univ_two, Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one,
      Finsupp.single_eq_same, pow_one, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), one_mul]
    ring
  · intro s _ hs
    rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]

private lemma linear_coeff_ne_zero {P : MvPolynomial (Fin 2) ℝ}
    (hdeg : P.totalDegree = 1) :
    P.coeff (Finsupp.single 0 1) ≠ 0 ∨ P.coeff (Finsupp.single 1 1) ≠ 0 := by
  by_contra hboth
  push Not at hboth
  obtain ⟨ha, hb⟩ := hboth
  have hle0 : P.totalDegree ≤ 0 := by
    change P.support.sup (fun s => s.sum fun _ e => e) ≤ 0
    apply Finset.sup_le
    intro s hs
    rcases support_linear_cases hdeg hs with rfl | rfl | rfl
    · simp
    · exact False.elim ((MvPolynomial.mem_support_iff.mp hs) ha)
    · exact False.elim ((MvPolynomial.mem_support_iff.mp hs) hb)
  omega

private lemma collinear_linear_zeros {V : Finset ℝ²} {P : MvPolynomial (Fin 2) ℝ}
    (hdeg : P.totalDegree = 1) :
    Collinear ℝ ((V.filter (fun p => eval (fun i => p i) P = 0) : Finset ℝ²) : Set ℝ²) := by
  let S := V.filter (fun p => eval (fun i => p i) P = 0)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases hne : S.Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    let c := P.coeff 0
    let a := P.coeff (Finsupp.single 0 1)
    let b := P.coeff (Finsupp.single 1 1)
    have hp0_eq : c + a * p0 0 + b * p0 1 = 0 := by
      have h := (Finset.mem_filter.mp hp0).2
      rwa [linear_eval_formula hdeg] at h
    let v : ℝ² :=
      b • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (-a) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hv0 : v 0 = b := by
      simp [v]
    have hv1 : v 1 = -a := by
      simp [v]
    refine ⟨p0, v, ?_⟩
    intro p hp
    have hp_eq : c + a * p 0 + b * p 1 = 0 := by
      have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      rwa [linear_eval_formula hdeg] at h
    have hdiff : a * (p 0 - p0 0) + b * (p 1 - p0 1) = 0 := by linarith
    rcases linear_coeff_ne_zero hdeg with ha | hb
    · have ha' : a ≠ 0 := ha
      refine ⟨-(p 1 - p0 1) / a, ?_⟩
      ext i
      fin_cases i
      · change p 0 = (-(p 1 - p0 1) / a) * v 0 + p0 0
        rw [hv0]
        field_simp [ha']
        linarith
      · change p 1 = (-(p 1 - p0 1) / a) * v 1 + p0 1
        rw [hv1]
        field_simp [ha']
        ring
    · have hb' : b ≠ 0 := hb
      refine ⟨(p 0 - p0 0) / b, ?_⟩
      ext i
      fin_cases i
      · change p 0 = ((p 0 - p0 0) / b) * v 0 + p0 0
        rw [hv0]
        field_simp [hb']
        ring
      · change p 1 = ((p 0 - p0 0) / b) * v 1 + p0 1
        rw [hv1]
        field_simp [hb']
        linarith
  · refine ⟨0, 0, ?_⟩
    intro p hp
    exact False.elim (hne ⟨p, Finset.mem_coe.mp hp⟩)

private lemma linear_zeros_card_le_four {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²))
    {P : MvPolynomial (Fin 2) ℝ} (hdeg : P.totalDegree = 1) :
    (V.filter (fun p => eval (fun i => p i) P = 0)).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hgt
  have hTcol : Collinear ℝ (T : Set ℝ²) :=
    (collinear_linear_zeros hdeg).subset (Finset.coe_subset.mpr hTsub)
  have hTV : (T : Set ℝ²) ⊆ (V : Set ℝ²) := fun p hp =>
    (Finset.mem_filter.mp (hTsub hp)).1
  exact hnc (T : Set ℝ²) hTV T.finite_toSet (by rw [Set.ncard_coe_finset, hTcard]) hTcol

private lemma linear_lines_card_le {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²))
    {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    {P : MvPolynomial (Fin 2) ℝ} (hdeg : P.totalDegree = 1) :
    (B.filter (fun L => ∃ p ∈ V, p ∈ L ∧ eval (fun i => p i) P = 0)).card ≤ 4 * V.card := by
  let VP := V.filter (fun p => eval (fun i => p i) P = 0)
  have hsub : B.filter (fun L => ∃ p ∈ V, p ∈ L ∧ eval (fun i => p i) P = 0) ⊆
      VP.biUnion (fun p => B.filter (fun L => p ∈ L)) := by
    intro L hL
    obtain ⟨hLB, p, hpV, hpL, hPp⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpV, hPp⟩,
      Finset.mem_filter.mpr ⟨hLB, hpL⟩⟩
  have hVP : VP.card ≤ 4 := linear_zeros_card_le_four hnc hdeg
  have hdeg_le : ∀ p ∈ VP, (B.filter (fun L => p ∈ L)).card ≤ V.card := by
    intro p hp
    have hpen := OMA.R_Erdos101_erdos_101_R4.pencil_bound hB (Finset.mem_filter.mp hp).1
    omega
  calc
    (B.filter (fun L => ∃ p ∈ V, p ∈ L ∧ eval (fun i => p i) P = 0)).card
      ≤ (VP.biUnion (fun p => B.filter (fun L => p ∈ L))).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ VP, (B.filter (fun L => p ∈ L)).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ VP, V.card := Finset.sum_le_sum hdeg_le
    _ = VP.card * V.card := by simp
    _ ≤ 4 * V.card := Nat.mul_le_mul_right V.card hVP

theorem solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R3.H1 := by
  intro d δ hδ
  let M : ℕ := max d 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1))
  let η : ℝ := δ / (2 * (M : ℝ))
  have hη : 0 < η := div_pos hδ (by positivity)
  let N : ℕ := Nat.ceil (8 * (d : ℝ) / δ) + 1
  refine ⟨η, hη, N, ?_⟩
  intro V hNV hnc F hF hFd B hBcard hBprop
  obtain ⟨fs, hfs_prime, hfs_ass⟩ := UniqueFactorizationMonoid.exists_prime_factors F hF
  have hfs_irr : ∀ P ∈ fs, Irreducible P := fun P hP => (hfs_prime P hP).irreducible
  have hfs_card : fs.card ≤ d :=
    (multiset_card_le_totalDegree hfs_irr hfs_ass).trans hFd
  let Sfin : Finset (MvPolynomial (Fin 2) ℝ) := fs.toFinset
  have hSfin_card : Sfin.card ≤ d :=
    (Multiset.toFinset_card_le fs).trans hfs_card
  let Lin := Sfin.filter (fun P => P.totalDegree = 1)
  let Nonlin := Sfin.filter (fun P => 2 ≤ P.totalDegree)
  let Bof : MvPolynomial (Fin 2) ℝ → Finset (AffineSubspace ℝ ℝ²) :=
    fun P => B.filter (fun L => ∃ p ∈ V, p ∈ L ∧ eval (fun i => p i) P = 0)
  have hBsub : B ⊆ Lin.biUnion Bof ∪ Nonlin.biUnion Bof := by
    intro L hL
    obtain ⟨_, p, hpV, hpL, hFp⟩ := hBprop L hL
    obtain ⟨P, hPfs, hPp⟩ := eval_zero_exists_factor hfs_ass hFp
    have hPS : P ∈ Sfin := Multiset.mem_toFinset.mpr hPfs
    have hP1 : 1 ≤ P.totalDegree := totalDegree_pos_of_irreducible (hfs_irr P hPfs)
    have hLBof : L ∈ Bof P := Finset.mem_filter.mpr ⟨hL, p, hpV, hpL, hPp⟩
    by_cases hdeg1 : P.totalDegree = 1
    · exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨hPS, hdeg1⟩, hLBof⟩)
    · have hdeg2 : 2 ≤ P.totalDegree := by omega
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨hPS, hdeg2⟩, hLBof⟩)
  have hB4 : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L hL => (hBprop L hL).1
  have hLin_card : (Lin.biUnion Bof).card ≤ 4 * d * V.card := by
    have hLin_le : Lin.card ≤ d :=
      (Finset.card_le_card (Finset.filter_subset _ Sfin)).trans hSfin_card
    calc
      (Lin.biUnion Bof).card ≤ ∑ P ∈ Lin, (Bof P).card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ Lin, (4 * V.card) := Finset.sum_le_sum fun P hP =>
        linear_lines_card_le hnc hB4 (Finset.mem_filter.mp hP).2
      _ = Lin.card * (4 * V.card) := by simp
      _ ≤ d * (4 * V.card) := Nat.mul_le_mul_right _ hLin_le
      _ = 4 * d * V.card := by ring
  have hV_ge_ceil : 8 * (d : ℝ) / δ ≤ (V.card : ℝ) := by
    have h1 : (Nat.ceil (8 * (d : ℝ) / δ) : ℝ) ≤ (V.card : ℝ) := by
      exact_mod_cast (Nat.le_trans (Nat.le_succ _) hNV)
    exact (Nat.le_ceil _).trans h1
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := by
    have h1 : 1 ≤ V.card := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hNV
    exact_mod_cast h1
  have hLin_real : ((Lin.biUnion Bof).card : ℝ) ≤ (δ / 2) * (V.card : ℝ) ^ 2 := by
    have h1 : ((Lin.biUnion Bof).card : ℝ) ≤ 4 * (d : ℝ) * (V.card : ℝ) := by
      exact_mod_cast hLin_card
    have h2 : 8 * (d : ℝ) ≤ (V.card : ℝ) * δ := (div_le_iff₀ hδ).mp hV_ge_ceil
    nlinarith
  have hB_le : (B.card : ℝ) ≤ ((Lin.biUnion Bof).card : ℝ) + ((Nonlin.biUnion Bof).card : ℝ) := by
    have hnat : B.card ≤ (Lin.biUnion Bof).card + (Nonlin.biUnion Bof).card :=
      (Finset.card_le_card hBsub).trans (Finset.card_union_le _ _)
    exact_mod_cast hnat
  have hNonlin_real : (δ / 2) * (V.card : ℝ) ^ 2 ≤ ((Nonlin.biUnion Bof).card : ℝ) := by
    linarith
  have hNonlin_sum : (δ / 2) * (V.card : ℝ) ^ 2 ≤ ∑ P ∈ Nonlin, ((Bof P).card : ℝ) := by
    have hnat : (Nonlin.biUnion Bof).card ≤ ∑ P ∈ Nonlin, (Bof P).card := Finset.card_biUnion_le
    have hreal : ((Nonlin.biUnion Bof).card : ℝ) ≤ ∑ P ∈ Nonlin, ((Bof P).card : ℝ) := by
      exact_mod_cast hnat
    exact hNonlin_real.trans hreal
  have hNonlin_ne : Nonlin.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hNonlin_sum
    have hpos : (0 : ℝ) < (δ / 2) * (V.card : ℝ) ^ 2 := by positivity
    linarith
  have hNonlin_card_le : (Nonlin.card : ℝ) ≤ (M : ℝ) := by
    have hnat : Nonlin.card ≤ M :=
      ((Finset.card_le_card (Finset.filter_subset _ Sfin)).trans hSfin_card).trans (le_max_left d 1)
    exact_mod_cast hnat
  have hexists : ∃ P ∈ Nonlin, η * (V.card : ℝ) ^ 2 ≤ ((Bof P).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ P ∈ Nonlin, ((Bof P).card : ℝ) < ∑ _P ∈ Nonlin, (η * (V.card : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hNonlin_ne hall
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hbound : (Nonlin.card : ℝ) * (η * (V.card : ℝ) ^ 2) ≤ (δ / 2) * (V.card : ℝ) ^ 2 := by
      have h1 : (Nonlin.card : ℝ) * η ≤ δ / 2 := by
        calc
          (Nonlin.card : ℝ) * η ≤ (M : ℝ) * (δ / (2 * (M : ℝ))) :=
            mul_le_mul_of_nonneg_right hNonlin_card_le hη.le
          _ = δ / 2 := by
            field_simp [hMpos.ne']
      have hsq : (0 : ℝ) ≤ (V.card : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    linarith
  obtain ⟨P, hPNonlin, hPBof⟩ := hexists
  obtain ⟨hPSfin, hPdeg2⟩ := Finset.mem_filter.mp hPNonlin
  have hPfs : P ∈ fs := Multiset.mem_toFinset.mp hPSfin
  have hPirr : Irreducible P := hfs_irr P hPfs
  have hPdvd : P ∣ F := (Multiset.dvd_prod hPfs).trans hfs_ass.dvd
  have hPdegd : P.totalDegree ≤ d := (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hPdvd hF).trans hFd
  refine ⟨P, hPirr, hPdeg2, hPdegd, hPdvd, Bof P, Finset.filter_subset _ B, hPBof, ?_⟩
  intro L hL
  exact (Finset.mem_filter.mp hL).2

end OMA.Erdos101R4H2R2H1R1H2R3H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R3.H1 :=
  OMA.Erdos101R4H2R2H1R1H2R3H1.solution
