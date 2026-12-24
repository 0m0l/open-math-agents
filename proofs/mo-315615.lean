import OMAStatements.S_mo_315615
import Mathlib.Computability.Primrec.List
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_315615

/-! ## Section 1: Part 1 — Shepherdson Sufficiency (Real-Closed Integer Parts Satisfy `IOpen`) -/

private noncomputable def qfPolys {R K : Type*} [CommRing R] [Field K] (ι : R →+* K) :
    QFFormula R → List (Polynomial K)
  | .polyLe p => [p.map ι]
  | .polyLt p => [p.map ι]
  | .polyEq p => [p.map ι]
  | .neg φ => qfPolys ι φ
  | .and φ ψ => qfPolys ι φ ++ qfPolys ι ψ
  | .or φ ψ => qfPolys ι φ ++ qfPolys ι ψ

private noncomputable def listRoots {K : Type*} [Field K] [DecidableEq K] :
    List (Polynomial K) → Finset K
  | [] => ∅
  | q :: qs => q.roots.toFinset ∪ listRoots qs

private lemma mem_listRoots_of_mem {K : Type*} [Field K] [DecidableEq K]
    {qs : List (Polynomial K)} {q : Polynomial K} (hq : q ∈ qs) {ξ : K}
    (hξ : ξ ∈ q.roots.toFinset) : ξ ∈ listRoots qs := by
  induction qs with
  | nil => cases hq
  | cons hd tl ih =>
      simp only [List.mem_cons] at hq
      simp only [listRoots, Finset.mem_union]
      rcases hq with rfl | htl
      · exact Or.inl hξ
      · exact Or.inr (ih htl)

private lemma listRoots_append {K : Type*} [Field K] [DecidableEq K]
    (qs₁ qs₂ : List (Polynomial K)) :
    listRoots (qs₁ ++ qs₂) = listRoots qs₁ ∪ listRoots qs₂ := by
  induction qs₁ with
  | nil => simp [listRoots]
  | cons hd tl ih =>
      simp [listRoots, ih, Finset.union_assoc]

private lemma poly_same_sign_of_no_root {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hivp : HasPolyIVP K) (q : Polynomial K) {a b : K} (hab : a ≤ b)
    (hno : ∀ ξ ∈ q.roots.toFinset, ¬ (a ≤ ξ ∧ ξ ≤ b)) :
    (q.eval a ≤ 0 ↔ q.eval b ≤ 0) ∧
    (q.eval a < 0 ↔ q.eval b < 0) ∧
    (q.eval a = 0 ↔ q.eval b = 0) := by
  by_cases hq : q = 0
  · subst hq; simp
  · have ha_ne : q.eval a ≠ 0 := by
      intro ha0
      have hmem : a ∈ q.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
        exact ha0
      exact hno a hmem ⟨le_refl a, hab⟩
    have hb_ne : q.eval b ≠ 0 := by
      intro hb0
      have hmem : b ∈ q.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
        exact hb0
      exact hno b hmem ⟨hab, le_refl b⟩
    have hprod : 0 < q.eval a * q.eval b := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hab with rfl | hlt
      · have hsq : 0 < q.eval a * q.eval a := mul_self_pos.mpr ha_ne
        exact not_lt_of_ge hle hsq
      · rcases hivp q a b hlt hle with ⟨ξ, h1, h2, hξ0⟩
        have hmem : ξ ∈ q.roots.toFinset := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
          exact hξ0
        exact hno ξ hmem ⟨h1, h2⟩
    refine ⟨?_, ?_, ⟨fun h => absurd h ha_ne, fun h => absurd h hb_ne⟩⟩
    · constructor
      · intro ha
        have ha' : q.eval a < 0 := lt_of_le_of_ne ha ha_ne
        by_contra hb
        push Not at hb
        have : q.eval a * q.eval b < 0 := mul_neg_of_neg_of_pos ha' hb
        exact not_lt_of_gt hprod this
      · intro hb
        have hb' : q.eval b < 0 := lt_of_le_of_ne hb hb_ne
        by_contra ha
        push Not at ha
        have : q.eval a * q.eval b < 0 := mul_neg_of_pos_of_neg ha hb'
        exact not_lt_of_gt hprod this
    · constructor
      · intro ha
        by_contra hb
        push Not at hb
        have hb' : 0 < q.eval b := lt_of_le_of_ne hb (Ne.symm hb_ne)
        have : q.eval a * q.eval b < 0 := mul_neg_of_neg_of_pos ha hb'
        exact not_lt_of_gt hprod this
      · intro hb
        by_contra ha
        push Not at ha
        have ha' : 0 < q.eval a := lt_of_le_of_ne ha (Ne.symm ha_ne)
        have : q.eval a * q.eval b < 0 := mul_neg_of_pos_of_neg ha' hb
        exact not_lt_of_gt hprod this

private lemma evalQF_iff_of_no_root {R K : Type*} [CommRing R] [LinearOrder R]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ι : R →+* K) (hord : ∀ a b : R, a ≤ b ↔ ι a ≤ ι b) (hivp : HasPolyIVP K)
    (φ : QFFormula R) {a b : R} (hab : a ≤ b)
    (hno : ∀ ξ ∈ listRoots (qfPolys ι φ), ¬ (ι a ≤ ξ ∧ ξ ≤ ι b)) :
    evalQF φ a ↔ evalQF φ b := by
  have hlt : ∀ x y : R, x < y ↔ ι x < ι y := fun x y => by
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hord x y, hord y x]
  have heq : ∀ x y : R, x = y ↔ ι x = ι y := fun x y => by
    constructor
    · intro h; rw [h]
    · intro h; exact le_antisymm ((hord x y).mpr (le_of_eq h)) ((hord y x).mpr (le_of_eq h.symm))
  have habK : ι a ≤ ι b := (hord a b).mp hab
  induction φ with
  | polyLe p =>
      have hs := poly_same_sign_of_no_root hivp (p.map ι) habK (fun ξ hξ =>
        hno ξ (mem_listRoots_of_mem (by simp [qfPolys]) hξ))
      simp only [evalQF, hord _ 0, map_zero, ← Polynomial.eval_map_apply]
      exact hs.1
  | polyLt p =>
      have hs := poly_same_sign_of_no_root hivp (p.map ι) habK (fun ξ hξ =>
        hno ξ (mem_listRoots_of_mem (by simp [qfPolys]) hξ))
      simp only [evalQF, hlt _ 0, map_zero, ← Polynomial.eval_map_apply]
      exact hs.2.1
  | polyEq p =>
      have hs := poly_same_sign_of_no_root hivp (p.map ι) habK (fun ξ hξ =>
        hno ξ (mem_listRoots_of_mem (by simp [qfPolys]) hξ))
      simp only [evalQF, heq _ 0, map_zero, ← Polynomial.eval_map_apply]
      exact hs.2.2
  | neg ψ ih =>
      simp only [evalQF]
      exact not_congr (ih hno)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [qfPolys, listRoots_append, Finset.mem_union] at hno
      simp only [evalQF]
      exact and_congr (ih₁ (fun ξ hξ => hno ξ (Or.inl hξ)))
        (ih₂ (fun ξ hξ => hno ξ (Or.inr hξ)))
  | or ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [qfPolys, listRoots_append, Finset.mem_union] at hno
      simp only [evalQF]
      exact or_congr (ih₁ (fun ξ hξ => hno ξ (Or.inl hξ)))
        (ih₂ (fun ξ hξ => hno ξ (Or.inr hξ)))

private lemma part1_shepherdson_sufficiency
    (R K : Type) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ι : R →+* K) (hdisc : IsDiscretelyOrderedRing R)
    (hivp : HasPolyIVP K) (hint : IsIntegerPart ι) :
    SatisfiesIOpen R := by
  classical
  have hord := hint.1
  have hlt : ∀ x y : R, x < y ↔ ι x < ι y := fun x y => by
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hord x y, hord y x]
  have hdisc_step : ∀ x y : R, x < y → x + 1 ≤ y := fun x y hxy => by
    have hpos : 0 < y - x := sub_pos.mpr hxy
    have h1 : 1 ≤ y - x := hdisc (y - x) hpos
    linarith
  intro φ h0 hstep b hb
  by_contra hnb
  let fl : K → R := fun ξ => Classical.choose (hint.2 ξ)
  have hfl_le : ∀ ξ : K, ι (fl ξ) ≤ ξ := fun ξ => (Classical.choose_spec (hint.2 ξ)).1
  have hfl_lt : ∀ ξ : K, ξ < ι (fl ξ) + 1 := fun ξ => (Classical.choose_spec (hint.2 ξ)).2
  let roots := listRoots (qfPolys ι φ)
  let S : Finset R :=
    insert b ((roots.filter (fun ξ => 0 ≤ ξ)).biUnion (fun ξ => {fl ξ, fl ξ + 1}))
  have hS_nonneg : ∀ s ∈ S, 0 ≤ s := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hmem
    · exact hb
    · rcases Finset.mem_biUnion.mp hmem with ⟨ξ, hξ, hsξ⟩
      have hξ0 : 0 ≤ ξ := (Finset.mem_filter.mp hξ).2
      have hfl_ge : 0 ≤ fl ξ := by
        have hlt1 : (-1 : K) < ι (fl ξ) := by linarith [hfl_lt ξ]
        have hlt1' : (-1 : R) < fl ξ := (hlt (-1) (fl ξ)).mpr (by simpa using hlt1)
        have := hdisc_step (-1) (fl ξ) hlt1'
        linarith
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsξ
      rcases hsξ with rfl | rfl
      · exact hfl_ge
      · linarith
  let Sbad : Finset R := S.filter (fun s => ¬ evalQF φ s)
  have hb_bad : b ∈ Sbad := Finset.mem_filter.mpr ⟨Finset.mem_insert_self b _, hnb⟩
  have hSbad_ne : Sbad.Nonempty := ⟨b, hb_bad⟩
  let m : R := Sbad.min' hSbad_ne
  have hm_mem : m ∈ Sbad := Finset.min'_mem Sbad hSbad_ne
  have hm_S : m ∈ S := (Finset.mem_filter.mp hm_mem).1
  have hm_not : ¬ evalQF φ m := (Finset.mem_filter.mp hm_mem).2
  have hm_nonneg : 0 ≤ m := hS_nonneg m hm_S
  have hm_pos : 0 < m := lt_of_le_of_ne hm_nonneg (fun h => hm_not (h ▸ h0))
  have hm_ge1 : 1 ≤ m := hdisc m hm_pos
  have hm1_nonneg : 0 ≤ m - 1 := sub_nonneg.mpr hm_ge1
  -- Show evalQF φ (m - 1), contradicting hm_not via hstep
  have hm1_good : evalQF φ (m - 1) := by
    by_cases hm1_zero : m - 1 = 0
    · rw [hm1_zero]; exact h0
    · by_cases hm1_S : m - 1 ∈ S
      · by_contra hm1_bad
        have hmem_bad : m - 1 ∈ Sbad := Finset.mem_filter.mpr ⟨hm1_S, hm1_bad⟩
        have hle := Finset.min'_le Sbad (m - 1) hmem_bad
        linarith
      · have hm1_pos : 0 < m - 1 := lt_of_le_of_ne hm1_nonneg (Ne.symm hm1_zero)
        let T : Finset R := (insert 0 S).filter (fun s => s < m - 1)
        have h0T : 0 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 S, hm1_pos⟩
        have hT_ne : T.Nonempty := ⟨0, h0T⟩
        let s₀ : R := T.max' hT_ne
        have hs₀_T : s₀ ∈ T := Finset.max'_mem T hT_ne
        have hs₀_ins : s₀ ∈ insert 0 S := (Finset.mem_filter.mp hs₀_T).1
        have hs₀_lt : s₀ < m - 1 := (Finset.mem_filter.mp hs₀_T).2
        have hs₀_nonneg : 0 ≤ s₀ := by
          rcases Finset.mem_insert.mp hs₀_ins with h0eq | hs₀_S
          · rw [h0eq]
          · exact hS_nonneg s₀ hs₀_S
        have hs₀_good : evalQF φ s₀ := by
          rcases Finset.mem_insert.mp hs₀_ins with h0eq | hs₀_S
          · rw [h0eq]; exact h0
          · by_contra hbad
            have hle := Finset.min'_le Sbad s₀ (Finset.mem_filter.mpr ⟨hs₀_S, hbad⟩)
            linarith
        -- No root lies in [ι s₀, ι (m - 1)]
        have hno_root : ∀ ξ ∈ roots, ¬ (ι s₀ ≤ ξ ∧ ξ ≤ ι (m - 1)) := by
          intro ξ hξ ⟨h1, h2⟩
          have hξ0 : 0 ≤ ξ := le_trans (by simpa using (hord 0 s₀).mp hs₀_nonneg) h1
          have hfl_S : fl ξ ∈ S := by
            refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨ξ, ?_, ?_⟩)
            · exact Finset.mem_filter.mpr ⟨hξ, hξ0⟩
            · simp
          have hfl1_S : fl ξ + 1 ∈ S := by
            refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨ξ, ?_, ?_⟩)
            · exact Finset.mem_filter.mpr ⟨hξ, hξ0⟩
            · simp
          have hfl_le_m1 : fl ξ ≤ m - 1 := (hord (fl ξ) (m - 1)).mpr (le_trans (hfl_le ξ) h2)
          have hfl_lt_m1 : fl ξ < m - 1 := lt_of_le_of_ne hfl_le_m1 (fun h => hm1_S (h ▸ hfl_S))
          have hfl1_le_m1 : fl ξ + 1 ≤ m - 1 := hdisc_step (fl ξ) (m - 1) hfl_lt_m1
          have hfl1_lt_m1 : fl ξ + 1 < m - 1 :=
            lt_of_le_of_ne hfl1_le_m1 (fun h => hm1_S (h ▸ hfl1_S))
          have hs₀_lt_fl1 : s₀ < fl ξ + 1 := by
            refine (hlt s₀ (fl ξ + 1)).mpr ?_
            rw [map_add, map_one]
            exact lt_of_le_of_lt h1 (hfl_lt ξ)
          have hfl1_T : fl ξ + 1 ∈ T :=
            Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hfl1_S, hfl1_lt_m1⟩
          have hmax := Finset.le_max' T (fl ξ + 1) hfl1_T
          exact not_lt_of_ge hmax hs₀_lt_fl1
        exact (evalQF_iff_of_no_root ι hord hivp φ (le_of_lt hs₀_lt) hno_root).mp hs₀_good
  have hm_good : evalQF φ m := by
    have := hstep (m - 1) hm1_nonneg hm1_good
    simpa [sub_add_cancel] using this
  exact hm_not hm_good

/-! ## Section 2: Part 2 — Shepherdson Necessity Criteria -/

private lemma poly_bracket_of_iopen {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hdisc : IsDiscretelyOrderedRing R) (hiopen : SatisfiesIOpen R)
    (p : Polynomial R) {a b : R} (ha : 0 ≤ a) (hab : a ≤ b)
    (hpa : p.eval a ≤ 0) (hpb : 0 < p.eval b) :
    ∃ r : R, a ≤ r ∧ r < b ∧ p.eval r ≤ 0 ∧ 0 < p.eval (r + 1) := by
  by_contra hno
  push Not at hno
  let φ : QFFormula R :=
    QFFormula.or (QFFormula.polyLt (Polynomial.X - Polynomial.C a))
      (QFFormula.or (QFFormula.polyLt (Polynomial.C b - Polynomial.X))
        (QFFormula.polyLe p))
  have hφ_iff : ∀ x : R, evalQF φ x ↔ x < a ∨ b < x ∨ p.eval x ≤ 0 := fun x => by
    simp [φ, evalQF, sub_neg]
  have h0 : evalQF φ 0 := by
    rw [hφ_iff]
    rcases eq_or_lt_of_le ha with rfl | hpos
    · exact Or.inr (Or.inr hpa)
    · exact Or.inl hpos
  have hstep : ∀ x : R, 0 ≤ x → evalQF φ x → evalQF φ (x + 1) := by
    intro x _ hx
    rw [hφ_iff] at hx ⊢
    by_cases h1 : x + 1 < a
    · exact Or.inl h1
    · by_cases h2 : b < x + 1
      · exact Or.inr (Or.inl h2)
      · push Not at h1 h2
        rcases hx with hxa | hbx | hpx
        · have hxa1 : x + 1 ≤ a := by
            have := hdisc (a - x) (sub_pos.mpr hxa)
            linarith
          have heq : x + 1 = a := le_antisymm hxa1 h1
          rw [heq]; exact Or.inr (Or.inr hpa)
        · linarith
        · by_cases hax : a ≤ x
          · have hxb : x < b := by linarith
            exact Or.inr (Or.inr (hno x hax hxb hpx))
          · push Not at hax
            have hxa1 : x + 1 ≤ a := by
              have := hdisc (a - x) (sub_pos.mpr hax)
              linarith
            have heq : x + 1 = a := le_antisymm hxa1 h1
            rw [heq]; exact Or.inr (Or.inr hpa)
  have hb_good := hiopen φ h0 hstep b (le_trans ha hab)
  rw [hφ_iff] at hb_good
  rcases hb_good with hba | hbb | hpb_le
  · exact not_lt_of_ge hab hba
  · exact lt_irrefl b hbb
  · exact not_lt_of_ge hpb_le hpb

private lemma discrete_lt_nat {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hdisc : IsDiscretelyOrderedRing R) :
    ∀ (d : ℕ) (x : R), 0 ≤ x → x < (d : R) → ∃ r : ℕ, r < d ∧ x = (r : R)
  | 0, x, hx0, hxd => by
      simp at hxd
      exact False.elim (not_lt_of_ge hx0 hxd)
  | d + 1, x, hx0, hxd => by
      by_cases hlt : x < (d : R)
      · rcases discrete_lt_nat hdisc d x hx0 hlt with ⟨r, hrd, hr⟩
        exact ⟨r, Nat.lt_succ_of_lt hrd, hr⟩
      · push Not at hlt
        have hle : x ≤ (d : R) := by
          by_contra hgt
          push Not at hgt
          have h1 := hdisc (x - (d : R)) (sub_pos.mpr hgt)
          have hcast : ((d + 1 : ℕ) : R) = (d : R) + 1 := by push_cast; rfl
          rw [hcast] at hxd
          linarith
        exact ⟨d, Nat.lt_succ_self d, le_antisymm hle hlt⟩

private lemma part2_shepherdson_necessity
    (R : Type) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hdisc : IsDiscretelyOrderedRing R) (hiopen : SatisfiesIOpen R) :
    HasEuclideanDivNat R ∧
    (∀ (p : Polynomial R) (a b : R),
      0 ≤ a → a ≤ b → p.eval a ≤ 0 → 0 < p.eval b →
      ∃ r : R, a ≤ r ∧ r < b ∧ p.eval r ≤ 0 ∧ 0 < p.eval (r + 1)) := by
  refine ⟨?_, fun p a b ha hab hpa hpb => poly_bracket_of_iopen hdisc hiopen p ha hab hpa hpb⟩
  intro y hy d hd
  let p : Polynomial R := Polynomial.C (d : R) * Polynomial.X - Polynomial.C y
  have hp0 : p.eval 0 ≤ 0 := by simp [p]; linarith
  have hpy1 : 0 < p.eval (y + 1) := by
    simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hd1 : (1 : R) ≤ (d : R) := by exact_mod_cast hd
    have hmul : y + 1 ≤ (d : R) * (y + 1) := by nlinarith
    linarith
  rcases poly_bracket_of_iopen hdisc hiopen p (le_refl 0) (by linarith) hp0 hpy1 with
    ⟨q, hq0, _, hle, hgt⟩
  simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hle hgt
  have hrem0 : 0 ≤ y - (d : R) * q := by linarith
  have hrem_lt : y - (d : R) * q < (d : R) := by linarith
  rcases discrete_lt_nat hdisc d (y - (d : R) * q) hrem0 hrem_lt with ⟨r, hrd, hr⟩
  exact ⟨q, hq0, r, hrd, by linarith⟩

/-! ## Section 3: Leading-Coefficient Ordered Polynomials (Generic for `ℤ[t]` and `ℚ[t]`) -/

private abbrev LeadPoly (k : Type*) [Semiring k] := Polynomial k

private def polyPos {k : Type*} [CommRing k] [LinearOrder k] (p : Polynomial k) : Prop :=
  p ≠ 0 ∧ 0 < p.leadingCoeff

private lemma polyPos_add {k : Type*} [CommRing k] [LinearOrder k] [IsStrictOrderedRing k]
    {p q : Polynomial k} (hp : polyPos p) (hq : polyPos q) : polyPos (p + q) := by
  rcases lt_trichotomy p.natDegree q.natDegree with hlt | heq | hgt
  · have hdeg : (p + q).natDegree = q.natDegree := by
      rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt]
    have hlc : (p + q).leadingCoeff = q.leadingCoeff :=
      Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hlt)
    refine ⟨?_, hlc ▸ hq.2⟩
    intro h0
    rw [h0, Polynomial.leadingCoeff_zero] at hlc
    exact ne_of_gt hq.2 hlc.symm
  · have hlc_pos : 0 < p.leadingCoeff + q.leadingCoeff := add_pos hp.2 hq.2
    have hne_coeff : p.coeff p.natDegree + q.coeff p.natDegree ≠ 0 := by
      have : p.coeff p.natDegree + q.coeff p.natDegree = p.leadingCoeff + q.leadingCoeff := by
        rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, heq]
      rw [this]; exact ne_of_gt hlc_pos
    have hdeg : (p + q).natDegree = p.natDegree := by
      apply le_antisymm
      · exact (Polynomial.natDegree_add_le p q).trans (by rw [heq, max_self])
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_add]; exact hne_coeff
    have hlc : (p + q).leadingCoeff = p.leadingCoeff + q.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add,
        Polynomial.leadingCoeff, Polynomial.leadingCoeff, heq]
    refine ⟨?_, hlc ▸ hlc_pos⟩
    intro h0
    rw [h0, Polynomial.leadingCoeff_zero] at hlc
    exact ne_of_gt hlc_pos hlc.symm
  · have hlc : (p + q).leadingCoeff = p.leadingCoeff := by
      rw [add_comm]
      exact Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hgt)
    refine ⟨?_, hlc ▸ hp.2⟩
    intro h0
    rw [h0, Polynomial.leadingCoeff_zero] at hlc
    exact ne_of_gt hp.2 hlc.symm

private lemma polyPos_mul {k : Type*} [CommRing k] [LinearOrder k] [IsStrictOrderedRing k]
    {p q : Polynomial k} (hp : polyPos p) (hq : polyPos q) : polyPos (p * q) := by
  have hlc : (p * q).leadingCoeff = p.leadingCoeff * q.leadingCoeff :=
    Polynomial.leadingCoeff_mul p q
  have hpos : 0 < p.leadingCoeff * q.leadingCoeff := mul_pos hp.2 hq.2
  refine ⟨?_, hlc ▸ hpos⟩
  intro h0
  rw [h0, Polynomial.leadingCoeff_zero] at hlc
  exact ne_of_gt hpos hlc.symm

private lemma polyPos_trichotomy {k : Type*} [CommRing k] [LinearOrder k] [IsStrictOrderedRing k]
    (p : Polynomial k) : p = 0 ∨ polyPos p ∨ polyPos (-p) := by
  by_cases h0 : p = 0
  · exact Or.inl h0
  · rcases lt_trichotomy p.leadingCoeff 0 with hlt | heq | hgt
    · refine Or.inr (Or.inr ⟨neg_ne_zero.mpr h0, ?_⟩)
      rw [Polynomial.leadingCoeff_neg]
      exact neg_pos.mpr hlt
    · exact False.elim (h0 (Polynomial.leadingCoeff_eq_zero.mp heq))
    · exact Or.inr (Or.inl ⟨h0, hgt⟩)

private lemma polyPos_not_neg {k : Type*} [CommRing k] [LinearOrder k] [IsStrictOrderedRing k]
    {p : Polynomial k} (hp : polyPos p) : ¬ polyPos (-p) := by
  intro hneg
  have h1 := hneg.2
  rw [Polynomial.leadingCoeff_neg] at h1
  linarith [hp.2]

private noncomputable abbrev leadPolyLinearOrder (k : Type*) [CommRing k] [LinearOrder k]
    [IsStrictOrderedRing k] : LinearOrder (LeadPoly k) := by
  classical
  let le : Polynomial k → Polynomial k → Prop := fun p q => p = q ∨ polyPos (q - p)
  let lt : Polynomial k → Polynomial k → Prop := fun p q => polyPos (q - p)
  refine
    { le := le
      lt := lt
      le_refl := fun a => Or.inl rfl
      le_trans := fun a b c hab hbc => by
        rcases hab with rfl | h1
        · exact hbc
        · rcases hbc with rfl | h2
          · exact Or.inr h1
          · refine Or.inr ?_
            have hsub : c - a = (c - b) + (b - a) := by ring
            rw [hsub]; exact polyPos_add h2 h1
      lt_iff_le_not_ge := fun a b => by
        constructor
        · intro h
          refine ⟨Or.inr h, ?_⟩
          rintro (rfl | hba)
          · exact h.1 (sub_self _)
          · have hneg : a - b = -(b - a) := by ring
            rw [hneg] at hba
            exact polyPos_not_neg h hba
        · rintro ⟨rfl | hab, hnot⟩
          · exact False.elim (hnot (Or.inl rfl))
          · exact hab
      le_antisymm := fun a b hab hba => by
        rcases hab with rfl | h1
        · rfl
        · rcases hba with rfl | h2
          · rfl
          · have hneg : a - b = -(b - a) := by ring
            rw [hneg] at h2
            exact False.elim (polyPos_not_neg h1 h2)
      le_total := fun a b => by
        rcases polyPos_trichotomy (b - a) with h0 | hpos | hneg
        · exact Or.inl (Or.inl (sub_eq_zero.mp h0).symm)
        · exact Or.inl (Or.inr hpos)
        · have hsub : -(b - a) = a - b := by ring
          rw [hsub] at hneg
          exact Or.inr (Or.inr hneg)
      toDecidableLE := Classical.decRel _ }

private lemma leadPoly_strictOrdered (k : Type*) [CommRing k] [LinearOrder k]
    [IsStrictOrderedRing k] :
    @IsStrictOrderedRing (LeadPoly k) inferInstance
      (leadPolyLinearOrder k).toPartialOrder := by
  let : LinearOrder (LeadPoly k) := leadPolyLinearOrder k
  refine
    { add_le_add_left := fun a b hab c => by
        rcases hab with rfl | hpos
        · exact Or.inl rfl
        · right
          change polyPos ((b + c) - (a + c))
          have : (b + c) - (a + c) = b - a := by ring
          rw [this]; exact hpos
      zero_le_one := Or.inr ⟨by simp, by simp⟩
      mul_lt_mul_of_pos_left := fun a ha b c hbc => by
        change polyPos (a * c - a * b)
        have h1 : polyPos a := by change polyPos (a - 0) at ha; simpa using ha
        have h2 : polyPos (c - b) := hbc
        have hsub : a * c - a * b = a * (c - b) := by ring
        rw [hsub]; exact polyPos_mul h1 h2
      mul_lt_mul_of_pos_right := fun a ha b c hbc => by
        change polyPos (c * a - b * a)
        have h1 : polyPos a := by change polyPos (a - 0) at ha; simpa using ha
        have h2 : polyPos (c - b) := hbc
        have hsub : c * a - b * a = (c - b) * a := by ring
        rw [hsub]; exact polyPos_mul h2 h1
      le_of_add_le_add_left := fun a b c hab => by
        rcases hab with heq | hpos
        · exact Or.inl (add_left_cancel heq)
        · right
          change polyPos (c - b)
          have : c - b = (a + c) - (a + b) := by ring
          rw [this]; exact hpos }

/-! ## Section 4: Part 3a — Primitive Recursive Presentation of Nonstandard `ℤ[t]` -/

private def intOfNat (n : ℕ) : ℤ :=
  if n % 2 = 0 then (n / 2 : ℕ) else -((n / 2 + 1 : ℕ) : ℤ)

private def natOfInt (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z - 1).toNat + 1

private lemma intOfNat_natOfInt (z : ℤ) : intOfNat (natOfInt z) = z := by
  unfold intOfNat natOfInt
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte]
    have hmod : (2 * z.toNat) % 2 = 0 := by omega
    have hdiv : (2 * z.toNat) / 2 = z.toNat := by omega
    simp only [hmod, ↓reduceIte, hdiv]
    exact Int.toNat_of_nonneg hz
  · simp only [hz, ↓reduceIte]
    have hmod : (2 * (-z - 1).toNat + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * (-z - 1).toNat + 1) / 2 = (-z - 1).toNat := by omega
    simp only [hmod, ↓reduceIte, hdiv]
    have hneg : 0 ≤ -z - 1 := by omega
    have hto := Int.toNat_of_nonneg hneg
    omega

private lemma natOfInt_intOfNat (n : ℕ) : natOfInt (intOfNat n) = n := by
  unfold intOfNat natOfInt
  by_cases hmod : n % 2 = 0
  · simp only [hmod, ↓reduceIte, Int.natCast_nonneg, Int.toNat_natCast]
    omega
  · simp only [hmod, ↓reduceIte]
    have hneg : ¬ (0 : ℤ) ≤ -((n / 2 + 1 : ℕ) : ℤ) := by omega
    simp only [hneg, ↓reduceIte]
    have hsub : -(-((n / 2 + 1 : ℕ) : ℤ)) - 1 = ((n / 2 : ℕ) : ℤ) := by omega
    rw [hsub, Int.toNat_natCast]
    omega

private def zAdd (a b : ℕ) : ℕ := natOfInt (intOfNat a + intOfNat b)
private def zMul (a b : ℕ) : ℕ := natOfInt (intOfNat a * intOfNat b)

private lemma primrec_zAdd : Primrec₂ zAdd := by
  have heq : zAdd = fun a b =>
      if a % 2 = 0 then
        if b % 2 = 0 then 2 * (a / 2 + b / 2)
        else if b / 2 + 1 ≤ a / 2 then 2 * (a / 2 - (b / 2 + 1))
        else 2 * (b / 2 - a / 2) + 1
      else
        if b % 2 = 0 then
          if a / 2 + 1 ≤ b / 2 then 2 * (b / 2 - (a / 2 + 1))
          else 2 * (a / 2 - b / 2) + 1
        else 2 * (a / 2 + b / 2 + 1) + 1 := by
    funext a b
    unfold zAdd intOfNat natOfInt
    split_ifs <;> omega
  rw [heq]
  have h1 : PrimrecPred (fun p : ℕ × ℕ => p.1 % 2 = 0) :=
    PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 0)
  have h2 : PrimrecPred (fun p : ℕ × ℕ => p.2 % 2 = 0) :=
    PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)
  have hd1 : Primrec (fun p : ℕ × ℕ => p.1 / 2) :=
    Primrec.nat_div.comp Primrec.fst (Primrec.const 2)
  have hd2 : Primrec (fun p : ℕ × ℕ => p.2 / 2) :=
    Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
  have hle1 : PrimrecPred (fun p : ℕ × ℕ => p.2 / 2 + 1 ≤ p.1 / 2) :=
    PrimrecRel.comp Primrec.nat_le (Primrec.nat_add.comp hd2 (Primrec.const 1)) hd1
  have hle2 : PrimrecPred (fun p : ℕ × ℕ => p.1 / 2 + 1 ≤ p.2 / 2) :=
    PrimrecRel.comp Primrec.nat_le (Primrec.nat_add.comp hd1 (Primrec.const 1)) hd2
  exact Primrec.ite h1
    (Primrec.ite h2
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp hd1 hd2))
      (Primrec.ite hle1
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_sub.comp hd1 (Primrec.nat_add.comp hd2 (Primrec.const 1))))
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hd2 hd1))
          (Primrec.const 1))))
    (Primrec.ite h2
      (Primrec.ite hle2
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_sub.comp hd2 (Primrec.nat_add.comp hd1 (Primrec.const 1))))
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hd1 hd2))
          (Primrec.const 1)))
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_add.comp (Primrec.nat_add.comp hd1 hd2) (Primrec.const 1)))
        (Primrec.const 1)))

private lemma primrec_zMul : Primrec₂ zMul := by
  have heq : zMul = fun a b =>
      if a % 2 = 0 then
        if b % 2 = 0 then 2 * (a / 2 * (b / 2))
        else if a / 2 = 0 then 0
        else 2 * (a / 2 * (b / 2 + 1) - 1) + 1
      else
        if b % 2 = 0 then
          if b / 2 = 0 then 0
          else 2 * ((a / 2 + 1) * (b / 2) - 1) + 1
        else 2 * ((a / 2 + 1) * (b / 2 + 1)) := by
    funext a b
    unfold zMul intOfNat natOfInt
    by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
    · simp only [ha, hb, ↓reduceIte]
      have hnn : (0 : ℤ) ≤ ((a / 2 : ℕ) : ℤ) * ((b / 2 : ℕ) : ℤ) := by positivity
      simp only [hnn, ↓reduceIte]
      have : (((a / 2 : ℕ) : ℤ) * ((b / 2 : ℕ) : ℤ)).toNat = (a / 2) * (b / 2) := by
        rw [← Int.natCast_mul, Int.toNat_natCast]
      rw [this]
    · simp only [ha, hb, ↓reduceIte]
      by_cases ha0 : a / 2 = 0
      · simp [ha0]
      · simp only [ha0, ↓reduceIte]
        have hpos : 0 < (a / 2) * (b / 2 + 1) := Nat.mul_pos (Nat.pos_of_ne_zero ha0) (Nat.succ_pos _)
        have hneg : ¬ (0 : ℤ) ≤ ((a / 2 : ℕ) : ℤ) * -((b / 2 + 1 : ℕ) : ℤ) := by
          have : ((a / 2 : ℕ) : ℤ) * -((b / 2 + 1 : ℕ) : ℤ) = -(((a / 2) * (b / 2 + 1) : ℕ) : ℤ) := by
            push_cast; ring
          rw [this]; omega
        simp only [hneg, ↓reduceIte]
        have hsub : -(((a / 2 : ℕ) : ℤ) * -((b / 2 + 1 : ℕ) : ℤ)) - 1 =
            (((a / 2) * (b / 2 + 1) - 1 : ℕ) : ℤ) := by
          have h1 : 1 ≤ (a / 2) * (b / 2 + 1) := hpos
          rw [Nat.cast_sub h1]; push_cast; ring
        rw [hsub, Int.toNat_natCast]
    · simp only [ha, hb, ↓reduceIte]
      by_cases hb0 : b / 2 = 0
      · simp [hb0]
      · simp only [hb0, ↓reduceIte]
        have hpos : 0 < (a / 2 + 1) * (b / 2) := Nat.mul_pos (Nat.succ_pos _) (Nat.pos_of_ne_zero hb0)
        have hneg : ¬ (0 : ℤ) ≤ -((a / 2 + 1 : ℕ) : ℤ) * ((b / 2 : ℕ) : ℤ) := by
          have : -((a / 2 + 1 : ℕ) : ℤ) * ((b / 2 : ℕ) : ℤ) = -(((a / 2 + 1) * (b / 2) : ℕ) : ℤ) := by
            push_cast; ring
          rw [this]; omega
        simp only [hneg, ↓reduceIte]
        have hsub : -(-((a / 2 + 1 : ℕ) : ℤ) * ((b / 2 : ℕ) : ℤ)) - 1 =
            (((a / 2 + 1) * (b / 2) - 1 : ℕ) : ℤ) := by
          have h1 : 1 ≤ (a / 2 + 1) * (b / 2) := hpos
          rw [Nat.cast_sub h1]; push_cast; ring
        rw [hsub, Int.toNat_natCast]
    · simp only [ha, hb, ↓reduceIte]
      have hnn : (0 : ℤ) ≤ -((a / 2 + 1 : ℕ) : ℤ) * -((b / 2 + 1 : ℕ) : ℤ) := by
        rw [neg_mul_neg]; positivity
      simp only [hnn, ↓reduceIte]
      have : (-((a / 2 + 1 : ℕ) : ℤ) * -((b / 2 + 1 : ℕ) : ℤ)).toNat = (a / 2 + 1) * (b / 2 + 1) := by
        rw [neg_mul_neg, ← Int.natCast_mul, Int.toNat_natCast]
      rw [this]
  rw [heq]
  have h1 : PrimrecPred (fun p : ℕ × ℕ => p.1 % 2 = 0) :=
    PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 0)
  have h2 : PrimrecPred (fun p : ℕ × ℕ => p.2 % 2 = 0) :=
    PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)
  have hd1 : Primrec (fun p : ℕ × ℕ => p.1 / 2) :=
    Primrec.nat_div.comp Primrec.fst (Primrec.const 2)
  have hd2 : Primrec (fun p : ℕ × ℕ => p.2 / 2) :=
    Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
  have hd1_0 : PrimrecPred (fun p : ℕ × ℕ => p.1 / 2 = 0) :=
    PrimrecRel.comp Primrec.eq hd1 (Primrec.const 0)
  have hd2_0 : PrimrecPred (fun p : ℕ × ℕ => p.2 / 2 = 0) :=
    PrimrecRel.comp Primrec.eq hd2 (Primrec.const 0)
  have hs1 : Primrec (fun p : ℕ × ℕ => p.1 / 2 + 1) := Primrec.nat_add.comp hd1 (Primrec.const 1)
  have hs2 : Primrec (fun p : ℕ × ℕ => p.2 / 2 + 1) := Primrec.nat_add.comp hd2 (Primrec.const 1)
  exact Primrec.ite h1
    (Primrec.ite h2
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp hd1 hd2))
      (Primrec.ite hd1_0 (Primrec.const 0)
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const 2)
            (Primrec.nat_sub.comp (Primrec.nat_mul.comp hd1 hs2) (Primrec.const 1)))
          (Primrec.const 1))))
    (Primrec.ite h2
      (Primrec.ite hd2_0 (Primrec.const 0)
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const 2)
            (Primrec.nat_sub.comp (Primrec.nat_mul.comp hs1 hd2) (Primrec.const 1)))
          (Primrec.const 1)))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp hs1 hs2)))

-- Bijective Primrec coding of List ℕ via Nat.pair / Nat.unpair
private def encodeList : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.pair a (encodeList l) + 1

private def decodeList : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
      have : (Nat.unpair n).2 < n + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le n)
      (Nat.unpair n).1 :: decodeList (Nat.unpair n).2

private lemma encodeList_decodeList (n : ℕ) : encodeList (decodeList n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [decodeList, encodeList]
      | succ k =>
          simp only [decodeList, encodeList]
          have hlt : (Nat.unpair k).2 < k + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le k)
          rw [ih _ hlt, Nat.pair_unpair]

private lemma decodeList_encodeList (l : List ℕ) : decodeList (encodeList l) = l := by
  induction l with
  | nil => simp [encodeList, decodeList]
  | cons a tl ih =>
      simp only [encodeList, decodeList, Nat.unpair_pair]
      rw [ih]

private lemma primrec_nat_pair : Primrec₂ Nat.pair :=
  Primrec.encode (α := ℕ × ℕ)

private lemma primrec_encodeList : Primrec encodeList := by
  have hstep : Primrec₂ (fun (_ : List ℕ) (x : ℕ × List ℕ × ℕ) => Nat.pair x.1 x.2.2 + 1) :=
    Primrec.nat_add.comp
      (primrec_nat_pair.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.const (1 : ℕ))
  refine (Primrec.list_rec Primrec.id (Primrec.const (0 : ℕ)) hstep).of_eq fun l => ?_
  induction l with
  | nil => rfl
  | cons a tl ih =>
      exact congr_arg (fun x => Nat.pair a x + 1) ih

private lemma primrec_decodeList : Primrec decodeList := by
  have hstrong : Primrec₂ (fun (_ : Unit) (n : ℕ) => decodeList n) := by
    refine Primrec.nat_strong_rec (fun _ n => decodeList n)
      (g := fun _ ls =>
        match ls.length with
        | 0 => some []
        | k + 1 =>
            let p := Nat.unpair k
            match ls[p.2]? with
            | some tl => some (p.1 :: tl)
            | none => none) ?_ ?_
    · have hlen : Primrec (fun x : Unit × List (List ℕ) => x.2.length) :=
        Primrec.list_length.comp Primrec.snd
      have hunp : Primrec (fun y : (Unit × List (List ℕ)) × ℕ => Nat.unpair y.2) :=
        Primrec.unpair.comp Primrec.snd
      have hget : Primrec (fun y : (Unit × List (List ℕ)) × ℕ => y.1.2[(Nat.unpair y.2).2]?) :=
        Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp hunp)
      have hopt : Primrec₂ (fun (y : (Unit × List (List ℕ)) × ℕ) (tl : List ℕ) =>
          some ((Nat.unpair y.2).1 :: tl)) :=
        Primrec.option_some.comp
          (Primrec.list_cons.comp (Primrec.fst.comp (hunp.comp Primrec.fst)) Primrec.snd)
      have hstep0 := Primrec.option_casesOn hget (Primrec.const (none : Option (List ℕ))) hopt
      have hstep : Primrec₂ (fun (x : Unit × List (List ℕ)) (k : ℕ) =>
          match x.2[(Nat.unpair k).2]? with
          | some tl => some ((Nat.unpair k).1 :: tl)
          | none => none) :=
        hstep0.of_eq fun p => by cases h : p.1.2[(Nat.unpair p.2).2]? <;> simp [h]
      refine (Primrec.nat_casesOn hlen (Primrec.const (some ([] : List ℕ))) hstep).of_eq fun p => ?_
      cases h : p.2.length with
      | zero => simp [h]
      | succ k => cases h2 : p.2[(Nat.unpair k).2]? <;> simp [h, h2]
    · intro _ n
      cases n with
      | zero => simp [decodeList]
      | succ k =>
          have hlt : (Nat.unpair k).2 < k + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le k)
          simp [List.length_map, List.length_range, hlt, decodeList]
  exact hstrong.comp (Primrec.const ()) Primrec.id

-- Canonical nonnegative Z[t] representation: Option (ℕ × List ℕ)
-- none <-> 0; some (a, l) <-> ∑_{i < l.len} intOfNat (l[i]) X^i + (a + 1) X^{l.len}
private noncomputable def listToPoly : List ℕ → Polynomial ℤ
  | [] => 0
  | a :: l => Polynomial.C (intOfNat a) + Polynomial.X * listToPoly l

private lemma listToPoly_coeff (l : List ℕ) (i : ℕ) :
    (listToPoly l).coeff i = intOfNat ((l[i]?).getD 0) := by
  induction l generalizing i with
  | nil => simp [listToPoly, intOfNat]
  | cons a tl ih =>
      cases i with
      | zero => simp [listToPoly]
      | succ j =>
          simp only [listToPoly, Polynomial.coeff_add, Polynomial.coeff_C_succ,
            Polynomial.coeff_X_mul, zero_add, ih]
          rfl

private noncomputable def canonToPoly : Option (ℕ × List ℕ) → Polynomial ℤ
  | none => 0
  | some (a, l) => listToPoly (l ++ [natOfInt ((a + 1 : ℕ) : ℤ)])

private lemma canonToPoly_nonneg (o : Option (ℕ × List ℕ)) :
    canonToPoly o = 0 ∨ polyPos (canonToPoly o) := by
  cases o with
  | none => exact Or.inl rfl
  | some p =>
      rcases p with ⟨a, l⟩
      right
      simp only [canonToPoly]
      have hcoeff : ∀ i, (listToPoly (l ++ [natOfInt ((a + 1 : ℕ) : ℤ)])).coeff i =
          intOfNat (((l ++ [natOfInt ((a + 1 : ℕ) : ℤ)])[i]?).getD 0) :=
        listToPoly_coeff _
      have hdeg_c : (listToPoly (l ++ [natOfInt ((a + 1 : ℕ) : ℤ)])).coeff l.length =
          ((a + 1 : ℕ) : ℤ) := by
        rw [hcoeff]
        simp [intOfNat_natOfInt]
      have hgt_zero : ∀ i, l.length < i →
          (listToPoly (l ++ [natOfInt ((a + 1 : ℕ) : ℤ)])).coeff i = 0 := by
        intro i hi
        rw [hcoeff]
        have hlen : (l ++ [natOfInt ((a + 1 : ℕ) : ℤ)]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none hlen]
        simp [intOfNat]
      have hdeg : (listToPoly (l ++ [natOfInt ((a + 1 : ℕ) : ℤ)])).natDegree = l.length := by
        apply le_antisymm
        · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          exact hgt_zero
        · apply Polynomial.le_natDegree_of_ne_zero
          rw [hdeg_c]; omega
      have hlc : (listToPoly (l ++ [natOfInt ((a + 1 : ℕ) : ℤ)])).leadingCoeff =
          ((a + 1 : ℕ) : ℤ) := by
        rw [Polynomial.leadingCoeff, hdeg, hdeg_c]
      refine ⟨?_, by rw [hlc]; positivity⟩
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hlc
      omega

private noncomputable def polyToCanon (p : Polynomial ℤ) : Option (ℕ × List ℕ) :=
  if p = 0 then none
  else some (p.leadingCoeff.toNat - 1, (List.range p.natDegree).map (fun i => natOfInt (p.coeff i)))

private lemma canonToPoly_polyToCanon (p : Polynomial ℤ)
    (hp : p = 0 ∨ polyPos p) : canonToPoly (polyToCanon p) = p := by
  rcases hp with rfl | hpos
  · simp [polyToCanon, canonToPoly]
  · simp only [polyToCanon, hpos.1, ↓reduceIte, canonToPoly]
    ext i
    rw [listToPoly_coeff]
    have hlc_pos : 1 ≤ p.leadingCoeff := by have := hpos.2; omega
    have hto : ((p.leadingCoeff.toNat - 1 + 1 : ℕ) : ℤ) = p.leadingCoeff := by
      have h1 : 1 ≤ p.leadingCoeff.toNat := by omega
      rw [Nat.sub_add_cancel h1]
      exact Int.toNat_of_nonneg (le_of_lt hpos.2)
    rcases lt_trichotomy i p.natDegree with hlt | heq | hgt
    · simp [List.getElem?_append_left, hlt, intOfNat_natOfInt]
    · subst heq
      rw [List.getElem?_append_right (by simp)]
      simp [hto, intOfNat_natOfInt]
    · have hlen : ((List.range p.natDegree).map (fun i => natOfInt (p.coeff i)) ++
          [natOfInt ((p.leadingCoeff.toNat - 1 + 1 : ℕ) : ℤ)]).length ≤ i := by
        simp; omega
      rw [List.getElem?_eq_none hlen]
      simp [intOfNat, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

private lemma polyToCanon_canonToPoly (o : Option (ℕ × List ℕ)) :
    polyToCanon (canonToPoly o) = o := by
  cases o with
  | none => simp [canonToPoly, polyToCanon]
  | some p =>
      rcases p with ⟨a, l⟩
      simp only [canonToPoly]
      set q := listToPoly (l ++ [natOfInt ((a + 1 : ℕ) : ℤ)])
      have hcoeff : ∀ i, q.coeff i =
          intOfNat (((l ++ [natOfInt ((a + 1 : ℕ) : ℤ)])[i]?).getD 0) :=
        listToPoly_coeff _
      have hdeg_c : q.coeff l.length = ((a + 1 : ℕ) : ℤ) := by
        rw [hcoeff]; simp [intOfNat_natOfInt]
      have hgt_zero : ∀ i, l.length < i → q.coeff i = 0 := by
        intro i hi
        rw [hcoeff]
        have hlen : (l ++ [natOfInt ((a + 1 : ℕ) : ℤ)]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none hlen]
        simp [intOfNat]
      have hdeg : q.natDegree = l.length := by
        apply le_antisymm
        · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; exact hgt_zero
        · apply Polynomial.le_natDegree_of_ne_zero; rw [hdeg_c]; omega
      have hlc : q.leadingCoeff = ((a + 1 : ℕ) : ℤ) := by
        rw [Polynomial.leadingCoeff, hdeg, hdeg_c]
      have hne : q ≠ 0 := by
        intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlc; omega
      simp only [polyToCanon, hne, ↓reduceIte, hlc, hdeg, Int.toNat_natCast,
        Nat.add_sub_cancel, Option.some.injEq, Prod.mk.injEq, true_and]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        rw [hcoeff, List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2]
        simp [natOfInt_intOfNat]

-- Bijection ℕ ≃ Option (ℕ × List ℕ)
private def encodeCanon : Option (ℕ × List ℕ) → ℕ
  | none => 0
  | some (a, l) => Nat.pair a (encodeList l) + 1

private def decodeCanon : ℕ → Option (ℕ × List ℕ)
  | 0 => none
  | n + 1 => some ((Nat.unpair n).1, decodeList (Nat.unpair n).2)

private lemma encodeCanon_decodeCanon (n : ℕ) : encodeCanon (decodeCanon n) = n := by
  cases n with
  | zero => rfl
  | succ k => simp [decodeCanon, encodeCanon, encodeList_decodeList, Nat.pair_unpair]

private lemma decodeCanon_encodeCanon (o : Option (ℕ × List ℕ)) :
    decodeCanon (encodeCanon o) = o := by
  cases o with
  | none => rfl
  | some p => simp [encodeCanon, decodeCanon, Nat.unpair_pair, decodeList_encodeList]

private lemma primrec_encodeCanon : Primrec encodeCanon := by
  have hstep : Primrec₂ (fun (_ : Option (ℕ × List ℕ)) (p : ℕ × List ℕ) =>
      Nat.pair p.1 (encodeList p.2) + 1) :=
    Primrec.nat_add.comp
      (primrec_nat_pair.comp (Primrec.fst.comp Primrec.snd)
        (primrec_encodeList.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.const (1 : ℕ))
  refine (Primrec.option_casesOn Primrec.id (Primrec.const (0 : ℕ)) hstep).of_eq fun o => ?_
  cases o with
  | none => rfl
  | some p => rcases p with ⟨a, l⟩; rfl

private lemma primrec_decodeCanon : Primrec decodeCanon := by
  have hstep : Primrec₂ (fun (_ : ℕ) (k : ℕ) =>
      some ((Nat.unpair k).1, decodeList (Nat.unpair k).2)) :=
    Primrec.option_some.comp
      (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
        (primrec_decodeList.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))))
  refine (Primrec.nat_casesOn Primrec.id (Primrec.const (none : Option (ℕ × List ℕ))) hstep).of_eq fun n => ?_
  cases n <;> rfl

-- List-level polynomial addition, multiplication, and canonicalization
private def canonToList : Option (ℕ × List ℕ) → List ℕ
  | none => []
  | some (a, l) => l ++ [2 * (a + 1)]

private lemma canonToList_poly (o : Option (ℕ × List ℕ)) :
    listToPoly (canonToList o) = canonToPoly o := by
  cases o with
  | none => rfl
  | some p =>
      rcases p with ⟨a, l⟩
      simp only [canonToList, canonToPoly, natOfInt, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]

private def stripTrailingZerosRev : List ℕ → List ℕ
  | [] => []
  | a :: l => if a = 0 then stripTrailingZerosRev l else a :: l

private def listToCanon (l : List ℕ) : Option (ℕ × List ℕ) :=
  match stripTrailingZerosRev l.reverse with
  | [] => none
  | hd :: tl => some (hd / 2 - 1, tl.reverse)

private lemma stripTrailingZerosRev_spec (l : List ℕ) :
    (∀ i : ℕ, ((stripTrailingZerosRev l.reverse).reverse[i]?).getD 0 = (l[i]?).getD 0) ∧
    (∀ hd tl, stripTrailingZerosRev l.reverse = hd :: tl → hd ≠ 0) := by
  have hrev : ∀ r : List ℕ,
      (∀ i : ℕ, ((stripTrailingZerosRev r).reverse[i]?).getD 0 = (r.reverse[i]?).getD 0) ∧
      (∀ hd tl, stripTrailingZerosRev r = hd :: tl → hd ≠ 0) := by
    intro r
    induction r with
    | nil => simp [stripTrailingZerosRev]
    | cons a tl ih =>
        by_cases ha : a = 0
        · subst ha
          refine ⟨fun i => ?_, fun hd tl' h => ih.2 hd tl' (by simpa [stripTrailingZerosRev] using h)⟩
          simp only [stripTrailingZerosRev, ↓reduceIte, ih.1 i, List.reverse_cons]
          by_cases hi : i < tl.reverse.length
          · rw [List.getElem?_append_left hi]
          · push Not at hi
            rw [List.getElem?_eq_none hi]
            by_cases hi' : i = tl.reverse.length
            · subst hi'; simp
            · have hlen : (tl.reverse ++ [0]).length ≤ i := by
                rw [List.length_append, List.length_singleton]; omega
              rw [List.getElem?_eq_none hlen]
        · refine ⟨fun i => by simp [stripTrailingZerosRev, ha], fun hd tl' h => ?_⟩
          simp only [stripTrailingZerosRev, ha, ↓reduceIte, List.cons.injEq] at h
          exact h.1 ▸ ha
  simpa [List.reverse_reverse] using hrev l.reverse

private lemma listToCanon_correct (l : List ℕ)
    (hnn : listToPoly l = 0 ∨ polyPos (listToPoly l)) :
    canonToPoly (listToCanon l) = listToPoly l := by
  have hspec := stripTrailingZerosRev_spec l
  unfold listToCanon
  cases hst : stripTrailingZerosRev l.reverse with
  | nil =>
      simp only [canonToPoly]
      ext i
      rw [listToPoly_coeff]
      have hi := hspec.1 i
      rw [hst] at hi
      simp [← hi, intOfNat]
  | cons hd tl =>
      have hhd_ne : hd ≠ 0 := hspec.2 hd tl hst
      have hcoeff_eq : ∀ i, (listToPoly l).coeff i =
          intOfNat (((tl.reverse ++ [hd])[i]?).getD 0) := by
        intro i
        rw [listToPoly_coeff, ← hspec.1 i, hst, List.reverse_cons]
      have hdeg_c : (listToPoly l).coeff tl.length = intOfNat hd := by
        rw [hcoeff_eq]; simp
      have hgt_zero : ∀ i, tl.length < i → (listToPoly l).coeff i = 0 := by
        intro i hi
        rw [hcoeff_eq]
        have hlen : (tl.reverse ++ [hd]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none hlen]; rfl
      have hhd_int_ne : intOfNat hd ≠ 0 := by
        intro h0
        have := natOfInt_intOfNat hd
        rw [h0] at this
        exact hhd_ne (by simpa [natOfInt] using this.symm)
      have hdeg : (listToPoly l).natDegree = tl.length := by
        apply le_antisymm
        · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; exact hgt_zero
        · apply Polynomial.le_natDegree_of_ne_zero; rw [hdeg_c]; exact hhd_int_ne
      have hlc : (listToPoly l).leadingCoeff = intOfNat hd := by
        rw [Polynomial.leadingCoeff, hdeg, hdeg_c]
      have hhd_pos : 0 < intOfNat hd := by
        rcases hnn with h0 | hpos
        · rw [h0, Polynomial.leadingCoeff_zero] at hlc
          exact False.elim (hhd_int_ne hlc.symm)
        · exact hlc ▸ hpos.2
      have hhd_even : hd % 2 = 0 ∧ 1 ≤ hd / 2 := by
        unfold intOfNat at hhd_pos
        split_ifs at hhd_pos with hm
        · exact ⟨hm, by omega⟩
        · omega
      have hnat_eq : natOfInt (((hd / 2 - 1 + 1 : ℕ) : ℤ)) = hd := by
        have h1 : hd / 2 - 1 + 1 = hd / 2 := by omega
        rw [h1]
        unfold natOfInt
        simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
        omega
      simp only [canonToPoly]
      ext i
      rw [listToPoly_coeff, hcoeff_eq, hnat_eq]

private def listAddZ (l₁ l₂ : List ℕ) : List ℕ :=
  (List.range (l₁.length + l₂.length)).map (fun i => zAdd ((l₁[i]?).getD 0) ((l₂[i]?).getD 0))

private def listMulZ (l₁ l₂ : List ℕ) : List ℕ :=
  (List.range (l₁.length + l₂.length)).map (fun k =>
    (List.range (k + 1)).foldl
      (fun acc i => zAdd acc (zMul ((l₁[i]?).getD 0) ((l₂[k - i]?).getD 0))) 0)

private lemma listToPoly_listAddZ (l₁ l₂ : List ℕ) :
    listToPoly (listAddZ l₁ l₂) = listToPoly l₁ + listToPoly l₂ := by
  ext i
  rw [listToPoly_coeff, Polynomial.coeff_add, listToPoly_coeff, listToPoly_coeff]
  unfold listAddZ
  by_cases hi : i < l₁.length + l₂.length
  · simp [hi, zAdd, intOfNat_natOfInt]
  · push Not at hi
    have h1 : l₁.length ≤ i := by omega
    have h2 : l₂.length ≤ i := by omega
    have hlen : ((List.range (l₁.length + l₂.length)).map
        (fun i => zAdd ((l₁[i]?).getD 0) ((l₂[i]?).getD 0))).length ≤ i := by simp; omega
    rw [List.getElem?_eq_none hlen, List.getElem?_eq_none h1, List.getElem?_eq_none h2]
    simp [intOfNat]

private lemma foldl_zAdd_eq_sum (f : ℕ → ℕ) (n : ℕ) :
    intOfNat ((List.range n).foldl (fun acc i => zAdd acc (f i)) 0) =
      ∑ i ∈ Finset.range n, intOfNat (f i) := by
  induction n with
  | zero => simp [intOfNat]
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, zAdd, intOfNat_natOfInt, ih]

private lemma listToPoly_listMulZ (l₁ l₂ : List ℕ) :
    listToPoly (listMulZ l₁ l₂) = listToPoly l₁ * listToPoly l₂ := by
  ext k
  rw [listToPoly_coeff, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (listToPoly l₁).coeff i * (listToPoly l₂).coeff j)]
  unfold listMulZ
  by_cases hk : k < l₁.length + l₂.length
  · simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
    rw [foldl_zAdd_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zMul, intOfNat_natOfInt, listToPoly_coeff, listToPoly_coeff]
  · push Not at hk
    have hlen : ((List.range (l₁.length + l₂.length)).map (fun k =>
        (List.range (k + 1)).foldl
          (fun acc i => zAdd acc (zMul ((l₁[i]?).getD 0) ((l₂[k - i]?).getD 0))) 0)).length ≤ k := by
      simp; omega
    rw [List.getElem?_eq_none hlen]
    simp only [Option.getD_none, intOfNat, Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [listToPoly_coeff, listToPoly_coeff]
    by_cases hi : i < l₁.length
    · have h2 : l₂.length ≤ k - i := by omega
      rw [List.getElem?_eq_none h2]
      simp [intOfNat]
    · push Not at hi
      rw [List.getElem?_eq_none hi]
      simp [intOfNat]

private lemma primrec_stripTrailingZerosRev : Primrec stripTrailingZerosRev := by
  have heq0 : PrimrecPred (fun p : List ℕ × ℕ × List ℕ × List ℕ => p.2.1 = 0) :=
    PrimrecRel.comp Primrec.eq (Primrec.fst.comp Primrec.snd) (Primrec.const 0)
  have hstep : Primrec₂ (fun (_ : List ℕ) (x : ℕ × List ℕ × List ℕ) =>
      if x.1 = 0 then x.2.2 else x.1 :: x.2.1) :=
    Primrec.ite heq0
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  refine (Primrec.list_rec Primrec.id (Primrec.const ([] : List ℕ)) hstep).of_eq fun l => ?_
  induction l with
  | nil => rfl
  | cons a tl ih =>
      change (if a = 0 then _ else a :: tl) = stripTrailingZerosRev (a :: tl)
      rw [stripTrailingZerosRev]
      split_ifs
      · exact ih
      · rfl

private lemma primrec_canonToList : Primrec canonToList := by
  have hstep : Primrec₂ (fun (_ : Option (ℕ × List ℕ)) (p : ℕ × List ℕ) =>
      p.2 ++ [2 * (p.1 + 1)]) :=
    Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))
        (Primrec.const ([] : List ℕ)))
  refine (Primrec.option_casesOn Primrec.id (Primrec.const ([] : List ℕ)) hstep).of_eq fun o => ?_
  cases o with
  | none => rfl
  | some p => rcases p with ⟨a, l⟩; rfl

private lemma primrec_listToCanon : Primrec listToCanon := by
  have hrev : Primrec (fun l : List ℕ => stripTrailingZerosRev l.reverse) :=
    primrec_stripTrailingZerosRev.comp Primrec.list_reverse
  have hstep : Primrec₂ (fun (_ : List ℕ) (x : ℕ × List ℕ) =>
      some (x.1 / 2 - 1, x.2.reverse)) :=
    Primrec.option_some.comp
      (Primrec.pair
        (Primrec.nat_sub.comp (Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2))
          (Primrec.const 1))
        (Primrec.list_reverse.comp (Primrec.snd.comp Primrec.snd)))
  refine (Primrec.list_casesOn hrev (Primrec.const (none : Option (ℕ × List ℕ))) hstep).of_eq fun l => ?_
  unfold listToCanon
  cases stripTrailingZerosRev l.reverse <;> rfl

private lemma primrec_getD0 : Primrec₂ (fun (l : List ℕ) (i : ℕ) => (l[i]?).getD 0) := by
  refine (Primrec.option_casesOn (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const (0 : ℕ)) (Primrec₂.right (α := List ℕ × ℕ) (β := ℕ))).of_eq fun p => ?_
  cases h : p.1[p.2]? <;> simp [h]

private lemma primrec_listAddZ : Primrec₂ listAddZ := by
  refine Primrec.list_map
    (Primrec.list_range.comp
      (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))) ?_
  exact primrec_zAdd.comp
    (primrec_getD0.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (primrec_getD0.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

private lemma primrec_listMulZ : Primrec₂ listMulZ := by
  have hfold : Primrec₂ (fun (p : (List ℕ × List ℕ) × ℕ) (q : ℕ × ℕ) =>
      zAdd q.1 (zMul ((p.1.1[q.2]?).getD 0) ((p.1.2[p.2 - q.2]?).getD 0))) :=
    primrec_zAdd.comp (Primrec.fst.comp Primrec.snd)
      (primrec_zMul.comp
        (primrec_getD0.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd))
        (primrec_getD0.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))))
  have hinner : Primrec₂ (fun (ps : List ℕ × List ℕ) (k : ℕ) =>
      (List.range (k + 1)).foldl
        (fun acc i => zAdd acc (zMul ((ps.1[i]?).getD 0) ((ps.2[k - i]?).getD 0))) (0 : ℕ)) :=
    Primrec.list_foldl
      (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const (1 : ℕ))))
      (Primrec.const (0 : ℕ)) hfold
  exact Primrec.list_map
    (Primrec.list_range.comp
      (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
    hinner

private lemma part3a_zpoly_separation :
    ∃ (R₁ : Type) (_ : CommRing R₁) (_ : LinearOrder R₁) (_ : IsStrictOrderedRing R₁),
      IsDiscretelyOrderedRing R₁ ∧ IsNonstandardRing R₁ ∧
      (∃ P : ArithPresentation, IsPrimrecPresentation P ∧ IsPresentationOf P R₁) ∧
      ¬ HasEuclideanDivNat R₁ ∧ ¬ SatisfiesIOpen R₁ := by
  let : LinearOrder (LeadPoly ℤ) := leadPolyLinearOrder ℤ
  let : IsStrictOrderedRing (LeadPoly ℤ) := leadPoly_strictOrdered ℤ
  have hdisc : IsDiscretelyOrderedRing (LeadPoly ℤ) := by
    intro p hp
    have hpos : polyPos p := by change polyPos (p - 0) at hp; simpa using hp
    by_cases hd0 : p.natDegree = 0
    · have hp_eq : p = Polynomial.C p.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hd0]
        exact Polynomial.eq_C_of_natDegree_eq_zero hd0
      have h1 : (1 : ℤ) ≤ p.leadingCoeff := by have := hpos.2; omega
      rcases eq_or_lt_of_le h1 with h1eq | h1lt
      · left; rw [hp_eq, ← h1eq, map_one]
      · right
        change polyPos (p - 1)
        rw [hp_eq]
        have hsub : Polynomial.C p.leadingCoeff - (1 : Polynomial ℤ) =
            Polynomial.C (p.leadingCoeff - 1) := by simp
        rw [hsub]
        refine ⟨Polynomial.C_ne_zero.mpr (by omega), ?_⟩
        rw [Polynomial.leadingCoeff_C]; omega
    · right
      change polyPos (p - 1)
      have hlt_deg : (1 : Polynomial ℤ).degree < p.degree := by
        rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hpos.1]
        exact_mod_cast Nat.pos_of_ne_zero hd0
      have hlc : (p - 1).leadingCoeff = p.leadingCoeff := by
        rw [sub_eq_add_neg, add_comm]
        exact Polynomial.leadingCoeff_add_of_degree_lt (by simpa using hlt_deg)
      refine ⟨?_, hlc ▸ hpos.2⟩
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hlc
      exact ne_of_gt hpos.2 hlc.symm
  have hnonstd : IsNonstandardRing (LeadPoly ℤ) := by
    refine ⟨Polynomial.X, fun n => ?_⟩
    change polyPos (Polynomial.X - Polynomial.C (n : ℤ))
    have hlt_deg : (-Polynomial.C (n : ℤ)).degree < (Polynomial.X : Polynomial ℤ).degree := by
      rw [Polynomial.degree_neg, Polynomial.degree_X]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hlc : (Polynomial.X - Polynomial.C (n : ℤ)).leadingCoeff = 1 := by
      rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt hlt_deg, Polynomial.leadingCoeff_X]
    refine ⟨?_, by rw [hlc]; decide⟩
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlc; omega
  have hno_div : ¬ HasEuclideanDivNat (LeadPoly ℤ) := by
    intro hdiv
    have hX0 : (0 : LeadPoly ℤ) ≤ Polynomial.X := Or.inr ⟨by simp, by simp⟩
    rcases hdiv Polynomial.X hX0 2 (by decide) with ⟨q, _, r, _, heq⟩
    have h1 := congr_arg (fun p : Polynomial ℤ => p.coeff 1) heq
    change (Polynomial.X : Polynomial ℤ).coeff 1 =
      ((Polynomial.C (2 : ℤ)) * q + Polynomial.C (r : ℤ)).coeff 1 at h1
    simp only [Polynomial.coeff_X_one, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_succ, add_zero] at h1
    omega
  have hno_iopen : ¬ SatisfiesIOpen (LeadPoly ℤ) :=
    fun hi => hno_div (part2_shepherdson_necessity (LeadPoly ℤ) hdisc hi).1
  -- Build primitive recursive presentation on ℕ
  let addM : ℕ → ℕ → ℕ := fun a b =>
    encodeCanon (listToCanon (listAddZ (canonToList (decodeCanon a)) (canonToList (decodeCanon b))))
  let mulM : ℕ → ℕ → ℕ := fun a b =>
    encodeCanon (listToCanon (listMulZ (canonToList (decodeCanon a)) (canonToList (decodeCanon b))))
  let P : ArithPresentation :=
    { addM := addM
      mulM := mulM
      ltM := fun a b => (canonToPoly (decodeCanon a) : LeadPoly ℤ) < canonToPoly (decodeCanon b)
      zeroM := 0
      oneM := encodeCanon (some (0, [])) }
  have hP_prim : IsPrimrecPresentation P := by
    refine ⟨?_, ?_⟩
    · exact primrec_encodeCanon.comp (primrec_listToCanon.comp
        (primrec_listAddZ.comp
          (primrec_canonToList.comp (primrec_decodeCanon.comp Primrec.fst))
          (primrec_canonToList.comp (primrec_decodeCanon.comp Primrec.snd))))
    · exact primrec_encodeCanon.comp (primrec_listToCanon.comp
        (primrec_listMulZ.comp
          (primrec_canonToList.comp (primrec_decodeCanon.comp Primrec.fst))
          (primrec_canonToList.comp (primrec_decodeCanon.comp Primrec.snd))))
  have hcanon_le : ∀ o, (0 : LeadPoly ℤ) ≤ canonToPoly o := fun o => by
    rcases canonToPoly_nonneg o with h0 | hp
    · exact Or.inl h0.symm
    · exact Or.inr (by simpa using hp)
  let e : ℕ ≃ {x : LeadPoly ℤ // 0 ≤ x} :=
    { toFun := fun n => ⟨canonToPoly (decodeCanon n), hcanon_le (decodeCanon n)⟩
      invFun := fun x => encodeCanon (polyToCanon x.1)
      left_inv := fun n => by
        simp only [polyToCanon_canonToPoly, encodeCanon_decodeCanon]
      right_inv := fun x => by
        apply Subtype.ext
        have hx : (x.1 : Polynomial ℤ) = 0 ∨ polyPos (x.1 : Polynomial ℤ) := by
          rcases x.2 with h0 | hpos
          · exact Or.inl h0.symm
          · right; simpa using hpos
        simp only [decodeCanon_encodeCanon, canonToPoly_polyToCanon x.1 hx] }
  have hP_pres : IsPresentationOf P (LeadPoly ℤ) := by
    refine ⟨e, ?_, ?_, ?_, ?_, fun a b => Iff.rfl⟩
    · rfl
    · simp [e, P, decodeCanon_encodeCanon, canonToPoly, listToPoly, intOfNat_natOfInt]
    · intro a b
      have ha := hcanon_le (decodeCanon a)
      have hb := hcanon_le (decodeCanon b)
      have hab : (canonToPoly (decodeCanon a) : Polynomial ℤ) + canonToPoly (decodeCanon b) = 0 ∨
          polyPos ((canonToPoly (decodeCanon a) : Polynomial ℤ) + canonToPoly (decodeCanon b)) := by
        have hsum : (0 : LeadPoly ℤ) ≤ (canonToPoly (decodeCanon a) : LeadPoly ℤ) +
            canonToPoly (decodeCanon b) := add_nonneg ha hb
        rcases hsum with h0 | hpos
        · exact Or.inl h0.symm
        · right; simpa using hpos
      change canonToPoly (decodeCanon (addM a b)) =
        canonToPoly (decodeCanon a) + canonToPoly (decodeCanon b)
      simp only [addM, decodeCanon_encodeCanon]
      rw [listToCanon_correct]
      · rw [listToPoly_listAddZ, canonToList_poly, canonToList_poly]
      · rw [listToPoly_listAddZ, canonToList_poly, canonToList_poly]; exact hab
    · intro a b
      have ha := hcanon_le (decodeCanon a)
      have hb := hcanon_le (decodeCanon b)
      have hab : (canonToPoly (decodeCanon a) : Polynomial ℤ) * canonToPoly (decodeCanon b) = 0 ∨
          polyPos ((canonToPoly (decodeCanon a) : Polynomial ℤ) * canonToPoly (decodeCanon b)) := by
        have hmul : (0 : LeadPoly ℤ) ≤ (canonToPoly (decodeCanon a) : LeadPoly ℤ) *
            canonToPoly (decodeCanon b) := mul_nonneg ha hb
        rcases hmul with h0 | hpos
        · exact Or.inl h0.symm
        · right; simpa using hpos
      change canonToPoly (decodeCanon (mulM a b)) =
        canonToPoly (decodeCanon a) * canonToPoly (decodeCanon b)
      simp only [mulM, decodeCanon_encodeCanon]
      rw [listToCanon_correct]
      · rw [listToPoly_listMulZ, canonToList_poly, canonToList_poly]
      · rw [listToPoly_listMulZ, canonToList_poly, canonToList_poly]; exact hab
  exact ⟨LeadPoly ℤ, inferInstance, inferInstance, inferInstance,
    hdisc, hnonstd, ⟨P, hP_prim, hP_pres⟩, hno_div, hno_iopen⟩

/-! ## Section 5: Part 3b — Nonstandard `ℤ + t ℚ[t]` (Euclidean Division Holds, `IOpen` Fails) -/

private def qIntSubring : Subring (LeadPoly ℚ) :=
  { carrier := {p : Polynomial ℚ | ∃ c : ℤ, p.coeff 0 = (c : ℚ)}
    mul_mem' := fun {a b} ⟨ca, ha⟩ ⟨cb, hb⟩ => ⟨ca * cb, by
      change (a * b).coeff 0 = ((ca * cb : ℤ) : ℚ)
      rw [Polynomial.mul_coeff_zero, ha, hb, Int.cast_mul]⟩
    one_mem' := ⟨1, by change (1 : Polynomial ℚ).coeff 0 = (1 : ℚ); simp⟩
    add_mem' := fun {a b} ⟨ca, ha⟩ ⟨cb, hb⟩ => ⟨ca + cb, by
      change (a + b).coeff 0 = ((ca + cb : ℤ) : ℚ)
      rw [Polynomial.coeff_add, ha, hb, Int.cast_add]⟩
    zero_mem' := ⟨0, by change (0 : Polynomial ℚ).coeff 0 = (0 : ℚ); simp⟩
    neg_mem' := fun {a} ⟨ca, ha⟩ => ⟨-ca, by
      change (-a).coeff 0 = ((-ca : ℤ) : ℚ)
      rw [Polynomial.coeff_neg, ha, Int.cast_neg]⟩ }

private lemma rat_sq_ne_two (a : ℚ) : a ^ 2 ≠ 2 := by
  intro h
  have hnum : (a.num : ℤ) ^ 2 = 2 * (a.den : ℤ) ^ 2 := by
    have hq : ((a.num : ℚ) / (a.den : ℚ)) ^ 2 = 2 := by
      rwa [Rat.num_div_den]
    have hden_ne : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hq' : (a.num : ℚ) ^ 2 = 2 * (a.den : ℚ) ^ 2 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hden_ne)] at hq
      exact hq
    exact_mod_cast hq'
  have heven_num : 2 ∣ a.num.natAbs := by
    have hnat : a.num.natAbs ^ 2 = 2 * a.den ^ 2 := by
      have h1 : ((a.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * a.den ^ 2 : ℕ) : ℤ) := by
        push_cast; rw [sq_abs]; exact hnum
      exact_mod_cast h1
    have hmod : a.num.natAbs % 2 = 0 := by
      have hsq : a.num.natAbs ^ 2 % 2 = 0 := by omega
      have hmul : (a.num.natAbs * a.num.natAbs) % 2 = 0 := by simpa [sq] using hsq
      rw [Nat.mul_mod] at hmul
      rcases Nat.mod_two_eq_zero_or_one a.num.natAbs with h0 | h1
      · exact h0
      · simp [h1] at hmul
    exact Nat.dvd_of_mod_eq_zero hmod
  rcases heven_num with ⟨k, hk⟩
  have hden_sq : a.den ^ 2 = 2 * k ^ 2 := by
    have hnat : a.num.natAbs ^ 2 = 2 * a.den ^ 2 := by
      have h1 : ((a.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * a.den ^ 2 : ℕ) : ℤ) := by
        push_cast; rw [sq_abs]; exact hnum
      exact_mod_cast h1
    rw [hk] at hnat
    linarith
  have heven_den : 2 ∣ a.den := by
    have hmod : a.den % 2 = 0 := by
      have hsq : a.den ^ 2 % 2 = 0 := by omega
      have hmul : (a.den * a.den) % 2 = 0 := by simpa [sq] using hsq
      rw [Nat.mul_mod] at hmul
      rcases Nat.mod_two_eq_zero_or_one a.den with h0 | h1
      · exact h0
      · simp [h1] at hmul
    exact Nat.dvd_of_mod_eq_zero hmod
  have hcop : Nat.Coprime a.num.natAbs a.den := a.reduced
  have hdvd1 : 2 ∣ Nat.gcd a.num.natAbs a.den := Nat.dvd_gcd ⟨k, hk⟩ heven_den
  rw [hcop] at hdvd1
  omega

private lemma part3b_qintpoly_separation :
    ∃ (R₂ : Type) (_ : CommRing R₂) (_ : LinearOrder R₂) (_ : IsStrictOrderedRing R₂),
      IsDiscretelyOrderedRing R₂ ∧ IsNonstandardRing R₂ ∧
      HasEuclideanDivNat R₂ ∧ ¬ SatisfiesIOpen R₂ := by
  let : LinearOrder (LeadPoly ℚ) := leadPolyLinearOrder ℚ
  let : IsStrictOrderedRing (LeadPoly ℚ) := leadPoly_strictOrdered ℚ
  let R₂ := qIntSubring
  have : IsStrictOrderedRing R₂ :=
    { add_le_add_left := fun a b hab c => add_le_add_left (α := LeadPoly ℚ) hab c.1
      zero_le_one := zero_le_one (α := LeadPoly ℚ)
      mul_lt_mul_of_pos_left := fun a ha b c hbc => mul_lt_mul_of_pos_left (α := LeadPoly ℚ) hbc ha
      mul_lt_mul_of_pos_right := fun a ha b c hbc => mul_lt_mul_of_pos_right (α := LeadPoly ℚ) hbc ha
      le_of_add_le_add_left := fun a b c hab => le_of_add_le_add_left (α := LeadPoly ℚ) (a := a.1) hab }
  have hdisc : IsDiscretelyOrderedRing R₂ := by
    intro x hx
    rcases x with ⟨p, ⟨c, hc⟩⟩
    have hpos : polyPos p := by change polyPos (p - 0) at hx; simpa using hx
    by_cases hd0 : p.natDegree = 0
    · have hp_eq : p = Polynomial.C (c : ℚ) := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc]
      have hlc : p.leadingCoeff = (c : ℚ) := by rw [hp_eq, Polynomial.leadingCoeff_C]
      have hc_pos : (0 : ℤ) < c := by
        have : (0 : ℚ) < (c : ℚ) := hlc ▸ hpos.2
        exact_mod_cast this
      have hc1 : 1 ≤ c := by omega
      rcases eq_or_lt_of_le hc1 with rfl | hcgt
      · left; exact hp_eq.symm.trans (by simp)
      · right
        change polyPos (p - 1)
        rw [hp_eq]
        have hsub : Polynomial.C (c : ℚ) - (1 : Polynomial ℚ) = Polynomial.C ((c : ℚ) - 1) := by simp
        rw [hsub]
        have hqpos : (0 : ℚ) < (c : ℚ) - 1 := by
          have : (1 : ℚ) < (c : ℚ) := by exact_mod_cast hcgt
          linarith
        exact ⟨Polynomial.C_ne_zero.mpr (ne_of_gt hqpos), by rw [Polynomial.leadingCoeff_C]; exact hqpos⟩
    · right
      change polyPos (p - 1)
      have hlt_deg : (1 : Polynomial ℚ).degree < p.degree := by
        rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hpos.1]
        exact_mod_cast Nat.pos_of_ne_zero hd0
      have hlc : (p - 1).leadingCoeff = p.leadingCoeff := by
        rw [sub_eq_add_neg, add_comm]
        exact Polynomial.leadingCoeff_add_of_degree_lt (by simpa using hlt_deg)
      refine ⟨?_, hlc ▸ hpos.2⟩
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hlc
      exact ne_of_gt hpos.2 hlc.symm
  let tVal : R₂ := ⟨Polynomial.X, ⟨0, by simp⟩⟩
  have hnonstd : IsNonstandardRing R₂ := by
    refine ⟨tVal, fun n => ?_⟩
    change polyPos (Polynomial.X - Polynomial.C (n : ℚ))
    have hlt_deg : (-Polynomial.C (n : ℚ)).degree < (Polynomial.X : Polynomial ℚ).degree := by
      rw [Polynomial.degree_neg, Polynomial.degree_X]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hlc : (Polynomial.X - Polynomial.C (n : ℚ)).leadingCoeff = 1 := by
      rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt hlt_deg, Polynomial.leadingCoeff_X]
    refine ⟨?_, by rw [hlc]; decide⟩
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlc; norm_num at hlc
  have heuc : HasEuclideanDivNat R₂ := by
    intro y hy d hd
    rcases y with ⟨p, ⟨c, hc⟩⟩
    let q0 : ℤ := c / (d : ℤ)
    let r0 : ℤ := c % (d : ℤ)
    have hr0_nn : 0 ≤ r0 := Int.emod_nonneg c (by omega)
    have hr0_lt : r0 < (d : ℤ) := Int.emod_lt_of_pos c (by omega)
    let r : ℕ := r0.toNat
    have hr_lt : r < d := by omega
    have hdiv_c : c = (d : ℤ) * q0 + (r : ℤ) := by
      have hr_eq : (r : ℤ) = r0 := Int.toNat_of_nonneg hr0_nn
      rw [hr_eq]; exact (Int.mul_ediv_add_emod c (d : ℤ)).symm
    let qp : Polynomial ℚ := Polynomial.C ((d : ℚ)⁻¹) * (p - Polynomial.C (r : ℚ))
    have hqp_c0 : qp.coeff 0 = (q0 : ℚ) := by
      simp only [qp, Polynomial.coeff_C_mul, Polynomial.coeff_sub, hc, Polynomial.coeff_C_zero]
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      have hc_eq : (c : ℚ) - (r : ℚ) = (d : ℚ) * (q0 : ℚ) := by
        have : (c : ℚ) = (d : ℚ) * (q0 : ℚ) + (r : ℚ) := by exact_mod_cast hdiv_c
        linarith
      rw [hc_eq, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
    let q : R₂ := ⟨qp, ⟨q0, hqp_c0⟩⟩
    have heq : (⟨p, ⟨c, hc⟩⟩ : R₂) = (d : R₂) * q + (r : R₂) := by
      apply Subtype.ext
      change p = Polynomial.C (d : ℚ) * qp + Polynomial.C (r : ℚ)
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      simp only [qp, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hd_ne, map_one, one_mul,
        sub_add_cancel]
    have hq_nn : (0 : R₂) ≤ q := by
      change (0 : LeadPoly ℚ) ≤ qp
      have hpr_nn : (0 : LeadPoly ℚ) ≤ p - Polynomial.C (r : ℚ) := by
        rcases hy with h0 | hpos
        · have hp0 : p = 0 := h0.symm
          have hc0 : c = 0 := by
            have : (0 : ℚ) = (c : ℚ) := by simpa [hp0] using hc
            exact_mod_cast this.symm
          have hr0 : r = 0 := by simp [r, r0, hc0]
          simp [hp0, hr0]
        · have hpos' : polyPos p := by simpa using hpos
          by_cases hd0 : p.natDegree = 0
          · have hp_eq : p = Polynomial.C (c : ℚ) := by
              rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc]
            have hlc : p.leadingCoeff = (c : ℚ) := by rw [hp_eq, Polynomial.leadingCoeff_C]
            have hc_pos : (0 : ℤ) < c := by
              have : (0 : ℚ) < (c : ℚ) := hlc ▸ hpos'.2
              exact_mod_cast this
            have hrc : (r : ℤ) ≤ c := by
              have hq0_nn : 0 ≤ q0 := Int.ediv_nonneg (le_of_lt hc_pos) (by omega)
              nlinarith
            rcases eq_or_lt_of_le hrc with heqc | hltc
            · left; rw [hp_eq, ← heqc]; simp
            · right
              change polyPos (p - Polynomial.C (r : ℚ) - 0)
              rw [sub_zero, hp_eq, ← map_sub]
              have hqpos : (0 : ℚ) < (c : ℚ) - (r : ℚ) := by
                have : (r : ℚ) < (c : ℚ) := by exact_mod_cast hltc
                linarith
              exact ⟨Polynomial.C_ne_zero.mpr (ne_of_gt hqpos),
                by rw [Polynomial.leadingCoeff_C]; exact hqpos⟩
          · right
            change polyPos (p - Polynomial.C (r : ℚ) - 0)
            rw [sub_zero]
            have hlt_deg : (-Polynomial.C (r : ℚ)).degree < p.degree := by
              rw [Polynomial.degree_neg, Polynomial.degree_eq_natDegree hpos'.1]
              exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.pos_of_ne_zero hd0)
            have hlc : (p - Polynomial.C (r : ℚ)).leadingCoeff = p.leadingCoeff := by
              rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt hlt_deg]
            refine ⟨?_, hlc ▸ hpos'.2⟩
            intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlc
            exact ne_of_gt hpos'.2 hlc.symm
      have hdinv_nn : (0 : LeadPoly ℚ) ≤ Polynomial.C ((d : ℚ)⁻¹) := by
        right
        change polyPos (Polynomial.C ((d : ℚ)⁻¹) - 0)
        rw [sub_zero]
        have hpos : (0 : ℚ) < (d : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hd)
        exact ⟨Polynomial.C_ne_zero.mpr (ne_of_gt hpos), by rw [Polynomial.leadingCoeff_C]; exact hpos⟩
      exact mul_nonneg hdinv_nn hpr_nn
    exact ⟨q, hq_nn, r, hr_lt, heq⟩
  have hno_iopen : ¬ SatisfiesIOpen R₂ := by
    intro hiopen
    have hbr := (part2_shepherdson_necessity R₂ hdisc hiopen).2
    let P : Polynomial R₂ := Polynomial.X ^ 2 - Polynomial.C (2 * tVal ^ 2)
    have hP0 : P.eval 0 ≤ 0 := by
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      have ht2 : (0 : R₂) ≤ 2 * tVal ^ 2 := by positivity
      linarith
    have hP2t : 0 < P.eval (2 * tVal) := by
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      have hrew : (2 * tVal) ^ 2 - 2 * tVal ^ 2 = 2 * tVal ^ 2 := by ring
      rw [hrew]
      change polyPos ((2 : Polynomial ℚ) * Polynomial.X ^ 2 - 0)
      rw [sub_zero]
      refine ⟨?_, ?_⟩
      · intro h0
        have := congr_arg (fun f : Polynomial ℚ => f.coeff 2) h0
        simp at this
      · have hlc : ((2 : Polynomial ℚ) * Polynomial.X ^ 2).leadingCoeff = 2 := by
          have h2 : (2 : Polynomial ℚ) = Polynomial.C 2 := rfl
          rw [Polynomial.leadingCoeff_mul, h2, Polynomial.leadingCoeff_C,
            Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_X]
          norm_num
        rw [hlc]; norm_num
    have h2t_nn : (0 : R₂) ≤ 2 * tVal := by
      have ht_nn : (0 : R₂) ≤ tVal := by
        right; change polyPos (Polynomial.X - 0); rw [sub_zero]; exact ⟨Polynomial.X_ne_zero, by simp⟩
      linarith
    rcases hbr P 0 (2 * tVal) (le_refl 0) h2t_nn hP0 hP2t with ⟨r, hr0, _, hle, hgt⟩
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hle hgt
    -- r^2 ≤ 2 t^2 < (r + 1)^2 in Q[t] forces r = a*t + ... with a^2 = 2, contradicting rat_sq_ne_two
    rcases r with ⟨f, ⟨cf, hcf⟩⟩
    have hleQ : (f : LeadPoly ℚ) ^ 2 ≤ (2 : Polynomial ℚ) * Polynomial.X ^ 2 := by
      have : (⟨f, ⟨cf, hcf⟩⟩ : R₂) ^ 2 ≤ 2 * tVal ^ 2 := by linarith
      exact this
    have hgtQ : ((2 : Polynomial ℚ) * Polynomial.X ^ 2 : LeadPoly ℚ) < ((f + 1 : Polynomial ℚ) : LeadPoly ℚ) ^ 2 := by
      have : 2 * tVal ^ 2 < (⟨f, ⟨cf, hcf⟩⟩ + 1 : R₂) ^ 2 := by linarith
      exact this
    have hdeg1 : f.natDegree = 1 := by
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · have hd0 : f.natDegree = 0 := Nat.lt_one_iff.mp hlt1
        have hf1_deg : ((f + 1) ^ 2).natDegree = 0 := by
          have h1 : (f + 1).natDegree ≤ 0 := (Polynomial.natDegree_add_le f 1).trans (by simp [hd0])
          exact Nat.eq_zero_of_le_zero ((Polynomial.natDegree_pow_le).trans (by omega))
        have hlt_deg : ((f + 1) ^ 2).degree < ((2 : Polynomial ℚ) * Polynomial.X ^ 2).degree := by
          have h2deg : ((2 : Polynomial ℚ) * Polynomial.X ^ 2).degree = 2 := by
            rw [Polynomial.degree_mul, Polynomial.degree_pow, Polynomial.degree_X]
            have : (2 : Polynomial ℚ) = Polynomial.C 2 := rfl
            rw [this, Polynomial.degree_C (by norm_num)]; rfl
          rw [h2deg]
          by_cases hz : (f + 1) ^ 2 = 0
          · rw [hz, Polynomial.degree_zero]; exact WithBot.bot_lt_coe 2
          · rw [Polynomial.degree_eq_natDegree hz, hf1_deg]; exact WithBot.coe_lt_coe.mpr (by decide)
        have h2pos : polyPos ((2 : Polynomial ℚ) * Polynomial.X ^ 2 - (f + 1) ^ 2) := by
          have hlc : ((2 : Polynomial ℚ) * Polynomial.X ^ 2 - (f + 1) ^ 2).leadingCoeff = 2 := by
            have h2 : (2 : Polynomial ℚ) = Polynomial.C 2 := rfl
            rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt (by simpa using hlt_deg),
              Polynomial.leadingCoeff_mul, h2, Polynomial.leadingCoeff_C,
              Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_X]
            norm_num
          refine ⟨?_, by rw [hlc]; norm_num⟩
          intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlc; norm_num at hlc
        have hle' : ((f + 1 : Polynomial ℚ) : LeadPoly ℚ) ^ 2 ≤ (2 : Polynomial ℚ) * Polynomial.X ^ 2 :=
          Or.inr h2pos
        exact not_lt_of_ge hle' hgtQ
      · have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hgt1; omega
        have hf2_deg : (f ^ 2).natDegree = 2 * f.natDegree := by
          rw [Polynomial.natDegree_pow]
        have hlt_deg : ((2 : Polynomial ℚ) * Polynomial.X ^ 2).degree < (f ^ 2).degree := by
          have h2deg : ((2 : Polynomial ℚ) * Polynomial.X ^ 2).degree = 2 := by
            rw [Polynomial.degree_mul, Polynomial.degree_pow, Polynomial.degree_X]
            have : (2 : Polynomial ℚ) = Polynomial.C 2 := rfl
            rw [this, Polynomial.degree_C (by norm_num)]; rfl
          rw [h2deg, Polynomial.degree_eq_natDegree (pow_ne_zero 2 hf_ne), hf2_deg]
          exact WithBot.coe_lt_coe.mpr (show 2 < 2 * f.natDegree by omega)
        have hlc : (f ^ 2 - (2 : Polynomial ℚ) * Polynomial.X ^ 2).leadingCoeff = f.leadingCoeff ^ 2 := by
          rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt (by simpa using hlt_deg),
            Polynomial.leadingCoeff_pow]
        have hlc_pos : 0 < f.leadingCoeff ^ 2 :=
          sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
        have hgt' : ((2 : Polynomial ℚ) * Polynomial.X ^ 2 : LeadPoly ℚ) < (f : LeadPoly ℚ) ^ 2 := by
          change polyPos (f ^ 2 - (2 : Polynomial ℚ) * Polynomial.X ^ 2)
          refine ⟨?_, hlc ▸ hlc_pos⟩
          intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlc; linarith
        exact not_lt_of_ge hleQ hgt'
    -- Now f.natDegree = 1, so leading coeff a = f.leadingCoeff satisfies a^2 = 2
    have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg1; omega
    let a : ℚ := f.leadingCoeff
    have hcoeff2_f2 : (f ^ 2).coeff 2 = a ^ 2 := by
      have hdeg2 : (f ^ 2).natDegree = 2 := by rw [Polynomial.natDegree_pow, hdeg1]
      calc (f ^ 2).coeff 2 = (f ^ 2).coeff (f ^ 2).natDegree := by rw [hdeg2]
        _ = a ^ 2 := Polynomial.leadingCoeff_pow f 2
    have hcoeff2_f12 : ((f + 1) ^ 2).coeff 2 = a ^ 2 := by
      have h1deg : (f + 1).natDegree = 1 := by
        have hlt1 : (1 : Polynomial ℚ).degree < f.degree := by
          rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hf_ne, hdeg1]; decide
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp [hdeg1]), hdeg1]
      have h1lc : (f + 1).leadingCoeff = a := by
        have hlt1 : (1 : Polynomial ℚ).degree < f.degree := by
          rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hf_ne, hdeg1]; decide
        rw [add_comm]
        exact Polynomial.leadingCoeff_add_of_degree_lt hlt1
      have hdeg2 : ((f + 1) ^ 2).natDegree = 2 := by rw [Polynomial.natDegree_pow, h1deg]
      calc ((f + 1) ^ 2).coeff 2 = ((f + 1) ^ 2).coeff ((f + 1) ^ 2).natDegree := by rw [hdeg2]
        _ = a ^ 2 := (Polynomial.leadingCoeff_pow (f + 1) 2).trans (by rw [h1lc])
    have hdeg_le2_f2 : (f ^ 2).natDegree ≤ 2 := by rw [Polynomial.natDegree_pow, hdeg1]
    have hdeg_le2_f12 : ((f + 1) ^ 2).natDegree ≤ 2 := by
      have h1deg : (f + 1).natDegree ≤ 1 := (Polynomial.natDegree_add_le f 1).trans (by simp [hdeg1])
      exact (Polynomial.natDegree_pow_le).trans (by omega)
    have hdeg_le2_2X2 : ((2 : Polynomial ℚ) * Polynomial.X ^ 2).natDegree ≤ 2 := by
      exact (Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_pow])
    have ha2_le : a ^ 2 ≤ 2 := by
      by_contra hgt2
      push Not at hgt2
      let d := f ^ 2 - (2 : Polynomial ℚ) * Polynomial.X ^ 2
      have hd_le : d.natDegree ≤ 2 := Polynomial.natDegree_sub_le _ _ |>.trans (max_le hdeg_le2_f2 hdeg_le2_2X2)
      have hd_c2 : d.coeff 2 = a ^ 2 - 2 := by
        simp [d, hcoeff2_f2]
      have hd_eq2 : d.natDegree = 2 :=
        le_antisymm hd_le (Polynomial.le_natDegree_of_ne_zero (by rw [hd_c2]; linarith))
      have hd_pos : polyPos d := by
        refine ⟨?_, ?_⟩
        · intro h0; rw [h0, Polynomial.coeff_zero] at hd_c2; linarith
        · rw [Polynomial.leadingCoeff, hd_eq2, hd_c2]; linarith
      exact not_lt_of_ge hleQ hd_pos
    have h2_le_a2 : 2 ≤ a ^ 2 := by
      by_contra hlt2
      push Not at hlt2
      let d := (2 : Polynomial ℚ) * Polynomial.X ^ 2 - (f + 1) ^ 2
      have hd_le : d.natDegree ≤ 2 := Polynomial.natDegree_sub_le _ _ |>.trans (max_le hdeg_le2_2X2 hdeg_le2_f12)
      have hd_c2 : d.coeff 2 = 2 - a ^ 2 := by
        simp [d, hcoeff2_f12]
      have hd_eq2 : d.natDegree = 2 :=
        le_antisymm hd_le (Polynomial.le_natDegree_of_ne_zero (by rw [hd_c2]; linarith))
      have hd_pos : polyPos d := by
        refine ⟨?_, ?_⟩
        · intro h0; rw [h0, Polynomial.coeff_zero] at hd_c2; linarith
        · rw [Polynomial.leadingCoeff, hd_eq2, hd_c2]; linarith
      exact not_lt_of_ge (Or.inr hd_pos) hgtQ
    exact rat_sq_ne_two a (le_antisymm ha2_le h2_le_a2)
  exact ⟨R₂, inferInstance, inferInstance, inferInstance, hdisc, hnonstd, heuc, hno_iopen⟩

/-! ## Section 6: Part 4 — Feasible Standard Presentation and Transport Invariance -/

private lemma lt_two_pow_bitLen (n : ℕ) : n < 2 ^ bitLen n := by
  unfold bitLen
  by_cases h0 : n = 0
  · subst h0; decide
  · exact Nat.lt_log2_self

private lemma bitLen_le_of_lt_two_pow {n k : ℕ} (hk : 1 ≤ k) (h : n < 2 ^ k) : bitLen n ≤ k := by
  unfold bitLen
  by_cases h0 : n = 0
  · subst h0; simpa using hk
  · have hlt : Nat.log2 n < k := by
      by_contra hge
      push Not at hge
      have h1 : 2 ^ k ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by decide) hge
      have h2 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le h0
      omega
    omega

private lemma bitLen_add_le (a b : ℕ) : bitLen (a + b) ≤ bitLen a + bitLen b + 1 := by
  have ha := lt_two_pow_bitLen a
  have hb := lt_two_pow_bitLen b
  have h1 : 2 ^ bitLen a ≤ 2 ^ (bitLen a + bitLen b) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have h2 : 2 ^ bitLen b ≤ 2 ^ (bitLen a + bitLen b) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  have hsum : a + b < 2 ^ (bitLen a + bitLen b + 1) := by
    rw [pow_succ]; omega
  exact bitLen_le_of_lt_two_pow (by omega) hsum

private lemma bitLen_mul_le (a b : ℕ) : bitLen (a * b) ≤ bitLen a + bitLen b + 1 := by
  have ha := lt_two_pow_bitLen a
  have hb := lt_two_pow_bitLen b
  have hmul : a * b < 2 ^ (bitLen a + bitLen b) := by
    rw [pow_add]
    exact Nat.mul_lt_mul'' ha hb
  have hmul' : a * b < 2 ^ (bitLen a + bitLen b + 1) :=
    lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  exact bitLen_le_of_lt_two_pow (by omega) hmul'

private lemma part4a_standard_feasible :
    ∃ P : ArithPresentation, IsFeasiblePresentation P ∧ IsPresentationOf P ℤ := by
  let P : ArithPresentation := ⟨(· + ·), (· * ·), (· < ·), 0, 1⟩
  have hfeas : IsFeasiblePresentation P := by
    refine ⟨⟨Primrec.nat_add, Primrec.nat_mul⟩, 1, 1, fun a b => ?_⟩
    simp only [one_mul, pow_one]
    exact ⟨bitLen_add_le a b, bitLen_mul_le a b⟩
  let e : ℕ ≃ {x : ℤ // 0 ≤ x} :=
    { toFun := fun n => ⟨(n : ℤ), Int.natCast_nonneg n⟩
      invFun := fun x => x.1.toNat
      left_inv := fun n => Int.toNat_natCast n
      right_inv := fun x => Subtype.ext (Int.toNat_of_nonneg x.2) }
  have hpres : IsPresentationOf P ℤ :=
    ⟨e, rfl, rfl, fun a b => by simp [e, P], fun a b => by simp [e, P], fun a b => by simp [e, P]⟩
  exact ⟨P, hfeas, hpres⟩

private lemma transport_pres {R : Type} [CommRing R] [LinearOrder R]
    (P : ArithPresentation) (f : ℕ ≃ ℕ) (hpres : IsPresentationOf P R) :
    IsPresentationOf (transportPresentation P f) R := by
  rcases hpres with ⟨e, h0, h1, hadd, hmul, hlt⟩
  refine ⟨f.symm.trans e, ?_, ?_, ?_, ?_, ?_⟩
  · simp [transportPresentation, h0]
  · simp [transportPresentation, h1]
  · intro a b; simp [transportPresentation, hadd]
  · intro a b; simp [transportPresentation, hmul]
  · intro a b; simp [transportPresentation, hlt]

private lemma poly_compose_bound {c₁ d₁ c₂ d₂ : ℕ}
    {f g : ℕ → ℕ} {op : ℕ → ℕ → ℕ}
    (hf : ∀ n, bitLen (f n) ≤ c₁ * (bitLen n + 1) ^ d₁)
    (hg : ∀ n, bitLen (g n) ≤ c₁ * (bitLen n + 1) ^ d₁)
    (hop : ∀ a b, bitLen (op a b) ≤ c₂ * (bitLen a + bitLen b + 1) ^ d₂) :
    ∀ a b, bitLen (f (op (g a) (g b))) ≤
      (c₁ * (c₂ * (2 * c₁ + 1) ^ d₂ + 1) ^ d₁) *
        (bitLen a + bitLen b + 1) ^ (d₁ * d₂ * d₁) := by
  intro a b
  set M := bitLen a + bitLen b + 1
  have hM1 : 1 ≤ M := by omega
  have haM : bitLen a + 1 ≤ M := by omega
  have hbM : bitLen b + 1 ≤ M := by omega
  have hga : bitLen (g a) ≤ c₁ * M ^ d₁ :=
    (hg a).trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left haM d₁))
  have hgb : bitLen (g b) ≤ c₁ * M ^ d₁ :=
    (hg b).trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hbM d₁))
  have h1M : 1 ≤ M ^ d₁ := Nat.one_le_pow d₁ M hM1
  have hsum : bitLen (g a) + bitLen (g b) + 1 ≤ (2 * c₁ + 1) * M ^ d₁ := by
    calc bitLen (g a) + bitLen (g b) + 1
        ≤ c₁ * M ^ d₁ + c₁ * M ^ d₁ + M ^ d₁ := add_le_add (add_le_add hga hgb) h1M
      _ = (2 * c₁ + 1) * M ^ d₁ := by ring
  have hop_bd : bitLen (op (g a) (g b)) ≤ (c₂ * (2 * c₁ + 1) ^ d₂) * M ^ (d₁ * d₂) := by
    calc bitLen (op (g a) (g b))
        ≤ c₂ * (bitLen (g a) + bitLen (g b) + 1) ^ d₂ := hop (g a) (g b)
      _ ≤ c₂ * ((2 * c₁ + 1) * M ^ d₁) ^ d₂ :=
            Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hsum d₂)
      _ = (c₂ * (2 * c₁ + 1) ^ d₂) * M ^ (d₁ * d₂) := by
            rw [mul_pow, ← pow_mul, ← mul_assoc]
  have h1M2 : 1 ≤ M ^ (d₁ * d₂) := Nat.one_le_pow (d₁ * d₂) M hM1
  have hop_bd1 : bitLen (op (g a) (g b)) + 1 ≤ (c₂ * (2 * c₁ + 1) ^ d₂ + 1) * M ^ (d₁ * d₂) := by
    calc bitLen (op (g a) (g b)) + 1
        ≤ (c₂ * (2 * c₁ + 1) ^ d₂) * M ^ (d₁ * d₂) + M ^ (d₁ * d₂) := add_le_add hop_bd h1M2
      _ = (c₂ * (2 * c₁ + 1) ^ d₂ + 1) * M ^ (d₁ * d₂) := by ring
  calc bitLen (f (op (g a) (g b)))
      ≤ c₁ * (bitLen (op (g a) (g b)) + 1) ^ d₁ := hf _
    _ ≤ c₁ * ((c₂ * (2 * c₁ + 1) ^ d₂ + 1) * M ^ (d₁ * d₂)) ^ d₁ :=
          Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hop_bd1 d₁)
    _ = (c₁ * (c₂ * (2 * c₁ + 1) ^ d₂ + 1) ^ d₁) * M ^ (d₁ * d₂ * d₁) := by
          rw [mul_pow, ← pow_mul, ← mul_assoc]

private lemma part4b_transport_invariance
    (R : Type) [CommRing R] [LinearOrder R] (P : ArithPresentation) (f : ℕ ≃ ℕ)
    (hpres : IsPresentationOf P R) (hf : Primrec f) (hfs : Primrec f.symm) :
    (IsPrimrecPresentation P →
      IsPrimrecPresentation (transportPresentation P f) ∧
      IsPresentationOf (transportPresentation P f) R) ∧
    (IsFeasiblePresentation P →
      (∃ c d : ℕ, ∀ n : ℕ,
        bitLen (f n) ≤ c * (bitLen n + 1) ^ d ∧
        bitLen (f.symm n) ≤ c * (bitLen n + 1) ^ d) →
      IsFeasiblePresentation (transportPresentation P f) ∧
      IsPresentationOf (transportPresentation P f) R) := by
  have htr := transport_pres P f hpres
  have hprim : IsPrimrecPresentation P → IsPrimrecPresentation (transportPresentation P f) := by
    rintro ⟨ha, hm⟩
    exact ⟨hf.comp (ha.comp (hfs.comp Primrec.fst) (hfs.comp Primrec.snd)),
      hf.comp (hm.comp (hfs.comp Primrec.fst) (hfs.comp Primrec.snd))⟩
  refine ⟨fun hp => ⟨hprim hp, htr⟩, fun hfeas hpoly => ⟨⟨hprim hfeas.1, ?_⟩, htr⟩⟩
  rcases hfeas.2 with ⟨c₂, d₂, hPbd⟩
  rcases hpoly with ⟨c₁, d₁, hfbd⟩
  refine ⟨c₁ * (c₂ * (2 * c₁ + 1) ^ d₂ + 1) ^ d₁, d₁ * d₂ * d₁, fun a b => ⟨?_, ?_⟩⟩
  · exact poly_compose_bound (fun n => (hfbd n).1) (fun n => (hfbd n).2)
      (fun x y => (hPbd x y).1) a b
  · exact poly_compose_bound (fun n => (hfbd n).1) (fun n => (hfbd n).2)
      (fun x y => (hPbd x y).2) a b

end OMA.S_mo_315615

theorem OMA.solution : type_of% @OMA.S_mo_315615.main :=
  ⟨fun R K _ _ _ _ _ _ ι hdisc hivp hint =>
      OMA.S_mo_315615.part1_shepherdson_sufficiency R K ι hdisc hivp hint,
   fun R _ _ _ hdisc hiopen =>
      OMA.S_mo_315615.part2_shepherdson_necessity R hdisc hiopen,
   ⟨OMA.S_mo_315615.part3a_zpoly_separation, OMA.S_mo_315615.part3b_qintpoly_separation⟩,
   ⟨OMA.S_mo_315615.part4a_standard_feasible,
    fun R _ _ P f hpres hf hfs => OMA.S_mo_315615.part4b_transport_invariance R P f hpres hf hfs⟩⟩
