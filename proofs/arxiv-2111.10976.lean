import OMAStatements.S_arxiv_2111_10976
import Mathlib

-- Assembled from the merged reduction arxiv-2111.10976.R1 (@artnoage), its merged H2,
-- and the H1 proof of @longvvy (PR #302245).

open scoped BigOperators

namespace OMA.R_arxiv_2111_10976_R1

open OMA.S_arxiv_2111_10976

/-- Open core (`C_1` to `C_1'` for mixed-degree systems over non-algebraically-closed fields):
over any non-algebraically-closed quasi-algebraically closed field `F`, any system of `k`
homogeneous forms of positive degrees `e i` in `m > ∑ i, e i` variables has a nontrivial
common zero. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F], QuasiAlgebraicallyClosed F → ¬ IsAlgClosed F →
    ∀ (m k : ℕ) (f : Fin k → MvPolynomial (Fin m) F) (e : Fin k → ℕ),
      (∀ i, 0 < e i) → (∀ i, (f i).IsHomogeneous (e i)) →
      (∑ i : Fin k, e i) < m →
      ∃ x : Fin m → F, x ≠ 0 ∧ ∀ i : Fin k, MvPolynomial.eval x (f i) = 0

/-- Algebraically closed case: over any algebraically closed field `F`, any system of `k`
homogeneous forms of positive degrees `e i` in `m > k` variables has a nontrivial
common zero. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F], IsAlgClosed F →
    ∀ (m k : ℕ) (f : Fin k → MvPolynomial (Fin m) F) (e : Fin k → ℕ),
      (∀ i, 0 < e i) → (∀ i, (f i).IsHomogeneous (e i)) →
      k < m →
      ∃ x : Fin m → F, x ≠ 0 ∧ ∀ i : Fin k, MvPolynomial.eval x (f i) = 0

section CountableSubfield

universe u

private lemma countable_subfield_closure {F : Type u} [Field F] {S : Set F} (hS : S.Countable) :
    (Subfield.closure S : Set F).Countable := by
  let step : Set F → Set F := fun A =>
    A ∪ ((fun p : F × F => p.1 + p.2) '' (A ×ˢ A)) ∪
        ((fun a : F => -a) '' A) ∪
        ((fun p : F × F => p.1 * p.2) '' (A ×ˢ A)) ∪
        ((fun a : F => a⁻¹) '' A)
  let T : ℕ → Set F := Nat.rec (S ∪ {0, 1}) (fun _ A => step A)
  have hT_mono : Monotone T := by
    refine monotone_nat_of_le_succ fun n => ?_
    intro x hx
    exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have hT_count : ∀ n, (T n).Countable := by
    intro n
    induction n with
    | zero =>
      exact hS.union ((Set.countable_singleton 0).union (Set.countable_singleton 1))
    | succ n ih =>
      have hprod : (T n ×ˢ T n).Countable := ih.prod ih
      exact (((ih.union (hprod.image _)).union (ih.image _)).union (hprod.image _)).union
        (ih.image _)
  let U : Subfield F :=
    { carrier := ⋃ n, T n
      zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inr rfl)⟩
      add_mem' := by
        rintro a b ha hb
        obtain ⟨na, hna⟩ := Set.mem_iUnion.mp ha
        obtain ⟨nb, hnb⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max na nb + 1, ?_⟩
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(a, b),
          ⟨hT_mono (le_max_left _ _) hna, hT_mono (le_max_right _ _) hnb⟩, rfl⟩)))
      neg_mem' := by
        rintro a ha
        obtain ⟨na, hna⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨na + 1, Or.inl (Or.inl (Or.inr ⟨a, hna, rfl⟩))⟩
      mul_mem' := by
        rintro a b ha hb
        obtain ⟨na, hna⟩ := Set.mem_iUnion.mp ha
        obtain ⟨nb, hnb⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max na nb + 1, ?_⟩
        exact Or.inl (Or.inr ⟨(a, b),
          ⟨hT_mono (le_max_left _ _) hna, hT_mono (le_max_right _ _) hnb⟩, rfl⟩)
      inv_mem' := by
        rintro a ha
        obtain ⟨na, hna⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨na + 1, Or.inr ⟨a, hna, rfl⟩⟩ }
  have hsub : Subfield.closure S ≤ U := by
    rw [Subfield.closure_le]
    intro x hx
    exact Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
  exact (Set.countable_iUnion hT_count).mono hsub

private lemma countable_mvPolynomial_subfield {F : Type u} [Field F] (L : Subfield F)
    (hL : (L : Set F).Countable) (m : ℕ) : Countable (MvPolynomial (Fin m) L) := by
  classical
  have : Countable L := Set.Countable.to_subtype hL
  let enc : MvPolynomial (Fin m) L → Finset ((Fin m → ℕ) × L) := fun p =>
    p.support.image fun c => (fun i => c i, p.coeff c)
  have henc : Function.Injective enc := by
    intro p q hpq
    apply MvPolynomial.ext
    intro c
    by_cases hp : c ∈ p.support
    · have hmem : (fun i => c i, p.coeff c) ∈ enc p := Finset.mem_image_of_mem _ hp
      rw [hpq] at hmem
      obtain ⟨c', _, hc'⟩ := Finset.mem_image.mp hmem
      have hcc : c' = c := by
        ext i
        exact congrFun (Prod.mk.inj hc').1 i
      have h2 := (Prod.mk.inj hc').2.symm
      rwa [hcc] at h2
    · rw [MvPolynomial.notMem_support_iff.mp hp]
      by_contra hq0
      have hq : c ∈ q.support := MvPolynomial.mem_support_iff.mpr (Ne.symm hq0)
      have hmem : (fun i => c i, q.coeff c) ∈ enc q := Finset.mem_image_of_mem _ hq
      rw [← hpq] at hmem
      obtain ⟨c', hc'p, hc'⟩ := Finset.mem_image.mp hmem
      have hcc : c' = c := by
        ext i
        exact congrFun (Prod.mk.inj hc').1 i
      exact hp (hcc ▸ hc'p)
  exact henc.countable

private lemma exists_countable_qac_subfield {F : Type u} [Field F]
    (hC1 : QuasiAlgebraicallyClosed F) {S : Set F} (hS : S.Countable) :
    ∃ (K : Subfield F), S ⊆ (K : Set F) ∧ (K : Set F).Countable ∧
      QuasiAlgebraicallyClosed K := by
  classical
  let witnessSet : ∀ (L : Subfield F), Set F := fun L =>
    (L : Set F) ∪
      ⋃ (m : ℕ) (e : ℕ) (P : MvPolynomial (Fin m) L),
        if h : 0 < e ∧ e < m ∧ (MvPolynomial.map L.subtype P).IsHomogeneous e then
          Set.range (hC1 m e h.1 h.2.1 (MvPolynomial.map L.subtype P) h.2.2).choose
        else ∅
  have hwitness_count : ∀ (L : Subfield F), (L : Set F).Countable → (witnessSet L).Countable := by
    intro L hL
    refine hL.union ?_
    refine Set.countable_iUnion fun m => Set.countable_iUnion fun e => ?_
    have : Countable (MvPolynomial (Fin m) L) := countable_mvPolynomial_subfield L hL m
    refine Set.countable_iUnion fun P => ?_
    split_ifs
    · exact Set.countable_range _
    · exact Set.countable_empty
  obtain ⟨K, hK0, hKs⟩ : ∃ K : ℕ → Subfield F,
      K 0 = Subfield.closure S ∧ ∀ n, K (n + 1) = Subfield.closure (witnessSet (K n)) :=
    ⟨Nat.rec (Subfield.closure S) (fun _ L => Subfield.closure (witnessSet L)), rfl, fun _ => rfl⟩
  have hK_mono : Monotone K := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [hKs]
    intro x hx
    exact Subfield.subset_closure (Or.inl hx)
  have hK_count : ∀ t, Set.Countable (SetLike.coe (K t)) := by
    intro t
    induction t with
    | zero =>
      rw [hK0]
      exact countable_subfield_closure hS
    | succ t ih =>
      rw [hKs]
      exact countable_subfield_closure (hwitness_count (K t) ih)
  let Kinf : Subfield F := ⨆ t : ℕ, K t
  have hKinf_coe : (Kinf : Set F) = ⋃ t : ℕ, SetLike.coe (K t) := by
    ext x
    simp only [Kinf, SetLike.mem_coe, Subfield.mem_iSup_of_directed hK_mono.directed_le,
      Set.mem_iUnion]
  have hSK : S ⊆ (Kinf : Set F) := by
    intro x hx
    rw [hKinf_coe]
    exact Set.mem_iUnion.mpr ⟨0, by rw [hK0]; exact Subfield.subset_closure hx⟩
  have hKinf_count : (Kinf : Set F).Countable := by
    rw [hKinf_coe]
    exact Set.countable_iUnion hK_count
  have hKinf_qac : QuasiAlgebraicallyClosed Kinf := by
    intro m e he hem P hP
    have hmem : ∀ c ∈ P.support, ∃ t : ℕ, ((P.coeff c : Kinf) : F) ∈ K t := by
      intro c _
      have hc : ((P.coeff c : Kinf) : F) ∈ (Kinf : Set F) := (P.coeff c).2
      rw [hKinf_coe] at hc
      exact Set.mem_iUnion.mp hc
    choose tf htf using hmem
    let t : ℕ := P.support.attach.sup (fun c => tf c.1 c.2)
    have hcoeff_mem : ∀ c : Fin m →₀ ℕ, ((P.coeff c : Kinf) : F) ∈ K t := by
      intro c
      by_cases hc : c ∈ P.support
      · have hle : tf c hc ≤ t := Finset.le_sup (f := fun x : {x // x ∈ P.support} => tf x.1 x.2)
          (Finset.mem_attach _ ⟨c, hc⟩)
        exact hK_mono hle (htf c hc)
      · rw [MvPolynomial.notMem_support_iff.mp hc]
        exact (K t).zero_mem
    let Pt : MvPolynomial (Fin m) ↥(K t) :=
      ∑ c ∈ P.support, MvPolynomial.monomial c (⟨((P.coeff c : Kinf) : F), hcoeff_mem c⟩ : ↥(K t))
    have hmap : MvPolynomial.map (K t).subtype Pt = MvPolynomial.map Kinf.subtype P := by
      ext c
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
      simp only [Pt, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hc : c ∈ P.support
      · rw [Finset.sum_eq_single c]
        · simp
        · intro b _ hbc; simp [hbc]
        · intro h; exact absurd hc h
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp hc]; simp
        · intro b hb; have hbc : b ≠ c := fun h => hc (h ▸ hb); simp [hbc]
    have hhom : (MvPolynomial.map (K t).subtype Pt).IsHomogeneous e := by
      rw [hmap]
      exact hP.map Kinf.subtype
    have hcond : 0 < e ∧ e < m ∧ (MvPolynomial.map (K t).subtype Pt).IsHomogeneous e :=
      ⟨he, hem, hhom⟩
    let x : Fin m → F := (hC1 m e he hem (MvPolynomial.map (K t).subtype Pt) hhom).choose
    have hxspec := (hC1 m e he hem (MvPolynomial.map (K t).subtype Pt) hhom).choose_spec
    have hx_mem : ∀ i : Fin m, x i ∈ Kinf := by
      intro i
      have hi1 : x i ∈ K (t + 1) := by
        rw [hKs]
        apply Subfield.subset_closure
        right
        refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨Pt, ?_⟩⟩⟩
        rw [dif_pos hcond]
        exact ⟨i, rfl⟩
      rw [← SetLike.mem_coe, hKinf_coe]
      exact Set.mem_iUnion.mpr ⟨t + 1, hi1⟩
    let xK : Fin m → Kinf := fun i => ⟨x i, hx_mem i⟩
    refine ⟨xK, ?_, ?_⟩
    · intro hxK0
      apply hxspec.1
      ext i
      exact congrArg Subtype.val (congrFun hxK0 i)
    · apply Subtype.ext
      have hev : (MvPolynomial.eval xK P : F) =
          MvPolynomial.eval x (MvPolynomial.map Kinf.subtype P) := by
        rw [MvPolynomial.eval_map]
        have hhe := MvPolynomial.hom_eval₂ P (RingHom.id ↥Kinf) Kinf.subtype xK
        rw [RingHom.comp_id] at hhe
        exact hhe
      rw [hev, ← hmap]
      exact hxspec.2
  exact ⟨Kinf, hSK, hKinf_count, hKinf_qac⟩

private lemma c1_system_zero_u {F : Type u} [Field F]
    (h1 : H1) (h2 : H2) (hC1 : QuasiAlgebraicallyClosed F)
    {m k : ℕ} (f : Fin k → MvPolynomial (Fin m) F) (e : Fin k → ℕ)
    (he : ∀ i, 0 < e i) (hf : ∀ i, (f i).IsHomogeneous (e i))
    (hsum : (∑ i : Fin k, e i) < m) :
    ∃ x : Fin m → F, x ≠ 0 ∧ ∀ i : Fin k, MvPolynomial.eval x (f i) = 0 := by
  classical
  let S : Set F := ⋃ i : Fin k, (((f i).support.image (f i).coeff : Finset F) : Set F)
  have hS : S.Countable := Set.countable_iUnion fun i => Finset.countable_toSet _
  obtain ⟨Kinf, hSK, hKinf_count, hKinf_qac⟩ := exists_countable_qac_subfield hC1 hS
  have : Countable Kinf := hKinf_count.to_subtype
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat Kinf
  let K0 : Type := Set.range enc
  let eqv : K0 ≃ Kinf := (Equiv.ofInjective enc henc).symm
  let _ : Field K0 := eqv.field
  let φ : K0 ≃+* Kinf := eqv.ringEquiv
  let ι : K0 →+* F := Kinf.subtype.comp φ.toRingHom
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp φ.injective
  have hK0_qac : QuasiAlgebraicallyClosed K0 := by
    intro m' e' he' hem' P hP
    obtain ⟨x, hx0, hxe⟩ := hKinf_qac m' e' he' hem' (MvPolynomial.map φ.toRingHom P)
      (hP.map φ.toRingHom)
    refine ⟨fun i => φ.symm (x i), ?_, ?_⟩
    · intro h0
      apply hx0
      funext i
      have hi := congrFun h0 i
      simpa using congrArg φ hi
    · apply φ.injective
      rw [map_zero, ← hxe, MvPolynomial.eval_map]
      have hhe := MvPolynomial.hom_eval₂ P (RingHom.id K0) φ.toRingHom (fun i => φ.symm (x i))
      change φ.toRingHom (MvPolynomial.eval₂ (RingHom.id K0) (fun i => φ.symm (x i)) P) = _
      rw [hhe]
      have hfun : (fun i => φ.toRingHom (φ.symm (x i))) = x :=
        funext fun i => φ.apply_symm_apply (x i)
      rw [RingHom.comp_id, hfun]
  have hcoeff_range : ∀ (i : Fin k) (c : Fin m →₀ ℕ), (f i).coeff c ∈ Set.range ι := by
    intro i c
    by_cases hc : c ∈ (f i).support
    · have hmem : (f i).coeff c ∈ Kinf :=
        hSK (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hc)⟩)
      exact ⟨φ.symm ⟨(f i).coeff c, hmem⟩, by simp [ι]⟩
    · rw [MvPolynomial.notMem_support_iff.mp hc]
      exact ⟨0, map_zero ι⟩
  let f0 : Fin k → MvPolynomial (Fin m) K0 := fun i =>
    ∑ c ∈ (f i).support, MvPolynomial.monomial c (hcoeff_range i c).choose
  have hf0_map : ∀ i, MvPolynomial.map ι (f0 i) = f i := by
    intro i
    ext c
    rw [MvPolynomial.coeff_map]
    simp only [f0, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hc : c ∈ (f i).support
    · rw [Finset.sum_eq_single c]
      · simp [(hcoeff_range i c).choose_spec]
      · intro b _ hbc; simp [hbc]
      · intro h; exact absurd hc h
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hc, map_zero]
      · intro b hb; have hbc : b ≠ c := fun h => hc (h ▸ hb); simp [hbc]
  have hf0_hom : ∀ i, (f0 i).IsHomogeneous (e i) := by
    intro i c hc
    have hci : (f i).coeff c ≠ 0 := by
      rw [← hf0_map i, MvPolynomial.coeff_map]
      intro h0
      exact hc (hι_inj (h0.trans (map_zero ι).symm))
    exact hf i hci
  have hk_lt_m : k < m := by
    have hle : k ≤ ∑ i : Fin k, e i := by
      calc k = ∑ _i : Fin k, (1 : ℕ) := by simp
        _ ≤ ∑ i : Fin k, e i := Finset.sum_le_sum fun i _ => he i
    exact lt_of_le_of_lt hle hsum
  have hex : ∃ x0 : Fin m → K0, x0 ≠ 0 ∧ ∀ i : Fin k, MvPolynomial.eval x0 (f0 i) = 0 := by
    by_cases hAC : IsAlgClosed K0
    · exact h2 K0 hAC m k f0 e he hf0_hom hk_lt_m
    · exact h1 K0 hK0_qac hAC m k f0 e he hf0_hom hsum
  obtain ⟨x0, hx0, hfe0⟩ := hex
  refine ⟨fun j => ι (x0 j), ?_, ?_⟩
  · intro h0
    apply hx0
    funext j
    exact hι_inj ((congrFun h0 j).trans (map_zero ι).symm)
  · intro i
    rw [← hf0_map i, MvPolynomial.eval_map]
    have hhe := MvPolynomial.hom_eval₂ (f0 i) (RingHom.id K0) ι x0
    have hhe' : MvPolynomial.eval₂ ι (fun j => ι (x0 j)) (f0 i) =
        ι (MvPolynomial.eval x0 (f0 i)) := by
      change _ = ι (MvPolynomial.eval₂ (RingHom.id K0) x0 (f0 i))
      rw [hhe]
      rfl
    rw [hhe', hfe0 i, map_zero]

end CountableSubfield

section Combinatorics

private lemma sum_range_add_choose_eq (d s : ℕ) :
    ∑ j ∈ Finset.range (d + 1), (j + s).choose s = (d + s + 1).choose (s + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h : d + 1 + s = d + s + 1 := by omega
    rw [h, add_comm ((d + s + 1).choose (s + 1)), ← Nat.choose_succ_succ (d + s + 1) s]

private lemma hockey_stick_weighted (d s : ℕ) :
    ∑ e ∈ Finset.Icc 1 d, e * (d - e + s).choose s = (d + s + 1).choose (s + 2) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hsplit : Finset.Icc 1 (d + 1) = insert 1 ((Finset.Icc 1 d).image (· + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hx
        by_cases hx1 : x = 1
        · exact Or.inl hx1
        · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨y, ⟨hy1, hy2⟩, rfl⟩) <;> omega
    have hnotmem : (1 : ℕ) ∉ (Finset.Icc 1 d).image (· + 1) := by
      simp only [Finset.mem_image, Finset.mem_Icc]
      rintro ⟨y, ⟨hy1, _⟩, hy2⟩
      omega
    rw [hsplit, Finset.sum_insert hnotmem,
      Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
    have hstep : ∑ y ∈ Finset.Icc 1 d, (y + 1) * (d + 1 - (y + 1) + s).choose s =
        (∑ y ∈ Finset.Icc 1 d, y * (d - y + s).choose s) +
        (∑ y ∈ Finset.Icc 1 d, (d - y + s).choose s) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hsub : d + 1 - (y + 1) = d - y := by omega
      rw [hsub, add_mul, one_mul]
    rw [hstep, ih]
    have htail : 1 * (d + 1 - 1 + s).choose s + ∑ y ∈ Finset.Icc 1 d, (d - y + s).choose s =
        ∑ j ∈ Finset.range (d + 1), (j + s).choose s := by
      rw [one_mul]
      have hsub0 : d + 1 - 1 = d := by omega
      rw [hsub0, Finset.sum_range_succ, add_comm]
      congr 1
      refine Finset.sum_bij (fun y _ => d - y) ?_ ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_Icc] at hy
        rw [Finset.mem_range]
        omega
      · intro y1 hy1 y2 hy2 h
        rw [Finset.mem_Icc] at hy1 hy2
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨d - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro y _
        rfl
    have hcomb : 1 * (d + 1 - 1 + s).choose s +
        ((d + s + 1).choose (s + 2) + ∑ y ∈ Finset.Icc 1 d, (d - y + s).choose s) =
        (1 * (d + 1 - 1 + s).choose s + ∑ y ∈ Finset.Icc 1 d, (d - y + s).choose s) +
        (d + s + 1).choose (s + 2) := by omega
    rw [hcomb, htail, sum_range_add_choose_eq]
    have h1 : d + 1 + s + 1 = d + s + 1 + 1 := by omega
    rw [h1, Nat.choose_succ_succ (d + s + 1) (s + 1)]

private lemma choose_step_le_of_lt {d s r : ℕ} (hsr : s < r) :
    (d + s + 1).choose (s + 2) ≤ (d + r).choose (r + 1) := by
  have hmono : ∀ m : ℕ, (d + m).choose (m + 1) ≤ (d + (m + 1)).choose (m + 2) := by
    intro m
    have h : d + (m + 1) = (d + m) + 1 := by omega
    rw [h, Nat.choose_succ_succ (d + m) (m + 1)]
    exact Nat.le_add_right _ _
  have hle : ∀ a b : ℕ, a ≤ b → (d + a).choose (a + 1) ≤ (d + b).choose (b + 1) := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hmono _)
  have h1 : d + s + 1 = d + (s + 1) := by omega
  rw [h1]
  exact hle (s + 1) r hsr

private lemma card_weak_compositions (s d : ℕ) :
    Fintype.card {β : Fin (s + 1) → Fin (d + 1) // ∑ j : Fin (s + 1), (β j).val = d} =
      (d + s).choose s := by
  induction s generalizing d with
  | zero =>
    rw [Nat.choose_zero_right]
    refine Fintype.card_eq_one_iff.mpr ?_
    refine ⟨⟨fun _ => ⟨d, Nat.lt_succ_self d⟩, by simp⟩, ?_⟩
    rintro ⟨β, hβ⟩
    apply Subtype.ext
    ext j
    fin_cases j
    simpa using hβ
  | succ s ih =>
    let S := {β : Fin (s + 2) → Fin (d + 1) // ∑ j : Fin (s + 2), (β j).val = d}
    let fiber (a : Fin (d + 1)) :=
      {γ : Fin (s + 1) → Fin (d - a.val + 1) // ∑ j : Fin (s + 1), (γ j).val = d - a.val}
    let e : S ≃ Σ a : Fin (d + 1), fiber a :=
      { toFun := fun x =>
          let a := x.1 (Fin.last (s + 1))
          have hsum_cast : ∑ j : Fin (s + 1), (x.1 j.castSucc).val = d - a.val := by
            have h := x.2
            rw [Fin.sum_univ_castSucc] at h
            omega
          ⟨a, ⟨fun j => ⟨(x.1 j.castSucc).val, by
            have hle : (x.1 j.castSucc).val ≤ ∑ i : Fin (s + 1), (x.1 i.castSucc).val :=
              Finset.single_le_sum (f := fun i : Fin (s + 1) => (x.1 i.castSucc).val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega⟩, hsum_cast⟩⟩
        invFun := fun y =>
          ⟨Fin.snoc (fun j : Fin (s + 1) => ⟨(y.2.1 j).val, by omega⟩) y.1, by
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            have h1 := y.2.2
            have h2 := y.1.isLt
            omega⟩
        left_inv := fun x => by
          apply Subtype.ext
          ext j
          refine Fin.lastCases ?_ ?_ j
          · simp
          · intro i; simp
        right_inv := fun y => by
          rcases y with ⟨a, ⟨γ, hγ⟩⟩
          have hpair : ∀ (a1 a2 : Fin (d + 1)) (g1 : fiber a1) (g2 : fiber a2),
              a1 = a2 → (∀ j, (g1.1 j).val = (g2.1 j).val) →
              (⟨a1, g1⟩ : Σ b : Fin (d + 1), fiber b) = ⟨a2, g2⟩ := by
            intro a1 a2 g1 g2 ha hg
            subst ha
            congr 1
            apply Subtype.ext
            ext j
            exact hg j
          dsimp only
          refine hpair _ a _ ⟨γ, hγ⟩ (by simp) ?_
          intro j
          simp }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hfib : ∀ a : Fin (d + 1), Fintype.card (fiber a) = (d - a.val + s).choose s :=
      fun a => ih (d - a.val)
    simp_rw [hfib]
    rw [Fin.sum_univ_eq_sum_range (fun a => (d - a + s).choose s) (d + 1)]
    have hrev : ∑ a ∈ Finset.range (d + 1), (d - a + s).choose s =
        ∑ j ∈ Finset.range (d + 1), (j + s).choose s := by
      refine Finset.sum_bij (fun a _ => d - a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_range] at ha ⊢; omega
      · intro a1 ha1 a2 ha2 h; rw [Finset.mem_range] at ha1 ha2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨d - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro a _; rfl
    rw [hrev, sum_range_add_choose_eq, Nat.add_assoc]

end Combinatorics

section PlaneExtension

universe u

private lemma mvpoly_bidegree_inv {F : Type u} [Field F] {s m : ℕ}
    (f : MvPolynomial (Fin (s + 2)) (MvPolynomial (Fin m) F))
    (g : MvPolynomial (Fin (s + 2)) (MvPolynomial (Fin m) F))
    (hf : ∀ α : Fin (s + 2) →₀ ℕ, (f.coeff α).IsHomogeneous (α (Fin.last (s + 1))))
    (hg : ∀ α : Fin (s + 2) →₀ ℕ, (g.coeff α).IsHomogeneous (α (Fin.last (s + 1)))) :
    ∀ α : Fin (s + 2) →₀ ℕ, ((f * g).coeff α).IsHomogeneous (α (Fin.last (s + 1))) := by
  intro α
  rw [MvPolynomial.coeff_mul]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun p hp => ?_
  have hp' : p.1 + p.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hdeg : p.1 (Fin.last (s + 1)) + p.2 (Fin.last (s + 1)) = α (Fin.last (s + 1)) := by
    rw [← hp']; rfl
  rw [← hdeg]
  exact (hf p.1).mul (hg p.2)

private lemma eval2_bidegree_hom {F : Type u} [Field F] {n s m : ℕ}
    (B : PlaneMatrix F n s) (y : Fin m → Fin (n + 1) → F)
    (P : MvPolynomial (Fin (n + 1)) F) :
    let L : Fin (n + 1) → MvPolynomial (Fin (s + 2)) (MvPolynomial (Fin m) F) := fun k =>
      (∑ j : Fin (s + 1), MvPolynomial.C (MvPolynomial.C (B k j)) * MvPolynomial.X j.castSucc) +
      MvPolynomial.C (∑ i : Fin m, MvPolynomial.C (y i k) * MvPolynomial.X i) *
        MvPolynomial.X (Fin.last (s + 1))
    ∀ α : Fin (s + 2) →₀ ℕ,
      ((MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) L P).coeff α).IsHomogeneous
        (α (Fin.last (s + 1))) := by
  intro L
  have hL : ∀ k (α : Fin (s + 2) →₀ ℕ), ((L k).coeff α).IsHomogeneous (α (Fin.last (s + 1))) := by
    intro k α
    simp only [L, MvPolynomial.coeff_add, MvPolynomial.coeff_sum]
    apply MvPolynomial.IsHomogeneous.add
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs with h
      · rw [← h]
        have hne : j.castSucc ≠ Fin.last (s + 1) := Fin.castSucc_ne_last j
        rw [Finsupp.single_eq_of_ne' hne, mul_one]
        exact MvPolynomial.isHomogeneous_C (Fin m) (B k j)
      · rw [mul_zero]
        exact MvPolynomial.isHomogeneous_zero (Fin m) F _
    · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs with h
      · rw [← h, Finsupp.single_eq_same, mul_one]
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
        have h1 : (MvPolynomial.C (y i k) : MvPolynomial (Fin m) F).IsHomogeneous 0 :=
          MvPolynomial.isHomogeneous_C (Fin m) (y i k)
        have h2 : (MvPolynomial.X i : MvPolynomial (Fin m) F).IsHomogeneous 1 :=
          MvPolynomial.isHomogeneous_X F i
        have hmul := h1.mul h2
        rw [zero_add] at hmul
        exact hmul
      · rw [mul_zero]
        exact MvPolynomial.isHomogeneous_zero (Fin m) F _
  refine MvPolynomial.induction_on
    (motive := fun Q => ∀ α : Fin (s + 2) →₀ ℕ,
      ((MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) L Q).coeff α).IsHomogeneous
        (α (Fin.last (s + 1)))) P ?_ ?_ ?_
  · intro c α
    rw [MvPolynomial.eval₂_C]
    simp only [RingHom.comp_apply, MvPolynomial.coeff_C]
    split_ifs with h
    · rw [← h, Finsupp.coe_zero, Pi.zero_apply]
      exact MvPolynomial.isHomogeneous_C (Fin m) c
    · exact MvPolynomial.isHomogeneous_zero (Fin m) F _
  · intro p q hp hq α
    rw [MvPolynomial.eval₂_add, MvPolynomial.coeff_add]
    exact (hp α).add (hq α)
  · intro p k hp α
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact mvpoly_bidegree_inv _ _ hp (hL k) α

private lemma eval2_outer_hom {F : Type u} [Field F] {n s m d : ℕ}
    (B : PlaneMatrix F n s) (y : Fin m → Fin (n + 1) → F)
    (P : MvPolynomial (Fin (n + 1)) F) (hP : P.IsHomogeneous d) :
    let L : Fin (n + 1) → MvPolynomial (Fin (s + 2)) (MvPolynomial (Fin m) F) := fun k =>
      (∑ j : Fin (s + 1), MvPolynomial.C (MvPolynomial.C (B k j)) * MvPolynomial.X j.castSucc) +
      MvPolynomial.C (∑ i : Fin m, MvPolynomial.C (y i k) * MvPolynomial.X i) *
        MvPolynomial.X (Fin.last (s + 1))
    (MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) L P).IsHomogeneous d := by
  intro L
  let R := MvPolynomial (Fin m) F
  have hL : ∀ k, (L k).IsHomogeneous 1 := by
    intro k
    apply MvPolynomial.IsHomogeneous.add
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
      have h1 : (MvPolynomial.C (MvPolynomial.C (B k j) : R) : MvPolynomial (Fin (s + 2)) R).IsHomogeneous 0 :=
        MvPolynomial.isHomogeneous_C (Fin (s + 2)) _
      have h2 : (MvPolynomial.X j.castSucc : MvPolynomial (Fin (s + 2)) R).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X R j.castSucc
      have hmul := h1.mul h2
      rw [zero_add] at hmul
      exact hmul
    · have h1 : (MvPolynomial.C (∑ i : Fin m, MvPolynomial.C (y i k) * MvPolynomial.X i : R) :
          MvPolynomial (Fin (s + 2)) R).IsHomogeneous 0 :=
        MvPolynomial.isHomogeneous_C (Fin (s + 2)) _
      have h2 : (MvPolynomial.X (Fin.last (s + 1)) : MvPolynomial (Fin (s + 2)) R).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X R (Fin.last (s + 1))
      have hmul := h1.mul h2
      rw [zero_add] at hmul
      exact hmul
  rw [P.as_sum, MvPolynomial.eval₂_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun c hc => ?_
  rw [MvPolynomial.mem_support_iff] at hc
  have hdeg : c.sum (fun _ e => e) = d := by
    have hw := hP hc
    simpa [Finsupp.weight_apply] using hw
  rw [MvPolynomial.eval₂_monomial]
  have hprod : (c.prod fun k e => L k ^ e).IsHomogeneous (c.sum fun _ e => e) := by
    rw [Finsupp.prod, Finsupp.sum]
    refine Finset.induction_on c.support ?_ ?_
    · rw [Finset.prod_empty, Finset.sum_empty]
      exact MvPolynomial.isHomogeneous_one (Fin (s + 2)) R
    · intro a t hat iht
      rw [Finset.prod_insert hat, Finset.sum_insert hat]
      have hpow : (L a ^ c a).IsHomogeneous (c a) := by
        have hp := (hL a).pow (c a)
        rw [one_mul] at hp
        exact hp
      exact hpow.mul iht
  rw [hdeg] at hprod
  have hC : ((MvPolynomial.C.comp MvPolynomial.C) (P.coeff c) :
      MvPolynomial (Fin (s + 2)) R).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin (s + 2)) _
  have hmul := hC.mul hprod
  rw [zero_add] at hmul
  exact hmul

private lemma eval2_map_eval_eq_bind1 {F : Type u} [Field F] {n s m : ℕ}
    (B : PlaneMatrix F n s) (y : Fin m → Fin (n + 1) → F)
    (P : MvPolynomial (Fin (n + 1)) F) (u : Fin m → F) :
    let L : Fin (n + 1) → MvPolynomial (Fin (s + 2)) (MvPolynomial (Fin m) F) := fun k =>
      (∑ j : Fin (s + 1), MvPolynomial.C (MvPolynomial.C (B k j)) * MvPolynomial.X j.castSucc) +
      MvPolynomial.C (∑ i : Fin m, MvPolynomial.C (y i k) * MvPolynomial.X i) *
        MvPolynomial.X (Fin.last (s + 1))
    let B' : PlaneMatrix F n (s + 1) := fun k =>
      Fin.snoc (fun j : Fin (s + 1) => B k j) (∑ i : Fin m, u i * y i k)
    MvPolynomial.map (MvPolynomial.eval u)
      (MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) L P) =
      MvPolynomial.bind₁
        (fun k => ∑ j : Fin (s + 2), MvPolynomial.C (B' k j) * MvPolynomial.X j) P := by
  intro L B'
  rw [MvPolynomial.hom_eval₂]
  change MvPolynomial.eval₂ _ _ P = MvPolynomial.eval₂ MvPolynomial.C _ P
  congr 1
  · ext a
    simp
  · funext k
    simp only [L, B', map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.eval_C, MvPolynomial.eval_X,
      Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    congr 2
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma extend_one_step {F : Type u} [Field F]
    (h1 : H1) (h2 : H2) (hC1 : QuasiAlgebraicallyClosed F)
    {n d r s : ℕ} (hsr : s < r)
    (hbound : r + (d + r).choose (r + 1) ≤ n)
    (P : MvPolynomial (Fin (n + 1)) F) (hP : P.IsHomogeneous d)
    (B : PlaneMatrix F n s) (hB : IsPlaneIn P B) :
    ∃ A : PlaneMatrix F n (s + 1), IsPlaneIn P A ∧
      LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin := by
  classical
  let W : Submodule F (Fin (n + 1) → F) := LinearMap.range B.mulVecLin
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  have hfinW : Module.finrank F W = s + 1 := by
    have h := LinearEquiv.finrank_eq (LinearEquiv.ofInjective B.mulVecLin hB.1)
    rw [Module.finrank_fin_fun] at h
    exact h.symm
  have hfinU : Module.finrank F U = n - s := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hWU
    rw [Module.finrank_fin_fun, hfinW] at hadd
    omega
  let bU : Module.Basis (Fin (n - s)) F U :=
    (Module.finBasis F U).reindex (finCongr hfinU)
  let y : Fin (n - s) → Fin (n + 1) → F := fun i => (bU i : Fin (n + 1) → F)
  let L : Fin (n + 1) → MvPolynomial (Fin (s + 2)) (MvPolynomial (Fin (n - s)) F) := fun k =>
    (∑ j : Fin (s + 1), MvPolynomial.C (MvPolynomial.C (B k j)) * MvPolynomial.X j.castSucc) +
    MvPolynomial.C (∑ i : Fin (n - s), MvPolynomial.C (y i k) * MvPolynomial.X i) *
      MvPolynomial.X (Fin.last (s + 1))
  let Q : MvPolynomial (Fin (s + 2)) (MvPolynomial (Fin (n - s)) F) :=
    MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) L P
  have hQ_outer : Q.IsHomogeneous d := eval2_outer_hom B y P hP
  have hQ_inner : ∀ α : Fin (s + 2) →₀ ℕ,
      (Q.coeff α).IsHomogeneous (α (Fin.last (s + 1))) :=
    eval2_bidegree_hom B y P
  have hQ_zero_last : ∀ α : Fin (s + 2) →₀ ℕ, α (Fin.last (s + 1)) = 0 → Q.coeff α = 0 := by
    intro α hα0
    have h0 : (Q.coeff α).IsHomogeneous 0 := hα0 ▸ hQ_inner α
    have hev0 : MvPolynomial.eval (0 : Fin (n - s) → F) (Q.coeff α) = 0 := by
      rw [← MvPolynomial.coeff_map (MvPolynomial.eval (0 : Fin (n - s) → F)) Q α]
      have hmap0 := eval2_map_eval_eq_bind1 B y P (0 : Fin (n - s) → F)
      change (MvPolynomial.map (MvPolynomial.eval (0 : Fin (n - s) → F)) Q).coeff α = 0
      rw [hmap0]
      let B0 : PlaneMatrix F n (s + 1) := fun k =>
        Fin.snoc (fun j : Fin (s + 1) => B k j)
          (∑ i : Fin (n - s), (0 : Fin (n - s) → F) i * y i k)
      have hren :
          MvPolynomial.bind₁
            (fun k => ∑ j : Fin (s + 2), MvPolynomial.C (B0 k j) * MvPolynomial.X j) P =
          MvPolynomial.rename Fin.castSucc
            (MvPolynomial.bind₁
              (fun k => ∑ j : Fin (s + 1), MvPolynomial.C (B k j) * MvPolynomial.X j) P) := by
        rw [MvPolynomial.rename_bind₁]
        congr 2
        funext k
        rw [Fin.sum_univ_castSucc]
        simp only [B0, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero, map_zero, add_zero, map_sum, map_mul, MvPolynomial.rename_C,
          MvPolynomial.rename_X]
      rw [hren, hB.2, map_zero, MvPolynomial.coeff_zero]
    have hcc : (Q.coeff α).coeff 0 = 0 := by
      have h1 : MvPolynomial.constantCoeff (Q.coeff α) = 0 := by
        rw [← MvPolynomial.eval_zero]
        exact hev0
      simpa [MvPolynomial.constantCoeff_eq] using h1
    ext β
    rw [MvPolynomial.coeff_zero]
    by_cases hβ : β = 0
    · rw [hβ]; exact hcc
    · by_contra hne
      have hsum0 : β.sum (fun _ e => e) = 0 := by
        have hw := h0 hne
        simpa [Finsupp.weight_apply] using hw
      apply hβ
      ext i
      rw [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hi : i ∈ β.support
      · have hle : β i ≤ β.sum (fun _ e => e) :=
          Finset.single_le_sum (f := fun j => β j) (fun _ _ => Nat.zero_le _) hi
        omega
      · exact Finsupp.notMem_support_iff.mp hi
  -- Index the equations with sum = d and last > 0 by a Fintype
  let Idx := {α : Fin (s + 2) → Fin (d + 1) //
    (∑ j : Fin (s + 2), (α j).val = d) ∧ 0 < (α (Fin.last (s + 1))).val}
  let toFinsupp (α : Idx) : Fin (s + 2) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (α.1 j).val)
  let eqvIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let eqs : Fin (Fintype.card Idx) → MvPolynomial (Fin (n - s)) F :=
    fun idx => Q.coeff (toFinsupp (eqvIdx.symm idx))
  let degs : Fin (Fintype.card Idx) → ℕ :=
    fun idx => ((eqvIdx.symm idx).1 (Fin.last (s + 1))).val
  have hdegs_pos : ∀ idx, 0 < degs idx := fun idx => (eqvIdx.symm idx).2.2
  have heqs_hom : ∀ idx, (eqs idx).IsHomogeneous (degs idx) := by
    intro idx
    have h := hQ_inner (toFinsupp (eqvIdx.symm idx))
    simpa [eqs, degs, toFinsupp] using h
  have hsum_degs : ∑ idx : Fin (Fintype.card Idx), degs idx = (d + s + 1).choose (s + 2) := by
    rw [Equiv.sum_comp eqvIdx.symm (fun α : Idx => (α.1 (Fin.last (s + 1))).val)]
    let fiber (e : Finset.Icc 1 d) :=
      {β : Fin (s + 1) → Fin (d - e.1 + 1) // ∑ j : Fin (s + 1), (β j).val = d - e.1}
    let eFib : Idx ≃ Σ e : Finset.Icc 1 d, fiber e :=
      { toFun := fun α =>
          have he_mem : (α.1 (Fin.last (s + 1))).val ∈ Finset.Icc 1 d := by
            rw [Finset.mem_Icc]
            have hle : (α.1 (Fin.last (s + 1))).val ≤ d := Nat.lt_succ_iff.mp (α.1 _).isLt
            exact ⟨α.2.2, hle⟩
          have hsum_cast : ∑ j : Fin (s + 1), (α.1 j.castSucc).val =
              d - (α.1 (Fin.last (s + 1))).val := by
            have h := α.2.1
            rw [Fin.sum_univ_castSucc] at h
            omega
          ⟨⟨(α.1 (Fin.last (s + 1))).val, he_mem⟩,
            ⟨fun j => ⟨(α.1 j.castSucc).val, by
              have hle : (α.1 j.castSucc).val ≤ ∑ i : Fin (s + 1), (α.1 i.castSucc).val :=
                Finset.single_le_sum (f := fun i : Fin (s + 1) => (α.1 i.castSucc).val)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              dsimp only
              omega⟩, hsum_cast⟩⟩
        invFun := fun y =>
          have he_le : y.1.1 ≤ d := (Finset.mem_Icc.mp y.1.2).2
          have he_pos : 0 < y.1.1 := (Finset.mem_Icc.mp y.1.2).1
          ⟨Fin.snoc (fun j : Fin (s + 1) => ⟨(y.2.1 j).val, by omega⟩)
            ⟨y.1.1, Nat.lt_succ_of_le he_le⟩,
            ⟨by
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              have h1 := y.2.2
              omega,
             by simp [he_pos]⟩⟩
        left_inv := fun α => by
          apply Subtype.ext
          ext j
          refine Fin.lastCases ?_ ?_ j
          · simp
          · intro i; simp
        right_inv := fun y => by
          rcases y with ⟨⟨e, he⟩, ⟨β, hβ⟩⟩
          have hpair : ∀ (e1 e2 : Finset.Icc 1 d) (g1 : fiber e1) (g2 : fiber e2),
              e1 = e2 → (∀ j, (g1.1 j).val = (g2.1 j).val) →
              (⟨e1, g1⟩ : Σ a : Finset.Icc 1 d, fiber a) = ⟨e2, g2⟩ := by
            intro e1 e2 g1 g2 heq hg
            subst heq
            congr 1
            apply Subtype.ext
            ext j
            exact hg j
          refine hpair _ ⟨e, he⟩ _ ⟨β, hβ⟩ (Subtype.ext (by simp)) ?_
          intro j
          simp }
    rw [← Equiv.sum_comp eFib.symm]
    rw [Fintype.sum_sigma]
    have hterm : ∀ e : Finset.Icc 1 d,
        ∑ x : fiber e, ((eFib.symm ⟨e, x⟩).1 (Fin.last (s + 1))).val =
          e.1 * (d - e.1 + s).choose s := by
      intro e
      have hconst : ∀ x : fiber e, ((eFib.symm ⟨e, x⟩).1 (Fin.last (s + 1))).val = e.1 := by
        intro x; simp [eFib]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ e.1]
      congr 1
      exact card_weak_compositions s (d - e.1)
    simp_rw [hterm]
    rw [Finset.univ_eq_attach]
    rw [Finset.sum_attach (Finset.Icc 1 d) (fun e => e * (d - e + s).choose s)]
    exact hockey_stick_weighted d s
  have hsum_lt : ∑ idx : Fin (Fintype.card Idx), degs idx < n - s := by
    rw [hsum_degs]
    have h1 := choose_step_le_of_lt (d := d) hsr
    omega
  obtain ⟨u, hu0, hueq⟩ := c1_system_zero_u h1 h2 hC1 eqs degs hdegs_pos heqs_hom hsum_lt
  let v : Fin (n + 1) → F := fun k => ∑ i : Fin (n - s), u i * y i k
  have hv_mem_U : v ∈ U := by
    have hv_eq : v = ∑ i : Fin (n - s), u i • (bU i : Fin (n + 1) → F) := by
      ext k
      simp [v, y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hv_eq]
    exact U.sum_mem fun i _ => U.smul_mem (u i) (bU i).2
  have hv_ne_zero : v ≠ 0 := by
    intro hv0
    apply hu0
    have hv_eq : (∑ i : Fin (n - s), u i • bU i : U) = 0 := by
      apply Subtype.ext
      ext k
      have hk := congrFun hv0 k
      simpa [v, y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk
    have hlin := bU.linearIndependent
    rw [Fintype.linearIndependent_iff] at hlin
    ext i
    exact hlin u hv_eq i
  let A : PlaneMatrix F n (s + 1) := fun k => Fin.snoc (fun j : Fin (s + 1) => B k j) (v k)
  have hA_mulVec : ∀ x : Fin (s + 2) → F,
      A.mulVecLin x = B.mulVecLin (fun j => x j.castSucc) + x (Fin.last (s + 1)) • v := by
    intro x
    funext k
    rw [Matrix.mulVecLin_apply, Pi.add_apply, Matrix.mulVecLin_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, A, Fin.snoc_castSucc,
      Fin.snoc_last]
    ring
  have hA_inj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [hA_mulVec] at hx
    have h1 : B.mulVecLin (fun j => x j.castSucc) ∈ W := ⟨_, rfl⟩
    have h2 : -(x (Fin.last (s + 1)) • v) ∈ U := U.neg_mem (U.smul_mem _ hv_mem_U)
    have heq : B.mulVecLin (fun j => x j.castSucc) = -(x (Fin.last (s + 1)) • v) :=
      eq_neg_of_add_eq_zero_left hx
    have hmem_inf : B.mulVecLin (fun j => x j.castSucc) ∈ W ⊓ U := ⟨h1, heq ▸ h2⟩
    rw [hWU.inf_eq_bot, Submodule.mem_bot] at hmem_inf
    have hx_cast : (fun j : Fin (s + 1) => x j.castSucc) = 0 :=
      (injective_iff_map_eq_zero _).mp hB.1 _ hmem_inf
    have hx_last_v : x (Fin.last (s + 1)) • v = 0 := by
      rw [hmem_inf, zero_add] at hx
      exact hx
    have hx_last : x (Fin.last (s + 1)) = 0 :=
      (smul_eq_zero.mp hx_last_v).resolve_right hv_ne_zero
    funext j
    refine Fin.lastCases hx_last (fun i => congrFun hx_cast i) j
  have hA_vanish : MvPolynomial.bind₁
      (fun k => ∑ j : Fin (s + 2), MvPolynomial.C (A k j) * MvPolynomial.X j) P = 0 := by
    rw [← eval2_map_eval_eq_bind1 B y P u]
    ext α
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    by_cases hsum_d : α.sum (fun _ e => e) = d
    · by_cases hlast : α (Fin.last (s + 1)) = 0
      · rw [hQ_zero_last α hlast, map_zero]
      · have hα_lt : ∀ j : Fin (s + 2), α j < d + 1 := by
          intro j
          have hle : α j ≤ α.sum (fun _ e => e) := by
            rw [Finsupp.sum]
            by_cases hj : j ∈ α.support
            · exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) hj
            · rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _
          omega
        let αIdx : Idx :=
          ⟨fun j => ⟨α j, hα_lt j⟩,
            ⟨by
              have hfin : ∑ j : Fin (s + 2), α j = α.sum (fun _ e => e) := by
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
              exact hfin.trans hsum_d,
             Nat.pos_of_ne_zero hlast⟩⟩
        have hto : toFinsupp αIdx = α := by
          ext j
          exact rfl
        have h := hueq (eqvIdx αIdx)
        change MvPolynomial.eval u (Q.coeff (toFinsupp (eqvIdx.symm (eqvIdx αIdx)))) = 0 at h
        rw [Equiv.symm_apply_apply, hto] at h
        exact h
    · have hcoeff0 : Q.coeff α = 0 := by
        by_contra hne
        have hw := hQ_outer hne
        have hs : α.sum (fun _ e => e) = d := by simpa [Finsupp.weight_apply] using hw
        exact hsum_d hs
      rw [hcoeff0, map_zero]
  have hA_range : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro w ⟨x, rfl⟩
    refine ⟨Fin.snoc x 0, ?_⟩
    rw [hA_mulVec]
    simp
  exact ⟨A, ⟨hA_inj, hA_vanish⟩, hA_range⟩

private lemma extend_to_r {F : Type u} [Field F]
    (h1 : H1) (h2 : H2) (hC1 : QuasiAlgebraicallyClosed F)
    {n d r : ℕ}
    (hbound : r + (d + r).choose (r + 1) ≤ n)
    (P : MvPolynomial (Fin (n + 1)) F) (hP : P.IsHomogeneous d) :
    ∀ (k s : ℕ), s + k = r → ∀ B : PlaneMatrix F n s, IsPlaneIn P B →
      ∃ A : PlaneMatrix F n r, IsPlaneIn P A ∧
        LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin := by
  intro k
  induction k with
  | zero =>
    intro s hs B hB
    subst hs
    exact ⟨B, hB, le_rfl⟩
  | succ k ih =>
    intro s hs B hB
    have hsr : s < r := by omega
    obtain ⟨B1, hB1, hle1⟩ := extend_one_step h1 h2 hC1 hsr hbound P hP B hB
    obtain ⟨A, hA, hle2⟩ := ih (s + 1) (by omega) B1 hB1
    exact ⟨A, hA, hle1.trans hle2⟩

private lemma exists_zero_plane {F : Type u} [Field F]
    (hC1 : QuasiAlgebraicallyClosed F)
    {n d r : ℕ} (hd : 0 < d) (hr : 0 < r)
    (hbound : r + (d + r).choose (r + 1) ≤ n)
    (P : MvPolynomial (Fin (n + 1)) F) (hP : P.IsHomogeneous d) :
    ∃ B : PlaneMatrix F n 0, IsPlaneIn P B := by
  have hdn : d < n + 1 := by
    have h1 : d ≤ (d + 1).choose 2 := by
      have h2 : (d + 1).choose 2 = d * (d + 1) / 2 := by
        rw [Nat.choose_two_right]
        simp [mul_comm]
      rw [h2]
      have h3 : 2 * d ≤ d * (d + 1) := by nlinarith
      omega
    have h2 : (d + 1).choose 2 ≤ (d + r).choose (r + 1) := by
      have h := choose_step_le_of_lt (d := d) (s := 0) (r := r) hr
      simpa using h
    omega
  obtain ⟨x, hx0, hPx⟩ := hC1 (n + 1) d hd hdn P hP
  let B : PlaneMatrix F n 0 := fun i _ => x i
  refine ⟨B, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    funext j
    fin_cases j
    have hv0 : v 0 • x = 0 := by
      funext i
      have hi := congrFun hv i
      rw [Matrix.mulVecLin_apply] at hi
      simp only [Matrix.mulVec, dotProduct, B] at hi
      rw [Fin.sum_univ_one] at hi
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [mul_comm]
      exact hi
    exact (smul_eq_zero.mp hv0).resolve_right hx0
  · have hbind : MvPolynomial.bind₁
        (fun i => ∑ j : Fin 1, MvPolynomial.C (B i j) * MvPolynomial.X j) P =
        MvPolynomial.C (MvPolynomial.eval x P) * MvPolynomial.X (0 : Fin 1) ^ d := by
      conv_lhs => rw [P.as_sum]
      conv_rhs => rw [P.as_sum]
      rw [map_sum, map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [MvPolynomial.mem_support_iff] at hc
      have hdeg : c.sum (fun _ e => e) = d := by
        have hw := hP hc
        simpa [Finsupp.weight_apply] using hw
      simp only [MvPolynomial.bind₁_monomial, MvPolynomial.eval_monomial, Fin.sum_univ_one, B]
      rw [map_mul, ← hdeg]
      have hprod : (∏ i ∈ c.support, (MvPolynomial.C (x i) * MvPolynomial.X (0 : Fin 1)) ^ c i) =
          MvPolynomial.C (c.prod fun i e => x i ^ e) *
            MvPolynomial.X (0 : Fin 1) ^ (c.sum fun _ e => e) := by
        rw [Finsupp.prod, Finsupp.sum]
        refine Finset.induction_on c.support (by simp) ?_
        intro a t hat iht
        rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.sum_insert hat, iht,
          mul_pow, ← map_pow, map_mul, pow_add]
        ring
      rw [hprod]
      ring
    rw [hbind, hPx, map_zero, zero_mul]

end PlaneExtension

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2111_10976.main := by
  intro h1 h2 F _ hC1 n d r hd hr hbound P _ hP
  refine ⟨?_, ?_⟩
  · obtain ⟨B0, hB0⟩ := exists_zero_plane hC1 hd hr hbound P hP
    obtain ⟨A, hA, _⟩ := extend_to_r h1 h2 hC1 hbound P hP r 0 (by omega) B0 hB0
    exact ⟨A, hA⟩
  · intro s hsr B hB
    exact extend_to_r h1 h2 hC1 hbound P hP (r - s) s (by omega) B hB

end OMA.R_arxiv_2111_10976_R1


-- Credit: @longvvy

/-!
# Mixed degrees over a non-algebraically-closed C₁ field

Suppose that the forms detect every nonzero input. Compose the system on
blocks of variables. At depth t the ratio of the sum of degrees to the number
of variables is (cost / m)^t, while the number of distinct degrees grows
only polynomially. The aim is to convert this saving into a contradiction to
the equal-degree bound (Layer.bound).

A test detects inputs in a specified set. Norms compress a test, increasing
its degree. To intersect two sets, multiply the univariate polynomials whose
coefficient lists are the two tests. This adds both degrees and length bounds.
Pay.add uses Bézout to control the cost of making a common degree.

With a norm of prime degree, follow nonzero outputs through a bounded number
of levels and combine the tests backwards (Layer.prime_pay). Otherwise use
Sylow fixed fields to obtain norm degrees with gcd one. In this case a chain
of small changes of norm degree suffices at just one level (Layer.other_case).
-/

open OMA.S_arxiv_2111_10976 MvPolynomial Finset
open scoped Classical
noncomputable section
namespace DegreePacking

variable {F : Type} [Field F] {m n k d e : ℕ}

lemma sub_hom {P : MvPolynomial (Fin m) F} (hp : P.IsHomogeneous e)
    {v : Fin m → MvPolynomial (Fin n) F} (hv : ∀ i, (v i).IsHomogeneous d) :
    (bind₁ v P).IsHomogeneous (d * e) := by
  rw [P.as_sum, map_sum]
  apply IsHomogeneous.sum
  intro a ha
  have h : a.degree = e := by
    by_contra h
    exact (mem_support_iff.mp ha) (hp.coeff_eq_zero h)
  rw [bind₁_monomial]
  have ht := IsHomogeneous.prod a.support (fun i => v i ^ a i) (fun i => d * a i)
    (fun i _ => (hv i).pow _)
  rw [← Finset.mul_sum, ← Finsupp.degree_apply, h] at ht
  simpa using (isHomogeneous_C (Fin n) (coeff a P)).mul ht

lemma sub_val (P : MvPolynomial (Fin m) F) (v : Fin m → MvPolynomial (Fin n) F)
    (x : Fin n → F) : eval x (bind₁ v P) = eval (fun i => eval x (v i)) P :=
  eval₂Hom_bind₁ (RingHom.id _) _ _ _

def Normic (F : Type) [Field F] (d : ℕ) : Prop :=
  ∃ P : MvPolynomial (Fin d) F, P.IsHomogeneous d ∧
    ∀ x : Fin d → F, x ≠ 0 → eval x P ≠ 0

lemma normic_ext (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] :
    Normic F (Module.finrank F L) := by
  let b := Module.finBasis F L
  let A := Algebra.leftMulMatrix b
  let M : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (MvPolynomial (Fin (Module.finrank F L)) F) :=
    Matrix.of fun i j => ∑ t, C (A (b t) i j) * X t
  refine ⟨M.det, ?_, ?_⟩
  · rw [Matrix.det_apply']
    apply IsHomogeneous.sum
    intro σ _
    have ht := IsHomogeneous.prod univ (fun i => M (σ i) i) (fun _ => 1) (by
      intro i _
      simp only [M, Matrix.of_apply]
      apply IsHomogeneous.sum
      intro t _
      exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _))
    have hs := (isHomogeneous_C (Fin (Module.finrank F L))
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : F)).mul ht
    simpa using hs
  · intro x hx
    have he : (eval x).mapMatrix M = A (b.equivFun.symm x) := by
      rw [Module.Basis.equivFun_symm_apply, map_sum]
      ext i j
      simp [M, RingHom.mapMatrix_apply, Matrix.sum_apply, mul_comm]
    rw [RingHom.map_det, he, ← Algebra.norm_eq_matrix_det]
    exact Algebra.norm_ne_zero_iff.mpr (fun h => hx (b.equivFun.symm.injective (h.trans (map_zero _).symm)))

lemma normic_one (F : Type) [Field F] : Normic F 1 := by
  refine ⟨X 0, isHomogeneous_X _ _, fun x hx => ?_⟩
  rw [eval_X]
  exact fun h => hx (funext fun i => by rw [Subsingleton.elim i 0]; exact h)

lemma Normic.mul (ha : Normic F m) (hb : Normic F n) : Normic F (m * n) := by
  obtain ⟨P,hP,hp⟩ := ha
  obtain ⟨Q,hQ,hq⟩ := hb
  let E : Fin m × Fin n ≃ Fin (m * n) := Fintype.equivFinOfCardEq (by simp)
  let v := fun i j => X (R := F) (E (i,j))
  refine ⟨bind₁ (fun i => bind₁ (v i) Q) P, ?_, fun x hx => ?_⟩
  · conv_rhs => rw [mul_comm]
    apply sub_hom hP
    intro i
    simpa using sub_hom hQ (v := v i) (d := 1) (fun _ => isHomogeneous_X _ _)
  · rw [sub_val]
    apply hp
    intro h
    apply hx
    funext z
    obtain ⟨⟨i,j⟩,rfl⟩ := E.surjective z
    have hi := congrFun h i
    simp only [sub_val, v, eval_X, Pi.zero_apply] at hi
    exact congrFun (not_ne_iff.mp (mt (hq _) (not_ne_iff.mpr hi))) j

lemma Normic.pow (ha : Normic F m) (t : ℕ) : Normic F (m^t) := by
  induction t with
  | zero => simpa using normic_one F
  | succ t ih => rw [pow_succ]; exact ih.mul ha

/-- Iterated substitution. Keep the multiplicities separately from the degrees. -/
structure Layer (F : Type) [Field F] (n : ℕ) where
  idx : Type
  fin : Fintype idx
  deg : idx → ℕ
  form : idx → MvPolynomial (Fin n) F
  hom : ∀ i, (form i).IsHomogeneous (deg i)
  detects : ∀ x : Fin n → F, x ≠ 0 → ∃ i, eval x (form i) ≠ 0

local instance layerFintype (g : Layer F n) : Fintype g.idx := g.fin

def Layer.cost (g : Layer F n) := ∑ i, g.deg i

def Layer.next (g : Layer F n) (f : Layer F m) : Layer F (n*m) :=
  let E : Fin m × Fin n ≃ Fin (n*m) := finProdFinEquiv.trans (finCongr (mul_comm _ _))
  let v := fun i j => X (R := F) (E (i,j))
  { idx := g.idx × f.idx
    fin := inferInstance
    deg := fun z => g.deg z.1 * f.deg z.2
    form := fun z => bind₁ (fun i => bind₁ (v i) (g.form z.1)) (f.form z.2)
    hom := by
      intro z
      apply sub_hom (f.hom _)
      intro i
      simpa using sub_hom (g.hom z.1) (v := v i) (d := 1) (fun _ => isHomogeneous_X _ _)
    detects := by
      intro x hx
      obtain ⟨z,hz⟩ := Function.ne_iff.mp hx
      obtain ⟨⟨i,j⟩,rfl⟩ := E.surjective z
      obtain ⟨t,ht⟩ := g.detects (fun u => x (E (i,u))) (fun he => hz (congrFun he j))
      obtain ⟨l,hl⟩ := f.detects (fun a => eval (fun u => x (E (a,u))) (g.form t))
        (fun he => ht (congrFun he i))
      exact ⟨(t,l), by simpa only [sub_val, v, eval_X] using hl⟩ }

def Layer.iter (f : Layer F m) : (r : ℕ) → Layer F (m^r)
  | 0 => { idx := Unit, fin := inferInstance, deg := fun _ => 1, form := fun _ => X 0
           hom := fun _ => isHomogeneous_X _ _
           detects := by
             intro x hx
             refine ⟨(), ?_⟩
             rw [eval_X]
             exact fun h => hx (funext fun i => by rw [show i = 0 by apply Fin.ext; have := i.isLt; simp at this; exact congrArg Fin.val this]; exact h) }
  | r+1 => (f.iter r).next f

lemma Layer.iter_cost (f : Layer F m) (r : ℕ) : (f.iter r).cost = f.cost^r := by
  induction r with
  | zero => change (∑ _ : Unit, (1 : ℕ)) = _; simp
  | succ r ih =>
    conv_rhs => rw [pow_succ, ← ih]
    change (∑ i : (f.iter r).idx × f.idx, (f.iter r).deg i.1 * f.deg i.2) = _
    rw [Fintype.sum_prod_type]
    unfold cost
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm]

lemma Layer.iter_dvd (f : Layer F m) {B : ℕ} (hb : ∀ i, f.deg i ∣ B) (r : ℕ) :
    ∀ i, (f.iter r).deg i ∣ B^r := by
  induction r with
  | zero => intro i; exact one_dvd _
  | succ r ih =>
    intro i
    exact mul_dvd_mul (ih i.1) (hb i.2)

lemma Layer.iter_const (f : Layer F m) (he : ∀ i, f.deg i = e) (r : ℕ) :
    ∀ i, (f.iter r).deg i = e^r := by
  induction r with
  | zero => intro i; rfl
  | succ r ih =>
    intro i
    exact congrArg₂ (· * ·) (ih i.1) (he i.2)

lemma Layer.iter_degset (f : Layer F m) (r : ℕ) :
    (univ.image (f.iter r).deg).card ≤ (r+1)^(Fintype.card f.idx) := by
  let g := fun a : f.idx → Fin (r+1) => ∏ i, f.deg i ^ (a i).val
  have h : ∀ t : ℕ, ∀ z, ∃ a : f.idx → ℕ, (∀ i, a i ≤ t) ∧
      (f.iter t).deg z = ∏ i, f.deg i ^ a i := by
    intro t
    induction t with
    | zero => intro z; exact ⟨fun _ => 0, fun _ => le_rfl, by simp [iter]⟩
    | succ t ih =>
      intro z
      obtain ⟨a,ha,he⟩ := ih z.1
      refine ⟨fun i => a i + if z.2 = i then 1 else 0,
        fun i => Nat.add_le_add (ha i) (by split <;> simp), ?_⟩
      change (f.iter t).deg z.1 * f.deg z.2 = _
      simp only [he, pow_add, prod_mul_distrib]
      simp
  have hs : univ.image (f.iter r).deg ⊆ univ.image g := by
    intro d hd
    obtain ⟨z,_,rfl⟩ := mem_image.mp hd
    obtain ⟨a,ha,he⟩ := h r z
    exact mem_image.mpr ⟨fun i => ⟨a i, Nat.lt_succ_of_le (ha i)⟩, mem_univ _, he.symm⟩
  simpa [Fintype.card_fun] using (card_le_card hs).trans card_image_le

open Filter

lemma saving (a b : ℕ) (h : a < b) (C k : ℕ) :
    ∀ᶠ r : ℕ in atTop, C * r^k * a^r < b^r := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (Nat.zero_le _).trans_lt h
  have hh : (a : ℝ) / b < 1 := (div_lt_one hb).mpr (by exact_mod_cast h)
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (by positivity : (0 : ℝ) ≤ a / b) hh).const_mul (C : ℝ)
  filter_upwards [lim.eventually_lt_const (by simp : (C : ℝ) * 0 < 1)] with i hi
  simp only [div_pow, ← mul_assoc, ← mul_div_assoc] at hi
  have hj := (div_lt_one (pow_pos hb i)).mp hi
  exact_mod_cast hj

lemma Layer.bound (f : Layer F n) (hf : ∀ i, f.deg i = d)
    (hd : 0 < d) (hF : QuasiAlgebraicallyClosed F)
    (hN : Normic F m) (hm : 1 < m) : n ≤ f.cost := by
  by_contra! he
  obtain ⟨r,hr⟩ := (saving f.cost n he m 0).exists
  simp only [pow_zero,mul_one] at hr
  let g := f.iter r
  let s := Fintype.card g.idx
  have eq : f.cost^r = s * d^r := by
    rw [← f.iter_cost r]
    change (∑ i : g.idx, g.deg i) = _
    simp only [show ∀ i, g.deg i = d^r from f.iter_const hf r, sum_const, card_univ, smul_eq_mul]
    rfl
  rw [eq] at hr
  have hs : 0 < s := by
    by_contra! hh
    have hn : 0 < n^r := lt_of_le_of_lt (Nat.zero_le _) hr
    obtain ⟨i,_⟩ := g.detects (fun _ => 1) (fun h => one_ne_zero (congrFun h ⟨0,hn⟩))
    exact (Nat.not_lt_of_ge hh) (Fintype.card_pos_iff.mpr ⟨i⟩)
  let q := Nat.log m s + 1
  have lt : s ≤ m^q := (Nat.lt_pow_succ_log_self hm s).le
  have ub : m^q ≤ m * s := by
    rw [show m^q = m * m^(Nat.log m s) from pow_succ' _ _]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self m hs.ne')
  let E := Fintype.equivFin g.idx
  let V (i : Fin (m^q)) := if h : i.val < s then g.form (E.symm ⟨i,h⟩) else 0
  have hv : ∀ i, (V i).IsHomogeneous (d^r) := by
    intro i
    unfold V
    split
    · rename_i h
      exact (show ∀ j, g.deg j = d^r from f.iter_const hf r) (E.symm ⟨i,h⟩) ▸
        g.hom (E.symm ⟨i,h⟩)
    · exact isHomogeneous_zero _ _ _
  obtain ⟨P,hP,hp⟩ := hN.pow q
  have hlt : d^r * m^q < n^r := by
    calc
      _ ≤ d^r * (m*s) := by gcongr
      _ = m * (s * d^r) := by ring
      _ < _ := hr
  obtain ⟨x,hx,hzero⟩ := hF _ _ (Nat.mul_pos (pow_pos hd _) (pow_pos (by omega) _))
    hlt _ (sub_hom hP hv)
  rw [sub_val] at hzero
  obtain ⟨i,hi⟩ := g.detects x hx
  refine hp _ (fun h => hi ?_) hzero
  have h' := congrFun h ⟨(E i).val,lt_of_lt_of_le (E i).isLt lt⟩
  simpa only [V, dif_pos (show (E i).val < s from (E i).isLt), Fin.eta,
    Equiv.symm_apply_apply, Pi.zero_apply] using h'


/-- A family of at most r forms detecting all the inputs satisfying P. -/
def Test (d r : ℕ) (P : (Fin n → F) → Prop) : Prop :=
  ∃ v : Fin r → MvPolynomial (Fin n) F, (∀ i, (v i).IsHomogeneous d) ∧
    ∀ x, P x → ∃ i, eval x (v i) ≠ 0

variable {r s l : ℕ} {P Q : (Fin n → F) → Prop}

lemma toTest {ι : Type} [Fintype ι] (v : ι → MvPolynomial (Fin n) F)
    (hv : ∀ i, (v i).IsHomogeneous d) (hp : ∀ x, P x → ∃ i, eval x (v i) ≠ 0)
    (hle : Fintype.card ι ≤ r) : Test d r P := by
  let E := Fintype.equivFin ι
  refine ⟨fun i => if h : i.val < Fintype.card ι then v (E.symm ⟨i,h⟩) else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · apply hv
    · exact isHomogeneous_zero _ _ _
  · intro x hx
    obtain ⟨i,hi⟩ := hp x hx
    refine ⟨⟨(E i).val, lt_of_lt_of_le (E i).isLt hle⟩, ?_⟩
    simpa only [dif_pos (E i).isLt, Fin.eta, Equiv.symm_apply_apply] using hi

lemma Test.weaken (h : Test d r P) (hr : r ≤ s) (hp : ∀ x, Q x → P x) : Test d s Q := by
  obtain ⟨f,hf,h⟩ := h
  exact toTest f hf (fun x hx => h x (hp x hx)) (by simpa using hr)

lemma Test.pack (h : Test d r P) (ha : Normic F l) (hr : r ≤ s*l) :
    Test (d*l) s P := by
  obtain ⟨f,hf,h⟩ := h.weaken hr (Q := P) (fun _ a => a)
  obtain ⟨u,hu,hn⟩ := ha
  let E : Fin s × Fin l ≃ Fin (s*l) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun i => bind₁ (fun j => f (E (i,j))) u, fun _ => sub_hom hu (fun _ => hf _), ?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := h x hx
  obtain ⟨⟨i,j⟩,rfl⟩ := E.surjective z
  refine ⟨i, ?_⟩
  rw [sub_val]
  exact hn _ (fun he => hz (congrFun he j))

lemma Test.power (h : Test d r P) (a : ℕ) : Test (d*a) r P := by
  obtain ⟨v,hv,h⟩ := h
  refine ⟨fun i => v i ^ a, fun i => (hv i).pow _, fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := h x hx
  exact ⟨i, by rw [map_pow]; exact pow_ne_zero _ hi⟩

lemma Test.meet (h : Test d r P) (h' : Test e s Q) :
    Test (d+e) (r+s) (fun x => P x ∧ Q x) := by
  obtain ⟨a,ha,pa⟩ := h
  obtain ⟨b,hb,pb⟩ := h'
  let t (z : Fin (r+s)) := (univ : Finset (Fin r × Fin s)).filter
    (fun ij => ij.1.val + ij.2.val = z.val)
  refine ⟨fun z => ∑ ij ∈ t z, a ij.1 * b ij.2,
    fun _ => IsHomogeneous.sum _ _ _ (fun _ _ => (ha _).mul (hb _)), ?_⟩
  rintro x ⟨hx,hy⟩
  obtain ⟨i,hi,mi⟩ := Nat.findX (show ∃ i : ℕ, ∃ h : i < r, eval x (a ⟨i,h⟩) ≠ 0 by
    obtain ⟨i,h⟩ := pa x hx; exact ⟨_,i.isLt,h⟩)
  obtain ⟨j,hj,mj⟩ := Nat.findX (show ∃ j : ℕ, ∃ h : j < s, eval x (b ⟨j,h⟩) ≠ 0 by
    obtain ⟨j,h⟩ := pb x hy; exact ⟨_,j.isLt,h⟩)
  obtain ⟨ir,hi⟩ := hi
  obtain ⟨js,hj⟩ := hj
  let z : Fin (r+s) := ⟨i+j,by omega⟩
  refine ⟨z, ?_⟩
  rw [map_sum, Finset.sum_eq_single_of_mem (⟨i,ir⟩,⟨j,js⟩)
    (by simp [t,z] : (⟨i,ir⟩,⟨j,js⟩) ∈ t z)]
  · rw [map_mul]
    exact mul_ne_zero hi hj
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩ huv hne
    simp only [t,z,mem_filter] at huv
    rw [map_mul]
    by_cases h : u < i
    · exact mul_eq_zero.mpr (.inl (not_ne_iff.mp fun he => mi u h ⟨hu,he⟩))
    · have h' : v < j := by
        by_contra! hn
        obtain rfl : u = i := by omega
        obtain rfl : v = j := by omega
        exact hne rfl
      exact mul_eq_zero.mpr (.inr (not_ne_iff.mp fun he => mj v h' ⟨hv,he⟩))

lemma Test.join {ι : Type} [Fintype ι] (p : ι → (Fin n → F) → Prop)
    (h : ∀ i, Test d r (p i)) : Test d (Fintype.card ι * r) (fun x => ∃ i, p i x) := by
  choose v hv hp using h
  apply toTest (fun z : ι × Fin r => v z.1 z.2) (fun z => hv _ _) _ (by simp)
  rintro x ⟨i,hi⟩
  obtain ⟨j,hj⟩ := hp i x hi
  exact ⟨(i,j),hj⟩

lemma Test.lower (h : Test d r (fun x : Fin n → F => x ≠ 0)) (hd : 0 < d)
    (hF : QuasiAlgebraicallyClosed F) (hN : Normic F m) (hm : 1 < m) :
    n ≤ r*d := by
  obtain ⟨v,hv,h⟩ := h
  let g : Layer F n := ⟨Fin r,inferInstance,fun _ => d,v,hv,h⟩
  have hi := g.bound (d := d) (fun _ => rfl) hd hF hN hm
  change n ≤ (∑ _ : Fin r, d) at hi
  simpa using hi


/-- A hit at level t means that some block has a nonzero output in degree d. -/
def block (x : Fin n → F) (t b : ℕ) (i : Fin t) : F :=
  if h : i.val + t*b < n then x ⟨_,h⟩ else 0

def Layer.Hit (f : Layer F m) (t d : ℕ) (x : Fin n → F) : Prop :=
  ∃ b : Fin (n / m^t), ∃ i : (f.iter t).idx, (f.iter t).deg i = d ∧
    eval (block x (m^t) b) ((f.iter t).form i) ≠ 0

lemma Layer.start (f : Layer F m) {t : ℕ} (ht : m^t ∣ n) {x : Fin n → F} (hx : x ≠ 0) :
    ∃ d, f.Hit t d x := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hx
  have hm : 0 < m^t := Nat.pos_of_dvd_of_pos ht ((Nat.zero_le _).trans_lt a.isLt)
  let b : Fin (n / m^t) := ⟨a.val / m^t, by
    rw [Nat.div_lt_iff_lt_mul hm, Nat.div_mul_cancel ht]
    exact a.isLt⟩
  have nz : block x (m^t) b ≠ 0 := by
    intro h
    have he := congrFun h ⟨a.val % m^t, Nat.mod_lt _ hm⟩
    simp only [block,b,Nat.mod_add_div,dif_pos a.isLt,Fin.eta,Pi.zero_apply] at he
    exact ha he
  obtain ⟨i,hi⟩ := (f.iter t).detects _ nz
  exact ⟨_,b,i,rfl,hi⟩

lemma Layer.Hit.step {f : Layer F m} {t : ℕ} {x : Fin n → F} {B : ℕ}
    (h : f.Hit t d x) (hm : 0 < m) (hb : ∀ i, f.deg i ∣ B) (hn : m^(t+1) ∣ n) :
    ∃ u, u ∣ B ∧ f.Hit (t+1) (d*u) x := by
  obtain ⟨b,i,rfl,hi⟩ := h
  let c : Fin (n / m^(t+1)) := ⟨b.val / m, by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact Nat.div_lt_iff_lt_mul hm |>.mpr (by
      have hd : m ∣ n / m^t := by
        have h1 := hn
        rw [pow_succ] at h1
        obtain ⟨a, ha⟩ := h1
        rw [ha, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hm t)]
        exact dvd_mul_right _ _
      rw [Nat.div_mul_cancel hd]
      exact b.isLt)⟩
  let j : Fin m := ⟨b.val % m, Nat.mod_lt _ hm⟩
  let E : Fin m × Fin (m^t) ≃ Fin (m^t*m) :=
    finProdFinEquiv.trans (finCongr (mul_comm _ _))
  let y := block x (m^t*m) c
  have he : (fun u => y (E (j,u))) = block x (m^t) b := by
    funext u
    have ee : (E (j,u)).val + m^t*m*c.val = u.val + m^t*b.val := by
      simp only [E,Equiv.trans_apply,finCongr_apply,Fin.val_cast,finProdFinEquiv_apply_val,j,c]
      rw [add_assoc, mul_assoc, ← mul_add, Nat.mod_add_div]
    unfold y block
    simp only [ee]
  obtain ⟨l,hl⟩ := f.detects (fun v => eval (fun u => y (E (v,u))) ((f.iter t).form i))
    (fun h => hi (by rw [← he]; exact congrFun h j))
  refine ⟨_,hb l,c,(i,l),rfl,?_⟩
  change eval y (bind₁ (fun v => bind₁ (fun u => X (E (v,u))) ((f.iter t).form i)) (f.form l)) ≠ 0
  simpa only [sub_val,eval_X] using hl

lemma Layer.Hit.advance {f : Layer F m} {t : ℕ} {x : Fin n → F} {B : ℕ}
    (h : f.Hit t d x) (hm : 0 < m) (hb : ∀ i, f.deg i ∣ B)
    (j : ℕ) (hn : m^(t+j) ∣ n) : ∃ u, u ∣ B^j ∧ f.Hit (t+j) (d*u) x := by
  induction j with
  | zero => exact ⟨1,by simp,by simpa using h⟩
  | succ j ih =>
    obtain ⟨u,hu,h⟩ := ih ((Nat.pow_dvd_pow m (by omega : t+j ≤ t+j.succ)).trans hn)
    obtain ⟨v,hv,ht⟩ := h.step hm hb hn
    exact ⟨u*v,mul_dvd_mul hu hv,by rw [← mul_assoc]; exact ht⟩

lemma Layer.hit_test (f : Layer F m) (t : ℕ) (hd : 0 < d) (hm : 0 < m)
    (hn : n * f.cost^t ≤ r * d * m^t) :
    Test d r (f.Hit (n := n) t d) := by
  let g := f.iter t
  let J := {i : g.idx // g.deg i = d}
  let I := Fin (n / m^t) × J
  let v (b : Fin (n / m^t)) (i : Fin (m^t)) : MvPolynomial (Fin n) F :=
    if h : i.val + m^t*b.val < n then X ⟨_,h⟩ else 0
  apply toTest (ι := I) (fun z => bind₁ (v z.1) (g.form z.2.1))
  · intro z
    have he := g.hom z.2.val
    rw [z.2.property] at he
    simpa using sub_hom he (v := v z.1) (d := 1) (by
      intro i
      unfold v
      split
      · exact isHomogeneous_X _ _
      · exact isHomogeneous_zero _ _ _)
  · rintro x ⟨b,i,hi,h⟩
    refine ⟨(b,⟨i,hi⟩),?_⟩
    rw [sub_val]
    have he : (fun i => eval x (v b i)) = block x (m^t) b := by
      funext i
      unfold v block
      split <;> simp
    rw [he]
    exact h
  · have hJ : Fintype.card J * d ≤ f.cost^t := by
      rw [← Layer.iter_cost]
      have h : (∑ i : J, g.deg i.val) ≤ g.cost :=
        by
          have hh := Fintype.sum_subtype_add_sum_subtype (fun i => g.deg i = d) g.deg
          exact Nat.le.intro hh
      simp only [show ∀ i : J, g.deg i.val = d from fun i => i.property,
        sum_const, card_univ, smul_eq_mul] at h
      exact h
    rw [show Fintype.card I = n / m^t * Fintype.card J from by simp [I]]
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hd (pow_pos hm t))
    calc
      _ = n / m^t * m^t * (Fintype.card J * d) := by ring
      _ ≤ n * f.cost^t := Nat.mul_le_mul (Nat.div_mul_le_self _ _) hJ
      _ ≤ _ := by rwa [← mul_assoc]


/-- Carry a residue forward, spending at most T copies of the new degree. -/
lemma carry {a b u T : ℕ} (ht : 0 < T) (htb : b ∣ a*T)
    (h : a.gcd b ∣ u) (hu : a*T ≤ u) :
    ∃ v ≤ T, b ∣ u - a*v := by
  obtain ⟨w, hw⟩ := h
  let z := a.gcdA b * (w : ℤ)
  have he : (b : ℤ) ∣ (u : ℤ) - a*z := by
    refine ⟨a.gcdB b * (w : ℤ), ?_⟩
    rw [hw, Nat.cast_mul, Nat.gcd_eq_gcd_ab]
    unfold z
    ring
  let v := (z % (T : ℤ)).toNat
  have ht' : (0 : ℤ) < T := by exact_mod_cast ht
  have ev : (v : ℤ) = z % (T : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ ht'.ne')
  have hv : v ≤ T := by
    have := Int.emod_lt_of_pos z ht'
    omega
  have hsub : (b : ℤ) ∣ (a : ℤ) * (z - v) := by
    have hh : (T : ℤ) ∣ z - v := Int.modEq_iff_dvd.mp (by rw [ev]; exact Int.mod_modEq _ _)
    exact dvd_trans (show (b : ℤ) ∣ a * (T : ℤ) by exact_mod_cast htb) (mul_dvd_mul_left _ hh)
  refine ⟨v,hv,?_⟩
  have le := (Nat.mul_le_mul_left a hv).trans hu
  have hh := dvd_add he hsub
  rw [show (u : ℤ) - a*z + a*(z-v) = ↑(u-a*v) by rw [Nat.cast_sub le, Nat.cast_mul]; ring] at hh
  exact_mod_cast hh

def Pay (P : (Fin n → F) → Prop) (d L r : ℕ) : Prop :=
  ∀ u : ℕ, d ∣ u → L ≤ u → Test u r P

lemma Test.pay (h : Test d r P) : Pay P d 0 r := by
  rintro u ⟨v,rfl⟩ _
  exact h.power v

variable {L T : ℕ}

lemma Pay.add (h : Pay P d L r) (he : Test e s P) (ht : 0 < T) (hb : d ∣ e*T) :
    Pay P (e.gcd d) (L+e*T) (s+r) := by
  intro u hu hl
  obtain ⟨v,hv,hb'⟩ := carry ht hb hu (by omega)
  have hs := Nat.mul_le_mul_left e hv
  have hh := (he.power v).meet (h _ hb' (by omega))
  rw [Nat.add_sub_of_le (by omega : e*v ≤ u)] at hh
  exact hh.weaken le_rfl (fun _ hx => ⟨hx,hx⟩)

lemma Pay.mono (h : Pay P d L r) {L' : ℕ} (hl : L ≤ L') (hr : r ≤ s) : Pay P d L' s :=
  fun u hu he => (h u hu (hl.trans he)).weaken hr (fun _ hx => hx)

lemma Layer.pack_hit (f : Layer F m) (t : ℕ) (hd : 0 < d) (hm : 0 < m)
    (hn : n * f.cost^t ≤ r * (d*l) * m^t) (hl : Normic F l) :
    Test (d*l) r (f.Hit (n := n) t d) := by
  apply Test.pack _ hl (le_refl _)
  apply f.hit_test _ hd hm
  rwa [show r*l*d = r*(d*l) by ring]

/-- Fit the largest power of p below the budget. -/
def fit (p W d : ℕ) := Nat.log p (W / d)
lemma fit_le {p W : ℕ} (_hp : 1 < p) (hd : 0 < d) (h : d ≤ W) :
    d*p^(fit p W d) ≤ W := by
  rw [mul_comm, ← Nat.le_div_iff_mul_le hd]
  exact Nat.pow_log_le_self p (Nat.div_pos h hd).ne'

lemma le_fit {p W : ℕ} (hp : 1 < p) (hd : 0 < d) :
    W < d*p^(fit p W d)*p := by
  rw [mul_assoc, ← pow_succ, mul_comm, ← Nat.div_lt_iff_lt_mul hd]
  exact Nat.lt_pow_succ_log_self hp _

lemma fit_mono {p W : ℕ} (_hp : 1 < p) (hd : 0 < d) (he : d ≤ e) :
    fit p W e ≤ fit p W d :=
  Nat.log_mono_right (Nat.div_le_div_left he hd)


variable {B C H K R S U W Z p q t w : ℕ}

lemma Test.cover (D : Finset ℕ) (A : ℕ → (Fin n → F) → Prop)
    (hc : D.card ≤ S) (hr : S*r ≤ s) (ha : ∀ x, P x → ∃ i ∈ D, A i x)
    (hh : ∀ i ∈ D, Test d r (A i)) : Test d s P := by
  have ht := Test.join (fun i : D => A i.val) (fun i => hh i.val i.property)
  apply ht.weaken
  · rw [Fintype.card_coe]
    exact (Nat.mul_le_mul_right _ hc).trans hr
  · intro x hx
    obtain ⟨i,hi,he⟩ := ha x hx
    exact ⟨⟨i,hi⟩,he⟩

def Layer.pool (f : Layer F m) (t : ℕ) := univ.image (f.iter t).deg

lemma Layer.Hit.mem {f : Layer F m} {x : Fin n → F} (h : f.Hit t d x) : d ∈ f.pool t := by
  obtain ⟨_,i,hi,_⟩ := h
  exact mem_image.mpr ⟨i,mem_univ _,hi⟩

lemma Layer.dvd_of_mem (f : Layer F m) (hb : ∀ i, f.deg i ∣ B) (hd : d ∈ f.pool t) :
    d ∣ B^t := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  exact f.iter_dvd hb _ i

lemma Layer.cheap (f : Layer F m) (hm : 0 < m) (hd : 0 < d) (hl : Normic F l)
    (hk : K ≤ d*l*C) (hc : H*C*f.cost^t ≤ m^t) :
    Test (d*l) w (f.Hit (n := w*K*H) t d) := by
  apply f.pack_hit t hd hm _ hl
  calc
    _ ≤ w*(d*l*C)*H*f.cost^t := by gcongr
    _ = w*(d*l)*(H*C*f.cost^t) := by ring
    _ ≤ _ := by gcongr

lemma Layer.finish (f : Layer F m) (hF : QuasiAlgebraicallyClosed F)
    (hN : Normic F p) (hp : 1 < p) (hk : 0 < K) (hw : 0 < w)
    (ht : m^t ∣ w) (hc : (f.pool t).card ≤ S) (hr : S*r < H)
    (h : ∀ d ∈ f.pool t, Test K (w*r) (f.Hit (n := w*K*H) t d)) : False := by
  have hh : Test K (w*(S*r)) (fun x : Fin (w*K*H) → F => x ≠ 0) := by
    apply Test.cover _ _ hc (le_of_eq (show S*(w*r) = w*(S*r) by ring)) _ h
    intro x hx
    obtain ⟨d,hd⟩ := f.start (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht _) _) hx
    exact ⟨d,hd.mem,hd⟩
  apply (hh.lower hk hF hN hp).not_gt
  rw [mul_right_comm w K H]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hr hw) hk

lemma cap_form (hp : p.Prime) (hd : d ∣ U) (hU : 0 < U) (a : ℕ) :
    ∃ b ≤ a, (d*p^a).gcd U = d*p^b := by
  obtain ⟨z,hz⟩ := Nat.dvd_gcd (dvd_mul_right d (p^a)) hd
  have hz' := Nat.gcd_dvd_left (d*p^a) U
  rw [hz] at hz'
  obtain ⟨b,hb,rfl⟩ := (Nat.dvd_prime_pow hp).mp
    (Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_dvd_of_pos hd hU) hz')
  exact ⟨b,hb,hz⟩

lemma cap_large {A : ℕ} (hp : p.Prime) (hd : d ∣ U) (hU : 0 < U)
    (ha : p^A ∣ U) (a : ℕ) :
    (d*p^a).gcd U = d*p^a ∨ p^A ∣ (d*p^a).gcd U := by
  obtain ⟨b,hb,hg⟩ := cap_form hp hd hU a
  rcases hb.eq_or_lt with rfl | hlt
  · exact Or.inl hg
  right
  let g := (d*p^a).gcd U
  obtain ⟨z,hz⟩ : g ∣ U := Nat.gcd_dvd_right _ _
  have hgp : g*p ∣ d*p^a := by
    change (d*p^a).gcd U * p ∣ _
    rw [hg, mul_assoc, ← pow_succ]
    exact mul_dvd_mul_left _ (pow_dvd_pow p hlt)
  have hc : p.Coprime z := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have h' : g*p ∣ g := Nat.dvd_gcd hgp (hz.symm ▸ mul_dvd_mul_left g h : g*p ∣ U)
    have hg0 : 0 < g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) hU
    exact (Nat.mul_lt_mul_of_pos_left hp.one_lt hg0).not_ge
      (by simpa using Nat.le_of_dvd hg0 h')
  exact (hc.pow_left A).dvd_of_dvd_mul_right (hz ▸ ha : p^A ∣ g*z)

lemma extend_bound {a b x i j : ℕ} (h : a ≤ b) (hij : i ≤ j) (hi : x*a^i ≤ b^i) :
    x*a^j ≤ b^j := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add, pow_add, ← mul_assoc]
  exact Nat.mul_le_mul hi (Nat.pow_le_pow_left h z)

/-- Packing with a norm of prime degree. The cap U limits the p-part of the
last degree. At intermediate levels it records which residues are affordable. -/
lemma Layer.prime_pay (f : Layer F m) (hm : 0 < m) (hp : p.Prime) (hN : Normic F p)
    (hb : ∀ i, f.deg i ∣ B) (hb0 : 0 < B) (hU : 0 < U) (hBU : B^R ∣ U)
    (hW : B^R ≤ W) (hC : ∀ g, 0 < g → p^C ∣ g → W ≤ g*L) (hCU : p^C ∣ U)
    (hL : 0 < L) (hw : m^R ∣ w)
    (hS : ∀ t ≤ R, (f.pool t).card ≤ S) (hS0 : 0 < S)
    (hc : f.cost ≤ m)
    (hend : H*(p*Z*L)*f.cost^R ≤ m^R)
    (a j : ℕ) (ht : t + a*j = R) (hd : d ∈ f.pool t)
    (hs : H*(p*Z)*f.cost^t ≤ m^t) :
    Pay (f.Hit (n := w*(W*Z)*H) t d) ((d*p^fit p W d).gcd U)
      (a*(W*B^j)) (w*(2*S)^a) := by
  induction a generalizing t d with
  | zero =>
    simp only [zero_mul, add_zero] at ht
    subst t
    have hu := dvd_trans (f.dvd_of_mem hb hd) hBU
    have hd0 := Nat.pos_of_dvd_of_pos hu hU
    obtain ⟨b,_,hg⟩ := cap_form hp hu hU (fit p W d)
    have he : W*Z ≤ d*p^b*(p*Z*L) := by
      rw [← hg]
      rcases cap_large hp hu hU hCU (fit p W d) with h|h
      · rw [h]
        calc
          _ ≤ d*p^fit p W d*p*Z*L :=
            (Nat.mul_le_mul_right _ (le_fit hp.one_lt hd0).le).trans
              (Nat.le_mul_of_pos_right _ hL)
          _ = _ := by ring
      · calc
          _ ≤ (d*p^fit p W d).gcd U*L*Z*p :=
            (Nat.mul_le_mul_right _ (hC _ (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) hU) h)).trans (Nat.le_mul_of_pos_right _ hp.pos)
          _ = _ := by ring
    rw [hg,zero_mul,pow_zero,mul_one]
    exact (f.cheap hm hd0 (hN.pow b) he hend).pay
  | succ a ih =>
    rw [Nat.succ_mul] at ht
    have ht' : t+j+a*j = R := by omega
    have htr : t+j ≤ R := by omega
    have hdu := dvd_trans (f.dvd_of_mem hb hd) (pow_dvd_pow B (show t ≤ R by omega))
    have hd0 := Nat.pos_of_dvd_of_pos hdu (pow_pos hb0 R)
    have hdW := (Nat.le_of_dvd (pow_pos hb0 R) hdu).trans hW
    let A := d*p^fit p W d
    have ha : W*Z ≤ A*(p*Z) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right Z (le_fit hp.one_lt hd0).le
    have hp' : Test A w (f.Hit (n := w*(W*Z)*H) t d) :=
      f.cheap hm hd0 (hN.pow _) ha hs
    let D := (f.pool (t+j)).filter (fun e => e ∣ d*B^j ∧ d ≤ e)
    let Y := fun e x => f.Hit (n := w*(W*Z)*H) t d x ∧ f.Hit (t+j) e x
    intro u hu hle
    apply Test.cover D Y ((card_filter_le _ _).trans (hS _ htr))
      (r := w+w*(2*S)^a)
    · have hw' : w ≤ w*(2*S)^a := Nat.le_mul_of_pos_right _ (by positivity)
      calc
        _ ≤ S*(w*(2*S)^a+w*(2*S)^a) := by gcongr
        _ = _ := by rw [pow_succ]; ring
    · intro x hx
      have hn := dvd_trans (pow_dvd_pow m htr) hw
      obtain ⟨z,hz,hy⟩ := hx.advance hm hb j
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _)
      exact ⟨d*z,mem_filter.mpr ⟨hy.mem,mul_dvd_mul_left d hz,
        Nat.le_mul_of_pos_right _ (Nat.pos_of_dvd_of_pos hz (pow_pos hb0 _))⟩,hx,hy⟩
    · intro e he
      obtain ⟨he',hed,hde⟩ := mem_filter.mp he
      have hi := ih ht' he' (extend_bound hc (Nat.le_add_right t j) hs)
      let G := (e*p^fit p W e).gcd U
      have hi' : Pay (Y e) G (a*(W*B^j)) (w*(2*S)^a) :=
        fun v hv hv' => (hi v hv hv').weaken le_rfl (fun _ hx => hx.2)
      have hdiv : G ∣ A*B^j := by
        unfold A
        rw [mul_right_comm]
        exact dvd_trans (Nat.gcd_dvd_left _ _)
          (mul_dvd_mul hed (pow_dvd_pow p (fit_mono hp.one_lt hd0 hde)))
      apply hi'.add (hp'.weaken (s := w) le_rfl (fun _ hx => hx.1))
        (pow_pos hb0 j) hdiv u
      · exact dvd_trans (Nat.dvd_gcd (Nat.gcd_dvd_left A G)
          (dvd_trans (Nat.gcd_dvd_right A G) (Nat.gcd_dvd_right _ _))) hu
      · rw [Nat.succ_mul] at hle
        exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
          (fit_le hp.one_lt hd0 hdW)) _) hle

lemma saving_pow (a b : ℕ) (h : a < b) (B : ℕ) :
    ∃ j : ℕ, B*a^j < b^j := by
  obtain ⟨j,hj⟩ := (saving a b h B 0).exists
  exact ⟨j,by simpa using hj⟩

lemma prime_parameters (a m B p k : ℕ) (h : a < m) :
    ∃ j c t S : ℕ, ((j+c*t)+1)^k ≤ S ∧ 0 < S ∧
      (2*S)^(c+1)*(p*((c+1)*B^t))*a^j ≤ m^j ∧
      (2*S)^(c+1)*(p*((c+1)*B^t)*B^j)*a^(j+c*t) ≤ m^(j+c*t) := by
  obtain ⟨i,hi⟩ := saving_pow _ _ h B
  obtain ⟨c,hc⟩ := saving_pow _ _ h (B^(i+1))
  have hc' : B^(i+1)*a^(i+c) < m^(i+c) := by
    rw [add_comm i c, pow_add a, pow_add m, ← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le i))
      (Nat.mul_lt_mul_of_pos_right hc (pow_pos (show 0 < m by omega) i))
  let D := i+c+1
  let A := (2*D^k)^(c+1)*p*(c+1)
  obtain ⟨t,h1,h2,ht⟩ := ((saving _ _ hi A (k*(c+1))).and
    ((saving _ _ hc' A (k*(c+1))).and (eventually_gt_atTop 0))).exists
  refine ⟨i*t,c,t,(D*t)^k,?_,by unfold D; positivity,?_,?_⟩
  · apply Nat.pow_le_pow_left
    unfold D
    rw [add_mul,add_mul,one_mul]
    omega
  · unfold A at h1
    rw [mul_pow B, ← pow_mul, ← pow_mul m, pow_mul t] at h1
    rw [mul_pow D, ← mul_assoc 2, mul_pow (2*D^k)]
    exact le_trans (le_of_eq (by ring)) h1.le
  · unfold A at h2
    rw [mul_pow (B^_), ← pow_mul, ← pow_mul, ← pow_mul, pow_mul t,
      add_mul i c, add_mul i 1, one_mul, pow_add B] at h2
    rw [mul_pow D, ← mul_assoc 2, mul_pow (2*D^k)]
    exact le_trans (le_of_eq (by ring)) h2.le

lemma Layer.prime_case (f : Layer F m) (hc : f.cost < m)
    (hF : QuasiAlgebraicallyClosed F) (hb : ∀ i, f.deg i ∣ B) (hb0 : 0 < B)
    (hp : p.Prime) (hN : Normic F p) : False := by
  obtain ⟨j,c,t,S,hsize,hS,hs,hend⟩ :=
    prime_parameters _ _ B p (Fintype.card f.idx) hc
  let R := j+c*t
  let Z := (c+1)*B^t
  let H := (2*S)^(c+1)
  obtain ⟨v,q,hq,hbq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb0.ne' p hp.ne_one
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun hz => hq (hz.symm ▸ dvd_zero p)
  let A := B^R + v*R
  let U := p^A*q^R
  let W := p^A*B^j
  have hp0 := hp.pos
  have hm : 0 < m := by omega
  have hU : 0 < U := by unfold U; positivity
  have hBU : B^R ∣ U := by
    calc
      B^R = p^(v*R)*q^R := by rw [hbq,mul_pow,pow_mul]
      _ ∣ U := mul_dvd_mul_right (pow_dvd_pow p (Nat.le_add_left _ _)) _
  have hW : B^R ≤ W :=
    calc
      _ ≤ A := Nat.le_add_right _ _
      _ ≤ p^A := (Nat.lt_pow_self hp.one_lt).le
      _ ≤ W := Nat.le_mul_of_pos_right _ (pow_pos hb0 _)
  have hsize' : ∀ i ≤ R, (f.pool i).card ≤ S :=
    fun i hi => (f.iter_degset i).trans
      ((Nat.pow_le_pow_left (Nat.succ_le_succ hi) _).trans hsize)
  have hj : j ≤ R := Nat.le_add_right _ _
  apply f.finish (K := W*Z) (w := m^R) (r := (2*S)^c) (H := H) hF hN hp.one_lt
    (by unfold W Z; positivity) (by positivity) (pow_dvd_pow m hj) (hsize' _ hj)
  · unfold H
    rw [pow_succ', mul_assoc]
    have hpos : 0 < S*(2*S)^c := by positivity
    omega
  intro d hd
  have hcap : ∀ g, 0 < g → p^A ∣ g → W ≤ g*B^j := by
    intro g h0 hg
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd h0 hg)
  have hh := f.prime_pay hm hp hN hb hb0 hU hBU hW hcap (dvd_mul_right _ _)
    (pow_pos hb0 _) (dvd_refl _) hsize' hS hc.le hend c t rfl hd hs
  apply hh (W*Z)
  · obtain ⟨b,_,hg⟩ := cap_form hp (dvd_trans
      (dvd_trans (f.dvd_of_mem hb hd) (pow_dvd_pow _ hj)) hBU) hU (fit p W d)
    have hbd : p^b ∣ U := dvd_trans (dvd_mul_left _ _)
      (show d*p^b ∣ U from hg ▸ Nat.gcd_dvd_right _ _)
    have hbA := (((hp.coprime_iff_not_dvd.mpr hq).pow_left b).pow_right R).dvd_of_dvd_mul_right
      (show p^b ∣ p^A*q^R from hbd)
    rw [hg,mul_comm d]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hbA (f.dvd_of_mem hb hd)) _
  · unfold Z
    rw [mul_left_comm W]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- Changing a factor q at a time keeps the cost of the residue adjustment
bounded independently of the size of the target degree. -/
lemma fit_link {N : ℕ} (hN : 1 < N) (hq : 1 < q) (hqN : q ≤ N)
    (hd : 0 < d) (hw : d ≤ W) :
    d*N^fit N W d ∣ d*q*N^fit N W (d*q)*N := by
  have he : fit N W d ≤ fit N W (d*q) + 1 := by
    by_contra! h
    have h' := le_fit (W := W) hN (Nat.mul_pos hd (show 0 < q by omega))
    apply h'.not_ge
    calc
      _ ≤ d*N*N^fit N W (d*q)*N := by gcongr
      _ = d*N^(fit N W (d*q)+2) := by ring
      _ ≤ d*N^fit N W d := by gcongr <;> omega
      _ ≤ W := fit_le hN hd hw
  rw [mul_assoc (d*q), ← pow_succ]
  exact mul_dvd_mul (dvd_mul_right _ _) (pow_dvd_pow N he)

lemma fit_end {N : ℕ} (hN : 1 < N) (hq : 1 < q) (hqN : q ≤ N)
    (hd : 0 < d) (hw : d ≤ W) :
    fit N W (d*q^fit q W d) = 0 := by
  have hd' : 0 < d*q^fit q W d := by positivity
  have hx := fit_le hN hd' (fit_le hq hd hw)
  by_contra h
  apply (le_fit (W := W) hq hd).not_ge
  exact (Nat.mul_le_mul_left _ (hqN.trans (Nat.le_self_pow h _))).trans hx

variable {N g : ℕ}

lemma chain (hN : 1 < N) (hq : 1 < q) (hqN : q ≤ N)
    (hd : 0 < d)
    (ht : ∀ z : ℕ, d*q^z ≤ W →
      Test (d*q^z*N^fit N W (d*q^z)) w P)
    (h : Pay P g L r) (hdg : d ∣ g) (hg : g ∣ d*N^fit N W d)
    (z : ℕ) (hz : d*q^z ≤ W) :
    ∃ y, d ∣ y ∧ y ∣ g ∧ y ∣ d*q^z*N^fit N W (d*q^z) ∧
      Pay P y (L+z*(W*N)) (r+z*w) := by
  induction z with
  | zero => exact ⟨g,hdg,dvd_refl _,by simpa using hg,by simpa using h⟩
  | succ z ih =>
    have hz' : d*q^z ≤ W := (Nat.mul_le_mul_left d
      (Nat.pow_le_pow_right (by omega : 0 < q) (Nat.le_succ z))).trans hz
    obtain ⟨y,hy,hyg,hy',hpay⟩ := ih hz'
    have hdiv := dvd_trans hy' (fit_link hN hq hqN (by positivity) hz')
    have hh := ht (z+1) hz
    have hle := fit_le hN (show 0 < d*q^(z+1) by positivity) hz
    rw [pow_succ,← mul_assoc] at hh hle
    have hy2 := hpay.add hh (by omega : 0 < N) hdiv
    rw [pow_succ,← mul_assoc d]
    refine ⟨_,Nat.dvd_gcd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) hy,
      dvd_trans (Nat.gcd_dvd_right _ _) hyg, Nat.gcd_dvd_left _ _, hy2.mono ?_ ?_⟩
    · rw [Nat.succ_mul, ← add_assoc]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _
    · rw [Nat.succ_mul]
      omega

lemma combine (hN : 1 < N) (hd : 0 < d) (hw : d ≤ W)
    (h : Test (d*N^fit N W d) w P) (I : Finset ℕ) (Q : ℕ → ℕ) (b : ℕ)
    (hq : ∀ i ∈ I, 1 < Q i ∧ Q i ≤ N ∧ W ≤ Q i ^ b)
    (ht : ∀ i ∈ I, ∀ z : ℕ, d*Q i^z ≤ W →
      Test (d*Q i^z*N^fit N W (d*Q i^z)) w P) :
    ∃ y, d ∣ y ∧ y ∣ d*N^fit N W d ∧ (∀ i ∈ I, y ∣ d*Q i^fit (Q i) W d) ∧
      Pay P y (I.card*b*(W*N)) ((I.card*b+1)*w) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨_,dvd_mul_right _ _,dvd_refl _,by simp,by simpa using h.pay⟩
  | @insert i I hi ih =>
    obtain ⟨g,hdg,hg,hgq,hpay⟩ := ih (fun j hj => hq j (mem_insert_of_mem hj))
      (fun j hj => ht j (mem_insert_of_mem hj))
    obtain ⟨h1,h2,h3⟩ := hq i (mem_insert_self _ _)
    have hz := fit_le h1 hd hw
    have hb : fit (Q i) W d ≤ b := (Nat.pow_le_pow_iff_right h1).mp
      ((Nat.le_mul_of_pos_left _ hd).trans (hz.trans h3))
    obtain ⟨y,hdy,hyg,hy,hpy⟩ := chain hN h1 h2 hd (ht i (mem_insert_self _ _))
      hpay hdg hg _ hz
    rw [fit_end hN h1 h2 hd hw,pow_zero,mul_one] at hy
    refine ⟨y,hdy,dvd_trans hyg hg,?_,hpy.mono ?_ ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hy
      · exact dvd_trans hyg (hgq _ hj)
    · rw [card_insert_of_notMem hi,Nat.succ_mul,add_mul]
      gcongr
    · rw [card_insert_of_notMem hi,Nat.succ_mul I.card,add_right_comm (I.card*b) b 1,
        add_mul (I.card*b+1) b]
      gcongr

lemma reduce_gcd (hn : 1 < N) (hd : 0 < d) (Q : ℕ → ℕ)
    (hq : ∀ i ∈ N.primeFactors, ¬ i ∣ Q i)
    (hdg : d ∣ g) (hg : g ∣ d*N^fit N W d)
    (hgq : ∀ i ∈ N.primeFactors, g ∣ d*Q i^fit (Q i) W d) :
    g = d := by
  obtain ⟨z,rfl⟩ := hdg
  suffices z = 1 by rw [this,mul_one]
  by_contra h
  obtain ⟨i,hi,hiz⟩ := Nat.exists_prime_and_dvd h
  have hdN := hi.dvd_of_dvd_pow (dvd_trans hiz (Nat.dvd_of_mul_dvd_mul_left hd hg))
  have hi' : i ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hi,hdN,by omega⟩
  exact hq _ hi' (hi.dvd_of_dvd_pow
    (dvd_trans hiz (Nat.dvd_of_mul_dvd_mul_left hd (hgq _ hi'))))

lemma other_parameters (a m b N k : ℕ) (h : a < m) :
    ∃ t : ℕ, 0 < t ∧
      (2*(2*t)^k*((b+1)*t))*(N*((b+1)*t*N))*a^t ≤ m^t := by
  let C := 2*2^k*(b+1)*(N*((b+1)*N))
  obtain ⟨t,hs,ht⟩ := ((saving a m h C (k+2)).and (eventually_gt_atTop 0)).exists
  refine ⟨t,ht,?_⟩
  apply le_trans _ hs.le
  unfold C
  rw [mul_pow]
  exact le_of_eq (by ring)

/-- If the available norm degrees have gcd one, each group of like degree
can be handled at a single level. -/
lemma Layer.other_case (f : Layer F m) (hc : f.cost < m)
    (hF : QuasiAlgebraicallyClosed F) (hb : ∀ i, f.deg i ∣ B) (hb0 : 0 < B)
    (hn : 1 < N) (hN : Normic F N) (Q : ℕ → ℕ)
    (hq : ∀ i ∈ N.primeFactors, 1 < Q i ∧ Q i ≤ N ∧ ¬ i ∣ Q i ∧ Normic F (Q i)) :
    False := by
  let k := Fintype.card f.idx
  let b := N.primeFactors.card*B
  obtain ⟨t,ht,hs⟩ := other_parameters _ _ b N k hc
  let W := B^t
  let S := (2*t)^k
  let r := (b+1)*t
  let H := 2*S*r
  let Z := r*N
  have hm : 0 < m := by omega
  have hS : (f.pool t).card ≤ S := (f.iter_degset t).trans
    (Nat.pow_le_pow_left (show t+1 ≤ 2*t by omega) _)
  have hr : 0 < S*r := by unfold S r; positivity
  have hr' : N.primeFactors.card*(B*t)+1 ≤ r := by
    unfold r b
    rw [Nat.succ_mul,mul_assoc]
    omega
  apply f.finish (K := W*Z) (w := m^t) (r := r) (H := H) hF hN hn
    (by unfold W Z r; positivity) (by positivity) (dvd_refl _) hS
  · unfold H
    rw [mul_assoc]
    omega
  intro d hd
  have hdW := f.dvd_of_mem hb hd
  have hd0 := Nat.pos_of_dvd_of_pos hdW (pow_pos hb0 _)
  have hw := Nat.le_of_dvd (pow_pos hb0 _) hdW
  let P := f.Hit (n := m^t*(W*Z)*H) t d
  have htst : ∀ x : ℕ, 0 < x → Normic F x → Test (d*x*N^fit N W (d*x)) (m^t) P := by
    intro x hx hx'
    have hfit := le_fit (W := W) hn (Nat.mul_pos hd0 hx)
    let v := fit N W (d*x)
    rw [mul_assoc d x]
    apply f.cheap (C := N*Z) hm hd0 (hx'.mul (hN.pow v)) _ hs
    rw [← mul_assoc d x, ← mul_assoc _ N Z]
    exact Nat.mul_le_mul_right Z hfit.le
  have hbase : Test (d*N^fit N W d) (m^t) P := by
    simpa using htst 1 one_pos (normic_one F)
  have haux : ∀ i ∈ N.primeFactors, 1 < Q i ∧ Q i ≤ N ∧ W ≤ Q i^(B*t) := by
    intro i hi
    obtain ⟨h1,h2,_⟩ := hq i hi
    refine ⟨h1,h2,?_⟩
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_self h1).le t
  obtain ⟨g,hg1,hg2,hg3,hpay⟩ := combine hn hd0 hw hbase _ _ _ haux (by
    intro i hi z _
    obtain ⟨h1,_,_,hh⟩ := hq i hi
    exact htst _ (by positivity) (hh.pow z))
  have hgd := reduce_gcd hn hd0 Q (fun i hi => (hq i hi).2.2.1) hg1 hg2 hg3
  subst g
  have hle : N.primeFactors.card*(B*t)*(W*N) ≤ W*Z := by
    unfold Z
    rw [mul_left_comm W]
    exact Nat.mul_le_mul_right _ (by omega)
  apply (hpay _ (dvd_mul_of_dvd_left hdW Z) hle).weaken _ (fun _ hx => hx)
  rw [mul_comm (m^t)]
  exact Nat.mul_le_mul_right _ hr'

/-- With no normic prime degree, all prime power maps are surjective. -/
lemma perfect (h : ∀ p : ℕ, p.Prime → ¬ Normic F p) : PerfectField F := by
  obtain ⟨p,hp⟩ := ExpChar.exists F
  have hsur : ∀ a : F, ∃ b : F, b^p = a := by
    intro a
    cases hp with
    | zero => exact ⟨a,pow_one _⟩
    | prime he =>
      by_contra! ha
      let f := Polynomial.X^p - Polynomial.C a
      have hi : Irreducible f := X_pow_sub_C_irreducible_of_prime he ha
      let : Fact (Irreducible f) := ⟨hi⟩
      let : FiniteDimensional F (AdjoinRoot f) :=
        Module.Finite.of_basis (AdjoinRoot.powerBasis hi.ne_zero).basis
      have hn := normic_ext F (AdjoinRoot f)
      rw [(AdjoinRoot.powerBasis hi.ne_zero).finrank, AdjoinRoot.powerBasis_dim] at hn
      exact h p he (by simpa only [f,Polynomial.natDegree_X_pow_sub_C] using hn)
  let := PerfectRing.ofSurjective F p hsur
  exact PerfectRing.toPerfectField F p

open Module

lemma normic_index (F L : Type) [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (A : Subgroup (L ≃ₐ[F] L)) :
    Normic F A.index := by
  have he : finrank F (IntermediateField.fixedField A) = A.index := by
    apply Nat.mul_right_cancel (show 0 < Nat.card A from Nat.card_pos)
    rw [A.index_mul_card,IsGalois.card_aut_eq_finrank,
      ← IntermediateField.finrank_fixedField_eq_card,finrank_mul_finrank]
  rw [← he]
  exact normic_ext _ _

lemma sylow_degree (F L : Type) [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (hn : 1 < finrank F L)
    (hp : p.Prime) (h : ¬ Normic F p) :
    ∃ q : ℕ, 1 < q ∧ q ≤ finrank F L ∧ ¬ p ∣ q ∧ Normic F q := by
  let : Fact p.Prime := ⟨hp⟩
  let G := L ≃ₐ[F] L
  let P : Sylow p G := Classical.arbitrary _
  let A := P.toSubgroup
  have hi : 0 < A.index := Nat.pos_of_dvd_of_pos A.index_dvd_card Nat.card_pos
  have hcard : Nat.card G = finrank F L := IsGalois.card_aut_eq_finrank F L
  have hne : A.index ≠ 1 := by
    intro he
    obtain ⟨z,hz⟩ := IsPGroup.iff_card.mp P.isPGroup'
    have hc : Nat.card G = p^z := by rw [← A.index_mul_card,he,one_mul]; exact hz
    cases z with
    | zero => rw [pow_zero] at hc; omega
    | succ z =>
      obtain ⟨D,hD⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p
        (show p^z ∣ Nat.card G by rw [hc]; exact pow_dvd_pow _ (Nat.le_succ _))
      have he' : D.index = p := by
        apply Nat.mul_right_cancel (show 0 < Nat.card D from Nat.card_pos)
        rw [D.index_mul_card,hD,hc,Nat.pow_succ']
      exact h (he' ▸ normic_index F L D)
  refine ⟨A.index,by omega,?_,P.not_dvd_index,normic_index F L A⟩
  rw [← hcard]
  exact Nat.le_of_dvd Nat.card_pos A.index_dvd_card

lemma Layer.impossible (f : Layer F m) (hc : f.cost < m)
    (hF : QuasiAlgebraicallyClosed F) (hcl : ¬ IsAlgClosed F)
    (hdeg : ∀ i, 0 < f.deg i) : False := by
  let B := ∏ i, f.deg i
  have hb : ∀ i, f.deg i ∣ B := fun i => dvd_prod_of_mem _ (mem_univ i)
  have hb0 : 0 < B := Finset.prod_pos fun i _ => hdeg i
  have hno : ∀ p : ℕ, p.Prime → ¬ Normic F p :=
    fun _ hp hN => f.prime_case hc hF hb hb0 hp hN
  let : PerfectField F := perfect hno
  apply hcl
  apply IsAlgClosed.of_exists_root
  intro a _ ha
  by_contra hx
  let L := a.SplittingField
  let : IsGalois F L := IsGalois.of_separable_splitting_field
    (PerfectField.separable_of_irreducible ha)
  have hn : 1 < finrank F L := by
    have hp := finrank_pos (R := F) (M := L)
    by_contra! h
    have he : finrank F L = 1 := by omega
    obtain ⟨x,hx'⟩ := (Polynomial.SplittingField.splits a).exists_eval_eq_zero
      (by rw [Polynomial.degree_map]; exact ha.degree_pos.ne')
    obtain ⟨y,hy⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp he).2 x
    apply hx
    refine ⟨y,(algebraMap F L).injective ?_⟩
    rw [map_zero, ← Polynomial.eval_map_apply, hy]
    exact hx'
  have hall : ∀ p : ℕ, ∃ q : ℕ, p ∈ (finrank F L).primeFactors →
      1 < q ∧ q ≤ finrank F L ∧ ¬ p ∣ q ∧ Normic F q := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨q,hq⟩ := sylow_degree F L hn hp (hno p hp)
      exact ⟨q,fun _ => hq⟩
    · exact ⟨1,fun h => (hp (Nat.mem_primeFactors.mp h).1).elim⟩
  choose Q hQ using hall
  exact f.other_case hc hF hb hb0 hn (normic_ext F L) Q hQ

end DegreePacking

open DegreePacking

theorem A2111H1_done : OMA.R_arxiv_2111_10976_R1.H1 := by
  intro F _ hF hcl m k f e hpos hhom hsum
  by_contra! h
  let g : Layer F m :=
    { idx := Fin k
      fin := inferInstance
      deg := e
      form := f
      hom := hhom
      detects := h }
  exact g.impossible hsum hF hcl hpos

end


private theorem origin_height_lower (F : Type) [Field F] (m : ℕ) :
    (m : ℕ∞) ≤ (RingHom.ker (MvPolynomial.eval (0 : Fin m → F))).height := by
  classical
  -- The kernel grows as each successive variable is set to zero.
  let T (r : ℕ) : MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin m) F :=
    MvPolynomial.aeval fun i => if i.val < r then 0 else MvPolynomial.X i
  let P (r : ℕ) := RingHom.ker (T r).toRingHom
  have hprime (r : ℕ) : (P r).IsPrime := RingHom.ker_isPrime (T r).toRingHom
  have hstep (r : ℕ) (hr : r < m) : P r < P (r + 1) := by
    have hc : (T (r + 1)).comp (T r) = T (r + 1) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      by_cases hi : i.val < r
      · simp only [AlgHom.comp_apply, T, MvPolynomial.aeval_X, if_pos hi, map_zero,
          if_pos (Nat.lt_succ_of_lt hi)]
      · simp only [AlgHom.comp_apply, T, MvPolynomial.aeval_X, if_neg hi]
    refine lt_iff_le_not_ge.mpr ⟨?_, ?_⟩
    · intro p hp
      change T r p = 0 at hp
      change T (r + 1) p = 0
      calc
        _ = T (r + 1) (T r p) := (AlgHom.congr_fun hc p).symm
        _ = 0 := by rw [hp, map_zero]
    · intro h
      let i : Fin m := ⟨r, hr⟩
      have hx : MvPolynomial.X i ∈ P (r + 1) := by
        change T (r + 1) (MvPolynomial.X i) = 0
        simp [T, i]
      have hzero := h hx
      change T r (MvPolynomial.X i) = 0 at hzero
      simp [T, i, MvPolynomial.X_ne_zero] at hzero
  have hlower (r : ℕ) (hr : r ≤ m) : (r : ℕ∞) ≤ (P r).height := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hlt : r < m := by omega
      have := hprime r
      have := hprime (r + 1)
      rw [Nat.cast_succ]
      exact (add_le_add (ih hlt.le) le_rfl).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime (hstep r hlt))
  apply (hlower m le_rfl).trans (Ideal.height_mono ?_)
  let o : MvPolynomial (Fin m) F →ₐ[F] F := MvPolynomial.aeval (0 : Fin m → F)
  have hoc : o.comp (T m) = o := by
    ext i
    simp [T, o]
  intro p hp
  change T m p = 0 at hp
  change o p = 0
  calc
    _ = o (T m p) := (AlgHom.congr_fun hoc p).symm
    _ = 0 := by rw [hp, map_zero]

open MvPolynomial in
theorem A2111H2_done : OMA.R_arxiv_2111_10976_R1.H2 := by
  classical
  intro F _ hF m k f e he hf hkm
  by_contra hnone
  let I : Ideal (MvPolynomial (Fin m) F) := Ideal.span (Set.range f)
  let M : Ideal (MvPolynomial (Fin m) F) := RingHom.ker (eval (0 : Fin m → F))
  have hM : M.IsPrime := RingHom.ker_isPrime (eval (0 : Fin m → F))
  have hIM : I ≤ M := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change eval (0 : Fin m → F) (f i) = 0
    rw [eval_zero]
    apply (hf i).coeff_eq_zero
    simpa only [map_zero] using (he i).ne
  have hrad : I.radical = M := by
    refine le_antisymm (hM.radical_le_iff.mpr hIM) ?_
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := F) I]
    intro p hp x hx
    have hxi (i : Fin k) : eval x (f i) = 0 :=
      hx (f i) (Ideal.subset_span (Set.mem_range_self i))
    have hx0 : x = 0 := by
      by_contra h
      exact hnone ⟨x, h, hxi⟩
    subst x
    exact hp
  -- Krull's height theorem bounds this minimal prime by the number of equations.
  have hp : M ∈ I.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hrad, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton M
  have hc : (Set.range f).ncard ≤ k := by
    simpa only [Set.fintypeCard_eq_ncard, Fintype.card_fin] using Fintype.card_range_le f
  have hu : M.height ≤ (k : ℕ∞) :=
    (Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range f) hp).trans
      (by exact_mod_cast hc)
  have hm : (m : ℕ∞) ≤ k := (origin_height_lower F m).trans hu
  exact hkm.not_ge (by exact_mod_cast hm)


theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10976.main :=
  OMA.R_arxiv_2111_10976_R1.main A2111H1_done A2111H2_done
