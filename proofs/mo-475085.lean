import OMAStatements.S_mo_475085

open OMA.S_mo_475085
open OMA.S_mo_475085.WordChar

namespace OMA.P_mo_475085

section Algebra

variable {ι L M : Type} [Fintype ι] [DecidableEq ι]
  [LieRing L] [LieAlgebra ℂ L] [AddCommGroup M]
  [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]

def wtUp (A : Matrix ι ι ℤ) (m : ι → ℂ) : List ι → ι → ℂ
  | [], j => m j
  | i :: r, j => wtUp A m r j + (A i j : ℂ)

def ht (c l m : ι → ℂ) : ℂ :=
  ∑ j, (l j - m j) * c j

lemma wtUp_shift (A : Matrix ι ι ℤ) (m d : ι → ℂ) (r : List ι) :
    wtUp A (fun j => m j + d j) r = fun j => wtUp A m r j + d j := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    ext j
    simp [wtUp, ih, add_right_comm]

lemma ht_self (c l : ι → ℂ) : ht c l l = 0 := by
  simp [ht]

lemma ht_wt {A : Matrix ι ι ℤ} {c : ι → ℂ} (hc : ∀ i, ∑ j, (A i j : ℂ) * c j = 1)
    (l : ι → ℂ) (u : List ι) :
    ht c l (wt A l u) = (u.length : ℂ) := by
  induction u with
  | nil => simp [ht, wt]
  | cons i u ih =>
    have hstep : ht c l (wt A l (i :: u)) = ht c l (wt A l u) + ∑ j, (A i j : ℂ) * c j := by
      simp only [ht, wt, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hstep, ih, hc i]
    simp

lemma ht_wtUp {A : Matrix ι ι ℤ} {c : ι → ℂ} (hc : ∀ i, ∑ j, (A i j : ℂ) * c j = 1)
    (l m : ι → ℂ) (r : List ι) :
    ht c l (wtUp A m r) = ht c l m - (r.length : ℂ) := by
  induction r with
  | nil => simp [ht, wtUp]
  | cons i r ih =>
    have hstep : ht c l (wtUp A m (i :: r)) = ht c l (wtUp A m r) - ∑ j, (A i j : ℂ) * c j := by
      simp only [ht, wtUp, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hstep, ih, hc i]
    simp [sub_sub]

lemma ht_wt_gen {A : Matrix ι ι ℤ} {c : ι → ℂ} (hc : ∀ i, ∑ j, (A i j : ℂ) * c j = 1)
    (l m : ι → ℂ) (u : List ι) :
    ht c l (wt A m u) = ht c l m + (u.length : ℂ) := by
  induction u with
  | nil => simp [ht, wt]
  | cons i u ih =>
    have hstep : ht c l (wt A m (i :: u)) = ht c l (wt A m u) + ∑ j, (A i j : ℂ) * c j := by
      simp only [ht, wt, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hstep, ih, hc i]
    simp [add_assoc]

lemma level_wt {A : Matrix ι ι ℤ} {c : ι → ℂ} (hc : ∀ i, ∑ j, (A i j : ℂ) * c j = 1)
    (l : ι → ℂ) (u : List ι) :
    level c l (wt A l u) = u.length := by
  change ⌊(ht c l (wt A l u)).re⌋₊ = u.length
  rw [ht_wt hc l u]
  simp

lemma length_eq_level_of_wt_eq {A : Matrix ι ι ℤ} {c : ι → ℂ}
    (hc : ∀ i, ∑ j, (A i j : ℂ) * c j = 1) {l m : ι → ℂ} {u : List ι}
    (h : wt A l u = m) : u.length = level c l m := by
  rw [← h, level_wt hc l u]

lemma wt_eq_self_iff {A : Matrix ι ι ℤ} {c : ι → ℂ}
    (hc : ∀ i, ∑ j, (A i j : ℂ) * c j = 1) {l : ι → ℂ} {u : List ι} :
    wt A l u = l ↔ u = [] := by
  constructor
  · intro h
    have hlen : u.length = 0 := by
      rw [length_eq_level_of_wt_eq hc h]
      simp [level]
    exact List.eq_nil_of_length_eq_zero hlen
  · rintro rfl; rfl

lemma exists_c_of_nondegenerate {A : Matrix ι ι ℤ} (hnd : A.Nondegenerate) :
    ∃ c : ι → ℂ, ∀ i, ∑ j, (A i j : ℂ) * c j = 1 := by
  let AC : Matrix ι ι ℂ := (Int.castRingHom ℂ).mapMatrix A
  have hdet : AC.det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (Int.cast_ne_zero (α := ℂ)).mpr hnd.det_ne_zero
  have hunit : IsUnit AC := (Matrix.isUnit_iff_isUnit_det AC).mpr (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨AC⁻¹.mulVec (fun _ => 1), fun i => ?_⟩
  have hmul : AC.mulVec (AC⁻¹.mulVec (fun _ => 1)) = fun _ => 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv AC ((Matrix.isUnit_iff_isUnit_det AC).mp hunit),
      Matrix.one_mulVec]
  have hi := congrFun hmul i
  simpa [AC, Matrix.mulVec, dotProduct] using hi

def actF (f : ι → L) : List ι → M → M
  | [], x => x
  | j :: u, x => ⁅f j, actF f u x⁆

def actE (e : ι → L) : List ι → M → M
  | [], x => x
  | i :: r, x => actE e r ⁅e i, x⁆

lemma actE_append_singleton (e : ι → L) (r : List ι) (i : ι) (x : M) :
    actE e (r ++ [i]) x = ⁅e i, actE e r x⁆ := by
  induction r generalizing x with
  | nil => simp [actE]
  | cons k r ih => simp [actE, ih]

lemma actF_mem_space {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
    {m : ι → ℂ} {x : M} (hx : x ∈ space b.h m) (u : List ι) :
    actF b.f u x ∈ space b.h (wt b.A m u) := by
  induction u with
  | nil => exact hx
  | cons j u ih =>
    intro k
    change ⁅b.h k, ⁅b.f j, actF b.f u x⁆⁆ = (wt b.A m u k - (b.A j k : ℂ)) • ⁅b.f j, actF b.f u x⁆
    rw [leibniz_lie, b.lie_h_f j k, ih k, lie_smul, neg_smul, neg_lie]
    have hsmul : (b.A j k) • b.f j = (b.A j k : ℂ) • b.f j :=
      (Int.cast_smul_eq_zsmul ℂ (b.A j k) (b.f j)).symm
    rw [hsmul, smul_lie, sub_smul, neg_add_eq_sub, sub_eq_add_neg, add_comm]

lemma lie_e_mem_space {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
    {m : ι → ℂ} {x : M} (hx : x ∈ space b.h m) (i : ι) :
    ⁅b.e i, x⁆ ∈ space b.h (fun j => m j + (b.A i j : ℂ)) := by
  intro k
  rw [leibniz_lie, b.lie_h_e i k, hx k, lie_smul]
  have hsmul : (b.A i k) • b.e i = (b.A i k : ℂ) • b.e i :=
    (Int.cast_smul_eq_zsmul ℂ (b.A i k) (b.e i)).symm
  rw [hsmul, smul_lie, add_smul, add_comm]

lemma actE_mem_space {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
    {m : ι → ℂ} {x : M} (hx : x ∈ space b.h m) (r : List ι) :
    actE b.e r x ∈ space b.h (wtUp b.A m r) := by
  induction r generalizing m x with
  | nil => exact hx
  | cons i r ih =>
    have h1 := ih (lie_e_mem_space b hx i)
    rwa [wtUp_shift] at h1

lemma lie_e_actF_eq_sum {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
    {m : ι → ℂ} {x : M} (hx : x ∈ space b.h m) (i : ι) (u : List ι)
    (P : Submodule ℂ M)
    (hmem : ∀ u', actF b.f u' x ∈ P)
    (hF : ∀ j y, y ∈ P → ⁅b.f j, y⁆ ∈ P)
    (he0 : ⁅b.e i, x⁆ ∈ P) :
    ⁅b.e i, actF b.f u x⁆ ∈ P := by
  induction u with
  | nil => exact he0
  | cons j u ih =>
    change ⁅b.e i, ⁅b.f j, actF b.f u x⁆⁆ ∈ P
    rw [leibniz_lie]
    refine add_mem ?_ (hF j _ ih)
    by_cases hij : i = j
    · subst hij
      rw [(b.sl2 i).lie_e_f, actF_mem_space b hx u i]
      exact P.smul_mem _ (hmem u)
    · rw [b.lie_e_f_ne i j hij, zero_lie]
      exact P.zero_mem

/-- The Lie subalgebra of elements preserving a submodule of `M`. -/
def stabSubalgebra (S : Submodule ℂ M) : LieSubalgebra ℂ L where
  carrier := {z | ∀ y ∈ S, ⁅z, y⁆ ∈ S}
  add_mem' := by
    intro a b ha hb y hy
    rw [add_lie]
    exact S.add_mem (ha y hy) (hb y hy)
  zero_mem' := by
    intro y _
    simp
  smul_mem' := by
    intro t a ha y hy
    rw [smul_lie]
    exact S.smul_mem t (ha y hy)
  lie_mem' := by
    intro a b ha hb y hy
    rw [lie_lie]
    exact S.sub_mem (ha _ (hb y hy)) (hb _ (ha y hy))

/-- Promote a submodule closed under `b.e` and `b.f` to a `LieSubmodule ℂ L M`. -/
def toLieSubmoduleOfBasis {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
    (S : Submodule ℂ M)
    (he : ∀ i, ∀ y ∈ S, ⁅b.e i, y⁆ ∈ S)
    (hf : ∀ j, ∀ y ∈ S, ⁅b.f j, y⁆ ∈ S) : LieSubmodule ℂ L M where
  toSubmodule := S
  lie_mem := by
    intro z y hy
    have htop : stabSubalgebra (L := L) S = ⊤ := by
      rw [eq_top_iff, ← b.span_ef]
      refine LieSubalgebra.lieSpan_le.mpr ?_
      rintro w (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact he i
      · exact hf j
    have hz : z ∈ stabSubalgebra (L := L) S := by rw [htop]; trivial
    exact hz y hy

lemma weight_spaces_indep (h : ι → L) :
    iSupIndep (fun m : ι → ℂ => space (M := M) h m) := by
  classical
  have hfin : ∀ (s : Finset (ι → ℂ)) (f : (ι → ℂ) → M),
      (∀ m ∈ s, f m ∈ space h m) →
      (∑ m ∈ s, f m) = 0 →
      ∀ m ∈ s, f m = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert m₀ s hnot ih =>
      intro f hf hsum m hm
      rw [Finset.sum_insert hnot] at hsum
      have hsub : ∀ j, ∑ m' ∈ s, (m' j - m₀ j) • f m' = 0 := by
        intro j
        have h1 : ⁅h j, f m₀ + ∑ m' ∈ s, f m'⁆ - m₀ j • (f m₀ + ∑ m' ∈ s, f m') = 0 := by
          rw [hsum]; simp
        rw [lie_add, lie_sum, hf m₀ (Finset.mem_insert_self m₀ s) j, smul_add, Finset.smul_sum] at h1
        have h2 : ∑ m' ∈ s, ⁅h j, f m'⁆ = ∑ m' ∈ s, m' j • f m' :=
          Finset.sum_congr rfl fun m' hm' => hf m' (Finset.mem_insert_of_mem hm') j
        rw [h2] at h1
        have h3 : (m₀ j • f m₀ + ∑ m' ∈ s, m' j • f m') - (m₀ j • f m₀ + ∑ m' ∈ s, m₀ j • f m') =
            ∑ m' ∈ s, (m' j - m₀ j) • f m' := by
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun m' _ => (sub_smul _ _ _).symm
        rwa [h3] at h1
      have hs0 : ∀ m' ∈ s, f m' = 0 := by
        intro m' hm'
        have hne : m' ≠ m₀ := fun heq => hnot (heq ▸ hm')
        have ⟨j, hj⟩ : ∃ j, m' j ≠ m₀ j := by
          by_contra hall
          push_neg at hall
          exact hne (funext hall)
        have hzero : (m' j - m₀ j) • f m' = 0 := by
          refine ih (fun k => (k j - m₀ j) • f k) ?_ (hsub j) m' hm'
          intro k hk
          exact (space h k).smul_mem _ (hf k (Finset.mem_insert_of_mem hk))
        exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hj)
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · have : ∑ m' ∈ s, f m' = 0 := Finset.sum_eq_zero hs0
        rwa [this, add_zero] at hsum
      · exact hs0 m hm'
  rw [iSupIndep_def]
  intro m
  rw [Submodule.disjoint_def]
  intro x hxm hxne
  have hrep : ∀ y ∈ ⨆ μ ≠ m, space (M := M) h μ, ∃ (s : Finset (ι → ℂ)) (f : (ι → ℂ) → M),
      m ∉ s ∧ (∀ m' ∈ s, f m' ∈ space h m') ∧ y = ∑ m' ∈ s, f m' := by
    intro y hy0
    induction hy0 using Submodule.iSup_induction' with
    | mem m' y hy =>
      induction hy using Submodule.iSup_induction' with
      | mem hne z hz =>
        refine ⟨{m'}, fun _ => z, ?_, ?_, ?_⟩
        · simpa using hne.symm
        · intro k hk; rw [Finset.mem_singleton.mp hk]; exact hz
        · simp
      | zero => exact ⟨∅, fun _ => 0, by simp, by simp, by simp⟩
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        obtain ⟨s₁, f₁, hns₁, hf₁, rfl⟩ := ih₁
        obtain ⟨s₂, f₂, hns₂, hf₂, rfl⟩ := ih₂
        refine ⟨s₁ ∪ s₂, fun k => (if k ∈ s₁ then f₁ k else 0) + (if k ∈ s₂ then f₂ k else 0),
          ?_, ?_, ?_⟩
        · simp [hns₁, hns₂]
        · intro k _
          refine (space h k).add_mem ?_ ?_
          · split_ifs with hk1
            · exact hf₁ k hk1
            · exact (space h k).zero_mem
          · split_ifs with hk2
            · exact hf₂ k hk2
            · exact (space h k).zero_mem
        · rw [Finset.sum_add_distrib]
          simp [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left,
            Finset.inter_eq_right.mpr Finset.subset_union_right]
    | zero => exact ⟨∅, fun _ => 0, by simp, by simp, by simp⟩
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      obtain ⟨s₁, f₁, hns₁, hf₁, rfl⟩ := ih₁
      obtain ⟨s₂, f₂, hns₂, hf₂, rfl⟩ := ih₂
      refine ⟨s₁ ∪ s₂, fun k => (if k ∈ s₁ then f₁ k else 0) + (if k ∈ s₂ then f₂ k else 0),
        ?_, ?_, ?_⟩
      · simp [hns₁, hns₂]
      · intro k _
        refine (space h k).add_mem ?_ ?_
        · split_ifs with hk1
          · exact hf₁ k hk1
          · exact (space h k).zero_mem
        · split_ifs with hk2
          · exact hf₂ k hk2
          · exact (space h k).zero_mem
      · rw [Finset.sum_add_distrib]
        simp [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left,
          Finset.inter_eq_right.mpr Finset.subset_union_right]
  obtain ⟨s, f, hns, hf, hxsum⟩ := hrep x hxne
  have hsum0 : ∑ m' ∈ insert m s, (if m' = m then -x else f m') = 0 := by
    rw [Finset.sum_insert hns]
    simp only [ite_true]
    have : ∑ m' ∈ s, (if m' = m then -x else f m') = ∑ m' ∈ s, f m' := by
      refine Finset.sum_congr rfl fun m' hm' => ?_
      rw [if_neg (fun (heq : m' = m) => hns (heq ▸ hm'))]
    rw [this, ← hxsum, neg_add_cancel]
  have hnegx : (if m = m then -x else f m) = 0 := by
    refine hfin (insert m s) (fun m' => if m' = m then -x else f m') ?_ hsum0 m
      (Finset.mem_insert_self m s)
    intro m' hm'
    split_ifs with heq
    · subst heq; exact (space h m').neg_mem hxm
    · exact hf m' ((Finset.mem_insert.mp hm').resolve_left heq)
  simpa using hnegx

lemma mem_span_weight_eq {h : ι → L} {α : Type} {g : α → M} {wtOf : α → ι → ℂ}
    (hg : ∀ a, g a ∈ space h (wtOf a))
    (hspan : Submodule.span ℂ (Set.range g) = ⊤)
    {m : ι → ℂ} {x : M} (hx : x ∈ space h m) :
    x ∈ Submodule.span ℂ {y | ∃ a, wtOf a = m ∧ g a = y} := by
  classical
  have hxspan : x ∈ Submodule.span ℂ (Set.range g) := by rw [hspan]; trivial
  have hdecomp : ∀ x ∈ Submodule.span ℂ (Set.range g),
      ∃ (s : Finset (ι → ℂ)) (f : (ι → ℂ) → M),
        (∀ μ ∈ s, f μ ∈ space h μ ∧ f μ ∈ Submodule.span ℂ {y | ∃ a, wtOf a = μ ∧ g a = y}) ∧
        x = ∑ μ ∈ s, f μ := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      refine ⟨{wtOf a}, fun _ => g a, ?_, by simp⟩
      intro μ hμ
      rw [Finset.mem_singleton.mp hμ]
      exact ⟨hg a, Submodule.subset_span ⟨a, rfl, rfl⟩⟩
    | zero => exact ⟨∅, fun _ => 0, by simp, by simp⟩
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      obtain ⟨s₁, f₁, hf₁, rfl⟩ := ih₁
      obtain ⟨s₂, f₂, hf₂, rfl⟩ := ih₂
      refine ⟨s₁ ∪ s₂, fun μ => (if μ ∈ s₁ then f₁ μ else 0) + (if μ ∈ s₂ then f₂ μ else 0),
        ?_, ?_⟩
      · intro μ _
        constructor
        · refine (space h μ).add_mem ?_ ?_
          · split_ifs with h1; exact (hf₁ μ h1).1; exact (space h μ).zero_mem
          · split_ifs with h2; exact (hf₂ μ h2).1; exact (space h μ).zero_mem
        · refine Submodule.add_mem _ ?_ ?_
          · split_ifs with h1; exact (hf₁ μ h1).2; exact Submodule.zero_mem _
          · split_ifs with h2; exact (hf₂ μ h2).2; exact Submodule.zero_mem _
      · rw [Finset.sum_add_distrib]
        simp [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left,
          Finset.inter_eq_right.mpr Finset.subset_union_right]
    | smul t y _ ih =>
      obtain ⟨s, f, hf, rfl⟩ := ih
      refine ⟨s, fun μ => t • f μ, ?_, by rw [Finset.smul_sum]⟩
      intro μ hμ
      exact ⟨(space h μ).smul_mem t (hf μ hμ).1, Submodule.smul_mem _ t (hf μ hμ).2⟩
  obtain ⟨s, f, hf, hxsum⟩ := hdecomp x hxspan
  have hind := weight_spaces_indep (M := M) h
  have hdisj : Disjoint (space h m) (⨆ μ ≠ m, space (M := M) h μ) :=
    (iSupIndep_def.mp hind) m
  let fm : M := if m ∈ s then f m else 0
  have hfm_space : fm ∈ space h m := by
    dsimp [fm]; split_ifs with hm; exact (hf m hm).1; exact (space h m).zero_mem
  have hfm_span : fm ∈ Submodule.span ℂ {y | ∃ a, wtOf a = m ∧ g a = y} := by
    dsimp [fm]; split_ifs with hm; exact (hf m hm).2; exact Submodule.zero_mem _
  have hdiff_ne : x - fm ∈ ⨆ μ ≠ m, space (M := M) h μ := by
    have hdiff_eq : x - fm = ∑ μ ∈ s.erase m, f μ := by
      rw [hxsum]
      dsimp [fm]
      split_ifs with hm
      · rw [← Finset.add_sum_erase s f hm, add_sub_cancel_left]
      · rw [Finset.erase_eq_of_notMem hm, sub_zero]
    rw [hdiff_eq]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    have hne : μ ≠ m := (Finset.mem_erase.mp hμ).1
    have hmem : μ ∈ s := (Finset.mem_erase.mp hμ).2
    exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hne (hf μ hmem).1)
  have hdiff_eq0 : x - fm = 0 :=
    (Submodule.disjoint_def.mp hdisj) (x - fm) ((space h m).sub_mem hx hfm_space) hdiff_ne
  rwa [sub_eq_zero.mp hdiff_eq0]

lemma cut_congr_length (A : Matrix ι ι ℤ) (l : ι → ℂ) (i : ι) (w : List ι)
    (p₁ p₂ : List ι → ℂ) (hp : ∀ u, u.length + 1 = w.length → p₁ u = p₂ u) :
    cut A l i w p₁ = cut A l i w p₂ := by
  induction w generalizing p₁ p₂ with
  | nil => rfl
  | cons j w ih =>
    simp only [cut]
    congr 1
    · split_ifs
      · rw [hp w (by simp)]
      · rfl
    · refine ih (fun u => p₁ (j :: u)) (fun u => p₂ (j :: u)) ?_
      intro u hu
      exact hp (j :: u) (by simp; omega)

lemma foldr_cut_congr_length (A : Matrix ι ι ℤ) (l : ι → ℂ) (r w : List ι)
    (p₁ p₂ : List ι → ℂ) (hp : ∀ u, u.length + r.length = w.length → p₁ u = p₂ u) :
    (r.foldr (fun i p u => cut A l i u p) p₁) w =
      (r.foldr (fun i p u => cut A l i u p) p₂) w := by
  induction r generalizing w with
  | nil => exact hp w (by simp)
  | cons i r ih =>
    simp only [List.foldr_cons]
    refine cut_congr_length A l i w _ _ ?_
    intro u hu
    refine ih u ?_
    intro u' hu'
    exact hp u' (by simp; omega)

lemma phi_lie_e_actF {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
    {l : ι → ℂ} {v : M} (he : ∀ j, ⁅b.e j, v⁆ = 0) (hv : v ∈ space b.h l)
    (φ : M →ₗ[ℂ] ℂ) (i : ι) (w : List ι) :
    φ ⁅b.e i, actF b.f w v⁆ = cut b.A l i w (fun u => φ (actF b.f u v)) := by
  induction w generalizing φ with
  | nil =>
    simp [actF, cut, he i]
  | cons j w ih =>
    change φ ⁅b.e i, ⁅b.f j, actF b.f w v⁆⁆ = _
    rw [leibniz_lie, map_add]
    simp only [cut]
    congr 1
    · by_cases hij : i = j
      · subst hij
        rw [(b.sl2 i).lie_e_f, actF_mem_space b hv w i, map_smul, smul_eq_mul, if_pos rfl]
      · rw [b.lie_e_f_ne i j hij, zero_lie, map_zero, if_neg hij]
    · let φ' : M →ₗ[ℂ] ℂ :=
        { toFun := fun y => φ ⁅b.f j, y⁆
          map_add' := fun x y => by rw [lie_add, map_add]
          map_smul' := fun t x => by simp [lie_smul] }
      have hrec := ih φ'
      simpa [φ', actF] using hrec

lemma actE_linear (e : ι → L) (r : List ι) :
    ∀ (x y : M), actE e r (x + y) = actE e r x + actE e r y := by
  induction r with
  | nil => intro x y; rfl
  | cons k r ih => intro x y; simp [actE, lie_add, ih]

lemma actE_smul (e : ι → L) (r : List ι) (t : ℂ) :
    ∀ (x : M), actE e r (t • x) = t • actE e r x := by
  induction r with
  | nil => intro x; rfl
  | cons k r ih => intro x; simp [actE, lie_smul, ih]

def actELin (e : ι → L) (r : List ι) : M →ₗ[ℂ] M where
  toFun := actE e r
  map_add' := actE_linear e r
  map_smul' := fun t x => by simp [actE_smul]

lemma phi_actE_actF {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
    {l : ι → ℂ} {v : M} (he : ∀ j, ⁅b.e j, v⁆ = 0) (hv : v ∈ space b.h l)
    (φ : M →ₗ[ℂ] ℂ) (r w : List ι) :
    φ (actE b.e r (actF b.f w v)) =
      (r.foldr (fun i p u => cut b.A l i u p) (fun u => φ (actF b.f u v))) w := by
  induction r generalizing φ w with
  | nil => simp [actE]
  | cons i r ih =>
    let ψ : M →ₗ[ℂ] ℂ := φ.comp (actELin b.e r)
    change ψ ⁅b.e i, actF b.f w v⁆ = cut b.A l i w (r.foldr (fun k p u => cut b.A l k u p) (fun u => φ (actF b.f u v)))
    rw [phi_lie_e_actF b he hv ψ i w]
    have heq : (fun u => ψ (actF b.f u v)) =
        r.foldr (fun k p u => cut b.A l k u p) (fun u => φ (actF b.f u v)) := by
      ext u
      exact ih φ u
    rw [heq]

end Algebra

end OMA.P_mo_475085

theorem OMA.solution : type_of% @OMA.S_mo_475085.main := by
  intro ι L _ _ _ _ _ _ H b
  obtain ⟨c, hc⟩ := OMA.P_mo_475085.exists_c_of_nondegenerate b.nondegen
  refine ⟨c, hc, ?_⟩
  intro i a M _ _ _ _ hirr v hv0 he l hv m
  let S : Submodule ℂ M := Submodule.span ℂ (Set.range (fun u : List ι => OMA.P_mo_475085.actF b.f u v))
  have hS_lie : S = ⊤ := by
    let S' : LieSubmodule ℂ L M := OMA.P_mo_475085.toLieSubmoduleOfBasis b S
      (by
        intro k y hy
        induction hy using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨u, rfl⟩ := hz
          exact OMA.P_mo_475085.lie_e_actF_eq_sum b hv k u S
            (fun u' => Submodule.subset_span ⟨u', rfl⟩)
            (by
              intro j z' hz'
              induction hz' using Submodule.span_induction with
              | mem w' hw' =>
                obtain ⟨u', rfl⟩ := hw'
                exact Submodule.subset_span ⟨j :: u', rfl⟩
              | zero => simp
              | add x y _ _ hx hy => rw [lie_add]; exact S.add_mem hx hy
              | smul t x _ hx => rw [lie_smul]; exact S.smul_mem t hx)
            (by rw [he k]; exact S.zero_mem)
        | zero => simp
        | add x y _ _ hx hy => rw [lie_add]; exact S.add_mem hx hy
        | smul t x _ hx => rw [lie_smul]; exact S.smul_mem t hx)
      (by
        intro j y hy
        induction hy using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨u, rfl⟩ := hz
          exact Submodule.subset_span ⟨j :: u, rfl⟩
        | zero => simp
        | add x y _ _ hx hy => rw [lie_add]; exact S.add_mem hx hy
        | smul t x _ hx => rw [lie_smul]; exact S.smul_mem t hx)
    have hne : S' ≠ ⊥ := by
      intro hbot
      have hvm : v ∈ S' := Submodule.subset_span ⟨[], rfl⟩
      rw [hbot] at hvm
      exact hv0 hvm
    have htop := (hirr S').resolve_left hne
    exact congrArg LieSubmodule.toSubmodule htop
  have hmem_wt : ∀ (μ : ι → ℂ) (x : M), x ∈ space b.h μ →
      x ∈ Submodule.span ℂ {y | ∃ u : List ι, wt b.A l u = μ ∧ OMA.P_mo_475085.actF b.f u v = y} :=
    fun μ x hx => OMA.P_mo_475085.mem_span_weight_eq
      (fun u => OMA.P_mo_475085.actF_mem_space b hv u) hS_lie hx
  have hspace_empty : ∀ (μ : ι → ℂ), (¬ ∃ u : List ι, wt b.A l u = μ) → space (M := M) b.h μ = ⊥ := by
    intro μ hno
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h := hmem_wt μ x hx
    have hemp : {y : M | ∃ u : List ι, wt b.A l u = μ ∧ OMA.P_mo_475085.actF b.f u v = y} = ∅ := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro u hu; exact absurd ⟨u, hu⟩ hno
    rw [hemp, Submodule.span_empty] at h
    exact h
  have hspace_l : space (M := M) b.h l = ℂ ∙ v := by
    apply le_antisymm
    · intro x hx
      have h := hmem_wt l x hx
      have hset : {y : M | ∃ u : List ι, wt b.A l u = l ∧ OMA.P_mo_475085.actF b.f u v = y} = {v} := by
        ext y
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, OMA.P_mo_475085.wt_eq_self_iff hc]
        constructor
        · rintro ⟨u, rfl, rfl⟩; rfl
        · rintro rfl; exact ⟨[], rfl, rfl⟩
      rw [hset] at h
      exact h
    · rw [Submodule.span_singleton_le_iff_mem]; exact hv
  have hcompl : IsCompl (space (M := M) b.h l) (⨆ μ ≠ l, space (M := M) b.h μ) := by
    constructor
    · exact (iSupIndep_def.mp (OMA.P_mo_475085.weight_spaces_indep (M := M) b.h)) l
    · rw [codisjoint_iff, eq_top_iff, ← hS_lie, Submodule.span_le]
      rintro y ⟨u, rfl⟩
      by_cases hu : wt b.A l u = l
      · exact Submodule.mem_sup_left (hu ▸ OMA.P_mo_475085.actF_mem_space b hv u)
      · exact Submodule.mem_sup_right
          (Submodule.mem_iSup_of_mem (wt b.A l u)
            (Submodule.mem_iSup_of_mem hu (OMA.P_mo_475085.actF_mem_space b hv u)))
  let vEquiv : (ℂ ∙ v) ≃ₗ[ℂ] ℂ :=
    (LinearEquiv.toSpanNonzeroSingleton ℂ M v hv0).symm
  let φ : M →ₗ[ℂ] ℂ :=
    vEquiv.toLinearMap.comp ((LinearEquiv.ofEq _ _ hspace_l).toLinearMap.comp
      (Submodule.linearProjOfIsCompl _ _ hcompl))
  have hφ_v : φ v = 1 := by
    have hproj : Submodule.linearProjOfIsCompl _ _ hcompl v = ⟨v, hv⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hcompl ⟨v, hv⟩
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hproj]
    have : LinearEquiv.ofEq _ _ hspace_l ⟨v, hv⟩ = ⟨v, Submodule.mem_span_singleton_self v⟩ := rfl
    rw [this]
    have h1 : (LinearEquiv.toSpanNonzeroSingleton ℂ M v hv0) 1 = ⟨v, Submodule.mem_span_singleton_self v⟩ := by
      ext; simp [LinearEquiv.toSpanNonzeroSingleton]
    rw [← h1]
    exact vEquiv.apply_symm_apply 1
  have hφ_ne : ∀ μ ≠ l, ∀ y ∈ space (M := M) b.h μ, φ y = 0 := by
    intro μ hμ y hy
    have hmem : y ∈ ⨆ μ' ≠ l, space (M := M) b.h μ' :=
      Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hy)
    have hproj : Submodule.linearProjOfIsCompl _ _ hcompl y = 0 :=
      Submodule.linearProjOfIsCompl_apply_right hcompl ⟨y, hmem⟩
    simp [φ, hproj]
  have hφ_eq_zero_iff : ∀ y ∈ space (M := M) b.h l, φ y = 0 → y = 0 := by
    intro y hy h0
    have hspan : y ∈ ℂ ∙ v := hspace_l ▸ hy
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hspan
    rw [map_smul, hφ_v, smul_eq_mul, mul_one] at h0
    simp [h0]
  let n : ℕ := level c l m
  by_cases hm : ∃ u : List ι, wt b.A l u = m
  · obtain ⟨u₀, hu₀⟩ := hm
    have hht_m : OMA.P_mo_475085.ht c l m = (n : ℂ) := by
      have hn : n = u₀.length := (OMA.P_mo_475085.length_eq_level_of_wt_eq hc hu₀).symm
      rw [← hu₀, OMA.P_mo_475085.ht_wt hc l u₀, hn]
    let W := {w : List.Vector ι n // wt b.A l w.val = m}
    let R := List.Vector ι n
    let gen : (W → ℂ) →ₗ[ℂ] space (M := M) b.h m :=
      { toFun := fun α => ⟨∑ w : W, α w • OMA.P_mo_475085.actF b.f w.val.val v,
          Submodule.sum_mem _ fun w _ => (space b.h m).smul_mem _
            (by
              have hmem := OMA.P_mo_475085.actF_mem_space b hv w.val.val
              rwa [w.property] at hmem)⟩
        map_add' := fun α β => by
          ext; simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun t α => by
          ext; simp [Finset.smul_sum, mul_smul] }
    have hgen_surj : Function.Surjective gen := by
      rintro ⟨x, hx⟩
      have hx' := hmem_wt m x hx
      have hset : {y : M | ∃ u : List ι, wt b.A l u = m ∧ OMA.P_mo_475085.actF b.f u v = y} ⊆
          Set.range (fun w : W => OMA.P_mo_475085.actF b.f w.val.val v) := by
        rintro y ⟨u, hu, rfl⟩
        exact ⟨⟨⟨u, OMA.P_mo_475085.length_eq_level_of_wt_eq hc hu⟩, hu⟩, rfl⟩
      have hx'' : x ∈ Submodule.span ℂ (Set.range (fun w : W => OMA.P_mo_475085.actF b.f w.val.val v)) :=
        Submodule.span_mono hset hx'
      rw [Submodule.mem_span_range_iff_exists_fun] at hx''
      obtain ⟨α, hα⟩ := hx''
      exact ⟨α, Subtype.ext hα⟩
    let ev : space (M := M) b.h m →ₗ[ℂ] (R → ℂ) :=
      { toFun := fun x r => φ (OMA.P_mo_475085.actE b.e r.val x.val)
        map_add' := fun x y => by ext r; simp [OMA.P_mo_475085.actE_linear]
        map_smul' := fun t x => by ext r; simp [OMA.P_mo_475085.actE_smul] }
    have hev_inj : Function.Injective ev := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, hx⟩ hev0
      have hzero_ge : ∀ r : List ι, n ≤ r.length → OMA.P_mo_475085.actE b.e r x = 0 := by
        intro r hr
        have hmem_r : OMA.P_mo_475085.actE b.e r x ∈ space b.h (OMA.P_mo_475085.wtUp b.A m r) :=
          OMA.P_mo_475085.actE_mem_space b hx r
        have hht_r : OMA.P_mo_475085.ht c l (OMA.P_mo_475085.wtUp b.A m r) = (n : ℂ) - (r.length : ℂ) := by
          rw [OMA.P_mo_475085.ht_wtUp hc l m r, hht_m]
        rcases eq_or_lt_of_le hr with heq | hlt
        · by_cases hrl : OMA.P_mo_475085.wtUp b.A m r = l
          · have hφ0 : φ (OMA.P_mo_475085.actE b.e r x) = 0 := by
              exact congrFun hev0 ⟨r, heq.symm⟩
            exact hφ_eq_zero_iff _ (hrl ▸ hmem_r) hφ0
          · have hno : ¬ ∃ u : List ι, wt b.A l u = OMA.P_mo_475085.wtUp b.A m r := by
              rintro ⟨u, hu⟩
              have hu_len : (u.length : ℂ) = 0 := by
                rw [← OMA.P_mo_475085.ht_wt hc l u, hu, hht_r, heq, sub_self]
              have hu_nil : u = [] := List.eq_nil_of_length_eq_zero (by exact_mod_cast hu_len)
              subst hu_nil
              exact hrl hu.symm
            have hbot := hspace_empty _ hno
            rw [hbot] at hmem_r
            exact hmem_r
        · have hno : ¬ ∃ u : List ι, wt b.A l u = OMA.P_mo_475085.wtUp b.A m r := by
            rintro ⟨u, hu⟩
            have hu_len : (u.length : ℂ) = (n : ℂ) - (r.length : ℂ) := by
              rw [← OMA.P_mo_475085.ht_wt hc l u, hu, hht_r]
            have hre := congrArg Complex.re hu_len
            simp at hre
            have : (u.length : ℝ) ≥ 0 := Nat.cast_nonneg u.length
            have : (n : ℝ) < (r.length : ℝ) := Nat.cast_lt.mpr hlt
            linarith
          have hbot := hspace_empty _ hno
          rw [hbot] at hmem_r
          exact hmem_r
      by_cases hn0 : n = 0
      · exact Subtype.ext (hzero_ge [] (by omega))
      · let P : Submodule ℂ M := Submodule.span ℂ
          {y | ∃ (u r : List ι), r.length < n ∧
            OMA.P_mo_475085.actF b.f u (OMA.P_mo_475085.actE b.e r x) = y}
        have hP_f : ∀ j y, y ∈ P → ⁅b.f j, y⁆ ∈ P := by
          intro j y hy
          induction hy using Submodule.span_induction with
          | mem z hz =>
            obtain ⟨u, r, hr, rfl⟩ := hz
            exact Submodule.subset_span ⟨j :: u, r, hr, rfl⟩
          | zero => simp
          | add a' b' _ _ ha hb => rw [lie_add]; exact P.add_mem ha hb
          | smul t a' _ ha => rw [lie_smul]; exact P.smul_mem t ha
        let P' : LieSubmodule ℂ L M := OMA.P_mo_475085.toLieSubmoduleOfBasis b P
          (by
            intro k y hy
            induction hy using Submodule.span_induction with
            | mem z hz =>
              obtain ⟨u, r, hr, rfl⟩ := hz
              refine OMA.P_mo_475085.lie_e_actF_eq_sum b
                (OMA.P_mo_475085.actE_mem_space b hx r) k u P
                (fun u' => Submodule.subset_span ⟨u', r, hr, rfl⟩)
                hP_f
                ?_
              rw [← OMA.P_mo_475085.actE_append_singleton b.e r k x]
              by_cases hlt' : (r ++ [k]).length < n
              · exact Submodule.subset_span ⟨[], r ++ [k], hlt', rfl⟩
              · have hge : n ≤ (r ++ [k]).length := le_of_not_gt hlt'
                rw [hzero_ge (r ++ [k]) hge]
                exact P.zero_mem
            | zero => simp
            | add a' b' _ _ ha hb => rw [lie_add]; exact P.add_mem ha hb
            | smul t a' _ ha => rw [lie_smul]; exact P.smul_mem t ha)
          hP_f
        have hP_le : P ≤ ⨆ μ ≠ l, space (M := M) b.h μ := by
          rw [Submodule.span_le]
          rintro y ⟨u, r, hr, rfl⟩
          have hmem_y : OMA.P_mo_475085.actF b.f u (OMA.P_mo_475085.actE b.e r x) ∈
              space b.h (wt b.A (OMA.P_mo_475085.wtUp b.A m r) u) :=
            OMA.P_mo_475085.actF_mem_space b (OMA.P_mo_475085.actE_mem_space b hx r) u
          have hne_l : wt b.A (OMA.P_mo_475085.wtUp b.A m r) u ≠ l := by
            intro heq
            have hht_eq : OMA.P_mo_475085.ht c l (wt b.A (OMA.P_mo_475085.wtUp b.A m r) u) = 0 := by
              rw [heq, OMA.P_mo_475085.ht_self]
            rw [OMA.P_mo_475085.ht_wt_gen hc l _ u, OMA.P_mo_475085.ht_wtUp hc l m r, hht_m] at hht_eq
            have hre := congrArg Complex.re hht_eq
            simp at hre
            have : (u.length : ℝ) ≥ 0 := Nat.cast_nonneg u.length
            have : (r.length : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hr
            linarith
          exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hne_l hmem_y)
        have hP_ne_top : P' ≠ ⊤ := by
          intro htop
          have hvm : v ∈ P := by
            change v ∈ P'.toSubmodule; rw [htop]; trivial
          have hv_ne := hP_le hvm
          have hdisj := hcompl.disjoint
          have hv0' : v = 0 := (Submodule.disjoint_def.mp hdisj) v hv hv_ne
          exact hv0 hv0'
        have hP_bot : P' = ⊥ := (hirr P').resolve_right hP_ne_top
        have hxm : x ∈ P' := Submodule.subset_span ⟨[], [], Nat.pos_of_ne_zero hn0, rfl⟩
        rw [hP_bot] at hxm
        exact Subtype.ext hxm
    have hrange_eq : LinearMap.range ev =
        Submodule.span ℂ (Set.range (fun w : W => fun r : R => entry b.A l r.val w.val.val)) := by
      rw [← LinearMap.range_comp_of_range_eq_top ev (LinearMap.range_eq_top.mpr hgen_surj)]
      ext f
      simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.mem_span_range_iff_exists_fun]
      refine exists_congr fun α => ?_
      have heval : ev (gen α) = ∑ w : W, α w • (fun r : R => entry b.A l r.val w.val.val) := by
        ext r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change φ (OMA.P_mo_475085.actE b.e r.val (∑ w : W, α w • OMA.P_mo_475085.actF b.f w.val.val v)) = _
        have hact_sum : OMA.P_mo_475085.actE b.e r.val (∑ w : W, α w • OMA.P_mo_475085.actF b.f w.val.val v) =
            ∑ w : W, α w • OMA.P_mo_475085.actE b.e r.val (OMA.P_mo_475085.actF b.f w.val.val v) := by
          calc OMA.P_mo_475085.actE b.e r.val (∑ w : W, α w • OMA.P_mo_475085.actF b.f w.val.val v)
              = OMA.P_mo_475085.actELin b.e r.val (∑ w : W, α w • OMA.P_mo_475085.actF b.f w.val.val v) := rfl
            _ = ∑ w : W, OMA.P_mo_475085.actELin b.e r.val (α w • OMA.P_mo_475085.actF b.f w.val.val v) :=
                map_sum _ _ _
            _ = ∑ w : W, α w • OMA.P_mo_475085.actE b.e r.val (OMA.P_mo_475085.actF b.f w.val.val v) :=
                Finset.sum_congr rfl fun w _ => OMA.P_mo_475085.actE_smul b.e r.val (α w) _
        rw [hact_sum, map_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [map_smul, smul_eq_mul]
        congr 1
        rw [OMA.P_mo_475085.phi_actE_actF b he hv φ r.val w.val.val]
        change (r.val.foldr (fun k p u => cut b.A l k u p) (fun u => φ (OMA.P_mo_475085.actF b.f u v))) w.val.val =
          (r.val.foldr (fun k p u => cut b.A l k u p) (fun _ => 1)) w.val.val
        refine OMA.P_mo_475085.foldr_cut_congr_length b.A l r.val w.val.val _ _ ?_
        intro u hu
        have hulen : u.length = 0 := by
          have hrlen : r.val.length = n := r.property
          have hwlen : w.val.val.length = n := w.val.property
          omega
        have hunil : u = [] := List.eq_nil_of_length_eq_zero hulen
        subst hunil
        exact hφ_v
      rw [heval]
    have hequiv : space (M := M) b.h m ≃ₗ[ℂ] LinearMap.range ev :=
      LinearEquiv.ofInjective ev hev_inj
    have hfd_range : FiniteDimensional ℂ (LinearMap.range ev) := inferInstance
    refine ⟨hequiv.symm.finiteDimensional, ?_⟩
    rw [hequiv.finrank_eq, hrange_eq]
    rfl
  · have hbot : space (M := M) b.h m = ⊥ := hspace_empty m hm
    refine ⟨by rw [hbot]; infer_instance, ?_⟩
    rw [hbot, finrank_bot]
    symm
    change Module.finrank ℂ (Submodule.span ℂ (Set.range
      (fun w : {w : List.Vector ι n // wt b.A l w.val = m} =>
        fun r : List.Vector ι n => entry b.A l r.val w.val.val))) = 0
    have hemp : Set.range
        (fun w : {w : List.Vector ι n // wt b.A l w.val = m} =>
          fun r : List.Vector ι n => entry b.A l r.val w.val.val) = ∅ := by
      ext f; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro w _; exact hm ⟨w.1.1, w.2⟩
    rw [hemp, Submodule.span_empty, finrank_bot]
