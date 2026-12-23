import OMAStatements.S_mo_369698

namespace OMA.P_mo_369698

open Classical in
section

universe u v

variable {k : Type u} [Field k] {g : Type v} [LieRing g] [LieAlgebra k g]

noncomputable def compSub (h : LieSubalgebra k g) : Submodule k g :=
  Classical.choose h.toSubmodule.exists_isCompl

lemma compSub_isCompl (h : LieSubalgebra k g) : IsCompl h.toSubmodule (compSub h) :=
  Classical.choose_spec h.toSubmodule.exists_isCompl

abbrev Idx (h : LieSubalgebra k g) : Type v :=
  Module.Basis.ofVectorSpaceIndex k (compSub h)

noncomputable def qBasis (h : LieSubalgebra k g) : Module.Basis (Idx h) k (compSub h) :=
  Module.Basis.ofVectorSpace k (compSub h)

noncomputable local instance idxLin (h : LieSubalgebra k g) : LinearOrder (Idx h) :=
  @linearOrderOfSTO (Idx h) WellOrderingRel _ _

abbrev Rep (h : LieSubalgebra k g) : Type (max u v) :=
  (Idx h →₀ ℕ) →₀ k

noncomputable def mon {h : LieSubalgebra k g} (α : Idx h →₀ ℕ) : Rep h :=
  Finsupp.single α 1

def deg {ι : Type*} (α : ι →₀ ℕ) : ℕ :=
  α.sum fun _ n => n

lemma deg_single_add {ι : Type*} (j : ι) (α : ι →₀ ℕ) :
    deg (α + Finsupp.single j 1) = deg α + 1 := by
  simp only [deg]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

lemma deg_sub_single {ι : Type*} {α : ι →₀ ℕ} {j : ι} (hj : j ∈ α.support) :
    (α - Finsupp.single j 1) + Finsupp.single j 1 = α ∧
      deg (α - Finsupp.single j 1) + 1 = deg α := by
  have hpos : 1 ≤ α j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  have heq : (α - Finsupp.single j 1) + Finsupp.single j 1 = α := by
    ext i; by_cases hi : i = j <;> simp [hi, hpos]
  refine ⟨heq, ?_⟩
  rw [← deg_single_add j (α - Finsupp.single j 1), heq]

lemma support_sub_subset {ι : Type*} (α β : ι →₀ ℕ) : (α - β).support ⊆ α.support := by
  intro i hi
  rw [Finsupp.mem_support_iff] at hi ⊢
  intro h0; apply hi; simp [h0]

lemma min'_single_add {ι : Type*} [LinearOrder ι] {α : ι →₀ ℕ} {j : ι}
    (hle : ∀ i ∈ α.support, j ≤ i) :
    (α + Finsupp.single j 1).support.Nonempty ∧
      ∀ hne, (α + Finsupp.single j 1).support.min' hne = j ∧
        (α + Finsupp.single j 1) - Finsupp.single j 1 = α := by
  have hjmem : j ∈ (α + Finsupp.single j 1).support := by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
  refine ⟨⟨j, hjmem⟩, fun hne => ⟨?_, by ext i; simp⟩⟩
  refine le_antisymm (Finset.min'_le _ _ hjmem) (Finset.le_min' _ _ _ fun i hi => ?_)
  rcases Finset.mem_union.mp (Finsupp.support_add hi) with hi1 | hi2
  · exact hle i hi1
  · have := Finsupp.support_single_subset hi2; rw [Finset.mem_singleton] at this; subst this; exact le_rfl

noncomputable def pq (h : LieSubalgebra k g) : g →ₗ[k] compSub h :=
  (compSub h).projectionOnto h.toSubmodule (compSub_isCompl h).symm

noncomputable def ph (h : LieSubalgebra k g) : g →ₗ[k] h.toSubmodule :=
  h.toSubmodule.projectionOnto (compSub h) (compSub_isCompl h)

lemma pq_add_ph (h : LieSubalgebra k g) (x : g) : (pq h x : g) + (ph h x : g) = x := by
  simpa [pq, ph, Submodule.coe_projectionOnto_apply, add_comm] using
    Submodule.projection_add_projection_eq_self (compSub_isCompl h) x

lemma pq_mem_h {h : LieSubalgebra k g} {x : g} (hx : x ∈ h) : pq h x = 0 :=
  (Submodule.projectionOnto_apply_eq_zero_iff (compSub_isCompl h).symm).mpr hx

lemma ph_compSub {h : LieSubalgebra k g} (y : compSub h) : ph h (y : g) = 0 :=
  (Submodule.projectionOnto_apply_eq_zero_iff (compSub_isCompl h)).mpr y.2

lemma pq_compSub {h : LieSubalgebra k g} (y : compSub h) : pq h (y : g) = y :=
  Submodule.projectionOnto_apply_left (compSub_isCompl h).symm y

noncomputable def actWith (h : LieSubalgebra k g)
    (frem : (Idx h →₀ ℕ) → g →ₗ[k] Rep h) : g →ₗ[k] Module.End k (Rep h) where
  toFun z := Finsupp.linearCombination k fun γ =>
    Finsupp.linearCombination k (fun j => mon (γ + Finsupp.single j 1)) ((qBasis h).repr (pq h z)) +
      frem γ z
  map_add' z₁ z₂ := by
    apply Finsupp.lhom_ext; intro γ b
    simp only [Finsupp.linearCombination_single, map_add, LinearMap.add_apply, smul_add]; abel
  map_smul' r z := by
    apply Finsupp.lhom_ext; intro γ b
    simp only [Finsupp.linearCombination_single, map_smul, LinearMap.smul_apply,
      RingHom.id_apply, smul_add, smul_comm b r]

lemma deg_actWith_le {h : LieSubalgebra k g}
    {frem : (Idx h →₀ ℕ) → g →ₗ[k] Rep h} {n : ℕ}
    (hfrem : ∀ γ x δ, deg γ ≤ n → δ ∈ (frem γ x).support → deg δ ≤ deg γ)
    {z : g} {p : Rep h} (hp : ∀ γ ∈ p.support, deg γ ≤ n)
    {δ : Idx h →₀ ℕ} (hδ : δ ∈ (actWith h frem z p).support) : deg δ ≤ n + 1 := by
  by_contra hgt; apply Finsupp.mem_support_iff.mp hδ
  dsimp [actWith]; rw [Finsupp.linearCombination_apply, Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun γ hγ => ?_
  have hγn : deg γ ≤ n := hp γ hγ
  simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_add, Pi.add_apply, smul_eq_mul]
  have h1 : (Finsupp.linearCombination k (fun j => mon (γ + Finsupp.single j 1))
      ((qBasis h).repr (pq h z))) δ = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [mon, Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply]
    split_ifs with heq
    · subst heq; rw [deg_single_add] at hgt; omega
    · simp
  have h2 : (frem γ z) δ = 0 := by
    by_contra hne; have := hfrem γ z δ hγn (Finsupp.mem_support_iff.mpr hne); omega
  simp [h1, h2]

noncomputable def qFunMap {h : LieSubalgebra k g} (gF : Idx h → Rep h) : compSub h →ₗ[k] Rep h :=
  (Finsupp.linearCombination k gF).comp (qBasis h).repr.toLinearMap

lemma qFunMap_apply_basis {h : LieSubalgebra k g} (gF : Idx h → Rep h) (j : Idx h) :
    qFunMap gF (qBasis h j) = gF j := by simp [qFunMap]

lemma deg_qFunMap_le {h : LieSubalgebra k g} (gF : Idx h → Rep h) {n : ℕ}
    (hgF : ∀ j δ, δ ∈ (gF j).support → deg δ ≤ n) (y : compSub h)
    {δ : Idx h →₀ ℕ} (hδ : δ ∈ (qFunMap gF y).support) : deg δ ≤ n := by
  by_contra hgt; apply Finsupp.mem_support_iff.mp hδ
  dsimp [qFunMap]; rw [Finsupp.linearCombination_apply, Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have : (gF j) δ = 0 := by by_contra hne; exact hgt (hgF j δ (Finsupp.mem_support_iff.mpr hne))
  simp [this]

noncomputable def rem (h : LieSubalgebra k g) (α : Idx h →₀ ℕ) :
    { f : g →ₗ[k] Rep h // ∀ x γ, γ ∈ (f x).support → deg γ ≤ deg α } :=
  if hα : α = 0 then ⟨0, by simp⟩
  else
    let hne : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα
    let j₁ : Idx h := α.support.min' hne
    let β : Idx h →₀ ℕ := α - Finsupp.single j₁ 1
    have hβ : deg β + 1 = deg α := (deg_sub_single (α.support.min'_mem hne)).2
    have hlt : deg β < deg α := by omega
    let rβ := rem h β
    let frem_lt : (Idx h →₀ ℕ) → g →ₗ[k] Rep h := fun γ =>
      if hγ : deg γ < deg α then (rem h γ).1 else 0
    let aLt := actWith h frem_lt
    let e (j : Idx h) : g := (qBasis h j : g)
    let qMap : compSub h →ₗ[k] Rep h :=
      qFunMap fun j => if j₁ < j then aLt (e j₁) (rβ.1 (e j)) + aLt ⁅e j, e j₁⁆ (mon β) else 0
    let hMap : h.toSubmodule →ₗ[k] Rep h :=
      { toFun := fun x => aLt (e j₁) (rβ.1 (x : g)) + aLt ⁅(x : g), e j₁⁆ (mon β)
        map_add' := fun x y => by simp only [Submodule.coe_add, map_add, add_lie, LinearMap.add_apply]; abel
        map_smul' := fun r x => by
          simp only [SetLike.val_smul, map_smul, smul_lie, RingHom.id_apply, LinearMap.smul_apply, smul_add] }
    ⟨qMap.comp (pq h) + hMap.comp (ph h), fun x δ hδ => by
      have hfrem : ∀ γ z μ, deg γ ≤ deg β → μ ∈ (frem_lt γ z).support → deg μ ≤ deg γ := by
        intro γ z μ hγ hμ
        have hγlt : deg γ < deg α := lt_of_le_of_lt hγ hlt
        simp only [frem_lt, dif_pos hγlt] at hμ; exact (rem h γ).2 z μ hμ
      have hdeg_mon : ∀ μ ∈ (mon (h := h) β).support, deg μ ≤ deg β := by
        intro μ hμ; have := Finsupp.support_single_subset hμ; rw [Finset.mem_singleton] at this; subst this; exact le_rfl
      have hq : ∀ μ ∈ (qMap (pq h x)).support, deg μ ≤ deg α := fun μ hμ =>
        deg_qFunMap_le (fun j => if j₁ < j then aLt (e j₁) (rβ.1 (e j)) + aLt ⁅e j, e j₁⁆ (mon β) else 0)
          (fun j ν hν => by
            split_ifs at hν
            · rcases Finset.mem_union.mp (Finsupp.support_add hν) with h1 | h2
              · exact hβ ▸ deg_actWith_le hfrem (rβ.2 _) h1
              · exact hβ ▸ deg_actWith_le hfrem hdeg_mon h2
            · simp at hν) (pq h x) hμ
      have hh : ∀ μ ∈ (hMap (ph h x)).support, deg μ ≤ deg α := fun μ hμ => by
        rcases Finset.mem_union.mp (Finsupp.support_add hμ) with h1 | h2
        · exact hβ ▸ deg_actWith_le hfrem (rβ.2 _) h1
        · exact hβ ▸ deg_actWith_le hfrem hdeg_mon h2
      rcases Finset.mem_union.mp (Finsupp.support_add hδ) with h1 | h2
      · exact hq δ h1
      · exact hh δ h2⟩
termination_by deg α

noncomputable def act (h : LieSubalgebra k g) : g →ₗ[k] Module.End k (Rep h) :=
  actWith h fun γ => (rem h γ).1

lemma act_mon (h : LieSubalgebra k g) (z : g) (α : Idx h →₀ ℕ) :
    act h z (mon α) = ((qBasis h).repr (pq h z)).sum (fun j d => d • mon (α + Finsupp.single j 1)) +
      (rem h α).1 z := by simp [act, actWith, mon, Finsupp.linearCombination_apply]

lemma act_mon_q (h : LieSubalgebra k g) (j : Idx h) (α : Idx h →₀ ℕ) :
    act h (qBasis h j : g) (mon α) = mon (α + Finsupp.single j 1) + (rem h α).1 (qBasis h j : g) := by
  rw [act_mon, pq_compSub, Module.Basis.repr_self,
    Finsupp.sum_single_index (by simp), one_smul]

lemma act_mon_h (h : LieSubalgebra k g) {x : g} (hx : x ∈ h) (α : Idx h →₀ ℕ) :
    act h x (mon α) = (rem h α).1 x := by
  rw [act_mon, pq_mem_h hx, map_zero, Finsupp.sum_zero_index, zero_add]

lemma actWith_eq_act (h : LieSubalgebra k g) {frem : (Idx h →₀ ℕ) → g →ₗ[k] Rep h} {z : g} {p : Rep h}
    (hp : ∀ γ ∈ p.support, frem γ = (rem h γ).1) :
    actWith h frem z p = act h z p := by
  dsimp [act, actWith]; rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finset.sum_congr rfl fun γ hγ => by simp [hp γ hγ]

lemma rem_q_of_le (h : LieSubalgebra k g) {α : Idx h →₀ ℕ} {j : Idx h}
    (hmin : ∀ i ∈ α.support, j ≤ i) : (rem h α).1 (qBasis h j : g) = 0 := by
  by_cases hα : α = 0
  · subst hα; rw [rem, dif_pos rfl]; rfl
  · rw [rem, dif_neg hα]
    have hne : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα
    have hle : j ≤ α.support.min' hne := Finset.le_min' _ _ _ hmin
    simp only [LinearMap.add_apply, LinearMap.comp_apply, ph_compSub, map_zero, add_zero,
      pq_compSub, qFunMap_apply_basis, if_neg (not_lt.mpr hle)]

lemma act_mon_q_of_le (h : LieSubalgebra k g) {α : Idx h →₀ ℕ} {j : Idx h}
    (hmin : ∀ i ∈ α.support, j ≤ i) :
    act h (qBasis h j : g) (mon α) = mon (α + Finsupp.single j 1) := by
  rw [act_mon_q, rem_q_of_le h hmin, add_zero]

lemma rem_eq_of_ne (h : LieSubalgebra k g) {α : Idx h →₀ ℕ} (hα : α ≠ 0) :
    let hne : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα
    let j₁ := α.support.min' hne
    let β := α - Finsupp.single j₁ 1
    (∀ j, j₁ < j → (rem h α).1 (qBasis h j : g) =
      act h (qBasis h j₁ : g) ((rem h β).1 (qBasis h j : g)) +
        act h ⁅(qBasis h j : g), (qBasis h j₁ : g)⁆ (mon β)) ∧
    (∀ x : h.toSubmodule, (rem h α).1 (x : g) =
      act h (qBasis h j₁ : g) ((rem h β).1 (x : g)) +
        act h ⁅(x : g), (qBasis h j₁ : g)⁆ (mon β)) := by
  intro hne j₁ β
  have hlt : deg β < deg α := by
    have hdeg := (deg_sub_single (α.support.min'_mem hne)).2
    change deg β + 1 = deg α at hdeg
    omega
  have hmon : ∀ γ ∈ (mon (h := h) β).support, deg γ < deg α := by
    intro γ hγ; have := Finsupp.support_single_subset hγ; rw [Finset.mem_singleton] at this; subst this; exact hlt
  have hr : ∀ z γ, γ ∈ ((rem h β).1 z).support → deg γ < deg α :=
    fun z γ hγ => lt_of_le_of_lt ((rem h β).2 z γ hγ) hlt
  constructor
  · intro j hj
    conv_lhs => rw [rem, dif_neg hα]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, ph_compSub, map_zero, add_zero,
      pq_compSub, qFunMap_apply_basis]
    have hj' : α.support.min' hne < j := hj
    rw [if_pos hj']
    rw [actWith_eq_act h (fun γ hγ => dif_pos (hr _ γ hγ)),
      actWith_eq_act h (fun γ hγ => dif_pos (hmon γ hγ))]
  · intro x
    conv_lhs => rw [rem, dif_neg hα]
    have hpq : pq h (x : g) = 0 := pq_mem_h x.2
    have hph : ph h (x : g) = x := Submodule.projectionOnto_apply_left (compSub_isCompl h) x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hpq, map_zero, zero_add, hph,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [actWith_eq_act h (fun γ hγ => dif_pos (hr _ γ hγ)),
      actWith_eq_act h (fun γ hγ => dif_pos (hmon γ hγ))]

lemma linear_ext_q_h (h : LieSubalgebra k g) {M : Type*} [AddCommGroup M] [Module k M]
    (F G : g →ₗ[k] M)
    (hq : ∀ j : Idx h, F (qBasis h j : g) = G (qBasis h j : g))
    (hh : ∀ x : h.toSubmodule, F (x : g) = G (x : g)) (z : g) : F z = G z := by
  rw [← pq_add_ph h z, map_add, map_add, hh (ph h z)]
  congr 1
  rw [← (qBasis h).linearCombination_repr (pq h z), Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [hq j]

lemma act_step (h : LieSubalgebra k g) {α : Idx h →₀ ℕ} (hα : α ≠ 0) (z : g) :
    let hne : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα
    let j₀ := α.support.min' hne
    let β := α - Finsupp.single j₀ 1
    act h z (mon α) = act h (qBasis h j₀ : g) (act h z (mon β)) +
      act h ⁅z, (qBasis h j₀ : g)⁆ (mon β) := by
  intro hne j₀ β
  let e := fun j : Idx h => (qBasis h j : g)
  let F : g →ₗ[k] Rep h :=
    { toFun := fun w => act h w (mon α)
      map_add' := fun a b => by simp only [map_add, LinearMap.add_apply]
      map_smul' := fun r a => by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  let G : g →ₗ[k] Rep h :=
    { toFun := fun w => act h (e j₀) (act h w (mon β)) + act h ⁅w, e j₀⁆ (mon β)
      map_add' := fun a b => by simp only [map_add, LinearMap.add_apply, add_lie]; abel
      map_smul' := fun r a => by simp only [map_smul, LinearMap.smul_apply, smul_lie, RingHom.id_apply, smul_add] }
  change F z = G z
  refine linear_ext_q_h h F G (fun j => ?_) (fun x => ?_) z
  · dsimp [F, G]
    have hβ_min : ∀ i ∈ β.support, j₀ ≤ i := fun i hi => Finset.min'_le _ _ (support_sub_subset _ _ hi)
    have hα_eq : β + Finsupp.single j₀ 1 = α := (deg_sub_single (α.support.min'_mem hne)).1
    rcases lt_trichotomy j j₀ with hj | rfl | hj
    · have hminα : ∀ i ∈ α.support, j ≤ i := fun i hi => le_trans hj.le (Finset.min'_le _ _ hi)
      have hminβ : ∀ i ∈ β.support, j ≤ i := fun i hi => le_trans hj.le (hβ_min i hi)
      obtain ⟨hne', hpair⟩ := min'_single_add hminβ
      obtain ⟨hm', ht'⟩ := hpair hne'
      rw [act_mon_q_of_le h hminα, act_mon_q_of_le h hminβ, act_mon_q]
      have hrem := (rem_eq_of_ne h (Finsupp.support_nonempty_iff.mp hne')).1 j₀ (by rw [hm']; exact hj)
      rw [hm', ht'] at hrem
      rw [hrem, rem_q_of_le h hβ_min, map_zero, zero_add, ← lie_skew (e j) (e j₀), map_neg,
        LinearMap.neg_apply, add_neg_cancel_right]
      rw [show β + Finsupp.single j 1 + Finsupp.single j₀ 1 = α + Finsupp.single j 1 by rw [← hα_eq]; abel]
    · rw [act_mon_q_of_le h hβ_min, hα_eq, lie_self, map_zero, LinearMap.zero_apply, add_zero]
    · have hrem := (rem_eq_of_ne h hα).1 j hj
      have hmin_add : ∀ i ∈ (β + Finsupp.single j 1).support, j₀ ≤ i := fun i hi => by
        rcases Finset.mem_union.mp (Finsupp.support_add hi) with h1 | h2
        · exact hβ_min i h1
        · have := Finsupp.support_single_subset h2; rw [Finset.mem_singleton] at this; subst this; exact hj.le
      rw [act_mon_q, hrem, act_mon_q, map_add, act_mon_q_of_le h hmin_add]
      rw [show β + Finsupp.single j 1 + Finsupp.single j₀ 1 = α + Finsupp.single j 1 by rw [← hα_eq]; abel]
      abel
  · dsimp [F, G]
    rw [act_mon_h h x.2, act_mon_h h x.2, (rem_eq_of_ne h hα).2 x]

private lemma abel_add4 {M : Type*} [AddCommGroup M] (a b c d : M) :
    (a + b) + (c + d) = (b + c) + (a + d) := by abel

private lemma abel_step6 {M : Type*} [AddCommGroup M] (a b c d e f : M) :
    (a + b + c) - (d + e + f) = (a - d) + ((c - e) + (b - f)) := by abel

lemma act_lie_eq_n (h : LieSubalgebra k g) :
    ∀ (n : ℕ) (α : Idx h →₀ ℕ), deg α ≤ n → ∀ x y : g,
      act h x (act h y (mon α)) - act h y (act h x (mon α)) = act h ⁅x, y⁆ (mon α) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ih_rep : ∀ (p : Rep h), (∀ γ ∈ p.support, deg γ < n) → ∀ x y : g,
        act h x (act h y p) - act h y (act h x p) = act h ⁅x, y⁆ p := by
      intro p hp x y
      rw [← Finsupp.sum_single p, Finsupp.sum, map_sum, map_sum, map_sum, map_sum, map_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [show Finsupp.single γ (p γ) = p γ • mon γ by simp [mon, Finsupp.smul_single]]
      simp only [map_smul, ← smul_sub]
      congr 1; exact ih (deg γ) (hp γ hγ) γ le_rfl x y
    intro α hαn x y
    have swap : ∀ a b : g,
        (act h a (act h b (mon α)) - act h b (act h a (mon α)) = act h ⁅a, b⁆ (mon α)) →
        act h b (act h a (mon α)) - act h a (act h b (mon α)) = act h ⁅b, a⁆ (mon α) := by
      intro a b hab; rw [← lie_skew b a, map_neg, LinearMap.neg_apply, ← hab, neg_sub]
    let e := fun j : Idx h => (qBasis h j : g)
    have hq_basis : ∀ j₁ j₂ : Idx h, j₁ < j₂ → (∀ i ∈ α.support, j₁ ≤ i) →
        act h (e j₁) (act h (e j₂) (mon α)) - act h (e j₂) (act h (e j₁) (mon α)) =
          act h ⁅e j₁, e j₂⁆ (mon α) := by
      intro j₁ j₂ hlt hmin1
      obtain ⟨hne', hpair⟩ := min'_single_add hmin1
      obtain ⟨hm', ht'⟩ := hpair hne'
      have hmin_add : ∀ i ∈ (α + Finsupp.single j₂ 1).support, j₁ ≤ i := fun i hi => by
        rcases Finset.mem_union.mp (Finsupp.support_add hi) with h1 | h2
        · exact hmin1 i h1
        · have := Finsupp.support_single_subset h2; rw [Finset.mem_singleton] at this; subst this; exact hlt.le
      rw [act_mon_q_of_le h hmin1, act_mon_q, act_mon_q]
      have hrem := (rem_eq_of_ne h (Finsupp.support_nonempty_iff.mp hne')).1 j₂ (by rw [hm']; exact hlt)
      rw [hm', ht'] at hrem
      rw [hrem, map_add, act_mon_q_of_le h hmin_add, ← lie_skew (e j₁) (e j₂), map_neg,
        LinearMap.neg_apply, show α + Finsupp.single j₂ 1 + Finsupp.single j₁ 1 =
          α + Finsupp.single j₁ 1 + Finsupp.single j₂ 1 by abel]
      abel
    have hqh_basis : ∀ (j₁ : Idx h) (yh : h.toSubmodule), (∀ i ∈ α.support, j₁ ≤ i) →
        act h (e j₁) (act h (yh : g) (mon α)) - act h (yh : g) (act h (e j₁) (mon α)) =
          act h ⁅e j₁, (yh : g)⁆ (mon α) := by
      intro j₁ yh hmin1
      obtain ⟨hne', hpair⟩ := min'_single_add hmin1
      obtain ⟨hm', ht'⟩ := hpair hne'
      rw [act_mon_q_of_le h hmin1, act_mon_h h yh.2, act_mon_h h yh.2]
      have hrem := (rem_eq_of_ne h (Finsupp.support_nonempty_iff.mp hne')).2 yh
      rw [hm', ht'] at hrem
      rw [hrem, ← lie_skew (e j₁) (yh : g), map_neg, LinearMap.neg_apply]; abel
    have hmain : (∀ j₁ j₂, act h (e j₁) (act h (e j₂) (mon α)) -
        act h (e j₂) (act h (e j₁) (mon α)) = act h ⁅e j₁, e j₂⁆ (mon α)) ∧
        (∀ (j₁) (yh : h.toSubmodule), act h (e j₁) (act h (yh : g) (mon α)) -
        act h (yh : g) (act h (e j₁) (mon α)) = act h ⁅e j₁, (yh : g)⁆ (mon α)) ∧
        (∀ (xh yh : h.toSubmodule), act h (xh : g) (act h (yh : g) (mon α)) -
        act h (yh : g) (act h (xh : g) (mon α)) = act h ⁅(xh : g), (yh : g)⁆ (mon α)) := by
      by_cases hα : α = 0
      · subst hα; refine ⟨fun j₁ j₂ => ?_, fun j₁ yh => hqh_basis j₁ yh (by simp), fun xh yh => ?_⟩
        · rcases lt_trichotomy j₁ j₂ with h12 | rfl | h21
          · exact hq_basis j₁ j₂ h12 (by simp)
          · simp [lie_self]
          · exact swap _ _ (hq_basis j₂ j₁ h21 (by simp))
        · have h0 : ∀ z ∈ h, act h z (mon (h := h) 0) = 0 := fun z hz => by
            rw [act_mon_h h hz, rem, dif_pos rfl]; rfl
          rw [h0 _ xh.2, h0 _ yh.2, h0 _ (h.lie_mem xh.2 yh.2), map_zero, map_zero, sub_self]
      · have hne : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα
        let j₀ := α.support.min' hne
        let β := α - Finsupp.single j₀ 1
        have hβdeg : deg β < n := by
          have hdeg := (deg_sub_single (α.support.min'_mem hne)).2
          change deg β + 1 = deg α at hdeg
          omega
        have hmin0 : ∀ i ∈ α.support, j₀ ≤ i := fun i hi => Finset.min'_le _ _ hi
        have hβ_min : ∀ i ∈ β.support, j₀ ≤ i := fun i hi => Finset.min'_le _ _ (support_sub_subset _ _ hi)
        have hstep_gt : ∀ w z : g, ((∃ j, j₀ < j ∧ w = e j) ∨ w ∈ h) →
            ((∃ j, j₀ < j ∧ z = e j) ∨ z ∈ h) →
            act h w (act h (e j₀) (act h z (mon β))) -
              act h (e j₀) (act h w (act h z (mon β))) =
            act h ⁅w, e j₀⁆ (act h z (mon β)) := by
          intro w z hw hz
          have hrem_deg : ∀ γ ∈ ((rem h β).1 z).support, deg γ < n :=
            fun γ hγ => lt_of_le_of_lt ((rem h β).2 z γ hγ) hβdeg
          rcases hz with ⟨jz, hjz, rfl⟩ | hzh
          · rw [act_mon_q, map_add, map_add, map_add]
            have hmin_add : ∀ i ∈ (β + Finsupp.single jz 1).support, j₀ ≤ i := fun i hi => by
              rcases Finset.mem_union.mp (Finsupp.support_add hi) with h1 | h2
              · exact hβ_min i h1
              · have := Finsupp.support_single_subset h2; rw [Finset.mem_singleton] at this; subst this; exact hjz.le
            obtain ⟨hne_add, hpair_add⟩ := min'_single_add hmin_add
            obtain ⟨hm_add, ht_add⟩ := hpair_add hne_add
            have hst := act_step h (Finsupp.support_nonempty_iff.mp hne_add) w
            dsimp only at hst
            rw [hm_add, ht_add] at hst
            change act h w (mon ((β + Finsupp.single jz 1) + Finsupp.single j₀ 1)) =
              act h (e j₀) (act h w (mon (β + Finsupp.single jz 1))) +
                act h ⁅w, e j₀⁆ (mon (β + Finsupp.single jz 1)) at hst
            have hact0 : act h (e j₀) (mon (β + Finsupp.single jz 1)) =
                mon ((β + Finsupp.single jz 1) + Finsupp.single j₀ 1) :=
              act_mon_q_of_le h hmin_add
            have ih2 := ih_rep _ hrem_deg w (e j₀)
            have ih2' : act h w (act h (e j₀) ((rem h β).1 (e jz))) =
                act h ⁅w, e j₀⁆ ((rem h β).1 (e jz)) + act h (e j₀) (act h w ((rem h β).1 (e jz))) :=
              eq_add_of_sub_eq ih2
            rw [hact0, hst, sub_eq_iff_eq_add, ih2', map_add, map_add]
            apply abel_add4
          · rw [act_mon_h h hzh]
            exact ih_rep _ hrem_deg w (e j₀)
        have hgt_xy : ∀ x' y' : g, ((∃ j, j₀ < j ∧ x' = e j) ∨ x' ∈ h) →
            ((∃ j, j₀ < j ∧ y' = e j) ∨ y' ∈ h) →
            act h x' (act h y' (mon α)) - act h y' (act h x' (mon α)) =
              act h ⁅x', y'⁆ (mon α) := by
          intro x' y' hx' hy'
          have h1 : act h x' (mon α) = act h (e j₀) (act h x' (mon β)) + act h ⁅x', e j₀⁆ (mon β) :=
            act_step h hα x'
          have h2 : act h y' (mon α) = act h (e j₀) (act h y' (mon β)) + act h ⁅y', e j₀⁆ (mon β) :=
            act_step h hα y'
          have h3 : act h ⁅x', y'⁆ (mon α) =
              act h (e j₀) (act h ⁅x', y'⁆ (mon β)) + act h ⁅⁅x', y'⁆, e j₀⁆ (mon β) :=
            act_step h hα ⁅x', y'⁆
          have hsx := hstep_gt x' y' hx' hy'
          have hsy := hstep_gt y' x' hy' hx'
          have ihβ1 := ih (deg β) hβdeg β le_rfl x' y'
          have ihβ2 := ih (deg β) hβdeg β le_rfl ⁅x', e j₀⁆ y'
          have ihβ3 := ih (deg β) hβdeg β le_rfl x' ⁅y', e j₀⁆
          have hjac : ⁅x', ⁅y', e j₀⁆⁆ + ⁅⁅x', e j₀⁆, y'⁆ = ⁅⁅x', y'⁆, e j₀⁆ := by
            have hleib := leibniz_lie x' y' (e j₀)
            rw [← lie_skew ⁅x', e j₀⁆ y', hleib]; abel
          have hsx' : act h x' (act h (e j₀) (act h y' (mon β))) =
              act h (e j₀) (act h x' (act h y' (mon β))) + act h ⁅x', e j₀⁆ (act h y' (mon β)) :=
            eq_add_of_sub_eq' hsx
          have hsy' : act h y' (act h (e j₀) (act h x' (mon β))) =
              act h (e j₀) (act h y' (act h x' (mon β))) + act h ⁅y', e j₀⁆ (act h x' (mon β)) :=
            eq_add_of_sub_eq' hsy
          have hstep1 : act h (e j₀) (act h x' (act h y' (mon β))) -
              act h (e j₀) (act h y' (act h x' (mon β))) =
              act h (e j₀) (act h ⁅x', y'⁆ (mon β)) := by
            rw [← map_sub, ihβ1]
          have hstep2 : act h ⁅x', ⁅y', e j₀⁆⁆ (mon β) + act h ⁅⁅x', e j₀⁆, y'⁆ (mon β) =
              act h ⁅⁅x', y'⁆, e j₀⁆ (mon β) := by
            rw [← LinearMap.add_apply, ← map_add, hjac]
          rw [h1, h2, h3, map_add, map_add, hsx', hsy']
          rw [abel_step6, hstep1, ihβ3, ihβ2, hstep2]
        refine ⟨fun j₁ j₂ => ?_, fun j₁ yh => ?_, fun xh yh =>
          hgt_xy _ _ (Or.inr xh.2) (Or.inr yh.2)⟩
        · rcases lt_trichotomy j₁ j₂ with h12 | rfl | h21
          · by_cases hj1 : j₁ ≤ j₀
            · exact hq_basis j₁ j₂ h12 (fun i hi => le_trans hj1 (hmin0 i hi))
            · exact hgt_xy _ _ (Or.inl ⟨j₁, not_le.mp hj1, rfl⟩)
                (Or.inl ⟨j₂, lt_trans (not_le.mp hj1) h12, rfl⟩)
          · simp [lie_self]
          · by_cases hj2 : j₂ ≤ j₀
            · exact swap _ _ (hq_basis j₂ j₁ h21 (fun i hi => le_trans hj2 (hmin0 i hi)))
            · exact hgt_xy _ _ (Or.inl ⟨j₁, lt_trans (not_le.mp hj2) h21, rfl⟩)
                (Or.inl ⟨j₂, not_le.mp hj2, rfl⟩)
        · by_cases hj1 : j₁ ≤ j₀
          · exact hqh_basis j₁ yh (fun i hi => le_trans hj1 (hmin0 i hi))
          · exact hgt_xy _ _ (Or.inl ⟨j₁, not_le.mp hj1, rfl⟩) (Or.inr yh.2)
    -- Bilinear lifting from hmain to arbitrary x, y
    let Fx (w : g) : g →ₗ[k] Rep h :=
      { toFun := fun y' => act h w (act h y' (mon α)) - act h y' (act h w (mon α)) - act h ⁅w, y'⁆ (mon α)
        map_add' := fun a b => by simp only [map_add, LinearMap.add_apply, lie_add]; abel
        map_smul' := fun r a => by simp only [map_smul, LinearMap.smul_apply, lie_smul, RingHom.id_apply, smul_sub] }
    have hFx : ∀ w, (∀ j, Fx w (e j) = 0) → (∀ yh : h.toSubmodule, Fx w (yh : g) = 0) → Fx w y = 0 :=
      fun w hq hh => linear_ext_q_h h (Fx w) 0 hq hh y
    rw [← sub_eq_zero]
    change Fx x y = 0
    have hFy : ∀ y' : g, ((∀ j, Fx (e j) y' = 0) → (∀ xh : h.toSubmodule, Fx (xh : g) y' = 0) →
        Fx x y' = 0) := by
      intro y' hq hh
      let Gy : g →ₗ[k] Rep h :=
        { toFun := fun w => Fx w y'
          map_add' := fun a b => by dsimp [Fx]; simp only [map_add, LinearMap.add_apply, add_lie]; abel
          map_smul' := fun r a => by dsimp [Fx]; simp only [map_smul, LinearMap.smul_apply, smul_lie, smul_sub] }
      exact linear_ext_q_h h Gy 0 hq hh x
    refine hFy y (fun j => hFx (e j) (fun j₂ => sub_eq_zero.mpr (hmain.1 j j₂))
        (fun yh => sub_eq_zero.mpr (hmain.2.1 j yh)))
      (fun xh => hFx (xh : g) (fun j₂ => sub_eq_zero.mpr (swap _ _ (hmain.2.1 j₂ xh)))
        (fun yh => sub_eq_zero.mpr (hmain.2.2 xh yh)))

lemma act_lie_eq (h : LieSubalgebra k g) (x y : g) (p : Rep h) :
    act h x (act h y p) - act h y (act h x p) = act h ⁅x, y⁆ p := by
  rw [← Finsupp.sum_single p, Finsupp.sum, map_sum, map_sum, map_sum, map_sum, map_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [show Finsupp.single γ (p γ) = p γ • mon γ by simp [mon, Finsupp.smul_single]]
  simp only [map_smul, ← smul_sub]
  congr 1
  exact act_lie_eq_n h (deg γ) γ le_rfl x y

end

end OMA.P_mo_369698

open Classical OMA.P_mo_369698 in
theorem OMA.solution : type_of% @OMA.S_mo_369698.main := by
  intro k _ g _ _ h
  let lrm : LieRingModule g (Rep h) :=
    { bracket := fun x p => act h x p
      add_lie := fun x y p => by simp only [map_add, LinearMap.add_apply]
      lie_add := fun x p q => map_add (act h x) p q
      leibniz_lie := fun x y p => eq_add_of_sub_eq (act_lie_eq h x y p) }
  let lm : LieModule k g (Rep h) :=
    { smul_lie := fun r x p => by change act h (r • x) p = r • act h x p; simp
      lie_smul := fun r x p => by change act h x (r • p) = r • act h x p; simp }
  let v : Rep h := mon (h := h) 0
  have hker_iff : ∀ x : g, x ∈ h ↔ act h x v = 0 := by
    intro x
    constructor
    · intro hx
      rw [act_mon_h h hx 0, rem, dif_pos rfl]
      rfl
    · intro hzero
      have hrem0 : (rem h (0 : Idx h →₀ ℕ)).1 x = 0 := by
        rw [rem, dif_pos rfl]; rfl
      rw [act_mon, hrem0, add_zero] at hzero
      have hrepr : (qBasis h).repr (pq h x) = 0 := by
        ext j
        have hval := congrArg (fun f : Rep h => f (Finsupp.single j 1)) hzero
        simp only [Finsupp.zero_apply, Finsupp.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
          mon, zero_add, smul_eq_mul] at hval
        rw [Finsupp.sum] at hval
        have hsum : ∑ i ∈ ((qBasis h).repr (pq h x)).support,
            ((qBasis h).repr (pq h x)) i *
              (Finsupp.single (Finsupp.single i (1 : ℕ)) (1 : k)) (Finsupp.single j 1) =
            ((qBasis h).repr (pq h x)) j := by
          by_cases hj : j ∈ ((qBasis h).repr (pq h x)).support
          · rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij
              have hne : Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := by
                intro heq
                have := congrArg (fun f : Idx h →₀ ℕ => f i) heq
                simp [hij] at this
              simp [hne]
            · intro hnot; exact (hnot hj).elim
          · have hj0 : ((qBasis h).repr (pq h x)) j = 0 := Finsupp.notMem_support_iff.mp hj
            rw [hj0]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hij : i ≠ j := fun h => hj (h ▸ hi)
            have hne : Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := by
              intro heq
              have := congrArg (fun f : Idx h →₀ ℕ => f i) heq
              simp [hij] at this
            simp [hne]
        rw [hsum] at hval
        exact hval
      have hpq0 : pq h x = 0 := (qBasis h).repr.injective (by simpa using hrepr)
      have hx : (ph h x : g) = x := by
        have := pq_add_ph h x
        rw [hpq0, ZeroMemClass.coe_zero, zero_add] at this
        exact this
      rw [← hx]
      exact (ph h x).2
  refine ⟨Rep h, inferInstance, inferInstance, lrm, lm, v, hker_iff, ?_⟩
  let φ : g →ₗ[k] Rep h :=
    { toFun := fun x : g => act h x v
      map_add' := fun x y => lrm.add_lie x y v
      map_smul' := fun r x => lm.smul_lie r x v }
  have hker_eq : h.toSubmodule = LinearMap.ker φ := by
    ext x
    exact hker_iff x
  refine ⟨(Submodule.quotEquivOfEq h.toSubmodule (LinearMap.ker φ) hker_eq).trans
    φ.quotKerEquivRange, fun x => ?_⟩
  rfl
