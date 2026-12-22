import OMAStatements.S_mo_278985

open OMA.S_mo_278985

namespace OMA.P_mo_278985

section SymplecticAlgebra

variable {𝕜 U : Type*} [Field 𝕜] [AddCommGroup U] [Module 𝕜 U]

private lemma isAlt_neg {ω : LinearMap.BilinForm 𝕜 U} (hAlt : ω.IsAlt) (x y : U) :
    ω y x = -ω x y := (hAlt.neg_eq x y).symm

private lemma isAlt_isRefl {ω : LinearMap.BilinForm 𝕜 U} (hAlt : ω.IsAlt) :
    ω.IsRefl := fun x y h => by
  rw [isAlt_neg hAlt, h, neg_zero]

private lemma restrict_isAlt {ω : LinearMap.BilinForm 𝕜 U} (hAlt : ω.IsAlt)
    (W : Submodule 𝕜 U) : (ω.restrict W).IsAlt :=
  fun x => hAlt x.val

private lemma nondegenerate_of_separatingLeft {ω : LinearMap.BilinForm 𝕜 U}
    (hAlt : ω.IsAlt) (hL : ω.SeparatingLeft) : ω.Nondegenerate :=
  ⟨hL, fun y hy => hL y (fun x => by rw [← neg_eq_zero, ← isAlt_neg hAlt]; exact hy x)⟩

private lemma exists_pair_of_ne_zero {ω : LinearMap.BilinForm 𝕜 U}
    (hNond : ω.Nondegenerate) {e : U} (he : e ≠ 0) :
    ∃ f : U, ω e f = 1 := by
  by_contra h
  push_neg at h
  apply he
  apply hNond.1 e
  intro y
  by_contra hy
  have := h ((ω e y)⁻¹ • y)
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy] at this
  exact this rfl

private lemma span_pair_nondegenerate {ω : LinearMap.BilinForm 𝕜 U}
    (hAlt : ω.IsAlt) {e f : U} (hef : ω e f = 1) :
    (ω.restrict (Submodule.span 𝕜 ({e, f} : Set U))).Nondegenerate := by
  apply nondegenerate_of_separatingLeft (restrict_isAlt hAlt _)
  intro x hx
  have hx_mem : x.val ∈ Submodule.span 𝕜 ({e, f} : Set U) := x.property
  rw [Submodule.mem_span_pair] at hx_mem
  obtain ⟨a, b, hab⟩ := hx_mem
  have he_mem : e ∈ Submodule.span 𝕜 ({e, f} : Set U) :=
    Submodule.subset_span (by simp)
  have hf_mem : f ∈ Submodule.span 𝕜 ({e, f} : Set U) :=
    Submodule.subset_span (by simp)
  have h1 : ω x.val e = 0 := hx ⟨e, he_mem⟩
  have h2 : ω x.val f = 0 := hx ⟨f, hf_mem⟩
  rw [← hab, map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hAlt.self_eq_zero e,
    isAlt_neg hAlt e f, hef] at h1
  rw [← hab, map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hef, hAlt.self_eq_zero f] at h2
  have hb : b = 0 := by simpa using h1
  have ha : a = 0 := by simpa using h2
  apply Subtype.ext
  rw [← hab, ha, hb, zero_smul, zero_smul, add_zero]
  rfl

private lemma finrank_span_pair {ω : LinearMap.BilinForm 𝕜 U}
    (hAlt : ω.IsAlt) {e f : U} (hef : ω e f = 1) :
    Module.finrank 𝕜 (Submodule.span 𝕜 ({e, f} : Set U)) = 2 := by
  have hli : LinearIndependent 𝕜 ![e, f] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : ω (∑ i : Fin 2, g i • (![e, f] i)) f = 0 := by rw [hg, map_zero, LinearMap.zero_apply]
    have h2 : ω (∑ i : Fin 2, g i • (![e, f] i)) e = 0 := by rw [hg, map_zero, LinearMap.zero_apply]
    simp [Fin.sum_univ_two, hAlt.self_eq_zero, hef, isAlt_neg hAlt e f] at h1 h2
    intro i
    fin_cases i
    · exact h1
    · exact h2
  have hrange : Set.range ![e, f] = ({e, f} : Set U) := by
    ext x
    simp [Fin.exists_fin_two, or_comm]
  rw [← hrange]
  simpa using finrank_span_eq_card hli

private lemma restrict_orthogonal_nondegenerate [FiniteDimensional 𝕜 U]
    {ω : LinearMap.BilinForm 𝕜 U} (hAlt : ω.IsAlt) (hNond : ω.Nondegenerate)
    {W : Submodule 𝕜 U} (hW : (ω.restrict W).Nondegenerate) :
    (ω.restrict (ω.orthogonal W)).Nondegenerate := by
  have hRefl := isAlt_isRefl hAlt
  have hCompl : IsCompl W (ω.orthogonal W) :=
    ω.isCompl_orthogonal_of_restrict_nondegenerate hRefl hW
  apply nondegenerate_of_separatingLeft (restrict_isAlt hAlt _)
  intro x hx
  apply Subtype.ext
  apply hNond.1 x.val
  intro y
  have hy : y ∈ W ⊔ ω.orthogonal W := by rw [hCompl.sup_eq_top]; trivial
  rw [Submodule.mem_sup] at hy
  obtain ⟨w, hw, z, hz, rfl⟩ := hy
  rw [map_add]
  have hxw : ω x.val w = 0 := by
    rw [isAlt_neg hAlt]
    have := x.property w hw
    rw [this, neg_zero]
  have hxz : ω x.val z = 0 := hx ⟨z, hz⟩
  rw [hxw, hxz, add_zero]

private lemma exists_symplectic_basis [FiniteDimensional 𝕜 U]
    (ω : LinearMap.BilinForm 𝕜 U) (hAlt : ω.IsAlt) (hNond : ω.Nondegenerate) :
    ∃ (m : ℕ) (p q : Fin m → U),
      Module.finrank 𝕜 U = 2 * m ∧
      (∀ i j, ω (p i) (q j) = if i = j then 1 else 0) ∧
      (∀ i j, ω (p i) (p j) = 0) ∧
      (∀ i j, ω (q i) (q j) = 0) := by
  classical
  suffices ∀ d : ℕ, ∀ (U' : Type _) [AddCommGroup U'] [Module 𝕜 U'] [FiniteDimensional 𝕜 U']
      (ω' : LinearMap.BilinForm 𝕜 U'),
      Module.finrank 𝕜 U' = d → ω'.IsAlt → ω'.Nondegenerate →
      ∃ (m : ℕ) (p q : Fin m → U'),
        d = 2 * m ∧
        (∀ i j, ω' (p i) (q j) = if i = j then 1 else 0) ∧
        (∀ i j, ω' (p i) (p j) = 0) ∧
        (∀ i j, ω' (q i) (q j) = 0) by
    obtain ⟨m, p, q, hm, h1, h2, h3⟩ := this (Module.finrank 𝕜 U) U ω rfl hAlt hNond
    exact ⟨m, p, q, hm, h1, h2, h3⟩
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro U' _ _ _ ω' hd hAlt' hNond'
    by_cases hd0 : d = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_⟩
      · omega
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
    · have hpos : 0 < Module.finrank 𝕜 U' := by omega
      have hnt : Nontrivial U' := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨e, he⟩ := exists_ne (0 : U')
      obtain ⟨f, hef⟩ := exists_pair_of_ne_zero hNond' he
      let H := Submodule.span 𝕜 ({e, f} : Set U')
      have hH_nond : (ω'.restrict H).Nondegenerate := span_pair_nondegenerate hAlt' hef
      have hH_dim : Module.finrank 𝕜 H = 2 := finrank_span_pair hAlt' hef
      have hRefl' := isAlt_isRefl hAlt'
      have hCompl : IsCompl H (ω'.orthogonal H) :=
        ω'.isCompl_orthogonal_of_restrict_nondegenerate hRefl' hH_nond
      have hdim_sum : Module.finrank 𝕜 H + Module.finrank 𝕜 (ω'.orthogonal H) = Module.finrank 𝕜 U' :=
        Submodule.finrank_add_eq_of_isCompl hCompl
      have hlt : Module.finrank 𝕜 (ω'.orthogonal H) < d := by omega
      have hO_nond : (ω'.restrict (ω'.orthogonal H)).Nondegenerate :=
        restrict_orthogonal_nondegenerate hAlt' hNond' hH_nond
      obtain ⟨m', p', q', hm', h1', h2', h3'⟩ :=
        ih (Module.finrank 𝕜 (ω'.orthogonal H)) hlt (ω'.orthogonal H)
          (ω'.restrict (ω'.orthogonal H)) rfl (restrict_isAlt hAlt' _) hO_nond
      let p : Fin (m' + 1) → U' := Fin.cons e (fun i => (p' i).val)
      let q : Fin (m' + 1) → U' := Fin.cons f (fun i => (q' i).val)
      have he_mem : e ∈ H := Submodule.subset_span (by simp)
      have hf_mem : f ∈ H := Submodule.subset_span (by simp)
      refine ⟨m' + 1, p, q, by omega, ?_, ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp [p, q, hef]
          · simp only [p, q, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
            exact (q' j').property e he_mem
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [p, q, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
            rw [isAlt_neg hAlt', (p' i').property f hf_mem, neg_zero]
          · simp only [p, q, Fin.cons_succ, Fin.succ_inj]
            exact h1' i' j'
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp [p, hAlt'.self_eq_zero]
          · simp only [p, Fin.cons_zero, Fin.cons_succ]
            exact (p' j').property e he_mem
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [p, Fin.cons_zero, Fin.cons_succ]
            rw [isAlt_neg hAlt', (p' i').property e he_mem, neg_zero]
          · exact h2' i' j'
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp [q, hAlt'.self_eq_zero]
          · simp only [q, Fin.cons_zero, Fin.cons_succ]
            exact (q' j').property f hf_mem
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [q, Fin.cons_zero, Fin.cons_succ]
            rw [isAlt_neg hAlt', (q' i').property f hf_mem, neg_zero]
          · exact h3' i' j'

private lemma exists_isotropic_dual_pairs [FiniteDimensional 𝕜 U] :
    ∀ (r : ℕ) (U' : Type _) [AddCommGroup U'] [Module 𝕜 U'] [FiniteDimensional 𝕜 U']
      (ω' : LinearMap.BilinForm 𝕜 U'),
      ω'.IsAlt → ω'.Nondegenerate →
      ∀ (e : Fin r → U'),
      LinearIndependent 𝕜 e →
      (∀ i j, ω' (e i) (e j) = 0) →
      ∃ f : Fin r → U',
        (∀ i j, ω' (e i) (f j) = if i = j then 1 else 0) ∧
        (∀ i j, ω' (f i) (f j) = 0) := by
  intro r
  induction r with
  | zero =>
    intro U' _ _ _ ω' _ _ _ _ _
    refine ⟨Fin.elim0, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ r ih =>
    intro U' _ _ _ ω' hAlt' hNond' e hli hiso
    let e_tail : Fin r → U' := fun i => e i.succ
    let R0 : Submodule 𝕜 U' := Submodule.span 𝕜 (Set.range e)
    let R1 : Submodule 𝕜 U' := Submodule.span 𝕜 (Set.range e_tail)
    have hnotle : ¬ R0 ≤ R1 := by
      intro hle
      have he0 : e 0 ∈ R1 := hle (Submodule.subset_span ⟨0, rfl⟩)
      have hmem : e 0 ∈ Submodule.span 𝕜 (e '' ({0}ᶜ : Set (Fin (r + 1)))) := by
        convert he0 using 2
        ext x
        simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_range, e_tail]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨i.pred hi, by simp⟩
        · rintro ⟨i, rfl⟩
          exact ⟨i.succ, Fin.succ_ne_zero i, rfl⟩
      exact hli.notMem_span_image (by simp) hmem
    have hRefl' := isAlt_isRefl hAlt'
    have hnotle_orth : ¬ ω'.orthogonal R1 ≤ ω'.orthogonal R0 := by
      intro hle
      apply hnotle
      have h1 := ω'.orthogonal_le hle
      rw [ω'.orthogonal_orthogonal hNond' hRefl' R0,
          ω'.orthogonal_orthogonal hNond' hRefl' R1] at h1
      exact h1
    rw [SetLike.not_le_iff_exists] at hnotle_orth
    obtain ⟨y, hy1, hy0⟩ := hnotle_orth
    have hy_tail : ∀ i : Fin r, ω' (e i.succ) y = 0 :=
      fun i => hy1 (e i.succ) (Submodule.subset_span ⟨i, rfl⟩)
    have hy_head : ω' (e 0) y ≠ 0 := by
      intro h0
      apply hy0
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        refine Fin.cases h0 hy_tail i
      · simp
      · intro a b _ _ ha hb; rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      · intro c a _ ha; rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
    let f0 : U' := (ω' (e 0) y)⁻¹ • y
    have hef0 : ω' (e 0) f0 = 1 := by
      simp [f0, map_smul, smul_eq_mul, inv_mul_cancel₀ hy_head]
    have hef_tail : ∀ i : Fin r, ω' (e i.succ) f0 = 0 := by
      intro i
      simp [f0, map_smul, hy_tail i]
    let H := Submodule.span 𝕜 ({e 0, f0} : Set U')
    have hH_nond : (ω'.restrict H).Nondegenerate := span_pair_nondegenerate hAlt' hef0
    let U'' := ω'.orthogonal H
    have hU''_nond : (ω'.restrict U'').Nondegenerate :=
      restrict_orthogonal_nondegenerate hAlt' hNond' hH_nond
    have he_tail_mem : ∀ i : Fin r, e i.succ ∈ U'' := by
      intro i x hx
      rw [Submodule.mem_span_pair] at hx
      obtain ⟨a, b, rfl⟩ := hx
      rw [map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, hiso 0 i.succ, isAlt_neg hAlt' (e i.succ) f0, hef_tail i]
      simp
    let e' : Fin r → U'' := fun i => ⟨e i.succ, he_tail_mem i⟩
    have hli' : LinearIndependent 𝕜 e' := by
      have hcomp : LinearIndependent 𝕜 (U''.subtype ∘ e') :=
        hli.comp Fin.succ (Fin.succ_injective r)
      exact LinearIndependent.of_comp U''.subtype hcomp
    have hiso' : ∀ i j, (ω'.restrict U'') (e' i) (e' j) = 0 :=
      fun i j => hiso i.succ j.succ
    obtain ⟨f', hf1', hf2'⟩ :=
      ih U'' (ω'.restrict U'') (restrict_isAlt hAlt' _) hU''_nond e' hli' hiso'
    let f : Fin (r + 1) → U' := Fin.cons f0 (fun i => (f' i).val)
    have he0_mem : e 0 ∈ H := Submodule.subset_span (by simp)
    have hf0_mem : f0 ∈ H := Submodule.subset_span (by simp)
    refine ⟨f, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [f, hef0]
        · simp only [f, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
          exact (f' j').property (e 0) he0_mem
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [f, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte]
          exact hef_tail i'
        · simp only [f, Fin.cons_succ, Fin.succ_inj]
          exact hf1' i' j'
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [f, hAlt'.self_eq_zero]
        · simp only [f, Fin.cons_zero, Fin.cons_succ]
          exact (f' j').property f0 hf0_mem
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [f, Fin.cons_zero, Fin.cons_succ]
          rw [isAlt_neg hAlt', (f' i').property f0 hf0_mem, neg_zero]
        · exact hf2' i' j'

end SymplecticAlgebra

section Transvections

variable {𝕜 T : Type*} [Field 𝕜] [AddCommGroup T] [Module 𝕜 T]

private def transvection (ω : LinearMap.BilinForm 𝕜 T) (v : T) (c : 𝕜) : T →ₗ[𝕜] T where
  toFun x := x + (c * ω x v) • v
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, mul_add, add_smul]
    abel
  map_smul' a x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    ring_nf

private lemma transvection_apply (ω : LinearMap.BilinForm 𝕜 T) (v : T) (c : 𝕜) (x : T) :
    transvection ω v c x = x + (c * ω x v) • v := rfl

private lemma transvection_zero (ω : LinearMap.BilinForm 𝕜 T) (v : T) :
    transvection ω v 0 = LinearMap.id := by
  ext x
  simp [transvection_apply]

private lemma transvection_preserves {ω : LinearMap.BilinForm 𝕜 T} (hAlt : ω.IsAlt)
    (v : T) (c : 𝕜) (x y : T) :
    ω (transvection ω v c x) (transvection ω v c y) = ω x y := by
  simp only [transvection_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, hAlt.self_eq_zero v, mul_zero, add_zero]
  rw [isAlt_neg hAlt y v]
  ring

private lemma transvection_comp_neg {ω : LinearMap.BilinForm 𝕜 T} (hAlt : ω.IsAlt)
    (v : T) (c : 𝕜) :
    (transvection ω v (-c)).comp (transvection ω v c) = LinearMap.id := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, transvection_apply, map_add,
    LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hAlt.self_eq_zero v,
    mul_zero, add_zero]
  rw [zero_smul, add_zero, add_assoc, ← add_smul]
  have : -c * ω x v + c * ω x v = 0 := by ring
  rw [this, zero_smul, add_zero]

private def transvectionProd (ω : LinearMap.BilinForm 𝕜 T) (L : List (T × 𝕜)) : T →ₗ[𝕜] T :=
  L.foldr (fun p h => (transvection ω p.1 p.2).comp h) LinearMap.id

private lemma transvectionProd_nil (ω : LinearMap.BilinForm 𝕜 T) :
    transvectionProd ω [] = LinearMap.id := rfl

private lemma transvectionProd_cons (ω : LinearMap.BilinForm 𝕜 T) (p : T × 𝕜) (L : List (T × 𝕜)) :
    transvectionProd ω (p :: L) = (transvection ω p.1 p.2).comp (transvectionProd ω L) := rfl

private lemma transvectionProd_append (ω : LinearMap.BilinForm 𝕜 T) (L1 L2 : List (T × 𝕜)) :
    transvectionProd ω (L1 ++ L2) = (transvectionProd ω L1).comp (transvectionProd ω L2) := by
  induction L1 with
  | nil => simp [transvectionProd_nil]
  | cons p L1 ih =>
    simp only [List.cons_append, transvectionProd_cons, ih, LinearMap.comp_assoc]

private lemma transvectionProd_preserves {ω : LinearMap.BilinForm 𝕜 T} (hAlt : ω.IsAlt)
    (L : List (T × 𝕜)) (x y : T) :
    ω (transvectionProd ω L x) (transvectionProd ω L y) = ω x y := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [transvectionProd_cons, LinearMap.comp_apply]
    rw [transvection_preserves hAlt, ih]

private def invList (L : List (T × 𝕜)) : List (T × 𝕜) :=
  (L.map (fun p => (p.1, -p.2))).reverse

private lemma transvectionProd_invList_comp {ω : LinearMap.BilinForm 𝕜 T} (hAlt : ω.IsAlt)
    (L : List (T × 𝕜)) :
    (transvectionProd ω (invList L)).comp (transvectionProd ω L) = LinearMap.id := by
  induction L with
  | nil => simp [invList, transvectionProd_nil]
  | cons p L ih =>
    simp only [invList, List.map_cons, List.reverse_cons, transvectionProd_append,
      transvectionProd_cons, transvectionProd_nil]
    rw [LinearMap.comp_id]
    calc
      (transvectionProd ω (invList L)).comp
          ((transvection ω p.1 (-p.2)).comp ((transvection ω p.1 p.2).comp (transvectionProd ω L)))
        = (transvectionProd ω (invList L)).comp
            (((transvection ω p.1 (-p.2)).comp (transvection ω p.1 p.2)).comp
              (transvectionProd ω L)) := by
          simp only [LinearMap.comp_assoc]
      _ = (transvectionProd ω (invList L)).comp (transvectionProd ω L) := by
          rw [transvection_comp_neg hAlt, LinearMap.id_comp]
      _ = LinearMap.id := ih

private lemma transvection_move_of_ne_zero {ω : LinearMap.BilinForm 𝕜 T} (hAlt : ω.IsAlt)
    {x y : T} (hxy : ω x y ≠ 0) :
    transvection ω (x - y) (ω x y)⁻¹ x = y := by
  rw [transvection_apply]
  have h1 : ω x (x - y) = -ω x y := by
    rw [map_sub, hAlt.self_eq_zero x, zero_sub]
  rw [h1, mul_neg, inv_mul_cancel₀ hxy, neg_smul, one_smul]
  abel

private lemma exists_not_ortho_both {ω : LinearMap.BilinForm 𝕜 T}
    (hAlt : ω.IsAlt) (hNond : ω.Nondegenerate) {x e : T} (hx : x ≠ 0) (he : e ≠ 0) :
    ∃ w : T, ω x w ≠ 0 ∧ ω w e ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_pair_of_ne_zero hNond hx
  obtain ⟨b, hb⟩ := exists_pair_of_ne_zero hNond he
  have hbe : ω b e ≠ 0 := by rw [isAlt_neg hAlt, hb]; exact neg_ne_zero.mpr one_ne_zero
  by_cases hae : ω a e ≠ 0
  · exact ⟨a, by rw [ha]; exact one_ne_zero, hae⟩
  · push_neg at hae
    by_cases hxb : ω x b ≠ 0
    · exact ⟨b, hxb, hbe⟩
    · push_neg at hxb
      refine ⟨a + b, ?_, ?_⟩
      · rw [map_add, ha, hxb, add_zero]; exact one_ne_zero
      · rw [map_add, LinearMap.add_apply, hae, zero_add]; exact hbe

private lemma exists_transvections_move {ω : LinearMap.BilinForm 𝕜 T}
    (hAlt : ω.IsAlt) (hNond : ω.Nondegenerate) {x e : T} (hx : x ≠ 0) (he : e ≠ 0) :
    ∃ L : List (T × 𝕜), transvectionProd ω L x = e := by
  by_cases hxe : ω x e ≠ 0
  · refine ⟨[(x - e, (ω x e)⁻¹)], ?_⟩
    simp [transvectionProd_cons, transvectionProd_nil, transvection_move_of_ne_zero hAlt hxe]
  · obtain ⟨w, hxw, hwe⟩ := exists_not_ortho_both hAlt hNond hx he
    refine ⟨[(w - e, (ω w e)⁻¹), (x - w, (ω x w)⁻¹)], ?_⟩
    simp only [transvectionProd_cons, transvectionProd_nil, LinearMap.comp_apply, LinearMap.id_apply]
    rw [transvection_move_of_ne_zero hAlt hxw, transvection_move_of_ne_zero hAlt hwe]

private lemma exists_transvections_move_fixing {ω : LinearMap.BilinForm 𝕜 T}
    (hAlt : ω.IsAlt) {e f y : T} (hef : ω e f = 1) (hey : ω e y = 1) :
    ∃ L : List (T × 𝕜),
      transvectionProd ω L e = e ∧ transvectionProd ω L y = f := by
  by_cases hyf : ω y f ≠ 0
  · refine ⟨[(y - f, (ω y f)⁻¹)], ?_, ?_⟩
    · simp only [transvectionProd_cons, transvectionProd_nil, LinearMap.comp_apply,
        LinearMap.id_apply, transvection_apply]
      have : ω e (y - f) = 0 := by rw [map_sub, hey, hef, sub_self]
      rw [this, mul_zero, zero_smul, add_zero]
    · simp [transvectionProd_cons, transvectionProd_nil, transvection_move_of_ne_zero hAlt hyf]
  · push_neg at hyf
    let y' := transvection ω e 1 y
    have hy'eq : y' = y - e := by
      simp only [y', transvection_apply, one_mul, isAlt_neg hAlt e y, hey, neg_smul, one_smul]
      abel
    have hy'f : ω y' f = -1 := by
      rw [hy'eq, map_sub, LinearMap.sub_apply, hyf, hef, zero_sub]
    have hy'f_ne : ω y' f ≠ 0 := by rw [hy'f]; exact neg_ne_zero.mpr one_ne_zero
    have hey' : ω e y' = 1 := by
      rw [hy'eq, map_sub, hey, hAlt.self_eq_zero e, sub_zero]
    refine ⟨[(y' - f, (ω y' f)⁻¹), (e, 1)], ?_, ?_⟩
    · simp only [transvectionProd_cons, transvectionProd_nil, LinearMap.comp_apply,
        LinearMap.id_apply, transvection_apply]
      rw [hAlt.self_eq_zero e, mul_zero, zero_smul, add_zero]
      have : ω e (y' - f) = 0 := by rw [map_sub, hey', hef, sub_self]
      rw [this, mul_zero, zero_smul, add_zero]
    · simp only [transvectionProd_cons, transvectionProd_nil, LinearMap.comp_apply,
        LinearMap.id_apply]
      exact transvection_move_of_ne_zero hAlt hy'f_ne

private lemma symplectic_transvection_decomp [FiniteDimensional 𝕜 T]
    (ω : LinearMap.BilinForm 𝕜 T) (hAlt : ω.IsAlt) (hNond : ω.Nondegenerate)
    (g : T →ₗ[𝕜] T) (hg : ∀ x y, ω (g x) (g y) = ω x y) :
    ∃ L : List (T × 𝕜), transvectionProd ω L = g := by
  classical
  suffices ∀ d : ℕ, ∀ (T' : Type _) [AddCommGroup T'] [Module 𝕜 T'] [FiniteDimensional 𝕜 T']
      (ω' : LinearMap.BilinForm 𝕜 T'),
      Module.finrank 𝕜 T' = d → ω'.IsAlt → ω'.Nondegenerate →
      ∀ (g' : T' →ₗ[𝕜] T'), (∀ x y, ω' (g' x) (g' y) = ω' x y) →
      ∃ L : List (T' × 𝕜), transvectionProd ω' L = g' by
    exact this (Module.finrank 𝕜 T) T ω rfl hAlt hNond g hg
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro T' _ _ _ ω' hd hAlt' hNond' g' hg'
    by_cases hd0 : d = 0
    · refine ⟨[], ?_⟩
      haveI : Subsingleton T' := (Module.finrank_zero_iff (R := 𝕜)).mp (by omega)
      ext x
      exact Subsingleton.elim _ _
    · have hpos : 0 < Module.finrank 𝕜 T' := by omega
      have hnt : Nontrivial T' := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨e, he⟩ := exists_ne (0 : T')
      obtain ⟨f, hef⟩ := exists_pair_of_ne_zero hNond' he
      have hge : g' e ≠ 0 := by
        intro h0
        have := hg' e f
        rw [h0, map_zero, LinearMap.zero_apply, hef] at this
        exact zero_ne_one this
      obtain ⟨L1, hL1⟩ := exists_transvections_move hAlt' hNond' hge he
      let g1 : T' →ₗ[𝕜] T' := (transvectionProd ω' L1).comp g'
      have hg1_pres : ∀ x y, ω' (g1 x) (g1 y) = ω' x y := fun x y => by
        simp only [g1, LinearMap.comp_apply]
        rw [transvectionProd_preserves hAlt', hg']
      have hg1_e : g1 e = e := hL1
      have hey : ω' e (g1 f) = 1 := by
        rw [← hg1_e, hg1_pres e f, hef]
      obtain ⟨L2, hL2_e, hL2_f⟩ := exists_transvections_move_fixing hAlt' hef hey
      let g2 : T' →ₗ[𝕜] T' := (transvectionProd ω' L2).comp g1
      have hg2_pres : ∀ x y, ω' (g2 x) (g2 y) = ω' x y := fun x y => by
        simp only [g2, LinearMap.comp_apply]
        rw [transvectionProd_preserves hAlt', hg1_pres]
      have hg2_e : g2 e = e := by simp [g2, hg1_e, hL2_e]
      have hg2_f : g2 f = f := by simp [g2, hL2_f]
      let H := Submodule.span 𝕜 ({e, f} : Set T')
      have hH_nond : (ω'.restrict H).Nondegenerate := span_pair_nondegenerate hAlt' hef
      have hH_dim : Module.finrank 𝕜 H = 2 := finrank_span_pair hAlt' hef
      have hRefl' := isAlt_isRefl hAlt'
      have hCompl : IsCompl H (ω'.orthogonal H) :=
        ω'.isCompl_orthogonal_of_restrict_nondegenerate hRefl' hH_nond
      have hdim_sum : Module.finrank 𝕜 H + Module.finrank 𝕜 (ω'.orthogonal H) = Module.finrank 𝕜 T' :=
        Submodule.finrank_add_eq_of_isCompl hCompl
      have hlt : Module.finrank 𝕜 (ω'.orthogonal H) < d := by omega
      let T'' := ω'.orthogonal H
      have hT''_nond : (ω'.restrict T'').Nondegenerate :=
        restrict_orthogonal_nondegenerate hAlt' hNond' hH_nond
      have hg2_maps : ∀ z : T'', g2 z.val ∈ T'' := by
        intro z x hx
        rw [Submodule.mem_span_pair] at hx
        obtain ⟨a, b, rfl⟩ := hx
        rw [map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
          LinearMap.smul_apply]
        have hez : ω' e (g2 z.val) = 0 := by
          rw [← hg2_e, hg2_pres]
          exact z.property e (Submodule.subset_span (by simp))
        have hfz : ω' f (g2 z.val) = 0 := by
          rw [← hg2_f, hg2_pres]
          exact z.property f (Submodule.subset_span (by simp))
        rw [hez, hfz]; simp
      let g2' : T'' →ₗ[𝕜] T'' :=
        { toFun := fun z => ⟨g2 z.val, hg2_maps z⟩
          map_add' := fun x y => Subtype.ext (map_add g2 x.val y.val)
          map_smul' := fun c x => Subtype.ext (map_smul g2 c x.val) }
      have hg2'_pres : ∀ x y : T'', (ω'.restrict T'') (g2' x) (g2' y) = (ω'.restrict T'') x y :=
        fun x y => hg2_pres x.val y.val
      obtain ⟨L3', hL3'⟩ :=
        ih (Module.finrank 𝕜 T'') hlt T'' (ω'.restrict T'') rfl (restrict_isAlt hAlt' _)
          hT''_nond g2' hg2'_pres
      let L3 : List (T' × 𝕜) := L3'.map (fun p => (p.1.val, p.2))
      have hL3_on_T'' : ∀ (Ls : List (T'' × 𝕜)) (z : T''),
          transvectionProd ω' (Ls.map (fun p => (p.1.val, p.2))) z.val =
            (transvectionProd (ω'.restrict T'') Ls z).val := by
        intro Ls z
        induction Ls with
        | nil => rfl
        | cons p L ihL =>
          simp only [List.map_cons, transvectionProd_cons, LinearMap.comp_apply] at ihL ⊢
          rw [ihL]
          rfl
      have hL3_on_H : ∀ (Ls : List (T'' × 𝕜)) (x : T'), x ∈ H →
          transvectionProd ω' (Ls.map (fun p => (p.1.val, p.2))) x = x := by
        intro Ls x hx
        induction Ls with
        | nil => rfl
        | cons p L ihL =>
          simp only [List.map_cons, transvectionProd_cons, LinearMap.comp_apply] at ihL ⊢
          rw [ihL, transvection_apply]
          have hxp : ω' x p.1.val = 0 := p.1.property x hx
          rw [hxp, mul_zero, zero_smul, add_zero]
      have hL3_eq_g2 : transvectionProd ω' L3 = g2 := by
        ext x
        have hx : x ∈ H ⊔ T'' := by rw [hCompl.sup_eq_top]; trivial
        rw [Submodule.mem_sup] at hx
        obtain ⟨h, hh, z, hz, rfl⟩ := hx
        rw [map_add, map_add, hL3_on_H L3' h hh]
        have hg2_h : g2 h = h := by
          rw [Submodule.mem_span_pair] at hh
          obtain ⟨a, b, rfl⟩ := hh
          simp [hg2_e, hg2_f]
        rw [hg2_h]
        have hzv := hL3_on_T'' L3' ⟨z, hz⟩
        rw [hL3'] at hzv
        rw [hzv]
        rfl
      refine ⟨invList (L2 ++ L1) ++ L3, ?_⟩
      rw [transvectionProd_append, hL3_eq_g2]
      have hg2_eq : g2 = (transvectionProd ω' (L2 ++ L1)).comp g' := by
        rw [transvectionProd_append]
        rfl
      rw [hg2_eq, ← LinearMap.comp_assoc, transvectionProd_invList_comp hAlt', LinearMap.id_comp]

end Transvections

section AdaptedBasis

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

private structure AdaptedData (n : ℕ) (ω : LinearMap.BilinForm 𝕜 V) (K : Submodule 𝕜 V) where
  r : ℕ
  m : ℕ
  hrm : r + 2 * m = n
  e : Fin r → V
  f : Fin r → V
  p : Fin m → V
  q : Fin m → V
  u : Fin m → V
  v : Fin m → V
  he_mem : ∀ a, e a ∈ K
  hp_mem : ∀ i, p i ∈ K
  hq_mem : ∀ i, q i ∈ K
  hω_ef : ∀ a b, ω (e a) (f b) = if a = b then 1 else 0
  hω_pq : ∀ i j, ω (p i) (q j) = if i = j then 1 else 0
  hω_uv : ∀ i j, ω (u i) (v j) = if i = j then 1 else 0
  hω_ee : ∀ a b, ω (e a) (e b) = 0
  hω_ff : ∀ a b, ω (f a) (f b) = 0
  hω_pp : ∀ i j, ω (p i) (p j) = 0
  hω_qq : ∀ i j, ω (q i) (q j) = 0
  hω_uu : ∀ i j, ω (u i) (u j) = 0
  hω_vv : ∀ i j, ω (v i) (v j) = 0
  hω_ep : ∀ a i, ω (e a) (p i) = 0
  hω_eq : ∀ a i, ω (e a) (q i) = 0
  hω_eu : ∀ a i, ω (e a) (u i) = 0
  hω_ev : ∀ a i, ω (e a) (v i) = 0
  hω_fp : ∀ a i, ω (f a) (p i) = 0
  hω_fq : ∀ a i, ω (f a) (q i) = 0
  hω_fu : ∀ a i, ω (f a) (u i) = 0
  hω_fv : ∀ a i, ω (f a) (v i) = 0
  hω_pu : ∀ i j, ω (p i) (u j) = 0
  hω_pv : ∀ i j, ω (p i) (v j) = 0
  hω_qu : ∀ i j, ω (q i) (u j) = 0
  hω_qv : ∀ i j, ω (q i) (v j) = 0

private lemma exists_adapted_data [FiniteDimensional 𝕜 V]
    (n : ℕ) (ω : LinearMap.BilinForm 𝕜 V) (hdim : Module.finrank 𝕜 V = 2 * n)
    (hAlt : ω.IsAlt) (hNond : ω.Nondegenerate)
    (K : Submodule 𝕜 V) (hK : Module.finrank 𝕜 K = n) :
    Nonempty (AdaptedData n ω K) := by
  classical
  have hRefl := isAlt_isRefl hAlt
  let R : Submodule 𝕜 V := K ⊓ ω.orthogonal K
  let R_in_K : Submodule 𝕜 K := R.comap K.subtype
  obtain ⟨S_in_K, hRS_K⟩ := Submodule.exists_isCompl R_in_K
  let S : Submodule 𝕜 V := S_in_K.map K.subtype
  have hS_le_K : S ≤ K := by
    rintro x ⟨y, _, rfl⟩; exact y.property
  have hR_le_K : R ≤ K := inf_le_left
  have hRS_disj : R ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxR, ⟨y, hyS, rfl⟩⟩
    have hyR : y ∈ R_in_K := hxR
    have : y ∈ R_in_K ⊓ S_in_K := ⟨hyR, hyS⟩
    rw [hRS_K.inf_eq_bot, Submodule.mem_bot] at this
    simp [this]
  have hRS_sup : R ⊔ S = K := by
    apply le_antisymm (sup_le hR_le_K hS_le_K)
    intro x hxK
    have hx' : (⟨x, hxK⟩ : K) ∈ R_in_K ⊔ S_in_K := by rw [hRS_K.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hx'
    obtain ⟨a, ha, b, hb, hab⟩ := hx'
    rw [Submodule.mem_sup]
    exact ⟨a.val, ha, b.val, ⟨b, hb, rfl⟩, congrArg Subtype.val hab⟩
  have hS_nond : (ω.restrict S).Nondegenerate := by
    apply nondegenerate_of_separatingLeft (restrict_isAlt hAlt _)
    intro x hx
    have hx_orthK : x.val ∈ ω.orthogonal K := by
      intro y hyK
      rw [← hRS_sup, Submodule.mem_sup] at hyK
      obtain ⟨a, haR, b, hbS, rfl⟩ := hyK
      rw [map_add, LinearMap.add_apply]
      have h1 : ω a x.val = 0 := by
        rw [isAlt_neg hAlt]
        have := haR.2 x.val (hS_le_K x.property)
        rw [this, neg_zero]
      have h2 : ω b x.val = 0 := by
        rw [isAlt_neg hAlt]
        have : ω x.val b = 0 := hx ⟨b, hbS⟩
        rw [this, neg_zero]
      rw [h1, h2, add_zero]
    have hx_in_R : x.val ∈ R := ⟨hS_le_K x.property, hx_orthK⟩
    have hx_bot : x.val ∈ R ⊓ S := ⟨hx_in_R, x.property⟩
    rw [hRS_disj, Submodule.mem_bot] at hx_bot
    exact Subtype.ext hx_bot
  obtain ⟨m, pS, qS, hmS, hω_pqS, hω_ppS, hω_qqS⟩ :=
    exists_symplectic_basis (ω.restrict S) (restrict_isAlt hAlt _) hS_nond
  let r := Module.finrank 𝕜 R
  have hrm : r + 2 * m = n := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq R S
    rw [hRS_sup, hRS_disj, finrank_bot, add_zero, hK, hmS] at h1
    exact h1.symm
  let bR := Module.finBasis 𝕜 R
  let eR : Fin r → R := fun a => bR a
  let S_orth := ω.orthogonal S
  have hS_compl : IsCompl S S_orth :=
    ω.isCompl_orthogonal_of_restrict_nondegenerate hRefl hS_nond
  have hS_orth_nond : (ω.restrict S_orth).Nondegenerate :=
    restrict_orthogonal_nondegenerate hAlt hNond hS_nond
  have hR_le_S_orth : R ≤ S_orth := fun x hxR s hsS =>
    hxR.2 s (hS_le_K hsS)
  let e_in_S_orth : Fin r → S_orth := fun a => ⟨(eR a).val, hR_le_S_orth (eR a).property⟩
  have he_li : LinearIndependent 𝕜 e_in_S_orth := by
    have h1 : LinearIndependent 𝕜 (R.subtype ∘ eR) :=
      LinearIndependent.map' bR.linearIndependent R.subtype (Submodule.ker_subtype R)
    exact LinearIndependent.of_comp S_orth.subtype h1
  have he_iso : ∀ a b, (ω.restrict S_orth) (e_in_S_orth a) (e_in_S_orth b) = 0 := by
    intro a b
    exact (eR b).property.2 (eR a).val (hR_le_K (eR a).property)
  obtain ⟨f_in_S_orth, hω_efS, hω_ffS⟩ :=
    exists_isotropic_dual_pairs (U := V) r S_orth (ω.restrict S_orth) (restrict_isAlt hAlt _)
      hS_orth_nond e_in_S_orth he_li he_iso
  let H_R : Submodule 𝕜 S_orth :=
    Submodule.span 𝕜 (Set.range e_in_S_orth ∪ Set.range f_in_S_orth)
  have hH_R_nond : ((ω.restrict S_orth).restrict H_R).Nondegenerate := by
    apply nondegenerate_of_separatingLeft (restrict_isAlt (restrict_isAlt hAlt _) _)
    intro x hx
    have hxe : ∀ a, (ω.restrict S_orth) x.val (e_in_S_orth a) = 0 :=
      fun a => hx ⟨e_in_S_orth a, Submodule.subset_span (Or.inl ⟨a, rfl⟩)⟩
    have hxf : ∀ a, (ω.restrict S_orth) x.val (f_in_S_orth a) = 0 :=
      fun a => hx ⟨f_in_S_orth a, Submodule.subset_span (Or.inr ⟨a, rfl⟩)⟩
    have hx_mem : x.val ∈ Submodule.span 𝕜 (Set.range e_in_S_orth) ⊔
        Submodule.span 𝕜 (Set.range f_in_S_orth) := by
      rw [← Submodule.span_union]; exact x.property
    rw [Submodule.mem_sup] at hx_mem
    obtain ⟨x1, hx1, x2, hx2, hx12⟩ := hx_mem
    rw [Submodule.mem_span_range_iff_exists_fun] at hx1 hx2
    obtain ⟨c1, rfl⟩ := hx1
    obtain ⟨c2, rfl⟩ := hx2
    have hc1 : ∀ b, c1 b = 0 := by
      intro b
      have := hxf b
      rw [← hx12, map_add, LinearMap.add_apply, map_sum, map_sum,
        LinearMap.sum_apply, LinearMap.sum_apply] at this
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hω_efS, hω_ffS, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero,
        add_zero] at this
      exact this
    have hc2 : ∀ b, c2 b = 0 := by
      intro b
      have := hxe b
      rw [← hx12, map_add, LinearMap.add_apply, map_sum, map_sum,
        LinearMap.sum_apply, LinearMap.sum_apply] at this
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, he_iso,
        isAlt_neg (restrict_isAlt hAlt _) (e_in_S_orth b), hω_efS, mul_zero, Finset.sum_const_zero,
        zero_add, mul_neg, mul_ite, mul_one, Finset.sum_neg_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, neg_eq_zero] at this
      exact this
    apply Subtype.ext
    rw [← hx12]
    simp [hc1, hc2]
  have hH_R_dim : Module.finrank 𝕜 H_R = 2 * r := by
    let ef_fam : Fin r ⊕ Fin r → S_orth := Sum.elim e_in_S_orth f_in_S_orth
    have hli_ef : LinearIndependent 𝕜 ef_fam := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      intro idx
      cases idx with
      | inl b =>
        have h1 : (ω.restrict S_orth) (∑ x, c x • ef_fam x) (f_in_S_orth b) = 0 := by
          rw [hc, map_zero, LinearMap.zero_apply]
        rw [Fintype.sum_sum_type, map_add, LinearMap.add_apply, map_sum, map_sum,
          LinearMap.sum_apply, LinearMap.sum_apply] at h1
        simp only [ef_fam, Sum.elim_inl, Sum.elim_inr, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hω_efS, hω_ffS, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Finset.sum_const_zero, add_zero] at h1
        exact h1
      | inr b =>
        have h1 : (ω.restrict S_orth) (e_in_S_orth b) (∑ x, c x • ef_fam x) = 0 := by
          rw [hc, map_zero]
        rw [Fintype.sum_sum_type, map_add, map_sum, map_sum] at h1
        simp only [ef_fam, Sum.elim_inl, Sum.elim_inr, map_smul, smul_eq_mul, he_iso, hω_efS,
          mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte] at h1
        exact h1
    have hrange : Set.range ef_fam = Set.range e_in_S_orth ∪ Set.range f_in_S_orth := by
      ext x
      simp [ef_fam, Sum.exists]
    change Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range e_in_S_orth ∪ Set.range f_in_S_orth)) = 2 * r
    rw [← hrange]
    have := finrank_span_eq_card hli_ef
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  let T_in_S_orth : Submodule 𝕜 S_orth := (ω.restrict S_orth).orthogonal H_R
  have hH_R_compl : IsCompl H_R T_in_S_orth :=
    (ω.restrict S_orth).isCompl_orthogonal_of_restrict_nondegenerate
      (isAlt_isRefl (restrict_isAlt hAlt _)) hH_R_nond
  have hT_nond : ((ω.restrict S_orth).restrict T_in_S_orth).Nondegenerate :=
    restrict_orthogonal_nondegenerate (restrict_isAlt hAlt _) hS_orth_nond hH_R_nond
  have hT_dim : Module.finrank 𝕜 T_in_S_orth = 2 * m := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hS_compl
    have h2 := Submodule.finrank_add_eq_of_isCompl hH_R_compl
    omega
  obtain ⟨m', uT, vT, hmT, hω_uvT, hω_uuT, hω_vvT⟩ :=
    exists_symplectic_basis ((ω.restrict S_orth).restrict T_in_S_orth)
      (restrict_isAlt (restrict_isAlt hAlt _) _) hT_nond
  have hmm' : m' = m := by omega
  subst m'
  refine ⟨⟨r, m, hrm,
    (fun a => (e_in_S_orth a).val),
    (fun a => (f_in_S_orth a).val),
    (fun i => (pS i).val),
    (fun i => (qS i).val),
    (fun i => (uT i).val.val),
    (fun i => (vT i).val.val),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a; exact hR_le_K (eR a).property
  · intro i; exact hS_le_K (pS i).property
  · intro i; exact hS_le_K (qS i).property
  · exact hω_efS
  · exact hω_pqS
  · exact hω_uvT
  · exact he_iso
  · exact hω_ffS
  · exact hω_ppS
  · exact hω_qqS
  · exact hω_uuT
  · exact hω_vvT
  · intro a i; rw [isAlt_neg hAlt, (e_in_S_orth a).property (pS i).val (pS i).property, neg_zero]
  · intro a i; rw [isAlt_neg hAlt, (e_in_S_orth a).property (qS i).val (qS i).property, neg_zero]
  · intro a i; exact (uT i).property (e_in_S_orth a) (Submodule.subset_span (Or.inl ⟨a, rfl⟩))
  · intro a i; exact (vT i).property (e_in_S_orth a) (Submodule.subset_span (Or.inl ⟨a, rfl⟩))
  · intro a i; rw [isAlt_neg hAlt, (f_in_S_orth a).property (pS i).val (pS i).property, neg_zero]
  · intro a i; rw [isAlt_neg hAlt, (f_in_S_orth a).property (qS i).val (qS i).property, neg_zero]
  · intro a i; exact (uT i).property (f_in_S_orth a) (Submodule.subset_span (Or.inr ⟨a, rfl⟩))
  · intro a i; exact (vT i).property (f_in_S_orth a) (Submodule.subset_span (Or.inr ⟨a, rfl⟩))
  · intro i j; exact (uT j).val.property (pS i).val (pS i).property
  · intro i j; exact (vT j).val.property (pS i).val (pS i).property
  · intro i j; exact (uT j).val.property (qS i).val (qS i).property
  · intro i j; exact (vT j).val.property (qS i).val (qS i).property

end AdaptedBasis

section ProjectionsAndPaths

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]

private lemma adapted_proj_decomp [FiniteDimensional 𝕜 V]
    {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hdim : Module.finrank 𝕜 V = 2 * n)
    (hAlt : ω.IsAlt) {K : Submodule 𝕜 V} (d : AdaptedData n ω K) :
    ∀ x : V,
      x = (∑ a, ω x (d.f a) • d.e a) +
          (∑ a, ω (d.e a) x • d.f a) +
          (∑ i, ω x (d.q i) • d.p i) +
          (∑ i, ω (d.p i) x • d.q i) +
          (∑ i, ω x (d.v i) • d.u i) +
          (∑ i, ω (d.u i) x • d.v i) := by
  let ι := (Fin d.r ⊕ Fin d.r) ⊕ ((Fin d.m ⊕ Fin d.m) ⊕ (Fin d.m ⊕ Fin d.m))
  let fam : ι → V :=
    Sum.elim (Sum.elim d.e d.f) (Sum.elim (Sum.elim d.p d.q) (Sum.elim d.u d.v))
  have hli : LinearIndependent 𝕜 fam := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx
    have eval_r : ∀ y : V, ω (∑ j, c j • fam j) y = 0 := by
      intro y; rw [hc, map_zero, LinearMap.zero_apply]
    have eval_l : ∀ y : V, ω y (∑ j, c j • fam j) = 0 := by
      intro y; rw [hc, map_zero]
    rcases idx with (a | a) | ((i | i) | (i | i))
    · have h := eval_r (d.f a)
      simp only [ι, fam, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add,
        LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, d.hω_ef, d.hω_ff,
        isAlt_neg hAlt (d.f a) (d.p _), d.hω_fp,
        isAlt_neg hAlt (d.f a) (d.q _), d.hω_fq,
        isAlt_neg hAlt (d.f a) (d.u _), d.hω_fu,
        isAlt_neg hAlt (d.f a) (d.v _), d.hω_fv] at h
      simpa using h
    · have h := eval_l (d.e a)
      simp only [ι, fam, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sum,
        map_smul, smul_eq_mul, d.hω_ee, d.hω_ef, d.hω_ep, d.hω_eq, d.hω_eu, d.hω_ev] at h
      simpa using h
    · have h := eval_r (d.q i)
      simp only [ι, fam, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add,
        LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, d.hω_eq, d.hω_fq, d.hω_pq, d.hω_qq,
        isAlt_neg hAlt (d.q i) (d.u _), d.hω_qu,
        isAlt_neg hAlt (d.q i) (d.v _), d.hω_qv] at h
      simpa using h
    · have h := eval_l (d.p i)
      simp only [ι, fam, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sum,
        map_smul, smul_eq_mul,
        isAlt_neg hAlt (d.e _) (d.p i), d.hω_ep,
        isAlt_neg hAlt (d.f _) (d.p i), d.hω_fp,
        d.hω_pp, d.hω_pq, d.hω_pu, d.hω_pv] at h
      simpa using h
    · have h := eval_r (d.v i)
      simp only [ι, fam, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add,
        LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, d.hω_ev, d.hω_fv, d.hω_pv, d.hω_qv, d.hω_uv, d.hω_vv] at h
      simpa using h
    · have h := eval_l (d.u i)
      simp only [ι, fam, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sum,
        map_smul, smul_eq_mul,
        isAlt_neg hAlt (d.e _) (d.u i), d.hω_eu,
        isAlt_neg hAlt (d.f _) (d.u i), d.hω_fu,
        isAlt_neg hAlt (d.p _) (d.u i), d.hω_pu,
        isAlt_neg hAlt (d.q _) (d.u i), d.hω_qu,
        d.hω_uu, d.hω_uv] at h
      simpa using h
  have hcard : Fintype.card ι = Module.finrank 𝕜 V := by
    simp only [ι, Fintype.card_sum, Fintype.card_fin]
    have := d.hrm
    omega
  have hspan : Submodule.span 𝕜 (Set.range fam) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, hcard]
  let P : V →ₗ[𝕜] V :=
    { toFun := fun x =>
        (∑ a, ω x (d.f a) • d.e a) +
        (∑ a, ω (d.e a) x • d.f a) +
        (∑ i, ω x (d.q i) • d.p i) +
        (∑ i, ω (d.p i) x • d.q i) +
        (∑ i, ω x (d.v i) • d.u i) +
        (∑ i, ω (d.u i) x • d.v i)
      map_add' := fun x y => by
        simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c x => by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
          Finset.smul_sum, smul_smul] }
  have hP_eq : P = LinearMap.id := by
    ext x
    have hx : x ∈ Submodule.span 𝕜 (Set.range fam) := by rw [hspan]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨idx, rfl⟩
      rcases idx with (a | a) | ((i | i) | (i | i))
      · simp only [P, fam, Sum.elim_inl, Sum.elim_inr, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.id_apply, d.hω_ef, d.hω_ee, d.hω_eq, d.hω_ev,
          isAlt_neg hAlt (d.e a) (d.p _), d.hω_ep,
          isAlt_neg hAlt (d.e a) (d.u _), d.hω_eu]
        simp
      · simp only [P, fam, Sum.elim_inl, Sum.elim_inr, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.id_apply, d.hω_ff, d.hω_ef, d.hω_fq, d.hω_fv,
          isAlt_neg hAlt (d.f a) (d.p _), d.hω_fp,
          isAlt_neg hAlt (d.f a) (d.u _), d.hω_fu]
        simp
      · simp only [P, fam, Sum.elim_inl, Sum.elim_inr, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.id_apply, d.hω_pq, d.hω_pp, d.hω_pv,
          isAlt_neg hAlt (d.f _) (d.p i), d.hω_fp, d.hω_ep,
          isAlt_neg hAlt (d.p i) (d.u _), d.hω_pu]
        simp
      · simp only [P, fam, Sum.elim_inl, Sum.elim_inr, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.id_apply, d.hω_qq, d.hω_pq, d.hω_qv,
          isAlt_neg hAlt (d.f _) (d.q i), d.hω_fq, d.hω_eq,
          isAlt_neg hAlt (d.q i) (d.u _), d.hω_qu]
        simp
      · simp only [P, fam, Sum.elim_inl, Sum.elim_inr, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.id_apply, d.hω_uv, d.hω_uu,
          isAlt_neg hAlt (d.f _) (d.u i), d.hω_fv, d.hω_fu, d.hω_eu,
          isAlt_neg hAlt (d.q _) (d.u i), d.hω_qu, d.hω_pu]
        simp
      · simp only [P, fam, Sum.elim_inl, Sum.elim_inr, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.id_apply, d.hω_vv, d.hω_uv,
          isAlt_neg hAlt (d.f _) (d.v i), d.hω_fv, d.hω_ev,
          isAlt_neg hAlt (d.q _) (d.v i), d.hω_qv, d.hω_pv]
        simp
    · simp
    · intro a b _ _ ha hb; simp only [map_add, LinearMap.id_apply] at ha hb ⊢; rw [ha, hb]
    · intro c a _ ha; simp only [map_smul, LinearMap.id_apply] at ha ⊢; rw [ha]
  intro x
  exact (LinearMap.congr_fun hP_eq x).symm

private lemma joinedIn_of_continuous_frame
    [TopologicalSpace V] {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V}
    {s : Set (LagrangianGrassmannian n ω)}
    (γ : ℝ → Fin n → V)
    (hcont : Continuous γ)
    (hli : ∀ t, LinearIndependent 𝕜 (γ t))
    (hiso : ∀ t, ∀ x ∈ (spanOfFrame (𝕜 := 𝕜) n ⟨γ t, hli t⟩).val,
      ∀ y ∈ (spanOfFrame (𝕜 := 𝕜) n ⟨γ t, hli t⟩).val, ω x y = 0)
    (hmem : ∀ t, (⟨spanOfFrame (𝕜 := 𝕜) n ⟨γ t, hli t⟩, hiso t⟩ : LagrangianGrassmannian n ω) ∈ s) :
    JoinedIn s
      ⟨spanOfFrame (𝕜 := 𝕜) n ⟨γ 0, hli 0⟩, hiso 0⟩
      ⟨spanOfFrame (𝕜 := 𝕜) n ⟨γ 1, hli 1⟩, hiso 1⟩ := by
  let F : ℝ → LagrangianGrassmannian n ω :=
    fun t => ⟨spanOfFrame (𝕜 := 𝕜) n ⟨γ t, hli t⟩, hiso t⟩
  have hF_cont : Continuous F := by
    rw [continuous_induced_rng]
    have h1 : Continuous (fun t => (⟨γ t, hli t⟩ : {v : Fin n → V // LinearIndependent 𝕜 v})) :=
      hcont.subtype_mk hli
    exact (continuous_coinduced_rng (f := spanOfFrame (𝕜 := 𝕜) (V := V) n)).comp h1
  refine ⟨⟨⟨F ∘ Subtype.val, hF_cont.comp continuous_subtype_val⟩, rfl, rfl⟩, fun t => hmem t.val⟩

private lemma iso_span_of_frame {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V}
    {v : Fin n → V} (hli : LinearIndependent 𝕜 v)
    (hpair : ∀ i j, ω (v i) (v j) = 0) :
    ∀ x ∈ (spanOfFrame (𝕜 := 𝕜) n ⟨v, hli⟩).val,
      ∀ y ∈ (spanOfFrame (𝕜 := 𝕜) n ⟨v, hli⟩).val, ω x y = 0 := by
  intro x hx y hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, rfl⟩; exact hpair i j
    · simp
    · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro c a _ ha; rw [map_smul, ha, smul_zero]
  · simp
  · intro a b _ _ ha hb; rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  · intro c a _ ha; rw [map_smul, LinearMap.smul_apply, ha, smul_zero]

end ProjectionsAndPaths

section MainProof

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]

private def projR {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) : V →ₗ[𝕜] V where
  toFun x := ∑ a, ω x (d.f a) • d.e a
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

private def projR' {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) : V →ₗ[𝕜] V where
  toFun x := ∑ a, ω (d.e a) x • d.f a
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

private def projS {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) : V →ₗ[𝕜] V where
  toFun x := (∑ i, ω x (d.q i) • d.p i) + (∑ i, ω (d.p i) x • d.q i)
  map_add' x y := by simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]; abel
  map_smul' c x := by simp [smul_add, Finset.smul_sum, smul_smul]

private def projT {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) : V →ₗ[𝕜] V where
  toFun x := (∑ i, ω x (d.v i) • d.u i) + (∑ i, ω (d.u i) x • d.v i)
  map_add' x y := by simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]; abel
  map_smul' c x := by simp [smul_add, Finset.smul_sum, smul_smul]

private def projK {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) : V →ₗ[𝕜] V := projR d + projS d

private def projW {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) : V →ₗ[𝕜] V := projR' d + projT d

private def subR {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) : Submodule 𝕜 V := Submodule.span 𝕜 (Set.range d.e)

private def subR' {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) : Submodule 𝕜 V := Submodule.span 𝕜 (Set.range d.f)

private def subS {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) : Submodule 𝕜 V := Submodule.span 𝕜 (Set.range d.p ∪ Set.range d.q)

private def subT {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) : Submodule 𝕜 V := Submodule.span 𝕜 (Set.range d.u ∪ Set.range d.v)

private def subW {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) : Submodule 𝕜 V := subR' d ⊔ subT d

private def baseE0 {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) : V →ₗ[𝕜] V where
  toFun x := (∑ i, ω x (d.v i) • d.p i) - (∑ i, ω (d.u i) x • d.q i)
  map_add' x y := by simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]; abel
  map_smul' c x := by simp [smul_sub, Finset.smul_sum, smul_smul]

private def baseE0Inv {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) : V →ₗ[𝕜] V where
  toFun x := (∑ i, ω x (d.q i) • d.u i) - (∑ i, ω (d.p i) x • d.v i)
  map_add' x y := by simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]; abel
  map_smul' c x := by simp [smul_sub, Finset.smul_sum, smul_smul]

private def wIdx {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) : Fin n ≃ Fin d.r ⊕ (Fin d.m ⊕ Fin d.m) :=
  (finCongr d.hrm.symm).trans
    ((finSumFinEquiv.symm).trans
      (Equiv.sumCongr (Equiv.refl (Fin d.r))
        ((finCongr (two_mul d.m)).trans finSumFinEquiv.symm)))

private def wFam {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) : Fin n → V :=
  (Sum.elim d.f (Sum.elim d.u d.v)) ∘ wIdx d

private def mkFrame {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) (A : V →ₗ[𝕜] V) : Fin n → V :=
  fun k => wFam d k + A (wFam d k)

private lemma proj_decomp [FiniteDimensional 𝕜 V]
    {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hdim : Module.finrank 𝕜 V = 2 * n)
    (hAlt : ω.IsAlt) {K : Submodule 𝕜 V} (d : AdaptedData n ω K) (x : V) :
    x = projR d x + projR' d x + projS d x + projT d x := by
  have h := adapted_proj_decomp hdim hAlt d x
  simp only [projR, projR', projS, projT, LinearMap.coe_mk, AddHom.coe_mk]
  conv_lhs => rw [h]
  abel

private lemma proj_decompKW [FiniteDimensional 𝕜 V]
    {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hdim : Module.finrank 𝕜 V = 2 * n)
    (hAlt : ω.IsAlt) {K : Submodule 𝕜 V} (d : AdaptedData n ω K) (x : V) :
    x = projK d x + projW d x := by
  have h := proj_decomp hdim hAlt d x
  simp only [projK, projW, LinearMap.add_apply]
  conv_lhs => rw [h]
  abel

private lemma projR_mem {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) (x : V) : projR d x ∈ subR d := by
  dsimp [projR]
  exact Submodule.sum_mem (subR d) fun a _ => Submodule.smul_mem (subR d) _ (Submodule.subset_span ⟨a, rfl⟩)

private lemma projR'_mem {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) (x : V) : projR' d x ∈ subR' d := by
  dsimp [projR']
  exact Submodule.sum_mem (subR' d) fun a _ => Submodule.smul_mem (subR' d) _ (Submodule.subset_span ⟨a, rfl⟩)

private lemma projS_mem {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) (x : V) : projS d x ∈ subS d := by
  dsimp [projS]
  exact Submodule.add_mem (subS d)
    (Submodule.sum_mem (subS d) fun i _ => Submodule.smul_mem (subS d) _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩)))
    (Submodule.sum_mem (subS d) fun i _ => Submodule.smul_mem (subS d) _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩)))

private lemma projT_mem {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) (x : V) : projT d x ∈ subT d := by
  dsimp [projT]
  exact Submodule.add_mem (subT d)
    (Submodule.sum_mem (subT d) fun i _ => Submodule.smul_mem (subT d) _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩)))
    (Submodule.sum_mem (subT d) fun i _ => Submodule.smul_mem (subT d) _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩)))

private lemma subR_le_K {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) : subR d ≤ K :=
  Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact d.he_mem a)

private lemma subS_le_K {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) : subS d ≤ K :=
  Submodule.span_le.mpr (by rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩); exacts [d.hp_mem i, d.hq_mem i])

private lemma projK_mem {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) (x : V) : projK d x ∈ K :=
  Submodule.add_mem K (subR_le_K d (projR_mem d x)) (subS_le_K d (projS_mem d x))

private lemma projW_mem {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) (x : V) : projW d x ∈ subW d :=
  Submodule.add_mem (subW d) (Submodule.mem_sup_left (projR'_mem d x))
    (Submodule.mem_sup_right (projT_mem d x))

private lemma baseE0_mem_S {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) (x : V) : baseE0 d x ∈ subS d := by
  dsimp [baseE0]
  exact Submodule.sub_mem (subS d)
    (Submodule.sum_mem (subS d) fun i _ => Submodule.smul_mem (subS d) _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩)))
    (Submodule.sum_mem (subS d) fun i _ => Submodule.smul_mem (subS d) _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩)))

private lemma baseE0_mem_K {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) (x : V) : baseE0 d x ∈ K :=
  subS_le_K d (baseE0_mem_S d x)

private lemma baseE0Inv_mem_T {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) (x : V) : baseE0Inv d x ∈ subT d := by
  dsimp [baseE0Inv]
  exact Submodule.sub_mem (subT d)
    (Submodule.sum_mem (subT d) fun i _ => Submodule.smul_mem (subT d) _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩)))
    (Submodule.sum_mem (subT d) fun i _ => Submodule.smul_mem (subT d) _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩)))

private lemma projR_idem {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) (x : V) : projR d (projR d x) = projR d x := by
  simp [projR, d.hω_ef]

private lemma projR'_idem {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) (x : V) : projR' d (projR' d x) = projR' d x := by
  simp [projR', d.hω_ef]

private lemma projS_idem {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) (x : V) : projS d (projS d x) = projS d x := by
  simp [projS, d.hω_pq, d.hω_pp, d.hω_qq]

private lemma projT_idem {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) (x : V) : projT d (projT d x) = projT d x := by
  simp [projT, d.hω_uv, d.hω_uu, d.hω_vv]

private lemma projR_projS {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) (x : V) : projR d (projS d x) = 0 := by
  simp [projR, projS, isAlt_neg hAlt (d.f _) (d.p _), d.hω_fp,
    isAlt_neg hAlt (d.f _) (d.q _), d.hω_fq]

private lemma projS_projR {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) (x : V) : projS d (projR d x) = 0 := by
  simp [projR, projS, d.hω_eq, isAlt_neg hAlt (d.e _) (d.p _), d.hω_ep]

private lemma projR'_projK {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V}
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) (x : V) : projR' d (projK d x) = 0 := by
  simp [projR', projK, projR, projS, d.hω_ee, d.hω_ep, d.hω_eq]

private lemma projT_projK {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) (x : V) : projT d (projK d x) = 0 := by
  simp [projT, projK, projR, projS, d.hω_ev, d.hω_pv, d.hω_qv,
    isAlt_neg hAlt (d.e _) (d.u _), d.hω_eu,
    isAlt_neg hAlt (d.p _) (d.u _), d.hω_pu,
    isAlt_neg hAlt (d.q _) (d.u _), d.hω_qu]

private lemma projR_projW {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) (x : V) : projR d (projW d x) = 0 := by
  simp [projR, projW, projR', projT, d.hω_ff,
    isAlt_neg hAlt (d.f _) (d.u _), d.hω_fu,
    isAlt_neg hAlt (d.f _) (d.v _), d.hω_fv]

private lemma projS_projW {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) (x : V) : projS d (projW d x) = 0 := by
  simp [projS, projW, projR', projT, d.hω_fq,
    isAlt_neg hAlt (d.f _) (d.p _), d.hω_fp,
    isAlt_neg hAlt (d.q _) (d.u _), d.hω_qu, d.hω_pu,
    isAlt_neg hAlt (d.q _) (d.v _), d.hω_qv, d.hω_pv]

private lemma projR'_projT {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V}
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) (x : V) : projR' d (projT d x) = 0 := by
  simp [projR', projT, d.hω_eu, d.hω_ev]

private lemma projT_projR' {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) (x : V) : projT d (projR' d x) = 0 := by
  simp [projT, projR', d.hω_fv, isAlt_neg hAlt (d.f _) (d.u _), d.hω_fu]

private lemma projR_projR' {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) (x : V) : projR d (projR' d x) = 0 := by
  have := projR_projW hAlt d (projR' d x)
  have h1 : projW d (projR' d x) = projR' d x := by simp [projW, projR'_idem, projT_projR' hAlt]
  rwa [h1] at this

private lemma projS_projR' {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) (x : V) : projS d (projR' d x) = 0 := by
  have := projS_projW hAlt d (projR' d x)
  have h1 : projW d (projR' d x) = projR' d x := by simp [projW, projR'_idem, projT_projR' hAlt]
  rwa [h1] at this

private lemma projR_projT {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) (x : V) : projR d (projT d x) = 0 := by
  have := projR_projW hAlt d (projT d x)
  have h1 : projW d (projT d x) = projT d x := by simp [projW, projR'_projT, projT_idem]
  rwa [h1] at this

private lemma projS_projT {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) (x : V) : projS d (projT d x) = 0 := by
  have := projS_projW hAlt d (projT d x)
  have h1 : projW d (projT d x) = projT d x := by simp [projW, projR'_projT, projT_idem]
  rwa [h1] at this

private lemma omega_decomp [FiniteDimensional 𝕜 V]
    {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hdim : Module.finrank 𝕜 V = 2 * n)
    (hAlt : ω.IsAlt) {K : Submodule 𝕜 V} (d : AdaptedData n ω K) (x y : V) :
    ω x y = ω (projR d x) (projR' d y) + ω (projR' d x) (projR d y) +
            ω (projS d x) (projS d y) + ω (projT d x) (projT d y) := by
  have hRR : ∀ a b, ω (projR d a) (projR d b) = 0 := fun a b => by
    simp [projR, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, d.hω_ee]
  have hR'R' : ∀ a b, ω (projR' d a) (projR' d b) = 0 := fun a b => by
    simp [projR', map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, d.hω_ff]
  have hRS : ∀ a b, ω (projR d a) (projS d b) = 0 := fun a b => by
    simp [projR, projS, map_add, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      d.hω_ep, d.hω_eq]
  have hRT : ∀ a b, ω (projR d a) (projT d b) = 0 := fun a b => by
    simp [projR, projT, map_add, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      d.hω_eu, d.hω_ev]
  have hR'S : ∀ a b, ω (projR' d a) (projS d b) = 0 := fun a b => by
    simp [projR', projS, map_add, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      d.hω_fp, d.hω_fq]
  have hR'T : ∀ a b, ω (projR' d a) (projT d b) = 0 := fun a b => by
    simp [projR', projT, map_add, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      d.hω_fu, d.hω_fv]
  have hST : ∀ a b, ω (projS d a) (projT d b) = 0 := fun a b => by
    simp [projS, projT, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, d.hω_pu, d.hω_pv, d.hω_qu, d.hω_qv]
  have hSR : ∀ a b, ω (projS d a) (projR d b) = 0 := fun a b => by rw [isAlt_neg hAlt, hRS, neg_zero]
  have hTR : ∀ a b, ω (projT d a) (projR d b) = 0 := fun a b => by rw [isAlt_neg hAlt, hRT, neg_zero]
  have hSR' : ∀ a b, ω (projS d a) (projR' d b) = 0 := fun a b => by rw [isAlt_neg hAlt, hR'S, neg_zero]
  have hTR' : ∀ a b, ω (projT d a) (projR' d b) = 0 := fun a b => by rw [isAlt_neg hAlt, hR'T, neg_zero]
  have hTS : ∀ a b, ω (projT d a) (projS d b) = 0 := fun a b => by rw [isAlt_neg hAlt, hST, neg_zero]
  conv_lhs => rw [proj_decomp hdim hAlt d x, proj_decomp hdim hAlt d y]
  simp only [map_add, LinearMap.add_apply, hRR, hR'R', hRS, hRT, hR'S, hR'T, hST, hSR, hTR,
    hSR', hTR', hTS]
  ring

private lemma projW_on_wFam {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) (k : Fin n) :
    projW d (wFam d k) = wFam d k := by
  simp only [wFam, Function.comp_apply]
  rcases wIdx d k with a | (i | i)
  · simp [projW, projR', projT, d.hω_ef, d.hω_fv, isAlt_neg hAlt (d.f a) (d.u _), d.hω_fu]
  · simp [projW, projR', projT, d.hω_eu, d.hω_uv, d.hω_uu]
  · simp [projW, projR', projT, d.hω_ev, d.hω_vv, d.hω_uv]

private lemma wFam_mem_W {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} {K : Submodule 𝕜 V}
    (d : AdaptedData n ω K) (k : Fin n) : wFam d k ∈ subW d := by
  simp only [wFam, Function.comp_apply, subW, subR', subT]
  rcases wIdx d k with a | (i | i)
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨a, rfl⟩)
  · exact Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
  · exact Submodule.mem_sup_right (Submodule.subset_span (Or.inr ⟨i, rfl⟩))

private lemma wFam_linearIndependent {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) : LinearIndependent 𝕜 (wFam d) := by
  have h1 : LinearIndependent 𝕜 (Sum.elim d.f (Sum.elim d.u d.v)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx
    rcases idx with a | (i | i)
    · have h : ω (d.e a) (∑ j, c j • Sum.elim d.f (Sum.elim d.u d.v) j) = 0 := by rw [hc, map_zero]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_smul,
        smul_eq_mul, d.hω_ef, d.hω_eu, d.hω_ev] at h
      simpa using h
    · have h : ω (∑ j, c j • Sum.elim d.f (Sum.elim d.u d.v) j) (d.v i) = 0 := by
        rw [hc, map_zero, LinearMap.zero_apply]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, LinearMap.add_apply,
        map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        d.hω_fv, d.hω_uv, d.hω_vv] at h
      simpa using h
    · have h : ω (d.u i) (∑ j, c j • Sum.elim d.f (Sum.elim d.u d.v) j) = 0 := by rw [hc, map_zero]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_smul,
        smul_eq_mul, isAlt_neg hAlt (d.f _) (d.u i), d.hω_fu, d.hω_uu, d.hω_uv] at h
      simpa using h
  exact h1.comp (wIdx d) (wIdx d).injective

private lemma K_eq_sup_RS [FiniteDimensional 𝕜 V]
    {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (hK : Module.finrank 𝕜 K = n) (d : AdaptedData n ω K) :
    K = subR d ⊔ subS d := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact sup_le (subR_le_K d) (subS_le_K d)
  · have hli_RS : LinearIndependent 𝕜 (Sum.elim d.e (Sum.elim d.p d.q)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc idx
      rcases idx with a | (i | i)
      · have h : ω (∑ j, c j • Sum.elim d.e (Sum.elim d.p d.q) j) (d.f a) = 0 := by
          rw [hc, map_zero, LinearMap.zero_apply]
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, LinearMap.add_apply,
          map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          d.hω_ef, isAlt_neg hAlt (d.f a) (d.p _), d.hω_fp,
          isAlt_neg hAlt (d.f a) (d.q _), d.hω_fq] at h
        simpa using h
      · have h : ω (∑ j, c j • Sum.elim d.e (Sum.elim d.p d.q) j) (d.q i) = 0 := by
          rw [hc, map_zero, LinearMap.zero_apply]
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, LinearMap.add_apply,
          map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          d.hω_eq, d.hω_pq, d.hω_qq] at h
        simpa using h
      · have h : ω (d.p i) (∑ j, c j • Sum.elim d.e (Sum.elim d.p d.q) j) = 0 := by
          rw [hc, map_zero]
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_smul,
          smul_eq_mul, isAlt_neg hAlt (d.e _) (d.p i), d.hω_ep, d.hω_pp, d.hω_pq] at h
        simpa using h
    have hspan_RS : Submodule.span 𝕜 (Set.range (Sum.elim d.e (Sum.elim d.p d.q))) = subR d ⊔ subS d := by
      simp only [subR, subS]
      rw [← Submodule.span_union]
      congr 1
      ext x
      simp
    rw [← hspan_RS, finrank_span_eq_card hli_RS, hK]
    simp only [Fintype.card_sum, Fintype.card_fin]
    have := d.hrm
    omega

private lemma projW_eq_zero_of_mem_K [FiniteDimensional 𝕜 V]
    {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (hK : Module.finrank 𝕜 K = n) (d : AdaptedData n ω K)
    {x : V} (hxK : x ∈ K) : projW d x = 0 := by
  rw [K_eq_sup_RS hAlt hK d, Submodule.mem_sup] at hxK
  obtain ⟨a, ha, b, hb, rfl⟩ := hxK
  rw [map_add]
  have ha0 : projW d a = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨idx, rfl⟩
      simp [projW, projR', projT, d.hω_ee, d.hω_ev, isAlt_neg hAlt (d.e idx) (d.u _), d.hω_eu]
    · simp
    · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
    · intro c u _ hu; rw [map_smul, hu, smul_zero]
  have hb0 : projW d b = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro _ (⟨idx, rfl⟩ | ⟨idx, rfl⟩)
      · simp [projW, projR', projT, d.hω_ep, d.hω_pv, isAlt_neg hAlt (d.p idx) (d.u _), d.hω_pu]
      · simp [projW, projR', projT, d.hω_eq, d.hω_qv, isAlt_neg hAlt (d.q idx) (d.u _), d.hω_qu]
    · simp
    · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
    · intro c u _ hu; rw [map_smul, hu, smul_zero]
  rw [ha0, hb0, add_zero]

private lemma projW_eq_self_of_mem_W {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) {w : V} (hw : w ∈ subW d) :
    projW d w = w := by
  rw [subW, Submodule.mem_sup] at hw
  obtain ⟨a, ha, b, hb, rfl⟩ := hw
  rw [map_add]
  have ha' : projW d a = a := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨idx, rfl⟩
      simp [projW, projR', projT, d.hω_ef, d.hω_fv, isAlt_neg hAlt (d.f idx) (d.u _), d.hω_fu]
    · simp
    · intro u v _ _ hu hv; rw [map_add, hu, hv]
    · intro c u _ hu; rw [map_smul, hu]
  have hb' : projW d b = b := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro _ (⟨idx, rfl⟩ | ⟨idx, rfl⟩)
      · simp [projW, projR', projT, d.hω_eu, d.hω_uv, d.hω_uu]
      · simp [projW, projR', projT, d.hω_ev, d.hω_vv, d.hω_uv]
    · simp
    · intro u v _ _ hu hv; rw [map_add, hu, hv]
    · intro c u _ hu; rw [map_smul, hu]
  rw [ha', hb']

private lemma projT_eq_self_of_mem_T {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V}
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) {z : V} (hz : z ∈ subT d) :
    projT d z = z := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · simp [projT, d.hω_uv, d.hω_uu]
    · simp [projT, d.hω_vv, d.hω_uv]
  · simp
  · intro a b _ _ ha hb; rw [map_add, ha, hb]
  · intro c a _ ha; rw [map_smul, ha]

private lemma mkFrame_li [FiniteDimensional 𝕜 V]
    {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (hK : Module.finrank 𝕜 K = n) (d : AdaptedData n ω K)
    (A : V →ₗ[𝕜] V) (hA : ∀ x, A x ∈ K) : LinearIndependent 𝕜 (mkFrame d A) := by
  apply LinearIndependent.of_comp (projW d)
  have hcomp : projW d ∘ mkFrame d A = wFam d := by
    ext k
    simp [mkFrame, map_add, projW_on_wFam hAlt d, projW_eq_zero_of_mem_K hAlt hK d (hA _)]
  rw [hcomp]
  exact wFam_linearIndependent hAlt d

private lemma mkFrame_transverse [FiniteDimensional 𝕜 V]
    {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (hK : Module.finrank 𝕜 K = n) (d : AdaptedData n ω K)
    (A : V →ₗ[𝕜] V) (hA : ∀ x, A x ∈ K) :
    Submodule.span 𝕜 (Set.range (mkFrame d A)) ⊓ K = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hx_span, hxK⟩
  rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hx_span
  obtain ⟨c, rfl⟩ := hx_span
  have hπW0 : projW d (∑ k, c k • mkFrame d A k) = 0 :=
    projW_eq_zero_of_mem_K hAlt hK d (SetLike.mem_coe.mp hxK)
  rw [map_sum] at hπW0
  simp only [map_smul, mkFrame, map_add, projW_on_wFam hAlt d,
    projW_eq_zero_of_mem_K hAlt hK d (hA _), add_zero] at hπW0
  have hc0 : ∀ k, c k = 0 := Fintype.linearIndependent_iff.mp (wFam_linearIndependent hAlt d) c hπW0
  simp [hc0]

private lemma baseE0_anti {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) (x y : V) :
    ω (baseE0 d x) (baseE0 d y) = -ω (projT d x) (projT d y) := by
  simp [baseE0, projT, d.hω_pp, d.hω_qq, d.hω_pq, isAlt_neg hAlt (d.p _) (d.q _),
    d.hω_uu, d.hω_vv, d.hω_uv, isAlt_neg hAlt (d.u _) (d.v _), Finset.sum_neg_distrib]
  ring

private lemma baseE0_comp_inv {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V}
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) (x : V) :
    baseE0 d (baseE0Inv d x) = projS d x := by
  simp [baseE0, baseE0Inv, projS, d.hω_uv, d.hω_vv, d.hω_uu, Finset.sum_neg_distrib, sub_neg_eq_add]

private lemma mkFrame_E_iso [FiniteDimensional 𝕜 V]
    {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hdim : Module.finrank 𝕜 V = 2 * n)
    (hAlt : ω.IsAlt) {K : Submodule 𝕜 V} (d : AdaptedData n ω K)
    (E : V →ₗ[𝕜] V) (hES : ∀ x, E x ∈ subS d) (hEf : ∀ a, E (d.f a) = 0)
    (hE_anti : ∀ x y, ω (E (projT d x)) (E (projT d y)) + ω (projT d x) (projT d y) = 0)
    (i j : Fin n) : ω (mkFrame d E i) (mkFrame d E j) = 0 := by
  have hS_R : ∀ z ∈ subS d, projR d z = 0 := fun z hz => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ (⟨idx, rfl⟩ | ⟨idx, rfl⟩)
      · simp [projR, isAlt_neg hAlt (d.f _) (d.p idx), d.hω_fp]
      · simp [projR, isAlt_neg hAlt (d.f _) (d.q idx), d.hω_fq]
    · simp
    · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro c a _ ha; rw [map_smul, ha, smul_zero]
  have hS_R' : ∀ z ∈ subS d, projR' d z = 0 := fun z hz => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ (⟨idx, rfl⟩ | ⟨idx, rfl⟩)
      · simp [projR', d.hω_ep]
      · simp [projR', d.hω_eq]
    · simp
    · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro c a _ ha; rw [map_smul, ha, smul_zero]
  have hS_T : ∀ z ∈ subS d, projT d z = 0 := fun z hz => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ (⟨idx, rfl⟩ | ⟨idx, rfl⟩)
      · simp [projT, d.hω_pv, isAlt_neg hAlt (d.p idx) (d.u _), d.hω_pu]
      · simp [projT, d.hω_qv, isAlt_neg hAlt (d.q idx) (d.u _), d.hω_qu]
    · simp
    · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro c a _ ha; rw [map_smul, ha, smul_zero]
  have hS_S : ∀ z ∈ subS d, projS d z = z := fun z hz => by
    have hd := proj_decomp hdim hAlt d z
    rw [hS_R z hz, hS_R' z hz, hS_T z hz] at hd
    simpa using hd.symm
  have hπR_w : ∀ k, projR d (wFam d k) = 0 := fun k => by
    have := projR_projW hAlt d (wFam d k); rwa [projW_on_wFam hAlt d k] at this
  have hπS_w : ∀ k, projS d (wFam d k) = 0 := fun k => by
    have := projS_projW hAlt d (wFam d k); rwa [projW_on_wFam hAlt d k] at this
  have hEw : ∀ k, E (wFam d k) = E (projT d (wFam d k)) := fun k => by
    simp only [wFam, Function.comp_apply]
    rcases wIdx d k with a | (idx | idx)
    · simp only [Sum.elim_inl]
      have hπTf : projT d (d.f a) = 0 := by
        simp [projT, d.hω_fv, isAlt_neg hAlt (d.f a) (d.u _), d.hω_fu]
      rw [hEf a, hπTf, map_zero]
    · simp only [Sum.elim_inr, Sum.elim_inl]
      have hπTu : projT d (d.u idx) = d.u idx := by simp [projT, d.hω_uv, d.hω_uu]
      rw [hπTu]
    · simp only [Sum.elim_inr]
      have hπTv : projT d (d.v idx) = d.v idx := by simp [projT, d.hω_vv, d.hω_uv]
      rw [hπTv]
  rw [omega_decomp hdim hAlt d]
  simp only [mkFrame, map_add, hπR_w, hS_R _ (hES _), hπS_w, hS_S _ (hES _),
    hS_T _ (hES _), add_zero, zero_add, map_zero, LinearMap.zero_apply]
  rw [hEw i, hEw j]
  exact hE_anti (wFam d i) (wFam d j)

private lemma subT_nondegenerate {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hAlt : ω.IsAlt)
    {K : Submodule 𝕜 V} (d : AdaptedData n ω K) : (ω.restrict (subT d)).Nondegenerate := by
  apply nondegenerate_of_separatingLeft (restrict_isAlt hAlt _)
  intro x hx
  apply Subtype.ext
  rw [← projT_eq_self_of_mem_T d x.property]
  simp only [projT, LinearMap.coe_mk, AddHom.coe_mk]
  have hu0 : ∀ i, ω (d.u i) x.val = 0 := fun i => by
    rw [isAlt_neg hAlt]
    have : ω x.val (d.u i) = 0 := hx ⟨d.u i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩
    rw [this, neg_zero]
  have hv0 : ∀ i, ω x.val (d.v i) = 0 := fun i =>
    hx ⟨d.v i, Submodule.subset_span (Or.inr ⟨i, rfl⟩)⟩
  simp [hu0, hv0]

private lemma join_pure_E_to_E0 [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul 𝕜 V] [FiniteDimensional 𝕜 V]
    {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hdim : Module.finrank 𝕜 V = 2 * n)
    (hAlt : ω.IsAlt) {K : Submodule 𝕜 V} (hK : Module.finrank 𝕜 K = n)
    (d : AdaptedData n ω K)
    (E : V →ₗ[𝕜] V) (hES : ∀ x, E x ∈ subS d)
    (hE_T : ∀ x, E (projT d x) = E x)
    (hE_anti : ∀ x y, ω (E x) (E y) + ω (projT d x) (projT d y) = 0)
    (hE_iso : ∀ i j, ω (mkFrame d E i) (mkFrame d E j) = 0)
    (hE0_iso : ∀ i j, ω (mkFrame d (baseE0 d) i) (mkFrame d (baseE0 d) j) = 0) :
    JoinedIn ({L : LagrangianGrassmannian n ω | L.val.val ⊓ K ≠ ⊥}ᶜ)
      ⟨spanOfFrame (𝕜 := 𝕜) n ⟨mkFrame d E, mkFrame_li hAlt hK d E (fun x => subS_le_K d (hES x))⟩,
        iso_span_of_frame (mkFrame_li hAlt hK d E (fun x => subS_le_K d (hES x))) hE_iso⟩
      ⟨spanOfFrame (𝕜 := 𝕜) n ⟨mkFrame d (baseE0 d), mkFrame_li hAlt hK d (baseE0 d) (baseE0_mem_K d)⟩,
        iso_span_of_frame (mkFrame_li hAlt hK d (baseE0 d) (baseE0_mem_K d)) hE0_iso⟩ := by
  let U_K : Set (LagrangianGrassmannian n ω) := {L | L.val.val ⊓ K ≠ ⊥}ᶜ
  let gT : subT d →ₗ[𝕜] subT d :=
    { toFun := fun z => ⟨baseE0Inv d (E z.val), baseE0Inv_mem_T d _⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun c x => Subtype.ext (by simp) }
  have hS_idem : ∀ z ∈ subS d, projS d z = z := fun z hz => by
    have h1 := proj_decomp hdim hAlt d z
    have hR0 : projR d z = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ (⟨idx, rfl⟩ | ⟨idx, rfl⟩)
        · simp [projR, isAlt_neg hAlt (d.f _) (d.p idx), d.hω_fp]
        · simp [projR, isAlt_neg hAlt (d.f _) (d.q idx), d.hω_fq]
      · simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro c a _ ha; rw [map_smul, ha, smul_zero]
    have hR'0 : projR' d z = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ (⟨idx, rfl⟩ | ⟨idx, rfl⟩)
        · simp [projR', d.hω_ep]
        · simp [projR', d.hω_eq]
      · simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro c a _ ha; rw [map_smul, ha, smul_zero]
    have hT0 : projT d z = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ (⟨idx, rfl⟩ | ⟨idx, rfl⟩)
        · simp [projT, d.hω_pv, isAlt_neg hAlt (d.p idx) (d.u _), d.hω_pu]
        · simp [projT, d.hω_qv, isAlt_neg hAlt (d.q idx) (d.u _), d.hω_qu]
      · simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro c a _ ha; rw [map_smul, ha, smul_zero]
    rw [hR0, hR'0, hT0] at h1
    simpa using h1.symm
  have hgT_pres : ∀ x y : subT d, (ω.restrict (subT d)) (gT x) (gT y) = (ω.restrict (subT d)) x y := by
    intro x y
    change ω (baseE0Inv d (E x.val)) (baseE0Inv d (E y.val)) = ω x.val y.val
    have h1 := baseE0_anti hAlt d (baseE0Inv d (E x.val)) (baseE0Inv d (E y.val))
    rw [baseE0_comp_inv, baseE0_comp_inv, hS_idem _ (hES _), hS_idem _ (hES _),
      projT_eq_self_of_mem_T d (baseE0Inv_mem_T d _),
      projT_eq_self_of_mem_T d (baseE0Inv_mem_T d _)] at h1
    have h2 := hE_anti x.val y.val
    rw [projT_eq_self_of_mem_T d x.property, projT_eq_self_of_mem_T d y.property] at h2
    linear_combination h1 - h2
  obtain ⟨L_trans, hL_trans⟩ :=
    symplectic_transvection_decomp (ω.restrict (subT d)) (restrict_isAlt hAlt _)
      (subT_nondegenerate hAlt d) gT hgT_pres
  let πT_to_T : V →ₗ[𝕜] subT d := (projT d).codRestrict (subT d) (projT_mem d)
  let E_of_list (Ls : List (subT d × 𝕜)) : V →ₗ[𝕜] V :=
    (baseE0 d).comp ((subT d).subtype.comp ((transvectionProd (ω.restrict (subT d)) Ls).comp πT_to_T))
  have hE_of_list_S : ∀ Ls x, E_of_list Ls x ∈ subS d := fun Ls x => baseE0_mem_S d _
  have hE_of_list_K : ∀ Ls x, E_of_list Ls x ∈ K := fun Ls x => baseE0_mem_K d _
  have hE_of_list_f : ∀ Ls a, E_of_list Ls (d.f a) = 0 := fun Ls a => by
    have hπTf : projT d (d.f a) = 0 := by
      simp [projT, d.hω_fv, isAlt_neg hAlt (d.f a) (d.u _), d.hω_fu]
    have : πT_to_T (d.f a) = 0 := Subtype.ext hπTf
    simp [E_of_list, this]
  have hE_of_list_anti : ∀ Ls x y,
      ω (E_of_list Ls (projT d x)) (E_of_list Ls (projT d y)) + ω (projT d x) (projT d y) = 0 := by
    intro Ls x y
    simp only [E_of_list, LinearMap.comp_apply, Submodule.coe_subtype]
    rw [baseE0_anti hAlt d]
    have h1 : πT_to_T (projT d x) = πT_to_T x := Subtype.ext (projT_idem d x)
    have h2 : πT_to_T (projT d y) = πT_to_T y := Subtype.ext (projT_idem d y)
    rw [h1, h2, projT_eq_self_of_mem_T d (transvectionProd (ω.restrict (subT d)) Ls (πT_to_T x)).property,
      projT_eq_self_of_mem_T d (transvectionProd (ω.restrict (subT d)) Ls (πT_to_T y)).property]
    have hpres := transvectionProd_preserves (restrict_isAlt hAlt (subT d)) Ls (πT_to_T x) (πT_to_T y)
    change -((ω.restrict (subT d)) (transvectionProd (ω.restrict (subT d)) Ls (πT_to_T x))
              (transvectionProd (ω.restrict (subT d)) Ls (πT_to_T y))) + ω (projT d x) (projT d y) = 0
    rw [hpres]
    exact neg_add_cancel _
  let L_of_list (Ls : List (subT d × 𝕜)) : LagrangianGrassmannian n ω :=
    ⟨spanOfFrame (𝕜 := 𝕜) n ⟨mkFrame d (E_of_list Ls), mkFrame_li hAlt hK d _ (hE_of_list_K Ls)⟩,
      iso_span_of_frame (mkFrame_li hAlt hK d _ (hE_of_list_K Ls))
        (mkFrame_E_iso hdim hAlt d _ (hE_of_list_S Ls) (hE_of_list_f Ls) (hE_of_list_anti Ls))⟩
  have hJoin_list : ∀ Ls : List (subT d × 𝕜), JoinedIn U_K (L_of_list Ls) (L_of_list []) := by
    intro Ls
    induction Ls with
    | nil =>
      exact JoinedIn.refl (by
        show ¬ ((spanOfFrame (𝕜 := 𝕜) n ⟨mkFrame d (E_of_list []), mkFrame_li hAlt hK d _ (hE_of_list_K [])⟩).val ⊓ K ≠ ⊥)
        rw [not_not]
        exact mkFrame_transverse hAlt hK d _ (hE_of_list_K []))
    | cons p Ls ih =>
      apply JoinedIn.trans _ ih
      let E_step (t : ℝ) : V →ₗ[𝕜] V :=
        (baseE0 d).comp ((subT d).subtype.comp
          ((transvection (ω.restrict (subT d)) p.1 (((1 - t : ℝ) : 𝕜) * p.2)).comp
            ((transvectionProd (ω.restrict (subT d)) Ls).comp πT_to_T)))
      have hE_step_K : ∀ t x, E_step t x ∈ K := fun t x => baseE0_mem_K d _
      have hE_step_S : ∀ t x, E_step t x ∈ subS d := fun t x => baseE0_mem_S d _
      have hE_step_f : ∀ t a, E_step t (d.f a) = 0 := fun t a => by
        have hπTf : projT d (d.f a) = 0 := by
          simp [projT, d.hω_fv, isAlt_neg hAlt (d.f a) (d.u _), d.hω_fu]
        have : πT_to_T (d.f a) = 0 := Subtype.ext hπTf
        simp [E_step, this]
      have hE_step_anti : ∀ t x y,
          ω (E_step t (projT d x)) (E_step t (projT d y)) + ω (projT d x) (projT d y) = 0 := by
        intro t x y
        simp only [E_step, LinearMap.comp_apply, Submodule.coe_subtype]
        rw [baseE0_anti hAlt d]
        have h1 : πT_to_T (projT d x) = πT_to_T x := Subtype.ext (projT_idem d x)
        have h2 : πT_to_T (projT d y) = πT_to_T y := Subtype.ext (projT_idem d y)
        rw [h1, h2,
          projT_eq_self_of_mem_T d ((transvection (ω.restrict (subT d)) p.1 (((1 - t : ℝ) : 𝕜) * p.2)
            (transvectionProd (ω.restrict (subT d)) Ls (πT_to_T x))).property),
          projT_eq_self_of_mem_T d ((transvection (ω.restrict (subT d)) p.1 (((1 - t : ℝ) : 𝕜) * p.2)
            (transvectionProd (ω.restrict (subT d)) Ls (πT_to_T y))).property)]
        have hp1 := transvection_preserves (restrict_isAlt hAlt (subT d)) p.1
          (((1 - t : ℝ) : 𝕜) * p.2)
          (transvectionProd (ω.restrict (subT d)) Ls (πT_to_T x))
          (transvectionProd (ω.restrict (subT d)) Ls (πT_to_T y))
        have hp2 := transvectionProd_preserves (restrict_isAlt hAlt (subT d)) Ls
          (πT_to_T x) (πT_to_T y)
        change -((ω.restrict (subT d))
          (transvection (ω.restrict (subT d)) p.1 (((1 - t : ℝ) : 𝕜) * p.2)
            (transvectionProd (ω.restrict (subT d)) Ls (πT_to_T x)))
          (transvection (ω.restrict (subT d)) p.1 (((1 - t : ℝ) : 𝕜) * p.2)
            (transvectionProd (ω.restrict (subT d)) Ls (πT_to_T y)))) + ω (projT d x) (projT d y) = 0
        rw [hp1, hp2]
        exact neg_add_cancel _
      have hcont : Continuous (fun t : ℝ => mkFrame d (E_step t)) := by
        apply continuous_pi
        intro k
        have hα : Continuous (fun t : ℝ => ((1 - t : ℝ) : 𝕜)) :=
          RCLike.continuous_ofReal.comp (continuous_const.sub continuous_id)
        have hEq : (fun t : ℝ => mkFrame d (E_step t) k) = fun t : ℝ =>
            wFam d k +
            baseE0 d (transvectionProd (ω.restrict (subT d)) Ls (πT_to_T (wFam d k))).val +
            ((((1 - t : ℝ) : 𝕜) * p.2 *
              (ω.restrict (subT d)) (transvectionProd (ω.restrict (subT d)) Ls (πT_to_T (wFam d k))) p.1) •
              baseE0 d p.1.val) := by
          ext t
          simp only [mkFrame, E_step, LinearMap.comp_apply, transvection_apply,
            Submodule.coe_subtype, map_add, map_smul]
          abel
        rw [hEq]
        exact continuous_const.add (((hα.mul continuous_const).mul continuous_const).smul continuous_const)
      have hJ := joinedIn_of_continuous_frame (s := U_K) (fun t => mkFrame d (E_step t)) hcont
        (fun t => mkFrame_li hAlt hK d (E_step t) (hE_step_K t))
        (fun t => iso_span_of_frame (mkFrame_li hAlt hK d (E_step t) (hE_step_K t))
          (mkFrame_E_iso hdim hAlt d _ (hE_step_S t) (hE_step_f t) (hE_step_anti t)))
        (fun t => by
          show ¬ ((spanOfFrame (𝕜 := 𝕜) n ⟨mkFrame d (E_step t), mkFrame_li hAlt hK d (E_step t) (hE_step_K t)⟩).val ⊓ K ≠ ⊥)
          rw [not_not]
          exact mkFrame_transverse hAlt hK d _ (hE_step_K t))
      have h0_eq : (⟨spanOfFrame (𝕜 := 𝕜) n ⟨mkFrame d (E_step 0), mkFrame_li hAlt hK d _ (hE_step_K 0)⟩,
          iso_span_of_frame (mkFrame_li hAlt hK d _ (hE_step_K 0))
            (mkFrame_E_iso hdim hAlt d _ (hE_step_S 0) (hE_step_f 0) (hE_step_anti 0))⟩ :
          LagrangianGrassmannian n ω) = L_of_list (p :: Ls) := by
        apply Subtype.ext; apply Subtype.ext
        change Submodule.span 𝕜 (Set.range (mkFrame d (E_step 0))) =
          Submodule.span 𝕜 (Set.range (mkFrame d (E_of_list (p :: Ls))))
        congr 1; ext x
        simp [mkFrame, E_step, E_of_list, transvectionProd_cons]
      have h1_eq : (⟨spanOfFrame (𝕜 := 𝕜) n ⟨mkFrame d (E_step 1), mkFrame_li hAlt hK d _ (hE_step_K 1)⟩,
          iso_span_of_frame (mkFrame_li hAlt hK d _ (hE_step_K 1))
            (mkFrame_E_iso hdim hAlt d _ (hE_step_S 1) (hE_step_f 1) (hE_step_anti 1))⟩ :
          LagrangianGrassmannian n ω) = L_of_list Ls := by
        apply Subtype.ext; apply Subtype.ext
        change Submodule.span 𝕜 (Set.range (mkFrame d (E_step 1))) =
          Submodule.span 𝕜 (Set.range (mkFrame d (E_of_list Ls)))
        congr 1; ext x
        simp [mkFrame, E_step, E_of_list, transvection_zero]
      rwa [h0_eq, h1_eq] at hJ
  have hL1_eq : L_of_list L_trans =
      ⟨spanOfFrame (𝕜 := 𝕜) n ⟨mkFrame d E, mkFrame_li hAlt hK d E (fun x => subS_le_K d (hES x))⟩,
        iso_span_of_frame (mkFrame_li hAlt hK d E (fun x => subS_le_K d (hES x))) hE_iso⟩ := by
    apply Subtype.ext; apply Subtype.ext
    change Submodule.span 𝕜 (Set.range (mkFrame d (E_of_list L_trans))) =
      Submodule.span 𝕜 (Set.range (mkFrame d E))
    have hEqE : ∀ x, E_of_list L_trans x = E x := fun x => by
      simp only [E_of_list, LinearMap.comp_apply, hL_trans]
      change baseE0 d (baseE0Inv d (E (projT d x))) = E x
      rw [baseE0_comp_inv, hS_idem _ (hES _), hE_T]
    congr 1; ext x; simp [mkFrame, hEqE]
  have hL0_eq : L_of_list [] =
      ⟨spanOfFrame (𝕜 := 𝕜) n ⟨mkFrame d (baseE0 d), mkFrame_li hAlt hK d (baseE0 d) (baseE0_mem_K d)⟩,
        iso_span_of_frame (mkFrame_li hAlt hK d (baseE0 d) (baseE0_mem_K d)) hE0_iso⟩ := by
    apply Subtype.ext; apply Subtype.ext
    change Submodule.span 𝕜 (Set.range (mkFrame d (E_of_list []))) =
      Submodule.span 𝕜 (Set.range (mkFrame d (baseE0 d)))
    have hEqE0 : ∀ x, E_of_list [] x = baseE0 d x := fun x => by
      simp only [E_of_list, transvectionProd_nil, LinearMap.comp_apply, LinearMap.id_apply,
        Submodule.coe_subtype]
      change baseE0 d (projT d x) = baseE0 d x
      simp [baseE0, projT, d.hω_uv, d.hω_vv, d.hω_uu]
    congr 1; ext x; simp [mkFrame, hEqE0]
  rw [← hL1_eq, ← hL0_eq]
  exact hJoin_list L_trans

private lemma join_L_to_E0 [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul 𝕜 V] [FiniteDimensional 𝕜 V]
    {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (hdim : Module.finrank 𝕜 V = 2 * n)
    (hAlt : ω.IsAlt) {K : Submodule 𝕜 V} (hK : Module.finrank 𝕜 K = n)
    (d : AdaptedData n ω K)
    (hE0_iso : ∀ i j, ω (mkFrame d (baseE0 d) i) (mkFrame d (baseE0 d) j) = 0)
    (L : LagrangianGrassmannian n ω) (hLK_bot : L.val.val ⊓ K = ⊥) :
    JoinedIn ({L : LagrangianGrassmannian n ω | L.val.val ⊓ K ≠ ⊥}ᶜ) L
      ⟨spanOfFrame (𝕜 := 𝕜) n ⟨mkFrame d (baseE0 d), mkFrame_li hAlt hK d (baseE0 d) (baseE0_mem_K d)⟩,
        iso_span_of_frame (mkFrame_li hAlt hK d (baseE0 d) (baseE0_mem_K d)) hE0_iso⟩ := by
  let U_K : Set (LagrangianGrassmannian n ω) := {L | L.val.val ⊓ K ≠ ⊥}ᶜ
  let πW_to_W : V →ₗ[𝕜] subW d := (projW d).codRestrict (subW d) (projW_mem d)
  let πW_L : L.val.val →ₗ[𝕜] subW d := πW_to_W.comp L.val.val.subtype
  have hπW_L_inj : Function.Injective πW_L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hx0 : projW d x.val = 0 := congrArg Subtype.val hx
    have hxK : x.val ∈ K := by
      rw [proj_decompKW hdim hAlt d x.val, hx0, add_zero]
      exact projK_mem d x.val
    have hbot : x.val ∈ L.val.val ⊓ K := ⟨x.property, hxK⟩
    rw [hLK_bot, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  have hW_dim : Module.finrank 𝕜 (subW d) = n := by
    have hspan_W : Submodule.span 𝕜 (Set.range (wFam d)) = subW d := by
      apply le_antisymm
      · exact Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact wFam_mem_W d k)
      · rw [subW, sup_le_iff]
        constructor
        · exact Submodule.span_le.mpr (by
            rintro _ ⟨a, rfl⟩
            exact Submodule.subset_span ⟨(wIdx d).symm (Sum.inl a), by simp [wFam]⟩)
        · exact Submodule.span_le.mpr (by
            rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
            · exact Submodule.subset_span ⟨(wIdx d).symm (Sum.inr (Sum.inl i)), by simp [wFam]⟩
            · exact Submodule.subset_span ⟨(wIdx d).symm (Sum.inr (Sum.inr i)), by simp [wFam]⟩)
    rw [← hspan_W, finrank_span_eq_card (wFam_linearIndependent hAlt d), Fintype.card_fin]
  have hπW_L_bij : Function.Bijective πW_L :=
    ⟨hπW_L_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [L.val.property, hW_dim])).mp hπW_L_inj⟩
  let eL : L.val.val ≃ₗ[𝕜] subW d := LinearEquiv.ofBijective πW_L hπW_L_bij
  let liftL : V →ₗ[𝕜] V := L.val.val.subtype.comp (eL.symm.toLinearMap.comp πW_to_W)
  let A : V →ₗ[𝕜] V := (projK d).comp liftL
  have hliftL_eq : ∀ w ∈ subW d, liftL w = w + A w := by
    intro w hw
    have hπW_w : projW d w = w := projW_eq_self_of_mem_W hAlt d hw
    have hπW_lift : projW d (liftL w) = w := by
      have h1 : πW_L (eL.symm (πW_to_W w)) = πW_to_W w := eL.apply_symm_apply (πW_to_W w)
      have h2 := congrArg Subtype.val h1
      simpa [liftL, πW_L, πW_to_W, hπW_w] using h2
    calc
      liftL w = projK d (liftL w) + projW d (liftL w) := proj_decompKW hdim hAlt d _
      _ = w + A w := by rw [hπW_lift, add_comm]; rfl
  have hA_mem_K : ∀ x, A x ∈ K := fun x => projK_mem d _
  have hL_eq_mkFrame : L = ⟨spanOfFrame (𝕜 := 𝕜) n ⟨mkFrame d A, mkFrame_li hAlt hK d A hA_mem_K⟩,
      iso_span_of_frame (mkFrame_li hAlt hK d A hA_mem_K) (fun i j => by
        have hi : mkFrame d A i ∈ L.val.val := by
          rw [mkFrame, ← hliftL_eq (wFam d i) (wFam_mem_W d i)]
          exact (eL.symm (πW_to_W (wFam d i))).property
        have hj : mkFrame d A j ∈ L.val.val := by
          rw [mkFrame, ← hliftL_eq (wFam d j) (wFam_mem_W d j)]
          exact (eL.symm (πW_to_W (wFam d j))).property
        exact L.property _ hi _ hj)⟩ := by
    apply Subtype.ext; apply Subtype.ext
    change L.val.val = Submodule.span 𝕜 (Set.range (mkFrame d A))
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      rw [mkFrame, ← hliftL_eq (wFam d k) (wFam_mem_W d k)]
      exact (eL.symm (πW_to_W (wFam d k))).property
    · rw [finrank_span_eq_card (mkFrame_li hAlt hK d A hA_mem_K), Fintype.card_fin, L.val.property]
  let B : V →ₗ[𝕜] V := (projR d).comp (A.comp (projR' d))
  let C : V →ₗ[𝕜] V := (projR d).comp (A.comp (projT d))
  let D : V →ₗ[𝕜] V := (projS d).comp (A.comp (projR' d))
  let E : V →ₗ[𝕜] V := (projS d).comp (A.comp (projT d))
  have hA_iso_W : ∀ w1 ∈ subW d, ∀ w2 ∈ subW d, ω (w1 + A w1) (w2 + A w2) = 0 := by
    intro w1 hw1 w2 hw2
    rw [← hliftL_eq w1 hw1, ← hliftL_eq w2 hw2]
    exact L.property _ (eL.symm (πW_to_W w1)).property _ (eL.symm (πW_to_W w2)).property
  have hEq1 : ∀ x y, ω (E x) (E y) + ω (projT d x) (projT d y) = 0 := by
    intro x y
    have h := hA_iso_W (projT d x) (Submodule.mem_sup_right (projT_mem d x))
                       (projT d y) (Submodule.mem_sup_right (projT_mem d y))
    rw [omega_decomp hdim hAlt d] at h
    have hR'A : ∀ z, projR' d (A z) = 0 := fun z => projR'_projK d _
    have hTA : ∀ z, projT d (A z) = 0 := fun z => projT_projK hAlt d _
    simp only [map_add, projR_projT hAlt d, projR'_projT d, hR'A, projS_projT hAlt d,
      projT_idem d, hTA, add_zero, zero_add, map_zero, LinearMap.zero_apply] at h
    exact h
  have hEq2 : ∀ x y, ω (D x) (E y) + ω (projR' d x) (C y) = 0 := by
    intro x y
    have h := hA_iso_W (projR' d x) (Submodule.mem_sup_left (projR'_mem d x))
                       (projT d y) (Submodule.mem_sup_right (projT_mem d y))
    rw [omega_decomp hdim hAlt d] at h
    have hR'A : ∀ z, projR' d (A z) = 0 := fun z => projR'_projK d _
    have hTA : ∀ z, projT d (A z) = 0 := fun z => projT_projK hAlt d _
    simp only [map_add, projR_projR' hAlt d, projR'_idem d, hR'A, projR'_projT d, projR_projT hAlt d,
      projS_projR' hAlt d, projS_projT hAlt d, projT_projR' hAlt d, projT_idem d, hTA,
      add_zero, zero_add, map_zero, LinearMap.zero_apply] at h
    simpa [C, D, E, add_comm] using h
  have hEq3 : ∀ x y, ω (D x) (D y) + ω (B x) (projR' d y) + ω (projR' d x) (B y) = 0 := by
    intro x y
    have h := hA_iso_W (projR' d x) (Submodule.mem_sup_left (projR'_mem d x))
                       (projR' d y) (Submodule.mem_sup_left (projR'_mem d y))
    rw [omega_decomp hdim hAlt d] at h
    have hR'A : ∀ z, projR' d (A z) = 0 := fun z => projR'_projK d _
    have hTA : ∀ z, projT d (A z) = 0 := fun z => projT_projK hAlt d _
    simp only [map_add, projR_projR' hAlt d, projR'_idem d, hR'A, projS_projR' hAlt d,
      projT_projR' hAlt d, hTA, add_zero, zero_add, map_zero] at h
    linear_combination h
  let B0 : V →ₗ[𝕜] V :=
    { toFun := fun x => ∑ a, (-(2 : 𝕜)⁻¹ * ω (D x) (D (d.f a))) • d.e a
      map_add' := fun x y => by
        simp only [map_add, LinearMap.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
          smul_smul]
        congr 1; ext a; congr 1; ring }
  let Bsym : V →ₗ[𝕜] V := B - B0
  have hB0_prop : ∀ x y, ω (B0 x) (projR' d y) = -(2 : 𝕜)⁻¹ * ω (D x) (D y) := by
    intro x y
    have hD_R' : ∀ z, D (projR' d z) = D z := fun z => by simp [D, projR'_idem]
    rw [← hD_R' y]
    simp only [B0, projR', LinearMap.coe_mk, AddHom.coe_mk, map_sum, LinearMap.sum_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul, d.hω_ef, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    congr 1; ext a; ring
  have hB0_eq : ∀ x y, ω (D x) (D y) + ω (B0 x) (projR' d y) + ω (projR' d x) (B0 y) = 0 := by
    intro x y
    rw [isAlt_neg hAlt (B0 y) (projR' d x), hB0_prop x y, hB0_prop y x, isAlt_neg hAlt (D x) (D y)]
    have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
    field_simp [h2]
    ring
  have hBsym_eq : ∀ x y, ω (Bsym x) (projR' d y) + ω (projR' d x) (Bsym y) = 0 := by
    intro x y
    simp only [Bsym, LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
    linear_combination hEq3 x y - hB0_eq x y
  let A_t (t : ℝ) : V →ₗ[𝕜] V :=
    let α : 𝕜 := ((1 - t : ℝ) : 𝕜)
    α • Bsym + (α * α) • B0 + α • C + α • D + E
  have hA_t_mem_K : ∀ t x, A_t t x ∈ K := by
    intro t x
    have hB0K : B0 x ∈ K := subR_le_K d (by
      dsimp [B0]
      exact Submodule.sum_mem (subR d) fun a _ =>
        Submodule.smul_mem (subR d) _ (Submodule.subset_span ⟨a, rfl⟩))
    have hBK : B x ∈ K := subR_le_K d (projR_mem d _)
    have hCK : C x ∈ K := subR_le_K d (projR_mem d _)
    have hDK : D x ∈ K := subS_le_K d (projS_mem d _)
    have hEK : E x ∈ K := subS_le_K d (projS_mem d _)
    have hBsymK : Bsym x ∈ K := Submodule.sub_mem K hBK hB0K
    simp only [A_t, LinearMap.add_apply, LinearMap.smul_apply]
    exact Submodule.add_mem K (Submodule.add_mem K (Submodule.add_mem K
      (Submodule.add_mem K (Submodule.smul_mem K _ hBsymK) (Submodule.smul_mem K _ hB0K))
      (Submodule.smul_mem K _ hCK)) (Submodule.smul_mem K _ hDK)) hEK
  have hA_0 : ∀ k, mkFrame d (A_t 0) k = mkFrame d A k := by
    intro k
    have hA_sum : A (wFam d k) = B (wFam d k) + C (wFam d k) + D (wFam d k) + E (wFam d k) := by
      have h1 : A (wFam d k) = projR d (A (wFam d k)) + projS d (A (wFam d k)) := by
        change A (wFam d k) = projK d (A (wFam d k))
        have hd := proj_decompKW hdim hAlt d (A (wFam d k))
        rw [projW_eq_zero_of_mem_K hAlt hK d (hA_mem_K _), add_zero] at hd
        exact hd
      have h2 : wFam d k = projR' d (wFam d k) + projT d (wFam d k) := (projW_on_wFam hAlt d k).symm
      conv_lhs => rw [h1, h2]
      simp only [B, C, D, E, LinearMap.comp_apply, map_add]
      abel
    simp only [mkFrame, A_t, sub_zero, RCLike.ofReal_one, one_mul, one_smul,
      LinearMap.add_apply, Bsym, LinearMap.sub_apply]
    rw [hA_sum]
    abel
  have hA_1 : ∀ k, mkFrame d (A_t 1) k = mkFrame d E k := fun k => by
    simp [mkFrame, A_t]
  have hA_t_iso : ∀ t i j, ω (mkFrame d (A_t t) i) (mkFrame d (A_t t) j) = 0 := by
    intro t i j
    set α : 𝕜 := ((1 - t : ℝ) : 𝕜)
    have hπR_A_t : ∀ x, projR d (A_t t x) = α • Bsym x + (α * α) • B0 x + α • C x := fun x => by
      have hB0R : projR d (B0 x) = B0 x := by
        simp [B0, projR, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, d.hω_ef]
      simp only [A_t, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.map_add, LinearMap.map_sub,
        LinearMap.map_smul, Bsym, LinearMap.sub_apply, B, C, D, E, LinearMap.comp_apply,
        projR_idem d, hB0R, projR_projS hAlt d, smul_zero, add_zero]
      rfl
    have hπS_A_t : ∀ x, projS d (A_t t x) = α • D x + E x := fun x => by
      have hB0S : projS d (B0 x) = 0 := by
        simp [B0, projS, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          d.hω_eq, isAlt_neg hAlt (d.e _) (d.p _), d.hω_ep]
      simp only [A_t, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.map_add, LinearMap.map_sub,
        LinearMap.map_smul, Bsym, LinearMap.sub_apply, B, C, D, E, LinearMap.comp_apply,
        projS_projR hAlt d, hB0S, projS_idem d, sub_zero, smul_zero, zero_add, add_zero]
      rfl
    have hπR'_A_t : ∀ x, projR' d (A_t t x) = 0 := fun x => by
      have h2 := projW_eq_zero_of_mem_K hAlt hK d (hA_t_mem_K t x)
      have h4 := congrArg (projR' d) h2
      simp [projW, projR'_idem, projR'_projT] at h4
      exact h4
    have hπT_A_t : ∀ x, projT d (A_t t x) = 0 := fun x => by
      have h2 := projW_eq_zero_of_mem_K hAlt hK d (hA_t_mem_K t x)
      have h4 := congrArg (projT d) h2
      simp [projW, projT_idem, projT_projR' hAlt] at h4
      exact h4
    have hπR_w : ∀ k, projR d (wFam d k) = 0 := fun k => by
      have := projR_projW hAlt d (wFam d k); rwa [projW_on_wFam hAlt d k] at this
    have hπS_w : ∀ k, projS d (wFam d k) = 0 := fun k => by
      have := projS_projW hAlt d (wFam d k); rwa [projW_on_wFam hAlt d k] at this
    rw [omega_decomp hdim hAlt d]
    simp only [mkFrame, map_add, hπR_w, hπS_w, hπR'_A_t, hπT_A_t, zero_add, add_zero,
      hπR_A_t, hπS_A_t, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have h1 := hEq1 (wFam d i) (wFam d j)
    have h2ij := hEq2 (wFam d i) (wFam d j)
    have h2ji := hEq2 (wFam d j) (wFam d i)
    have h3 := hB0_eq (wFam d i) (wFam d j)
    have h4 := hBsym_eq (wFam d i) (wFam d j)
    have hswap1 : ω (E (wFam d i)) (D (wFam d j)) = -ω (D (wFam d j)) (E (wFam d i)) := isAlt_neg hAlt _ _
    have hswap2 : ω (C (wFam d i)) (projR' d (wFam d j)) = -ω (projR' d (wFam d j)) (C (wFam d i)) := isAlt_neg hAlt _ _
    rw [hswap1, hswap2]
    linear_combination α * h4 + (α * α) * h3 + α * h2ij - α * h2ji + h1
  have hE_mem_S : ∀ x, E x ∈ subS d := fun x => projS_mem d _
  have hE_mem_K : ∀ x, E x ∈ K := fun x => subS_le_K d (hE_mem_S x)
  have hE_iso : ∀ i j, ω (mkFrame d E i) (mkFrame d E j) = 0 := fun i j => by
    have := hA_t_iso 1 i j; rwa [hA_1 i, hA_1 j] at this
  let L1 : LagrangianGrassmannian n ω :=
    ⟨spanOfFrame (𝕜 := 𝕜) n ⟨mkFrame d E, mkFrame_li hAlt hK d E hE_mem_K⟩,
      iso_span_of_frame (mkFrame_li hAlt hK d E hE_mem_K) hE_iso⟩
  have hJoin_L_L1 : JoinedIn U_K L L1 := by
    have hcont : Continuous (fun t : ℝ => mkFrame d (A_t t)) := by
      apply continuous_pi
      intro k
      have hα : Continuous (fun t : ℝ => ((1 - t : ℝ) : 𝕜)) :=
        RCLike.continuous_ofReal.comp (continuous_const.sub continuous_id)
      simp only [mkFrame, A_t, LinearMap.add_apply, LinearMap.smul_apply]
      exact continuous_const.add
        ((((hα.smul continuous_const).add ((hα.mul hα).smul continuous_const)).add
          (hα.smul continuous_const)).add (hα.smul continuous_const) |>.add continuous_const)
    have hJ := joinedIn_of_continuous_frame (s := U_K) (fun t => mkFrame d (A_t t)) hcont
      (fun t => mkFrame_li hAlt hK d (A_t t) (hA_t_mem_K t))
      (fun t => iso_span_of_frame (mkFrame_li hAlt hK d (A_t t) (hA_t_mem_K t)) (hA_t_iso t))
      (fun t => by
        show ¬ ((spanOfFrame (𝕜 := 𝕜) n ⟨mkFrame d (A_t t), mkFrame_li hAlt hK d (A_t t) (hA_t_mem_K t)⟩).val ⊓ K ≠ ⊥)
        rw [not_not]
        exact mkFrame_transverse hAlt hK d (A_t t) (hA_t_mem_K t))
    have h0_eq : (⟨spanOfFrame (𝕜 := 𝕜) n ⟨mkFrame d (A_t 0), mkFrame_li hAlt hK d (A_t 0) (hA_t_mem_K 0)⟩,
        iso_span_of_frame (mkFrame_li hAlt hK d (A_t 0) (hA_t_mem_K 0)) (hA_t_iso 0)⟩ :
        LagrangianGrassmannian n ω) = L := by
      rw [hL_eq_mkFrame]
      apply Subtype.ext; apply Subtype.ext
      change Submodule.span 𝕜 (Set.range (mkFrame d (A_t 0))) = Submodule.span 𝕜 (Set.range (mkFrame d A))
      congr 1; ext x; simp [hA_0]
    have h1_eq : (⟨spanOfFrame (𝕜 := 𝕜) n ⟨mkFrame d (A_t 1), mkFrame_li hAlt hK d (A_t 1) (hA_t_mem_K 1)⟩,
        iso_span_of_frame (mkFrame_li hAlt hK d (A_t 1) (hA_t_mem_K 1)) (hA_t_iso 1)⟩ :
        LagrangianGrassmannian n ω) = L1 := by
      apply Subtype.ext; apply Subtype.ext
      change Submodule.span 𝕜 (Set.range (mkFrame d (A_t 1))) = Submodule.span 𝕜 (Set.range (mkFrame d E))
      congr 1; ext x; simp [hA_1]
    rwa [h0_eq, h1_eq] at hJ
  have hJoin_L1_L0 := join_pure_E_to_E0 hdim hAlt hK d E hE_mem_S
    (fun x => by simp [E, projT_idem]) hEq1 hE_iso hE0_iso
  exact hJoin_L_L1.trans hJoin_L1_L0

lemma main_proof
    [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
    [ContinuousSMul 𝕜 V] [FiniteDimensional 𝕜 V]
    (n : ℕ) (ω : LinearMap.BilinForm 𝕜 V) (hdim : Module.finrank 𝕜 V = 2 * n)
    (hAlt : ω.IsAlt) (hNond : ω.Nondegenerate)
    (K : Submodule 𝕜 V) (hK : Module.finrank 𝕜 K = n) :
    IsConnected ({L : LagrangianGrassmannian n ω | L.val.val ⊓ K ≠ ⊥}ᶜ) := by
  classical
  obtain ⟨d⟩ := exists_adapted_data n ω hdim hAlt hNond K hK
  let U_K : Set (LagrangianGrassmannian n ω) := {L | L.val.val ⊓ K ≠ ⊥}ᶜ
  have hE0_f : ∀ a, baseE0 d (d.f a) = 0 := fun a => by
    simp [baseE0, d.hω_fv, isAlt_neg hAlt (d.f a) (d.u _), d.hω_fu]
  have hE0_iso : ∀ i j, ω (mkFrame d (baseE0 d) i) (mkFrame d (baseE0 d) j) = 0 :=
    mkFrame_E_iso hdim hAlt d (baseE0 d) (baseE0_mem_S d) hE0_f
      (fun x y => by rw [baseE0_anti hAlt d, projT_idem, projT_idem, neg_add_cancel])
  let L0 : LagrangianGrassmannian n ω :=
    ⟨spanOfFrame (𝕜 := 𝕜) n ⟨mkFrame d (baseE0 d), mkFrame_li hAlt hK d (baseE0 d) (baseE0_mem_K d)⟩,
      iso_span_of_frame (mkFrame_li hAlt hK d (baseE0 d) (baseE0_mem_K d)) hE0_iso⟩
  have hL0_mem : L0 ∈ U_K := by
    show ¬ ((spanOfFrame (𝕜 := 𝕜) n ⟨mkFrame d (baseE0 d), mkFrame_li hAlt hK d (baseE0 d) (baseE0_mem_K d)⟩).val ⊓ K ≠ ⊥)
    rw [not_not]
    exact mkFrame_transverse hAlt hK d (baseE0 d) (baseE0_mem_K d)
  apply IsPathConnected.isConnected
  refine ⟨L0, hL0_mem, fun L hL => ?_⟩
  apply JoinedIn.symm
  exact join_L_to_E0 hdim hAlt hK d hE0_iso L (by simpa [U_K] using hL)

end MainProof

end OMA.P_mo_278985

theorem OMA.solution : type_of% @OMA.S_mo_278985.main := by
  intro 𝕜 V _ _ _ _ _ _ _ _ n ω hdim hAlt hNond K hK
  exact OMA.P_mo_278985.main_proof n ω hdim hAlt hNond K hK
