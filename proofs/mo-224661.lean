import OMAStatements.S_mo_224661

open FirstOrder FirstOrder.Language
open OMA.S_mo_224661

namespace OMA.Mo224661

open Module

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

def horizontal : Submodule ℝ (V × W) := (⊤ : Submodule ℝ V).prod ⊥

def vertical : Submodule ℝ (V × W) := (⊥ : Submodule ℝ V).prod ⊤

lemma mem_horizontal (x : V × W) :
    x ∈ (horizontal : Submodule ℝ (V × W)) ↔ x.2 = 0 := by
  simp [horizontal, Submodule.mem_prod]

lemma mem_vertical (x : V × W) :
    x ∈ (vertical : Submodule ℝ (V × W)) ↔ x.1 = 0 := by
  simp [vertical, Submodule.mem_prod]

lemma graph_projection (f : V →ₗ[ℝ] W) (U : Submodule ℝ V) :
    (vertical ⊓ (horizontal ⊔ (f.graph ⊓ U.prod ⊤))) =
      (⊥ : Submodule ℝ V).prod (U.map f) := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨a, ha, b, ⟨hb, hU⟩, hab⟩ := Submodule.mem_sup.mp h
    have ha' := (mem_horizontal a).1 ha
    have hb' := (f.mem_graph_iff b).1 hb
    refine ⟨(mem_vertical x).1 hx, ⟨b.1, hU.1, ?_⟩⟩
    simpa [ha', hb'] using congrArg Prod.snd hab
  · rintro ⟨hx, ⟨u, hu, he⟩⟩
    refine ⟨(mem_vertical _).2 hx, Submodule.mem_sup.mpr ?_⟩
    refine ⟨(x.1 - u, 0), (mem_horizontal _).2 rfl, (u, f u), ⟨rfl, hu, Submodule.mem_top⟩, ?_⟩
    exact Prod.ext (sub_add_cancel _ _) (by simpa using he)

lemma invariant_line_iff (T : Module.End ℝ V) (x : V) :
    (ℝ ∙ x).map T ≤ ℝ ∙ x ↔ ∃ a : ℝ, T x = a • x := by
  rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem,
    Submodule.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

lemma scalar_on_subspace (T : Module.End ℝ V) (E : Submodule ℝ V)
    (hE : E ≠ ⊥) (h : ∀ x ∈ E, ∃ a : ℝ, T x = a • x) :
    ∃ a : ℝ, E ≤ T.eigenspace a := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
  obtain ⟨a, ha⟩ := h x hx
  refine ⟨a, ?_⟩
  intro y hy
  rw [Module.End.mem_eigenspace_iff]
  by_cases hyx : y ∈ ℝ ∙ x
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyx
    rw [map_smul, ha, smul_comm]
  · obtain ⟨b, hb⟩ := h y hy
    obtain ⟨c, hc⟩ := h (x + y) (E.add_mem hx hy)
    have hsum : (b - c) • y = (c - a) • x := by
      rw [map_add, ha, hb, smul_add] at hc
      rw [sub_smul, sub_smul]
      calc
        b • y - c • y = (a • x + b • y) - (a • x + c • y) := by abel
        _ = c • x - a • x := by rw [hc]; abel
    have hbc : b = c := by
      by_contra hn
      apply hyx
      apply Submodule.mem_span_singleton.mpr
      refine ⟨(b - c)⁻¹ * (c - a), ?_⟩
      rw [mul_smul, ← hsum, inv_smul_smul₀ (sub_ne_zero.mpr hn)]
    have hca : c = a := by
      rw [hbc, sub_self, zero_smul] at hsum
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsum.symm).resolve_right hx0)
    simpa [hbc, hca] using hb

def AllEigenlines (T : Module.End ℝ V) (E : Submodule ℝ V) : Prop :=
  ∀ U : Submodule ℝ V, U ≤ E → finrank ℝ U = 1 → U.map T ≤ U

lemma allEigenlines_iff (T : Module.End ℝ V) (E : Submodule ℝ V) :
    AllEigenlines T E ↔ ∀ x ∈ E, ∃ a : ℝ, T x = a • x := by
  constructor
  · intro h x hx
    by_cases hz : x = 0
    · exact ⟨0, by simp [hz]⟩
    exact (invariant_line_iff T x).1
      (h _ ((Submodule.span_singleton_le_iff_mem x E).mpr hx) (finrank_span_singleton (K := ℝ) hz))
  · intro h U hUE hU
    have hne := (Submodule.isAtom_iff_finrank_eq_one.mpr hU).ne_bot
    obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hx := eq_span_singleton_of_mem_of_finrank_eq_one hU hxU hx0
    rw [hx]
    exact (invariant_line_iff T x).2 (h x (hUE hxU))

lemma nonzero_eigenspaces (T : Module.End ℝ V) (E : Submodule ℝ V) :
    (E ≠ ⊥ ∧ AllEigenlines T E ∧
      ∀ F, E ≤ F → AllEigenlines T F → F ≤ E) ↔
      E ≠ ⊥ ∧ ∃ a : ℝ, E = T.eigenspace a := by
  have he (a : ℝ) : AllEigenlines T (T.eigenspace a) :=
    (allEigenlines_iff _ _).2 fun _ hx => ⟨a, Module.End.mem_eigenspace_iff.mp hx⟩
  constructor
  · rintro ⟨hne, h, hmax⟩
    obtain ⟨a, ha⟩ := scalar_on_subspace T E hne ((allEigenlines_iff _ _).1 h)
    exact ⟨hne, a, le_antisymm ha (hmax _ ha (he _))⟩
  · rintro ⟨hne, a, rfl⟩
    refine ⟨hne, he _, ?_⟩
    intro F hEF hF
    obtain ⟨b, hb⟩ := scalar_on_subspace T F
      (fun heq => hne (le_bot_iff.mp (heq ▸ hEF))) ((allEigenlines_iff _ _).1 hF)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hxa := Module.End.mem_eigenspace_iff.mp hx
    have hxb := Module.End.mem_eigenspace_iff.mp (hb (hEF hx))
    have hzero : (a - b) • x = 0 := by rw [sub_smul, ← hxa, ← hxb, sub_self]
    have hab := sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hx0)
    rwa [hab]

noncomputable def objAt (p : H) (S : Submodule ℝ H) [FiniteDimensional ℝ S] : Obj :=
  ⟨AffineSubspace.mk' p S, AffineSubspace.mk'_nonempty _ _,
    by rw [AffineSubspace.direction_mk']; infer_instance⟩

noncomputable def pointObj (p : H) : Obj := objAt p ⊥

lemma pointObj_le (p : H) (A : Obj) :
    (pointObj p).1 ≤ A.1 ↔ p ∈ A.1 := by
  constructor
  · intro h
    exact h (AffineSubspace.self_mem_mk' _ _)
  · intro hp x hx
    have he := (AffineSubspace.mem_mk'.mp hx : x -ᵥ p ∈ (⊥ : Submodule ℝ H))
    rw [Submodule.mem_bot, vsub_eq_zero_iff_eq] at he
    simpa [he] using hp

lemma isPoint_iff (A : Obj) :
    (∀ B : Obj, B.1 ≤ A.1 → B = A) ↔ ∃ p, A = pointObj p := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := A.2.1
    exact ⟨p, (h _ ((pointObj_le _ _).mpr hp)).symm⟩
  · rintro ⟨p, rfl⟩ B hB
    obtain ⟨q, hq⟩ := B.2.1
    have he := (AffineSubspace.mem_mk'.mp (hB hq) : q -ᵥ p ∈ (⊥ : Submodule ℝ H))
    rw [Submodule.mem_bot, vsub_eq_zero_iff_eq] at he
    exact Subtype.ext (le_antisymm hB ((pointObj_le _ _).mpr (he ▸ hq)))

lemma objAt_direction (p : H) (S : Submodule ℝ H) [FiniteDimensional ℝ S] :
    (objAt p S).1.direction = S :=
  AffineSubspace.direction_mk' p S

lemma obj_eq_objAt (p : H) (A : Obj) (hp : p ∈ A.1) :
    letI : FiniteDimensional ℝ A.1.direction := A.2.2
    A = objAt p A.1.direction :=
  Subtype.ext (AffineSubspace.mk'_eq hp).symm

lemma direction_le_iff (p : H) (A B : Obj) (ha : p ∈ A.1) (hb : p ∈ B.1) :
    A.1.direction ≤ B.1.direction ↔ A.1 ≤ B.1 := by
  rw [← AffineSubspace.mk'_le_mk'_iff p, AffineSubspace.mk'_eq ha, AffineSubspace.mk'_eq hb]

lemma coord_li : LinearIndependent ℝ (fun i : ℕ => lp.single 2 i (1 : ℝ)) := by
  apply linearIndependent_iff'.mpr
  intro s g he i hi
  let ev : H →ₗ[ℝ] ℝ := lp.evalₗ (fun _ : ℕ => ℝ) 2 i
  have hh := congrArg ev he
  rw [map_sum, map_zero, Finset.sum_eq_single i] at hh
  · simpa [ev, lp.single_apply] using hh
  · intro j hj hji
    simp [ev, lp.single_apply, hji.symm]
  · exact fun hn => False.elim (hn hi)

lemma exists_obj_finrank (p : H) (n : ℕ) :
    ∃ A : Obj, p ∈ A.1 ∧ finrank ℝ A.1.direction = n := by
  let v : Fin n → H := fun i => lp.single 2 i.val (1 : ℝ)
  let S := Submodule.span ℝ (Set.range v)
  have hv : LinearIndependent ℝ v := coord_li.comp Fin.val Fin.val_injective
  let : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let A := objAt p S
  refine ⟨A, AffineSubspace.self_mem_mk' _ _, ?_⟩
  dsimp [A]
  rw [objAt_direction, finrank_span_eq_card hv, Fintype.card_fin]

lemma eq_finrank_of_iso (A B : Obj) (f : H ≃ᵢ H)
    (hf : f '' (A.1 : Set H) = (B.1 : Set H)) :
    finrank ℝ A.1.direction = finrank ℝ B.1.direction := by
  let e := f.toRealAffineIsometryEquiv
  have he : A.1.map e.toAffineEquiv.toAffineMap = B.1 := SetLike.coe_injective hf
  have hdir := congrArg AffineSubspace.direction he
  rw [AffineSubspace.map_direction] at hdir
  rw [← hdir]
  exact (e.toAffineEquiv.linear.finrank_map_eq _).symm

lemma ambient_iso (A B : Submodule ℝ H) [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (hr : finrank ℝ A = finrank ℝ B) :
    ∃ e : H ≃ₗᵢ[ℝ] H, A.map e.toLinearEquiv.toLinearMap = B := by
  let S := A ⊔ B
  let A' := A.comap S.subtype
  let B' := B.comap S.subtype
  have hAmap : A'.map S.subtype = A := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr le_sup_left]
  have hBmap : B'.map S.subtype = B := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr le_sup_right]
  have haf : finrank ℝ A' = finrank ℝ A := by
    rw [← hAmap]
    exact (Submodule.finrank_map_subtype_eq S _).symm
  have hbf : finrank ℝ B' = finrank ℝ B := by
    rw [← hBmap]
    exact (Submodule.finrank_map_subtype_eq S _).symm
  have h' : finrank ℝ A' = finrank ℝ B' := haf.trans (hr.trans hbf.symm)
  have hc : finrank ℝ A'ᗮ = finrank ℝ B'ᗮ := by
    have := A'.finrank_add_finrank_orthogonal
    have := B'.finrank_add_finrank_orthogonal
    omega
  let e₁ : A' ≃ₗᵢ[ℝ] B' := (stdOrthonormalBasis ℝ A').repr.trans
    (((stdOrthonormalBasis ℝ B').reindex (finCongr h'.symm)).repr.symm)
  let e₂ : A'ᗮ ≃ₗᵢ[ℝ] B'ᗮ := (stdOrthonormalBasis ℝ A'ᗮ).repr.trans
    (((stdOrthonormalBasis ℝ B'ᗮ).reindex (finCongr hc.symm)).repr.symm)
  let e₀ := A'.orthogonalDecomposition.trans
    ((e₁.withLpProdCongr 2 e₂).trans B'.orthogonalDecomposition.symm)
  let e : H ≃ₗᵢ[ℝ] H := S.orthogonalDecomposition.trans
    ((e₀.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ Sᗮ)).trans
      S.orthogonalDecomposition.symm)
  refine ⟨e, Submodule.ext fun x => ?_⟩
  have hApp (a : A') :
      e (a.val : H) = ((e₁ a).val : H) := by
    have hz : e₂ (0 : A'ᗮ) = 0 := e₂.map_zero
    simp [e, e₀, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero, hz]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [← hAmap] at ha
    obtain ⟨a', ha', rfl⟩ := Submodule.mem_map.mp ha
    rw [← hBmap]
    exact ⟨(e₁ ⟨a', ha'⟩).val, (e₁ ⟨a', ha'⟩).property, (hApp ⟨a', ha'⟩).symm⟩
  · intro hb
    rw [← hBmap] at hb
    obtain ⟨b, hb', rfl⟩ := Submodule.mem_map.mp hb
    let a := e₁.symm ⟨b, hb'⟩
    refine ⟨(a.val : H), ?_, ?_⟩
    · rw [← hAmap]
      exact ⟨a.val, a.property, rfl⟩
    · change e a.val.val = b.val
      rw [hApp a]
      simp [a]

lemma iso_of_eq_finrank (p : H) (A B : Obj) (hpA : p ∈ A.1) (hpB : p ∈ B.1)
    (hr : finrank ℝ A.1.direction = finrank ℝ B.1.direction) :
    ∃ f : H ≃ᵢ H, f p = p ∧ f '' (A.1 : Set H) = (B.1 : Set H) := by
  let : FiniteDimensional ℝ A.1.direction := A.2.2
  let : FiniteDimensional ℝ B.1.direction := B.2.2
  obtain ⟨e, he⟩ := ambient_iso A.1.direction B.1.direction hr
  let t : H ≃ᵃⁱ[ℝ] H := AffineIsometryEquiv.vaddConst ℝ p
  let f := t.symm.trans (e.toAffineIsometryEquiv.trans t)
  have hfp : f p = p := by simp [f, t]
  refine ⟨f.toIsometryEquiv, hfp, ?_⟩
  change ((A.1.map f.toAffineEquiv.toAffineMap : AffineSubspace ℝ H) : Set H) = B.1
  have hfl : f.toAffineEquiv.toAffineMap.linear = e.toLinearEquiv.toLinearMap := by
    ext x
    rfl
  have hfp' : f.toAffineEquiv.toAffineMap p = p := hfp
  have hm := AffineSubspace.map_mk' p A.1.direction (f := f.toAffineEquiv.toAffineMap)
  rw [AffineSubspace.mk'_eq hpA, hfp', hfl, he, AffineSubspace.mk'_eq hpB] at hm
  exact congrArg (fun S : AffineSubspace ℝ H => (S : Set H)) hm


abbrev F (n : ℕ) := L.BoundedFormula Empty n

abbrev Holds {n : ℕ} (f : F n) (v : Fin n → Obj) := f.Realize Empty.elim v

def atVars {k n : ℕ} (f : F k) (v : Fin k → Fin n) : F n :=
  BoundedFormula.relabel (fun x => Sum.inr (v (Sum.elim Empty.elim id x))) f.toFormula

@[simp] lemma holds_atVars {k n : ℕ} (f : F k) (u : Fin k → Fin n) (v : Fin n → Obj) :
    Holds (atVars f u) v ↔ Holds f (v ∘ u) := by
  unfold Holds atVars
  have h := BoundedFormula.realize_relabel (φ := f.toFormula)
    (g := fun x => Sum.inr (u (Sum.elim Empty.elim id x)))
    (v := (Empty.elim : Empty → Obj)) (xs := v)
  refine h.trans ?_
  have hv : (v ∘ Fin.natAdd n : Fin 0 → Obj) = default := Subsingleton.elim _ _
  rw [hv]
  change Formula.Realize f.toFormula _ ↔ _
  rw [BoundedFormula.realize_toFormula]
  have hempty : ((Sum.elim (Empty.elim : Empty → Obj) (v ∘ Fin.castAdd 0) ∘
      fun x => Sum.inr (u (Sum.elim Empty.elim id x))) ∘ Sum.inl) = Empty.elim :=
    funext fun x => x.elim
  rw [hempty]
  rfl

def varTerm {n : ℕ} (i : Fin n) : L.Term (Empty ⊕ Fin n) := .var (.inr i)

def eqF {n : ℕ} (i j : Fin n) : F n := (varTerm i).bdEqual (varTerm j)

def subF {n : ℕ} (i j : Fin n) : F n :=
  BoundedFormula.rel Rel.sub ![varTerm i, varTerm j]

def isoF {n : ℕ} (i j k : Fin n) : F n :=
  BoundedFormula.rel Rel.iso ![varTerm i, varTerm j, varTerm k]

@[simp] lemma holds_eqF {n : ℕ} (i j : Fin n) (v : Fin n → Obj) :
    Holds (eqF i j) v ↔ v i = v j := Iff.rfl

@[simp] lemma holds_subF {n : ℕ} (i j : Fin n) (v : Fin n → Obj) :
    Holds (subF i j) v ↔ (v i).1 ≤ (v j).1 := Iff.rfl

def IsometricAbout (A B P : Obj) : Prop :=
  ∃ f : H ≃ᵢ H, (∀ p ∈ P.1, f p = p) ∧ f '' (A.1 : Set H) = B.1

@[simp] lemma holds_isoF {n : ℕ} (i j k : Fin n) (v : Fin n → Obj) :
    Holds (isoF i j k) v ↔ IsometricAbout (v i) (v j) (v k) := Iff.rfl

def pointF : F 1 := ( (subF 1 0).imp (eqF 1 0) : F 2).all

@[simp] lemma holds_pointF (A : Obj) :
    Holds pointF ![A] ↔ ∃ p, A = pointObj p := by
  simpa only [pointF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    holds_eqF, holds_subF, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty, Matrix.cons_val]
    using isPoint_iff A

def atomF : F 2 :=
  ((subF 0 1 ⊓ (eqF 0 1).not) ⊓
    ((subF 0 2 ⊓ subF 2 1).imp (eqF 2 0 ⊔ eqF 2 1) : F 3).all)

def infF : F 4 :=
  (subF 0 3 ⊓ subF 3 1 ⊓ subF 3 2) ⊓
    ((subF 0 4 ⊓ subF 4 1 ⊓ subF 4 2).imp (subF 4 3) : F 5).all

def supF : F 4 :=
  (subF 0 1 ⊓ subF 0 2 ⊓ subF 1 3 ⊓ subF 2 3) ⊓
    ((subF 1 4 ⊓ subF 2 4).imp (subF 3 4) : F 5).all

noncomputable abbrev dim (A : Obj) := finrank ℝ A.1.direction

abbrev Over (p : H) := {A : Obj // p ∈ A.1}

abbrev FinSub := {S : Submodule ℝ H // FiniteDimensional ℝ S}

lemma bot_of_dim_zero (A : Obj) (h : dim A = 0) :
    A.1.direction = ⊥ := by
  let := A.2.2
  exact Submodule.finrank_eq_zero.mp h

lemma objAt_le_objAt (p : H) (A B : Submodule ℝ H)
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] :
    (objAt p A).1 ≤ (objAt p B).1 ↔ A ≤ B :=
  AffineSubspace.mk'_le_mk'_iff p

lemma dim_objAt (p : H) (A : Submodule ℝ H) [FiniteDimensional ℝ A] :
    dim (objAt p A) = finrank ℝ A := by
  rw [dim, objAt_direction]

lemma pointObj_eq_iff (p q : H) : pointObj p = pointObj q ↔ p = q := by
  constructor
  · intro h
    have hm : p ∈ (pointObj q).1 := h ▸ AffineSubspace.self_mem_mk' _ _
    exact vsub_eq_zero_iff_eq.mp (Submodule.mem_bot ℝ |>.mp (AffineSubspace.mem_mk'.mp hm))
  · rintro rfl
    rfl

lemma pointObj_dim (p : H) : dim (pointObj p) = 0 := by
  rw [pointObj, dim_objAt, finrank_bot]

lemma dim_iso_iff (p : H) (A B : Obj) (ha : p ∈ A.1) (hb : p ∈ B.1) :
    IsometricAbout A B (pointObj p) ↔ dim A = dim B := by
  unfold IsometricAbout
  constructor
  · rintro ⟨f, _, hf⟩
    exact eq_finrank_of_iso _ _ f hf
  · intro h
    obtain ⟨f, hfix, hf⟩ := iso_of_eq_finrank p A B ha hb h
    exact ⟨f, fun q hq => by
      have h := (AffineSubspace.mem_mk'.mp hq : q -ᵥ p ∈ (⊥ : Submodule ℝ H))
      rw [Submodule.mem_bot, vsub_eq_zero_iff_eq] at h
      simpa [h] using hfix, hf⟩

lemma holds_atomF (p : H) (A : Obj) :
    Holds atomF ![pointObj p, A] ↔ p ∈ A.1 ∧ dim A = 1 := by
  simp only [atomF, BoundedFormula.realize_inf, holds_subF, holds_eqF, BoundedFormula.realize_not,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    Fin.snoc_castSucc, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
    show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
    show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last, Matrix.cons_val_zero,
    Matrix.cons_val_one, pointObj_le]
  constructor
  · rintro ⟨⟨hp, hne⟩, h⟩
    refine ⟨hp, Submodule.isAtom_iff_finrank_eq_one.mp ⟨?_, ?_⟩⟩
    · exact fun he => hne (by simpa [he, pointObj] using (obj_eq_objAt _ _ hp).symm)
    · intro S hS
      have := A.2.2
      have := Submodule.finiteDimensional_of_le hS.le
      let B := objAt p S
      have hB : p ∈ B.1 := AffineSubspace.self_mem_mk' _ _
      have hBA : B.1 ≤ A.1 := (direction_le_iff _ _ _ hB hp).mp (by simpa [B, objAt_direction] using hS.le)
      rcases h B ⟨hB, hBA⟩ with hb | hb
      · simpa [B, objAt_direction, pointObj] using congrArg (fun a : Obj => a.1.direction) hb
      · have he : S = A.1.direction := by
          simpa [B, objAt_direction] using congrArg (fun a : Obj => a.1.direction) hb
        exact (hS.ne he).elim
  · rintro ⟨hp, hr⟩
    have h := Submodule.isAtom_iff_finrank_eq_one.mpr hr
    refine ⟨⟨hp, fun he => ?_⟩, ?_⟩
    · rw [← he, pointObj_dim] at hr
      omega
    · rintro B ⟨hb, hba⟩
      have hs := (direction_le_iff _ _ _ hb hp).mpr hba
      rcases hs.eq_or_lt with he | hl
      · right
        exact Subtype.ext (le_antisymm hba ((direction_le_iff _ _ _ hp hb).mp he.ge))
      · left
        simpa [h.2 _ hl, pointObj] using obj_eq_objAt p B hb


@[simp] lemma comp_vecCons {α β : Type*} {n : ℕ} (f : α → β) (a : α) (as : Fin n → α) :
    f ∘ Matrix.vecCons a as = Matrix.vecCons (f a) (f ∘ as) := by
  funext i
  exact Fin.cases rfl (fun i => by simp) i

@[simp] lemma comp_vecEmpty {α β : Type*} (f : α → β) :
    f ∘ (![] : Fin 0 → α) = ![] := by
  funext i
  exact i.elim0

lemma point_le_objAt (p : H) (S : Submodule ℝ H) [FiniteDimensional ℝ S] :
    (pointObj p).1 ≤ (objAt p S).1 :=
  (pointObj_le _ _).mpr (AffineSubspace.self_mem_mk' _ _)

lemma finrank_exists_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Submodule ℝ V} (n : ℕ) (hn : n ≤ finrank ℝ S) :
    ∃ U : Submodule ℝ V, U ≤ S ∧ FiniteDimensional ℝ U ∧ finrank ℝ U = n := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hn
  let w : Fin n → V := S.subtype ∘ v
  have hw : LinearIndependent ℝ w := hv.map' _ (LinearMap.ker_eq_bot.mpr S.injective_subtype)
  refine ⟨Submodule.span ℝ (Set.range w), Submodule.span_le.mpr ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (v i).property
  · exact FiniteDimensional.span_of_finite _ (Set.finite_range w)
  · rw [finrank_span_eq_card hw, Fintype.card_fin]

lemma holds_infF (p : H) (A B C : Obj) (ha : p ∈ A.1) (hb : p ∈ B.1) (hc : p ∈ C.1) :
    Holds infF ![pointObj p, A, B, C] ↔ C.1.direction = A.1.direction ⊓ B.1.direction := by
  let : FiniteDimensional ℝ A.1.direction := A.2.2
  let : FiniteDimensional ℝ (A.1.direction ⊓ B.1.direction : Submodule ℝ H) :=
    Submodule.finiteDimensional_of_le inf_le_left
  simp only [infF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty, holds_subF]
  change (((pointObj p).1 ≤ C.1 ∧ C.1 ≤ A.1) ∧ C.1 ≤ B.1) ∧
    (∀ W : Obj, (((pointObj p).1 ≤ W.1 ∧ W.1 ≤ A.1) ∧ W.1 ≤ B.1) → W.1 ≤ C.1) ↔ _
  simp only [pointObj_le, hc, true_and, ← direction_le_iff p C A hc ha,
    ← direction_le_iff p C B hc hb]
  constructor
  · rintro ⟨⟨hCA, hCB⟩, h⟩
    let W := objAt p (A.1.direction ⊓ B.1.direction)
    have hw : p ∈ W.1 := AffineSubspace.self_mem_mk' _ _
    have hWA : W.1 ≤ A.1 := (direction_le_iff p W A hw ha).mp (by simp [W, objAt_direction])
    have hWB : W.1 ≤ B.1 := (direction_le_iff p W B hw hb).mp (by simp [W, objAt_direction])
    refine le_antisymm (le_inf hCA hCB) ?_
    simpa [W, objAt_direction] using (direction_le_iff p W C hw hc).mpr (h W ⟨⟨hw, hWA⟩, hWB⟩)
  · intro h
    refine ⟨⟨h.le.trans inf_le_left, h.le.trans inf_le_right⟩, ?_⟩
    rintro W ⟨⟨hw, hWA⟩, hWB⟩
    apply (direction_le_iff p W C hw hc).mp
    rw [h]
    exact le_inf ((direction_le_iff p W A hw ha).mpr hWA) ((direction_le_iff p W B hw hb).mpr hWB)

lemma holds_supF (p : H) (A B C : Obj) (ha : p ∈ A.1) (hb : p ∈ B.1) (hc : p ∈ C.1) :
    Holds supF ![pointObj p, A, B, C] ↔ C.1.direction = A.1.direction ⊔ B.1.direction := by
  let : FiniteDimensional ℝ A.1.direction := A.2.2
  let : FiniteDimensional ℝ B.1.direction := B.2.2
  simp only [supF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty, holds_subF]
  change ((((pointObj p).1 ≤ A.1 ∧ (pointObj p).1 ≤ B.1) ∧ A.1 ≤ C.1) ∧ B.1 ≤ C.1) ∧
    (∀ W : Obj, (A.1 ≤ W.1 ∧ B.1 ≤ W.1) → C.1 ≤ W.1) ↔ _
  simp only [pointObj_le, ha, hb, true_and, ← direction_le_iff p A C ha hc,
    ← direction_le_iff p B C hb hc]
  constructor
  · rintro ⟨⟨hAC, hBC⟩, h⟩
    let W := objAt p (A.1.direction ⊔ B.1.direction)
    have hw : p ∈ W.1 := AffineSubspace.self_mem_mk' _ _
    have hAW : A.1 ≤ W.1 := (direction_le_iff p A W ha hw).mp (by simp [W, objAt_direction])
    have hBW : B.1 ≤ W.1 := (direction_le_iff p B W hb hw).mp (by simp [W, objAt_direction])
    refine le_antisymm ?_ (sup_le hAC hBC)
    simpa [W, objAt_direction] using (direction_le_iff p C W hc hw).mpr (h W ⟨hAW, hBW⟩)
  · intro h
    refine ⟨⟨le_sup_left.trans h.ge, le_sup_right.trans h.ge⟩, ?_⟩
    rintro W ⟨hAW, hBW⟩
    have hw := hAW ha
    apply (direction_le_iff p C W hc hw).mp
    rw [h]
    exact sup_le ((direction_le_iff p A W ha hw).mpr hAW) ((direction_le_iff p B W hb hw).mpr hBW)

lemma le_finrank_iff (p : H) (A B : Obj) (hb : p ∈ B.1) :
    (∃ Q : Obj, p ∈ Q.1 ∧ Q.1 ≤ B.1 ∧ dim Q = dim A) ↔ dim A ≤ dim B := by
  let : FiniteDimensional ℝ B.1.direction := B.2.2
  constructor
  · rintro ⟨Q, hq, hQB, hdim⟩
    rw [← hdim]
    exact Submodule.finrank_mono ((direction_le_iff p Q B hq hb).mpr hQB)
  · intro h
    obtain ⟨S, hS, hfin, hr⟩ := finrank_exists_le (dim A) h
    let Q := objAt p S
    have hq : p ∈ Q.1 := AffineSubspace.self_mem_mk' _ _
    exact ⟨Q, hq, (direction_le_iff p Q B hq hb).mp (by simpa [Q, objAt_direction] using hS),
      (dim_objAt _ _).trans hr⟩

def zeroF : F 2 := eqF 0 1

def dimEqF : F 3 := isoF 1 2 0

def leF : F 3 :=
  ((subF 0 3 ⊓ subF 3 2 ⊓ isoF 1 3 0) : F 4).ex

def addF : F 4 :=
  ((subF 0 4 ⊓ subF 0 5 ⊓ isoF 1 4 0 ⊓ isoF 2 5 0 ⊓
    atVars infF ![0,4,5,0] ⊓ atVars supF ![0,4,5,3]) : F 6).ex.ex

def succF : F 3 :=
  ((atVars atomF ![0,3] ⊓ atVars addF ![0,1,3,2]) : F 4).ex

lemma zero_iff (p : H) (A : Obj) (ha : p ∈ A.1) :
    pointObj p = A ↔ dim A = 0 := by
  constructor
  · rintro rfl
    exact pointObj_dim _
  · intro h
    simpa [pointObj, bot_of_dim_zero A h] using (obj_eq_objAt _ _ ha).symm

lemma holds_dimEqF (p : H) (A B : Obj) (ha : p ∈ A.1) (hb : p ∈ B.1) :
    Holds dimEqF ![pointObj p, A, B] ↔ dim A = dim B := (holds_isoF ..).trans (dim_iso_iff p A B ha hb)

lemma holds_leF (p : H) (A B : Obj) (ha : p ∈ A.1) (hb : p ∈ B.1) :
    Holds leF ![pointObj p, A, B] ↔ dim A ≤ dim B := by
  simp only [leF, BoundedFormula.realize_ex, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
    BoundedFormula.realize_inf, holds_subF, holds_isoF]
  change (∃ Q : Obj, ((pointObj p).1 ≤ Q.1 ∧ Q.1 ≤ B.1) ∧ IsometricAbout A Q (pointObj p)) ↔ _
  rw [← le_finrank_iff p A B hb]
  simp only [pointObj_le]
  exact exists_congr fun Q => by
    by_cases hq : p ∈ Q.1
    · simp [hq, dim_iso_iff p A Q ha hq, eq_comm]
    · simp [hq]

lemma holds_addF (p : H) (A B C : Obj) (ha : p ∈ A.1) (hb : p ∈ B.1) (hc : p ∈ C.1) :
    Holds addF ![pointObj p, A, B, C] ↔ dim C = dim A + dim B := by
  simp only [addF, BoundedFormula.realize_ex, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
    BoundedFormula.realize_inf, holds_subF, holds_isoF, holds_atVars, comp_vecCons, comp_vecEmpty]
  change (∃ U V : Obj, (((((pointObj p).1 ≤ U.1 ∧ (pointObj p).1 ≤ V.1) ∧
    IsometricAbout A U (pointObj p)) ∧ IsometricAbout B V (pointObj p)) ∧
    Holds infF ![pointObj p,U,V,pointObj p]) ∧ Holds supF ![pointObj p,U,V,C]) ↔ _
  simp only [pointObj_le]
  constructor
  · rintro ⟨U, V, ⟨⟨⟨⟨hu, hv⟩, hA⟩, hB⟩, hi⟩, hs⟩
    have hi' := (holds_infF p U V (pointObj p) hu hv (AffineSubspace.self_mem_mk' _ _)).mp hi
    have hs' := (holds_supF p U V C hu hv hc).mp hs
    let : FiniteDimensional ℝ U.1.direction := U.2.2
    let : FiniteDimensional ℝ V.1.direction := V.2.2
    have hr := U.1.direction.finrank_sup_add_finrank_inf_eq V.1.direction
    rw [← hi', pointObj, objAt_direction, finrank_bot, add_zero, ← hs'] at hr
    calc
      dim C = dim U + dim V := hr
      _ = dim A + dim B := congrArg₂ (· + ·)
        ((dim_iso_iff p A U ha hu).mp hA).symm ((dim_iso_iff p B V hb hv).mp hB).symm
  · intro h
    let S := C.1.direction
    let : FiniteDimensional ℝ S := C.2.2
    obtain ⟨U, hUS, hfin, hrU⟩ := finrank_exists_le (dim A) (show dim A ≤ finrank ℝ S by
      change dim A ≤ dim C
      omega)
    let V := S ⊓ Uᗮ
    have hVS : V ≤ S := inf_le_left
    let : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le hVS
    have hi : U ⊓ V = ⊥ :=
      ((Submodule.orthogonal_disjoint U).mono_right inf_le_right).eq_bot
    have hs : U ⊔ V = S := by
      rw [show V = Uᗮ ⊓ S from inf_comm _ _, ← sup_inf_assoc_of_le Uᗮ hUS,
        U.sup_orthogonal_of_hasOrthogonalProjection, top_inf_eq]
    have hrV : finrank ℝ V = dim B := by
      have hh := U.finrank_sup_add_finrank_inf_eq V
      rw [hi, finrank_bot, add_zero, hs, hrU] at hh
      change dim C = _ at hh
      omega
    let X := objAt p U
    let Y := objAt p V
    have hx : p ∈ X.1 := AffineSubspace.self_mem_mk' _ _
    have hy : p ∈ Y.1 := AffineSubspace.self_mem_mk' _ _
    refine ⟨X, Y, ⟨⟨⟨⟨hx, hy⟩, (dim_iso_iff p A X ha hx).mpr ?_⟩,
      (dim_iso_iff p B Y hb hy).mpr ?_⟩,
      (holds_infF p X Y (pointObj p) hx hy (AffineSubspace.self_mem_mk' _ _)).mpr ?_⟩,
      (holds_supF p X Y C hx hy hc).mpr ?_⟩
    · simp [X, dim_objAt, hrU]
    · simp [Y, dim_objAt, hrV]
    · simp [X, Y, pointObj, objAt_direction, hi]
    · simpa [X, Y, objAt_direction] using hs.symm

lemma holds_succF (p : H) (A B : Obj) (ha : p ∈ A.1) (hb : p ∈ B.1) :
    Holds succF ![pointObj p, A, B] ↔ dim B = dim A + 1 := by
  simp only [succF, BoundedFormula.realize_ex, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
    BoundedFormula.realize_inf, holds_atVars, comp_vecCons, comp_vecEmpty]
  change (∃ X : Obj, Holds atomF ![pointObj p, X] ∧ Holds addF ![pointObj p,A,X,B]) ↔ _
  constructor
  · rintro ⟨X, hX, hAB⟩
    obtain ⟨hx, hx1⟩ := (holds_atomF p X).mp hX
    rw [(holds_addF p A X B ha hx hb).mp hAB, hx1]
  · intro h
    obtain ⟨X, hx, hx1⟩ := exists_obj_finrank p 1
    change dim X = 1 at hx1
    exact ⟨X, (holds_atomF p X).mpr ⟨hx, hx1⟩, (holds_addF p A X B ha hx hb).mpr (by rw [hx1]; exact h)⟩


section TableGeometry

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def along (P : Submodule ℝ V) : Submodule ℝ (V × V) := P.prod ⊥

lemma along_le {P Q : Submodule ℝ V} : along P ≤ along Q ↔ P ≤ Q := by
  constructor
  · intro h x hx
    exact (h (show (x, (0 : V)) ∈ along P from ⟨hx, Submodule.zero_mem _⟩)).1
  · exact fun h x hx => ⟨h hx.1, hx.2⟩

lemma along_bot : along (⊥ : Submodule ℝ V) = ⊥ := Submodule.prod_bot

lemma exists_along {P : Submodule ℝ (V × V)} (hP : P ≤ horizontal) :
    ∃ Q : Submodule ℝ V, along Q = P := by
  refine ⟨P.comap (LinearMap.inl ℝ V V), ?_⟩
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, hy⟩
    have hy' : y = 0 := (Submodule.mem_bot ℝ).mp hy
    subst y
    exact hx
  · intro h
    have hy : y = 0 := (mem_horizontal _).mp (hP h)
    subst y
    exact ⟨h, Submodule.zero_mem _⟩

lemma along_eq_map (P : Submodule ℝ V) : along P = P.map (LinearMap.inl ℝ V V) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, hy⟩
    have hy' : y = 0 := (Submodule.mem_bot ℝ).mp hy
    subst y
    exact ⟨x, hx, rfl⟩
  · rintro ⟨z, hz, he⟩
    cases he.symm
    exact ⟨hz, Submodule.zero_mem _⟩

lemma along_rank (P : Submodule ℝ V) : finrank ℝ (along P) = finrank ℝ P := by
  rw [along_eq_map]
  have h := (LinearEquiv.ofInjective ((LinearMap.inl ℝ V V).comp P.subtype)
    (LinearMap.inl_injective.comp P.injective_subtype)).finrank_eq.symm
  rwa [LinearMap.range_comp, Submodule.range_subtype] at h

lemma along_inf (P Q : Submodule ℝ V) : along P ⊓ along Q = along (P ⊓ Q) := by
  ext x
  change ((x.1 ∈ P ∧ x.2 = 0) ∧ (x.1 ∈ Q ∧ x.2 = 0)) ↔ (x.1 ∈ P ∧ x.1 ∈ Q) ∧ x.2 = 0
  tauto

def LineCondition {M : Type*} [AddCommGroup M] [Module ℝ M]
    (X Y G D A : Submodule ℝ M) : Prop :=
  (A ⊔ Y) ⊓ G ≤ X ⊔ ((A ⊔ Y) ⊓ D)

def GoodSpace {M : Type*} [AddCommGroup M] [Module ℝ M]
    (X Y G D E : Submodule ℝ M) : Prop :=
  E ≤ X ∧ ∀ A : Submodule ℝ M, A ≤ E → finrank ℝ A = 1 → LineCondition X Y G D A

def Block {M : Type*} [AddCommGroup M] [Module ℝ M]
    (X Y G D E : Submodule ℝ M) : Prop :=
  E ≠ ⊥ ∧ GoodSpace X Y G D E ∧
    ∀ B : Submodule ℝ M, E ≤ B → GoodSpace X Y G D B → B ≤ E

lemma lineCondition_iff (T : Module.End ℝ V) (P : Submodule ℝ V) :
    LineCondition horizontal vertical T.graph (LinearMap.id : V →ₗ[ℝ] V).graph (along P) ↔
      P.map T ≤ P := by
  have hsup : along P ⊔ (vertical : Submodule ℝ (V × V)) = P.prod ⊤ := by
    ext ⟨x,y⟩
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨⟨a,b⟩, ha, ⟨c,d⟩, hc, he⟩
      have hc0 : c = 0 := (mem_vertical (c,d)).mp hc
      have h := congrArg Prod.fst he
      change a + c = x at h
      rw [hc0, add_zero] at h
      exact ⟨h ▸ ha.1, Submodule.mem_top⟩
    · rintro ⟨hx, _⟩
      exact ⟨(x,0), ⟨hx, Submodule.zero_mem _⟩, (0,y), (mem_vertical _).mpr rfl,
        Prod.ext (add_zero _) (zero_add _)⟩
  have hdiag : (horizontal : Submodule ℝ (V × V)) ⊔
      (P.prod ⊤ ⊓ (LinearMap.id : V →ₗ[ℝ] V).graph) = (⊤ : Submodule ℝ V).prod P := by
    ext ⟨x,y⟩
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨⟨a,b⟩, ha, ⟨c,d⟩, hc, he⟩
      have hb : b = 0 := (mem_horizontal (a,b)).mp ha
      have hd : d = c := hc.2
      have h := congrArg Prod.snd he
      change b + d = y at h
      rw [hb, zero_add, hd] at h
      exact ⟨Submodule.mem_top, h ▸ hc.1.1⟩
    · rintro ⟨_, hy⟩
      exact ⟨(x-y,0), (mem_horizontal _).mpr rfl, (y,y), ⟨⟨hy, Submodule.mem_top⟩, rfl⟩,
        Prod.ext (sub_add_cancel _ _) (zero_add _)⟩
  unfold LineCondition
  rw [hsup, hdiag, Submodule.map_le_iff_le_comap]
  exact ⟨fun h x hx => (h (show (x,T x) ∈ P.prod ⊤ ⊓ T.graph from
    ⟨⟨hx, Submodule.mem_top⟩, rfl⟩)).2, fun h ⟨x,y⟩ ⟨hx,hy⟩ =>
      ⟨Submodule.mem_top, (T.mem_graph_iff _ |>.mp hy).symm ▸ h hx.1⟩⟩

lemma good_along_iff (T : Module.End ℝ V) (P : Submodule ℝ V) :
    GoodSpace horizontal vertical T.graph (LinearMap.id : V →ₗ[ℝ] V).graph (along P) ↔
      AllEigenlines T P := by
  constructor
  · intro h A hA hr
    exact (lineCondition_iff T A).mp (h.2 _ (along_le.mpr hA) ((along_rank A).trans hr))
  · intro h
    have hp : along P ≤ horizontal := along_le.mpr le_top
    refine ⟨hp, ?_⟩
    intro A hA hr
    obtain ⟨Q, rfl⟩ := exists_along (hA.trans hp)
    rw [lineCondition_iff]
    exact h _ (along_le.mp hA) ((along_rank Q).symm.trans hr)

lemma block_along_iff (T : Module.End ℝ V) (P : Submodule ℝ V) :
    Block horizontal vertical T.graph (LinearMap.id : V →ₗ[ℝ] V).graph (along P) ↔
      P ≠ ⊥ ∧ ∃ c, P = T.eigenspace c := by
  rw [← nonzero_eigenspaces T P, Block, good_along_iff, ← along_bot (V := V)]
  have he : along P = along (⊥ : Submodule ℝ V) ↔ P = ⊥ :=
    ⟨fun h => le_bot_iff.mp (along_le.mp h.le), congrArg along⟩
  rw [show (along P ≠ along (⊥ : Submodule ℝ V)) ↔ P ≠ ⊥ from not_congr he]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h Q hQ hg
    exact along_le.mp (h _ (along_le.mpr hQ) ((good_along_iff T Q).mpr hg))
  · intro h Q hQ hg
    obtain ⟨R, rfl⟩ := exists_along hg.1
    exact along_le.mpr (h _ (along_le.mp hQ) ((good_along_iff T R).mp hg))

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

lemma map_rank (e : M →ₗ[ℝ] N) (he : Function.Injective e) (A : Submodule ℝ M) :
    finrank ℝ (A.map e) = finrank ℝ A := by
  have h := (LinearEquiv.ofInjective (e.comp A.subtype) (he.comp A.injective_subtype)).finrank_eq
  rwa [LinearMap.range_comp, Submodule.range_subtype, eq_comm] at h

lemma exists_map_of_le (e : M →ₗ[ℝ] N) {A : Submodule ℝ N} {X : Submodule ℝ M}
    (h : A ≤ X.map e) : ∃ U : Submodule ℝ M, U.map e = A :=
  ⟨A.comap e, by
    rw [Submodule.map_comap_eq, inf_eq_right.mpr]
    intro a ha
    obtain ⟨b, _, rfl⟩ := h ha
    exact LinearMap.mem_range_self _ _⟩

lemma lineCondition_map (e : M →ₗ[ℝ] N) (he : Function.Injective e)
    (X Y G D A : Submodule ℝ M) :
    LineCondition (X.map e) (Y.map e) (G.map e) (D.map e) (A.map e) ↔
      LineCondition X Y G D A := by
  unfold LineCondition
  simp only [← Submodule.map_sup, ← Submodule.map_inf e he, Submodule.map_le_map_iff_of_injective he]

lemma goodSpace_map (e : M →ₗ[ℝ] N) (he : Function.Injective e)
    (X Y G D E : Submodule ℝ M) :
    GoodSpace (X.map e) (Y.map e) (G.map e) (D.map e) (E.map e) ↔
      GoodSpace X Y G D E := by
  rw [GoodSpace, GoodSpace, Submodule.map_le_map_iff_of_injective he]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h A hA hr
    apply (lineCondition_map e he _ _ _ _ _).mp
    exact h _ ((Submodule.map_le_map_iff_of_injective he _ _).mpr hA) ((map_rank e he A).trans hr)
  · intro h A hA hr
    obtain ⟨B, rfl⟩ := exists_map_of_le e hA
    apply (lineCondition_map e he _ _ _ _ _).mpr
    exact h _ ((Submodule.map_le_map_iff_of_injective he _ _).mp hA) ((map_rank e he B).symm.trans hr)

lemma block_map (e : M →ₗ[ℝ] N) (he : Function.Injective e)
    (X Y G D E : Submodule ℝ M) :
    Block (X.map e) (Y.map e) (G.map e) (D.map e) (E.map e) ↔ Block X Y G D E := by
  have hb : (E.map e ≠ ⊥) ↔ E ≠ ⊥ := by
    rw [← Submodule.map_bot (f := e)]
    exact not_congr (Submodule.map_injective_of_injective he).eq_iff
  simp only [Block, hb, goodSpace_map e he]
  have hl := Submodule.map_le_map_iff_of_injective he
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h A hA hg
    exact (hl _ _).mp (h _ ((hl _ _).mpr hA) ((goodSpace_map e he ..).mpr hg))
  · intro h A hA hg
    obtain ⟨B, rfl⟩ := exists_map_of_le e hg.1
    exact (hl _ _).mpr (h _ ((hl _ _).mp hA) ((goodSpace_map e he ..).mp hg))

lemma embed_in_H (M : Type) [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] :
    ∃ e : M →ₗ[ℝ] H, Function.Injective e := by
  let b := Module.finBasis ℝ M
  let v : Fin (finrank ℝ M) → H := fun i => lp.single 2 i.val (1 : ℝ)
  let f := (coord_li.comp Fin.val Fin.val_injective : LinearIndependent ℝ v)
  exact ⟨(Finsupp.linearCombination ℝ v).comp b.repr.toLinearMap,
    f.finsuppLinearCombination_injective.comp b.repr.injective⟩

section Rows

variable {ι : Type} [DecidableEq ι] {R : ι → Type}
  [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)]

def scaleRows (c : ι → ℝ) : Module.End ℝ (∀ i, R i) where
  toFun x i := c i • x i
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' _ _ := funext fun _ => smul_comm _ _ _

def rowSpace (i : ι) : Submodule ℝ (∀ i, R i) :=
  LinearMap.range (LinearMap.single ℝ R i)

lemma mem_rowSpace (i : ι) (x : ∀ i, R i) :
    x ∈ rowSpace i ↔ ∀ k, k ≠ i → x k = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ k hk
    simp [LinearMap.single_apply, Pi.single_eq_of_ne hk]
  · intro h
    refine ⟨x i, ?_⟩
    funext k
    by_cases hk : k = i
    · subst k
      simp [LinearMap.single_apply]
    · simp [LinearMap.single_apply, Pi.single_eq_of_ne hk, h k hk]

lemma eigenspace_scaleRows (c : ι → ℝ) (hc : Function.Injective c) (i : ι) :
    (scaleRows (R := R) c).eigenspace (c i) = rowSpace i := by
  ext x
  rw [mem_rowSpace, Module.End.mem_eigenspace_iff]
  constructor
  · intro h k hk
    have hh : c k • x k = c i • x k := congrFun h k
    have hz : (c k - c i) • x k = 0 := by rw [sub_smul, hh, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hc.ne hk))
  · intro h
    funext k
    change c k • x k = c i • x k
    by_cases hk : k = i
    · subst k
      rfl
    · simp [h k hk]

omit [DecidableEq ι] in
lemma eigenspace_scaleRows_eq_bot (c : ι → ℝ) (a : ℝ) (ha : a ∉ Set.range c) :
    (scaleRows (R := R) c).eigenspace a = ⊥ := by
  refine le_antisymm (fun x hx => (Submodule.mem_bot ℝ).mpr ?_) bot_le
  rw [Module.End.mem_eigenspace_iff] at hx
  funext k
  have hh : c k • x k = a • x k := congrFun hx k
  have hz : (c k - a) • x k = 0 := by rw [sub_smul, hh, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr fun h => ha ⟨k, h⟩)

lemma row_inf_pi (Q : ∀ i, Submodule ℝ (R i)) (i : ι) :
    rowSpace (R := R) i ⊓ Submodule.pi Set.univ Q = (Q i).map (LinearMap.single ℝ R i) := by
  ext x
  constructor
  · rintro ⟨⟨y, rfl⟩, hy⟩
    refine ⟨y, ?_, rfl⟩
    simpa [LinearMap.single_apply] using (Submodule.mem_pi.mp hy i (Set.mem_univ _))
  · rintro ⟨y, hy, rfl⟩
    refine ⟨LinearMap.mem_range_self _ _, Submodule.mem_pi.mpr ?_⟩
    intro k _
    by_cases hk : k = i
    · subst k
      simpa [LinearMap.single_apply] using hy
    · simp [LinearMap.single_apply, Pi.single_eq_of_ne hk]

end Rows

end TableGeometry


set_option maxHeartbeats 1500000 in
/-- Each eigenspace records an index and its value by two intersection dimensions. -/
lemma table_submodules (k : ℕ) (s : Fin k → ℕ) :
    ∃ (X Y G D U W : FinSub), ∀ (i a : ℕ),
      (∃ E : Submodule ℝ H, Block X.val Y.val G.val D.val E ∧
        finrank ℝ (E ⊓ U.val : Submodule ℝ H) = i + 1 ∧
        finrank ℝ (E ⊓ W.val : Submodule ℝ H) = a) ↔
      ∃ j : Fin k, i = j.val ∧ a = s j := by
  let R (j : Fin k) := (Fin (j.val + 1) → ℝ) × (Fin (s j) → ℝ)
  let V := ∀ j : Fin k, R j
  let c (j : Fin k) : ℝ := j.val
  have hc : Function.Injective c := fun j l h => Fin.ext (Nat.cast_injective h)
  let T : Module.End ℝ V := scaleRows c
  obtain ⟨e, he⟩ := embed_in_H (V × V)
  let X : Submodule ℝ (V × V) := horizontal
  let Y : Submodule ℝ (V × V) := vertical
  let G := T.graph
  let D := (LinearMap.id : V →ₗ[ℝ] V).graph
  let u (j : Fin k) : Submodule ℝ (R j) := horizontal
  let w (j : Fin k) : Submodule ℝ (R j) := vertical
  let U := along (Submodule.pi Set.univ u)
  let W := along (Submodule.pi Set.univ w)
  let o (S : Submodule ℝ (V × V)) : FinSub := ⟨S.map e, inferInstance⟩
  have hsingle (j : Fin k) : Function.Injective (LinearMap.single ℝ R j) :=
    Pi.single_injective (M := R) j
  have hu (j : Fin k) : finrank ℝ (u j) = j.val + 1 := by
    change finrank ℝ (horizontal : Submodule ℝ ((Fin (j.val + 1) → ℝ) × (Fin (s j) → ℝ))) = _
    let m := LinearMap.inl ℝ (Fin (j.val + 1) → ℝ) (Fin (s j) → ℝ)
    have h : m.range = horizontal := by
      ext x
      rw [mem_horizontal]
      change x ∈ (LinearMap.inl ℝ _ _).range ↔ _
      rw [LinearMap.range_inl]
      rfl
    rw [← h, LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_pi, Fintype.card_fin]
  have hw (j : Fin k) : finrank ℝ (w j) = s j := by
    change finrank ℝ (vertical : Submodule ℝ ((Fin (j.val + 1) → ℝ) × (Fin (s j) → ℝ))) = _
    let m := LinearMap.inr ℝ (Fin (j.val + 1) → ℝ) (Fin (s j) → ℝ)
    have h : m.range = vertical := by
      ext x
      rw [mem_vertical]
      change x ∈ (LinearMap.inr ℝ _ _).range ↔ _
      rw [LinearMap.range_inr]
      rfl
    rw [← h, LinearMap.finrank_range_of_inj LinearMap.inr_injective, Module.finrank_pi, Fintype.card_fin]
  have hr (q : ∀ j, Submodule ℝ (R j)) (j : Fin k) :
      finrank ℝ (Submodule.map e (along (rowSpace j)) ⊓
        Submodule.map e (along (Submodule.pi Set.univ q)) : Submodule ℝ H) = finrank ℝ (q j) := by
    rw [← Submodule.map_inf e he, map_rank e he, along_inf, along_rank, row_inf_pi,
      map_rank _ (hsingle j)]
  have heig (E : Submodule ℝ H) :
      Block (X.map e) (Y.map e) (G.map e) (D.map e) E ↔
        ∃ j : Fin k, E = (along (rowSpace (R := R) j)).map e := by
    constructor
    · intro h
      obtain ⟨E', rfl⟩ := exists_map_of_le e h.2.1.1
      have h' := (block_map e he X Y G D E').mp h
      obtain ⟨P, rfl⟩ := exists_along h'.2.1.1
      obtain ⟨hne, a, ha⟩ := (block_along_iff T P).mp h'
      have hmem : a ∈ Set.range c := by
        by_contra hn
        exact hne (ha.trans (eigenspace_scaleRows_eq_bot c a hn))
      obtain ⟨j, rfl⟩ := hmem
      exact ⟨j, congrArg (fun Q => (along Q).map e) (ha.trans (eigenspace_scaleRows c hc j))⟩
    · rintro ⟨j, rfl⟩
      apply (block_map e he X Y G D _).mpr
      apply (block_along_iff T _).mpr
      refine ⟨?_, c j, (eigenspace_scaleRows c hc j).symm⟩
      intro h
      have heq := (row_inf_pi u j).symm
      have hrank := (map_rank _ (hsingle j) (u j)).trans (hu j)
      rw [heq, h, bot_inf_eq, finrank_bot] at hrank
      omega
  refine ⟨o X, o Y, o G, o D, o U, o W, fun i a => ?_⟩
  change (∃ E, Block (X.map e) (Y.map e) (G.map e) (D.map e) E ∧
    finrank ℝ (E ⊓ U.map e : Submodule ℝ H) = i + 1 ∧
    finrank ℝ (E ⊓ W.map e : Submodule ℝ H) = a) ↔ _
  constructor
  · rintro ⟨E, hE, hI, hA⟩
    obtain ⟨j, rfl⟩ := (heig E).mp hE
    change finrank ℝ ((along (rowSpace j)).map e ⊓
      (along (Submodule.pi Set.univ u)).map e : Submodule ℝ H) = i + 1 at hI
    change finrank ℝ ((along (rowSpace j)).map e ⊓
      (along (Submodule.pi Set.univ w)).map e : Submodule ℝ H) = a at hA
    rw [hr u j, hu] at hI
    rw [hr w j, hw] at hA
    exact ⟨j, (Nat.add_right_cancel hI).symm, hA.symm⟩
  · rintro ⟨j, rfl, rfl⟩
    refine ⟨_, (heig _).mpr ⟨j,rfl⟩, ?_, ?_⟩
    · exact (hr u j).trans (hu j)
    · exact (hr w j).trans (hw j)

abbrev OF (n : ℕ) := F (n + 1)

def call {k n : ℕ} (f : OF k) (v : Fin k → Fin n) : OF n :=
  atVars f (Fin.cons 0 (Fin.succ ∘ v))

def exO {n : ℕ} (f : OF (n + 1)) : OF n :=
  (subF 0 (Fin.last (n + 1)) ⊓ f).ex

def allO {n : ℕ} (f : OF (n + 1)) : OF n :=
  (subF 0 (Fin.last (n + 1))).imp f |>.all

noncomputable def dir {p : H} (A : Over p) := A.val.val.direction

noncomputable def sdim (S : Submodule ℝ H) := finrank ℝ S

noncomputable def odim {p : H} (A : Over p) := sdim (dir A)

instance {p : H} (A : Over p) : FiniteDimensional ℝ (dir A) := A.val.property.2

noncomputable def overSub (p : H) (S : Submodule ℝ H) [FiniteDimensional ℝ S] : Over p :=
  ⟨objAt p S, AffineSubspace.self_mem_mk' _ _⟩

@[simp] lemma dir_overSub (p : H) (S : Submodule ℝ H) [FiniteDimensional ℝ S] :
    dir (overSub p S) = S := objAt_direction _ _

lemma overSub_exists_dim (p : H) (n : ℕ) : ∃ X : Over p, odim X = n := by
  obtain ⟨X, hp, hn⟩ := exists_obj_finrank p n
  exact ⟨⟨X,hp⟩, hn⟩

lemma eq_overSub {p : H} (A : Over p) : A = overSub p (dir A) :=
  Subtype.ext (obj_eq_objAt _ _ A.property)

noncomputable abbrev vals {p : H} {n : ℕ} (v : Fin n → Over p) : Fin (n + 1) → Obj :=
  Matrix.vecCons (pointObj p) (Subtype.val ∘ v)

def Run {n : ℕ} (f : OF n) (p : H) (v : Fin n → Over p) : Prop :=
  Holds f (vals v)

@[simp] lemma run_call {k n : ℕ} (f : OF k) (u : Fin k → Fin n) (p : H) (v : Fin n → Over p) :
    Run (call f u) p v ↔ Run f p (v ∘ u) := by
  unfold Run call
  refine (holds_atVars _ _ _).trans ?_
  have h : vals v ∘ Fin.cons 0 (Fin.succ ∘ u) = vals (v ∘ u) := by
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    simp [Function.comp_def]
  rw [h]

private lemma vals_snoc {p : H} {n : ℕ} (v : Fin n → Over p) (a : Over p) :
    Fin.snoc (vals v) a.val = vals (Fin.snoc v a) := by
  rw [Matrix.Fin.snoc_vecCons]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Function.comp_def]

@[simp] lemma run_exO {n : ℕ} (f : OF (n + 1)) (p : H) (v : Fin n → Over p) :
    Run (exO f) p v ↔ ∃ a : Over p, Run f p (Fin.snoc v a) := by
  simp only [Run, exO, BoundedFormula.realize_ex, BoundedFormula.realize_inf, holds_subF,
    Fin.snoc_apply_zero, Fin.snoc_last, Matrix.cons_val_zero, pointObj_le]
  constructor
  · rintro ⟨a,ha,hf⟩
    exact ⟨⟨a,ha⟩, by rw [← vals_snoc]; exact hf⟩
  · rintro ⟨a,hf⟩
    exact ⟨a.val, a.property, by rw [vals_snoc]; exact hf⟩

@[simp] lemma run_allO {n : ℕ} (f : OF (n + 1)) (p : H) (v : Fin n → Over p) :
    Run (allO f) p v ↔ ∀ a : Over p, Run f p (Fin.snoc v a) := by
  simp only [Run, allO, BoundedFormula.realize_all, BoundedFormula.realize_imp, holds_subF,
    Fin.snoc_apply_zero, Fin.snoc_last, Matrix.cons_val_zero, pointObj_le]
  constructor
  · intro h a
    rw [← vals_snoc]
    exact h a.val a.property
  · intro h a ha
    rw [vals_snoc v ⟨a,ha⟩]
    exact h ⟨a,ha⟩

@[simp] lemma run_and {n : ℕ} (f g : OF n) (p : H) (v : Fin n → Over p) :
    Run (f ⊓ g) p v ↔ Run f p v ∧ Run g p v := BoundedFormula.realize_inf

@[simp] lemma run_or {n : ℕ} (f g : OF n) (p : H) (v : Fin n → Over p) :
    Run (f ⊔ g) p v ↔ Run f p v ∨ Run g p v := BoundedFormula.realize_sup

@[simp] lemma run_imp {n : ℕ} (f g : OF n) (p : H) (v : Fin n → Over p) :
    Run (f.imp g) p v ↔ (Run f p v → Run g p v) := BoundedFormula.realize_imp

@[simp] lemma run_neg {n : ℕ} (f : OF n) (p : H) (v : Fin n → Over p) :
    Run f.not p v ↔ ¬Run f p v := BoundedFormula.realize_not

def subO : OF 2 := subF 1 2

@[simp] lemma run_subO (p : H) (A B : Over p) :
    Run subO p ![A,B] ↔ dir A ≤ dir B :=
  (direction_le_iff p A.val B.val A.property B.property).symm

@[simp] lemma run_inf (p : H) (A B C : Over p) :
    Run infF p ![A,B,C] ↔ dir C = dir A ⊓ dir B :=
  by simpa only [Run, vals, comp_vecCons, comp_vecEmpty, dir] using
    holds_infF p A.val B.val C.val A.property B.property C.property

@[simp] lemma run_sup (p : H) (A B C : Over p) :
    Run supF p ![A,B,C] ↔ dir C = dir A ⊔ dir B :=
  by simpa only [Run, vals, comp_vecCons, comp_vecEmpty, dir] using
    holds_supF p A.val B.val C.val A.property B.property C.property

@[simp] lemma run_atom (p : H) (A : Over p) :
    Run atomF p ![A] ↔ odim A = 1 :=
  (holds_atomF p A.val).trans (and_iff_right A.property)

@[simp] lemma run_zero (p : H) (A : Over p) :
    Run zeroF p ![A] ↔ odim A = 0 := zero_iff p A.val A.property

@[simp] lemma run_dimEq (p : H) (A B : Over p) :
    Run dimEqF p ![A,B] ↔ odim A = odim B := holds_dimEqF p A.val B.val A.property B.property


@[simp] lemma run_le (p : H) (A B : Over p) :
    Run leF p ![A,B] ↔ odim A ≤ odim B := holds_leF p A.val B.val A.property B.property

set_option maxHeartbeats 1000000 in
@[simp] lemma run_add (p : H) (A B C : Over p) :
    Run addF p ![A,B,C] ↔ odim C = odim A + odim B :=
  holds_addF p A.val B.val C.val A.property B.property C.property

def succO : OF 2 :=
  exO (call atomF ![2] ⊓ call addF ![0,2,1])

@[simp] lemma run_succ (p : H) (A B : Over p) :
    Run succO p ![A,B] ↔ odim B = odim A + 1 := by
  simp only [succO, run_exO, run_and, run_call, Matrix.Fin.snoc_vecCons,
    Matrix.Fin.snoc_vecEmpty, comp_vecCons, comp_vecEmpty, Matrix.cons_val, run_atom, run_add]
  constructor
  · rintro ⟨C,hC,h⟩
    rwa [hC] at h
  · intro h
    obtain ⟨C,hC⟩ := overSub_exists_dim p 1
    exact ⟨C,hC,by rwa [hC]⟩

lemma run_not_zero (p : H) (A : Over p) :
    Run zeroF.not p ![A] ↔ dir A ≠ ⊥ := by
  rw [run_neg, run_zero]
  exact not_congr Submodule.finrank_eq_zero


def lineF : OF 5 :=
  exO (exO (exO (exO
    (call supF ![4,1,5] ⊓ (call infF ![5,2,6] ⊓ (call infF ![5,3,7] ⊓
      (call supF ![0,7,8] ⊓ call subO ![6,8])))))))

lemma run_line (p : H) (X Y G D A : Over p) :
    Run lineF p ![X,Y,G,D,A] ↔ LineCondition (dir X) (dir Y) (dir G) (dir D) (dir A) := by
  simp only [lineF, run_exO, run_and, run_call, Matrix.Fin.snoc_vecCons,
    Matrix.Fin.snoc_vecEmpty, comp_vecCons, comp_vecEmpty, Matrix.cons_val, run_sup, run_inf,
    run_subO]
  constructor
  · rintro ⟨S,P,Q,R,hS,hP,hQ,hR,h⟩
    rwa [hP,hR,hQ,hS] at h
  · intro h
    let S := dir A ⊔ dir Y
    let P := S ⊓ dir G
    let Q := S ⊓ dir D
    let : FiniteDimensional ℝ P := Submodule.finiteDimensional_of_le (show P ≤ dir G from inf_le_right)
    let : FiniteDimensional ℝ Q := Submodule.finiteDimensional_of_le (show Q ≤ dir D from inf_le_right)
    refine ⟨overSub p S, overSub p P, overSub p Q, overSub p (dir X ⊔ Q), ?_⟩
    simpa only [dir_overSub, S, P, Q, true_and, LineCondition] using h

def goodF : OF 5 :=
  call subO ![4,0] ⊓ allO ((call subO ![5,4] ⊓ call atomF ![5]).imp
    (call lineF ![0,1,2,3,5]))

lemma run_good (p : H) (X Y G D E : Over p) :
    Run goodF p ![X,Y,G,D,E] ↔ GoodSpace (dir X) (dir Y) (dir G) (dir D) (dir E) := by
  simp only [goodF, run_and, run_imp, run_allO, run_call,
    Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty, comp_vecCons, comp_vecEmpty,
    Matrix.cons_val, run_subO, run_atom, run_line, GoodSpace]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h A hA hr
    let : FiniteDimensional ℝ A := Submodule.finiteDimensional_of_le hA
    have hh := h (overSub p A)
    have hhA : dir (overSub p A) ≤ dir E ∧ sdim (dir (overSub p A)) = 1 := by
      rw [dir_overSub]
      exact ⟨hA, hr⟩
    simpa only [dir_overSub] using hh hhA
  · exact fun h A hA => h (dir A) hA.1 hA.2

def blockF : OF 5 :=
  call zeroF.not ![4] ⊓ (goodF ⊓
    allO ((call subO ![4,5] ⊓ call goodF ![0,1,2,3,5]).imp (call subO ![5,4])))

lemma run_block (p : H) (X Y G D E : Over p) :
    Run blockF p ![X,Y,G,D,E] ↔ Block (dir X) (dir Y) (dir G) (dir D) (dir E) := by
  simp only [blockF, run_and, run_imp, run_allO, run_call,
    Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty, comp_vecCons, comp_vecEmpty,
    Matrix.cons_val, run_not_zero, run_subO, run_good, Block]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h A hA hg
    let : FiniteDimensional ℝ A := Submodule.finiteDimensional_of_le hg.1
    have hh := h (overSub p A)
    simpa only [dir_overSub] using hh (by simpa only [dir_overSub] using And.intro hA hg)
  · exact fun h A hA => h (dir A) hA.1 hA.2

def tableF : OF 8 :=
  exO (exO (exO
    (call blockF ![0,1,2,3,8] ⊓ (call infF ![8,4,9] ⊓ (call infF ![8,5,10] ⊓
      (call succO ![6,9] ⊓ call dimEqF ![7,10]))))))

lemma run_table (p : H) (X Y G D U W I A : Over p) :
    Run tableF p ![X,Y,G,D,U,W,I,A] ↔
      ∃ E : Submodule ℝ H, Block (dir X) (dir Y) (dir G) (dir D) E ∧
        sdim (E ⊓ dir U) = odim I + 1 ∧
        sdim (E ⊓ dir W) = odim A := by
  simp only [tableF, run_exO, run_and, run_call, Matrix.Fin.snoc_vecCons,
    Matrix.Fin.snoc_vecEmpty, comp_vecCons, comp_vecEmpty, Matrix.cons_val, run_block, run_inf,
    run_succ, run_dimEq]
  constructor
  · rintro ⟨E,R,S,hE,hR,hS,hi,ha⟩
    exact ⟨dir E, hE, by rw [← hR]; exact hi, by rw [← hS]; exact ha.symm⟩
  · rintro ⟨E,hE,hi,ha⟩
    let : FiniteDimensional ℝ E := Submodule.finiteDimensional_of_le hE.2.1.1
    let : FiniteDimensional ℝ (E ⊓ dir U : Submodule ℝ H) :=
      Submodule.finiteDimensional_of_le inf_le_left
    let : FiniteDimensional ℝ (E ⊓ dir W : Submodule ℝ H) :=
      Submodule.finiteDimensional_of_le inf_le_left
    refine ⟨overSub p E, overSub p (E ⊓ dir U), overSub p (E ⊓ dir W), ?_⟩
    simp only [odim, dir_overSub, true_and]
    exact ⟨hE, hi, ha.symm⟩

lemma table_exists (p : H) (k : ℕ) (s : Fin k → ℕ) :
    ∃ (X Y G D U W : Over p), ∀ I A : Over p, Run tableF p ![X,Y,G,D,U,W,I,A] ↔
      ∃ j : Fin k, odim I = j.val ∧ odim A = s j := by
  obtain ⟨X,Y,G,D,U,W,h⟩ := table_submodules k s
  let o (T : FinSub) : Over p :=
    letI := T.property
    overSub p T.val
  refine ⟨o X,o Y,o G,o D,o U,o W, fun I A => ?_⟩
  rw [run_table]
  simp only [o, dir_overSub]
  exact h (odim I) (odim A)


def TableRel {p : H} (X Y G D U W : Over p) (i a : ℕ) : Prop :=
  ∃ E : Submodule ℝ H, Block (dir X) (dir Y) (dir G) (dir D) E ∧
    sdim (E ⊓ dir U) = i + 1 ∧
    sdim (E ⊓ dir W) = a

lemma run_tableRel (p : H) (X Y G D U W I A : Over p) :
    Run tableF p ![X,Y,G,D,U,W,I,A] ↔ TableRel X Y G D U W (odim I) (odim A) :=
  run_table p X Y G D U W I A

lemma tableRel_exists (p : H) (k : ℕ) (s : Fin k → ℕ) :
    ∃ (X Y G D U W : Over p), ∀ i a, TableRel X Y G D U W i a ↔
      ∃ j : Fin k, i = j.val ∧ a = s j := by
  obtain ⟨X,Y,G,D,U,W,h⟩ := table_exists p k s
  refine ⟨X,Y,G,D,U,W,fun i a => ?_⟩
  obtain ⟨I, hi⟩ := overSub_exists_dim p i
  obtain ⟨A, ha⟩ := overSub_exists_dim p a
  simpa only [run_tableRel, hi, ha] using h I A

/-- A finite trace stores the initial value and one value for each successor step. -/
def Trace (base : ℕ → ℕ → Prop) (step : ℕ → ℕ → ℕ → ℕ → Prop) (a n b : ℕ) : Prop :=
  ∃ s : Fin (n + 1) → ℕ, base a (s 0) ∧ s (Fin.last n) = b ∧
    ∀ i : Fin n, step a i.val (s i.castSucc) (s i.succ)

def TraceCheck (R : ℕ → ℕ → Prop) (base : ℕ → ℕ → Prop)
    (step : ℕ → ℕ → ℕ → ℕ → Prop) (a n b : ℕ) : Prop :=
  R n b ∧ (∀ v, R 0 v → base a v) ∧ (∀ i ≤ n, ∃ v, R i v) ∧
    ∀ i < n, ∀ v w, R i v → R (i + 1) w → step a i v w

lemma TraceCheck.trace {R base step a n b} (h : TraceCheck R base step a n b) :
    Trace base step a n b := by
  classical
  have hh (i : Fin (n + 1)) : ∃ v, R i.val v ∧ (i = Fin.last n → v = b) := by
    by_cases hi : i = Fin.last n
    · subst i
      exact ⟨b, h.1, fun _ => rfl⟩
    · obtain ⟨v,hv⟩ := h.2.2.1 i (Nat.le_of_lt_succ i.isLt)
      exact ⟨v,hv,fun he => (hi he).elim⟩
  choose s hs using hh
  refine ⟨s, h.2.1 _ (hs 0).1, (hs _).2 rfl, fun i => ?_⟩
  exact h.2.2.2 i i.isLt _ _ (hs i.castSucc).1 (hs i.succ).1

lemma Trace.check {base step a n b} (h : Trace base step a n b) :
    ∃ s : Fin (n + 1) → ℕ,
      TraceCheck (fun i v => ∃ j : Fin (n + 1), i = j.val ∧ v = s j) base step a n b := by
  obtain ⟨s,hz,hl,hs⟩ := h
  refine ⟨s, ⟨Fin.last n,rfl,hl.symm⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨j,hj,rfl⟩
    have he : j = 0 := Fin.ext hj.symm
    simpa only [he] using hz
  · intro i hi
    exact ⟨_,⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl,rfl⟩⟩
  · rintro i hi _ _ ⟨j,hj,rfl⟩ ⟨k,hk,rfl⟩
    let l : Fin n := ⟨i,hi⟩
    have hlj : l.castSucc = j := Fin.ext hj
    have hlk : l.succ = k := Fin.ext hk
    simpa only [hlj, hlk] using hs l

def traceF (base : OF 2) (step : OF 4) : OF 3 :=
  let terminal : OF 9 := call tableF ![3,4,5,6,7,8,1,2]
  let start : OF 9 := allO (allO ((call zeroF ![9] ⊓ call tableF ![3,4,5,6,7,8,9,10]).imp
    (call base ![0,10])))
  let total : OF 9 := allO ((call leF ![9,1]).imp
    (exO (call tableF ![3,4,5,6,7,8,9,10])))
  let next : OF 9 := allO (allO (allO (allO
    ((call succO ![9,10] ⊓ (call leF ![10,1] ⊓ (call tableF ![3,4,5,6,7,8,9,11] ⊓
      call tableF ![3,4,5,6,7,8,10,12]))).imp (call step ![0,9,11,12])))))
  exO (exO (exO (exO (exO (exO (terminal ⊓ (start ⊓ (total ⊓ next))))))))

set_option maxHeartbeats 1500000 in
lemma run_trace (baseF : OF 2) (stepF : OF 4) (base : ℕ → ℕ → Prop)
    (step : ℕ → ℕ → ℕ → ℕ → Prop)
    (hbase : ∀ (p : H) (A B : Over p), Run baseF p ![A,B] ↔ base (odim A) (odim B))
    (hstep : ∀ (p : H) (A I V W : Over p),
      Run stepF p ![A,I,V,W] ↔ step (odim A) (odim I) (odim V) (odim W))
    (p : H) (A N B : Over p) :
    Run (traceF baseF stepF) p ![A,N,B] ↔ Trace base step (odim A) (odim N) (odim B) := by
  simp only [traceF, run_exO, run_and, run_call, run_allO, run_imp, Matrix.Fin.snoc_vecCons,
    Matrix.Fin.snoc_vecEmpty, comp_vecCons, comp_vecEmpty, Matrix.cons_val, run_tableRel, run_zero,
    run_succ, run_le, hbase, hstep]
  constructor
  · rintro ⟨X,Y,G,D,U,W,hB,hz,ht,hs⟩
    apply TraceCheck.trace (R := TableRel X Y G D U W)
    refine ⟨hB, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨Z,hZ⟩ := overSub_exists_dim p 0
      obtain ⟨V,hV⟩ := overSub_exists_dim p v
      exact hV ▸ hz Z V ⟨hZ, by rwa [hZ,hV]⟩
    · intro i hi
      obtain ⟨I,hI⟩ := overSub_exists_dim p i
      obtain ⟨V,hV⟩ := ht I (by rwa [hI])
      exact ⟨odim V, hI ▸ hV⟩
    · intro i hi v w hv hw
      obtain ⟨I,hI⟩ := overSub_exists_dim p i
      obtain ⟨J,hJ⟩ := overSub_exists_dim p (i + 1)
      obtain ⟨V,hV⟩ := overSub_exists_dim p v
      obtain ⟨K,hK⟩ := overSub_exists_dim p w
      have hh := hs I J V K ⟨by rw [hI,hJ], by rw [hJ]; omega,
        by rwa [hI,hV], by rwa [hJ,hK]⟩
      rwa [hI,hV,hK] at hh
  · intro h
    obtain ⟨s,hs⟩ := h.check
    obtain ⟨X,Y,G,D,U,W,hr⟩ := tableRel_exists p (odim N + 1) s
    refine ⟨X,Y,G,D,U,W,(hr _ _).mpr hs.1, ?_, ?_, ?_⟩
    · rintro Z V ⟨hZ,hV⟩
      have hv := (hr _ _).mp hV
      rw [hZ] at hv
      exact hs.2.1 _ hv
    · intro I hi
      obtain ⟨v,hv⟩ := hs.2.2.1 _ hi
      obtain ⟨V,hV⟩ := overSub_exists_dim p v
      exact ⟨V, (hr _ _).mpr (by rwa [hV])⟩
    · rintro I J V K ⟨hJ,hN,hV,hK⟩
      have hk := (hr _ _).mp hK
      rw [hJ] at hk
      exact hs.2.2.2 _ (by omega) _ _ ((hr _ _).mp hV) hk

def mulF : OF 3 := traceF (call zeroF ![1]) (call addF ![2,0,3])

lemma run_mul (p : H) (A N B : Over p) :
    Run mulF p ![A,N,B] ↔ odim B = odim N * odim A := by
  unfold mulF
  rw [run_trace _ _ (fun _ z => z = 0) (fun a _ x y => y = x + a)]
  · constructor
    · rintro ⟨s,hz,hb,hs⟩
      have h (i : Fin (odim N + 1)) : s i = i.val * odim A := by
        induction i using Fin.induction with
        | zero => simpa only [Fin.val_zero, Nat.zero_mul] using hz
        | succ i ih => rw [hs i, ih, Fin.val_succ, Nat.succ_mul, Fin.val_castSucc]
      exact hb.symm.trans (h _)
    · intro h
      exact ⟨fun i => i.val * odim A, Nat.zero_mul _, h.symm, fun i => Nat.succ_mul _ _⟩
  · intro p' x y
    simp only [run_call, comp_vecCons, comp_vecEmpty, Matrix.cons_val, run_zero]
  · intro p' x i y z
    simp only [run_call, comp_vecCons, comp_vecEmpty, Matrix.cons_val, run_add]


def pairF : OF 3 :=
  exO (exO (exO (call mulF ![1,1,3] ⊓ (call mulF ![0,0,4] ⊓
    (call addF ![4,0,5] ⊓
      ((call leF ![1,0]).not ⊓ call addF ![3,0,2] ⊔
        (call leF ![1,0] ⊓ call addF ![5,1,2])))))))

lemma run_pair (p : H) (A B C : Over p) :
    Run pairF p ![A,B,C] ↔ odim C = Nat.pair (odim A) (odim B) := by
  simp only [pairF, run_exO, run_and, run_call, run_or, run_neg, Matrix.Fin.snoc_vecCons,
    Matrix.Fin.snoc_vecEmpty, comp_vecCons, comp_vecEmpty, Matrix.cons_val, run_mul, run_add,
    run_le, not_le, Nat.pair]
  constructor
  · rintro ⟨S,T,U,hS,hT,hU,h | h⟩
    · simp [h.1, h.2, hS]
    · simp [not_lt.mpr h.1, h.2, hU, hT]
  · intro h
    obtain ⟨S,hS⟩ := overSub_exists_dim p (odim B * odim B)
    obtain ⟨T,hT⟩ := overSub_exists_dim p (odim A * odim A)
    obtain ⟨U,hU⟩ := overSub_exists_dim p (odim A * odim A + odim A)
    refine ⟨S,T,U,hS,hT,by rw [hU,hT],?_⟩
    by_cases hab : odim A < odim B
    · exact Or.inl ⟨hab, by simpa only [hS, if_pos hab] using h⟩
    · exact Or.inr ⟨Nat.le_of_not_gt hab, by simpa only [hU, if_neg hab] using h⟩

def HasGraph (f : ℕ →. ℕ) : Prop :=
  ∃ φ : OF 2, ∀ (p : H) (A B : Over p), Run φ p ![A,B] ↔ odim B ∈ f (odim A)

lemma graph_pair {f g : ℕ →. ℕ} (hf : HasGraph f) (hg : HasGraph g) :
    HasGraph (fun n => Nat.pair <$> f n <*> g n) := by
  obtain ⟨φ,hφ⟩ := hf
  obtain ⟨ψ,hψ⟩ := hg
  refine ⟨exO (exO (call φ ![0,2] ⊓ (call ψ ![0,3] ⊓ call pairF ![2,3,1]))),
    fun p A B => ?_⟩
  simp only [run_exO, run_and, run_call, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
    comp_vecCons, comp_vecEmpty, Matrix.cons_val, hφ, hψ, run_pair]
  change _ ↔ odim B ∈ ((f (odim A)).map Nat.pair).bind (fun h => (g (odim A)).map h)
  simp only [Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨X,Y,hX,hY,hXY⟩
    exact ⟨_,⟨odim X,hX,rfl⟩,odim Y,hY,hXY.symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,y,hy,hxy⟩
    obtain ⟨X,hX⟩ := overSub_exists_dim p x
    obtain ⟨Y,hY⟩ := overSub_exists_dim p y
    exact ⟨X,Y,by rwa [hX],by rwa [hY],by rwa [hX,hY,eq_comm]⟩

lemma graph_comp {f g : ℕ →. ℕ} (hf : HasGraph f) (hg : HasGraph g) :
    HasGraph (fun n => g n >>= f) := by
  change ℕ → Part ℕ at f g
  obtain ⟨φ,hφ⟩ := hf
  obtain ⟨ψ,hψ⟩ := hg
  refine ⟨exO (call ψ ![0,2] ⊓ call φ ![2,1]), fun p A B => ?_⟩
  simp only [run_exO, run_and, run_call, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
    comp_vecCons, comp_vecEmpty, Matrix.cons_val, hφ, hψ]
  change _ ↔ odim B ∈ (g (odim A)).bind f
  rw [Part.mem_bind_iff]
  exact ⟨fun ⟨X,hX,hB⟩ => ⟨odim X,hX,hB⟩, fun ⟨x,hx,hb⟩ => by
    obtain ⟨X,hX⟩ := overSub_exists_dim p x
    exact ⟨X, by rwa [hX], by rwa [hX]⟩⟩

lemma graph_left : HasGraph (↑fun n : ℕ => n.unpair.1) := by
  refine ⟨exO (call pairF ![1,2,0]), fun p A B => ?_⟩
  simp only [run_exO, run_call, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty, comp_vecCons,
    comp_vecEmpty, Matrix.cons_val, run_pair, PFun.coe_val, Part.mem_some_iff]
  constructor
  · rintro ⟨C,h⟩
    have hh := congrArg (fun n : ℕ => n.unpair.1) h
    simpa using hh.symm
  · intro h
    obtain ⟨C,hC⟩ := overSub_exists_dim p (odim A).unpair.2
    exact ⟨C, by rw [h,hC,Nat.pair_unpair]⟩

lemma graph_right : HasGraph (↑fun n : ℕ => n.unpair.2) := by
  refine ⟨exO (call pairF ![2,1,0]), fun p A B => ?_⟩
  simp only [run_exO, run_call, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty, comp_vecCons,
    comp_vecEmpty, Matrix.cons_val, run_pair, PFun.coe_val, Part.mem_some_iff]
  constructor
  · rintro ⟨C,h⟩
    have hh := congrArg (fun n : ℕ => n.unpair.2) h
    simpa using hh.symm
  · intro h
    obtain ⟨C,hC⟩ := overSub_exists_dim p (odim A).unpair.1
    exact ⟨C, by rw [h,hC,Nat.pair_unpair]⟩

def partIter (f g : ℕ →. ℕ) (a : ℕ) : ℕ → Part ℕ
  | 0 => f a
  | n + 1 => (partIter f g a n).bind (fun x => g (Nat.pair a (Nat.pair n x)))

lemma partIter_dom_of_le (f g : ℕ →. ℕ) (a : ℕ) {n : ℕ}
    (hd : (partIter f g a n).Dom) {i : ℕ} (hi : i ≤ n) :
    (partIter f g a i).Dom := by
  induction n generalizing i with
  | zero => rwa [Nat.eq_zero_of_le_zero hi]
  | succ n ih =>
    rcases hi.eq_or_lt with rfl | h
    · exact hd
    · exact ih ((Part.bind_dom.mp hd).1) (Nat.le_of_lt_succ h)

lemma partIter_mem (f g : ℕ →. ℕ) (a n b : ℕ) :
    b ∈ partIter f g a n ↔ Trace (fun x y => y ∈ f x)
      (fun x i v w => w ∈ g (Nat.pair x (Nat.pair i v))) a n b := by
  constructor
  · intro hb
    have hd (i : Fin (n + 1)) : (partIter f g a i.val).Dom :=
      partIter_dom_of_le f g a hb.1 (Nat.le_of_lt_succ i.isLt)
    let s (i : Fin (n + 1)) := (partIter f g a i.val).get (hd i)
    have hm (i : Fin (n + 1)) : s i ∈ partIter f g a i.val := Part.get_mem _
    refine ⟨s, hm 0, Part.mem_unique (hm (Fin.last n)) hb, fun i => ?_⟩
    obtain ⟨x,hx,hs⟩ := Part.mem_bind_iff.mp (hm i.succ)
    have he : x = s i.castSucc := Part.mem_unique hx (hm i.castSucc)
    simpa only [he] using hs
  · rintro ⟨s,hz,hl,hs⟩
    have hh (i : Fin (n + 1)) : s i ∈ partIter f g a i.val := by
      induction i using Fin.induction with
      | zero => exact hz
      | succ i ih => exact Part.mem_bind ih (hs i)
    exact hl ▸ hh (Fin.last n)

def stepF (φ : OF 2) : OF 4 :=
  exO (exO (call pairF ![1,2,4] ⊓ (call pairF ![0,4,5] ⊓ call φ ![5,3])))

lemma run_step (g : ℕ →. ℕ) (φ : OF 2)
    (hφ : ∀ (p : H) (A B : Over p), Run φ p ![A,B] ↔ odim B ∈ g (odim A))
    (p : H) (A I V W : Over p) :
    Run (stepF φ) p ![A,I,V,W] ↔ odim W ∈ g (Nat.pair (odim A) (Nat.pair (odim I) (odim V))) := by
  simp only [stepF, run_exO, run_and, run_call, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
    comp_vecCons, comp_vecEmpty, Matrix.cons_val, hφ, run_pair]
  constructor
  · rintro ⟨X,Y,hX,hY,hW⟩
    rwa [hY,hX] at hW
  · intro h
    obtain ⟨X,hX⟩ := overSub_exists_dim p (Nat.pair (odim I) (odim V))
    obtain ⟨Y,hY⟩ := overSub_exists_dim p (Nat.pair (odim A) (odim X))
    exact ⟨X,Y,hX,hY,by rwa [hY,hX]⟩

lemma graph_prec {f g : ℕ →. ℕ} (hf : HasGraph f) (hg : HasGraph g) :
    HasGraph (fun x => partIter f g x.unpair.1 x.unpair.2) := by
  obtain ⟨φ,hφ⟩ := hf
  obtain ⟨ψ,hψ⟩ := hg
  refine ⟨exO (exO (call pairF ![2,3,0] ⊓ call (traceF φ (stepF ψ)) ![2,3,1])),
    fun p A B => ?_⟩
  have ht := run_trace φ (stepF ψ) (fun x y => y ∈ f x)
    (fun x i v w => w ∈ g (Nat.pair x (Nat.pair i v))) hφ (run_step g ψ hψ)
  simp only [run_exO, run_and, run_call, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
    comp_vecCons, comp_vecEmpty, Matrix.cons_val, ht, run_pair, ← partIter_mem]
  constructor
  · rintro ⟨X,Y,h,hm⟩
    simpa only [h,Nat.unpair_pair] using hm
  · intro hm
    obtain ⟨X,hX⟩ := overSub_exists_dim p (odim A).unpair.1
    obtain ⟨Y,hY⟩ := overSub_exists_dim p (odim A).unpair.2
    exact ⟨X,Y,by rw [hX,hY,Nat.pair_unpair],by rwa [hX,hY]⟩

def ltF : OF 2 := (call leF ![1,0]).not

lemma run_lt (p : H) (A B : Over p) :
    Run ltF p ![A,B] ↔ odim A < odim B := by
  simp only [ltF, run_neg, run_call, comp_vecCons, comp_vecEmpty, Matrix.cons_val, run_le, not_le]

def atPairF (φ : OF 2) : OF 3 :=
  exO (call pairF ![0,1,3] ⊓ call φ ![3,2])

lemma run_atPair (f : ℕ →. ℕ) (φ : OF 2)
    (hφ : ∀ (p : H) (A B : Over p), Run φ p ![A,B] ↔ odim B ∈ f (odim A))
    (p : H) (A I W : Over p) :
    Run (atPairF φ) p ![A,I,W] ↔ odim W ∈ f (Nat.pair (odim A) (odim I)) := by
  simp only [atPairF, run_exO, run_and, run_call, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
    comp_vecCons, comp_vecEmpty, Matrix.cons_val, hφ, run_pair]
  constructor
  · rintro ⟨X,hX,hW⟩
    rwa [hX] at hW
  · intro h
    obtain ⟨X,hX⟩ := overSub_exists_dim p (Nat.pair (odim A) (odim I))
    exact ⟨X,hX,by rwa [hX]⟩

lemma graph_rfind {f : ℕ →. ℕ} (hf : HasGraph f) :
    HasGraph (fun a => Nat.rfind fun n => (fun m => m = 0) <$> f (Nat.pair a n)) := by
  change ℕ → Part ℕ at f
  obtain ⟨φ,hφ⟩ := hf
  refine ⟨(exO (call zeroF ![2] ⊓ call (atPairF φ) ![0,1,2])) ⊓
    allO ((call ltF ![2,1]).imp
      (exO ((call zeroF ![3]).not ⊓ call (atPairF φ) ![0,2,3]))), fun p A B => ?_⟩
  simp only [run_exO, run_and, run_call, run_allO, run_imp, run_neg, Matrix.Fin.snoc_vecCons,
    Matrix.Fin.snoc_vecEmpty, comp_vecCons, comp_vecEmpty, Matrix.cons_val, run_zero, run_lt,
    run_atPair f φ hφ]
  let pred : ℕ →. Bool := fun i =>
    Part.map (fun m => decide (m = 0)) (f (Nat.pair (odim A) i))
  change _ ↔ odim B ∈ Nat.rfind pred
  refine Iff.trans ?_ (Nat.mem_rfind (p := pred)).symm
  change _ ↔ true ∈ Part.map (fun m => decide (m = 0)) (f (Nat.pair (odim A) (odim B))) ∧
    ∀ {i}, i < odim B → false ∈ Part.map (fun m => decide (m = 0)) (f (Nat.pair (odim A) i))
  simp only [Part.mem_map_iff, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨Z,hZ,hz⟩,h⟩
    refine ⟨⟨odim Z, hz, hZ⟩, fun {i} hi => ?_⟩
    obtain ⟨I,hI⟩ := overSub_exists_dim p i
    obtain ⟨W,hW,hw⟩ := h I (by rwa [hI])
    exact ⟨odim W,by rwa [hI] at hw,hW⟩
  · rintro ⟨⟨z,hz,rfl⟩,h⟩
    obtain ⟨Z,hZ⟩ := overSub_exists_dim p 0
    refine ⟨⟨Z,hZ,by rwa [hZ]⟩, fun I hI => ?_⟩
    obtain ⟨w,hw,hn⟩ := h hI
    obtain ⟨W,hW⟩ := overSub_exists_dim p w
    exact ⟨W, by rwa [hW], by rwa [hW]⟩

lemma graph_partrec {f : ℕ →. ℕ} (h : Nat.Partrec f) : HasGraph f := by
  induction h with
  | zero =>
    exact ⟨call zeroF ![1], fun p A B => by
      change Run (call zeroF ![1]) p ![A, B] ↔ odim B ∈ Part.some 0
      simp only [run_call, comp_vecCons, comp_vecEmpty, Matrix.cons_val, run_zero,
        Part.mem_some_iff]⟩
  | succ => exact ⟨succO, fun p A B => (run_succ p A B).trans Part.mem_some_iff.symm⟩
  | left => exact graph_left
  | right => exact graph_right
  | pair _ _ hf hg => exact graph_pair hf hg
  | comp _ _ hf hg => exact graph_comp hf hg
  | @prec f g _ _ hf hg =>
    have he (a n : ℕ) : partIter f g a n =
        n.rec (f a) (fun i r => r >>= fun x => g (Nat.pair a (Nat.pair i x))) := by
      induction n with
      | zero => rfl
      | succ i ih => exact congrArg (fun r : Part ℕ => r.bind (fun x => g (Nat.pair a (Nat.pair i x)))) ih
    rcases graph_prec hf hg with ⟨φ,hφ⟩
    exact ⟨φ, fun p A B => by simpa only [he, Nat.unpaired] using hφ p A B⟩
  | rfind _ hf => exact graph_rfind hf

/-- A chain with n strict inclusions descending from the last variable. -/
def chainF (k : ℕ) : ℕ → F (k + 1)
  | 0 => (⊥ : F (k + 1)).not
  | n + 1 =>
    ((subF (Fin.last (k + 1)) (Fin.last k).castSucc ⊓
      (eqF (Fin.last (k + 1)) (Fin.last k).castSucc).not) ⊓ chainF (k + 1) n).ex

lemma strict_dim (A : Obj) (n : ℕ) :
    (∃ B : Obj, B.1 ≤ A.1 ∧ B ≠ A ∧ n ≤ dim B) ↔ n + 1 ≤ dim A := by
  let : FiniteDimensional ℝ A.1.direction := A.2.2
  constructor
  · rintro ⟨B, hBA, hne, hn⟩
    obtain ⟨p, hp⟩ := B.2.1
    have hdir := direction_le_iff p B A hp (hBA hp)
    have hlt : B.1.direction < A.1.direction := by
      refine lt_of_le_not_ge (hdir.mpr hBA) (fun h => hne (Subtype.ext ?_))
      exact le_antisymm hBA ((direction_le_iff p A B (hBA hp) hp).mp h)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hn (Submodule.finrank_lt_finrank_of_lt hlt))
  · intro hn
    obtain ⟨p, hp⟩ := A.2.1
    obtain ⟨S, hS, hfd, hdim⟩ := finrank_exists_le n (Nat.le_of_succ_le hn)
    let : FiniteDimensional ℝ S := hfd
    let B := objAt p S
    have hB : dim B = n := (dim_objAt p S).trans hdim
    refine ⟨B, (direction_le_iff p B A (AffineSubspace.self_mem_mk' _ _) hp).mp ?_,
      fun he => ?_, hB.ge⟩
    · simpa only [B, objAt_direction] using hS
    · rw [he] at hB
      omega

@[simp] lemma holds_chainF (n k : ℕ) (v : Fin (k + 1) → Obj) :
    Holds (chainF k n) v ↔ n ≤ dim (v (Fin.last k)) := by
  induction n generalizing k with
  | zero => simp [chainF, BoundedFormula.realize_not, BoundedFormula.realize_bot]
  | succ n ih =>
    simp only [chainF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, holds_subF, holds_eqF, Fin.snoc_last, Fin.snoc_castSucc, ih]
    simpa only [and_assoc] using strict_dim (v (Fin.last k)) n

def queryInner (φ : OF 2) (n : ℕ) : OF 0 :=
  exO (exO ((chainF 2 n ⊓ (chainF 2 (n + 1)).not) ⊓ call φ ![1, 0]))

def query (φ : OF 2) (n : ℕ) : L.Sentence := (pointF ⊓ queryInner φ n).ex

lemma holds_query (g : ℕ →. ℕ) (φ : OF 2)
    (hφ : ∀ (p : H) (A B : Over p), Run φ p ![A, B] ↔ odim B ∈ g (odim A))
    (n : ℕ) : query φ n ∈ L.completeTheory Obj ↔ (g n).Dom := by
  have hc (p : H) (B A : Over p) (m : ℕ) :
      Run (chainF 2 m) p ![B, A] ↔ m ≤ odim A := by
    exact holds_chainF m 2 (vals ![B, A])
  have hi (p : H) : Run (queryInner φ n) p ![] ↔ (g n).Dom := by
    simp only [queryInner, run_exO, run_and, run_call, run_neg, Matrix.Fin.snoc_vecCons,
      Matrix.Fin.snoc_vecEmpty, comp_vecCons, comp_vecEmpty, Matrix.cons_val, hc, hφ]
    rw [Part.dom_iff_mem]
    constructor
    · rintro ⟨B, A, ⟨hle, hlt⟩, h⟩
      have he : odim A = n := by omega
      exact ⟨odim B, he ▸ h⟩
    · rintro ⟨b, hb⟩
      obtain ⟨B, hB⟩ := overSub_exists_dim p b
      obtain ⟨A, hA⟩ := overSub_exists_dim p n
      exact ⟨B, A, ⟨hA.ge, by omega⟩, by rwa [hB, hA]⟩
  rw [mem_completeTheory, Sentence.Realize, Formula.Realize]
  have hfree : (default : Empty → Obj) = Empty.elim := funext fun x => x.elim
  have hbound : (default : Fin 0 → Obj) = ![] := Subsingleton.elim _ _
  rw [hfree, hbound]
  change Holds (query φ n) ![] ↔ _
  simp only [query, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    Matrix.Fin.snoc_vecEmpty, holds_pointF]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, h⟩
    exact (hi p).mp (by simpa only [Run, vals, comp_vecEmpty] using h)
  · intro h
    refine ⟨pointObj 0, ⟨0, rfl⟩, ?_⟩
    simpa only [Run, vals, comp_vecEmpty] using (hi 0).mpr h

local instance : Encodable (Σ n, L.Functions n) :=
  OMA.S_mo_224661.instEncodableSigmaNatFunctionsL

local instance : Encodable (Σ n, L.Relations n) :=
  OMA.S_mo_224661.instEncodableSigmaNatRelationsL

open Encodable

private def symbols {d : ℕ} (f : F d) : List ℕ := f.listEncode.map encode

private lemma encode_mapped {α : Type*} [Encodable α] (l : List α) :
    encode (l.map encode) = encode l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, encode_list_cons, ih]; rfl

private def numberToken (i : ℕ) : ℕ := 2 * (2 * i + 1) + 1

private def variableToken (d i : ℕ) : ℕ :=
  2 * Nat.pair d (Nat.succ (Nat.pair (2 * (2 * i + 1)) 0))

private def subTokens (d i j : ℕ) : List ℕ :=
  [1, numberToken d, variableToken d i, variableToken d j]

private def notTokens (d : ℕ) (s : List ℕ) : List ℕ :=
  numberToken 0 :: (s ++ [numberToken (d + 2)])

private def andTokens (d : ℕ) (s t : List ℕ) : List ℕ :=
  notTokens d (numberToken 0 :: (s ++ notTokens d t))

private def exTokens (d : ℕ) (s : List ℕ) : List ℕ :=
  notTokens d (numberToken 1 :: notTokens (d + 1) s)

@[simp] private lemma symbols_bot (d : ℕ) :
    symbols (⊥ : F d) = [numberToken (d + 2)] := rfl

private lemma symbols_imp {d : ℕ} (f g : F d) :
    symbols (f.imp g) = numberToken 0 :: (symbols f ++ symbols g) := by
  simp only [symbols, BoundedFormula.listEncode, List.cons_append, List.map_cons, List.map_append]
  rfl

private lemma symbols_all {d : ℕ} (f : F (d + 1)) :
    symbols f.all = numberToken 1 :: symbols f := rfl

@[simp] private lemma symbols_not {d : ℕ} (f : F d) :
    symbols f.not = notTokens d (symbols f) := by
  change symbols (f.imp ⊥) = _
  rw [symbols_imp, symbols_bot]
  rfl

@[simp] private lemma symbols_and {d : ℕ} (f g : F d) :
    symbols (f ⊓ g) = andTokens d (symbols f) (symbols g) := by
  change symbols ((f.imp g.not).not) = _
  rw [symbols_not, symbols_imp, symbols_not]
  rfl

@[simp] private lemma symbols_ex {d : ℕ} (f : F (d + 1)) :
    symbols f.ex = exTokens d (symbols f) := by
  change symbols f.not.all.not = _
  rw [symbols_not, symbols_all, symbols_not]
  rfl

@[simp] private lemma symbols_eq {d : ℕ} (i j : Fin d) :
    symbols (eqF i j) = [variableToken d i, variableToken d j] := rfl

@[simp] private lemma symbols_sub {d : ℕ} (i j : Fin d) :
    symbols (subF i j) = subTokens d i j := rfl

private def chainBase (k : ℕ) : List ℕ :=
  notTokens (k + 1) [numberToken (k + 3)]

private def chainStep (k : ℕ) (s : List ℕ) : List ℕ :=
  exTokens (k + 1) (andTokens (k + 2)
    (andTokens (k + 2) (subTokens (k + 2) (k + 1) k)
      (notTokens (k + 2) [variableToken (k + 2) (k + 1), variableToken (k + 2) k])) s)

private lemma symbols_chain_zero (k : ℕ) : symbols (chainF k 0) = chainBase k := by
  simp [chainF, chainBase, Nat.add_assoc]

private lemma symbols_chain_succ (k n : ℕ) :
    symbols (chainF k (n + 1)) = chainStep k (symbols (chainF (k + 1) n)) := by
  simp [chainF, chainStep]

private lemma prim_numberToken : Primrec numberToken :=
  Primrec.succ.comp (Primrec.nat_mul.comp (.const 2)
    (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id)))

private lemma prim_variableToken : Primrec₂ variableToken :=
  (Primrec.nat_mul.comp (.const 2)
    (Primrec₂.natPair.comp Primrec.fst
      (Primrec.succ.comp (Primrec₂.natPair.comp
        (Primrec.nat_mul.comp (.const 2)
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) Primrec.snd) (.const 1)))
        (.const 0))))).to₂

private lemma prim_list₂ {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => [f a, g a]) :=
  Primrec.list_cons.comp hf (Primrec.list_cons.comp hg (.const []))

private lemma prim_not {α : Type*} [Primcodable α] {d : α → ℕ} {s : α → List ℕ}
    (hd : Primrec d) (hs : Primrec s) : Primrec (fun a => notTokens (d a) (s a)) :=
  Primrec.list_cons.comp (.const _) (Primrec.list_append.comp hs
    (Primrec.list_cons.comp (prim_numberToken.comp (Primrec.nat_add.comp hd (.const 2)))
      (.const [])))

private lemma prim_and {α : Type*} [Primcodable α] {d : α → ℕ} {s t : α → List ℕ}
    (hd : Primrec d) (hs : Primrec s) (ht : Primrec t) :
    Primrec (fun a => andTokens (d a) (s a) (t a)) :=
  prim_not hd (Primrec.list_cons.comp (.const _)
    (Primrec.list_append.comp hs (prim_not hd ht)))

private lemma prim_ex {α : Type*} [Primcodable α] {d : α → ℕ} {s : α → List ℕ}
    (hd : Primrec d) (hs : Primrec s) : Primrec (fun a => exTokens (d a) (s a)) :=
  prim_not hd (Primrec.list_cons.comp (.const _) (prim_not (Primrec.succ.comp hd) hs))

private lemma prim_chainBase : Primrec chainBase :=
  prim_not (Primrec.nat_add.comp .id (.const 1))
    (Primrec.list_cons.comp (prim_numberToken.comp (Primrec.nat_add.comp .id (.const 3))) (.const []))

private lemma prim_chainStep : Primrec₂ chainStep := by
  have hd : Primrec (fun a : ℕ × List ℕ => a.1 + 2) :=
    Primrec.nat_add.comp .fst (.const 2)
  have he : Primrec (fun a : ℕ × List ℕ => a.1 + 1) := Primrec.succ.comp .fst
  have hv := prim_list₂ (prim_variableToken.comp hd he) (prim_variableToken.comp hd .fst)
  exact (prim_ex he (prim_and hd (prim_and hd
    (Primrec.list_cons.comp (.const 1)
      (Primrec.list_cons.comp (prim_numberToken.comp hd) hv))
    (prim_not hd hv)) .snd)).to₂

/-- The token list is built from the innermost scope outward, decreasing the arity at each step. -/
private lemma prim_chain : Primrec₂ (fun k n => symbols (chainF k n)) := by
  let build (d n : ℕ) : List ℕ :=
    n.rec (chainBase d) (fun i s => chainStep (d - (i + 1)) s)
  have build_prim : Primrec₂ build :=
    Primrec.nat_rec prim_chainBase
      (prim_chainStep.comp (Primrec.nat_sub.comp .fst (Primrec.succ.comp (Primrec.fst.comp .snd)))
        (Primrec.snd.comp .snd)).to₂
  have build_eq (k n : ℕ) : build (k + n) n = symbols (chainF k n) := by
    induction n generalizing k with
    | zero => exact (symbols_chain_zero k).symm
    | succ n ih =>
      have hd : k + (n + 1) = k + 1 + n := by omega
      have hk : k + (n + 1) - (n + 1) = k := by omega
      change chainStep (k + (n + 1) - (n + 1)) (build (k + (n + 1)) n) = _
      rw [hk, hd, ih, symbols_chain_succ]
  exact (build_prim.comp Primrec.nat_add.to₂ Primrec₂.right).of_eq fun ⟨k, n⟩ => build_eq k n

set_option maxHeartbeats 1500000 in
private lemma prim_query (φ : OF 2) : Primrec (fun n => sentenceCode (query φ n)) := by
  have hc : Primrec (fun n => symbols (chainF 2 n)) := prim_chain.comp (.const 2) .id
  have hn := prim_and (.const 3) hc (prim_not (.const 3) (hc.comp Primrec.succ))
  have hg := prim_and (.const 3) hn (.const (symbols (call (n := 2) φ ![1, 0])))
  have hA := prim_ex (.const 2) (prim_and (.const 3) (.const (subTokens 3 0 2)) hg)
  have hB := prim_ex (.const 1) (prim_and (.const 2) (.const (subTokens 2 0 1)) hA)
  have hs : Primrec (fun n => symbols (query φ n)) := by
    simp only [query, queryInner, exO, symbols_ex, symbols_and, symbols_sub, symbols_not]
    exact prim_ex (.const 0) (prim_and (.const 1) (.const (symbols pointF)) hB)
  exact (Primrec.encode.comp hs).of_eq fun n => encode_mapped (query φ n).listEncode

private lemma theory_undecidable (f : ℕ → Bool) (hf : Computable f)
    (h : ∀ φ : L.Sentence, f (sentenceCode φ) = true ↔ φ ∈ L.completeTheory Obj) : False := by
  let g (n : ℕ) := (Denumerable.ofNat Nat.Partrec.Code n).eval 0
  have hg : Nat.Partrec g :=
    Partrec.nat_iff.mp
      (Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) (Computable.const 0))
  obtain ⟨φ, hφ⟩ := graph_partrec hg
  have hc : Computable (fun c : Nat.Partrec.Code => f (sentenceCode (query φ (Encodable.encode c)))) :=
    hf.comp ((prim_query φ).to_comp.comp Primrec.encode.to_comp)
  classical
  apply ComputablePred.halting_problem 0
  refine ⟨fun _ => Classical.propDecidable _, hc.of_eq fun c => Bool.eq_iff_iff.mpr ?_⟩
  rw [decide_eq_true_eq, h, holds_query g φ hφ]
  simp [g, Denumerable.ofNat_encode]

end OMA.Mo224661

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224661.main) := by
  rintro ⟨f, hf, h⟩
  exact OMA.Mo224661.theory_undecidable f hf h
