import OMAStatements.S_mo_259890

namespace OMA.P_mo_259890

universe u_k u_V

/-! ## Section 1: Reduction of `FreeLieAlgVec k V` to `FreeLieAlgebra k (Fin d)` -/

private noncomputable def q3 (k : Type u_k) (X : Type*) [Field k] :
    ℕ → Submodule k (FreeLieAlgebra k X)
  | 0 => ⊥
  | 1 => Submodule.span k (Set.range (FreeLieAlgebra.of k))
  | n + 2 => Submodule.span k
      { z | ∃ x ∈ q3 k X 1, ∃ y ∈ q3 k X (n + 1), z = ⁅x, y⁆ }

private lemma q12 {k : Type u_k} {X : Type*} [Field k] :
    ∀ i j : ℕ, ∀ x ∈ q3 k X i, ∀ y ∈ q3 k X j,
      ⁅x, y⁆ ∈ q3 k X (i + j)
  | 0, _, x, hx, _, _ => by
      simp only [q3, Submodule.mem_bot] at hx
      subst hx
      simp
  | _, 0, _, _, y, hy => by
      simp only [q3, Submodule.mem_bot] at hy
      subst hy
      simp
  | 1, j + 1, x, hx, y, hy => by
      rw [Nat.add_comm 1 (j + 1)]
      rw [q3]
      exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
  | i + 2, j + 1, x, hx, y, hy => by
      rw [q3] at hx
      refine Submodule.span_induction
        (p := fun x _ => ⁅x, y⁆ ∈ q3 k X (i + 2 + (j + 1)))
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        have hj : ⁅⁅a, b⁆, y⁆ = ⁅a, ⁅b, y⁆⁆ - ⁅b, ⁅a, y⁆⁆ := by
          have h := leibniz_lie a b y
          exact eq_sub_of_add_eq h.symm
        rw [hj]
        refine Submodule.sub_mem _ ?_ ?_
        · have hby : ⁅b, y⁆ ∈ q3 k X (i + 1 + (j + 1)) :=
            q12 (i + 1) (j + 1) b hb y hy
          have h1 : i + 2 + (j + 1) = 1 + (i + 1 + (j + 1)) := by omega
          rw [h1]
          exact q12 1 (i + 1 + (j + 1)) a ha ⁅b, y⁆ hby
        · have hay : ⁅a, y⁆ ∈ q3 k X (1 + (j + 1)) :=
            q12 1 (j + 1) a ha y hy
          have h2 : i + 2 + (j + 1) = (i + 1) + (1 + (j + 1)) := by omega
          rw [h2]
          exact q12 (i + 1) (1 + (j + 1)) b hb ⁅a, y⁆ hay
      · simp
      · intro a b _ _ ha hb
        rw [add_lie]
        exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [smul_lie]
        exact Submodule.smul_mem _ c ha

private lemma q81 {k : Type u_k} {X : Type*} [Field k] :
    ⨆ n, q3 k X n = ⊤ := by
  let S : Submodule k (FreeLieAlgebra k X) := ⨆ n, q3 k X n
  have q139 : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S := by
    have h1 : ∀ i, ∀ x ∈ q3 k X i, ∀ y ∈ S, ⁅x, y⁆ ∈ S := by
      intro i x hx
      let M₁ : Submodule k (FreeLieAlgebra k X) :=
        { carrier := { y | ⁅x, y⁆ ∈ S }
          zero_mem' := by simp
          add_mem' := fun {a b} ha hb => by
            change ⁅x, a + b⁆ ∈ S
            rw [lie_add]
            exact S.add_mem ha hb
          smul_mem' := fun c a ha => by
            change ⁅x, c • a⁆ ∈ S
            rw [lie_smul]
            exact S.smul_mem c ha }
      have hM₁ : S ≤ M₁ := by
        refine iSup_le fun j y hy => ?_
        change ⁅x, y⁆ ∈ S
        exact Submodule.mem_iSup_of_mem (i + j) (q12 i j x hx y hy)
      exact fun y hy => hM₁ hy
    let M₂ : Submodule k (FreeLieAlgebra k X) :=
      { carrier := { x | ∀ y ∈ S, ⁅x, y⁆ ∈ S }
        zero_mem' := fun _ _ => by simp
        add_mem' := fun {a b} ha hb y hy => by
          rw [add_lie]
          exact S.add_mem (ha y hy) (hb y hy)
        smul_mem' := fun c a ha y hy => by
          rw [smul_lie]
          exact S.smul_mem c (ha y hy) }
    have hM₂ : S ≤ M₂ := iSup_le h1
    exact fun x hx y hy => hM₂ hx y hy
  let L : LieSubalgebra k (FreeLieAlgebra k X) :=
    { S with lie_mem' := fun {x y} hx hy => q139 x hx y hy }
  have hof : ∀ a : X, FreeLieAlgebra.of k a ∈ L := fun a =>
    Submodule.mem_iSup_of_mem 1 (by rw [q3]; exact Submodule.subset_span ⟨a, rfl⟩)
  let f : FreeLieAlgebra k X →ₗ⁅k⁆ L := FreeLieAlgebra.lift k fun a => ⟨FreeLieAlgebra.of k a, hof a⟩
  have q85 : L.incl.comp f = LieHom.id := by
    apply FreeLieAlgebra.hom_ext
    intro a
    simp [f]
  rw [eq_top_iff]
  intro z _
  have hz := LieHom.congr_fun q85 z
  simp only [LieHom.comp_apply, LieHom.id_apply] at hz
  rw [← hz]
  exact (f z).2

private noncomputable def q6 (k : Type u_k) (V : Type u_V)
    [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    OMA.S_mo_259890.FreeLieAlgVec k V ≃ₗ⁅k⁆ FreeLieAlgebra k (Fin (Module.finrank k V)) :=
  let b := Module.finBasis k V
  let ψ : FreeLieAlgebra k V →ₗ⁅k⁆ FreeLieAlgebra k (Fin (Module.finrank k V)) :=
    FreeLieAlgebra.lift k fun v => ∑ i, b.repr v i • FreeLieAlgebra.of k i
  have hker : (OMA.S_mo_259890.linearRelIdeal k V).toSubmodule ≤ LinearMap.ker ψ.toLinearMap := by
    have q128 : OMA.S_mo_259890.linearRelIdeal k V ≤ ψ.ker := by
      rw [OMA.S_mo_259890.linearRelIdeal, LieSubmodule.lieSpan_le]
      rintro x (⟨u, v, rfl⟩ | ⟨c, v, rfl⟩)
      · change _ ∈ ψ.ker
        rw [LieHom.mem_ker]
        simp only [map_sub, ψ, FreeLieAlgebra.lift_of_apply, map_add, Finsupp.coe_add, Pi.add_apply,
          add_smul, Finset.sum_add_distrib]
        abel
      · change _ ∈ ψ.ker
        rw [LieHom.mem_ker]
        simp only [map_sub, map_smul, ψ, FreeLieAlgebra.lift_of_apply, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, sub_self]
    exact fun x hx => LinearMap.mem_ker.mpr (LieHom.mem_ker.mp (q128 hx))
  let q78 : OMA.S_mo_259890.FreeLieAlgVec k V →ₗ[k] FreeLieAlgebra k (Fin (Module.finrank k V)) :=
    (OMA.S_mo_259890.linearRelIdeal k V).toSubmodule.liftQ ψ.toLinearMap hker
  let q92 : OMA.S_mo_259890.FreeLieAlgVec k V →ₗ⁅k⁆ FreeLieAlgebra k (Fin (Module.finrank k V)) :=
    { q78 with
      map_lie' := fun {x y} => by
        induction x using Submodule.Quotient.induction_on with | H x'
        induction y using Submodule.Quotient.induction_on with | H y'
        change q78 ⁅LieSubmodule.Quotient.mk x', LieSubmodule.Quotient.mk y'⁆ =
          ⁅q78 (LieSubmodule.Quotient.mk x'), q78 (LieSubmodule.Quotient.mk y')⁆
        rw [← LieSubmodule.Quotient.mk_bracket]
        change ψ ⁅x', y'⁆ = ⁅ψ x', ψ y'⁆
        exact ψ.map_lie x' y' }
  let q47 : FreeLieAlgebra k (Fin (Module.finrank k V)) →ₗ⁅k⁆ OMA.S_mo_259890.FreeLieAlgVec k V :=
    FreeLieAlgebra.lift k fun i => OMA.S_mo_259890.ofVec k V (b i)
  let q121 : FreeLieAlgebra k V →ₗ⁅k⁆ OMA.S_mo_259890.FreeLieAlgVec k V :=
    { (OMA.S_mo_259890.linearRelIdeal k V).toSubmodule.mkQ with
      map_lie' := fun {_ _} => rfl }
  have q170 : ∀ x, q47 (q92 x) = x := by
    have q85 : q47.comp ψ = q121 := by
      apply FreeLieAlgebra.hom_ext
      intro v
      simp only [LieHom.comp_apply, ψ, FreeLieAlgebra.lift_of_apply, map_sum, map_smul, q47]
      simp_rw [← (OMA.S_mo_259890.ofVec k V).map_smul]
      rw [← _root_.map_sum (OMA.S_mo_259890.ofVec k V), Module.Basis.sum_repr]
      rfl
    intro x
    induction x using Submodule.Quotient.induction_on with | H x'
    change q47 (ψ x') = q121 x'
    exact LieHom.congr_fun q85 x'
  have q147 : ∀ y, q92 (q47 y) = y := by
    have q85 : q92.comp q47 = LieHom.id := by
      apply FreeLieAlgebra.hom_ext
      intro i
      simp only [LieHom.comp_apply, LieHom.id_apply, q47, FreeLieAlgebra.lift_of_apply]
      change ψ (FreeLieAlgebra.of k (b i)) = FreeLieAlgebra.of k i
      simp [ψ, Module.Basis.repr_self, Finsupp.single_apply]
    exact LieHom.congr_fun q85
  { q92 with
    invFun := q47
    left_inv := q170
    right_inv := q147 }

private lemma q75 (k : Type u_k) (V : Type u_V)
    [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (x : FreeLieAlgebra k V) :
    q6 k V (LieSubmodule.Quotient.mk x) =
      FreeLieAlgebra.lift k
        (fun v => ∑ i, (Module.finBasis k V).repr v i • FreeLieAlgebra.of k i) x :=
  rfl

private lemma q70 (k : Type u_k) (V : Type u_V)
    [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (y : FreeLieAlgebra k (Fin (Module.finrank k V))) :
    (q6 k V).symm y =
      FreeLieAlgebra.lift k (fun i => OMA.S_mo_259890.ofVec k V (Module.finBasis k V i)) y :=
  rfl

private lemma q16 (k : Type u_k) (V : Type u_V)
    [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    ∀ n : ℕ,
      Submodule.map (q6 k V : OMA.S_mo_259890.FreeLieAlgVec k V →ₗ[k] _)
        (OMA.S_mo_259890.liePiece k V n) = q3 k (Fin (Module.finrank k V)) n
  | 0 => by simp [OMA.S_mo_259890.liePiece, q3]
  | 1 => by
      rw [OMA.S_mo_259890.liePiece, q3]
      apply le_antisymm
      · rw [Submodule.map_le_iff_le_comap, LinearMap.range_le_iff_comap, ← Submodule.comap_comp]
        ext v
        simp only [Submodule.mem_comap, LinearMap.comp_apply, Submodule.mem_top, iff_true]
        change (q6 k V) (OMA.S_mo_259890.ofVec k V v) ∈
          Submodule.span k (Set.range (FreeLieAlgebra.of k))
        have hv : (q6 k V) (OMA.S_mo_259890.ofVec k V v) =
            ∑ i, (Module.finBasis k V).repr v i • FreeLieAlgebra.of k i := by
          rw [OMA.S_mo_259890.ofVec]
          exact (q75 k V (FreeLieAlgebra.of k v)).trans
            (FreeLieAlgebra.lift_of_apply _ v)
        rw [hv]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [Submodule.span_le]
        rintro z ⟨i, rfl⟩
        refine ⟨OMA.S_mo_259890.ofVec k V (Module.finBasis k V i), LinearMap.mem_range_self _ _, ?_⟩
        have q167 : (q6 k V).symm (FreeLieAlgebra.of k i) =
            OMA.S_mo_259890.ofVec k V (Module.finBasis k V i) :=
          (q70 k V (FreeLieAlgebra.of k i)).trans
            (FreeLieAlgebra.lift_of_apply _ i)
        rw [← q167]
        exact (q6 k V).apply_symm_apply _
  | n + 2 => by
      have ih := q16 k V (n + 1)
      have ih1 := q16 k V 1
      rw [OMA.S_mo_259890.liePiece, q3, Submodule.map_span]
      congr 1
      ext z
      constructor
      · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        refine ⟨q6 k V x, ?_, q6 k V y, ?_, ?_⟩
        · rw [← ih1]; exact Submodule.mem_map_of_mem hx
        · rw [← ih]; exact Submodule.mem_map_of_mem hy
        · exact (q6 k V).map_lie x y
      · rintro ⟨x', hx', y', hy', rfl⟩
        rw [← ih1] at hx'
        rw [← ih] at hy'
        rcases hx' with ⟨x, hx, rfl⟩
        rcases hy' with ⟨y, hy, rfl⟩
        refine ⟨⁅x, y⁆, ⟨x, hx, y, hy, rfl⟩, (q6 k V).map_lie x y⟩

/-! ## Section 2: Lexicographic Lyndon Words & Chen–Fox–Lyndon Bijection -/

private lemma q104 {α : Type*} [LinearOrder α] (a : α) (l : List α) :
    ([] : List α) < a :: l :=
  (List.lt_iff_lex_lt [] (a :: l)).mpr List.Lex.nil

private lemma q55 {α : Type*} [LinearOrder α] {s t₁ t₂ : List α} (h : t₁ < t₂) :
    s ++ t₁ < s ++ t₂ :=
  (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left (· < ·) ((List.lt_iff_lex_lt _ _).mp h) s)

private lemma q46 {α : Type*} [LinearOrder α] {s t₁ t₂ : List α} (h : t₁ ≤ t₂) :
    s ++ t₁ ≤ s ++ t₂ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (q55 hlt).le

private lemma q105 {α : Type*} [LinearOrder α] {s t₁ t₂ : List α}
    (h : s ++ t₁ < s ++ t₂) : t₁ < t₂ := by
  contrapose! h
  exact q46 h

private lemma q2 {α : Type*} [LinearOrder α] :
    ∀ {u v : List α} (s t : List α), u < v → ¬ u <+: v → u ++ s < v ++ t
  | [], v, _, _, _, hn => (hn List.nil_prefix).elim
  | _ :: _, [], _, _, huv, _ => absurd ((List.lt_iff_lex_lt _ _).mp huv) (fun h => by cases h)
  | a :: u', b :: v', s, t, huv, hn => by
      have hlex : List.Lex (· < ·) (a :: u') (b :: v') := (List.lt_iff_lex_lt _ _).mp huv
      cases hlex with
      | rel hab => exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.rel hab)
      | cons h' =>
          have hn' : ¬ u' <+: v' := fun hp => hn (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
          have hih := q2 s t ((List.lt_iff_lex_lt _ _).mpr h') hn'
          exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.cons ((List.lt_iff_lex_lt _ _).mp hih))

private lemma q25 {α : Type*} [LinearOrder α] :
    ∀ {u v : List α}, u <+: v → u ≠ v → u < v
  | [], [], _, hne => (hne rfl).elim
  | [], b :: v', _, _ => q104 b v'
  | _ :: _, [], hp, _ => by simp at hp
  | a :: u', b :: v', hp, hne => by
      rcases List.cons_prefix_cons.mp hp with ⟨rfl, hp'⟩
      have hne' : u' ≠ v' := fun h => hne (congrArg (a :: ·) h)
      exact (List.lt_iff_lex_lt _ _).mpr
        (List.Lex.cons ((List.lt_iff_lex_lt _ _).mp (q25 hp' hne')))

private lemma q68 {α : Type*} [LinearOrder α] {u v : List α}
    (hlen : u.length = v.length) (h : u < v) : ¬ u <+: v := fun hp =>
  h.ne (hp.eq_of_length hlen)

private lemma q88 {α : Type*} [LinearOrder α] {u₁ u₂ v₁ v₂ : List α}
    (hlen : u₁.length = u₂.length) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    u₁ ++ v₁ ≤ u₂ ++ v₂ := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · exact q46 hv
  · exact (q2 v₁ v₂ hlt (q68 hlen hlt)).le

private def q1 {α : Type*} [LinearOrder α] (w : List α) : Prop :=
  w ≠ [] ∧ ∀ u v : List α, w = u ++ v → u ≠ [] → v ≠ [] → w < v

private lemma q97 {α : Type*} [LinearOrder α] (w : List α) :
    q1 w ↔ w ≠ [] ∧ ∀ i ∈ Finset.Ico 1 w.length, w < w.drop i := by
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun i hi => ?_⟩
    rw [Finset.mem_Ico] at hi
    refine h (w.take i) (w.drop i) (List.take_append_drop i w).symm ?_ ?_
    · intro ht
      have := congrArg List.length ht
      simp [Nat.min_eq_left hi.2.le] at this
      omega
    · intro hd
      have := congrArg List.length hd
      simp at this
      omega
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun u v huv hu hv => ?_⟩
    have h1 : 1 ≤ u.length := List.length_pos_of_ne_nil hu
    have h2 : u.length < w.length := by
      have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
      have := congrArg List.length huv
      simp at this
      omega
    have q131 := h u.length (Finset.mem_Ico.mpr ⟨h1, h2⟩)
    rw [huv, List.drop_left] at q131
    simpa [← huv] using q131

private instance instDecidablePredIsLyndon {α : Type*} [LinearOrder α] :
    DecidablePred (q1 (α := α)) := fun w =>
  decidable_of_iff' _ (q97 w)

private lemma q63 {α : Type*} [LinearOrder α] (a : α) : q1 [a] := by
  refine ⟨List.cons_ne_nil _ _, fun u v huv hu hv => ?_⟩
  have := congrArg List.length huv
  have hu0 : 0 < u.length := List.length_pos_of_ne_nil hu
  have hv0 : 0 < v.length := List.length_pos_of_ne_nil hv
  simp at this
  omega

private lemma q27 {α : Type*} [LinearOrder α] {u v : List α}
    (hu : u ≠ []) (hv : q1 v) (huv : u < v) : u ++ v < v := by
  by_cases hp : u <+: v
  · rcases hp with ⟨t, rfl⟩
    have ht : t ≠ [] := by
      rintro rfl
      simp at huv
    exact q55 (hv.2 u t rfl hu ht)
  · simpa using q2 v [] huv hp

private lemma q106 {α : Type*} [LinearOrder α] {u v : List α}
    (hu : q1 u) (hv : q1 v) (huv : u < v) : q1 (u ++ v) := by
  refine ⟨by simp [hu.1], fun x y hxy hx hy => ?_⟩
  rcases List.append_eq_append_iff.mp hxy.symm with ⟨a', hux, rfl⟩ | ⟨a', rfl, hva⟩
  · by_cases ha' : a' = []
    · subst ha'
      simp only [List.nil_append]
      exact q27 hu.1 hv huv
    · have q164 : u < a' := hu.2 x a' hux hx ha'
      have ha'_len : a'.length < u.length := by
        have hxpos : 0 < x.length := List.length_pos_of_ne_nil hx
        have hlen := congrArg List.length hux
        rw [List.length_append] at hlen
        omega
      have hnp : ¬ u <+: a' := fun hp => absurd hp.length_le (not_le_of_gt ha'_len)
      exact q2 v v q164 hnp
  · by_cases ha' : a' = []
    · subst ha'
      simp only [List.nil_append] at hva
      rw [← hva]
      exact q27 hu.1 hv huv
    · have hvy : v < y := hv.2 a' y hva ha' hy
      exact (q27 hu.1 hv huv).trans hvy

private noncomputable def q44 {α : Type*} [LinearOrder α] (w : List α) : Finset (List α) :=
  (Finset.range w.length).image fun i => w.drop i

private lemma q38 {α : Type*} [LinearOrder α] {w s : List α} :
    s ∈ q44 w ↔ s ≠ [] ∧ s <:+ w := by
  simp only [q44, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨?_, List.drop_suffix i w⟩
    intro hd
    have := congrArg List.length hd
    simp at this
    omega
  · rintro ⟨hs, ⟨u, hu⟩⟩
    refine ⟨u.length, ?_, ?_⟩
    · have hs0 : 0 < s.length := List.length_pos_of_ne_nil hs
      have := congrArg List.length hu
      simp at this
      omega
    · rw [← hu, List.drop_left]

private lemma q90 {α : Type*} [LinearOrder α] {w : List α} (hw : w ≠ []) :
    (q44 w).Nonempty :=
  ⟨w, q38.mpr ⟨hw, List.suffix_rfl⟩⟩

private noncomputable def q17 {α : Type*} [LinearOrder α] (w : List α) (hw : w ≠ []) :
    List α :=
  (q44 w).min' (q90 hw)

private lemma q80 {α : Type*} [LinearOrder α] (w : List α) (hw : w ≠ []) :
    q17 w hw ∈ q44 w :=
  Finset.min'_mem _ _

private lemma q26 {α : Type*} [LinearOrder α] (w : List α) (hw : w ≠ []) :
    q17 w hw ≠ [] :=
  (q38.mp (q80 w hw)).1

private lemma q37 {α : Type*} [LinearOrder α] (w : List α) (hw : w ≠ []) :
    q17 w hw <:+ w :=
  (q38.mp (q80 w hw)).2

private lemma q64 {α : Type*} [LinearOrder α] {w t : List α} (hw : w ≠ [])
    (ht : t ≠ []) (hsuf : t <:+ w) : q17 w hw ≤ t :=
  Finset.min'_le _ _ (q38.mpr ⟨ht, hsuf⟩)

private lemma q62 {α : Type*} [LinearOrder α] (w : List α) (hw : w ≠ []) :
    q1 (q17 w hw) := by
  refine ⟨q26 w hw, fun u v huv hu hv => ?_⟩
  have q162 : v <:+ q17 w hw := ⟨u, huv.symm⟩
  have q161 : v <:+ w := q162.trans (q37 w hw)
  have hle : q17 w hw ≤ v := q64 hw hv q161
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hu0 : 0 < u.length := List.length_pos_of_ne_nil hu
  have hlen := congrArg List.length huv
  rw [← heq, List.length_append] at hlen
  omega

private noncomputable def q10 {α : Type*} [LinearOrder α] (w : List α) :
    Finset (List α) :=
  (Finset.Ico 1 w.length).image fun i => w.drop i

private lemma q21 {α : Type*} [LinearOrder α] {w s : List α} :
    s ∈ q10 w ↔ s ≠ [] ∧ s <:+ w ∧ s ≠ w := by
  simp only [q10, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨?_, List.drop_suffix i w, ?_⟩
    · intro hd
      have := congrArg List.length hd
      simp at this
      omega
    · intro heq
      have := congrArg List.length heq
      simp at this
      omega
  · rintro ⟨hs, ⟨u, hu⟩, hne⟩
    refine ⟨u.length, ⟨?_, ?_⟩, ?_⟩
    · by_contra h0
      have hu0 : u = [] := List.length_eq_zero_iff.mp (by omega)
      subst hu0
      simp at hu
      exact hne hu
    · have hs0 : 0 < s.length := List.length_pos_of_ne_nil hs
      have := congrArg List.length hu
      simp at this
      omega
    · rw [← hu, List.drop_left]

private lemma q20 {α : Type*} [LinearOrder α] {w : List α}
    (hlen : 2 ≤ w.length) : (q10 w).Nonempty :=
  ⟨w.drop 1, Finset.mem_image.mpr ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩⟩

private noncomputable def q4 {α : Type*} [LinearOrder α] (w : List α)
    (hlen : 2 ≤ w.length) : List α × List α :=
  let v := (q10 w).min' (q20 hlen)
  (w.take (w.length - v.length), v)

private lemma q22 {α : Type*} {v w : List α} (hsuf : v <:+ w) :
    w.take (w.length - v.length) ++ v = w := by
  rcases hsuf with ⟨u, hu⟩
  have hlen : u.length = w.length - v.length := by
    have := congrArg List.length hu
    simp at this
    omega
  rw [← hlen, ← hu, List.take_left]

private lemma q19 {α : Type*} [LinearOrder α] {w : List α}
    (hlen : 2 ≤ w.length) :
    (q4 w hlen).1 ++ (q4 w hlen).2 = w ∧
      0 < (q4 w hlen).1.length ∧ 0 < (q4 w hlen).2.length ∧
      (q4 w hlen).1.length < w.length ∧ (q4 w hlen).2.length < w.length := by
  let v := (q10 w).min' (q20 hlen)
  have q89 : v ∈ q10 w := Finset.min'_mem _ _
  rcases q21.mp q89 with ⟨hv_ne, hv_suf, hv_new⟩
  have q33 : w.take (w.length - v.length) ++ v = w := q22 hv_suf
  have q98 : w.take (w.length - v.length) ≠ [] := by
    intro h0
    rw [h0, List.nil_append] at q33
    exact hv_new q33
  have hlen_eq : (w.take (w.length - v.length)).length + v.length = w.length := by
    simpa using congrArg List.length q33
  have h1 : 0 < (w.take (w.length - v.length)).length := List.length_pos_of_ne_nil q98
  have h2 : 0 < v.length := List.length_pos_of_ne_nil hv_ne
  have h3 : (q4 w hlen).1.length < w.length := by
    change (w.take (w.length - v.length)).length < w.length
    omega
  have h4 : (q4 w hlen).2.length < w.length := by
    change v.length < w.length
    omega
  exact ⟨q33, h1, h2, h3, h4⟩

private lemma q51 {α : Type*} [LinearOrder α] {w : List α} (hw : q1 w)
    (hlen : 2 ≤ w.length) :
    let uv := q4 w hlen
    uv.1 ++ uv.2 = w ∧ q1 uv.1 ∧ q1 uv.2 ∧ uv.1 < uv.2 ∧
      ∀ u' v', w = u' ++ v' → u' ≠ [] → v' ≠ [] → uv.2 ≤ v' := by
  let v := (q10 w).min' (q20 hlen)
  let u := w.take (w.length - v.length)
  have q89 : v ∈ q10 w := Finset.min'_mem _ _
  rcases q21.mp q89 with ⟨hv_ne, hv_suf, hv_new⟩
  have q33 : u ++ v = w := q22 hv_suf
  have q98 : u ≠ [] := by
    intro hu0
    rw [hu0, List.nil_append] at q33
    exact hv_new q33
  have q107 : ∀ u' v', w = u' ++ v' → u' ≠ [] → v' ≠ [] → v ≤ v' := by
    intro u' v' heq hu' hv'
    refine Finset.min'_le _ _ (q21.mpr ⟨hv', ⟨u', heq.symm⟩, ?_⟩)
    intro hvw
    have hu'0 : 0 < u'.length := List.length_pos_of_ne_nil hu'
    have q150 := congrArg List.length heq
    rw [hvw, List.length_append] at q150
    omega
  have q53 : q1 v := by
    refine ⟨hv_ne, fun a b hab ha hb => ?_⟩
    have hle : v ≤ b := q107 (u ++ a) b (by rw [← q33, hab, List.append_assoc])
      (by simp [q98]) hb
    refine lt_of_le_of_ne hle ?_
    intro heq
    have ha0 : 0 < a.length := List.length_pos_of_ne_nil ha
    have q151 := congrArg List.length hab
    rw [← heq, List.length_append] at q151
    omega
  have hwv : w < v := hw.2 u v q33.symm q98 hv_ne
  have q144 : u < v := by
    by_contra hle
    rw [not_lt] at hle
    rcases eq_or_lt_of_le hle with hvu_eq | hvu
    · exact lt_asymm hwv (q25 ⟨u, by rw [← q33, hvu_eq]⟩ hv_new)
    · by_cases hp : v <+: u
      · exact lt_asymm hwv (q25 (hp.trans ⟨v, q33⟩) hv_new)
      · have hvw : v < w := by
          simpa [q33] using q2 [] v hvu hp
        exact lt_asymm hwv hvw
  have q108 : q1 u := by
    refine ⟨q98, fun x y hxy hx hy => ?_⟩
    have hwyv : w < y ++ v := hw.2 x (y ++ v) (by rw [← q33, hxy, List.append_assoc]) hx
      (by simp [hy])
    by_contra hle
    rw [not_lt] at hle
    have hyu : y < u := by
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hx0 : 0 < x.length := List.length_pos_of_ne_nil hx
      have q152 : u.length = x.length + y.length := by
        simpa [List.length_append] using congrArg List.length hxy
      rw [heq] at q152
      omega
    by_cases hp : y <+: u
    · rcases hp with ⟨z, hz⟩
      have hz_ne : z ≠ [] := by
        rintro rfl
        simp at hz
        exact hyu.ne hz
      have h1 : y ++ (z ++ v) < y ++ v := by
        rwa [← q33, ← hz, List.append_assoc] at hwyv
      have h2 : z ++ v < v := q105 h1
      have h3 : v ≤ z ++ v := q107 y (z ++ v) (by rw [← q33, ← hz, List.append_assoc]) hy
        (by simp [hv_ne])
      exact absurd h2 (not_lt_of_ge h3)
    · have h4 : y ++ v < u ++ v := q2 v v hyu hp
      rw [q33] at h4
      exact lt_asymm hwyv h4
  exact ⟨q33, q108, q53, q144, q107⟩

private lemma q82 {α : Type*} [LinearOrder α] {u v : List α}
    (hu : q1 u) (hv : q1 v) (huv : u < v)
    (hcond : u.length = 1 ∨ ∀ (h : 2 ≤ u.length), v ≤ (q4 u h).2) :
    ∃ (h : 2 ≤ (u ++ v).length), q4 (u ++ v) h = (u, v) := by
  have hu0 : 0 < u.length := List.length_pos_of_ne_nil hu.1
  have hv0 : 0 < v.length := List.length_pos_of_ne_nil hv.1
  have hlen : 2 ≤ (u ++ v).length := by simp; omega
  refine ⟨hlen, ?_⟩
  let S := q10 (u ++ v)
  let m := S.min' (q20 hlen)
  have q169 : m = v := by
    have q89 : v ∈ S := q21.mpr ⟨hv.1, ⟨u, rfl⟩, fun h => by
      have hlu := congrArg List.length h
      rw [List.length_append] at hlu
      omega⟩
    refine le_antisymm (Finset.min'_le _ _ q89) ?_
    rw [Finset.le_min'_iff]
    intro s hs
    rcases q21.mp hs with ⟨hs_ne, ⟨x, hxs⟩, hs_ne_w⟩
    have q115 : x ≠ [] := by
      rintro rfl
      simp at hxs
      exact hs_ne_w hxs
    rcases List.append_eq_append_iff.mp hxs.symm with ⟨a', _, rfl⟩ | ⟨a', hux, rfl⟩
    · by_cases ha' : a' = []
      · subst ha'; simp
      · exact (hv.2 a' s rfl ha' hs_ne).le
    · by_cases ha' : a' = []
      · subst ha'; simp
      · rcases hcond with hu1 | hle_u2
        · have hx0 : 0 < x.length := List.length_pos_of_ne_nil q115
          have ha'0 : 0 < a'.length := List.length_pos_of_ne_nil ha'
          have := congrArg List.length hux
          simp at this
          omega
        · have hu2 : 2 ≤ u.length := by
            have hx0 : 0 < x.length := List.length_pos_of_ne_nil q115
            have ha'0 : 0 < a'.length := List.length_pos_of_ne_nil ha'
            have := congrArg List.length hux
            simp at this
            omega
          have q23 := q51 hu hu2
          have q145 : (q4 u hu2).2 ≤ a' := q23.2.2.2.2 x a' hux q115 ha'
          have hva' : v ≤ a' := (hle_u2 hu2).trans q145
          rcases eq_or_lt_of_le hva' with rfl | hlt
          · exact (q25 ⟨v, rfl⟩ (fun h => by
              have hlen' := congrArg List.length h
              rw [List.length_append] at hlen'
              omega)).le
          · by_cases hp : v <+: a'
            · exact (q25 (hp.trans ⟨v, rfl⟩) (fun h => by
                have hlen' := congrArg List.length h
                have := List.length_pos_of_ne_nil ha'
                rw [List.length_append] at hlen'
                omega)).le
            · simpa using (q2 [] v hlt hp).le
  change ((u ++ v).take ((u ++ v).length - m.length), m) = (u, v)
  rw [q169]
  simp

private noncomputable def cfl {α : Type*} [LinearOrder α] (w : List α) : List (List α) :=
  if hw : w = [] then []
  else
    let v := q17 w hw
    cfl (w.take (w.length - v.length)) ++ [v]
termination_by w.length
decreasing_by
  have hpos : 0 < (q17 w hw).length := List.length_pos_of_ne_nil (q26 w hw)
  have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
  simp only [List.length_take]
  omega

private lemma q59 {α : Type*} [LinearOrder α] (w : List α) : (cfl w).flatten = w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
      subst hn
      rw [cfl]
      split_ifs with hw
      · simp [hw]
      · simp only [List.flatten_append, List.flatten_singleton]
        have hpos : 0 < (q17 w hw).length :=
          List.length_pos_of_ne_nil (q26 w hw)
        have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
        have q84 : (w.take (w.length - (q17 w hw).length)).length < w.length := by
          simp; omega
        rw [ih _ q84 _ rfl]
        exact q22 (q37 w hw)

private lemma q54 {α : Type*} [LinearOrder α] (w : List α) :
    ∀ x ∈ cfl w, q1 x := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
      subst hn
      rw [cfl]
      split_ifs with hw
      · simp
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · have hpos : 0 < (q17 w hw).length :=
            List.length_pos_of_ne_nil (q26 w hw)
          have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
          have q84 : (w.take (w.length - (q17 w hw).length)).length < w.length := by
            simp; omega
          exact ih _ q84 _ rfl x hx
        · exact q62 w hw

private lemma q114 {α : Type*} [LinearOrder α] (w : List α) :
    (cfl w).Pairwise (· ≥ ·) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
      subst hn
      rw [cfl]
      split_ifs with hw
      · simp
      · have hpos : 0 < (q17 w hw).length :=
          List.length_pos_of_ne_nil (q26 w hw)
        have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
        let v := q17 w hw
        let u := w.take (w.length - v.length)
        have q120 : u.length < w.length := by simp [u, v]; omega
        have ihu := ih _ q120 u rfl
        rw [List.pairwise_append]
        refine ⟨ihu, by simp, fun x hx y hy => ?_⟩
        simp only [List.mem_singleton] at hy
        subst hy
        have q111 : cfl u ≠ [] := List.ne_nil_of_mem hx
        let l₀ := (cfl u).dropLast
        let q76 := (cfl u).getLast q111
        have q94 : cfl u = l₀ ++ [q76] := (List.dropLast_append_getLast q111).symm
        have q93 : v ≤ q76 := by
          have q118 : q1 q76 :=
            q54 u q76 (List.getLast_mem q111)
          have q53 : q1 v := q62 w hw
          have q117 : q76 <:+ u := by
            have := q59 u
            rw [q94, List.flatten_append, List.flatten_singleton] at this
            exact ⟨l₀.flatten, this⟩
          have q146 : q76 ++ v <:+ w := by
            rcases q117 with ⟨p, hp⟩
            refine ⟨p, ?_⟩
            rw [← List.append_assoc, hp]
            exact q22 (q37 w hw)
          have hmin : v ≤ q76 ++ v := q64 hw (by simp [q53.1]) q146
          by_contra hlt
          rw [not_le] at hlt
          exact absurd (q27 q118.1 q53 hlt) (not_lt_of_ge hmin)
        rw [q94] at hx ihu
        rcases List.mem_append.mp hx with hx0 | hxeq
        · have hp := (List.pairwise_append.mp ihu).2.2 x hx0 q76 (List.mem_singleton_self _)
          exact le_trans q93 hp
        · rw [List.mem_singleton] at hxeq
          subst hxeq
          exact q93

private lemma q34 {α : Type*} [LinearOrder α] {v : List α} (hv : q1 v) :
    ∀ l₀ : List (List α), (∀ x ∈ l₀, q1 x) → (∀ x ∈ l₀, v ≤ x) →
      ∀ t : List α, t ≠ [] → t <:+ l₀.flatten ++ v → v ≤ t
  | [], _, _, t, ht, hsuf => by
      simp only [List.flatten_nil, List.nil_append] at hsuf
      rcases hsuf with ⟨p, hp⟩
      by_cases hp0 : p = []
      · subst hp0; simp at hp; rw [hp]
      · exact (hv.2 p t hp.symm hp0 ht).le
  | x :: l₀', hl₀, hge, t, ht, hsuf => by
      simp only [List.flatten_cons, List.append_assoc] at hsuf
      rcases hsuf with ⟨p, hp⟩
      rcases List.append_eq_append_iff.mp hp.symm with ⟨a', hpx, ha't⟩ | ⟨a', hxp, rfl⟩
      · have hsuf' : t <:+ l₀'.flatten ++ v := ⟨a', ha't.symm⟩
        exact q34 hv l₀' (fun z hz => hl₀ z (List.mem_cons_of_mem x hz))
          (fun z hz => hge z (List.mem_cons_of_mem x hz)) t ht hsuf'
      · have q142 : q1 x := hl₀ x (List.mem_cons_self)
        have hvx : v ≤ x := hge x (List.mem_cons_self)
        by_cases ha' : a' = []
        · subst ha'
          simp only [List.nil_append]
          exact q34 hv l₀' (fun z hz => hl₀ z (List.mem_cons_of_mem x hz))
            (fun z hz => hge z (List.mem_cons_of_mem x hz)) (l₀'.flatten ++ v)
            (by simp [hv.1]) List.suffix_rfl
        · have hxa' : x ≤ a' := by
            by_cases hp0 : p = []
            · subst hp0; simp at hxp; rw [hxp]
            · exact (q142.2 p a' hxp hp0 ha').le
          have hva' : v ≤ a' := hvx.trans hxa'
          have hne_tail : l₀'.flatten ++ v ≠ [] := by simp [hv.1]
          rcases eq_or_lt_of_le hva' with rfl | hlt
          · exact (q25 ⟨l₀'.flatten ++ v, rfl⟩ (by simp [hv.1])).le
          · by_cases hpref : v <+: a'
            · exact (q25 (hpref.trans ⟨l₀'.flatten ++ v, rfl⟩) (fun h => by
                have hhl := congrArg List.length h
                have := List.length_pos_of_ne_nil ha'
                rw [List.length_append, List.length_append] at hhl
                omega)).le
            · simpa [List.append_assoc] using (q2 [] (l₀'.flatten ++ v) hlt hpref).le

private lemma q95 {α : Type*} [LinearOrder α] (l : List (List α))
    (hl : ∀ x ∈ l, q1 x) (hp : l.Pairwise (· ≥ ·)) : cfl l.flatten = l := by
  induction l using List.reverseRecOn with
  | nil => simp [cfl]
  | append_singleton l₀ v ih =>
      have q53 : q1 v := hl v (by simp)
      have hl₀ : ∀ x ∈ l₀, q1 x := fun x hx => hl x (List.mem_append_left _ hx)
      have q109 := List.pairwise_append.mp hp
      have hge : ∀ x ∈ l₀, v ≤ x := fun x hx => q109.2.2 x hx v (List.mem_singleton_self _)
      have hw : l₀.flatten ++ v ≠ [] := by simp [q53.1]
      have q136 : q17 (l₀.flatten ++ v) hw = v := by
        refine le_antisymm ?_ ?_
        · exact q64 hw q53.1 ⟨l₀.flatten, rfl⟩
        · exact q34 q53 l₀ hl₀ hge _ (q26 _ hw)
            (q37 _ hw)
      have hfl : (l₀ ++ [v]).flatten = l₀.flatten ++ v := by simp
      rw [hfl, cfl, dif_neg hw]
      dsimp only
      rw [q136]
      have q166 : (l₀.flatten ++ v).take ((l₀.flatten ++ v).length - v.length) = l₀.flatten := by
        simp
      rw [q166, ih hl₀ q109.1]

private lemma q52 {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, q69, _, _ => absurd q69.length_eq (by simp)
  | _ :: _, [], q69, _, _ => absurd q69.length_eq (by simp)
  | a :: l₁', b :: l₂', q69, hp₁, hp₂ => by
      have q155 : a ∈ b :: l₂' := q69.subset List.mem_cons_self
      have q154 : b ∈ a :: l₁' := q69.symm.subset List.mem_cons_self
      have hba : a ≤ b := by
        rcases List.mem_cons.mp q155 with rfl | ha'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp₂).1 a ha'
      have hab : b ≤ a := by
        rcases List.mem_cons.mp q154 with rfl | hb'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp₁).1 b hb'
      obtain rfl := le_antisymm hba hab
      congr 1
      exact q52 ((List.perm_cons a).mp q69)
        (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2

private lemma q40 {α : Type*} [LinearOrder α] (c : α → ℕ) :
    ∀ l : List α, l.Pairwise (· ≥ ·) →
      (l.flatMap fun x => List.replicate (c x) x).Pairwise (· ≥ ·)
  | [], _ => by simp
  | a :: l', hp => by
      rw [List.flatMap_cons, List.pairwise_append]
      rcases List.pairwise_cons.mp hp with ⟨ha_l', hl'⟩
      refine ⟨?_, q40 c l' hl', fun x hx y hy => ?_⟩
      · simp only [List.pairwise_replicate]
        exact Or.inr le_rfl
      · rw [List.mem_replicate] at hx
        rw [List.mem_flatMap] at hy
        rcases hy with ⟨z, hz, hyz⟩
        rw [List.mem_replicate] at hyz
        rw [hx.2, hyz.2]
        exact ha_l' z hz

private abbrev q5 (d : ℕ) := { w : List (Fin d) // q1 w }

private def q7 {d : ℕ} (m : q5 d →₀ ℕ) : ℕ :=
  m.sum fun w c => c * w.1.length

private lemma q61 {d : ℕ} (w : q5 d) :
    q7 (Finsupp.single w 1) = w.1.length := by
  simp [q7]

private lemma q71 {d : ℕ} (m₁ m₂ : q5 d →₀ ℕ) :
    q7 (m₁ + m₂) = q7 m₁ + q7 m₂ := by
  classical
  simp only [q7]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

private noncomputable def q13 {d : ℕ} : List (List (Fin d)) → (q5 d →₀ ℕ)
  | [] => 0
  | x :: l => (if h : q1 x then Finsupp.single ⟨x, h⟩ 1 else 0) + q13 l

private lemma q32 {d : ℕ} :
    ∀ (l : List (List (Fin d))), (∀ x ∈ l, q1 x) →
      ∀ y : q5 d, q13 l y = l.count y.1
  | [], _, y => by simp [q13]
  | x :: l', hl, y => by
      have hx : q1 x := hl x List.mem_cons_self
      have hl' := fun z hz => hl z (List.mem_cons_of_mem x hz)
      simp only [q13, dif_pos hx, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
        q32 l' hl' y, List.count_cons]
      by_cases hxy : x = y.1
      · have hxy' : (⟨x, hx⟩ : q5 d) = y := Subtype.ext hxy
        simp [hxy, Nat.add_comm]
      · have hxy' : (⟨x, hx⟩ : q5 d) ≠ y := fun h => hxy (congrArg Subtype.val h)
        simp [hxy, hxy']

private lemma q30 {d : ℕ} :
    ∀ (l : List (List (Fin d))), (∀ x ∈ l, q1 x) →
      q7 (q13 l) = l.flatten.length
  | [], _ => by simp [q13, q7]
  | x :: l', hl => by
      have hx : q1 x := hl x List.mem_cons_self
      have hl' := fun z hz => hl z (List.mem_cons_of_mem x hz)
      simp only [q13, dif_pos hx, q71, q61,
        q30 l' hl', List.flatten_cons, List.length_append]

private noncomputable def q18 {d : ℕ} (m : q5 d →₀ ℕ) : List (List (Fin d)) :=
  let s : Finset (List (Fin d)) := m.support.image Subtype.val
  (s.sort (· ≥ ·)).flatMap fun w => List.replicate (if h : q1 w then m ⟨w, h⟩ else 0) w

private lemma q14 {d : ℕ} (m : q5 d →₀ ℕ) :
    ∀ x ∈ q18 m, q1 x := by
  intro x hx
  simp only [q18, List.mem_flatMap, Finset.mem_sort, Finset.mem_image,
    Finsupp.mem_support_iff, List.mem_replicate] at hx
  rcases hx with ⟨w, ⟨⟨y, hy_lyn⟩, _, rfl⟩, _, rfl⟩
  exact hy_lyn

private lemma q36 {d : ℕ} (m : q5 d →₀ ℕ) :
    (q18 m).Pairwise (· ≥ ·) :=
  q40 _ _ (Finset.pairwise_sort _ _)

private lemma q42 {α : Type*} [DecidableEq α] (c : α → ℕ) :
    ∀ (l : List α), l.Nodup → ∀ y : α,
      (l.flatMap fun w => List.replicate (c w) w).count y = if y ∈ l then c y else 0
  | [], _, y => by simp
  | a :: l', hnod, y => by
      rcases List.nodup_cons.mp hnod with ⟨ha_not, hl'⟩
      rw [List.flatMap_cons, List.count_append, List.count_replicate,
        q42 c l' hl' y]
      by_cases hay : y = a
      · subst hay
        simp [ha_not]
      · simp [hay, Ne.symm hay]

private lemma q43 {d : ℕ} (m : q5 d →₀ ℕ) (y : q5 d) :
    (q18 m).count y.1 = m y := by
  have hc : (q18 m).count y.1 =
      if y.1 ∈ (m.support.image Subtype.val).sort (· ≥ ·) then
        (if h : q1 y.1 then m ⟨y.1, h⟩ else 0)
      else 0 := by
    convert q42 (fun w => if h : q1 w then m ⟨w, h⟩ else 0)
      ((m.support.image Subtype.val).sort (· ≥ ·)) (Finset.sort_nodup _ _) y.1
    · rfl
  rw [hc]
  simp only [Finset.mem_sort]
  by_cases hex : y.1 ∈ m.support.image Subtype.val
  · rw [if_pos hex, dif_pos y.2]
  · rw [if_neg hex]
    by_contra hnz
    exact hex (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr (Ne.symm hnz)))

private noncomputable def q132 (d n : ℕ) :
    { w : List (Fin d) // w.length = n } ≃ { m : q5 d →₀ ℕ // q7 m = n } where
  toFun w := ⟨q13 (cfl w.1), by
    rw [q30 _ (q54 w.1), q59, w.2]⟩
  invFun m := ⟨(q18 m.1).flatten, by
    have hfl := q59 (q18 m.1).flatten
    rw [q95 _ (q14 m.1) (q36 m.1)] at hfl
    have hdeg := q30 (q18 m.1) (q14 m.1)
    have heq : q13 (q18 m.1) = m.1 := by
      ext y
      rw [q32 _ (q14 m.1) y, q43]
    rw [← hdeg, heq, m.2]⟩
  left_inv w := by
    ext1
    dsimp only
    have q69 : (q18 (q13 (cfl w.1))).Perm (cfl w.1) := by
      rw [List.perm_iff_count]
      intro x
      by_cases hx : q1 x
      · have h1 := q43 (q13 (cfl w.1)) ⟨x, hx⟩
        rw [q32 _ (q54 w.1)] at h1
        exact h1
      · rw [List.count_eq_zero_of_not_mem (fun hm => hx (q14 _ _ hm)),
          List.count_eq_zero_of_not_mem (fun hm => hx (q54 _ _ hm))]
    have heq := q52 q69 (q36 _) (q114 _)
    rw [heq, q59]
  right_inv m := by
    ext y
    dsimp only
    rw [q95 _ (q14 m.1) (q36 m.1),
      q32 _ (q14 m.1) y, q43]

/-! ## Section 3: Lyndon Basis of `FreeLieAlgebra k (Fin d)` -/

private noncomputable def q11 (k : Type u_k) (d : ℕ) [Field k] :
    ∀ n : ℕ, { w : List (Fin d) // w.length ≤ n } → FreeLieAlgebra k (Fin d)
  | 0, _ => 0
  | n + 1, ⟨w, hw⟩ =>
      if h0 : w = [] then 0
      else if h1 : w.length = 1 then
        FreeLieAlgebra.of k (w.head h0)
      else
        have hlen : 2 ≤ w.length := by
          have := List.length_pos_of_ne_nil h0
          omega
        have hl := Nat.le_of_lt_succ ((q19 hlen).2.2.2.1.trans_le hw)
        have hr := Nat.le_of_lt_succ ((q19 hlen).2.2.2.2.trans_le hw)
        ⁅q11 k d n ⟨(q4 w hlen).1, hl⟩,
          q11 k d n ⟨(q4 w hlen).2, hr⟩⁆

private lemma q31 {k : Type u_k} {d : ℕ} [Field k] :
    ∀ (n m : ℕ) (w : List (Fin d)) (hn : w.length ≤ n) (hm : w.length ≤ m),
      q11 k d n ⟨w, hn⟩ = q11 k d m ⟨w, hm⟩
  | 0, 0, _, _, _ => rfl
  | 0, m + 1, w, hn, hm => by
      have hw : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)
      simp [q11, hw]
  | n + 1, 0, w, hn, hm => by
      have hw : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hm)
      simp [q11, hw]
  | n + 1, m + 1, w, hn, hm => by
      simp only [q11]
      split_ifs with h0 h1
      · rfl
      · rfl
      · have hlen : 2 ≤ w.length := by
          have := List.length_pos_of_ne_nil h0
          omega
        have hl := q19 hlen
        congr 1
        · exact q31 n m _ _ _
        · exact q31 n m _ _ _

private noncomputable def q0 {k : Type u_k} {d : ℕ} [Field k]
    (w : List (Fin d)) : FreeLieAlgebra k (Fin d) :=
  q11 k d w.length ⟨w, le_rfl⟩

private lemma q96 {k : Type u_k} {d : ℕ} [Field k] :
    q0 (k := k) (d := d) [] = 0 :=
  rfl

private lemma q28 {k : Type u_k} {d : ℕ} [Field k] (a : Fin d) :
    q0 (k := k) [a] = FreeLieAlgebra.of k a := by
  simp [q0, q11]

private lemma q29 {k : Type u_k} {d : ℕ} [Field k] {w : List (Fin d)}
    (hlen : 2 ≤ w.length) :
    q0 (k := k) w =
      ⁅q0 (k := k) (q4 w hlen).1,
        q0 (k := k) (q4 w hlen).2⁆ := by
  rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [q0, List.length_cons]
    rw [q11]
    have h0 : a :: b :: t ≠ [] := List.cons_ne_nil _ _
    have h1 : (a :: b :: t).length ≠ 1 := by simp
    rw [dif_neg h0, dif_neg h1]
    exact congrArg₂ (fun x y : FreeLieAlgebra k (Fin d) => ⁅x, y⁆)
      (q31 _ _ _ _ le_rfl) (q31 _ _ _ _ le_rfl)

private lemma q39 {k : Type u_k} {d : ℕ} [Field k] :
    ∀ w : List (Fin d), q0 (k := k) w ∈ q3 k (Fin d) w.length := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
      subst hn
      rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp [q96, q3]
      · simp only [q28, List.length_singleton, q3]
        exact Submodule.subset_span ⟨a, rfl⟩
      · have hlen : 2 ≤ (a :: b :: t).length := by simp
        rw [q29 hlen]
        have hl := q19 hlen
        have h1 : q0 (k := k) (q4 (a :: b :: t) hlen).1 ∈
            q3 k (Fin d) (q4 (a :: b :: t) hlen).1.length :=
          ih _ hl.2.2.2.1 _ rfl
        have h2 : q0 (k := k) (q4 (a :: b :: t) hlen).2 ∈
            q3 k (Fin d) (q4 (a :: b :: t) hlen).2.length :=
          ih _ hl.2.2.2.2 _ rfl
        have hsum : (q4 (a :: b :: t) hlen).1.length +
            (q4 (a :: b :: t) hlen).2.length = (a :: b :: t).length := by
          simpa using congrArg List.length hl.1
        rw [← hsum]
        exact q12 _ _ _ h1 _ h2

private noncomputable def q41 (k : Type u_k) (d : ℕ) [Field k] :
    { f : FreeLieAlgebra k (Fin d) →ₗ[k] FreeAlgebra k (Fin d) //
      (∀ x y, f ⁅x, y⁆ = f x * f y - f y * f x) ∧
      (∀ a, f (FreeLieAlgebra.of k a) = FreeAlgebra.ι k a) } :=
  letI : LieRing (FreeAlgebra k (Fin d)) := LieRing.ofAssociativeRing
  let f := FreeLieAlgebra.lift k (FreeAlgebra.ι k : Fin d → FreeAlgebra k (Fin d))
  ⟨f.toLinearMap, fun x y => f.map_lie x y, fun a => FreeLieAlgebra.lift_of_apply _ a⟩

private noncomputable def q8 (k : Type u_k) (d : ℕ) [Field k] :
    FreeLieAlgebra k (Fin d) →ₗ[k] MonoidAlgebra k (FreeMonoid (Fin d)) :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := k) (X := Fin d)).toLinearMap.comp
    (q41 k d).1

private noncomputable def q9 {k : Type u_k} {d : ℕ} [Field k]
    (x : FreeLieAlgebra k (Fin d)) (s : List (Fin d)) : k :=
  (q8 k d x).coeff (FreeMonoid.ofList s)

private lemma q60 {k : Type u_k} {d : ℕ} [Field k]
    (x y : FreeLieAlgebra k (Fin d)) :
    q8 k d ⁅x, y⁆ =
      q8 k d x * q8 k d y - q8 k d y * q8 k d x := by
  simp only [q8, LinearMap.comp_apply, (q41 k d).2.1 x y,
    AlgEquiv.toLinearMap_apply, map_sub, map_mul]

private lemma wordCoeff_add {k : Type u_k} {d : ℕ} [Field k]
    (x y : FreeLieAlgebra k (Fin d)) (s : List (Fin d)) :
    q9 (x + y) s = q9 x s + q9 y s := by
  simp [q9, map_add]

private lemma q77 {k : Type u_k} {d : ℕ} [Field k]
    (c : k) (x : FreeLieAlgebra k (Fin d)) (s : List (Fin d)) :
    q9 (c • x) s = c * q9 x s := by
  simp [q9, map_smul]

private lemma q112 {k : Type u_k} {d : ℕ} [Field k] {ι : Type*} (S : Finset ι)
    (f : ι → FreeLieAlgebra k (Fin d)) (s : List (Fin d)) :
    q9 (∑ i ∈ S, f i) s = ∑ i ∈ S, q9 (f i) s := by
  simp [q9, map_sum, MonoidAlgebra.coeff_sum]

private lemma q57 {k : Type u_k} {d : ℕ} [Field k]
    {f g : MonoidAlgebra k (FreeMonoid (Fin d))} {u v : List (Fin d)}
    (hf : ∀ a, f.coeff (FreeMonoid.ofList a) ≠ 0 → a.length = u.length ∧ u ≤ a)
    (hg : ∀ b, g.coeff (FreeMonoid.ofList b) ≠ 0 → b.length = v.length ∧ v ≤ b)
    {s : List (Fin d)} (hs : (f * g).coeff (FreeMonoid.ofList s) ≠ 0) :
    s.length = u.length + v.length ∧ u ++ v ≤ s := by
  classical
  rw [MonoidAlgebra.coeff_mul] at hs
  have hex : ∃ m₁ ∈ f.coeff.support, ∃ m₂ ∈ g.coeff.support, m₁ * m₂ = FreeMonoid.ofList s := by
    by_contra hnone
    push Not at hnone
    apply hs
    change ∑ m₁ ∈ f.coeff.support, ∑ m₂ ∈ g.coeff.support,
      (if m₁ * m₂ = FreeMonoid.ofList s then f.coeff m₁ * g.coeff m₂ else 0) = 0
    exact Finset.sum_eq_zero fun m₁ hm₁ => Finset.sum_eq_zero fun m₂ hm₂ =>
      if_neg (hnone m₁ hm₁ m₂ hm₂)
  rcases hex with ⟨m₁, hm₁, m₂, hm₂, hmul⟩
  have hm₁' : f.coeff (FreeMonoid.ofList m₁.toList) ≠ 0 := by simpa using hm₁
  have hm₂' : g.coeff (FreeMonoid.ofList m₂.toList) ≠ 0 := by simpa using hm₂
  rcases hf m₁.toList hm₁' with ⟨hl₁, hle₁⟩
  rcases hg m₂.toList hm₂' with ⟨hl₂, hle₂⟩
  have hseq : m₁.toList ++ m₂.toList = s := by
    simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hmul
  rw [← hseq]
  exact ⟨by simp [hl₁, hl₂], q88 hl₁.symm hle₁ hle₂⟩

private lemma q101 {k : Type u_k} {d : ℕ} [Field k]
    {f g : MonoidAlgebra k (FreeMonoid (Fin d))} {m n : ℕ}
    (hf : ∀ a, f.coeff (FreeMonoid.ofList a) ≠ 0 → a.length = m)
    (hg : ∀ b, g.coeff (FreeMonoid.ofList b) ≠ 0 → b.length = n)
    {u v : List (Fin d)} (hu : u.length = m) (_hv : v.length = n) :
    (f * g).coeff (FreeMonoid.ofList (u ++ v)) =
      f.coeff (FreeMonoid.ofList u) * g.coeff (FreeMonoid.ofList v) := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  rw [Finsupp.sum_eq_single (FreeMonoid.ofList u) ?_ (by simp)]
  · rw [Finsupp.sum_eq_single (FreeMonoid.ofList v) ?_ (by simp)]
    · simp [FreeMonoid.ofList_append]
    · intro b hb hbv
      by_cases hbg : g.coeff b = 0
      · simp [hbg]
      · have hbl : b.toList.length = n := hg b.toList (by simpa using hbg)
        rw [if_neg]
        intro heq
        have := congrArg FreeMonoid.toList heq
        simp only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList] at this
        have := List.append_cancel_left this
        exact hbv (FreeMonoid.toList.injective (by simpa))
  · intro a ha hau
    change ∑ b ∈ g.coeff.support,
      (if a * b = FreeMonoid.ofList (u ++ v) then f.coeff a * g.coeff b else 0) = 0
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases haf : f.coeff a = 0
    · simp [haf]
    · have hal : a.toList.length = m := hf a.toList (by simpa using haf)
      rw [if_neg]
      intro heq
      have := congrArg FreeMonoid.toList heq
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList] at this
      have haeq := congrArg (List.take m) this
      have q173 : List.take m (FreeMonoid.toList a ++ FreeMonoid.toList b) = FreeMonoid.toList a := by
        rw [← hal, List.take_left]
      have q172 : List.take m (u ++ v) = u := by
        rw [← hu, List.take_left]
      rw [q173, q172] at haeq
      exact hau (FreeMonoid.toList.injective (by simpa using haeq))

private lemma q49 {k : Type u_k} {d : ℕ} [Field k] :
    ∀ w : List (Fin d), q1 w →
      q9 (q0 (k := k) w) w = 1 ∧
        ∀ s : List (Fin d), q9 (q0 (k := k) w) s ≠ 0 →
          s.length = w.length ∧ w ≤ s := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
      subst hn
      intro hw
      rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
      · exact absurd rfl hw.1
      · have q135 : q8 k d (q0 (k := k) [a]) =
            MonoidAlgebra.single (FreeMonoid.of a) (1 : k) := by
          rw [q28]
          simp only [q8, LinearMap.comp_apply, (q41 k d).2.2 a,
            AlgEquiv.toLinearMap_apply, FreeAlgebra.equivMonoidAlgebraFreeMonoid,
            AlgEquiv.ofAlgHom_apply, FreeAlgebra.lift_ι_apply, MonoidAlgebra.of_apply]
        simp only [q9, q135, List.length_singleton]
        constructor
        · rw [FreeMonoid.of, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        · intro s hs
          by_cases heq : FreeMonoid.of a = FreeMonoid.ofList s
          · have hse : [a] = s := congrArg FreeMonoid.toList heq
            subst hse
            exact ⟨rfl, le_rfl⟩
          · rw [MonoidAlgebra.coeff_single] at hs
            simp [heq] at hs
      · have hlen : 2 ≤ (a :: b :: t).length := by simp
        have q23 := q51 hw hlen
        set u := (q4 (a :: b :: t) hlen).1
        set v := (q4 (a :: b :: t) hlen).2
        have hl := q19 hlen
        obtain ⟨ihu_c, ihu_s⟩ := ih u.length hl.2.2.2.1 u rfl q23.2.1
        obtain ⟨ihv_c, ihv_s⟩ := ih v.length hl.2.2.2.2 v rfl q23.2.2.1
        have q130 : ∀ s, (q8 k d (q0 u) *
            q8 k d (q0 v)).coeff (FreeMonoid.ofList s) ≠ 0 →
            s.length = (a :: b :: t).length ∧ (a :: b :: t) ≤ s := by
          intro s hs
          have h := q57 ihu_s ihv_s hs
          rwa [← q23.1, List.length_append]
        have q110 : ∀ s, (q8 k d (q0 v) *
            q8 k d (q0 u)).coeff (FreeMonoid.ofList s) ≠ 0 →
            s.length = (a :: b :: t).length ∧ (a :: b :: t) < s := by
          intro s hs
          have h := q57 ihv_s ihu_s hs
          have q102 : u ++ v < v ++ u := by
            have h1 : u ++ v < v := q27 q23.2.1.1 q23.2.2.1 q23.2.2.2.1
            have hnp : ¬ (u ++ v) <+: v := fun hp => by
              have hle_len : u.length + v.length ≤ v.length := by
                simpa [List.length_append] using hp.length_le
              have hu0 : 0 < u.length := hl.2.1
              omega
            simpa using q2 [] u h1 hnp
          rw [q23.1] at q102
          have q127 : u.length + v.length = (a :: b :: t).length := by
            change (q4 (a :: b :: t) hlen).1.length +
              (q4 (a :: b :: t) hlen).2.length = _
            rw [← List.length_append, q23.1]
          exact ⟨by rw [h.1, Nat.add_comm, q127], q102.trans_le h.2⟩
        have q129 : (q8 k d (q0 v) *
            q8 k d (q0 u)).coeff (FreeMonoid.ofList (a :: b :: t)) = 0 := by
          by_contra hne
          exact (q110 _ hne).2.ne rfl
        rw [q29 hlen,
          show (q4 (a :: b :: t) hlen).1 = u from rfl,
          show (q4 (a :: b :: t) hlen).2 = v from rfl]
        constructor
        · simp only [q9, q60, MonoidAlgebra.coeff_sub, Finsupp.coe_sub,
            Pi.sub_apply, q129, sub_zero]
          have heq := q101 (fun s hs => (ihu_s s hs).1) (fun s hs => (ihv_s s hs).1)
            rfl rfl
          rw [q23.1] at heq
          rw [heq]
          change q9 (q0 (k := k) u) u * q9 (q0 (k := k) v) v = 1
          rw [ihu_c, ihv_c, mul_one]
        · intro s hs
          simp only [q9, q60, MonoidAlgebra.coeff_sub, Finsupp.coe_sub,
            Pi.sub_apply] at hs
          by_cases h1 : (q8 k d (q0 u) *
              q8 k d (q0 v)).coeff (FreeMonoid.ofList s) = 0
          · rw [h1, zero_sub, neg_ne_zero] at hs
            have h := q110 s hs
            exact ⟨h.1, h.2.le⟩
          · exact q130 s h1

private lemma q86 {k : Type u_k} {d : ℕ} [Field k]
    {S : Finset (q5 d)} {c : q5 d → k}
    (_hc : ∀ w ∈ S, c w ≠ 0) (hne : S.Nonempty) :
    ∃ w₀ ∈ S, (∀ w ∈ S, w₀.1 ≤ w.1) ∧
      q9 (∑ w ∈ S, c w • q0 (k := k) w.1) w₀.1 = c w₀ := by
  let q116 : Finset (List (Fin d)) := S.image Subtype.val
  have q156 : q116.Nonempty := hne.image Subtype.val
  let m := q116.min' q156
  have q149 : m ∈ q116 := Finset.min'_mem _ _
  rcases Finset.mem_image.mp q149 with ⟨w₀, hw₀, hw₀m⟩
  refine ⟨w₀, hw₀, fun w hw => ?_, ?_⟩
  · rw [hw₀m]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw)
  · rw [q112, Finset.sum_eq_single w₀]
    · rw [q77, (q49 w₀.1 w₀.2).1, mul_one]
    · intro w hw hne'
      rw [q77]
      have q143 : w₀.1 < w.1 := by
        refine lt_of_le_of_ne ?_ (fun heq => hne' (Subtype.ext heq.symm))
        rw [hw₀m]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw)
      have q160 : q9 (q0 (k := k) w.1) w₀.1 = 0 := by
        by_contra hnz
        exact absurd q143 (not_lt_of_ge ((q49 w.1 w.2).2 w₀.1 hnz).2)
      rw [q160, mul_zero]
    · intro hnot
      exact absurd hw₀ hnot

private lemma q66 (k : Type u_k) (d : ℕ) [Field k] :
    LinearIndependent k (fun w : q5 d => q0 (k := k) w.1) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg w hw
  by_contra hgw
  let s' := s.filter fun x => g x ≠ 0
  have hne : s'.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hw, hgw⟩⟩
  have hsum : ∑ x ∈ s', g x • q0 (k := k) x.1 = 0 := by
    rw [← hg]
    dsimp only [s']
    exact Finset.sum_filter_of_ne (s := s) (p := fun x => g x ≠ 0)
      (f := fun x => g x • q0 (k := k) x.1)
      (fun x _ hnz h0 => hnz (by rw [h0, zero_smul]))
  obtain ⟨w₀, hw₀, _, hcoeff⟩ := q86
    (fun x hx => (Finset.mem_filter.mp hx).2) hne
  rw [hsum] at hcoeff
  have hz : q9 (0 : FreeLieAlgebra k (Fin d)) w₀.1 = 0 := by simp [q9]
  rw [hz] at hcoeff
  exact (Finset.mem_filter.mp hw₀).2 hcoeff.symm

private lemma q87 (k : Type u_k) (d : ℕ) [Field k] :
    ∀ n : ℕ, ∀ u v : List (Fin d), q1 u → q1 v → u < v → u.length + v.length = n →
      ⁅q0 (k := k) u, q0 (k := k) v⁆ ∈
        Submodule.span k
          { z : FreeLieAlgebra k (Fin d) |
            ∃ w : List (Fin d), q1 w ∧ w.length = n ∧ u ++ v ≤ w ∧ z = q0 w } := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih_n =>
      let W := { z : List (Fin d) // z.length = n }
      let eW : W ≃ (Fin n → Fin d) :=
        { toFun := fun w i => w.1.get ⟨i.1, by rw [w.2]; exact i.2⟩
          invFun := fun f => ⟨List.ofFn f, by simp⟩
          left_inv := fun w => Subtype.ext (List.ext_get (by simp [w.2]) (fun i hi _ => by simp))
          right_inv := fun f => by ext i; simp }
      have : Finite W := Finite.of_equiv (Fin n → Fin d) eW.symm
      have hwf : WellFounded (α := OrderDual W ×ₗ ℕ) (· < ·) := wellFounded_lt
      intro u v hu hv huv hlen
      let p0 : OrderDual W ×ₗ ℕ := toLex (OrderDual.toDual ⟨u ++ v, by simpa using hlen⟩, u.length)
      have q168 : ∀ p : OrderDual W ×ₗ ℕ, ∀ u' v' : List (Fin d),
          q1 u' → q1 v' → u' < v' → (hlen' : u'.length + v'.length = n) →
          p = toLex (OrderDual.toDual ⟨u' ++ v', by simpa using hlen'⟩, u'.length) →
          ⁅q0 (k := k) u', q0 (k := k) v'⁆ ∈
            Submodule.span k
              { z : FreeLieAlgebra k (Fin d) |
                ∃ w : List (Fin d), q1 w ∧ w.length = n ∧ u' ++ v' ≤ w ∧ z = q0 w } := by
        intro p
        refine hwf.induction (C := fun q => ∀ u' v' : List (Fin d),
          q1 u' → q1 v' → u' < v' → ∀ (hlen' : u'.length + v'.length = n),
          q = toLex (OrderDual.toDual ⟨u' ++ v', by simpa using hlen'⟩, u'.length) →
          ⁅q0 (k := k) u', q0 (k := k) v'⁆ ∈
            Submodule.span k
              { z : FreeLieAlgebra k (Fin d) |
                ∃ w : List (Fin d), q1 w ∧ w.length = n ∧ u' ++ v' ≤ w ∧ z = q0 w }) p
          (fun q ih_q => ?_)
        intro u' v' hu' hv' huv' hlen' hq
        by_cases hbase : u'.length = 1 ∨ ∀ (h : 2 ≤ u'.length), v' ≤ (q4 u' h).2
        · obtain ⟨hlen2, q94⟩ := q82 hu' hv' huv' hbase
          have heq : ⁅q0 (k := k) u', q0 (k := k) v'⁆ =
              q0 (k := k) (u' ++ v') := by
            rw [q29 hlen2, q94]
          rw [heq]
          exact Submodule.subset_span
            ⟨u' ++ v', q106 hu' hv' huv', by simpa using hlen', le_rfl, rfl⟩
        · push Not at hbase
          rcases hbase with ⟨hu'1, hu'2, hlt_u2v⟩
          have q23 := q51 hu' hu'2
          set u₁ := (q4 u' hu'2).1
          set u₂ := (q4 u' hu'2).2
          have hl_u := q19 hu'2
          have q165 : q0 (k := k) u' =
              ⁅q0 (k := k) u₁, q0 (k := k) u₂⁆ :=
            q29 hu'2
          have hjac : ⁅q0 (k := k) u', q0 (k := k) v'⁆ =
              ⁅q0 (k := k) u₁,
                ⁅q0 (k := k) u₂, q0 (k := k) v'⁆⁆ -
                ⁅q0 (k := k) u₂,
                  ⁅q0 (k := k) u₁, q0 (k := k) v'⁆⁆ := by
            rw [q165]
            exact eq_sub_of_add_eq (leibniz_lie _ _ _).symm
          rw [hjac]
          refine Submodule.sub_mem _ ?_ ?_
          · have hm₁ : u₂.length + v'.length < n := by
              have : u₁.length + u₂.length = u'.length := by simpa using congrArg List.length q23.1
              have : 0 < u₁.length := hl_u.2.1
              omega
            have h2v := ih_n (u₂.length + v'.length) hm₁ u₂ v' q23.2.2.1 hv' hlt_u2v rfl
            refine Submodule.span_induction
              (p := fun y _ => ⁅q0 (k := k) u₁, y⁆ ∈
                Submodule.span k { z : FreeLieAlgebra k (Fin d) |
                  ∃ w, q1 w ∧ w.length = n ∧ u' ++ v' ≤ w ∧ z = q0 (k := k) w })
              ?_ ?_ ?_ ?_ h2v
            · rintro _ ⟨w', hw'_lyn, hw'_len, hw'_le, rfl⟩
              have hu1_lt_w' : u₁ < w' := by
                have h12 : u₁ < u₂ ++ v' := by
                  by_cases hp : u₁ <+: u₂
                  · exact q25 (hp.trans ⟨v', rfl⟩) (fun h => by
                      have hv0 := List.length_pos_of_ne_nil hv'.1
                      have hpu := hp.length_le
                      have hlh := congrArg List.length h
                      rw [List.length_append] at hlh
                      omega)
                  · simpa using q2 [] v' q23.2.2.2.1 hp
                exact h12.trans_le hw'_le
              have hlen1' : u₁.length + w'.length = n := by
                have : u₁.length + u₂.length = u'.length := by simpa using congrArg List.length q23.1
                omega
              have hu'v'_le : u' ++ v' ≤ u₁ ++ w' := by
                rw [← q23.1, List.append_assoc]
                exact q46 hw'_le
              have hrel : toLex (OrderDual.toDual (⟨u₁ ++ w', by simpa using hlen1'⟩ : W), u₁.length) < q := by
                rw [hq, Prod.Lex.toLex_lt_toLex]
                rcases eq_or_lt_of_le hu'v'_le with heq | hlt
                · refine Or.inr ⟨?_, hl_u.2.2.2.1⟩
                  exact congrArg OrderDual.toDual (Subtype.ext heq.symm)
                · exact Or.inl hlt
              have q99 := ih_q _ hrel u₁ w' q23.2.1 hw'_lyn hu1_lt_w' hlen1' rfl
              refine Submodule.span_mono ?_ q99
              rintro z ⟨w, hw_l, hw_n, hw_le, rfl⟩
              exact ⟨w, hw_l, hw_n, hu'v'_le.trans hw_le, rfl⟩
            · simp
            · intro a b _ _ ha hb
              rw [lie_add]
              exact Submodule.add_mem _ ha hb
            · intro c a _ ha
              rw [lie_smul]
              exact Submodule.smul_mem _ c ha
          · have hu1_lt_v' : u₁ < v' := q23.2.2.2.1.trans hlt_u2v
            have hm₂ : u₁.length + v'.length < n := by
              have : u₁.length + u₂.length = u'.length := by simpa using congrArg List.length q23.1
              have : 0 < u₂.length := hl_u.2.2.1
              omega
            have h1v := ih_n (u₁.length + v'.length) hm₂ u₁ v' q23.2.1 hv' hu1_lt_v' rfl
            refine Submodule.span_induction
              (p := fun y _ => ⁅q0 (k := k) u₂, y⁆ ∈
                Submodule.span k { z : FreeLieAlgebra k (Fin d) |
                  ∃ w, q1 w ∧ w.length = n ∧ u' ++ v' ≤ w ∧ z = q0 (k := k) w })
              ?_ ?_ ?_ ?_ h1v
            · rintro _ ⟨w'', hw''_lyn, hw''_len, hw''_le, rfl⟩
              have hlen2'' : u₂.length + w''.length = n := by
                have : u₁.length + u₂.length = u'.length := by simpa using congrArg List.length q23.1
                omega
              rcases lt_trichotomy u₂ w'' with hu2_lt | rfl | hw''_lt
              · have q74 : u' ++ v' < u₂ ++ w'' := by
                  have q163 : u' < u₂ := hu'.2 u₁ u₂ q23.1.symm q23.2.1.1 q23.2.2.1.1
                  have hnp : ¬ u' <+: u₂ := fun hp => absurd hp.length_le (not_le_of_gt hl_u.2.2.2.2)
                  exact q2 v' w'' q163 hnp
                have hrel : toLex (OrderDual.toDual (⟨u₂ ++ w'', by simpa using hlen2''⟩ : W), u₂.length) < q := by
                  rw [hq, Prod.Lex.toLex_lt_toLex]
                  exact Or.inl q74
                have q99 := ih_q _ hrel u₂ w'' q23.2.2.1 hw''_lyn hu2_lt hlen2'' rfl
                refine Submodule.span_mono ?_ q99
                rintro z ⟨w, hw_l, hw_n, hw_le, rfl⟩
                exact ⟨w, hw_l, hw_n, q74.le.trans hw_le, rfl⟩
              · rw [lie_self]
                exact Submodule.zero_mem _
              · rw [← lie_skew]
                refine Submodule.neg_mem _ ?_
                have q74 : u' ++ v' < w'' ++ u₂ := by
                  have q157 : u₂ ++ v' < v' := q27 q23.2.2.1.1 hv' hlt_u2v
                  have q119 : u' ++ v' < u₁ ++ v' := by
                    rw [← q23.1, List.append_assoc]
                    exact q55 q157
                  have q122 : u' ++ v' < w'' := q119.trans_le hw''_le
                  have q137 : w''.length < (u' ++ v').length := by
                    have : u₁.length + u₂.length = u'.length := by
                      simpa using congrArg List.length q23.1
                    have := hl_u.2.2.1
                    simp only [List.length_append]
                    omega
                  have hnp : ¬ (u' ++ v') <+: w'' := fun hp => absurd hp.length_le (not_le_of_gt q137)
                  simpa using q2 [] u₂ q122 hnp
                have hlen''2 : w''.length + u₂.length = n := by omega
                have hrel : toLex (OrderDual.toDual (⟨w'' ++ u₂, by simpa using hlen''2⟩ : W), w''.length) < q := by
                  rw [hq, Prod.Lex.toLex_lt_toLex]
                  exact Or.inl q74
                have q99 := ih_q _ hrel w'' u₂ hw''_lyn q23.2.2.1 hw''_lt hlen''2 rfl
                refine Submodule.span_mono ?_ q99
                rintro z ⟨w, hw_l, hw_n, hw_le, rfl⟩
                exact ⟨w, hw_l, hw_n, q74.le.trans hw_le, rfl⟩
            · simp
            · intro a b _ _ ha hb
              rw [lie_add]
              exact Submodule.add_mem _ ha hb
            · intro c a _ ha
              rw [lie_smul]
              exact Submodule.smul_mem _ c ha
      exact q168 p0 u v hu hv huv hlen rfl

private lemma q67 (k : Type u_k) (d : ℕ) [Field k]
    {u v : List (Fin d)} (hu : q1 u) (hv : q1 v) :
    ⁅q0 (k := k) u, q0 (k := k) v⁆ ∈
      Submodule.span k
        { z : FreeLieAlgebra k (Fin d) |
          ∃ w : List (Fin d), q1 w ∧ w.length = u.length + v.length ∧ z = q0 w } := by
  have q125 : ∀ a b : List (Fin d), q1 a → q1 b → a < b →
      ⁅q0 (k := k) a, q0 (k := k) b⁆ ∈
        Submodule.span k
          { z : FreeLieAlgebra k (Fin d) |
            ∃ w : List (Fin d), q1 w ∧ w.length = a.length + b.length ∧ z = q0 w } := by
    intro a b ha hb hab
    refine Submodule.span_mono ?_ (q87 k d (a.length + b.length) a b ha hb hab rfl)
    rintro z ⟨w, hw1, hw2, _, rfl⟩
    exact ⟨w, hw1, hw2, rfl⟩
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact q125 u v hu hv huv
  · rw [lie_self]
    exact Submodule.zero_mem _
  · rw [← lie_skew, Nat.add_comm]
    exact Submodule.neg_mem _ (q125 v u hv hu hvu)

private lemma q45 (k : Type u_k) (d : ℕ) [Field k] :
    ∀ n : ℕ, q3 k (Fin d) n =
      Submodule.span k
        { z : FreeLieAlgebra k (Fin d) |
          ∃ w : List (Fin d), q1 w ∧ w.length = n ∧ z = q0 w } := by
  intro n
  refine le_antisymm ?_ ?_
  · induction n with
    | zero => simp [q3]
    | succ n ih =>
        cases n with
        | zero =>
            rw [q3, Submodule.span_le]
            rintro z ⟨a, rfl⟩
            exact Submodule.subset_span
              ⟨[a], q63 a, rfl, (q28 a).symm⟩
        | succ m =>
            rw [q3, Submodule.span_le]
            rintro z ⟨x, hx, y, hy, rfl⟩
            have q134 : x ∈ Submodule.span k
                { z : FreeLieAlgebra k (Fin d) |
                  ∃ w : List (Fin d), q1 w ∧ w.length = 1 ∧ z = q0 w } := by
              rw [q3] at hx
              refine Submodule.span_le.mpr ?_ hx
              rintro a ⟨i, rfl⟩
              exact Submodule.subset_span
                ⟨[i], q63 i, rfl, (q28 i).symm⟩
            have q133 := ih hy
            let q48 := Submodule.span k
              { z : FreeLieAlgebra k (Fin d) |
                ∃ w : List (Fin d), q1 w ∧ w.length = m + 1 + 1 ∧ z = q0 w }
            let M₁ : Submodule k (FreeLieAlgebra k (Fin d)) :=
              { carrier := { x | ⁅x, y⁆ ∈ q48 }
                zero_mem' := by simp
                add_mem' := fun {a b} ha hb => by
                  change ⁅a + b, y⁆ ∈ q48
                  rw [add_lie]
                  exact q48.add_mem ha hb
                smul_mem' := fun c a ha => by
                  change ⁅c • a, y⁆ ∈ q48
                  rw [smul_lie]
                  exact q48.smul_mem c ha }
            change x ∈ M₁
            refine Submodule.span_le.mpr ?_ q134
            rintro a ⟨u, q108, q120, rfl⟩
            let M₂ : Submodule k (FreeLieAlgebra k (Fin d)) :=
              { carrier := { y | ⁅q0 (k := k) u, y⁆ ∈ q48 }
                zero_mem' := by simp
                add_mem' := fun {a b} ha hb => by
                  change ⁅q0 u, a + b⁆ ∈ q48
                  rw [lie_add]
                  exact q48.add_mem ha hb
                smul_mem' := fun c a ha => by
                  change ⁅q0 u, c • a⁆ ∈ q48
                  rw [lie_smul]
                  exact q48.smul_mem c ha }
            change y ∈ M₂
            refine Submodule.span_le.mpr ?_ q133
            rintro b ⟨v, q53, hv_len, rfl⟩
            change ⁅q0 u, q0 v⁆ ∈ q48
            have hmem := q67 k d q108 q53
            have hadd : u.length + v.length = m + 1 + 1 := by omega
            rwa [hadd] at hmem
  · rw [Submodule.span_le]
    rintro z ⟨w, _, rfl, rfl⟩
    exact q39 w

private noncomputable def q56 (k : Type u_k) (d : ℕ) [Field k] :
    Module.Basis (q5 d) k (FreeLieAlgebra k (Fin d)) :=
  Module.Basis.mk (q66 k d) <| by
    rw [← q81]
    refine iSup_le fun n => ?_
    rw [q45]
    refine Submodule.span_mono ?_
    rintro z ⟨w, hw, _, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩

private lemma q58 {k : Type u_k} {d : ℕ} [Field k] (w : q5 d) :
    q56 k d w = q0 w.1 :=
  Module.Basis.mk_apply _ _ w

private noncomputable def q15 (k : Type u_k) (V : Type u_V)
    [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    Module.Basis (q5 (Module.finrank k V)) k (OMA.S_mo_259890.FreeLieAlgVec k V) :=
  (q56 k (Module.finrank k V)).map (q6 k V).symm.toLinearEquiv

private lemma q24 {k : Type u_k} {V : Type u_V}
    [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (w : q5 (Module.finrank k V)) :
    q15 k V w ∈ OMA.S_mo_259890.liePiece k V w.1.length := by
  have hmap := q16 k V w.1.length
  have hmem : q56 k (Module.finrank k V) w ∈
      q3 k (Fin (Module.finrank k V)) w.1.length := by
    rw [q58]
    exact q39 w.1
  rw [← hmap, Submodule.mem_map] at hmem
  rcases hmem with ⟨x, hx, hxe⟩
  have heq : q15 k V w = x := by
    simp [q15, ← hxe]
  rwa [heq]

private lemma q73 {k : Type u_k} {V : Type u_V}
    [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (n : ℕ) :
    OMA.S_mo_259890.liePiece k V n =
      Submodule.span k { z | ∃ w : q5 (Module.finrank k V),
        w.1.length = n ∧ z = q15 k V w } := by
  apply le_antisymm
  · intro x hx
    have hfx : (q6 k V) x ∈ q3 k (Fin (Module.finrank k V)) n := by
      rw [← q16 k V n]
      exact Submodule.mem_map_of_mem hx
    rw [q45] at hfx
    let e := (q6 k V).symm.toLinearEquiv
    have hx' : x = e (q6 k V x) := by simp [e]
    have hmem : e (q6 k V x) ∈
        Submodule.map e.toLinearMap (Submodule.span k { z | ∃ w : List (Fin (Module.finrank k V)),
          q1 w ∧ w.length = n ∧ z = q0 w }) :=
      Submodule.mem_map_of_mem hfx
    rw [← hx'] at hmem
    rw [Submodule.map_span] at hmem
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨_, ⟨w, hw, hlen, rfl⟩, rfl⟩
    exact ⟨⟨w, hw⟩, hlen, by simp [e, q15, q58]⟩
  · rw [Submodule.span_le]
    rintro _ ⟨w, rfl, rfl⟩
    exact q24 w

/-! ## Section 4: Graded Isomorphism Between `TensorAlgebra` and `SymmetricAlgebra (FreeLieAlgVec)` -/

private noncomputable def q35 {d : ℕ} (k : Type u_k) [Field k] (n : ℕ) :
    Submodule k (MvPolynomial (q5 d) k) :=
  Submodule.span k
    { p | ∃ m : q5 d →₀ ℕ, q7 m = n ∧ p = MvPolynomial.monomial m 1 }

private lemma q113 {d : ℕ} {k : Type u_k} [Field k] (w : q5 d) :
    ∀ n : ℕ, ∀ y ∈ q35 k n, MvPolynomial.X w * y ∈ q35 k (w.1.length + n) := by
  intro n y hy
  refine Submodule.span_induction (p := fun y _ => MvPolynomial.X w * y ∈ q35 k (w.1.length + n))
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨m, rfl, rfl⟩
    rw [← one_mul (MvPolynomial.X (R := k) w), ← MvPolynomial.C_1,
      MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.monomial_mul, mul_one]
    refine Submodule.subset_span ⟨Finsupp.single w 1 + m, ?_, rfl⟩
    rw [q71, q61]
  · simp
  · intro a b _ _ ha hb
    rw [mul_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c ha

private lemma q50 (k : Type u_k) (V : Type u_V)
    [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (n : ℕ) :
    Submodule.map (SymmetricAlgebra.equivMvPolynomial (q15 k V)).toLinearMap
      (OMA.S_mo_259890.symmPiece k V n) = q35 k n := by
  let S_eq := SymmetricAlgebra.equivMvPolynomial (q15 k V)
  apply le_antisymm
  · rw [OMA.S_mo_259890.symmPiece, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨s, ⟨l, hsum, rfl⟩, rfl⟩
    change S_eq (l.map fun p => SymmetricAlgebra.ι k (OMA.S_mo_259890.FreeLieAlgVec k V) p.2.1).prod ∈
      q35 k n
    have hgen : ∀ (l' : List (Σ d : ℕ, { x : OMA.S_mo_259890.FreeLieAlgVec k V // x ∈ OMA.S_mo_259890.liePiece k V d })),
        S_eq (l'.map fun p => SymmetricAlgebra.ι k _ p.2.1).prod ∈ q35 k (l'.map (·.1)).sum := by
      intro l'
      induction l' with
      | nil =>
          simp only [List.map_nil, List.prod_nil, List.sum_nil, map_one]
          exact Submodule.subset_span ⟨0, by simp [q7], by simp⟩
      | cons p t iht =>
          simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul]
          have q148 : p.2.1 ∈ Submodule.span k { z | ∃ w : q5 (Module.finrank k V),
              w.1.length = p.1 ∧ z = q15 k V w } := by
            rw [← q73]
            exact p.2.2
          refine Submodule.span_induction
            (p := fun x _ => S_eq (SymmetricAlgebra.ι k _ x) *
              S_eq (t.map fun q => SymmetricAlgebra.ι k _ q.2.1).prod ∈
              q35 k (p.1 + (t.map (·.1)).sum))
            ?_ ?_ ?_ ?_ q148
          · rintro _ ⟨w, hwlen, rfl⟩
            rw [SymmetricAlgebra.equivMvPolynomial_ι_apply, ← hwlen]
            exact q113 w _ _ iht
          · simp
          · intro a b _ _ ha hb
            rw [map_add, map_add, add_mul]
            exact Submodule.add_mem _ ha hb
          · intro c a _ ha
            rw [map_smul, map_smul, smul_mul_assoc]
            exact Submodule.smul_mem _ c ha
    rw [← hsum]
    exact hgen l
  · rw [q35, Submodule.span_le]
    rintro _ ⟨m, hm_deg, rfl⟩
    let l : List (Σ d : ℕ, { x : OMA.S_mo_259890.FreeLieAlgVec k V // x ∈ OMA.S_mo_259890.liePiece k V d }) :=
      (m.support.toList).flatMap fun w =>
        List.replicate (m w) ⟨w.1.length, q15 k V w, q24 w⟩
    have q153 : (l.map (·.1)).sum = n := by
      have hgen : ∀ s : List (q5 (Module.finrank k V)),
          ((s.flatMap fun w => List.replicate (m w)
            (⟨w.1.length, q15 k V w, q24 w⟩ :
              Σ d : ℕ, { x // x ∈ OMA.S_mo_259890.liePiece k V d })).map (·.1)).sum =
          (s.map fun w => m w * w.1.length).sum := by
        intro s
        induction s with
        | nil => simp
        | cons a t ih => simp [List.flatMap_cons, List.map_replicate, List.sum_replicate, ih]
      rw [← hm_deg, q7]
      change (l.map (·.1)).sum = ∑ w ∈ m.support, m w * w.1.length
      simp only [l, hgen]
      exact Finset.sum_map_toList m.support (fun w => m w * w.1.length)
    have q138 : S_eq (l.map fun p => SymmetricAlgebra.ι k _ p.2.1).prod =
        MvPolynomial.monomial m 1 := by
      have hgen : ∀ s : List (q5 (Module.finrank k V)),
          S_eq ((s.flatMap fun w => List.replicate (m w)
            (⟨w.1.length, q15 k V w, q24 w⟩ :
              Σ d : ℕ, { x // x ∈ OMA.S_mo_259890.liePiece k V d })).map
                fun p => SymmetricAlgebra.ι k _ p.2.1).prod =
          (s.map fun w => MvPolynomial.X w ^ m w).prod := by
        intro s
        induction s with
        | nil => simp
        | cons a t ih =>
            simp only [List.flatMap_cons, List.map_append, List.prod_append, map_mul, ih,
              List.map_replicate, List.prod_replicate, map_pow,
              SymmetricAlgebra.equivMvPolynomial_ι_apply, List.map_cons, List.prod_cons, S_eq]
      rw [show l = (m.support.toList).flatMap _ from rfl, hgen,
        Finset.prod_map_toList m.support (fun w => MvPolynomial.X (R := k) w ^ m w),
        MvPolynomial.monomial_eq, map_one, one_mul]
      rfl
    rw [← q138]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨l, q153, rfl⟩)

private lemma q83 {ι : Type*} {k : Type u_k} {M : Type*}
    [Field k] [AddCommGroup M] [Module k M] (B : Module.Basis ι k M) (f : ι → ℕ) :
    iSupIndep (fun n : ℕ => Submodule.span k { z | ∃ i : ι, f i = n ∧ z = B i }) ∧
      ⨆ n : ℕ, Submodule.span k { z | ∃ i : ι, f i = n ∧ z = B i } = ⊤ := by
  classical
  constructor
  · rw [iSupIndep]
    intro n
    rw [disjoint_iff_inf_le]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxn, hx_sup⟩
    have q124 : ∀ y ∈ Submodule.span k { z | ∃ i : ι, f i = n ∧ z = B i },
        ∀ j : ι, f j ≠ n → B.repr y j = 0 := by
      intro y hy j hj
      refine Submodule.span_induction (p := fun y _ => B.repr y j = 0) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl, rfl⟩
        rw [B.repr_self, Finsupp.single_apply]
        exact if_neg (fun heq => hj (by rw [← heq]))
      · simp
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro c a _ ha; simp [ha]
    have q123 : ∀ y ∈ ⨆ m ≠ n, Submodule.span k { z | ∃ i : ι, f i = m ∧ z = B i },
        ∀ j : ι, f j = n → B.repr y j = 0 := by
      intro y hy j hj
      let M₂ : Submodule k M :=
        { carrier := { y | B.repr y j = 0 }
          zero_mem' := by simp
          add_mem' := fun {a b} ha hb => by
            change B.repr (a + b) j = 0
            rw [map_add, Finsupp.coe_add, Pi.add_apply, ha, hb, add_zero]
          smul_mem' := fun c a ha => by
            change B.repr (c • a) j = 0
            rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, ha, smul_zero] }
      change y ∈ M₂
      refine iSup_le (fun m => iSup_le fun hmn => Submodule.span_le.mpr ?_) hy
      rintro _ ⟨i, rfl, rfl⟩
      change B.repr (B i) j = 0
      rw [B.repr_self, Finsupp.single_apply]
      exact if_neg (fun heq => hmn (by rw [heq, hj]))
    rw [Submodule.mem_bot]
    apply B.repr.injective
    ext j
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hfj : f j = n
    · exact q123 x hx_sup j hfj
    · exact q124 x hxn j hfj
  · rw [eq_top_iff]
    intro x _
    rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.mem_iSup_of_mem (f i) (Submodule.subset_span ⟨i, rfl, rfl⟩)

private noncomputable def q79 {ι : Type*} {k : Type u_k} {M : Type*}
    [Field k] [AddCommGroup M] [Module k M] (B : Module.Basis ι k M) (f : ι → ℕ) (n : ℕ) :
    Module.Basis { i : ι // f i = n } k (Submodule.span k { z | ∃ i : ι, f i = n ∧ z = B i }) :=
  Module.Basis.mk
    (v := fun i : { i : ι // f i = n } =>
      (⟨B i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩ :
        Submodule.span k { z | ∃ i : ι, f i = n ∧ z = B i }))
    (by
      have hli : LinearIndependent k (fun i : { i : ι // f i = n } => B i.1) :=
        B.linearIndependent.comp Subtype.val Subtype.coe_injective
      exact LinearIndependent.of_comp (Submodule.subtype _) hli)
    (by
      rintro ⟨x, hx⟩ _
      refine Submodule.span_induction
        (p := fun y hy => (⟨y, hy⟩ : Submodule.span k { z | ∃ i : ι, f i = n ∧ z = B i }) ∈
          Submodule.span k (Set.range fun i : { i : ι // f i = n } =>
            (⟨B i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩ :
              Submodule.span k { z | ∃ i : ι, f i = n ∧ z = B i })))
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl, rfl⟩
        exact Submodule.subset_span ⟨⟨i, rfl⟩, rfl⟩
      · exact Submodule.zero_mem _
      · intro a b ha hb iha ihb
        exact Submodule.add_mem _ iha ihb
      · intro c a ha iha
        exact Submodule.smul_mem _ c iha)

private lemma q103 {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (M N : Submodule k A) :
    Submodule.map e.toLinearMap (M * N) = Submodule.map e.toLinearMap M * Submodule.map e.toLinearMap N := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]
    intro a ha b hb
    simp only [Submodule.mem_comap, AlgEquiv.toLinearMap_apply, map_mul]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem ha) (Submodule.mem_map_of_mem hb)
  · rw [Submodule.mul_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y, Submodule.mul_mem_mul hx hy, map_mul e x y⟩

private lemma q72 (k : Type u_k) (V : Type u_V)
    [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    ∀ n : ℕ,
      Submodule.map
        ((TensorAlgebra.equivFreeAlgebra (Module.finBasis k V)).trans
          FreeAlgebra.equivMonoidAlgebraFreeMonoid).toLinearMap
        ((LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] TensorAlgebra k V)) ^ n) =
      Submodule.span k { p : MonoidAlgebra k (FreeMonoid (Fin (Module.finrank k V))) |
        ∃ w : List (Fin (Module.finrank k V)), w.length = n ∧ p = MonoidAlgebra.single (FreeMonoid.ofList w) 1 } := by
  let b := Module.finBasis k V
  let E := (TensorAlgebra.equivFreeAlgebra b).trans FreeAlgebra.equivMonoidAlgebraFreeMonoid
  have q126 : ∀ n : ℕ,
      Submodule.map E.toLinearMap ((LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] TensorAlgebra k V)) ^ n) =
      (Submodule.map E.toLinearMap (LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] TensorAlgebra k V))) ^ n := by
    intro n
    induction n with
    | zero =>
        simp only [pow_zero, Submodule.one_eq_span]
        rw [Submodule.map_span]
        simp [E]
    | succ m ih =>
        rw [pow_succ, pow_succ, q103, ih]
  have h1 : Submodule.map E.toLinearMap (LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] TensorAlgebra k V)) =
      Submodule.span k { p | ∃ i : Fin (Module.finrank k V), p = MonoidAlgebra.single (FreeMonoid.of i) 1 } := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, LinearMap.range_le_iff_comap, ← Submodule.comap_comp]
      ext v
      simp only [Submodule.mem_comap, LinearMap.comp_apply, Submodule.mem_top, iff_true]
      change E (TensorAlgebra.ι k v) ∈ _
      have hv : E (TensorAlgebra.ι k v) =
          ∑ i : Fin (Module.finrank k V), b.repr v i • MonoidAlgebra.single (FreeMonoid.of i) (1 : k) := by
        calc
          E (TensorAlgebra.ι k v) = E (TensorAlgebra.ι k (∑ i, b.repr v i • b i)) := by
            rw [b.sum_repr v]
          _ = ∑ i, b.repr v i • E (TensorAlgebra.ι k (b i)) := by
            simp only [map_sum, map_smul]
          _ = ∑ i, b.repr v i • MonoidAlgebra.single (FreeMonoid.of i) (1 : k) := by
            congr 1; ext i
            simp [E, TensorAlgebra.equivFreeAlgebra, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
      rw [hv]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨TensorAlgebra.ι k (b i), LinearMap.mem_range_self _ _, ?_⟩
      simp [E, TensorAlgebra.equivFreeAlgebra, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  intro n
  rw [q126 n, h1]
  induction n with
  | zero =>
      simp only [pow_zero, Submodule.one_eq_span]
      congr 1
      ext p
      constructor
      · intro hp
        rw [Set.mem_singleton_iff] at hp
        exact ⟨[], rfl, hp⟩
      · rintro ⟨w, hw, rfl⟩
        have hw0 : w = [] := List.length_eq_zero_iff.mp hw
        subst hw0
        simp [MonoidAlgebra.one_def]
  | succ m ih =>
      rw [pow_succ, ih, Submodule.span_mul_span]
      congr 1
      ext p
      constructor
      · rintro ⟨a, ⟨w, hw, rfl⟩, b', ⟨i, rfl⟩, rfl⟩
        refine ⟨w ++ [i], by simp [hw], ?_⟩
        dsimp only
        rw [MonoidAlgebra.single_mul_single, mul_one, FreeMonoid.of, ← FreeMonoid.ofList_append]
      · rintro ⟨w, hw, rfl⟩
        have hwne : w ≠ [] := by intro h; simp [h] at hw
        have q171 : w.dropLast ++ [w.getLast hwne] = w := List.dropLast_append_getLast hwne
        refine ⟨MonoidAlgebra.single (FreeMonoid.ofList w.dropLast) 1,
          ⟨w.dropLast, by simp [hw], rfl⟩,
          MonoidAlgebra.single (FreeMonoid.of (w.getLast hwne)) 1,
          ⟨w.getLast hwne, rfl⟩, ?_⟩
        dsimp only
        rw [MonoidAlgebra.single_mul_single, mul_one, FreeMonoid.of, ← FreeMonoid.ofList_append,
          q171]

end OMA.P_mo_259890

theorem OMA.solution : type_of% @OMA.S_mo_259890.main := by
  intro k V _ _ _ _
  constructor
  · have h_mv := OMA.P_mo_259890.q83
      (MvPolynomial.basisMonomials (OMA.P_mo_259890.q5 (Module.finrank k V)) k)
      OMA.P_mo_259890.q7
    have q100 : (fun n => Submodule.span k { z | ∃ i : OMA.P_mo_259890.q5 (Module.finrank k V) →₀ ℕ,
          OMA.P_mo_259890.q7 i = n ∧
            z = MvPolynomial.basisMonomials (OMA.P_mo_259890.q5 (Module.finrank k V)) k i }) =
        OMA.P_mo_259890.q35 (d := Module.finrank k V) k := by
      ext n x
      simp [OMA.P_mo_259890.q35, MvPolynomial.coe_basisMonomials]
    rw [q100] at h_mv
    let S_eq := SymmetricAlgebra.equivMvPolynomial (OMA.P_mo_259890.q15 k V)
    have hmap : ∀ n, Submodule.map S_eq.symm.toLinearMap
        (OMA.P_mo_259890.q35 (d := Module.finrank k V) k n) =
        OMA.S_mo_259890.symmPiece k V n := by
      intro n
      rw [← OMA.P_mo_259890.q50 k V n, ← Submodule.map_comp]
      have q85 : S_eq.symm.toLinearMap.comp S_eq.toLinearMap = LinearMap.id := by
        ext x
        simp
      rw [q85, Submodule.map_id]
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · have hind := LinearMap.iSupIndep_map S_eq.symm.toLinearMap S_eq.symm.injective h_mv.1
      simpa [hmap] using hind
    · have htop : ⨆ n, Submodule.map S_eq.symm.toLinearMap
          (OMA.P_mo_259890.q35 (d := Module.finrank k V) k n) = ⊤ := by
        rw [← Submodule.map_iSup, h_mv.2, Submodule.map_top]
        exact LinearMap.range_eq_top.mpr S_eq.symm.surjective
      simpa [hmap] using htop
  · intro n
    let d := Module.finrank k V
    let b := Module.finBasis k V
    let E_ta := (TensorAlgebra.equivFreeAlgebra b).trans FreeAlgebra.equivMonoidAlgebraFreeMonoid
    let q65 : Module.Basis (List (Fin d)) k (MonoidAlgebra k (FreeMonoid (Fin d))) :=
      Finsupp.basisSingleOne.map
        ((Finsupp.domLCongr FreeMonoid.ofList).trans (MonoidAlgebra.coeffLinearEquiv k).symm)
    let q158 := OMA.P_mo_259890.q79 q65 List.length n
    have q140 : (Submodule.span k { z | ∃ w : List (Fin d), w.length = n ∧ z = q65 w }) =
        Submodule.map E_ta.toLinearMap ((LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] TensorAlgebra k V)) ^ n) := by
      rw [OMA.P_mo_259890.q72 k V n]
      congr 1
      ext p
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, by simp [q65, Finsupp.basisSingleOne, MonoidAlgebra.coeffLinearEquiv]⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, by simp [q65, Finsupp.basisSingleOne, MonoidAlgebra.coeffLinearEquiv]⟩
    let q174 : ↥((LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] TensorAlgebra k V)) ^ n) ≃ₗ[k]
        ↥(Submodule.span k { z | ∃ w : List (Fin d), w.length = n ∧ z = q65 w }) :=
      (E_ta.toLinearEquiv.submoduleMap _).trans (LinearEquiv.ofEq _ _ q140.symm)
    let S_eq := SymmetricAlgebra.equivMvPolynomial (OMA.P_mo_259890.q15 k V)
    let q91 := MvPolynomial.basisMonomials (OMA.P_mo_259890.q5 d) k
    let q159 := OMA.P_mo_259890.q79 q91 OMA.P_mo_259890.q7 n
    have q100 : (Submodule.span k { z | ∃ m : OMA.P_mo_259890.q5 d →₀ ℕ,
          OMA.P_mo_259890.q7 m = n ∧ z = q91 m }) =
        Submodule.map S_eq.toLinearMap (OMA.S_mo_259890.symmPiece k V n) := by
      rw [OMA.P_mo_259890.q50 k V n, OMA.P_mo_259890.q35]
      congr 1
    let q141 : ↥(OMA.S_mo_259890.symmPiece k V n) ≃ₗ[k]
        ↥(Submodule.span k { z | ∃ m : OMA.P_mo_259890.q5 d →₀ ℕ,
          OMA.P_mo_259890.q7 m = n ∧ z = q91 m }) :=
      (S_eq.toLinearEquiv.submoduleMap _).trans (LinearEquiv.ofEq _ _ q100.symm)
    exact ⟨q174.trans ((q158.equiv q159 (OMA.P_mo_259890.q132 d n)).trans q141.symm)⟩
