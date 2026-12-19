import OMAStatements.S_mo_334037

noncomputable section

universe u

namespace OMA.P_mo_334037

open Cardinal Set Function Order
open OMA.S_mo_334037

theorem finiteTuple_mk_le {X : Type u} {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (hX : #X ≤ ν)
    (n : ℕ) : #(Fin n → X) ≤ ν := by
  rw [mk_arrow]
  simp only [lift_uzero, mk_fin, lift_natCast]
  exact (power_le_power_right hX).trans (power_nat_le hν)

theorem cover_card {X I : Type u} {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν)
    (hI : #I ≤ ν) {A : I → Set X} (h : ∀ i, #(A i) ≤ ν) :
    #(⋃ i, A i) ≤ ν := by
  apply (mk_iUnion_le A).trans
  exact (mul_le_mul' hI (ciSup_le' h)).trans (mul_eq_self hν).le

def nextRequest {X C I : Type u} {n : ℕ} (c : (Fin (n + 1) → X) → C)
    (e : I → X) (p : (Fin n → I) → C) (x : X) : Prop :=
  x ∉ range e ∧ ∀ v : Fin n → I, c (Fin.snoc (e ∘ v) x) = p v

def requestWitness {X C I : Type u} {n : ℕ} (c : (Fin (n + 1) → X) → C)
    (x₀ : X) (S : Set X) (q : (I → S) × ((Fin n → I) → C)) : X := by
  classical
  exact if h : ∃ x, nextRequest c (Subtype.val ∘ q.1) q.2 x then h.choose else x₀

-- Add one witness for each realizable color profile on a sequence
-- of parameters from the current set.
def enlarged {X C : Type u} (I : Type u) {n : ℕ} (c : (Fin (n + 1) → X) → C)
    (x₀ : X) (S : Set X) : Set X :=
  S ∪ range (requestWitness (I := I) c x₀ S)

theorem enlarged_card {X C I : Type u} {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν)
    (hI : #I = ν) (hC : #C ≤ ν) {n : ℕ} (c : (Fin (n + 1) → X) → C)
    (x₀ : X) (S : Set X) (hS : #S ≤ (2 : Cardinal) ^ ν) :
    #(enlarged I c x₀ S) ≤ (2 : Cardinal) ^ ν := by
  have hlarge : ℵ₀ ≤ (2 : Cardinal) ^ ν := hν.trans (cantor ν).le
  have h₁ : #(I → S) ≤ (2 : Cardinal) ^ ν := by
    rw [mk_arrow, lift_id, lift_id, hI]
    apply (power_le_power_right hS).trans
    rw [← power_mul, mul_eq_self hν]
  have h₂ : #((Fin n → I) → C) ≤ (2 : Cardinal) ^ ν := by
    rw [mk_arrow, lift_id, lift_id]
    apply (power_le_power_right hC).trans
    rw [← power_self_eq hν]
    exact power_le_power_left (aleph0_pos.trans_le hν).ne'
      (finiteTuple_mk_le hν hI.le n)
  have hr : #(range (requestWitness (I := I) c x₀ S)) ≤ (2 : Cardinal) ^ ν := by
    apply mk_range_le.trans
    rw [mk_prod, lift_id, lift_id]
    exact (mul_le_mul' h₁ h₂).trans (mul_eq_self hlarge).le
  unfold enlarged
  exact (mk_union_le _ _).trans ((add_le_add hS hr).trans (add_eq_self hlarge).le)

def stages {X C D : Type u} [LinearOrder D] [WellFoundedLT D] (I : Type u) {n : ℕ}
    (c : (Fin (n + 1) → X) → C) (x₀ : X) : D → Set X :=
  WellFounded.fix wellFounded_lt (fun i old =>
    {x₀} ∪ ⋃ j : Iio i, enlarged I c x₀ (old j.1 j.2))

theorem stages_eq {X C D : Type u} [LinearOrder D] [WellFoundedLT D] (I : Type u) {n : ℕ}
    (c : (Fin (n + 1) → X) → C) (x₀ : X) (i : D) :
    stages I c x₀ i = {x₀} ∪ ⋃ j : Iio i, enlarged I c x₀ (stages I c x₀ j.1) := by
  exact WellFounded.fix_eq ..

theorem stages_card {X C D I : Type u} [LinearOrder D] [WellFoundedLT D]
    {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (hI : #I = ν)
    (hC : #C ≤ ν) (hD : #D ≤ (2 : Cardinal) ^ ν) {n : ℕ}
    (c : (Fin (n + 1) → X) → C) (x₀ : X) (i : D) :
    #(stages I c x₀ i) ≤ (2 : Cardinal) ^ ν := by
  refine (wellFounded_lt (α := D)).induction
    (C := fun d => #(stages I c x₀ d) ≤ (2 : Cardinal) ^ ν) i (fun i ih => ?_)
  have hlarge : ℵ₀ ≤ (2 : Cardinal) ^ ν := hν.trans (cantor ν).le
  rw [stages_eq]
  apply (mk_union_le _ _).trans
  refine (add_le_add ?_ ?_).trans (add_eq_self hlarge).le
  · rw [mk_singleton]
    exact one_le_aleph0.trans hlarge
  · apply cover_card hlarge ((mk_set_le _).trans hD)
    intro j
    exact enlarged_card hν hI hC c x₀ _ (ih j.1 (mem_Iio.mp j.2))

theorem mk_stageIndex (ν : Cardinal.{u}) : #((succ ν).ord.ToType) = succ ν := by
  exact mk_ord_toType _

theorem stageIndex_Iio_le (ν : Cardinal.{u}) (i : (succ ν).ord.ToType) :
    #(Iio i) ≤ ν := by
  apply lt_succ_iff.mp
  exact (Cardinal.mk_Iio_lt i (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
    (mk_ord_toType _)

theorem stageIndex_bounded {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν)
    (s : Set (succ ν).ord.ToType) (hs : #s ≤ ν) :
    ∃ i : (succ ν).ord.ToType, ∀ j ∈ s, j < i := by
  have hcof : Order.cof (succ ν).ord.ToType = succ ν := by
    rw [Ordinal.cof_toType, (isRegular_succ hν).cof_ord]
  apply not_isCofinal_iff.mp
  intro h
  have hc := Order.cof_le h
  rw [hcof] at hc
  exact (hs.trans_lt (lt_succ ν)).not_ge hc

-- The union of the stages is closed under requests on at most ν parameters.
-- A point outside the union provides a color profile that can be copied
-- inside it at each step, producing an end-homogeneous sequence.
theorem build_sequence {X C : Type u} {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν)
    (hC : #C ≤ ν) (hX : (2 : Cardinal) ^ ν < #X) {n : ℕ}
    (c : (Fin (n + 1) → X) → C) :
    ∃ (y : X) (f : (succ ν).ord.ToType ↪ X),
      ∀ (i : (succ ν).ord.ToType) (v : Fin n → Iio i),
        c (Fin.snoc (fun j => f (v j).1) (f i)) = c (Fin.snoc (fun j => f (v j).1) y) := by
  classical
  let D := (succ ν).ord.ToType
  let I := ν.out
  have hD : #D ≤ (2 : Cardinal) ^ ν := by
    rw [mk_stageIndex]
    exact succ_le_iff.mpr (cantor ν)
  have hI : #I = ν := mk_out ν
  have : Nonempty X := mk_ne_zero_iff.mp (ne_of_gt (bot_le.trans_lt hX))
  let x₀ : X := Classical.choice this
  let S : D → Set X := stages I c x₀
  let M : Set X := ⋃ i, S i
  have hM : #M ≤ (2 : Cardinal) ^ ν :=
    cover_card (hν.trans (cantor ν).le) hD (stages_card hν hI hC hD c x₀)
  have hne : M ≠ Set.univ := by
    intro h
    rw [h, mk_univ] at hM
    exact hX.not_ge hM
  obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr hne
  have hx₀ : x₀ ∈ M := by
    have hD₀ : Nonempty D := mk_ne_zero_iff.mp (by rw [mk_stageIndex]; exact (aleph0_pos.trans (hν.trans_lt (lt_succ ν))).ne')
    let i := Classical.choice hD₀
    apply mem_iUnion.mpr ⟨i, ?_⟩
    rw [show S i = _ from stages_eq I c x₀ i]
    exact Or.inl rfl
  have extend (i : D) (v : Iio i → M) :
      ∃ x : M, (∀ j, x ≠ v j) ∧
        ∀ w : Fin n → Iio i,
          c (Fin.snoc (fun j => (v (w j)).1) x.1) = c (Fin.snoc (fun j => (v (w j)).1) y) := by
    let A : Set X := insert x₀ (range (Subtype.val ∘ v))
    have hA : #A ≤ ν := by
      apply mk_insert_le.trans
      exact (add_le_add (mk_range_le.trans (stageIndex_Iio_le ν i)) (one_le_aleph0.trans hν)).trans
        (add_eq_self hν).le
    have hAM : A ⊆ M := by
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact hx₀
      · exact (v j).2
    have hstage (a : A) : ∃ i : D, a.1 ∈ S i :=
      mem_iUnion.mp (hAM a.2)
    choose z hz using hstage
    have hR : #(range z) ≤ ν := mk_range_le.trans hA
    obtain ⟨j, hj⟩ := stageIndex_bounded hν (range z) hR
    have hAS : A ⊆ S j := by
      intro a ha
      let b : A := ⟨a, ha⟩
      have hbj := hj (z b) (mem_range_self b)
      rw [show S j = _ from stages_eq I c x₀ j]
      exact Or.inr (mem_iUnion.mpr ⟨⟨z b, hbj⟩, Or.inl (hz b)⟩)
    let : Nonempty A := ⟨⟨x₀, Or.inl rfl⟩⟩
    obtain ⟨e⟩ := (Cardinal.le_def A I).mp (hA.trans_eq hI.symm)
    let p : I → A := Function.invFun e
    have hp : Surjective p := Function.invFun_surjective e.injective
    let q : I → S j := fun t => ⟨(p t).1, hAS (p t).2⟩
    let g : (Fin n → I) → C := fun w => c (Fin.snoc ((Subtype.val ∘ q) ∘ w) y)
    have hyq : nextRequest c (Subtype.val ∘ q) g y := by
      refine ⟨?_, fun _ => rfl⟩
      rintro ⟨t, ht⟩
      exact hy (ht ▸ hAM (p t).2)
    let x := requestWitness c x₀ (S j) (q, g)
    have hreq : nextRequest c (Subtype.val ∘ q) g x := by
      have hex : ∃ b, nextRequest c (Subtype.val ∘ q) g b := ⟨y, hyq⟩
      simpa only [x, requestWitness, dif_pos hex] using hex.choose_spec
    obtain ⟨j', hj'⟩ := stageIndex_bounded hν ({j} : Set D)
      (by rw [mk_singleton]; exact one_le_aleph0.trans hν)
    have hxM : x ∈ M := by
      refine mem_iUnion.mpr ⟨j', ?_⟩
      rw [show S j' = _ from stages_eq I c x₀ j']
      exact Or.inr (mem_iUnion.mpr ⟨⟨j, hj' j rfl⟩, Or.inr (mem_range_self (q, g))⟩)
    have hpv (k : Iio i) : ∃ t : I, (q t).1 = (v k).1 := by
      obtain ⟨t, ht⟩ := hp ⟨(v k).1, Or.inr (mem_range_self k)⟩
      exact ⟨t, congrArg Subtype.val ht⟩
    choose t ht using hpv
    refine ⟨⟨x, hxM⟩, ?_, ?_⟩
    · intro k heq
      exact hreq.1 ⟨t k, (ht k).trans (congrArg Subtype.val heq).symm⟩
    · intro w
      have hfun : (Subtype.val ∘ q) ∘ t ∘ w = fun j => (v (w j)).1 :=
        funext fun j => ht (w j)
      simpa only [g, hfun] using hreq.2 (t ∘ w)
  let f : D → M := WellFounded.fix wellFounded_lt fun i old =>
    (extend i (fun j => old j.1 j.2)).choose
  have hf (i : D) :
      (∀ j : Iio i, f i ≠ f j.1) ∧
        ∀ w : Fin n → Iio i,
          c (Fin.snoc (fun j => (f (w j).1).1) (f i).1) =
            c (Fin.snoc (fun j => (f (w j).1).1) y) := by
    have heq : f i = (extend i (fun j => f j.1)).choose := WellFounded.fix_eq ..
    simpa only [← heq] using (extend i (fun j => f j.1)).choose_spec
  refine ⟨y, ⟨Subtype.val ∘ f, ?_⟩, fun i v => (hf i).2 v⟩
  intro a b hab
  rcases lt_trichotomy a b with (hlt | heq | hgt)
  · exact False.elim ((hf b).1 ⟨a, hlt⟩ (Subtype.ext hab.symm))
  · exact heq
  · exact False.elim ((hf a).1 ⟨b, hgt⟩ (Subtype.ext hab))

end OMA.P_mo_334037

namespace OMA.P_mo_334037

open Cardinal Set Function Order
open OMA.S_mo_334037

def ConstantOnSubsets {X C : Type u} (n : ℕ) (c : Finset X → C) (s : Finset X) : Prop :=
  ∃ a : C, ∀ t ∈ s.powersetCard n, c t = a

def tupleSet {X : Type u} [DecidableEq X] {n : ℕ} (v : Fin n → X) : Finset X :=
  Finset.univ.image v

theorem tupleSet_card {X : Type u} [DecidableEq X] {n : ℕ} {v : Fin n → X} (hv : Injective v) :
    (tupleSet v).card = n := by
  classical
  simp [tupleSet, Finset.card_image_of_injective _ hv]

theorem tupleSet_snoc {X : Type u} [DecidableEq X] {n : ℕ} (v : Fin n → X) (x : X) :
    tupleSet (Fin.snoc v x) = insert x (tupleSet v) := by
  classical
  ext z
  simp [tupleSet, Fin.exists_iff_castSucc, eq_comm]

theorem mk_le_bethFrom (ν : Cardinal) (k : ℕ) : ν ≤ bethFrom ν k := by
  induction k with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (cantor _).le

theorem large_fiber {X C : Type u} {ν : Cardinal.{u}}
    (hν : ℵ₀ ≤ ν) (hC : #C ≤ ν) (hX : ν < #X) (c : X → C) :
    ∃ a : C, Infinite (c ⁻¹' {a}) := by
  by_contra! h
  have hc : ∀ a : C, #(c ⁻¹' {a}) ≤ ν := by
    intro a
    let : Finite (c ⁻¹' {a}) := h a
    exact (lt_aleph0_of_finite _).le.trans hν
  have hU := cover_card hν hC hc
  have hu : (⋃ a : C, c ⁻¹' {a}) = Set.univ := by
    ext x
    simp
  rw [hu, mk_univ] at hU
  exact hX.not_ge hU

theorem exists_finset_card_of_infinite {X : Type u} [Infinite X] (l : ℕ) :
    ∃ s : Finset X, s.card = l := by
  classical
  let f := Infinite.natEmbedding X
  exact ⟨(Finset.range l).map f, by simp⟩

theorem ramsey_upper {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (k l : ℕ)
    {X C : Type u} (hC : #C ≤ ν) (hX : bethFrom ν k < #X) (c : Finset X → C) :
    ∃ s : Finset X, s.card = l ∧ ConstantOnSubsets (k + 1) c s := by
  classical
  induction k generalizing X with
  | zero =>
    let d : X → C := fun x => c {x}
    obtain ⟨a, ha⟩ := large_fiber hν hC hX d
    let : Infinite (d ⁻¹' {a}) := ha
    obtain ⟨s, hs⟩ := exists_finset_card_of_infinite (X := d ⁻¹' {a}) l
    refine ⟨s.map (Embedding.subtype _), by simpa, a, ?_⟩
    intro t ht
    obtain ⟨hts, htc⟩ := Finset.mem_powersetCard.mp ht
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp htc
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp (hts (Finset.mem_singleton_self x))
    exact z.2
  | succ k ih =>
    let θ := bethFrom ν k
    have hθ : ℵ₀ ≤ θ := hν.trans (mk_le_bethFrom ν k)
    obtain ⟨y, f, hf⟩ := build_sequence hθ (hC.trans (mk_le_bethFrom ν k)) hX
      (fun v : Fin ((k + 1) + 1) → X => c (tupleSet v))
    let D := (succ θ).ord.ToType
    let d : Finset D → C := fun t => c (insert y (t.map f))
    have hD : bethFrom ν k < #D := by rw [mk_stageIndex]; exact lt_succ _
    obtain ⟨s, hsc, a, hs⟩ := ih hD d
    refine ⟨s.map f, by simpa, a, ?_⟩
    intro q hq
    obtain ⟨hqs, hqc⟩ := Finset.mem_powersetCard.mp hq
    let t := s.filter (fun x => f x ∈ q)
    have htmap : t.map f = q := by
      ext x
      constructor
      · intro hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_filter.mp hj).2
      · intro hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp (hqs hx)
        exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hx⟩, rfl⟩
    have htc : t.card = k + 2 := by rw [← Finset.card_map f, htmap, hqc]
    have htn := Finset.card_pos.mp (by omega : 0 < t.card)
    let i := t.max' htn
    have hit : i ∈ t := t.max'_mem htn
    let r := t.erase i
    have hrc : r.card = k + 1 := by
      rw [Finset.card_erase_of_mem hit, htc]
      rfl
    let g := r.orderEmbOfFin hrc
    have hrg (j : Fin (k + 1)) : g j ∈ r := Finset.orderEmbOfFin_mem r hrc j
    have hg_lt (j : Fin (k + 1)) : g j < i := by
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp (hrg j)
      exact lt_of_le_of_ne (t.le_max' _ hj) hne
    have hmap : tupleSet (fun j => f (g j)) = r.map f := by
      change Finset.univ.image (f ∘ g) = r.map f
      rw [← Finset.image_image, show Finset.univ.image g = r from
        Finset.image_orderEmbOfFin_univ r hrc, Finset.map_eq_image]
    have he := hf i (fun j => ⟨g j, hg_lt j⟩)
    change c (tupleSet (Fin.snoc (fun j => f (g j)) (f i))) =
      c (tupleSet (Fin.snoc (fun j => f (g j)) y)) at he
    rw [tupleSet_snoc, tupleSet_snoc, hmap] at he
    have htr : insert (f i) (r.map f) = q := by
      rw [← Finset.map_insert, Finset.insert_erase hit, htmap]
    rw [htr] at he
    exact he.trans (hs r (Finset.mem_powersetCard.mpr
      ⟨(Finset.erase_subset _ _).trans (Finset.filter_subset _ _), hrc⟩))

theorem beth_succ_comm (κ : Cardinal) (n : ℕ) :
    bethFrom (2 ^ κ) n = bethFrom κ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bethFrom, ih]

theorem realizes_upper (n l : ℕ) (κ μ : Cardinal.{u}) (hn : 0 < n) (hκ : ℵ₀ ≤ κ)
    (h : Realizes n l κ μ) : μ ≤ bethFrom κ n := by
  classical
  by_contra! hlt
  obtain ⟨A, B, R, hA, hB, hR⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let : LinearOrder B := IsWellOrder.linearOrder (WellOrderingRel : B → B → Prop)
  let c : Finset B → Set A := fun s =>
    if hs : s.card = k + 1 then {a | R a (s.orderEmbOfFin hs)} else ∅
  have hC : #(Set A) ≤ (2 : Cardinal) ^ κ := by simp [hA, mk_set]
  obtain ⟨s, hsc, a, hs⟩ := ramsey_upper (hκ.trans (cantor κ).le) k l hC
    (by rwa [beth_succ_comm, hB]) c
  let x := s.orderEmbOfFin hsc
  apply hR x x.injective
  intro i j b
  have hview (e : Fin (k + 1) ↪o Fin l) : c (tupleSet (x ∘ e)) = {a | R a (x ∘ e)} := by
    have he : StrictMono (x ∘ e) := x.strictMono.comp e.strictMono
    have hcard := tupleSet_card he.injective
    have himage (z : Fin (k + 1)) : (x ∘ e) z ∈ tupleSet (x ∘ e) :=
      Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
    simp only [c, dif_pos hcard]
    rw [← Finset.orderEmbOfFin_unique hcard himage he]
  have hsubset (e : Fin (k + 1) ↪o Fin l) : tupleSet (x ∘ e) ∈ s.powersetCard (k + 1) := by
    refine Finset.mem_powersetCard.mpr ⟨?_, tupleSet_card (x.injective.comp e.injective)⟩
    intro z hz
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.orderEmbOfFin_mem s hsc (e w)
  have hc := (hs _ (hsubset i)).trans (hs _ (hsubset j)).symm
  rw [hview i, hview j] at hc
  exact Set.ext_iff.mp hc b

end OMA.P_mo_334037

namespace OMA.P_mo_334037

open Cardinal Set Function Order
open OMA.S_mo_334037

def ShiftSeparates {X C : Type u} {k : ℕ} (c : (Fin (k + 1) → X) → C) : Prop :=
  ∀ x : Fin (k + 2) → X, (∀ i : Fin (k + 1), x i.castSucc ≠ x i.succ) →
    c (x ∘ Fin.castSucc) ≠ c (x ∘ Fin.succ)

-- A pair is assigned a coordinate of disagreement and the bit in the first
-- member at that coordinate. Two consecutive pairs with distinct neighbors
-- cannot have the same assignment, even if their selected coordinates agree.
def differentCoordinate {I : Type u} [Nonempty I] (x y : I → Bool) : I := by
  classical
  exact if h : ∃ j, x j ≠ y j then h.choose else Classical.choice inferInstance

theorem differentCoordinate_spec {I : Type u} [Nonempty I] {x y : I → Bool} (h : x ≠ y) :
    x (differentCoordinate x y) ≠ y (differentCoordinate x y) := by
  have h' : ∃ j, x j ≠ y j := by
    by_contra! hn
    exact h (funext hn)
  simpa only [differentCoordinate, dif_pos h'] using h'.choose_spec

def pairColor {I : Type u} [Nonempty I] (x y : I → Bool) : I × Bool :=
  (differentCoordinate x y, x (differentCoordinate x y))

theorem pairColor_ne {I : Type u} [Nonempty I] {x y z : I → Bool} (h : x ≠ y) :
    pairColor x y ≠ pairColor y z := by
  intro he
  have hc := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  change differentCoordinate x y = differentCoordinate y z at hc
  change x (differentCoordinate x y) = y (differentCoordinate y z) at hv
  rw [← hc] at hv
  exact differentCoordinate_spec h hv

theorem ramsey_lower (ν : Cardinal.{u}) (hν : ℵ₀ ≤ ν) (k : ℕ) :
    ∃ (X : Type u) (c : (Fin (k + 1) → X) → ν.out),
      #X = bethFrom ν k ∧ ShiftSeparates c := by
  classical
  induction k with
  | zero =>
    refine ⟨ν.out, fun s => s 0, mk_out _, ?_⟩
    intro x hx
    exact hx 0
  | succ k ih =>
    obtain ⟨I, c, hI, hc⟩ := ih
    have hlarge : ℵ₀ ≤ #I := hI ▸ hν.trans (mk_le_bethFrom ν k)
    let : Nonempty I := mk_ne_zero_iff.mp (aleph0_pos.trans_le hlarge).ne'
    have hprod : #(I × Bool) ≤ #I := by
      rw [mk_prod, lift_uzero]
      have hm : lift.{u} #Bool ≤ #I := by
        simpa using ((natCast_le_aleph0 (n := 2)).trans hlarge)
      exact (mul_le_mul' le_rfl hm).trans (mul_eq_self hlarge).le
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hprod
    let d : (Fin (k + 2) → I → Bool) → ν.out :=
      fun x => c (fun i => e (pairColor (x i.castSucc) (x i.succ)))
    refine ⟨I → Bool, d, ?_, ?_⟩
    · rw [bethFrom, ← hI, mk_arrow, lift_uzero]
      simp
    · intro x hx
      let t : Fin (k + 2) → I := fun i => e (pairColor (x i.castSucc) (x i.succ))
      have ht (i : Fin (k + 1)) : t i.castSucc ≠ t i.succ := by
        apply e.injective.ne
        simp only [Fin.succ_castSucc]
        exact pairColor_ne (hx i.castSucc)
      simpa only [d, t, Function.comp_def, Fin.succ_castSucc] using hc t ht

theorem realizes_lower (n l : ℕ) (κ : Cardinal.{u}) (hn : 0 < n) (hl : n < l)
    (hκ : ℵ₀ ≤ κ) : Realizes n l κ (bethFrom κ n) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let ν := (2 : Cardinal) ^ κ
  obtain ⟨B, c, hB, hc⟩ := ramsey_lower ν (hκ.trans (cantor κ).le) k
  let A := κ.out
  have hA : #A = κ := mk_out _
  have hE : #ν.out = #(Set A) := by rw [mk_out, mk_set, hA]
  obtain ⟨e⟩ := Quotient.exact hE
  let R : A → (Fin (k + 1) → B) → Prop := fun a t => a ∈ e (c t)
  refine ⟨A, B, R, hA, hB.trans (beth_succ_comm κ k), ?_⟩
  intro x hx h
  let j : Fin (k + 2) ↪o Fin l := Fin.castLEOrderEmb (by omega)
  let iL : Fin (k + 1) ↪o Fin l := Fin.castSuccOrderEmb.trans j
  let iR : Fin (k + 1) ↪o Fin l := (Fin.succOrderEmb (k + 1)).trans j
  apply hc (x ∘ j) (fun i => (hx.comp j.injective).ne Fin.castSucc_lt_succ.ne)
  apply e.injective
  exact Set.ext (h iL iR)

end OMA.P_mo_334037

open OMA.S_mo_334037 OMA.P_mo_334037

theorem OMA.solution : type_of% @OMA.S_mo_334037.main := by
  intro n l κ hn hl hκ
  exact ⟨realizes_lower n l κ hn hl hκ, fun μ h => realizes_upper n l κ μ hn hκ h⟩
