import OMAStatements.S_mo_382201
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace OMA.S_mo_382201.Proof

noncomputable section

private lemma sum_list {ι M : Type} [DecidableEq ι] [AddCommGroup M]
    (L : List ι) (hL : L.Nodup) (f : ι → M) :
    listSum (L.map f) = ∑ i ∈ L.toFinset, f i := by
  induction L with
  | nil => simp [listSum]
  | cons i L ih =>
      rw [List.nodup_cons] at hL
      simp [listSum, ih hL.2, Finset.sum_insert, hL.1]

private lemma finsupp_fin {ι M : Type} [Zero M] (f : ι →₀ M) :
    HasFinSupp (fun i => f i) :=
  ⟨f.support.toList, Finset.nodup_toList _, fun i hi => by
    simpa using (Finsupp.mem_support_iff.mpr hi)⟩

private def pack {ι M : Type} [DecidableEq ι] [Zero M]
    (f : ι → M) (hf : HasFinSupp f) : ι →₀ M :=
  Finsupp.onFinset hf.choose.toFinset f
    (fun i hi => List.mem_toFinset.mpr (hf.choose_spec.2 i hi))

@[simp] private lemma pack_apply {ι M : Type} [DecidableEq ι] [Zero M]
    (f : ι → M) (hf : HasFinSupp f) (i : ι) : pack f hf i = f i := rfl

private lemma support_le {ι M : Type} [Zero M] {f : ι →₀ M} {s : Finset ι}
    (hs : ∀ i, f i ≠ 0 → i ∈ s) : f.support ⊆ s :=
  fun i hi => hs i (Finsupp.mem_support_iff.mp hi)

private lemma sum_lsum {k ι V W : Type} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (F : ι → V →ₗ[k] W) (f : ι →₀ V)
    (s : Finset ι) (hs : f.support ⊆ s) :
    Finsupp.lsum k F f = ∑ i ∈ s, F i (f i) := by
  rw [Finsupp.lsum_apply, Finsupp.sum]
  exact Finset.sum_subset hs (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])

section Finite

variable {k H ι V : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
  {A : FreeHopfAlgebra k H ι} [AddCommGroup V] [Module k V]

private lemma mem_list_span (l : List V) (x : V)
    (hx : x ∈ Submodule.span k {y | y ∈ l}) :
    ∃ cs : List k, cs.length = l.length ∧ listSum (List.zipWith (· • ·) cs l) = x := by
  induction l generalizing x with
  | nil =>
      have : x = 0 := by simpa using hx
      exact ⟨[], rfl, this.symm⟩
  | cons a l ih =>
      have hs : {y : V | y ∈ a :: l} = insert a {y : V | y ∈ l} := by
        ext y
        simp
      rw [hs, Submodule.mem_span_insert] at hx
      obtain ⟨c, y, hy, rfl⟩ := hx
      obtain ⟨cs, hcs, he⟩ := ih y hy
      exact ⟨c :: cs, by simp [hcs], by simp [listSum, he]⟩

private def coactAt (C : ComoduleStr A V) (i : ι) : V →ₗ[k] V where
  toFun x := C.coact x i
  map_add' x y := C.coact_add x y i
  map_smul' c x := C.coact_smul c x i

private def Stable (C : ComoduleStr A V) (S : Submodule k V) : Prop :=
  ∀ x i, x ∈ S → C.coact x i ∈ S

private lemma finite_piece (C : ComoduleStr A V) (v : V) :
    ∃ S : Submodule k V, S.FG ∧ Stable C S ∧ v ∈ S := by
  classical
  obtain ⟨L, hL, hs⟩ := C.coact_fin v
  let s : Finset V := (L.map (C.coact v)).toFinset
  let S := Submodule.span k (s : Set V)
  have gen (i : ι) (hi : i ∈ L) : C.coact v i ∈ S :=
    Submodule.subset_span (by simpa [s] using List.mem_map_of_mem hi)
  have sum_mem (f : ι → k) : (∑ i ∈ L.toFinset, f i • C.coact v i) ∈ S :=
    Submodule.sum_mem S (fun i hi => S.smul_mem _ (gen i (List.mem_toFinset.mp hi)))
  refine ⟨S, ⟨s, rfl⟩, ?_, ?_⟩
  · intro x j hx
    refine Submodule.span_induction (p := fun x _ => coactAt C j x ∈ S)
      (fun z hz => ?_) (by simp) (fun x y _ _ hx hy => by simpa using S.add_mem hx hy)
      (fun c x _ hx => by simpa using S.smul_mem c hx) hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    change C.coact (C.coact v i) j ∈ S
    rw [C.coact_coassoc v L hL hs, sum_list L hL]
    exact sum_mem _
  · rw [← C.coact_counit v L hL hs, sum_list L hL]
    exact sum_mem _

private lemma subcomodule (C : ComoduleStr A V) (S : Submodule k V) (hs : Stable C S) :
    IsSubcomodule C (fun x => x ∈ S) :=
  ⟨S.zero_mem, fun _ _ => S.add_mem, fun c _ => S.smul_mem c, hs⟩

private lemma fin_spanned (S : Submodule k V) (hS : S.FG) :
    IsFinSpanned (k := k) (fun x => x ∈ S) := by
  obtain ⟨s, rfl⟩ := hS
  have hs : {x : V | x ∈ s.toList} = (s : Set V) := by simp
  refine ⟨s.toList, fun x hx => Submodule.subset_span (by simpa using hx), ?_⟩
  intro x hx
  exact mem_list_span s.toList x (hs ▸ hx)

private lemma fundamental (C : ComoduleStr A V) (v : V) :
    ∃ W : V → Prop, IsSubcomodule C W ∧ IsFinSpanned (k := k) W ∧ W v := by
  obtain ⟨S, hfg, hs, hv⟩ := finite_piece C v
  exact ⟨_, subcomodule C S hs, fin_spanned S hfg, hv⟩

private lemma compact_iff (C : ComoduleStr A V) :
    IsCompactComodule C ↔ IsFinGenModule k V := by
  constructor
  · intro hc
    let J := {S : Submodule k V // S.FG ∧ Stable C S}
    have cover (v : V) : ∃ j : J, v ∈ j.val := by
      obtain ⟨S, hfg, hs, hv⟩ := finite_piece C v
      exact ⟨⟨S, hfg, hs⟩, hv⟩
    have nonempty : Nonempty J := ⟨(cover 0).choose⟩
    have dir (a b : J) : ∃ c : J, (∀ v, v ∈ a.val → v ∈ c.val) ∧
        (∀ v, v ∈ b.val → v ∈ c.val) := by
      refine ⟨⟨a.val ⊔ b.val, a.property.1.sup b.property.1, ?_⟩, ?_, ?_⟩
      · intro x i hx
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
        rw [C.coact_add]
        exact Submodule.mem_sup.mpr ⟨_, a.property.2 y i hy, _, b.property.2 z i hz, rfl⟩
      · exact fun _ hx => (le_sup_left : a.val ≤ a.val ⊔ b.val) hx
      · exact fun _ hx => (le_sup_right : b.val ≤ a.val ⊔ b.val) hx
    obtain ⟨j, hj⟩ := hc V C J nonempty (fun j v => v ∈ j.val)
      (fun j => subcomodule C j.val j.property.2) dir cover id
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨l, _, hl⟩ := fin_spanned j.val j.property.1
    exact ⟨l, fun v => hl v (hj v)⟩
  · rintro ⟨gens, hgens⟩ W _ _ D J hJ sub hsub hdir hcover f hf
    have hf0 : f 0 = 0 := by
      rw [← zero_smul k (0 : V), hf.2.1, zero_smul]
    have choose_bound (l : List V) : ∃ j, ∀ v ∈ l, sub j (f v) := by
      induction l with
      | nil => exact ⟨Classical.choice hJ, by simp⟩
      | cons x l ih =>
          obtain ⟨a, ha⟩ := hcover (f x)
          obtain ⟨b, hb⟩ := ih
          obtain ⟨j, haj, hbj⟩ := hdir a b
          refine ⟨j, fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with rfl | hv
          · exact haj _ ha
          · exact hbj _ (hb _ hv)
    obtain ⟨j, hj⟩ := choose_bound gens
    have comb (l : List V) (cs : List k) (hl : ∀ v ∈ l, sub j (f v)) :
        sub j (f (listSum (List.zipWith (· • ·) cs l))) := by
      induction l generalizing cs with
      | nil => simpa [List.zipWith, listSum, hf0] using (hsub j).1
      | cons a l ih =>
          cases cs with
          | nil => simpa [List.zipWith, listSum, hf0] using (hsub j).1
          | cons c cs =>
              change sub j (f (c • a + listSum (List.zipWith (· • ·) cs l)))
              rw [hf.1, hf.2.1]
              exact (hsub j).2.1 _ _ ((hsub j).2.2.1 _ _ (hl _ (by simp)))
                (ih cs (fun v hv => hl v (by simp [hv])))
    refine ⟨j, fun v => ?_⟩
    obtain ⟨cs, _, hcs⟩ := hgens v
    exact hcs ▸ comb gens cs hj

end Finite

section Linear

variable {k H ι V W : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
  (A : FreeHopfAlgebra k H ι) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

private lemma basis_sum (x : H) (L : List ι) (hL : L.Nodup)
    (hs : ∀ i, A.coord x i ≠ 0 → i ∈ L) :
    (∑ i ∈ L.toFinset, A.coord x i • A.e i) = x :=
  (sum_list L hL _).symm.trans (A.basis_repr x L hL hs)

private lemma basis_ext (f g : H →ₗ[k] W) (h : ∀ i, f (A.e i) = g (A.e i)) : f = g := by
  ext x
  obtain ⟨L, hL, hs⟩ := A.coord_fin x
  rw [← basis_sum A x L hL hs]
  simp only [map_sum, map_smul, h]

private def pureV (x : H) : V →ₗ[k] (ι →₀ V) where
  toFun v := pack (fun i => A.coord x i • v) (by
    obtain ⟨L, hn, hs⟩ := A.coord_fin x
    exact ⟨L, hn, fun i hi => hs i (fun hz => hi (by simp [hz]))⟩)
  map_add' v w := by ext i; simp [smul_add]
  map_smul' c v := by ext i; simp [smul_comm (A.coord x i) c v]

@[simp] private lemma pureV_apply (x : H) (v : V) (i : ι) :
    pureV A x v i = A.coord x i • v := rfl

private def pureH (v : V) : H →ₗ[k] (ι →₀ V) where
  toFun x := pureV A x v
  map_add' x y := by ext i; simp [A.coord_add, add_smul]
  map_smul' c x := by ext i; simp [A.coord_smul, mul_smul]

@[simp] private lemma pureH_apply (v : V) (x : H) : pureH A v x = pureV A x v := rfl

@[simp] private lemma pureV_basis (i : ι) (v : V) :
    pureV A (A.e i) v = Finsupp.single i v := by
  ext j
  by_cases h : i = j <;> simp [A.coord_e, h, eq_comm]

private lemma lsum_pure (F : ι → V →ₗ[k] W) (v : V) (B : H →ₗ[k] W)
    (h : ∀ i, F i v = B (A.e i)) (x : H) : Finsupp.lsum k F (pureV A x v) = B x := by
  have he := basis_ext A ((Finsupp.lsum k F).comp (pureH A v)) B (by
    intro i
    simpa [Finsupp.lsum_single] using h i)
  exact LinearMap.congr_fun he x

private def mulH (h : H) : H →ₗ[k] H where
  toFun x := x * h
  map_add' x y := add_mul x y h
  map_smul' c x := A.smul_mul c x h

private def act (h : H) : (ι →₀ V) →ₗ[k] (ι →₀ V) :=
  Finsupp.lsum k (fun i => pureV A (A.e i * h))

private lemma act_pure (x h : H) (v : V) :
    act A h (pureV A x v) = pureV A (x * h) v :=
  lsum_pure A _ v ((pureH A v).comp (mulH A h)) (fun _ => rfl) x

private def actH (f : ι →₀ V) : H →ₗ[k] (ι →₀ V) where
  toFun h := act A h f
  map_add' x y := by
    simp only [act, Finsupp.lsum_apply, Finsupp.sum, mul_add, ← pureH_apply,
      map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    have hh (a : H) : a * (c • x) = c • (a * x) := by
      rw [mul_comm a, A.smul_mul, mul_comm x]
    simp only [act, Finsupp.lsum_apply, Finsupp.sum, hh, ← pureH_apply, map_smul,
      Finset.smul_sum, RingHom.id_apply]

private lemma act_mul (x y : H) (f : ι →₀ V) :
    act A y (act A x f) = act A (x * y) f := by
  have he : (act A y : (ι →₀ V) →ₗ[k] _).comp (act A x) = act A (x * y) := by
    apply Finsupp.lhom_ext
    intro i v
    rw [← pureV_basis A i v]
    simp only [LinearMap.comp_apply, act_pure, mul_assoc]
  exact LinearMap.congr_fun he f

private lemma act_one (f : ι →₀ V) : act A 1 f = f := by
  have he : (act A 1 : (ι →₀ V) →ₗ[k] _) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i v
    rw [← pureV_basis A i v, act_pure, mul_one]
    rfl
  exact LinearMap.congr_fun he f

private lemma act_list (f : ι →₀ V) (L : List ι) (hL : L.Nodup)
    (hs : ∀ i, f i ≠ 0 → i ∈ L) (h : H) (j : ι) :
    act A h f j = rightActWith A L (fun i => f i) h j := by
  rw [act, sum_lsum (k := k) _ _ L.toFinset (support_le fun i hi => List.mem_toFinset.mpr (hs i hi))]
  rw [rightActWith, sum_list L hL]
  change Finsupp.lapply (R := k) j (∑ i ∈ L.toFinset, pureV A (A.e i * h) (f i)) = _
  rw [map_sum]
  rfl

private def extend (c : V →ₗ[k] (ι →₀ V)) : (ι →₀ V) →ₗ[k] (ι →₀ V) :=
  Finsupp.lsum k (fun i => (act A (A.e i)).comp c)

private lemma extend_pure (c : V →ₗ[k] (ι →₀ V)) (v : V) (x : H) :
    extend A c (pureV A x v) = act A x (c v) :=
  lsum_pure A _ v (actH A (c v)) (fun _ => rfl) x

private lemma extend_one (c : V →ₗ[k] (ι →₀ V)) (v : V) :
    extend A c (pureV A 1 v) = c v := by rw [extend_pure, act_one]

private lemma extend_act (c : V →ₗ[k] (ι →₀ V)) (h : H) (f : ι →₀ V) :
    extend A c (act A h f) = act A h (extend A c f) := by
  have he : (extend A c).comp (act A h) = (act A h).comp (extend A c) := by
    apply Finsupp.lhom_ext
    intro i v
    rw [← pureV_basis A i v]
    simp only [LinearMap.comp_apply, act_pure, extend_pure, act_mul]
  exact LinearMap.congr_fun he f

private def twist (s : H →ₗ[k] H) : (ι →₀ V) →ₗ[k] (ι →₀ V) :=
  Finsupp.lsum k (fun i => pureV A (s (A.e i)))

private lemma twist_pure (s : H →ₗ[k] H) (v : V) (x : H) :
    twist A s (pureV A x v) = pureV A (s x) v :=
  lsum_pure A _ v ((pureH A v).comp s) (fun _ => rfl) x

private lemma twist_id : (twist A LinearMap.id : (ι →₀ V) →ₗ[k] _) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro i v
  rw [← pureV_basis A i v, twist_pure]
  rfl

end Linear

section Inverse

variable {k H ι V : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
  {A : FreeHopfAlgebra k H ι} [AddCommGroup V] [Module k V]

private def coactL (C : ComoduleStr A V) : V →ₗ[k] (ι →₀ V) where
  toFun v := pack (C.coact v) (C.coact_fin v)
  map_add' v w := by ext i; exact C.coact_add v w i
  map_smul' c v := by ext i; exact C.coact_smul c v i

@[simp] private lemma coactL_apply (C : ComoduleStr A V) (v : V) (i : ι) :
    coactL C v i = C.coact v i := rfl

private def anti (A : FreeHopfAlgebra k H ι) : H →ₗ[k] H :=
  ⟨⟨A.antipode, A.antipode_add⟩, A.antipode_smul⟩

private lemma coassoc_vec (C : ComoduleStr A V) (v : V) (l : ι) :
    coactL C (coactL C v l) =
      ∑ i ∈ (coactL C v).support, pureV A (A.comul (A.e i) l) (coactL C v i) := by
  ext j
  let L := (coactL C v).support.toList
  have hs : ∀ i, C.coact v i ≠ 0 → i ∈ L := fun i hi =>
    Finset.mem_toList.mpr (Finsupp.mem_support_iff.mpr hi)
  have he := C.coact_coassoc v L (Finset.nodup_toList _) hs j l
  rw [sum_list L (Finset.nodup_toList _), Finset.toList_toFinset] at he
  change _ = Finsupp.lapply (R := k) j (∑ i ∈ (coactL C v).support,
    pureV A (A.comul (A.e i) l) (coactL C v i))
  rw [map_sum]
  exact he

private lemma counit_vec (C : ComoduleStr A V) (v : V) :
    (∑ i ∈ (coactL C v).support, A.counit (A.e i) • coactL C v i) = v := by
  let L := (coactL C v).support.toList
  have hs : ∀ i, C.coact v i ≠ 0 → i ∈ L := fun i hi =>
    Finset.mem_toList.mpr (Finsupp.mem_support_iff.mpr hi)
  have he := C.coact_counit v L (Finset.nodup_toList _) hs
  rw [sum_list L (Finset.nodup_toList _), Finset.toList_toFinset] at he
  exact he

private def twistedExtend (C : ComoduleStr A V) (s : H →ₗ[k] H) :
    (ι →₀ V) →ₗ[k] (ι →₀ V) :=
  extend A ((twist A s).comp (coactL C))

private lemma twisted_id (C : ComoduleStr A V) :
    twistedExtend C LinearMap.id = extend A (coactL C) := by
  rw [twistedExtend, twist_id, LinearMap.id_comp]

private lemma twisted_inverse (C : ComoduleStr A V) (s t : H →ₗ[k] H)
    (hst : ∀ (x : H) (L : List ι), L.Nodup → (∀ i, A.comul x i ≠ 0 → i ∈ L) →
      listSum (L.map fun i => s (A.comul x i) * t (A.e i)) = A.counit x • (1 : H)) :
    (twistedExtend C s).comp (twistedExtend C t) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro j v
  let c := coactL C
  let I := (c v).support
  let P (i : ι) := pack (A.comul (A.e i)) (A.comul_fin (A.e i))
  let T := I ∪ I.biUnion (fun i => (P i).support)
  have he : ∀ i ∈ I, (∑ l ∈ T, s (A.comul (A.e i) l) * t (A.e l)) =
      A.counit (A.e i) • (1 : H) := by
    intro i hi
    have hh := hst (A.e i) T.toList (Finset.nodup_toList _) (fun l hl =>
      Finset.mem_toList.mpr (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨i, hi, Finsupp.mem_support_iff.mpr hl⟩))))
    rwa [sum_list T.toList (Finset.nodup_toList _), Finset.toList_toFinset] at hh
  have hOne : twistedExtend C s (twistedExtend C t (pureV A 1 v)) = pureV A 1 v := by
    calc
      _ = ∑ l ∈ T, act A (t (A.e l)) (twist A s (c (c v l))) := by
        change twistedExtend C s (extend A _ (pureV A 1 v)) = _
        rw [extend_one]
        change twistedExtend C s (twist A t (c v)) = _
        have htw : twist A t (c v) = ∑ l ∈ T, pureV A (t (A.e l)) (c v l) :=
          sum_lsum _ _ T Finset.subset_union_left
        rw [htw, map_sum]
        simp only [twistedExtend, extend_pure, LinearMap.comp_apply]
        rfl
      _ = ∑ l ∈ T, ∑ i ∈ I,
          pureV A (s (A.comul (A.e i) l) * t (A.e l)) (c v i) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        change act A (t (A.e l)) (twist A s (coactL C (coactL C v l))) = _
        rw [coassoc_vec C v l, map_sum, map_sum]
        simp only [twist_pure, act_pure, c, I]
      _ = ∑ i ∈ I, ∑ l ∈ T,
          pureV A (s (A.comul (A.e i) l) * t (A.e l)) (c v i) := Finset.sum_comm
      _ = ∑ i ∈ I, A.counit (A.e i) • pureV A 1 (c v i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [← pureH_apply, ← map_sum, he i hi, map_smul]
      _ = pureV A 1 v := by
        simp_rw [← (pureV A (1 : H)).map_smul, ← map_sum, show I = (coactL C v).support from rfl,
          show c = coactL C from rfl, counit_vec C v]
  have hsingle : Finsupp.single j v = act A (A.e j) (pureV A 1 v) := by
    rw [act_pure, one_mul, pureV_basis]
  change twistedExtend C s (twistedExtend C t (Finsupp.single j v)) = Finsupp.single j v
  rw [hsingle]
  change extend A _ (extend A _ (act A (A.e j) (pureV A 1 v))) = _
  rw [extend_act, extend_act]
  exact congrArg (act A (A.e j)) hOne

end Inverse

section Descent

variable {k H ι V : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
  {A : FreeHopfAlgebra k H ι} [AddCommGroup V] [Module k V]

private def onFun (F : (ι →₀ V) →ₗ[k] (ι →₀ V)) (f : ι → V) : ι → V :=
  @dite (ι → V) (HasFinSupp f) (Classical.propDecidable _) (fun hf i => F (pack f hf) i)
    (fun _ _ => 0)

@[simp] private lemma onFun_coe (F : (ι →₀ V) →ₗ[k] (ι →₀ V)) (f : ι →₀ V) :
    onFun F (fun i => f i) = fun i => F f i := by
  rw [onFun, dif_pos (finsupp_fin f)]
  have he : pack (fun i => f i) (finsupp_fin f) = f := Finsupp.ext fun _ => rfl
  rw [he]

private lemma onFun_fin (F : (ι →₀ V) →ₗ[k] (ι →₀ V)) (f : ι → V) (hf : HasFinSupp f) :
    HasFinSupp (onFun F f) := by
  rw [onFun, dif_pos hf]
  exact finsupp_fin _

private lemma onFun_inverse (F G : (ι →₀ V) →ₗ[k] (ι →₀ V))
    (h : G.comp F = LinearMap.id) (f : ι → V) (hf : HasFinSupp f) :
    onFun G (onFun F f) = f := by
  have he : onFun F f = fun i => F (pack f hf) i := by rw [onFun, dif_pos hf]
  rw [he, onFun_coe]
  exact congrArg (fun z : ι →₀ V => fun i => z i) (LinearMap.congr_fun h (pack f hf))

private lemma onFun_linear (F : (ι →₀ V) →ₗ[k] (ι →₀ V))
    (hF : ∀ h f, F (act A h f) = act A h (F f)) :
    IsRightHLinear A (onFun F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g hf hg i
    change onFun F (fun j => (pack f hf + pack g hg) j) i = _
    rw [onFun_coe, map_add]
    change _ = onFun F (fun j => pack f hf j) i + onFun F (fun j => pack g hg j) i
    rw [onFun_coe, onFun_coe]
    rfl
  · intro c f hf i
    change onFun F (fun j => (c • pack f hf) j) i = _
    rw [onFun_coe, map_smul]
    change _ = c • onFun F (fun j => pack f hf j) i
    rw [onFun_coe]
    rfl
  · intro f L L' hL hs hL' hs' h j
    let x := pack f ⟨L, hL, hs⟩
    change onFun F (rightActWith A L (fun i => x i) h) j =
      rightActWith A L' (onFun F (fun i => x i)) h j
    have he : rightActWith A L (fun i => x i) h = fun j => act A h x j :=
      funext fun j => (act_list A x L hL hs h j).symm
    rw [he, onFun_coe, onFun_coe, hF]
    apply act_list A _ L' hL' _ h j
    change ∀ i, onFun F (fun a => x a) i ≠ 0 → i ∈ L' at hs'
    rwa [onFun_coe] at hs'


private lemma extend_tensorOne (C : ComoduleStr A V) (v : V) :
    onFun (extend A (coactL C)) (tensorOne A v) = C.coact v := by
  change onFun (extend A (coactL C)) (fun i => pureV A 1 v i) = _
  rw [onFun_coe, extend_one]
  rfl

private def toDescent (C : ComoduleStr A V) : DescentStr A V where
  toFun := onFun (extend A (coactL C))
  invFun := onFun (twistedExtend C (anti A))
  fin := onFun_fin _
  inv_fin := onFun_fin _
  left_inv := onFun_inverse _ _ (by
    rw [← twisted_id C]
    exact twisted_inverse C (anti A) LinearMap.id A.antipode_left)
  right_inv := onFun_inverse _ _ (by
    rw [← twisted_id C]
    exact twisted_inverse C LinearMap.id (anti A) A.antipode_right)
  right_linear := onFun_linear _ (extend_act A _)
  counit := by simp only [extend_tensorOne]; exact C.coact_counit
  cocycle := by simp only [extend_tensorOne]; exact C.coact_coassoc

private lemma toDescent_one (C : ComoduleStr A V) (v : V) :
    (toDescent C).toFun (tensorOne A v) = C.coact v :=
  extend_tensorOne C v

private def descentL (D : DescentStr A V) : (ι →₀ V) →ₗ[k] (ι →₀ V) where
  toFun x := pack _ (D.fin _ (finsupp_fin x))
  map_add' x y := by
    ext i
    exact D.right_linear.1 _ _ (finsupp_fin x) (finsupp_fin y) i
  map_smul' c x := by
    ext i
    exact D.right_linear.2.1 c _ (finsupp_fin x) i

private lemma descent_act (D : DescentStr A V) (h : H) (f : ι →₀ V) :
    descentL D (act A h f) = act A h (descentL D f) := by
  ext j
  let L := f.support.toList
  let L' := (descentL D f).support.toList
  have hs : ∀ i, f i ≠ 0 → i ∈ L := fun i hi =>
    Finset.mem_toList.mpr (Finsupp.mem_support_iff.mpr hi)
  have hs' : ∀ i, descentL D f i ≠ 0 → i ∈ L' := fun i hi =>
    Finset.mem_toList.mpr (Finsupp.mem_support_iff.mpr hi)
  have e : (fun i => act A h f i) = rightActWith A L (fun i => f i) h :=
    funext fun i => act_list A f L (Finset.nodup_toList _) hs h i
  rw [act_list A (descentL D f) L' (Finset.nodup_toList _) hs']
  change D.toFun (fun i => act A h f i) j =
    rightActWith A L' (D.toFun (fun i => f i)) h j
  rw [e]
  exact D.right_linear.2.2 _ L L' (Finset.nodup_toList _) hs (Finset.nodup_toList _) hs' h j

private def fromDescent (D : DescentStr A V) : ComoduleStr A V where
  coact v i := descentL D (pureV A 1 v) i
  coact_fin v := finsupp_fin _
  coact_add v w i := by rw [map_add, map_add]; rfl
  coact_smul c v i := by rw [map_smul, map_smul]; rfl
  coact_counit := D.counit
  coact_coassoc := D.cocycle

private lemma descent_ext (D : DescentStr A V) (C : ComoduleStr A V)
    (h : ∀ v, D.toFun (tensorOne A v) = C.coact v) :
    descentL D = extend A (coactL C) := by
  apply Finsupp.lhom_ext
  intro i v
  have he : Finsupp.single i v = act A (A.e i) (pureV A 1 v) := by
    rw [act_pure, one_mul, pureV_basis]
  rw [he, descent_act, extend_act, extend_one]
  congr 1
  ext j
  exact congrFun (h v) j

private lemma descent_unique (D₁ D₂ : DescentStr A V)
    (h : ∀ v, D₁.toFun (tensorOne A v) = D₂.toFun (tensorOne A v))
    (f : ι → V) (hf : HasFinSupp f) : D₁.toFun f = D₂.toFun f ∧ D₁.invFun f = D₂.invFun f := by
  have hlin : descentL D₁ = descentL D₂ :=
    (descent_ext D₁ (fromDescent D₂) h).trans (descent_ext D₂ (fromDescent D₂) fun _ => rfl).symm
  have eq (g : ι → V) (hg : HasFinSupp g) : D₁.toFun g = D₂.toFun g :=
    congrArg (fun z : ι →₀ V => fun i => z i) (LinearMap.congr_fun hlin (pack g hg))
  refine ⟨eq f hf, ?_⟩
  calc
    D₁.invFun f = D₁.invFun (D₂.toFun (D₂.invFun f)) := by rw [D₂.right_inv f hf]
    _ = D₁.invFun (D₁.toFun (D₂.invFun f)) := by rw [eq _ (D₂.inv_fin f hf)]
    _ = D₂.invFun f := D₁.left_inv _ (D₂.inv_fin f hf)

end Descent

section Morphisms

variable {k H ι V W : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
  {A : FreeHopfAlgebra k H ι} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

private lemma map_pure (F : V →ₗ[k] W) (x : H) (v : V) :
    Finsupp.mapRange.linearMap F (pureV A x v) = pureV A x (F v) := by
  ext j
  exact F.map_smul (A.coord x j) v

private lemma map_act (F : V →ₗ[k] W) (h : H) (f : ι →₀ V) :
    Finsupp.mapRange.linearMap F (act A h f) = act A h (Finsupp.mapRange.linearMap F f) := by
  have he : (Finsupp.mapRange.linearMap F).comp (act A h) =
      (act A h).comp (Finsupp.mapRange.linearMap F) := by
    apply Finsupp.lhom_ext
    intro i v
    rw [← pureV_basis A i v]
    simp only [LinearMap.comp_apply, act_pure, map_pure]
  exact LinearMap.congr_fun he f

private lemma morphisms (CV : ComoduleStr A V) (CW : ComoduleStr A W)
    (DV : DescentStr A V) (DW : DescentStr A W)
    (hv : ∀ v, DV.toFun (tensorOne A v) = CV.coact v)
    (hw : ∀ w, DW.toFun (tensorOne A w) = CW.coact w)
    (f : V → W) : IsComoduleHom CV CW f ↔ IsDescentHom DV DW f := by
  constructor
  · rintro ⟨ha, hs, hc⟩
    let F : V →ₗ[k] W := ⟨⟨f, ha⟩, hs⟩
    have hco (v : V) : coactL CW (F v) = Finsupp.mapRange.linearMap F (coactL CV v) :=
      Finsupp.ext fun i => hc v i
    have he : (descentL DW).comp (Finsupp.mapRange.linearMap F) =
        (Finsupp.mapRange.linearMap F).comp (descentL DV) := by
      rw [descent_ext DV CV hv, descent_ext DW CW hw]
      apply Finsupp.lhom_ext
      intro i v
      rw [← pureV_basis A i v]
      simp only [LinearMap.comp_apply, map_pure, extend_pure, map_act, hco]
    exact ⟨ha, hs, fun g hg i =>
      congrArg (fun z : ι →₀ W => z i) (LinearMap.congr_fun he (pack g hg))⟩
  · rintro ⟨ha, hs, hd⟩
    refine ⟨ha, hs, fun v i => ?_⟩
    have he : (fun j => f (tensorOne A v j)) = tensorOne A (f v) :=
      funext fun j => hs (A.coord 1 j) v
    have hh := hd (tensorOne A v) (finsupp_fin (pureV A 1 v)) i
    rw [he, hw, hv] at hh
    exact hh

end Morphisms

end

end OMA.S_mo_382201.Proof

open OMA.S_mo_382201 OMA.S_mo_382201.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_382201.main := by
  intro k H ι _ _ _ _ A
  refine ⟨fun V _ _ C v => fundamental C v, fun V _ _ C => compact_iff C, ?_, ?_, ?_⟩
  · intro V _ _
    exact ⟨fun C => ⟨toDescent C, toDescent_one C⟩,
      fun D => ⟨fromDescent D, fun _ => rfl⟩, descent_unique⟩
  · intro V W _ _ _ _ CV CW DV DW hv hw f
    exact morphisms CV CW DV DW hv hw f
  · intro V _ _ d lo hi hd hb
    constructor
    · intro C hC
      let D (n : ℤ) := toDescent (C n)
      have hD (n : ℤ) := toDescent_one (C n)
      refine ⟨D, hD, fun n => ?_, by simp only [compact_iff]⟩
      exact (morphisms (C n) (C (n + 1)) (D n) (D (n + 1))
        (hD n) (hD (n + 1)) (d n)).mp (hC n)
    · intro D hD
      let C (n : ℤ) := fromDescent (D n)
      have hC (n : ℤ) (v : V n) : (D n).toFun (tensorOne A v) = (C n).coact v := rfl
      refine ⟨C, fun n v => (hC n v).symm, fun n => ?_, by simp only [compact_iff]⟩
      exact (morphisms (C n) (C (n + 1)) (D n) (D (n + 1))
        (hC n) (hC (n + 1)) (d n)).mpr (hD n)
