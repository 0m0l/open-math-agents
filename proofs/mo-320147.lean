import OMAStatements.S_mo_320147

open Set Filter Topology TopologicalSpace

namespace OMA.Mo320147

-- The kernel consists of sequences that equal the identity on an ultrafilter-large set.
-- To prove Baireness, extend two finite initial segments alternately so their new nonidentity
-- coordinates are disjoint. The ultrafilter selects at least one of the resulting sequences.

universe u

variable {A : Type u}

def cylinder (a : ℕ → A) (n : ℕ) : Set (ℕ → A) :=
  {x | ∀ j < n, x j = a j}

lemma cylinder_open [TopologicalSpace A] [DiscreteTopology A] (a : ℕ → A) (n : ℕ) : IsOpen (cylinder a n) := by
  induction n with
  | zero =>
    convert (isOpen_univ : IsOpen (univ : Set (ℕ → A))) using 1
    ext x
    simp [cylinder]
  | succ n ih =>
    have he : cylinder a (n + 1) = cylinder a n ∩ (fun x : ℕ → A => x n) ⁻¹' {a n} := by
      ext x
      constructor
      · intro hx
        exact ⟨fun j hj => hx j (by omega), hx n (by omega)⟩
      · intro hx j hj
        have h : j < n ∨ j = n := by omega
        rcases h with h | rfl
        · exact hx.1 j h
        · exact hx.2
    rw [he]
    exact ih.inter ((isOpen_discrete _).preimage (continuous_apply n))

lemma cylinder_subset_open [TopologicalSpace A] {O : Set (ℕ → A)} (ho : IsOpen O) {a : ℕ → A} (ha : a ∈ O) :
    ∃ n, cylinder a n ⊆ O := by
  have hm := ho.mem_nhds ha
  rw [nhds_pi] at hm
  obtain ⟨I, hI, t, ht, hsub⟩ := Filter.mem_pi.mp hm
  obtain ⟨k, hk⟩ := bddAbove_def.mp hI.bddAbove
  refine ⟨k + 1, fun x hx => hsub (fun i hi => ?_)⟩
  rw [hx i (Nat.lt_succ_of_le (hk i hi))]
  exact mem_of_mem_nhds (ht i)

def pad [One A] (a : ℕ → A) (n : ℕ) : ℕ → A := fun j => if j < n then a j else 1

lemma pad_mem_cylinder [One A] (a : ℕ → A) (n : ℕ) : pad a n ∈ cylinder a n :=
  fun _ hj => if_pos hj

abbrev restricted (F : Ultrafilter ℕ) (A : Type u) [One A] :=
  {a : ℕ → A // {j | a j = 1} ∈ (F : Filter ℕ)}

lemma tail_mem (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ cofinite) (n : ℕ) :
    {j | n ≤ j} ∈ (F : Filter ℕ) := by
  apply hF
  rw [mem_cofinite]
  convert (Set.finite_Iio n) using 1
  ext j
  simp

lemma pad_mem_restricted [One A] (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ cofinite)
    (a : ℕ → A) (n : ℕ) : {j | pad a n j = 1} ∈ (F : Filter ℕ) :=
  mem_of_superset (tail_mem F hF n) fun _ hj => if_neg (not_lt.mpr hj)

lemma restricted_dense [One A] [TopologicalSpace A] (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ cofinite) :
    Dense (Set.range (Subtype.val : restricted F A → ℕ → A)) := by
  refine dense_iff_inter_open.mpr fun U hU hUne => ?_
  obtain ⟨a, ha⟩ := hUne
  obtain ⟨n, hn⟩ := cylinder_subset_open hU ha
  exact ⟨pad a n, hn (pad_mem_cylinder a n), ⟨⟨pad a n, pad_mem_restricted F hF a n⟩, rfl⟩⟩

structure PairPrefix (A : Type u) where
  len : ℕ
  left : ℕ → A
  right : ℕ → A

namespace PairPrefix

def Extends (p q : PairPrefix A) : Prop :=
  p.len ≤ q.len ∧ q.left ∈ cylinder p.left p.len ∧ q.right ∈ cylinder p.right p.len

lemma extends_refl (p : PairPrefix A) : p.Extends p :=
  ⟨le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma extends_trans {p q r : PairPrefix A} (hpq : p.Extends q) (hqr : q.Extends r) :
    p.Extends r :=
  ⟨hpq.1.trans hqr.1,
    fun j hj => (hqr.2.1 j (hj.trans_le hpq.1)).trans (hpq.2.1 j hj),
    fun j hj => (hqr.2.2 j (hj.trans_le hpq.1)).trans (hpq.2.2 j hj)⟩

lemma extend_dense [One A] [TopologicalSpace A] [DiscreteTopology A] {D : Set (ℕ → A)} (hDo : IsOpen D) (hDd : Dense D)
    (p : PairPrefix A) :
    ∃ q : PairPrefix A, p.Extends q ∧ p.len < q.len ∧
      cylinder q.left q.len ⊆ D ∧ cylinder q.right q.len ⊆ D ∧
      ∀ j, p.len ≤ j → j < q.len → q.left j = 1 ∨ q.right j = 1 := by
  obtain ⟨a, hpa, ha⟩ := hDd.inter_open_nonempty _ (cylinder_open p.left p.len)
    ⟨p.left, fun _ _ => rfl⟩
  obtain ⟨k₀, hk₀⟩ := cylinder_subset_open hDo ha
  let k := max (p.len + 1) k₀
  obtain ⟨b, hpb, hb⟩ := hDd.inter_open_nonempty _ (cylinder_open (pad p.right p.len) k)
    ⟨pad p.right p.len, fun _ _ => rfl⟩
  obtain ⟨l₀, hl₀⟩ := cylinder_subset_open hDo hb
  let l := max k l₀
  have hpk : p.len < k := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hkl : k ≤ l := le_max_left _ _
  refine ⟨⟨l, pad a k, b⟩, ⟨hpk.le.trans hkl, ?_, ?_⟩, hpk.trans_le hkl, ?_, ?_, ?_⟩
  · intro j hj
    exact (if_pos (hj.trans hpk)).trans (hpa j hj)
  · intro j hj
    exact (hpb j (hj.trans hpk)).trans (if_pos hj)
  · intro x hx
    apply hk₀
    intro j hj
    have hjk : j < k := hj.trans_le (le_max_right _ _)
    exact (hx j (hjk.trans_le hkl)).trans (if_pos hjk)
  · intro x hx
    exact hl₀ fun j hj => hx j (hj.trans_le (le_max_right _ _))
  · intro j hj _
    by_cases hjk : j < k
    · exact Or.inr ((hpb j hjk).trans (if_neg (not_lt.mpr hj)))
    · exact Or.inl (if_neg hjk)

end PairPrefix

lemma baire_restricted [One A] [TopologicalSpace A] [DiscreteTopology A]
    (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ cofinite) :
    BaireSpace (restricted F A) := by
  classical
  constructor
  intro D hDo hDd
  refine dense_iff_inter_open.mpr fun U hU hUne => ?_
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨a, ha⟩ := hUne
  obtain ⟨n, hn⟩ := cylinder_subset_open hO ha
  choose D' hD'o hD'e using fun m => isOpen_induced_iff.mp (hDo m)
  have hD'd (m : ℕ) : Dense (D' m) := by
    refine dense_iff_inter_open.mpr fun V hV hVne => ?_
    obtain ⟨_, hxV, a, rfl⟩ := (restricted_dense F hF).inter_open_nonempty V hV hVne
    obtain ⟨b, hbV, hbD⟩ := (hDd m).inter_open_nonempty _
      (hV.preimage continuous_subtype_val) ⟨a, hxV⟩
    refine ⟨b.val, hbV, ?_⟩
    change b ∈ Subtype.val ⁻¹' D' m
    rw [hD'e m]
    exact hbD
  choose next hnext using fun (m : ℕ) (p : PairPrefix A) =>
    PairPrefix.extend_dense (hD'o m) (hD'd m) p
  let P : ℕ → PairPrefix A := Nat.rec ⟨n, a.val, a.val⟩ next
  have step (m : ℕ) := hnext m (P m)
  have chain_extends (m k : ℕ) (hmk : m ≤ k) : (P m).Extends (P k) := by
    induction k, hmk using Nat.le_induction with
    | base => exact PairPrefix.extends_refl _
    | succ k hmk ih => exact PairPrefix.extends_trans ih (step k).1
  have len_le (m : ℕ) : m ≤ (P m).len := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => exact (Nat.succ_le_succ ih).trans (step m).2.1
  let x (j : ℕ) := (P (j + 1)).left j
  let y (j : ℕ) := (P (j + 1)).right j
  have agree (m j : ℕ) (hj : j < (P m).len) :
      x j = (P m).left j ∧ y j = (P m).right j := by
    by_cases h : m ≤ j + 1
    · exact ⟨(chain_extends m (j + 1) h).2.1 j hj, (chain_extends m (j + 1) h).2.2 j hj⟩
    · have h' : j + 1 ≤ m := by omega
      have hj' : j < (P (j + 1)).len := (Nat.lt_succ_self j).trans_le (len_le _)
      exact ⟨((chain_extends (j + 1) m h').2.1 j hj').symm, ((chain_extends (j + 1) m h').2.2 j hj').symm⟩
  have disj (m j : ℕ) (hjn : n ≤ j) (hj : j < (P m).len) :
      (P m).left j = 1 ∨ (P m).right j = 1 := by
    induction m with
    | zero => exact (not_lt.mpr hjn hj).elim
    | succ m ih =>
      by_cases hjm : j < (P m).len
      · rcases ih hjm with h | h
        · exact Or.inl (((step m).1.2.1 j hjm).trans h)
        · exact Or.inr (((step m).1.2.2 j hjm).trans h)
      · exact (step m).2.2.2.2 j (not_lt.mp hjm) hj
  have hxy : {j | x j = 1} ∪ {j | y j = 1} ∈ (F : Filter ℕ) := by
    refine mem_of_superset (tail_mem F hF n) fun j hj => ?_
    have hj' : j < (P (j + 1)).len := (Nat.lt_succ_self j).trans_le (len_le _)
    exact disj (j + 1) j hj hj'
  rcases Ultrafilter.union_mem_iff.mp hxy with hx | hy
  · refine ⟨⟨x, hx⟩, hn (fun j hj => (agree 0 j hj).1), mem_iInter.mpr fun m => ?_⟩
    rw [← hD'e m]
    exact (step m).2.2.1 fun j hj => (agree (m + 1) j hj).1
  · refine ⟨⟨y, hy⟩, hn (fun j hj => (agree 0 j hj).2), mem_iInter.mpr fun m => ?_⟩
    rw [← hD'e m]
    exact (step m).2.2.2.1 fun j hj => (agree (m + 1) j hj).2


-- The graph records a real value attained on an ultrafilter-large set of coordinates.
-- The coordinates have the discrete topology, whereas the recorded value has its usual topology.
abbrev Q := Multiplicative ℝ

def Disc : Type u := ULift.{u} Q

instance : Group Disc.{u} := inferInstanceAs (Group (ULift.{u} Q))
instance : TopologicalSpace Disc.{u} := ⊥
instance : DiscreteTopology Disc.{u} := ⟨rfl⟩
instance : IsTopologicalGroup Disc.{u} := by infer_instance

def discOf : Q ≃* Disc.{u} where
  toFun := fun q => (ULift.up q : ULift.{u} Q)
  invFun := fun d => (show ULift.{u} Q from d).down
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_mul' := fun _ _ => rfl

def graph (F : Ultrafilter ℕ) : Subgroup ((ℕ → Disc.{u}) × Q) where
  carrier := {x | {j | x.1 j = discOf.{u} x.2} ∈ (F : Filter ℕ)}
  one_mem' := by
    change {j : ℕ | (1 : Disc.{u}) = discOf.{u} 1} ∈ (F : Filter ℕ)
    simp
  mul_mem' := by
    intro x y hx hy
    change {j | x.1 j = discOf.{u} x.2} ∈ (F : Filter ℕ) at hx
    change {j | y.1 j = discOf.{u} y.2} ∈ (F : Filter ℕ) at hy
    change {j | x.1 j * y.1 j = discOf.{u} (x.2 * y.2)} ∈ (F : Filter ℕ)
    exact mem_of_superset (inter_mem hx hy) fun j hj => by
      change x.1 j = discOf.{u} x.2 ∧ y.1 j = discOf.{u} y.2 at hj
      change x.1 j * y.1 j = discOf.{u} (x.2 * y.2)
      rw [hj.1, hj.2, map_mul]
  inv_mem' := by
    intro x hx
    change {j | x.1 j = discOf.{u} x.2} ∈ (F : Filter ℕ) at hx
    change {j | (x.1 j)⁻¹ = discOf.{u} x.2⁻¹} ∈ (F : Filter ℕ)
    exact mem_of_superset hx fun j hj => by
      change x.1 j = discOf.{u} x.2 at hj
      change (x.1 j)⁻¹ = discOf.{u} x.2⁻¹
      rw [hj, map_inv]

abbrev Bad (F : Ultrafilter ℕ) := ↥(graph.{u} F)

def project (F : Ultrafilter ℕ) : Bad.{u} F →* Q where
  toFun := fun x => x.val.2
  map_one' := rfl
  map_mul' := fun _ _ => rfl

lemma project_continuous (F : Ultrafilter ℕ) : Continuous (project.{u} F) :=
  continuous_snd.comp continuous_subtype_val

def lift (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ cofinite)
    (a : ℕ → Disc.{u}) (n : ℕ) (q : Q) : Bad.{u} F :=
  ⟨(fun j => if j < n then a j else discOf.{u} q, q),
    mem_of_superset (tail_mem F hF n) fun _ hj => if_neg (not_lt.mpr hj)⟩

lemma project_surjective (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ cofinite) :
    Function.Surjective (project.{u} F) :=
  fun q => ⟨lift.{u} F hF 1 0 q, rfl⟩

lemma rectangle {O : Set ((ℕ → Disc.{u}) × Q)} (hO : IsOpen O)
    {x : (ℕ → Disc.{u}) × Q} (hx : x ∈ O) :
    ∃ n : ℕ, ∃ V : Set Q, IsOpen V ∧ x.2 ∈ V ∧ (cylinder x.1 n ×ˢ V) ⊆ O := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    (show O ∈ 𝓝 (x.1, x.2) from hO.mem_nhds hx)
  obtain ⟨U', hU'U, hU'o, hxU'⟩ := mem_nhds_iff.mp hU
  obtain ⟨V', hV'V, hV'o, hxV'⟩ := mem_nhds_iff.mp hV
  obtain ⟨n, hn⟩ := cylinder_subset_open hU'o hxU'
  exact ⟨n, V', hV'o, hxV', fun _ h => hUV ⟨hU'U (hn h.1), hV'V h.2⟩⟩

lemma project_open (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ cofinite) :
    IsOpenMap (project.{u} F) := by
  intro U hU
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hU
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro q ⟨x, hx, rfl⟩
  obtain ⟨n, V, hV, hqV, hrect⟩ := rectangle.{u} (x := x.val) hO hx
  refine Filter.mem_of_superset (hV.mem_nhds hqV) ?_
  intro y hy
  exact ⟨lift.{u} F hF x.val.1 n y, hrect ⟨fun j hj => if_pos hj, hy⟩, rfl⟩

abbrev Kernel (F : Ultrafilter ℕ) := (project.{u} F).ker

lemma kernel_closed (F : Ultrafilter ℕ) : IsClosed (Kernel.{u} F : Set (Bad.{u} F)) :=
  isClosed_eq (project_continuous.{u} F) continuous_const

def kernel_homeo (F : Ultrafilter ℕ) : Kernel.{u} F ≃ₜ restricted F Disc.{u} where
  toFun := fun x => ⟨x.val.val.1, by
    have hq : x.val.val.2 = 1 := x.property
    have hx : {j | x.val.val.1 j = discOf.{u} x.val.val.2} ∈ (F : Filter ℕ) := x.val.property
    simpa only [hq, map_one] using hx⟩
  invFun := fun a => ⟨⟨(a.val, 1), by
    change {j | a.val j = discOf.{u} 1} ∈ (F : Filter ℕ)
    simpa only [map_one] using a.property⟩, rfl⟩
  left_inv := fun x => by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (show 1 = x.val.val.2 from (show x.val.val.2 = 1 from x.property).symm)
  right_inv := fun _ => rfl
  continuous_toFun := (continuous_fst.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _ |>.subtype_mk _

lemma quotient_homeo (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ cofinite) :
    Nonempty (Bad.{u} F ⧸ Kernel.{u} F ≃ₜ Q) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective (project.{u} F) (project_surjective.{u} F hF)
  have he (x : Bad.{u} F) : e (QuotientGroup.mk x) = project.{u} F x := rfl
  have hc : Continuous e :=
    (QuotientGroup.isQuotientMap_mk (Kernel.{u} F)).continuous_iff.mpr (project_continuous.{u} F)
  have ho : IsOpenMap e := by
    intro U hU
    have h := project_open.{u} F hF _ (hU.preimage QuotientGroup.continuous_mk)
    convert h using 1
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨x, hy, (he x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨QuotientGroup.mk x, hx, he x⟩
  exact ⟨e.toEquiv.toHomeomorphOfContinuousOpen hc ho⟩

lemma countablyCellular_of_secondCountable {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] : OMA.S_mo_320147.CountablyCellular X := by
  classical
  intro C hC hdis
  obtain ⟨b, hb, _, hbas⟩ := exists_countable_basis X
  have hchoose (U : C) : ∃ V ∈ b, V.Nonempty ∧ V ⊆ U.val := by
    obtain ⟨x, hx⟩ := (hC U.val U.property).2
    obtain ⟨V, hVb, hxV, hVU⟩ := hbas.exists_subset_of_mem_open hx (hC U.val U.property).1
    exact ⟨V, hVb, ⟨x, hxV⟩, hVU⟩
  choose v hv hne hsub using hchoose
  let : Countable b := hb.to_subtype
  have hinj : Function.Injective (fun U : C => (⟨v U, hv U⟩ : b)) := by
    intro U V he
    have he' : v U = v V := congrArg Subtype.val he
    obtain ⟨x, hx⟩ := hne U
    exact Subtype.ext (pairwiseDisjoint_iff.mp hdis U.property V.property
      ⟨x, hsub U hx, hsub V (he' ▸ hx)⟩)
  let : Countable C := hinj.countable
  exact Set.countable_coe_iff.mp inferInstance

lemma not_baire_graph (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ cofinite) :
    ¬ BaireSpace (Bad.{u} F) := by
  intro hB
  let : BaireSpace (Bad.{u} F) := hB
  let D (n : ℕ) : Set (Bad.{u} F) := {x | discOf.{u}.symm (x.val.1 n) ≠ x.val.2}
  have hDo (n : ℕ) : IsOpen (D n) := by
    have hc : Continuous (fun x : Bad.{u} F => discOf.{u}.symm (x.val.1 n)) :=
      continuous_of_discreteTopology.comp
        ((continuous_apply n).comp (continuous_fst.comp continuous_subtype_val))
    exact (isClosed_eq hc (project_continuous.{u} F)).isOpen_compl
  have hDd (n : ℕ) : Dense (D n) := by
    refine dense_iff_inter_open.mpr fun U hU hUne => ?_
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨x, hx⟩ := hUne
    obtain ⟨k, V, hV, hxV, hrect⟩ := rectangle.{u} (x := x.val) hO hx
    have hd : Dense ({discOf.{u}.symm (x.val.1 n)}ᶜ : Set Q) := by
      change Dense ({Multiplicative.toAdd (discOf.{u}.symm (x.val.1 n))}ᶜ : Set ℝ)
      exact dense_compl_singleton _
    obtain ⟨q, hqV, hq⟩ := hd.inter_open_nonempty V hV ⟨x.val.2, hxV⟩
    let m := max k (n + 1)
    refine ⟨lift.{u} F hF x.val.1 m q, hrect ⟨fun j hj => if_pos (hj.trans_le (le_max_left _ _)), hqV⟩, ?_⟩
    change discOf.{u}.symm (if n < m then x.val.1 n else discOf.{u} q) ≠ q
    rw [if_pos ((Nat.lt_succ_self n).trans_le (le_max_right _ _))]
    exact Ne.symm hq
  obtain ⟨x, _, hx⟩ := (dense_iInter_of_isOpen_nat hDo hDd).inter_open_nonempty
    univ isOpen_univ ⟨1, mem_univ _⟩
  have he : {j | x.val.1 j = discOf.{u} x.val.2} ∈ (F : Filter ℕ) := x.property
  obtain ⟨n, hn⟩ := Filter.nonempty_of_mem he
  apply mem_iInter.mp hx n
  change x.val.1 n = discOf.{u} x.val.2 at hn
  rw [hn, discOf.{u}.symm_apply_apply]

end OMA.Mo320147

open OMA.Mo320147

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320147.main) := by
  intro h
  let F : Ultrafilter ℕ := Ultrafilter.of cofinite
  have hF : (F : Filter ℕ) ≤ cofinite := Ultrafilter.of_le _
  refine not_baire_graph F hF (h _ _ (kernel_closed F) ?_ ?_ ?_)
  · exact @Homeomorph.baireSpace _ _ _ _ (baire_restricted F hF) (kernel_homeo F).symm
  · exact (quotient_homeo F hF).elim fun e => e.symm.baireSpace
  · exact Or.inr <| (quotient_homeo F hF).elim fun e =>
      @countablyCellular_of_secondCountable _ _ e.secondCountableTopology
