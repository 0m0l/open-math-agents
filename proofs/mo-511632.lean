import OMAStatements.S_mo_511632

open OMA.S_mo_511632

namespace OMA.P_mo_511632

section BasicAct

variable {k G : Type} [Field k] [Group G] {K : Subgroup G}

def actLinear (V : SmoothRep k G K) (g : G) : V.Carrier →ₗ[k] V.Carrier where
  toFun := V.act g
  map_add' := V.act_add g
  map_smul' := V.act_smul g

lemma act_zero (V : SmoothRep k G K) (g : G) : V.act g 0 = 0 := by
  have h : V.act g (0 : V.Carrier) = V.act g ((0 : k) • (0 : V.Carrier)) := by rw [zero_smul]
  rw [h, V.act_smul, zero_smul]

lemma act_neg (V : SmoothRep k G K) (g : G) (v : V.Carrier) : V.act g (-v) = -V.act g v := by
  have h : V.act g (-v) = V.act g ((-1 : k) • v) := by simp
  rw [h, V.act_smul]
  simp

lemma act_sub (V : SmoothRep k G K) (g : G) (v w : V.Carrier) :
    V.act g (v - w) = V.act g v - V.act g w := by
  rw [sub_eq_add_neg, V.act_add, act_neg, ← sub_eq_add_neg]

lemma act_sum {ι : Type*} (V : SmoothRep k G K) (g : G) (s : Finset ι) (f : ι → V.Carrier) :
    V.act g (∑ i ∈ s, f i) = ∑ i ∈ s, V.act g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, V.act_add, ih]

lemma act_inv_act (V : SmoothRep k G K) (g : G) (v : V.Carrier) :
    V.act g⁻¹ (V.act g v) = v := by
  rw [← V.act_mul, inv_mul_cancel, V.act_one]

lemma act_act_inv (V : SmoothRep k G K) (g : G) (v : V.Carrier) :
    V.act g (V.act g⁻¹ v) = v := by
  rw [← V.act_mul, mul_inv_cancel, V.act_one]

lemma subrep_ext {V : SmoothRep k G K} {W₁ W₂ : Subrep V}
    (h : W₁.toSubmodule = W₂.toSubmodule) : W₁ = W₂ := by
  cases W₁; cases W₂; simp only at h; subst h; rfl

lemma kGeneratedSubrep_le {V : SmoothRep k G K} (W : Subrep V) :
    W.kGeneratedSubrep.toSubmodule ≤ W.toSubmodule := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g, v, hv, rfl⟩
  exact W.invariant g v hv.1

lemma kGeneratedSubrep_le_of_fixed_le {V : SmoothRep k G K} {W₁ W₂ : Subrep V}
    (h : W₁.fixedSubspace ≤ W₂.toSubmodule) :
    W₁.kGeneratedSubrep.toSubmodule ≤ W₂.toSubmodule := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g, v, hv, rfl⟩
  exact W₂.invariant g v (h hv)

lemma fixed_le_kGeneratedSubrep {V : SmoothRep k G K} (W : Subrep V) :
    W.fixedSubspace ≤ W.kGeneratedSubrep.toSubmodule := by
  intro v hv
  exact Submodule.subset_span ⟨1, v, hv, V.act_one v⟩

lemma kGeneratedSubrep_top_le (V : SmoothRep k G K) :
    V.fixedSubspace ≤ V.kGeneratedSubrep.toSubmodule := by
  intro v hv
  exact Submodule.subset_span ⟨1, v, hv, V.act_one v⟩

/-- Correspondence between subrepresentations of `W.asRep` and subrepresentations of `V` inside `W`. -/
def subrepLift {V : SmoothRep k G K} {W : Subrep V} (U : Subrep W.asRep) : Subrep V where
  toSubmodule := U.toSubmodule.map W.toSubmodule.subtype
  invariant g _ := by
    rintro ⟨v, hv, rfl⟩
    exact ⟨⟨V.act g v.1, W.invariant g v.1 v.2⟩, U.invariant g v hv, rfl⟩

def subrepRestrict {V : SmoothRep k G K} (W : Subrep V) (U : Subrep V)
    (hle : U.toSubmodule ≤ W.toSubmodule) : Subrep W.asRep where
  toSubmodule := U.toSubmodule.comap W.toSubmodule.subtype
  invariant g v hv := U.invariant g v.1 hv

lemma subrepLift_le {V : SmoothRep k G K} {W : Subrep V} (U : Subrep W.asRep) :
    (subrepLift U).toSubmodule ≤ W.toSubmodule := by
  rintro _ ⟨v, _, rfl⟩
  exact v.2

lemma subrepLift_fixed {V : SmoothRep k G K} {W : Subrep V} (U : Subrep W.asRep) :
    (subrepLift U).fixedSubspace = U.fixedSubspace.map W.toSubmodule.subtype := by
  ext x
  constructor
  · rintro ⟨⟨⟨v, hvW⟩, hvU, rfl⟩, hfix⟩
    exact ⟨⟨v, hvW⟩, ⟨hvU, fun h hh => Subtype.ext (hfix h hh)⟩, rfl⟩
  · rintro ⟨⟨v, hvW⟩, ⟨hvU, hfix⟩, rfl⟩
    exact ⟨⟨⟨v, hvW⟩, hvU, rfl⟩, fun h hh => congrArg Subtype.val (hfix h hh)⟩

lemma kGenerated_subrepLift {V : SmoothRep k G K} {W : Subrep V} (U : Subrep W.asRep) :
    (subrepLift U).kGeneratedSubrep.toSubmodule =
      U.kGeneratedSubrep.toSubmodule.map W.toSubmodule.subtype := by
  letI : Module k W.toSubmodule := W.asRep.module
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, v, hv, rfl⟩
    rw [subrepLift_fixed] at hv
    rcases hv with ⟨u, hu, rfl⟩
    refine ⟨⟨V.act g u.1, W.invariant g u.1 u.2⟩, ?_, rfl⟩
    exact Submodule.subset_span (s := { w : W.asRep.Carrier | ∃ g' : G, ∃ u' ∈ U.fixedSubspace, W.asRep.act g' u' = w })
      ⟨g, u, hu, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine Submodule.span_induction (R := k) (M := W.asRep.Carrier)
      (p := fun x _ => x.1 ∈ (subrepLift U).kGeneratedSubrep.toSubmodule)
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨g, u, hu, rfl⟩
      refine Submodule.subset_span ⟨g, u.1, ?_, rfl⟩
      rw [subrepLift_fixed]
      exact ⟨u, hu, rfl⟩
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      exact Submodule.smul_mem _ c hx

lemma allSubrepsKGenerated_of_le {V : SmoothRep k G K} {W : Subrep V}
    (hW : AllSubrepsKGenerated W.asRep) (U : Subrep V) (hle : U.toSubmodule ≤ W.toSubmodule) :
    U.kGeneratedSubrep = U := by
  have h := congrArg Subrep.toSubmodule (hW (subrepRestrict W U hle))
  have hlift : subrepLift (subrepRestrict W U hle) = U := by
    apply subrep_ext
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hx; exact ⟨⟨x, hle hx⟩, hx, rfl⟩
  apply subrep_ext
  rw [← hlift, kGenerated_subrepLift, h]
  rfl

lemma allSubrepsKGenerated_asRep_iff {V : SmoothRep k G K} (W : Subrep V) :
    AllSubrepsKGenerated W.asRep ↔
      ∀ U : Subrep V, U.toSubmodule ≤ W.toSubmodule → U.kGeneratedSubrep = U := by
  constructor
  · exact allSubrepsKGenerated_of_le
  · intro h U
    have hU := congrArg Subrep.toSubmodule (h (subrepLift U) (subrepLift_le U))
    rw [kGenerated_subrepLift] at hU
    apply subrep_ext
    ext x
    have hx := SetLike.ext_iff.mp hU x.1
    constructor
    · intro hmem
      obtain ⟨y, hy, heq⟩ := hx.mp ⟨x, hmem, rfl⟩
      have : y = x := Subtype.ext heq
      rwa [← this]
    · intro hmem
      obtain ⟨y, hy, heq⟩ := hx.mpr ⟨x, hmem, rfl⟩
      have : y = x := Subtype.ext heq
      rwa [← this]

end BasicAct

section Averaging

variable {k G : Type} [Field k] [CharZero k] [Group G] {K : Subgroup G}

def orbitSet (V : SmoothRep k G K) (U : Subgroup G) (v : V.Carrier) : Set V.Carrier :=
  { w | ∃ u ∈ U, V.act u v = w }

lemma orbitSet_finite (V : SmoothRep k G K) (U : Subgroup G) (hU : U ≤ K) (v : V.Carrier) :
    (orbitSet V U v).Finite :=
  (V.smooth v).subset fun _ ⟨u, hu, heq⟩ => ⟨u, hU hu, heq⟩

lemma mem_orbitSet_self (V : SmoothRep k G K) (U : Subgroup G) (v : V.Carrier) :
    v ∈ orbitSet V U v :=
  ⟨1, U.one_mem, V.act_one v⟩

lemma act_mem_orbitSet (V : SmoothRep k G K) (U : Subgroup G) (v : V.Carrier)
    {u : G} (hu : u ∈ U) {w : V.Carrier} (hw : w ∈ orbitSet V U v) :
    V.act u w ∈ orbitSet V U v := by
  rcases hw with ⟨u', hu', rfl⟩
  exact ⟨u * u', U.mul_mem hu hu', V.act_mul u u' v⟩

/-- The pointwise stabilizer in `U` of the `U`-orbit of `v`: a normal finite-index subgroup of `U`. -/
def stabFin (V : SmoothRep k G K) (U : Subgroup G) (v : V.Carrier) : Subgroup U where
  carrier := { u : U | ∀ w ∈ orbitSet V U v, V.act u.1 w = w }
  one_mem' w _ := V.act_one w
  mul_mem' {a b} ha hb w hw := by
    rw [Subgroup.coe_mul, V.act_mul, hb w hw, ha w hw]
  inv_mem' {a} ha w hw := by
    have hw' : V.act a.1⁻¹ w ∈ orbitSet V U v := act_mem_orbitSet V U v (U.inv_mem a.2) hw
    have := ha (V.act a.1⁻¹ w) hw'
    rw [act_act_inv] at this
    exact this.symm

instance stabFin_normal (V : SmoothRep k G K) (U : Subgroup G) (v : V.Carrier) :
    (stabFin V U v).Normal where
  conj_mem n hn g w hw := by
    have hw' : V.act g.1⁻¹ w ∈ orbitSet V U v := act_mem_orbitSet V U v (U.inv_mem g.2) hw
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, V.act_mul]
    rw [hn _ hw', act_act_inv]

lemma stabFin_fixes (V : SmoothRep k G K) (U : Subgroup G) (v : V.Carrier)
    {u : U} (hu : u ∈ stabFin V U v) : V.act u.1 v = v :=
  hu v (mem_orbitSet_self V U v)

lemma stabFin_finite_quot (V : SmoothRep k G K) (U : Subgroup G) (hU : U ≤ K) (v : V.Carrier) :
    Finite (U ⧸ stabFin V U v) := by
  haveI : Finite (orbitSet V U v) := (orbitSet_finite V U hU v).to_subtype
  let f : (U ⧸ stabFin V U v) → (orbitSet V U v → orbitSet V U v) :=
    fun q w => ⟨V.act (Quotient.out q).1 w.1, act_mem_orbitSet V U v (Quotient.out q).2 w.2⟩
  refine Finite.of_injective f ?_
  intro q₁ q₂ h
  have heq : (Quotient.out q₁)⁻¹ * (Quotient.out q₂) ∈ stabFin V U v := by
    intro w hw
    have hw' := congrArg Subtype.val (congrFun h ⟨w, hw⟩)
    dsimp only [f] at hw'
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, V.act_mul]
    rw [← hw', act_inv_act]
  have : (QuotientGroup.mk (Quotient.out q₁) : U ⧸ stabFin V U v) =
      QuotientGroup.mk (Quotient.out q₂) :=
    QuotientGroup.eq.mpr heq
  simpa only [QuotientGroup.out_eq'] using this

lemma act_out_eq_of_fixes (V : SmoothRep k G K) (U : Subgroup G) (N : Subgroup U) [N.Normal]
    (v : V.Carrier) (hv : ∀ u ∈ N, V.act u.1 v = v) {u₁ u₂ : U}
    (h : (QuotientGroup.mk u₁ : U ⧸ N) = QuotientGroup.mk u₂) :
    V.act u₁.1 v = V.act u₂.1 v := by
  have hm : u₁⁻¹ * u₂ ∈ N := QuotientGroup.eq.mp h
  have h1 := hv _ hm
  have := congrArg (V.act u₁.1) h1
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, V.act_mul, act_act_inv] at this
  exact this.symm

noncomputable def avgWith (V : SmoothRep k G K) (U : Subgroup G) (N : Subgroup U)
    [N.Normal] (hfin : Finite (U ⧸ N)) (v : V.Carrier) : V.Carrier :=
  letI := Fintype.ofFinite (U ⧸ N)
  ((Fintype.card (U ⧸ N) : k)⁻¹) • ∑ q : U ⧸ N, V.act (Quotient.out q).1 v

lemma nat_nsmul_eq_smul {α : Type*} [AddCommGroup α] [Module k α] (n : ℕ) (x : α) :
    n • x = (n : k) • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ih, Nat.cast_succ, add_smul, one_smul]

lemma avgWith_eq_of_le (V : SmoothRep k G K) (U : Subgroup G)
    (N₁ N₂ : Subgroup U) [N₁.Normal] [N₂.Normal]
    (h1 : Finite (U ⧸ N₁)) (h2 : Finite (U ⧸ N₂))
    (hle : N₁ ≤ N₂) (v : V.Carrier) (hv : ∀ u ∈ N₂, V.act u.1 v = v) :
    avgWith V U N₁ h1 v = avgWith V U N₂ h2 v := by
  classical
  letI := Fintype.ofFinite (U ⧸ N₁)
  letI := Fintype.ofFinite (U ⧸ N₂)
  dsimp only [avgWith]
  let π : (U ⧸ N₁) →* (U ⧸ N₂) := QuotientGroup.map N₁ N₂ (MonoidHom.id U) hle
  have hπ_mk : ∀ u : U, π (QuotientGroup.mk u) = QuotientGroup.mk u := fun _ => rfl
  have hval : ∀ q₁ : U ⧸ N₁, V.act (Quotient.out q₁).1 v = V.act (Quotient.out (π q₁)).1 v := by
    intro q₁
    apply act_out_eq_of_fixes V U N₂ v hv
    have hq : π (QuotientGroup.mk (Quotient.out q₁)) = π q₁ := by
      rw [QuotientGroup.out_eq']
    rw [hπ_mk] at hq
    rw [hq, QuotientGroup.out_eq']
  let fib : (U ⧸ N₂) → Finset (U ⧸ N₁) := fun q₂ => Finset.univ.filter (fun q₁ => π q₁ = q₂)
  have hfib_card : ∀ q₂ : U ⧸ N₂, (fib q₂).card = (fib 1).card := by
    intro q₂
    refine Finset.card_bij (fun q₁ _ => (QuotientGroup.mk (Quotient.out q₂)⁻¹) * q₁) ?_ ?_ ?_
    · intro q₁ hq₁
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ ⊢
      rw [map_mul, hq₁, hπ_mk, QuotientGroup.mk_inv, QuotientGroup.out_eq', inv_mul_cancel]
    · intro a _ b _ hab
      exact mul_left_cancel hab
    · intro q₁ hq₁
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁
      refine ⟨QuotientGroup.mk (Quotient.out q₂) * q₁, ?_, ?_⟩
      · simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hq₁, hπ_mk,
          QuotientGroup.out_eq', mul_one]
      · rw [← mul_assoc, QuotientGroup.mk_inv, inv_mul_cancel, one_mul]
  have hsum : ∑ q₁ : U ⧸ N₁, V.act (Quotient.out q₁).1 v =
      (fib 1).card • ∑ q₂ : U ⧸ N₂, V.act (Quotient.out q₂).1 v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro q₂ _
    have hc : ∑ q₁ ∈ fib q₂, V.act (Quotient.out q₁).1 v =
        ∑ _q₁ ∈ fib q₂, V.act (Quotient.out q₂).1 v := by
      refine Finset.sum_congr rfl ?_
      intro q₁ hq₁
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁
      rw [hval q₁, hq₁]
    change ∑ q₁ ∈ fib q₂, V.act (Quotient.out q₁).1 v = _
    rw [hc, Finset.sum_const, hfib_card q₂]
  have hcard : Fintype.card (U ⧸ N₁) = Fintype.card (U ⧸ N₂) * (fib 1).card := by
    have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := π) (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at this
    rw [← this]
    have hc : ∑ q₂ : U ⧸ N₂, (fib q₂).card = ∑ _q₂ : U ⧸ N₂, (fib 1).card :=
      Finset.sum_congr rfl (fun q₂ _ => hfib_card q₂)
    change ∑ q₂ : U ⧸ N₂, (fib q₂).card = _
    rw [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hc_ne : ((fib 1).card : k) ≠ 0 := by
    have hmem : (1 : U ⧸ N₁) ∈ fib 1 := by simp [fib]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, hmem⟩).ne'
  have h2_ne : (Fintype.card (U ⧸ N₂) : k) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  rw [hsum, hcard, Nat.cast_mul, mul_inv, nat_nsmul_eq_smul (k := k), smul_smul]
  congr 1
  field_simp

noncomputable def avgBy (V : SmoothRep k G K) (U : Subgroup G) (hU : U ≤ K) (v : V.Carrier) :
    V.Carrier :=
  avgWith V U (stabFin V U v) (stabFin_finite_quot V U hU v) v

lemma avgBy_eq_avgWith (V : SmoothRep k G K) (U : Subgroup G) (hU : U ≤ K)
    (N : Subgroup U) [N.Normal] (hfin : Finite (U ⧸ N))
    (v : V.Carrier) (hv : ∀ u ∈ N, V.act u.1 v = v) :
    avgBy V U hU v = avgWith V U N hfin v := by
  haveI : (stabFin V U v ⊓ N).Normal := inferInstance
  have hfinI : Finite (U ⧸ (stabFin V U v ⊓ N)) := by
    haveI := stabFin_finite_quot V U hU v
    haveI := hfin
    let f : (U ⧸ (stabFin V U v ⊓ N)) → (U ⧸ stabFin V U v) × (U ⧸ N) :=
      fun q => (QuotientGroup.mk (Quotient.out q), QuotientGroup.mk (Quotient.out q))
    refine Finite.of_injective f ?_
    intro q₁ q₂ h
    have h1 : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ stabFin V U v :=
      QuotientGroup.eq.mp (congrArg Prod.fst h)
    have h2 : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ N :=
      QuotientGroup.eq.mp (congrArg Prod.snd h)
    have : (QuotientGroup.mk (Quotient.out q₁) : U ⧸ (stabFin V U v ⊓ N)) =
        QuotientGroup.mk (Quotient.out q₂) :=
      QuotientGroup.eq.mpr ⟨h1, h2⟩
    simpa only [QuotientGroup.out_eq'] using this
  have e1 := avgWith_eq_of_le V U (stabFin V U v ⊓ N) (stabFin V U v) hfinI
    (stabFin_finite_quot V U hU v) inf_le_left v (fun u hu => stabFin_fixes V U v hu)
  have e2 := avgWith_eq_of_le V U (stabFin V U v ⊓ N) N hfinI hfin inf_le_right v hv
  exact e1.symm.trans e2

lemma avgBy_fixed (V : SmoothRep k G K) (U : Subgroup G) (hU : U ≤ K) (v : V.Carrier) :
    avgBy V U hU v ∈ V.fixedBy U := by
  intro u hu
  let N := stabFin V U v
  haveI : Finite (U ⧸ N) := stabFin_finite_quot V U hU v
  letI := Fintype.ofFinite (U ⧸ N)
  dsimp only [avgBy, avgWith]
  rw [V.act_smul, act_sum]
  congr 1
  let e : (U ⧸ N) ≃ (U ⧸ N) := Equiv.mulLeft (QuotientGroup.mk ⟨u, hu⟩)
  rw [← Equiv.sum_comp e (fun q => V.act (Quotient.out q).1 v)]
  refine Finset.sum_congr rfl ?_
  intro q _
  rw [← V.act_mul]
  change V.act (⟨u, hu⟩ * Quotient.out q : U).1 v = V.act (Quotient.out (e q)).1 v
  apply act_out_eq_of_fixes V U N v (fun w hw => stabFin_fixes V U v hw)
  simp [e]

lemma avgBy_eq_self (V : SmoothRep k G K) (U : Subgroup G) (hU : U ≤ K)
    {v : V.Carrier} (hv : v ∈ V.fixedBy U) : avgBy V U hU v = v := by
  have hfin : Finite (U ⧸ (⊤ : Subgroup U)) := by
    haveI : Subsingleton (U ⧸ (⊤ : Subgroup U)) :=
      ⟨fun a b => by
        induction a using Quotient.inductionOn' with
        | h x =>
          induction b using Quotient.inductionOn' with
          | h y => exact QuotientGroup.eq.mpr trivial⟩
    exact Finite.of_subsingleton
  haveI : (⊤ : Subgroup U).Normal := inferInstance
  rw [avgBy_eq_avgWith V U hU ⊤ hfin v (fun u _ => hv u.1 u.2)]
  letI := Fintype.ofFinite (U ⧸ (⊤ : Subgroup U))
  have hcard : Fintype.card (U ⧸ (⊤ : Subgroup U)) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨1, fun q => by
      induction q using Quotient.inductionOn' with
      | h u => exact QuotientGroup.eq.mpr trivial⟩
  dsimp only [avgWith]
  rw [hcard]
  have hsum : ∑ q : U ⧸ (⊤ : Subgroup U), V.act (Quotient.out q).1 v =
      ∑ _q : U ⧸ (⊤ : Subgroup U), v :=
    Finset.sum_congr rfl (fun q _ => hv _ (Quotient.out q).2)
  rw [hsum, Finset.sum_const, Finset.card_univ, hcard]
  simp

lemma avgBy_add (V : SmoothRep k G K) (U : Subgroup G) (hU : U ≤ K) (v w : V.Carrier) :
    avgBy V U hU (v + w) = avgBy V U hU v + avgBy V U hU w := by
  let N := stabFin V U v ⊓ stabFin V U w
  haveI := stabFin_finite_quot V U hU v
  haveI := stabFin_finite_quot V U hU w
  have hfin : Finite (U ⧸ N) := by
    let f : (U ⧸ N) → (U ⧸ stabFin V U v) × (U ⧸ stabFin V U w) :=
      fun q => (QuotientGroup.mk (Quotient.out q), QuotientGroup.mk (Quotient.out q))
    refine Finite.of_injective f ?_
    intro q₁ q₂ h
    have h1 : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ stabFin V U v :=
      QuotientGroup.eq.mp (congrArg Prod.fst h)
    have h2 : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ stabFin V U w :=
      QuotientGroup.eq.mp (congrArg Prod.snd h)
    simpa only [QuotientGroup.out_eq'] using (QuotientGroup.eq.mpr ⟨h1, h2⟩ :
      (QuotientGroup.mk (Quotient.out q₁) : U ⧸ N) = QuotientGroup.mk (Quotient.out q₂))
  have hv : ∀ u ∈ N, V.act u.1 v = v := fun u hu => stabFin_fixes V U v hu.1
  have hw : ∀ u ∈ N, V.act u.1 w = w := fun u hu => stabFin_fixes V U w hu.2
  have hvw : ∀ u ∈ N, V.act u.1 (v + w) = v + w := fun u hu => by
    rw [V.act_add, hv u hu, hw u hu]
  rw [avgBy_eq_avgWith V U hU N hfin (v + w) hvw,
      avgBy_eq_avgWith V U hU N hfin v hv,
      avgBy_eq_avgWith V U hU N hfin w hw]
  letI := Fintype.ofFinite (U ⧸ N)
  dsimp only [avgWith]
  simp only [V.act_add, Finset.sum_add_distrib, smul_add]

lemma avgBy_smul (V : SmoothRep k G K) (U : Subgroup G) (hU : U ≤ K) (c : k) (v : V.Carrier) :
    avgBy V U hU (c • v) = c • avgBy V U hU v := by
  let N := stabFin V U v
  have hfin := stabFin_finite_quot V U hU v
  have hv : ∀ u ∈ N, V.act u.1 v = v := fun u hu => stabFin_fixes V U v hu
  have hcv : ∀ u ∈ N, V.act u.1 (c • v) = c • v := fun u hu => by
    rw [V.act_smul, hv u hu]
  rw [avgBy_eq_avgWith V U hU N hfin (c • v) hcv,
      avgBy_eq_avgWith V U hU N hfin v hv]
  letI := Fintype.ofFinite (U ⧸ N)
  dsimp only [avgWith]
  simp only [V.act_smul, ← Finset.smul_sum]
  exact smul_comm _ _ _

noncomputable def avgLinear (V : SmoothRep k G K) (U : Subgroup G) (hU : U ≤ K) :
    V.Carrier →ₗ[k] V.fixedBy U where
  toFun v := ⟨avgBy V U hU v, avgBy_fixed V U hU v⟩
  map_add' v w := Subtype.ext (avgBy_add V U hU v w)
  map_smul' c v := Subtype.ext (avgBy_smul V U hU c v)

lemma avgBy_act (V : SmoothRep k G K) (U : Subgroup G) (hU : U ≤ K)
    {u : G} (hu : u ∈ U) (v : V.Carrier) :
    avgBy V U hU (V.act u v) = avgBy V U hU v := by
  let N := stabFin V U v
  have hfin := stabFin_finite_quot V U hU v
  have hv : ∀ x ∈ N, V.act x.1 v = v := fun x hx => stabFin_fixes V U v hx
  have huv : ∀ x ∈ N, V.act x.1 (V.act u v) = V.act u v := by
    intro x hx
    have hc : (⟨u, hu⟩ : U)⁻¹ * x * ⟨u, hu⟩ ∈ N :=
      (stabFin_normal V U v).conj_mem' x hx ⟨u, hu⟩
    have := hv _ hc
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, V.act_mul] at this
    have := congrArg (V.act u) this
    rw [act_act_inv] at this
    exact this
  rw [avgBy_eq_avgWith V U hU N hfin (V.act u v) huv,
      avgBy_eq_avgWith V U hU N hfin v hv]
  letI := Fintype.ofFinite (U ⧸ N)
  dsimp only [avgWith]
  congr 1
  let e : (U ⧸ N) ≃ (U ⧸ N) := Equiv.mulRight (QuotientGroup.mk ⟨u, hu⟩)
  rw [← Equiv.sum_comp e (fun q => V.act (Quotient.out q).1 v)]
  refine Finset.sum_congr rfl ?_
  intro q _
  rw [← V.act_mul]
  change V.act (Quotient.out q * ⟨u, hu⟩ : U).1 v = V.act (Quotient.out (e q)).1 v
  apply act_out_eq_of_fixes V U N v hv
  simp [e]

lemma avgBy_mem_of_inv (V : SmoothRep k G K) (U : Subgroup G) (hU : U ≤ K)
    (W : Submodule k V.Carrier) (hinv : ∀ u ∈ U, ∀ x ∈ W, V.act u x ∈ W)
    {v : V.Carrier} (hv : v ∈ W) : avgBy V U hU v ∈ W := by
  haveI := stabFin_finite_quot V U hU v
  letI := Fintype.ofFinite (U ⧸ stabFin V U v)
  dsimp only [avgBy, avgWith]
  exact Submodule.smul_mem W _ (Submodule.sum_mem W fun q _ => hinv _ (Quotient.out q).2 v hv)

lemma avgBy_sub_mem (V : SmoothRep k G K) (U : Subgroup G) (hU : U ≤ K)
    (W : Submodule k V.Carrier) {v : V.Carrier}
    (h : ∀ u ∈ U, V.act u v - v ∈ W) : avgBy V U hU v - v ∈ W := by
  haveI := stabFin_finite_quot V U hU v
  letI := Fintype.ofFinite (U ⧸ stabFin V U v)
  have hne : (Fintype.card (U ⧸ stabFin V U v) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  have heq : avgBy V U hU v - v =
      ((Fintype.card (U ⧸ stabFin V U v) : k)⁻¹) •
        ∑ q : U ⧸ stabFin V U v, (V.act (Quotient.out q).1 v - v) := by
    dsimp only [avgBy, avgWith]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nat_nsmul_eq_smul (k := k),
      smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [heq]
  exact Submodule.smul_mem W _ (Submodule.sum_mem W fun q _ => h _ (Quotient.out q).2)

lemma avgBy_map {V W : SmoothRep k G K} (U : Subgroup G) (hU : U ≤ K)
    (f : V.Carrier →ₗ[k] W.Carrier)
    (hf : ∀ g v, f (V.act g v) = W.act g (f v)) (v : V.Carrier) :
    f (avgBy V U hU v) = avgBy W U hU (f v) := by
  let N := stabFin V U v ⊓ stabFin W U (f v)
  haveI := stabFin_finite_quot V U hU v
  haveI := stabFin_finite_quot W U hU (f v)
  have hfin : Finite (U ⧸ N) := by
    let g : (U ⧸ N) → (U ⧸ stabFin V U v) × (U ⧸ stabFin W U (f v)) :=
      fun q => (QuotientGroup.mk (Quotient.out q), QuotientGroup.mk (Quotient.out q))
    refine Finite.of_injective g ?_
    intro q₁ q₂ h
    have h1 := QuotientGroup.eq.mp (congrArg Prod.fst h)
    have h2 := QuotientGroup.eq.mp (congrArg Prod.snd h)
    simpa only [QuotientGroup.out_eq'] using (QuotientGroup.eq.mpr ⟨h1, h2⟩ :
      (QuotientGroup.mk (Quotient.out q₁) : U ⧸ N) = QuotientGroup.mk (Quotient.out q₂))
  rw [avgBy_eq_avgWith V U hU N hfin v (fun u hu => stabFin_fixes V U v hu.1),
      avgBy_eq_avgWith W U hU N hfin (f v) (fun u hu => stabFin_fixes W U (f v) hu.2)]
  letI := Fintype.ofFinite (U ⧸ N)
  dsimp only [avgWith]
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ => hf _ _

lemma avgBy_normal_equivariant (V : SmoothRep k G K) (hN : K.Normal)
    (g : G) (v : V.Carrier) :
    avgBy V K le_rfl (V.act g v) = V.act g (avgBy V K le_rfl v) := by
  let N := stabFin V K v
  let φ : K ≃* K :=
    { toFun := fun x => ⟨g⁻¹ * x.1 * g, by
        have := hN.conj_mem' x.1 x.2 g
        simpa [mul_assoc] using this⟩
      invFun := fun y => ⟨g * y.1 * g⁻¹, by
        have := hN.conj_mem y.1 y.2 g
        simpa [mul_assoc] using this⟩
      left_inv := fun x => Subtype.ext (by simp [mul_assoc])
      right_inv := fun y => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
  let M : Subgroup K := N.comap φ.toMonoidHom
  haveI : M.Normal :=
    { conj_mem := fun n hn x => by
        change φ (x * n * x⁻¹) ∈ N
        rw [map_mul, map_mul, map_inv]
        exact (stabFin_normal V K v).conj_mem _ hn _ }
  let eQ : (K ⧸ M) ≃ (K ⧸ N) :=
    { toFun := Quotient.map' φ (fun a b h => by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        change φ (a⁻¹ * b) ∈ N at h
        simpa [map_mul, map_inv] using h)
      invFun := Quotient.map' φ.symm (fun a b h => by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        have hmem : a⁻¹ * b ∈ N := h
        show φ ((φ.symm a)⁻¹ * φ.symm b) ∈ N
        rw [map_mul, map_inv, φ.apply_symm_apply, φ.apply_symm_apply]
        exact hmem)
      left_inv := fun q => by
        induction q using Quotient.inductionOn' with
        | h x => exact congrArg QuotientGroup.mk (φ.symm_apply_apply x)
      right_inv := fun q => by
        induction q using Quotient.inductionOn' with
        | h y => exact congrArg QuotientGroup.mk (φ.apply_symm_apply y) }
  have hfinN := stabFin_finite_quot V K le_rfl v
  have hfinM : Finite (K ⧸ M) := Finite.of_equiv (K ⧸ N) eQ.symm
  have hgv : ∀ x ∈ M, V.act x.1 (V.act g v) = V.act g v := by
    intro x hx
    have h1 := stabFin_fixes V K v hx
    change V.act (g⁻¹ * x.1 * g) v = v at h1
    have := congrArg (V.act g) h1
    simp only [V.act_mul, act_act_inv] at this
    exact this
  rw [avgBy_eq_avgWith V K le_rfl M hfinM (V.act g v) hgv,
      avgBy_eq_avgWith V K le_rfl N hfinN v (fun x hx => stabFin_fixes V K v hx)]
  letI := Fintype.ofFinite (K ⧸ M)
  letI := Fintype.ofFinite (K ⧸ N)
  dsimp only [avgWith]
  rw [V.act_smul, act_sum, Fintype.card_congr eQ]
  congr 1
  rw [← Equiv.sum_comp eQ (fun q => V.act g (V.act (Quotient.out q).1 v))]
  refine Finset.sum_congr rfl ?_
  intro q _
  rw [← V.act_mul, ← V.act_mul]
  have heq : (Quotient.out q).1 * g = g * (φ (Quotient.out q)).1 := by
    dsimp [φ]; simp [mul_assoc]
  rw [heq, V.act_mul, V.act_mul]
  exact congrArg (V.act g) (act_out_eq_of_fixes V K N v (fun x hx => stabFin_fixes V K v hx)
    (u₁ := φ (Quotient.out q)) (u₂ := Quotient.out (eQ q)) (by
      rw [QuotientGroup.out_eq']
      change eQ (QuotientGroup.mk (Quotient.out q)) = eQ q
      rw [QuotientGroup.out_eq']))

end Averaging

section Part1

variable {k G : Type} [Field k] [CharZero k] [Group G] {K : Subgroup G}

theorem part1 (V : SmoothRep k G K) :
    (AllSubquotientsKNonzero V ↔ AllSubrepsKGenerated V) ∧
    (AllSubquotientsKZero V ↔ V.fixedSubspace = ⊥) := by
  constructor
  · constructor
    · intro h W
      apply subrep_ext
      apply le_antisymm (kGeneratedSubrep_le W)
      by_contra hnot
      have hlt : W.kGeneratedSubrep.toSubmodule < W.toSubmodule :=
        lt_of_le_of_ne (kGeneratedSubrep_le W) (fun heq => hnot heq.ge)
      obtain ⟨v, hvW, hvnot, hfix⟩ := h W W.kGeneratedSubrep hlt
      let u := avgBy V K le_rfl v
      have huW : u ∈ W.toSubmodule :=
        avgBy_mem_of_inv V K le_rfl W.toSubmodule (fun h _ x hx => W.invariant h x hx) hvW
      have huFix : u ∈ V.fixedSubspace := avgBy_fixed V K le_rfl v
      have huMem : u ∈ W.kGeneratedSubrep.toSubmodule :=
        fixed_le_kGeneratedSubrep W ⟨huW, huFix⟩
      have hsub : u - v ∈ W.kGeneratedSubrep.toSubmodule :=
        avgBy_sub_mem V K le_rfl W.kGeneratedSubrep.toSubmodule hfix
      have hvMem : v ∈ W.kGeneratedSubrep.toSubmodule := by
        have := Submodule.sub_mem W.kGeneratedSubrep.toSubmodule huMem hsub
        simpa using this
      exact hvnot hvMem
    · intro h W₁ W₂ hlt
      by_contra hno
      have hle : W₁.fixedSubspace ≤ W₂.toSubmodule := by
        intro v hv
        by_contra hvnot
        exact hno ⟨v, hv.1, hvnot, fun g hg => by rw [hv.2 g hg, sub_self]; exact W₂.toSubmodule.zero_mem⟩
      have hgen := kGeneratedSubrep_le_of_fixed_le hle
      rw [h W₁] at hgen
      exact not_lt_of_ge hgen hlt
  · constructor
    · intro h
      rw [eq_bot_iff]
      intro v hv
      by_contra hne
      let topRep : Subrep V := ⟨⊤, fun _ _ _ => trivial⟩
      let botRep : Subrep V := ⟨⊥, fun g _ hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, act_zero]⟩
      have hsub : SubquotientHasKFixed topRep botRep :=
        ⟨v, trivial, by simpa [botRep] using hne, fun g hg => by
          rw [hv g hg, sub_self]; exact botRep.toSubmodule.zero_mem⟩
      exact h topRep botRep bot_le hsub
    · intro h W₁ W₂ _ ⟨v, hvW₁, hvnot, hfix⟩
      let u := avgBy V K le_rfl v
      have huFix : u ∈ V.fixedSubspace := avgBy_fixed V K le_rfl v
      rw [h, Submodule.mem_bot] at huFix
      have hsub : u - v ∈ W₂.toSubmodule :=
        avgBy_sub_mem V K le_rfl W₂.toSubmodule hfix
      rw [huFix, zero_sub] at hsub
      exact hvnot (by simpa using W₂.toSubmodule.neg_mem hsub)

end Part1

section Part2

variable {k G : Type} [Field k] [CharZero k] [Group G] {K : Subgroup G}

lemma fixed_sup_eq_of_isCompl {V : SmoothRep k G K} {V₁ V₂ : Subrep V}
    (hc : IsCompl V₁.toSubmodule V₂.toSubmodule) (h₂ : V₂.fixedSubspace = ⊥) :
    V₁.fixedSubspace = V.fixedSubspace := by
  apply le_antisymm (fun _ hv => hv.2)
  intro v hv
  have hmem : v ∈ V₁.toSubmodule ⊔ V₂.toSubmodule := by rw [hc.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hmem with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  have hfix : ∀ h ∈ K, V.act h v₁ - v₁ = -(V.act h v₂ - v₂) := by
    intro h hh
    have := hv h hh
    rw [V.act_add] at this
    calc V.act h v₁ - v₁ = (V.act h v₁ + V.act h v₂) - (v₁ + v₂) - (V.act h v₂ - v₂) := by abel
      _ = 0 - (V.act h v₂ - v₂) := by rw [this, sub_self]
      _ = -(V.act h v₂ - v₂) := by abel
  have hv₁_fix : v₁ ∈ V₁.fixedSubspace := by
    refine ⟨hv₁, fun h hh => ?_⟩
    have hmem1 : V.act h v₁ - v₁ ∈ V₁.toSubmodule :=
      V₁.toSubmodule.sub_mem (V₁.invariant h v₁ hv₁) hv₁
    have hmem2 : V.act h v₁ - v₁ ∈ V₂.toSubmodule := by
      rw [hfix h hh]
      exact V₂.toSubmodule.neg_mem (V₂.toSubmodule.sub_mem (V₂.invariant h v₂ hv₂) hv₂)
    have hzero : V.act h v₁ - v₁ = 0 := by
      have : V.act h v₁ - v₁ ∈ V₁.toSubmodule ⊓ V₂.toSubmodule := ⟨hmem1, hmem2⟩
      rw [hc.inf_eq_bot, Submodule.mem_bot] at this
      exact this
    exact sub_eq_zero.mp hzero
  have hv₂_fix : v₂ ∈ V₂.fixedSubspace := by
    refine ⟨hv₂, fun h hh => ?_⟩
    have := hv h hh
    rw [V.act_add, hv₁_fix.2 h hh] at this
    exact add_left_cancel this
  rw [h₂, Submodule.mem_bot] at hv₂_fix
  rw [hv₂_fix, add_zero]
  exact hv₁_fix

theorem part2 (V : SmoothRep k G K) (V₁ V₂ : Subrep V) (hs : IsSplitting V V₁ V₂) :
    V₁ = V.kGeneratedSubrep ∧
    (∀ W : Subrep V, W.fixedSubspace = ⊥ → W.toSubmodule ≤ V₂.toSubmodule) ∧
    (∀ V₁' V₂' : Subrep V, IsSplitting V V₁' V₂' → V₁' = V₁ ∧ V₂' = V₂) := by
  have h1_gen : AllSubrepsKGenerated V₁.asRep := (part1 V₁.asRep).1.mp hs.2.1
  have h2_zero : V₂.asRep.fixedSubspace = ⊥ := (part1 V₂.asRep).2.mp hs.2.2
  have h2_bot : V₂.fixedSubspace = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have hmem : (⟨v, hv.1⟩ : V₂.toSubmodule) ∈ V₂.asRep.fixedSubspace :=
      fun h hh => Subtype.ext (hv.2 h hh)
    have hmem' : (⟨v, hv.1⟩ : V₂.toSubmodule) ∈ (⊥ : Submodule k V₂.toSubmodule) := h2_zero ▸ hmem
    exact congrArg Subtype.val ((Submodule.mem_bot k).mp hmem')
  have hV₁_eq : V₁ = V.kGeneratedSubrep := by
    have hfix := fixed_sup_eq_of_isCompl hs.1 h2_bot
    have htop1 : (⟨⊤, fun _ _ _ => trivial⟩ : Subrep V₁.asRep).kGeneratedSubrep =
        ⟨⊤, fun _ _ _ => trivial⟩ := h1_gen _
    apply subrep_ext
    apply le_antisymm
    · intro x hx
      have hx' : (⟨x, hx⟩ : V₁.toSubmodule) ∈ (⟨⊤, fun _ _ _ => trivial⟩ : Subrep V₁.asRep).kGeneratedSubrep.toSubmodule := by
        rw [htop1]; trivial
      refine Submodule.span_induction (R := k) (M := V₁.asRep.Carrier)
        (p := fun w _ => w.1 ∈ V.kGeneratedSubrep.toSubmodule)
        ?_ ?_ ?_ ?_ hx'
      · rintro _ ⟨g, u, hu, rfl⟩
        exact Submodule.subset_span ⟨g, u.1, by rw [← hfix]; exact ⟨u.2, fun h hh => congrArg Subtype.val (hu.2 h hh)⟩, rfl⟩
      · exact Submodule.zero_mem _
      · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; exact Submodule.smul_mem _ c ha
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, u, hu, rfl⟩
      rw [← hfix] at hu
      exact V₁.invariant g u hu.1
  have hmax : ∀ W : Subrep V, W.fixedSubspace = ⊥ → W.toSubmodule ≤ V₂.toSubmodule := by
    intro W hW
    let p₁ : V.Carrier →ₗ[k] V₁.toSubmodule := Submodule.projectionOnto V₁.toSubmodule V₂.toSubmodule hs.1
    have hp₁_left : ∀ (u : V.Carrier) (hu : u ∈ V₁.toSubmodule), p₁ u = ⟨u, hu⟩ :=
      fun u hu => Submodule.projectionOnto_apply_left hs.1 ⟨u, hu⟩
    have hp₁_right : ∀ (u : V.Carrier), u ∈ V₂.toSubmodule → p₁ u = 0 :=
      fun u hu => Submodule.projectionOnto_apply_right hs.1 ⟨u, hu⟩
    have hp₁_equiv : ∀ g v, p₁ (V.act g v) = V₁.asRep.act g (p₁ v) := by
      intro g v
      have hmem : v ∈ V₁.toSubmodule ⊔ V₂.toSubmodule := by rw [hs.1.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      have h1 : p₁ (v₁ + v₂) = ⟨v₁, hv₁⟩ := by
        rw [map_add, hp₁_left v₁ hv₁, hp₁_right v₂ hv₂, add_zero]
      have h2 : p₁ (V.act g (v₁ + v₂)) = ⟨V.act g v₁, V₁.invariant g v₁ hv₁⟩ := by
        rw [V.act_add, map_add, hp₁_left _ (V₁.invariant g v₁ hv₁), hp₁_right _ (V₂.invariant g v₂ hv₂), add_zero]
      rw [h1, h2]; rfl
    let P : Subrep V₁.asRep :=
      { toSubmodule := W.toSubmodule.map p₁
        invariant := by
          rintro g _ ⟨w, hw, rfl⟩
          exact ⟨V.act g w, W.invariant g w hw, hp₁_equiv g w⟩ }
    have hP_fix : P.fixedSubspace = ⊥ := by
      rw [eq_bot_iff]
      rintro y ⟨⟨w, hw, rfl⟩, hy⟩
      let w0 := avgBy V K le_rfl w
      have hw0_mem : w0 ∈ W.fixedSubspace :=
        ⟨avgBy_mem_of_inv V K le_rfl W.toSubmodule (fun h _ x hx => W.invariant h x hx) hw,
         avgBy_fixed V K le_rfl w⟩
      rw [hW, Submodule.mem_bot] at hw0_mem
      have hmap : p₁ w0 = avgBy V₁.asRep K le_rfl (p₁ w) :=
        avgBy_map (V := V) (W := V₁.asRep) K le_rfl p₁ hp₁_equiv w
      have hself : avgBy V₁.asRep K le_rfl (p₁ w) = p₁ w :=
        avgBy_eq_self V₁.asRep K le_rfl hy
      rw [hw0_mem, map_zero, hself] at hmap
      exact hmap.symm
    have hP_bot : P.toSubmodule = ⊥ := by
      have := congrArg Subrep.toSubmodule (h1_gen P)
      rw [← this]
      refine le_antisymm ?_ bot_le
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, u, hu, rfl⟩
      rw [hP_fix, Submodule.mem_bot] at hu
      rw [hu, act_zero]
      exact Submodule.zero_mem _
    intro w hw
    have hp0 : p₁ w = 0 := by
      have hmem : p₁ w ∈ P.toSubmodule := ⟨w, hw, rfl⟩
      have hmem' : p₁ w ∈ (⊥ : Submodule k V₁.toSubmodule) := hP_bot ▸ hmem
      exact (Submodule.mem_bot k).mp hmem'
    have hker : LinearMap.ker p₁ = V₂.toSubmodule :=
      Submodule.ker_projectionOnto hs.1
    rw [← hker]
    exact hp0
  refine ⟨hV₁_eq, hmax, ?_⟩
  intro V₁' V₂' hs'
  have h1' : V₁' = V₁ := by
    have h2'_zero : V₂'.asRep.fixedSubspace = ⊥ := (part1 V₂'.asRep).2.mp hs'.2.2
    have h2'_bot : V₂'.fixedSubspace = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      have hmem : (⟨v, hv.1⟩ : V₂'.toSubmodule) ∈ V₂'.asRep.fixedSubspace :=
        fun h hh => Subtype.ext (hv.2 h hh)
      have hmem' : (⟨v, hv.1⟩ : V₂'.toSubmodule) ∈ (⊥ : Submodule k V₂'.toSubmodule) := h2'_zero ▸ hmem
      exact congrArg Subtype.val ((Submodule.mem_bot k).mp hmem')
    have h1'_gen : AllSubrepsKGenerated V₁'.asRep := (part1 V₁'.asRep).1.mp hs'.2.1
    have hfix' := fixed_sup_eq_of_isCompl hs'.1 h2'_bot
    have htop1' : (⟨⊤, fun _ _ _ => trivial⟩ : Subrep V₁'.asRep).kGeneratedSubrep =
        ⟨⊤, fun _ _ _ => trivial⟩ := h1'_gen _
    have heq' : V₁' = V.kGeneratedSubrep := by
      apply subrep_ext
      apply le_antisymm
      · intro x hx
        have hx' : (⟨x, hx⟩ : V₁'.toSubmodule) ∈ (⟨⊤, fun _ _ _ => trivial⟩ : Subrep V₁'.asRep).kGeneratedSubrep.toSubmodule := by
          rw [htop1']; trivial
        refine Submodule.span_induction (R := k) (M := V₁'.asRep.Carrier)
          (p := fun w _ => w.1 ∈ V.kGeneratedSubrep.toSubmodule)
          ?_ ?_ ?_ ?_ hx'
        · rintro _ ⟨g, u, hu, rfl⟩
          exact Submodule.subset_span ⟨g, u.1, by rw [← hfix']; exact ⟨u.2, fun h hh => congrArg Subtype.val (hu.2 h hh)⟩, rfl⟩
        · exact Submodule.zero_mem _
        · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
        · intro c a _ ha; exact Submodule.smul_mem _ c ha
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨g, u, hu, rfl⟩
        rw [← hfix'] at hu
        exact V₁'.invariant g u hu.1
    exact heq'.trans hV₁_eq.symm
  refine ⟨h1', ?_⟩
  have h2'_bot : V₂'.fixedSubspace = ⊥ := by
    have h2'_zero : V₂'.asRep.fixedSubspace = ⊥ := (part1 V₂'.asRep).2.mp hs'.2.2
    rw [eq_bot_iff]
    intro v hv
    have hmem : (⟨v, hv.1⟩ : V₂'.toSubmodule) ∈ V₂'.asRep.fixedSubspace :=
      fun h hh => Subtype.ext (hv.2 h hh)
    have hmem' : (⟨v, hv.1⟩ : V₂'.toSubmodule) ∈ (⊥ : Submodule k V₂'.toSubmodule) := h2'_zero ▸ hmem
    exact congrArg Subtype.val ((Submodule.mem_bot k).mp hmem')
  have hle : V₂'.toSubmodule ≤ V₂.toSubmodule := hmax V₂' h2'_bot
  have hle' : V₂.toSubmodule ≤ V₂'.toSubmodule := by
    -- Symmetrically, V₂ ⊓ V₁' = ⊥ and V₁' ⊔ V₂' = ⊤
    have hdisj : V₂.toSubmodule ⊓ V₁'.toSubmodule = ⊥ := by
      rw [h1', inf_comm]; exact hs.1.inf_eq_bot
    intro x hx
    have hx' : x ∈ V₁'.toSubmodule ⊔ V₂'.toSubmodule := by rw [hs'.1.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx' with ⟨a, ha, b, hb, rfl⟩
    have ha_mem : a ∈ V₂.toSubmodule := by
      have := Submodule.sub_mem V₂.toSubmodule hx (hle hb)
      simpa using this
    have ha0 : a = 0 := by
      have : a ∈ V₂.toSubmodule ⊓ V₁'.toSubmodule := ⟨ha_mem, ha⟩
      rw [hdisj, Submodule.mem_bot] at this
      exact this
    rw [ha0, zero_add]
    exact hb
  exact subrep_ext (le_antisymm hle hle')

end Part2

section Part3a

variable {k G : Type} [Field k] [CharZero k] [Group G] {K : Subgroup G}

lemma leftMulCoset_mk (g x : G) :
    leftMulCoset (K := K) g (QuotientGroup.mk x) = QuotientGroup.mk (g * x) := rfl

lemma compactInd_kGenerated (hHK : IsHeckePair K) :
    (compactInd k G K hHK).kGeneratedSubrep.toSubmodule = ⊤ := by
  let C := compactInd k G K hHK
  let δ : C.Carrier := Finsupp.single (QuotientGroup.mk (1 : G)) (1 : k)
  have hδ : δ ∈ C.fixedSubspace := by
    intro h hh
    change (Finsupp.single (QuotientGroup.mk (1 : G)) (1 : k)).mapDomain (leftMulCoset h) =
      Finsupp.single (QuotientGroup.mk (1 : G)) (1 : k)
    rw [Finsupp.mapDomain_single]
    congr 1
    rw [leftMulCoset_mk, mul_one]
    exact QuotientGroup.eq.mpr (by simpa using hh)
  rw [eq_top_iff]
  have hmem : ∀ f' : (G ⧸ K) →₀ k, f' ∈ C.kGeneratedSubrep.toSubmodule := by
    intro f'
    induction f' using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add f₁ f₂ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
    | single q c =>
      induction q using Quotient.inductionOn' with
      | h g =>
        have hsmul : Finsupp.single (QuotientGroup.mk g) c = c • C.act g δ := by
          change Finsupp.single (QuotientGroup.mk g) c =
            c • (Finsupp.single (QuotientGroup.mk (1 : G)) (1 : k)).mapDomain (leftMulCoset g)
          rw [Finsupp.mapDomain_single, leftMulCoset_mk, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsmul]
        exact C.kGeneratedSubrep.toSubmodule.smul_mem c (Submodule.subset_span ⟨g, δ, hδ, rfl⟩)
  intro f _
  exact hmem f

lemma allSubrepsKGenerated_of_surj {V W : SmoothRep k G K}
    (f : V.Carrier →ₗ[k] W.Carrier)
    (hf : ∀ g v, f (V.act g v) = W.act g (f v))
    (hsurj : Function.Surjective f)
    (hV : AllSubrepsKGenerated V) : AllSubrepsKGenerated W := by
  intro U
  apply subrep_ext
  apply le_antisymm (kGeneratedSubrep_le U)
  let U' : Subrep V :=
    { toSubmodule := U.toSubmodule.comap f
      invariant := fun g v hv => by
        show f (V.act g v) ∈ U.toSubmodule
        rw [hf]
        exact U.invariant g (f v) hv }
  have hU' := congrArg Subrep.toSubmodule (hV U')
  intro w hw
  obtain ⟨v, rfl⟩ := hsurj w
  have hv : v ∈ U'.kGeneratedSubrep.toSubmodule := by rw [hU']; exact hw
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨g, u, hu, rfl⟩
    rw [hf]
    exact Submodule.subset_span ⟨g, f u, ⟨hu.1, fun h hh => by rw [← hf, hu.2 h hh]⟩, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Direct sum `ι →₀ C` as a smooth representation. -/
noncomputable abbrev directSumRep (ι : Type) (C : SmoothRep k G K) : SmoothRep k G K where
  Carrier := ι →₀ C.Carrier
  addCommGroup := inferInstance
  module := inferInstance
  act g f := f.mapRange (C.act g) (act_zero C g)
  act_one f := by ext i; simp [C.act_one]
  act_mul g h f := by ext i; simp [C.act_mul]
  act_add g f₁ f₂ := by ext i; simp [C.act_add]
  act_smul g c f := by ext i; simp [C.act_smul]
  smooth f := by
    classical
    let orb : f.support → Set C.Carrier := fun i => orbitSet C K (f i.1)
    haveI : ∀ i : f.support, Finite (orb i) := fun i => (orbitSet_finite C K le_rfl (f i.1)).to_subtype
    let ev : (∀ i : f.support, orb i) → (ι →₀ C.Carrier) :=
      fun t => ∑ i : f.support, Finsupp.single i.1 (t i).1
    refine (Set.finite_range ev).subset ?_
    rintro _ ⟨h, hh, rfl⟩
    refine ⟨fun i => ⟨C.act h (f i.1), h, hh, rfl⟩, ?_⟩
    ext j
    change (∑ i : f.support, Finsupp.single i.1 (C.act h (f i.1))) j = C.act h (f j)
    rw [Finsupp.finset_sum_apply]
    by_cases hj : j ∈ f.support
    · rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro i _ hne
        have : i.1 ≠ j := fun heq => hne (Subtype.ext heq)
        simp [this]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · have : f j = 0 := Finsupp.notMem_support_iff.mp hj
        rw [this, act_zero]
      · intro i _
        have : i.1 ≠ j := fun heq => hj (heq ▸ i.2)
        simp [this]

lemma allSubrepsKGenerated_directSum {ι : Type} {C : SmoothRep k G K}
    (hC : AllSubrepsKGenerated C) : AllSubrepsKGenerated (directSumRep ι C) := by
  classical
  let D := directSumRep ι C
  intro W
  apply subrep_ext
  apply le_antisymm (kGeneratedSubrep_le W)
  have hfin : ∀ (S : Finset ι) (w : D.Carrier), w ∈ W.toSubmodule → w.support ⊆ S →
      w ∈ W.kGeneratedSubrep.toSubmodule := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro w _ hsub
      have : w = 0 := by
        refine Finsupp.ext fun i => ?_
        have hi : i ∉ w.support := fun h => by simpa using hsub h
        exact Finsupp.notMem_support_iff.mp hi
      rw [this]; exact Submodule.zero_mem _
    | @insert i S hi ih =>
      let W_S : Subrep D :=
        { toSubmodule := W.toSubmodule ⊓
            { carrier := { f : D.Carrier | f.support ⊆ insert i S }
              zero_mem' := by simp
              add_mem' := fun {a b} ha hb => by
                intro j hj
                have := Finsupp.support_add hj
                rcases Finset.mem_union.mp this with h1 | h2
                · exact ha h1
                · exact hb h2
              smul_mem' := fun c {a} ha => by
                intro j hj
                exact ha (Finsupp.support_smul hj) }
          invariant := fun g f ⟨hfW, hfS⟩ =>
            ⟨W.invariant g f hfW, fun j hj => by
              let f' : ι →₀ C.Carrier := f
              have hne : f' j ≠ 0 := by
                intro h0
                have hval : (D.act g f : ι →₀ C.Carrier) j = 0 := by
                  change (f'.mapRange (C.act g) (act_zero C g)) j = 0
                  rw [Finsupp.mapRange_apply, h0, act_zero]
                exact (Finsupp.mem_support_iff.mp hj) hval
              exact hfS (Finsupp.mem_support_iff.mpr hne)⟩ }
      let evi : D.Carrier →ₗ[k] C.Carrier := Finsupp.lapply i
      have hevi : ∀ g f, evi (D.act g f) = C.act g (evi f) := fun _ _ => rfl
      let Wi : Subrep C :=
        { toSubmodule := W_S.toSubmodule.map evi
          invariant := by
            rintro g _ ⟨f, hf, rfl⟩
            exact ⟨D.act g f, W_S.invariant g f hf, hevi g f⟩ }
      have hWi : Wi.kGeneratedSubrep = Wi := hC Wi
      intro w hw hsub
      have hwS : w ∈ W_S.toSubmodule := ⟨hw, hsub⟩
      have hev_mem : evi w ∈ Wi.kGeneratedSubrep.toSubmodule := by
        rw [hWi]; exact ⟨w, hwS, rfl⟩
      have hexists : ∃ w' ∈ W.kGeneratedSubrep.toSubmodule, w'.support ⊆ insert i S ∧ evi w' = evi w := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hev_mem
        · rintro _ ⟨g, c, ⟨⟨f, hfS, hfc⟩, hcfix⟩, rfl⟩
          let f0 := avgBy D K le_rfl f
          have hf0_W : f0 ∈ W.fixedSubspace :=
            ⟨avgBy_mem_of_inv D K le_rfl W.toSubmodule (fun h _ x hx => W.invariant h x hx) hfS.1,
             avgBy_fixed D K le_rfl f⟩
          have hf0_S : f0.support ⊆ insert i S :=
            avgBy_mem_of_inv D K le_rfl
              { carrier := { x : D.Carrier | x.support ⊆ insert i S }
                zero_mem' := by simp
                add_mem' := fun {a b} ha hb j hj => by
                  rcases Finset.mem_union.mp (Finsupp.support_add hj) with h1 | h2
                  · exact ha h1
                  · exact hb h2
                smul_mem' := fun d {a} ha j hj => ha (Finsupp.support_smul hj) }
              (fun h _ x hx j hj => by
                have hne : x j ≠ 0 := by
                  intro h0
                  have : (D.act h x) j = 0 := by
                    change C.act h (x j) = 0; rw [h0, act_zero]
                  exact (Finsupp.mem_support_iff.mp hj) this
                exact hx (Finsupp.mem_support_iff.mpr hne))
              hfS.2
          refine ⟨D.act g f0, Submodule.subset_span ⟨g, f0, hf0_W, rfl⟩, ?_, ?_⟩
          · intro j hj
            have hne : f0 j ≠ 0 := by
              intro h0
              have : (D.act g f0) j = 0 := by
                change C.act g (f0 j) = 0; rw [h0, act_zero]
              exact (Finsupp.mem_support_iff.mp hj) this
            exact hf0_S (Finsupp.mem_support_iff.mpr hne)
          · rw [hevi, avgBy_map K le_rfl evi hevi f, hfc, avgBy_eq_self C K le_rfl hcfix]
        · exact ⟨0, Submodule.zero_mem _, by simp, by simp⟩
        · rintro x y _ _ ⟨wx, hwx, hwxS, hwxE⟩ ⟨wy, hwy, hwyS, hwyE⟩
          refine ⟨wx + wy, Submodule.add_mem _ hwx hwy, ?_, ?_⟩
          · intro j hj
            rcases Finset.mem_union.mp (Finsupp.support_add hj) with h1 | h2
            · exact hwxS h1
            · exact hwyS h2
          · rw [map_add, hwxE, hwyE]
        · rintro d x _ ⟨wx, hwx, hwxS, hwxE⟩
          exact ⟨d • wx, Submodule.smul_mem _ d hwx, fun j hj => hwxS (Finsupp.support_smul hj),
            by rw [map_smul, hwxE]⟩
      obtain ⟨w', hw', hw'S, hw'E⟩ := hexists
      have hdiff_W : w - w' ∈ W.toSubmodule :=
        W.toSubmodule.sub_mem hw (kGeneratedSubrep_le W hw')
      have hdiff_S : (w - w').support ⊆ S := by
        intro j hj
        have hmem : j ∈ insert i S := by
          rcases Finset.mem_union.mp (Finsupp.support_sub hj) with h1 | h2
          · exact hsub h1
          · exact hw'S h2
        rcases Finset.mem_insert.mp hmem with rfl | hS
        · exfalso
          apply Finsupp.mem_support_iff.mp hj
          change evi (w - w') = 0
          rw [map_sub, hw'E, sub_self]
        · exact hS
      have hdiff_mem := ih (w - w') hdiff_W hdiff_S
      have := Submodule.add_mem W.kGeneratedSubrep.toSubmodule hw' hdiff_mem
      simpa using this
  intro w hw
  exact hfin w.support w hw subset_rfl

theorem part3a (hHK : IsHeckePair K) :
    AllSubrepsKGenerated (compactInd k G K hHK) ↔
      ∀ V : SmoothRep k G K, V.kGeneratedSubrep.toSubmodule = ⊤ → AllSubrepsKGenerated V := by
  constructor
  · intro hC V hV
    let C := compactInd k G K hHK
    let D := directSumRep V.fixedSubspace C
    let evalCoset : V.fixedSubspace → (G ⧸ K → V.Carrier) :=
      fun u q => V.act (Quotient.out q) u.1
    have heval_mk : ∀ (u : V.fixedSubspace) (g : G),
        evalCoset u (QuotientGroup.mk g) = V.act g u.1 := by
      intro u g
      dsimp only [evalCoset]
      have hm : (Quotient.out (QuotientGroup.mk g : G ⧸ K))⁻¹ * g ∈ K :=
        QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk g : G ⧸ K))
      have h1 := u.2 _ hm
      have := congrArg (V.act (Quotient.out (QuotientGroup.mk g : G ⧸ K))) h1
      simp only [V.act_mul, act_act_inv] at this
      exact this.symm
    let φ1 (u : V.fixedSubspace) : C.Carrier →ₗ[k] V.Carrier :=
      Finsupp.lsum k (fun q => LinearMap.toSpanSingleton k V.Carrier (evalCoset u q))
    let φ : D.Carrier →ₗ[k] V.Carrier := Finsupp.lsum k φ1
    have hls1 : ∀ (u' : V.fixedSubspace) (q' : G ⧸ K) (c' : k),
        φ1 u' (Finsupp.single q' c') = c' • evalCoset u' q' := fun u' q' c' => by
      change (Finsupp.lsum k (fun q => LinearMap.toSpanSingleton k V.Carrier (evalCoset u' q)))
        (Finsupp.single q' c') = c' • evalCoset u' q'
      simp [Finsupp.lsum_apply, Finsupp.sum_single_index]
    have hls : ∀ (u' : V.fixedSubspace) (c' : C.Carrier),
        φ (Finsupp.single u' c') = φ1 u' c' := fun u' c' => by
      change (Finsupp.lsum k φ1) (Finsupp.single u' c') = φ1 u' c'
      simp [Finsupp.lsum_apply, Finsupp.sum_single_index]
    have hφ1_equiv : ∀ (u : V.fixedSubspace) (g : G) (f : (G ⧸ K) →₀ k),
        φ1 u (C.act g f) = V.act g (φ1 u f) := by
      intro u g f
      induction f using Finsupp.induction_linear with
      | zero =>
        change φ1 u (C.act g 0) = V.act g (φ1 u 0)
        rw [act_zero, map_zero, act_zero]
      | add f₁ f₂ ih₁ ih₂ =>
        change φ1 u (C.act g (f₁ + f₂)) = V.act g (φ1 u (f₁ + f₂))
        have hadd : C.act g (f₁ + f₂) = C.act g f₁ + C.act g f₂ := Finsupp.mapDomain_add
        have hm : φ1 u (C.act g f₁ + C.act g f₂) = φ1 u (C.act g f₁) + φ1 u (C.act g f₂) :=
          (φ1 u).map_add _ _
        have hm2 : φ1 u (f₁ + f₂) = φ1 u f₁ + φ1 u f₂ := (φ1 u).map_add _ _
        rw [hadd, hm, hm2, V.act_add, ih₁, ih₂]
      | single q c =>
        induction q using Quotient.inductionOn' with
        | h x =>
          change φ1 u ((Finsupp.single (QuotientGroup.mk x) c).mapDomain (leftMulCoset g)) =
            V.act g (φ1 u (Finsupp.single (QuotientGroup.mk x) c))
          rw [Finsupp.mapDomain_single, leftMulCoset_mk, hls1, hls1, heval_mk, heval_mk,
            V.act_smul, V.act_mul]
    have hφ_equiv : ∀ (g : G) (f : V.fixedSubspace →₀ C.Carrier),
        φ (D.act g f) = V.act g (φ f) := by
      intro g f
      induction f using Finsupp.induction_linear with
      | zero =>
        change φ (D.act g 0) = V.act g (φ 0)
        rw [act_zero, map_zero, act_zero]
      | add f₁ f₂ ih₁ ih₂ =>
        change φ (D.act g (f₁ + f₂)) = V.act g (φ (f₁ + f₂))
        have hadd : D.act g (f₁ + f₂) = D.act g f₁ + D.act g f₂ := by
          refine Finsupp.ext fun u => ?_
          change ((f₁ + f₂).mapRange (C.act g) (act_zero C g)) u =
            (f₁.mapRange (C.act g) (act_zero C g)) u + (f₂.mapRange (C.act g) (act_zero C g)) u
          simp [Finsupp.mapRange_apply, C.act_add]
        have hm : φ (D.act g f₁ + D.act g f₂) = φ (D.act g f₁) + φ (D.act g f₂) :=
          φ.map_add _ _
        have hm2 : φ (f₁ + f₂) = φ f₁ + φ f₂ := φ.map_add _ _
        rw [hadd, hm, hm2, V.act_add, ih₁, ih₂]
      | single u c =>
        change φ ((Finsupp.single u c).mapRange (C.act g) (act_zero C g)) =
          V.act g (φ (Finsupp.single u c))
        rw [Finsupp.mapRange_single, hls, hls]
        exact hφ1_equiv u g c
    have hsurj : Function.Surjective φ := by
      intro v
      have hv : v ∈ V.kGeneratedSubrep.toSubmodule := by rw [hV]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨g, u, hu, rfl⟩
        refine ⟨Finsupp.single ⟨u, hu⟩ (Finsupp.single (QuotientGroup.mk g) (1 : k)), ?_⟩
        exact (hls ⟨u, hu⟩ (Finsupp.single (QuotientGroup.mk g) (1 : k))).trans
          ((hls1 ⟨u, hu⟩ (QuotientGroup.mk g) (1 : k)).trans (by rw [one_smul, heval_mk]))
      · exact ⟨0, map_zero φ⟩
      · rintro x y _ _ ⟨fx, rfl⟩ ⟨fy, rfl⟩; exact ⟨fx + fy, map_add φ fx fy⟩
      · rintro c x _ ⟨fx, rfl⟩; exact ⟨c • fx, map_smul φ c fx⟩
    exact allSubrepsKGenerated_of_surj φ hφ_equiv hsurj (allSubrepsKGenerated_directSum hC)
  · intro h
    exact h (compactInd k G K hHK) (compactInd_kGenerated hHK)

end Part3a

section Part3b

variable {k G : Type} [Field k] [CharZero k] [Group G] {K : Subgroup G}

lemma hasFiniteIndex_of_stabFin (V : SmoothRep k G K) (v : V.Carrier) :
    HasFiniteIndex K ((stabFin V K v).map K.subtype) := by
  classical
  haveI := stabFin_finite_quot V K le_rfl v
  letI := Fintype.ofFinite (K ⧸ stabFin V K v)
  refine ⟨fun _ ⟨u, _, heq⟩ => heq ▸ u.2,
    Finset.univ.image (fun q : K ⧸ stabFin V K v => (Quotient.out q).1), ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨q, _, rfl⟩
    exact (Quotient.out q).2
  · intro h hh
    let q : K ⧸ stabFin V K v := QuotientGroup.mk ⟨h, hh⟩
    refine ⟨(Quotient.out q).1, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩, ?_⟩
    have hm : (Quotient.out q)⁻¹ * ⟨h, hh⟩ ∈ stabFin V K v :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    exact ⟨(Quotient.out q)⁻¹ * ⟨h, hh⟩, hm, rfl⟩

lemma hasFiniteIndex_conj_inf (hHK : IsHeckePair K) {U : Subgroup G}
    (hU : HasFiniteIndex K U) (g : G) :
    HasFiniteIndex K (K ⊓ U.map (MulAut.conj g).toMonoidHom) := by
  classical
  rcases hU with ⟨_, S, hSK, hS⟩
  let orb : Set (G ⧸ K) := { q | ∃ h ∈ K, QuotientGroup.mk (h * g) = q }
  have horb : orb.Finite := hHK g
  letI : Fintype orb := horb.fintype
  let rep : orb → G := fun q => Classical.choose q.2
  have hrep_mem : ∀ q : orb, rep q ∈ K := fun q => (Classical.choose_spec q.2).1
  have hrep_eq : ∀ q : orb, QuotientGroup.mk (rep q * g) = q.1 :=
    fun q => (Classical.choose_spec q.2).2
  let T : Finset G := Finset.univ.image rep
  have hTK : ∀ t ∈ T, t ∈ K := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨q, _, rfl⟩
    exact hrep_mem q
  let P : G × G → Prop := fun p =>
    ∃ h ∈ K, (p.1 * g * p.2 * g⁻¹)⁻¹ * h ∈ U.map (MulAut.conj g).toMonoidHom
  let R : Finset G := (T ×ˢ S).filter P |>.image (fun p =>
    if hp : P p then Classical.choose hp else 1)
  refine ⟨inf_le_left, R, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
    have hpP : P p := (Finset.mem_filter.mp hp).2
    rw [dif_pos hpP]
    exact (Classical.choose_spec hpP).1
  · intro h hh
    let q : orb := ⟨QuotientGroup.mk (h * g), h, hh, rfl⟩
    let t := rep q
    have htT : t ∈ T := Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
    have htg : g⁻¹ * t⁻¹ * h * g ∈ K := by
      have heq : (QuotientGroup.mk (t * g) : G ⧸ K) = QuotientGroup.mk (h * g) := hrep_eq q
      have := QuotientGroup.eq.mp heq
      simpa [mul_assoc] using this
    obtain ⟨s, hsS, hsU⟩ := hS (g⁻¹ * t⁻¹ * h * g) htg
    have hconj_h : (t * g * s * g⁻¹)⁻¹ * h ∈ U.map (MulAut.conj g).toMonoidHom := by
      refine ⟨s⁻¹ * (g⁻¹ * t⁻¹ * h * g), hsU, ?_⟩
      change g * (s⁻¹ * (g⁻¹ * t⁻¹ * h * g)) * g⁻¹ = (t * g * s * g⁻¹)⁻¹ * h
      simp [mul_assoc, mul_inv_rev]
    have hP : P (t, s) := ⟨h, hh, hconj_h⟩
    have hmem_filt : (t, s) ∈ (T ×ˢ S).filter P :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htT, hsS⟩, hP⟩
    let r := Classical.choose hP
    have hr_spec := Classical.choose_spec hP
    refine ⟨r, Finset.mem_image.mpr ⟨(t, s), hmem_filt, dif_pos hP⟩, ?_⟩
    refine ⟨K.mul_mem (K.inv_mem hr_spec.1) hh, ?_⟩
    have heq : r⁻¹ * h = ((t * g * s * g⁻¹)⁻¹ * r)⁻¹ * ((t * g * s * g⁻¹)⁻¹ * h) := by
      simp [mul_assoc, mul_inv_rev]
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hr_spec.2) hconj_h

lemma smoothDual_mem_act (hHK : IsHeckePair K) (V : SmoothRep k G K)
    (g : G) (φ : Module.Dual k V.Carrier)
    (hφ : ∃ U : Subgroup G, HasFiniteIndex K U ∧ ∀ u ∈ U, ∀ v, φ (V.act u⁻¹ v) = φ v) :
    ∃ U : Subgroup G, HasFiniteIndex K U ∧
      ∀ u ∈ U, ∀ v, φ (V.act g⁻¹ (V.act u⁻¹ v)) = φ (V.act g⁻¹ v) := by
  rcases hφ with ⟨U, hU, hfix⟩
  refine ⟨K ⊓ U.map (MulAut.conj g).toMonoidHom, hasFiniteIndex_conj_inf hHK hU g, ?_⟩
  intro u hu v
  rcases hu.2 with ⟨w, hwU, rfl⟩
  have heq : g⁻¹ * ((MulAut.conj g).toMonoidHom w)⁻¹ = w⁻¹ * g⁻¹ := by
    change g⁻¹ * (g * w * g⁻¹)⁻¹ = w⁻¹ * g⁻¹
    simp [mul_assoc, mul_inv_rev]
  rw [← V.act_mul, heq, V.act_mul, hfix w hwU]

/-- The smooth dual submodule inside `Module.Dual k V.Carrier`. -/
def smoothDualSubmodule (V : SmoothRep k G K) : Submodule k (Module.Dual k V.Carrier) where
  carrier := { φ | ∃ U : Subgroup G, HasFiniteIndex K U ∧ ∀ u ∈ U, ∀ v, φ (V.act u⁻¹ v) = φ v }
  zero_mem' := ⟨K, ⟨le_rfl, {1}, fun _ h => by simp at h; rw [h]; exact K.one_mem,
      fun h hh => ⟨1, by simp, by simpa using hh⟩⟩, fun _ _ _ => rfl⟩
  add_mem' := fun {φ₁ φ₂} hφ₁ hφ₂ => by
    rcases hφ₁ with ⟨U₁, hU₁, hf₁⟩
    rcases hφ₂ with ⟨U₂, hU₂, hf₂⟩
    rcases hU₁ with ⟨h1K, S₁, _, hS₁⟩
    rcases hU₂ with ⟨_, S₂, _, hS₂⟩
    classical
    let P : G × G → Prop := fun p => ∃ h ∈ K, h⁻¹ * p.1 ∈ U₁ ∧ h⁻¹ * p.2 ∈ U₂
    let R : Finset G := (S₁ ×ˢ S₂).filter P |>.image (fun p =>
      if hp : P p then Classical.choose hp else 1)
    refine ⟨U₁ ⊓ U₂, ⟨le_trans inf_le_left h1K, R, ?_, ?_⟩,
      fun u hu v => by simp [hf₁ u hu.1, hf₂ u hu.2]⟩
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
      have hpP : P p := (Finset.mem_filter.mp hp).2
      rw [dif_pos hpP]; exact (Classical.choose_spec hpP).1
    · intro h hh
      obtain ⟨s₁, hs₁, h1⟩ := hS₁ h hh
      obtain ⟨s₂, hs₂, h2⟩ := hS₂ h hh
      have hP : P (s₁, s₂) := ⟨h, hh, by simpa [mul_inv_rev] using U₁.inv_mem h1,
        by simpa [mul_inv_rev] using U₂.inv_mem h2⟩
      let r := Classical.choose hP
      have hr := Classical.choose_spec hP
      refine ⟨r, Finset.mem_image.mpr ⟨(s₁, s₂),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs₁, hs₂⟩, hP⟩, dif_pos hP⟩, ?_⟩
      refine ⟨?_, ?_⟩
      · have heq : r⁻¹ * h = (r⁻¹ * s₁) * (s₁⁻¹ * h) := by simp [mul_assoc]
        rw [heq]; exact U₁.mul_mem hr.2.1 h1
      · have heq : r⁻¹ * h = (r⁻¹ * s₂) * (s₂⁻¹ * h) := by simp [mul_assoc]
        rw [heq]; exact U₂.mul_mem hr.2.2 h2
  smul_mem' := fun c {φ} hφ => by
    rcases hφ with ⟨U, hU, hf⟩
    exact ⟨U, hU, fun u hu v => by simp [hf u hu]⟩

/-- The smooth dual (contragredient) representation `Ṽ` of a smooth representation `V`. -/
abbrev smoothDual (V : SmoothRep k G K) (hHK : IsHeckePair K) : SmoothRep k G K where
  Carrier := smoothDualSubmodule V
  addCommGroup := inferInstance
  module := inferInstance
  act g φ :=
    ⟨φ.1.comp (actLinear V g⁻¹), smoothDual_mem_act hHK V g φ.1 φ.2⟩
  act_one φ := Subtype.ext (LinearMap.ext fun v => by
    change φ.1 (V.act (1 : G)⁻¹ v) = φ.1 v
    rw [inv_one, V.act_one])
  act_mul g h φ := Subtype.ext (LinearMap.ext fun v => by
    change φ.1 (V.act (g * h)⁻¹ v) = φ.1 (V.act h⁻¹ (V.act g⁻¹ v))
    rw [mul_inv_rev, V.act_mul])
  act_add _ _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  act_smul _ _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  smooth φ := by
    rcases φ.2 with ⟨U, ⟨_, S, _, hS⟩, hfix⟩
    let mkAct : G → smoothDualSubmodule V := fun g =>
      ⟨φ.1.comp (actLinear V g⁻¹), smoothDual_mem_act hHK V g φ.1 φ.2⟩
    refine (S.finite_toSet.image mkAct).subset ?_
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨s, hsS, hsU⟩ := hS h hh
    refine ⟨s, hsS, Subtype.ext (LinearMap.ext fun v => ?_)⟩
    change φ.1 (V.act s⁻¹ v) = φ.1 (V.act h⁻¹ v)
    have heq : h⁻¹ = (s⁻¹ * h)⁻¹ * s⁻¹ := by simp [mul_assoc, mul_inv_rev]
    rw [heq, V.act_mul, hfix _ hsU]

lemma smoothDual_avgBy_apply (V : SmoothRep k G K) (hHK : IsHeckePair K)
    (U : Subgroup G) (hU : U ≤ K) (φ : (smoothDual V hHK).Carrier) (v : V.Carrier) :
    (avgBy (smoothDual V hHK) U hU φ).1 v = φ.1 (avgBy V U hU v) := by
  let Vd := smoothDual V hHK
  let N := stabFin Vd U φ ⊓ stabFin V U v
  haveI : N.Normal := inferInstance
  haveI := stabFin_finite_quot Vd U hU φ
  haveI := stabFin_finite_quot V U hU v
  have hfin : Finite (U ⧸ N) := by
    let g : (U ⧸ N) → (U ⧸ stabFin Vd U φ) × (U ⧸ stabFin V U v) :=
      fun q => (QuotientGroup.mk (Quotient.out q), QuotientGroup.mk (Quotient.out q))
    refine Finite.of_injective g ?_
    intro q₁ q₂ h
    have h1 := QuotientGroup.eq.mp (congrArg Prod.fst h)
    have h2 := QuotientGroup.eq.mp (congrArg Prod.snd h)
    simpa only [QuotientGroup.out_eq'] using (QuotientGroup.eq.mpr ⟨h1, h2⟩ :
      (QuotientGroup.mk (Quotient.out q₁) : U ⧸ N) = QuotientGroup.mk (Quotient.out q₂))
  have hφN : ∀ u ∈ N, Vd.act u.1 φ = φ := fun u hu => stabFin_fixes Vd U φ hu.1
  have hvN : ∀ u ∈ N, V.act u.1 v = v := fun u hu => stabFin_fixes V U v hu.2
  rw [avgBy_eq_avgWith Vd U hU N hfin φ hφN,
      avgBy_eq_avgWith V U hU N hfin v hvN]
  letI := Fintype.ofFinite (U ⧸ N)
  dsimp only [avgWith]
  have heval_sum : ∀ (s : Finset (U ⧸ N)) (f : (U ⧸ N) → Vd.Carrier),
      (∑ q ∈ s, f q).1 v = ∑ q ∈ s, (f q).1 v := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (f a).1 v + (∑ q ∈ s, f q).1 v = (f a).1 v + ∑ q ∈ s, (f q).1 v
      rw [ih]
  have hsmul_val : ∀ (c : k) (ψ : Vd.Carrier), (c • ψ).1 v = c * ψ.1 v := by
    intro c ψ
    change (c • ψ.1) v = c * ψ.1 v
    rfl
  rw [hsmul_val, heval_sum, map_smul, map_sum, smul_eq_mul]
  congr 1
  let e : (U ⧸ N) ≃ (U ⧸ N) := Equiv.inv (U ⧸ N)
  rw [← Equiv.sum_comp e (fun q => φ.1 (V.act (Quotient.out q).1 v))]
  refine Finset.sum_congr rfl ?_
  intro q _
  have hact : V.act (Quotient.out q).1⁻¹ v = V.act (Quotient.out (e q)).1 v :=
    act_out_eq_of_fixes V U N v hvN (u₁ := (Quotient.out q)⁻¹) (u₂ := Quotient.out (e q)) (by
      rw [QuotientGroup.out_eq']
      have : (QuotientGroup.mk (Quotient.out q)⁻¹ : U ⧸ N) =
          (QuotientGroup.mk (Quotient.out q) : U ⧸ N)⁻¹ := QuotientGroup.mk_inv N (Quotient.out q)
      rw [this, QuotientGroup.out_eq']
      rfl)
  exact congrArg φ.1 hact

noncomputable def extendDual (V : SmoothRep k G K) (hHK : IsHeckePair K)
    (U : Subgroup G) (hU : HasFiniteIndex K U) (ψ : Module.Dual k (V.fixedBy U)) :
    (smoothDual V hHK).Carrier :=
  ⟨ψ.comp (avgLinear V U hU.1), U, hU, fun u hu v => by
    change ψ ⟨avgBy V U hU.1 (V.act u⁻¹ v), _⟩ = ψ ⟨avgBy V U hU.1 v, _⟩
    congr 1
    exact Subtype.ext (avgBy_act V U hU.1 (U.inv_mem hu) v)⟩

lemma extendDual_fixed (V : SmoothRep k G K) (hHK : IsHeckePair K)
    (U : Subgroup G) (hU : HasFiniteIndex K U) (ψ : Module.Dual k (V.fixedBy U)) :
    extendDual V hHK U hU ψ ∈ (smoothDual V hHK).fixedBy U := by
  intro u hu
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change (ψ.comp (avgLinear V U hU.1)) (V.act u⁻¹ v) = (ψ.comp (avgLinear V U hU.1)) v
  dsimp only [LinearMap.comp_apply]
  congr 1
  exact Subtype.ext (avgBy_act V U hU.1 (U.inv_mem hu) v)

lemma extendDual_apply_fixed (V : SmoothRep k G K) (hHK : IsHeckePair K)
    (U : Subgroup G) (hU : HasFiniteIndex K U) (ψ : Module.Dual k (V.fixedBy U))
    (v : V.fixedBy U) :
    (extendDual V hHK U hU ψ).1 v.1 = ψ v := by
  change ψ ⟨avgBy V U hU.1 v.1, _⟩ = ψ v
  congr 1
  exact Subtype.ext (avgBy_eq_self V U hU.1 v.2)

theorem part3b (hHK : IsHeckePair K)
    (hC : AllSubrepsKGenerated (compactInd k G K hHK))
    (V : SmoothRep k G K) (hAdm : IsAdmissible V) :
    ∃ V₁ V₂, IsSplitting V V₁ V₂ := by
  let Vd := smoothDual V hHK
  let V₁ : Subrep V := V.kGeneratedSubrep
  let W : Subrep Vd := Vd.kGeneratedSubrep
  let V₂ : Subrep V :=
    { toSubmodule :=
        { carrier := { v : V.Carrier | ∀ η ∈ W.toSubmodule, η.1 v = 0 }
          zero_mem' := fun η _ => map_zero η.1
          add_mem' := fun {a b} ha hb η hη => by rw [map_add, ha η hη, hb η hη, add_zero]
          smul_mem' := fun c {a} ha η hη => by rw [map_smul, ha η hη, smul_zero] }
      invariant := fun g v hv η hη => by
        have h1 := hv (Vd.act g⁻¹ η) (W.invariant g⁻¹ η hη)
        have h2 : (Vd.act g⁻¹ η).1 v = η.1 (V.act g⁻¹⁻¹ v) := rfl
        rw [h2, inv_inv] at h1
        exact h1 }
  have hgenAll : ∀ X : SmoothRep k G K, X.kGeneratedSubrep.toSubmodule = ⊤ →
      AllSubrepsKGenerated X := (part3a hHK).mp hC
  have hV₁_kGen : V₁.asRep.kGeneratedSubrep.toSubmodule = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g, u, hu, rfl⟩
      have hu1 : u ∈ V₁.toSubmodule := kGeneratedSubrep_top_le V hu
      exact Submodule.subset_span ⟨g, ⟨u, hu1⟩, fun h hh => Subtype.ext (hu h hh), rfl⟩
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; exact Submodule.smul_mem _ c ha
  have hV₁_all : AllSubrepsKGenerated V₁.asRep := hgenAll V₁.asRep hV₁_kGen
  have hW_kGen : W.asRep.kGeneratedSubrep.toSubmodule = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g, u, hu, rfl⟩
      have hu1 : u ∈ W.toSubmodule := kGeneratedSubrep_top_le Vd hu
      exact Submodule.subset_span ⟨g, ⟨u, hu1⟩, fun h hh => Subtype.ext (hu h hh), rfl⟩
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; exact Submodule.smul_mem _ c ha
  have hW_all : AllSubrepsKGenerated W.asRep := hgenAll W.asRep hW_kGen
  have hV₂_fix : V₂.fixedSubspace = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    by_contra hne
    have hvn : (⟨v, hv.2⟩ : V.fixedSubspace) ∉ (⊥ : Submodule k V.fixedSubspace) := by
      simp only [Submodule.mem_bot]
      exact fun h => hne (congrArg Subtype.val h)
    obtain ⟨ψ, hψ_ne, _⟩ := (⊥ : Submodule k V.fixedSubspace).exists_dual_map_eq_bot_of_notMem hvn inferInstance
    have hKfin : HasFiniteIndex K K :=
      ⟨le_rfl, {1}, fun _ h => by simp at h; rw [h]; exact K.one_mem,
        fun h hh => ⟨1, by simp, by simpa using hh⟩⟩
    let φ := extendDual V hHK K hKfin ψ
    have hφ_mem : φ ∈ W.toSubmodule :=
      kGeneratedSubrep_top_le Vd (extendDual_fixed V hHK K hKfin ψ)
    have h0 := hv.1 φ hφ_mem
    rw [extendDual_apply_fixed V hHK K hKfin ψ ⟨v, hv.2⟩] at h0
    exact hψ_ne h0
  have hV₂_asRep_fix : V₂.asRep.fixedSubspace = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have : v.1 ∈ V₂.fixedSubspace := ⟨v.2, fun h hh => congrArg Subtype.val (hv h hh)⟩
    rw [hV₂_fix, Submodule.mem_bot] at this
    exact Subtype.ext this
  have hdisj : Disjoint V₁.toSubmodule V₂.toSubmodule := by
    rw [disjoint_iff]
    let I : Subrep V :=
      { toSubmodule := V₁.toSubmodule ⊓ V₂.toSubmodule
        invariant := fun g v hv => ⟨V₁.invariant g v hv.1, V₂.invariant g v hv.2⟩ }
    have hI_gen := congrArg Subrep.toSubmodule (allSubrepsKGenerated_of_le hV₁_all I inf_le_left)
    have hI_fix : I.fixedSubspace = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      have : v ∈ V₂.fixedSubspace := ⟨hv.1.2, hv.2⟩
      rwa [hV₂_fix, Submodule.mem_bot] at this
    change I.toSubmodule = ⊥
    rw [← hI_gen]
    refine le_antisymm ?_ bot_le
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, u, hu, rfl⟩
    rw [hI_fix, Submodule.mem_bot] at hu
    rw [hu, act_zero]
    exact Submodule.zero_mem _
  have hcodisj : Codisjoint V₁.toSubmodule V₂.toSubmodule := by
    rw [codisjoint_iff, eq_top_iff]
    intro v _
    by_contra hvnot
    let U : Subgroup G := (stabFin V K v).map K.subtype
    have hU : HasFiniteIndex K U := hasFiniteIndex_of_stabFin V v
    have hvU : v ∈ V.fixedBy U := by
      rintro _ ⟨u, hu, rfl⟩
      exact stabFin_fixes V K v hu
    haveI : FiniteDimensional k (V.fixedBy U) := hAdm U hU
    let Ssub : Submodule k (V.fixedBy U) :=
      (V₁.toSubmodule ⊔ V₂.toSubmodule).comap (V.fixedBy U).subtype
    have hv_notS : (⟨v, hvU⟩ : V.fixedBy U) ∉ Ssub := hvnot
    obtain ⟨ψ, hψ_ne, hψ_bot⟩ := Ssub.exists_dual_map_eq_bot_of_notMem hv_notS inferInstance
    let φ := extendDual V hHK U hU ψ
    have hφ_U : φ ∈ Vd.fixedBy U := extendDual_fixed V hHK U hU ψ
    have hφ_vanish : ∀ x ∈ V₁.toSubmodule ⊔ V₂.toSubmodule, φ.1 x = 0 := by
      intro x hx
      have havg_mem : avgBy V U hU.1 x ∈ V₁.toSubmodule ⊔ V₂.toSubmodule :=
        avgBy_mem_of_inv V U hU.1 (V₁.toSubmodule ⊔ V₂.toSubmodule) (fun u _ y hy => by
          rcases Submodule.mem_sup.mp hy with ⟨a, ha, b, hb, rfl⟩
          rw [V.act_add]
          exact Submodule.add_mem_sup (V₁.invariant u a ha) (V₂.invariant u b hb)) hx
      have hmem : (⟨avgBy V U hU.1 x, avgBy_fixed V U hU.1 x⟩ : V.fixedBy U) ∈ Ssub := havg_mem
      have : ψ ⟨avgBy V U hU.1 x, avgBy_fixed V U hU.1 x⟩ ∈ Ssub.map ψ := ⟨_, hmem, rfl⟩
      rw [hψ_bot, Submodule.mem_bot] at this
      exact this
    have hφ_ne : φ ≠ 0 := by
      intro h0
      have : φ.1 v = 0 := by rw [h0]; rfl
      rw [extendDual_apply_fixed V hHK U hU ψ ⟨v, hvU⟩] at this
      exact hψ_ne this
    -- Show φ ∈ W using finite-dimensionality of V.fixedBy U
    let res : Vd.Carrier →ₗ[k] Module.Dual k (V.fixedBy U) :=
      { toFun := fun η => η.1.comp (V.fixedBy U).subtype
        map_add' := fun _ _ => LinearMap.ext fun _ => rfl
        map_smul' := fun c η => LinearMap.ext fun x => by
          change (c • η.1) x.1 = c • η.1 x.1
          rfl }
    let M : Subspace k (Module.Dual k (V.fixedBy U)) :=
      (W.toSubmodule ⊓ Vd.fixedBy U).map res
    have hψ_mem_M : ψ ∈ M := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := M)]
      rw [Submodule.mem_dualAnnihilator]
      intro x hx
      rw [Submodule.mem_dualCoannihilator] at hx
      have hxV₂ : x.1 ∈ V₂.toSubmodule := by
        intro η hη
        have havg_η : avgBy Vd U hU.1 η ∈ W.toSubmodule ⊓ Vd.fixedBy U :=
          ⟨avgBy_mem_of_inv Vd U hU.1 W.toSubmodule (fun u _ y hy => W.invariant u y hy) hη,
           avgBy_fixed Vd U hU.1 η⟩
        have h0 := hx (res (avgBy Vd U hU.1 η)) ⟨_, havg_η, rfl⟩
        change (avgBy Vd U hU.1 η).1 x.1 = 0 at h0
        rw [smoothDual_avgBy_apply V hHK U hU.1 η x.1, avgBy_eq_self V U hU.1 x.2] at h0
        exact h0
      have h0 := hφ_vanish x.1 (Submodule.mem_sup_right hxV₂)
      rwa [extendDual_apply_fixed V hHK U hU ψ x] at h0
    rcases hψ_mem_M with ⟨η, ⟨hηW, hηU⟩, hηres⟩
    have hφ_eq_η : φ = η := by
      apply Subtype.ext
      apply LinearMap.ext
      intro y
      have hy1 : φ.1 y = φ.1 (avgBy V U hU.1 y) := by
        rw [← smoothDual_avgBy_apply V hHK U hU.1 φ y, avgBy_eq_self Vd U hU.1 hφ_U]
      have hy2 : η.1 y = η.1 (avgBy V U hU.1 y) := by
        rw [← smoothDual_avgBy_apply V hHK U hU.1 η y, avgBy_eq_self Vd U hU.1 hηU]
      rw [hy1, hy2]
      have hres := LinearMap.congr_fun hηres ⟨avgBy V U hU.1 y, avgBy_fixed V U hU.1 y⟩
      change η.1 (avgBy V U hU.1 y) = ψ ⟨avgBy V U hU.1 y, avgBy_fixed V U hU.1 y⟩ at hres
      rw [hres]
      exact extendDual_apply_fixed V hHK U hU ψ ⟨avgBy V U hU.1 y, avgBy_fixed V U hU.1 y⟩
    have hφW : φ ∈ W.toSubmodule := hφ_eq_η ▸ hηW
    -- Show Z := W ∩ V₁^⊥ is zero since W is K-generated and Z^K = 0
    let Z : Subrep Vd :=
      { toSubmodule := W.toSubmodule ⊓
          { carrier := { η : Vd.Carrier | ∀ y ∈ V₁.toSubmodule, η.1 y = 0 }
            zero_mem' := fun _ _ => rfl
            add_mem' := fun {a b} ha hb y hy => by
              change a.1 y + b.1 y = 0; rw [ha y hy, hb y hy, add_zero]
            smul_mem' := fun c {a} ha y hy => by
              change c * a.1 y = 0; rw [ha y hy, mul_zero] }
        invariant := fun g η ⟨hηW, hηV₁⟩ =>
          ⟨W.invariant g η hηW, fun y hy => hηV₁ (V.act g⁻¹ y) (V₁.invariant g⁻¹ y hy)⟩ }
    have hZ_fix : Z.fixedSubspace = ⊥ := by
      rw [eq_bot_iff]
      rintro η ⟨⟨_, hηV₁⟩, hηK⟩
      apply Subtype.ext
      apply LinearMap.ext
      intro y
      have : η.1 y = η.1 (avgBy V K le_rfl y) := by
        rw [← smoothDual_avgBy_apply V hHK K le_rfl η y, avgBy_eq_self Vd K le_rfl hηK]
      rw [this]
      exact hηV₁ _ (kGeneratedSubrep_top_le V (avgBy_fixed V K le_rfl y))
    have hZ_gen := congrArg Subrep.toSubmodule (allSubrepsKGenerated_of_le hW_all Z inf_le_left)
    have hφZ : φ ∈ Z.toSubmodule :=
      ⟨hφW, fun y hy => hφ_vanish y (Submodule.mem_sup_left hy)⟩
    rw [← hZ_gen] at hφZ
    have hZ_bot : Z.kGeneratedSubrep.toSubmodule = ⊥ := by
      refine le_antisymm ?_ bot_le
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, u, hu, rfl⟩
      rw [hZ_fix, Submodule.mem_bot] at hu
      rw [hu, act_zero]
      exact Submodule.zero_mem _
    rw [hZ_bot, Submodule.mem_bot] at hφZ
    exact hφ_ne hφZ
  refine ⟨V₁, V₂, ⟨hdisj, hcodisj⟩, (part1 V₁.asRep).1.mpr hV₁_all,
    (part1 V₂.asRep).2.mpr hV₂_asRep_fix⟩

end Part3b

section Part4

/-- The infinite dihedral group `ℤ ⋊ ℤ/2ℤ` for the counterexample in part 4a. -/
structure DInf where
  a : ℤ
  b : Bool

def sgn (b : Bool) : ℤ := if b then -1 else 1

lemma sgn_mul (b c : Bool) : sgn (xor b c) = sgn b * sgn c := by
  cases b <;> cases c <;> decide

lemma sgn_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> decide

instance : Group DInf where
  one := ⟨0, false⟩
  mul x y := ⟨x.a + sgn x.b * y.a, xor x.b y.b⟩
  inv x := ⟨-(sgn x.b * x.a), x.b⟩
  mul_assoc x y z := by
    cases x with | mk a₁ b₁ =>
    cases y with | mk a₂ b₂ =>
    cases z with | mk a₃ b₃ =>
    change DInf.mk (a₁ + sgn b₁ * a₂ + sgn (xor b₁ b₂) * a₃) (xor (xor b₁ b₂) b₃) =
      DInf.mk (a₁ + sgn b₁ * (a₂ + sgn b₂ * a₃)) (xor b₁ (xor b₂ b₃))
    rw [sgn_mul]
    congr 1
    · ring
    · cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
  one_mul x := by
    cases x with | mk a b =>
    change DInf.mk (0 + sgn false * a) (xor false b) = DInf.mk a b
    simp [sgn]
  mul_one x := by
    cases x with | mk a b =>
    change DInf.mk (a + sgn b * 0) (xor b false) = DInf.mk a b
    simp
  inv_mul_cancel x := by
    cases x with | mk a b =>
    change DInf.mk (-(sgn b * a) + sgn b * a) (xor b b) = DInf.mk 0 false
    simp

def K_DInf : Subgroup DInf where
  carrier := { x | x.a = 0 }
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change x.a + sgn x.b * y.a = 0
    rw [hx, hy]; simp
  inv_mem' {x} hx := by
    change -(sgn x.b * x.a) = 0
    rw [hx]; simp

lemma K_DInf_finite : Set.Finite (K_DInf : Set DInf) := by
  let f : Bool → DInf := fun b => ⟨0, b⟩
  refine (Set.finite_range f).subset ?_
  intro x hx
  exact ⟨x.b, by cases x with | mk a b => dsimp only [f]; congr 1; exact (show a = 0 from hx).symm⟩

lemma isHeckePair_DInf : IsHeckePair K_DInf := by
  intro g
  refine (K_DInf_finite.image (fun h => QuotientGroup.mk (s := K_DInf) (h * g))).subset ?_
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨h, hh, rfl⟩

def V_DInf : SmoothRep ℚ DInf K_DInf where
  Carrier := ℚ × ℚ
  addCommGroup := inferInstance
  module := inferInstance
  act g v := ((g.a : ℚ) * v.2 + (sgn g.b : ℚ) * v.1, v.2)
  act_one v := Prod.ext (by change ((0 : ℤ) : ℚ) * v.2 + (sgn false : ℚ) * v.1 = v.1; simp [sgn]) rfl
  act_mul g h v := by
    ext
    · change ((g.a + sgn g.b * h.a : ℤ) : ℚ) * v.2 + (sgn (xor g.b h.b) : ℚ) * v.1 =
        (g.a : ℚ) * v.2 + (sgn g.b : ℚ) * ((h.a : ℚ) * v.2 + (sgn h.b : ℚ) * v.1)
      rw [sgn_mul]
      push_cast
      ring
    · rfl
  act_add g v w := by ext <;> dsimp <;> ring
  act_smul g c v := by ext <;> dsimp <;> ring
  smooth v := (K_DInf_finite.image (fun h => ((h.a : ℚ) * v.2 + (sgn h.b : ℚ) * v.1, v.2))).subset
    fun _ ⟨h, hh, heq⟩ => ⟨h, hh, heq⟩

lemma part4a : ∃ (G : Type) (_ : Group G) (K : Subgroup G) (_ : IsHeckePair K)
    (V : SmoothRep ℚ G K), IsAdmissible V ∧ ¬ ∃ V₁ V₂, IsSplitting V V₁ V₂ := by
  refine ⟨DInf, inferInstance, K_DInf, isHeckePair_DInf, V_DInf, ?_, ?_⟩
  · intro U _
    haveI : FiniteDimensional ℚ V_DInf.Carrier := by
      change FiniteDimensional ℚ (ℚ × ℚ)
      infer_instance
    infer_instance
  · rintro ⟨V₁, V₂, hs⟩
    have hV₁ := (part2 V_DInf V₁ V₂ hs).1
    have hgen_top : V_DInf.kGeneratedSubrep.toSubmodule = ⊤ := by
      have he2 : ((0 : ℚ), (1 : ℚ)) ∈ V_DInf.fixedSubspace := by
        intro h hh
        have ha : h.a = 0 := hh
        exact Prod.ext (by dsimp [V_DInf]; simp [ha]) rfl
      have he1 : ((1 : ℚ), (0 : ℚ)) ∈ V_DInf.kGeneratedSubrep.toSubmodule := by
        let e2 : V_DInf.Carrier := ((0 : ℚ), (1 : ℚ))
        have h1 : e2 ∈ V_DInf.kGeneratedSubrep.toSubmodule :=
          Submodule.subset_span ⟨⟨0, false⟩, e2, he2, V_DInf.act_one e2⟩
        have h2 : V_DInf.act ⟨1, false⟩ e2 ∈ V_DInf.kGeneratedSubrep.toSubmodule :=
          Submodule.subset_span ⟨⟨1, false⟩, e2, he2, rfl⟩
        have hsub : V_DInf.act ⟨1, false⟩ e2 - e2 ∈ V_DInf.kGeneratedSubrep.toSubmodule :=
          Submodule.sub_mem V_DInf.kGeneratedSubrep.toSubmodule h2 h1
        have heq : V_DInf.act ⟨1, false⟩ e2 - e2 = (((1 : ℚ), (0 : ℚ)) : V_DInf.Carrier) :=
          Prod.ext (by change ((1 : ℤ) : ℚ) * 1 + (sgn false : ℚ) * 0 - 0 = 1; simp [sgn])
            (by change (1 : ℚ) - 1 = 0; norm_num)
        rw [heq] at hsub
        exact hsub
      have he2_mem : ((0 : ℚ), (1 : ℚ)) ∈ V_DInf.kGeneratedSubrep.toSubmodule :=
        Submodule.subset_span ⟨⟨0, false⟩, (0, 1), he2, V_DInf.act_one (0, 1)⟩
      rw [eq_top_iff]
      rintro ⟨x, y⟩ _
      have heq : (x, y) = x • ((1 : ℚ), (0 : ℚ)) + y • ((0 : ℚ), (1 : ℚ)) := by
        ext <;> simp
      rw [heq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ x he1) (Submodule.smul_mem _ y he2_mem)
    have hV₁_top : V₁.toSubmodule = ⊤ := by rw [hV₁, hgen_top]
    let W : Subrep V_DInf :=
      { toSubmodule :=
          { carrier := { v : ℚ × ℚ | v.2 = 0 }
            zero_mem' := rfl
            add_mem' := fun {a b} ha hb => by change a.2 + b.2 = 0; rw [ha, hb, add_zero]
            smul_mem' := fun c {a} ha => by change c * a.2 = 0; rw [ha, mul_zero] }
        invariant := fun g v hv => by change v.2 = 0; exact hv }
    have hW_fix : W.fixedSubspace = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨x, y⟩ ⟨hy, hfix⟩
      have h0 : y = 0 := hy
      have h1 := hfix ⟨0, true⟩ rfl
      have hx : -x = x := by
        have := congrArg Prod.fst h1
        simpa [V_DInf, sgn, h0] using this
      have hx0 : x = 0 := by linarith
      exact Prod.ext hx0 h0
    have hW_le : W.toSubmodule ≤ V₁.toSubmodule := by rw [hV₁_top]; exact le_top
    have hW_gen := congrArg Subrep.toSubmodule
      (allSubrepsKGenerated_of_le ((part1 V₁.asRep).1.mp hs.2.1) W hW_le)
    have hmem : ((1 : ℚ), (0 : ℚ)) ∈ W.kGeneratedSubrep.toSubmodule := by
      rw [hW_gen]; rfl
    have hbot : W.kGeneratedSubrep.toSubmodule = ⊥ := by
      refine le_antisymm ?_ bot_le
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, u, hu, rfl⟩
      rw [hW_fix, Submodule.mem_bot] at hu
      rw [hu, act_zero]
      exact Submodule.zero_mem _
    have hmem0 : (((1 : ℚ), (0 : ℚ)) : V_DInf.Carrier) ∈ (⊥ : Submodule ℚ V_DInf.Carrier) :=
      hbot ▸ hmem
    have hzero : (((1 : ℚ), (0 : ℚ)) : V_DInf.Carrier) = (0 : V_DInf.Carrier) :=
      (Submodule.mem_bot ℚ).mp hmem0
    have : (1 : ℚ) = 0 := congrArg Prod.fst hzero
    norm_num at this

/-- Finite abelian group `ℤ/2ℤ × ℤ/2ℤ` for part 4b. -/
structure V4 where
  b₁ : Bool
  b₂ : Bool

instance : Group V4 where
  one := ⟨false, false⟩
  mul x y := ⟨xor x.b₁ y.b₁, xor x.b₂ y.b₂⟩
  inv x := x
  mul_assoc x y z := by
    cases x with | mk x₁ x₂ =>
    cases y with | mk y₁ y₂ =>
    cases z with | mk z₁ z₂ =>
    change V4.mk (xor (xor x₁ y₁) z₁) (xor (xor x₂ y₂) z₂) =
      V4.mk (xor x₁ (xor y₁ z₁)) (xor x₂ (xor y₂ z₂))
    congr 1
    · cases x₁ <;> cases y₁ <;> cases z₁ <;> rfl
    · cases x₂ <;> cases y₂ <;> cases z₂ <;> rfl
  one_mul x := by cases x with | mk x₁ x₂ => change V4.mk (xor false x₁) (xor false x₂) = V4.mk x₁ x₂; simp
  mul_one x := by cases x with | mk x₁ x₂ => change V4.mk (xor x₁ false) (xor x₂ false) = V4.mk x₁ x₂; simp
  inv_mul_cancel x := by cases x with | mk x₁ x₂ => change V4.mk (xor x₁ x₁) (xor x₂ x₂) = V4.mk false false; simp

def K_V4 : Subgroup V4 where
  carrier := { x | x.b₂ = false }
  one_mem' := rfl
  mul_mem' {x y} hx hy := by change xor x.b₂ y.b₂ = false; rw [hx, hy]; rfl
  inv_mem' {x} hx := hx

instance K_V4_normal : K_V4.Normal where
  conj_mem n hn g := by
    change xor (xor g.b₂ n.b₂) g.b₂ = false
    have h : n.b₂ = false := hn
    rw [h]
    cases g.b₂ <;> rfl

lemma isHeckePair_V4 : IsHeckePair K_V4 := by
  intro g
  let f : Bool → V4 := fun b => ⟨b, false⟩
  refine ((Set.finite_range f).image (fun h => QuotientGroup.mk (s := K_V4) (h * g))).subset ?_
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨h, ⟨h.b₁, by cases h with | mk b₁ b₂ => simp [f, show b₂ = false from hh]⟩, rfl⟩

lemma part4b : ∃ (G : Type) (_ : Group G) (K : Subgroup G) (_ : IsHeckePair K),
    K ≠ ⊥ ∧ K ≠ ⊤ ∧ ∀ V : SmoothRep ℚ G K, ∃ V₁ V₂, IsSplitting V V₁ V₂ := by
  refine ⟨V4, inferInstance, K_V4, isHeckePair_V4, ?_, ?_, ?_⟩
  · intro h
    have hmem : (⟨true, false⟩ : V4) ∈ K_V4 := rfl
    rw [h, Subgroup.mem_bot] at hmem
    have : true = false := congrArg V4.b₁ hmem
    exact Bool.noConfusion this
  · intro h
    have hmem : (⟨false, true⟩ : V4) ∈ K_V4 := by rw [h]; trivial
    exact Bool.noConfusion hmem
  · intro V
    let V₁ : Subrep V :=
      { toSubmodule := V.fixedSubspace
        invariant := fun g v hv h hh => by
          have hc : g⁻¹ * h * g ∈ K_V4 := by
            have := K_V4_normal.conj_mem' h hh g
            simpa [mul_assoc] using this
          have := hv _ hc
          simp only [V.act_mul] at this
          have := congrArg (V.act g) this
          rw [act_act_inv] at this
          exact this }
    let V₂ : Subrep V :=
      { toSubmodule := LinearMap.ker (avgLinear V K_V4 le_rfl)
        invariant := fun g v hv => by
          have h0 : avgBy V K_V4 le_rfl v = 0 := congrArg Subtype.val hv
          apply Subtype.ext
          change avgBy V K_V4 le_rfl (V.act g v) = 0
          rw [avgBy_normal_equivariant V K_V4_normal g v, h0, act_zero] }
    have hdisj : Disjoint V₁.toSubmodule V₂.toSubmodule := by
      rw [disjoint_iff, eq_bot_iff]
      intro v ⟨hv1, hv2⟩
      have h0 : avgBy V K_V4 le_rfl v = 0 := congrArg Subtype.val hv2
      rw [avgBy_eq_self V K_V4 le_rfl hv1] at h0
      exact h0
    have hcodisj : Codisjoint V₁.toSubmodule V₂.toSubmodule := by
      rw [codisjoint_iff, eq_top_iff]
      intro v _
      have heq : v = avgBy V K_V4 le_rfl v + (v - avgBy V K_V4 le_rfl v) := by abel
      rw [heq]
      refine Submodule.add_mem_sup (avgBy_fixed V K_V4 le_rfl v) ?_
      apply Subtype.ext
      change avgBy V K_V4 le_rfl (v - avgBy V K_V4 le_rfl v) = 0
      rw [sub_eq_add_neg, avgBy_add]
      have hneg : avgBy V K_V4 le_rfl (-avgBy V K_V4 le_rfl v) = -avgBy V K_V4 le_rfl v := by
        have h := avgBy_smul V K_V4 le_rfl (-1 : ℚ) (avgBy V K_V4 le_rfl v)
        simp only [neg_one_smul] at h
        rw [avgBy_eq_self V K_V4 le_rfl (avgBy_fixed V K_V4 le_rfl v)] at h
        exact h
      rw [hneg, add_neg_cancel]
    have h1_all : AllSubrepsKGenerated V₁.asRep := by
      intro W
      apply subrep_ext
      apply le_antisymm (kGeneratedSubrep_le W)
      intro v hv
      exact fixed_le_kGeneratedSubrep W ⟨hv, fun h hh => Subtype.ext (v.2 h hh)⟩
    have h2_zero : V₂.asRep.fixedSubspace = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      have h0 : avgBy V K_V4 le_rfl v.1 = 0 := congrArg Subtype.val v.2
      have hfix : v.1 ∈ V.fixedSubspace := fun h hh => congrArg Subtype.val (hv h hh)
      rw [avgBy_eq_self V K_V4 le_rfl hfix] at h0
      exact Subtype.ext h0
    exact ⟨V₁, V₂, ⟨hdisj, hcodisj⟩, (part1 V₁.asRep).1.mpr h1_all,
      (part1 V₂.asRep).2.mpr h2_zero⟩

end Part4

end OMA.P_mo_511632

theorem OMA.solution : type_of% @OMA.S_mo_511632.main := by
  refine ⟨fun V => OMA.P_mo_511632.part1 V,
    fun V V₁ V₂ hs => OMA.P_mo_511632.part2 V V₁ V₂ hs,
    fun {k G} _ _ _ {K} hHK => ⟨OMA.P_mo_511632.part3a hHK,
      fun hC V hAdm => OMA.P_mo_511632.part3b hHK hC V hAdm,
      fun hSplit => ?_⟩,
    ⟨OMA.P_mo_511632.part4a, OMA.P_mo_511632.part4b⟩⟩
  let C := compactInd k G K hHK
  obtain ⟨V₁, V₂, hs⟩ := hSplit C
  have h1 := (OMA.P_mo_511632.part2 C V₁ V₂ hs).1
  have hV₁_top : V₁.toSubmodule = ⊤ := by
    rw [h1, OMA.P_mo_511632.compactInd_kGenerated hHK]
  have h1_all := (OMA.P_mo_511632.part1 V₁.asRep).1.mp hs.2.1
  intro W
  exact OMA.P_mo_511632.allSubrepsKGenerated_of_le h1_all W (by rw [hV₁_top]; exact le_top)
