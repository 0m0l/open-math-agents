import OMAStatements.S_mo_443742

open OMA.S_mo_443742

namespace OMA_mo_443742

-- ============================================================================
-- Section 0: Topological Abelian Group & Saturation Helpers
-- ============================================================================

private lemma tag_add_zero (G : TopAbGroup) (x : G.Carrier) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

private lemma tag_add_right_neg (G : TopAbGroup) (x : G.Carrier) : G.add x (G.neg x) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private lemma tag_sub_self (G : TopAbGroup) (x : G.Carrier) : G.sub x x = G.zero :=
  tag_add_right_neg G x

private lemma tag_sub_zero (G : TopAbGroup) (x : G.Carrier) : G.sub x G.zero = x := by
  unfold TopAbGroup.sub
  have h0 : G.neg G.zero = G.zero := by
    have h := G.add_left_neg G.zero
    rw [tag_add_zero] at h
    exact h
  rw [h0, tag_add_zero]

private lemma tag_sub_add_cancel (G : TopAbGroup) (x y : G.Carrier) :
    G.add (G.sub x y) y = x := by
  unfold TopAbGroup.sub
  rw [G.add_assoc, G.add_left_neg, tag_add_zero]

private lemma tag_add_sub_cancel (G : TopAbGroup) (x y : G.Carrier) :
    G.sub (G.add x y) y = x := by
  unfold TopAbGroup.sub
  rw [G.add_assoc, tag_add_right_neg, tag_add_zero]

private lemma tag_cont_comp {X Y Z : Type} {tX : TopSpace X} {tY : TopSpace Y} {tZ : TopSpace Z}
    {f : X → Y} {g : Y → Z} (hf : Continuous tX tY f) (hg : Continuous tY tZ g) :
    Continuous tX tZ (fun x => g (f x)) :=
  fun U hU => hf (fun y => U (g y)) (hg U hU)

private lemma tag_cont_sub (G : TopAbGroup) :
    Continuous (ProdTop G.top G.top) G.top (fun p => G.sub p.1 p.2) := by
  intro U hU
  have h1 := G.cont_add U hU
  intro p hp
  rcases h1 (p.1, G.neg p.2) hp with ⟨V1, V2, hV1, hV2, hp1, hp2, hsub⟩
  exact ⟨V1, fun y => V2 (G.neg y), hV1, G.cont_neg V2 hV2, hp1, hp2,
    fun q hq1 hq2 => hsub (q.1, G.neg q.2) hq1 hq2⟩

private lemma tag_cont_sub_const (G : TopAbGroup) (b : G.Carrier) :
    Continuous G.top G.top (fun x => G.sub x b) := by
  intro U hU
  have hsub := tag_cont_sub G U hU
  -- Preimage of open under x ↦ (x, b) is open
  let Fam : (G.Carrier → Prop) → Prop := fun V =>
    G.top.IsOpen V ∧ ∀ x, V x → U (G.sub x b)
  have hEq : (fun x => U (G.sub x b)) = (fun x => ∃ V, Fam V ∧ V x) := by
    funext x
    apply propext
    constructor
    · intro hx
      rcases hsub (x, b) hx with ⟨V1, V2, hV1, _, hxV1, hbV2, hinc⟩
      exact ⟨V1, ⟨hV1, fun y hy => hinc (y, b) hy hbV2⟩, hxV1⟩
    · rintro ⟨V, ⟨_, hinc⟩, hVx⟩
      exact hinc x hVx
  rw [hEq]
  exact G.top.isOpen_sUnion Fam (fun _ hV => hV.1)

private lemma isCoboundary_zero (C : TopCochainComplex) (n : Nat) :
    IsCoboundary C n (C.obj n).zero := by
  cases n with
  | zero => rfl
  | succ k => exact ⟨(C.obj k).zero, C.d_zero k⟩

private lemma isCoboundary_cocycle (C : TopCochainComplex) (n : Nat) (b : (C.obj n).Carrier)
    (hb : IsCoboundary C n b) : C.d n b = (C.obj (n + 1)).zero := by
  cases n with
  | zero => rw [hb, C.d_zero]
  | succ k =>
    rcases hb with ⟨w, rfl⟩
    exact C.d_comp k w

private lemma cohom_saturate_open (C : TopCochainComplex) (n : Nat)
    (U0 : (C.obj n).Carrier → Prop) (hU0 : (C.obj n).top.IsOpen U0) :
    (cohomTop C n).IsOpen (fun q : Cohom C n =>
      ∃ z : Cocycle C n, Quotient.mk (cohomSetoid C n) z = q ∧ U0 z.val) := by
  -- Preimage in Cocycle C n is {x : Cocycle C n | ∃ b, IsCoboundary C n b ∧ U0 (x - b)}
  let V : (C.obj n).Carrier → Prop := fun x =>
    ∃ b : (C.obj n).Carrier, IsCoboundary C n b ∧ U0 ((C.obj n).sub x b)
  have hV_open : (C.obj n).top.IsOpen V := by
    let Fam : ((C.obj n).Carrier → Prop) → Prop := fun W =>
      ∃ b : (C.obj n).Carrier, IsCoboundary C n b ∧ W = (fun x => U0 ((C.obj n).sub x b))
    have hFam : ∀ W, Fam W → (C.obj n).top.IsOpen W := by
      rintro W ⟨b, _, rfl⟩
      exact tag_cont_sub_const (C.obj n) b U0 hU0
    have hEq : V = (fun x => ∃ W, Fam W ∧ W x) := by
      funext x
      apply propext
      constructor
      · rintro ⟨b, hb, hUx⟩
        exact ⟨fun y => U0 ((C.obj n).sub y b), ⟨b, hb, rfl⟩, hUx⟩
      · rintro ⟨W, ⟨b, hb, rfl⟩, hWx⟩
        exact ⟨b, hb, hWx⟩
    rw [hEq]
    exact (C.obj n).top.isOpen_sUnion Fam hFam
  refine ⟨V, hV_open, fun x => ?_⟩
  constructor
  · rintro ⟨z, hz, hUz⟩
    have hrel : IsCoboundary C n ((C.obj n).sub x.val z.val) :=
      (cohomSetoid C n).iseqv.symm (Quotient.exact hz)
    refine ⟨(C.obj n).sub x.val z.val, hrel, ?_⟩
    have hsub : (C.obj n).sub x.val ((C.obj n).sub x.val z.val) = z.val := by
      unfold TopAbGroup.sub
      have hneg : (C.obj n).neg ((C.obj n).add x.val ((C.obj n).neg z.val)) =
          (C.obj n).add ((C.obj n).neg x.val) z.val := by
        have hsum : (C.obj n).add ((C.obj n).add x.val ((C.obj n).neg z.val))
            ((C.obj n).add ((C.obj n).neg x.val) z.val) = (C.obj n).zero := by
          rw [(C.obj n).add_assoc, ← (C.obj n).add_assoc ((C.obj n).neg z.val),
              (C.obj n).add_comm ((C.obj n).neg z.val) ((C.obj n).neg x.val),
              (C.obj n).add_assoc ((C.obj n).neg x.val), (C.obj n).add_left_neg,
              tag_add_zero, tag_add_right_neg]
        have h1 := congrArg (fun t => (C.obj n).add ((C.obj n).neg ((C.obj n).add x.val ((C.obj n).neg z.val))) t) hsum
        rw [← (C.obj n).add_assoc, (C.obj n).add_left_neg, (C.obj n).zero_add, tag_add_zero] at h1
        exact h1.symm
      rw [hneg, ← (C.obj n).add_assoc, tag_add_right_neg, (C.obj n).zero_add]
    rw [hsub]
    exact hUz
  · rintro ⟨b, hb, hUb⟩
    have hbcoc : C.d n b = (C.obj (n + 1)).zero := isCoboundary_cocycle C n b hb
    let z : Cocycle C n := ⟨(C.obj n).sub x.val b, by
      unfold TopAbGroup.sub
      rw [C.d_add, C.d_neg, x.property, hbcoc]
      have h0 : (C.obj (n + 1)).neg (C.obj (n + 1)).zero = (C.obj (n + 1)).zero := by
        have h := (C.obj (n + 1)).add_left_neg (C.obj (n + 1)).zero
        rw [tag_add_zero] at h
        exact h
      rw [h0, (C.obj (n + 1)).zero_add]⟩
    refine ⟨z, Quotient.sound ?_, hUb⟩
    change IsCoboundary C n ((C.obj n).sub ((C.obj n).sub x.val b) x.val)
    have hzx : (C.obj n).sub ((C.obj n).sub x.val b) x.val = (C.obj n).neg b := by
      unfold TopAbGroup.sub
      rw [(C.obj n).add_comm x.val ((C.obj n).neg b), (C.obj n).add_assoc,
          tag_add_right_neg, tag_add_zero]
    rw [hzx]
    cases n with
    | zero =>
      change (C.obj 0).neg b = (C.obj 0).zero
      rw [hb]
      have h := (C.obj 0).add_left_neg (C.obj 0).zero
      rw [tag_add_zero] at h
      exact h
    | succ k =>
      rcases hb with ⟨w, hw⟩
      exact ⟨(C.obj k).neg w, by rw [C.d_neg, hw]⟩

-- ============================================================================
-- Section 1: Part 1 — General Topological Cochain Complexes
-- ============================================================================

private lemma part1_hausdorff_iff_closed (C : TopCochainComplex) (n : Nat) :
    IsHausdorff (cohomTop C n) ↔ IsClosed (cocycleTop C n) (coboundarySub C n) := by
  constructor
  · intro hH
    -- Show (coboundarySub C n)ᶜ is open in cocycleTop C n
    let zeroCoc : Cocycle C n := ⟨(C.obj n).zero, C.d_zero n⟩
    let Fam : (Cocycle C n → Prop) → Prop := fun U =>
      (cocycleTop C n).IsOpen U ∧ ∀ z, U z → ¬ coboundarySub C n z
    have hEq : (fun x : Cocycle C n => ¬ coboundarySub C n x) = (fun x => ∃ U, Fam U ∧ U x) := by
      funext x
      apply propext
      constructor
      · intro hnot
        have hne : Quotient.mk (cohomSetoid C n) x ≠ Quotient.mk (cohomSetoid C n) zeroCoc := by
          intro heq
          have hrel : IsCoboundary C n ((C.obj n).sub x.val (C.obj n).zero) := Quotient.exact heq
          rw [tag_sub_zero] at hrel
          exact hnot hrel
        rcases hH _ _ hne with ⟨U, V, hU, _, hxU, h0V, hdisj⟩
        refine ⟨fun z => U (Quotient.mk (cohomSetoid C n) z), ⟨hU, fun z hzU hzcob => ?_⟩, hxU⟩
        have hqz : Quotient.mk (cohomSetoid C n) z = Quotient.mk (cohomSetoid C n) zeroCoc := by
          apply Quotient.sound
          change IsCoboundary C n ((C.obj n).sub z.val (C.obj n).zero)
          rw [tag_sub_zero]
          exact hzcob
        dsimp only at hzU
        rw [hqz] at hzU
        exact hdisj _ ⟨hzU, h0V⟩
      · rintro ⟨U, ⟨_, hsub⟩, hxU⟩
        exact hsub x hxU
    unfold IsClosed
    rw [hEq]
    exact (cocycleTop C n).isOpen_sUnion Fam (fun _ hU => hU.1)
  · intro hclosed
    rcases hclosed with ⟨W, hW_open, hW_iff⟩
    intro q1 q2 hne
    refine Quotient.inductionOn₂ q1 q2 (fun x y hne => ?_) hne
    have hnotcob : ¬ IsCoboundary C n ((C.obj n).sub x.val y.val) :=
      fun h => hne (Quotient.sound h)
    let xyCoc : Cocycle C n := ⟨(C.obj n).sub x.val y.val, by
      unfold TopAbGroup.sub
      rw [C.d_add, C.d_neg, x.property, y.property]
      have h0 : (C.obj (n + 1)).neg (C.obj (n + 1)).zero = (C.obj (n + 1)).zero := by
        have h := (C.obj (n + 1)).add_left_neg (C.obj (n + 1)).zero
        rw [tag_add_zero] at h
        exact h
      rw [h0, (C.obj (n + 1)).zero_add]⟩
    have hWxy : W ((C.obj n).sub x.val y.val) := (hW_iff xyCoc).mp hnotcob
    rcases tag_cont_sub (C.obj n) W hW_open (x.val, y.val) hWxy with
      ⟨U0, V0, hU0, hV0, hxU0, hyV0, hsubW⟩
    let U : Cohom C n → Prop := fun q => ∃ z : Cocycle C n, Quotient.mk (cohomSetoid C n) z = q ∧ U0 z.val
    let V : Cohom C n → Prop := fun q => ∃ z : Cocycle C n, Quotient.mk (cohomSetoid C n) z = q ∧ V0 z.val
    refine ⟨U, V, cohom_saturate_open C n U0 hU0, cohom_saturate_open C n V0 hV0,
      ⟨x, rfl, hxU0⟩, ⟨y, rfl, hyV0⟩, ?_⟩
    rintro q ⟨⟨z1, hz1, hUz1⟩, ⟨z2, hz2, hVz2⟩⟩
    have hrel : IsCoboundary C n ((C.obj n).sub z1.val z2.val) :=
      Quotient.exact (hz1.trans hz2.symm)
    let z12 : Cocycle C n := ⟨(C.obj n).sub z1.val z2.val, by
      unfold TopAbGroup.sub
      rw [C.d_add, C.d_neg, z1.property, z2.property]
      have h0 : (C.obj (n + 1)).neg (C.obj (n + 1)).zero = (C.obj (n + 1)).zero := by
        have h := (C.obj (n + 1)).add_left_neg (C.obj (n + 1)).zero
        rw [tag_add_zero] at h
        exact h
      rw [h0, (C.obj (n + 1)).zero_add]⟩
    have hWz12 : W z12.val := hsubW (z1.val, z2.val) hUz1 hVz2
    exact (hW_iff z12).mpr hWz12 hrel

private lemma part1_cohomMap_cont (C D : TopCochainComplex) (F : TopCochainMap C D) (n : Nat) :
    Continuous (cohomTop C n) (cohomTop D n) (cohomMap F n) := by
  intro U hU
  rcases hU with ⟨V, hV_open, hV_iff⟩
  refine ⟨fun x => V (F.f n x), F.map_cont n V hV_open, fun x => ?_⟩
  exact hV_iff ⟨F.f n x.val, by rw [F.comm_d, x.property, F.map_zero]⟩

private lemma part2_hausdorff_of_cont_inj (X Y : Type) (tX : TopSpace X) (tY : TopSpace Y)
    (f : X → Y) (hf : Continuous tX tY f) (hinj : ∀ x1 x2, f x1 = f x2 → x1 = x2)
    (hY : IsHausdorff tY) : IsHausdorff tX := by
  intro x1 x2 hne
  have hfne : f x1 ≠ f x2 := fun h => hne (hinj x1 x2 h)
  rcases hY (f x1) (f x2) hfne with ⟨U, V, hU, hV, hx1, hx2, hdisj⟩
  exact ⟨fun x => U (f x), fun x => V (f x), hf U hU, hf V hV, hx1, hx2,
    fun z hz => hdisj (f z) hz⟩

private lemma part1_homotopy_equiv (C D : TopCochainComplex) (E : ContChainHomotopyEquiv C D) (n : Nat) :
    (∀ x : Cohom C n, cohomMap E.invFun n (cohomMap E.toFun n x) = x) ∧
    (∀ y : Cohom D n, cohomMap E.toFun n (cohomMap E.invFun n y) = y) ∧
    (IsHausdorff (cohomTop C n) ↔ IsHausdorff (cohomTop D n)) := by
  have hleft : ∀ x : Cohom C n, cohomMap E.invFun n (cohomMap E.toFun n x) = x := by
    intro x
    refine Quotient.inductionOn x (fun z => ?_)
    apply Quotient.sound
    change IsCoboundary C n ((C.obj n).sub (E.invFun.f n (E.toFun.f n z.val)) z.val)
    cases n with
    | zero =>
      change (C.obj 0).sub (E.invFun.f 0 (E.toFun.f 0 z.val)) z.val = (C.obj 0).zero
      rw [E.left_homotopy_zero z.val, z.property, E.hLeft_zero 0]
    | succ k =>
      refine ⟨E.hLeft k z.val, ?_⟩
      rw [E.left_homotopy_succ k z.val, z.property, E.hLeft_zero (k + 1), tag_add_zero]
  have hright : ∀ y : Cohom D n, cohomMap E.toFun n (cohomMap E.invFun n y) = y := by
    intro y
    refine Quotient.inductionOn y (fun z => ?_)
    apply Quotient.sound
    change IsCoboundary D n ((D.obj n).sub (E.toFun.f n (E.invFun.f n z.val)) z.val)
    cases n with
    | zero =>
      change (D.obj 0).sub (E.toFun.f 0 (E.invFun.f 0 z.val)) z.val = (D.obj 0).zero
      rw [E.right_homotopy_zero z.val, z.property, E.hRight_zero 0]
    | succ k =>
      refine ⟨E.hRight k z.val, ?_⟩
      rw [E.right_homotopy_succ k z.val, z.property, E.hRight_zero (k + 1), tag_add_zero]
  refine ⟨hleft, hright, ?_⟩
  constructor
  · intro hC
    exact part2_hausdorff_of_cont_inj _ _ _ _ (cohomMap E.invFun n)
      (part1_cohomMap_cont D C E.invFun n)
      (fun y1 y2 h => by rw [← hright y1, ← hright y2, h]) hC
  · intro hD
    exact part2_hausdorff_of_cont_inj _ _ _ _ (cohomMap E.toFun n)
      (part1_cohomMap_cont C D E.toFun n)
      (fun x1 x2 h => by rw [← hleft x1, ← hleft x2, h]) hD

-- ============================================================================
-- Section 2: Part 2 — Künneth Cross-Product Continuity & Hausdorff Transfer
-- ============================================================================

private lemma part2_kunneth_cont (A B T : TopCochainComplex) (P : TopKunnethPairing A B T) (p q : Nat) :
    Continuous (ProdTop (cohomTop A p) (cohomTop B q)) (cohomTop T (p + q))
      (kunnethCross P p q) := by
  intro W hW
  rcases hW with ⟨W0, hW0_open, hW0_iff⟩
  rintro ⟨qa, qb⟩ hq
  refine Quotient.inductionOn₂ qa qb (fun a b hab => ?_) hq
  have hW0ab : W0 (P.mu p q a.val b.val) :=
    (hW0_iff ⟨P.mu p q a.val b.val, _⟩).mp hab
  rcases P.mu_cont p q W0 hW0_open (a.val, b.val) hW0ab with
    ⟨U0, V0, hU0, hV0, haU0, hbV0, hsubW0⟩
  let U : Cohom A p → Prop := fun x => ∃ z : Cocycle A p, Quotient.mk (cohomSetoid A p) z = x ∧ U0 z.val
  let V : Cohom B q → Prop := fun y => ∃ z : Cocycle B q, Quotient.mk (cohomSetoid B q) z = y ∧ V0 z.val
  refine ⟨U, V, cohom_saturate_open A p U0 hU0, cohom_saturate_open B q V0 hV0,
    ⟨a, rfl, haU0⟩, ⟨b, rfl, hbV0⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨a', ha', hUa'⟩ ⟨b', hb', hVb'⟩
  dsimp only at ha' hb'
  rw [← ha', ← hb']
  exact (hW0_iff ⟨P.mu p q a'.val b'.val, _⟩).mpr (hsubW0 (a'.val, b'.val) hUa' hVb')

private lemma part2_zero_diff_hausdorff (C M : TopCochainComplex) (E : ContChainHomotopyEquiv C M)
    (n : Nat) (hd0 : ∀ k, ∀ x : (M.obj k).Carrier, M.d k x = (M.obj (k + 1)).zero)
    (hMn : IsHausdorff (M.obj n).top) :
    IsHausdorff (cohomTop C n) ∧ IsClosed (cocycleTop C n) (coboundarySub C n) := by
  -- Show B^n(M) = {0} is closed in Z^n(M)
  have hBM_closed : IsClosed (cocycleTop M n) (coboundarySub M n) := by
    let V : (M.obj n).Carrier → Prop := fun x => x ≠ (M.obj n).zero
    have hV_open : (M.obj n).top.IsOpen V := by
      let Fam : ((M.obj n).Carrier → Prop) → Prop := fun U =>
        (M.obj n).top.IsOpen U ∧ ¬ U (M.obj n).zero
      have hEq : V = (fun x => ∃ U, Fam U ∧ U x) := by
        funext x
        apply propext
        constructor
        · intro hx
          rcases hMn x (M.obj n).zero hx with ⟨U, U', hU, _, hxU, h0U', hdisj⟩
          exact ⟨U, ⟨hU, fun h0U => hdisj _ ⟨h0U, h0U'⟩⟩, hxU⟩
        · rintro ⟨U, ⟨_, h0⟩, hxU⟩ hEq0
          rw [hEq0] at hxU
          exact h0 hxU
      rw [hEq]
      exact (M.obj n).top.isOpen_sUnion Fam (fun _ hU => hU.1)
    refine ⟨V, hV_open, fun z => ?_⟩
    constructor
    · intro hnot h0
      apply hnot
      change IsCoboundary M n z.val
      rw [h0]
      exact isCoboundary_zero M n
    · intro hne hcob
      apply hne
      cases n with
      | zero => exact hcob
      | succ k =>
        rcases hcob with ⟨w, hw⟩
        rw [← hw, hd0 k w]
  have hHM : IsHausdorff (cohomTop M n) := (part1_hausdorff_iff_closed M n).mpr hBM_closed
  have hHC : IsHausdorff (cohomTop C n) := (part1_homotopy_equiv C M E n).2.2.mpr hHM
  exact ⟨hHC, (part1_hausdorff_iff_closed C n).mp hHC⟩

-- ============================================================================
-- Section 3: Part 3 — Concrete 2-Adic Obstruction (m = 3)
-- ============================================================================

private lemma discreteTop_hausdorff (X : Type) : IsHausdorff (discreteTop X) := by
  intro x y hne
  exact ⟨fun z => z = x, fun z => z = y, trivial, trivial, rfl, rfl,
    fun z ⟨h1, h2⟩ => hne (h1.symm.trans h2)⟩

private lemma twoAdicTop_hausdorff : IsHausdorff twoAdicTop := by
  intro x y hne
  let k := (y - x).natAbs + 1
  have hnotdvd : ¬ (((2 ^ k : Nat) : Int) ∣ (y - x)) := by
    intro hdvd
    have hle : (2 ^ k : Nat) ≤ (y - x).natAbs := by
      rcases hdvd with ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        intro h0
        rw [h0, Int.mul_zero] at hc
        exact hne (Int.sub_eq_zero.mp hc).symm
      have habs : (y - x).natAbs = (2 ^ k) * c.natAbs := by
        have := congrArg Int.natAbs hc
        simpa [Int.natAbs_mul] using this
      have hcpos : 1 ≤ c.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hc0)
      rw [habs]
      exact Nat.le_mul_of_pos_right (2 ^ k) hcpos
    have hlt : (y - x).natAbs < 2 ^ k :=
      Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
    exact Nat.not_le_of_gt hlt hle
  let U : Int → Prop := fun z => ((2 ^ k : Nat) : Int) ∣ (z - x)
  let V : Int → Prop := fun z => ((2 ^ k : Nat) : Int) ∣ (z - y)
  have hU : twoAdicTop.IsOpen U := fun z hz => ⟨k, fun w hw => by
    have hEq : w - x = (w - z) + (z - x) := by omega
    show ((2 ^ k : Nat) : Int) ∣ (w - x)
    rw [hEq]
    exact Int.dvd_add hw hz⟩
  have hV : twoAdicTop.IsOpen V := fun z hz => ⟨k, fun w hw => by
    have hEq : w - y = (w - z) + (z - y) := by omega
    show ((2 ^ k : Nat) : Int) ∣ (w - y)
    rw [hEq]
    exact Int.dvd_add hw hz⟩
  refine ⟨U, V, hU, hV, ⟨0, by rw [Int.sub_self, Int.mul_zero]⟩,
    ⟨0, by rw [Int.sub_self, Int.mul_zero]⟩, ?_⟩
  rintro z ⟨hzU, hzV⟩
  have hsub : ((2 ^ k : Nat) : Int) ∣ ((z - x) - (z - y)) := Int.dvd_sub hzU hzV
  have hEq : (z - x) - (z - y) = y - x := by omega
  rw [hEq] at hsub
  exact hnotdvd hsub

private lemma two_pow_mod_three_ne_zero (k : Nat) : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Nat.pow_succ]
    rcases ih with h | h
    · right
      rw [Nat.mul_mod, h]
    · left
      rw [Nat.mul_mod, h]

private lemma mulKunneth_bijective (m : Int) :
    (∀ a1 a2 : Cohom (mulIntComplex m (discreteTop Int) intDiscGroup.cont_add intDiscGroup.cont_neg) 1,
      kunnethCross (mulKunnethPairing m) 1 0 (a1, unitClass) =
        kunnethCross (mulKunnethPairing m) 1 0 (a2, unitClass) → a1 = a2) ∧
    (∀ y : Cohom (mulIntComplex m twoAdicTop intTwoAdicGroup.cont_add intTwoAdicGroup.cont_neg) 1,
      ∃ a : Cohom (mulIntComplex m (discreteTop Int) intDiscGroup.cont_add intDiscGroup.cont_neg) 1,
        kunnethCross (mulKunnethPairing m) 1 0 (a, unitClass) = y) := by
  constructor
  · intro a1 a2 heq
    refine Quotient.inductionOn₂ a1 a2 (fun x1 x2 heq => ?_) heq
    apply Quotient.sound
    have hrel := Quotient.exact heq
    rcases hrel with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    let w' : Int := w
    let x1' : Int := x1.val
    let x2' : Int := x2.val
    change m * w' = x1' + -x2'
    have hw' : m * w' = x1' * 1 + -(x2' * 1) := hw
    rw [Int.mul_one, Int.mul_one] at hw'
    exact hw'
  · intro y
    refine Quotient.inductionOn y (fun z => ?_)
    refine ⟨Quotient.mk (cohomSetoid _ 1) ⟨z.val, rfl⟩, ?_⟩
    apply Quotient.sound
    refine ⟨(0 : Int), ?_⟩
    let z' : Int := z.val
    change m * (0 : Int) = z' * 1 + -z'
    rw [Int.mul_zero, Int.mul_one, Int.add_right_neg]

private lemma part3 :
    (∀ n : Nat, IsHausdorff (twoAdicComplex3.obj n).top) ∧
    IsHausdorff (cohomTop discComplex3 1) ∧
    IsHausdorff (cohomTop unitDiscComplex 0) ∧
    Continuous (cohomTop discComplex3 1) (cohomTop twoAdicComplex3 1)
      (fun a => kunnethCross (mulKunnethPairing 3) 1 0 (a, unitClass)) ∧
    (∀ a1 a2 : Cohom discComplex3 1,
      kunnethCross (mulKunnethPairing 3) 1 0 (a1, unitClass) =
        kunnethCross (mulKunnethPairing 3) 1 0 (a2, unitClass) → a1 = a2) ∧
    (∀ y : Cohom twoAdicComplex3 1,
      ∃ a : Cohom discComplex3 1, kunnethCross (mulKunnethPairing 3) 1 0 (a, unitClass) = y) ∧
    ¬ IsHausdorff (cohomTop twoAdicComplex3 1) ∧
    ¬ IsClosed (cocycleTop twoAdicComplex3 1) (coboundarySub twoAdicComplex3 1) := by
  have h1 : ∀ n : Nat, IsHausdorff (twoAdicComplex3.obj n).top := fun n => by
    cases n with
    | zero => exact discreteTop_hausdorff Int
    | succ k =>
      cases k with
      | zero => exact twoAdicTop_hausdorff
      | succ _ => exact discreteTop_hausdorff Unit
  have h2 : IsHausdorff (cohomTop discComplex3 1) :=
    (part1_hausdorff_iff_closed discComplex3 1).mpr ⟨fun x => ¬ IsCoboundary discComplex3 1 x, trivial, fun _ => Iff.rfl⟩
  have h3 : IsHausdorff (cohomTop unitDiscComplex 0) :=
    (part1_hausdorff_iff_closed unitDiscComplex 0).mpr ⟨fun x => ¬ IsCoboundary unitDiscComplex 0 x, trivial, fun _ => Iff.rfl⟩
  have h4 : Continuous (cohomTop discComplex3 1) (cohomTop twoAdicComplex3 1)
      (fun a => kunnethCross (mulKunnethPairing 3) 1 0 (a, unitClass)) := by
    intro U _
    exact ⟨fun x => U (kunnethCross (mulKunnethPairing 3) 1 0 (Quotient.mk (cohomSetoid discComplex3 1) ⟨x, rfl⟩, unitClass)),
      trivial, fun _ => Iff.rfl⟩
  have hbij := mulKunneth_bijective 3
  have hnotClosed : ¬ IsClosed (cocycleTop twoAdicComplex3 1) (coboundarySub twoAdicComplex3 1) := by
    rintro ⟨V, hV_open, hV_iff⟩
    have h1not : ¬ coboundarySub twoAdicComplex3 1 ⟨(1 : Int), rfl⟩ := by
      rintro ⟨w, hw⟩
      let w' : Int := w
      have hw' : (3 : Int) * w' = (1 : Int) := hw
      omega
    have hV1 : V (1 : Int) := (hV_iff ⟨(1 : Int), rfl⟩).mp h1not
    rcases hV_open (1 : Int) hV1 with ⟨k, hk⟩
    rcases two_pow_mod_three_ne_zero k with hmod1 | hmod2
    · -- 2^k % 3 = 1 => y = 1 + 2 * 2^k is divisible by 3 and y - 1 = 2 * 2^k
      let y : Int := 1 + 2 * ((2 ^ k : Nat) : Int)
      have hdvd2 : ((2 ^ k : Nat) : Int) ∣ (y - 1) := ⟨2, by
        dsimp only [y]
        rw [Int.add_comm, Int.add_sub_cancel, Int.mul_comm]⟩
      have hVy : V y := hk y hdvd2
      have hnotcob : ¬ coboundarySub twoAdicComplex3 1 ⟨y, rfl⟩ := (hV_iff ⟨y, rfl⟩).mpr hVy
      apply hnotcob
      have hdvd3 : (3 : Nat) ∣ (1 + 2 * 2 ^ k) := by
        have h : (1 + 2 * 2 ^ k) % 3 = 0 := by
          rw [Nat.add_mod, Nat.mul_mod, hmod1]
        exact Nat.dvd_of_mod_eq_zero h
      rcases hdvd3 with ⟨q, hq⟩
      refine ⟨(q : Int), ?_⟩
      change (3 : Int) * (q : Int) = 1 + 2 * ((2 ^ k : Nat) : Int)
      have hq' : ((3 * q : Nat) : Int) = ((1 + 2 * 2 ^ k : Nat) : Int) := congrArg (fun n : Nat => (n : Int)) hq.symm
      simpa [Int.natCast_mul, Int.natCast_add] using hq'
    · -- 2^k % 3 = 2 => y = 1 + 2^k is divisible by 3 and y - 1 = 2^k
      let y : Int := 1 + ((2 ^ k : Nat) : Int)
      have hdvd2 : ((2 ^ k : Nat) : Int) ∣ (y - 1) := ⟨1, by
        dsimp only [y]
        rw [Int.add_comm, Int.add_sub_cancel, Int.mul_one]⟩
      have hVy : V y := hk y hdvd2
      have hnotcob : ¬ coboundarySub twoAdicComplex3 1 ⟨y, rfl⟩ := (hV_iff ⟨y, rfl⟩).mpr hVy
      apply hnotcob
      have hdvd3 : (3 : Nat) ∣ (1 + 2 ^ k) := by
        have h : (1 + 2 ^ k) % 3 = 0 := by
          rw [Nat.add_mod, hmod2]
        exact Nat.dvd_of_mod_eq_zero h
      rcases hdvd3 with ⟨q, hq⟩
      refine ⟨(q : Int), ?_⟩
      change (3 : Int) * (q : Int) = 1 + ((2 ^ k : Nat) : Int)
      have hq' : ((3 * q : Nat) : Int) = ((1 + 2 ^ k : Nat) : Int) := congrArg (fun n : Nat => (n : Int)) hq.symm
      simpa [Int.natCast_mul, Int.natCast_add] using hq'
  have hnotH : ¬ IsHausdorff (cohomTop twoAdicComplex3 1) :=
    fun hH => hnotClosed ((part1_hausdorff_iff_closed twoAdicComplex3 1).mp hH)
  exact ⟨h1, h2, h3, h4, hbij.1, hbij.2, hnotH, hnotClosed⟩

-- ============================================================================
-- Section 4: Part 4 — Concrete 2-Adic Positive Contrast (m = 2)
-- ============================================================================

private lemma part4 :
    IsClosed (cocycleTop twoAdicComplex2 1) (coboundarySub twoAdicComplex2 1) ∧
    IsHausdorff (cohomTop twoAdicComplex2 1) ∧
    ∃ inv : Cohom twoAdicComplex2 1 → Cohom discComplex2 1,
      Continuous (cohomTop twoAdicComplex2 1) (cohomTop discComplex2 1) inv ∧
      (∀ a : Cohom discComplex2 1,
        inv (kunnethCross (mulKunnethPairing 2) 1 0 (a, unitClass)) = a) ∧
      (∀ y : Cohom twoAdicComplex2 1,
        kunnethCross (mulKunnethPairing 2) 1 0 (inv y, unitClass) = y) := by
  have hclosed : IsClosed (cocycleTop twoAdicComplex2 1) (coboundarySub twoAdicComplex2 1) := by
    let V : Int → Prop := fun x => ¬ ∃ w : Int, Int.mul 2 w = x
    have hV_open : twoAdicTop.IsOpen V := by
      intro x hx
      refine ⟨1, fun y hy hcob => hx ?_⟩
      rcases hy with ⟨c, hc⟩
      rcases hcob with ⟨w, hw⟩
      refine ⟨w - c, ?_⟩
      change (2 : Int) * (w - c) = x
      have hc' : y - x = (2 : Int) * c := hc
      have hw' : (2 : Int) * w = y := hw
      omega
    exact ⟨V, hV_open, fun _ => Iff.rfl⟩
  have hH : IsHausdorff (cohomTop twoAdicComplex2 1) :=
    (part1_hausdorff_iff_closed twoAdicComplex2 1).mpr hclosed
  let inv : Cohom twoAdicComplex2 1 → Cohom discComplex2 1 :=
    Quotient.lift
      (fun z => Quotient.mk (cohomSetoid discComplex2 1) ⟨z.val, rfl⟩)
      (fun _ _ h => Quotient.sound h)
  have hcont : Continuous (cohomTop twoAdicComplex2 1) (cohomTop discComplex2 1) inv := by
    intro U _
    let V : Int → Prop := fun x => U (Quotient.mk (cohomSetoid discComplex2 1) ⟨x, rfl⟩)
    have hV_open : twoAdicTop.IsOpen V := by
      intro x hx
      refine ⟨1, fun y hy => ?_⟩
      rcases hy with ⟨c, hc⟩
      have hEq : Quotient.mk (cohomSetoid discComplex2 1) ⟨y, rfl⟩ =
          Quotient.mk (cohomSetoid discComplex2 1) ⟨x, rfl⟩ := by
        apply Quotient.sound
        exact ⟨c, hc.symm⟩
      dsimp only [V]
      rw [hEq]
      exact hx
    exact ⟨V, hV_open, fun _ => Iff.rfl⟩
  have hleft : ∀ a : Cohom discComplex2 1,
      inv (kunnethCross (mulKunnethPairing 2) 1 0 (a, unitClass)) = a := by
    intro a
    refine Quotient.inductionOn a (fun z => ?_)
    apply Quotient.sound
    refine ⟨(0 : Int), ?_⟩
    let z' : Int := z.val
    change (2 : Int) * (0 : Int) = z' * 1 + -z'
    rw [Int.mul_zero, Int.mul_one, Int.add_right_neg]
  have hright : ∀ y : Cohom twoAdicComplex2 1,
      kunnethCross (mulKunnethPairing 2) 1 0 (inv y, unitClass) = y := by
    intro y
    refine Quotient.inductionOn y (fun z => ?_)
    apply Quotient.sound
    refine ⟨(0 : Int), ?_⟩
    let z' : Int := z.val
    change (2 : Int) * (0 : Int) = z' * 1 + -z'
    rw [Int.mul_zero, Int.mul_one, Int.add_right_neg]
  exact ⟨hclosed, hH, inv, hcont, hleft, hright⟩

end OMA_mo_443742

theorem OMA.solution : type_of% @OMA.S_mo_443742.main := by
  exact ⟨OMA_mo_443742.part1_hausdorff_iff_closed,
         OMA_mo_443742.part1_cohomMap_cont,
         OMA_mo_443742.part1_homotopy_equiv,
         OMA_mo_443742.part2_kunneth_cont,
         OMA_mo_443742.part2_hausdorff_of_cont_inj,
         OMA_mo_443742.part2_zero_diff_hausdorff,
         OMA_mo_443742.part3,
         OMA_mo_443742.part4⟩
