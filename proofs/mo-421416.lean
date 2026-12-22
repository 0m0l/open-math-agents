import OMAStatements.S_mo_421416

namespace OMA.S_mo_421416

/-! ### Basic Lemmas for `AbGrp`, `AddCat`, `AddAuto`, `TriangulatedCat` -/

private lemma ab_add_zero (G : AbGrp) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private lemma ab_add_neg_cancel (G : AbGrp) (a : G.Carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.neg_add_cancel]

private lemma ab_add_left_cancel (G : AbGrp) {a b c : G.Carrier} (h : G.add a b = G.add a c) :
    b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.neg_add_cancel, G.zero_add, G.zero_add] at h1
  exact h1

private lemma ab_eq_neg_of_add_eq_zero (G : AbGrp) {a b : G.Carrier} (h : G.add a b = G.zero) :
    b = G.neg a := by
  apply ab_add_left_cancel G (a := a)
  rw [h, ab_add_neg_cancel]

private lemma ab_neg_neg (G : AbGrp) (a : G.Carrier) : G.neg (G.neg a) = a := by
  exact (ab_eq_neg_of_add_eq_zero G (G.neg_add_cancel a)).symm

private lemma ab_neg_zero (G : AbGrp) : G.neg G.zero = G.zero := by
  exact (ab_eq_neg_of_add_eq_zero G (G.zero_add G.zero)).symm

private lemma ab_neg_inj (G : AbGrp) {a b : G.Carrier} (h : G.neg a = G.neg b) : a = b := by
  have h1 := congrArg G.neg h
  rw [ab_neg_neg, ab_neg_neg] at h1
  exact h1

private lemma cat_zero_comp (C : AddCat) {X Y Z : C.Obj} (g : (C.Hom Y Z).Carrier) :
    C.comp (C.Hom X Y).zero g = (C.Hom X Z).zero := by
  apply ab_add_left_cancel (C.Hom X Z) (a := C.comp (C.Hom X Y).zero g)
  rw [← C.comp_add_left, (C.Hom X Y).zero_add, ab_add_zero]

private lemma cat_comp_zero (C : AddCat) {X Y Z : C.Obj} (f : (C.Hom X Y).Carrier) :
    C.comp f (C.Hom Y Z).zero = (C.Hom X Z).zero := by
  apply ab_add_left_cancel (C.Hom X Z) (a := C.comp f (C.Hom Y Z).zero)
  rw [← C.comp_add_right, (C.Hom Y Z).zero_add, ab_add_zero]

private lemma cat_neg_comp (C : AddCat) {X Y Z : C.Obj} (f : (C.Hom X Y).Carrier)
    (g : (C.Hom Y Z).Carrier) :
    C.comp ((C.Hom X Y).neg f) g = (C.Hom X Z).neg (C.comp f g) := by
  apply ab_eq_neg_of_add_eq_zero (C.Hom X Z)
  rw [← C.comp_add_left, ab_add_neg_cancel, cat_zero_comp]

private lemma cat_comp_neg (C : AddCat) {X Y Z : C.Obj} (f : (C.Hom X Y).Carrier)
    (g : (C.Hom Y Z).Carrier) :
    C.comp f ((C.Hom Y Z).neg g) = (C.Hom X Z).neg (C.comp f g) := by
  apply ab_eq_neg_of_add_eq_zero (C.Hom X Z)
  rw [← C.comp_add_right, ab_add_neg_cancel, cat_comp_zero]

private lemma auto_map_zero {C : AddCat} (S : AddAuto C) (X Y : C.Obj) :
    S.map (C.Hom X Y).zero = (C.Hom (S.obj X) (S.obj Y)).zero := by
  apply ab_add_left_cancel (C.Hom (S.obj X) (S.obj Y)) (a := S.map (C.Hom X Y).zero)
  rw [← S.map_add, (C.Hom X Y).zero_add, ab_add_zero]

private lemma auto_map_neg {C : AddCat} (S : AddAuto C) {X Y : C.Obj} (f : (C.Hom X Y).Carrier) :
    S.map ((C.Hom X Y).neg f) = (C.Hom (S.obj X) (S.obj Y)).neg (S.map f) := by
  apply ab_eq_neg_of_add_eq_zero (C.Hom (S.obj X) (S.obj Y))
  rw [← S.map_add, ab_add_neg_cancel, auto_map_zero]

private lemma auto_map_inj {C : AddCat} (S : AddAuto C) {X Y : C.Obj}
    {f g : (C.Hom X Y).Carrier} (h : S.map f = S.map g) : f = g := by
  have h1 := congrArg S.invMap h
  rw [S.invMap_map, S.invMap_map] at h1
  exact h1

private lemma distTri_comp_zero (T : TriangulatedCat) {X Y Z : T.C.Obj}
    {f : (T.C.Hom X Y).Carrier} {g : (T.C.Hom Y Z).Carrier}
    {h : (T.C.Hom Z (T.S.obj X)).Carrier}
    (ht : T.DistTri f g h) :
    T.C.comp f g = (T.C.Hom X Z).zero := by
  have hsq : T.C.comp (T.C.id X) f = T.C.comp (T.C.id X) f := rfl
  rcases T.tr3 (T.C.id X) f (T.tr1_id X) ht hsq with ⟨chi, hchi, _⟩
  rw [cat_zero_comp] at hchi
  exact hchi.symm

private lemma distTri_hom_exact (T : TriangulatedCat) {X Y Z : T.C.Obj}
    {f : (T.C.Hom X Y).Carrier} {g : (T.C.Hom Y Z).Carrier}
    {h : (T.C.Hom Z (T.S.obj X)).Carrier}
    (ht : T.DistTri f g h) (W : T.C.Obj) :
    HomExactAt T.C f g W := by
  intro m
  constructor
  · intro hm
    have hrotW : T.DistTri (T.C.Hom W T.C.zeroObj).zero (T.C.Hom T.C.zeroObj (T.S.obj W)).zero
        ((T.C.Hom (T.S.obj W) (T.S.obj W)).neg (T.S.map (T.C.id W))) :=
      T.tr2_rot (T.tr1_id W)
    have hrotT : T.DistTri g h ((T.C.Hom (T.S.obj X) (T.S.obj Y)).neg (T.S.map f)) :=
      T.tr2_rot ht
    have hsq : T.C.comp (T.C.Hom W T.C.zeroObj).zero (T.C.Hom T.C.zeroObj Z).zero =
        T.C.comp m g := by
      rw [cat_zero_comp, hm]
    rcases T.tr3 m (T.C.Hom T.C.zeroObj Z).zero hrotW hrotT hsq with ⟨chi, _, hchi⟩
    rw [T.S.map_id, cat_neg_comp, T.C.id_comp, cat_comp_neg] at hchi
    have hEq : T.S.map m = T.C.comp chi (T.S.map f) := ab_neg_inj _ hchi
    refine ⟨T.S.invMap chi, ?_⟩
    apply auto_map_inj T.S
    rw [T.S.map_comp, T.S.map_invMap, hEq]
  · rintro ⟨k, rfl⟩
    rw [T.C.assoc, distTri_comp_zero T ht, cat_comp_zero]

/-! ### Part 2: GKO Theorem 1 for `n = 4` -/

private lemma gko_n1b (T : TriangulatedCat) (F : T.C.Obj → Prop) (hF : IsClusterTilting2 T F)
    (X : T.C.Obj) (hX : F X) :
    GKOFourAngle T F (T.C.id X) (T.C.Hom X T.C.zeroObj).zero
      (T.C.Hom T.C.zeroObj T.C.zeroObj).zero
      (T.C.Hom T.C.zeroObj (T.S.sq.obj X)).zero := by
  refine ⟨hX, hX, hF.zero_mem, hF.zero_mem, T.C.zeroObj,
    (T.C.Hom X T.C.zeroObj).zero, (T.C.Hom T.C.zeroObj (T.S.obj X)).zero,
    (T.C.Hom T.C.zeroObj T.C.zeroObj).zero, (T.C.Hom T.C.zeroObj (T.S.obj T.C.zeroObj)).zero,
    T.tr1_id X, ?_, ?_, ?_⟩
  · have h0 := T.tr1_id T.C.zeroObj
    rw [T.C.hom_to_zero (T.C.id T.C.zeroObj)] at h0
    exact h0
  · exact T.C.hom_to_zero _
  · exact T.C.hom_from_zero _

private lemma gko_n1c (T : TriangulatedCat) (F : T.C.Obj → Prop) (hF : IsClusterTilting2 T F)
    {X₁ X₂ : T.C.Obj} (a₁ : (T.C.Hom X₁ X₂).Carrier) (h1 : F X₁) (h2 : F X₂) :
    ∃ (X₃ X₄ : T.C.Obj) (a₂ : (T.C.Hom X₂ X₃).Carrier)
      (a₃ : (T.C.Hom X₃ X₄).Carrier) (a₄ : (T.C.Hom X₄ (T.S.sq.obj X₁)).Carrier),
      GKOFourAngle T F a₁ a₂ a₃ a₄ := by
  rcases T.tr1_cone a₁ with ⟨Y, u, v, ht1⟩
  rcases hF.approx Y with ⟨X₃, X₄, w, a₃, z, h3, h4, ht2⟩
  exact ⟨X₃, X₄, T.C.comp u w, a₃, T.C.comp z (T.S.map v), h1, h2, h3, h4, Y, u, v, w, z,
    ht1, ht2, rfl, rfl⟩

private lemma gko_n2 (T : TriangulatedCat) (F : T.C.Obj → Prop) (hF : IsClusterTilting2 T F)
    {X₁ X₂ X₃ X₄ : T.C.Obj}
    {a₁ : (T.C.Hom X₁ X₂).Carrier} {a₂ : (T.C.Hom X₂ X₃).Carrier}
    {a₃ : (T.C.Hom X₃ X₄).Carrier} {a₄ : (T.C.Hom X₄ (T.S.sq.obj X₁)).Carrier}
    (hGKO : GKOFourAngle T F a₁ a₂ a₃ a₄) :
    GKOFourAngle T F a₂ a₃ a₄ (T.S.sq.map a₁) := by
  rcases hGKO with ⟨h1, h2, h3, h4, Y, u, v, w, z, ht1, ht2, huw, hzv⟩
  rcases T.tr1_cone (T.C.comp u w) with ⟨Z, u', v', ht12⟩
  have hrot1 : T.DistTri u v ((T.C.Hom (T.S.obj X₁) (T.S.obj X₂)).neg (T.S.map a₁)) :=
    T.tr2_rot ht1
  rcases T.tr4 hrot1 ht12 ht2 with ⟨p, q, htpq, _, hpv, huq, _⟩
  rw [hzv] at htpq
  rw [huw] at ht12
  refine ⟨h2, h3, h4, hF.closed_sq X₁ h1, Z, u', v', q,
    (T.C.Hom (T.S.sq.obj X₁) (T.S.obj Z)).neg (T.S.map p),
    ht12, T.tr2_rot htpq, huq, ?_⟩
  change T.C.comp ((T.C.Hom (T.S.obj (T.S.obj X₁)) (T.S.obj Z)).neg (T.S.map p)) (T.S.map v') = T.S.map (T.S.map a₁)
  rw [cat_neg_comp, ← T.S.map_comp, hpv, auto_map_neg, ab_neg_neg]

private lemma gko_n3 (T : TriangulatedCat) (F : T.C.Obj → Prop) (hF : IsClusterTilting2 T F)
    {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : T.C.Obj}
    {a₁ : (T.C.Hom X₁ X₂).Carrier} {a₂ : (T.C.Hom X₂ X₃).Carrier}
    {a₃ : (T.C.Hom X₃ X₄).Carrier} {a₄ : (T.C.Hom X₄ (T.S.sq.obj X₁)).Carrier}
    {b₁ : (T.C.Hom Y₁ Y₂).Carrier} {b₂ : (T.C.Hom Y₂ Y₃).Carrier}
    {b₃ : (T.C.Hom Y₃ Y₄).Carrier} {b₄ : (T.C.Hom Y₄ (T.S.sq.obj Y₁)).Carrier}
    (phi₁ : (T.C.Hom X₁ Y₁).Carrier) (phi₂ : (T.C.Hom X₂ Y₂).Carrier)
    (hA : GKOFourAngle T F a₁ a₂ a₃ a₄) (hB : GKOFourAngle T F b₁ b₂ b₃ b₄)
    (hSq : T.C.comp a₁ phi₂ = T.C.comp phi₁ b₁) :
    ∃ (phi₃ : (T.C.Hom X₃ Y₃).Carrier) (phi₄ : (T.C.Hom X₄ Y₄).Carrier),
      T.C.comp a₂ phi₃ = T.C.comp phi₂ b₂ ∧
      T.C.comp a₃ phi₄ = T.C.comp phi₃ b₃ ∧
      T.C.comp a₄ (T.S.sq.map phi₁) = T.C.comp phi₄ b₄ := by
  rcases hA with ⟨_, _, _, hX4, Y, u, v, w, z, ht1, ht2, huw, hzv⟩
  rcases hB with ⟨_, _, hY3, _, Y', u', v', w', z', ht1', ht2', huw', hzv'⟩
  rcases T.tr3 phi₁ phi₂ ht1 ht1' hSq with ⟨chi, huchi, hvchi⟩
  -- Construct phi₃ : X₃ → Y₃ with comp w phi₃ = comp chi w' using TR3 and Hom(X₄, S Y₃) = 0
  have htop : T.DistTri z
      ((T.C.Hom (T.S.obj Y) (T.S.obj X₃)).neg (T.S.map w))
      ((T.C.Hom (T.S.obj X₃) (T.S.obj X₄)).neg (T.S.map a₃)) :=
    T.tr2_rot (T.tr2_rot ht2)
  have hbot : T.DistTri (T.C.Hom T.C.zeroObj (T.S.obj Y₃)).zero
      ((T.C.Hom (T.S.obj Y₃) (T.S.obj Y₃)).neg (T.S.map (T.C.id Y₃)))
      ((T.C.Hom (T.S.obj Y₃) (T.S.obj T.C.zeroObj)).neg (T.S.map (T.C.Hom Y₃ T.C.zeroObj).zero)) :=
    T.tr2_rot (T.tr2_rot (T.tr1_id Y₃))
  have hsq0 : T.C.comp z (T.S.map (T.C.comp chi w')) =
      T.C.comp (T.C.Hom X₄ T.C.zeroObj).zero (T.C.Hom T.C.zeroObj (T.S.obj Y₃)).zero := by
    rw [hF.orth hX4 hY3 (T.C.comp z (T.S.map (T.C.comp chi w'))), cat_zero_comp]
  rcases T.tr3 (T.C.Hom X₄ T.C.zeroObj).zero (T.S.map (T.C.comp chi w')) htop hbot hsq0 with
    ⟨chi3, hchi3, _⟩
  rw [T.S.map_id, cat_neg_comp, cat_comp_neg, T.C.comp_id] at hchi3
  have hEq3 : T.C.comp (T.S.map w) chi3 = T.S.map (T.C.comp chi w') := ab_neg_inj _ hchi3
  let phi₃ : (T.C.Hom X₃ Y₃).Carrier := T.S.invMap chi3
  have hwphi3 : T.C.comp w phi₃ = T.C.comp chi w' := by
    apply auto_map_inj T.S
    rw [T.S.map_comp, T.S.map_invMap, hEq3]
  rcases T.tr3 chi phi₃ ht2 ht2' hwphi3 with ⟨phi₄, h34, h4z⟩
  refine ⟨phi₃, phi₄, ?_, h34, ?_⟩
  · rw [← huw, T.C.assoc, hwphi3, ← T.C.assoc, huchi, T.C.assoc, huw']
  · rw [← hzv]
    change T.C.comp (T.C.comp z (T.S.map v)) (T.S.map (T.S.map phi₁)) = T.C.comp phi₄ b₄
    rw [T.C.assoc, ← T.S.map_comp, hvchi, T.S.map_comp, ← T.C.assoc, h4z, T.C.assoc, hzv']
    rfl

private lemma gko_exact_pair1 (T : TriangulatedCat) (F : T.C.Obj → Prop) (hF : IsClusterTilting2 T F)
    {X₁ X₂ X₃ X₄ : T.C.Obj}
    {a₁ : (T.C.Hom X₁ X₂).Carrier} {a₂ : (T.C.Hom X₂ X₃).Carrier}
    {a₃ : (T.C.Hom X₃ X₄).Carrier} {a₄ : (T.C.Hom X₄ (T.S.sq.obj X₁)).Carrier}
    (hGKO : GKOFourAngle T F a₁ a₂ a₃ a₄) (W : T.C.Obj) (hW : F W) :
    HomExactAt T.C a₁ a₂ W ∧ HomExactAt T.C a₂ a₃ W := by
  rcases hGKO with ⟨h1, _, _, h4, Y, u, v, w, z, ht1, ht2, huw, _⟩
  constructor
  · intro m
    constructor
    · intro hm
      rw [← huw, ← T.C.assoc] at hm
      have hW_Sinv : ∀ t : (T.C.Hom W (T.S.invObj X₄)).Carrier,
          t = (T.C.Hom W (T.S.invObj X₄)).zero := by
        have hF_inv2 : F (T.S.sq.invObj X₄) := hF.closed_inv_sq X₄ h4
        have htr : ∀ (A B : T.C.Obj), A = B →
            (∀ s : (T.C.Hom W A).Carrier, s = (T.C.Hom W A).zero) →
            ∀ t : (T.C.Hom W B).Carrier, t = (T.C.Hom W B).zero := by
          intro A B hEq hA; subst hEq; exact hA
        exact htr (T.S.obj (T.S.sq.invObj X₄)) (T.S.invObj X₄) (T.S.obj_invObj (T.S.invObj X₄))
          (hF.orth hW hF_inv2)
      have hSmu : T.C.comp (T.S.map (T.C.comp m u)) (T.S.map w) = (T.C.Hom (T.S.obj W) (T.S.obj X₃)).zero := by
        rw [← T.S.map_comp, hm, auto_map_zero]
      have hSmu_neg : T.C.comp (T.S.map (T.C.comp m u)) ((T.C.Hom (T.S.obj Y) (T.S.obj X₃)).neg (T.S.map w)) =
          (T.C.Hom (T.S.obj W) (T.S.obj X₃)).zero := by
        rw [cat_comp_neg, hSmu, ab_neg_zero]
      have hrot_ht2 := T.tr2_rot (T.tr2_rot ht2)
      rcases (distTri_hom_exact T hrot_ht2 (T.S.obj W) (T.S.map (T.C.comp m u))).mp hSmu_neg with
        ⟨k, hk⟩
      have hk_zero : k = (T.C.Hom (T.S.obj W) X₄).zero := by
        have htr : ∀ (A B : T.C.Obj), A = B →
            (∀ s : (T.C.Hom (T.S.obj W) A).Carrier, s = (T.C.Hom (T.S.obj W) A).zero) →
            ∀ t : (T.C.Hom (T.S.obj W) B).Carrier, t = (T.C.Hom (T.S.obj W) B).zero := by
          intro A B hEq hA; subst hEq; exact hA
        apply htr (T.S.obj (T.S.invObj X₄)) X₄ (T.S.obj_invObj X₄)
        intro s
        have hs' : T.S.invMap s = (T.C.Hom W (T.S.invObj X₄)).zero := hW_Sinv _
        have hms := congrArg T.S.map hs'
        rw [T.S.map_invMap, auto_map_zero] at hms
        exact hms
      rw [hk_zero, cat_zero_comp] at hk
      have hmu0 : T.C.comp m u = (T.C.Hom W Y).zero := by
        apply auto_map_inj T.S
        rw [← hk, auto_map_zero]
      exact (distTri_hom_exact T ht1 W m).mp hmu0
    · rintro ⟨k, rfl⟩
      rw [← huw, ← T.C.assoc, T.C.assoc k a₁ u, distTri_comp_zero T ht1, cat_comp_zero, cat_zero_comp]
  · intro m
    constructor
    · intro hm
      rcases (distTri_hom_exact T ht2 W m).mp hm with ⟨t, rfl⟩
      have htv : T.C.comp t v = (T.C.Hom W (T.S.obj X₁)).zero := hF.orth hW h1 _
      rcases (distTri_hom_exact T (T.tr2_rot ht1) W t).mp htv with ⟨k, rfl⟩
      exact ⟨k, by rw [← huw, T.C.assoc]⟩
    · rintro ⟨k, rfl⟩
      rw [← huw, T.C.assoc, T.C.assoc, distTri_comp_zero T ht2, cat_comp_zero, cat_comp_zero]

private lemma gko_exact_all (T : TriangulatedCat) (F : T.C.Obj → Prop) (hF : IsClusterTilting2 T F)
    {X₁ X₂ X₃ X₄ : T.C.Obj}
    {a₁ : (T.C.Hom X₁ X₂).Carrier} {a₂ : (T.C.Hom X₂ X₃).Carrier}
    {a₃ : (T.C.Hom X₃ X₄).Carrier} {a₄ : (T.C.Hom X₄ (T.S.sq.obj X₁)).Carrier}
    (hGKO : GKOFourAngle T F a₁ a₂ a₃ a₄) :
    T.C.comp a₁ a₂ = (T.C.Hom X₁ X₃).zero ∧
    T.C.comp a₂ a₃ = (T.C.Hom X₂ X₄).zero ∧
    T.C.comp a₃ a₄ = (T.C.Hom X₃ (T.S.sq.obj X₁)).zero ∧
    T.C.comp a₄ (T.S.sq.map a₁) = (T.C.Hom X₄ (T.S.sq.obj X₂)).zero ∧
    ∀ W : T.C.Obj, F W →
      HomExactAt T.C a₁ a₂ W ∧ HomExactAt T.C a₂ a₃ W ∧ HomExactAt T.C a₃ a₄ W := by
  have hRot := gko_n2 T F hF hGKO
  rcases hGKO with ⟨h1, h2, h3, h4, Y, u, v, w, z, ht1, ht2, huw, hzv⟩
  have h12 : T.C.comp a₁ a₂ = (T.C.Hom X₁ X₃).zero := by
    rw [← huw, ← T.C.assoc, distTri_comp_zero T ht1, cat_zero_comp]
  have h23 : T.C.comp a₂ a₃ = (T.C.Hom X₂ X₄).zero := by
    rw [← huw, T.C.assoc, distTri_comp_zero T ht2, cat_comp_zero]
  have h34 : T.C.comp a₃ a₄ = (T.C.Hom X₃ (T.S.sq.obj X₁)).zero := by
    rw [← hzv]
    change T.C.comp a₃ (T.C.comp z (T.S.map v)) = _
    rw [← T.C.assoc, distTri_comp_zero T (T.tr2_rot ht2), cat_zero_comp]; rfl
  have h41 : T.C.comp a₄ (T.S.sq.map a₁) = (T.C.Hom X₄ (T.S.sq.obj X₂)).zero := by
    rw [← hzv]
    change T.C.comp (T.C.comp z (T.S.map v)) (T.S.map (T.S.map a₁)) = _
    rw [T.C.assoc]
    have hvS : T.C.comp v ((T.C.Hom (T.S.obj X₁) (T.S.obj X₂)).neg (T.S.map a₁)) =
        (T.C.Hom Y (T.S.obj X₂)).zero := distTri_comp_zero T (T.tr2_rot (T.tr2_rot ht1))
    rw [cat_comp_neg] at hvS
    have hvS0 : T.C.comp v (T.S.map a₁) = (T.C.Hom Y (T.S.obj X₂)).zero := by
      apply ab_neg_inj
      rw [hvS, ab_neg_zero]
    rw [← T.S.map_comp, hvS0, auto_map_zero, cat_comp_zero]; rfl
  refine ⟨h12, h23, h34, h41, fun W hW => ?_⟩
  have hP1 := gko_exact_pair1 T F hF ⟨h1, h2, h3, h4, Y, u, v, w, z, ht1, ht2, huw, hzv⟩ W hW
  have hP2 := gko_exact_pair1 T F hF hRot W hW
  exact ⟨hP1.1, hP1.2, hP2.2⟩

/-! ### Part 3: Direct-Summand Closure Obstruction -/

private lemma direct_summand_closed (T : TriangulatedCat) (F : T.C.Obj → Prop)
    (hF : IsClusterTilting2 T F) (A X : T.C.Obj) (hDS : IsDirectSummand T.C A X) (hX : F X) :
    F A := by
  rcases hDS with ⟨i, p, hip⟩
  apply hF.maximal A
  intro Y hY f
  have hpf : T.C.comp p f = (T.C.Hom X (T.S.obj Y)).zero := hF.orth hX hY _
  calc f = T.C.comp (T.C.id A) f := (T.C.id_comp f).symm
    _ = T.C.comp (T.C.comp i p) f := by rw [hip]
    _ = T.C.comp i (T.C.comp p f) := T.C.assoc i p f
    _ = T.C.comp i (T.C.Hom X (T.S.obj Y)).zero := by rw [hpf]
    _ = (T.C.Hom A (T.S.obj Y)).zero := cat_comp_zero T.C i

/-! ### Part 4: Characteristic-2 Sign Obstruction (`n = 3` vs. `n = 4`) -/

private lemma char2_n3_obstruction (T : TriangulatedCat) (R : T.C.Obj) (hS : T.S.obj R = R)
    (x : (T.C.Hom R R).Carrier)
    (hComm : ∀ f : (T.C.Hom R R).Carrier, T.C.comp f x = T.C.comp x f)
    (hSx : cast (congrArg (fun Y => (T.C.Hom Y Y).Carrier) hS) (T.S.map x) = x)
    (hTri : T.DistTri x x (hS.symm ▸ x)) :
    (T.C.Hom R R).add x x = (T.C.Hom R R).zero := by
  have hRot : T.DistTri x (hS.symm ▸ x) ((T.C.Hom (T.S.obj R) (T.S.obj R)).neg (T.S.map x)) :=
    T.tr2_rot hTri
  have hSq : T.C.comp x (T.C.id R) = T.C.comp (T.C.id R) x := by
    rw [T.C.comp_id, T.C.id_comp]
  rcases T.tr3 (T.C.id R) (T.C.id R) hTri hRot hSq with ⟨chi, h1, h2⟩
  rw [T.C.id_comp] at h1
  rw [T.S.map_id, T.C.comp_id, cat_comp_neg] at h2
  -- Transport chi : Hom R (S R) to c : Hom R R using hS
  have hMain : ∀ (Sobj : T.C.Obj) (hEq : Sobj = R)
      (sx : (T.C.Hom Sobj Sobj).Carrier) (chi' : (T.C.Hom R Sobj).Carrier),
      cast (congrArg (fun Y => (T.C.Hom Y Y).Carrier) hEq) sx = x →
      T.C.comp x chi' = hEq.symm ▸ x →
      hEq.symm ▸ x = (T.C.Hom R Sobj).neg (T.C.comp chi' sx) →
      (T.C.Hom R R).add x x = (T.C.Hom R R).zero := by
    intro Sobj hEq sx chi' hsx hc1 hc2
    cases hEq
    dsimp only [cast_eq] at hsx hc1 hc2
    rw [hsx] at hc2
    rw [hComm chi', hc1] at hc2
    have hadd := congrArg ((T.C.Hom R R).add x) hc2
    rw [ab_add_neg_cancel] at hadd
    exact hadd
  exact hMain (T.S.obj R) hS (T.S.map x) chi hSx h1 h2

private lemma dnr_add_zero (R : DualNumberRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma dnr_add_neg_cancel (R : DualNumberRing) (a : R.Carrier) :
    R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.neg_add_cancel]

private lemma dnr_add_left_cancel (R : DualNumberRing) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add_cancel, R.zero_add, R.zero_add] at h1
  exact h1

private lemma dnr_eq_neg_of_add_eq_zero (R : DualNumberRing) {a b : R.Carrier}
    (h : R.add a b = R.zero) : b = R.neg a := by
  apply dnr_add_left_cancel R (a := a)
  rw [h, dnr_add_neg_cancel]

private lemma dnr_neg_zero (R : DualNumberRing) : R.neg R.zero = R.zero :=
  (dnr_eq_neg_of_add_eq_zero R (R.zero_add R.zero)).symm

private lemma dnr_neg_neg (R : DualNumberRing) (a : R.Carrier) : R.neg (R.neg a) = a :=
  (dnr_eq_neg_of_add_eq_zero R (R.neg_add_cancel a)).symm

private lemma dnr_mul_zero (R : DualNumberRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply dnr_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, dnr_add_zero]

private lemma dnr_zero_mul (R : DualNumberRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, dnr_mul_zero]

private lemma dnr_mul_neg (R : DualNumberRing) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply dnr_eq_neg_of_add_eq_zero R
  rw [← R.left_distrib, dnr_add_neg_cancel, dnr_mul_zero]

private lemma dnr_neg_mul (R : DualNumberRing) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, dnr_mul_neg, R.mul_comm]

private lemma dnr_right_distrib (R : DualNumberRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma dnr_four_cycle_obstruction (R : DualNumberRing)
    (h2 : R.add R.x R.x ≠ R.zero) :
    ExactFourCycle R R.x R.x R.x R.x ∧
    ExactFourCycle R R.x R.x R.x (R.neg R.x) ∧
    ¬ HasFourCycleLift R R.x R.x R.x R.x R.x R.x R.x (R.neg R.x) R.one R.one := by
  have hAnn : ∀ r, R.mul r R.x = R.zero ↔ ∃ s, R.mul s R.x = r := fun r =>
    ⟨fun h => let ⟨b, hb⟩ := (R.ann_x r).mp h; ⟨b, hb.symm⟩,
     fun ⟨s, hs⟩ => (R.ann_x r).mpr ⟨s, hs.symm⟩⟩
  have hAnnNeg : ∀ r, R.mul r (R.neg R.x) = R.zero ↔ ∃ s, R.mul s R.x = r := fun r => by
    rw [dnr_mul_neg]
    constructor
    · intro h
      have h0 : R.mul r R.x = R.zero := by
        have h1 := congrArg R.neg h
        rw [dnr_neg_neg, dnr_neg_zero] at h1
        exact h1
      exact (hAnn r).mp h0
    · intro h
      rw [(hAnn r).mpr h, dnr_neg_zero]
  have hImNeg : ∀ r, R.mul r R.x = R.zero ↔ ∃ s, R.mul s (R.neg R.x) = r := fun r => by
    rw [hAnn r]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨R.neg s, by rw [dnr_neg_mul, dnr_mul_neg, dnr_neg_neg]⟩
    · rintro ⟨s, rfl⟩
      exact ⟨R.neg s, by rw [dnr_neg_mul, dnr_mul_neg]⟩
  refine ⟨⟨hAnn, hAnn, hAnn, hAnn⟩, ⟨hAnn, hAnn, hAnnNeg, hImNeg⟩, ?_⟩
  rintro ⟨phi₃, phi₄, _, h23, h34, h41⟩
  have hphi3_x : R.mul phi₃ R.x = R.x := by
    rw [R.one_mul, R.mul_comm] at h23
    exact h23
  have hphi4_x : R.mul phi₄ R.x = R.x := by
    rw [R.mul_comm] at h34
    rw [h34, hphi3_x]
  rw [R.mul_comm R.x R.one, R.one_mul, dnr_mul_neg, hphi4_x] at h41
  apply h2
  have hadd := congrArg (R.add R.x) h41
  rw [dnr_add_neg_cancel] at hadd
  exact hadd

/-! ### Part 5: Constructive Non-Vacuity Witnesses -/

/-! #### 5b: Dual-Number Ring `𝔽₃[x]/(x²)` -/

private inductive F3 : Type
  | z | o | t

private def f3Add : F3 → F3 → F3
  | .z, y => y
  | x, .z => x
  | .o, .o => .t
  | .o, .t => .z
  | .t, .o => .z
  | .t, .t => .o

private def f3Neg : F3 → F3
  | .z => .z
  | .o => .t
  | .t => .o

private def f3Mul : F3 → F3 → F3
  | .z, _ => .z
  | _, .z => .z
  | .o, y => y
  | x, .o => x
  | .t, .t => .o

private def f3DualRing : DualNumberRing where
  Carrier := F3 × F3
  zero := (.z, .z)
  one := (.o, .z)
  add p q := (f3Add p.1 q.1, f3Add p.2 q.2)
  neg p := (f3Neg p.1, f3Neg p.2)
  mul p q := (f3Mul p.1 q.1, f3Add (f3Mul p.1 q.2) (f3Mul p.2 q.1))
  x := (.z, .o)
  add_assoc := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  add_comm := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  zero_add := by rintro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  neg_add_cancel := by rintro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_assoc := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  mul_comm := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  one_mul := by rintro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  left_distrib := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  x_sq := rfl
  ann_x := by
    rintro ⟨a1, a2⟩
    constructor
    · intro h
      cases a1
      · exact ⟨(a2, .z), by cases a2 <;> rfl⟩
      · exact absurd (congrArg Prod.snd h) (by cases a2 <;> intro hc <;> cases hc)
      · exact absurd (congrArg Prod.snd h) (by cases a2 <;> intro hc <;> cases hc)
    · rintro ⟨⟨b1, b2⟩, h⟩
      have h1 : a1 = .z := by
        have hp := congrArg Prod.fst h
        cases b1 <;> exact hp
      subst h1; cases a2 <;> rfl

private lemma f3DualRing_two_x_ne_zero :
    f3DualRing.add f3DualRing.x f3DualRing.x ≠ f3DualRing.zero := by
  intro h
  have h1 := congrArg Prod.snd h
  cases h1

/-! #### 5a: `ℤ/2`-Graded Finite-Dimensional `𝔽₂`-Vector Spaces -/

private abbrev F2Vec (n : Nat) := Fin n → Bool

private def vecZero (n : Nat) : F2Vec n := fun _ => false
private def vecAdd {n : Nat} (u v : F2Vec n) : F2Vec n := fun i => xor (u i) (v i)

private lemma vecAdd_assoc {n : Nat} (u v w : F2Vec n) :
    vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) := by
  funext i; dsimp only [vecAdd]; cases u i <;> cases v i <;> cases w i <;> rfl

private lemma vecAdd_comm {n : Nat} (u v : F2Vec n) : vecAdd u v = vecAdd v u := by
  funext i; dsimp only [vecAdd]; cases u i <;> cases v i <;> rfl

private lemma vecZero_add {n : Nat} (u : F2Vec n) : vecAdd (vecZero n) u = u := by
  funext i; dsimp only [vecAdd, vecZero]; cases u i <;> rfl

private lemma vecAdd_self {n : Nat} (u : F2Vec n) : vecAdd u u = vecZero n := by
  funext i; dsimp only [vecAdd, vecZero]; cases u i <;> rfl

private structure F2Lin (a b : Nat) where
  toFun : F2Vec a → F2Vec b
  map_zero : toFun (vecZero a) = vecZero b
  map_add : ∀ u v, toFun (vecAdd u v) = vecAdd (toFun u) (toFun v)

private lemma f2Lin_ext {a b : Nat} {f g : F2Lin a b} (h : ∀ u, f.toFun u = g.toFun u) : f = g := by
  cases f; cases g; dsimp only at h
  have hf : _ = _ := funext h
  subst hf; rfl

private def f2LinZero (a b : Nat) : F2Lin a b where
  toFun _ := vecZero b
  map_zero := rfl
  map_add _ _ := (vecZero_add _).symm

private def f2LinAdd {a b : Nat} (f g : F2Lin a b) : F2Lin a b where
  toFun u := vecAdd (f.toFun u) (g.toFun u)
  map_zero := by rw [f.map_zero, g.map_zero, vecZero_add]
  map_add u v := by
    rw [f.map_add, g.map_add]
    funext i; dsimp only [vecAdd]
    cases f.toFun u i <;> cases f.toFun v i <;> cases g.toFun u i <;> cases g.toFun v i <;> rfl

private def f2LinId (a : Nat) : F2Lin a a where
  toFun u := u
  map_zero := rfl
  map_add _ _ := rfl

private def f2LinComp {a b c : Nat} (f : F2Lin a b) (g : F2Lin b c) : F2Lin a c where
  toFun u := g.toFun (f.toFun u)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add u v := by rw [f.map_add, g.map_add]

private def f2LinAbGrp (a b : Nat) : AbGrp where
  Carrier := F2Lin a b
  zero := f2LinZero a b
  add := f2LinAdd
  neg f := f
  add_assoc _ _ _ := f2Lin_ext fun _ => vecAdd_assoc _ _ _
  add_comm _ _ := f2Lin_ext fun _ => vecAdd_comm _ _
  zero_add _ := f2Lin_ext fun _ => vecZero_add _
  neg_add_cancel _ := f2Lin_ext fun _ => vecAdd_self _

/-- Linear subspace of `F2Vec n`. -/
private structure F2Sub (n : Nat) where
  mem : F2Vec n → Prop
  zero_mem : mem (vecZero n)
  add_mem : ∀ u v, mem u → mem v → mem (vecAdd u v)

/-- Every subspace of `F2Vec n` has a linear projection onto it and a linear isomorphism from `F2Vec d`. -/
private lemma f2Sub_split (n : Nat) (U : F2Sub n) :
    (∃ (π : F2Lin n n), (∀ u, U.mem (π.toFun u)) ∧ (∀ u, U.mem u → π.toFun u = u)) ∧
    (∃ (d : Nat) (ι : F2Lin d n) (ρ : F2Lin n d),
      (∀ x, U.mem (ι.toFun x)) ∧
      (∀ x, ρ.toFun (ι.toFun x) = x) ∧
      (∀ u, U.mem u → ι.toFun (ρ.toFun u) = u)) := by
  -- Prove by induction on n: restrict U to the hyperplane {u | u 0 = false}
  induction n with
  | zero =>
    have h0 : ∀ u : F2Vec 0, u = vecZero 0 := fun u => funext fun i => Fin.elim0 i
    refine ⟨⟨f2LinZero 0 0, fun _ => U.zero_mem, fun u _ => (h0 u).symm⟩,
            ⟨0, f2LinZero 0 0, f2LinZero 0 0, fun _ => U.zero_mem, fun x => (h0 x).symm,
             fun u _ => (h0 u).symm⟩⟩
  | succ m ih =>
    -- Subspace U₀ = {v : F2Vec m | U.mem (cons false v)}
    let cons0 : F2Vec m → F2Vec (m + 1) := fun v i =>
      Fin.cases false v i
    let tail : F2Vec (m + 1) → F2Vec m := fun u i => u i.succ
    have hcons0_zero : cons0 (vecZero m) = vecZero (m + 1) := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    have hcons0_add : ∀ u v, cons0 (vecAdd u v) = vecAdd (cons0 u) (cons0 v) := by
      intro u v; funext i; refine Fin.cases rfl (fun _ => rfl) i
    have htail_zero : tail (vecZero (m + 1)) = vecZero m := rfl
    have htail_add : ∀ u v, tail (vecAdd u v) = vecAdd (tail u) (tail v) := fun _ _ => rfl
    let U0 : F2Sub m :=
      { mem := fun v => U.mem (cons0 v)
        zero_mem := hcons0_zero ▸ U.zero_mem
        add_mem := fun u v hu hv => hcons0_add u v ▸ U.add_mem _ _ hu hv }
    rcases ih U0 with ⟨⟨π0, hπ0_mem, hπ0_id⟩, ⟨d0, ι0, ρ0, hι0_mem, hρι0, hιρ0⟩⟩
    by_cases hExt : ∃ w : F2Vec (m + 1), U.mem w ∧ w 0 = true
    · rcases hExt with ⟨w, hw_mem, hw0⟩
      let strip : F2Vec (m + 1) → F2Vec m := fun u =>
        cond (u 0) (tail (vecAdd u w)) (tail u)
      have hstrip_zero : strip (vecZero (m + 1)) = vecZero m := rfl
      have hstrip_add : ∀ u v, strip (vecAdd u v) = vecAdd (strip u) (strip v) := by
        intro u v
        dsimp only [strip, vecAdd, tail]
        funext i
        cases u 0 <;> cases v 0 <;>
          simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, cond, vecAdd] <;>
          cases u i.succ <;> cases v i.succ <;> cases w i.succ <;> rfl
      have hdecomp : ∀ u, u = vecAdd (cond (u 0) w (vecZero (m + 1))) (cons0 (strip u)) := by
        intro u; funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · dsimp only [vecAdd, vecZero, cons0]
          cases u 0 <;> simp only [cond, hw0] <;> rfl
        · dsimp only [vecAdd, vecZero, cons0, strip, tail]
          cases u 0
          · simp only [cond, Fin.cases_succ]; cases u j.succ <;> rfl
          · simp only [cond, Fin.cases_succ]; cases u j.succ <;> cases w j.succ <;> rfl
      have hstrip_mem : ∀ u, U.mem u → U0.mem (strip u) := by
        intro u hu
        dsimp only [U0]
        have h1 : cons0 (strip u) = vecAdd u (cond (u 0) w (vecZero (m + 1))) := by
          have h2 := congrArg (fun z => vecAdd z (cond (u 0) w (vecZero (m + 1)))) (hdecomp u)
          rw [vecAdd_comm (cond (u 0) w (vecZero (m + 1))) (cons0 (strip u)),
              vecAdd_assoc, vecAdd_self, vecAdd_comm (cons0 (strip u)), vecZero_add] at h2
          exact h2.symm
        rw [h1]
        cases u 0
        · dsimp only [cond]; exact U.add_mem _ _ hu U.zero_mem
        · dsimp only [cond]; exact U.add_mem _ _ hu hw_mem
      let π : F2Lin (m + 1) (m + 1) :=
        { toFun := fun u => vecAdd (cond (u 0) w (vecZero (m + 1))) (cons0 (π0.toFun (strip u)))
          map_zero := by rw [hstrip_zero, π0.map_zero, hcons0_zero]; rfl
          map_add := fun u v => by
            rw [hstrip_add, π0.map_add, hcons0_add]
            funext i; dsimp only [vecAdd]
            cases u 0 <;> cases v 0 <;>
              simp only [Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.not_false, Bool.not_true, cond, vecZero] <;>
              cases w i <;> cases cons0 (π0.toFun (strip u)) i <;> cases cons0 (π0.toFun (strip v)) i <;> rfl }
      let ι : F2Lin (d0 + 1) (m + 1) :=
        { toFun := fun x => vecAdd (cond (x 0) w (vecZero (m + 1))) (cons0 (ι0.toFun (fun j => x j.succ)))
          map_zero := by
            have hz : (fun j : Fin d0 => vecZero (d0 + 1) j.succ) = vecZero d0 := rfl
            rw [hz, ι0.map_zero, hcons0_zero]; rfl
          map_add := fun x y => by
            have ha : (fun j : Fin d0 => vecAdd x y j.succ) = vecAdd (fun j => x j.succ) (fun j => y j.succ) := rfl
            rw [ha, ι0.map_add, hcons0_add]
            funext i; dsimp only [vecAdd]
            cases x 0 <;> cases y 0 <;>
              simp only [Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.not_false, Bool.not_true, cond, vecZero] <;>
              cases w i <;> cases cons0 (ι0.toFun (fun j => x j.succ)) i <;> cases cons0 (ι0.toFun (fun j => y j.succ)) i <;> rfl }
      let ρ : F2Lin (m + 1) (d0 + 1) :=
        { toFun := fun u i => Fin.cases (u 0) (ρ0.toFun (strip u)) i
          map_zero := by
            funext i; refine Fin.cases rfl (fun j => ?_) i
            dsimp only [vecZero]; rw [hstrip_zero, ρ0.map_zero]; rfl
          map_add := fun u v => by
            funext i; refine Fin.cases rfl (fun j => ?_) i
            dsimp only [vecAdd]; rw [hstrip_add, ρ0.map_add]; rfl }
      refine ⟨⟨π, ?_, ?_⟩, ⟨d0 + 1, ι, ρ, ?_, ?_, ?_⟩⟩
      · intro u
        apply U.add_mem
        · cases u 0
          · exact U.zero_mem
          · exact hw_mem
        · exact hπ0_mem (strip u)
      · intro u hu
        dsimp only [π]
        rw [hπ0_id (strip u) (hstrip_mem u hu)]
        exact (hdecomp u).symm
      · intro x
        apply U.add_mem
        · cases x 0
          · exact U.zero_mem
          · exact hw_mem
        · exact hι0_mem _
      · intro x
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · dsimp only [ρ, ι, vecAdd, vecZero, cons0]
          cases x 0 <;> simp only [Fin.cases_zero, cond, hw0] <;> rfl
        · dsimp only [ρ, ι]
          rw [Fin.cases_succ]
          have hst : strip (vecAdd (cond (x 0) w (vecZero (m + 1))) (cons0 (ι0.toFun (fun j => x j.succ)))) =
              ι0.toFun (fun j => x j.succ) := by
            funext k; dsimp only [strip, vecAdd, vecZero, cons0, tail]
            cases x 0
            · simp only [cond, Fin.cases_zero, Fin.cases_succ, vecZero, Bool.false_xor]
            · simp only [cond, Fin.cases_zero, Fin.cases_succ, hw0, Bool.xor_false]
              cases w k.succ <;> cases ι0.toFun (fun j => x j.succ) k <;> rfl
          rw [hst, hρι0]
      · intro u hu
        dsimp only [ι, ρ]
        have htail_r : (fun j : Fin d0 => Fin.cases (u 0) (ρ0.toFun (strip u)) j.succ) = ρ0.toFun (strip u) := rfl
        rw [htail_r, hιρ0 (strip u) (hstrip_mem u hu)]
        exact (hdecomp u).symm
    · -- No w ∈ U has w 0 = true, so every u ∈ U has u 0 = false
      have hu0_false : ∀ u, U.mem u → u 0 = false := by
        intro u hu
        cases h0 : u 0
        · rfl
        · exact absurd ⟨u, hu, h0⟩ hExt
      have hcons_tail : ∀ u, u 0 = false → cons0 (tail u) = u := by
        intro u h0; funext i; refine Fin.cases h0.symm (fun _ => rfl) i
      let π : F2Lin (m + 1) (m + 1) :=
        { toFun := fun u => cons0 (π0.toFun (tail u))
          map_zero := by rw [htail_zero, π0.map_zero, hcons0_zero]
          map_add := fun u v => by rw [htail_add, π0.map_add, hcons0_add] }
      let ι : F2Lin d0 (m + 1) :=
        { toFun := fun x => cons0 (ι0.toFun x)
          map_zero := by rw [ι0.map_zero, hcons0_zero]
          map_add := fun x y => by rw [ι0.map_add, hcons0_add] }
      let ρ : F2Lin (m + 1) d0 :=
        { toFun := fun u => ρ0.toFun (tail u)
          map_zero := by rw [htail_zero, ρ0.map_zero]
          map_add := fun u v => by rw [htail_add, ρ0.map_add] }
      refine ⟨⟨π, fun u => hπ0_mem (tail u), fun u hu => ?_⟩,
              ⟨d0, ι, ρ, fun x => hι0_mem x, fun x => hρι0 x, fun u hu => ?_⟩⟩
      · dsimp only [π]
        have hU0 : U0.mem (tail u) := by
          dsimp only [U0]; rw [hcons_tail u (hu0_false u hu)]; exact hu
        rw [hπ0_id (tail u) hU0, hcons_tail u (hu0_false u hu)]
      · dsimp only [ι, ρ]
        have hU0 : U0.mem (tail u) := by
          dsimp only [U0]; rw [hcons_tail u (hu0_false u hu)]; exact hu
        rw [hιρ0 (tail u) hU0, hcons_tail u (hu0_false u hu)]

private def sumVec {m : Nat} : ∀ (k : Nat), (Fin k → Bool) → (Fin k → F2Vec m) → F2Vec m
  | 0, _, _ => vecZero m
  | k + 1, c, v => vecAdd (cond (c 0) (v 0) (vecZero m))
      (sumVec k (fun i => c i.succ) (fun i => v i.succ))

/-- Every linear map `f : F2Lin a b` admits a linear section on its image. -/
private lemma f2Lin_section {a b : Nat} (f : F2Lin a b) :
    ∃ s : F2Lin b a, ∀ x, f.toFun (s.toFun (f.toFun x)) = f.toFun x := by
  let imF : F2Sub b :=
    { mem := fun y => ∃ x, f.toFun x = y
      zero_mem := ⟨vecZero a, f.map_zero⟩
      add_mem := fun _ _ ⟨x1, h1⟩ ⟨x2, h2⟩ => ⟨vecAdd x1 x2, by rw [f.map_add, h1, h2]⟩ }
  rcases f2Sub_split b imF with ⟨_, ⟨d, ι, ρ, hι_mem, _, hιρ⟩⟩
  let basis (i : Fin d) : F2Vec d := fun j => if j = i then true else false
  let pre (i : Fin d) : F2Vec a := Classical.choose (hι_mem (basis i))
  have hpre : ∀ i, f.toFun (pre i) = ι.toFun (basis i) :=
    fun i => Classical.choose_spec (hι_mem (basis i))
  have hsum_zero : ∀ k (v : Fin k → F2Vec a), sumVec k (vecZero k) v = vecZero a := by
    intro k v; induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only [sumVec]
      change vecAdd (vecZero a) (sumVec k (vecZero k) (fun i => v i.succ)) = vecZero a
      rw [ih (fun i => v i.succ), vecZero_add]
  have hsum_add : ∀ k (c1 c2 : F2Vec k) (v : Fin k → F2Vec a),
      sumVec k (vecAdd c1 c2) v = vecAdd (sumVec k c1 v) (sumVec k c2 v) := by
    intro k c1 c2 v; induction k with
    | zero => exact (vecZero_add _).symm
    | succ k ih =>
      dsimp only [sumVec]
      have ha : (fun i : Fin k => vecAdd c1 c2 i.succ) = vecAdd (fun i => c1 i.succ) (fun i => c2 i.succ) := rfl
      rw [ha, ih]
      funext j; dsimp only [vecAdd]
      cases c1 0 <;> cases c2 0 <;>
        simp only [Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.not_false, Bool.not_true, cond, vecZero] <;>
        cases v 0 j <;> cases sumVec k (fun i => c1 i.succ) (fun i => v i.succ) j <;>
        cases sumVec k (fun i => c2 i.succ) (fun i => v i.succ) j <;> rfl
  have hsum_map : ∀ k (c : F2Vec k) (v : Fin k → F2Vec a),
      f.toFun (sumVec k c v) = sumVec k c (fun i => f.toFun (v i)) := by
    intro k c v; induction k with
    | zero => exact f.map_zero
    | succ k ih =>
      dsimp only [sumVec]
      rw [f.map_add, ih]
      cases c 0
      · dsimp only [cond]; rw [f.map_zero]
      · rfl
  have hsum_basis : ∀ k (c : F2Vec k) (g : F2Lin k b),
      sumVec k c (fun i => g.toFun (fun j => if j = i then true else false)) = g.toFun c := by
    intro k c g; induction k with
    | zero =>
      have hc : c = vecZero 0 := funext fun i => Fin.elim0 i
      rw [hc, g.map_zero]; rfl
    | succ k ih =>
      dsimp only [sumVec]
      let g' : F2Lin k b :=
        { toFun := fun v => g.toFun (fun i => Fin.cases false v i)
          map_zero := by
            have hz : (fun i : Fin (k + 1) => Fin.cases false (vecZero k) i) = vecZero (k + 1) := by
              funext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [hz, g.map_zero]
          map_add := fun u v => by
            have ha : (fun i : Fin (k + 1) => Fin.cases false (vecAdd u v) i) =
                vecAdd (fun i => Fin.cases false u i) (fun i => Fin.cases false v i) := by
              funext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [ha, g.map_add] }
      have hterm : (fun i : Fin k => g.toFun (fun j => if j = i.succ then true else false)) =
          (fun i : Fin k => g'.toFun (fun j => if j = i then true else false)) := by
        funext i; dsimp only [g']
        congr 1; funext j; refine Fin.cases rfl (fun m => ?_) j
        by_cases h : m = i
        · subst h; simp only [Fin.cases_succ, ↓reduceIte]
        · have h' : m.succ ≠ i.succ := fun heq => h (Fin.succ_inj.mp heq)
          simp only [Fin.cases_succ, h, h', ↓reduceIte]
      rw [hterm, ih (fun i => c i.succ) g']
      dsimp only [g']
      have hsplit : c = vecAdd (cond (c 0) (fun j => if j = 0 then true else false) (vecZero (k + 1)))
          (fun i => Fin.cases false (fun m => c m.succ) i) := by
        funext i; refine Fin.cases ?_ (fun m => ?_) i
        · dsimp only [vecAdd, vecZero]; cases c 0 <;> rfl
        · dsimp only [vecAdd]
          have hne : m.succ ≠ 0 := Fin.succ_ne_zero m
          cases c 0
          · change c m.succ = xor false (c m.succ); cases c m.succ <;> rfl
          · change c m.succ = xor (if m.succ = 0 then true else false) (c m.succ)
            simp only [hne, ↓reduceIte, Bool.false_xor]
      have hgs := congrArg g.toFun hsplit
      rw [g.map_add] at hgs
      rw [hgs]
      cases c 0
      · dsimp only [cond]; rw [g.map_zero]
      · rfl
  let g : F2Lin d a :=
    { toFun := fun c => sumVec d c pre
      map_zero := hsum_zero d pre
      map_add := fun c1 c2 => hsum_add d c1 c2 pre }
  refine ⟨f2LinComp ρ g, fun x => ?_⟩
  dsimp only [f2LinComp, g]
  rw [hsum_map]
  have h1 : (fun i => f.toFun (pre i)) = (fun i => ι.toFun (basis i)) := funext hpre
  rw [h1, hsum_basis d (ρ.toFun (f.toFun x)) ι, hιρ (f.toFun x) ⟨x, rfl⟩]

/-- Exactness of `F2Lin` pair: `ker g = im f`. -/
private def F2Exact {a b c : Nat} (f : F2Lin a b) (g : F2Lin b c) : Prop :=
  ∀ y, g.toFun y = vecZero c ↔ ∃ x, f.toFun x = y

/-- `ℤ/2`-graded `𝔽₂`-vector spaces category. -/
private def z2VectCat : AddCat where
  Obj := Nat × Nat
  Hom X Y :=
    { Carrier := F2Lin X.1 Y.1 × F2Lin X.2 Y.2
      zero := (f2LinZero X.1 Y.1, f2LinZero X.2 Y.2)
      add f g := (f2LinAdd f.1 g.1, f2LinAdd f.2 g.2)
      neg f := f
      add_assoc f g h := Prod.ext ((f2LinAbGrp _ _).add_assoc _ _ _) ((f2LinAbGrp _ _).add_assoc _ _ _)
      add_comm f g := Prod.ext ((f2LinAbGrp _ _).add_comm _ _) ((f2LinAbGrp _ _).add_comm _ _)
      zero_add f := Prod.ext ((f2LinAbGrp _ _).zero_add _) ((f2LinAbGrp _ _).zero_add _)
      neg_add_cancel f := Prod.ext ((f2LinAbGrp _ _).neg_add_cancel _) ((f2LinAbGrp _ _).neg_add_cancel _) }
  id X := (f2LinId X.1, f2LinId X.2)
  comp f g := (f2LinComp f.1 g.1, f2LinComp f.2 g.2)
  id_comp f := Prod.ext (f2Lin_ext fun _ => rfl) (f2Lin_ext fun _ => rfl)
  comp_id f := Prod.ext (f2Lin_ext fun _ => rfl) (f2Lin_ext fun _ => rfl)
  assoc f g h := Prod.ext (f2Lin_ext fun _ => rfl) (f2Lin_ext fun _ => rfl)
  comp_add_left f1 f2 g := Prod.ext (f2Lin_ext fun u => g.1.map_add _ _) (f2Lin_ext fun u => g.2.map_add _ _)
  comp_add_right f g1 g2 := Prod.ext (f2Lin_ext fun _ => rfl) (f2Lin_ext fun _ => rfl)
  zeroObj := (0, 0)
  hom_from_zero f := Prod.ext (f2Lin_ext fun u => by
    have hu : u = vecZero 0 := funext fun i => Fin.elim0 i
    rw [hu, f.1.map_zero]; rfl) (f2Lin_ext fun u => by
    have hu : u = vecZero 0 := funext fun i => Fin.elim0 i
    rw [hu, f.2.map_zero]; rfl)
  hom_to_zero f := Prod.ext (f2Lin_ext fun u => funext fun i => Fin.elim0 i)
    (f2Lin_ext fun u => funext fun i => Fin.elim0 i)

private def z2Shift : AddAuto z2VectCat where
  obj X := (X.2, X.1)
  invObj X := (X.2, X.1)
  obj_invObj _ := rfl
  invObj_obj _ := rfl
  map f := (f.2, f.1)
  invMap f := (f.2, f.1)
  map_invMap _ := rfl
  invMap_map _ := rfl
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl

private def z2DistTri {X Y Z : Nat × Nat}
    (f : (z2VectCat.Hom X Y).Carrier)
    (g : (z2VectCat.Hom Y Z).Carrier)
    (h : (z2VectCat.Hom Z (z2Shift.obj X)).Carrier) : Prop :=
  F2Exact f.1 g.1 ∧ F2Exact g.1 h.1 ∧ F2Exact h.1 f.2 ∧
  F2Exact f.2 g.2 ∧ F2Exact g.2 h.2 ∧ F2Exact h.2 f.1

/-- Construct cone component `(c, g, h)` for a single-degree pair `(f₀ : a₀ → b₀, f₁ : a₁ → b₁)`. -/
private lemma f2Cone_single {a₀ b₀ a₁ b₁ : Nat} (f₀ : F2Lin a₀ b₀) (f₁ : F2Lin a₁ b₁) :
    ∃ (z₀ : Nat) (g₀ : F2Lin b₀ z₀) (h₀ : F2Lin z₀ a₁),
      F2Exact f₀ g₀ ∧ F2Exact g₀ h₀ ∧ F2Exact h₀ f₁ := by
  let imF₀ : F2Sub b₀ :=
    { mem := fun y => ∃ x, f₀.toFun x = y
      zero_mem := ⟨vecZero a₀, f₀.map_zero⟩
      add_mem := fun _ _ ⟨x1, h1⟩ ⟨x2, h2⟩ => ⟨vecAdd x1 x2, by rw [f₀.map_add, h1, h2]⟩ }
  rcases f2Sub_split b₀ imF₀ with ⟨⟨πI, hπI_mem, hπI_id⟩, _⟩
  let kerπ : F2Sub b₀ :=
    { mem := fun y => πI.toFun y = vecZero b₀
      zero_mem := πI.map_zero
      add_mem := fun u v hu hv => by rw [πI.map_add, hu, hv, vecZero_add] }
  rcases f2Sub_split b₀ kerπ with ⟨_, ⟨c, ιC, ρC, hιC_mem, hρCιC, hιCρC⟩⟩
  let kerF₁ : F2Sub a₁ :=
    { mem := fun x => f₁.toFun x = vecZero b₁
      zero_mem := f₁.map_zero
      add_mem := fun u v hu hv => by rw [f₁.map_add, hu, hv, vecZero_add] }
  rcases f2Sub_split a₁ kerF₁ with ⟨_, ⟨k, ιK, ρK, hιK_mem, hρKιK, hιKρK⟩⟩
  -- z₀ = c + k
  let g₀ : F2Lin b₀ (c + k) :=
    { toFun := fun y => Fin.addCases (ρC.toFun (vecAdd y (πI.toFun y))) (vecZero k)
      map_zero := by
        funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp only [Fin.addCases_left, πI.map_zero, vecZero_add, ρC.map_zero]; rfl
        · simp only [Fin.addCases_right]; rfl
      map_add := fun u v => by
        funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp only [Fin.addCases_left, vecAdd, πI.map_add]
          have h1 : vecAdd (vecAdd u v) (vecAdd (πI.toFun u) (πI.toFun v)) =
              vecAdd (vecAdd u (πI.toFun u)) (vecAdd v (πI.toFun v)) := by
            funext m; dsimp only [vecAdd]
            cases u m <;> cases v m <;> cases πI.toFun u m <;> cases πI.toFun v m <;> rfl
          change ρC.toFun (vecAdd (vecAdd u v) (vecAdd (πI.toFun u) (πI.toFun v))) j =
            xor (ρC.toFun (vecAdd u (πI.toFun u)) j) (ρC.toFun (vecAdd v (πI.toFun v)) j)
          rw [h1, ρC.map_add]; rfl
        · simp only [Fin.addCases_right, vecAdd, vecZero]; rfl }
  let h₀ : F2Lin (c + k) a₁ :=
    { toFun := fun z => ιK.toFun (fun j => z (Fin.natAdd c j))
      map_zero := by
        have hz : (fun j : Fin k => vecZero (c + k) (Fin.natAdd c j)) = vecZero k := rfl
        rw [hz, ιK.map_zero]
      map_add := fun u v => by
        have ha : (fun j : Fin k => vecAdd u v (Fin.natAdd c j)) =
            vecAdd (fun j => u (Fin.natAdd c j)) (fun j => v (Fin.natAdd c j)) := rfl
        rw [ha, ιK.map_add] }
  refine ⟨c + k, g₀, h₀, ?_, ?_, ?_⟩
  · intro y
    constructor
    · intro hg
      have hρ0 : ρC.toFun (vecAdd y (πI.toFun y)) = vecZero c := by
        funext j
        have hj := congrFun hg (Fin.castAdd k j)
        dsimp only [g₀, vecZero] at hj
        rw [Fin.addCases_left] at hj
        exact hj
      have hker : kerπ.mem (vecAdd y (πI.toFun y)) := by
        dsimp only [kerπ]
        rw [πI.map_add, hπI_id (πI.toFun y) (hπI_mem y), vecAdd_self]
      have hyπ : vecAdd y (πI.toFun y) = vecZero b₀ := by
        rw [← hιCρC _ hker, hρ0, ιC.map_zero]
      have hy : y = πI.toFun y := by
        have h1 := congrArg (vecAdd y) hyπ
        rw [← vecAdd_assoc, vecAdd_self, vecZero_add, vecAdd_comm, vecZero_add] at h1
        exact h1.symm
      rw [hy]
      exact hπI_mem y
    · rintro ⟨x, rfl⟩
      funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · dsimp only [g₀, vecZero]; rw [Fin.addCases_left, hπI_id _ ⟨x, rfl⟩, vecAdd_self, ρC.map_zero]; rfl
      · dsimp only [g₀, vecZero]; rw [Fin.addCases_right]; rfl
  · intro z
    constructor
    · intro hh
      have hz2 : (fun j : Fin k => z (Fin.natAdd c j)) = vecZero k := by
        have h1 := congrArg ρK.toFun hh
        rw [hρKιK, ρK.map_zero] at h1
        exact h1
      let v : F2Vec c := fun j => z (Fin.castAdd k j)
      refine ⟨ιC.toFun v, ?_⟩
      funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · dsimp only [g₀]; rw [Fin.addCases_left]
        have hπ0 : πI.toFun (ιC.toFun v) = vecZero b₀ := hιC_mem v
        rw [hπ0, vecAdd_comm, vecZero_add, hρCιC]
      · dsimp only [g₀]; rw [Fin.addCases_right]
        exact (congrFun hz2 j).symm
    · rintro ⟨y, rfl⟩
      dsimp only [h₀, g₀]
      have hz : (fun j : Fin k => Fin.addCases (ρC.toFun (vecAdd y (πI.toFun y))) (vecZero k) (Fin.natAdd c j)) = vecZero k := by
        funext j; rw [Fin.addCases_right]
      rw [hz, ιK.map_zero]
  · intro x
    constructor
    · intro hf
      exact ⟨Fin.addCases (vecZero c) (ρK.toFun x), by
        dsimp only [h₀]
        have hz : (fun j : Fin k => Fin.addCases (vecZero c) (ρK.toFun x) (Fin.natAdd c j)) = ρK.toFun x := by
          funext j; rw [Fin.addCases_right]
        rw [hz, hιKρK x hf]⟩
    · rintro ⟨z, rfl⟩
      exact hιK_mem _

/-- Single-degree TR3 lift for exact `𝔽₂`-linear sequences. -/
private lemma f2Tr3_single {x y z x1 y1 x' y' z' x1' y1' : Nat}
    {f : F2Lin x y} {g : F2Lin y z} {h : F2Lin z x1} {f1 : F2Lin x1 y1}
    {f' : F2Lin x' y'} {g' : F2Lin y' z'} {h' : F2Lin z' x1'} {f1' : F2Lin x1' y1'}
    (phi : F2Lin x x') (psi : F2Lin y y') (phi1 : F2Lin x1 x1') (psi1 : F2Lin y1 y1')
    (heg : F2Exact f g) (heh : F2Exact g h) (hef1 : F2Exact h f1)
    (heg' : F2Exact f' g') (heh' : F2Exact g' h') (hef1' : F2Exact h' f1')
    (hsq : f2LinComp f psi = f2LinComp phi f')
    (hsq1 : f2LinComp f1 psi1 = f2LinComp phi1 f1') :
    ∃ chi : F2Lin z z',
      f2LinComp g chi = f2LinComp psi g' ∧ f2LinComp h phi1 = f2LinComp chi h' := by
  let imG : F2Sub z :=
    { mem := fun u => ∃ v, g.toFun v = u
      zero_mem := ⟨vecZero y, g.map_zero⟩
      add_mem := fun _ _ ⟨v1, h1⟩ ⟨v2, h2⟩ => ⟨vecAdd v1 v2, by rw [g.map_add, h1, h2]⟩ }
  rcases f2Sub_split z imG with ⟨⟨πG, hπG_mem, hπG_id⟩, _⟩
  rcases f2Lin_section g with ⟨sg, hsg⟩
  rcases f2Lin_section h' with ⟨sh', hsh'⟩
  -- chi(u) = g'(psi(sg(πG(u)))) + sh'(phi1(h(u + πG(u))))
  let chi : F2Lin z z' :=
    { toFun := fun u => vecAdd (g'.toFun (psi.toFun (sg.toFun (πG.toFun u))))
        (sh'.toFun (phi1.toFun (h.toFun (vecAdd u (πG.toFun u)))))
      map_zero := by
        rw [πG.map_zero, sg.map_zero, psi.map_zero, g'.map_zero, vecZero_add, vecZero_add, h.map_zero, phi1.map_zero, sh'.map_zero]
      map_add := fun u v => by
        rw [πG.map_add, sg.map_add, psi.map_add, g'.map_add]
        have ha : vecAdd (vecAdd u v) (vecAdd (πG.toFun u) (πG.toFun v)) =
            vecAdd (vecAdd u (πG.toFun u)) (vecAdd v (πG.toFun v)) := by
          funext i; dsimp only [vecAdd]
          cases u i <;> cases v i <;> cases πG.toFun u i <;> cases πG.toFun v i <;> rfl
        rw [ha, h.map_add, phi1.map_add, sh'.map_add]
        funext i; dsimp only [vecAdd]
        cases g'.toFun (psi.toFun (sg.toFun (πG.toFun u))) i <;>
        cases g'.toFun (psi.toFun (sg.toFun (πG.toFun v))) i <;>
        cases sh'.toFun (phi1.toFun (h.toFun (vecAdd u (πG.toFun u)))) i <;>
        cases sh'.toFun (phi1.toFun (h.toFun (vecAdd v (πG.toFun v)))) i <;> rfl }
  refine ⟨chi, f2Lin_ext fun v => ?_, f2Lin_ext fun u => ?_⟩
  · dsimp only [f2LinComp, chi]
    rw [hπG_id _ ⟨v, rfl⟩, vecAdd_self, h.map_zero, phi1.map_zero, sh'.map_zero, vecAdd_comm, vecZero_add]
    have hdiff : g.toFun (vecAdd (sg.toFun (g.toFun v)) v) = vecZero z := by
      rw [g.map_add, hsg, vecAdd_self]
    rcases (heg _).mp hdiff with ⟨a, ha⟩
    have hgp : g'.toFun (psi.toFun (vecAdd (sg.toFun (g.toFun v)) v)) = vecZero z' := by
      rw [← ha]
      have h1 : psi.toFun (f.toFun a) = f'.toFun (phi.toFun a) :=
        congrFun (congrArg F2Lin.toFun hsq) a
      rw [h1]
      exact (heg' _).mpr ⟨phi.toFun a, rfl⟩
    rw [psi.map_add, g'.map_add] at hgp
    have h2 := congrArg (vecAdd (g'.toFun (psi.toFun v))) hgp
    rw [vecAdd_comm (g'.toFun (psi.toFun (sg.toFun (g.toFun v)))), ← vecAdd_assoc, vecAdd_self, vecZero_add, vecAdd_comm, vecZero_add] at h2
    exact h2
  · dsimp only [f2LinComp, chi]
    rw [h'.map_add, (heh' _).mpr ⟨_, rfl⟩, vecZero_add]
    have hπh : h.toFun (πG.toFun u) = vecZero x1 := (heh _).mpr (hπG_mem u)
    rw [h.map_add, hπh, vecAdd_comm, vecZero_add]
    have hf1_0 : f1'.toFun (phi1.toFun (h.toFun u)) = vecZero y1' := by
      have h1 : f1'.toFun (phi1.toFun (h.toFun u)) = psi1.toFun (f1.toFun (h.toFun u)) :=
        (congrFun (congrArg F2Lin.toFun hsq1) (h.toFun u)).symm
      rw [h1, (hef1 _).mpr ⟨u, rfl⟩, psi1.map_zero]
    rcases (hef1' _).mp hf1_0 with ⟨w', hw'⟩
    rw [← hw', hsh']

private lemma f2Tr4_pair {x y z u v w x1 y1 z1 : Nat}
    {f : F2Lin x y} {g : F2Lin y z}
    {u1 : F2Lin y u} {v1 : F2Lin u x1}
    {u2 : F2Lin z v} {v2 : F2Lin v x1}
    {u3 : F2Lin z w} {v3 : F2Lin w y1}
    {f1 : F2Lin x1 y1} {g1 : F2Lin y1 z1}
    (hfu1 : F2Exact f u1) (hu1v1 : F2Exact u1 v1) (hv1f1 : F2Exact v1 f1)
    (hfgu2 : F2Exact (f2LinComp f g) u2) (hu2v2 : F2Exact u2 v2)
    (hv2fg1 : F2Exact v2 (f2LinComp f1 g1))
    (hgu3 : F2Exact g u3) (hu3v3 : F2Exact u3 v3) (hv3g1 : F2Exact v3 g1) :
    ∃ (p : F2Lin u v) (q : F2Lin v w),
      F2Exact p q ∧
      f2LinComp u1 p = f2LinComp g u2 ∧
      f2LinComp p v2 = v1 ∧
      f2LinComp u2 q = u3 ∧
      f2LinComp q v3 = f2LinComp v2 f1 := by
  let imU1 : F2Sub u :=
    { mem := fun a => ∃ b, u1.toFun b = a
      zero_mem := ⟨vecZero y, u1.map_zero⟩
      add_mem := fun _ _ ⟨b1, h1⟩ ⟨b2, h2⟩ => ⟨vecAdd b1 b2, by rw [u1.map_add, h1, h2]⟩ }
  rcases f2Sub_split u imU1 with ⟨⟨π1, hπ1_mem, hπ1_id⟩, _⟩
  rcases f2Lin_section u1 with ⟨s1, hs1⟩
  rcases f2Lin_section v2 with ⟨sv2, hsv2⟩
  let imU2 : F2Sub v :=
    { mem := fun a => ∃ b, u2.toFun b = a
      zero_mem := ⟨vecZero z, u2.map_zero⟩
      add_mem := fun _ _ ⟨b1, h1⟩ ⟨b2, h2⟩ => ⟨vecAdd b1 b2, by rw [u2.map_add, h1, h2]⟩ }
  rcases f2Sub_split v imU2 with ⟨⟨π2, hπ2_mem, hπ2_id⟩, _⟩
  rcases f2Lin_section u2 with ⟨s2, hs2⟩
  rcases f2Lin_section v3 with ⟨sv3, hsv3⟩
  let q : F2Lin v w :=
    { toFun := fun a => vecAdd (u3.toFun (s2.toFun (π2.toFun a)))
        (sv3.toFun (f1.toFun (v2.toFun (vecAdd a (π2.toFun a)))))
      map_zero := by
        rw [π2.map_zero, s2.map_zero, u3.map_zero, vecZero_add, vecZero_add, v2.map_zero, f1.map_zero, sv3.map_zero]
      map_add := fun a b => by
        rw [π2.map_add, s2.map_add, u3.map_add]
        have ha : vecAdd (vecAdd a b) (vecAdd (π2.toFun a) (π2.toFun b)) =
            vecAdd (vecAdd a (π2.toFun a)) (vecAdd b (π2.toFun b)) := by
          funext i; dsimp only [vecAdd]
          cases a i <;> cases b i <;> cases π2.toFun a i <;> cases π2.toFun b i <;> rfl
        rw [ha, v2.map_add, f1.map_add, sv3.map_add]
        funext i; dsimp only [vecAdd]
        cases u3.toFun (s2.toFun (π2.toFun a)) i <;>
        cases u3.toFun (s2.toFun (π2.toFun b)) i <;>
        cases sv3.toFun (f1.toFun (v2.toFun (vecAdd a (π2.toFun a)))) i <;>
        cases sv3.toFun (f1.toFun (v2.toFun (vecAdd b (π2.toFun b)))) i <;> rfl }
  have hq1 : f2LinComp u2 q = u3 := f2Lin_ext fun b => by
    dsimp only [f2LinComp, q]
    rw [hπ2_id _ ⟨b, rfl⟩, vecAdd_self, v2.map_zero, f1.map_zero, sv3.map_zero, vecAdd_comm, vecZero_add]
    have hdiff : u2.toFun (vecAdd (s2.toFun (u2.toFun b)) b) = vecZero v := by
      rw [u2.map_add, hs2, vecAdd_self]
    rcases (hfgu2 _).mp hdiff with ⟨a, ha⟩
    have h0 : u3.toFun (vecAdd (s2.toFun (u2.toFun b)) b) = vecZero w := by
      rw [← ha]; exact (hgu3 _).mpr ⟨f.toFun a, rfl⟩
    rw [u3.map_add] at h0
    have h2 := congrArg (vecAdd (u3.toFun b)) h0
    rw [vecAdd_comm (u3.toFun (s2.toFun (u2.toFun b))), ← vecAdd_assoc, vecAdd_self, vecZero_add, vecAdd_comm, vecZero_add] at h2
    exact h2
  have hq2 : f2LinComp q v3 = f2LinComp v2 f1 := f2Lin_ext fun a => by
    dsimp only [f2LinComp, q]
    rw [v3.map_add, (hu3v3 _).mpr ⟨_, rfl⟩, vecZero_add]
    have hπv : v2.toFun (π2.toFun a) = vecZero x1 := (hu2v2 _).mpr (hπ2_mem a)
    rw [v2.map_add, hπv, vecAdd_comm, vecZero_add]
    have hg0 : g1.toFun (f1.toFun (v2.toFun a)) = vecZero z1 := (hv2fg1 _).mpr ⟨a, rfl⟩
    rcases (hv3g1 _).mp hg0 with ⟨b, hb⟩
    rw [← hb, hsv3]
  let sv2' : F2Lin x1 v := f2LinAdd sv2 (f2LinComp sv2 π2)
  have hsv2' : ∀ a, v2.toFun (sv2'.toFun (v2.toFun a)) = v2.toFun a := fun a => by
    dsimp only [sv2', f2LinAdd, f2LinComp]
    rw [v2.map_add, hsv2, (hu2v2 _).mpr (hπ2_mem _), vecAdd_comm, vecZero_add]
  have hπ2_sv2' : ∀ t, π2.toFun (sv2'.toFun t) = vecZero v := fun t => by
    dsimp only [sv2', f2LinAdd, f2LinComp]
    rw [π2.map_add, hπ2_id _ (hπ2_mem _), vecAdd_self]
  let p' : F2Lin u v :=
    { toFun := fun a => vecAdd (u2.toFun (g.toFun (s1.toFun (π1.toFun a))))
        (sv2'.toFun (v1.toFun (vecAdd a (π1.toFun a))))
      map_zero := by
        rw [π1.map_zero, s1.map_zero, g.map_zero, u2.map_zero, vecZero_add, vecZero_add, v1.map_zero, sv2'.map_zero]
      map_add := fun a b => by
        rw [π1.map_add, s1.map_add, g.map_add, u2.map_add]
        have ha : vecAdd (vecAdd a b) (vecAdd (π1.toFun a) (π1.toFun b)) =
            vecAdd (vecAdd a (π1.toFun a)) (vecAdd b (π1.toFun b)) := by
          funext i; dsimp only [vecAdd]
          cases a i <;> cases b i <;> cases π1.toFun a i <;> cases π1.toFun b i <;> rfl
        rw [ha, v1.map_add, sv2'.map_add]
        funext i; dsimp only [vecAdd]
        cases u2.toFun (g.toFun (s1.toFun (π1.toFun a))) i <;>
        cases u2.toFun (g.toFun (s1.toFun (π1.toFun b))) i <;>
        cases sv2'.toFun (v1.toFun (vecAdd a (π1.toFun a))) i <;>
        cases sv2'.toFun (v1.toFun (vecAdd b (π1.toFun b))) i <;> rfl }
  have hp'1 : f2LinComp u1 p' = f2LinComp g u2 := f2Lin_ext fun b => by
    dsimp only [f2LinComp, p']
    rw [hπ1_id _ ⟨b, rfl⟩, vecAdd_self, v1.map_zero, sv2'.map_zero, vecAdd_comm, vecZero_add]
    have hdiff : u1.toFun (vecAdd (s1.toFun (u1.toFun b)) b) = vecZero u := by
      rw [u1.map_add, hs1, vecAdd_self]
    rcases (hfu1 _).mp hdiff with ⟨a, ha⟩
    have h0 : u2.toFun (g.toFun (vecAdd (s1.toFun (u1.toFun b)) b)) = vecZero v := by
      rw [← ha]; exact (hfgu2 _).mpr ⟨a, rfl⟩
    rw [g.map_add, u2.map_add] at h0
    have h2 := congrArg (vecAdd (u2.toFun (g.toFun b))) h0
    rw [vecAdd_comm (u2.toFun (g.toFun (s1.toFun (u1.toFun b)))), ← vecAdd_assoc, vecAdd_self, vecZero_add, vecAdd_comm, vecZero_add] at h2
    exact h2
  have hp'2 : f2LinComp p' v2 = v1 := f2Lin_ext fun a => by
    dsimp only [f2LinComp, p']
    rw [v2.map_add, (hu2v2 _).mpr ⟨_, rfl⟩, vecZero_add]
    have hπv : v1.toFun (π1.toFun a) = vecZero x1 := (hu1v1 _).mpr (hπ1_mem a)
    rw [v1.map_add, hπv, vecAdd_comm, vecZero_add]
    have hfg0 : (f2LinComp f1 g1).toFun (v1.toFun a) = vecZero z1 := by
      dsimp only [f2LinComp]; rw [(hv1f1 _).mpr ⟨a, rfl⟩, g1.map_zero]
    rcases (hv2fg1 _).mp hfg0 with ⟨b, hb⟩
    rw [← hb, hsv2']
  refine ⟨p', q, ?_, hp'1, hp'2, hq1, hq2⟩
  intro b
  constructor
  · intro hqb
    have hf1v2 : f1.toFun (v2.toFun b) = vecZero y1 := by
      have h1 : f1.toFun (v2.toFun b) = v3.toFun (q.toFun b) :=
        (congrFun (congrArg F2Lin.toFun hq2) b).symm
      rw [h1, hqb, v3.map_zero]
    rcases (hv1f1 _).mp hf1v2 with ⟨a, ha⟩
    have hv2_diff : v2.toFun (vecAdd b (p'.toFun a)) = vecZero x1 := by
      rw [v2.map_add]
      have hpa : v2.toFun (p'.toFun a) = v1.toFun a := congrFun (congrArg F2Lin.toFun hp'2) a
      rw [hpa, ha, vecAdd_self]
    rcases (hu2v2 _).mp hv2_diff with ⟨c, hc⟩
    have hu3c : u3.toFun c = vecZero w := by
      have h1 : u3.toFun c = q.toFun (u2.toFun c) := (congrFun (congrArg F2Lin.toFun hq1) c).symm
      rw [h1, hc, q.map_add, hqb, vecZero_add]
      -- Show q(p'(a)) = 0
      dsimp only [q, p']
      rw [π2.map_add, hπ2_id _ ⟨_, rfl⟩, hπ2_sv2', vecAdd_comm (u2.toFun _), vecZero_add]
      have hu3g : u3.toFun (s2.toFun (u2.toFun (g.toFun (s1.toFun (π1.toFun a))))) = vecZero w := by
        have h2 : u3.toFun (s2.toFun (u2.toFun (g.toFun (s1.toFun (π1.toFun a))))) =
            q.toFun (u2.toFun (s2.toFun (u2.toFun (g.toFun (s1.toFun (π1.toFun a)))))) :=
          (congrFun (congrArg F2Lin.toFun hq1) _).symm
        rw [h2, hs2]
        have h3 : q.toFun (u2.toFun (g.toFun (s1.toFun (π1.toFun a)))) = u3.toFun (g.toFun (s1.toFun (π1.toFun a))) :=
          congrFun (congrArg F2Lin.toFun hq1) _
        rw [h3]
        exact (hgu3 _).mpr ⟨_, rfl⟩
      rw [hu3g, vecZero_add]
      have hv2p : v2.toFun (vecAdd (vecAdd (u2.toFun (g.toFun (s1.toFun (π1.toFun a))))
          (sv2'.toFun (v1.toFun (vecAdd a (π1.toFun a))))) (u2.toFun (g.toFun (s1.toFun (π1.toFun a))))) =
          v1.toFun a := by
        rw [vecAdd_comm (u2.toFun _), vecAdd_assoc, vecAdd_self, vecAdd_comm, vecZero_add]
        have hpa : v2.toFun (p'.toFun a) = v1.toFun a := congrFun (congrArg F2Lin.toFun hp'2) a
        rw [← hpa]; dsimp only [p']; rw [v2.map_add, (hu2v2 _).mpr ⟨_, rfl⟩, vecZero_add]
      rw [hv2p, (hv1f1 _).mpr ⟨a, rfl⟩, sv3.map_zero]
    rcases (hgu3 _).mp hu3c with ⟨d, hd⟩
    refine ⟨vecAdd a (u1.toFun d), ?_⟩
    rw [p'.map_add]
    have hud : p'.toFun (u1.toFun d) = u2.toFun (g.toFun d) := congrFun (congrArg F2Lin.toFun hp'1) d
    rw [hud, hd, hc, vecAdd_comm b (p'.toFun a), ← vecAdd_assoc, vecAdd_self, vecZero_add]
  · rintro ⟨a, rfl⟩
    dsimp only [q, p']
    rw [π2.map_add, hπ2_id _ ⟨_, rfl⟩, hπ2_sv2', vecAdd_comm (u2.toFun _), vecZero_add]
    have hu3g : u3.toFun (s2.toFun (u2.toFun (g.toFun (s1.toFun (π1.toFun a))))) = vecZero w := by
      have h2 : u3.toFun (s2.toFun (u2.toFun (g.toFun (s1.toFun (π1.toFun a))))) =
          q.toFun (u2.toFun (s2.toFun (u2.toFun (g.toFun (s1.toFun (π1.toFun a)))))) :=
        (congrFun (congrArg F2Lin.toFun hq1) _).symm
      rw [h2, hs2]
      have h3 : q.toFun (u2.toFun (g.toFun (s1.toFun (π1.toFun a)))) = u3.toFun (g.toFun (s1.toFun (π1.toFun a))) :=
        congrFun (congrArg F2Lin.toFun hq1) _
      rw [h3]
      exact (hgu3 _).mpr ⟨_, rfl⟩
    rw [hu3g, vecZero_add]
    have hv2p : v2.toFun (vecAdd (vecAdd (u2.toFun (g.toFun (s1.toFun (π1.toFun a))))
        (sv2'.toFun (v1.toFun (vecAdd a (π1.toFun a))))) (u2.toFun (g.toFun (s1.toFun (π1.toFun a))))) =
        v1.toFun a := by
      rw [vecAdd_comm (u2.toFun _), vecAdd_assoc, vecAdd_self, vecAdd_comm, vecZero_add]
      have hpa : v2.toFun (p'.toFun a) = v1.toFun a := congrFun (congrArg F2Lin.toFun hp'2) a
      rw [← hpa]; dsimp only [p']; rw [v2.map_add, (hu2v2 _).mpr ⟨_, rfl⟩, vecZero_add]
    rw [hv2p, (hv1f1 _).mpr ⟨a, rfl⟩, sv3.map_zero]

private def z2TriCat : TriangulatedCat where
  C := z2VectCat
  S := z2Shift
  DistTri := @z2DistTri
  tr1_id X := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y; exact ⟨fun _ => ⟨y, rfl⟩, fun _ => funext fun i => Fin.elim0 i⟩
    · intro y; exact ⟨fun _ => ⟨vecZero X.1, funext fun i => Fin.elim0 i⟩, fun _ => rfl⟩
    · intro y; exact ⟨fun h => ⟨vecZero 0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
    · intro y; exact ⟨fun _ => ⟨y, rfl⟩, fun _ => funext fun i => Fin.elim0 i⟩
    · intro y; exact ⟨fun _ => ⟨vecZero X.2, funext fun i => Fin.elim0 i⟩, fun _ => rfl⟩
    · intro y; exact ⟨fun h => ⟨vecZero 0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  tr1_cone f := by
    rcases f2Cone_single f.1 f.2 with ⟨z0, g0, h0, he1, he2, he3⟩
    rcases f2Cone_single f.2 f.1 with ⟨z1, g1, h1, he4, he5, he6⟩
    exact ⟨(z0, z1), (g0, g1), (h0, h1), he1, he2, he3, he4, he5, he6⟩
  tr2_rot h := ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.1⟩
  tr2_rot_inv h := ⟨h.2.2.2.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  tr3 phi psi ht ht' hsq := by
    rcases f2Tr3_single phi.1 psi.1 phi.2 psi.2 ht.1 ht.2.1 ht.2.2.1 ht'.1 ht'.2.1 ht'.2.2.1
      (congrArg Prod.fst hsq) (congrArg Prod.snd hsq) with ⟨c1, hc1a, hc1b⟩
    rcases f2Tr3_single phi.2 psi.2 phi.1 psi.1 ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2
      ht'.2.2.2.1 ht'.2.2.2.2.1 ht'.2.2.2.2.2
      (congrArg Prod.snd hsq) (congrArg Prod.fst hsq) with ⟨c2, hc2a, hc2b⟩
    exact ⟨(c1, c2), Prod.ext hc1a hc2a, Prod.ext hc1b hc2b⟩
  tr4 {X Y Z U V W} {f g u₁ v₁ u₂ v₂ u₃ v₃} ht1 ht2 ht3 := by
    rcases f2Tr4_pair ht1.1 ht1.2.1 ht1.2.2.1 ht2.1 ht2.2.1 ht2.2.2.1 ht3.1 ht3.2.1 ht3.2.2.1 with
      ⟨p1, q1, hpq1, hp1a, hp1b, hq1a, hq1b⟩
    rcases f2Tr4_pair ht1.2.2.2.1 ht1.2.2.2.2.1 ht1.2.2.2.2.2
      ht2.2.2.2.1 ht2.2.2.2.2.1 ht2.2.2.2.2.2 ht3.2.2.2.1 ht3.2.2.2.2.1 ht3.2.2.2.2.2 with
      ⟨p2, q2, hpq2, hp2a, hp2b, hq2a, hq2b⟩
    have hExW1 : F2Exact q1 (f2LinComp v₃.1 u₁.2) := fun c => by
      constructor
      · intro hc
        dsimp only [f2LinComp] at hc
        rcases (ht1.2.2.2.1 _).mp hc with ⟨x, hx⟩
        have hfg : (f2LinComp f.2 g.2).toFun x = vecZero Z.2 := by
          dsimp only [f2LinComp]; rw [hx]; exact (ht3.2.2.1 _).mpr ⟨c, rfl⟩
        rcases (ht2.2.2.1 _).mp hfg with ⟨b, hb⟩
        have h1 := congrFun (congrArg F2Lin.toFun hq1b) b
        dsimp only [f2LinComp] at h1
        rw [hb, hx] at h1
        have hker := (ht3.2.1 (vecAdd c (q1.toFun b))).mp (by rw [v₃.1.map_add, h1, vecAdd_self])
        rcases hker with ⟨z, hz⟩
        refine ⟨vecAdd b (u₂.1.toFun z), ?_⟩
        rw [q1.map_add]
        have huq : q1.toFun (u₂.1.toFun z) = u₃.1.toFun z := congrFun (congrArg F2Lin.toFun hq1a) z
        rw [huq, hz, vecAdd_comm c (q1.toFun b), ← vecAdd_assoc, vecAdd_self, vecZero_add]
      · rintro ⟨b, rfl⟩
        dsimp only [f2LinComp]
        have h1 := congrFun (congrArg F2Lin.toFun hq1b) b
        dsimp only [f2LinComp] at h1
        rw [h1]
        exact (ht1.2.2.2.1 _).mpr ⟨_, rfl⟩
    have hExU1 : F2Exact (f2LinComp v₃.1 u₁.2) p2 := fun a => by
      constructor
      · intro ha
        have hv1a : v₁.2.toFun a = vecZero X.1 := by
          have h1 := congrFun (congrArg F2Lin.toFun hp2b) a
          dsimp only [f2LinComp] at h1
          rw [ha, v₂.2.map_zero] at h1
          exact h1.symm
        rcases (ht1.2.2.2.2.1 _).mp hv1a with ⟨b, hb⟩
        have hu2gb : u₂.2.toFun (g.2.toFun b) = vecZero V.2 := by
          have h1 := congrFun (congrArg F2Lin.toFun hp2a) b
          dsimp only [f2LinComp] at h1
          rw [hb, ha] at h1
          exact h1.symm
        rcases (ht2.2.2.2.1 _).mp hu2gb with ⟨x, hx⟩
        dsimp only [z2VectCat, f2LinComp] at hx
        have hgdiff : g.2.toFun (vecAdd b (f.2.toFun x)) = vecZero Z.2 := by
          rw [g.2.map_add, hx, vecAdd_self]
        rcases (ht3.2.2.1 _).mp hgdiff with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        dsimp only [f2LinComp]
        rw [hc, u₁.2.map_add, (ht1.2.2.2.1 _).mpr ⟨x, rfl⟩, vecAdd_comm, vecZero_add, hb]
      · rintro ⟨c, rfl⟩
        dsimp only [f2LinComp]
        have h1 := congrFun (congrArg F2Lin.toFun hp2a) (v₃.1.toFun c)
        dsimp only [f2LinComp] at h1
        rw [h1, (ht3.2.2.1 _).mpr ⟨c, rfl⟩, u₂.2.map_zero]
    have hExW2 : F2Exact q2 (f2LinComp v₃.2 u₁.1) := fun c => by
      constructor
      · intro hc
        dsimp only [f2LinComp] at hc
        rcases (ht1.1 _).mp hc with ⟨x, hx⟩
        have hfg : (f2LinComp f.1 g.1).toFun x = vecZero Z.1 := by
          dsimp only [f2LinComp]; rw [hx]; exact (ht3.2.2.2.2.2 _).mpr ⟨c, rfl⟩
        rcases (ht2.2.2.2.2.2 _).mp hfg with ⟨b, hb⟩
        have h1 := congrFun (congrArg F2Lin.toFun hq2b) b
        dsimp only [f2LinComp] at h1
        rw [hb, hx] at h1
        have hker := (ht3.2.2.2.2.1 (vecAdd c (q2.toFun b))).mp (by rw [v₃.2.map_add, h1, vecAdd_self])
        rcases hker with ⟨z, hz⟩
        refine ⟨vecAdd b (u₂.2.toFun z), ?_⟩
        rw [q2.map_add]
        have huq : q2.toFun (u₂.2.toFun z) = u₃.2.toFun z := congrFun (congrArg F2Lin.toFun hq2a) z
        rw [huq, hz, vecAdd_comm c (q2.toFun b), ← vecAdd_assoc, vecAdd_self, vecZero_add]
      · rintro ⟨b, rfl⟩
        dsimp only [f2LinComp]
        have h1 := congrFun (congrArg F2Lin.toFun hq2b) b
        dsimp only [f2LinComp] at h1
        rw [h1]
        exact (ht1.1 _).mpr ⟨_, rfl⟩
    have hExU2 : F2Exact (f2LinComp v₃.2 u₁.1) p1 := fun a => by
      constructor
      · intro ha
        have hv1a : v₁.1.toFun a = vecZero X.2 := by
          have h1 := congrFun (congrArg F2Lin.toFun hp1b) a
          dsimp only [f2LinComp] at h1
          rw [ha, v₂.1.map_zero] at h1
          exact h1.symm
        rcases (ht1.2.1 _).mp hv1a with ⟨b, hb⟩
        have hu2gb : u₂.1.toFun (g.1.toFun b) = vecZero V.1 := by
          have h1 := congrFun (congrArg F2Lin.toFun hp1a) b
          dsimp only [f2LinComp] at h1
          rw [hb, ha] at h1
          exact h1.symm
        rcases (ht2.1 _).mp hu2gb with ⟨x, hx⟩
        dsimp only [z2VectCat, f2LinComp] at hx
        have hgdiff : g.1.toFun (vecAdd b (f.1.toFun x)) = vecZero Z.1 := by
          rw [g.1.map_add, hx, vecAdd_self]
        rcases (ht3.2.2.2.2.2 _).mp hgdiff with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        dsimp only [f2LinComp]
        rw [hc, u₁.1.map_add, (ht1.1 _).mpr ⟨x, rfl⟩, vecAdd_comm, vecZero_add, hb]
      · rintro ⟨c, rfl⟩
        dsimp only [f2LinComp]
        have h1 := congrFun (congrArg F2Lin.toFun hp1a) (v₃.2.toFun c)
        dsimp only [f2LinComp] at h1
        rw [h1, (ht3.2.2.2.2.2 _).mpr ⟨c, rfl⟩, u₂.1.map_zero]
    exact ⟨(p1, p2), (q1, q2), ⟨hpq1, hExW1, hExU1, hpq2, hExW2, hExU2⟩,
      Prod.ext hp1a hp2a, Prod.ext hp1b hp2b, Prod.ext hq1a hq2a, Prod.ext hq1b hq2b⟩

private def z2EvenSub : (Nat × Nat) → Prop := fun X => X.2 = 0

private lemma z2EvenSub_ct2 : IsClusterTilting2 z2TriCat z2EvenSub where
  zero_mem := rfl
  closed_sq _ h := h
  closed_inv_sq _ h := h
  orth {X Y} hX hY f := by
    rcases X with ⟨x0, x1⟩; rcases Y with ⟨y0, y1⟩
    dsimp only [z2EvenSub] at hX hY
    subst hX; subst hY
    exact Prod.ext (f2Lin_ext fun u => funext fun i => Fin.elim0 i)
      (f2Lin_ext fun u => by
        have hu : u = vecZero 0 := funext fun i => Fin.elim0 i
        rw [hu, f.2.map_zero]; rfl)
  maximal X hX := by
    rcases X with ⟨x0, x1⟩
    dsimp only [z2EvenSub]
    have h0 := hX (x1, 0) rfl (f2LinZero x0 0, f2LinId x1)
    have h1 := congrArg Prod.snd h0
    cases x1 with
    | zero => rfl
    | succ k =>
      have h2 := congrFun (congrArg F2Lin.toFun h1) (fun _ => true)
      have h3 := congrFun h2 ⟨0, Nat.zero_lt_succ k⟩
      exact Bool.noConfusion h3
  approx Y := by
    rcases Y with ⟨y0, y1⟩
    refine ⟨(y0, 0), (y1, 0), (f2LinId y0, f2LinZero y1 0),
      (f2LinZero y0 y1, f2LinZero 0 0), (f2LinId y1, f2LinZero 0 y0), rfl, rfl, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u; exact ⟨fun _ => ⟨u, rfl⟩, fun _ => rfl⟩
    · intro u; exact ⟨fun h => ⟨vecZero y0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
    · intro u; exact ⟨fun _ => ⟨u, rfl⟩, fun _ => funext fun i => Fin.elim0 i⟩
    · intro u; exact ⟨fun _ => ⟨vecZero y1, funext fun i => Fin.elim0 i⟩, fun _ => funext fun i => Fin.elim0 i⟩
    · intro u; exact ⟨fun _ => ⟨vecZero 0, funext fun i => Fin.elim0 i⟩, fun _ => rfl⟩
    · intro u; exact ⟨fun h => ⟨vecZero 0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

private lemma z2TriCat_witness :
    ∃ (T : TriangulatedCat) (F : T.C.Obj → Prop) (X : T.C.Obj),
      IsClusterTilting2 T F ∧ F X ∧ T.C.id X ≠ (T.C.Hom X X).zero := by
  refine ⟨z2TriCat, z2EvenSub, (1, 0), z2EvenSub_ct2, rfl, ?_⟩
  intro h
  have h1 := congrFun (congrArg F2Lin.toFun (congrArg Prod.fst h)) (fun _ => true)
  have h2 := congrFun h1 ⟨0, Nat.zero_lt_one⟩
  exact Bool.noConfusion h2

end OMA.S_mo_421416

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_421416.main :=
  ⟨fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ => trivial⟩,
   fun T F hF =>
    ⟨OMA.S_mo_421416.gko_n1b T F hF,
     OMA.S_mo_421416.gko_n1c T F hF,
     OMA.S_mo_421416.gko_n2 T F hF,
     OMA.S_mo_421416.gko_n3 T F hF,
     OMA.S_mo_421416.gko_exact_all T F hF⟩,
   OMA.S_mo_421416.direct_summand_closed,
   ⟨OMA.S_mo_421416.char2_n3_obstruction, OMA.S_mo_421416.dnr_four_cycle_obstruction⟩,
   ⟨OMA.S_mo_421416.z2TriCat_witness, ⟨OMA.S_mo_421416.f3DualRing, OMA.S_mo_421416.f3DualRing_two_x_ne_zero⟩⟩⟩
