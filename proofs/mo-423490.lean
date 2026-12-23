import OMAStatements.S_mo_423490

namespace OMA.S_mo_423490

-- ============================================================================
-- Section 1: Pointed fusion rings and concrete witnesses (S₃, D₄, Rep(S₃))
-- ============================================================================

private lemma groupFusionRing_comm_iff (G : FinGroup) :
    IsCommutative (groupFusionRing G) ↔ IsAbelian G := by
  constructor
  · intro hcomm a b
    have h := hcomm a b (G.mul a b)
    dsimp [groupFusionRing] at h
    rw [if_pos rfl] at h
    by_cases hab : G.mul b a = G.mul a b
    · exact hab.symm
    · rw [if_neg hab] at h
      exact absurd h (by decide)
  · intro hab i j k
    dsimp [groupFusionRing]
    rw [hab i j]

-- S₃ on Fin 6: 0=e, 1=r, 2=r², 3=s, 4=sr, 5=sr² (with r³=e, s²=e, r*s = s*r²)
private def s3Mul (a b : Fin 6) : Fin 6 :=
  match a.val, b.val with
  | 0, x => ⟨x % 6, Nat.mod_lt _ (by decide)⟩
  | 1, 0 => ⟨1, by decide⟩ | 1, 1 => ⟨2, by decide⟩ | 1, 2 => ⟨0, by decide⟩
  | 1, 3 => ⟨5, by decide⟩ | 1, 4 => ⟨3, by decide⟩ | 1, 5 => ⟨4, by decide⟩
  | 2, 0 => ⟨2, by decide⟩ | 2, 1 => ⟨0, by decide⟩ | 2, 2 => ⟨1, by decide⟩
  | 2, 3 => ⟨4, by decide⟩ | 2, 4 => ⟨5, by decide⟩ | 2, 5 => ⟨3, by decide⟩
  | 3, 0 => ⟨3, by decide⟩ | 3, 1 => ⟨4, by decide⟩ | 3, 2 => ⟨5, by decide⟩
  | 3, 3 => ⟨0, by decide⟩ | 3, 4 => ⟨1, by decide⟩ | 3, 5 => ⟨2, by decide⟩
  | 4, 0 => ⟨4, by decide⟩ | 4, 1 => ⟨5, by decide⟩ | 4, 2 => ⟨3, by decide⟩
  | 4, 3 => ⟨2, by decide⟩ | 4, 4 => ⟨0, by decide⟩ | 4, 5 => ⟨1, by decide⟩
  | 5, 0 => ⟨5, by decide⟩ | 5, 1 => ⟨3, by decide⟩ | 5, 2 => ⟨4, by decide⟩
  | 5, 3 => ⟨1, by decide⟩ | 5, 4 => ⟨2, by decide⟩ | 5, 5 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

private def s3Inv (a : Fin 6) : Fin 6 :=
  match a.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨4, by decide⟩
  | 5 => ⟨5, by decide⟩
  | _ => ⟨0, by decide⟩

private def S3Group : FinGroup where
  order := 6
  e := ⟨0, by decide⟩
  mul := s3Mul
  inv := s3Inv
  mul_assoc := by decide
  e_mul := by decide
  mul_e := by decide
  inv_mul := by decide
  mul_inv := by decide

private lemma S3_not_comm : ¬ IsCommutative (groupFusionRing S3Group) := by
  intro hcomm
  have hab := (groupFusionRing_comm_iff S3Group).mp hcomm
  have h13 := hab ⟨1, by decide⟩ ⟨3, by decide⟩
  exact absurd h13 (by decide)

-- D₄ on Fin 8: 0..3 = r^k, 4..7 = s * r^k (with r⁴=e, s²=e, r*s = s*r³)
private def d4Mul (a b : Fin 8) : Fin 8 :=
  if a.val < 4 then
    if b.val < 4 then
      ⟨(a.val + b.val) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
    else
      ⟨4 + (4 - a.val + (b.val - 4)) % 4, by
        have h := Nat.mod_lt (4 - a.val + (b.val - 4)) (by decide : 0 < 4)
        omega⟩
  else
    if b.val < 4 then
      ⟨4 + ((a.val - 4) + b.val) % 4, by
        have h := Nat.mod_lt ((a.val - 4) + b.val) (by decide : 0 < 4)
        omega⟩
    else
      ⟨(4 - (a.val - 4) + (b.val - 4)) % 4,
        Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩

private def d4Inv (a : Fin 8) : Fin 8 :=
  if a.val < 4 then
    ⟨(4 - a.val) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
  else
    a

private def D4Group : FinGroup where
  order := 8
  e := ⟨0, by decide⟩
  mul := d4Mul
  inv := d4Inv
  mul_assoc := by decide
  e_mul := by decide
  mul_e := by decide
  inv_mul := by decide
  mul_inv := by decide

private lemma D4_not_comm : ¬ IsCommutative (groupFusionRing D4Group) := by
  intro hcomm
  have hab := (groupFusionRing_comm_iff D4Group).mp hcomm
  have h14 := hab ⟨1, by decide⟩ ⟨4, by decide⟩
  exact absurd h14 (by decide)

-- K₀(Rep(S₃)) of rank 3: 0=1, 1=ε, 2=V (V⊗V = 1 ⊕ ε ⊕ V)
private def repS3N (i j k : Fin 3) : Nat :=
  match i.val, j.val, k.val with
  | 0, a, b => if a = b then 1 else 0
  | a, 0, b => if a = b then 1 else 0
  | 1, 1, 0 => 1
  | 1, 2, 2 => 1
  | 2, 1, 2 => 1
  | 2, 2, _ => 1
  | _, _, _ => 0

private def repS3Ring : FusionRing where
  rank := 3
  unit := ⟨0, by decide⟩
  dual := fun i => i
  N := repS3N
  dual_invol := by decide
  dual_unit := by decide
  mul_unit_left := by decide
  mul_unit_right := by decide
  assoc := by decide
  duality_unit := by decide
  frobenius_left := by decide
  frobenius_right := by decide

private lemma repS3Ring_comm : IsCommutative repS3Ring := by
  unfold IsCommutative; decide

-- ============================================================================
-- Section 2: Grothendieck equivalence & invariance laws
-- ============================================================================

private lemma grothendieckEquiv_refl (R : FusionRing) : GrothendieckEquiv R R :=
  ⟨{ toFun := fun i => i
     invFun := fun i => i
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_unit := rfl
     map_dual := fun _ => rfl
     map_N := fun _ _ _ => rfl }⟩

private lemma grothendieckEquiv_symm {R S : FusionRing} (h : GrothendieckEquiv R S) :
    GrothendieckEquiv S R := by
  obtain ⟨e⟩ := h
  refine ⟨{
    toFun := e.invFun
    invFun := e.toFun
    left_inv := e.right_inv
    right_inv := e.left_inv
    map_unit := by rw [← e.map_unit, e.left_inv]
    map_dual := fun j => by
      have h1 := e.map_dual (e.invFun j)
      rw [e.right_inv] at h1
      have h2 := congrArg e.invFun h1
      rw [e.left_inv] at h2
      exact h2.symm
    map_N := fun i j k => by
      have h1 := e.map_N (e.invFun i) (e.invFun j) (e.invFun k)
      rw [e.right_inv, e.right_inv, e.right_inv] at h1
      exact h1.symm }⟩

private lemma grothendieckEquiv_trans {R S T : FusionRing}
    (h1 : GrothendieckEquiv R S) (h2 : GrothendieckEquiv S T) :
    GrothendieckEquiv R T := by
  obtain ⟨e1⟩ := h1
  obtain ⟨e2⟩ := h2
  refine ⟨{
    toFun := fun i => e2.toFun (e1.toFun i)
    invFun := fun k => e1.invFun (e2.invFun k)
    left_inv := fun i => by rw [e2.left_inv, e1.left_inv]
    right_inv := fun k => by rw [e1.right_inv, e2.right_inv]
    map_unit := by rw [e1.map_unit, e2.map_unit]
    map_dual := fun i => by rw [e1.map_dual, e2.map_dual]
    map_N := fun i j k => by rw [e2.map_N, e1.map_N] }⟩

private lemma isCommutative_of_grothendieckEquiv {R S : FusionRing}
    (h : GrothendieckEquiv R S) (hR : IsCommutative R) : IsCommutative S := by
  obtain ⟨e⟩ := h
  intro i j k
  have h1 := e.map_N (e.invFun i) (e.invFun j) (e.invFun k)
  have h2 := e.map_N (e.invFun j) (e.invFun i) (e.invFun k)
  rw [e.right_inv, e.right_inv, e.right_inv] at h1 h2
  rw [h1, h2, hR]

private lemma isStronglyNoncommCat_morita_iff (S : FusionCatSystem) (C D : S.Cat)
    (hCD : S.MoritaEquiv C D) :
    IsStronglyNoncommCat S C ↔ IsStronglyNoncommCat S D := by
  constructor
  · intro hC E hDE
    exact hC E (S.morita_trans hCD hDE)
  · intro hD E hCE
    exact hD E (S.morita_trans (S.morita_symm hCD) hCE)

private lemma isStronglyNoncommRing_iso_iff (S : FusionCatSystem) (R₁ R₂ : FusionRing)
    (hiso : GrothendieckEquiv R₁ R₂) :
    IsStronglyNoncommRing S R₁ ↔ IsStronglyNoncommRing S R₂ := by
  constructor
  · rintro ⟨⟨C, hC⟩, hall⟩
    refine ⟨⟨C, grothendieckEquiv_trans hC hiso⟩, ?_⟩
    intro D hD
    exact hall D (grothendieckEquiv_trans hD (grothendieckEquiv_symm hiso))
  · rintro ⟨⟨C, hC⟩, hall⟩
    refine ⟨⟨C, grothendieckEquiv_trans hC (grothendieckEquiv_symm hiso)⟩, ?_⟩
    intro D hD
    exact hall D (grothendieckEquiv_trans hD hiso)

private lemma not_comm_of_isStronglyNoncommRing (S : FusionCatSystem) (R : FusionRing)
    (h : IsStronglyNoncommRing S R) : ¬ IsCommutative R := by
  obtain ⟨⟨C, hC⟩, hall⟩ := h
  intro hcomm
  have hnc := hall C hC C (S.morita_refl C)
  exact hnc (isCommutative_of_grothendieckEquiv (grothendieckEquiv_symm hC) hcomm)

private lemma pointed_obstruction (S : FusionCatSystem) (G : FinGroup) (Cvec Crep : S.Cat)
    (hvec : IsCategorification S Cvec (groupFusionRing G))
    (hrep : IsCommutative (S.grothendieck Crep))
    (hmor : S.MoritaEquiv Cvec Crep) :
    ¬ IsStronglyNoncommRing S (groupFusionRing G) := by
  intro hsnc
  exact hsnc.2 Cvec hvec Crep hmor hrep

-- ============================================================================
-- Section 3: Transitive categorical Morita equivalence & bonus characterization
-- ============================================================================

private lemma catMoritaEquivOne_symm {S : FusionCatSystem} {R₁ R₂ : FusionRing}
    (h : CatMoritaEquivOne S R₁ R₂) : CatMoritaEquivOne S R₂ R₁ := by
  obtain ⟨C₁, C₂, h1, h2, hmor⟩ := h
  exact ⟨C₂, C₁, h2, h1, S.morita_symm hmor⟩

private lemma catMoritaEquivTrans_symm {S : FusionCatSystem} {R₁ R₂ : FusionRing}
    (h : CatMoritaEquivTrans S R₁ R₂) : CatMoritaEquivTrans S R₂ R₁ := by
  induction h with
  | single h1 => exact CatMoritaEquivTrans.single (catMoritaEquivOne_symm h1)
  | trans _ _ ih1 ih2 => exact CatMoritaEquivTrans.trans ih2 ih1

private lemma catMoritaEquivTrans_right_cat {S : FusionCatSystem} {R₁ R₂ : FusionRing}
    (h : CatMoritaEquivTrans S R₁ R₂) : ∃ C : S.Cat, IsCategorification S C R₂ := by
  induction h with
  | single h1 =>
    obtain ⟨_, C₂, _, h2, _⟩ := h1
    exact ⟨C₂, h2⟩
  | trans _ _ _ ih2 => exact ih2

private lemma isTransStronglyNoncommRing_inv (S : FusionCatSystem) (R₁ R₂ : FusionRing)
    (h : CatMoritaEquivTrans S R₁ R₂) :
    IsTransStronglyNoncommRing S R₁ ↔ IsTransStronglyNoncommRing S R₂ := by
  constructor
  · rintro ⟨_, hall⟩
    refine ⟨catMoritaEquivTrans_right_cat h, ?_⟩
    intro R' h2
    exact hall R' (CatMoritaEquivTrans.trans h h2)
  · rintro ⟨_, hall⟩
    refine ⟨catMoritaEquivTrans_right_cat (catMoritaEquivTrans_symm h), ?_⟩
    intro R' h1
    exact hall R' (CatMoritaEquivTrans.trans (catMoritaEquivTrans_symm h) h1)

private lemma isStronglyNoncommRing_of_trans (S : FusionCatSystem) (R : FusionRing)
    (h : IsTransStronglyNoncommRing S R) : IsStronglyNoncommRing S R := by
  obtain ⟨hex, hall⟩ := h
  refine ⟨hex, ?_⟩
  intro C hC D hCD
  have hone : CatMoritaEquivOne S R (S.grothendieck D) :=
    ⟨C, D, hC, grothendieckEquiv_refl (S.grothendieck D), hCD⟩
  exact hall (S.grothendieck D) (CatMoritaEquivTrans.single hone)

private lemma bonus_characterization (S : FusionCatSystem) :
    (∀ R₁ R₂ : FusionRing, CatMoritaEquivOne S R₁ R₂ →
      (IsStronglyNoncommRing S R₁ ↔ IsStronglyNoncommRing S R₂)) ↔
    (∀ R : FusionRing, IsStronglyNoncommRing S R ↔ IsTransStronglyNoncommRing S R) := by
  constructor
  · intro hinv R
    have htrans : ∀ {A B : FusionRing}, CatMoritaEquivTrans S A B →
        (IsStronglyNoncommRing S A ↔ IsStronglyNoncommRing S B) := by
      intro A B h
      induction h with
      | single h1 => exact hinv _ _ h1
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    constructor
    · intro hsnc
      refine ⟨hsnc.1, ?_⟩
      intro R' hRR'
      exact not_comm_of_isStronglyNoncommRing S R' ((htrans hRR').mp hsnc)
    · exact isStronglyNoncommRing_of_trans S R
  · intro heq R₁ R₂ hone
    rw [heq R₁, heq R₂]
    exact isTransStronglyNoncommRing_inv S R₁ R₂ (CatMoritaEquivTrans.single hone)

-- ============================================================================
-- Section 4: Concrete separation witness (ℤ[D₄], ℤ[S₃], K₀(Rep(S₃)))
-- ============================================================================

private lemma not_iso_D4_S3 :
    ¬ GrothendieckEquiv (groupFusionRing D4Group) (groupFusionRing S3Group) := by
  rintro ⟨e⟩
  -- In ℤ[S₃], r = 1 satisfies r ≠ e and N r r (dual r) = 1 (order 3)
  let x : Fin 8 := e.invFun ⟨1, by decide⟩
  have hx_ne : x ≠ D4Group.e := by
    intro h
    have h1 : (⟨1, by decide⟩ : Fin (groupFusionRing S3Group).rank) = (groupFusionRing S3Group).unit :=
      (e.right_inv ⟨1, by decide⟩).symm.trans ((congrArg e.toFun h).trans e.map_unit)
    exact absurd h1 (by decide)
  have hx_ord3 : (groupFusionRing D4Group).N x x ((groupFusionRing D4Group).dual x) = 1 := by
    have h1 := e.map_N x x ((groupFusionRing D4Group).dual x)
    rw [e.map_dual, e.right_inv] at h1
    exact h1.symm.trans (by decide)
  have hno : ∀ y : Fin 8, y ≠ D4Group.e →
      (groupFusionRing D4Group).N y y ((groupFusionRing D4Group).dual y) ≠ 1 := by
    intro y; dsimp [groupFusionRing, D4Group]; revert y; decide
  exact hno x hx_ne hx_ord3

private def sepSystem : FusionCatSystem where
  Cat := Fin 4
  grothendieck := fun c =>
    match c.val with
    | 0 => groupFusionRing D4Group
    | 1 => groupFusionRing S3Group
    | 2 => groupFusionRing S3Group
    | _ => repS3Ring
  MoritaEquiv := fun c d => (c.val < 2 ↔ d.val < 2)
  morita_refl := fun _ => Iff.rfl
  morita_symm := fun h => h.symm
  morita_trans := fun h1 h2 => h1.trans h2

private lemma separation_witness :
    ∃ (S : FusionCatSystem) (R₁ R₂ R₃ : FusionRing) (C₂a C₂b : S.Cat),
      ¬ IsCommutative R₁ ∧ ¬ IsCommutative R₂ ∧ IsCommutative R₃ ∧
      IsCategorification S C₂a R₂ ∧ IsStronglyNoncommCat S C₂a ∧
      IsCategorification S C₂b R₂ ∧ ¬ IsStronglyNoncommCat S C₂b ∧
      IsStronglyNoncommRing S R₁ ∧ ¬ IsStronglyNoncommRing S R₂ ∧
      ¬ IsTransStronglyNoncommRing S R₁ ∧
      CatMoritaEquivOne S R₁ R₂ ∧ CatMoritaEquivOne S R₂ R₃ ∧
      ¬ CatMoritaEquivOne S R₁ R₃ := by
  let R₁ := groupFusionRing D4Group
  let R₂ := groupFusionRing S3Group
  let R₃ := repS3Ring
  let C₀ : sepSystem.Cat := ⟨0, by decide⟩
  let C₂a : sepSystem.Cat := ⟨1, by decide⟩
  let C₂b : sepSystem.Cat := ⟨2, by decide⟩
  let C₃ : sepSystem.Cat := ⟨3, by decide⟩
  have hnot13 : ¬ GrothendieckEquiv R₁ R₃ := fun h =>
    D4_not_comm (isCommutative_of_grothendieckEquiv (grothendieckEquiv_symm h) repS3Ring_comm)
  have hnot23 : ¬ GrothendieckEquiv R₂ R₃ := fun h =>
    S3_not_comm (isCommutative_of_grothendieckEquiv (grothendieckEquiv_symm h) repS3Ring_comm)
  have hcatR1_eq : ∀ C : sepSystem.Cat, IsCategorification sepSystem C R₁ → C = C₀ := by
    intro C hC
    match C with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact absurd (grothendieckEquiv_symm hC) not_iso_D4_S3
    | ⟨2, _⟩ => exact absurd (grothendieckEquiv_symm hC) not_iso_D4_S3
    | ⟨3, _⟩ => exact absurd (grothendieckEquiv_symm hC) hnot13
  have hcatR3_eq : ∀ C : sepSystem.Cat, IsCategorification sepSystem C R₃ → C = C₃ := by
    intro C hC
    match C with
    | ⟨0, _⟩ => exact absurd hC hnot13
    | ⟨1, _⟩ => exact absurd hC hnot23
    | ⟨2, _⟩ => exact absurd hC hnot23
    | ⟨3, _⟩ => rfl
  have hC0_snc : IsStronglyNoncommCat sepSystem C₀ := by
    intro D hD
    match D with
    | ⟨0, _⟩ => exact D4_not_comm
    | ⟨1, _⟩ => exact S3_not_comm
    | ⟨2, _⟩ => exact absurd (hD.mp (by decide : 0 < 2)) (by decide : ¬ 2 < 2)
    | ⟨3, _⟩ => exact absurd (hD.mp (by decide : 0 < 2)) (by decide : ¬ 3 < 2)
  have hC0_C2a : sepSystem.MoritaEquiv C₀ C₂a := ⟨fun _ => by decide, fun _ => by decide⟩
  have hC2b_C3 : sepSystem.MoritaEquiv C₂b C₃ :=
    ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  have hC2a_snc : IsStronglyNoncommCat sepSystem C₂a :=
    (isStronglyNoncommCat_morita_iff sepSystem C₀ C₂a hC0_C2a).mp hC0_snc
  have hC2b_nsnc : ¬ IsStronglyNoncommCat sepSystem C₂b := by
    intro h
    exact h C₃ hC2b_C3 repS3Ring_comm
  have h12 : CatMoritaEquivOne sepSystem R₁ R₂ :=
    ⟨C₀, C₂a, grothendieckEquiv_refl R₁, grothendieckEquiv_refl R₂, hC0_C2a⟩
  have h23 : CatMoritaEquivOne sepSystem R₂ R₃ :=
    ⟨C₂b, C₃, grothendieckEquiv_refl R₂, grothendieckEquiv_refl R₃, hC2b_C3⟩
  refine ⟨sepSystem, R₁, R₂, R₃, C₂a, C₂b,
    D4_not_comm, S3_not_comm, repS3Ring_comm,
    grothendieckEquiv_refl R₂, hC2a_snc,
    grothendieckEquiv_refl R₂, hC2b_nsnc,
    ?_, ?_, ?_, h12, h23, ?_⟩
  · refine ⟨⟨C₀, grothendieckEquiv_refl R₁⟩, fun C hC => ?_⟩
    rw [hcatR1_eq C hC]
    exact hC0_snc
  · intro h
    exact hC2b_nsnc (h.2 C₂b (grothendieckEquiv_refl R₂))
  · intro h
    exact h.2 R₃ (CatMoritaEquivTrans.trans (CatMoritaEquivTrans.single h12)
      (CatMoritaEquivTrans.single h23)) repS3Ring_comm
  · rintro ⟨C₁, C₂, hC₁, hC₂, hmor⟩
    rw [hcatR1_eq C₁ hC₁, hcatR3_eq C₂ hC₂] at hmor
    exact absurd (hmor.mp (by decide)) (by decide)

end OMA.S_mo_423490

theorem OMA.solution : type_of% @OMA.S_mo_423490.main :=
  ⟨OMA.S_mo_423490.groupFusionRing_comm_iff,
   ⟨OMA.S_mo_423490.S3Group, OMA.S_mo_423490.S3_not_comm⟩,
   ⟨OMA.S_mo_423490.repS3Ring, rfl, OMA.S_mo_423490.repS3Ring_comm,
    ⟨⟨2, by decide⟩, rfl, rfl⟩⟩,
   OMA.S_mo_423490.isStronglyNoncommCat_morita_iff,
   OMA.S_mo_423490.isStronglyNoncommRing_iso_iff,
   OMA.S_mo_423490.not_comm_of_isStronglyNoncommRing,
   OMA.S_mo_423490.pointed_obstruction,
   OMA.S_mo_423490.isTransStronglyNoncommRing_inv,
   OMA.S_mo_423490.isStronglyNoncommRing_of_trans,
   OMA.S_mo_423490.bonus_characterization,
   OMA.S_mo_423490.separation_witness⟩
