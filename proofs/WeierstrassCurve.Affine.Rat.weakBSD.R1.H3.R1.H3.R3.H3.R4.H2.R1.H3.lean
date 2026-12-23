import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H2_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R4.H2.R1.H3: hypothesis H3 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R4.H2.R1
-- Credit: @sonyafarmer54-art
-- H3 := ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] [Module.Finite ℤ A] [Finite B], let D := Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) 2).range) let T := Nat.card (nsmulAddMonoidHom (α := A) 2).ker let s (n : ℕ) := Nat.card {x : B // (2^n : ℕ) • x = 0} ∀ r c m : ℕ, 0 < T → D = 2^r * T → (∀ n ≥ m, 0 < s n ∧ s (n+1) = 2^c * s n) → r+c = Module.finrank ℤ A

/-- A group isomorphism preserves the index of the image of doubling. -/
theorem OMA.rank2_index_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    (nsmulAddMonoidHom (α := G) 2).range.index = (nsmulAddMonoidHom (α := H) 2).range.index := by
  have hmap : (nsmulAddMonoidHom (α := G) 2).range.map (e : G →+ H) =
      (nsmulAddMonoidHom (α := H) 2).range := by
    ext y
    constructor
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      exact ⟨e z, (map_nsmul e 2 z).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨2 • e.symm z, ⟨e.symm z, rfl⟩, ?_⟩
      change e (2 • e.symm z) = 2 • z
      rw [map_nsmul, AddEquiv.apply_symm_apply]
  rw [← hmap, AddSubgroup.index_map_equiv]

/-- A group isomorphism preserves the number of elements killed by doubling. -/
theorem OMA.rank2_ker_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    Nat.card (nsmulAddMonoidHom (α := G) 2).ker = Nat.card (nsmulAddMonoidHom (α := H) 2).ker := by
  apply Nat.card_congr
  refine e.toEquiv.subtypeEquiv (fun x => ?_)
  change 2 • x = 0 ↔ 2 • e x = 0
  constructor
  · intro h
    rw [← map_nsmul, h, map_zero]
  · intro h
    rw [← map_nsmul] at h
    exact (AddEquiv.map_eq_zero_iff e).1 h

/-- The index of the image of doubling is multiplicative over products. -/
theorem OMA.rank2_index_prod (G H : Type*) [AddCommGroup G] [AddCommGroup H] :
    (nsmulAddMonoidHom (α := G × H) 2).range.index =
      (nsmulAddMonoidHom (α := G) 2).range.index * (nsmulAddMonoidHom (α := H) 2).range.index := by
  have hprod : (nsmulAddMonoidHom (α := G × H) 2).range =
      (nsmulAddMonoidHom (α := G) 2).range.prod (nsmulAddMonoidHom (α := H) 2).range := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨a, b⟩, h⟩
      have h' : 2 • (a, b) = (x, y) := h
      have h1 : 2 • a = x := congrArg Prod.fst h'
      have h2 : 2 • b = y := congrArg Prod.snd h'
      exact AddSubgroup.mem_prod.2 ⟨⟨a, h1⟩, ⟨b, h2⟩⟩
    · intro h
      obtain ⟨⟨a, h1⟩, ⟨b, h2⟩⟩ := AddSubgroup.mem_prod.1 h
      have h1' : 2 • a = x := h1
      have h2' : 2 • b = y := h2
      exact ⟨(a, b), Prod.ext h1' h2'⟩
  rw [hprod, AddSubgroup.index_prod]

/-- The number of elements killed by doubling is multiplicative over products. -/
theorem OMA.rank2_ker_prod (G H : Type*) [AddCommGroup G] [AddCommGroup H] :
    Nat.card (nsmulAddMonoidHom (α := G × H) 2).ker =
      Nat.card (nsmulAddMonoidHom (α := G) 2).ker * Nat.card (nsmulAddMonoidHom (α := H) 2).ker := by
  have hprod : (nsmulAddMonoidHom (α := G × H) 2).ker =
      (nsmulAddMonoidHom (α := G) 2).ker.prod (nsmulAddMonoidHom (α := H) 2).ker := by
    ext ⟨x, y⟩
    constructor
    · intro h
      have h' : 2 • (x, y) = (0 : G × H) := h
      have h1 : 2 • x = 0 := congrArg Prod.fst h'
      have h2 : 2 • y = 0 := congrArg Prod.snd h'
      exact AddSubgroup.mem_prod.2 ⟨h1, h2⟩
    · intro h
      obtain ⟨h1, h2⟩ := AddSubgroup.mem_prod.1 h
      have h1' : 2 • x = 0 := h1
      have h2' : 2 • y = 0 := h2
      exact Prod.ext h1' h2'
  rw [hprod]
  exact (Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv).trans (Nat.card_prod _ _)

/-- In a finite abelian group the image of doubling has index equal to the number of
elements killed by doubling (first isomorphism theorem and Lagrange). -/
theorem OMA.rank2_finite (K : Type*) [AddCommGroup K] [Finite K] :
    (nsmulAddMonoidHom (α := K) 2).range.index = Nat.card (nsmulAddMonoidHom (α := K) 2).ker := by
  have h1 := AddSubgroup.index_ker (nsmulAddMonoidHom (α := K) 2)
  have h2 := AddSubgroup.card_mul_index (nsmulAddMonoidHom (α := K) 2).ker
  have h3 := AddSubgroup.card_mul_index (nsmulAddMonoidHom (α := K) 2).range
  have hpos : 0 < Nat.card (nsmulAddMonoidHom (α := K) 2).range := Nat.card_pos
  rw [h1] at h2
  have h4 : Nat.card (nsmulAddMonoidHom (α := K) 2).range *
      (nsmulAddMonoidHom (α := K) 2).range.index =
      Nat.card (nsmulAddMonoidHom (α := K) 2).range *
        Nat.card (nsmulAddMonoidHom (α := K) 2).ker := by
    rw [h3, mul_comm, h2]
  exact Nat.eq_of_mul_eq_mul_left hpos h4

/-- Coordinatewise reduction mod 2 on the free part. -/
def OMA.rank2_red (n : ℕ) : (Fin n →₀ ℤ) →+ (Fin n → ZMod 2) where
  toFun x i := ((x i : ℤ) : ZMod 2)
  map_zero' := by
    funext i
    simp
  map_add' x y := by
    funext i
    simp

/-- For the free group of rank `n` the image of doubling has index `2 ^ n`. -/
theorem OMA.rank2_free_index (n : ℕ) :
    (nsmulAddMonoidHom (α := Fin n →₀ ℤ) 2).range.index = 2 ^ n := by
  have hker : (OMA.rank2_red n).ker = (nsmulAddMonoidHom (α := Fin n →₀ ℤ) 2).range := by
    ext x
    constructor
    · intro h
      have hx : OMA.rank2_red n x = 0 := h
      have h' : ∀ i, (2 : ℤ) ∣ x i := by
        intro i
        have hi : ((x i : ℤ) : ZMod 2) = 0 := congrFun hx i
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) 2).1 hi
      refine ⟨Finsupp.equivFunOnFinite.symm (fun i => x i / 2), ?_⟩
      change 2 • Finsupp.equivFunOnFinite.symm (fun i => x i / 2) = x
      rw [two_nsmul]
      ext i
      have hi := h' i
      simp only [Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
      omega
    · rintro ⟨y, rfl⟩
      change OMA.rank2_red n (2 • y) = 0
      funext i
      change (((2 • y) i : ℤ) : ZMod 2) = 0
      rw [two_nsmul, Finsupp.add_apply]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ⟨y i, by push_cast; ring⟩
  have hsurj : Function.Surjective (OMA.rank2_red n) := by
    intro v
    refine ⟨Finsupp.equivFunOnFinite.symm (fun i => ((v i).val : ℤ)), ?_⟩
    funext i
    change (((Finsupp.equivFunOnFinite.symm (fun i => ((v i).val : ℤ))) i : ℤ) : ZMod 2) = v i
    simp
  rw [← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

/-- The free group has no element of order two. -/
theorem OMA.rank2_free_ker (n : ℕ) :
    Nat.card (nsmulAddMonoidHom (α := Fin n →₀ ℤ) 2).ker = 1 := by
  have hbot : (nsmulAddMonoidHom (α := Fin n →₀ ℤ) 2).ker = ⊥ := by
    rw [AddMonoidHom.ker_eq_bot_iff]
    intro x y h
    change 2 • x = 2 • y at h
    rw [two_nsmul, two_nsmul] at h
    ext i
    have hi := DFunLike.congr_fun h i
    simp only [Finsupp.add_apply] at hi
    omega
  rw [hbot, AddSubgroup.card_bot]

/-- The rank of `ℤ ^ n × K` with `K` finite is `n` (rank-nullity for the first projection). -/
theorem OMA.rank2_finrank (n : ℕ) (K : Type*) [AddCommGroup K] [Finite K] :
    Module.finrank ℤ ((Fin n →₀ ℤ) × K) = n := by
  have hq := Submodule.finrank_quotient_add_finrank
    (LinearMap.ker (LinearMap.fst ℤ (Fin n →₀ ℤ) K))
  have hsurj : Function.Surjective (LinearMap.fst ℤ (Fin n →₀ ℤ) K) := LinearMap.fst_surjective
  have h1 : Module.finrank ℤ
      (((Fin n →₀ ℤ) × K) ⧸ LinearMap.ker (LinearMap.fst ℤ (Fin n →₀ ℤ) K)) = n := by
    rw [LinearEquiv.finrank_eq
      ((LinearMap.fst ℤ (Fin n →₀ ℤ) K).quotKerEquivOfSurjective hsurj)]
    simp
  have h2 : Module.finrank ℤ (LinearMap.ker (LinearMap.fst ℤ (Fin n →₀ ℤ) K)) = 0 := by
    rw [Module.finrank_eq_zero_iff]
    rintro ⟨⟨x, y⟩, hxy⟩
    have hx : x = 0 := LinearMap.mem_ker.1 hxy
    subst hx
    refine ⟨(Nat.card K : ℤ), by exact_mod_cast (Nat.card_pos (α := K)).ne', ?_⟩
    apply Subtype.ext
    change (Nat.card K : ℤ) • ((0 : Fin n →₀ ℤ), y) = 0
    rw [Prod.smul_mk, smul_zero, natCast_zsmul, card_nsmul_eq_zero']
    rfl
  omega

/-- For a finitely generated abelian group `A`:
`[A : 2A] = 2 ^ rank A * #A[2]`. -/
theorem OMA.rank2_key (A : Type) [AddCommGroup A] [Module.Finite ℤ A] :
    (nsmulAddMonoidHom (α := A) 2).range.index =
      2 ^ Module.finrank ℤ A * Nat.card (nsmulAddMonoidHom (α := A) 2).ker := by
  have hfg : AddGroup.FG A := Module.Finite.iff_addGroup_fg.1 inferInstance
  obtain ⟨n, ι, _, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  have hne : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have hfin : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) :=
    Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  rw [OMA.rank2_index_congr φ, OMA.rank2_ker_congr φ, OMA.rank2_index_prod, OMA.rank2_ker_prod,
    OMA.rank2_free_index, OMA.rank2_free_ker, OMA.rank2_finite, one_mul,
    LinearEquiv.finrank_eq φ.toIntLinearEquiv, OMA.rank2_finrank]

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H2_R1.H3 := by
  intro A B _ _ _ _ D T s r c m hT hD hs
  have hsle : ∀ n, s n ≤ Nat.card B := fun n =>
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hpow : ∀ k, s (m + k) = 2 ^ (c * k) * s m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := (hs (m + k) (by omega)).2
      rw [← add_assoc, hstep, ih, mul_add, mul_one, pow_add]
      ring
  have hc : c = 0 := by
    by_contra hc0
    have h1 := hpow (Nat.card B)
    have h2 := hsle (m + Nat.card B)
    have h3 : 0 < s m := (hs m le_rfl).1
    have h4 : Nat.card B < 2 ^ (c * Nat.card B) :=
      lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hc0)))
    have h6 : Nat.card B < s (m + Nat.card B) := by
      rw [h1]
      exact lt_of_lt_of_le h4 (Nat.le_mul_of_pos_right _ h3)
    exact absurd h2 (not_le.2 h6)
  have hD' : (nsmulAddMonoidHom (α := A) 2).range.index =
      2 ^ r * Nat.card (nsmulAddMonoidHom (α := A) 2).ker := hD
  have hT' : 0 < Nat.card (nsmulAddMonoidHom (α := A) 2).ker := hT
  rw [OMA.rank2_key A] at hD'
  have hpw : 2 ^ Module.finrank ℤ A = 2 ^ r := Nat.eq_of_mul_eq_mul_right hT' hD'
  have hr : Module.finrank ℤ A = r := Nat.pow_right_injective (le_refl 2) hpw
  omega
