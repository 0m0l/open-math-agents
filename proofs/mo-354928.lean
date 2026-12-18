import OMAStatements.S_mo_354928

namespace OMA.S_mo_354928

open scoped Matrix.Norms.Operator

universe u

private abbrev LeftSet (A : Type*) [Monoid A] := {a : A // ∃ b : A, b * a = 1}

private theorem isUnit_of_left_of_product {A : Type*} [Monoid A] {a b : A}
    (hba : b * a = 1) (hb : IsUnit b) : IsUnit a := by
  obtain ⟨v, h⟩ := hb
  subst b
  have ha : a = (↑v⁻¹ : A) := by
    calc
      a = ↑v⁻¹ * (↑v * a) := by simp [← mul_assoc]
      _ = ↑v⁻¹ := by simp [hba]
  rw [ha]
  exact (v⁻¹).isUnit

private theorem left_units_clopen {A : Type*} [NormedRing A] [CompleteSpace A] :
    IsClopen {a : LeftSet A | IsUnit a.val} := by
  let U : Set (LeftSet A) := {a | IsUnit a.val}
  change IsClopen U
  refine ⟨isOpen_compl_iff.mp ?_, Units.isOpen.preimage continuous_subtype_val⟩
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨b,hb⟩ := x.property
  have hnb : ¬ IsUnit b := fun h => hx (isUnit_of_left_of_product hb h)
  have ho : IsOpen {a : LeftSet A | IsUnit (b * a.val)} :=
    Units.isOpen.preimage (continuous_const.mul continuous_subtype_val)
  refine Filter.mem_of_superset (ho.mem_nhds ?_) ?_
  · simp [hb]
  · intro a ha hua
    obtain ⟨u, hu⟩ := hua
    apply hnb
    have heq : b = (b * a.val) * (↑u⁻¹ : A) := by rw [← hu]; simp [mul_assoc]
    rw [heq]
    exact IsUnit.mul ha (u⁻¹).isUnit

private abbrev RightSet (A : Type*) [Monoid A] := {a : A // ∃ b : A, a * b = 1}

private theorem isUnit_of_right_of_product {A : Type*} [Monoid A] {a b : A}
    (hab : a * b = 1) (hb : IsUnit b) : IsUnit a := by
  obtain ⟨v, h⟩ := hb
  subst b
  have ha : a = (↑v⁻¹ : A) := by
    calc
      a = (a * ↑v) * ↑v⁻¹ := by simp [mul_assoc]
      _ = ↑v⁻¹ := by simp [hab]
  rw [ha]
  exact (v⁻¹).isUnit

private theorem right_units_clopen {A : Type*} [NormedRing A] [CompleteSpace A] :
    IsClopen {a : RightSet A | IsUnit a.val} := by
  let U : Set (RightSet A) := {a | IsUnit a.val}
  change IsClopen U
  refine ⟨isOpen_compl_iff.mp ?_, Units.isOpen.preimage continuous_subtype_val⟩
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨b,hb⟩ := x.property
  have hnb : ¬ IsUnit b := fun h => hx (isUnit_of_right_of_product hb h)
  have ho : IsOpen {a : RightSet A | IsUnit (a.val * b)} :=
    Units.isOpen.preimage (continuous_subtype_val.mul continuous_const)
  refine Filter.mem_of_superset (ho.mem_nhds ?_) ?_
  · simp [hb]
  · intro a ha hua
    obtain ⟨u, hu⟩ := hua
    apply hnb
    have heq : b = (↑u⁻¹ : A) * (a.val * b) := by rw [← hu]; simp [← mul_assoc]
    rw [heq]
    exact IsUnit.mul (u⁻¹).isUnit ha

private theorem connectedComponentIn_subtype_units {R : Type*} [Monoid R] [TopologicalSpace R]
    (s : Set R) (hsub : {x : R | IsUnit x} ⊆ s)
    (hclopen : IsClopen {x : s | IsUnit x.val}) {x : R} (hx : IsUnit x) :
    connectedComponentIn s x = connectedComponentIn {x : R | IsUnit x} x := by
  apply Set.Subset.antisymm _ (connectedComponentIn_mono x hsub)
  apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (hsub hx))
  rw [connectedComponentIn_eq_image (hsub hx)]
  rintro _ ⟨y, hy, rfl⟩
  exact hclopen.connectedComponent_subset (x := (⟨x, hsub hx⟩ : s)) hx hy

private abbrev E := BoundedContinuousFunction ℕ ℂ
private abbrev B := SequenceOperators

private noncomputable def forwardShift : B :=
  BoundedContinuousFunction.compContinuousCLM ℂ ℂ ⟨Nat.pred, continuous_of_discreteTopology⟩

private noncomputable def backwardShift : B :=
  BoundedContinuousFunction.compContinuousCLM ℂ ℂ ⟨Nat.succ, continuous_of_discreteTopology⟩

private noncomputable def testVector : E :=
  BoundedContinuousFunction.mkOfDiscrete (fun n => if n = 0 then 1 else 0) 1 (by
    intro x y
    split_ifs <;> simp [dist_eq_norm])

private theorem shift_left_inv : backwardShift * forwardShift = 1 := by
  ext f n
  change f (Nat.pred (Nat.succ n)) = f n
  simp

private theorem shift_not_right_inv : forwardShift * backwardShift ≠ 1 := by
  intro h
  have hx := congrArg (fun F : B => F testVector 0) h
  change (0 : ℂ) = 1 at hx
  exact zero_ne_one hx

private theorem units_subset_oneSided {R : Type*} [Monoid R] (side : Side) :
    UnitSet R ⊆ OneSidedSet side := by
  intro a ha
  obtain ⟨b, hab, hba⟩ := isUnit_iff_exists.mp ha
  cases side
  · exact ⟨b, hba⟩
  · exact ⟨b, hab⟩

private theorem oneSided_units_clopen {R : Type*} [NormedRing R] [CompleteSpace R]
    (side : Side) : IsClopen {a : OneSidedSet (R := R) side | IsUnit a.val} := by
  cases side
  · exact left_units_clopen
  · exact right_units_clopen

private def pad {A : Type*} [Ring A] {n m : ℕ} (a : Square A n) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) A :=
  Matrix.fromBlocks a 0 0 1

private theorem pad_mul {A : Type*} [Ring A] {n m : ℕ} (a b : Square A n) :
    pad (m := m) (a * b) = pad a * pad b := by
  simp [pad, Matrix.fromBlocks_multiply]

private theorem pad_one {A : Type*} [Ring A] {n m : ℕ} :
    pad (m := m) (1 : Square A n) = 1 := Matrix.fromBlocks_one

private theorem pad_isUnit_iff {A : Type*} [Ring A] {n m : ℕ} (a : Square A n) :
    IsUnit (pad (m := m) a) ↔ IsUnit a := by
  constructor
  · rintro ⟨u, hu⟩
    let v : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) A := ↑u⁻¹
    have h₁ : pad a * v = 1 := by rw [← hu]; simp [v]
    have h₂ : v * pad a = 1 := by rw [← hu]; simp [v]
    have hone : (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) A).toBlocks₁₁ = 1 := by
      rw [← Matrix.fromBlocks_one]
      rfl
    refine isUnit_iff_exists.mpr ⟨v.toBlocks₁₁, ?_, ?_⟩
    · have h := congrArg Matrix.toBlocks₁₁ h₁
      rw [← Matrix.fromBlocks_toBlocks v] at h
      simpa [pad, Matrix.fromBlocks_multiply, hone] using h
    · have h := congrArg Matrix.toBlocks₁₁ h₂
      rw [← Matrix.fromBlocks_toBlocks v] at h
      simpa [pad, Matrix.fromBlocks_multiply, hone] using h
  · intro ha
    obtain ⟨b, hab, hba⟩ := isUnit_iff_exists.mp ha
    refine isUnit_iff_exists.mpr ⟨pad b, ?_, ?_⟩
    · rw [← pad_mul, hab, pad_one]
    · rw [← pad_mul, hba, pad_one]

private theorem stabilize_isUnit_iff {A : Type*} [Ring A] {n k : ℕ} (h : n ≤ k)
    (a : Square A n) : IsUnit (stabilize h a) ↔ IsUnit a := by
  let indices : Fin n ⊕ Fin (k - n) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  let e := Matrix.reindexRingEquiv A indices
  change IsUnit (e (pad a)) ↔ IsUnit a
  constructor
  · intro hu
    apply (pad_isUnit_iff (m := k - n) a).mp
    simpa [e] using hu.map e.symm
  · intro hu
    exact ((pad_isUnit_iff (m := k - n) a).mpr hu).map e

private theorem stabilize_mul {A : Type*} [Ring A] {n k : ℕ} (h : n ≤ k)
    (a b : Square A n) : stabilize h (a * b) = stabilize h a * stabilize h b := by
  let indices : Fin n ⊕ Fin (k - n) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  let e := Matrix.reindexRingEquiv A indices
  change e (pad (a * b)) = e (pad a) * e (pad b)
  rw [pad_mul, map_mul]

private theorem stabilize_one {A : Type*} [Ring A] {n k : ℕ} (h : n ≤ k) :
    stabilize h (1 : Square A n) = 1 := by
  let indices : Fin n ⊕ Fin (k - n) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  let e := Matrix.reindexRingEquiv A indices
  change e (pad 1) = 1
  rw [pad_one, map_one]

private theorem stabilize_mem {A : Type*} [Ring A] {n k : ℕ}
    (h : n ≤ k) (side : Side) {a : Square A n} (ha : a ∈ OneSidedSet side) :
    stabilize h a ∈ OneSidedSet side := by
  cases side
  · obtain ⟨b, hb⟩ := ha
    exact ⟨stabilize h b, by rw [← stabilize_mul, hb, stabilize_one]⟩
  · obtain ⟨b, hb⟩ := ha
    exact ⟨stabilize h b, by rw [← stabilize_mul, hb, stabilize_one]⟩

private theorem finite_component_comparison {A : Type*} [NormedRing A] [CompleteSpace A]
    (side : Side) {k : ℕ} {a : Square A k} (ha : IsUnit a) :
    connectedComponentIn (OneSidedSet side) a =
      connectedComponentIn (UnitSet (Square A k)) a :=
  connectedComponentIn_subtype_units _ (units_subset_oneSided side)
    (@oneSided_units_clopen (Square A k) Matrix.linftyOpNormedRing
      (Matrix.instCompleteSpace (Fin k) (Fin k) A) side) ha

private theorem stableConnected_comparison {A : Type*} [NormedRing A] [CompleteSpace A]
    (side : Side) {n m : ℕ} {a : Square A n} {b : Square A m} (hb : IsUnit b) :
    StableConnected (fun _ => OneSidedSet side) a b ↔
      StableConnected (fun k => UnitSet (Square A k)) a b := by
  simp only [StableConnected]
  apply exists_congr
  intro k
  apply exists_congr
  intro ha
  apply exists_congr
  intro hb'
  rw [finite_component_comparison side ((stabilize_isUnit_iff hb' b).mpr hb)]

private theorem unit_of_stableConnected {A : Type*} [NormedRing A] [CompleteSpace A]
    (side : Side) {n m : ℕ} {a : Square A n} {b : Square A m}
    (hb : IsUnit b) (h : StableConnected (fun _ => OneSidedSet side) a b) :
    IsUnit a := by
  obtain ⟨k, ha, hb', hc⟩ := (stableConnected_comparison side hb).mp h
  exact (stabilize_isUnit_iff ha a).mp
    (connectedComponentIn_subset (UnitSet (Square A k)) (stabilize hb' b) hc)

private theorem stableConnected_refl {A : Type*} [NormedRing A]
    (side : Side) {n : ℕ} {a : Square A n} (ha : a ∈ OneSidedSet side) :
    StableConnected (fun _ => OneSidedSet side) a a :=
  ⟨n, le_rfl, le_rfl, mem_connectedComponentIn (stabilize_mem le_rfl side ha)⟩

private theorem stableHasInverse_iff {A : Type*} [NormedRing A] [CompleteSpace A]
    (side : Side) {n : ℕ} {a : Square A n} (ha : a ∈ OneSidedSet side) :
    StableHasInverse side a ↔ IsUnit a := by
  constructor
  · rintro ⟨k, h, b, _, hab, hba⟩
    have hu := unit_of_stableConnected side isUnit_one hab
    have hv := unit_of_stableConnected side isUnit_one hba
    apply (stabilize_isUnit_iff h a).mp
    have hs := stabilize_mem h side ha
    cases side
    · obtain ⟨c, hc₁, _⟩ := isUnit_iff_exists.mp hu
      obtain ⟨d, hd⟩ := hs
      exact isUnit_iff_exists_and_exists.mpr
        ⟨⟨b * c, by rw [← mul_assoc, hc₁]⟩, ⟨d, hd⟩⟩
    · obtain ⟨c, _, hc₂⟩ := isUnit_iff_exists.mp hv
      obtain ⟨d, hd⟩ := hs
      exact isUnit_iff_exists_and_exists.mpr
        ⟨⟨d, hd⟩, ⟨c * b, by rw [mul_assoc, hc₂]⟩⟩
  · intro hu
    obtain ⟨b, hab, hba⟩ :=
      isUnit_iff_exists.mp ((stabilize_isUnit_iff (le_refl n) a).mpr hu)
    refine ⟨n, le_rfl, b, ?_, ?_, ?_⟩
    · exact units_subset_oneSided side (isUnit_iff_exists.mpr ⟨_, hba, hab⟩)
    · rw [hab]
      exact stableConnected_refl side (units_subset_oneSided side isUnit_one)
    · rw [hba]
      exact stableConnected_refl side (units_subset_oneSided side isUnit_one)

private theorem comparisonSurjective_iff {A : Type*} [NormedRing A] [CompleteSpace A]
    (side : Side) : ComparisonSurjective A side ↔ StablyFinite A := by
  constructor
  · intro hs n a b hba
    cases side
    · obtain ⟨m, c, hc, hconn⟩ := hs n a ⟨b, hba⟩
      obtain ⟨d, hd, _⟩ := isUnit_iff_exists.mp (unit_of_stableConnected .left hc hconn)
      rwa [left_inv_eq_right_inv hba hd]
    · obtain ⟨m, c, hc, hconn⟩ := hs n b ⟨a, hba⟩
      obtain ⟨d, _, hd⟩ := isUnit_iff_exists.mp (unit_of_stableConnected .right hc hconn)
      rwa [← left_inv_eq_right_inv hd hba]
  · intro hs n a ha
    refine ⟨n, a, ?_, stableConnected_refl side ha⟩
    cases side
    · obtain ⟨b, hb⟩ := ha
      exact isUnit_iff_exists.mpr ⟨b, hs n a b hb, hb⟩
    · obtain ⟨b, hb⟩ := ha
      exact isUnit_iff_exists.mpr ⟨b, hb, hs n b a hb⟩

private theorem sequenceOperators_not_stablyFinite : ¬ StablyFinite SequenceOperators := by
  intro hs
  let a : Square SequenceOperators 1 := Matrix.diagonal fun _ => forwardShift
  let b : Square SequenceOperators 1 := Matrix.diagonal fun _ => backwardShift
  have hba : b * a = 1 := by
    simp [b, a, Matrix.diagonal_mul_diagonal, shift_left_inv]
  have hab := congrArg (fun c : Square SequenceOperators 1 => c 0 0) (hs 1 a b hba)
  apply shift_not_right_inv
  simpa [a, b, Matrix.diagonal_mul_diagonal] using hab

open Matrix

section

variable {A ι : Type*} [Ring A] [Fintype ι] [DecidableEq ι]

private def upperShear (a : Matrix ι ι A) : (Matrix (ι ⊕ ι) (ι ⊕ ι) A)ˣ where
  val := fromBlocks 1 a 0 1
  inv := fromBlocks 1 (-a) 0 1
  val_inv := by simp [fromBlocks_multiply, fromBlocks_one]
  inv_val := by simp [fromBlocks_multiply, fromBlocks_one]

private def lowerShear (a : Matrix ι ι A) : (Matrix (ι ⊕ ι) (ι ⊕ ι) A)ˣ where
  val := fromBlocks 1 0 a 1
  inv := fromBlocks 1 0 (-a) 1
  val_inv := by simp [fromBlocks_multiply, fromBlocks_one]
  inv_val := by simp [fromBlocks_multiply, fromBlocks_one]

private def signedSwap (z : A) : (Matrix (ι ⊕ ι) (ι ⊕ ι) A)ˣ :=
  upperShear (Matrix.diagonal fun _ => z) * lowerShear (Matrix.diagonal fun _ => -z) *
    upperShear (Matrix.diagonal fun _ => z)

private theorem signedSwap_zero : (signedSwap (ι := ι) (0 : A)).val = 1 := by
  simp [signedSwap, upperShear, lowerShear, fromBlocks_one]

private theorem signedSwap_one : (signedSwap (ι := ι) (1 : A)).val =
    fromBlocks 0 1 (-1) 0 := by
  have hneg : (diagonal fun _ : ι => (-1 : A)) = -(1 : Matrix ι ι A) := by
    rw [← diagonal_neg, diagonal_one]
  simp [signedSwap, upperShear, lowerShear, fromBlocks_multiply, hneg]

private theorem inv_signedSwap_one : (signedSwap (ι := ι) (1 : A)).inv =
    fromBlocks 0 (-1) 1 0 := by
  simp [signedSwap, upperShear, lowerShear, fromBlocks_multiply, mul_assoc]

/-- Conjugation by the elementary signed swap exchanges the two diagonal blocks, within
any conjugation-invariant space containing the starting matrix. -/
private theorem swap_blocks_in_component [TopologicalSpace A] [IsTopologicalRing A] [PreconnectedSpace A]
    (s : Set (Matrix (ι ⊕ ι) (ι ⊕ ι) A))
    (hconj : ∀ (u : (Matrix (ι ⊕ ι) (ι ⊕ ι) A)ˣ) {m}, m ∈ s →
      u.val * m * u.inv ∈ s)
    {a b : Matrix ι ι A} (hab : fromBlocks a 0 0 b ∈ s) :
    fromBlocks b 0 0 a ∈ connectedComponentIn s (fromBlocks a 0 0 b) := by
  let f : A → Matrix (ι ⊕ ι) (ι ⊕ ι) A :=
    fun z => (signedSwap (ι := ι) z).val * fromBlocks a 0 0 b *
      (signedSwap (ι := ι) z).inv
  have hf : Continuous f := by
    change Continuous (fun z : A => (signedSwap (ι := ι) z).val *
      fromBlocks a 0 0 b * (signedSwap (ι := ι) z).inv)
    simp only [signedSwap, Units.val_mul, upperShear, lowerShear]
    fun_prop
  have h0 : f 0 = fromBlocks a 0 0 b := by
    have hInv : (signedSwap (ι := ι) (0 : A)).inv = 1 := by
      have h := (signedSwap (ι := ι) (0 : A)).val_inv
      rw [signedSwap_zero, one_mul] at h
      exact h
    dsimp only [f]
    rw [signedSwap_zero, hInv, one_mul, mul_one]
  have h1 : f 1 = fromBlocks b 0 0 a := by
    dsimp only [f]
    rw [signedSwap_one, inv_signedSwap_one]
    simp [fromBlocks_multiply]
  refine (isPreconnected_range hf).subset_connectedComponentIn ⟨0, h0⟩ ?_ ⟨1, h1⟩
  rintro _ ⟨z, rfl⟩
  exact hconj (signedSwap z) hab

/-- Products of stabilizations commute up to connected component. -/
private theorem commute_after_block_stabilization
    [TopologicalSpace A] [IsTopologicalRing A] [PreconnectedSpace A]
    (s : Set (Matrix (ι ⊕ ι) (ι ⊕ ι) A))
    (hconj : ∀ (u : (Matrix (ι ⊕ ι) (ι ⊕ ι) A)ˣ) {m}, m ∈ s → u.val * m * u.inv ∈ s)
    (hmul : ∀ {a b}, a ∈ s → b ∈ s → a * b ∈ s)
    {a b : Matrix ι ι A}
    (ha : fromBlocks a 0 0 1 ∈ s) (hb : fromBlocks b 0 0 1 ∈ s) :
    fromBlocks (a * b) 0 0 1 ∈ connectedComponentIn s (fromBlocks (b * a) 0 0 1) := by
  let da : Matrix (ι ⊕ ι) (ι ⊕ ι) A := fromBlocks a 0 0 1
  let db : Matrix (ι ⊕ ι) (ι ⊕ ι) A := fromBlocks b 0 0 1
  let db' : Matrix (ι ⊕ ι) (ι ⊕ ι) A := fromBlocks 1 0 0 b
  have hSwap : db' ∈ connectedComponentIn s db := swap_blocks_in_component s hconj hb
  have hL : (fun m => da * m) '' s ⊆ s := by
    rintro _ ⟨m, hm, rfl⟩
    exact hmul ha hm
  have hR : (fun m => m * da) '' s ⊆ s := by
    rintro _ ⟨m, hm, rfl⟩
    exact hmul hm ha
  have hLeft : da * db' ∈ connectedComponentIn s (da * db) :=
    connectedComponentIn_mono _ hL <|
      (continuous_const.mul continuous_id).continuousOn.mapsTo_connectedComponentIn hb hSwap
  have hRight : db' * da ∈ connectedComponentIn s (db * da) :=
    connectedComponentIn_mono _ hR <|
      (continuous_id.mul continuous_const).continuousOn.mapsTo_connectedComponentIn hb hSwap
  have hComm : da * db' = db' * da := by simp [da, db', fromBlocks_multiply]
  rw [← hComm] at hRight
  have hComp := (connectedComponentIn_eq hRight).trans (connectedComponentIn_eq hLeft).symm
  have hm : da * db ∈ connectedComponentIn s (db * da) := by
    rw [hComp]
    exact mem_connectedComponentIn (hmul ha hb)
  simpa [da, db, fromBlocks_multiply] using hm

end


private theorem oneSided_mul {R : Type*} [Monoid R] (side : Side) {a b : R}
    (ha : a ∈ OneSidedSet side) (hb : b ∈ OneSidedSet side) :
    a * b ∈ OneSidedSet side := by
  cases side with
  | left =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨b' * a', calc
      (b' * a') * (a * b) = b' * (a' * a) * b := by simp only [mul_assoc]
      _ = 1 := by simp [ha, hb]⟩
  | right =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨b' * a', calc
      (a * b) * (b' * a') = a * (b * b') * a' := by simp only [mul_assoc]
      _ = 1 := by simp [ha, hb]⟩

private theorem oneSided_fromBlocks {R ι κ : Type*} [Ring R] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (side : Side) {a : Matrix ι ι R}
    (ha : a ∈ OneSidedSet side) :
    fromBlocks a 0 0 (1 : Matrix κ κ R) ∈ OneSidedSet side := by
  cases side <;> obtain ⟨b, hb⟩ := ha <;>
    exact ⟨fromBlocks b 0 0 1, by simp [fromBlocks_multiply, hb, fromBlocks_one]⟩

private theorem oneSided_map {R S : Type*} [Monoid R] [Monoid S] (i : R →* S)
    (side : Side) {a : R} (ha : a ∈ OneSidedSet side) : i a ∈ OneSidedSet side := by
  cases side <;> obtain ⟨b, hb⟩ := ha <;> exact ⟨i b, by rw [← map_mul, hb, map_one]⟩

private theorem stable_mul_comm (side : Side) {A : Type*} [NormedRing A] [PreconnectedSpace A]
    {n : ℕ} {a b : Square A n} (ha : a ∈ OneSidedSet side) (hb : b ∈ OneSidedSet side) :
    StableConnected (fun _ => OneSidedSet side) (a * b) (b * a) := by
  let k := n + n
  let hn : n ≤ k := Nat.le_add_right n n
  let e : Fin n ⊕ Fin (k - n) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  have heq : k - n = n := Nat.add_sub_cancel_left n n
  let e' : Fin n ⊕ Fin n ≃ Fin k := (Equiv.sumCongr (.refl _) (finCongr heq.symm)).trans e
  let f := Matrix.reindexRingEquiv A e'
  have hf : Continuous f := continuous_id.matrix_reindex e' e'
  have hfStab (m : Square A n) : f (fromBlocks m 0 0 (1 : Square A n)) = stabilize hn m := by
    change Matrix.reindex e' e' (fromBlocks m 0 0 (1 : Square A n)) = _
    rw [stabilize]
    ext i j
    change (fromBlocks m 0 0 (1 : Square A n)) (e'.symm i) (e'.symm j) =
      (fromBlocks m 0 0 (1 : Square A (k - n))) (e.symm i) (e.symm j)
    rcases hi : e.symm i with i' | i' <;> rcases hj : e.symm j with j' | j' <;>
      simp [e', hi, hj, Matrix.one_apply]
  let s := OneSidedSet side (R := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) A)
  have hSwap := commute_after_block_stabilization s
    (fun u {_} hm => oneSided_mul side
      (oneSided_mul side (units_subset_oneSided side u.isUnit) hm)
      (units_subset_oneSided side (u⁻¹).isUnit)) (oneSided_mul side) (oneSided_fromBlocks side ha)
    (oneSided_fromBlocks side hb)
  have hBs : fromBlocks (b * a) 0 0 (1 : Square A n) ∈ s :=
    oneSided_fromBlocks side (oneSided_mul side hb ha)
  have hfS : f '' s ⊆ OneSidedSet side := by
    rintro _ ⟨m, hm, rfl⟩
    exact oneSided_map f.toMonoidHom side hm
  have hc := connectedComponentIn_mono _ hfS (hf.continuousOn.mapsTo_connectedComponentIn hBs hSwap)
  exact ⟨k, hn, hn, by simpa only [hfStab] using hc⟩

private theorem stabilize_apply {A : Type*} [Ring A] {n k : ℕ} (h : n ≤ k)
    (a : Square A n) (i j : Fin k) :
    stabilize h a i j =
      if hi : i.val < n then
        if hj : j.val < n then a ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if j.val < n then 0 else (1 : Square A k) i j := by
  let e : Fin n ⊕ Fin (k - n) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  have heL (x : Fin n) : (e (Sum.inl x)).val = x.val := rfl
  have heR (x : Fin (k - n)) : (e (Sum.inr x)).val = n + x.val := rfl
  have hleft (x : Fin n) : (e (Sum.inl x)).val < n := by rw [heL]; exact x.isLt
  have hright (x : Fin (k - n)) : ¬ (e (Sum.inr x)).val < n := by rw [heR]; omega
  have hleft_cast (x : Fin n) : (⟨(e (Sum.inl x)).val, hleft x⟩ : Fin n) = x := by
    exact Fin.ext (heL x)
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  change (fromBlocks a 0 0 (1 : Square A (k - n))) (e.symm (e i)) (e.symm (e j)) = _
  rw [e.symm_apply_apply, e.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · simp [hleft, hleft_cast]
  · simp [hleft, hright]
  · simp [hleft, hright]
  · simp [hright, Matrix.one_apply]

private theorem stabilize_refl {A : Type*} [Ring A] {n : ℕ} (a : Square A n) :
    stabilize (Nat.le_refl n) a = a := by
  ext i j
  simp [stabilize_apply, i.isLt, j.isLt]

private theorem stabilize_stabilize {A : Type*} [Ring A] {n k l : ℕ} (h : n ≤ k) (g : k ≤ l)
    (a : Square A n) : stabilize g (stabilize h a) = stabilize (h.trans g) a := by
  ext i j
  rw [stabilize_apply, stabilize_apply]
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · rw [dif_pos hi, dif_pos hj, stabilize_apply]
    simp [Matrix.one_apply, Fin.ext_iff]
  · rw [dif_pos hi, dif_neg hj]
    have hne : i ≠ j := by intro h; exact hj (h ▸ hi)
    split
    · have hj' : ¬ j.val < n := by omega
      simp [hj']
    · have hj' : ¬ j.val < n := by omega
      simp [hj', hne]
  · rw [dif_neg hi, if_pos hj]
    have hi' : ¬ i.val < n := by omega
    have hne : i ≠ j := by intro h; exact hi (h.symm ▸ hj)
    simp [hi', hne]
  · have hi' : ¬ i.val < n := by omega
    have hj' : ¬ j.val < n := by omega
    simp [hi, hj, hi', hj']

private theorem continuous_stabilize {A : Type*} [NormedRing A] {n k : ℕ} (h : n ≤ k) :
    Continuous (stabilize (A := A) h) := by
  let e : Fin n ⊕ Fin (k - n) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  change Continuous (fun a : Square A n =>
    Matrix.reindex e e (fromBlocks a 0 0 (1 : Square A (k - n))))
  exact (Continuous.matrix_fromBlocks continuous_id continuous_const continuous_const continuous_const).matrix_reindex e e

private theorem component_at_larger_size {A : Type*} [NormedRing A]
    {spaces : (k : ℕ) → Set (Square A k)}
    (hMap : ∀ {k l : ℕ} (h : k ≤ l), Set.MapsTo (stabilize h) (spaces k) (spaces l))
    {k l : ℕ} (h : k ≤ l) {a b : Square A k}
    (hab : a ∈ connectedComponentIn (spaces k) b) :
    stabilize h a ∈ connectedComponentIn (spaces l) (stabilize h b) := by
  have hb : b ∈ spaces k := connectedComponentIn_nonempty_iff.mp ⟨a, hab⟩
  exact connectedComponentIn_mono _ (Set.mapsTo_iff_image_subset.mp (hMap h)) <|
    (continuous_stabilize h).continuousOn.mapsTo_connectedComponentIn hb hab

private theorem stableConnected_equivalence {A : Type*} [NormedRing A]
    {spaces : (k : ℕ) → Set (Square A k)}
    (hMap : ∀ {k l : ℕ} (h : k ≤ l), Set.MapsTo (stabilize h) (spaces k) (spaces l)) :
    Equivalence (fun a b : Sigma (fun n => spaces n) => StableConnected spaces a.2.val b.2.val) := by
  constructor
  · rintro ⟨n, a, ha⟩
    exact ⟨n, le_rfl, le_rfl, by simpa [stabilize_refl] using mem_connectedComponentIn ha⟩
  · rintro ⟨n, a, _⟩ ⟨m, b, hb⟩ ⟨k, haK, hbK, hab⟩
    refine ⟨k, hbK, haK, ?_⟩
    rw [← connectedComponentIn_eq hab]
    exact mem_connectedComponentIn (hMap hbK hb)
  · rintro ⟨n, a, _⟩ ⟨m, b, _⟩ ⟨l, c, _⟩ ⟨k, haK, hbK, hab⟩ ⟨j, hbJ, hcJ, hbc⟩
    let p := max k j
    have hkP : k ≤ p := Nat.le_max_left k j
    have hjP : j ≤ p := Nat.le_max_right k j
    have hab' := component_at_larger_size hMap hkP hab
    have hbc' := component_at_larger_size hMap hjP hbc
    rw [stabilize_stabilize, stabilize_stabilize] at hab' hbc'
    exact ⟨p, haK.trans hkP, hcJ.trans hjP, by rwa [connectedComponentIn_eq hbc']⟩

private theorem component_mul {R : Type*} [Monoid R] [TopologicalSpace R] [ContinuousMul R]
    {s : Set R} (hMul : ∀ {a b : R}, a ∈ s → b ∈ s → a * b ∈ s) {a b c d : R}
    (hab : a ∈ connectedComponentIn s b) (hcd : c ∈ connectedComponentIn s d) :
    a * c ∈ connectedComponentIn s (b * d) := by
  have ha := connectedComponentIn_subset s b hab
  have hb := connectedComponentIn_nonempty_iff.mp ⟨a, hab⟩
  have hd := connectedComponentIn_nonempty_iff.mp ⟨c, hcd⟩
  have hRight : (fun x => x * d) '' s ⊆ s := by
    rintro _ ⟨x, hx, rfl⟩
    exact hMul hx hd
  have hLeft : (fun x => a * x) '' s ⊆ s := by
    rintro _ ⟨x, hx, rfl⟩
    exact hMul ha hx
  have hMid : a * d ∈ connectedComponentIn s (b * d) :=
    connectedComponentIn_mono _ hRight
      ((continuous_id.mul continuous_const).continuousOn.mapsTo_connectedComponentIn hb hab)
  rw [connectedComponentIn_eq hMid]
  exact connectedComponentIn_mono _ hLeft
    ((continuous_const.mul continuous_id).continuousOn.mapsTo_connectedComponentIn hd hcd)

private theorem stableConnected_mul {A : Type*} [NormedRing A]
    {spaces : (k : ℕ) → Set (Square A k)}
    (hMap : ∀ {k l : ℕ} (h : k ≤ l), Set.MapsTo (stabilize h) (spaces k) (spaces l))
    (hMul : ∀ {k : ℕ} {a b : Square A k}, a ∈ spaces k → b ∈ spaces k → a * b ∈ spaces k)
    (hStabMul : ∀ {k l : ℕ} (h : k ≤ l) (a b : Square A k),
      stabilize h (a * b) = stabilize h a * stabilize h b)
    {n m : ℕ} {a c : Square A n} {b d : Square A m}
    (hab : StableConnected spaces a b) (hcd : StableConnected spaces c d) :
    StableConnected spaces (a * c) (b * d) := by
  obtain ⟨k, hnK, hmK, hab⟩ := hab
  obtain ⟨j, hnJ, hmJ, hcd⟩ := hcd
  let p := max k j
  have hkP : k ≤ p := Nat.le_max_left k j
  have hjP : j ≤ p := Nat.le_max_right k j
  have hab' := component_at_larger_size hMap hkP hab
  have hcd' := component_at_larger_size hMap hjP hcd
  rw [stabilize_stabilize, stabilize_stabilize] at hab' hcd'
  refine ⟨p, hnK.trans hkP, hmK.trans hkP, ?_⟩
  simp only [hStabMul]
  exact component_mul hMul hab' hcd'

end OMA.S_mo_354928

open OMA.S_mo_354928

theorem OMA.solution : type_of% @OMA.S_mo_354928.main := by
  intro side
  constructor
  · intro A _ _
    refine ⟨stableConnected_equivalence (fun h _ ha => stabilize_mem h side ha), ?_,
      fun _ _ ha => finite_component_comparison side ha,
      fun _ _ _ _ _ hb => stableConnected_comparison side hb,
      fun _ _ _ ha hb => stable_mul_comm side ha hb,
      fun _ _ ha => stableHasInverse_iff side ha, comparisonSurjective_iff side⟩
    intro _ _ _ _ _ _ hab hcd
    exact stableConnected_mul (fun h _ ha => stabilize_mem h side ha)
      (fun ha hb => oneSided_mul side ha hb) (fun h a b => stabilize_mul h a b) hab hcd
  · exact fun hs => sequenceOperators_not_stablyFinite
      ((comparisonSurjective_iff (A := SequenceOperators) side).mp hs)
