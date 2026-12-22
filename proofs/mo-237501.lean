import OMAStatements.S_mo_237501

/- Crux
private theorem dense_idempotents {R S : Type*} [Ring R] [Algebra ℂ R] [UniformSpace R]
    [IsUniformAddGroup R] [CompleteSpace R] [TopologicalSpace.MetrizableSpace R]
    [LocallyConvexSpace ℝ R] [IsTopologicalRing R] [ContinuousSMul ℂ R]
    [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    (f : R →ₐ[ℂ] S) (hi : Function.Injective f) (hc : Continuous f) (hd : DenseRange f)
    (hf : ∀ x, IsUnit (f x) → IsUnit x)
    (n : ℕ) (e : Q S n) (U : Set (Matrix (Fin n) (Fin n) S))
    (hU : IsOpen U) (he : e.val ∈ U) :
    ∃ p : Q R n, (mapQ f.toRingHom p).val ∈ U
-/

open OMA.S_mo_237501
open scoped Matrix.Norms.Operator Topology Uniformity Interval
open Filter
open Matrix

noncomputable section

private theorem denseRange_matrix {R S : Type*} [Semiring R] [Semiring S]
    [TopologicalSpace S] (f : R →+* S) (hf : DenseRange f)
    (n : Type*) [Fintype n] [DecidableEq n] :
    DenseRange (f.mapMatrix (m := n)) := by
  exact DenseRange.piMap fun _ => DenseRange.piMap fun _ => hf

private theorem injective_matrix {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (hf : Function.Injective f)
    (n : Type*) [Fintype n] [DecidableEq n] :
    Function.Injective (f.mapMatrix (m := n)) := by
  intro a b h
  ext i j
  exact hf (congrArg (fun m : Matrix n n S => m i j) h)

private theorem isUnit_of_left_mul {R S : Type*} [Monoid R] [Monoid S]
    (f : R →* S) (hf : Function.Injective f) {x y : R}
    (hx : IsUnit (f x)) (hy : IsUnit (y * x)) : IsUnit x := by
  let z := (↑hy.unit⁻¹ : R) * y
  have hzx : z * x = 1 := by
    rw [show z = ↑hy.unit⁻¹ * y from rfl, mul_assoc, IsUnit.val_inv_mul]
  have hfx : f z * f x = 1 := by rw [← map_mul, hzx, map_one]
  have hzf : f z = ↑hx.unit⁻¹ := by
    calc
      f z = (f z * f x) * ↑hx.unit⁻¹ := by
        rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
      _ = _ := by rw [hfx, one_mul]
  have hxz : x * z = 1 := hf (by rw [map_mul, map_one, hzf, IsUnit.mul_val_inv])
  exact ⟨⟨x, z, hxz, hzx⟩, rfl⟩

private def blockUpperUnit {R m n : Type*} [Ring R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (b : Matrix m n R) :
    (Matrix (m ⊕ n) (m ⊕ n) R)ˣ where
  val := fromBlocks 1 b 0 1
  inv := fromBlocks 1 (-b) 0 1
  val_inv := by rw [fromBlocks_multiply]; simp [fromBlocks_one]
  inv_val := by rw [fromBlocks_multiply]; simp [fromBlocks_one]

private def blockLowerUnit {R m n : Type*} [Ring R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (c : Matrix n m R) :
    (Matrix (m ⊕ n) (m ⊕ n) R)ˣ where
  val := fromBlocks 1 0 c 1
  inv := fromBlocks 1 0 (-c) 1
  val_inv := by rw [fromBlocks_multiply]; simp [fromBlocks_one]
  inv_val := by rw [fromBlocks_multiply]; simp [fromBlocks_one]

private theorem blockDiag_isUnit {R m n : Type*} [Ring R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {a : Matrix m m R} {d : Matrix n n R} (ha : IsUnit a) :
    IsUnit (fromBlocks a 0 0 d) ↔ IsUnit d := by
  constructor
  · intro h
    rcases h with ⟨u, hu⟩
    let x := (↑u⁻¹ : Matrix (m ⊕ n) (m ⊕ n) R)
    have hl : fromBlocks a 0 0 d * x = 1 := by
      rw [← hu]
      exact Units.mul_inv u
    have hr : x * fromBlocks a 0 0 d = 1 := by
      rw [← hu]
      exact Units.inv_mul u
    rw [← Matrix.fromBlocks_toBlocks x, fromBlocks_multiply] at hl hr
    have h22 : (1 : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂ = 1 := by
      rw [← fromBlocks_one]
      rfl
    refine ⟨⟨d, x.toBlocks₂₂, ?_, ?_⟩, rfl⟩
    · simpa only [toBlocks_fromBlocks₂₂, Matrix.zero_mul, zero_add, h22]
        using congrArg Matrix.toBlocks₂₂ hl
    · simpa only [toBlocks_fromBlocks₂₂, Matrix.mul_zero, zero_add, h22]
        using congrArg Matrix.toBlocks₂₂ hr
  · intro hd
    refine ⟨⟨fromBlocks a 0 0 d, fromBlocks ↑ha.unit⁻¹ 0 0 ↑hd.unit⁻¹, ?_, ?_⟩, rfl⟩
    · rw [fromBlocks_multiply]
      simp [IsUnit.mul_val_inv, fromBlocks_one]
    · rw [fromBlocks_multiply]
      simp [IsUnit.val_inv_mul, fromBlocks_one]

private theorem block_schur {R m n : Type*} [Ring R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (a : Matrix m m R) (b : Matrix m n R) (c : Matrix n m R) (d : Matrix n n R)
    [Invertible a] :
    IsUnit (fromBlocks a b c d) ↔ IsUnit (d - c * ⅟a * b) := by
  let L := blockLowerUnit (c * ⅟a)
  let U := blockUpperUnit (⅟a * b)
  have h : fromBlocks a b c d = L.val * fromBlocks a 0 0 (d - c * ⅟a * b) * U.val := by
    change _ = fromBlocks 1 0 (c * ⅟a) 1 *
      fromBlocks a 0 0 (d - c * ⅟a * b) * fromBlocks 1 (⅟a * b) 0 1
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, invOf_mul_self]
    rw [← Matrix.mul_assoc a, mul_invOf_self, Matrix.one_mul, add_sub_cancel]
  rw [h, Units.isUnit_mul_units, Units.isUnit_units_mul, blockDiag_isUnit (isUnit_of_invertible a)]

set_option maxHeartbeats 250000 in
private theorem matrix_pivot {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (hf : ∀ x, IsUnit (f x) → IsUnit x)
    {n : ℕ}
    (hn : ∀ x : Matrix (Fin n) (Fin n) R, IsUnit (f.mapMatrix x) → IsUnit x)
    (a : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R)
    (ha : IsUnit (f.mapMatrix a)) (hp : IsUnit (f (a (.inl 0) (.inl 0)))) :
    IsUnit a := by
  let P := a.toBlocks₁₁
  let Q := a.toBlocks₁₂
  let T := a.toBlocks₂₁
  let D := a.toBlocks₂₂
  have hP : IsUnit P := by
    apply (MulEquiv.isUnit_map (Matrix.uniqueRingEquiv (m := Fin 1) (A := R))).mp
    exact hf _ hp
  let hInvP : Invertible P := hP.invertible
  let hInvFP : Invertible (f.mapMatrix P) := Invertible.map f.mapMatrix P
  have hAB : IsUnit (fromBlocks (f.mapMatrix P) (Q.map f) (T.map f) (f.mapMatrix D)) := by
    change IsUnit (fromBlocks (P.map f) (Q.map f) (T.map f) (D.map f))
    dsimp only [P, Q, T, D]
    rw [← Matrix.fromBlocks_map, Matrix.fromBlocks_toBlocks]
    exact ha
  have hschur : IsUnit (f.mapMatrix D - T.map f * ⅟(f.mapMatrix P) * Q.map f) :=
    (block_schur (f.mapMatrix P) _ _ _).mp hAB
  have hval : (⅟P).map f = ⅟(f.mapMatrix P) :=
    @map_invOf _ _ _ _ _ _ _ (f.mapMatrix (m := Fin 1)) P hInvP hInvFP
  have hs : IsUnit (D - T * ⅟P * Q) := by
    refine hn _ ?_
    have hmul : (T * ⅟P * Q).map f = T.map f * ⅟(f.mapMatrix P) * Q.map f := by
      rw [Matrix.map_mul, Matrix.map_mul, hval]
    rw [map_sub]
    change IsUnit (f.mapMatrix D - (T * ⅟P * Q).map f)
    rwa [hmul]
  have h : IsUnit (fromBlocks P Q T D) :=
    (block_schur P Q T D).mpr hs
  simpa only [P, Q, T, D, Matrix.fromBlocks_toBlocks] using h

private theorem matrix_units_open {S : Type*} [NormedRing S] [CompleteSpace S] (n : ℕ) :
    IsOpen {a : Matrix (Fin n) (Fin n) S | IsUnit a} := by
  let matNorm : NormedRing (Matrix (Fin n) (Fin n) S) := Matrix.linftyOpNormedRing
  have matComplete : @CompleteSpace _ matNorm.toMetricSpace.toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → S))
  exact @Units.isOpen _ matNorm (by
    letI : NormedRing (Matrix (Fin n) (Fin n) S) := matNorm
    letI : @CompleteSpace _ matNorm.toMetricSpace.toUniformSpace := matComplete
    infer_instance)

private theorem matrix_reflect_units {R S : Type*} [Ring R] [NormedRing S] [CompleteSpace S]
    (f : R →+* S) (hi : Function.Injective f) (hd : DenseRange f)
    (hf : ∀ x, IsUnit (f x) → IsUnit x) :
    ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) R), IsUnit (f.mapMatrix x) → IsUnit x := by
  intro n
  induction n with
  | zero =>
      intro x _
      have h : x = 1 := Subsingleton.elim _ _
      rw [h]
      exact isUnit_one
  | succ n hn =>
      intro x hx
      let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
        finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
      let i₀ := e (.inl 0)
      let V : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) S) :=
        {a | IsUnit a} ∩ {a | IsUnit (a i₀ i₀)}
      have hV : IsOpen V :=
        (matrix_units_open (n + 1)).inter (Units.isOpen.preimage (continuous_id.matrix_elem _ _))
      have h1 : 1 ∈ V := ⟨isUnit_one, by simp⟩
      let U := (fun y : Matrix (Fin (n + 1)) (Fin (n + 1)) S => y * f.mapMatrix x) ⁻¹' V
      have hU : IsOpen U := hV.preimage (continuous_id.mul continuous_const)
      have hmem : (↑hx.unit⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) S) ∈ U := by
        change (↑hx.unit⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) S) * f.mapMatrix x ∈ V
        rwa [IsUnit.val_inv_mul]
      obtain ⟨y, hzU⟩ := (denseRange_matrix f hd _).exists_mem_open hU ⟨_, hmem⟩
      have hy : f.mapMatrix (y * x) ∈ V := by
        simpa only [U, Set.mem_preimage, map_mul] using hzU
      have htarget : IsUnit (y * x) := by
        let gR := Matrix.reindexRingEquiv R e.symm
        let gS := Matrix.reindexRingEquiv S e.symm
        have heq : f.mapMatrix (gR (y * x)) = gS (f.mapMatrix (y * x)) := rfl
        have hu : IsUnit (f.mapMatrix (gR (y * x))) := heq ▸ hy.1.map gS
        have hp : IsUnit (f (gR (y * x) (.inl 0) (.inl 0))) := hy.2
        exact (MulEquiv.isUnit_map gR).mp (matrix_pivot f hf hn _ hu hp)
      exact isUnit_of_left_mul f.mapMatrix.toMonoidHom (injective_matrix f hi _) hx htarget

private def intertwiner {R : Type*} [Ring R] (p q x : R) : R :=
  p * x * q + (1 - p) * x * (1 - q)

private theorem intertwiner_comm {R : Type*} [Ring R] {p q : R}
    (hp : p * p = p) (hq : q * q = q) (x : R) :
    p * intertwiner p q x = intertwiner p q x * q := by
  have hp' : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  have hq' : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq, sub_self]
  calc
    p * intertwiner p q x = p * x * q := by
      simp only [intertwiner, mul_add, ← mul_assoc, hp, hp', zero_mul, add_zero]
    _ = intertwiner p q x * q := by
      simp only [intertwiner, add_mul, mul_assoc, hq, hq', mul_zero, add_zero]

private theorem intertwiner_eq {R : Type*} [Ring R] {p q x : R}
    (hq : q * q = q) (h : p * x = x * q) : intertwiner p q x = x := by
  have hq' : (1 - q) * (1 - q) = 1 - q := by
    rw [sub_mul, one_mul, mul_sub q, mul_one, hq, sub_self, sub_zero]
  have h' : (1 - p) * x = x * (1 - q) := by rw [sub_mul, one_mul, h, mul_sub, mul_one]
  simp only [intertwiner, h, h', mul_assoc, hq, hq']
  rw [mul_sub, mul_one, add_sub_cancel]

private theorem map_intertwiner {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (p q x : R) :
    f (intertwiner p q x) = intertwiner (f p) (f q) (f x) := by
  simp only [intertwiner, map_add, map_mul, map_sub, map_one]

private theorem reflect_intertwiner {R S : Type*} [Ring R] [NormedRing S] [CompleteSpace S]
    (f : R →+* S) (hi : Function.Injective f) (hd : DenseRange f)
    (hf : ∀ x, IsUnit (f x) → IsUnit x) {n : ℕ}
    (p q : Matrix (Fin n) (Fin n) R) (hp : p * p = p) (hq : q * q = q)
    (g : (Matrix (Fin n) (Fin n) S)ˣ)
    (hg : f.mapMatrix p * g.val = g.val * f.mapMatrix q) :
    ∃ u : (Matrix (Fin n) (Fin n) R)ˣ, p * u.val = u.val * q := by
  let t : Matrix (Fin n) (Fin n) S → Matrix (Fin n) (Fin n) S :=
    intertwiner (f.mapMatrix p) (f.mapMatrix q)
  have ht : Continuous t :=
    ((continuous_const.mul continuous_id).mul continuous_const).add
      ((continuous_const.mul continuous_id).mul continuous_const)
  have hU := (matrix_units_open (S := S) n).preimage ht
  have hq' : f.mapMatrix q * f.mapMatrix q = f.mapMatrix q := by rw [← map_mul, hq]
  have hg' : g.val ∈ t ⁻¹' {a | IsUnit a} := by
    change IsUnit (intertwiner (f.mapMatrix p) (f.mapMatrix q) g.val)
    rw [intertwiner_eq hq' hg]
    exact g.isUnit
  obtain ⟨x, hx⟩ := (denseRange_matrix f hd _).exists_mem_open hU ⟨_, hg'⟩
  have hu : IsUnit (intertwiner p q x) := matrix_reflect_units f hi hd hf n _ (by
    rw [map_intertwiner]
    exact hx)
  exact ⟨hu.unit, intertwiner_comm hp hq x⟩

private def diagonalUnit {R m n : Type*} [Semiring R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (u : (Matrix m m R)ˣ) (v : (Matrix n n R)ˣ) :
    (Matrix (m ⊕ n) (m ⊕ n) R)ˣ where
  val := fromBlocks u.val 0 0 v.val
  inv := fromBlocks u.inv 0 0 v.inv
  val_inv := by rw [fromBlocks_multiply]; simp [fromBlocks_one]
  inv_val := by rw [fromBlocks_multiply]; simp [fromBlocks_one]

private theorem blockSum_conj {R : Type*} [Semiring R] {m n : ℕ}
    {p p' : Q R m} {q q' : Q R n}
    (hp : IsConj p.val p'.val) (hq : IsConj q.val q'.val) :
    IsConj (blockSum p q).val (blockSum p' q').val := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hq
  have h : IsConj (fromBlocks p.val 0 0 q.val) (fromBlocks p'.val 0 0 q'.val) := by
    refine ⟨diagonalUnit u v, ?_⟩
    change fromBlocks u.val 0 0 v.val * fromBlocks p.val 0 0 q.val =
      fromBlocks p'.val 0 0 q'.val * fromBlocks u.val 0 0 v.val
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hu.eq, hv.eq]
  exact (Matrix.reindexRingEquiv R finSumFinEquiv).toMonoidHom.map_isConj h

private theorem stabilize_conj {R : Type*} [Semiring R] {n k : ℕ} {p q : Q R n}
    (hn : n ≤ k) (h : IsConj p.val q.val) :
    IsConj (stabilize p k hn) (stabilize q k hn) := by
  exact (Matrix.reindexRingEquiv R (finCongr (Nat.add_sub_of_le hn))).toMonoidHom.map_isConj
    (blockSum_conj h (IsConj.refl (zeroIdempotent R (k - n)).val))

private theorem stable_of_conj {R : Type*} [Semiring R] {n : ℕ} {p q : Q R n}
    (h : IsConj p.val q.val) : StablySimilar (⟨n, p⟩ : MatrixIdempotent R) ⟨n, q⟩ := by
  obtain ⟨u, hu⟩ := (stabilize_conj (le_refl n) h).symm
  exact ⟨n, le_refl n, le_refl n, u, hu.eq.symm⟩

private theorem map_blockSum {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {m n : ℕ} (p : Q R m) (q : Q R n) :
    mapQ f (blockSum p q) = blockSum (mapQ f p) (mapQ f q) := by
  apply Subtype.ext
  simp only [mapQ, blockSum, Matrix.coe_reindexRingEquiv, RingHom.mapMatrix_apply,
    Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero, map_zero]

private theorem map_stabilize {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {n k : ℕ} (p : Q R n) (hn : n ≤ k) :
    f.mapMatrix (stabilize p k hn) = stabilize (mapQ f p) k hn := by
  have hz : mapQ f (zeroIdempotent R (k - n)) = zeroIdempotent S (k - n) := by
    apply Subtype.ext
    simp [mapQ, zeroIdempotent]
  have hb := congrArg Subtype.val (map_blockSum f p (zeroIdempotent R (k - n)))
  rw [hz] at hb
  simpa only [stabilize, mapQ, Matrix.reindex_apply, RingHom.mapMatrix_apply, Matrix.submatrix_map]
    using congrArg (Matrix.reindex (finCongr (Nat.add_sub_of_le hn))
      (finCongr (Nat.add_sub_of_le hn))) hb

private theorem stabilize_idempotent {R : Type*} [Semiring R] {n k : ℕ}
    (p : Q R n) (hn : n ≤ k) : stabilize p k hn * stabilize p k hn = stabilize p k hn := by
  let e := Matrix.reindexRingEquiv R (finCongr (Nat.add_sub_of_le hn))
  let q := blockSum p (zeroIdempotent R (k - n))
  change e q.val * e q.val = e q.val
  rw [← map_mul, q.property]

private theorem reflect_conj {R S : Type*} [Ring R] [NormedRing S] [CompleteSpace S]
    (f : R →+* S) (hi : Function.Injective f) (hd : DenseRange f)
    (hf : ∀ x, IsUnit (f x) → IsUnit x) {n : ℕ}
    {p q : Matrix (Fin n) (Fin n) R} (hp : p * p = p) (hq : q * q = q)
    (h : IsConj (f.mapMatrix p) (f.mapMatrix q)) : IsConj p q := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨u, hu⟩ := reflect_intertwiner f hi hd hf q p hq hp g hg.eq.symm
  exact ⟨u, hu.symm⟩

private theorem lift_conj_of_open {R S : Type*} [Ring R] [NormedRing S] [CompleteSpace S]
    (f : R →+* S) {n : ℕ} (e : Q S n)
    (h : ∀ U : Set (Matrix (Fin n) (Fin n) S), IsOpen U → e.val ∈ U →
      ∃ p : Q R n, (mapQ f p).val ∈ U) :
    ∃ p : Q R n, IsConj (mapQ f p).val e.val := by
  let t : Matrix (Fin n) (Fin n) S → Matrix (Fin n) (Fin n) S :=
    fun x => intertwiner e.val x 1
  have ht : Continuous t :=
    ((continuous_const.mul continuous_const).mul continuous_id).add
      ((continuous_const.mul continuous_const).mul (continuous_const.sub continuous_id))
  let U := t ⁻¹' {a | IsUnit a}
  have he : e.val ∈ U := by
    change IsUnit (intertwiner e.val e.val 1)
    rw [intertwiner_eq e.property (by simp)]
    exact isUnit_one
  obtain ⟨p, hp⟩ := h U ((matrix_units_open (S := S) n).preimage ht) he
  have hu : IsUnit (intertwiner e.val (mapQ f p).val 1) := hp
  exact ⟨p, hu.unit, (intertwiner_comm e.property (mapQ f p).property 1).symm⟩

private def idempotentClass {R : Type*} [Semiring R] (e : MatrixIdempotent R) : UnitalKZero R :=
  QuotientAddGroup.mk' (KZeroRelations R) (FreeAbelianGroup.of e)

private theorem class_eq_of_stablySimilar {R : Type*} [Semiring R] {e f : MatrixIdempotent R}
    (h : StablySimilar e f) : idempotentClass e = idempotentClass f := by
  apply sub_eq_zero.mp
  unfold idempotentClass
  rw [← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inl ⟨e, f, h, rfl⟩)

private theorem class_blockSum {R : Type*} [Semiring R] (e f : MatrixIdempotent R) :
    idempotentClass ⟨e.1 + f.1, blockSum e.2 f.2⟩ =
      idempotentClass e + idempotentClass f := by
  apply sub_eq_zero.mp
  unfold idempotentClass
  rw [← map_add, ← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inr ⟨e, f, rfl⟩)

private theorem unital_map_class {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (e : MatrixIdempotent R) :
    unitalKZeroMap f (idempotentClass e) = idempotentClass (mapIdempotent f e) := by
  unfold idempotentClass
  change ((FreeAbelianGroup.map (mapIdempotent f) (FreeAbelianGroup.of e) :
    FreeAbelianGroup (MatrixIdempotent S)) : UnitalKZero S) = _
  rw [FreeAbelianGroup.map_of_apply]
  rfl

set_option maxHeartbeats 350000 in
private theorem unital_bijective_of_lifts {R S : Type*} [Ring R] [NormedRing S] [CompleteSpace S]
    (f : R →+* S) (hi : Function.Injective f) (hd : DenseRange f)
    (hf : ∀ x, IsUnit (f x) → IsUnit x)
    (h : ∀ (n : ℕ) (e : Q S n), ∃ p : Q R n, IsConj (mapQ f p).val e.val) :
    Function.Bijective (unitalKZeroMap f) := by
  classical
  let liftQ (n : ℕ) (e : Q S n) := (h n e).choose
  have lift_conj (n : ℕ) (e : Q S n) : IsConj (mapQ f (liftQ n e)).val e.val :=
    (h n e).choose_spec
  let liftId (e : MatrixIdempotent S) : MatrixIdempotent R := ⟨e.1, liftQ e.1 e.2⟩
  let F := unitalKZeroMap f
  let G₀ : FreeAbelianGroup (MatrixIdempotent S) →+ UnitalKZero R :=
    FreeAbelianGroup.lift (idempotentClass ∘ liftId)
  have lift_similar {e e' : MatrixIdempotent S} (he : StablySimilar e e') :
      StablySimilar (liftId e) (liftId e') := by
    obtain ⟨k, h₁, h₂, u, hu⟩ := he
    have hc₀ : IsConj (stabilize e.2 k h₁) (stabilize e'.2 k h₂) :=
      (show IsConj (stabilize e'.2 k h₂) (stabilize e.2 k h₁) from ⟨u, hu.symm⟩).symm
    have hc₁ := stabilize_conj h₁ (lift_conj e.1 e.2)
    have hc₂ := stabilize_conj h₂ (lift_conj e'.1 e'.2)
    have hc := hc₁.trans (hc₀.trans hc₂.symm)
    rw [← map_stabilize f, ← map_stabilize f] at hc
    obtain ⟨v, hv⟩ := (reflect_conj f hi hd hf
      (stabilize_idempotent (liftQ e.1 e.2) h₁)
      (stabilize_idempotent (liftQ e'.1 e'.2) h₂) hc).symm
    exact ⟨k, h₁, h₂, v, hv.eq.symm⟩
  have lift_blocks (e e' : MatrixIdempotent S) :
      idempotentClass (liftId ⟨e.1 + e'.1, blockSum e.2 e'.2⟩) =
        idempotentClass (liftId e) + idempotentClass (liftId e') := by
    have hc := blockSum_conj (lift_conj e.1 e.2) (lift_conj e'.1 e'.2)
    rw [← map_blockSum f] at hc
    have hr := reflect_conj f hi hd hf
      (liftQ (e.1 + e'.1) (blockSum e.2 e'.2)).property
      (blockSum (liftId e).2 (liftId e').2).property
      ((lift_conj _ (blockSum e.2 e'.2)).trans hc.symm)
    exact (class_eq_of_stablySimilar (stable_of_conj hr)).trans
      (class_blockSum (liftId e) (liftId e'))
  have hker : KZeroRelations S ≤ G₀.ker := by
    apply (AddSubgroup.closure_le _).2
    intro r hr
    change G₀ r = 0
    rcases hr with ⟨e, e', he, rfl⟩ | ⟨e, e', rfl⟩
    · simp only [map_sub, G₀, FreeAbelianGroup.lift_apply_of, Function.comp_apply]
      exact sub_eq_zero.mpr (class_eq_of_stablySimilar (lift_similar he))
    · simp only [map_sub, map_add, G₀, FreeAbelianGroup.lift_apply_of, Function.comp_apply]
      exact sub_eq_zero.mpr (lift_blocks e e')
  let G := QuotientAddGroup.lift (KZeroRelations S) G₀ hker
  have hG (e : MatrixIdempotent S) : G (idempotentClass e) = idempotentClass (liftId e) := by
    change FreeAbelianGroup.lift (idempotentClass ∘ liftId) (FreeAbelianGroup.of e) = _
    exact FreeAbelianGroup.lift_apply_of _ _
  have hleft : G.comp F = AddMonoidHom.id (UnitalKZero R) := by
    apply QuotientAddGroup.addMonoidHom_ext
    apply FreeAbelianGroup.lift_ext
    intro e
    change G (unitalKZeroMap f (idempotentClass e)) = idempotentClass e
    rw [unital_map_class, hG]
    have hc := lift_conj e.1 (mapQ f e.2)
    have hr := reflect_conj f hi hd hf (liftId (mapIdempotent f e)).2.property e.2.property hc
    exact class_eq_of_stablySimilar (stable_of_conj hr)
  have hright : F.comp G = AddMonoidHom.id (UnitalKZero S) := by
    apply QuotientAddGroup.addMonoidHom_ext
    apply FreeAbelianGroup.lift_ext
    intro e
    change unitalKZeroMap f (G (idempotentClass e)) = idempotentClass e
    rw [hG, unital_map_class]
    exact class_eq_of_stablySimilar (stable_of_conj (lift_conj e.1 e.2))
  have hGF : Function.LeftInverse (⇑G) (⇑F) := fun x => DFunLike.congr_fun hleft x
  have hFG : Function.RightInverse (⇑G) (⇑F) := fun x => DFunLike.congr_fun hright x
  exact ⟨hGF.injective, hFG.surjective⟩

private theorem restrict_kernel {B A : Type*}
    [NonUnitalRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (i : B →ₙₐ[ℂ] A)
    (h : Function.Bijective (unitalKZeroMap (unitizationMap i).toRingHom)) :
    Function.Bijective (kZeroMap i) := by
  let F := unitalKZeroMap (unitizationMap i).toRingHom
  have hScalar : (Unitization.fstHom (R := ℂ) (A := A)).toRingHom.comp
      (unitizationMap i).toRingHom = (Unitization.fstHom (R := ℂ) (A := B)).toRingHom := by
    apply RingHom.ext
    intro b
    change (unitizationMap i b).fst = b.fst
    simp [unitizationMap, Unitization.lift_apply, Unitization.algebraMap_eq_inl]
  have hKScalar : (scalarKZero A).comp F = scalarKZero B := by
    change _ = unitalKZeroMap (Unitization.fstHom (R := ℂ) (A := B)).toRingHom
    rw [← hScalar]
    apply QuotientAddGroup.addMonoidHom_ext
    apply FreeAbelianGroup.lift_ext
    intro e
    rfl
  constructor
  · intro x y hxy
    exact Subtype.ext (h.1 (congrArg Subtype.val hxy))
  · intro y
    obtain ⟨x, hx⟩ := h.2 y.val
    have hxK : x ∈ (scalarKZero B).ker := by
      change scalarKZero B x = 0
      rw [← DFunLike.congr_fun hKScalar x]
      change scalarKZero A (F x) = 0
      exact hx ▸ y.property
    exact ⟨⟨x, hxK⟩, Subtype.ext hx⟩

private theorem unitizationMap_coords {B A : Type*}
    [NonUnitalRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (i : B →ₙₐ[ℂ] A) (b : Unitization ℂ B) :
    (unitizationMap i b).toProd = Prod.map id i b.toProd := by
  ext <;> simp [unitizationMap, Unitization.lift_apply, Unitization.algebraMap_eq_inl]

set_option maxHeartbeats 350000 in
private theorem continuous_inv_complete_group (G : Type*) [Group G] [MetricSpace G]
    [CompleteSpace G] [ContinuousMul G] : Continuous (fun x : G => x⁻¹) := by
  have hone : ContinuousAt (fun x : G => x⁻¹) 1 := by
    by_contra h
    rw [Metric.continuousAt_iff] at h
    push Not at h
    obtain ⟨δ, hδ, hbad⟩ := h
    simp only [inv_one] at hbad
    let r : ℝ := 1 / 2
    have hr₀ : 0 < r := by norm_num [r]
    have hr₁ : r < 1 := by norm_num [r]
    have next (p : G) (hist : ℕ → G) (k : ℕ) :
        ∃ y : G, δ ≤ dist y⁻¹ 1 ∧ dist p (p * y) ≤ r ^ k ∧
          ∀ s < k, dist (p * (hist s)⁻¹) ((p * y) * (hist s)⁻¹) ≤ r ^ k := by
      have nbhd (g : G → G) (hg : Continuous g) :
          ∀ᶠ y in 𝓝 (1 : G), dist (g 1) (g y) ≤ r ^ k := by
        have ht : Tendsto g (𝓝 (1 : G)) (𝓝 (g 1)) := hg.continuousAt
        exact ((Metric.tendsto_nhds.mp ht) _ (pow_pos hr₀ _)).mono
          fun y hy => dist_comm (g y) (g 1) ▸ hy.le
      have hn₁ : ∀ᶠ y in 𝓝 (1 : G), dist p (p * y) ≤ r ^ k := by
        simpa only [mul_one] using nbhd (fun y => p * y) (continuous_const.mul continuous_id)
      have hn₂ : ∀ᶠ y in 𝓝 (1 : G),
          ∀ s < k, dist (p * (hist s)⁻¹) ((p * y) * (hist s)⁻¹) ≤ r ^ k := by
        have hh := (eventually_all_finset (Finset.range k)).2 (fun s _ => nbhd
          (fun y => (p * y) * (hist s)⁻¹)
          ((continuous_const.mul continuous_id).mul continuous_const))
        simpa only [Finset.mem_range, mul_one] using hh
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hn₁.and hn₂)
      obtain ⟨y, hy, hy'⟩ := hbad ε hε
      exact ⟨y, hy', hball hy⟩
    let y (p : G) (hist : ℕ → G) (k : ℕ) := (next p hist k).choose
    let state : ℕ → G × (ℕ → G) := Nat.rec (1, fun _ => 1) fun k v =>
      (v.1 * y v.1 v.2 k, Function.update v.2 k (y v.1 v.2 k))
    let p (k : ℕ) := (state k).1
    let q (k : ℕ) := y (state k).1 (state k).2 k
    have hp (k : ℕ) : p (k + 1) = p k * q k := rfl
    have hhist (k s : ℕ) (hs : s < k) : (state k).2 s = q s := by
      induction k with
      | zero => omega
      | succ k ih =>
        change Function.update (state k).2 k (q k) s = q s
        by_cases hsk : s = k
        · subst s
          simp
        · rw [Function.update_of_ne hsk]
          exact ih (by omega)
    have hstep (k : ℕ) :=
      (next (state k).1 (state k).2 k).choose_spec
    have hpd (k : ℕ) : dist (p k) (p (k + 1)) ≤ 1 * r ^ k := by
      simpa only [one_mul, hp] using (hstep k).2.1
    obtain ⟨P, hP⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r 1 hr₁ hpd)
    have htranslated (s : ℕ) : dist (p s) (P * (q s)⁻¹) ≤ r ^ (s + 1) / (1 - r) := by
      let t (k : ℕ) := p ((s + 1) + k) * (q s)⁻¹
      have ht : Tendsto t atTop (𝓝 (P * (q s)⁻¹)) := by
        apply Tendsto.mul _ tendsto_const_nhds
        exact hP.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n (s + 1)) tendsto_id)
      have htd (k : ℕ) : dist (t k) (t (k + 1)) ≤ r ^ (s + 1) * r ^ k := by
        rw [← pow_add]
        have hsk : s < (s + 1) + k := by omega
        simpa only [t, ← Nat.add_assoc, hp, hhist _ _ hsk] using
          (hstep ((s + 1) + k)).2.2 s hsk
      have ht₀ : t 0 = p s := by simp [t, hp, mul_assoc]
      have hb := dist_le_of_le_geometric_of_tendsto₀ r (r ^ (s + 1)) hr₁ htd ht
      rwa [ht₀] at hb
    have hpow : Tendsto (fun s : ℕ => r ^ (s + 1) / (1 - r)) atTop (𝓝 0) := by
      simpa only [pow_succ, zero_mul, zero_div] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).mul_const r).div_const (1 - r)
    have htranslated_lim : Tendsto (fun s => P * (q s)⁻¹) atTop (𝓝 P) := by
      rw [tendsto_iff_dist_tendsto_zero]
      apply squeeze_zero (fun _ => dist_nonneg)
        (fun s => calc
          dist (P * (q s)⁻¹) P ≤ dist (P * (q s)⁻¹) (p s) + dist (p s) P :=
            dist_triangle _ _ _
          _ ≤ r ^ (s + 1) / (1 - r) + dist (p s) P := by
            rw [dist_comm (P * (q s)⁻¹) (p s)]
            exact add_le_add_left (htranslated s) _)
      simpa only [zero_add] using hpow.add (tendsto_iff_dist_tendsto_zero.mp hP)
    have hqinvs : Tendsto (fun s => (q s)⁻¹) atTop (𝓝 1) := by
      simpa only [← mul_assoc, inv_mul_cancel, one_mul] using
        (tendsto_const_nhds (x := P⁻¹)).mul htranslated_lim
    obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hqinvs) δ hδ).exists
    exact (not_lt_of_ge (hstep k).1) hk
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hshift : Tendsto (fun y : G => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    have ht : Tendsto (fun y : G => y) (𝓝 x) (𝓝 x) := tendsto_id
    simpa only [inv_mul_cancel] using (tendsto_const_nhds (x := x⁻¹)).mul ht
  have h₁ : Tendsto (fun y : G => y⁻¹) (𝓝 1) (𝓝 1) := by
    simpa only [ContinuousAt, inv_one] using hone
  have hx := (h₁.comp hshift).mul (tendsto_const_nhds (x := x⁻¹))
  simpa only [ContinuousAt, Function.comp_def, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one,
    one_mul] using hx

private theorem continuousOn_inverse_of_reflects_units {R S : Type*}
    [Ring R] [UniformSpace R] [IsUniformAddGroup R] [CompleteSpace R]
    [TopologicalSpace.MetrizableSpace R] [IsTopologicalRing R]
    [NormedRing S] [CompleteSpace S] (f : R →+* S) (hc : Continuous f)
    (hf : ∀ x, IsUnit (f x) → IsUnit x) :
    ContinuousOn (Ring.inverse : R → R) {x | IsUnit x} := by
  letI : TopologicalSpace Rˣ := TopologicalSpace.induced Units.val inferInstance
  have hv : Topology.IsEmbedding (Units.val : Rˣ → R) := ⟨⟨rfl⟩, Units.val_injective⟩
  let J : Rˣ → R × S := fun u => (u.val, Ring.inverse (f u.val))
  have hJ : Continuous J := by
    apply hv.continuous.prodMk
    apply continuous_iff_continuousAt.2
    intro u
    have hu : ContinuousAt (Ring.inverse : S → S) (f u.val) :=
      NormedRing.inverse_continuousAt (Units.map f.toMonoidHom u)
    have hfu : ContinuousAt (fun w : Rˣ => f w.val) u :=
      (hc.comp hv.continuous).continuousAt
    exact ContinuousAt.comp (f := fun w : Rˣ => f w.val) (x := u) hu hfu
  have hJE : Topology.IsEmbedding J :=
    Topology.IsEmbedding.of_comp hJ continuous_fst hv
  let H : Set (R × S) := {z | f z.1 * z.2 = 1 ∧ z.2 * f z.1 = 1}
  have hRange : Set.range J = H := by
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      let v := Units.map f.toMonoidHom u
      change v.val * Ring.inverse v.val = 1 ∧ Ring.inverse v.val * v.val = 1
      rw [Ring.inverse_unit v]
      exact ⟨v.mul_inv, v.inv_mul⟩
    · intro hz
      change f z.1 * z.2 = 1 ∧ z.2 * f z.1 = 1 at hz
      let v : Sˣ := ⟨f z.1, z.2, hz.1, hz.2⟩
      let h := hf z.1 ⟨v, rfl⟩
      refine ⟨h.unit, Prod.ext h.unit_spec ?_⟩
      change Ring.inverse (f h.unit.val) = z.2
      rw [h.unit_spec]
      exact Ring.inverse_unit v
  have hH : IsClosed H :=
    (isClosed_eq ((hc.comp continuous_fst).mul continuous_snd) continuous_const).inter
      (isClosed_eq (continuous_snd.mul (hc.comp continuous_fst)) continuous_const)
  haveI : (𝓤 R).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero R]
    infer_instance
  have hJC : Topology.IsClosedEmbedding J := ⟨hJE, hRange ▸ hH⟩
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace Rˣ :=
    hJC.IsCompletelyMetrizableSpace
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable Rˣ
  letI : ContinuousMul Rˣ := hv.isInducing.continuousMul (Units.coeHom R)
  have hinv := continuous_inv_complete_group Rˣ
  rw [continuousOn_iff_continuous_restrict]
  let m : {x : R // IsUnit x} → Rˣ := fun x => x.property.unit
  have hm : Continuous m := hv.isInducing.continuous_iff.2 (by
    simpa only [m, Function.comp_def, IsUnit.unit_spec] using
      (continuous_subtype_val : Continuous (fun x : {x : R // IsUnit x} => x.val)))
  refine (hv.continuous.comp (hinv.comp hm)).congr fun x => ?_
  exact (Ring.inverse_unit (m x)).symm.trans (congrArg Ring.inverse x.property.unit_spec)

private theorem intervalIntegral_mem_linear_range {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E →L[ℝ] F) (g : ℝ → E) {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Set.Icc a b)) :
    ∃ y, f y = ∫ t in a..b, f (g t) := by
  let K := closure (convexHull ℝ (g '' Set.Icc a b))
  have hK : IsCompact K :=
    ((isCompact_Icc.image_of_continuousOn hg).totallyBounded.convexHull).closure.isCompact_of_isClosed
      isClosed_closure
  have hC : Convex ℝ (f '' K) :=
    (convex_convexHull ℝ (g '' Set.Icc a b)).closure.linear_image f.toLinearMap
  have hmem : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioc a b), f (g t) ∈ f '' K :=
    (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      ⟨g t, subset_closure (subset_convexHull ℝ _
        ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩), rfl⟩
  have hfi : IntervalIntegrable (fun t => f (g t)) MeasureTheory.volume a b :=
    (f.continuous.comp_continuousOn hg).intervalIntegrable_of_Icc hab.le
  have havg := hC.set_average_mem (hK.image f.continuous).isClosed
    (by rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne')
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) hmem hfi.1
  rw [MeasureTheory.setAverage_eq, Real.volume_real_Ioc_of_le hab.le] at havg
  obtain ⟨y, _, hy⟩ := havg
  refine ⟨(b - a) • y, ?_⟩
  rw [map_smul, hy, smul_inv_smul₀ (sub_ne_zero.2 hab.ne'), intervalIntegral.integral_of_le hab.le]

private theorem map_resolvent_of_mem {R S : Type*} [Ring R] [Algebra ℂ R]
    [Ring S] [Algebra ℂ S] (f : R →ₐ[ℂ] S) {x : R} {z : ℂ}
    (h : z ∈ resolventSet ℂ x) : f (resolvent x z) = resolvent (f x) z := by
  change f (Ring.inverse (algebraMap ℂ R z - x)) =
    Ring.inverse (algebraMap ℂ S z - f x)
  rw [← show f (algebraMap ℂ R z - x) = algebraMap ℂ S z - f x by simp]
  obtain ⟨u, hu⟩ := h
  change u.val = algebraMap ℂ R z - x at hu
  rw [← hu, Ring.inverse_unit u]
  exact (Ring.inverse_unit (Units.map f.toMonoidHom u)).symm

private theorem circleIntegral_resolvent_mem_range {R S : Type*} [Ring R] [Algebra ℂ R]
    [UniformSpace R] [IsUniformAddGroup R] [CompleteSpace R]
    [TopologicalSpace.MetrizableSpace R] [LocallyConvexSpace ℝ R]
    [IsTopologicalRing R] [ContinuousSMul ℂ R]
    [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    (f : R →ₐ[ℂ] S) (hc : Continuous f) (hf : ∀ x, IsUnit (f x) → IsUnit x)
    (x : R) (r : ℝ) (h : ∀ t : ℝ, circleMap 1 r t ∈ resolventSet ℂ (f x)) :
    ∃ y, f y = circleIntegral (resolvent (f x)) 1 r := by
  have hu (t : ℝ) : circleMap 1 r t ∈ resolventSet ℂ x :=
    hf _ (by simpa only [map_sub, AlgHom.commutes] using! h t)
  letI : ContinuousSMul ℝ R := ⟨by
    change Continuous (fun p : ℝ × R => (p.1 : ℂ) • p.2)
    exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩
  let g : ℝ → R := fun t => (circleMap 0 r t * Complex.I) • resolvent x (circleMap 1 r t)
  let F : R →L[ℝ] S := ⟨f.toLinearMap.restrictScalars ℝ, hc⟩
  have hg : Continuous g := by
    apply Continuous.smul
    · exact (continuous_circleMap 0 r).mul continuous_const
    · apply continuousOn_univ.mp
      exact (continuousOn_inverse_of_reflects_units f.toRingHom hc hf).comp
        (((continuous_algebraMap ℂ R).comp (continuous_circleMap 1 r)).sub
          continuous_const).continuousOn (fun t _ => hu t)
  obtain ⟨y, hy⟩ := intervalIntegral_mem_linear_range F g Real.two_pi_pos hg.continuousOn
  refine ⟨y, hy.trans ?_⟩
  unfold circleIntegral
  apply intervalIntegral.integral_congr
  intro t _
  change f ((circleMap 0 r t * Complex.I) • resolvent x (circleMap 1 r t)) = _
  simp only [map_smul, map_resolvent_of_mem f (hu t), deriv_circleMap]

private theorem resolvent_idempotent {T : Type*} [Ring T] [Algebra ℂ T]
    {e : T} (he : e * e = e) {z : ℂ} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) :
    z ∈ resolventSet ℂ e ∧
      resolvent e z = (z - 1)⁻¹ • e + z⁻¹ • (1 - e) := by
  let d := algebraMap ℂ T z - e
  let b : T := (z - 1)⁻¹ • e + z⁻¹ • (1 - e)
  have h₀ : d * e = (z - 1) • e := by
    simp only [d, sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      he, sub_smul]
    simp
  have h₁ : d * (1 - e) = z • (1 - e) := by
    simp [d, sub_mul, Algebra.algebraMap_eq_smul_one, mul_sub, smul_sub, he]
  have h₂ : e * d = (z - 1) • e := by
    simp [d, mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, he, sub_smul]
  have h₃ : (1 - e) * d = z • (1 - e) := by
    simp [d, mul_sub, Algebra.algebraMap_eq_smul_one, sub_mul, smul_sub, he]
  have hd : d * b = 1 := by
    rw [show b = (z - 1)⁻¹ • e + z⁻¹ • (1 - e) from rfl, mul_add, mul_smul_comm, h₀,
      mul_smul_comm, h₁, smul_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hz₁),
      inv_mul_cancel₀ hz₀, one_smul, one_smul, add_sub_cancel]
  have hb : b * d = 1 := by
    rw [show b = (z - 1)⁻¹ • e + z⁻¹ • (1 - e) from rfl, add_mul, smul_mul_assoc, h₂,
      smul_mul_assoc, h₃, smul_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hz₁),
      inv_mul_cancel₀ hz₀, one_smul, one_smul, add_sub_cancel]
  let u : Tˣ := ⟨d, b, hd, hb⟩
  exact ⟨⟨u, rfl⟩, Ring.inverse_unit u⟩

private theorem resolvent_mul_resolvent {T : Type*} [Ring T] [Algebra ℂ T]
    {x : T} {z w : ℂ} (hz : z ∈ resolventSet ℂ x) (hw : w ∈ resolventSet ℂ x)
    (hzw : z ≠ w) :
    resolvent x z * resolvent x w = (z - w)⁻¹ • (resolvent x w - resolvent x z) := by
  have hd : (algebraMap ℂ T z - x) - (algebraMap ℂ T w - x) = (z - w) • (1 : T) := by
    rw [sub_sub_sub_cancel_right, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, sub_smul]
  have hz' : resolvent x z * (algebraMap ℂ T z - x) = 1 := by
    rw [spectrum.resolvent_eq hz]
    exact hz.val_inv_mul
  have hw' : (algebraMap ℂ T w - x) * resolvent x w = 1 := by
    rw [spectrum.resolvent_eq hw]
    exact hw.mul_val_inv
  have h :
      (z - w) • (resolvent x z * resolvent x w) = resolvent x w - resolvent x z := by
    calc
      _ = resolvent x z *
          ((algebraMap ℂ T z - x) - (algebraMap ℂ T w - x)) * resolvent x w := by
        rw [hd, mul_smul_comm, mul_one, smul_mul_assoc]
      _ = _ := by
        rw [mul_sub, sub_mul, hz', one_mul, mul_assoc, hw', mul_one]
  rw [← h, inv_smul_smul₀ (sub_ne_zero.2 hzw)]

private theorem circleIntegral_sub_inv_of_outside {c w : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hw : r < dist w c) :
    circleIntegral (fun z => (z - w)⁻¹) c r = 0 := by
  have hne : ∀ z ∈ Metric.closedBall c r, z - w ≠ 0 := by
    intro z hz h
    have hzw := sub_eq_zero.mp h
    subst z
    exact (not_le_of_gt hw) (Metric.mem_closedBall.mp hz)
  apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr Set.countable_empty
  · exact (continuousOn_id.sub continuousOn_const).inv₀ hne
  · intro z hz
    exact (differentiableAt_id.sub_const w).inv (hne z (Metric.ball_subset_closedBall hz.1))

private theorem circleIntegral_resolvent_idempotent {T : Type*}
    [NormedRing T] [NormedAlgebra ℂ T] [CompleteSpace T]
    {e : T} (he : e * e = e) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    circleIntegral (resolvent e) 1 r = (2 * ↑Real.pi * Complex.I : ℂ) • e := by
  have hcenter : CircleIntegrable (fun z : ℂ => (z - 1)⁻¹) 1 r :=
    circleIntegrable_sub_inv_iff.mpr (Or.inr (by simp [abs_of_pos hr, hr.ne]))
  have hzero : CircleIntegrable (fun z : ℂ => z⁻¹) 1 r := by
    simpa only [sub_zero] using (circleIntegrable_sub_inv_iff (c := 1) (w := 0) (R := r)).mpr
      (Or.inr (by simp [Metric.mem_sphere, abs_of_pos hr, hr₁.ne']))
  calc
    _ = circleIntegral (fun z : ℂ => (z - 1)⁻¹ • e + z⁻¹ • (1 - e)) 1 r := by
      apply circleIntegral.integral_congr hr.le
      intro z hz
      have h₁ : z ≠ 1 := by
        rintro rfl
        exact hr.ne (by simpa [Metric.mem_sphere] using hz)
      have h₀ : z ≠ 0 := by
        rintro rfl
        exact hr₁.ne' (by simpa [Metric.mem_sphere] using hz)
      exact (resolvent_idempotent he h₀ h₁).2
    _ = _ := by
      rw [circleIntegral.integral_add (hcenter.fun_smul_continuousOn continuousOn_const)
          (hzero.fun_smul_continuousOn continuousOn_const),
        circleIntegral.integral_smul_const, circleIntegral.integral_smul_const,
        circleIntegral.integral_sub_center_inv _ hr.ne']
      have h := circleIntegral_sub_inv_of_outside (c := 1) (w := 0) hr.le (by simpa using hr₁)
      simp only [sub_zero] at h
      rw [h, zero_smul, add_zero]

private theorem eventually_resolventSet_contains_compact {T : Type*}
    [NormedRing T] [NormedAlgebra ℂ T] [CompleteSpace T]
    {e : T} {K : Set ℂ} (hK : IsCompact K) (he : K ⊆ resolventSet ℂ e) :
    ∀ᶠ x in 𝓝 e, K ⊆ resolventSet ℂ x := by
  have hfun : Continuous (fun p : T × ℂ => algebraMap ℂ T p.2 - p.1) :=
    ((continuous_algebraMap ℂ T).comp continuous_snd).sub continuous_fst
  exact hK.eventually_forall_of_forall_eventually (P := fun x z => z ∈ resolventSet ℂ x)
    (fun z hz => hfun.continuousAt (Units.isOpen.mem_nhds (he hz)))

private theorem continuousAt_circleIntegral_resolvent {T : Type*}
    [NormedRing T] [NormedAlgebra ℂ T] [CompleteSpace T]
    {e : T} {r : ℝ} (hr : 0 ≤ r) (he : Metric.sphere (1 : ℂ) r ⊆ resolventSet ℂ e) :
    ContinuousAt (fun x : T => circleIntegral (resolvent x) 1 r) e := by
  have hK : IsCompact (Metric.sphere (1 : ℂ) r) := isCompact_sphere _ _
  have hfun : Continuous (fun p : T × ℂ => algebraMap ℂ T p.2 - p.1) :=
    ((continuous_algebraMap ℂ T).comp continuous_snd).sub continuous_fst
  have hjoint (z : ℂ) (hz : z ∈ Metric.sphere (1 : ℂ) r) :
      ContinuousAt (fun p : T × ℂ => resolvent p.1 p.2) (e, z) := by
    have hu : ContinuousAt (Ring.inverse : T → T) (algebraMap ℂ T z - e) := by
      rw [← (he hz).unit_spec]
      exact NormedRing.inverse_continuousAt (he hz).unit
    exact ContinuousAt.comp' (f := fun p : T × ℂ => algebraMap ℂ T p.2 - p.1)
      (x := (e, z)) hu hfun.continuousAt
  apply TendstoUniformlyOn.tendsto_circleIntegral_of_continuousOn hr
  · filter_upwards [eventually_resolventSet_contains_compact hK he] with x hx z hz
    exact (spectrum.hasDerivAt_resolvent_const_left (hx hz)).continuousAt.continuousWithinAt
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    have hc : ContinuousAt (fun p : T × ℂ => resolvent e p.2) (e, z) :=
      (spectrum.hasDerivAt_resolvent_const_left (he hz)).continuousAt.comp' continuous_snd.continuousAt
    have ht := hc.dist (hjoint z hz)
    exact ht (Iio_mem_nhds (by simpa using hε))

private theorem circleIntegral_map {T : Type*} [NormedRing T] [NormedAlgebra ℂ T]
    [CompleteSpace T] (L : T →L[ℂ] T) {f : ℂ → T} {a : ℂ} {r : ℝ}
    (hf : CircleIntegrable f a r) :
    circleIntegral (fun z => L (f z)) a r = L (circleIntegral f a r) := by
  simpa only [circleIntegral, map_smul] using L.intervalIntegral_comp_comm hf.out

private theorem circleIntegral_resolvent_projection {T : Type*}
    [NormedRing T] [NormedAlgebra ℂ T] [CompleteSpace T] {x : T} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hK : Metric.closedBall 1 R \ Metric.ball 1 r ⊆ resolventSet ℂ x) :
    let p := (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ • circleIntegral (resolvent x) 1 r
    p * p = p := by
  let c : ℂ := 2 * ↑Real.pi * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hcont : ContinuousOn (resolvent x) (Metric.closedBall (1 : ℂ) R \ Metric.ball 1 r) :=
    fun z hz => (spectrum.hasDerivAt_resolvent_const_left (hK hz)).continuousAt.continuousWithinAt
  have hinner : Metric.sphere (1 : ℂ) r ⊆ Metric.closedBall 1 R \ Metric.ball 1 r :=
    fun z hz => ⟨Metric.mem_closedBall.mpr ((Metric.mem_sphere.mp hz).le.trans hrR.le),
      fun h => (Metric.mem_ball.mp h).ne (Metric.mem_sphere.mp hz)⟩
  have houter : Metric.sphere (1 : ℂ) R ⊆ Metric.closedBall 1 R \ Metric.ball 1 r :=
    fun z hz => ⟨Metric.sphere_subset_closedBall hz,
      fun h => hrR.not_ge ((Metric.mem_sphere.mp hz) ▸ (Metric.mem_ball.mp h).le)⟩
  have hi := (hcont.mono hinner).circleIntegrable hr.le
  have ho := (hcont.mono houter).circleIntegrable (hr.le.trans hrR.le)
  have heq : circleIntegral (resolvent x) 1 R = circleIntegral (resolvent x) 1 r := by
    apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      hr hrR.le Set.countable_empty hcont
    intro z hz
    exact (spectrum.hasDerivAt_resolvent_const_left
      (hK ⟨Metric.ball_subset_closedBall hz.1.1,
        fun h => hz.1.2 (Metric.ball_subset_closedBall h)⟩)).differentiableAt
  -- The Cauchy transform of the outer resolvent is holomorphic throughout the inner disk.
  let G : ℂ → T := fun w => c⁻¹ • circleIntegral (fun z => (z - w)⁻¹ • resolvent x z) 1 R
  have hG (w : ℂ) (hw : w ∈ Metric.ball (1 : ℂ) R) : AnalyticAt ℂ G w := by
    let Rn : NNReal := ⟨R, hr.le.trans hrR.le⟩
    have hRn : 0 < Rn := hr.trans hrR
    have hball : w ∈ Metric.eball (1 : ℂ) Rn := by rwa [Metric.eball_coe]
    exact (hasFPowerSeriesOn_cauchy_integral (R := Rn) ho hRn).analyticAt_of_mem hball
  have hsmall : Metric.closedBall (1 : ℂ) r ⊆ Metric.ball 1 R :=
    fun z hz => Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt hrR)
  have hGc : ContinuousOn G (Metric.closedBall 1 r) :=
    fun w hw => (hG w (hsmall hw)).continuousAt.continuousWithinAt
  have hGzero : circleIntegral G 1 r = 0 := by
    apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
      hr.le Set.countable_empty hGc
    exact fun w hw => (hG w (hsmall (Metric.ball_subset_closedBall hw.1))).differentiableAt
  have hpoint (w : ℂ) (hw : w ∈ Metric.sphere (1 : ℂ) r) :
      circleIntegral (resolvent x) 1 R * resolvent x w =
        c • (resolvent x w - G w) := by
    have hwR := hsmall (Metric.sphere_subset_closedBall hw)
    have hne (z : ℂ) (hz : z ∈ Metric.sphere (1 : ℂ) R) : z ≠ w := by
      intro h
      subst z
      exact (Metric.mem_ball.mp hwR).ne (Metric.mem_sphere.mp hz)
    have hs : CircleIntegrable (fun z : ℂ => (z - w)⁻¹) 1 R :=
      ((continuousOn_id.sub continuousOn_const).inv₀
        (fun z hz => sub_ne_zero.mpr (hne z hz))).circleIntegrable (hr.le.trans hrR.le)
    calc
      _ = circleIntegral (fun z => resolvent x z * resolvent x w) 1 R :=
        (circleIntegral_map ((ContinuousLinearMap.mul ℂ T).flip (resolvent x w)) ho).symm
      _ = circleIntegral (fun z => (z - w)⁻¹ • resolvent x w -
          (z - w)⁻¹ • resolvent x z) 1 R := by
        apply circleIntegral.integral_congr (hr.le.trans hrR.le)
        intro z hz
        simp only [resolvent_mul_resolvent (hK (houter hz)) (hK (hinner hw)) (hne z hz), smul_sub]
      _ = _ := by
        have hcontOuter : ContinuousOn (resolvent x) (Metric.sphere (1 : ℂ) |R|) := by
          simpa only [abs_of_nonneg (hr.le.trans hrR.le)] using hcont.mono houter
        rw [circleIntegral.integral_sub (hs.fun_smul_continuousOn continuousOn_const)
          (hs.fun_smul_continuousOn hcontOuter), circleIntegral.integral_smul_const,
          circleIntegral.integral_sub_inv_of_mem_ball hwR, smul_sub]
        change c • resolvent x w - _ = c • resolvent x w - c • (c⁻¹ • _)
        rw [smul_inv_smul₀ hc]
  have hmul :
      circleIntegral (resolvent x) 1 R * circleIntegral (resolvent x) 1 r =
        c • circleIntegral (resolvent x) 1 r := by
    calc
      _ = circleIntegral (fun w => circleIntegral (resolvent x) 1 R * resolvent x w) 1 r :=
        (circleIntegral_map (ContinuousLinearMap.mul ℂ T (circleIntegral (resolvent x) 1 R))
          hi).symm
      _ = circleIntegral (fun w => c • (resolvent x w - G w)) 1 r :=
        circleIntegral.integral_congr hr.le hpoint
      _ = _ := by
        rw [circleIntegral.integral_smul, circleIntegral.integral_sub hi
          ((hGc.mono Metric.sphere_subset_closedBall).circleIntegrable hr.le), hGzero, sub_zero]
  rw [heq] at hmul
  change (c⁻¹ • _) * (c⁻¹ • _) = c⁻¹ • _
  rw [smul_mul_smul_comm, hmul, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]

private theorem dense_idempotents {R S : Type*} [Ring R] [Algebra ℂ R] [UniformSpace R]
    [IsUniformAddGroup R] [CompleteSpace R] [TopologicalSpace.MetrizableSpace R]
    [LocallyConvexSpace ℝ R] [IsTopologicalRing R] [ContinuousSMul ℂ R]
    [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    (f : R →ₐ[ℂ] S) (hi : Function.Injective f) (hc : Continuous f) (hd : DenseRange f)
    (hf : ∀ x, IsUnit (f x) → IsUnit x)
    (n : ℕ) (e : Q S n) (U : Set (Matrix (Fin n) (Fin n) S))
    (hU : IsOpen U) (he : e.val ∈ U) :
    ∃ p : Q R n, (mapQ f.toRingHom p).val ∈ U := by
  let matNorm : NormedRing (Matrix (Fin n) (Fin n) S) := Matrix.linftyOpNormedRing
  letI : NormedRing (Matrix (Fin n) (Fin n) S) := matNorm
  letI : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) S) := Matrix.linftyOpNormedAlgebra
  letI : @CompleteSpace _ matNorm.toMetricSpace.toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → S))
  letI : TopologicalSpace.MetrizableSpace (Matrix (Fin n) (Fin n) R) :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace (Fin n → Fin n → R))
  letI : LocallyConvexSpace ℝ (Matrix (Fin n) (Fin n) R) :=
    inferInstanceAs (LocallyConvexSpace ℝ (Fin n → Fin n → R))
  let F : Matrix (Fin n) (Fin n) R →ₐ[ℂ] Matrix (Fin n) (Fin n) S := f.mapMatrix
  have hF : Continuous F :=
    continuous_matrix fun i j => hc.comp (continuous_id.matrix_elem i j)
  have hFu : ∀ x, IsUnit (F x) → IsUnit x :=
    matrix_reflect_units f.toRingHom hi hd hf n
  let r : ℝ := 1 / 3
  let R₀ : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hrR : r < R₀ := by norm_num [r, R₀]
  have hr₁ : r < 1 := by norm_num [r]
  let K := Metric.closedBall (1 : ℂ) R₀ \ Metric.ball 1 r
  have hK : IsCompact K := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have hKr : Metric.sphere (1 : ℂ) r ⊆ K := by
    intro z hz
    have hz' := Metric.mem_sphere.mp hz
    exact ⟨Metric.mem_closedBall.mpr (hz'.le.trans hrR.le), fun hz'' =>
      (Metric.mem_ball.mp hz'').ne hz'⟩
  have heK : K ⊆ resolventSet ℂ e.val := by
    intro z hz
    have hz₀ : z ≠ 0 := by
      rintro rfl
      have h : (1 : ℝ) ≤ R₀ := by simpa using Metric.mem_closedBall.mp hz.1
      norm_num [R₀] at h
    have hz₁ : z ≠ 1 := fun h => hz.2 (h.symm ▸ Metric.mem_ball_self hr)
    exact (resolvent_idempotent e.property hz₀ hz₁).1
  let c : ℂ := 2 * ↑Real.pi * Complex.I
  have hc₀ : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  let P := fun x : Matrix (Fin n) (Fin n) S => c⁻¹ • circleIntegral (resolvent x) 1 r
  have hPe : P e.val = e.val := by
    change c⁻¹ • circleIntegral (resolvent e.val) 1 r = e.val
    rw [circleIntegral_resolvent_idempotent e.property hr hr₁, ← show c = _ from rfl,
      inv_smul_smul₀ hc₀]
  have hP : ∀ᶠ x in 𝓝 e.val, P x ∈ U := by
    have hcont : ContinuousAt P e.val :=
      (continuousAt_circleIntegral_resolvent hr.le (hKr.trans heK)).const_smul c⁻¹
    exact hcont (hU.mem_nhds (hPe.symm ▸ he))
  obtain ⟨x, hxK, hxU⟩ := (denseRange_matrix f.toRingHom hd (Fin n)).mem_nhds
    ((eventually_resolventSet_contains_compact hK heK).and hP)
  obtain ⟨y, hy⟩ := circleIntegral_resolvent_mem_range F hF hFu x r
    (fun t => hxK (hKr (circleMap_mem_sphere _ hr.le t)))
  have hp : P (F x) * P (F x) = P (F x) :=
    circleIntegral_resolvent_projection hr hrR hxK
  have hyP : F (c⁻¹ • y) = P (F x) := by rw [map_smul, hy]
  have hyIdem : (c⁻¹ • y) * (c⁻¹ • y) = c⁻¹ • y := by
    apply injective_matrix f.toRingHom hi (Fin n)
    change F ((c⁻¹ • y) * (c⁻¹ • y)) = F (c⁻¹ • y)
    rwa [map_mul, hyP]
  refine ⟨⟨c⁻¹ • y, hyIdem⟩, ?_⟩
  change F (c⁻¹ • y) ∈ U
  rw [hyP]
  exact hxU

theorem OMA.solution : type_of% @OMA.S_mo_237501.main := by
  intro B A _ _ _ _ _ _ _ _ _ _ _ _ i hi hc hd hs
  apply restrict_kernel i
  let e := Unitization.equiv (R := ℂ) (A := B)
  letI : UniformSpace (Unitization ℂ B) := UniformSpace.comap e inferInstance
  have hu : IsUniformInducing e := ⟨rfl⟩
  let ue := e.toUniformEquivOfIsUniformInducing hu
  let ua := Unitization.uniformEquivProd (𝕜 := ℂ) (A := A)
  letI : IsUniformAddGroup (Unitization ℂ B) :=
    IsUniformInducing.isUniformAddGroup (Unitization.addEquiv ℂ B) hu
  letI : CompleteSpace (Unitization ℂ B) := ue.completeSpace_iff.2 inferInstance
  letI : TopologicalSpace.MetrizableSpace (Unitization ℂ B) :=
    ue.toHomeomorph.isEmbedding.metrizableSpace
  letI : LocallyConvexSpace ℝ (Unitization ℂ B) :=
    LocallyConvexSpace.induced (Unitization.linearEquiv ℝ ℂ B).toLinearMap
  letI : ContinuousSMul ℂ (Unitization ℂ B) :=
    continuousSMul_induced (Unitization.linearEquiv ℂ ℂ B)
  have hf₁ : Continuous (fun x : Unitization ℂ B => x.fst) :=
    continuous_fst.comp ue.continuous
  have hf₂ : Continuous (fun x : Unitization ℂ B => x.snd) :=
    continuous_snd.comp ue.continuous
  letI : IsTopologicalRing (Unitization ℂ B) := by
    apply IsTopologicalSemiring.toIsTopologicalRing
    refine { continuous_mul := ?_ }
    apply ue.toHomeomorph.isInducing.continuous_iff.mpr
    change Continuous (fun p : Unitization ℂ B × Unitization ℂ B =>
      (p.1.fst * p.2.fst, p.1.fst • p.2.snd + p.2.fst • p.1.snd + p.1.snd * p.2.snd))
    exact ((hf₁.comp continuous_fst).mul (hf₁.comp continuous_snd)).prodMk
      ((((hf₁.comp continuous_fst).smul (hf₂.comp continuous_snd)).add
        ((hf₁.comp continuous_snd).smul (hf₂.comp continuous_fst))).add
        ((hf₂.comp continuous_fst).mul (hf₂.comp continuous_snd)))
  let f := unitizationMap i
  have hf : f = ua.symm ∘ Prod.map id i ∘ ue := by
    funext b
    apply Unitization.toProd_injective
    exact unitizationMap_coords i b
  have hfi : Function.Injective f := by
    rw [hf]
    exact ua.symm.injective.comp ((Function.Injective.prodMap Function.injective_id hi).comp
      ue.injective)
  have hfc : Continuous f := by
    rw [hf]
    exact ua.symm.continuous.comp ((continuous_id.prodMap hc).comp ue.continuous)
  have hfd : DenseRange f := by
    rw [hf]
    exact ua.symm.surjective.denseRange.comp
      (((Function.surjective_id.denseRange : DenseRange (id : ℂ → ℂ)).prodMap hd).comp
        ue.surjective.denseRange (continuous_id.prodMap hc)) ua.symm.continuous
  refine unital_bijective_of_lifts f.toRingHom hfi hfd hs (fun n e => ?_)
  exact lift_conj_of_open f.toRingHom e (dense_idempotents f hfi hfc hfd hs n e)
