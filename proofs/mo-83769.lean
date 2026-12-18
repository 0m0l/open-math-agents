-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_83769

open OMA.S_mo_83769

namespace Mo83769Proof

universe u

section BasicPoly

variable {K : Type u} [Field K]

private lemma eval_aeval_eq {σ τ : Type*} (Q : σ → MvPolynomial τ K)
    (x : τ → K) (p : MvPolynomial σ K) :
    MvPolynomial.eval x (MvPolynomial.aeval Q p) =
      MvPolynomial.eval (fun j => MvPolynomial.eval x (Q j)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, MvPolynomial.eval_C]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

private def IsZariskiClosed {n : ℕ} (Z : Set (Fin n → K)) : Prop :=
  ∃ E : Set (MvPolynomial (Fin n) K), Z = {x | ∀ p ∈ E, MvPolynomial.eval x p = 0}

private def vanishingIdeal {n : ℕ} (U : Set (Fin n → K)) : Ideal (MvPolynomial (Fin n) K) where
  carrier := {p | ∀ x ∈ U, MvPolynomial.eval x p = 0}
  add_mem' hp hq x hx := by simp [map_add, hp x hx, hq x hx]
  zero_mem' x _ := by simp
  smul_mem' r p hp x hx := by simp [smul_eq_mul, map_mul, hp x hx]

private def zariskiClosure {n : ℕ} (U : Set (Fin n → K)) : Set (Fin n → K) :=
  {x | ∀ p ∈ vanishingIdeal U, MvPolynomial.eval x p = 0}

private lemma subset_zariskiClosure {n : ℕ} (U : Set (Fin n → K)) :
    U ⊆ zariskiClosure U :=
  fun x hx _ hp => hp x hx

private lemma isZariskiClosed_zariskiClosure {n : ℕ} (U : Set (Fin n → K)) :
    IsZariskiClosed (zariskiClosure U) :=
  ⟨(vanishingIdeal U : Set (MvPolynomial (Fin n) K)), rfl⟩

private lemma zariskiClosure_minimal {n : ℕ} {U Z : Set (Fin n → K)}
    (hZ : IsZariskiClosed Z) (hUZ : U ⊆ Z) : zariskiClosure U ⊆ Z := by
  rcases hZ with ⟨E, rfl⟩
  intro x hx p hp
  exact hx p (fun y hy => hUZ hy p hp)

private lemma zariskiClosure_eq_self {n : ℕ} {Z : Set (Fin n → K)}
    (hZ : IsZariskiClosed Z) : zariskiClosure Z = Z :=
  Set.Subset.antisymm (zariskiClosure_minimal hZ Set.Subset.rfl) (subset_zariskiClosure Z)

private lemma zariski_descending_stabilizes {n : ℕ} (Z : ℕ → Set (Fin n → K))
    (hcl : ∀ k, IsZariskiClosed (Z k)) (hanti : ∀ k, Z (k + 1) ⊆ Z k) :
    ∃ k, Z k = Z (k + 1) := by
  have hantiAll : Antitone Z := antitone_nat_of_succ_le hanti
  let f : ℕ →o Ideal (MvPolynomial (Fin n) K) :=
    { toFun := fun k => vanishingIdeal (Z k)
      monotone' := fun a b hab p hp x hx => hp x (hantiAll hab hx) }
  have hnoeth : IsNoetherian (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) :=
    inferInstance
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth f
  refine ⟨k, ?_⟩
  have heq : vanishingIdeal (Z k) = vanishingIdeal (Z (k + 1)) := hk (k + 1) (Nat.le_succ k)
  rw [← zariskiClosure_eq_self (hcl k), ← zariskiClosure_eq_self (hcl (k + 1))]
  ext x
  simp only [zariskiClosure, Set.mem_ofPred_eq, heq]

private lemma isRegular_id (X : AffineSet K) : X.IsRegular X id :=
  fun j => ⟨MvPolynomial.X j, fun x => by simp⟩

private lemma isRegular_const (X Y : AffineSet K) (y : Y.points) :
    X.IsRegular Y (fun _ => y) :=
  fun j => ⟨MvPolynomial.C (y.val j), fun _ => by simp⟩

private lemma isRegular_comp {X Y Z : AffineSet K}
    {f : X.points → Y.points} {g : Y.points → Z.points}
    (hf : X.IsRegular Y f) (hg : Y.IsRegular Z g) : X.IsRegular Z (g ∘ f) := by
  choose Qf hQf using hf
  intro k
  obtain ⟨p, hp⟩ := hg k
  refine ⟨MvPolynomial.aeval Qf p, fun x => ?_⟩
  rw [eval_aeval_eq]
  have hfun : (fun j => MvPolynomial.eval x.val (Qf j)) = (f x).val := funext fun j => hQf j x
  rw [hfun, hp (f x)]
  rfl

private lemma isZariskiClosed_preimage {X Y : AffineSet K}
    {f : X.points → Y.points} (hf : X.IsRegular Y f)
    {Z : Set (Fin Y.dim → K)} (hZ : IsZariskiClosed Z) :
    IsZariskiClosed {x : Fin X.dim → K | ∃ hx : x ∈ X.points, (f ⟨x, hx⟩).val ∈ Z} := by
  rcases X.closed with ⟨EX, hEX⟩
  rcases hZ with ⟨EZ, hEZ⟩
  choose Q hQ using hf
  refine ⟨EX ∪ (MvPolynomial.aeval Q '' EZ), ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hfx⟩ p (hp | ⟨q, hq, rfl⟩)
    · rw [hEX] at hx
      exact hx p hp
    · rw [eval_aeval_eq]
      have hfun : (fun j => MvPolynomial.eval x (Q j)) = (f ⟨x, hx⟩).val :=
        funext fun j => hQ j ⟨x, hx⟩
      rw [hfun]
      rw [hEZ] at hfx
      exact hfx q hq
  · intro hx
    have hxX : x ∈ X.points := by
      rw [hEX]
      intro p hp
      exact hx p (Or.inl hp)
    refine ⟨hxX, ?_⟩
    rw [hEZ]
    intro q hq
    have h1 := hx (MvPolynomial.aeval Q q) (Or.inr ⟨q, hq, rfl⟩)
    rw [eval_aeval_eq] at h1
    have hfun : (fun j => MvPolynomial.eval x (Q j)) = (f ⟨x, hxX⟩).val :=
      funext fun j => hQ j ⟨x, hxX⟩
    rwa [hfun] at h1

private lemma isZariskiClosed_eqLocus {X Y : AffineSet K}
    {f g : X.points → Y.points} (hf : X.IsRegular Y f) (hg : X.IsRegular Y g) :
    IsZariskiClosed {x : Fin X.dim → K | ∃ hx : x ∈ X.points, f ⟨x, hx⟩ = g ⟨x, hx⟩} := by
  rcases X.closed with ⟨EX, hEX⟩
  choose Qf hQf using hf
  choose Qg hQg using hg
  refine ⟨EX ∪ Set.range (fun j : Fin Y.dim => Qf j - Qg j), ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hfg⟩ p (hp | ⟨j, rfl⟩)
    · rw [hEX] at hx
      exact hx p hp
    · simp [map_sub, hQf j ⟨x, hx⟩, hQg j ⟨x, hx⟩, hfg]
  · intro hx
    have hxX : x ∈ X.points := by
      rw [hEX]
      intro p hp
      exact hx p (Or.inl hp)
    refine ⟨hxX, Subtype.ext (funext fun j => ?_)⟩
    have h1 := hx (Qf j - Qg j) (Or.inr ⟨j, rfl⟩)
    simp only [map_sub, hQf j ⟨x, hxX⟩, hQg j ⟨x, hxX⟩, sub_eq_zero] at h1
    exact h1

private lemma isRegular_leftMul (S : AffineSemigroup K) (a : S.space.points) :
    S.space.IsRegular S.space (fun x => a * x) := by
  intro j
  obtain ⟨p, hp⟩ := S.regularMul j
  let Q : Fin S.space.dim ⊕ Fin S.space.dim → MvPolynomial (Fin S.space.dim) K :=
    Sum.elim (fun i => MvPolynomial.C (a.val i)) MvPolynomial.X
  refine ⟨MvPolynomial.aeval Q p, fun x => ?_⟩
  rw [eval_aeval_eq]
  have hfun : (fun s => MvPolynomial.eval x.val (Q s)) = Sum.elim a.val x.val := by
    funext s
    cases s with
    | inl i => simp [Q]
    | inr i => simp [Q]
  rw [hfun, hp a x]

private lemma isRegular_rightMul (S : AffineSemigroup K) (b : S.space.points) :
    S.space.IsRegular S.space (fun x => x * b) := by
  intro j
  obtain ⟨p, hp⟩ := S.regularMul j
  let Q : Fin S.space.dim ⊕ Fin S.space.dim → MvPolynomial (Fin S.space.dim) K :=
    Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (b.val i))
  refine ⟨MvPolynomial.aeval Q p, fun x => ?_⟩
  rw [eval_aeval_eq]
  have hfun : (fun s => MvPolynomial.eval x.val (Q s)) = Sum.elim x.val b.val := by
    funext s
    cases s with
    | inl i => simp [Q]
    | inr i => simp [Q]
  rw [hfun, hp x b]

end BasicPoly

section AlgGroupBridge

variable {K : Type u} [Field K]

private structure AlgGroupOps (S : AffineSemigroup K) where
  one : S.space.points
  inv : S.space.points → S.space.points
  one_mul : ∀ x, one * x = x
  mul_one : ∀ x, x * one = x
  inv_mul : ∀ x, inv x * x = one
  mul_inv : ∀ x, x * inv x = one
  inv_mul_rev : ∀ x y, inv (x * y) = inv y * inv x
  inv_reg : S.space.IsRegular S.space inv

private lemma AlgGroupOps.toIsAlgebraicGroup {S : AffineSemigroup K}
    (ops : AlgGroupOps S) : S.IsAlgebraicGroup := by
  let _ : One S.space.points := ⟨ops.one⟩
  let _ : Inv S.space.points := ⟨ops.inv⟩
  let g : Group S.space.points := Group.ofLeftAxioms mul_assoc ops.one_mul ops.inv_mul
  exact ⟨g, fun _ _ => rfl, ops.inv_reg⟩

private def AlgGroupOps.ofLeft {S : AffineSemigroup K}
    (one : S.space.points) (inv : S.space.points → S.space.points)
    (h1l : ∀ x, one * x = x) (hil : ∀ x, inv x * x = one)
    (hinvReg : S.space.IsRegular S.space inv) : AlgGroupOps S :=
  letI : One S.space.points := ⟨one⟩
  letI : Inv S.space.points := ⟨inv⟩
  let g : Group S.space.points := Group.ofLeftAxioms mul_assoc h1l hil
  { one := one
    inv := inv
    one_mul := h1l
    mul_one := fun x => @_root_.mul_one _ g.toMulOneClass x
    inv_mul := hil
    mul_inv := fun x => @_root_.mul_inv_cancel _ g x
    inv_mul_rev := fun x y => @_root_.mul_inv_rev _ g.toDivisionMonoid x y
    inv_reg := hinvReg }

private def powInSemigroup {S : Type*} [Semigroup S] (one : S) (x : S) : ℕ → S
  | 0 => one
  | n + 1 => powInSemigroup one x n * x

private def AlgGroupOps.zpowHom {S : AffineSemigroup K} (ops : AlgGroupOps S)
    (x : S.space.points) : Multiplicative ℤ →ₙ* S.space.points :=
  letI : One S.space.points := ⟨ops.one⟩
  letI : Inv S.space.points := ⟨ops.inv⟩
  letI : Group S.space.points := Group.ofLeftAxioms mul_assoc ops.one_mul ops.inv_mul
  { toFun := fun z => x ^ (Multiplicative.toAdd z)
    map_mul' := fun a b => by
      change x ^ (Multiplicative.toAdd a + Multiplicative.toAdd b) = _
      exact zpow_add x (Multiplicative.toAdd a) (Multiplicative.toAdd b) }

private lemma AlgGroupOps.zpowHom_ofNat {S : AffineSemigroup K} (ops : AlgGroupOps S)
    (x : S.space.points) (n : ℕ) :
    ops.zpowHom x (Multiplicative.ofAdd (n : ℤ)) = powInSemigroup ops.one x n := by
  let _ : One S.space.points := ⟨ops.one⟩
  let _ : Inv S.space.points := ⟨ops.inv⟩
  let _ : Group S.space.points := Group.ofLeftAxioms mul_assoc ops.one_mul ops.inv_mul
  induction n with
  | zero => exact zpow_zero x
  | succ k ih =>
    have hstep : ops.zpowHom x (Multiplicative.ofAdd ((k + 1 : ℕ) : ℤ)) =
        ops.zpowHom x (Multiplicative.ofAdd (k : ℤ)) * ops.zpowHom x (Multiplicative.ofAdd (1 : ℤ)) := by
      rw [← map_mul]; congr 1
    rw [hstep, ih]
    change powInSemigroup ops.one x k * (x ^ (1 : ℤ)) = powInSemigroup ops.one x k * x
    rw [zpow_one]

end AlgGroupBridge

section ProductAffine

variable {K : Type u} [Field K]

private def fstCoord {m n : ℕ} (z : Fin (m + n) → K) : Fin m → K :=
  fun i => z (finSumFinEquiv (Sum.inl i))

private def sndCoord {m n : ℕ} (z : Fin (m + n) → K) : Fin n → K :=
  fun j => z (finSumFinEquiv (Sum.inr j))

private def pairCoord {m n : ℕ} (x : Fin m → K) (y : Fin n → K) : Fin (m + n) → K :=
  fun k => Sum.elim x y (finSumFinEquiv.symm k)

omit [Field K] in
private lemma fstCoord_pairCoord {m n : ℕ} (x : Fin m → K) (y : Fin n → K) :
    fstCoord (pairCoord x y) = x := by
  funext i; simp [fstCoord, pairCoord]

omit [Field K] in
private lemma sndCoord_pairCoord {m n : ℕ} (x : Fin m → K) (y : Fin n → K) :
    sndCoord (pairCoord x y) = y := by
  funext j; simp [sndCoord, pairCoord]

omit [Field K] in
private lemma pairCoord_fst_snd {m n : ℕ} (z : Fin (m + n) → K) :
    pairCoord (fstCoord z) (sndCoord z) = z := by
  funext k
  cases h : finSumFinEquiv.symm k with
  | inl i =>
    simp only [pairCoord, fstCoord, h, Sum.elim_inl]
    rw [← h, finSumFinEquiv.apply_symm_apply]
  | inr j =>
    simp only [pairCoord, sndCoord, h, Sum.elim_inr]
    rw [← h, finSumFinEquiv.apply_symm_apply]

private abbrev affineSetProd (X Y : AffineSet K) : AffineSet K where
  dim := X.dim + Y.dim
  points := {z | fstCoord z ∈ X.points ∧ sndCoord z ∈ Y.points}
  closed := by
    rcases X.closed with ⟨EX, hEX⟩
    rcases Y.closed with ⟨EY, hEY⟩
    refine ⟨(MvPolynomial.rename (fun i : Fin X.dim => finSumFinEquiv (Sum.inl i)) '' EX) ∪
      (MvPolynomial.rename (fun j : Fin Y.dim => finSumFinEquiv (Sum.inr j)) '' EY), ?_⟩
    ext z
    constructor
    · rintro ⟨hx, hy⟩ p (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · rw [MvPolynomial.eval_rename]
        rw [hEX] at hx
        exact hx q hq
      · rw [MvPolynomial.eval_rename]
        rw [hEY] at hy
        exact hy q hq
    · intro hz
      constructor
      · rw [hEX]
        intro q hq
        have h1 := hz _ (Or.inl ⟨q, hq, rfl⟩)
        rw [MvPolynomial.eval_rename] at h1
        exact h1
      · rw [hEY]
        intro q hq
        have h1 := hz _ (Or.inr ⟨q, hq, rfl⟩)
        rw [MvPolynomial.eval_rename] at h1
        exact h1

private def prodFstPt {X Y : AffineSet K} (z : (affineSetProd X Y).points) : X.points :=
  ⟨fstCoord z.val, z.property.1⟩

private def prodSndPt {X Y : AffineSet K} (z : (affineSetProd X Y).points) : Y.points :=
  ⟨sndCoord z.val, z.property.2⟩

private def prodMkPt {X Y : AffineSet K} (x : X.points) (y : Y.points) :
    (affineSetProd X Y).points :=
  ⟨pairCoord x.val y.val, by
    change fstCoord (pairCoord x.val y.val) ∈ X.points ∧ sndCoord (pairCoord x.val y.val) ∈ Y.points
    rw [fstCoord_pairCoord, sndCoord_pairCoord]
    exact ⟨x.property, y.property⟩⟩

private lemma prodPt_ext {X Y : AffineSet K} {z₁ z₂ : (affineSetProd X Y).points}
    (h1 : prodFstPt z₁ = prodFstPt z₂) (h2 : prodSndPt z₁ = prodSndPt z₂) : z₁ = z₂ := by
  apply Subtype.ext
  rw [← pairCoord_fst_snd z₁.val, ← pairCoord_fst_snd z₂.val]
  have hf : fstCoord z₁.val = fstCoord z₂.val := congrArg Subtype.val h1
  have hs : sndCoord z₁.val = sndCoord z₂.val := congrArg Subtype.val h2
  rw [hf, hs]

private lemma prodFstPt_prodMkPt {X Y : AffineSet K} (x : X.points) (y : Y.points) :
    prodFstPt (prodMkPt x y) = x :=
  Subtype.ext (fstCoord_pairCoord x.val y.val)

private lemma prodSndPt_prodMkPt {X Y : AffineSet K} (x : X.points) (y : Y.points) :
    prodSndPt (prodMkPt x y) = y :=
  Subtype.ext (sndCoord_pairCoord x.val y.val)

private def affineSemigroupProd (S T : AffineSemigroup K) : AffineSemigroup K where
  space := affineSetProd S.space T.space
  semigroup :=
    { mul := fun x y => prodMkPt (prodFstPt x * prodFstPt y) (prodSndPt x * prodSndPt y)
      mul_assoc := fun a b c => by
        apply prodPt_ext
        · change prodFstPt (prodMkPt (prodFstPt (prodMkPt (prodFstPt a * prodFstPt b) (prodSndPt a * prodSndPt b)) * prodFstPt c) _) =
            prodFstPt (prodMkPt (prodFstPt a * prodFstPt (prodMkPt (prodFstPt b * prodFstPt c) (prodSndPt b * prodSndPt c))) _)
          rw [prodFstPt_prodMkPt, prodFstPt_prodMkPt, prodFstPt_prodMkPt, prodFstPt_prodMkPt, mul_assoc]
        · change prodSndPt (prodMkPt _ (prodSndPt (prodMkPt (prodFstPt a * prodFstPt b) (prodSndPt a * prodSndPt b)) * prodSndPt c)) =
            prodSndPt (prodMkPt _ (prodSndPt a * prodSndPt (prodMkPt (prodFstPt b * prodFstPt c) (prodSndPt b * prodSndPt c))))
          rw [prodSndPt_prodMkPt, prodSndPt_prodMkPt, prodSndPt_prodMkPt, prodSndPt_prodMkPt, mul_assoc] }
  regularMul := by
    intro k
    cases hk : finSumFinEquiv.symm k with
    | inl i =>
      obtain ⟨p, hp⟩ := S.regularMul i
      let r : Fin S.space.dim ⊕ Fin S.space.dim →
          Fin (S.space.dim + T.space.dim) ⊕ Fin (S.space.dim + T.space.dim) :=
        Sum.map (fun a => finSumFinEquiv (Sum.inl a)) (fun a => finSumFinEquiv (Sum.inl a))
      refine ⟨MvPolynomial.rename r p, fun x y => ?_⟩
      rw [MvPolynomial.eval_rename]
      have hcomp : Sum.elim x.val y.val ∘ r = Sum.elim (prodFstPt x).val (prodFstPt y).val := by
        funext s; cases s <;> rfl
      rw [hcomp, hp (prodFstPt x) (prodFstPt y)]
      change (prodFstPt x * prodFstPt y).val i =
        Sum.elim (prodFstPt x * prodFstPt y).val (prodSndPt x * prodSndPt y).val (finSumFinEquiv.symm k)
      rw [hk]; rfl
    | inr j =>
      obtain ⟨p, hp⟩ := T.regularMul j
      let r : Fin T.space.dim ⊕ Fin T.space.dim →
          Fin (S.space.dim + T.space.dim) ⊕ Fin (S.space.dim + T.space.dim) :=
        Sum.map (fun a => finSumFinEquiv (Sum.inr a)) (fun a => finSumFinEquiv (Sum.inr a))
      refine ⟨MvPolynomial.rename r p, fun x y => ?_⟩
      rw [MvPolynomial.eval_rename]
      have hcomp : Sum.elim x.val y.val ∘ r = Sum.elim (prodSndPt x).val (prodSndPt y).val := by
        funext s; cases s <;> rfl
      rw [hcomp, hp (prodSndPt x) (prodSndPt y)]
      change (prodSndPt x * prodSndPt y).val j =
        Sum.elim (prodFstPt x * prodFstPt y).val (prodSndPt x * prodSndPt y).val (finSumFinEquiv.symm k)
      rw [hk]; rfl

private def algGroupOpsProd {S T : AffineSemigroup K}
    (opsS : AlgGroupOps S) (opsT : AlgGroupOps T) :
    AlgGroupOps (affineSemigroupProd S T) :=
  AlgGroupOps.ofLeft (S := affineSemigroupProd S T)
    (prodMkPt opsS.one opsT.one)
    (fun z => prodMkPt (opsS.inv (prodFstPt z)) (opsT.inv (prodSndPt z)))
    (fun z => by
      apply prodPt_ext
      · change prodFstPt (prodMkPt (prodFstPt (prodMkPt opsS.one opsT.one) * prodFstPt z) _) = prodFstPt z
        rw [prodFstPt_prodMkPt, prodFstPt_prodMkPt, opsS.one_mul]
      · change prodSndPt (prodMkPt _ (prodSndPt (prodMkPt opsS.one opsT.one) * prodSndPt z)) = prodSndPt z
        rw [prodSndPt_prodMkPt, prodSndPt_prodMkPt, opsT.one_mul])
    (fun z => by
      apply prodPt_ext
      · change prodFstPt (prodMkPt (prodFstPt (prodMkPt (opsS.inv (prodFstPt z)) (opsT.inv (prodSndPt z))) * prodFstPt z) _) =
          prodFstPt (prodMkPt opsS.one opsT.one)
        rw [prodFstPt_prodMkPt, prodFstPt_prodMkPt, prodFstPt_prodMkPt, opsS.inv_mul]
      · change prodSndPt (prodMkPt _ (prodSndPt (prodMkPt (opsS.inv (prodFstPt z)) (opsT.inv (prodSndPt z))) * prodSndPt z)) =
          prodSndPt (prodMkPt opsS.one opsT.one)
        rw [prodSndPt_prodMkPt, prodSndPt_prodMkPt, prodSndPt_prodMkPt, opsT.inv_mul])
    (by
      change ∀ k : Fin (S.space.dim + T.space.dim),
        ∃ p : MvPolynomial (Fin (S.space.dim + T.space.dim)) K,
          ∀ z : (affineSetProd S.space T.space).points,
            MvPolynomial.eval z.val p = (prodMkPt (opsS.inv (prodFstPt z)) (opsT.inv (prodSndPt z))).val k
      intro k
      cases hk : finSumFinEquiv.symm k with
      | inl i =>
        obtain ⟨p, hp⟩ := opsS.inv_reg i
        refine ⟨MvPolynomial.rename (fun a : Fin S.space.dim => finSumFinEquiv (Sum.inl a)) p, fun z => ?_⟩
        rw [MvPolynomial.eval_rename]
        change MvPolynomial.eval (prodFstPt z).val p =
          Sum.elim (opsS.inv (prodFstPt z)).val (opsT.inv (prodSndPt z)).val (finSumFinEquiv.symm k)
        rw [hk, hp (prodFstPt z)]; rfl
      | inr j =>
        obtain ⟨p, hp⟩ := opsT.inv_reg j
        refine ⟨MvPolynomial.rename (fun a : Fin T.space.dim => finSumFinEquiv (Sum.inr a)) p, fun z => ?_⟩
        rw [MvPolynomial.eval_rename]
        change MvPolynomial.eval (prodSndPt z).val p =
          Sum.elim (opsS.inv (prodFstPt z)).val (opsT.inv (prodSndPt z)).val (finSumFinEquiv.symm k)
        rw [hk, hp (prodSndPt z)]; rfl)

private def prodFstHom (S T : AffineSemigroup K) :
    (affineSemigroupProd S T).space.points →ₙ* S.space.points where
  toFun := prodFstPt
  map_mul' _ _ := by
    apply Subtype.ext
    exact fstCoord_pairCoord _ _

private def prodSndHom (S T : AffineSemigroup K) :
    (affineSemigroupProd S T).space.points →ₙ* T.space.points where
  toFun := prodSndPt
  map_mul' _ _ := by
    apply Subtype.ext
    exact sndCoord_pairCoord _ _

private lemma isRegular_prodFst (S T : AffineSemigroup K) :
    (affineSemigroupProd S T).space.IsRegular S.space (prodFstHom S T) :=
  fun i => ⟨MvPolynomial.X (finSumFinEquiv (Sum.inl i)), fun _ => MvPolynomial.eval_X _⟩

private lemma isRegular_prodSnd (S T : AffineSemigroup K) :
    (affineSemigroupProd S T).space.IsRegular T.space (prodSndHom S T) :=
  fun j => ⟨MvPolynomial.X (finSumFinEquiv (Sum.inr j)), fun _ => MvPolynomial.eval_X _⟩

end ProductAffine

section ClosedSubgroup

variable {K : Type u} [Field K]

private lemma closedSubsemigroup_isSubgroup (G : AffineSemigroup K)
    (ops : AlgGroupOps G)
    {H : Set (Fin G.space.dim → K)}
    (hHG : H ⊆ G.space.points)
    (hHcl : IsZariskiClosed H)
    (hHmul : ∀ x (hx : x ∈ H), ∀ y (hy : y ∈ H), (⟨x, hHG hx⟩ * ⟨y, hHG hy⟩ : G.space.points).val ∈ H) :
    ∀ x (hx : x ∈ H),
      ops.one.val ∈ H ∧ (ops.inv ⟨x, hHG hx⟩).val ∈ H := by
  intro h hh
  let h₀ : G.space.points := ⟨h, hHG hh⟩
  let Z : ℕ → Set (Fin G.space.dim → K) := fun k =>
    {y | ∃ hy : y ∈ G.space.points, (ops.inv (powInSemigroup ops.one h₀ k) * ⟨y, hy⟩).val ∈ H}
  have hZcl : ∀ k, IsZariskiClosed (Z k) := fun k =>
    isZariskiClosed_preimage (isRegular_leftMul G (ops.inv (powInSemigroup ops.one h₀ k))) hHcl
  have hZanti : ∀ k, Z (k + 1) ⊆ Z k := by
    intro k y ⟨hy, hyH⟩
    refine ⟨hy, ?_⟩
    have hstep : ops.inv (powInSemigroup ops.one h₀ k) * ⟨y, hy⟩ =
        h₀ * (ops.inv (powInSemigroup ops.one h₀ (k + 1)) * ⟨y, hy⟩) := by
      rw [show powInSemigroup ops.one h₀ (k + 1) = powInSemigroup ops.one h₀ k * h₀ from rfl,
        ops.inv_mul_rev, ← mul_assoc, ← mul_assoc, ops.mul_inv h₀, ops.one_mul]
    rw [hstep]
    exact hHmul h hh _ hyH
  obtain ⟨k, hk⟩ := zariski_descending_stabilizes Z hZcl hZanti
  have hleftInv : ∀ a (ha : a ∈ H), (ops.inv h₀ * ⟨a, hHG ha⟩).val ∈ H := by
    intro a ha
    let a₀ : G.space.points := ⟨a, hHG ha⟩
    let y : G.space.points := powInSemigroup ops.one h₀ k * a₀
    have hyk : y.val ∈ Z k := by
      refine ⟨y.property, ?_⟩
      have hcancel : ops.inv (powInSemigroup ops.one h₀ k) * y = a₀ := by
        dsimp [y]
        rw [← mul_assoc, ops.inv_mul, ops.one_mul]
      rw [hcancel]
      exact ha
    rw [hk] at hyk
    rcases hyk with ⟨_, hyH⟩
    have hsimp : ops.inv (powInSemigroup ops.one h₀ (k + 1)) * y = ops.inv h₀ * a₀ := by
      rw [show powInSemigroup ops.one h₀ (k + 1) = powInSemigroup ops.one h₀ k * h₀ from rfl]
      dsimp [y]
      rw [ops.inv_mul_rev, mul_assoc, ← mul_assoc (ops.inv (powInSemigroup ops.one h₀ k)),
        ops.inv_mul, ops.one_mul]
    rwa [hsimp] at hyH
  have hone : ops.one.val ∈ H := by
    have h1 := hleftInv h hh
    rw [ops.inv_mul h₀] at h1
    exact h1
  refine ⟨hone, ?_⟩
  have h2 := hleftInv ops.one.val hone
  rw [ops.mul_one] at h2
  exact h2

private def closedSubgroupSemigroup (G : AffineSemigroup K)
    (H : Set (Fin G.space.dim → K))
    (hHG : H ⊆ G.space.points)
    (hHcl : IsZariskiClosed H)
    (hHmul : ∀ x (hx : x ∈ H), ∀ y (hy : y ∈ H), (⟨x, hHG hx⟩ * ⟨y, hHG hy⟩ : G.space.points).val ∈ H) :
    AffineSemigroup K where
  space := ⟨G.space.dim, H, hHcl⟩
  semigroup :=
    { mul := fun x y => ⟨(⟨x.val, hHG x.property⟩ * ⟨y.val, hHG y.property⟩ : G.space.points).val,
        hHmul x.val x.property y.val y.property⟩
      mul_assoc := fun a b c => by
        apply Subtype.ext
        change (⟨a.val, hHG a.property⟩ * ⟨b.val, hHG b.property⟩ * ⟨c.val, hHG c.property⟩ : G.space.points).val =
          (⟨a.val, hHG a.property⟩ * (⟨b.val, hHG b.property⟩ * ⟨c.val, hHG c.property⟩) : G.space.points).val
        exact congrArg Subtype.val (mul_assoc (⟨a.val, hHG a.property⟩ : G.space.points)
          ⟨b.val, hHG b.property⟩ ⟨c.val, hHG c.property⟩) }
  regularMul := by
    intro j
    obtain ⟨p, hp⟩ := G.regularMul j
    exact ⟨p, fun x y => hp ⟨x.val, hHG x.property⟩ ⟨y.val, hHG y.property⟩⟩

private def closedSubgroupAlgGroupOps (G : AffineSemigroup K) (ops : AlgGroupOps G)
    (H : Set (Fin G.space.dim → K))
    (hHG : H ⊆ G.space.points)
    (hHcl : IsZariskiClosed H)
    (hHne : H.Nonempty)
    (hHmul : ∀ x (hx : x ∈ H), ∀ y (hy : y ∈ H), (⟨x, hHG hx⟩ * ⟨y, hHG hy⟩ : G.space.points).val ∈ H) :
    AlgGroupOps (closedSubgroupSemigroup G H hHG hHcl hHmul) :=
  let h1H : ops.one.val ∈ H := by
    obtain ⟨x₀, hx₀⟩ := hHne
    exact (closedSubsemigroup_isSubgroup G ops hHG hHcl hHmul x₀ hx₀).1
  let hinvH : ∀ x (hx : x ∈ H), (ops.inv ⟨x, hHG hx⟩).val ∈ H :=
    fun x hx => (closedSubsemigroup_isSubgroup G ops hHG hHcl hHmul x hx).2
  AlgGroupOps.ofLeft (S := closedSubgroupSemigroup G H hHG hHcl hHmul)
    ⟨ops.one.val, h1H⟩
    (fun x => ⟨(ops.inv ⟨x.val, hHG x.property⟩).val, hinvH x.val x.property⟩)
    (fun x => by
      apply Subtype.ext
      change (ops.one * ⟨x.val, hHG x.property⟩ : G.space.points).val = x.val
      exact congrArg Subtype.val (ops.one_mul ⟨x.val, hHG x.property⟩))
    (fun x => by
      apply Subtype.ext
      change (ops.inv ⟨x.val, hHG x.property⟩ * ⟨x.val, hHG x.property⟩ : G.space.points).val = ops.one.val
      exact congrArg Subtype.val (ops.inv_mul ⟨x.val, hHG x.property⟩))
    (by
      intro j
      obtain ⟨p, hp⟩ := ops.inv_reg j
      exact ⟨p, fun x => hp ⟨x.val, hHG x.property⟩⟩)

private def closedSubgroupIncl (G : AffineSemigroup K)
    (H : Set (Fin G.space.dim → K))
    (hHG : H ⊆ G.space.points)
    (hHcl : IsZariskiClosed H)
    (hHmul : ∀ x (hx : x ∈ H), ∀ y (hy : y ∈ H), (⟨x, hHG hx⟩ * ⟨y, hHG hy⟩ : G.space.points).val ∈ H) :
    (closedSubgroupSemigroup G H hHG hHcl hHmul).space.points →ₙ* G.space.points where
  toFun x := ⟨x.val, hHG x.property⟩
  map_mul' _ _ := rfl

private lemma isRegular_closedSubgroupIncl (G : AffineSemigroup K)
    (H : Set (Fin G.space.dim → K))
    (hHG : H ⊆ G.space.points)
    (hHcl : IsZariskiClosed H)
    (hHmul : ∀ x (hx : x ∈ H), ∀ y (hy : y ∈ H), (⟨x, hHG hx⟩ * ⟨y, hHG hy⟩ : G.space.points).val ∈ H) :
    (closedSubgroupSemigroup G H hHG hHcl hHmul).space.IsRegular G.space
      (closedSubgroupIncl G H hHG hHcl hHmul) :=
  fun j => ⟨MvPolynomial.X j, fun _ => MvPolynomial.eval_X _⟩

private lemma zariskiClosure_subsemigroup (G : AffineSemigroup K)
    {U : Set (Fin G.space.dim → K)}
    (hUG : U ⊆ G.space.points)
    (hUmul : ∀ x (hx : x ∈ U), ∀ y (hy : y ∈ U), (⟨x, hUG hx⟩ * ⟨y, hUG hy⟩ : G.space.points).val ∈ U) :
    ∃ hCG : zariskiClosure U ⊆ G.space.points,
      ∀ x (hx : x ∈ zariskiClosure U), ∀ y (hy : y ∈ zariskiClosure U),
        (⟨x, hCG hx⟩ * ⟨y, hCG hy⟩ : G.space.points).val ∈ zariskiClosure U := by
  have hCG : zariskiClosure U ⊆ G.space.points := zariskiClosure_minimal G.space.closed hUG
  refine ⟨hCG, ?_⟩
  have hstep1 : ∀ u (hu : u ∈ U), ∀ y (hy : y ∈ zariskiClosure U),
      (⟨u, hUG hu⟩ * ⟨y, hCG hy⟩ : G.space.points).val ∈ zariskiClosure U := by
    intro u hu
    let Wu : Set (Fin G.space.dim → K) :=
      {y | ∃ hy : y ∈ G.space.points, (⟨u, hUG hu⟩ * ⟨y, hy⟩ : G.space.points).val ∈ zariskiClosure U}
    have hWuCl : IsZariskiClosed Wu :=
      isZariskiClosed_preimage (isRegular_leftMul G ⟨u, hUG hu⟩) (isZariskiClosed_zariskiClosure U)
    have hUWu : U ⊆ Wu := fun y hy => ⟨hUG hy, subset_zariskiClosure U (hUmul u hu y hy)⟩
    intro y hy
    obtain ⟨_, hmem⟩ := zariskiClosure_minimal hWuCl hUWu hy
    exact hmem
  intro x hx y hy
  let Wy : Set (Fin G.space.dim → K) :=
    {z | ∃ hz : z ∈ G.space.points, (⟨z, hz⟩ * ⟨y, hCG hy⟩ : G.space.points).val ∈ zariskiClosure U}
  have hWyCl : IsZariskiClosed Wy :=
    isZariskiClosed_preimage (isRegular_rightMul G ⟨y, hCG hy⟩) (isZariskiClosed_zariskiClosure U)
  have hUWy : U ⊆ Wy := fun u hu => ⟨hUG hu, hstep1 u hu y hy⟩
  obtain ⟨_, hmem⟩ := zariskiClosure_minimal hWyCl hUWy hx
  exact hmem

private lemma closedSubgroup_contains_all_int_marks
    (G : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (ops : AlgGroupOps G.target)
    {H : Set (Fin G.target.space.dim → K)}
    (hHG : H ⊆ G.target.space.points)
    (hHcl : IsZariskiClosed H)
    (hHmul : ∀ x (hx : x ∈ H), ∀ y (hy : y ∈ H), (⟨x, hHG hx⟩ * ⟨y, hHG hy⟩ : G.target.space.points).val ∈ H)
    (d : ℕ)
    (hd : ∀ n : ℕ, d ≤ n → (G.mark (Multiplicative.ofAdd (n : ℤ))).val ∈ H) :
    ∀ z : ℤ, (G.mark (Multiplicative.ofAdd z)).val ∈ H := by
  have hsub := closedSubsemigroup_isSubgroup G.target ops hHG hHcl hHmul
  have hd0 : (G.mark (Multiplicative.ofAdd (d : ℤ))).val ∈ H := hd d le_rfl
  have hd1 : (G.mark (Multiplicative.ofAdd ((d + 1 : ℕ) : ℤ))).val ∈ H := hd (d + 1) (Nat.le_succ d)
  have honeH : ops.one.val ∈ H := (hsub _ hd0).1
  have hmark0 : G.mark (Multiplicative.ofAdd (0 : ℤ)) = ops.one := by
    have h0 : G.mark (Multiplicative.ofAdd (0 : ℤ)) * G.mark (Multiplicative.ofAdd (0 : ℤ)) =
        G.mark (Multiplicative.ofAdd (0 : ℤ)) := by
      rw [← G.mark.map_mul]; simp
    have h2 : G.mark (Multiplicative.ofAdd (0 : ℤ)) * G.mark (Multiplicative.ofAdd (0 : ℤ)) *
        ops.inv (G.mark (Multiplicative.ofAdd (0 : ℤ))) =
        G.mark (Multiplicative.ofAdd (0 : ℤ)) * ops.inv (G.mark (Multiplicative.ofAdd (0 : ℤ))) :=
      congrArg (· * ops.inv (G.mark (Multiplicative.ofAdd (0 : ℤ)))) h0
    rw [mul_assoc, ops.mul_inv, ops.mul_one] at h2
    exact h2
  have hmark1 : (G.mark (Multiplicative.ofAdd (1 : ℤ))).val ∈ H := by
    have hinvd : (ops.inv (G.mark (Multiplicative.ofAdd (d : ℤ)))).val ∈ H := (hsub _ hd0).2
    have hprod := hHmul _ hd1 _ hinvd
    have hrel : G.mark (Multiplicative.ofAdd ((d + 1 : ℕ) : ℤ)) *
        ops.inv (G.mark (Multiplicative.ofAdd (d : ℤ))) = G.mark (Multiplicative.ofAdd (1 : ℤ)) := by
      have hsplit : G.mark (Multiplicative.ofAdd ((d + 1 : ℕ) : ℤ)) =
          G.mark (Multiplicative.ofAdd (1 : ℤ)) * G.mark (Multiplicative.ofAdd (d : ℤ)) := by
        rw [← G.mark.map_mul]
        congr 1
        rw [← ofAdd_add]
        congr 1
        omega
      rw [hsplit, mul_assoc, ops.mul_inv, ops.mul_one]
    exact hrel ▸ hprod
  have hnat : ∀ n : ℕ, (G.mark (Multiplicative.ofAdd (n : ℤ))).val ∈ H := by
    intro n
    induction n with
    | zero =>
      change (G.mark (Multiplicative.ofAdd (0 : ℤ))).val ∈ H
      rw [hmark0]
      exact honeH
    | succ k ih =>
      have hsplit : G.mark (Multiplicative.ofAdd ((k + 1 : ℕ) : ℤ)) =
          G.mark (Multiplicative.ofAdd (k : ℤ)) * G.mark (Multiplicative.ofAdd (1 : ℤ)) := by
        rw [← G.mark.map_mul, ← ofAdd_add]
        congr 2
      rw [hsplit]
      exact hHmul _ ih _ hmark1
  have hneg : ∀ z : ℤ, G.mark (Multiplicative.ofAdd (-z)) = ops.inv (G.mark (Multiplicative.ofAdd z)) := by
    intro z
    have hp : G.mark (Multiplicative.ofAdd (-z)) * G.mark (Multiplicative.ofAdd z) = ops.one := by
      rw [← G.mark.map_mul]
      have hz : Multiplicative.ofAdd (-z) * Multiplicative.ofAdd z = Multiplicative.ofAdd (0 : ℤ) := by
        rw [← ofAdd_add]; simp
      rw [hz, hmark0]
    have h2 : (G.mark (Multiplicative.ofAdd (-z)) * G.mark (Multiplicative.ofAdd z)) *
        ops.inv (G.mark (Multiplicative.ofAdd z)) = ops.one * ops.inv (G.mark (Multiplicative.ofAdd z)) :=
      congrArg (· * ops.inv (G.mark (Multiplicative.ofAdd z))) hp
    rw [mul_assoc, ops.mul_inv, ops.mul_one, ops.one_mul] at h2
    exact h2
  intro z
  cases z with
  | ofNat n => exact hnat n
  | negSucc n =>
    have heq : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    rw [heq, hneg]
    exact (hsub _ (hnat (n + 1))).2

end ClosedSubgroup

section GLGroup

variable {K : Type u} [Field K]

private def glEquiv (r : ℕ) : (Fin r × Fin r) ⊕ Unit ≃ Fin (r * r + 1) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv

private def glMat {r : ℕ} (z : Fin (r * r + 1) → K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => z (glEquiv r (Sum.inl (i, j)))

private def glDetInv {r : ℕ} (z : Fin (r * r + 1) → K) : K :=
  z (glEquiv r (Sum.inr ()))

private def glPack {r : ℕ} (M : Matrix (Fin r) (Fin r) K) (u : K) : Fin (r * r + 1) → K :=
  fun k =>
    match (glEquiv r).symm k with
    | Sum.inl (i, j) => M i j
    | Sum.inr () => u

omit [Field K] in
private lemma glMat_glPack {r : ℕ} (M : Matrix (Fin r) (Fin r) K) (u : K) :
    glMat (glPack M u) = M := by
  ext i j
  simp [glMat, glPack]

omit [Field K] in
private lemma glDetInv_glPack {r : ℕ} (M : Matrix (Fin r) (Fin r) K) (u : K) :
    glDetInv (glPack M u) = u := by
  simp [glDetInv, glPack]

omit [Field K] in
private lemma glPack_eta {r : ℕ} (z : Fin (r * r + 1) → K) :
    glPack (glMat z) (glDetInv z) = z := by
  funext k
  cases h : (glEquiv r).symm k with
  | inl p =>
    rcases p with ⟨i, j⟩
    simp only [glPack, glMat, h, Matrix.of_apply]
    rw [← h, (glEquiv r).apply_symm_apply]
  | inr u =>
    cases u
    simp only [glPack, glDetInv, h]
    rw [← h, (glEquiv r).apply_symm_apply]

private noncomputable def genGLMat (r : ℕ) : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (r * r + 1)) K) :=
  Matrix.of fun i j => MvPolynomial.X (glEquiv r (Sum.inl (i, j)))

private noncomputable def genGLDetInv (r : ℕ) : MvPolynomial (Fin (r * r + 1)) K :=
  MvPolynomial.X (glEquiv r (Sum.inr ()))

private lemma eval_genGLMat_det {r : ℕ} (z : Fin (r * r + 1) → K) :
    MvPolynomial.eval z (genGLMat r).det = (glMat z).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [genGLMat, glMat]

private lemma eval_genGLMat_adjugate {r : ℕ} (z : Fin (r * r + 1) → K) (i j : Fin r) :
    MvPolynomial.eval z ((genGLMat r).adjugate i j) = (glMat z).adjugate i j := by
  have h := congrFun (congrFun (RingHom.map_adjugate (MvPolynomial.eval z) (genGLMat r)) i) j
  have hmat : (MvPolynomial.eval z).mapMatrix (genGLMat r) = glMat z := by
    ext a b; simp [genGLMat, glMat]
  rw [hmat] at h
  exact h

private abbrev glSpace (r : ℕ) : AffineSet K where
  dim := r * r + 1
  points := {z | (glMat z).det * glDetInv z = 1}
  closed := by
    refine ⟨{(genGLMat r).det * genGLDetInv r - 1}, ?_⟩
    ext z
    simp [eval_genGLMat_det, genGLDetInv, glDetInv, sub_eq_zero]

private def glSemigroup (r : ℕ) : AffineSemigroup K where
  space := glSpace r
  semigroup :=
    { mul := fun x y => ⟨glPack (glMat x.val * glMat y.val) (glDetInv x.val * glDetInv y.val), by
        change (glMat (glPack _ _)).det * glDetInv (glPack _ _) = 1
        rw [glMat_glPack, glDetInv_glPack, Matrix.det_mul]
        have hx : (glMat x.val).det * glDetInv x.val = 1 := x.property
        have hy : (glMat y.val).det * glDetInv y.val = 1 := y.property
        calc (glMat x.val).det * (glMat y.val).det * (glDetInv x.val * glDetInv y.val)
            = ((glMat x.val).det * glDetInv x.val) * ((glMat y.val).det * glDetInv y.val) := by ring
          _ = 1 * 1 := by rw [hx, hy]
          _ = 1 := one_mul 1⟩
      mul_assoc := fun a b c => by
        apply Subtype.ext
        change glPack (glMat (glPack _ _) * glMat c.val) (glDetInv (glPack _ _) * glDetInv c.val) =
          glPack (glMat a.val * glMat (glPack _ _)) (glDetInv a.val * glDetInv (glPack _ _))
        simp [glMat_glPack, glDetInv_glPack, mul_assoc] }
  regularMul := by
    intro k
    cases hk : (glEquiv r).symm k with
    | inl p =>
      rcases p with ⟨i, j⟩
      refine ⟨∑ t : Fin r,
        MvPolynomial.X (Sum.inl (glEquiv r (Sum.inl (i, t)))) *
        MvPolynomial.X (Sum.inr (glEquiv r (Sum.inl (t, j)))), fun x y => ?_⟩
      simp only [map_sum, map_mul, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
      change ∑ t : Fin r, (glMat x.val) i t * (glMat y.val) t j =
        glPack (glMat x.val * glMat y.val) (glDetInv x.val * glDetInv y.val) k
      simp [glPack, hk, Matrix.mul_apply]
    | inr u =>
      cases u
      refine ⟨MvPolynomial.X (Sum.inl (glEquiv r (Sum.inr ()))) *
        MvPolynomial.X (Sum.inr (glEquiv r (Sum.inr ()))), fun x y => ?_⟩
      simp only [map_mul, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
      change glDetInv x.val * glDetInv y.val =
        glPack (glMat x.val * glMat y.val) (glDetInv x.val * glDetInv y.val) k
      simp [glPack, hk]

private def glAlgGroupOps (r : ℕ) : AlgGroupOps (glSemigroup (K := K) r) :=
  AlgGroupOps.ofLeft (S := glSemigroup (K := K) r)
    ⟨glPack 1 1, by
      change (glMat (glPack 1 1)).det * glDetInv (glPack 1 1) = 1
      simp [glMat_glPack, glDetInv_glPack]⟩
    (fun x => ⟨glPack (glDetInv x.val • (glMat x.val).adjugate) (glMat x.val).det, by
      change (glMat (glPack _ _)).det * glDetInv (glPack _ _) = 1
      rw [glMat_glPack, glDetInv_glPack]
      have hmul1 : (glDetInv x.val • (glMat x.val).adjugate) * glMat x.val = 1 := by
        rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
        have hx : glDetInv x.val * (glMat x.val).det = 1 := by
          rw [mul_comm]; exact x.property
        rw [hx, one_smul]
      have hdet := congrArg Matrix.det hmul1
      simpa [Matrix.det_mul, mul_assoc] using hdet⟩)
    (fun x => by
      apply Subtype.ext
      let xv : Fin (r * r + 1) → K := x.val
      change glPack (glMat (glPack 1 1) * glMat xv) (glDetInv (glPack 1 1) * glDetInv xv) = xv
      rw [glMat_glPack, glDetInv_glPack, one_mul, one_mul, glPack_eta])
    (fun x => by
      apply Subtype.ext
      change glPack (glMat (glPack _ _) * glMat x.val) (glDetInv (glPack _ _) * glDetInv x.val) = glPack 1 1
      rw [glMat_glPack, glDetInv_glPack, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
      have hx : (glMat x.val).det * glDetInv x.val = 1 := x.property
      have hx' : glDetInv x.val * (glMat x.val).det = 1 := by rw [mul_comm]; exact hx
      rw [hx, hx', one_smul])
    (by
      change ∀ k : Fin (r * r + 1),
        ∃ p : MvPolynomial (Fin (r * r + 1)) K,
          ∀ x : (glSpace r).points,
            MvPolynomial.eval x.val p =
              glPack (glDetInv x.val • (glMat x.val).adjugate) (glMat x.val).det k
      intro k
      cases hk : (glEquiv r).symm k with
      | inl p =>
        rcases p with ⟨i, j⟩
        refine ⟨genGLDetInv r * (genGLMat r).adjugate i j, fun x => ?_⟩
        rw [map_mul, eval_genGLMat_adjugate]
        dsimp only [genGLDetInv]
        rw [MvPolynomial.eval_X]
        change glDetInv x.val * (glMat x.val).adjugate i j =
          glPack (glDetInv x.val • (glMat x.val).adjugate) (glMat x.val).det k
        simp [glPack, hk]
      | inr u =>
        cases u
        refine ⟨(genGLMat r).det, fun x => ?_⟩
        rw [eval_genGLMat_det]
        simp [glPack, hk])

private lemma glSemigroup_isAlgebraicGroup (r : ℕ) : (glSemigroup (K := K) r).IsAlgebraicGroup :=
  (glAlgGroupOps (K := K) r).toIsAlgebraicGroup

end GLGroup

section AdjoinOneAndLinearEmbed

variable {K : Type u} [Field K]

private abbrev adjoinOneSpace (S : AffineSet K) : AffineSet K where
  dim := S.dim + 1
  points := {z | (z (Fin.last S.dim) = 0 ∧ (fun j => z j.castSucc) ∈ S.points) ∨
                 (z (Fin.last S.dim) = 1 ∧ ∀ j : Fin S.dim, z j.castSucc = 0)}
  closed := by
    rcases S.closed with ⟨ES, hES⟩
    let t : MvPolynomial (Fin (S.dim + 1)) K := MvPolynomial.X (Fin.last S.dim)
    refine ⟨{t * (t - 1)} ∪
      Set.range (fun j : Fin S.dim => t * MvPolynomial.X j.castSucc) ∪
      ((fun p => (1 - t) * MvPolynomial.rename Fin.castSucc p) '' ES), ?_⟩
    ext z
    constructor
    · rintro (⟨ht, hx⟩ | ⟨ht, hx⟩) p ((hp | ⟨j, rfl⟩) | ⟨q, hq, rfl⟩)
      · rw [Set.mem_singleton_iff] at hp; subst hp; simp [t, ht]
      · simp [t, ht]
      · rw [map_mul, MvPolynomial.eval_rename]
        rw [hES] at hx
        have hq0 : MvPolynomial.eval (z ∘ Fin.castSucc) q = 0 := hx q hq
        rw [hq0, mul_zero]
      · rw [Set.mem_singleton_iff] at hp; subst hp; simp [t, ht]
      · simp [t, hx j]
      · simp [t, ht]
    · intro hz
      have ht01 : z (Fin.last S.dim) * (z (Fin.last S.dim) - 1) = 0 := by
        have h1 := hz (t * (t - 1)) (Or.inl (Or.inl rfl))
        simpa [t] using h1
      rcases mul_eq_zero.mp ht01 with ht0 | ht1
      · left
        refine ⟨ht0, ?_⟩
        rw [hES]
        intro q hq
        have h1 := hz ((1 - t) * MvPolynomial.rename Fin.castSucc q) (Or.inr ⟨q, hq, rfl⟩)
        rw [map_mul, map_sub, map_one, MvPolynomial.eval_X, ht0, sub_zero, one_mul,
          MvPolynomial.eval_rename] at h1
        exact h1
      · right
        have ht1' : z (Fin.last S.dim) = 1 := sub_eq_zero.mp ht1
        refine ⟨ht1', fun j => ?_⟩
        have h1 := hz (t * MvPolynomial.X j.castSucc) (Or.inl (Or.inr ⟨j, rfl⟩))
        simpa [t, ht1'] using h1

private def adjoinOneInl {S : AffineSet K} (x : S.points) : (adjoinOneSpace S).points :=
  ⟨Fin.snoc (α := fun _ => K) x.val 0, Or.inl ⟨by simp, by
    have : (fun j : Fin S.dim => Fin.snoc (α := fun _ => K) x.val 0 j.castSucc) = x.val := by
      funext j; simp
    rw [this]; exact x.property⟩⟩

private def adjoinOneId (S : AffineSet K) : (adjoinOneSpace S).points :=
  ⟨Fin.snoc (α := fun _ => K) 0 1, Or.inr ⟨by simp, fun j => by simp⟩⟩

private noncomputable def adjoinOneMulFn (S : AffineSemigroup K)
    (x y : (adjoinOneSpace S.space).points) : (adjoinOneSpace S.space).points :=
  open Classical in
  if hx : x.val (Fin.last S.space.dim) = 0 then
    if hy : y.val (Fin.last S.space.dim) = 0 then
      have hxS : (fun j => x.val j.castSucc) ∈ S.space.points := by
        rcases x.property with ⟨_, h⟩ | ⟨h1, _⟩
        · exact h
        · exfalso; exact zero_ne_one (hx.symm.trans h1)
      have hyS : (fun j => y.val j.castSucc) ∈ S.space.points := by
        rcases y.property with ⟨_, h⟩ | ⟨h1, _⟩
        · exact h
        · exfalso; exact zero_ne_one (hy.symm.trans h1)
      adjoinOneInl (⟨fun j => x.val j.castSucc, hxS⟩ * ⟨fun j => y.val j.castSucc, hyS⟩)
    else x
  else y

private lemma adjoinOne_eq_id_of_ne_zero {S : AffineSet K}
    (x : (adjoinOneSpace S).points) (hx : x.val (Fin.last S.dim) ≠ 0) :
    x = adjoinOneId S := by
  rcases x.property with ⟨h0, _⟩ | ⟨h1, hzero⟩
  · exact (hx h0).elim
  · apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [adjoinOneId, h1]
    · intro j; simp [adjoinOneId, hzero j]

private lemma adjoinOne_eq_inl_of_zero {S : AffineSet K}
    (x : (adjoinOneSpace S).points) (hx : x.val (Fin.last S.dim) = 0) :
    ∃ s : S.points, x = adjoinOneInl s := by
  rcases x.property with ⟨_, hs⟩ | ⟨h1, _⟩
  · refine ⟨⟨fun j => x.val j.castSucc, hs⟩, Subtype.ext ?_⟩
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [adjoinOneInl, hx]
    · intro j; simp [adjoinOneInl]
  · exfalso; exact zero_ne_one (hx.symm.trans h1)

private lemma adjoinOneMulFn_inl_inl (S : AffineSemigroup K) (a b : S.space.points) :
    adjoinOneMulFn S (adjoinOneInl a) (adjoinOneInl b) = adjoinOneInl (a * b) := by
  have h1 : (adjoinOneInl a).val (Fin.last S.space.dim) = 0 := by simp [adjoinOneInl]
  have h2 : (adjoinOneInl b).val (Fin.last S.space.dim) = 0 := by simp [adjoinOneInl]
  unfold adjoinOneMulFn
  rw [dif_pos h1, dif_pos h2]
  dsimp only
  congr 1
  have ha : (⟨fun j => (adjoinOneInl a).val j.castSucc, by
      rcases (adjoinOneInl a).property with ⟨_, h⟩ | ⟨h', _⟩
      · exact h
      · exact (zero_ne_one (h1.symm.trans h')).elim⟩ : S.space.points) = a := by
    apply Subtype.ext; funext j; simp [adjoinOneInl]
  have hb : (⟨fun j => (adjoinOneInl b).val j.castSucc, by
      rcases (adjoinOneInl b).property with ⟨_, h⟩ | ⟨h', _⟩
      · exact h
      · exact (zero_ne_one (h2.symm.trans h')).elim⟩ : S.space.points) = b := by
    apply Subtype.ext; funext j; simp [adjoinOneInl]
  exact congrArg₂ (· * ·) ha hb

private lemma adjoinOneMulFn_id_left (S : AffineSemigroup K) (x : (adjoinOneSpace S.space).points) :
    adjoinOneMulFn S (adjoinOneId S.space) x = x := by
  simp [adjoinOneMulFn, adjoinOneId]

private lemma adjoinOneMulFn_id_right (S : AffineSemigroup K) (x : (adjoinOneSpace S.space).points) :
    adjoinOneMulFn S x (adjoinOneId S.space) = x := by
  by_cases hx : x.val (Fin.last S.space.dim) = 0
  · simp [adjoinOneMulFn, adjoinOneId, hx]
  · rw [adjoinOne_eq_id_of_ne_zero x hx, adjoinOneMulFn_id_left]

private noncomputable def adjoinOne (S : AffineSemigroup K) : AffineSemigroup K where
  space := adjoinOneSpace S.space
  semigroup :=
    { mul := adjoinOneMulFn S
      mul_assoc := fun a b c => by
        change adjoinOneMulFn S (adjoinOneMulFn S a b) c = adjoinOneMulFn S a (adjoinOneMulFn S b c)
        by_cases ha : a.val (Fin.last S.space.dim) = 0
        · obtain ⟨a', rfl⟩ := adjoinOne_eq_inl_of_zero a ha
          by_cases hb : b.val (Fin.last S.space.dim) = 0
          · obtain ⟨b', rfl⟩ := adjoinOne_eq_inl_of_zero b hb
            by_cases hc : c.val (Fin.last S.space.dim) = 0
            · obtain ⟨c', rfl⟩ := adjoinOne_eq_inl_of_zero c hc
              rw [adjoinOneMulFn_inl_inl, adjoinOneMulFn_inl_inl, adjoinOneMulFn_inl_inl,
                adjoinOneMulFn_inl_inl, mul_assoc]
            · rw [adjoinOne_eq_id_of_ne_zero c hc, adjoinOneMulFn_id_right, adjoinOneMulFn_id_right]
          · rw [adjoinOne_eq_id_of_ne_zero b hb, adjoinOneMulFn_id_right, adjoinOneMulFn_id_left]
        · rw [adjoinOne_eq_id_of_ne_zero a ha, adjoinOneMulFn_id_left, adjoinOneMulFn_id_left] }
  regularMul := by
    let t₁ : MvPolynomial (Fin (S.space.dim + 1) ⊕ Fin (S.space.dim + 1)) K :=
      MvPolynomial.X (Sum.inl (Fin.last S.space.dim))
    let t₂ : MvPolynomial (Fin (S.space.dim + 1) ⊕ Fin (S.space.dim + 1)) K :=
      MvPolynomial.X (Sum.inr (Fin.last S.space.dim))
    intro i
    refine Fin.lastCases ?_ ?_ i
    · refine ⟨t₁ * t₂, fun x y => ?_⟩
      by_cases hx : x.val (Fin.last S.space.dim) = 0
      · obtain ⟨a, rfl⟩ := adjoinOne_eq_inl_of_zero x hx
        by_cases hy : y.val (Fin.last S.space.dim) = 0
        · obtain ⟨b, rfl⟩ := adjoinOne_eq_inl_of_zero y hy
          change MvPolynomial.eval _ (t₁ * t₂) = (adjoinOneMulFn S (adjoinOneInl a) (adjoinOneInl b)).val (Fin.last S.space.dim)
          rw [adjoinOneMulFn_inl_inl]
          simp [t₁, t₂, adjoinOneInl]
        · rw [adjoinOne_eq_id_of_ne_zero y hy]
          change MvPolynomial.eval _ (t₁ * t₂) = (adjoinOneMulFn S (adjoinOneInl a) (adjoinOneId S.space)).val (Fin.last S.space.dim)
          rw [adjoinOneMulFn_id_right]
          simp [t₁, t₂, adjoinOneInl, adjoinOneId]
      · rw [adjoinOne_eq_id_of_ne_zero x hx]
        change MvPolynomial.eval _ (t₁ * t₂) = (adjoinOneMulFn S (adjoinOneId S.space) y).val (Fin.last S.space.dim)
        rw [adjoinOneMulFn_id_left]
        simp [t₁, t₂, adjoinOneId]
    · intro j
      obtain ⟨p, hp⟩ := S.regularMul j
      let r : Fin S.space.dim ⊕ Fin S.space.dim → Fin (S.space.dim + 1) ⊕ Fin (S.space.dim + 1) :=
        Sum.map Fin.castSucc Fin.castSucc
      refine ⟨t₁ * MvPolynomial.X (Sum.inr j.castSucc) +
              t₂ * MvPolynomial.X (Sum.inl j.castSucc) +
              (1 - t₁) * (1 - t₂) * MvPolynomial.rename r p, fun x y => ?_⟩
      by_cases hx : x.val (Fin.last S.space.dim) = 0
      · obtain ⟨a, rfl⟩ := adjoinOne_eq_inl_of_zero x hx
        by_cases hy : y.val (Fin.last S.space.dim) = 0
        · obtain ⟨b, rfl⟩ := adjoinOne_eq_inl_of_zero y hy
          change MvPolynomial.eval _ _ = (adjoinOneMulFn S (adjoinOneInl a) (adjoinOneInl b)).val j.castSucc
          rw [adjoinOneMulFn_inl_inl]
          simp only [map_add, map_mul, map_sub, map_one, MvPolynomial.eval_X, MvPolynomial.eval_rename,
            t₁, t₂, Sum.elim_inl, Sum.elim_inr, adjoinOneInl, Fin.snoc_last, zero_mul, sub_zero,
            one_mul, zero_add, Fin.snoc_castSucc]
          have hcomp : Sum.elim (Fin.snoc (α := fun _ => K) a.val 0) (Fin.snoc (α := fun _ => K) b.val 0) ∘ r =
              Sum.elim a.val b.val := by
            funext s; cases s <;> simp [r]
          rw [hcomp, hp a b]
        · rw [adjoinOne_eq_id_of_ne_zero y hy]
          change MvPolynomial.eval _ _ = (adjoinOneMulFn S (adjoinOneInl a) (adjoinOneId S.space)).val j.castSucc
          rw [adjoinOneMulFn_id_right]
          simp [t₁, t₂, adjoinOneInl, adjoinOneId]
      · rw [adjoinOne_eq_id_of_ne_zero x hx]
        change MvPolynomial.eval _ _ = (adjoinOneMulFn S (adjoinOneId S.space) y).val j.castSucc
        rw [adjoinOneMulFn_id_left]
        by_cases hy : y.val (Fin.last S.space.dim) = 0
        · obtain ⟨b, rfl⟩ := adjoinOne_eq_inl_of_zero y hy
          simp [t₁, t₂, adjoinOneInl, adjoinOneId]
        · rw [adjoinOne_eq_id_of_ne_zero y hy]
          simp [t₁, t₂, adjoinOneId]

private lemma exists_eval_injective_aux {α : Type*} :
    ∀ (n : ℕ) (V : Submodule K (α → K)) [Module.Finite K V],
      Module.finrank K V = n →
      ∃ t : Fin n → α, Function.Injective (fun (v : V) (i : Fin n) => v.val (t i))
  | 0, V, _, hn => by
    have : Subsingleton V := Module.finrank_zero_iff.mp hn
    exact ⟨Fin.elim0, fun _ _ _ => Subsingleton.elim _ _⟩
  | n + 1, V, _, hn => by
    have hne : ∃ v : V, v ≠ 0 := by
      by_contra h
      push Not at h
      have : Subsingleton V := ⟨fun x y => by rw [h x, h y]⟩
      have h0 : Module.finrank K V = 0 := Module.finrank_zero_of_subsingleton
      omega
    obtain ⟨v₀, hv₀⟩ := hne
    have hv₀val : v₀.val ≠ 0 := fun h => hv₀ (Subtype.ext h)
    obtain ⟨a, ha⟩ : ∃ a : α, v₀.val a ≠ 0 := Function.ne_iff.mp hv₀val
    let ev : V →ₗ[K] K :=
      { toFun := fun w => w.val a
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrange : LinearMap.range ev = ⊤ := by
      rw [eq_top_iff]
      intro c _
      refine ⟨(c * (v₀.val a)⁻¹) • v₀, ?_⟩
      change (c * (v₀.val a)⁻¹) * v₀.val a = c
      rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
    have hker_rank : Module.finrank K (LinearMap.ker ev) = n := by
      have h1 := LinearMap.finrank_range_add_finrank_ker ev
      rw [hrange, finrank_top, Module.finrank_self, hn] at h1
      omega
    let W : Submodule K (α → K) := (V.subtype.comp (LinearMap.ker ev).subtype).range
    have hWequiv : LinearMap.ker ev ≃ₗ[K] W :=
      LinearEquiv.ofInjective (V.subtype.comp (LinearMap.ker ev).subtype)
        (Subtype.val_injective.comp Subtype.val_injective)
    have hWfin : Module.Finite K W := Module.Finite.equiv hWequiv
    have hWrank : Module.finrank K W = n := by
      rw [← hWequiv.finrank_eq, hker_rank]
    obtain ⟨t', ht'⟩ := exists_eval_injective_aux n W hWrank
    refine ⟨Fin.cons a t', fun w₁ w₂ heq => ?_⟩
    have hsub : w₁ - w₂ ∈ LinearMap.ker ev := by
      change (w₁ - w₂).val a = 0
      have h0 := congrFun heq 0
      simp only [Fin.cons_zero] at h0
      exact sub_eq_zero.mpr h0
    have hWmem : (w₁ - w₂).val ∈ W := ⟨⟨w₁ - w₂, hsub⟩, rfl⟩
    have hWzero : (⟨(w₁ - w₂).val, hWmem⟩ : W) = 0 := by
      apply ht'
      funext i
      have hi := congrFun heq i.succ
      simp only [Fin.cons_succ] at hi
      exact sub_eq_zero.mpr hi
    have hval0 : (w₁ - w₂).val = 0 := congrArg Subtype.val hWzero
    exact sub_eq_zero.mp (Subtype.ext hval0)

private structure MonoidMatrixEmbed (M : AffineSemigroup K) where
  N : ℕ
  Φ : M.space.points → Matrix (Fin N) (Fin N) K
  Φ_mul : ∀ x y, Φ (x * y) = Φ x * Φ y
  Φ_poly : ∀ a b : Fin N, ∃ P : MvPolynomial (Fin M.space.dim) K,
    ∀ x : M.space.points, MvPolynomial.eval x.val P = Φ x a b
  Λ : Matrix (Fin N) (Fin N) K → (Fin M.space.dim → K)
  Λ_Φ : ∀ x : M.space.points, Λ (Φ x) = x.val
  Λ_poly : ∀ j : Fin M.space.dim, ∃ Q : MvPolynomial (Fin (N * N)) K,
    ∀ X : Matrix (Fin N) (Fin N) K,
      MvPolynomial.eval (fun k => X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) Q = Λ X j

private lemma exists_monoidMatrixEmbed (M : AffineSemigroup K)
    (oneM : M.space.points)
    (h1l : ∀ x, oneM * x = x) (h1r : ∀ x, x * oneM = x) :
    Nonempty (MonoidMatrixEmbed M) := by
  classical
  let k := M.space.dim
  let V : Submodule K (M.space.points → K) :=
    Submodule.span K {f | ∃ (j : Fin k) (s : M.space.points), f = fun t => (t * s).val j}
  choose pmul hpmul using M.regularMul
  let monL : (Fin k ⊕ Fin k →₀ ℕ) → (M.space.points → K) :=
    fun m t => ∏ i : Fin k, (t.val i) ^ (m (Sum.inl i))
  let monR : (Fin k ⊕ Fin k →₀ ℕ) → M.space.points → K :=
    fun m s => ∏ i : Fin k, (s.val i) ^ (m (Sum.inr i))
  have hVfin : Module.Finite K V := by
    let F : Finset (M.space.points → K) :=
      Finset.univ.biUnion fun j : Fin k => (pmul j).support.image monL
    have hle : V ≤ Submodule.span K (F : Set (M.space.points → K)) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, s, rfl⟩
      have hexp : (fun t : M.space.points => (t * s).val j) =
          ∑ m ∈ (pmul j).support, (MvPolynomial.coeff m (pmul j) * monR m s) • monL m := by
        funext t
        conv_lhs => rw [← hpmul j t s, MvPolynomial.as_sum (pmul j)]
        simp only [map_sum, MvPolynomial.eval_monomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, monL, monR]
        ring
      rw [hexp]
      refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩)
    have : Module.Finite K (Submodule.span K (F : Set (M.space.points → K))) :=
      Module.Finite.span_of_finite K F.finite_toSet
    have : IsNoetherian K (Submodule.span K (F : Set (M.space.points → K))) :=
      isNoetherian_of_isNoetherianRing_of_finite _ _
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hVpoly : ∀ v : V, ∃ P : MvPolynomial (Fin k) K, ∀ t : M.space.points, MvPolynomial.eval t.val P = v.val t := by
    let PolySub : Submodule K (M.space.points → K) :=
      { carrier := {f | ∃ P : MvPolynomial (Fin k) K, ∀ t : M.space.points, MvPolynomial.eval t.val P = f t}
        add_mem' := fun ⟨P, hP⟩ ⟨Q, hQ⟩ => ⟨P + Q, fun t => by simp [map_add, hP t, hQ t]⟩
        zero_mem' := ⟨0, fun _ => by simp⟩
        smul_mem' := fun c _ ⟨P, hP⟩ => ⟨MvPolynomial.C c * P, fun t => by simp [map_mul, hP t]⟩ }
    have hle : V ≤ PolySub := by
      rw [Submodule.span_le]
      rintro _ ⟨j, s, rfl⟩
      exact isRegular_rightMul M s j
    intro v
    exact hle v.property
  have hVright : ∀ (s : M.space.points) (f : M.space.points → K),
      f ∈ V → (fun t => f (t * s)) ∈ V := by
    intro s f hf
    induction hf using Submodule.span_induction with
    | mem _ hg =>
      rcases hg with ⟨j, u, rfl⟩
      apply Submodule.subset_span
      refine ⟨j, s * u, ?_⟩
      funext t
      dsimp only
      rw [mul_assoc]
    | zero => exact Submodule.zero_mem V
    | add _ _ _ _ h1 h2 => exact Submodule.add_mem V h1 h2
    | smul c _ _ h1 => exact Submodule.smul_mem V c h1
  let Rlin : M.space.points → (V →ₗ[K] V) := fun s =>
    { toFun := fun v => ⟨fun t => v.val (t * s), hVright s v.val v.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hRmul : ∀ s₁ s₂, Rlin (s₁ * s₂) = (Rlin s₁).comp (Rlin s₂) := by
    intro s₁ s₂
    ext v t
    change v.val (t * (s₁ * s₂)) = v.val ((t * s₁) * s₂)
    rw [mul_assoc]
  let N := Module.finrank K V
  let b : Module.Basis (Fin N) K V := Module.finBasis K V
  let Φ : M.space.points → Matrix (Fin N) (Fin N) K :=
    fun s => LinearMap.toMatrix b b (Rlin s)
  have hΦmul : ∀ x y, Φ (x * y) = Φ x * Φ y := fun x y => by
    dsimp [Φ]
    rw [hRmul, LinearMap.toMatrix_comp b b b]
  obtain ⟨pts, hpts⟩ := exists_eval_injective_aux N V rfl
  let evalMap : V →ₗ[K] (Fin N → K) :=
    { toFun := fun v i => v.val (pts i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hevalBij : Function.Bijective evalMap := by
    refine ⟨hpts, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp [N])).mp hpts
  let eEquiv : V ≃ₗ[K] (Fin N → K) := LinearEquiv.ofBijective evalMap hevalBij
  let T : (Fin N → K) →ₗ[K] (Fin N → K) :=
    b.equivFun.toLinearMap.comp eEquiv.symm.toLinearMap
  have hTapply : ∀ (v : V) (a : Fin N),
      b.equivFun v a = ∑ ℓ : Fin N, T (Pi.single ℓ 1) a * v.val (pts ℓ) := by
    intro v a
    have hv : b.equivFun v = T (evalMap v) := by
      change b.equivFun v = b.equivFun (eEquiv.symm (eEquiv v))
      rw [eEquiv.symm_apply_apply]
    rw [hv]
    have hy : evalMap v = ∑ ℓ : Fin N, (evalMap v ℓ) • Pi.single ℓ (1 : K) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro ℓ _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    conv_lhs => rw [hy]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hΦeq : ∀ (s : M.space.points) (a c : Fin N), Φ s a c = b.equivFun (Rlin s (b c)) a :=
    fun s a c => LinearMap.toMatrix_apply b b (Rlin s) a c
  have hΦpoly : ∀ a c : Fin N, ∃ P : MvPolynomial (Fin k) K,
      ∀ s : M.space.points, MvPolynomial.eval s.val P = Φ s a c := by
    intro a c
    obtain ⟨Pc, hPc⟩ := hVpoly (b c)
    have hshift : ∀ ℓ : Fin N, ∃ Q : MvPolynomial (Fin k) K,
        ∀ s : M.space.points, MvPolynomial.eval s.val Q = (b c).val (pts ℓ * s) := by
      intro ℓ
      choose L hL using isRegular_leftMul M (pts ℓ)
      refine ⟨MvPolynomial.aeval L Pc, fun s => ?_⟩
      rw [eval_aeval_eq]
      have hfun : (fun i => MvPolynomial.eval s.val (L i)) = (pts ℓ * s).val :=
        funext fun i => hL i s
      rw [hfun, hPc (pts ℓ * s)]
    choose Q hQ using hshift
    refine ⟨∑ ℓ : Fin N, MvPolynomial.C (T (Pi.single ℓ 1) a) * Q ℓ, fun s => ?_⟩
    simp only [map_sum, map_mul, MvPolynomial.eval_C, hQ]
    rw [hΦeq s a c]
    exact (hTapply (Rlin s (b c)) a).symm
  have hcoordMem : ∀ j : Fin k, (fun t : M.space.points => t.val j) ∈ V := by
    intro j
    apply Submodule.subset_span
    refine ⟨j, oneM, ?_⟩
    funext t
    rw [h1r t]
  let β : Fin k → Fin N → K := fun j => b.equivFun ⟨fun t => t.val j, hcoordMem j⟩
  let Λ : Matrix (Fin N) (Fin N) K → (Fin k → K) :=
    fun X j => ∑ c : Fin N, ∑ a : Fin N, β j c * (b a).val oneM * X a c
  have hΛΦ : ∀ s : M.space.points, Λ (Φ s) = s.val := by
    intro s
    funext j
    have h1 : s.val j = (Rlin s ⟨fun t => t.val j, hcoordMem j⟩).val oneM := by
      change s.val j = (oneM * s).val j
      rw [h1l s]
    rw [h1]
    have h2 : (⟨fun t => t.val j, hcoordMem j⟩ : V) = ∑ c : Fin N, β j c • b c :=
      (b.sum_equivFun _).symm
    conv_rhs => rw [h2]
    rw [map_sum]
    simp only [Submodule.coe_sum, Finset.sum_apply, map_smul, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    dsimp [Λ]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h3 : Rlin s (b c) = ∑ a : Fin N, Φ s a c • b a := by
      conv_lhs => rw [← b.sum_equivFun (Rlin s (b c))]
      refine Finset.sum_congr rfl fun a _ => by rw [hΦeq s a c]
    conv_rhs => rw [h3]
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hΛpoly : ∀ j : Fin k, ∃ Q : MvPolynomial (Fin (N * N)) K,
      ∀ X : Matrix (Fin N) (Fin N) K,
        MvPolynomial.eval (fun idx => X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) Q = Λ X j := by
    intro j
    refine ⟨∑ c : Fin N, ∑ a : Fin N,
      MvPolynomial.C (β j c * (b a).val oneM) * MvPolynomial.X (finProdFinEquiv (a, c)), fun X => ?_⟩
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Equiv.symm_apply_apply]
    rfl
  exact ⟨⟨N, Φ, hΦmul, hΦpoly, Λ, hΛΦ, hΛpoly⟩⟩

end AdjoinOneAndLinearEmbed

section FittingAndDecomp

variable {K : Type u} [Field K]

private def posToInt : Positive →ₙ* Multiplicative ℤ where
  toFun n := Multiplicative.ofAdd (Int.ofNat (n.toAdd : ℕ))
  map_mul' a b := by
    change Multiplicative.ofAdd (Int.ofNat ((a.toAdd + b.toAdd : ℕ+) : ℕ)) =
      Multiplicative.ofAdd (Int.ofNat (a.toAdd : ℕ)) * Multiplicative.ofAdd (Int.ofNat (b.toAdd : ℕ))
    rw [← ofAdd_add]
    rfl

private lemma toMatrix'_mulVecLin {p q : ℕ} (M : Matrix (Fin p) (Fin q) K) :
    LinearMap.toMatrix' M.mulVecLin = M := by
  ext i j
  rw [LinearMap.toMatrix'_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp
  · intro c _ hne; simp [Pi.single_eq_of_ne hne]
  · intro hm; exact (hm (Finset.mem_univ j)).elim

private lemma mulVecLin_toMatrix' {p q : ℕ} (g : (Fin q → K) →ₗ[K] (Fin p → K)) :
    (LinearMap.toMatrix' g).mulVecLin = g := by
  apply LinearMap.ext
  intro x
  funext i
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  have hx : x = ∑ j : Fin q, x j • Pi.single j (1 : K) := by
    funext c
    rw [Finset.sum_apply, Finset.sum_eq_single c]
    · simp
    · intro j _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro hm; exact (hm (Finset.mem_univ c)).elim
  conv_rhs => rw [hx]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.toMatrix'_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma fitting_lemma {N : ℕ} (A : Matrix (Fin N) (Fin N) K) :
    ∃ (r : ℕ) (B : Matrix (Fin r) (Fin r) K)
      (Pto : Matrix (Fin N) (Fin r) K) (Pfrom : Matrix (Fin r) (Fin N) K),
      B.det ≠ 0 ∧
      Pfrom * Pto = 1 ∧
      A * Pto = Pto * B ∧
      Pfrom * A = B * Pfrom ∧
      ∀ n : ℕ, N ≤ n → A ^ n = Pto * B ^ n * Pfrom := by
  let f : (Fin N → K) →ₗ[K] (Fin N → K) := Matrix.mulVecLin A
  have hfpow : ∀ k : ℕ, f ^ k = Matrix.mulVecLin (A ^ k) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.mulVecLin_one]; rfl
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, Matrix.mulVecLin_mul]; rfl
  have hrange_anti : ∀ k : ℕ, LinearMap.range (f ^ (k + 1)) ≤ LinearMap.range (f ^ k) := by
    intro k
    rw [pow_succ]
    exact LinearMap.range_comp_le_range _ _
  have hstab : ∃ k ≤ N, LinearMap.range (f ^ k) = LinearMap.range (f ^ (k + 1)) := by
    by_contra h
    push Not at h
    have hdrop : ∀ m ≤ N + 1, Module.finrank K (LinearMap.range (f ^ m)) + m ≤ N := by
      intro m hm
      induction m with
      | zero =>
        simp only [add_zero]
        have hle := Submodule.finrank_le (LinearMap.range (f ^ 0))
        simpa using hle
      | succ j ih =>
        have hj : j ≤ N := by omega
        have hlt : LinearMap.range (f ^ (j + 1)) < LinearMap.range (f ^ j) :=
          lt_of_le_of_ne (hrange_anti j) (Ne.symm (h j hj))
        have hfl : Module.finrank K (LinearMap.range (f ^ (j + 1))) <
            Module.finrank K (LinearMap.range (f ^ j)) :=
          Submodule.finrank_lt_finrank_of_lt hlt
        have hih := ih (by omega)
        omega
    have hcontra := hdrop (N + 1) le_rfl
    omega
  obtain ⟨k₀, hk₀N, hk₀eq⟩ := hstab
  have hrange_const : ∀ m : ℕ, k₀ ≤ m → LinearMap.range (f ^ m) = LinearMap.range (f ^ k₀) := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : LinearMap.range (f ^ (k₀ + (d + 1))) =
          Submodule.map f (LinearMap.range (f ^ (k₀ + d))) := by
        rw [show k₀ + (d + 1) = (k₀ + d) + 1 by omega, pow_succ']
        exact LinearMap.range_comp (f ^ (k₀ + d)) f
      rw [h1, ih (Nat.le_add_right k₀ d), ← LinearMap.range_comp (f ^ k₀) f]
      have h2 : (f ∘ₗ f ^ k₀) = f ^ (k₀ + 1) := (pow_succ' f k₀).symm
      rw [h2, ← hk₀eq]
  have hrN1 : LinearMap.range (f ^ (N + 1)) = LinearMap.range (f ^ N) := by
    rw [hrange_const (N + 1) (by omega), hrange_const N hk₀N]
  have hr2N : LinearMap.range (f ^ (2 * N)) = LinearMap.range (f ^ N) := by
    rw [hrange_const (2 * N) (by omega), hrange_const N hk₀N]
  have hker2N : LinearMap.ker (f ^ (2 * N)) = LinearMap.ker (f ^ N) := by
    have hle : LinearMap.ker (f ^ N) ≤ LinearMap.ker (f ^ (2 * N)) := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [show 2 * N = N + N by omega, pow_add, Module.End.mul_apply, hx, map_zero]
    have hrank : Module.finrank K (LinearMap.ker (f ^ N)) =
        Module.finrank K (LinearMap.ker (f ^ (2 * N))) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (f ^ N)
      have h2 := LinearMap.finrank_range_add_finrank_ker (f ^ (2 * N))
      rw [hr2N] at h2
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hle hrank).symm
  let Vinv := LinearMap.range (f ^ N)
  let Vnil := LinearMap.ker (f ^ N)
  have hcompl : IsCompl Vinv Vnil := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro v ⟨w, rfl⟩ hv
      rw [LinearMap.mem_ker] at hv
      have hw : w ∈ LinearMap.ker (f ^ (2 * N)) := by
        rw [LinearMap.mem_ker, show 2 * N = N + N by omega, pow_add, Module.End.mul_apply]
        exact hv
      rw [hker2N, LinearMap.mem_ker] at hw
      exact hw
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : (f ^ N) x ∈ LinearMap.range (f ^ (2 * N)) := by
        rw [hr2N]; exact ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hx
      have hdecomp : x = (f ^ N) y + (x - (f ^ N) y) := by abel
      rw [hdecomp]
      refine Submodule.add_mem_sup ⟨y, rfl⟩ ?_
      rw [LinearMap.mem_ker, map_sub, ← Module.End.mul_apply, ← pow_add,
        show N + N = 2 * N by omega, hy, sub_self]
  have hVinv_inv : ∀ v ∈ Vinv, f v ∈ Vinv := by
    rintro v ⟨w, rfl⟩
    have : f ((f ^ N) w) ∈ LinearMap.range (f ^ (N + 1)) := by
      rw [pow_succ']; exact ⟨w, rfl⟩
    rwa [hrN1] at this
  have hVnil_inv : ∀ v ∈ Vnil, f v ∈ Vnil := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hv, map_zero]
  let r := Module.finrank K Vinv
  let b1 : Module.Basis (Fin r) K Vinv := Module.finBasis K Vinv
  let prodEq : (Vinv × Vnil) ≃ₗ[K] (Fin N → K) := Submodule.prodEquivOfIsCompl Vinv Vnil hcompl
  let PtoLin : (Fin r → K) →ₗ[K] (Fin N → K) := Vinv.subtype.comp b1.equivFun.symm.toLinearMap
  let PfromLin : (Fin N → K) →ₗ[K] (Fin r → K) :=
    b1.equivFun.toLinearMap.comp ((LinearMap.fst K Vinv Vnil).comp prodEq.symm.toLinearMap)
  have hPfrom_Pto : PfromLin.comp PtoLin = LinearMap.id := by
    apply LinearMap.ext
    intro x
    funext i
    change b1.equivFun (prodEq.symm (Vinv.subtype (b1.equivFun.symm x))).1 i = x i
    have hpair : prodEq (b1.equivFun.symm x, (0 : Vnil)) = Vinv.subtype (b1.equivFun.symm x) := by
      change (b1.equivFun.symm x).val + (0 : Vnil).val = (b1.equivFun.symm x).val
      exact add_zero _
    rw [← hpair, prodEq.symm_apply_apply]
    exact congrFun (b1.equivFun.apply_symm_apply x) i
  have hPto_Pfrom_inv : ∀ v : Vinv, PtoLin (PfromLin v.val) = v.val := by
    intro v
    have hpair : prodEq (v, (0 : Vnil)) = v.val := by
      change v.val + (0 : Vnil).val = v.val
      exact add_zero _
    change Vinv.subtype (b1.equivFun.symm (b1.equivFun (prodEq.symm v.val).1)) = v.val
    conv_lhs => rw [← hpair, prodEq.symm_apply_apply]
    exact congrArg Subtype.val (b1.equivFun.symm_apply_apply v)
  have hPfrom_nil : ∀ v : Vnil, PfromLin v.val = 0 := by
    intro v
    have hpair : prodEq ((0 : Vinv), v) = v.val := by
      change (0 : Vinv).val + v.val = v.val
      exact zero_add _
    change b1.equivFun (prodEq.symm v.val).1 = 0
    rw [← hpair, prodEq.symm_apply_apply]
    simp
  let Blin : (Fin r → K) →ₗ[K] (Fin r → K) := PfromLin.comp (f.comp PtoLin)
  let B := LinearMap.toMatrix' Blin
  let Pto := LinearMap.toMatrix' PtoLin
  let Pfrom := LinearMap.toMatrix' PfromLin
  have hf_Pto : f.comp PtoLin = PtoLin.comp Blin := by
    apply LinearMap.ext
    intro x
    have hmem : f (PtoLin x) ∈ Vinv := hVinv_inv _ (b1.equivFun.symm x).property
    exact (hPto_Pfrom_inv ⟨f (PtoLin x), hmem⟩).symm
  have hPfrom_f : PfromLin.comp f = Blin.comp PfromLin := by
    apply LinearMap.ext
    intro v
    obtain ⟨⟨v1, v2⟩, hv⟩ := prodEq.surjective v
    have hv' : v = v1.val + v2.val := hv.symm
    rw [hv']
    simp only [LinearMap.comp_apply, map_add]
    have h1 : PfromLin (f v2.val) = 0 := hPfrom_nil ⟨f v2.val, hVnil_inv v2.val v2.property⟩
    have h2 : PfromLin v2.val = 0 := hPfrom_nil v2
    have h3 : PtoLin (PfromLin v1.val) = v1.val := hPto_Pfrom_inv v1
    simp [Blin, h1, h2, h3]
  have hB_inj : Function.Injective Blin := by
    intro x y hxy
    have h1 : f (PtoLin x) = f (PtoLin y) := by
      have hx := congrArg (fun g => g x) hf_Pto
      have hy := congrArg (fun g => g y) hf_Pto
      simp only [LinearMap.comp_apply] at hx hy
      rw [hx, hy, hxy]
    have hsub : PtoLin (x - y) ∈ Vnil := by
      rw [LinearMap.mem_ker]
      have h0 : f (PtoLin (x - y)) = 0 := by rw [map_sub, map_sub, h1, sub_self]
      cases N with
      | zero => simp
      | succ m =>
        rw [pow_succ, Module.End.mul_apply, h0, map_zero]
    have hmem : PtoLin (x - y) ∈ Vinv := (b1.equivFun.symm (x - y)).property
    have hzero : PtoLin (x - y) = 0 := Submodule.disjoint_def.mp hcompl.1 _ hmem hsub
    have hxy0 : x - y = 0 := by
      have := congrArg PfromLin hzero
      have hid := congrArg (fun g => g (x - y)) hPfrom_Pto
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hid
      rwa [hid, map_zero] at this
    exact sub_eq_zero.mp hxy0
  have hBdet : B.det ≠ 0 := by
    have hbij : Function.Bijective Blin :=
      ⟨hB_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hB_inj⟩
    let eB : (Fin r → K) ≃ₗ[K] (Fin r → K) := LinearEquiv.ofBijective Blin hbij
    let Binv := LinearMap.toMatrix' eB.symm.toLinearMap
    have hprod : B * Binv = 1 := by
      dsimp [B, Binv]
      rw [← LinearMap.toMatrix'_comp]
      have hc : Blin.comp eB.symm.toLinearMap = LinearMap.id := by
        apply LinearMap.ext; intro x; exact eB.apply_symm_apply x
      rw [hc, LinearMap.toMatrix'_id]
    intro h0
    have h1 := congrArg Matrix.det hprod
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hPfromPto : Pfrom * Pto = 1 := by
    dsimp [Pfrom, Pto]
    rw [← LinearMap.toMatrix'_comp, hPfrom_Pto, LinearMap.toMatrix'_id]
  have hAPto : A * Pto = Pto * B := by
    dsimp [Pto, B]
    have hA : A = LinearMap.toMatrix' f := (toMatrix'_mulVecLin A).symm
    rw [hA, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, hf_Pto]
  have hPfromA : Pfrom * A = B * Pfrom := by
    dsimp [Pfrom, B]
    have hA : A = LinearMap.toMatrix' f := (toMatrix'_mulVecLin A).symm
    rw [hA, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, hPfrom_f]
  have hApowPto : ∀ m : ℕ, A ^ m * Pto = Pto * B ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAPto, Matrix.mul_assoc, ← pow_succ']
  have hpow : ∀ n : ℕ, N ≤ n → A ^ n = Pto * B ^ n * Pfrom := by
    intro n hn
    rw [← toMatrix'_mulVecLin (A ^ n), ← toMatrix'_mulVecLin (Pto * B ^ n * Pfrom)]
    congr 1
    apply LinearMap.ext
    intro v
    obtain ⟨⟨v1, v2⟩, hv⟩ := prodEq.surjective v
    have hv' : v = v1.val + v2.val := hv.symm
    rw [hv', map_add, map_add]
    have hv2 : (Matrix.mulVecLin (A ^ n)) v2.val = 0 := by
      rw [← hfpow n]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show N + d = d + N by omega, pow_add, Module.End.mul_apply]
      have h0 : (f ^ N) v2.val = 0 := v2.property
      rw [h0, map_zero]
    have hv2' : (Matrix.mulVecLin (Pto * B ^ n * Pfrom)) v2.val = 0 := by
      simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply, Pfrom, mulVecLin_toMatrix']
      rw [hPfrom_nil v2, map_zero, map_zero]
    have hv1 : (Matrix.mulVecLin (A ^ n)) v1.val = (Matrix.mulVecLin (Pto * B ^ n * Pfrom)) v1.val := by
      have h1 : v1.val = PtoLin (PfromLin v1.val) := (hPto_Pfrom_inv v1).symm
      conv_lhs => rw [h1]
      have h2 : Matrix.mulVecLin (A ^ n) (PtoLin (PfromLin v1.val)) =
          (Matrix.mulVecLin (A ^ n * Pto)) (PfromLin v1.val) := by
        rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, mulVecLin_toMatrix']
        rfl
      rw [h2, hApowPto n]
      simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply, Pfrom, mulVecLin_toMatrix']
    rw [hv1, hv2, hv2']
  exact ⟨r, B, Pto, Pfrom, hBdet, hPfromPto, hAPto, hPfromA, hpow⟩

private structure Decomp (i : TestObject K Positive (fun _ => True)) where
  d : ℕ
  hd : 1 ≤ d
  H : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup
  H_ops : AlgGroupOps H.target
  ι : H.target.space.points →ₙ* i.target.space.points
  ι_reg : H.target.space.IsRegular i.target.space ι
  ι_mark : ∀ n : Positive, d ≤ n.toAdd.val → ι (H.mark (posToInt n)) = i.mark n
  ι_mul_left : ∀ (n : Positive) (h : H.target.space.points),
    i.mark n * ι h = ι (H.mark (posToInt n) * h)
  ι_mul_right : ∀ (h : H.target.space.points) (n : Positive),
    ι h * i.mark n = ι (h * H.mark (posToInt n))

private lemma exists_decomp (i : TestObject K Positive (fun _ => True)) : Nonempty (Decomp i) := by
  let S := i.target
  let M := adjoinOne S
  let toM : S.space.points → M.space.points := adjoinOneInl
  have htoM_mul : ∀ s₁ s₂ : S.space.points, toM (s₁ * s₂) = toM s₁ * toM s₂ :=
    fun s₁ s₂ => (adjoinOneMulFn_inl_inl S s₁ s₂).symm
  obtain ⟨emb⟩ := exists_monoidMatrixEmbed M (adjoinOneId S.space)
    (adjoinOneMulFn_id_left S) (adjoinOneMulFn_id_right S)
  let N := emb.N
  let Ψ : S.space.points → Matrix (Fin N) (Fin N) K := fun s => emb.Φ (toM s)
  have hΨmul : ∀ s₁ s₂, Ψ (s₁ * s₂) = Ψ s₁ * Ψ s₂ := fun s₁ s₂ => by
    dsimp only [Ψ]
    rw [htoM_mul s₁ s₂, emb.Φ_mul]
  let ΛS : Matrix (Fin N) (Fin N) K → (Fin S.space.dim → K) :=
    fun X j => emb.Λ X j.castSucc
  have hΛSΨ : ∀ s : S.space.points, ΛS (Ψ s) = s.val := by
    intro s
    funext j
    change emb.Λ (emb.Φ (toM s)) j.castSucc = s.val j
    rw [emb.Λ_Φ (toM s)]
    simp [toM, adjoinOneInl]
  have hΨinj : Function.Injective Ψ := fun s₁ s₂ h => by
    apply Subtype.ext
    rw [← hΛSΨ s₁, ← hΛSΨ s₂, h]
  let flatMat : Matrix (Fin N) (Fin N) K → (Fin (N * N) → K) :=
    fun X k => X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let unflatMat : (Fin (N * N) → K) → Matrix (Fin N) (Fin N) K :=
    fun z => Matrix.of fun a b => z (finProdFinEquiv (a, b))
  have hflat_unflat : ∀ z, flatMat (unflatMat z) = z := by
    intro z; funext k
    change z (finProdFinEquiv (finProdFinEquiv.symm k)) = z k
    rw [Equiv.apply_symm_apply]
  have hunflat_flat : ∀ X, unflatMat (flatMat X) = X := by
    intro X; ext a b; simp only [unflatMat, flatMat, Matrix.of_apply, Equiv.symm_apply_apply]
  have hΨclosed : IsZariskiClosed {z : Fin (N * N) → K | ∃ s : S.space.points, unflatMat z = Ψ s} := by
    rcases M.space.closed with ⟨EM, hEM⟩
    choose QΛ hQΛ using emb.Λ_poly
    choose PΦ hPΦ using emb.Φ_poly
    let E1 : Set (MvPolynomial (Fin (N * N)) K) := (MvPolynomial.aeval QΛ) '' EM
    let E2 : Set (MvPolynomial (Fin (N * N)) K) := {QΛ (Fin.last S.space.dim)}
    let E3 : Set (MvPolynomial (Fin (N * N)) K) :=
      Set.range fun p : Fin N × Fin N =>
        MvPolynomial.aeval QΛ (PΦ p.1 p.2) - MvPolynomial.X (finProdFinEquiv p)
    refine ⟨E1 ∪ E2 ∪ E3, ?_⟩
    ext z
    constructor
    · rintro ⟨s, hs⟩ poly ((⟨q, hq, rfl⟩ | hlast) | ⟨⟨a, b⟩, rfl⟩)
      · rw [eval_aeval_eq]
        have h1 : (fun idx => MvPolynomial.eval z (QΛ idx)) = (toM s).val := by
          funext idx
          have hz : MvPolynomial.eval z (QΛ idx) = emb.Λ (unflatMat z) idx := by
            conv_lhs => rw [← hflat_unflat z]
            exact hQΛ idx (unflatMat z)
          rw [hz, hs]
          exact congrFun (emb.Λ_Φ (toM s)) idx
        rw [h1]
        let mv : Fin M.space.dim → K := (toM s).val
        have hmem : mv ∈ M.space.points := (toM s).property
        rw [hEM] at hmem
        exact hmem q hq
      · rw [Set.mem_singleton_iff] at hlast; subst hlast
        have hz : MvPolynomial.eval z (QΛ (Fin.last S.space.dim)) = emb.Λ (unflatMat z) (Fin.last S.space.dim) := by
          conv_lhs => rw [← hflat_unflat z]
          exact hQΛ (Fin.last S.space.dim) (unflatMat z)
        rw [hz, hs]
        have h1 : emb.Λ (emb.Φ (toM s)) (Fin.last S.space.dim) = (toM s).val (Fin.last S.space.dim) :=
          congrFun (emb.Λ_Φ (toM s)) (Fin.last S.space.dim)
        change emb.Λ (emb.Φ (toM s)) (Fin.last S.space.dim) = 0
        rw [h1]
        simp [toM, adjoinOneInl]
      · rw [map_sub, eval_aeval_eq, MvPolynomial.eval_X]
        have h1 : (fun idx => MvPolynomial.eval z (QΛ idx)) = (toM s).val := by
          funext idx
          have hz : MvPolynomial.eval z (QΛ idx) = emb.Λ (unflatMat z) idx := by
            conv_lhs => rw [← hflat_unflat z]
            exact hQΛ idx (unflatMat z)
          rw [hz, hs]
          exact congrFun (emb.Λ_Φ (toM s)) idx
        rw [h1, hPΦ a b (toM s)]
        have h2 : unflatMat z a b = Ψ s a b := congrFun (congrFun hs a) b
        simpa [unflatMat, Ψ] using sub_eq_zero.mpr h2.symm
    · intro hz
      have hΛeval : ∀ idx : Fin M.space.dim, MvPolynomial.eval z (QΛ idx) = emb.Λ (unflatMat z) idx := by
        intro idx
        conv_lhs => rw [← hflat_unflat z]
        exact hQΛ idx (unflatMat z)
      have hΛmem : emb.Λ (unflatMat z) ∈ M.space.points := by
        rw [hEM]
        intro q hq
        have h1 := hz (MvPolynomial.aeval QΛ q) (Or.inl (Or.inl ⟨q, hq, rfl⟩))
        rw [eval_aeval_eq] at h1
        have h2 : (fun idx => MvPolynomial.eval z (QΛ idx)) = emb.Λ (unflatMat z) :=
          funext hΛeval
        rwa [h2] at h1
      have hlast0 : emb.Λ (unflatMat z) (Fin.last S.space.dim) = 0 := by
        have h1 := hz (QΛ (Fin.last S.space.dim)) (Or.inl (Or.inr rfl))
        have h2 : MvPolynomial.eval z (QΛ (Fin.last S.space.dim)) = emb.Λ (unflatMat z) (Fin.last S.space.dim) :=
          hΛeval (Fin.last S.space.dim)
        exact h2.symm.trans h1
      obtain ⟨s, hs⟩ := adjoinOne_eq_inl_of_zero ⟨emb.Λ (unflatMat z), hΛmem⟩ hlast0
      refine ⟨s, ?_⟩
      ext a b
      have h1 := hz (MvPolynomial.aeval QΛ (PΦ a b) - MvPolynomial.X (finProdFinEquiv (a, b)))
        (Or.inr ⟨(a, b), rfl⟩)
      rw [map_sub, eval_aeval_eq, MvPolynomial.eval_X, sub_eq_zero] at h1
      have h2 : (fun idx => MvPolynomial.eval z (QΛ idx)) = (toM s).val := by
        funext idx
        rw [hΛeval idx]
        exact congrFun (congrArg Subtype.val hs) idx
      rw [h2, hPΦ a b (toM s)] at h1
      exact h1.symm
  let x₁ : S.space.points := i.mark (Multiplicative.ofAdd (1 : ℕ+))
  have hmark_pow_nat : ∀ k : ℕ, Ψ (i.mark (Multiplicative.ofAdd (⟨k + 1, Nat.succ_pos k⟩ : ℕ+))) = (Ψ x₁) ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      change Ψ (i.mark (Multiplicative.ofAdd (1 : ℕ+))) = (Ψ x₁) ^ 1
      simp [x₁]
    | succ k' ih =>
      let p1 : Positive := Multiplicative.ofAdd (⟨k' + 1, Nat.succ_pos k'⟩ : ℕ+)
      let p2 : Positive := Multiplicative.ofAdd (⟨k' + 2, Nat.succ_pos (k' + 1)⟩ : ℕ+)
      let oneP : Positive := Multiplicative.ofAdd (1 : ℕ+)
      have hsplit : p2 = p1 * oneP := by
        apply Multiplicative.toAdd.injective
        exact PNat.eq (by change k' + 2 = (k' + 1) + 1; omega)
      change Ψ (i.mark p2) = (Ψ x₁) ^ (k' + 2)
      rw [hsplit, map_mul, hΨmul]
      change Ψ (i.mark (Multiplicative.ofAdd (⟨k' + 1, Nat.succ_pos k'⟩ : ℕ+))) * Ψ x₁ = (Ψ x₁) ^ (k' + 2)
      rw [ih, ← pow_succ]
  have hmark_pow : ∀ n : Positive, Ψ (i.mark n) = (Ψ x₁) ^ n.toAdd.val := by
    intro n
    have hn : 1 ≤ n.toAdd.val := n.toAdd.property
    let m : ℕ+ := ⟨(n.toAdd.val - 1) + 1, Nat.succ_pos _⟩
    have hne : n = Multiplicative.ofAdd m := by
      apply Multiplicative.toAdd.injective
      exact PNat.eq (by change n.toAdd.val = (n.toAdd.val - 1) + 1; omega)
    conv_lhs => rw [hne]
    rw [hmark_pow_nat (n.toAdd.val - 1)]
    congr 1; omega
  obtain ⟨r, B, Pto, Pfrom, hBdet, hPfromPto, hAPto, hPfromA, hApow⟩ := fitting_lemma (Ψ x₁)
  let d : ℕ := N + 1
  have hd1 : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le N)
  let bGL : (glSemigroup (K := K) r).space.points :=
    ⟨glPack B B.det⁻¹, by
      change (glMat (glPack B B.det⁻¹)).det * glDetInv (glPack B B.det⁻¹) = 1
      rw [glMat_glPack, glDetInv_glPack, mul_inv_cancel₀ hBdet]⟩
  let oneGL : (glSemigroup (K := K) r).space.points :=
    ⟨glPack (1 : Matrix (Fin r) (Fin r) K) (1 : K), by
      change (glMat (glPack (1 : Matrix (Fin r) (Fin r) K) (1 : K))).det *
        glDetInv (glPack (1 : Matrix (Fin r) (Fin r) K) (1 : K)) = 1
      simp [glMat_glPack, glDetInv_glPack]⟩
  have hpowGL : ∀ m : ℕ, powInSemigroup oneGL bGL m =
      ⟨glPack (B ^ m) (B.det⁻¹ ^ m), by
        change (glMat (glPack _ _)).det * glDetInv (glPack _ _) = 1
        rw [glMat_glPack, glDetInv_glPack, Matrix.det_pow, ← mul_pow, mul_inv_cancel₀ hBdet, one_pow]⟩ := by
    intro m
    induction m with
    | zero =>
      apply Subtype.ext
      change glPack (1 : Matrix (Fin r) (Fin r) K) (1 : K) = glPack (B ^ 0) (B.det⁻¹ ^ 0)
      simp
    | succ k ih =>
      apply Subtype.ext
      change glPack (glMat (powInSemigroup oneGL bGL k).val * glMat bGL.val)
        (glDetInv (powInSemigroup oneGL bGL k).val * glDetInv bGL.val) =
        glPack (B ^ (k + 1)) (B.det⁻¹ ^ (k + 1))
      rw [ih]
      simp [bGL, glMat_glPack, glDetInv_glPack, pow_succ]
  let U : Set (Fin (r * r + 1) → K) :=
    {z | ∃ n : ℕ, d ≤ n ∧ z = (powInSemigroup oneGL bGL n).val}
  have hUG : U ⊆ (glSemigroup r).space.points := by
    rintro z ⟨n, _, rfl⟩; exact (powInSemigroup oneGL bGL n).property
  have hUmul : ∀ x (hx : x ∈ U), ∀ y (hy : y ∈ U),
      (⟨x, hUG hx⟩ * ⟨y, hUG hy⟩ : (glSemigroup r).space.points).val ∈ U := by
    rintro _ ⟨n, hn, rfl⟩ _ ⟨m, hm, rfl⟩
    refine ⟨n + m, by omega, ?_⟩
    simp only [hpowGL]
    change glPack (glMat (glPack (B ^ n) (B.det⁻¹ ^ n)) * glMat (glPack (B ^ m) (B.det⁻¹ ^ m)))
      (glDetInv (glPack (B ^ n) (B.det⁻¹ ^ n)) * glDetInv (glPack (B ^ m) (B.det⁻¹ ^ m))) =
      glPack (B ^ (n + m)) (B.det⁻¹ ^ (n + m))
    simp [glMat_glPack, glDetInv_glPack, pow_add]
  obtain ⟨hHGL, hHmul⟩ := zariskiClosure_subsemigroup (glSemigroup r) hUG hUmul
  have hHcl : IsZariskiClosed (zariskiClosure U) := isZariskiClosed_zariskiClosure U
  have hHne : (zariskiClosure U).Nonempty :=
    ⟨(powInSemigroup oneGL bGL d).val, subset_zariskiClosure U ⟨d, le_rfl, rfl⟩⟩
  let Hsemi : AffineSemigroup K := closedSubgroupSemigroup (glSemigroup r) (zariskiClosure U) hHGL hHcl hHmul
  let Hops : AlgGroupOps Hsemi :=
    closedSubgroupAlgGroupOps (glSemigroup r) (glAlgGroupOps (K := K) r)
      (zariskiClosure U) hHGL hHcl hHne hHmul
  have hHgrp : Hsemi.IsAlgebraicGroup := Hops.toIsAlgebraicGroup
  let gGL_obj : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup :=
    { target := glSemigroup r
      allowed := glSemigroup_isAlgebraicGroup r
      mark := (glAlgGroupOps (K := K) r).zpowHom bGL }
  have hmarkGL_nat : ∀ n : ℕ, gGL_obj.mark (Multiplicative.ofAdd (n : ℤ)) = powInSemigroup oneGL bGL n :=
    fun n => (glAlgGroupOps (K := K) r).zpowHom_ofNat bGL n
  have hHall : ∀ z : ℤ, (gGL_obj.mark (Multiplicative.ofAdd z)).val ∈ zariskiClosure U :=
    closedSubgroup_contains_all_int_marks gGL_obj (glAlgGroupOps (K := K) r) hHGL hHcl hHmul d (fun n hn => by
      rw [hmarkGL_nat n]
      exact subset_zariskiClosure U ⟨n, hn, rfl⟩)
  let Hobj : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup :=
    { target := Hsemi
      allowed := hHgrp
      mark :=
        { toFun := fun z => ⟨(gGL_obj.mark z).val, hHall (Multiplicative.toAdd z)⟩
          map_mul' := fun a b => by
            apply Subtype.ext
            change (gGL_obj.mark (a * b)).val = (gGL_obj.mark a * gGL_obj.mark b).val
            exact congrArg Subtype.val (gGL_obj.mark.map_mul a b) } }
  let γMat : Matrix (Fin r) (Fin r) K → Matrix (Fin N) (Fin N) K := fun X => Pto * X * Pfrom
  have hγMat_mul : ∀ X Y, γMat (X * Y) = γMat X * γMat Y := fun X Y => by
    dsimp [γMat]
    calc Pto * (X * Y) * Pfrom
        = Pto * X * Y * Pfrom := by rw [← Matrix.mul_assoc Pto X Y]
      _ = Pto * X * (1 * Y) * Pfrom := by rw [one_mul]
      _ = Pto * X * (Pfrom * Pto * Y) * Pfrom := by rw [hPfromPto]
      _ = (Pto * X * Pfrom) * (Pto * Y * Pfrom) := by simp only [Matrix.mul_assoc]
  let matSpace : AffineSet K := ⟨N * N, Set.univ, ⟨∅, by simp⟩⟩
  let γRegFun : Hsemi.space.points → matSpace.points :=
    fun h => ⟨flatMat (γMat (glMat h.val)), trivial⟩
  have hγReg : Hsemi.space.IsRegular matSpace γRegFun := by
    change ∀ idx : Fin (N * N), ∃ p : MvPolynomial (Fin (r * r + 1)) K,
      ∀ h : Hsemi.space.points, MvPolynomial.eval h.val p = (γRegFun h).val idx
    intro idx
    let a := (finProdFinEquiv.symm idx).1
    let b := (finProdFinEquiv.symm idx).2
    refine ⟨∑ c : Fin r, ∑ c' : Fin r,
      MvPolynomial.C (Pto a c * Pfrom c' b) * MvPolynomial.X (glEquiv r (Sum.inl (c, c'))), fun h => ?_⟩
    let hv : Fin (r * r + 1) → K := h.val
    change MvPolynomial.eval hv
      (∑ c : Fin r, ∑ c' : Fin r,
        MvPolynomial.C (Pto a c * Pfrom c' b) * MvPolynomial.X (glEquiv r (Sum.inl (c, c')))) =
      (Pto * glMat hv * Pfrom) a b
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    change ∑ c : Fin r, ∑ c' : Fin r, Pto a c * Pfrom c' b * glMat hv c c' =
      (Pto * glMat hv * Pfrom) a b
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by ring
  have hγInRange : ∀ h : Hsemi.space.points, ∃ s : S.space.points, γMat (glMat h.val) = Ψ s := by
    let Pre : Set (Fin (r * r + 1) → K) :=
      {z | ∃ hz : z ∈ Hsemi.space.points, (γRegFun ⟨z, hz⟩).val ∈
        {w : Fin (N * N) → K | ∃ s : S.space.points, unflatMat w = Ψ s}}
    have hPreCl : IsZariskiClosed Pre := isZariskiClosed_preimage hγReg hΨclosed
    have hUPre : U ⊆ Pre := by
      rintro z ⟨n, hn, rfl⟩
      refine ⟨subset_zariskiClosure U ⟨n, hn, rfl⟩, ?_⟩
      change ∃ s : S.space.points, unflatMat (flatMat (γMat (glMat (powInSemigroup oneGL bGL n).val))) = Ψ s
      rw [hunflat_flat, hpowGL n, glMat_glPack]
      have hnPos : 0 < n := by omega
      refine ⟨i.mark (Multiplicative.ofAdd ⟨n, hnPos⟩), ?_⟩
      rw [hmark_pow]
      exact (hApow n (by omega)).symm
    intro h
    obtain ⟨_, s, hs⟩ := zariskiClosure_minimal hPreCl hUPre h.property
    rw [hunflat_flat] at hs
    exact ⟨s, hs⟩
  have hΛSγMem : ∀ h : Hsemi.space.points, ΛS (γMat (glMat h.val)) ∈ S.space.points := by
    intro h
    obtain ⟨s, hs⟩ := hγInRange h
    rw [hs, hΛSΨ s]
    exact s.property
  have hΨ_ΛSγ : ∀ h : Hsemi.space.points, Ψ ⟨ΛS (γMat (glMat h.val)), hΛSγMem h⟩ = γMat (glMat h.val) := by
    intro h
    obtain ⟨s, hs⟩ := hγInRange h
    have hEq : (⟨ΛS (γMat (glMat h.val)), hΛSγMem h⟩ : S.space.points) = s := by
      apply Subtype.ext
      change ΛS (γMat (glMat h.val)) = s.val
      rw [hs, hΛSΨ s]
    rw [hEq, hs]
  let ι : Hobj.target.space.points →ₙ* S.space.points :=
    { toFun := fun h => ⟨ΛS (γMat (glMat h.val)), hΛSγMem h⟩
      map_mul' := fun h₁ h₂ => by
        apply hΨinj
        rw [hΨmul, hΨ_ΛSγ, hΨ_ΛSγ, hΨ_ΛSγ]
        change γMat (glMat (glPack (glMat h₁.val * glMat h₂.val) _)) = _
        rw [glMat_glPack, hγMat_mul] }
  have hΨ_ι : ∀ h : Hobj.target.space.points, Ψ (ι h) = γMat (glMat h.val) := hΨ_ΛSγ
  have hιReg : Hobj.target.space.IsRegular S.space ι := by
    choose Qγ hQγ using hγReg
    choose QΛ hQΛ using emb.Λ_poly
    intro j
    refine ⟨MvPolynomial.aeval Qγ (QΛ j.castSucc), fun h => ?_⟩
    rw [eval_aeval_eq]
    have hfun : (fun idx => MvPolynomial.eval h.val (Qγ idx)) = flatMat (γMat (glMat h.val)) :=
      funext fun idx => hQγ idx h
    rw [hfun]
    exact hQΛ j.castSucc (γMat (glMat h.val))
  have hApowPto : ∀ m : ℕ, (Ψ x₁) ^ m * Pto = Pto * B ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAPto, Matrix.mul_assoc, ← pow_succ']
  have hPfromApow : ∀ m : ℕ, Pfrom * (Ψ x₁) ^ m = B ^ m * Pfrom := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hPfromA, ← Matrix.mul_assoc, ← pow_succ]
  have hHmarkMat : ∀ n : Positive, glMat (Hobj.mark (posToInt n)).val = B ^ n.toAdd.val := by
    intro n
    change glMat (gGL_obj.mark (Multiplicative.ofAdd (Int.ofNat (n.toAdd : ℕ)))).val = B ^ n.toAdd.val
    rw [show Int.ofNat (n.toAdd : ℕ) = ((n.toAdd : ℕ) : ℤ) from rfl, hmarkGL_nat, hpowGL, glMat_glPack]
  have hι_mark : ∀ n : Positive, d ≤ n.toAdd.val → ι (Hobj.mark (posToInt n)) = i.mark n := by
    intro n hn
    apply hΨinj
    rw [hΨ_ι, hHmarkMat n, hmark_pow n]
    exact (hApow n.toAdd.val (by omega)).symm
  have hι_mul_left : ∀ (n : Positive) (h : Hobj.target.space.points),
      i.mark n * ι h = ι (Hobj.mark (posToInt n) * h) := by
    intro n h
    apply hΨinj
    rw [hΨmul, hmark_pow n, hΨ_ι, hΨ_ι]
    change (Ψ x₁) ^ n.toAdd.val * (Pto * glMat h.val * Pfrom) =
      Pto * glMat (glPack (glMat (Hobj.mark (posToInt n)).val * glMat h.val) _) * Pfrom
    rw [glMat_glPack, hHmarkMat n]
    calc (Ψ x₁) ^ n.toAdd.val * (Pto * glMat h.val * Pfrom)
        = ((Ψ x₁) ^ n.toAdd.val * Pto) * glMat h.val * Pfrom := by simp only [Matrix.mul_assoc]
      _ = (Pto * B ^ n.toAdd.val) * glMat h.val * Pfrom := by rw [hApowPto]
      _ = Pto * (B ^ n.toAdd.val * glMat h.val) * Pfrom := by simp only [Matrix.mul_assoc]
  have hι_mul_right : ∀ (h : Hobj.target.space.points) (n : Positive),
      ι h * i.mark n = ι (h * Hobj.mark (posToInt n)) := by
    intro h n
    apply hΨinj
    rw [hΨmul, hmark_pow n, hΨ_ι, hΨ_ι]
    change (Pto * glMat h.val * Pfrom) * (Ψ x₁) ^ n.toAdd.val =
      Pto * glMat (glPack (glMat h.val * glMat (Hobj.mark (posToInt n)).val) _) * Pfrom
    rw [glMat_glPack, hHmarkMat n]
    calc (Pto * glMat h.val * Pfrom) * (Ψ x₁) ^ n.toAdd.val
        = Pto * glMat h.val * (Pfrom * (Ψ x₁) ^ n.toAdd.val) := by simp only [Matrix.mul_assoc]
      _ = Pto * glMat h.val * (B ^ n.toAdd.val * Pfrom) := by rw [hPfromApow]
      _ = Pto * (glMat h.val * B ^ n.toAdd.val) * Pfrom := by simp only [Matrix.mul_assoc]
  exact ⟨⟨d, hd1, Hobj, Hops, ι, hιReg, hι_mark, hι_mul_left, hι_mul_right⟩⟩

end FittingAndDecomp

section ShiftAndTail

variable {K : Type u} [Field K]

private def shiftMat (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
  Matrix.of fun a b => if a.1 + 1 = b.1 then 1 else 0

private lemma shiftMat_pow (r n : ℕ) (a b : Fin (r + 1)) :
    (shiftMat (K := K) r ^ n) a b = if a.1 + n = b.1 then 1 else 0 := by
  induction n generalizing a b with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero]
    by_cases h : a = b
    · subst h; simp
    · have h' : a.1 ≠ b.1 := fun he => h (Fin.ext he)
      simp [h, h']
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hterm : ∀ c : Fin (r + 1),
        (shiftMat (K := K) r ^ k) a c * shiftMat r c b =
          if a.1 + k = c.1 ∧ c.1 + 1 = b.1 then 1 else 0 := by
      intro c
      rw [ih a c]
      dsimp [shiftMat]
      split_ifs <;> simp_all
    simp_rw [hterm]
    by_cases h : a.1 + (k + 1) = b.1
    · rw [if_pos h]
      have hc : a.1 + k < r + 1 := by omega
      let c₀ : Fin (r + 1) := ⟨a.1 + k, hc⟩
      rw [Finset.sum_eq_single c₀]
      · rw [if_pos ⟨rfl, by dsimp [c₀]; omega⟩]
      · intro c _ hne
        rw [if_neg]
        intro ⟨h1, _⟩
        exact hne (Fin.ext h1.symm)
      · intro hmem; exact (hmem (Finset.mem_univ c₀)).elim
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg]
      omega

private lemma shiftMat_pow_eq_zero {r n : ℕ} (h : r + 1 ≤ n) :
    shiftMat (K := K) r ^ n = 0 := by
  ext a b
  rw [shiftMat_pow]
  have hne : a.1 + n ≠ b.1 := by omega
  simp [hne]

private lemma shiftMat_pow_ne_zero {r n : ℕ} (h : n ≤ r) :
    shiftMat (K := K) r ^ n ≠ 0 := by
  intro h0
  have h1 := congrFun (congrFun h0 ⟨0, Nat.succ_pos r⟩) ⟨n, by omega⟩
  rw [shiftMat_pow] at h1
  simp at h1

private lemma shiftMat_pow_inj {r m n : ℕ} (hm : m ≤ r)
    (h : shiftMat (K := K) r ^ m = shiftMat (K := K) r ^ n) : m = n := by
  have h1 := congrFun (congrFun h ⟨0, Nat.succ_pos r⟩) ⟨m, by omega⟩
  rw [shiftMat_pow, shiftMat_pow] at h1
  simp only [zero_add, ite_true] at h1
  by_contra hne
  have hne' : n ≠ m := fun he => hne he.symm
  rw [if_neg hne'] at h1
  exact one_ne_zero h1

private def shiftFlat {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) K) :
    Fin ((r + 1) * (r + 1)) → K :=
  fun k => M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

private def shiftUnflat {r : ℕ} (z : Fin ((r + 1) * (r + 1)) → K) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
  Matrix.of fun a b => z (finProdFinEquiv (a, b))

omit [Field K] in
private lemma shiftUnflat_shiftFlat {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) K) :
    shiftUnflat (shiftFlat M) = M := by
  ext a b; simp only [shiftUnflat, shiftFlat, Matrix.of_apply, Equiv.symm_apply_apply]

omit [Field K] in
private lemma shiftFlat_shiftUnflat {r : ℕ} (z : Fin ((r + 1) * (r + 1)) → K) :
    shiftFlat (shiftUnflat z) = z := by
  funext k
  change z (finProdFinEquiv (finProdFinEquiv.symm k)) = z k
  rw [Equiv.apply_symm_apply]

private def shiftSemigroup (r : ℕ) : AffineSemigroup K where
  space := ⟨(r + 1) * (r + 1), Set.univ, ⟨∅, by simp⟩⟩
  semigroup :=
    { mul := fun x y => ⟨shiftFlat (shiftUnflat x.val * shiftUnflat y.val), trivial⟩
      mul_assoc := fun a b c => by
        apply Subtype.ext
        change shiftFlat (shiftUnflat (shiftFlat (shiftUnflat a.val * shiftUnflat b.val)) * shiftUnflat c.val) =
          shiftFlat (shiftUnflat a.val * shiftUnflat (shiftFlat (shiftUnflat b.val * shiftUnflat c.val)))
        rw [shiftUnflat_shiftFlat, shiftUnflat_shiftFlat, mul_assoc] }
  regularMul := by
    intro k
    let a := (finProdFinEquiv.symm k).1
    let b := (finProdFinEquiv.symm k).2
    refine ⟨∑ c : Fin (r + 1),
      MvPolynomial.X (Sum.inl (finProdFinEquiv (a, c))) *
      MvPolynomial.X (Sum.inr (finProdFinEquiv (c, b))), fun x y => ?_⟩
    simp only [map_sum, map_mul, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
    change ∑ c : Fin (r + 1), shiftUnflat x.val a c * shiftUnflat y.val c b =
      (shiftUnflat x.val * shiftUnflat y.val) a b
    rw [Matrix.mul_apply]

private abbrev shiftTestObj (r : ℕ) : TestObject K Positive (fun _ => True) where
  target := shiftSemigroup r
  allowed := trivial
  mark :=
    { toFun := fun n => ⟨shiftFlat (shiftMat r ^ n.toAdd.val), trivial⟩
      map_mul' := fun a b => by
        apply Subtype.ext
        change shiftFlat (shiftMat r ^ (a.toAdd.val + b.toAdd.val)) =
          shiftFlat (shiftUnflat (shiftFlat (shiftMat r ^ a.toAdd.val)) *
            shiftUnflat (shiftFlat (shiftMat r ^ b.toAdd.val)))
        rw [shiftUnflat_shiftFlat, shiftUnflat_shiftFlat, pow_add] }

private def zeroShiftPt (r : ℕ) : (shiftSemigroup (K := K) r).space.points :=
  ⟨shiftFlat (0 : Matrix (Fin (r + 1)) (Fin (r + 1)) K), trivial⟩

private def trivialGroupSemigroup : AffineSemigroup K where
  space := ⟨0, Set.univ, ⟨∅, by simp⟩⟩
  semigroup :=
    { mul := fun _ _ => ⟨Fin.elim0, trivial⟩
      mul_assoc := fun _ _ _ => rfl }
  regularMul := fun j => j.elim0

private def trivialGroupAlgGroupOps : AlgGroupOps (trivialGroupSemigroup (K := K)) :=
  AlgGroupOps.ofLeft (S := trivialGroupSemigroup (K := K))
    ⟨Fin.elim0, trivial⟩ id
    (fun _ => Subtype.ext (funext fun j => j.elim0))
    (fun _ => Subtype.ext (funext fun j => j.elim0))
    (fun j => j.elim0)

private lemma trivialGroup_isAlgebraicGroup : (trivialGroupSemigroup (K := K)).IsAlgebraicGroup :=
  trivialGroupAlgGroupOps.toIsAlgebraicGroup

private abbrev trivialGroupTestObj :
    TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup where
  target := trivialGroupSemigroup
  allowed := trivialGroup_isAlgebraicGroup
  mark :=
    { toFun := fun _ => ⟨Fin.elim0, trivial⟩
      map_mul' := fun _ _ => rfl }

private def decompShift (r : ℕ) : Decomp (shiftTestObj (K := K) r) where
  d := r + 1
  hd := Nat.succ_pos r
  H := trivialGroupTestObj
  H_ops := trivialGroupAlgGroupOps
  ι :=
    { toFun := fun _ => zeroShiftPt r
      map_mul' := fun _ _ => by
        apply Subtype.ext
        change shiftFlat 0 = shiftFlat (shiftUnflat (shiftFlat 0) * shiftUnflat (shiftFlat 0))
        simp [shiftUnflat_shiftFlat] }
  ι_reg := isRegular_const _ _ (zeroShiftPt r)
  ι_mark := fun n hn => by
    apply Subtype.ext
    change shiftFlat 0 = shiftFlat (shiftMat r ^ n.toAdd.val)
    rw [shiftMat_pow_eq_zero hn]
  ι_mul_left := fun n _ => by
    apply Subtype.ext
    change shiftFlat (shiftUnflat (shiftFlat (shiftMat r ^ n.toAdd.val)) * shiftUnflat (shiftFlat 0)) =
      shiftFlat 0
    simp [shiftUnflat_shiftFlat]
  ι_mul_right := fun _ n => by
    apply Subtype.ext
    change shiftFlat (shiftUnflat (shiftFlat 0) * shiftUnflat (shiftFlat (shiftMat r ^ n.toAdd.val))) =
      shiftFlat 0
    simp [shiftUnflat_shiftFlat]

private abbrev groupToPos (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup) :
    TestObject K Positive (fun _ => True) where
  target := j.target
  allowed := trivial
  mark := j.mark.comp posToInt

private def decompGroup (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (ops : AlgGroupOps j.target) :
    Decomp (groupToPos j) where
  d := 1
  hd := le_rfl
  H := j
  H_ops := ops
  ι := MulHom.id _
  ι_reg := isRegular_id _
  ι_mark := fun _ _ => rfl
  ι_mul_left := fun _ _ => rfl
  ι_mul_right := fun _ _ => rfl

private def tailInlVec {k m : ℕ} (a : Fin k) : Fin (k + m) → K :=
  fun idx => Sum.elim (Pi.single a (1 : K)) (0 : Fin m → K) (finSumFinEquiv.symm idx)

private def tailInrVec {k m : ℕ} (y : Fin m → K) : Fin (k + m) → K :=
  fun idx => Sum.elim (0 : Fin k → K) y (finSumFinEquiv.symm idx)

private lemma tailInlVec_inl {k m : ℕ} (a b : Fin k) :
    tailInlVec (K := K) (m := m) a (finSumFinEquiv (Sum.inl b)) = if b = a then 1 else 0 := by
  simp [tailInlVec, Pi.single_apply]

private lemma tailInlVec_inr {k m : ℕ} (a : Fin k) (j : Fin m) :
    tailInlVec (K := K) (m := m) a (finSumFinEquiv (Sum.inr j)) = 0 := by
  simp [tailInlVec]

private lemma tailInrVec_inl {k m : ℕ} (y : Fin m → K) (b : Fin k) :
    tailInrVec (K := K) y (finSumFinEquiv (Sum.inl b)) = 0 := by
  simp [tailInrVec]

private lemma tailInrVec_inr {k m : ℕ} (y : Fin m → K) (j : Fin m) :
    tailInrVec (K := K) (k := k) y (finSumFinEquiv (m := k) (n := m) (Sum.inr j)) = y j := by
  simp [tailInrVec]

private lemma tailInlVec_inj {k m : ℕ} : Function.Injective (tailInlVec (K := K) (k := k) (m := m)) := by
  intro a b h
  have h1 := congrFun h (finSumFinEquiv (Sum.inl a))
  rw [tailInlVec_inl, tailInlVec_inl, if_pos rfl] at h1
  by_contra hne
  rw [if_neg hne] at h1
  exact one_ne_zero h1

private lemma tailInrVec_inj {k m : ℕ} : Function.Injective (tailInrVec (K := K) (k := k) (m := m)) := by
  intro y₁ y₂ h
  funext j
  have h1 := congrFun h (finSumFinEquiv (m := k) (n := m) (Sum.inr j))
  rw [tailInrVec_inr, tailInrVec_inr] at h1
  exact h1

private lemma tailInlVec_ne_tailInrVec {k m : ℕ} (a : Fin k) (y : Fin m → K) :
    tailInlVec (K := K) a ≠ tailInrVec y := by
  intro h
  have h1 := congrFun h (finSumFinEquiv (Sum.inl a))
  rw [tailInlVec_inl, if_pos rfl, tailInrVec_inl] at h1
  exact one_ne_zero h1

private abbrev tailSpace (k : ℕ) (H : AffineSet K) : AffineSet K where
  dim := k + H.dim
  points := Set.range (tailInlVec (m := H.dim)) ∪ (tailInrVec '' H.points)
  closed := by
    rcases H.closed with ⟨EH, hEH⟩
    let u : Fin k → MvPolynomial (Fin (k + H.dim)) K :=
      fun a => MvPolynomial.X (finSumFinEquiv (Sum.inl a))
    let y : Fin H.dim → MvPolynomial (Fin (k + H.dim)) K :=
      fun j => MvPolynomial.X (finSumFinEquiv (Sum.inr j))
    let w : MvPolynomial (Fin (k + H.dim)) K := 1 - ∑ a : Fin k, u a
    let E1 : Set (MvPolynomial (Fin (k + H.dim)) K) :=
      Set.range fun a : Fin k => u a * (u a - 1)
    let E2 : Set (MvPolynomial (Fin (k + H.dim)) K) :=
      {p | ∃ a b : Fin k, a ≠ b ∧ p = u a * u b}
    let E3 : Set (MvPolynomial (Fin (k + H.dim)) K) :=
      Set.range fun p : Fin k × Fin H.dim => u p.1 * y p.2
    let E4 : Set (MvPolynomial (Fin (k + H.dim)) K) :=
      (fun q => w * MvPolynomial.rename (fun j : Fin H.dim => finSumFinEquiv (Sum.inr j)) q) '' EH
    refine ⟨E1 ∪ E2 ∪ E3 ∪ E4, ?_⟩
    ext z
    constructor
    · rintro (⟨a, rfl⟩ | ⟨hv, hhv, rfl⟩) poly (((⟨b, rfl⟩ | ⟨b, c, hbc, rfl⟩) | ⟨⟨b, j⟩, rfl⟩) | ⟨q, hq, rfl⟩)
      · simp only [map_mul, map_sub, map_one, u, MvPolynomial.eval_X, tailInlVec_inl]
        split_ifs <;> simp
      · simp only [map_mul, u, MvPolynomial.eval_X, tailInlVec_inl]
        by_cases hba : b = a
        · subst hba
          have hca : c ≠ b := hbc.symm
          simp [hca]
        · simp [hba]
      · simp only [map_mul, u, y, MvPolynomial.eval_X, tailInlVec_inr, mul_zero]
      · have hsum : (∑ b : Fin k, MvPolynomial.eval (tailInlVec a) (u b)) = 1 := by
          simp only [u, MvPolynomial.eval_X, tailInlVec_inl]
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hne; simp [hne]
          · intro hmem; exact (hmem (Finset.mem_univ a)).elim
        simp only [map_mul, map_sub, map_one, map_sum, w, hsum, sub_self, zero_mul]
      · simp only [map_mul, map_sub, map_one, u, MvPolynomial.eval_X, tailInrVec_inl, zero_mul]
      · simp only [map_mul, u, MvPolynomial.eval_X, tailInrVec_inl, zero_mul]
      · simp only [map_mul, u, MvPolynomial.eval_X, tailInrVec_inl, zero_mul]
      · rw [map_mul, MvPolynomial.eval_rename]
        have hcomp : tailInrVec (k := k) hv ∘ (fun j : Fin H.dim => finSumFinEquiv (Sum.inr j)) = hv := by
          funext j; exact tailInrVec_inr hv j
        rw [hcomp]
        rw [hEH] at hhv
        rw [hhv q hq, mul_zero]
    · intro hz
      have hu01 : ∀ a : Fin k, z (finSumFinEquiv (Sum.inl a)) = 0 ∨ z (finSumFinEquiv (Sum.inl a)) = 1 := by
        intro a
        have h1 := hz (u a * (u a - 1)) (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))
        simp only [map_mul, map_sub, map_one, u, MvPolynomial.eval_X] at h1
        rcases mul_eq_zero.mp h1 with h0 | h1'
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1')
      by_cases hex : ∃ a : Fin k, z (finSumFinEquiv (Sum.inl a)) = 1
      · obtain ⟨a, ha⟩ := hex
        left
        refine ⟨a, ?_⟩
        funext idx
        have hidx := finSumFinEquiv.apply_symm_apply idx
        cases h : finSumFinEquiv.symm idx with
        | inl b =>
          rw [← hidx, h, tailInlVec_inl]
          by_cases hba : b = a
          · subst hba; rw [if_pos rfl, ha]
          · rw [if_neg hba]
            have h1 := hz (u a * u b) (Or.inl (Or.inl (Or.inr ⟨a, b, fun he => hba he.symm, rfl⟩)))
            simp only [map_mul, u, MvPolynomial.eval_X, ha, one_mul] at h1
            exact h1.symm
        | inr j =>
          rw [← hidx, h, tailInlVec_inr]
          have h1 := hz (u a * y j) (Or.inl (Or.inr ⟨(a, j), rfl⟩))
          simp only [map_mul, u, y, MvPolynomial.eval_X, ha, one_mul] at h1
          exact h1.symm
      · push Not at hex
        have hall0 : ∀ a : Fin k, z (finSumFinEquiv (Sum.inl a)) = 0 := fun a =>
          (hu01 a).resolve_right (hex a)
        right
        let hv : Fin H.dim → K := fun j => z (finSumFinEquiv (Sum.inr j))
        have hhv : hv ∈ H.points := by
          rw [hEH]
          intro q hq
          have h1 := hz (w * MvPolynomial.rename (fun j : Fin H.dim => finSumFinEquiv (Sum.inr j)) q)
            (Or.inr ⟨q, hq, rfl⟩)
          have hw1 : MvPolynomial.eval z w = 1 := by
            simp only [w, u, map_sub, map_one, map_sum, MvPolynomial.eval_X, hall0,
              Finset.sum_const_zero, sub_zero]
          rw [map_mul, hw1, one_mul, MvPolynomial.eval_rename] at h1
          exact h1
        refine ⟨hv, hhv, ?_⟩
        funext idx
        have hidx := finSumFinEquiv.apply_symm_apply idx
        cases h : finSumFinEquiv.symm idx with
        | inl b =>
          rw [← hidx, h, tailInrVec_inl, hall0 b]
        | inr j =>
          rw [← hidx, h, tailInrVec_inr]

private def tailInl {k : ℕ} {H : AffineSet K} (a : Fin k) : (tailSpace k H).points :=
  ⟨tailInlVec a, Or.inl ⟨a, rfl⟩⟩

private def tailInr {k : ℕ} {H : AffineSet K} (h : H.points) : (tailSpace k H).points :=
  ⟨tailInrVec h.val, Or.inr ⟨h.val, h.property, rfl⟩⟩

private noncomputable def tailEquiv (k : ℕ) (H : AffineSet K) :
    (tailSpace k H).points ≃ Fin k ⊕ H.points :=
  Equiv.symm
    (Equiv.ofBijective (Sum.elim (tailInl (k := k) (H := H)) (tailInr (k := k) (H := H)))
      ⟨by
        intro x y hxy
        cases x with
        | inl a =>
          cases y with
          | inl b => exact congrArg Sum.inl (tailInlVec_inj (congrArg Subtype.val hxy))
          | inr h => exact (tailInlVec_ne_tailInrVec a h.val (congrArg Subtype.val hxy)).elim
        | inr h =>
          cases y with
          | inl b => exact (tailInlVec_ne_tailInrVec b h.val (congrArg Subtype.val hxy).symm).elim
          | inr h' => exact congrArg Sum.inr (Subtype.ext (tailInrVec_inj (congrArg Subtype.val hxy))),
       by
        intro z
        have hz : z.val ∈ Set.range (tailInlVec (m := H.dim)) ∪ (tailInrVec '' H.points) := z.property
        rcases hz with ⟨a, ha⟩ | ⟨hv, hhv, hh⟩
        · exact ⟨Sum.inl a, Subtype.ext ha⟩
        · exact ⟨Sum.inr ⟨hv, hhv⟩, Subtype.ext hh⟩⟩)

private lemma tailEquiv_inl {k : ℕ} {H : AffineSet K} (a : Fin k) :
    tailEquiv k H (tailInl a) = Sum.inl a :=
  (tailEquiv k H).apply_symm_apply (Sum.inl a)

private lemma tailEquiv_inr {k : ℕ} {H : AffineSet K} (h : H.points) :
    tailEquiv k H (tailInr h) = Sum.inr h :=
  (tailEquiv k H).apply_symm_apply (Sum.inr h)

private lemma tailCases {k : ℕ} {H : AffineSet K} (x : (tailSpace k H).points) :
    (∃ a : Fin k, x = tailInl a) ∨ (∃ h : H.points, x = tailInr h) := by
  have hx : x.val ∈ Set.range (tailInlVec (m := H.dim)) ∪ (tailInrVec '' H.points) := x.property
  rcases hx with ⟨a, ha⟩ | ⟨hv, hhv, hh⟩
  · exact Or.inl ⟨a, Subtype.ext ha.symm⟩
  · exact Or.inr ⟨⟨hv, hhv⟩, Subtype.ext hh.symm⟩

private lemma tail_isRegular {k : ℕ} {H Y : AffineSet K}
    (f : (tailSpace k H).points → Y.points)
    (hf_inr : H.IsRegular Y (fun h => f (tailInr h))) :
    (tailSpace k H).IsRegular Y f := by
  let u : Fin k → MvPolynomial (Fin (k + H.dim)) K :=
    fun a => MvPolynomial.X (finSumFinEquiv (Sum.inl a))
  let w : MvPolynomial (Fin (k + H.dim)) K := 1 - ∑ a : Fin k, u a
  intro j
  obtain ⟨q, hq⟩ := hf_inr j
  refine ⟨(∑ a : Fin k, MvPolynomial.C ((f (tailInl a)).val j) * u a) +
    w * MvPolynomial.rename (fun idx : Fin H.dim => finSumFinEquiv (Sum.inr idx)) q, fun x => ?_⟩
  rcases tailCases x with ⟨a, rfl⟩ | ⟨h, rfl⟩
  · have hsum1 : (∑ b : Fin k, (f (tailInl b)).val j * MvPolynomial.eval (tailInlVec a) (u b)) =
        (f (tailInl a)).val j := by
      rw [Finset.sum_eq_single a]
      · simp only [u, MvPolynomial.eval_X, tailInlVec_inl, ite_true, mul_one]
      · intro b _ hne; simp only [u, MvPolynomial.eval_X, tailInlVec_inl, if_neg hne, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ a)).elim
    have hw0 : MvPolynomial.eval (tailInlVec a) w = 0 := by
      have hsu : (∑ b : Fin k, MvPolynomial.eval (tailInlVec a) (u b)) = 1 := by
        rw [Finset.sum_eq_single a]
        · simp only [u, MvPolynomial.eval_X, tailInlVec_inl, ite_true]
        · intro b _ hne; simp only [u, MvPolynomial.eval_X, tailInlVec_inl, if_neg hne]
        · intro hmem; exact (hmem (Finset.mem_univ a)).elim
      simp only [w, map_sub, map_one, map_sum, hsu, sub_self]
    simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C]
    change (∑ b : Fin k, (f (tailInl b)).val j * MvPolynomial.eval (tailInlVec a) (u b)) +
      MvPolynomial.eval (tailInlVec a) w * _ = (f (tailInl a)).val j
    rw [hsum1, hw0, zero_mul, add_zero]
  · have hsum0 : (∑ b : Fin k, (f (tailInl b)).val j * MvPolynomial.eval (tailInrVec h.val) (u b)) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      simp only [u, MvPolynomial.eval_X, tailInrVec_inl, mul_zero]
    have hw1 : MvPolynomial.eval (tailInrVec h.val) w = 1 := by
      simp only [w, u, map_sub, map_one, map_sum, MvPolynomial.eval_X, tailInrVec_inl,
        Finset.sum_const_zero, sub_zero]
    simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C]
    change (∑ b : Fin k, (f (tailInl b)).val j * MvPolynomial.eval (tailInrVec h.val) (u b)) +
      MvPolynomial.eval (tailInrVec h.val) w * MvPolynomial.eval (tailInrVec h.val)
        (MvPolynomial.rename (fun idx : Fin H.dim => finSumFinEquiv (Sum.inr idx)) q) =
      (f (tailInr h)).val j
    rw [hsum0, zero_add, hw1, one_mul, MvPolynomial.eval_rename]
    have hcomp : tailInrVec (k := k) h.val ∘ (fun idx : Fin H.dim => finSumFinEquiv (m := k) (n := H.dim) (Sum.inr idx)) = h.val := by
      funext idx; exact tailInrVec_inr h.val idx
    rw [hcomp, hq h]

private def tailSumMul {k : ℕ} (H : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup) :
    Fin k ⊕ H.target.space.points → Fin k ⊕ H.target.space.points → Fin k ⊕ H.target.space.points
  | Sum.inl a, Sum.inl b =>
    if h : a.1 + b.1 + 1 < k then Sum.inl ⟨a.1 + b.1 + 1, h⟩
    else Sum.inr (H.mark (Multiplicative.ofAdd ((a.1 + b.1 + 2 : ℕ) : ℤ)))
  | Sum.inl a, Sum.inr h => Sum.inr (H.mark (Multiplicative.ofAdd ((a.1 + 1 : ℕ) : ℤ)) * h)
  | Sum.inr h, Sum.inl b => Sum.inr (h * H.mark (Multiplicative.ofAdd ((b.1 + 1 : ℕ) : ℤ)))
  | Sum.inr h₁, Sum.inr h₂ => Sum.inr (h₁ * h₂)

private lemma tailSumMul_assoc {k : ℕ} (H : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (x y z : Fin k ⊕ H.target.space.points) :
    tailSumMul H (tailSumMul H x y) z = tailSumMul H x (tailSumMul H y z) := by
  have hadd : ∀ m n : ℕ,
      H.mark (Multiplicative.ofAdd ((m : ℤ))) * H.mark (Multiplicative.ofAdd ((n : ℤ))) =
        H.mark (Multiplicative.ofAdd (((m + n : ℕ) : ℤ))) := by
    intro m n
    rw [← map_mul, ← ofAdd_add, Nat.cast_add]
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      cases z with
      | inl c =>
        dsimp only [tailSumMul]
        by_cases h1 : a.1 + b.1 + 1 < k
        · rw [dif_pos h1]
          by_cases h2 : b.1 + c.1 + 1 < k
          · rw [dif_pos h2]
            dsimp only [tailSumMul]
            by_cases h3 : a.1 + b.1 + 1 + c.1 + 1 < k
            · have h4 : a.1 + (b.1 + c.1 + 1) + 1 < k := by omega
              rw [dif_pos h3, dif_pos h4]
              congr 1; exact Fin.ext (by dsimp; omega)
            · have h4 : ¬ a.1 + (b.1 + c.1 + 1) + 1 < k := by omega
              rw [dif_neg h3, dif_neg h4]
              congr 3; omega
          · rw [dif_neg h2]
            dsimp only [tailSumMul]
            have h3 : ¬ a.1 + b.1 + 1 + c.1 + 1 < k := by omega
            rw [dif_neg h3, hadd]
            congr 3; omega
        · rw [dif_neg h1]
          by_cases h2 : b.1 + c.1 + 1 < k
          · rw [dif_pos h2]
            dsimp only [tailSumMul]
            have h4 : ¬ a.1 + (b.1 + c.1 + 1) + 1 < k := by omega
            rw [dif_neg h4, hadd]
            congr 3; omega
          · rw [dif_neg h2]
            dsimp only [tailSumMul]
            rw [hadd, hadd]
            congr 3; omega
      | inr h =>
        dsimp only [tailSumMul]
        by_cases h1 : a.1 + b.1 + 1 < k
        · rw [dif_pos h1]
          dsimp only [tailSumMul]
          rw [← mul_assoc, hadd]
          have heq : (a.1 + b.1 + 1) + 1 = (a.1 + 1) + (b.1 + 1) := by omega
          exact congrArg (fun n : ℕ => Sum.inr (H.mark (Multiplicative.ofAdd (n : ℤ)) * h)) heq
        · rw [dif_neg h1]
          dsimp only [tailSumMul]
          rw [← mul_assoc, hadd]
          have heq : a.1 + b.1 + 2 = (a.1 + 1) + (b.1 + 1) := by omega
          exact congrArg (fun n : ℕ => Sum.inr (H.mark (Multiplicative.ofAdd (n : ℤ)) * h)) heq
    | inr h =>
      cases z with
      | inl c => simp only [tailSumMul, mul_assoc]
      | inr h' => simp only [tailSumMul, mul_assoc]
  | inr h =>
    cases y with
    | inl b =>
      cases z with
      | inl c =>
        dsimp only [tailSumMul]
        by_cases h1 : b.1 + c.1 + 1 < k
        · rw [dif_pos h1]
          dsimp only [tailSumMul]
          rw [mul_assoc, hadd]
          have heq : (b.1 + 1) + (c.1 + 1) = (b.1 + c.1 + 1) + 1 := by omega
          exact congrArg (fun n : ℕ => Sum.inr (h * H.mark (Multiplicative.ofAdd (n : ℤ)))) heq
        · rw [dif_neg h1]
          dsimp only [tailSumMul]
          rw [mul_assoc, hadd]
          have heq : (b.1 + 1) + (c.1 + 1) = b.1 + c.1 + 2 := by omega
          exact congrArg (fun n : ℕ => Sum.inr (h * H.mark (Multiplicative.ofAdd (n : ℤ)))) heq
      | inr h' => simp only [tailSumMul, mul_assoc]
    | inr h' =>
      cases z with
      | inl c => simp only [tailSumMul, mul_assoc]
      | inr h'' => simp only [tailSumMul, mul_assoc]

private noncomputable def tailSemigroup (k : ℕ)
    (H : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup) : AffineSemigroup K where
  space := tailSpace k H.target.space
  semigroup :=
    { mul := fun x y => (tailEquiv k H.target.space).symm (tailSumMul H (tailEquiv k H.target.space x) (tailEquiv k H.target.space y))
      mul_assoc := fun a b c => by
        change (tailEquiv k H.target.space).symm (tailSumMul H
            (tailEquiv k H.target.space ((tailEquiv k H.target.space).symm
              (tailSumMul H (tailEquiv k H.target.space a) (tailEquiv k H.target.space b))))
            (tailEquiv k H.target.space c)) =
          (tailEquiv k H.target.space).symm (tailSumMul H
            (tailEquiv k H.target.space a)
            (tailEquiv k H.target.space ((tailEquiv k H.target.space).symm
              (tailSumMul H (tailEquiv k H.target.space b) (tailEquiv k H.target.space c)))))
        simp only [Equiv.apply_symm_apply, tailSumMul_assoc] }
  regularMul := by
    let m := H.target.space.dim
    let e := finSumFinEquiv (m := k) (n := m)
    let u₁ : Fin k → MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) K :=
      fun a => MvPolynomial.X (Sum.inl (e (Sum.inl a)))
    let u₂ : Fin k → MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) K :=
      fun b => MvPolynomial.X (Sum.inr (e (Sum.inl b)))
    let w₁ : MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) K := 1 - ∑ a : Fin k, u₁ a
    let w₂ : MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) K := 1 - ∑ b : Fin k, u₂ b
    have hu₁_inl : ∀ a c : Fin k, ∀ y : (tailSpace k H.target.space).points,
        MvPolynomial.eval (Sum.elim (tailInl a).val y.val) (u₁ c) = if c = a then 1 else 0 :=
      fun a c _ => by rw [MvPolynomial.eval_X, Sum.elim_inl]; exact tailInlVec_inl a c
    have hu₁_inr : ∀ h : H.target.space.points, ∀ c : Fin k, ∀ y : (tailSpace k H.target.space).points,
        MvPolynomial.eval (Sum.elim (tailInr h).val y.val) (u₁ c) = 0 :=
      fun h c _ => by rw [MvPolynomial.eval_X, Sum.elim_inl]; exact tailInrVec_inl h.val c
    have hu₂_inl : ∀ x : (tailSpace k H.target.space).points, ∀ b c : Fin k,
        MvPolynomial.eval (Sum.elim x.val (tailInl b).val) (u₂ c) = if c = b then 1 else 0 :=
      fun _ b c => by rw [MvPolynomial.eval_X, Sum.elim_inr]; exact tailInlVec_inl b c
    have hu₂_inr : ∀ x : (tailSpace k H.target.space).points, ∀ h : H.target.space.points, ∀ c : Fin k,
        MvPolynomial.eval (Sum.elim x.val (tailInr h).val) (u₂ c) = 0 :=
      fun _ h c => by rw [MvPolynomial.eval_X, Sum.elim_inr]; exact tailInrVec_inl h.val c
    have hw₁_inl : ∀ a : Fin k, ∀ y : (tailSpace k H.target.space).points,
        MvPolynomial.eval (Sum.elim (tailInl a).val y.val) w₁ = 0 := by
      intro a y
      have hsu : (∑ c : Fin k, MvPolynomial.eval (Sum.elim (tailInl a).val y.val) (u₁ c)) = 1 := by
        rw [Finset.sum_eq_single a]
        · simp [hu₁_inl]
        · intro c _ hne; simp [hu₁_inl, hne]
        · intro hmem; exact (hmem (Finset.mem_univ a)).elim
      simp [w₁, hsu]
    have hw₁_inr : ∀ h : H.target.space.points, ∀ y : (tailSpace k H.target.space).points,
        MvPolynomial.eval (Sum.elim (tailInr h).val y.val) w₁ = 1 := by
      intro h y; simp [w₁, hu₁_inr]
    have hw₂_inl : ∀ x : (tailSpace k H.target.space).points, ∀ b : Fin k,
        MvPolynomial.eval (Sum.elim x.val (tailInl b).val) w₂ = 0 := by
      intro x b
      have hsu : (∑ c : Fin k, MvPolynomial.eval (Sum.elim x.val (tailInl b).val) (u₂ c)) = 1 := by
        rw [Finset.sum_eq_single b]
        · simp [hu₂_inl]
        · intro c _ hne; simp [hu₂_inl, hne]
        · intro hmem; exact (hmem (Finset.mem_univ b)).elim
      simp [w₂, hsu]
    have hw₂_inr : ∀ x : (tailSpace k H.target.space).points, ∀ h : H.target.space.points,
        MvPolynomial.eval (Sum.elim x.val (tailInr h).val) w₂ = 1 := by
      intro x h; simp [w₂, hu₂_inr]
    intro idx
    cases hidx : e.symm idx with
    | inl c =>
      have hidx_eq : idx = e (Sum.inl c) := by rw [← hidx, e.apply_symm_apply]
      refine ⟨∑ a : Fin k, ∑ b : Fin k, if a.1 + b.1 + 1 = c.1 then u₁ a * u₂ b else 0, fun x y => ?_⟩
      rw [hidx_eq]
      rcases tailCases x with ⟨a₀, rfl⟩ | ⟨h₁, rfl⟩
      · rcases tailCases y with ⟨b₀, rfl⟩ | ⟨h₂, rfl⟩
        · rw [map_sum]
          have hsum : (∑ a : Fin k, MvPolynomial.eval (Sum.elim (tailInl a₀).val (tailInl b₀).val)
              (∑ b : Fin k, if a.1 + b.1 + 1 = c.1 then u₁ a * u₂ b else 0)) =
              if a₀.1 + b₀.1 + 1 = c.1 then 1 else 0 := by
            rw [Finset.sum_eq_single a₀]
            · rw [map_sum, Finset.sum_eq_single b₀]
              · split_ifs <;> simp [hu₁_inl, hu₂_inl]
              · intro b _ hne; split_ifs <;> simp [hu₂_inl, hne]
              · intro hm; exact (hm (Finset.mem_univ b₀)).elim
            · intro a _ hne
              rw [map_sum]
              refine Finset.sum_eq_zero fun b _ => ?_
              split_ifs <;> simp [hu₁_inl, hne]
            · intro hm; exact (hm (Finset.mem_univ a₀)).elim
          rw [hsum]
          change (if a₀.1 + b₀.1 + 1 = c.1 then 1 else 0) =
            ((tailEquiv k H.target.space).symm (tailSumMul H (tailEquiv k H.target.space (tailInl a₀))
              (tailEquiv k H.target.space (tailInl b₀)))).val (e (Sum.inl c))
          rw [tailEquiv_inl, tailEquiv_inl]
          dsimp only [tailSumMul]
          by_cases hlt : a₀.1 + b₀.1 + 1 < k
          · rw [dif_pos hlt]
            change (if a₀.1 + b₀.1 + 1 = c.1 then (1 : K) else 0) = tailInlVec ⟨a₀.1 + b₀.1 + 1, hlt⟩ (e (Sum.inl c))
            rw [tailInlVec_inl]
            by_cases heq : c.1 = a₀.1 + b₀.1 + 1
            · have hc : c = ⟨a₀.1 + b₀.1 + 1, hlt⟩ := Fin.ext heq
              simp [hc]
            · have hc : c ≠ ⟨a₀.1 + b₀.1 + 1, hlt⟩ := fun h => heq (congrArg Fin.val h)
              have heq' : a₀.1 + b₀.1 + 1 ≠ c.1 := fun h => heq h.symm
              simp [hc, heq']
          · rw [dif_neg hlt]
            change (if a₀.1 + b₀.1 + 1 = c.1 then (1 : K) else 0) = tailInrVec _ (e (Sum.inl c))
            rw [tailInrVec_inl]
            have hne : a₀.1 + b₀.1 + 1 ≠ c.1 := by omega
            simp [hne]
        · rw [map_sum]
          have hsum0 : (∑ a : Fin k, MvPolynomial.eval (Sum.elim (tailInl a₀).val (tailInr h₂).val)
              (∑ b : Fin k, if a.1 + b.1 + 1 = c.1 then u₁ a * u₂ b else 0)) = 0 := by
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [map_sum]
            refine Finset.sum_eq_zero fun b _ => ?_
            split_ifs <;> simp [hu₂_inr]
          rw [hsum0]
          change 0 = ((tailEquiv k H.target.space).symm (tailSumMul H (tailEquiv k H.target.space (tailInl a₀))
            (tailEquiv k H.target.space (tailInr h₂)))).val (e (Sum.inl c))
          rw [tailEquiv_inl, tailEquiv_inr]
          change 0 = tailInrVec _ (e (Sum.inl c))
          rw [tailInrVec_inl]
      · rw [map_sum]
        have hsum0 : (∑ a : Fin k, MvPolynomial.eval (Sum.elim (tailInr h₁).val y.val)
            (∑ b : Fin k, if a.1 + b.1 + 1 = c.1 then u₁ a * u₂ b else 0)) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [map_sum]
          refine Finset.sum_eq_zero fun b _ => ?_
          split_ifs <;> simp [hu₁_inr]
        rw [hsum0]
        rcases tailCases y with ⟨b₀, rfl⟩ | ⟨h₂, rfl⟩
        · change 0 = ((tailEquiv k H.target.space).symm (tailSumMul H (tailEquiv k H.target.space (tailInr h₁))
            (tailEquiv k H.target.space (tailInl b₀)))).val (e (Sum.inl c))
          rw [tailEquiv_inr, tailEquiv_inl]
          change 0 = tailInrVec _ (e (Sum.inl c))
          rw [tailInrVec_inl]
        · change 0 = ((tailEquiv k H.target.space).symm (tailSumMul H (tailEquiv k H.target.space (tailInr h₁))
            (tailEquiv k H.target.space (tailInr h₂)))).val (e (Sum.inl c))
          rw [tailEquiv_inr, tailEquiv_inr]
          change 0 = tailInrVec _ (e (Sum.inl c))
          rw [tailInrVec_inl]
    | inr j =>
      have hidx_eq : idx = e (Sum.inr j) := by rw [← hidx, e.apply_symm_apply]
      choose pL hpL using fun a : Fin k =>
        isRegular_leftMul H.target (H.mark (Multiplicative.ofAdd ((a.1 + 1 : ℕ) : ℤ))) j
      choose pR hpR using fun b : Fin k =>
        isRegular_rightMul H.target (H.mark (Multiplicative.ofAdd ((b.1 + 1 : ℕ) : ℤ))) j
      obtain ⟨pM, hpM⟩ := H.target.regularMul j
      let P1 : MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) K :=
        ∑ a : Fin k, ∑ b : Fin k,
          if k ≤ a.1 + b.1 + 1 then
            MvPolynomial.C ((H.mark (Multiplicative.ofAdd ((a.1 + b.1 + 2 : ℕ) : ℤ))).val j) * (u₁ a * u₂ b)
          else 0
      let P2 : MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) K :=
        ∑ a : Fin k, u₁ a * w₂ * MvPolynomial.rename (fun t : Fin m => Sum.inr (e (Sum.inr t))) (pL a)
      let P3 : MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) K :=
        ∑ b : Fin k, w₁ * u₂ b * MvPolynomial.rename (fun t : Fin m => Sum.inl (e (Sum.inr t))) (pR b)
      let P4 : MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) K :=
        w₁ * w₂ * MvPolynomial.rename (Sum.map (fun t : Fin m => e (Sum.inr t)) (fun t : Fin m => e (Sum.inr t))) pM
      refine ⟨P1 + P2 + P3 + P4, fun x y => ?_⟩
      rw [hidx_eq]
      rcases tailCases x with ⟨a₀, rfl⟩ | ⟨h₁, rfl⟩
      · rcases tailCases y with ⟨b₀, rfl⟩ | ⟨h₂, rfl⟩
        · have hP2 : MvPolynomial.eval (Sum.elim (tailInl a₀).val (tailInl b₀).val) P2 = 0 := by
            simp [P2, hw₂_inl]
          have hP3 : MvPolynomial.eval (Sum.elim (tailInl a₀).val (tailInl b₀).val) P3 = 0 := by
            simp [P3, hw₁_inl]
          have hP4 : MvPolynomial.eval (Sum.elim (tailInl a₀).val (tailInl b₀).val) P4 = 0 := by
            simp [P4, hw₁_inl]
          have hP1 : MvPolynomial.eval (Sum.elim (tailInl a₀).val (tailInl b₀).val) P1 =
              if k ≤ a₀.1 + b₀.1 + 1 then (H.mark (Multiplicative.ofAdd ((a₀.1 + b₀.1 + 2 : ℕ) : ℤ))).val j else 0 := by
            dsimp [P1]
            rw [map_sum, Finset.sum_eq_single a₀]
            · rw [map_sum, Finset.sum_eq_single b₀]
              · split_ifs <;> simp [hu₁_inl, hu₂_inl]
              · intro b _ hne; split_ifs <;> simp [hu₂_inl, hne]
              · intro hm; exact (hm (Finset.mem_univ b₀)).elim
            · intro a _ hne
              rw [map_sum]
              refine Finset.sum_eq_zero fun b _ => ?_
              split_ifs <;> simp [hu₁_inl, hne]
            · intro hm; exact (hm (Finset.mem_univ a₀)).elim
          simp only [map_add, hP1, hP2, hP3, hP4, add_zero]
          change (if k ≤ a₀.1 + b₀.1 + 1 then (H.mark (Multiplicative.ofAdd ((a₀.1 + b₀.1 + 2 : ℕ) : ℤ))).val j else 0) =
            ((tailEquiv k H.target.space).symm (tailSumMul H (tailEquiv k H.target.space (tailInl a₀))
              (tailEquiv k H.target.space (tailInl b₀)))).val (e (Sum.inr j))
          rw [tailEquiv_inl, tailEquiv_inl]
          dsimp only [tailSumMul]
          by_cases hlt : a₀.1 + b₀.1 + 1 < k
          · have hge : ¬ k ≤ a₀.1 + b₀.1 + 1 := by omega
            rw [dif_pos hlt, if_neg hge]
            change 0 = tailInlVec ⟨a₀.1 + b₀.1 + 1, hlt⟩ (e (Sum.inr j))
            rw [tailInlVec_inr]
          · have hge : k ≤ a₀.1 + b₀.1 + 1 := by omega
            rw [dif_neg hlt, if_pos hge]
            change _ = tailInrVec _ (e (Sum.inr j))
            rw [tailInrVec_inr]
        · have hP1 : MvPolynomial.eval (Sum.elim (tailInl a₀).val (tailInr h₂).val) P1 = 0 := by
            dsimp [P1]
            rw [map_sum]
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [map_sum]
            refine Finset.sum_eq_zero fun b _ => ?_
            split_ifs <;> simp [hu₂_inr]
          have hP3 : MvPolynomial.eval (Sum.elim (tailInl a₀).val (tailInr h₂).val) P3 = 0 := by
            simp [P3, hw₁_inl]
          have hP4 : MvPolynomial.eval (Sum.elim (tailInl a₀).val (tailInr h₂).val) P4 = 0 := by
            simp [P4, hw₁_inl]
          have hP2 : MvPolynomial.eval (Sum.elim (tailInl a₀).val (tailInr h₂).val) P2 =
              (H.mark (Multiplicative.ofAdd ((a₀.1 + 1 : ℕ) : ℤ)) * h₂).val j := by
            dsimp [P2]
            rw [map_sum, Finset.sum_eq_single a₀]
            · rw [map_mul, map_mul, hu₁_inl, if_pos rfl, hw₂_inr, one_mul, one_mul, MvPolynomial.eval_rename]
              have hcomp : Sum.elim (tailInl (H := H.target.space) a₀).val (tailInr h₂).val ∘ (fun t : Fin m => Sum.inr (e (Sum.inr t))) = h₂.val := by
                funext t; exact tailInrVec_inr h₂.val t
              rw [hcomp, hpL a₀ h₂]
              dsimp only
              rw [← ofAdd_add, Nat.cast_add, Nat.cast_one]
            · intro a _ hne; simp [hu₁_inl, hne]
            · intro hm; exact (hm (Finset.mem_univ a₀)).elim
          simp only [map_add, hP1, hP2, hP3, hP4, zero_add, add_zero]
          change _ = ((tailEquiv k H.target.space).symm (tailSumMul H (tailEquiv k H.target.space (tailInl a₀))
            (tailEquiv k H.target.space (tailInr h₂)))).val (e (Sum.inr j))
          rw [tailEquiv_inl, tailEquiv_inr]
          change _ = tailInrVec _ (e (Sum.inr j))
          rw [tailInrVec_inr]
      · rcases tailCases y with ⟨b₀, rfl⟩ | ⟨h₂, rfl⟩
        · have hP1 : MvPolynomial.eval (Sum.elim (tailInr h₁).val (tailInl b₀).val) P1 = 0 := by
            dsimp [P1]
            rw [map_sum]
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [map_sum]
            refine Finset.sum_eq_zero fun b _ => ?_
            split_ifs <;> simp [hu₁_inr]
          have hP2 : MvPolynomial.eval (Sum.elim (tailInr h₁).val (tailInl b₀).val) P2 = 0 := by
            simp [P2, hw₂_inl]
          have hP4 : MvPolynomial.eval (Sum.elim (tailInr h₁).val (tailInl b₀).val) P4 = 0 := by
            simp [P4, hw₂_inl]
          have hP3 : MvPolynomial.eval (Sum.elim (tailInr h₁).val (tailInl b₀).val) P3 =
              (h₁ * H.mark (Multiplicative.ofAdd ((b₀.1 + 1 : ℕ) : ℤ))).val j := by
            dsimp [P3]
            rw [map_sum, Finset.sum_eq_single b₀]
            · rw [map_mul, map_mul, hw₁_inr, hu₂_inl, if_pos rfl, one_mul, one_mul, MvPolynomial.eval_rename]
              have hcomp : Sum.elim (tailInr h₁).val (tailInl (H := H.target.space) b₀).val ∘ (fun t : Fin m => Sum.inl (e (Sum.inr t))) = h₁.val := by
                funext t; exact tailInrVec_inr h₁.val t
              rw [hcomp, hpR b₀ h₁]
              dsimp only
              rw [← ofAdd_add, Nat.cast_add, Nat.cast_one]
            · intro b _ hne; simp [hu₂_inl, hne]
            · intro hm; exact (hm (Finset.mem_univ b₀)).elim
          simp only [map_add, hP1, hP2, hP3, hP4, zero_add, add_zero]
          change _ = ((tailEquiv k H.target.space).symm (tailSumMul H (tailEquiv k H.target.space (tailInr h₁))
            (tailEquiv k H.target.space (tailInl b₀)))).val (e (Sum.inr j))
          rw [tailEquiv_inr, tailEquiv_inl]
          change _ = tailInrVec _ (e (Sum.inr j))
          rw [tailInrVec_inr]
        · have hP1 : MvPolynomial.eval (Sum.elim (tailInr h₁).val (tailInr h₂).val) P1 = 0 := by
            dsimp [P1]
            rw [map_sum]
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [map_sum]
            refine Finset.sum_eq_zero fun b _ => ?_
            split_ifs <;> simp [hu₁_inr]
          have hP2 : MvPolynomial.eval (Sum.elim (tailInr h₁).val (tailInr h₂).val) P2 = 0 := by
            simp [P2, hu₁_inr]
          have hP3 : MvPolynomial.eval (Sum.elim (tailInr h₁).val (tailInr h₂).val) P3 = 0 := by
            simp [P3, hu₂_inr]
          have hP4 : MvPolynomial.eval (Sum.elim (tailInr h₁).val (tailInr h₂).val) P4 = (h₁ * h₂).val j := by
            dsimp [P4]
            rw [map_mul, map_mul, hw₁_inr, hw₂_inr, one_mul, one_mul, MvPolynomial.eval_rename]
            have hcomp : Sum.elim (tailInr h₁).val (tailInr h₂).val ∘
                Sum.map (fun t : Fin m => e (Sum.inr t)) (fun t : Fin m => e (Sum.inr t)) =
                Sum.elim h₁.val h₂.val := by
              funext s
              cases s with
              | inl t => exact tailInrVec_inr h₁.val t
              | inr t => exact tailInrVec_inr h₂.val t
            rw [hcomp, hpM h₁ h₂]
          simp only [map_add, hP1, hP2, hP3, hP4, zero_add]
          change _ = ((tailEquiv k H.target.space).symm (tailSumMul H (tailEquiv k H.target.space (tailInr h₁))
            (tailEquiv k H.target.space (tailInr h₂)))).val (e (Sum.inr j))
          rw [tailEquiv_inr, tailEquiv_inr]
          change _ = tailInrVec _ (e (Sum.inr j))
          rw [tailInrVec_inr]

private def tailPtInl {k : ℕ} {H : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup}
    (a : Fin k) : (tailSemigroup k H).space.points :=
  tailInl (k := k) (H := H.target.space) a

private def tailPtInr {k : ℕ} {H : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup}
    (h : H.target.space.points) : (tailSemigroup k H).space.points :=
  tailInr (k := k) (H := H.target.space) h

private noncomputable def tailPtEquiv (k : ℕ)
    (H : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup) :
    (tailSemigroup k H).space.points ≃ Fin k ⊕ H.target.space.points :=
  tailEquiv k H.target.space

private lemma tailPtCases {k : ℕ} {H : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup}
    (x : (tailSemigroup k H).space.points) :
    (∃ a : Fin k, x = tailPtInl a) ∨ (∃ h : H.target.space.points, x = tailPtInr h) :=
  tailCases (k := k) (H := H.target.space) x

private lemma tailPtEquiv_inl {k : ℕ} {H : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup}
    (a : Fin k) : tailPtEquiv k H (tailPtInl a) = Sum.inl a :=
  tailEquiv_inl a

private lemma tailPtEquiv_inr {k : ℕ} {H : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup}
    (h : H.target.space.points) : tailPtEquiv k H (tailPtInr h) = Sum.inr h :=
  tailEquiv_inr h

private lemma tailPtEquiv_mul {k : ℕ} {H : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup}
    (x y : (tailSemigroup k H).space.points) :
    tailPtEquiv k H (x * y) = tailSumMul H (tailPtEquiv k H x) (tailPtEquiv k H y) :=
  (tailEquiv k H.target.space).apply_symm_apply _

private lemma tailPt_isRegular {k : ℕ} {H : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup}
    {Y : AffineSet K} (f : (tailSemigroup k H).space.points → Y.points)
    (hf_inr : H.target.space.IsRegular Y (fun h => f (tailPtInr h))) :
    (tailSemigroup k H).space.IsRegular Y f :=
  tail_isRegular (k := k) (H := H.target.space) f hf_inr

private noncomputable abbrev tailTestObj (D : ℕ) (hD : 1 ≤ D)
    (H : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup) :
    TestObject K Positive (fun _ => True) where
  target := tailSemigroup (D - 1) H
  allowed := trivial
  mark :=
    { toFun := fun n =>
        if h : n.toAdd.val - 1 < D - 1 then tailPtInl ⟨n.toAdd.val - 1, h⟩
        else tailPtInr (H.mark (posToInt n))
      map_mul' := fun a b => by
        have ha : 1 ≤ a.toAdd.val := a.toAdd.property
        have hb : 1 ≤ b.toAdd.val := b.toAdd.property
        have hab : (a * b).toAdd.val = a.toAdd.val + b.toAdd.val := rfl
        split_ifs with h1 h2 h3 h4
        · change tailPtInl ⟨(a * b).toAdd.val - 1, h1⟩ =
            (tailPtEquiv (D - 1) H).symm (tailSumMul H (tailPtEquiv (D - 1) H (tailPtInl _))
              (tailPtEquiv (D - 1) H (tailPtInl _)))
          rw [tailPtEquiv_inl, tailPtEquiv_inl]
          dsimp only [tailSumMul]
          have hlt : a.toAdd.val - 1 + (b.toAdd.val - 1) + 1 < D - 1 := by omega
          rw [dif_pos hlt]
          change tailPtInl _ = tailPtInl _
          congr 1; apply Fin.ext; dsimp; omega
        · omega
        · omega
        · omega
        · change tailPtInr (H.mark (posToInt (a * b))) =
            (tailPtEquiv (D - 1) H).symm (tailSumMul H (tailPtEquiv (D - 1) H (tailPtInl _))
              (tailPtEquiv (D - 1) H (tailPtInl _)))
          rw [tailPtEquiv_inl, tailPtEquiv_inl]
          dsimp only [tailSumMul]
          have hge : ¬ a.toAdd.val - 1 + (b.toAdd.val - 1) + 1 < D - 1 := by omega
          rw [dif_neg hge]
          change tailPtInr _ = tailPtInr _
          have heq : posToInt (a * b) = Multiplicative.ofAdd ((a.toAdd.val - 1 + (b.toAdd.val - 1) + 2 : ℕ) : ℤ) := by
            apply Multiplicative.toAdd.injective
            change ((a.toAdd.val + b.toAdd.val : ℕ) : ℤ) = ((a.toAdd.val - 1 + (b.toAdd.val - 1) + 2 : ℕ) : ℤ)
            omega
          rw [heq]
        · change tailPtInr (H.mark (posToInt (a * b))) =
            (tailPtEquiv (D - 1) H).symm (tailSumMul H (tailPtEquiv (D - 1) H (tailPtInl _))
              (tailPtEquiv (D - 1) H (tailPtInr _)))
          rw [tailPtEquiv_inl, tailPtEquiv_inr]
          change tailPtInr _ = tailPtInr _
          rw [map_mul, map_mul]
          have heq : posToInt a = Multiplicative.ofAdd ((a.toAdd.val - 1 + 1 : ℕ) : ℤ) := by
            apply Multiplicative.toAdd.injective
            change ((a.toAdd.val : ℕ) : ℤ) = ((a.toAdd.val - 1 + 1 : ℕ) : ℤ)
            omega
          rw [heq]
        · change tailPtInr (H.mark (posToInt (a * b))) =
            (tailPtEquiv (D - 1) H).symm (tailSumMul H (tailPtEquiv (D - 1) H (tailPtInr _))
              (tailPtEquiv (D - 1) H (tailPtInl _)))
          rw [tailPtEquiv_inr, tailPtEquiv_inl]
          change tailPtInr _ = tailPtInr _
          rw [map_mul, map_mul]
          have heq : posToInt b = Multiplicative.ofAdd ((b.toAdd.val - 1 + 1 : ℕ) : ℤ) := by
            apply Multiplicative.toAdd.injective
            change ((b.toAdd.val : ℕ) : ℤ) = ((b.toAdd.val - 1 + 1 : ℕ) : ℤ)
            omega
          rw [heq]
        · change tailPtInr (H.mark (posToInt (a * b))) =
            (tailPtEquiv (D - 1) H).symm (tailSumMul H (tailPtEquiv (D - 1) H (tailPtInr _))
              (tailPtEquiv (D - 1) H (tailPtInr _)))
          rw [tailPtEquiv_inr, tailPtEquiv_inr]
          change tailPtInr _ = tailPtInr _
          rw [map_mul, map_mul] }

private def mkPos (n : ℕ) (h : 0 < n) : Positive :=
  Multiplicative.ofAdd (⟨n, h⟩ : ℕ+)

private lemma mkPos_eq {n m : ℕ} {hn : 0 < n} {hm : 0 < m} (h : n = m) :
    mkPos n hn = mkPos m hm := by
  subst h; rfl

private lemma mkPos_mul {n m : ℕ} {hn : 0 < n} {hm : 0 < m} :
    mkPos n hn * mkPos m hm = mkPos (n + m) (Nat.add_pos_left hn m) := by
  apply Multiplicative.toAdd.injective
  exact PNat.eq rfl

private noncomputable def tailToTarget {i : TestObject K Positive (fun _ => True)}
    (dec : Decomp i) (D : ℕ) (hD : 1 ≤ D) (hDd : dec.d ≤ D) :
    Transition (K := K) (D := Positive) (fun _ => True) where
  source := tailTestObj D hD dec.H
  destination := i
  hom :=
    { toFun := fun x =>
        match tailPtEquiv (D - 1) dec.H x with
        | Sum.inl a => i.mark (mkPos (a.1 + 1) (Nat.succ_pos _))
        | Sum.inr h => dec.ι h
      map_mul' := fun x y => by
        let e := tailPtEquiv (D - 1) dec.H
        have hmul : e (x * y) = tailSumMul dec.H (e x) (e y) := tailPtEquiv_mul x y
        rw [hmul]
        cases hx : e x with
        | inl a =>
          cases hy : e y with
          | inl b =>
            dsimp only [tailSumMul]
            split_ifs with hlt
            · dsimp only
              rw [← map_mul, mkPos_mul]
              exact congrArg i.mark (mkPos_eq (by omega))
            · dsimp only
              have hnPos : 0 < a.1 + b.1 + 2 := by omega
              let n : Positive := mkPos (a.1 + b.1 + 2) hnPos
              have hnd : dec.d ≤ n.toAdd.val := by change dec.d ≤ a.1 + b.1 + 2; omega
              have h1 := dec.ι_mark n hnd
              have h2 : dec.H.mark (posToInt n) =
                  dec.H.mark (Multiplicative.ofAdd ((a.1 + b.1 + 2 : ℕ) : ℤ)) := rfl
              rw [h2] at h1
              rw [h1, ← map_mul, mkPos_mul]
              exact congrArg i.mark (mkPos_eq (by omega))
          | inr h =>
            dsimp only [tailSumMul]
            exact (dec.ι_mul_left (mkPos (a.1 + 1) (Nat.succ_pos _)) h).symm
        | inr h =>
          cases hy : e y with
          | inl b =>
            dsimp only [tailSumMul]
            exact (dec.ι_mul_right h (mkPos (b.1 + 1) (Nat.succ_pos _))).symm
          | inr h' =>
            dsimp only [tailSumMul]
            exact map_mul dec.ι h h' }
  regular := by
    refine tailPt_isRegular _ ?_
    change dec.H.target.space.IsRegular i.target.space
      (fun h : dec.H.target.space.points =>
        match tailPtEquiv (D - 1) dec.H (tailPtInr h) with
        | Sum.inl a => i.mark (mkPos (a.1 + 1) (Nat.succ_pos _))
        | Sum.inr h' => dec.ι h')
    have hfun : (fun h : dec.H.target.space.points =>
        match tailPtEquiv (D - 1) dec.H (tailPtInr h) with
        | Sum.inl a => i.mark (mkPos (a.1 + 1) (Nat.succ_pos _))
        | Sum.inr h' => dec.ι h') = dec.ι := by
      funext h; simp [tailPtEquiv_inr]
    rw [hfun]
    exact dec.ι_reg
  commutes := fun n => by
    have hn : 1 ≤ n.toAdd.val := n.toAdd.property
    change (match tailPtEquiv (D - 1) dec.H
        (if h : n.toAdd.val - 1 < D - 1 then tailPtInl ⟨n.toAdd.val - 1, h⟩
         else tailPtInr (dec.H.mark (posToInt n))) with
        | Sum.inl a => i.mark (mkPos (a.1 + 1) (Nat.succ_pos _))
        | Sum.inr h => dec.ι h) = i.mark n
    split_ifs with hlt
    · rw [tailPtEquiv_inl]
      dsimp only
      congr 1; apply Multiplicative.toAdd.injective; apply PNat.eq
      change (n.toAdd.val - 1) + 1 = n.toAdd.val; omega
    · rw [tailPtEquiv_inr]
      dsimp only
      exact dec.ι_mark n (by omega)

private lemma tailToTarget_hom_inl {i : TestObject K Positive (fun _ => True)}
    (dec : Decomp i) (D : ℕ) (hD : 1 ≤ D) (hDd : dec.d ≤ D) (a : Fin (D - 1)) :
    (tailToTarget dec D hD hDd).hom (tailPtInl a) =
      i.mark (mkPos (a.1 + 1) (Nat.succ_pos _)) := by
  change (match tailPtEquiv (D - 1) dec.H (tailPtInl a) with
    | Sum.inl b => i.mark (mkPos (b.1 + 1) (Nat.succ_pos _))
    | Sum.inr h => dec.ι h) = _
  rw [tailPtEquiv_inl]

private lemma tailToTarget_hom_inr {i : TestObject K Positive (fun _ => True)}
    (dec : Decomp i) (D : ℕ) (hD : 1 ≤ D) (hDd : dec.d ≤ D) (h : dec.H.target.space.points) :
    (tailToTarget dec D hD hDd).hom (tailPtInr h) = dec.ι h := by
  change (match tailPtEquiv (D - 1) dec.H (tailPtInr h) with
    | Sum.inl b => i.mark (mkPos (b.1 + 1) (Nat.succ_pos _))
    | Sum.inr h' => dec.ι h') = _
  rw [tailPtEquiv_inr]

private noncomputable def tailToGroup (D : ℕ) (hD : 1 ≤ D)
    (H : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (ops : AlgGroupOps H.target) :
    Transition (K := K) (D := Positive) (fun _ => True) :=
  tailToTarget (decompGroup H ops) D hD hD

private noncomputable def tailToShift (D : ℕ) (hD : 1 ≤ D)
    (H : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (r : ℕ) (hr : r ≤ D - 1) :
    Transition (K := K) (D := Positive) (fun _ => True) where
  source := tailTestObj D hD H
  destination := shiftTestObj r
  hom :=
    { toFun := fun x =>
        match tailPtEquiv (D - 1) H x with
        | Sum.inl a => (⟨shiftFlat (shiftMat r ^ (a.1 + 1)), trivial⟩ : (shiftSemigroup r).space.points)
        | Sum.inr _ => zeroShiftPt r
      map_mul' := fun x y => by
        let e := tailPtEquiv (D - 1) H
        have hmul : e (x * y) = tailSumMul H (e x) (e y) := tailPtEquiv_mul x y
        rw [hmul]
        cases hx : e x with
        | inl a =>
          cases hy : e y with
          | inl b =>
            dsimp only [tailSumMul]
            split_ifs with hlt
            · apply Subtype.ext
              change shiftFlat (shiftMat r ^ (a.1 + b.1 + 1 + 1)) =
                shiftFlat (shiftUnflat (shiftFlat (shiftMat r ^ (a.1 + 1))) *
                  shiftUnflat (shiftFlat (shiftMat r ^ (b.1 + 1))))
              rw [shiftUnflat_shiftFlat, shiftUnflat_shiftFlat, ← pow_add]
              congr 2; omega
            · apply Subtype.ext
              change shiftFlat 0 =
                shiftFlat (shiftUnflat (shiftFlat (shiftMat r ^ (a.1 + 1))) *
                  shiftUnflat (shiftFlat (shiftMat r ^ (b.1 + 1))))
              rw [shiftUnflat_shiftFlat, shiftUnflat_shiftFlat, ← pow_add,
                shiftMat_pow_eq_zero (by omega)]
          | inr _ =>
            apply Subtype.ext
            change shiftFlat 0 =
              shiftFlat (shiftUnflat (shiftFlat (shiftMat r ^ (a.1 + 1))) * shiftUnflat (shiftFlat 0))
            simp [shiftUnflat_shiftFlat]
        | inr _ =>
          cases hy : e y with
          | inl b =>
            apply Subtype.ext
            change shiftFlat 0 =
              shiftFlat (shiftUnflat (shiftFlat 0) * shiftUnflat (shiftFlat (shiftMat r ^ (b.1 + 1))))
            simp [shiftUnflat_shiftFlat]
          | inr _ =>
            apply Subtype.ext
            change shiftFlat 0 =
              shiftFlat (shiftUnflat (shiftFlat 0) * shiftUnflat (shiftFlat 0))
            simp [shiftUnflat_shiftFlat] }
  regular := by
    refine tailPt_isRegular _ ?_
    change H.target.space.IsRegular (shiftSemigroup r).space
      (fun h : H.target.space.points =>
        match tailPtEquiv (D - 1) H (tailPtInr h) with
        | Sum.inl a => (⟨shiftFlat (shiftMat r ^ (a.1 + 1)), trivial⟩ : (shiftSemigroup r).space.points)
        | Sum.inr _ => zeroShiftPt r)
    have hfun : (fun h : H.target.space.points =>
        match tailPtEquiv (D - 1) H (tailPtInr h) with
        | Sum.inl a => (⟨shiftFlat (shiftMat (K := K) r ^ (a.1 + 1)), trivial⟩ : (shiftSemigroup (K := K) r).space.points)
        | Sum.inr _ => zeroShiftPt r) = fun _ => zeroShiftPt r := by
      funext h; simp [tailPtEquiv_inr]
    rw [hfun]
    exact isRegular_const _ _ (zeroShiftPt r)
  commutes := fun n => by
    have hn : 1 ≤ n.toAdd.val := n.toAdd.property
    change (match tailPtEquiv (D - 1) H
        (if h : n.toAdd.val - 1 < D - 1 then tailPtInl ⟨n.toAdd.val - 1, h⟩
         else tailPtInr (H.mark (posToInt n))) with
        | Sum.inl a => (⟨shiftFlat (shiftMat r ^ (a.1 + 1)), trivial⟩ : (shiftSemigroup r).space.points)
        | Sum.inr _ => zeroShiftPt r) = (⟨shiftFlat (shiftMat r ^ n.toAdd.val), trivial⟩ : (shiftSemigroup r).space.points)
    split_ifs with hlt
    · rw [tailPtEquiv_inl]
      apply Subtype.ext
      dsimp
      rw [show n.toAdd.val - 1 + 1 = n.toAdd.val by omega]
    · rw [tailPtEquiv_inr]
      apply Subtype.ext
      change shiftFlat 0 = shiftFlat (shiftMat r ^ n.toAdd.val)
      rw [shiftMat_pow_eq_zero (by omega)]

private lemma tailToShift_hom_inl (D : ℕ) (hD : 1 ≤ D)
    (H : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (r : ℕ) (hr : r ≤ D - 1) (a : Fin (D - 1)) :
    (tailToShift D hD H r hr).hom (tailPtInl a) =
      (⟨shiftFlat (shiftMat r ^ (a.1 + 1)), trivial⟩ : (shiftSemigroup r).space.points) := by
  change (match tailPtEquiv (D - 1) H (tailPtInl a) with
    | Sum.inl b => (⟨shiftFlat (shiftMat r ^ (b.1 + 1)), trivial⟩ : (shiftSemigroup r).space.points)
    | Sum.inr _ => zeroShiftPt r) = _
  rw [tailPtEquiv_inl]

private lemma tailToShift_hom_inr (D : ℕ) (hD : 1 ≤ D)
    (H : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (r : ℕ) (hr : r ≤ D - 1) (h : H.target.space.points) :
    (tailToShift D hD H r hr).hom (tailPtInr h) = zeroShiftPt r := by
  change (match tailPtEquiv (D - 1) H (tailPtInr h) with
    | Sum.inl b => (⟨shiftFlat (shiftMat r ^ (b.1 + 1)), trivial⟩ : (shiftSemigroup r).space.points)
    | Sum.inr _ => zeroShiftPt r) = _
  rw [tailPtEquiv_inr]

end ShiftAndTail

section MainEquivalence

variable {K : Type u} [Field K]

private lemma completion_compat {D : Type*} [Semigroup D] {eligible : AffineSemigroup K → Prop}
    (x : completion (D := D) eligible) (t : Transition (D := D) eligible) :
    t.hom (x.val t.source) = x.val t.destination := by
  have hx := Subsemigroup.mem_iInf.mp x.property t
  exact MulHom.mem_eqLocus.mp hx

private lemma decomp_compat {i j : TestObject K Positive (fun _ => True)}
    (t : Transition (D := Positive) (fun _ => True))
    (hsrc : t.source = i) (hdst : t.destination = j)
    (di : Decomp i) (dj : Decomp j) (g : integerCompletion K) :
    t.hom (hsrc ▸ di.ι (g.val di.H)) = hdst ▸ dj.ι (g.val dj.H) := by
  subst hsrc
  subst hdst
  let P : AffineSemigroup K := affineSemigroupProd di.H.target dj.H.target
  let Pops : AlgGroupOps P := algGroupOpsProd di.H_ops dj.H_ops
  have hPgrp : P.IsAlgebraicGroup := Pops.toIsAlgebraicGroup
  let Pobj : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup :=
    { target := P
      allowed := hPgrp
      mark :=
        { toFun := fun z => prodMkPt (di.H.mark z) (dj.H.mark z)
          map_mul' := fun a b => by
            apply prodPt_ext
            · change prodFstPt (prodMkPt (di.H.mark (a * b)) (dj.H.mark (a * b))) =
                prodFstPt (prodMkPt (prodFstPt (prodMkPt (di.H.mark a) (dj.H.mark a)) *
                  prodFstPt (prodMkPt (di.H.mark b) (dj.H.mark b))) _)
              rw [prodFstPt_prodMkPt, prodFstPt_prodMkPt, prodFstPt_prodMkPt, prodFstPt_prodMkPt, map_mul]
            · change prodSndPt (prodMkPt (di.H.mark (a * b)) (dj.H.mark (a * b))) =
                prodSndPt (prodMkPt _ (prodSndPt (prodMkPt (di.H.mark a) (dj.H.mark a)) *
                  prodSndPt (prodMkPt (di.H.mark b) (dj.H.mark b))))
              rw [prodSndPt_prodMkPt, prodSndPt_prodMkPt, prodSndPt_prodMkPt, prodSndPt_prodMkPt, map_mul] } }
  let lhsFun : P.space.points → t.destination.target.space.points :=
    fun z => t.hom (di.ι (prodFstPt z))
  let rhsFun : P.space.points → t.destination.target.space.points :=
    fun z => dj.ι (prodSndPt z)
  have hlhsReg : P.space.IsRegular t.destination.target.space lhsFun :=
    isRegular_comp (isRegular_comp (isRegular_prodFst di.H.target dj.H.target) di.ι_reg) t.regular
  have hrhsReg : P.space.IsRegular t.destination.target.space rhsFun :=
    isRegular_comp (isRegular_prodSnd di.H.target dj.H.target) dj.ι_reg
  let E : Set (Fin P.space.dim → K) :=
    {z | ∃ hz : z ∈ P.space.points, lhsFun ⟨z, hz⟩ = rhsFun ⟨z, hz⟩}
  have hEP : E ⊆ P.space.points := fun _ ⟨hz, _⟩ => hz
  have hEcl : IsZariskiClosed E := isZariskiClosed_eqLocus hlhsReg hrhsReg
  have hEmul : ∀ x (hx : x ∈ E), ∀ y (hy : y ∈ E),
      (⟨x, hEP hx⟩ * ⟨y, hEP hy⟩ : P.space.points).val ∈ E := by
    intro x ⟨hxP, hxEq⟩ y ⟨hyP, hyEq⟩
    refine ⟨(⟨x, hxP⟩ * ⟨y, hyP⟩ : P.space.points).property, ?_⟩
    change t.hom (di.ι (prodFstHom _ _ (⟨x, hxP⟩ * ⟨y, hyP⟩))) =
      dj.ι (prodSndHom _ _ (⟨x, hxP⟩ * ⟨y, hyP⟩))
    rw [map_mul, map_mul, map_mul, map_mul, map_mul]
    exact congrArg₂ (· * ·) hxEq hyEq
  let d₀ := max di.d dj.d
  have hd₀ : ∀ n : ℕ, d₀ ≤ n → (Pobj.mark (Multiplicative.ofAdd (n : ℤ))).val ∈ E := by
    intro n hn
    have hnPos : 0 < n := by
      have : 1 ≤ di.d := di.hd
      have : di.d ≤ d₀ := le_max_left _ _
      omega
    let nP : Positive := Multiplicative.ofAdd ⟨n, hnPos⟩
    refine ⟨(Pobj.mark (Multiplicative.ofAdd (n : ℤ))).property, ?_⟩
    change t.hom (di.ι (prodFstPt (prodMkPt (di.H.mark (posToInt nP)) (dj.H.mark (posToInt nP))))) =
      dj.ι (prodSndPt (prodMkPt (di.H.mark (posToInt nP)) (dj.H.mark (posToInt nP))))
    have h1 : prodFstPt (prodMkPt (di.H.mark (posToInt nP)) (dj.H.mark (posToInt nP))) = di.H.mark (posToInt nP) :=
      Subtype.ext (fstCoord_pairCoord _ _)
    have h2 : prodSndPt (prodMkPt (di.H.mark (posToInt nP)) (dj.H.mark (posToInt nP))) = dj.H.mark (posToInt nP) :=
      Subtype.ext (sndCoord_pairCoord _ _)
    rw [h1, h2, di.ι_mark nP (le_trans (le_max_left _ _) hn),
      dj.ι_mark nP (le_trans (le_max_right _ _) hn), t.commutes nP]
  have hEne : E.Nonempty := ⟨(Pobj.mark (Multiplicative.ofAdd (d₀ : ℤ))).val, hd₀ d₀ le_rfl⟩
  have hEall : ∀ z : ℤ, (Pobj.mark (Multiplicative.ofAdd z)).val ∈ E :=
    closedSubgroup_contains_all_int_marks Pobj Pops hEP hEcl hEmul d₀ hd₀
  let Esemi : AffineSemigroup K := closedSubgroupSemigroup P E hEP hEcl hEmul
  have hEgrp : Esemi.IsAlgebraicGroup :=
    (closedSubgroupAlgGroupOps P Pops E hEP hEcl hEne hEmul).toIsAlgebraicGroup
  let Eobj : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup :=
    { target := Esemi
      allowed := hEgrp
      mark :=
        { toFun := fun z => ⟨(Pobj.mark z).val, hEall (Multiplicative.toAdd z)⟩
          map_mul' := fun a b => by
            apply Subtype.ext
            change (Pobj.mark (a * b)).val = (Pobj.mark a * Pobj.mark b).val
            exact congrArg Subtype.val (Pobj.mark.map_mul a b) } }
  let t1 : Transition (K := K) (D := Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup :=
    { source := Eobj
      destination := di.H
      hom := (prodFstHom di.H.target dj.H.target).comp (closedSubgroupIncl P E hEP hEcl hEmul)
      regular := show Esemi.space.IsRegular di.H.target.space
          (⇑(prodFstHom di.H.target dj.H.target) ∘ ⇑(closedSubgroupIncl P E hEP hEcl hEmul)) from
        isRegular_comp (isRegular_closedSubgroupIncl P E hEP hEcl hEmul)
          (isRegular_prodFst di.H.target dj.H.target)
      commutes := fun z => Subtype.ext (fstCoord_pairCoord _ _) }
  let t2 : Transition (K := K) (D := Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup :=
    { source := Eobj
      destination := dj.H
      hom := (prodSndHom di.H.target dj.H.target).comp (closedSubgroupIncl P E hEP hEcl hEmul)
      regular := show Esemi.space.IsRegular dj.H.target.space
          (⇑(prodSndHom di.H.target dj.H.target) ∘ ⇑(closedSubgroupIncl P E hEP hEcl hEmul)) from
        isRegular_comp (isRegular_closedSubgroupIncl P E hEP hEcl hEmul)
          (isRegular_prodSnd di.H.target dj.H.target)
      commutes := fun z => Subtype.ext (sndCoord_pairCoord _ _) }
  have hg1 : prodFstPt ⟨(g.val Eobj).val, hEP (g.val Eobj).property⟩ = g.val di.H :=
    completion_compat g t1
  have hg2 : prodSndPt ⟨(g.val Eobj).val, hEP (g.val Eobj).property⟩ = g.val dj.H :=
    completion_compat g t2
  obtain ⟨_, heq⟩ := (g.val Eobj).property
  rw [← hg1, ← hg2]
  exact heq

private noncomputable def chosenDecomp (i : TestObject K Positive (fun _ => True)) : Decomp i :=
  Classical.choice (exists_decomp i)

private noncomputable def toPositiveCompletion :
    Positive ⊕ integerCompletion K → positiveCompletion K
  | Sum.inl n => completionPoint (fun _ => True) n
  | Sum.inr g =>
    ⟨fun i => (chosenDecomp i).ι (g.val (chosenDecomp i).H),
      Subsemigroup.mem_iInf.mpr fun t => MulHom.mem_eqLocus.mpr
        (decomp_compat t rfl rfl (chosenDecomp t.source) (chosenDecomp t.destination) g)⟩

private lemma toPositiveCompletion_mul (x y : Positive ⊕ integerCompletion K) :
    toPositiveCompletion (disjointMul K x y) = toPositiveCompletion x * toPositiveCompletion y := by
  cases x with
  | inl n =>
    cases y with
    | inl m =>
      apply Subtype.ext
      funext i
      exact map_mul i.mark n m
    | inr g =>
      apply Subtype.ext
      funext i
      change (chosenDecomp i).ι ((positiveToIntegerCompletion K n * g).val (chosenDecomp i).H) =
        i.mark n * (chosenDecomp i).ι (g.val (chosenDecomp i).H)
      change (chosenDecomp i).ι ((chosenDecomp i).H.mark (posToInt n) * g.val (chosenDecomp i).H) = _
      exact ((chosenDecomp i).ι_mul_left n (g.val (chosenDecomp i).H)).symm
  | inr g =>
    cases y with
    | inl n =>
      apply Subtype.ext
      funext i
      change (chosenDecomp i).ι ((g * positiveToIntegerCompletion K n).val (chosenDecomp i).H) =
        (chosenDecomp i).ι (g.val (chosenDecomp i).H) * i.mark n
      change (chosenDecomp i).ι (g.val (chosenDecomp i).H * (chosenDecomp i).H.mark (posToInt n)) = _
      exact ((chosenDecomp i).ι_mul_right (g.val (chosenDecomp i).H) n).symm
    | inr h =>
      apply Subtype.ext
      funext i
      change (chosenDecomp i).ι ((g * h).val (chosenDecomp i).H) =
        (chosenDecomp i).ι (g.val (chosenDecomp i).H) * (chosenDecomp i).ι (h.val (chosenDecomp i).H)
      exact map_mul (chosenDecomp i).ι _ _

private lemma toPositiveCompletion_inr_at_decomp {i : TestObject K Positive (fun _ => True)}
    (dec : Decomp i) (g : integerCompletion K) :
    (toPositiveCompletion (Sum.inr g)).val i = dec.ι (g.val dec.H) := by
  let idT : Transition (D := Positive) (fun _ => True) :=
    { source := i
      destination := i
      hom := MulHom.id _
      regular := isRegular_id _
      commutes := fun _ => rfl }
  exact decomp_compat idT rfl rfl (chosenDecomp i) dec g

private lemma decomp_commutes_int
    (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
    (dec : Decomp (groupToPos j)) (z : Multiplicative ℤ) :
    dec.ι (dec.H.mark z) = j.mark z := by
  have hpos : ∀ m : ℕ, dec.d ≤ m →
      dec.ι (dec.H.mark (Multiplicative.ofAdd (m : ℤ))) = j.mark (Multiplicative.ofAdd (m : ℤ)) := by
    intro m hm
    have hmPos : 0 < m := lt_of_lt_of_le (Nat.lt_of_succ_le dec.hd) hm
    let mP : Positive := Multiplicative.ofAdd ⟨m, hmPos⟩
    exact dec.ι_mark mP hm
  let d := dec.d
  let eH := dec.H.mark (Multiplicative.ofAdd (0 : ℤ))
  let eJ := j.mark (Multiplicative.ofAdd (0 : ℤ))
  have heJ_mul : ∀ x : ℤ, eJ * j.mark (Multiplicative.ofAdd x) = j.mark (Multiplicative.ofAdd x) := by
    intro x
    dsimp only [eJ]
    rw [← map_mul, ← ofAdd_add, zero_add]
  have hmul_eH : ∀ x : ℤ, dec.H.mark (Multiplicative.ofAdd x) * eH = dec.H.mark (Multiplicative.ofAdd x) := by
    intro x
    dsimp only [eH]
    rw [← map_mul, ← ofAdd_add, add_zero]
  have heH_mul : ∀ x : ℤ, eH * dec.H.mark (Multiplicative.ofAdd x) = dec.H.mark (Multiplicative.ofAdd x) := by
    intro x
    dsimp only [eH]
    rw [← map_mul, ← ofAdd_add, zero_add]
  have hJ_cancel : ∀ x : ℤ, j.mark (Multiplicative.ofAdd (-x)) * j.mark (Multiplicative.ofAdd x) = eJ := by
    intro x
    dsimp only [eJ]
    rw [← map_mul, ← ofAdd_add, neg_add_cancel]
  have hH_cancel : ∀ x : ℤ, dec.H.mark (Multiplicative.ofAdd x) * dec.H.mark (Multiplicative.ofAdd (-x)) = eH := by
    intro x
    dsimp only [eH]
    rw [← map_mul, ← ofAdd_add, add_neg_cancel]
  have hA : dec.ι eH = eJ * dec.ι eH := by
    calc
      dec.ι eH = dec.ι (dec.H.mark (Multiplicative.ofAdd (d : ℤ)) * dec.H.mark (Multiplicative.ofAdd (-(d : ℤ)))) := by
        rw [hH_cancel]
      _ = dec.ι (dec.H.mark (Multiplicative.ofAdd (d : ℤ))) * dec.ι (dec.H.mark (Multiplicative.ofAdd (-(d : ℤ)))) :=
        map_mul dec.ι _ _
      _ = j.mark (Multiplicative.ofAdd (d : ℤ)) * dec.ι (dec.H.mark (Multiplicative.ofAdd (-(d : ℤ)))) := by
        rw [hpos d le_rfl]
      _ = (eJ * j.mark (Multiplicative.ofAdd (d : ℤ))) * dec.ι (dec.H.mark (Multiplicative.ofAdd (-(d : ℤ)))) := by
        rw [heJ_mul]
      _ = eJ * (j.mark (Multiplicative.ofAdd (d : ℤ)) * dec.ι (dec.H.mark (Multiplicative.ofAdd (-(d : ℤ))))) :=
        mul_assoc _ _ _
      _ = eJ * (dec.ι (dec.H.mark (Multiplicative.ofAdd (d : ℤ))) * dec.ι (dec.H.mark (Multiplicative.ofAdd (-(d : ℤ))))) := by
        rw [hpos d le_rfl]
      _ = eJ * dec.ι eH := by
        rw [← map_mul, hH_cancel]
  have hB : eJ = eJ * dec.ι eH := by
    calc
      eJ = j.mark (Multiplicative.ofAdd (-(d : ℤ))) * j.mark (Multiplicative.ofAdd (d : ℤ)) :=
        (hJ_cancel (d : ℤ)).symm
      _ = j.mark (Multiplicative.ofAdd (-(d : ℤ))) * dec.ι (dec.H.mark (Multiplicative.ofAdd (d : ℤ))) := by
        rw [hpos d le_rfl]
      _ = j.mark (Multiplicative.ofAdd (-(d : ℤ))) * dec.ι (dec.H.mark (Multiplicative.ofAdd (d : ℤ)) * eH) := by
        rw [hmul_eH]
      _ = j.mark (Multiplicative.ofAdd (-(d : ℤ))) * (dec.ι (dec.H.mark (Multiplicative.ofAdd (d : ℤ))) * dec.ι eH) := by
        rw [map_mul]
      _ = (j.mark (Multiplicative.ofAdd (-(d : ℤ))) * j.mark (Multiplicative.ofAdd (d : ℤ))) * dec.ι eH := by
        rw [hpos d le_rfl, ← mul_assoc]
      _ = eJ * dec.ι eH := by
        rw [hJ_cancel]
  have h0 : dec.ι eH = eJ := hA.trans hB.symm
  let k : ℤ := Multiplicative.toAdd z
  have hz : z = Multiplicative.ofAdd k := rfl
  rw [hz]
  let m : ℕ := d + k.natAbs
  let p : ℕ := ((m : ℤ) + k).toNat
  have hdm : d ≤ m := Nat.le_add_right d k.natAbs
  have hp_eq : (p : ℤ) = (m : ℤ) + k := by dsimp only [p, m]; omega
  have hdp : d ≤ p := by dsimp only [p, m]; omega
  calc
    dec.ι (dec.H.mark (Multiplicative.ofAdd k))
        = dec.ι (eH * dec.H.mark (Multiplicative.ofAdd k)) := by rw [heH_mul]
    _ = dec.ι eH * dec.ι (dec.H.mark (Multiplicative.ofAdd k)) := map_mul dec.ι _ _
    _ = eJ * dec.ι (dec.H.mark (Multiplicative.ofAdd k)) := by rw [h0]
    _ = (j.mark (Multiplicative.ofAdd (-(m : ℤ))) * j.mark (Multiplicative.ofAdd (m : ℤ))) *
          dec.ι (dec.H.mark (Multiplicative.ofAdd k)) := by rw [hJ_cancel]
    _ = j.mark (Multiplicative.ofAdd (-(m : ℤ))) *
          (dec.ι (dec.H.mark (Multiplicative.ofAdd (m : ℤ))) * dec.ι (dec.H.mark (Multiplicative.ofAdd k))) := by
        rw [mul_assoc, hpos m hdm]
    _ = j.mark (Multiplicative.ofAdd (-(m : ℤ))) *
          dec.ι (dec.H.mark (Multiplicative.ofAdd (p : ℤ))) := by
        rw [← map_mul, ← map_mul, ← ofAdd_add, ← hp_eq]
    _ = j.mark (Multiplicative.ofAdd (-(m : ℤ))) * j.mark (Multiplicative.ofAdd (p : ℤ)) := by
        rw [hpos p hdp]
    _ = j.mark (Multiplicative.ofAdd k) := by
        rw [← map_mul, ← ofAdd_add, hp_eq, neg_add_cancel_left]

private lemma toPositiveCompletion_injective :
    Function.Injective (toPositiveCompletion (K := K)) := by
  intro x y hxy
  cases x with
  | inl n =>
    cases y with
    | inl m =>
      let r := max n.toAdd.val m.toAdd.val
      have h1 := congrFun (congrArg Subtype.val hxy) (shiftTestObj (K := K) r)
      have h2 : shiftMat (K := K) r ^ n.toAdd.val = shiftMat (K := K) r ^ m.toAdd.val := by
        have h3 := congrArg (fun p => shiftUnflat p.val) h1
        simpa [toPositiveCompletion, completionPoint, shiftTestObj, shiftUnflat_shiftFlat] using h3
      have hval : n.toAdd.val = m.toAdd.val := shiftMat_pow_inj (le_max_left _ _) h2
      exact congrArg Sum.inl (Multiplicative.toAdd.injective (Subtype.ext hval))
    | inr g =>
      exfalso
      let r := n.toAdd.val
      have h1 := congrFun (congrArg Subtype.val hxy) (shiftTestObj (K := K) r)
      rw [toPositiveCompletion_inr_at_decomp (decompShift r) g] at h1
      have h2 : shiftMat (K := K) r ^ r = 0 := by
        have h3 := congrArg (fun p => shiftUnflat p.val) h1
        change shiftUnflat (shiftFlat (shiftMat r ^ r)) = shiftUnflat (shiftFlat 0) at h3
        rwa [shiftUnflat_shiftFlat, shiftUnflat_shiftFlat] at h3
      exact shiftMat_pow_ne_zero le_rfl h2
  | inr g =>
    cases y with
    | inl m =>
      exfalso
      let r := m.toAdd.val
      have h1 := congrFun (congrArg Subtype.val hxy) (shiftTestObj (K := K) r)
      rw [toPositiveCompletion_inr_at_decomp (decompShift r) g] at h1
      have h2 : shiftMat (K := K) r ^ r = 0 := by
        have h3 := congrArg (fun p => shiftUnflat p.val) h1.symm
        change shiftUnflat (shiftFlat (shiftMat r ^ r)) = shiftUnflat (shiftFlat 0) at h3
        rwa [shiftUnflat_shiftFlat, shiftUnflat_shiftFlat] at h3
      exact shiftMat_pow_ne_zero le_rfl h2
    | inr h =>
      congr 1
      apply Subtype.ext
      funext j
      let dec := chosenDecomp (groupToPos j)
      let tInt : Transition (K := K) (D := Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup :=
        { source := dec.H
          destination := j
          hom := dec.ι
          regular := dec.ι_reg
          commutes := decomp_commutes_int j dec }
      have h1 := congrFun (congrArg Subtype.val hxy) (groupToPos j)
      change dec.ι (g.val dec.H) = dec.ι (h.val dec.H) at h1
      rw [← completion_compat g tInt, ← completion_compat h tInt]
      exact h1

private lemma toPositiveCompletion_surjective :
    Function.Surjective (toPositiveCompletion (K := K)) := by
  intro α
  by_cases hex : ∃ r : ℕ, α.val (shiftTestObj (K := K) r) ≠ zeroShiftPt r
  · obtain ⟨r, hr⟩ := hex
    let tr := tailToShift (K := K) (r + 1) (Nat.succ_pos r) trivialGroupTestObj r (by omega)
    let z := α.val (tailTestObj (r + 1) (Nat.succ_pos r) trivialGroupTestObj)
    have htr : tr.hom z = α.val (shiftTestObj (K := K) r) := completion_compat α tr
    rcases tailPtCases z with ⟨a, ha⟩ | ⟨h, hh⟩
    · let n : Positive := mkPos (a.1 + 1) (Nat.succ_pos _)
      have hnr : n.toAdd.val ≤ r := by
        have : a.1 < r + 1 - 1 := a.isLt
        change a.1 + 1 ≤ r
        omega
      have hαr : α.val (shiftTestObj (K := K) r) =
          (⟨shiftFlat (shiftMat r ^ n.toAdd.val), trivial⟩ : (shiftSemigroup r).space.points) := by
        rw [← htr, ha]
        exact tailToShift_hom_inl (r + 1) (Nat.succ_pos r) trivialGroupTestObj r (by omega) a
      refine ⟨Sum.inl n, Subtype.ext (funext fun i => ?_)⟩
      let dec := chosenDecomp i
      let D := max dec.d (r + 1)
      have hD : 1 ≤ D := le_trans dec.hd (le_max_left _ _)
      let tTarget := tailToTarget dec D hD (le_max_left _ _)
      let tShift := tailToShift D hD dec.H r (by have : r + 1 ≤ D := le_max_right _ _; omega)
      let x := α.val (tailTestObj D hD dec.H)
      have hxs : tShift.hom x = α.val (shiftTestObj (K := K) r) := completion_compat α tShift
      have hxt : tTarget.hom x = α.val i := completion_compat α tTarget
      rcases tailPtCases x with ⟨b, hb⟩ | ⟨h', hh'⟩
      · have hmat : shiftMat (K := K) r ^ (b.1 + 1) = shiftMat (K := K) r ^ n.toAdd.val := by
          have h1 : tShift.hom x =
              (⟨shiftFlat (shiftMat r ^ (b.1 + 1)), trivial⟩ : (shiftSemigroup r).space.points) := by
            rw [hb]
            exact tailToShift_hom_inl D hD dec.H r (by have : r + 1 ≤ D := le_max_right _ _; omega) b
          rw [h1, hαr] at hxs
          have h2 := congrArg (fun p => shiftUnflat p.val) hxs
          simpa [shiftUnflat_shiftFlat] using h2
        have hbn : n.toAdd.val = b.1 + 1 := shiftMat_pow_inj hnr hmat.symm
        rw [← hxt, hb]
        change i.mark n = (tailToTarget dec D hD (le_max_left _ _)).hom (tailPtInl b)
        rw [tailToTarget_hom_inl]
        exact congrArg i.mark (mkPos_eq hbn)
      · exfalso
        have h1 : tShift.hom x = zeroShiftPt r := by
          rw [hh']
          exact tailToShift_hom_inr D hD dec.H r (by have : r + 1 ≤ D := le_max_right _ _; omega) h'
        rw [h1] at hxs
        exact hr hxs.symm
    · exfalso
      have h1 : tr.hom z = zeroShiftPt r := by
        rw [hh]
        exact tailToShift_hom_inr (r + 1) (Nat.succ_pos r) trivialGroupTestObj r (by omega) h
      rw [h1] at htr
      exact hr htr.symm
  · push Not at hex
    let g : integerCompletion K :=
      ⟨fun j => α.val (groupToPos j),
        Subsemigroup.mem_iInf.mpr fun t => MulHom.mem_eqLocus.mpr (by
          let tPos : Transition (K := K) (D := Positive) (fun _ => True) :=
            { source := groupToPos t.source
              destination := groupToPos t.destination
              hom := t.hom
              regular := t.regular
              commutes := fun n => t.commutes (posToInt n) }
          exact completion_compat α tPos)⟩
    refine ⟨Sum.inr g, Subtype.ext (funext fun i => ?_)⟩
    let dec := chosenDecomp i
    let tTarget := tailToTarget dec dec.d dec.hd le_rfl
    let tGrp := tailToGroup dec.d dec.hd dec.H dec.H_ops
    let tShift := tailToShift dec.d dec.hd dec.H (dec.d - 1) le_rfl
    let x := α.val (tailTestObj dec.d dec.hd dec.H)
    have hxt : tTarget.hom x = α.val i := completion_compat α tTarget
    have hxg : tGrp.hom x = g.val dec.H := completion_compat α tGrp
    have hxs : tShift.hom x = zeroShiftPt (dec.d - 1) :=
      (completion_compat α tShift).trans (hex (dec.d - 1))
    rcases tailPtCases x with ⟨a, ha⟩ | ⟨h, hh⟩
    · exfalso
      have h1 : tShift.hom x =
          (⟨shiftFlat (shiftMat (dec.d - 1) ^ (a.1 + 1)), trivial⟩ : (shiftSemigroup (dec.d - 1)).space.points) := by
        rw [ha]
        exact tailToShift_hom_inl dec.d dec.hd dec.H (dec.d - 1) le_rfl a
      rw [h1] at hxs
      have hmat : shiftMat (K := K) (dec.d - 1) ^ (a.1 + 1) = 0 := by
        have h2 := congrArg (fun p => shiftUnflat p.val) hxs
        simpa [zeroShiftPt, shiftUnflat_shiftFlat] using h2
      exact shiftMat_pow_ne_zero (by omega) hmat
    · have hheq : h = g.val dec.H := by
        rw [← hxg, hh]
        exact (tailToTarget_hom_inr (decompGroup dec.H dec.H_ops) dec.d dec.hd dec.hd h).symm
      rw [← hxt, hh]
      change dec.ι (g.val dec.H) = (tailToTarget dec dec.d dec.hd le_rfl).hom (tailPtInr h)
      rw [tailToTarget_hom_inr, hheq]

theorem main_proof (K : Type u) [Field K] :
    ∃ e : (Positive ⊕ integerCompletion K) ≃ positiveCompletion K,
      (∀ x y, e (disjointMul K x y) = e x * e y) :=
  ⟨Equiv.ofBijective (toPositiveCompletion (K := K))
      ⟨toPositiveCompletion_injective, toPositiveCompletion_surjective⟩,
    toPositiveCompletion_mul⟩

end MainEquivalence

end Mo83769Proof

theorem OMA.solution : type_of% @OMA.S_mo_83769.main := by
  intro K _ _
  exact Mo83769Proof.main_proof K

