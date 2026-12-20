import OMAStatements.S_mo_354702

/-!
# Proof of `mo-354702` (Differential Version of `G ↦ H^3(G, ℤ)`)

Complete constructive (zero `Classical.choice`) first-principles proof:
1. Characteristic-0 field arithmetic and `ratField : CharZeroField` witness.
2. Vector space, Lie algebra, symmetric form, and `Ad`-invariant form identities.
3. Pillar 1: Abelian group structure and strict contravariant functoriality of `DiffH3`.
4. Pillar 2: Agreement on semisimple groups & tori, derived-center orthogonality,
   and alternating / Chevalley-Eilenberg closedness of the Cartan 3-form `ω_B`.
5. Pillars 3 & 4: Explicit realizations and classifications for `su(2)`, `t₁ ↪ su(2)`,
   `u(2) = su(2) ⊕ z`, `su(2) ↪ u(2)`, and `t₂ ↪ u(2)`.
-/

open OMA.S_mo_354702

namespace OMA.P_mo_354702

/-! ## Section 1: Characteristic-0 Field Helpers and `ℚ` Witness -/

private theorem f_add_zero (K : CharZeroField) (a : K.carrier) :
    K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem f_add_neg_cancel (K : CharZeroField) (a : K.carrier) :
    K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.neg_add_cancel]

private theorem f_add_left_cancel (K : CharZeroField) {a b c : K.carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.neg_add_cancel, K.zero_add, K.zero_add] at h1
  exact h1

private theorem f_eq_neg_of_add_eq_zero (K : CharZeroField) {a b : K.carrier}
    (h : K.add a b = K.zero) : a = K.neg b := by
  apply f_add_left_cancel K (a := b)
  rw [K.add_comm b a, h, f_add_neg_cancel]

private theorem f_neg_zero (K : CharZeroField) : K.neg K.zero = K.zero := by
  symm
  exact f_eq_neg_of_add_eq_zero K (K.zero_add K.zero)

private theorem f_neg_neg (K : CharZeroField) (a : K.carrier) :
    K.neg (K.neg a) = a := by
  symm
  exact f_eq_neg_of_add_eq_zero K (f_add_neg_cancel K a)

private theorem f_neg_add (K : CharZeroField) (a b : K.carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm
  apply f_eq_neg_of_add_eq_zero K
  rw [K.add_assoc, ← K.add_assoc (K.neg b) a b, K.add_comm (K.neg b) a,
      K.add_assoc a (K.neg b) b, K.neg_add_cancel, f_add_zero, K.neg_add_cancel]

private theorem f_mul_one (K : CharZeroField) (a : K.carrier) :
    K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem f_add_mul (K : CharZeroField) (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.mul_add, K.mul_comm c a, K.mul_comm c b]

private theorem f_mul_zero (K : CharZeroField) (a : K.carrier) :
    K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.mul_add, K.zero_add, f_add_zero]
  exact f_add_left_cancel K h

private theorem f_zero_mul (K : CharZeroField) (a : K.carrier) :
    K.mul K.zero a = K.zero := by
  rw [K.mul_comm, f_mul_zero]

private theorem f_mul_neg (K : CharZeroField) (a b : K.carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply f_eq_neg_of_add_eq_zero K
  rw [← K.mul_add, K.neg_add_cancel, f_mul_zero]

private theorem f_neg_mul (K : CharZeroField) (a b : K.carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, f_mul_neg, K.mul_comm]

private theorem f_one_ne_zero (K : CharZeroField) : K.one ≠ K.zero := by
  intro h
  have h1 : K.ofInt 1 = K.ofInt 0 := by rw [K.ofInt_one, K.ofInt_zero, h]
  have h2 := K.ofInt_inj 1 0 h1
  omega

private theorem f_ofInt_two_ne_zero (K : CharZeroField) : K.ofInt 2 ≠ K.zero := by
  intro h
  have h1 : K.ofInt 2 = K.ofInt 0 := by rw [h, K.ofInt_zero]
  have h2 := K.ofInt_inj 2 0 h1
  omega

private theorem f_ofInt_neg (K : CharZeroField) (m : Int) :
    K.ofInt (-m) = K.neg (K.ofInt m) := by
  apply f_eq_neg_of_add_eq_zero K
  rw [← K.ofInt_add]
  have h : -m + m = 0 := by omega
  rw [h, K.ofInt_zero]

private theorem f_add_comm_left (K : CharZeroField) (a b c : K.carrier) :
    K.add a (K.add b c) = K.add b (K.add a c) := by
  rw [← K.add_assoc, K.add_comm a b, K.add_assoc]

private theorem f_add_add_add_comm (K : CharZeroField) (a b c d : K.carrier) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc, f_add_comm_left K b c d, ← K.add_assoc]

private theorem f_sub_cancel_pair (K : CharZeroField) (a b c : K.carrier) :
    K.add (K.add (K.add a (K.neg b)) (K.add b (K.neg c))) (K.add c (K.neg a)) = K.zero := by
  rw [K.add_assoc a (K.neg b), ← K.add_assoc (K.neg b) b, K.neg_add_cancel, K.zero_add,
      K.add_assoc a (K.neg c), ← K.add_assoc (K.neg c) c, K.neg_add_cancel, K.zero_add,
      f_add_neg_cancel]

private theorem rat_ofInt_add (m n : Int) :
    Rat.ofInt (m + n) = Rat.ofInt m + Rat.ofInt n := by
  change Rat.ofInt (m + n) = Rat.add (Rat.ofInt m) (Rat.ofInt n)
  unfold Rat.add Rat.ofInt
  simp

private theorem rat_ofInt_mul (m n : Int) :
    Rat.ofInt (m * n) = Rat.ofInt m * Rat.ofInt n := by
  change Rat.ofInt (m * n) = Rat.mul (Rat.ofInt m) (Rat.ofInt n)
  unfold Rat.mul Rat.ofInt
  simp

private def ratField : CharZeroField where
  carrier := Rat
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  inv := fun a => a⁻¹
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  neg_add_cancel := Rat.neg_add_cancel
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  mul_add := Rat.mul_add
  mul_inv_cancel := Rat.mul_inv_cancel
  ofInt := Rat.ofInt
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := rat_ofInt_add
  ofInt_mul := rat_ofInt_mul
  ofInt_inj := fun _ _ h => congrArg Rat.num h

/-! ## Section 2: Vector Space, Lie Algebra, and Bilinear Form Identities -/

private theorem vecZero_add (K : CharZeroField) {n : Nat} (u : Vec K n) :
    vecAdd K (vecZero K n) u = u := by
  funext i; exact K.zero_add (u i)

private theorem vecNeg_add_cancel (K : CharZeroField) {n : Nat} (u : Vec K n) :
    vecAdd K (vecNeg K u) u = vecZero K n := by
  funext i; exact K.neg_add_cancel (u i)

private theorem vecNeg_add (K : CharZeroField) {n : Nat} (u v : Vec K n) :
    vecNeg K (vecAdd K u v) = vecAdd K (vecNeg K u) (vecNeg K v) := by
  funext i; exact f_neg_add K (u i) (v i)

private theorem vecSmul_zero (K : CharZeroField) {n : Nat} (c : K.carrier) :
    vecSmul K c (vecZero K n) = vecZero K n := by
  funext _; exact f_mul_zero K c

private theorem vecZero_smul (K : CharZeroField) {n : Nat} (u : Vec K n) :
    vecSmul K K.zero u = vecZero K n := by
  funext i; exact f_zero_mul K (u i)

private theorem vecAdd_smul (K : CharZeroField) {n : Nat} (a b : K.carrier) (u : Vec K n) :
    vecSmul K (K.add a b) u = vecAdd K (vecSmul K a u) (vecSmul K b u) := by
  funext i; exact f_add_mul K a b (u i)

private theorem vecNeg_smul (K : CharZeroField) {n : Nat} (c : K.carrier) (u : Vec K n) :
    vecSmul K (K.neg c) u = vecNeg K (vecSmul K c u) := by
  funext i; exact f_neg_mul K c (u i)

private theorem vec_eq_neg_of_add_eq_zero (K : CharZeroField) {n : Nat} {u v : Vec K n}
    (h : vecAdd K u v = vecZero K n) : u = vecNeg K v := by
  funext i
  exact f_eq_neg_of_add_eq_zero K (congrFun h i)

private theorem bracket_zero_left {K : CharZeroField} (L : LieAlg K) (Y : Vec K L.dim) :
    L.bracket (vecZero K L.dim) Y = vecZero K L.dim := by
  have h := L.bracket_smul_left K.zero (vecZero K L.dim) Y
  rw [vecZero_smul, vecZero_smul] at h
  exact h

private theorem bracket_neg_left {K : CharZeroField} (L : LieAlg K) (X Y : Vec K L.dim) :
    L.bracket (vecNeg K X) Y = vecNeg K (L.bracket X Y) := by
  apply vec_eq_neg_of_add_eq_zero K
  rw [← L.bracket_add_left, vecNeg_add_cancel, bracket_zero_left]

private theorem sym_add_right {K : CharZeroField} {n : Nat} (B : SymForm (K := K) n)
    (X Y Z : Vec K n) :
    B.eval X (vecAdd K Y Z) = K.add (B.eval X Y) (B.eval X Z) := by
  rw [B.symm, B.add_left, B.symm Y X, B.symm Z X]

private theorem sym_smul_right {K : CharZeroField} {n : Nat} (B : SymForm (K := K) n)
    (c : K.carrier) (X Y : Vec K n) :
    B.eval X (vecSmul K c Y) = K.mul c (B.eval X Y) := by
  rw [B.symm, B.smul_left, B.symm Y X]

private theorem sym_zero_left {K : CharZeroField} {n : Nat} (B : SymForm (K := K) n)
    (Y : Vec K n) :
    B.eval (vecZero K n) Y = K.zero := by
  have h := B.smul_left K.zero (vecZero K n) Y
  rw [vecZero_smul, f_zero_mul] at h
  exact h

private theorem sym_zero_right {K : CharZeroField} {n : Nat} (B : SymForm (K := K) n)
    (X : Vec K n) :
    B.eval X (vecZero K n) = K.zero := by
  rw [B.symm, sym_zero_left]

private theorem sym_neg_left {K : CharZeroField} {n : Nat} (B : SymForm (K := K) n)
    (X Y : Vec K n) :
    B.eval (vecNeg K X) Y = K.neg (B.eval X Y) := by
  apply f_eq_neg_of_add_eq_zero K
  rw [← B.add_left, vecNeg_add_cancel, sym_zero_left]

private theorem sym_neg_right {K : CharZeroField} {n : Nat} (B : SymForm (K := K) n)
    (X Y : Vec K n) :
    B.eval X (vecNeg K Y) = K.neg (B.eval X Y) := by
  rw [B.symm, sym_neg_left, B.symm]

private theorem bracket_neg_right {K : CharZeroField} {L : LieAlg K}
    (X Y : Vec K L.dim) :
    L.bracket X (vecNeg K Y) = vecNeg K (L.bracket X Y) := by
  rw [L.bracket_antisymm (vecNeg K Y) X, bracket_neg_left,
      L.bracket_antisymm X Y]
  funext i
  dsimp only [vecNeg]
  rw [f_neg_neg]

private theorem invSym_cyclic {K : CharZeroField} {L : LieAlg K} (B : InvSymForm L)
    (X Y Z : Vec K L.dim) :
    B.toSym.eval (L.bracket X Y) Z = B.toSym.eval X (L.bracket Y Z) := by
  have h := B.ad_inv Y X Z
  rw [L.bracket_antisymm X Y, sym_neg_left] at h
  have h1 := f_eq_neg_of_add_eq_zero K h
  rw [← f_neg_neg K (B.toSym.eval (L.bracket X Y) Z), h1, f_neg_neg]

private theorem symForm_ext {K : CharZeroField} {n : Nat} {A B : SymForm (K := K) n}
    (h : ∀ X Y, A.eval X Y = B.eval X Y) : A = B := by
  rcases A with ⟨eA, _, _, _⟩
  rcases B with ⟨eB, _, _, _⟩
  have heq : eA = eB := funext fun X => funext fun Y => h X Y
  subst heq
  rfl

private theorem invSymForm_ext {K : CharZeroField} {L : LieAlg K} {A B : InvSymForm L}
    (h : ∀ X Y, A.toSym.eval X Y = B.toSym.eval X Y) : A = B := by
  rcases A with ⟨sA, _⟩
  rcases B with ⟨sB, _⟩
  have hs := symForm_ext h
  subst hs
  rfl

private theorem diffH3_ext {K : CharZeroField} {G : CompactLieData K} {A B : DiffH3 G}
    (h : ∀ X Y, A.toInv.toSym.eval X Y = B.toInv.toSym.eval X Y) : A = B := by
  rcases A with ⟨iA, _⟩
  rcases B with ⟨iB, _⟩
  have hi := invSymForm_ext h
  subst hi
  rfl

/-! ## Section 3: Pillar 1 — Abelian Group Structure & Contravariant Functor `DiffH3` -/

private def diffH3Zero {K : CharZeroField} (G : CompactLieData K) : DiffH3 G where
  toInv := {
    toSym := {
      eval := fun _ _ => K.zero
      add_left := fun _ _ _ => (K.zero_add K.zero).symm
      smul_left := fun c _ _ => (f_mul_zero K c).symm
      symm := fun _ _ => rfl
    }
    ad_inv := fun _ _ _ => K.zero_add K.zero
  }
  integral_on_derived := fun _ _ _ => ⟨0, by change K.zero = K.ofInt 0; rw [K.ofInt_zero]⟩

private def diffH3Add {K : CharZeroField} {G : CompactLieData K}
    (a b : DiffH3 G) : DiffH3 G where
  toInv := {
    toSym := {
      eval := fun X Y => K.add (a.toInv.toSym.eval X Y) (b.toInv.toSym.eval X Y)
      add_left := fun X Y Z => by
        rw [a.toInv.toSym.add_left, b.toInv.toSym.add_left, f_add_add_add_comm]
      smul_left := fun c X Y => by
        rw [a.toInv.toSym.smul_left, b.toInv.toSym.smul_left, K.mul_add]
      symm := fun X Y => by
        rw [a.toInv.toSym.symm, b.toInv.toSym.symm]
    }
    ad_inv := fun X Y Z => by
      dsimp only
      rw [f_add_add_add_comm, a.toInv.ad_inv, b.toInv.ad_inv, K.zero_add]
  }
  integral_on_derived := fun h hl hd => by
    rcases a.integral_on_derived h hl hd with ⟨ma, hma⟩
    rcases b.integral_on_derived h hl hd with ⟨mb, hmb⟩
    refine ⟨ma + mb, ?_⟩
    dsimp only
    rw [hma, hmb, ← K.ofInt_add]
    have h2 : 2 * ma + 2 * mb = 2 * (ma + mb) := by omega
    rw [h2]

private def diffH3Neg {K : CharZeroField} {G : CompactLieData K}
    (a : DiffH3 G) : DiffH3 G where
  toInv := {
    toSym := {
      eval := fun X Y => K.neg (a.toInv.toSym.eval X Y)
      add_left := fun X Y Z => by
        rw [a.toInv.toSym.add_left, f_neg_add]
      smul_left := fun c X Y => by
        rw [a.toInv.toSym.smul_left, f_mul_neg]
      symm := fun X Y => by
        rw [a.toInv.toSym.symm]
    }
    ad_inv := fun X Y Z => by
      dsimp only
      rw [← f_neg_add, a.toInv.ad_inv, f_neg_zero]
  }
  integral_on_derived := fun h hl hd => by
    rcases a.integral_on_derived h hl hd with ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    dsimp only
    rw [hm, ← f_ofInt_neg]
    have h2 : -(2 * m) = 2 * (-m) := by omega
    rw [h2]

private theorem hom_map_zero {K : CharZeroField} {G₁ G₂ : CompactLieData K}
    (φ : CompactLieHom G₁ G₂) :
    φ.toFun (vecZero K G₁.L.dim) = vecZero K G₂.L.dim := by
  have h := φ.map_smul K.zero (vecZero K G₁.L.dim)
  rw [vecZero_smul, vecZero_smul] at h
  exact h

private theorem hom_preserves_derived {K : CharZeroField} {G₁ G₂ : CompactLieData K}
    (φ : CompactLieHom G₁ G₂) {u : Vec K G₁.L.dim}
    (hu : InDerived G₁.L u) : InDerived G₂.L (φ.toFun u) := by
  induction hu with
  | zero =>
      rw [hom_map_zero]
      exact InDerived.zero
  | bracket X Y =>
      rw [φ.map_bracket]
      exact InDerived.bracket _ _
  | add _ _ ih1 ih2 =>
      rw [φ.map_add]
      exact InDerived.add ih1 ih2
  | smul c _ ih =>
      rw [φ.map_smul]
      exact InDerived.smul c ih

private def diffH3Pullback {K : CharZeroField} {G₁ G₂ : CompactLieData K}
    (φ : CompactLieHom G₁ G₂) (a : DiffH3 G₂) : DiffH3 G₁ where
  toInv := {
    toSym := {
      eval := fun X Y => a.toInv.toSym.eval (φ.toFun X) (φ.toFun Y)
      add_left := fun X Y Z => by
        rw [φ.map_add, a.toInv.toSym.add_left]
      smul_left := fun c X Y => by
        rw [φ.map_smul, a.toInv.toSym.smul_left]
      symm := fun X Y => a.toInv.toSym.symm _ _
    }
    ad_inv := fun X Y Z => by
      dsimp only
      rw [φ.map_bracket, φ.map_bracket, a.toInv.ad_inv]
  }
  integral_on_derived := fun h hl hd =>
    a.integral_on_derived (φ.toFun h) (φ.map_lattice h hl) (hom_preserves_derived φ hd)

/-! ## Section 4: Pillar 2 — Semisimple, Abelian, Orthogonality, Cartan 3-Cocycle -/

private theorem inDerived_of_abelian {K : CharZeroField} {L : LieAlg K}
    (hab : IsAbelian L) {u : Vec K L.dim} (hu : InDerived L u) :
    u = vecZero K L.dim := by
  induction hu with
  | zero => rfl
  | bracket X Y => exact hab X Y
  | add _ _ ih1 ih2 => rw [ih1, ih2, vecZero_add]
  | smul c _ ih => rw [ih, vecSmul_zero]

private theorem derived_center_orthog {K : CharZeroField} {L : LieAlg K}
    (B : InvSymForm L) {u z : Vec K L.dim}
    (hu : InDerived L u) (hz : InCenter L z) :
    B.toSym.eval u z = K.zero := by
  induction hu with
  | zero => exact sym_zero_left B.toSym z
  | bracket X Y =>
      rw [invSym_cyclic B X Y z, hz Y, sym_zero_right]
  | add _ _ ih1 ih2 =>
      rw [B.toSym.add_left, ih1, ih2, K.zero_add]
  | smul c _ ih =>
      rw [B.toSym.smul_left, ih, f_mul_zero]

private theorem cartan_alt_12 {K : CharZeroField} {L : LieAlg K}
    (B : InvSymForm L) (X Y : Vec K L.dim) :
    cartanThreeForm B X X Y = K.zero := by
  unfold cartanThreeForm
  rw [L.bracket_self, sym_zero_left]

private theorem cartan_alt_13 {K : CharZeroField} {L : LieAlg K}
    (B : InvSymForm L) (X Y : Vec K L.dim) :
    cartanThreeForm B X Y X = K.zero := by
  unfold cartanThreeForm
  have h := B.ad_inv X Y X
  rw [L.bracket_self, sym_zero_right, f_add_zero] at h
  exact h

private theorem cartan_alt_23 {K : CharZeroField} {L : LieAlg K}
    (B : InvSymForm L) (X Y : Vec K L.dim) :
    cartanThreeForm B Y X X = K.zero := by
  unfold cartanThreeForm
  rw [invSym_cyclic, L.bracket_self, sym_zero_right]

private theorem cartan_closed {K : CharZeroField} {L : LieAlg K}
    (B : InvSymForm L) (X₀ X₁ X₂ X₃ : Vec K L.dim) :
    ceDiffThree (cartanThreeForm B) X₀ X₁ X₂ X₃ = K.zero := by
  unfold ceDiffThree cartanThreeForm
  dsimp only
  have hjac := L.jacobi X₀ X₁ X₂
  have ht01 : K.neg (B.toSym.eval (L.bracket (L.bracket X₀ X₁) X₂) X₃) =
      B.toSym.eval (L.bracket X₂ (L.bracket X₀ X₁)) X₃ := by
    rw [L.bracket_antisymm (L.bracket X₀ X₁) X₂, sym_neg_left]
  have ht02 : B.toSym.eval (L.bracket (L.bracket X₀ X₂) X₁) X₃ =
      B.toSym.eval (L.bracket X₁ (L.bracket X₂ X₀)) X₃ := by
    rw [L.bracket_antisymm X₂ X₀, bracket_neg_left, L.bracket_antisymm (L.bracket X₂ X₀) X₁]
  have ht12 : K.neg (B.toSym.eval (L.bracket (L.bracket X₁ X₂) X₀) X₃) =
      B.toSym.eval (L.bracket X₀ (L.bracket X₁ X₂)) X₃ := by
    rw [L.bracket_antisymm (L.bracket X₁ X₂) X₀, sym_neg_left]
  have hfirst :
      K.add (K.add (K.neg (B.toSym.eval (L.bracket (L.bracket X₀ X₁) X₂) X₃))
                   (B.toSym.eval (L.bracket (L.bracket X₀ X₂) X₁) X₃))
            (K.neg (B.toSym.eval (L.bracket (L.bracket X₁ X₂) X₀) X₃)) = K.zero := by
    rw [ht01, ht02, ht12, K.add_comm (B.toSym.eval (L.bracket X₂ (L.bracket X₀ X₁)) X₃),
        K.add_assoc, K.add_comm (B.toSym.eval (L.bracket X₂ (L.bracket X₀ X₁)) X₃),
        ← K.add_assoc, K.add_comm (B.toSym.eval (L.bracket X₁ (L.bracket X₂ X₀)) X₃),
        ← B.toSym.add_left, ← B.toSym.add_left, hjac, sym_zero_left]
  have ht03 : K.neg (B.toSym.eval (L.bracket (L.bracket X₀ X₃) X₁) X₂) =
      B.toSym.eval X₃ (L.bracket X₀ (L.bracket X₁ X₂)) := by
    rw [invSym_cyclic, L.bracket_antisymm X₃ X₀, sym_neg_left, f_neg_neg, invSym_cyclic]
  have ht13 : B.toSym.eval (L.bracket (L.bracket X₁ X₃) X₀) X₂ =
      B.toSym.eval X₃ (L.bracket X₁ (L.bracket X₂ X₀)) := by
    rw [invSym_cyclic, L.bracket_antisymm X₃ X₁, sym_neg_left, invSym_cyclic,
        L.bracket_antisymm X₂ X₀, bracket_neg_right, sym_neg_right, f_neg_neg]
  have ht23 : K.neg (B.toSym.eval (L.bracket (L.bracket X₂ X₃) X₀) X₁) =
      B.toSym.eval X₃ (L.bracket X₂ (L.bracket X₀ X₁)) := by
    rw [invSym_cyclic, L.bracket_antisymm X₃ X₂, sym_neg_left, f_neg_neg, invSym_cyclic]
  have hsecond :
      K.add (K.add (K.neg (B.toSym.eval (L.bracket (L.bracket X₀ X₃) X₁) X₂))
                   (B.toSym.eval (L.bracket (L.bracket X₁ X₃) X₀) X₂))
            (K.neg (B.toSym.eval (L.bracket (L.bracket X₂ X₃) X₀) X₁)) = K.zero := by
    rw [ht03, ht13, ht23, ← sym_add_right, ← sym_add_right, hjac, sym_zero_right]
  rw [hfirst, hsecond, K.zero_add]

/-! ## Section 5: Concrete Lie Algebras `su(2)`, `t₁`, `u(2)`, `t₂` and Morphisms -/

private theorem su2Bracket_add_left (K : CharZeroField) (X Y Z : Vec K 3) :
    su2Bracket K (vecAdd K X Y) Z = vecAdd K (su2Bracket K X Z) (su2Bracket K Y Z) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ =>
      simp only [su2Bracket, vecAdd]
      rw [f_add_mul, f_add_mul, f_neg_add, f_add_add_add_comm]

private theorem su2Bracket_smul_left (K : CharZeroField) (c : K.carrier) (X Y : Vec K 3) :
    su2Bracket K (vecSmul K c X) Y = vecSmul K c (su2Bracket K X Y) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ =>
      simp only [su2Bracket, vecSmul]
      rw [K.mul_add, K.mul_assoc, K.mul_assoc, f_mul_neg]

private theorem su2Bracket_self (K : CharZeroField) (X : Vec K 3) :
    su2Bracket K X X = vecZero K 3 := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ =>
      simp only [su2Bracket, vecZero]
      rw [K.mul_comm (X _) (X _), f_add_neg_cancel]

private theorem su2Bracket_antisymm (K : CharZeroField) (X Y : Vec K 3) :
    su2Bracket K Y X = vecNeg K (su2Bracket K X Y) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ =>
      simp only [su2Bracket, vecNeg]
      rw [f_neg_add, f_neg_neg, K.add_comm, K.mul_comm (Y _), K.mul_comm (Y _)]

private theorem cross_jacobi_coord (K : CharZeroField)
    (a0 a1 a2 b0 b1 b2 c0 c1 c2 : K.carrier) :
    K.add
      (K.add
        (K.add (K.mul a1 (K.add (K.mul b0 c1) (K.neg (K.mul b1 c0))))
               (K.neg (K.mul a2 (K.add (K.mul b2 c0) (K.neg (K.mul b0 c2))))))
        (K.add (K.mul b1 (K.add (K.mul c0 a1) (K.neg (K.mul c1 a0))))
               (K.neg (K.mul b2 (K.add (K.mul c2 a0) (K.neg (K.mul c0 a2)))))))
      (K.add (K.mul c1 (K.add (K.mul a0 b1) (K.neg (K.mul a1 b0))))
             (K.neg (K.mul c2 (K.add (K.mul a2 b0) (K.neg (K.mul a0 b2)))))) = K.zero := by
  have e1 : K.add (K.mul a1 (K.add (K.mul b0 c1) (K.neg (K.mul b1 c0))))
                  (K.neg (K.mul a2 (K.add (K.mul b2 c0) (K.neg (K.mul b0 c2))))) =
      K.add (K.add (K.mul (K.mul a1 c1) b0) (K.neg (K.mul (K.mul a1 b1) c0)))
            (K.add (K.mul (K.mul a2 c2) b0) (K.neg (K.mul (K.mul a2 b2) c0))) := by
    rw [K.mul_add, f_mul_neg, K.mul_add, f_mul_neg, f_neg_add, f_neg_neg,
        K.add_comm (K.neg (K.mul a2 (K.mul b2 c0)))]
    have p1 : K.mul a1 (K.mul b0 c1) = K.mul (K.mul a1 c1) b0 := by
      rw [K.mul_comm b0 c1, ← K.mul_assoc]
    have p2 : K.mul a1 (K.mul b1 c0) = K.mul (K.mul a1 b1) c0 := by
      rw [← K.mul_assoc]
    have p3 : K.mul a2 (K.mul b0 c2) = K.mul (K.mul a2 c2) b0 := by
      rw [K.mul_comm b0 c2, ← K.mul_assoc]
    have p4 : K.mul a2 (K.mul b2 c0) = K.mul (K.mul a2 b2) c0 := by
      rw [← K.mul_assoc]
    rw [p1, p2, p3, p4]
  have e2 : K.add (K.mul b1 (K.add (K.mul c0 a1) (K.neg (K.mul c1 a0))))
                  (K.neg (K.mul b2 (K.add (K.mul c2 a0) (K.neg (K.mul c0 a2))))) =
      K.add (K.add (K.mul (K.mul a1 b1) c0) (K.neg (K.mul (K.mul b1 c1) a0)))
            (K.add (K.mul (K.mul a2 b2) c0) (K.neg (K.mul (K.mul b2 c2) a0))) := by
    rw [K.mul_add, f_mul_neg, K.mul_add, f_mul_neg, f_neg_add, f_neg_neg,
        K.add_comm (K.neg (K.mul b2 (K.mul c2 a0)))]
    have p1 : K.mul b1 (K.mul c0 a1) = K.mul (K.mul a1 b1) c0 := by
      rw [K.mul_comm c0 a1, ← K.mul_assoc, K.mul_comm b1 a1]
    have p2 : K.mul b1 (K.mul c1 a0) = K.mul (K.mul b1 c1) a0 := by
      rw [← K.mul_assoc]
    have p3 : K.mul b2 (K.mul c0 a2) = K.mul (K.mul a2 b2) c0 := by
      rw [K.mul_comm c0 a2, ← K.mul_assoc, K.mul_comm b2 a2]
    have p4 : K.mul b2 (K.mul c2 a0) = K.mul (K.mul b2 c2) a0 := by
      rw [← K.mul_assoc]
    rw [p1, p2, p3, p4]
  have e3 : K.add (K.mul c1 (K.add (K.mul a0 b1) (K.neg (K.mul a1 b0))))
                  (K.neg (K.mul c2 (K.add (K.mul a2 b0) (K.neg (K.mul a0 b2))))) =
      K.add (K.add (K.mul (K.mul b1 c1) a0) (K.neg (K.mul (K.mul a1 c1) b0)))
            (K.add (K.mul (K.mul b2 c2) a0) (K.neg (K.mul (K.mul a2 c2) b0))) := by
    rw [K.mul_add, f_mul_neg, K.mul_add, f_mul_neg, f_neg_add, f_neg_neg,
        K.add_comm (K.neg (K.mul c2 (K.mul a2 b0)))]
    have p1 : K.mul c1 (K.mul a0 b1) = K.mul (K.mul b1 c1) a0 := by
      rw [K.mul_comm a0 b1, ← K.mul_assoc, K.mul_comm c1 b1]
    have p2 : K.mul c1 (K.mul a1 b0) = K.mul (K.mul a1 c1) b0 := by
      rw [← K.mul_assoc, K.mul_comm c1 a1]
    have p3 : K.mul c2 (K.mul a0 b2) = K.mul (K.mul b2 c2) a0 := by
      rw [K.mul_comm a0 b2, ← K.mul_assoc, K.mul_comm c2 b2]
    have p4 : K.mul c2 (K.mul a2 b0) = K.mul (K.mul a2 c2) b0 := by
      rw [← K.mul_assoc, K.mul_comm c2 a2]
    rw [p1, p2, p3, p4]
  rw [e1, e2, e3]
  have hmid := f_add_add_add_comm K
    (K.add (K.mul (K.mul a1 c1) b0) (K.neg (K.mul (K.mul a1 b1) c0)))
    (K.add (K.mul (K.mul a2 c2) b0) (K.neg (K.mul (K.mul a2 b2) c0)))
    (K.add (K.mul (K.mul a1 b1) c0) (K.neg (K.mul (K.mul b1 c1) a0)))
    (K.add (K.mul (K.mul a2 b2) c0) (K.neg (K.mul (K.mul b2 c2) a0)))
  rw [hmid, f_add_add_add_comm, f_sub_cancel_pair, f_sub_cancel_pair, K.zero_add]

private theorem su2Bracket_jacobi (K : CharZeroField) (X Y Z : Vec K 3) :
    vecAdd K (vecAdd K (su2Bracket K X (su2Bracket K Y Z))
                       (su2Bracket K Y (su2Bracket K Z X)))
      (su2Bracket K Z (su2Bracket K X Y)) = vecZero K 3 := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ =>
      exact cross_jacobi_coord K
        (X ⟨0, by decide⟩) (X ⟨1, by decide⟩) (X ⟨2, by decide⟩)
        (Y ⟨0, by decide⟩) (Y ⟨1, by decide⟩) (Y ⟨2, by decide⟩)
        (Z ⟨0, by decide⟩) (Z ⟨1, by decide⟩) (Z ⟨2, by decide⟩)
  | 1, _ =>
      exact cross_jacobi_coord K
        (X ⟨1, by decide⟩) (X ⟨2, by decide⟩) (X ⟨0, by decide⟩)
        (Y ⟨1, by decide⟩) (Y ⟨2, by decide⟩) (Y ⟨0, by decide⟩)
        (Z ⟨1, by decide⟩) (Z ⟨2, by decide⟩) (Z ⟨0, by decide⟩)
  | 2, _ =>
      exact cross_jacobi_coord K
        (X ⟨2, by decide⟩) (X ⟨0, by decide⟩) (X ⟨1, by decide⟩)
        (Y ⟨2, by decide⟩) (Y ⟨0, by decide⟩) (Y ⟨1, by decide⟩)
        (Z ⟨2, by decide⟩) (Z ⟨0, by decide⟩) (Z ⟨1, by decide⟩)

private def su2Data (K : CharZeroField) : CompactLieData K where
  L := {
    dim := 3
    bracket := su2Bracket K
    bracket_add_left := su2Bracket_add_left K
    bracket_smul_left := su2Bracket_smul_left K
    bracket_self := su2Bracket_self K
    bracket_antisymm := su2Bracket_antisymm K
    jacobi := su2Bracket_jacobi K
  }
  inLattice := fun v => ∃ n : Int, v = vecSmul K (K.ofInt n) (stdBasis K (n := 3) ⟨2, by decide⟩)
  lattice_zero := ⟨0, by rw [K.ofInt_zero, vecZero_smul]⟩
  lattice_add := fun _ _ ⟨m, hm⟩ ⟨n, hn⟩ =>
    ⟨m + n, by rw [hm, hn, K.ofInt_add, vecAdd_smul]⟩
  lattice_neg := fun _ ⟨m, hm⟩ =>
    ⟨-m, by rw [hm, f_ofInt_neg, vecNeg_smul]⟩

private def torus1Data (K : CharZeroField) : CompactLieData K where
  L := {
    dim := 1
    bracket := fun _ _ => vecZero K 1
    bracket_add_left := fun _ _ _ => (vecZero_add K (vecZero K 1)).symm
    bracket_smul_left := fun c _ _ => (vecSmul_zero K c).symm
    bracket_self := fun _ => rfl
    bracket_antisymm := fun _ _ => by funext _; exact (f_neg_zero K).symm
    jacobi := fun _ _ _ => by rw [vecZero_add, vecZero_add]
  }
  inLattice := fun (v : Vec K 1) => ∃ n : Int, v ⟨0, by decide⟩ = K.ofInt n
  lattice_zero := ⟨0, K.ofInt_zero.symm⟩
  lattice_add := fun _ _ ⟨m, hm⟩ ⟨n, hn⟩ =>
    ⟨m + n, by dsimp only [vecAdd]; rw [hm, hn, K.ofInt_add]⟩
  lattice_neg := fun _ ⟨m, hm⟩ =>
    ⟨-m, by dsimp only [vecNeg]; rw [hm, f_ofInt_neg]⟩

private def torus2Data (K : CharZeroField) : CompactLieData K where
  L := {
    dim := 2
    bracket := fun _ _ => vecZero K 2
    bracket_add_left := fun _ _ _ => (vecZero_add K (vecZero K 2)).symm
    bracket_smul_left := fun c _ _ => (vecSmul_zero K c).symm
    bracket_self := fun _ => rfl
    bracket_antisymm := fun _ _ => by funext _; exact (f_neg_zero K).symm
    jacobi := fun _ _ _ => by rw [vecZero_add, vecZero_add]
  }
  inLattice := fun (v : Vec K 2) =>
    (∃ m : Int, v ⟨0, by decide⟩ = K.ofInt m) ∧ (∃ n : Int, v ⟨1, by decide⟩ = K.ofInt n)
  lattice_zero := ⟨⟨0, K.ofInt_zero.symm⟩, ⟨0, K.ofInt_zero.symm⟩⟩
  lattice_add := fun _ _ ⟨⟨m1, hm1⟩, ⟨n1, hn1⟩⟩ ⟨⟨m2, hm2⟩, ⟨n2, hn2⟩⟩ =>
    ⟨⟨m1 + m2, by dsimp only [vecAdd]; rw [hm1, hm2, K.ofInt_add]⟩,
     ⟨n1 + n2, by dsimp only [vecAdd]; rw [hn1, hn2, K.ofInt_add]⟩⟩
  lattice_neg := fun _ ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ =>
    ⟨⟨-m, by dsimp only [vecNeg]; rw [hm, f_ofInt_neg]⟩,
     ⟨-n, by dsimp only [vecNeg]; rw [hn, f_ofInt_neg]⟩⟩

private theorem u2Bracket_add_left (K : CharZeroField) (X Y Z : Vec K 4) :
    u2Bracket K (vecAdd K X Y) Z = vecAdd K (u2Bracket K X Z) (u2Bracket K Y Z) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ =>
      simp only [u2Bracket, vecAdd]
      rw [f_add_mul, f_add_mul, f_neg_add, f_add_add_add_comm]
  | 3, _ =>
      simp only [u2Bracket, vecAdd]
      exact (K.zero_add K.zero).symm

private theorem u2Bracket_smul_left (K : CharZeroField) (c : K.carrier) (X Y : Vec K 4) :
    u2Bracket K (vecSmul K c X) Y = vecSmul K c (u2Bracket K X Y) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ =>
      simp only [u2Bracket, vecSmul]
      rw [K.mul_add, K.mul_assoc, K.mul_assoc, f_mul_neg]
  | 3, _ =>
      simp only [u2Bracket, vecSmul]
      exact (f_mul_zero K c).symm

private theorem u2Bracket_self (K : CharZeroField) (X : Vec K 4) :
    u2Bracket K X X = vecZero K 4 := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ =>
      simp only [u2Bracket, vecZero]
      rw [K.mul_comm (X _) (X _), f_add_neg_cancel]
  | 3, _ => rfl

private theorem u2Bracket_antisymm (K : CharZeroField) (X Y : Vec K 4) :
    u2Bracket K Y X = vecNeg K (u2Bracket K X Y) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ =>
      simp only [u2Bracket, vecNeg]
      rw [f_neg_add, f_neg_neg, K.add_comm, K.mul_comm (Y _), K.mul_comm (Y _)]
  | 3, _ =>
      simp only [u2Bracket, vecNeg]
      exact (f_neg_zero K).symm

private theorem u2Bracket_jacobi (K : CharZeroField) (X Y Z : Vec K 4) :
    vecAdd K (vecAdd K (u2Bracket K X (u2Bracket K Y Z))
                       (u2Bracket K Y (u2Bracket K Z X)))
      (u2Bracket K Z (u2Bracket K X Y)) = vecZero K 4 := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ =>
      exact cross_jacobi_coord K
        (X ⟨0, by decide⟩) (X ⟨1, by decide⟩) (X ⟨2, by decide⟩)
        (Y ⟨0, by decide⟩) (Y ⟨1, by decide⟩) (Y ⟨2, by decide⟩)
        (Z ⟨0, by decide⟩) (Z ⟨1, by decide⟩) (Z ⟨2, by decide⟩)
  | 1, _ =>
      exact cross_jacobi_coord K
        (X ⟨1, by decide⟩) (X ⟨2, by decide⟩) (X ⟨0, by decide⟩)
        (Y ⟨1, by decide⟩) (Y ⟨2, by decide⟩) (Y ⟨0, by decide⟩)
        (Z ⟨1, by decide⟩) (Z ⟨2, by decide⟩) (Z ⟨0, by decide⟩)
  | 2, _ =>
      exact cross_jacobi_coord K
        (X ⟨2, by decide⟩) (X ⟨0, by decide⟩) (X ⟨1, by decide⟩)
        (Y ⟨2, by decide⟩) (Y ⟨0, by decide⟩) (Y ⟨1, by decide⟩)
        (Z ⟨2, by decide⟩) (Z ⟨0, by decide⟩) (Z ⟨1, by decide⟩)
  | 3, _ =>
      simp only [u2Bracket, vecAdd, vecZero]
      rw [K.zero_add, K.zero_add]

private def u2Data (K : CharZeroField) : CompactLieData K where
  L := {
    dim := 4
    bracket := u2Bracket K
    bracket_add_left := u2Bracket_add_left K
    bracket_smul_left := u2Bracket_smul_left K
    bracket_self := u2Bracket_self K
    bracket_antisymm := u2Bracket_antisymm K
    jacobi := u2Bracket_jacobi K
  }
  inLattice := fun v =>
    ∃ m n : Int,
      v = vecAdd K
        (vecSmul K (K.ofInt m) (stdBasis K (n := 4) ⟨2, by decide⟩))
        (vecSmul K (K.ofInt n) (stdBasis K (n := 4) ⟨3, by decide⟩))
  lattice_zero := ⟨0, 0, by rw [K.ofInt_zero, vecZero_smul, vecZero_smul, vecZero_add]⟩
  lattice_add := fun _ _ ⟨m1, n1, hu⟩ ⟨m2, n2, hv⟩ =>
    ⟨m1 + m2, n1 + n2, by
      rw [hu, hv, K.ofInt_add, K.ofInt_add, vecAdd_smul, vecAdd_smul]
      funext i; exact (f_add_add_add_comm K _ _ _ _).symm⟩
  lattice_neg := fun _ ⟨m, n, hu⟩ =>
    ⟨-m, -n, by rw [hu, f_ofInt_neg, f_ofInt_neg, vecNeg_smul, vecNeg_smul, vecNeg_add]⟩

private def torus1ToSu2 (K : CharZeroField) : CompactLieHom (torus1Data K) (su2Data K) where
  toFun := fun (v : Vec K 1) => vecSmul K (v ⟨0, by decide⟩) (stdBasis K (n := 3) ⟨2, by decide⟩)
  map_add := fun (X Y : Vec K 1) => by
    dsimp only [vecAdd]
    exact vecAdd_smul K (X ⟨0, by decide⟩) (Y ⟨0, by decide⟩) _
  map_smul := fun c X => by
    funext i
    dsimp only [vecSmul]
    exact K.mul_assoc c _ _
  map_bracket := fun X Y => by
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ =>
        simp [torus1Data, su2Data, su2Bracket, vecSmul, stdBasis, vecZero,
              f_mul_zero, f_zero_mul, f_neg_zero, K.zero_add]
  map_lattice := fun (v : Vec K 1) ⟨n, hn⟩ => ⟨n, congrArg (fun c => vecSmul K c (stdBasis K (n := 3) ⟨2, by decide⟩)) hn⟩

private def su2ToU2 (K : CharZeroField) : CompactLieHom (su2Data K) (u2Data K) where
  toFun := fun (X : Vec K 3) i =>
    match i.val with
    | 0 => X ⟨0, by decide⟩
    | 1 => X ⟨1, by decide⟩
    | 2 => X ⟨2, by decide⟩
    | _ => K.zero
  map_add := fun X Y => by
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ => rfl
    | 3, _ => exact (K.zero_add K.zero).symm
  map_smul := fun c X => by
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ => rfl
    | 3, _ => exact (f_mul_zero K c).symm
  map_bracket := fun X Y => by
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  map_lattice := fun (h : Vec K 3) ⟨m, hm⟩ => by
    refine ⟨m, 0, ?_⟩
    show (fun i : Fin 4 => _) = _
    funext ⟨i, hi⟩
    rw [hm]
    match i, hi with
    | 0, _ | 1, _ | 2, _ =>
        simp [vecAdd, vecSmul, stdBasis, K.ofInt_zero, f_zero_mul, f_add_zero]
    | 3, _ =>
        simp [vecAdd, vecSmul, stdBasis, K.ofInt_zero, f_zero_mul, f_mul_zero, K.zero_add]

private def torus2ToU2 (K : CharZeroField) : CompactLieHom (torus2Data K) (u2Data K) where
  toFun := fun (X : Vec K 2) i =>
    match i.val with
    | 2 => X ⟨0, by decide⟩
    | 3 => X ⟨1, by decide⟩
    | _ => K.zero
  map_add := fun X Y => by
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ => exact (K.zero_add K.zero).symm
    | 2, _ | 3, _ => rfl
  map_smul := fun c X => by
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ => exact (f_mul_zero K c).symm
    | 2, _ | 3, _ => rfl
  map_bracket := fun X Y => by
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ =>
        simp [torus2Data, u2Data, u2Bracket, vecZero, f_zero_mul, f_mul_zero, f_neg_zero, K.zero_add]
    | 3, _ => rfl
  map_lattice := fun (v : Vec K 2) ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ => by
    refine ⟨m, n, ?_⟩
    show (fun i : Fin 4 => _) = _
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ =>
        simp [vecAdd, vecSmul, stdBasis, f_mul_zero, K.zero_add]
    | 2, _ =>
        simp [vecAdd, vecSmul, stdBasis, f_mul_one, f_mul_zero, f_add_zero]
        exact hm
    | 3, _ =>
        simp [vecAdd, vecSmul, stdBasis, f_mul_one, f_mul_zero, K.zero_add]
        exact hn

/-! ## Section 6: Basis Expansions and Classifications of `DiffH3` -/

private theorem vec3_decomp (K : CharZeroField) (X : Vec K 3) :
    X = vecAdd K
      (vecAdd K (vecSmul K (X ⟨0, by decide⟩) (stdBasis K (n := 3) ⟨0, by decide⟩))
                (vecSmul K (X ⟨1, by decide⟩) (stdBasis K (n := 3) ⟨1, by decide⟩)))
      (vecSmul K (X ⟨2, by decide⟩) (stdBasis K (n := 3) ⟨2, by decide⟩)) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ =>
      simp [vecAdd, vecSmul, stdBasis, f_mul_one, f_mul_zero, K.zero_add, f_add_zero]

private theorem vec4_decomp (K : CharZeroField) (X : Vec K 4) :
    X = vecAdd K
      (vecAdd K
        (vecAdd K (vecSmul K (X ⟨0, by decide⟩) (stdBasis K (n := 4) ⟨0, by decide⟩))
                  (vecSmul K (X ⟨1, by decide⟩) (stdBasis K (n := 4) ⟨1, by decide⟩)))
        (vecSmul K (X ⟨2, by decide⟩) (stdBasis K (n := 4) ⟨2, by decide⟩)))
      (vecSmul K (X ⟨3, by decide⟩) (stdBasis K (n := 4) ⟨3, by decide⟩)) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp [vecAdd, vecSmul, stdBasis, f_mul_one, f_mul_zero, K.zero_add, f_add_zero]

private theorem su2_basis_brackets (K : CharZeroField) :
    su2Bracket K (stdBasis K (n := 3) ⟨0, by decide⟩) (stdBasis K (n := 3) ⟨1, by decide⟩) =
      stdBasis K (n := 3) ⟨2, by decide⟩ ∧
    su2Bracket K (stdBasis K (n := 3) ⟨1, by decide⟩) (stdBasis K (n := 3) ⟨2, by decide⟩) =
      stdBasis K (n := 3) ⟨0, by decide⟩ ∧
    su2Bracket K (stdBasis K (n := 3) ⟨2, by decide⟩) (stdBasis K (n := 3) ⟨0, by decide⟩) =
      stdBasis K (n := 3) ⟨1, by decide⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ =>
        simp [su2Bracket, stdBasis, f_mul_one, f_mul_zero, f_neg_zero,
              K.zero_add, f_add_zero])

private theorem su2_isSemisimple (K : CharZeroField) : IsSemisimple (su2Data K).L := by
  intro X
  rcases su2_basis_brackets K with ⟨h01, h12, h20⟩
  have he0 : InDerived (su2Data K).L (stdBasis K (n := 3) ⟨0, by decide⟩) := by
    rw [← h12]; exact InDerived.bracket _ _
  have he1 : InDerived (su2Data K).L (stdBasis K (n := 3) ⟨1, by decide⟩) := by
    rw [← h20]; exact InDerived.bracket _ _
  have he2 : InDerived (su2Data K).L (stdBasis K (n := 3) ⟨2, by decide⟩) := by
    rw [← h01]; exact InDerived.bracket _ _
  rw [vec3_decomp K X]
  exact InDerived.add
    (InDerived.add (InDerived.smul _ he0) (InDerived.smul _ he1))
    (InDerived.smul _ he2)

private theorem u2_basis_brackets (K : CharZeroField) :
    u2Bracket K (stdBasis K (n := 4) ⟨0, by decide⟩) (stdBasis K (n := 4) ⟨1, by decide⟩) =
      stdBasis K (n := 4) ⟨2, by decide⟩ ∧
    u2Bracket K (stdBasis K (n := 4) ⟨1, by decide⟩) (stdBasis K (n := 4) ⟨2, by decide⟩) =
      stdBasis K (n := 4) ⟨0, by decide⟩ ∧
    u2Bracket K (stdBasis K (n := 4) ⟨2, by decide⟩) (stdBasis K (n := 4) ⟨0, by decide⟩) =
      stdBasis K (n := 4) ⟨1, by decide⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp [u2Bracket, stdBasis, f_mul_one, f_mul_zero, f_neg_zero,
              K.zero_add, f_add_zero])

private theorem u2_inDerived_coord3_zero (K : CharZeroField) {u : Vec K (u2Data K).L.dim}
    (hu : InDerived (u2Data K).L u) :
    u (⟨3, by decide⟩ : Fin 4) = K.zero := by
  induction hu with
  | zero => rfl
  | bracket _ _ => rfl
  | add _ _ ih1 ih2 => dsimp only [vecAdd]; rw [ih1, ih2, K.zero_add]
  | smul c _ ih => dsimp only [vecSmul]; rw [ih, f_mul_zero]

private theorem u2_not_semisimple (K : CharZeroField) : ¬ IsSemisimple (u2Data K).L := by
  intro hss
  have h := u2_inDerived_coord3_zero K (hss (stdBasis K (n := 4) ⟨3, by decide⟩))
  exact f_one_ne_zero K h

private theorem u2_not_abelian (K : CharZeroField) : ¬ IsAbelian (u2Data K).L := by
  intro hab
  have h := hab (stdBasis K (n := 4) ⟨0, by decide⟩) (stdBasis K (n := 4) ⟨1, by decide⟩)
  have h01 := (u2_basis_brackets K).1
  change u2Bracket K (stdBasis K (n := 4) ⟨0, by decide⟩)
    (stdBasis K (n := 4) ⟨1, by decide⟩) = vecZero K 4 at h
  rw [h01] at h
  exact f_one_ne_zero K (congrFun h ⟨2, by decide⟩)

private theorem u2_e3_inCenter (K : CharZeroField) :
    InCenter (u2Data K).L (stdBasis K (n := 4) ⟨3, by decide⟩) := by
  intro X
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ =>
      simp [u2Data, u2Bracket, stdBasis, vecZero, f_mul_zero, f_neg_zero, K.zero_add]
  | 3, _ => rfl

/-- Standard `Ad`-invariant dot-product form on `su(2)` scaled by `c`. -/
private def su2InvForm (K : CharZeroField) (c : K.carrier) : InvSymForm (su2Data K).L where
  toSym := {
    eval := fun (X Y : Vec K 3) =>
      K.mul c (K.add (K.add (K.mul (X ⟨0, by decide⟩) (Y ⟨0, by decide⟩))
                            (K.mul (X ⟨1, by decide⟩) (Y ⟨1, by decide⟩)))
                     (K.mul (X ⟨2, by decide⟩) (Y ⟨2, by decide⟩)))
    add_left := fun (X Y Z : Vec K 3) => by
      dsimp only [vecAdd]
      rw [f_add_mul, f_add_mul, f_add_mul]
      have hmid := f_add_add_add_comm K
        (K.mul (X ⟨0, by decide⟩) (Z ⟨0, by decide⟩))
        (K.mul (Y ⟨0, by decide⟩) (Z ⟨0, by decide⟩))
        (K.mul (X ⟨1, by decide⟩) (Z ⟨1, by decide⟩))
        (K.mul (Y ⟨1, by decide⟩) (Z ⟨1, by decide⟩))
      rw [hmid, f_add_add_add_comm, K.mul_add]
    smul_left := fun s X Y => by
      dsimp only [vecSmul]
      rw [K.mul_assoc, K.mul_assoc, K.mul_assoc, ← K.mul_add, ← K.mul_add,
          ← K.mul_assoc, K.mul_comm c s, K.mul_assoc]
    symm := fun (X Y : Vec K 3) => by
      rw [K.mul_comm (X ⟨0, by decide⟩), K.mul_comm (X ⟨1, by decide⟩),
          K.mul_comm (X ⟨2, by decide⟩)]
  }
  ad_inv := fun (X Y Z : Vec K 3) => by
    simp only [su2Data, su2Bracket]
    rw [← K.mul_add]
    have hdot :
        K.add
          (K.add (K.add
            (K.mul (K.add (K.mul (X ⟨1, by decide⟩) (Y ⟨2, by decide⟩))
                          (K.neg (K.mul (X ⟨2, by decide⟩) (Y ⟨1, by decide⟩)))) (Z ⟨0, by decide⟩))
            (K.mul (K.add (K.mul (X ⟨2, by decide⟩) (Y ⟨0, by decide⟩))
                          (K.neg (K.mul (X ⟨0, by decide⟩) (Y ⟨2, by decide⟩)))) (Z ⟨1, by decide⟩)))
            (K.mul (K.add (K.mul (X ⟨0, by decide⟩) (Y ⟨1, by decide⟩))
                          (K.neg (K.mul (X ⟨1, by decide⟩) (Y ⟨0, by decide⟩)))) (Z ⟨2, by decide⟩)))
          (K.add (K.add
            (K.mul (Y ⟨0, by decide⟩) (K.add (K.mul (X ⟨1, by decide⟩) (Z ⟨2, by decide⟩))
                                             (K.neg (K.mul (X ⟨2, by decide⟩) (Z ⟨1, by decide⟩)))))
            (K.mul (Y ⟨1, by decide⟩) (K.add (K.mul (X ⟨2, by decide⟩) (Z ⟨0, by decide⟩))
                                             (K.neg (K.mul (X ⟨0, by decide⟩) (Z ⟨2, by decide⟩))))))
            (K.mul (Y ⟨2, by decide⟩) (K.add (K.mul (X ⟨0, by decide⟩) (Z ⟨1, by decide⟩))
                                             (K.neg (K.mul (X ⟨1, by decide⟩) (Z ⟨0, by decide⟩))))))
        = K.zero := by
      let a0 := K.mul (K.mul (X ⟨1, by decide⟩) (Y ⟨2, by decide⟩)) (Z ⟨0, by decide⟩)
      let b0 := K.mul (K.mul (X ⟨2, by decide⟩) (Y ⟨1, by decide⟩)) (Z ⟨0, by decide⟩)
      let a1 := K.mul (K.mul (X ⟨2, by decide⟩) (Y ⟨0, by decide⟩)) (Z ⟨1, by decide⟩)
      let b1 := K.mul (K.mul (X ⟨0, by decide⟩) (Y ⟨2, by decide⟩)) (Z ⟨1, by decide⟩)
      let a2 := K.mul (K.mul (X ⟨0, by decide⟩) (Y ⟨1, by decide⟩)) (Z ⟨2, by decide⟩)
      let b2 := K.mul (K.mul (X ⟨1, by decide⟩) (Y ⟨0, by decide⟩)) (Z ⟨2, by decide⟩)
      have l1 : K.mul (K.add (K.mul (X ⟨1, by decide⟩) (Y ⟨2, by decide⟩))
                             (K.neg (K.mul (X ⟨2, by decide⟩) (Y ⟨1, by decide⟩)))) (Z ⟨0, by decide⟩) =
          K.add a0 (K.neg b0) := by rw [f_add_mul, f_neg_mul]
      have l2 : K.mul (K.add (K.mul (X ⟨2, by decide⟩) (Y ⟨0, by decide⟩))
                             (K.neg (K.mul (X ⟨0, by decide⟩) (Y ⟨2, by decide⟩)))) (Z ⟨1, by decide⟩) =
          K.add a1 (K.neg b1) := by rw [f_add_mul, f_neg_mul]
      have l3 : K.mul (K.add (K.mul (X ⟨0, by decide⟩) (Y ⟨1, by decide⟩))
                             (K.neg (K.mul (X ⟨1, by decide⟩) (Y ⟨0, by decide⟩)))) (Z ⟨2, by decide⟩) =
          K.add a2 (K.neg b2) := by rw [f_add_mul, f_neg_mul]
      have r1 : K.mul (Y ⟨0, by decide⟩) (K.add (K.mul (X ⟨1, by decide⟩) (Z ⟨2, by decide⟩))
                                                (K.neg (K.mul (X ⟨2, by decide⟩) (Z ⟨1, by decide⟩)))) =
          K.add b2 (K.neg a1) := by
        rw [K.mul_add, f_mul_neg]
        have p1 : K.mul (Y ⟨0, by decide⟩) (K.mul (X ⟨1, by decide⟩) (Z ⟨2, by decide⟩)) = b2 := by
          dsimp only [b2]; rw [← K.mul_assoc, K.mul_comm (Y ⟨0, by decide⟩)]
        have p2 : K.mul (Y ⟨0, by decide⟩) (K.mul (X ⟨2, by decide⟩) (Z ⟨1, by decide⟩)) = a1 := by
          dsimp only [a1]; rw [← K.mul_assoc, K.mul_comm (Y ⟨0, by decide⟩)]
        rw [p1, p2]
      have r2 : K.mul (Y ⟨1, by decide⟩) (K.add (K.mul (X ⟨2, by decide⟩) (Z ⟨0, by decide⟩))
                                                (K.neg (K.mul (X ⟨0, by decide⟩) (Z ⟨2, by decide⟩)))) =
          K.add b0 (K.neg a2) := by
        rw [K.mul_add, f_mul_neg]
        have p1 : K.mul (Y ⟨1, by decide⟩) (K.mul (X ⟨2, by decide⟩) (Z ⟨0, by decide⟩)) = b0 := by
          dsimp only [b0]; rw [← K.mul_assoc, K.mul_comm (Y ⟨1, by decide⟩)]
        have p2 : K.mul (Y ⟨1, by decide⟩) (K.mul (X ⟨0, by decide⟩) (Z ⟨2, by decide⟩)) = a2 := by
          dsimp only [a2]; rw [← K.mul_assoc, K.mul_comm (Y ⟨1, by decide⟩)]
        rw [p1, p2]
      have r3 : K.mul (Y ⟨2, by decide⟩) (K.add (K.mul (X ⟨0, by decide⟩) (Z ⟨1, by decide⟩))
                                                (K.neg (K.mul (X ⟨1, by decide⟩) (Z ⟨0, by decide⟩)))) =
          K.add b1 (K.neg a0) := by
        rw [K.mul_add, f_mul_neg]
        have p1 : K.mul (Y ⟨2, by decide⟩) (K.mul (X ⟨0, by decide⟩) (Z ⟨1, by decide⟩)) = b1 := by
          dsimp only [b1]; rw [← K.mul_assoc, K.mul_comm (Y ⟨2, by decide⟩)]
        have p2 : K.mul (Y ⟨2, by decide⟩) (K.mul (X ⟨1, by decide⟩) (Z ⟨0, by decide⟩)) = a0 := by
          dsimp only [a0]; rw [← K.mul_assoc, K.mul_comm (Y ⟨2, by decide⟩)]
        rw [p1, p2]
      rw [l1, l2, l3, r1, r2, r3]
      have hpair : ∀ u v : K.carrier, K.add (K.add u (K.neg v)) (K.add v (K.neg u)) = K.zero := by
        intro u v
        rw [K.add_assoc u (K.neg v), ← K.add_assoc (K.neg v) v, K.neg_add_cancel,
            K.zero_add, f_add_neg_cancel]
      have h1 : K.add (K.add (K.add a0 (K.neg b0)) (K.add a1 (K.neg b1))) (K.add a2 (K.neg b2)) =
          K.add (K.add (K.add a0 (K.neg b0)) (K.add a2 (K.neg b2))) (K.add a1 (K.neg b1)) := by
        rw [K.add_assoc, K.add_comm (K.add a1 (K.neg b1)), ← K.add_assoc]
      have h2 : K.add (K.add (K.add b2 (K.neg a1)) (K.add b0 (K.neg a2))) (K.add b1 (K.neg a0)) =
          K.add (K.add (K.add b0 (K.neg a2)) (K.add b2 (K.neg a1))) (K.add b1 (K.neg a0)) := by
        rw [K.add_comm (K.add b2 (K.neg a1))]
      rw [h1, h2, f_add_add_add_comm]
      have pA : K.add (K.add (K.add a0 (K.neg b0)) (K.add a2 (K.neg b2)))
                      (K.add (K.add b0 (K.neg a2)) (K.add b2 (K.neg a1))) =
          K.add a0 (K.neg a1) := by
        rw [f_add_add_add_comm,
            K.add_assoc a0 (K.neg b0), ← K.add_assoc (K.neg b0) b0, K.neg_add_cancel, K.zero_add,
            K.add_assoc a2 (K.neg b2), ← K.add_assoc (K.neg b2) b2, K.neg_add_cancel, K.zero_add,
            K.add_assoc a0 (K.neg a2), ← K.add_assoc (K.neg a2) a2, K.neg_add_cancel, K.zero_add]
      have pB : K.add (K.add a1 (K.neg b1)) (K.add b1 (K.neg a0)) = K.add a1 (K.neg a0) := by
        rw [K.add_assoc a1 (K.neg b1), ← K.add_assoc (K.neg b1) b1, K.neg_add_cancel, K.zero_add]
      rw [pA, pB, hpair]
    rw [hdot, f_mul_zero]

private def eSu2Fun (K : CharZeroField) (k : Int) : DiffH3 (su2Data K) where
  toInv := su2InvForm K (K.ofInt (2 * k))
  integral_on_derived := fun _ ⟨n, hn⟩ _ => by
    refine ⟨k * (n * n), ?_⟩
    rw [hn]
    simp [su2InvForm, vecSmul, stdBasis, f_mul_one, f_mul_zero, K.zero_add]
    rw [← K.ofInt_mul, ← K.ofInt_mul, Int.mul_assoc]

private theorem su2_invSym_classify (K : CharZeroField) (B : InvSymForm (su2Data K).L) :
    B = su2InvForm K
      (B.toSym.eval (stdBasis K (n := 3) ⟨0, by decide⟩) (stdBasis K (n := 3) ⟨0, by decide⟩)) := by
  let e0 : Vec K (su2Data K).L.dim := stdBasis K (n := 3) ⟨0, by decide⟩
  let e1 : Vec K (su2Data K).L.dim := stdBasis K (n := 3) ⟨1, by decide⟩
  let e2 : Vec K (su2Data K).L.dim := stdBasis K (n := 3) ⟨2, by decide⟩
  rcases su2_basis_brackets K with ⟨h01, h12, h20⟩
  have b01 : B.toSym.eval e0 e1 = K.zero := by
    have h' := B.ad_inv e1 e2 e1
    change K.add (B.toSym.eval (su2Bracket K e1 e2) e1) (B.toSym.eval e2 (su2Bracket K e1 e1)) = K.zero at h'
    have hz : B.toSym.eval e2 (vecZero K 3) = K.zero := sym_zero_right B.toSym e2
    rw [h12, su2Bracket_self, hz, f_add_zero] at h'
    exact h'
  have b12 : B.toSym.eval e1 e2 = K.zero := by
    have h' := B.ad_inv e2 e0 e2
    change K.add (B.toSym.eval (su2Bracket K e2 e0) e2) (B.toSym.eval e0 (su2Bracket K e2 e2)) = K.zero at h'
    have hz : B.toSym.eval e0 (vecZero K 3) = K.zero := sym_zero_right B.toSym e0
    rw [h20, su2Bracket_self, hz, f_add_zero] at h'
    exact h'
  have b20 : B.toSym.eval e2 e0 = K.zero := by
    have h' := B.ad_inv e0 e1 e0
    change K.add (B.toSym.eval (su2Bracket K e0 e1) e0) (B.toSym.eval e1 (su2Bracket K e0 e0)) = K.zero at h'
    have hz : B.toSym.eval e1 (vecZero K 3) = K.zero := sym_zero_right B.toSym e1
    rw [h01, su2Bracket_self, hz, f_add_zero] at h'
    exact h'
  have b10 : B.toSym.eval e1 e0 = K.zero := by rw [B.toSym.symm]; exact b01
  have b21 : B.toSym.eval e2 e1 = K.zero := by rw [B.toSym.symm]; exact b12
  have b02 : B.toSym.eval e0 e2 = K.zero := by rw [B.toSym.symm]; exact b20
  have eq20 : B.toSym.eval e0 e0 = B.toSym.eval e2 e2 := by
    have h := invSym_cyclic B e1 e2 e0
    change B.toSym.eval (su2Bracket K e1 e2) e0 = B.toSym.eval e1 (su2Bracket K e2 e0) at h
    have h' := invSym_cyclic B e2 e0 e1
    change B.toSym.eval (su2Bracket K e2 e0) e1 = B.toSym.eval e2 (su2Bracket K e0 e1) at h'
    rw [h12, h20] at h
    rw [h20, h01] at h'
    exact Eq.trans h h'
  have eq10 : B.toSym.eval e1 e1 = B.toSym.eval e0 e0 := by
    have h := invSym_cyclic B e1 e2 e0
    change B.toSym.eval (su2Bracket K e1 e2) e0 = B.toSym.eval e1 (su2Bracket K e2 e0) at h
    rw [h12, h20] at h
    exact h.symm
  apply invSymForm_ext
  refine fun (X Y : Vec K 3) => ?_
  have hX : (X : Vec K (su2Data K).L.dim) =
      vecAdd K (vecAdd K (vecSmul K (X ⟨0, by decide⟩) e0) (vecSmul K (X ⟨1, by decide⟩) e1))
               (vecSmul K (X ⟨2, by decide⟩) e2) := vec3_decomp K X
  have hY : (Y : Vec K (su2Data K).L.dim) =
      vecAdd K (vecAdd K (vecSmul K (Y ⟨0, by decide⟩) e0) (vecSmul K (Y ⟨1, by decide⟩) e1))
               (vecSmul K (Y ⟨2, by decide⟩) e2) := vec3_decomp K Y
  conv => lhs; rw [hX, hY]
  simp only [B.toSym.add_left, sym_add_right, B.toSym.smul_left, sym_smul_right]
  rw [b01, b02, b10, b12, b20, b21, eq10, ← eq20]
  simp only [f_mul_zero, f_add_zero, K.zero_add]
  dsimp only [su2InvForm]
  rw [K.mul_add, K.mul_add]
  have t0 : K.mul (X ⟨0, by decide⟩) (K.mul (Y ⟨0, by decide⟩) (B.toSym.eval e0 e0)) =
      K.mul (B.toSym.eval e0 e0) (K.mul (X ⟨0, by decide⟩) (Y ⟨0, by decide⟩)) := by
    rw [K.mul_comm (B.toSym.eval e0 e0), K.mul_assoc]
  have t1 : K.mul (X ⟨1, by decide⟩) (K.mul (Y ⟨1, by decide⟩) (B.toSym.eval e0 e0)) =
      K.mul (B.toSym.eval e0 e0) (K.mul (X ⟨1, by decide⟩) (Y ⟨1, by decide⟩)) := by
    rw [K.mul_comm (B.toSym.eval e0 e0), K.mul_assoc]
  have t2 : K.mul (X ⟨2, by decide⟩) (K.mul (Y ⟨2, by decide⟩) (B.toSym.eval e0 e0)) =
      K.mul (B.toSym.eval e0 e0) (K.mul (X ⟨2, by decide⟩) (Y ⟨2, by decide⟩)) := by
    rw [K.mul_comm (B.toSym.eval e0 e0), K.mul_assoc]
  rw [t0, t1, t2]

private def eT1Fun (K : CharZeroField) (a : K.carrier) : DiffH3 (torus1Data K) where
  toInv := {
    toSym := {
      eval := fun (X Y : Vec K 1) => K.mul a (K.mul (X ⟨0, by decide⟩) (Y ⟨0, by decide⟩))
      add_left := fun X Y Z => by
        dsimp only [vecAdd]
        rw [f_add_mul, K.mul_add]
      smul_left := fun s X Y => by
        dsimp only [vecSmul]
        rw [K.mul_assoc, ← K.mul_assoc a s, K.mul_comm a s, K.mul_assoc]
      symm := fun (X Y : Vec K 1) => by rw [K.mul_comm (X ⟨0, by decide⟩)]
    }
    ad_inv := fun _ _ _ => by
      dsimp only [torus1Data, vecZero]
      simp only [f_zero_mul, f_mul_zero, K.zero_add]
  }
  integral_on_derived := fun h _ hd => by
    have hz : h = vecZero K 1 := inDerived_of_abelian (fun _ _ => rfl) hd
    refine ⟨0, ?_⟩
    dsimp only
    rw [hz]
    change K.mul a (K.mul K.zero K.zero) = K.ofInt 0
    rw [K.ofInt_zero, f_zero_mul, f_mul_zero]

private def u2InvForm (K : CharZeroField) (a c : K.carrier) : InvSymForm (u2Data K).L where
  toSym := {
    eval := fun (X Y : Vec K 4) =>
      K.add
        ((su2InvForm K a).toSym.eval
          (fun (i : Fin 3) => X ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩)
          (fun (i : Fin 3) => Y ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩))
        (K.mul c (K.mul (X ⟨3, by decide⟩) (Y ⟨3, by decide⟩)))
    add_left := fun (X Y Z : Vec K 4) => by
      have h3 := (su2InvForm K a).toSym.add_left
        (fun (i : Fin 3) => X ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩)
        (fun (i : Fin 3) => Y ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩)
        (fun (i : Fin 3) => Z ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩)
      change K.add
        ((su2InvForm K a).toSym.eval
          (vecAdd K (fun (i : Fin 3) => X ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩)
                    (fun (i : Fin 3) => Y ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩))
          (fun (i : Fin 3) => Z ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩))
        (K.mul c (K.mul (K.add (X ⟨3, by decide⟩) (Y ⟨3, by decide⟩)) (Z ⟨3, by decide⟩))) = _
      rw [h3, f_add_mul, K.mul_add, f_add_add_add_comm]
    smul_left := fun s (X Y : Vec K 4) => by
      have h3 := (su2InvForm K a).toSym.smul_left s
        (fun (i : Fin 3) => X ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩)
        (fun (i : Fin 3) => Y ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩)
      change K.add
        ((su2InvForm K a).toSym.eval
          (vecSmul K s (fun (i : Fin 3) => X ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩))
          (fun (i : Fin 3) => Y ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩))
        (K.mul c (K.mul (K.mul s (X ⟨3, by decide⟩)) (Y ⟨3, by decide⟩))) = _
      rw [h3, K.mul_add, K.mul_assoc, ← K.mul_assoc c s, K.mul_comm c s, K.mul_assoc]
    symm := fun (X Y : Vec K 4) => by
      have h3 := (su2InvForm K a).toSym.symm
        (fun (i : Fin 3) => X ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩)
        (fun (i : Fin 3) => Y ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩)
      rw [h3, K.mul_comm (X ⟨3, by decide⟩)]
  }
  ad_inv := fun (X Y Z : Vec K 4) => by
    dsimp only
    have h3 := (su2InvForm K a).ad_inv
      (fun (i : Fin 3) => X ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩)
      (fun (i : Fin 3) => Y ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩)
      (fun (i : Fin 3) => Z ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩)
    have hb1 : (fun i : Fin 3 => (u2Data K).L.bracket X Y (⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩ : Fin 4)) =
        (su2Data K).L.bracket
          (fun (i : Fin 3) => X ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩)
          (fun (i : Fin 3) => Y ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩) := by
      funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ => rfl
    have hb2 : (fun i : Fin 3 => (u2Data K).L.bracket X Z (⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩ : Fin 4)) =
        (su2Data K).L.bracket
          (fun (i : Fin 3) => X ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩)
          (fun (i : Fin 3) => Z ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩) := by
      funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ => rfl
    have hz1 : (u2Data K).L.bracket X Y (⟨3, by decide⟩ : Fin 4) = K.zero := rfl
    have hz2 : (u2Data K).L.bracket X Z (⟨3, by decide⟩ : Fin 4) = K.zero := rfl
    rw [hb1, hb2, hz1, hz2]
    simp only [f_zero_mul, f_mul_zero, f_add_zero]
    exact h3

private def eU2Fun (K : CharZeroField) (p : Int × K.carrier) : DiffH3 (u2Data K) where
  toInv := u2InvForm K (K.ofInt (2 * p.1)) p.2
  integral_on_derived := fun (h : Vec K 4) ⟨m, _, hmn⟩ hd => by
    have h3zero := u2_inDerived_coord3_zero K hd
    refine ⟨p.1 * (m * m), ?_⟩
    have hm2 : h ⟨2, by decide⟩ = K.ofInt m := by
      rw [hmn]
      simp [vecAdd, vecSmul, stdBasis, f_mul_one, f_mul_zero, f_add_zero]
    have hm0 : h ⟨0, by decide⟩ = K.zero := by
      rw [hmn]
      simp [vecAdd, vecSmul, stdBasis, f_mul_zero, K.zero_add]
    have hm1 : h ⟨1, by decide⟩ = K.zero := by
      rw [hmn]
      simp [vecAdd, vecSmul, stdBasis, f_mul_zero, K.zero_add]
    dsimp only [u2InvForm, su2InvForm]
    rw [hm0, hm1, hm2, h3zero]
    simp only [f_mul_zero, K.zero_add, f_add_zero]
    rw [← K.ofInt_mul, ← K.ofInt_mul, Int.mul_assoc]

private theorem u2_invSym_classify (K : CharZeroField) (B : InvSymForm (u2Data K).L) :
    B = u2InvForm K
      (B.toSym.eval (stdBasis K (n := 4) ⟨0, by decide⟩) (stdBasis K (n := 4) ⟨0, by decide⟩))
      (B.toSym.eval (stdBasis K (n := 4) ⟨3, by decide⟩) (stdBasis K (n := 4) ⟨3, by decide⟩)) := by
  let e0 : Vec K (u2Data K).L.dim := stdBasis K (n := 4) ⟨0, by decide⟩
  let e1 : Vec K (u2Data K).L.dim := stdBasis K (n := 4) ⟨1, by decide⟩
  let e2 : Vec K (u2Data K).L.dim := stdBasis K (n := 4) ⟨2, by decide⟩
  let e3 : Vec K (u2Data K).L.dim := stdBasis K (n := 4) ⟨3, by decide⟩
  rcases u2_basis_brackets K with ⟨h01, h12, h20⟩
  have de0 : InDerived (u2Data K).L e0 := by
    change InDerived (u2Data K).L (stdBasis K (n := 4) ⟨0, by decide⟩)
    rw [← h12]; exact InDerived.bracket _ _
  have de1 : InDerived (u2Data K).L e1 := by
    change InDerived (u2Data K).L (stdBasis K (n := 4) ⟨1, by decide⟩)
    rw [← h20]; exact InDerived.bracket _ _
  have de2 : InDerived (u2Data K).L e2 := by
    change InDerived (u2Data K).L (stdBasis K (n := 4) ⟨2, by decide⟩)
    rw [← h01]; exact InDerived.bracket _ _
  have z3 : InCenter (u2Data K).L e3 := u2_e3_inCenter K
  have b03 : B.toSym.eval e0 e3 = K.zero := derived_center_orthog B de0 z3
  have b13 : B.toSym.eval e1 e3 = K.zero := derived_center_orthog B de1 z3
  have b23 : B.toSym.eval e2 e3 = K.zero := derived_center_orthog B de2 z3
  have b30 : B.toSym.eval e3 e0 = K.zero := by rw [B.toSym.symm]; exact b03
  have b31 : B.toSym.eval e3 e1 = K.zero := by rw [B.toSym.symm]; exact b13
  have b32 : B.toSym.eval e3 e2 = K.zero := by rw [B.toSym.symm]; exact b23
  have b01 : B.toSym.eval e0 e1 = K.zero := by
    have h' := B.ad_inv e1 e2 e1
    change K.add (B.toSym.eval (u2Bracket K e1 e2) e1) (B.toSym.eval e2 (u2Bracket K e1 e1)) = K.zero at h'
    have hz : B.toSym.eval e2 (vecZero K 4) = K.zero := sym_zero_right B.toSym e2
    rw [h12, u2Bracket_self, hz, f_add_zero] at h'
    exact h'
  have b12 : B.toSym.eval e1 e2 = K.zero := by
    have h' := B.ad_inv e2 e0 e2
    change K.add (B.toSym.eval (u2Bracket K e2 e0) e2) (B.toSym.eval e0 (u2Bracket K e2 e2)) = K.zero at h'
    have hz : B.toSym.eval e0 (vecZero K 4) = K.zero := sym_zero_right B.toSym e0
    rw [h20, u2Bracket_self, hz, f_add_zero] at h'
    exact h'
  have b20 : B.toSym.eval e2 e0 = K.zero := by
    have h' := B.ad_inv e0 e1 e0
    change K.add (B.toSym.eval (u2Bracket K e0 e1) e0) (B.toSym.eval e1 (u2Bracket K e0 e0)) = K.zero at h'
    have hz : B.toSym.eval e1 (vecZero K 4) = K.zero := sym_zero_right B.toSym e1
    rw [h01, u2Bracket_self, hz, f_add_zero] at h'
    exact h'
  have b10 : B.toSym.eval e1 e0 = K.zero := by rw [B.toSym.symm]; exact b01
  have b21 : B.toSym.eval e2 e1 = K.zero := by rw [B.toSym.symm]; exact b12
  have b02 : B.toSym.eval e0 e2 = K.zero := by rw [B.toSym.symm]; exact b20
  have eq20 : B.toSym.eval e0 e0 = B.toSym.eval e2 e2 := by
    have h := invSym_cyclic B e1 e2 e0
    change B.toSym.eval (u2Bracket K e1 e2) e0 = B.toSym.eval e1 (u2Bracket K e2 e0) at h
    have h' := invSym_cyclic B e2 e0 e1
    change B.toSym.eval (u2Bracket K e2 e0) e1 = B.toSym.eval e2 (u2Bracket K e0 e1) at h'
    rw [h12, h20] at h
    rw [h20, h01] at h'
    exact Eq.trans h h'
  have eq10 : B.toSym.eval e1 e1 = B.toSym.eval e0 e0 := by
    have h := invSym_cyclic B e1 e2 e0
    change B.toSym.eval (u2Bracket K e1 e2) e0 = B.toSym.eval e1 (u2Bracket K e2 e0) at h
    rw [h12, h20] at h
    exact h.symm
  apply invSymForm_ext
  refine fun (X Y : Vec K 4) => ?_
  have hX : (X : Vec K (u2Data K).L.dim) =
      vecAdd K (vecAdd K (vecAdd K (vecSmul K (X ⟨0, by decide⟩) e0) (vecSmul K (X ⟨1, by decide⟩) e1))
                         (vecSmul K (X ⟨2, by decide⟩) e2))
               (vecSmul K (X ⟨3, by decide⟩) e3) := vec4_decomp K X
  have hY : (Y : Vec K (u2Data K).L.dim) =
      vecAdd K (vecAdd K (vecAdd K (vecSmul K (Y ⟨0, by decide⟩) e0) (vecSmul K (Y ⟨1, by decide⟩) e1))
                         (vecSmul K (Y ⟨2, by decide⟩) e2))
               (vecSmul K (Y ⟨3, by decide⟩) e3) := vec4_decomp K Y
  conv => lhs; rw [hX, hY]
  simp only [B.toSym.add_left, sym_add_right, B.toSym.smul_left, sym_smul_right]
  rw [b01, b02, b03, b10, b12, b13, b20, b21, b23, b30, b31, b32, eq10, ← eq20]
  simp only [f_mul_zero, f_add_zero, K.zero_add]
  dsimp only [u2InvForm, su2InvForm]
  rw [K.mul_add, K.mul_add]
  have t0 : K.mul (X ⟨0, by decide⟩) (K.mul (Y ⟨0, by decide⟩) (B.toSym.eval e0 e0)) =
      K.mul (B.toSym.eval e0 e0) (K.mul (X ⟨0, by decide⟩) (Y ⟨0, by decide⟩)) := by
    rw [K.mul_comm (B.toSym.eval e0 e0), K.mul_assoc]
  have t1 : K.mul (X ⟨1, by decide⟩) (K.mul (Y ⟨1, by decide⟩) (B.toSym.eval e0 e0)) =
      K.mul (B.toSym.eval e0 e0) (K.mul (X ⟨1, by decide⟩) (Y ⟨1, by decide⟩)) := by
    rw [K.mul_comm (B.toSym.eval e0 e0), K.mul_assoc]
  have t2 : K.mul (X ⟨2, by decide⟩) (K.mul (Y ⟨2, by decide⟩) (B.toSym.eval e0 e0)) =
      K.mul (B.toSym.eval e0 e0) (K.mul (X ⟨2, by decide⟩) (Y ⟨2, by decide⟩)) := by
    rw [K.mul_comm (B.toSym.eval e0 e0), K.mul_assoc]
  have t3 : K.mul (X ⟨3, by decide⟩) (K.mul (Y ⟨3, by decide⟩) (B.toSym.eval e3 e3)) =
      K.mul (B.toSym.eval e3 e3) (K.mul (X ⟨3, by decide⟩) (Y ⟨3, by decide⟩)) := by
    rw [K.mul_comm (B.toSym.eval e3 e3), K.mul_assoc]
  rw [t0, t1, t2, t3]

/-! ## Section 7: Assembly of Main Theorem -/

private theorem main_proof : type_of% @OMA.S_mo_354702.main := by
  refine ⟨⟨ratField⟩, fun K => ?_⟩
  refine ⟨fun G => diffH3Zero G, fun a b => diffH3Add a b, fun a => diffH3Neg a,
          fun φ a => diffH3Pullback φ a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G a b c
    refine ⟨diffH3_ext fun _ _ => K.add_assoc _ _ _,
            diffH3_ext fun _ _ => K.add_comm _ _,
            diffH3_ext fun _ _ => K.zero_add _,
            diffH3_ext fun _ _ => K.neg_add_cancel _⟩
  · intro G₁ G₂ φ a b
    exact ⟨diffH3_ext fun _ _ => rfl,
           diffH3_ext fun _ _ => rfl,
           diffH3_ext fun _ _ => rfl⟩
  · intro G a
    exact diffH3_ext fun _ _ => rfl
  · intro G₁ G₂ G₃ ψ φ a
    exact diffH3_ext fun _ _ => rfl
  · intro G
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hss B
      constructor
      · rintro ⟨d, rfl⟩ h hl
        exact d.integral_on_derived h hl (hss h)
      · intro hint
        exact ⟨⟨B, fun h hl _ => hint h hl⟩, rfl⟩
    · intro hab B
      let hinv : InvSymForm G.L := {
        toSym := B
        ad_inv := fun X Y Z => by
          rw [hab X Y, hab X Z, sym_zero_left, sym_zero_right, K.zero_add]
      }
      let hd : DiffH3 G := {
        toInv := hinv
        integral_on_derived := fun h _ hder => by
          rw [inDerived_of_abelian hab hder, sym_zero_left]
          exact ⟨0, by change K.zero = K.ofInt 0; rw [K.ofInt_zero]⟩
      }
      refine ⟨⟨hd, rfl⟩, fun d₁ d₂ h1 h2 => diffH3_ext fun X Y => ?_⟩
      rw [h1, h2]
    · intro B u z hu hz
      exact derived_center_orthog B hu hz
    · intro B
      refine ⟨fun X Y => ⟨cartan_alt_12 B X Y, cartan_alt_13 B X Y, cartan_alt_23 B X Y⟩,
              fun X₀ X₁ X₂ X₃ => cartan_closed B X₀ X₁ X₂ X₃,
              fun hab X Y Z => by
                unfold cartanThreeForm
                rw [hab X Y, sym_zero_left]⟩
  · refine ⟨su2Data K, torus1Data K, u2Data K, torus2Data K,
            torus1ToSu2 K, su2ToU2 K, torus2ToU2 K,
            eSu2Fun K, eT1Fun K, eU2Fun K, ?_⟩
    have hSu2Spec : IsSu2Data K (su2Data K) := ⟨rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩
    have hT1Spec : IsTorus1Data K (torus1Data K) :=
      ⟨rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩
    have hU2Spec : IsU2Data K (u2Data K) := ⟨rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩
    have hT2Spec : IsTorus2Data K (torus2Data K) :=
      ⟨rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩
    have hInjT1Su2 : IsInjectiveHom (torus1ToSu2 K) := by
      refine fun (X Y : Vec K 1) h => ?_
      funext ⟨i, hi⟩
      match i, hi with
      | 0, _ =>
          have h2 := congrFun h (⟨2, by decide⟩ : Fin 3)
          simp [torus1ToSu2, vecSmul, stdBasis, f_mul_one] at h2
          exact h2
    have hInjSu2U2 : IsInjectiveHom (su2ToU2 K) := by
      refine fun (X Y : Vec K 3) h => ?_
      funext ⟨i, hi⟩
      match i, hi with
      | 0, _ => exact congrFun h (⟨0, by decide⟩ : Fin 4)
      | 1, _ => exact congrFun h (⟨1, by decide⟩ : Fin 4)
      | 2, _ => exact congrFun h (⟨2, by decide⟩ : Fin 4)
    have hInjT2U2 : IsInjectiveHom (torus2ToU2 K) := by
      refine fun (X Y : Vec K 2) h => ?_
      funext ⟨i, hi⟩
      match i, hi with
      | 0, _ => exact congrFun h (⟨2, by decide⟩ : Fin 4)
      | 1, _ => exact congrFun h (⟨3, by decide⟩ : Fin 4)
    have hSu2Add : ∀ m n, eSu2Fun K (m + n) = diffH3Add (eSu2Fun K m) (eSu2Fun K n) := by
      intro m n
      apply diffH3_ext
      intro X Y
      dsimp only [eSu2Fun, diffH3Add, su2InvForm]
      have h2 : 2 * (m + n) = 2 * m + 2 * n := by omega
      rw [h2, K.ofInt_add, f_add_mul]
    have hSu2Inj : ∀ m n, eSu2Fun K m = eSu2Fun K n → m = n := by
      intro m n h
      have hv := congrArg (fun d : DiffH3 (su2Data K) =>
        d.toInv.toSym.eval (stdBasis K (n := 3) ⟨0, by decide⟩)
          (stdBasis K (n := 3) ⟨0, by decide⟩)) h
      simp [eSu2Fun, su2InvForm, stdBasis, f_mul_one, f_mul_zero, f_add_zero] at hv
      have h2 := K.ofInt_inj (2 * m) (2 * n) hv
      omega
    have hSu2Surj : ∀ d : DiffH3 (su2Data K), ∃ m, eSu2Fun K m = d := by
      intro d
      have hcl := su2_invSym_classify K d.toInv
      have he2L : (su2Data K).inLattice (stdBasis K (n := 3) ⟨2, by decide⟩) :=
        ⟨1, by rw [K.ofInt_one]; funext _; exact (K.one_mul _).symm⟩
      rcases d.integral_on_derived (stdBasis K (n := 3) ⟨2, by decide⟩) he2L
        (su2_isSemisimple K _) with ⟨m, hm⟩
      have heval : d.toInv.toSym.eval (stdBasis K (n := 3) ⟨0, by decide⟩)
          (stdBasis K (n := 3) ⟨0, by decide⟩) = K.ofInt (2 * m) := by
        have hv : d.toInv.toSym.eval (stdBasis K (n := 3) ⟨2, by decide⟩)
            (stdBasis K (n := 3) ⟨2, by decide⟩) =
            d.toInv.toSym.eval (stdBasis K (n := 3) ⟨0, by decide⟩)
              (stdBasis K (n := 3) ⟨0, by decide⟩) := by
          conv => lhs; rw [hcl]
          simp [su2InvForm, stdBasis, f_mul_one, f_mul_zero, K.zero_add]
        rw [← hv, hm]
      refine ⟨m, ?_⟩
      apply diffH3_ext
      intro X Y
      rw [hcl, heval]
      rfl
    have hSu2Nonzero :
        ∃ X Y Z, cartanThreeForm (eSu2Fun K 1).toInv X Y Z ≠ K.zero := by
      refine ⟨stdBasis K (n := 3) ⟨0, by decide⟩, stdBasis K (n := 3) ⟨1, by decide⟩,
              stdBasis K (n := 3) ⟨2, by decide⟩, ?_⟩
      unfold cartanThreeForm
      change (eSu2Fun K 1).toInv.toSym.eval
        (su2Bracket K (stdBasis K (n := 3) ⟨0, by decide⟩) (stdBasis K (n := 3) ⟨1, by decide⟩))
        (stdBasis K (n := 3) ⟨2, by decide⟩) ≠ K.zero
      rw [(su2_basis_brackets K).1]
      simp [eSu2Fun, su2InvForm, stdBasis, f_mul_one, f_mul_zero, K.zero_add]
      exact f_ofInt_two_ne_zero K
    have hT1Add : ∀ a b, eT1Fun K (K.add a b) = diffH3Add (eT1Fun K a) (eT1Fun K b) := by
      intro a b
      apply diffH3_ext
      intro X Y
      dsimp only [eT1Fun, diffH3Add]
      exact f_add_mul K a b _
    have hT1Inj : ∀ a b, eT1Fun K a = eT1Fun K b → a = b := by
      intro a b h
      have hv := congrArg (fun d : DiffH3 (torus1Data K) =>
        d.toInv.toSym.eval (stdBasis K (n := 1) ⟨0, by decide⟩)
          (stdBasis K (n := 1) ⟨0, by decide⟩)) h
      simp [eT1Fun, stdBasis, f_mul_one] at hv
      exact hv
    have hT1Surj : ∀ d : DiffH3 (torus1Data K), ∃ a, eT1Fun K a = d := by
      intro d
      refine ⟨d.toInv.toSym.eval (stdBasis K (n := 1) ⟨0, by decide⟩)
        (stdBasis K (n := 1) ⟨0, by decide⟩), ?_⟩
      apply diffH3_ext
      refine fun (X Y : Vec K 1) => ?_
      let e0 : Vec K (torus1Data K).L.dim := stdBasis K (n := 1) ⟨0, by decide⟩
      have hx : (X : Vec K (torus1Data K).L.dim) = vecSmul K (X ⟨0, by decide⟩) e0 := by
        funext ⟨i, hi⟩
        match i, hi with
        | 0, _ => dsimp only [vecSmul, e0, stdBasis]; exact (f_mul_one K _).symm
      have hy : (Y : Vec K (torus1Data K).L.dim) = vecSmul K (Y ⟨0, by decide⟩) e0 := by
        funext ⟨i, hi⟩
        match i, hi with
        | 0, _ => dsimp only [vecSmul, e0, stdBasis]; exact (f_mul_one K _).symm
      conv => rhs; rw [hx, hy]
      rw [d.toInv.toSym.smul_left, sym_smul_right]
      change K.mul (d.toInv.toSym.eval e0 e0) (K.mul (X ⟨0, by decide⟩) (Y ⟨0, by decide⟩)) = _
      rw [K.mul_comm (d.toInv.toSym.eval e0 e0), K.mul_assoc]
    have hPullT1Su2 : ∀ k,
        diffH3Pullback (torus1ToSu2 K) (eSu2Fun K k) = eT1Fun K (K.ofInt (2 * k)) := by
      intro k
      apply diffH3_ext
      intro X Y
      simp [diffH3Pullback, torus1ToSu2, eSu2Fun, su2InvForm, eT1Fun, vecSmul, stdBasis,
            f_mul_one, f_mul_zero, K.zero_add]
    have hNonSurj : ∀ d : DiffH3 (su2Data K),
        diffH3Pullback (torus1ToSu2 K) d ≠ eT1Fun K K.one := by
      intro d h
      rcases hSu2Surj d with ⟨k, rfl⟩
      rw [hPullT1Su2 k] at h
      have h1 := hT1Inj _ _ h
      rw [← K.ofInt_one] at h1
      have h2 := K.ofInt_inj (2 * k) 1 h1
      omega
    have hU2Add : ∀ p q : Int × K.carrier,
        eU2Fun K (p.1 + q.1, K.add p.2 q.2) = diffH3Add (eU2Fun K p) (eU2Fun K q) := by
      intro p q
      apply diffH3_ext
      intro X Y
      dsimp only [eU2Fun, diffH3Add, u2InvForm, su2InvForm]
      have h2 : 2 * (p.1 + q.1) = 2 * p.1 + 2 * q.1 := by omega
      rw [h2, K.ofInt_add, f_add_mul, f_add_mul, f_add_add_add_comm]
    have hU2Inj : ∀ p q, eU2Fun K p = eU2Fun K q → p = q := by
      intro ⟨k1, c1⟩ ⟨k2, c2⟩ h
      have hv0 := congrArg (fun d : DiffH3 (u2Data K) =>
        d.toInv.toSym.eval (stdBasis K (n := 4) ⟨0, by decide⟩)
          (stdBasis K (n := 4) ⟨0, by decide⟩)) h
      simp [eU2Fun, u2InvForm, su2InvForm, stdBasis, f_mul_one, f_mul_zero,
            f_add_zero] at hv0
      have hk := K.ofInt_inj (2 * k1) (2 * k2) hv0
      have hv3 := congrArg (fun d : DiffH3 (u2Data K) =>
        d.toInv.toSym.eval (stdBasis K (n := 4) ⟨3, by decide⟩)
          (stdBasis K (n := 4) ⟨3, by decide⟩)) h
      simp [eU2Fun, u2InvForm, su2InvForm, stdBasis, f_mul_one, f_mul_zero,
            K.zero_add] at hv3
      have hk' : k1 = k2 := by omega
      rw [hk', hv3]
    have hU2Surj : ∀ d : DiffH3 (u2Data K), ∃ p, eU2Fun K p = d := by
      intro d
      have hcl := u2_invSym_classify K d.toInv
      have he2L : (u2Data K).inLattice (stdBasis K (n := 4) ⟨2, by decide⟩) := by
        refine ⟨1, 0, ?_⟩
        funext ⟨i, hi⟩
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
            simp [vecAdd, vecSmul, stdBasis, K.ofInt_one, K.ofInt_zero,
                  f_mul_one, f_mul_zero, K.zero_add, f_add_zero]
      have he2D : InDerived (u2Data K).L (stdBasis K (n := 4) ⟨2, by decide⟩) := by
        rw [← (u2_basis_brackets K).1]
        exact InDerived.bracket _ _
      rcases d.integral_on_derived (stdBasis K (n := 4) ⟨2, by decide⟩) he2L he2D with ⟨k, hk⟩
      have heval0 : d.toInv.toSym.eval (stdBasis K (n := 4) ⟨0, by decide⟩)
          (stdBasis K (n := 4) ⟨0, by decide⟩) = K.ofInt (2 * k) := by
        have hv : d.toInv.toSym.eval (stdBasis K (n := 4) ⟨2, by decide⟩)
            (stdBasis K (n := 4) ⟨2, by decide⟩) =
            d.toInv.toSym.eval (stdBasis K (n := 4) ⟨0, by decide⟩)
              (stdBasis K (n := 4) ⟨0, by decide⟩) := by
          conv => lhs; rw [hcl]
          simp [u2InvForm, su2InvForm, stdBasis, f_mul_one, f_mul_zero,
                K.zero_add, f_add_zero]
        rw [← hv, hk]
      let c3 := d.toInv.toSym.eval (stdBasis K (n := 4) ⟨3, by decide⟩)
        (stdBasis K (n := 4) ⟨3, by decide⟩)
      refine ⟨(k, c3), ?_⟩
      apply diffH3_ext
      intro X Y
      conv => rhs; rw [hcl, heval0]
      rfl
    have hPullSu2U2 : ∀ k c,
        diffH3Pullback (su2ToU2 K) (eU2Fun K (k, c)) = eSu2Fun K k := by
      intro k c
      apply diffH3_ext
      intro X Y
      dsimp only [diffH3Pullback, su2ToU2, eU2Fun, u2InvForm, eSu2Fun, su2InvForm]
      simp only [f_mul_zero, f_add_zero]
    have hPullT2U2 : ∀ k c (hdim : (torus2Data K).L.dim = 2),
        (diffH3Pullback (torus2ToU2 K) (eU2Fun K (k, c))).toInv.toSym.eval
          (hdim.symm ▸ stdBasis K ⟨0, by decide⟩)
          (hdim.symm ▸ stdBasis K ⟨0, by decide⟩) = K.ofInt (2 * k) ∧
        (diffH3Pullback (torus2ToU2 K) (eU2Fun K (k, c))).toInv.toSym.eval
          (hdim.symm ▸ stdBasis K ⟨1, by decide⟩)
          (hdim.symm ▸ stdBasis K ⟨1, by decide⟩) = c ∧
        (diffH3Pullback (torus2ToU2 K) (eU2Fun K (k, c))).toInv.toSym.eval
          (hdim.symm ▸ stdBasis K ⟨0, by decide⟩)
          (hdim.symm ▸ stdBasis K ⟨1, by decide⟩) = K.zero := by
      intro k c hdim
      have hrfl : hdim = rfl := rfl
      subst hrfl
      refine ⟨?_, ?_, ?_⟩
      · simp only [diffH3Pullback, torus2ToU2, eU2Fun, u2InvForm, su2InvForm, stdBasis]
        simp [f_mul_one, f_mul_zero, K.zero_add, f_add_zero]
      · simp only [diffH3Pullback, torus2ToU2, eU2Fun, u2InvForm, su2InvForm, stdBasis]
        simp [f_mul_one, f_mul_zero, K.zero_add]
      · simp only [diffH3Pullback, torus2ToU2, eU2Fun, u2InvForm, su2InvForm, stdBasis]
        simp [f_mul_one, f_mul_zero, K.zero_add]
    exact ⟨hSu2Spec, hT1Spec, hU2Spec, hT2Spec,
           su2_isSemisimple K, fun _ _ => rfl,
           u2_not_semisimple K, u2_not_abelian K,
           hInjT1Su2, hInjSu2U2, hInjT2U2,
           hSu2Add, hSu2Inj, hSu2Surj, hSu2Nonzero,
           hT1Add, hT1Inj, hT1Surj, hPullT1Su2, hNonSurj,
           hU2Add, hU2Inj, hU2Surj, hPullSu2U2, hPullT2U2⟩

end OMA.P_mo_354702

theorem OMA.solution : type_of% @OMA.S_mo_354702.main :=
  OMA.P_mo_354702.main_proof
