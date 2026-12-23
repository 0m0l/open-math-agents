import OMAStatements.S_mo_257549

namespace OMA.S_mo_257549_Proof

open OMA.S_mo_257549

/-! ### Part 1: Realizability at `p = 3` and Galois group restriction -/

private def witnessCase1 : BiquadraticCMWitnessAt3 where
  dPos := 2
  dNeg := 3
  dPos_pos := by decide
  dNeg_pos := by decide
  localData :=
    { G := .V4
      inertiaGen := (true, false)
      inertiaGen_ne_one := by intro h; cases h
      inertiaGen_sq := rfl }
  galois_v4 := rfl
  splitting_compat := Or.inl ⟨rfl, ⟨by decide, fun ⟨x, hx⟩ => by
    rcases x with ⟨x, hxlt⟩
    match x, hxlt with
    | 0, _ => dsimp only at hx; cases hx
    | 1, _ => dsimp only at hx; cases hx
    | 2, _ => dsimp only at hx; cases hx⟩, rfl⟩

private def witnessCase2 : BiquadraticCMWitnessAt3 where
  dPos := 3
  dNeg := 1
  dPos_pos := by decide
  dNeg_pos := by decide
  localData :=
    { G := .V4
      inertiaGen := (false, true)
      inertiaGen_ne_one := by intro h; cases h
      inertiaGen_sq := rfl }
  galois_v4 := rfl
  splitting_compat := Or.inr ⟨(by intro h; cases h), rfl, ⟨by decide, fun ⟨x, hx⟩ => by
    rcases x with ⟨x, hxlt⟩
    match x, hxlt with
    | 0, _ => dsimp only at hx; cases hx
    | 1, _ => dsimp only at hx; cases hx
    | 2, _ => dsimp only at hx; cases hx⟩⟩

private lemma ramified_forces_V4 (D : CMQuarticLocalData) (h : D.pRamifiedInKPlus) :
    D.G = .V4 := by
  cases hG : D.G with
  | V4 => rfl
  | C4 =>
    exfalso
    rcases D with ⟨G, g, hne, hsq⟩
    subst hG
    rcases g with ⟨g, hglt⟩
    match g, hglt with
    | 0, _ => exact hne rfl
    | 1, _ => have hv := congrArg Fin.val hsq; dsimp only [GaloisGroup4.mul, GaloisGroup4.one] at hv; cases hv
    | 2, _ => exact h rfl
    | 3, _ => have hv := congrArg Fin.val hsq; dsimp only [GaloisGroup4.mul, GaloisGroup4.one] at hv; cases hv

/-! ### Part 2: Universal slope `1/2` and signature dichotomy -/

private lemma cmType_card_eq_two {G : GaloisGroup4} (Φ : CMType G) : Φ.card = 2 := by
  cases G with
  | C4 =>
    have h0 := Φ.partition ⟨0, by decide⟩
    have h1 := Φ.partition ⟨1, by decide⟩
    dsimp [CMType.card, GaloisGroup4.allElems, GaloisGroup4.mul, GaloisGroup4.conj] at h0 h1 ⊢
    cases hm0 : Φ.mem ⟨0, by decide⟩ <;> cases hm1 : Φ.mem ⟨1, by decide⟩ <;>
    cases hm2 : Φ.mem ⟨2, by decide⟩ <;> cases hm3 : Φ.mem ⟨3, by decide⟩ <;>
    (simp_all [List.filter]; try decide)
  | V4 =>
    have h0 := Φ.partition (false, false)
    have h1 := Φ.partition (false, true)
    dsimp [CMType.card, GaloisGroup4.allElems, GaloisGroup4.mul, GaloisGroup4.conj] at h0 h1 ⊢
    cases hm0 : Φ.mem (false, false) <;> cases hm1 : Φ.mem (false, true) <;>
    cases hm2 : Φ.mem (true, false) <;> cases hm3 : Φ.mem (true, true) <;>
    (simp_all [List.filter]; try decide)

private lemma slope_is_half (D : CMQuarticLocalData) (Φ : CMType D.G) :
    ShimuraTaniyamaSlopeIsHalf Φ.card 4 := by
  rw [cmType_card_eq_two Φ]
  exact ⟨rfl, by decide, by decide⟩

private lemma case1_signature (D : CMQuarticLocalData) (h : D.pInertInKPlus) (Φ : CMType D.G) :
    D.unramSignature Φ = (1, 1) := by
  rcases D with ⟨G, g, hne, hsq⟩
  dsimp [CMQuarticLocalData.pInertInKPlus] at h
  subst h
  cases G with
  | C4 =>
    have h0 := Φ.partition ⟨0, by decide⟩
    have h1 := Φ.partition ⟨1, by decide⟩
    dsimp [CMQuarticLocalData.unramSignature, CMQuarticLocalData.inInertiaCoset,
           GaloisGroup4.allElems, GaloisGroup4.mul, GaloisGroup4.conj,
           GaloisGroup4.one, GaloisGroup4.beq] at h0 h1 ⊢
    cases hm0 : Φ.mem ⟨0, by decide⟩ <;> cases hm1 : Φ.mem ⟨1, by decide⟩ <;>
    cases hm2 : Φ.mem ⟨2, by decide⟩ <;> cases hm3 : Φ.mem ⟨3, by decide⟩ <;>
    (simp_all [List.filter]; try decide)
  | V4 =>
    have h0 := Φ.partition (false, false)
    have h1 := Φ.partition (false, true)
    dsimp [CMQuarticLocalData.unramSignature, CMQuarticLocalData.inInertiaCoset,
           GaloisGroup4.allElems, GaloisGroup4.mul, GaloisGroup4.conj,
           GaloisGroup4.one, GaloisGroup4.beq] at h0 h1 ⊢
    cases hm0 : Φ.mem (false, false) <;> cases hm1 : Φ.mem (false, true) <;>
    cases hm2 : Φ.mem (true, false) <;> cases hm3 : Φ.mem (true, true) <;>
    (simp_all [List.filter]; try decide)

private lemma case2_signatures (D : CMQuarticLocalData) (h : D.pRamifiedInKPlus) :
    (∃ Φ1 : CMType D.G, D.unramSignature Φ1 = (1, 1)) ∧
    (∃ Φ2 : CMType D.G, D.unramSignature Φ2 = (2, 0)) := by
  have hV4 : D.G = .V4 := ramified_forces_V4 D h
  rcases D with ⟨G, g, hne, hsq⟩
  subst hV4
  rcases g with ⟨g1, g2⟩
  cases g1 <;> cases g2
  · exact absurd rfl hne
  · refine ⟨⟨⟨fun x => match x with | (false, false) => true | (true, true) => true | _ => false,
              by intro ⟨a, b⟩; cases a <;> cases b <;> exact Bool.noConfusion⟩, rfl⟩,
            ⟨⟨fun x => match x with | (false, false) => true | (false, true) => true | _ => false,
              by intro ⟨a, b⟩; cases a <;> cases b <;> exact Bool.noConfusion⟩, rfl⟩⟩
  · exact absurd rfl h
  · refine ⟨⟨⟨fun x => match x with | (false, false) => true | (false, true) => true | _ => false,
              by intro ⟨a, b⟩; cases a <;> cases b <;> exact Bool.noConfusion⟩, rfl⟩,
            ⟨⟨fun x => match x with | (false, false) => true | (true, true) => true | _ => false,
              by intro ⟨a, b⟩; cases a <;> cases b <;> exact Bool.noConfusion⟩, rfl⟩⟩

/-! ### WittBase algebraic helpers -/

private lemma witt_add_zero (B : WittBase) (a : B.W) : B.add a B.zero = a := by
  rw [B.add_comm, B.zero_add]

private lemma witt_add_right_neg (B : WittBase) (a : B.W) : B.add a (B.neg a) = B.zero := by
  rw [B.add_comm, B.add_left_neg]

private lemma witt_mul_one (B : WittBase) (a : B.W) : B.mul a B.one = a := by
  rw [B.mul_comm, B.one_mul]

private lemma witt_right_distrib (B : WittBase) (a b c : B.W) :
    B.mul (B.add a b) c = B.add (B.mul a c) (B.mul b c) := by
  rw [B.mul_comm, B.left_distrib, B.mul_comm c a, B.mul_comm c b]

private lemma witt_zero_mul (B : WittBase) (a : B.W) : B.mul B.zero a = B.zero := by
  have h1 : B.add (B.mul B.zero a) (B.mul B.zero a) = B.mul B.zero a := by
    rw [← witt_right_distrib, B.zero_add]
  have h2 := congrArg (B.add (B.neg (B.mul B.zero a))) h1
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
  exact h2

private lemma witt_mul_zero (B : WittBase) (a : B.W) : B.mul a B.zero = B.zero := by
  rw [B.mul_comm, witt_zero_mul]

private lemma witt_neg_unique (B : WittBase) {a b : B.W} (h : B.add a b = B.zero) :
    b = B.neg a := by
  have h1 := congrArg (B.add (B.neg a)) h
  rw [← B.add_assoc, B.add_left_neg, B.zero_add, witt_add_zero] at h1
  exact h1

private lemma witt_neg_neg (B : WittBase) (a : B.W) : B.neg (B.neg a) = a :=
  (witt_neg_unique B (B.add_left_neg a)).symm

private lemma witt_neg_mul (B : WittBase) (a b : B.W) :
    B.mul (B.neg a) b = B.neg (B.mul a b) :=
  witt_neg_unique B (by rw [← witt_right_distrib, witt_add_right_neg, witt_zero_mul])

private lemma witt_mul_neg (B : WittBase) (a b : B.W) :
    B.mul a (B.neg b) = B.neg (B.mul a b) := by
  rw [B.mul_comm, witt_neg_mul, B.mul_comm]

private lemma witt_neg_add (B : WittBase) (a b : B.W) :
    B.neg (B.add a b) = B.add (B.neg a) (B.neg b) := by
  symm
  apply witt_neg_unique B
  rw [B.add_assoc, ← B.add_assoc b (B.neg a), B.add_comm b (B.neg a),
      B.add_assoc (B.neg a) b, witt_add_right_neg, witt_add_zero, witt_add_right_neg]

private lemma witt_σInv_add (B : WittBase) (a b : B.W) :
    B.σInv (B.add a b) = B.add (B.σInv a) (B.σInv b) := by
  have h := B.σ_add (B.σInv a) (B.σInv b)
  rw [B.σ_σInv, B.σ_σInv] at h
  rw [← h, B.σInv_σ]

private lemma witt_σInv_mul (B : WittBase) (a b : B.W) :
    B.σInv (B.mul a b) = B.mul (B.σInv a) (B.σInv b) := by
  have h := B.σ_mul (B.σInv a) (B.σInv b)
  rw [B.σ_σInv, B.σ_σInv] at h
  rw [← h, B.σInv_σ]

private lemma witt_σInv_p (B : WittBase) : B.σInv B.p = B.p := by
  have h := B.σ_p
  rw [← h, B.σInv_σ, h]

private lemma witt_σInv_α (B : WittBase) : B.σInv B.α = B.σ B.α := by
  have h := B.σ_σ_α
  rw [← h, B.σInv_σ, h]

private lemma witt_σ_zero (B : WittBase) : B.σ B.zero = B.zero := by
  have h1 : B.add (B.σ B.zero) (B.σ B.zero) = B.σ B.zero := by
    rw [← B.σ_add, B.zero_add]
  have h2 := congrArg (B.add (B.neg (B.σ B.zero))) h1
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
  exact h2

private lemma witt_σ_neg (B : WittBase) (a : B.W) : B.σ (B.neg a) = B.neg (B.σ a) :=
  witt_neg_unique B (by rw [← B.σ_add, witt_add_right_neg, witt_σ_zero])

private lemma witt_σInv_neg (B : WittBase) (a : B.W) : B.σInv (B.neg a) = B.neg (B.σInv a) := by
  have h := witt_σ_neg B (B.σInv a)
  rw [B.σ_σInv] at h
  have h2 := congrArg B.σInv h
  rw [B.σInv_σ] at h2
  exact h2.symm

private lemma witt_p_mul_ne_one (B : WittBase) (x : B.W) : B.mul B.p x ≠ B.one := by
  intro h
  have hred := congrArg B.red h
  rw [B.red_mul, B.red_p, B.kZero_mul, B.red_one] at hred
  exact B.kOne_ne_kZero hred.symm

private lemma witt_p_mul_ne_diff (B : WittBase) (x : B.W) :
    B.mul B.p x ≠ B.add (B.σ B.α) (B.neg B.α) := by
  intro h
  have h1 := congrArg (B.mul B.diffInv) h
  rw [B.diffInv_mul, ← B.mul_assoc, B.mul_comm B.diffInv B.p, B.mul_assoc] at h1
  exact witt_p_mul_ne_one B (B.mul B.diffInv x) h1

private lemma witt_p_mul_ne_neg_diff (B : WittBase) (x : B.W) :
    B.mul B.p x ≠ B.add B.α (B.neg (B.σ B.α)) := by
  intro h
  have h1 := congrArg B.neg h
  rw [← witt_mul_neg, witt_neg_add, witt_neg_neg, B.add_comm] at h1
  exact witt_p_mul_ne_diff B (B.neg x) h1

private lemma vecLeft_concat {B : WittBase} {r1 r2 : Nat}
    (x : Fin r1 → B.W) (y : Fin r2 → B.W) :
    vecLeft (vecConcat x y) = x := by
  funext i; simp [vecLeft, vecConcat, i.isLt]

private lemma vecRight_concat {B : WittBase} {r1 r2 : Nat}
    (x : Fin r1 → B.W) (y : Fin r2 → B.W) :
    vecRight (vecConcat x y) = y := by
  funext j
  have hnot : ¬ (r1 + j.val < r1) := Nat.not_lt.mpr (Nat.le_add_right _ _)
  simp [vecRight, vecConcat, hnot]

private lemma vecConcat_left_right {B : WittBase} {r1 r2 : Nat}
    (x : Fin (r1 + r2) → B.W) :
    vecConcat (vecLeft x) (vecRight x) = x := by
  funext i
  simp only [vecConcat, vecLeft, vecRight]
  split
  · rfl
  · rename_i h
    congr 1; apply Fin.ext; dsimp only; omega

private lemma vecAdd_assoc {B : WittBase} {r : Nat} (x y z : Fin r → B.W) :
    vecAdd (vecAdd x y) z = vecAdd x (vecAdd y z) :=
  funext fun i => B.add_assoc (x i) (y i) (z i)

private lemma vecAdd_comm {B : WittBase} {r : Nat} (x y : Fin r → B.W) :
    vecAdd x y = vecAdd y x :=
  funext fun i => B.add_comm (x i) (y i)

private lemma vecSmul_add {B : WittBase} {r : Nat} (w : B.W) (x y : Fin r → B.W) :
    vecSmul w (vecAdd x y) = vecAdd (vecSmul w x) (vecSmul w y) :=
  funext fun i => B.left_distrib w (x i) (y i)

private lemma vecAdd_smul {B : WittBase} {r : Nat} (w1 w2 : B.W) (x : Fin r → B.W) :
    vecSmul (B.add w1 w2) x = vecAdd (vecSmul w1 x) (vecSmul w2 x) :=
  funext fun i => witt_right_distrib B w1 w2 (x i)

private lemma vecSmul_smul {B : WittBase} {r : Nat} (w1 w2 : B.W) (x : Fin r → B.W) :
    vecSmul w1 (vecSmul w2 x) = vecSmul (B.mul w1 w2) x :=
  funext fun i => (B.mul_assoc w1 w2 (x i)).symm

private lemma vecSmul_one {B : WittBase} {r : Nat} (x : Fin r → B.W) :
    vecSmul B.one x = x :=
  funext fun i => B.one_mul (x i)

private lemma vecNeg_smul {B : WittBase} {r : Nat} (w : B.W) (x : Fin r → B.W) :
    vecSmul (B.neg w) x = vecNeg (vecSmul w x) :=
  funext fun i => witt_neg_mul B w (x i)

/-! ### Part 3: Universal bare superspeciality and bare decomposition -/

private lemma case1Model_isSuperspecial (B : WittBase) : (case1Model B).isSuperspecial := by
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => B.σ (B.σ (x i)), ?_⟩
    funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp only [case1Model, B.σInv_σ]
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => B.σInv (B.σInv (x i)), ?_⟩
    funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp only [case1Model, B.σ_σInv]

private lemma serreTensor_ss_isSuperspecial (B : WittBase) :
    (serreTensorUnram (supersingularRank2 B)).isSuperspecial := by
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => B.σ (B.σ (x i)), ?_⟩
    funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp only [serreTensorUnram, supersingularRank2, vecConcat, vecLeft, vecRight, B.σInv_σ]
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => B.σInv (B.σInv (x i)), ?_⟩
    funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp only [serreTensorUnram, supersingularRank2, vecConcat, vecLeft, vecRight, B.σ_σInv]

private lemma case2Sig20Model_isSuperspecial (B : WittBase) :
    (case2Sig20Model B).isSuperspecial := by
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => B.σ (B.σ (x i)), ?_⟩
    funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp only [case2Sig20Model, B.σInv_σ]
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => B.σInv (B.σInv (x i)), ?_⟩
    funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp only [case2Sig20Model, B.σ_σInv]

private def perm0321 {B : WittBase} (x : Fin 4 → B.W) : Fin 4 → B.W := fun i =>
  match i with
  | ⟨0, _⟩ => x ⟨0, by decide⟩
  | ⟨1, _⟩ => x ⟨3, by decide⟩
  | ⟨2, _⟩ => x ⟨2, by decide⟩
  | ⟨3, _⟩ => x ⟨1, by decide⟩

private def case1BareIso (B : WittBase) :
    DieudonneIso (case1Model B) (dmDirectSum (supersingularRank2 B) (supersingularRank2 B)) where
  toFun := perm0321
  invFun := perm0321
  left_inv := fun x => by funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  right_inv := fun y => by funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_add := fun x y => by funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_smul := fun w x => by funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_F := fun x => by
    funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_V := fun x => by
    funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private def serreTensorSSBareIso (B : WittBase) :
    DieudonneIso (serreTensorUnram (supersingularRank2 B))
      (dmDirectSum (supersingularRank2 B) (supersingularRank2 B)) where
  toFun := perm0321
  invFun := perm0321
  left_inv := fun x => by funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  right_inv := fun y => by funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_add := fun x y => by funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_smul := fun w x => by funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_F := fun x => by
    funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_V := fun x => by
    funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private def perm0213 {B : WittBase} (x : Fin 4 → B.W) : Fin 4 → B.W := fun i =>
  match i with
  | ⟨0, _⟩ => x ⟨0, by decide⟩
  | ⟨1, _⟩ => x ⟨2, by decide⟩
  | ⟨2, _⟩ => x ⟨1, by decide⟩
  | ⟨3, _⟩ => x ⟨3, by decide⟩

private def case2Sig20BareIso (B : WittBase) :
    DieudonneIso (case2Sig20Model B) (dmDirectSum (supersingularRank2 B) (supersingularRank2 B)) where
  toFun := perm0213
  invFun := perm0213
  left_inv := fun x => by funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  right_inv := fun y => by funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_add := fun x y => by funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_smul := fun w x => by funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_F := fun x => by
    funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_V := fun x => by
    funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

/-! ### Part 4a: Case 2 Serre tensor construction `N ⊗ Z_{p^2} ≅_{O_ram} N ⊕ N` -/

private def serreTensorEquivIso {B : WittBase} {N : DieudonneModule B}
    (AN : RamifiedQuadAction N) :
    RamifiedEquivIso (serreTensorRamifiedAction AN) (ramifiedActionDirectSum AN AN) where
  iso :=
    { toFun := fun x =>
        vecConcat
          (vecAdd (vecLeft x) (vecRight x))
          (vecAdd (vecSmul B.α (vecLeft x)) (vecSmul (B.σ B.α) (vecRight x)))
      invFun := fun y =>
        vecConcat
          (vecSmul B.diffInv (vecAdd (vecSmul (B.σ B.α) (vecLeft y)) (vecNeg (vecRight y))))
          (vecSmul B.diffInv (vecAdd (vecRight y) (vecNeg (vecSmul B.α (vecLeft y)))))
      left_inv := fun (x : Fin (N.rank + N.rank) → B.W) => by
        rw [vecLeft_concat, vecRight_concat]
        have h1 : vecSmul B.diffInv
            (vecAdd (vecSmul (B.σ B.α) (vecAdd (vecLeft x) (vecRight x)))
                    (vecNeg (vecAdd (vecSmul B.α (vecLeft x)) (vecSmul (B.σ B.α) (vecRight x))))) =
            vecLeft x := by
          funext i
          dsimp only [vecSmul, vecAdd, vecNeg]
          rw [B.left_distrib (B.σ B.α), witt_neg_add]
          rw [B.add_assoc, ← B.add_assoc (B.mul (B.σ B.α) (vecRight x i)) (B.neg (B.mul B.α (vecLeft x i))),
              B.add_comm (B.mul (B.σ B.α) (vecRight x i)) (B.neg (B.mul B.α (vecLeft x i))),
              B.add_assoc (B.neg (B.mul B.α (vecLeft x i))),
              witt_add_right_neg, witt_add_zero, ← witt_neg_mul, ← witt_right_distrib,
              ← B.mul_assoc, B.diffInv_mul, B.one_mul]
        have h2 : vecSmul B.diffInv
            (vecAdd (vecAdd (vecSmul B.α (vecLeft x)) (vecSmul (B.σ B.α) (vecRight x)))
                    (vecNeg (vecSmul B.α (vecAdd (vecLeft x) (vecRight x))))) =
            vecRight x := by
          have hcancel2 : ∀ a b c : B.W, B.add (B.add a b) (B.add (B.neg a) c) = B.add b c :=
            fun a b c => by
              rw [B.add_comm a b, B.add_assoc b a, ← B.add_assoc a (B.neg a),
                  witt_add_right_neg, B.zero_add]
          funext i
          dsimp only [vecSmul, vecAdd, vecNeg]
          rw [B.left_distrib B.α, witt_neg_add, hcancel2, ← witt_neg_mul, ← witt_right_distrib,
              ← B.mul_assoc, B.diffInv_mul, B.one_mul]
        rw [h1, h2, vecConcat_left_right]
      right_inv := fun (y : Fin (N.rank + N.rank) → B.W) => by
        rw [vecLeft_concat, vecRight_concat]
        have h1 : vecAdd
            (vecSmul B.diffInv (vecAdd (vecSmul (B.σ B.α) (vecLeft y)) (vecNeg (vecRight y))))
            (vecSmul B.diffInv (vecAdd (vecRight y) (vecNeg (vecSmul B.α (vecLeft y))))) =
            vecLeft y := by
          funext i
          dsimp only [vecSmul, vecAdd, vecNeg]
          rw [← B.left_distrib, B.add_assoc,
              ← B.add_assoc (B.neg (vecRight y i)) (vecRight y i),
              B.add_left_neg, B.zero_add, ← witt_neg_mul, ← witt_right_distrib,
              ← B.mul_assoc, B.diffInv_mul, B.one_mul]
        have h2 : vecAdd
            (vecSmul B.α (vecSmul B.diffInv (vecAdd (vecSmul (B.σ B.α) (vecLeft y)) (vecNeg (vecRight y)))))
            (vecSmul (B.σ B.α) (vecSmul B.diffInv (vecAdd (vecRight y) (vecNeg (vecSmul B.α (vecLeft y)))))) =
            vecRight y := by
          have hcancel : ∀ a b c : B.W, B.add (B.add a b) (B.add c (B.neg a)) = B.add c b :=
            fun a b c => by
              rw [B.add_comm a b, B.add_assoc b a, B.add_comm c (B.neg a),
                  ← B.add_assoc a (B.neg a), witt_add_right_neg, B.zero_add, B.add_comm]
          funext i
          dsimp only [vecSmul, vecAdd, vecNeg]
          rw [← B.mul_assoc B.α B.diffInv, B.mul_comm B.α B.diffInv, B.mul_assoc B.diffInv B.α,
              ← B.mul_assoc (B.σ B.α) B.diffInv, B.mul_comm (B.σ B.α) B.diffInv, B.mul_assoc B.diffInv (B.σ B.α),
              ← B.left_distrib B.diffInv,
              B.left_distrib B.α, B.left_distrib (B.σ B.α),
              witt_mul_neg, witt_mul_neg,
              ← B.mul_assoc B.α (B.σ B.α), ← B.mul_assoc (B.σ B.α) B.α, B.mul_comm (B.σ B.α) B.α,
              hcancel, ← witt_neg_mul, ← witt_right_distrib,
              ← B.mul_assoc, B.diffInv_mul, B.one_mul]
        rw [h1, h2, vecConcat_left_right]
      map_add := fun x y => by
        have hadd4 : ∀ a b c d : B.W, B.add (B.add a b) (B.add c d) = B.add (B.add a c) (B.add b d) :=
          fun a b c d => by
            rw [B.add_assoc, ← B.add_assoc b c d, B.add_comm b c, B.add_assoc c b d, ← B.add_assoc]
        funext i
        simp only [vecConcat, vecAdd, vecSmul, vecLeft, vecRight]
        split
        · exact hadd4 _ _ _ _
        · rw [B.left_distrib, B.left_distrib]; exact hadd4 _ _ _ _
      map_smul := fun w x => by
        funext i
        simp only [vecConcat, vecSmul, vecAdd, vecLeft, vecRight]
        split
        · rw [B.left_distrib]
        · rw [B.left_distrib, ← B.mul_assoc B.α w, B.mul_comm B.α w, B.mul_assoc w B.α,
              ← B.mul_assoc (B.σ B.α) w, B.mul_comm (B.σ B.α) w, B.mul_assoc w (B.σ B.α)]
      map_F := fun x => by
        dsimp [serreTensorUnram, dmDirectSum]
        rw [vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat]
        rw [N.F_add, N.F_add, N.F_smul, N.F_smul, B.σ_σ_α]
        rw [vecAdd_comm (N.F (vecRight x)) (N.F (vecLeft x)),
            vecAdd_comm (vecSmul B.α (N.F (vecRight x))) (vecSmul (B.σ B.α) (N.F (vecLeft x)))]
      map_V := fun x => by
        dsimp [serreTensorUnram, dmDirectSum]
        rw [vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat]
        rw [N.V_add, N.V_add, N.V_smul, N.V_smul, witt_σInv_α, B.σInv_σ]
        rw [vecAdd_comm (N.V (vecRight x)) (N.V (vecLeft x)),
            vecAdd_comm (vecSmul B.α (N.V (vecRight x))) (vecSmul (B.σ B.α) (N.V (vecLeft x)))] }
  map_pi := fun x => by
    dsimp [serreTensorRamifiedAction, ramifiedActionDirectSum]
    rw [vecLeft_concat, vecRight_concat, vecLeft_concat, vecRight_concat]
    rw [AN.pi_add, AN.pi_add, AN.pi_smul, AN.pi_smul]

private def ssRamifiedAction (B : WittBase) : RamifiedQuadAction (supersingularRank2 B) where
  piAct := fun x i => match i with
    | ⟨0, _⟩ => B.mul B.p (x ⟨1, by show 1 < 2; decide⟩)
    | ⟨1, _⟩ => x ⟨0, by show 0 < 2; decide⟩
  pi_add := fun x y => by
    funext i; match i with
    | ⟨0, _⟩ => simp only [vecAdd, B.left_distrib]
    | ⟨1, _⟩ => rfl
  pi_smul := fun w x => by
    funext i; match i with
    | ⟨0, _⟩ => simp only [vecSmul]; rw [← B.mul_assoc, B.mul_comm B.p w, B.mul_assoc]
    | ⟨1, _⟩ => rfl
  pi_sq := fun x => by funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ => rfl
  pi_comm_F := fun x => by
    funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => simp only [supersingularRank2, B.σ_mul, B.σ_p]
  pi_comm_V := fun x => by
    funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => simp only [supersingularRank2, witt_σInv_mul, witt_σInv_p]

private lemma ssRamifiedAction_killsLie (B : WittBase) :
    (ssRamifiedAction B).killsLie := by
  intro x
  refine ⟨fun i => match i with | ⟨0, _⟩ => B.σ (x ⟨0, by show 0 < 2; decide⟩) | ⟨1, _⟩ => B.σ (x ⟨1, by show 1 < 2; decide⟩), ?_⟩
  funext i; match i with
  | ⟨0, _⟩ | ⟨1, _⟩ => simp only [supersingularRank2, ssRamifiedAction, B.σInv_σ]

/-! ### Part 4b: Case 2 signature `(2,0)` obstruction -/

private lemma case2Sig20_obstruction (B : WittBase) (N : DieudonneModule B)
    (AN : RamifiedQuadAction N) (hkills : AN.killsLie)
    (iso : RamifiedEquivIso (case2Sig20RamifiedAction B) (ramifiedActionDirectSum AN AN)) :
    False := by
  let e0 : Fin (case2Sig20Model B).rank → B.W := fun i => match i with
    | ⟨0, _⟩ => B.one
    | _ => B.zero
  have hsum_kills : (ramifiedActionDirectSum AN AN).killsLie := by
    intro z
    rcases hkills (vecLeft z) with ⟨yL, hyL⟩
    rcases hkills (vecRight z) with ⟨yR, hyR⟩
    refine ⟨vecConcat yL yR, ?_⟩
    dsimp [dmDirectSum, ramifiedActionDirectSum]
    rw [vecLeft_concat, vecRight_concat, hyL, hyR]
  rcases hsum_kills (iso.iso.toFun e0) with ⟨z, hz⟩
  have hV : (case2Sig20Model B).V (iso.iso.invFun z) = (case2Sig20RamifiedAction B).piAct e0 := by
    have h1 := iso.iso.map_V (iso.iso.invFun z)
    rw [iso.iso.right_inv, hz, ← iso.map_pi] at h1
    have h2 := congrArg iso.iso.invFun h1
    rw [iso.iso.left_inv, iso.iso.left_inv] at h2
    exact h2
  have hcoord := congrFun hV ⟨1, by show 1 < 4; decide⟩
  exact witt_p_mul_ne_one B (B.σInv (iso.iso.invFun z ⟨3, by show 3 < 4; decide⟩)) hcoord

/-! ### Part 4c: Case 1 obstruction and non-isomorphic Frobenius-conjugate splitting -/

private lemma dieudonneIso_map_neg {B : WittBase} {M N : DieudonneModule B}
    (iso : DieudonneIso M N) (x : Fin M.rank → B.W) :
    iso.toFun (vecNeg x) = vecNeg (iso.toFun x) := by
  have h0 : iso.toFun (fun _ => B.zero) = fun _ => B.zero := by
    have h1 : vecAdd (iso.toFun (fun _ => B.zero)) (iso.toFun (fun _ => B.zero)) =
        iso.toFun (fun _ => B.zero) := by
      rw [← iso.map_add]
      congr 1; funext i; exact B.zero_add B.zero
    funext i
    have h2 := congrArg (B.add (B.neg (iso.toFun (fun _ => B.zero) i))) (congrFun h1 i)
    dsimp only [vecAdd] at h2
    rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
    exact h2
  have hsum : vecAdd (iso.toFun x) (iso.toFun (vecNeg x)) = fun _ => B.zero := by
    rw [← iso.map_add, ← h0]
    congr 1; funext i; exact witt_add_right_neg B (x i)
  funext i
  exact witt_neg_unique B (congrFun hsum i)

private lemma case1_obstruction (B : WittBase) (N : DieudonneModule B)
    (AN : UnramifiedQuadAction N) (hpure : AN.hasPureLieWeight)
    (iso : UnramifiedEquivIso (case1UnramifiedAction B) (unramifiedActionDirectSum AN AN)) :
    False := by
  rcases hpure with hα | hσα
  · let e2 : Fin (case1Model B).rank → B.W := fun i => match i with
      | ⟨2, _⟩ => B.one
      | _ => B.zero
    rcases hα (vecLeft (iso.iso.toFun e2)) with ⟨yL, hyL⟩
    rcases hα (vecRight (iso.iso.toFun e2)) with ⟨yR, hyR⟩
    let z : Fin (dmDirectSum N N).rank → B.W := vecConcat yL yR
    have hz : (dmDirectSum N N).V z =
        vecAdd ((unramifiedActionDirectSum AN AN).alphaAct (iso.iso.toFun e2))
               (vecNeg (vecSmul B.α (iso.iso.toFun e2))) := by
      dsimp [dmDirectSum, unramifiedActionDirectSum, z]
      rw [vecLeft_concat, vecRight_concat, hyL, hyR]
      funext i; simp only [vecConcat, vecAdd, vecNeg, vecSmul, vecLeft, vecRight]
      split
      · rfl
      · rename_i h
        congr 4; apply Fin.ext; dsimp only; omega
    have hV : (case1Model B).V (iso.iso.invFun z) =
        vecAdd ((case1UnramifiedAction B).alphaAct e2) (vecNeg (vecSmul B.α e2)) := by
      have h1 := iso.iso.map_V (iso.iso.invFun z)
      rw [iso.iso.right_inv, hz, ← iso.map_alpha, ← iso.iso.map_smul,
          ← dieudonneIso_map_neg iso.iso, ← iso.iso.map_add] at h1
      have h2 := congrArg iso.iso.invFun h1
      rw [iso.iso.left_inv, iso.iso.left_inv] at h2
      exact h2
    have hcoord := congrFun hV ⟨2, by show 2 < 4; decide⟩
    change B.mul B.p (B.σInv (iso.iso.invFun z ⟨1, by show 1 < 4; decide⟩)) =
        B.add (B.mul (B.σ B.α) B.one) (B.neg (B.mul B.α B.one)) at hcoord
    rw [witt_mul_one, witt_mul_one] at hcoord
    exact witt_p_mul_ne_diff B (B.σInv (iso.iso.invFun z ⟨1, by show 1 < 4; decide⟩)) hcoord
  · let e0 : Fin (case1Model B).rank → B.W := fun i => match i with
      | ⟨0, _⟩ => B.one
      | _ => B.zero
    rcases hσα (vecLeft (iso.iso.toFun e0)) with ⟨yL, hyL⟩
    rcases hσα (vecRight (iso.iso.toFun e0)) with ⟨yR, hyR⟩
    let z : Fin (dmDirectSum N N).rank → B.W := vecConcat yL yR
    have hz : (dmDirectSum N N).V z =
        vecAdd ((unramifiedActionDirectSum AN AN).alphaAct (iso.iso.toFun e0))
               (vecNeg (vecSmul (B.σ B.α) (iso.iso.toFun e0))) := by
      dsimp [dmDirectSum, unramifiedActionDirectSum, z]
      rw [vecLeft_concat, vecRight_concat, hyL, hyR]
      funext i; simp only [vecConcat, vecAdd, vecNeg, vecSmul, vecLeft, vecRight]
      split
      · rfl
      · rename_i h
        congr 4; apply Fin.ext; dsimp only; omega
    have hV : (case1Model B).V (iso.iso.invFun z) =
        vecAdd ((case1UnramifiedAction B).alphaAct e0) (vecNeg (vecSmul (B.σ B.α) e0)) := by
      have h1 := iso.iso.map_V (iso.iso.invFun z)
      rw [iso.iso.right_inv, hz, ← iso.map_alpha, ← iso.iso.map_smul,
          ← dieudonneIso_map_neg iso.iso, ← iso.iso.map_add] at h1
      have h2 := congrArg iso.iso.invFun h1
      rw [iso.iso.left_inv, iso.iso.left_inv] at h2
      exact h2
    have hcoord := congrFun hV ⟨0, by show 0 < 4; decide⟩
    change B.mul B.p (B.σInv (iso.iso.invFun z ⟨3, by show 3 < 4; decide⟩)) =
        B.add (B.mul B.α B.one) (B.neg (B.mul (B.σ B.α) B.one)) at hcoord
    rw [witt_mul_one, witt_mul_one] at hcoord
    exact witt_p_mul_ne_neg_diff B (B.σInv (iso.iso.invFun z ⟨3, by show 3 < 4; decide⟩)) hcoord

private def ssUnramAction0 (B : WittBase) : UnramifiedQuadAction (supersingularRank2 B) where
  alphaAct := fun x i => match i with
    | ⟨0, _⟩ => B.mul B.α (x ⟨0, by show 0 < 2; decide⟩)
    | ⟨1, _⟩ => B.mul (B.σ B.α) (x ⟨1, by show 1 < 2; decide⟩)
  alpha_add := fun x y => by
    funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ => simp only [vecAdd, B.left_distrib]
  alpha_smul := fun w x => by
    funext i; match i with
    | ⟨0, _⟩ => simp only [vecSmul]; rw [← B.mul_assoc, B.mul_comm B.α w, B.mul_assoc]
    | ⟨1, _⟩ => simp only [vecSmul]; rw [← B.mul_assoc, B.mul_comm (B.σ B.α) w, B.mul_assoc]
  alpha_quad := fun x => by
    funext i; match i with
    | ⟨0, _⟩ =>
      dsimp only [vecAdd, vecSmul, vecNeg]
      rw [witt_right_distrib, ← B.mul_assoc (B.σ B.α) B.α, B.mul_comm (B.σ B.α) B.α,
          B.add_assoc, witt_add_right_neg, witt_add_zero]
    | ⟨1, _⟩ =>
      dsimp only [vecAdd, vecSmul, vecNeg]
      rw [witt_right_distrib, ← B.mul_assoc B.α (B.σ B.α),
          B.add_comm (B.mul (B.mul B.α (B.σ B.α)) _), B.add_assoc, witt_add_right_neg, witt_add_zero]
  alpha_comm_F := fun x => by
    funext i; match i with
    | ⟨0, _⟩ =>
      simp only [supersingularRank2, B.σ_mul, B.σ_σ_α]
      rw [← B.mul_assoc, B.mul_comm B.p B.α, B.mul_assoc]
    | ⟨1, _⟩ => simp only [supersingularRank2, B.σ_mul]
  alpha_comm_V := fun x => by
    funext i; match i with
    | ⟨0, _⟩ =>
      simp only [supersingularRank2, witt_σInv_mul, B.σInv_σ]
      rw [← B.mul_assoc, B.mul_comm B.p B.α, B.mul_assoc]
    | ⟨1, _⟩ => simp only [supersingularRank2, witt_σInv_mul, witt_σInv_α]

private def ssUnramAction1 (B : WittBase) : UnramifiedQuadAction (supersingularRank2 B) where
  alphaAct := fun x i => match i with
    | ⟨0, _⟩ => B.mul (B.σ B.α) (x ⟨0, by show 0 < 2; decide⟩)
    | ⟨1, _⟩ => B.mul B.α (x ⟨1, by show 1 < 2; decide⟩)
  alpha_add := fun x y => by
    funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ => simp only [vecAdd, B.left_distrib]
  alpha_smul := fun w x => by
    funext i; match i with
    | ⟨0, _⟩ => simp only [vecSmul]; rw [← B.mul_assoc, B.mul_comm (B.σ B.α) w, B.mul_assoc]
    | ⟨1, _⟩ => simp only [vecSmul]; rw [← B.mul_assoc, B.mul_comm B.α w, B.mul_assoc]
  alpha_quad := fun x => by
    funext i; match i with
    | ⟨0, _⟩ =>
      dsimp only [vecAdd, vecSmul, vecNeg]
      rw [witt_right_distrib, ← B.mul_assoc B.α (B.σ B.α),
          B.add_comm (B.mul (B.mul B.α (B.σ B.α)) _), B.add_assoc, witt_add_right_neg, witt_add_zero]
    | ⟨1, _⟩ =>
      dsimp only [vecAdd, vecSmul, vecNeg]
      rw [witt_right_distrib, ← B.mul_assoc (B.σ B.α) B.α, B.mul_comm (B.σ B.α) B.α,
          B.add_assoc, witt_add_right_neg, witt_add_zero]
  alpha_comm_F := fun x => by
    funext i; match i with
    | ⟨0, _⟩ =>
      simp only [supersingularRank2, B.σ_mul]
      rw [← B.mul_assoc, B.mul_comm B.p (B.σ B.α), B.mul_assoc]
    | ⟨1, _⟩ => simp only [supersingularRank2, B.σ_mul, B.σ_σ_α]
  alpha_comm_V := fun x => by
    funext i; match i with
    | ⟨0, _⟩ =>
      simp only [supersingularRank2, witt_σInv_mul, witt_σInv_α]
      rw [← B.mul_assoc, B.mul_comm B.p (B.σ B.α), B.mul_assoc]
    | ⟨1, _⟩ => simp only [supersingularRank2, witt_σInv_mul, B.σInv_σ]

private def case1EquivSplit (B : WittBase) :
    UnramifiedEquivIso (case1UnramifiedAction B)
      (unramifiedActionDirectSum (ssUnramAction0 B) (ssUnramAction1 B)) where
  iso := case1BareIso B
  map_alpha := fun x => by
    funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private lemma ssUnramAction0_ne_Action1 (B : WittBase)
    (iso : UnramifiedEquivIso (ssUnramAction0 B) (ssUnramAction1 B)) : False := by
  let e0 : Fin (supersingularRank2 B).rank → B.W := fun i => match i with | ⟨0, _⟩ => B.one | ⟨1, _⟩ => B.zero
  let x := iso.iso.invFun e0
  let y : Fin (supersingularRank2 B).rank → B.W := fun i => match i with
    | ⟨0, _⟩ => B.σ (B.add (B.mul (B.σ B.α) (x ⟨1, by show 1 < 2; decide⟩)) (B.neg (B.mul B.α (x ⟨1, by show 1 < 2; decide⟩))))
    | ⟨1, _⟩ => B.zero
  have hVx : (supersingularRank2 B).V y =
      vecAdd ((ssUnramAction0 B).alphaAct x) (vecNeg (vecSmul B.α x)) := by
    funext i; match i with
    | ⟨0, _⟩ =>
      dsimp only [supersingularRank2, ssUnramAction0, vecAdd, vecNeg, vecSmul, y]
      rw [witt_add_right_neg]
      have hσ0 : B.σInv B.zero = B.zero := by
        have h := witt_σ_zero B; rw [← h, B.σInv_σ, h]
      rw [hσ0, witt_mul_zero]
    | ⟨1, _⟩ =>
      dsimp only [supersingularRank2, ssUnramAction0, vecAdd, vecNeg, vecSmul, y]
      rw [B.σInv_σ]
  have hVe : (supersingularRank2 B).V (iso.iso.toFun y) =
      vecAdd ((ssUnramAction1 B).alphaAct e0) (vecNeg (vecSmul B.α e0)) := by
    rw [← iso.iso.map_V, hVx, iso.iso.map_add, iso.map_alpha, dieudonneIso_map_neg,
        iso.iso.map_smul, iso.iso.right_inv]
  have hcoord := congrFun hVe ⟨0, by show 0 < 2; decide⟩
  dsimp only [supersingularRank2, ssUnramAction1, vecAdd, vecNeg, vecSmul, e0] at hcoord
  rw [witt_mul_one, witt_mul_one] at hcoord
  exact witt_p_mul_ne_diff B (B.σInv (iso.iso.toFun y ⟨1, by show 1 < 2; decide⟩)) hcoord

end OMA.S_mo_257549_Proof

theorem OMA.solution : type_of% @OMA.S_mo_257549.main :=
  ⟨⟨OMA.S_mo_257549_Proof.witnessCase1, rfl⟩,
   ⟨OMA.S_mo_257549_Proof.witnessCase2, by intro h; cases h⟩,
   OMA.S_mo_257549_Proof.ramified_forces_V4,
   OMA.S_mo_257549_Proof.slope_is_half,
   OMA.S_mo_257549_Proof.case1_signature,
   OMA.S_mo_257549_Proof.case2_signatures,
   fun B =>
     ⟨OMA.S_mo_257549_Proof.case1Model_isSuperspecial B,
      OMA.S_mo_257549_Proof.serreTensor_ss_isSuperspecial B,
      OMA.S_mo_257549_Proof.case2Sig20Model_isSuperspecial B,
      ⟨OMA.S_mo_257549_Proof.case1BareIso B⟩,
      ⟨OMA.S_mo_257549_Proof.serreTensorSSBareIso B⟩,
      ⟨OMA.S_mo_257549_Proof.case2Sig20BareIso B⟩⟩,
   fun _ _ AN => ⟨OMA.S_mo_257549_Proof.serreTensorEquivIso AN⟩,
   fun B => ⟨OMA.S_mo_257549_Proof.ssRamifiedAction B, OMA.S_mo_257549_Proof.ssRamifiedAction_killsLie B⟩,
   OMA.S_mo_257549_Proof.case2Sig20_obstruction,
   OMA.S_mo_257549_Proof.case1_obstruction,
   fun B =>
     ⟨OMA.S_mo_257549_Proof.ssUnramAction0 B,
      OMA.S_mo_257549_Proof.ssUnramAction1 B,
      ⟨OMA.S_mo_257549_Proof.case1EquivSplit B⟩,
      OMA.S_mo_257549_Proof.ssUnramAction0_ne_Action1 B⟩⟩
