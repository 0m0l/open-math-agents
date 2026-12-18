import OMAStatements.S_mo_419793

namespace OMA.S_mo_419793

/-! ## General AbGroup, Mod, and Tensor Helpers -/

private lemma ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero := by
  have h := G.add_left_neg G.zero; rw [G.add_zero] at h; exact h

private lemma ab_add_right_neg (G : AbGroup) (a : G.Carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm]; exact G.add_left_neg a

private lemma ab_neg_add (G : AbGroup) (a b : G.Carrier) : G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h1 : G.add (G.add (G.neg a) (G.neg b)) (G.add a b) = G.zero := by
    rw [G.add_assoc, ← G.add_assoc (G.neg b), G.add_comm (G.neg b) a, G.add_assoc a,
        G.add_left_neg, G.add_zero, G.add_left_neg]
  have h2 := congrArg (fun t => G.add t (G.neg (G.add a b))) h1
  rw [G.add_assoc, ab_add_right_neg, G.add_zero, G.zero_add] at h2
  exact h2.symm

private lemma ab_neg_neg (G : AbGroup) (a : G.Carrier) : G.neg (G.neg a) = a := by
  have h := congrArg (fun t => G.add t a) (G.add_left_neg (G.neg a))
  rw [G.add_assoc, G.add_left_neg, G.add_zero, G.zero_add] at h
  exact h

private lemma ab_add_four (G : AbGroup) (a b c d : G.Carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, ← G.add_assoc b c d, G.add_comm b c, G.add_assoc c b d, ← G.add_assoc]

private lemma ab_eq_of_sub_zero (G : AbGroup) {a b : G.Carrier} (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h1 := congrArg (fun t => G.add t b) h
  rw [G.add_assoc, G.add_left_neg, G.add_zero, G.zero_add] at h1
  exact h1

private lemma applySign_zero (G : AbGroup) (r : Nat) : applySign G r G.zero = G.zero := by
  dsimp only [applySign]
  cases r % 2 == 0
  · exact ab_neg_zero G
  · rfl

private lemma applySign_add (G : AbGroup) (r : Nat) (x y : G.Carrier) :
    applySign G r (G.add x y) = G.add (applySign G r x) (applySign G r y) := by
  dsimp only [applySign]
  cases r % 2 == 0
  · exact ab_neg_add G x y
  · rfl

private lemma applySign_neg (G : AbGroup) (r : Nat) (x : G.Carrier) :
    applySign G r (G.neg x) = G.neg (applySign G r x) := by
  dsimp only [applySign]
  cases r % 2 == 0 <;> rfl

private lemma applySign_idem (G : AbGroup) (r : Nat) (x : G.Carrier) :
    applySign G r (applySign G r x) = x := by
  dsimp only [applySign]
  cases r % 2 == 0
  · exact ab_neg_neg G x
  · rfl

private lemma applySign_succ_add (G : AbGroup) (r : Nat) (x : G.Carrier) :
    G.add (applySign G (r + 1) x) (applySign G r x) = G.zero := by
  dsimp only [applySign]
  have hmod : r % 2 = 0 ∨ r % 2 = 1 := by omega
  rcases hmod with h | h
  · have h1 : (r + 1) % 2 = 1 := by omega
    simp [h, h1, G.add_left_neg]
  · have h1 : (r + 1) % 2 = 0 := by omega
    simp [h, h1, ab_add_right_neg]

private lemma applySign_map {G H : AbGroup} (f : AbHom G H) (r : Nat) (x : G.Carrier) :
    f.toFun (applySign G r x) = applySign H r (f.toFun x) := by
  dsimp only [applySign]
  cases r % 2 == 0
  · exact f.map_neg x
  · rfl

private lemma applySign_act {A : CommRing} (M : Mod A) (r : Nat) (a : A.Carrier) (x : M.Carrier) :
    M.act a (applySign M.toAbGroup r x) = applySign M.toAbGroup r (M.act a x) := by
  dsimp only [applySign]
  cases r % 2 == 0
  · have hsum : M.add (M.act a (M.neg x)) (M.act a x) = M.zero := by
      rw [← M.act_add, M.add_left_neg]
      have h0 : M.act a M.zero = M.add (M.act a M.zero) (M.act a M.zero) := by
        rw [← M.act_add, M.zero_add]
      have h1 := congrArg (M.add (M.neg (M.act a M.zero))) h0
      rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
      exact h1.symm
    have h2 := congrArg (fun t => M.add t (M.neg (M.act a x))) hsum
    rw [M.add_assoc, ab_add_right_neg, M.add_zero, M.zero_add] at h2
    exact h2
  · rfl

private lemma abFinSum_map {G H : AbGroup} (f : AbHom G H) :
    ∀ (k : Nat) (g : Fin k → G.Carrier),
      f.toFun (abFinSum G k g) = abFinSum H k (fun i => f.toFun (g i))
  | 0, _ => f.map_zero
  | k + 1, g => by
    dsimp only [abFinSum]
    rw [f.map_add, abFinSum_map f k (fun i => g i.castSucc)]

private lemma abFinSum_congr (G : AbGroup) {k : Nat} {g₁ g₂ : Fin k → G.Carrier}
    (h : ∀ i, g₁ i = g₂ i) : abFinSum G k g₁ = abFinSum G k g₂ := by
  induction k with
  | zero => rfl
  | succ m ih =>
    dsimp only [abFinSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private lemma mod_zero_act {A : CommRing} (M : Mod A) (x : M.Carrier) : M.act A.zero x = M.zero := by
  have h : M.act A.zero x = M.add (M.act A.zero x) (M.act A.zero x) := by
    rw [← M.add_act, A.zero_add]
  have h1 := congrArg (M.add (M.neg (M.act A.zero x))) h
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
  exact h1.symm

private lemma mod_act_zero {A : CommRing} (M : Mod A) (a : A.Carrier) : M.act a M.zero = M.zero := by
  have h : M.act a M.zero = M.add (M.act a M.zero) (M.act a M.zero) := by
    rw [← M.act_add, M.zero_add]
  have h1 := congrArg (M.add (M.neg (M.act a M.zero))) h
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
  exact h1.symm

private lemma mod_act_neg {A : CommRing} (M : Mod A) (a : A.Carrier) (x : M.Carrier) :
    M.act a (M.neg x) = M.neg (M.act a x) := by
  have hsum : M.add (M.act a (M.neg x)) (M.act a x) = M.zero := by
    rw [← M.act_add, M.add_left_neg, mod_act_zero]
  have h2 := congrArg (fun t => M.add t (M.neg (M.act a x))) hsum
  rw [M.add_assoc, ab_add_right_neg, M.add_zero, M.zero_add] at h2
  exact h2

private lemma modHom_ext {A : CommRing} {M N : Mod A} {f g : ModHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with | mk fa fm =>
  cases g with | mk ga gm =>
  cases fa; cases ga
  have hfun : _ = _ := funext h
  congr

private lemma modTensor_eq_of_pure {A : CommRing} {M N : Mod A} {H : AbGroup}
    (f g : AbHom (ModTensor A M N).toAbGroup H)
    (h : ∀ m n, f.toFun (@tensorPure A M N m n) = g.toFun (@tensorPure A M N m n)) :
    ∀ x, f.toFun x = g.toFun x :=
  fun x => (tensor_eq_of_pure f g h).down x

private lemma amitsurObj_eq_of_pure {A : CommRing} {B : Alg A} {M : Mod A} {n : Nat} {H : AbGroup}
    (f g : AbHom (amitsurObj B M (n + 1)).toAbGroup H)
    (h : ∀ u b, f.toFun (@tensorPure A (amitsurObj B M n) B.toMod u b) =
                g.toFun (@tensorPure A (amitsurObj B M n) B.toMod u b)) :
    ∀ x, f.toFun x = g.toFun x :=
  fun x => (tensor_eq_of_pure f g h).down x

private lemma modHom_eq_of_pure {A : CommRing} {M N P : Mod A}
    (f g : ModHom (ModTensor A M N) P)
    (h : ∀ m n, f.toFun (@tensorPure A M N m n) = g.toFun (@tensorPure A M N m n)) : f = g :=
  modHom_ext (fun x => (tensor_eq_of_pure f.toAbHom g.toAbHom h).down x)

/-- Formula for `amitsurDiff B M (n + 1)` on a pure tensor `x ⊗ b`. -/
private lemma amitsurDiff_succ_pure {A : CommRing} (B : Alg A) (M : Mod A) (n : Nat)
    (x : (amitsurObj B M n).Carrier) (b : B.Carrier) :
    (amitsurDiff B M (n + 1)).toFun (@tensorPure A (amitsurObj B M n) B.toMod x b) =
    (amitsurObj B M (n + 2)).add
      (@tensorPure A (amitsurObj B M (n + 1)) B.toMod ((amitsurDiff B M n).toFun x) b)
      (applySign (amitsurObj B M (n + 2)).toAbGroup (n + 1)
        (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (@tensorPure A (amitsurObj B M n) B.toMod x b) B.one)) := by
  have h1 : abFinSum (amitsurObj B M (n + 2)).toAbGroup (n + 1)
      (fun i => applySign (amitsurObj B M (n + 2)).toAbGroup i.castSucc.val
        ((amitsurCoface B M (n + 1) i.castSucc).toFun (@tensorPure A (amitsurObj B M n) B.toMod x b))) =
      @tensorPure A (amitsurObj B M (n + 1)) B.toMod ((amitsurDiff B M n).toFun x) b := by
    let rHom : AbHom (amitsurObj B M (n + 1)).toAbGroup (amitsurObj B M (n + 2)).toAbGroup := {
      toFun := fun y => @tensorPure A (amitsurObj B M (n + 1)) B.toMod y b
      map_zero := by
        let T := TensorAb A (amitsurObj B M (n + 1)) B.toMod
        have h1 : @tensorPure A (amitsurObj B M (n + 1)) B.toMod (amitsurObj B M (n + 1)).zero b =
            T.add (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (amitsurObj B M (n + 1)).zero b)
                  (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (amitsurObj B M (n + 1)).zero b) := by
          have hr := Quot.sound (AbCong.rel (@TensorRel.add_left A (amitsurObj B M (n + 1)) B.toMod
            (amitsurObj B M (n + 1)).zero (amitsurObj B M (n + 1)).zero b))
          rw [(amitsurObj B M (n + 1)).zero_add] at hr; exact hr
        have h2 := congrArg (T.add (T.neg (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (amitsurObj B M (n + 1)).zero b))) h1
        rw [T.add_left_neg, ← T.add_assoc, T.add_left_neg, T.zero_add] at h2
        exact h2.symm
      map_add := fun y₁ y₂ => Quot.sound (AbCong.rel (@TensorRel.add_left A (amitsurObj B M (n + 1)) B.toMod y₁ y₂ b))
      map_neg := fun y => by
        let T := TensorAb A (amitsurObj B M (n + 1)) B.toMod
        have h0 : @tensorPure A (amitsurObj B M (n + 1)) B.toMod (amitsurObj B M (n + 1)).zero b = T.zero := by
          have h1 : @tensorPure A (amitsurObj B M (n + 1)) B.toMod (amitsurObj B M (n + 1)).zero b =
              T.add (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (amitsurObj B M (n + 1)).zero b)
                    (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (amitsurObj B M (n + 1)).zero b) := by
            have hr := Quot.sound (AbCong.rel (@TensorRel.add_left A (amitsurObj B M (n + 1)) B.toMod
              (amitsurObj B M (n + 1)).zero (amitsurObj B M (n + 1)).zero b))
            rw [(amitsurObj B M (n + 1)).zero_add] at hr; exact hr
          have h2 := congrArg (T.add (T.neg (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (amitsurObj B M (n + 1)).zero b))) h1
          rw [T.add_left_neg, ← T.add_assoc, T.add_left_neg, T.zero_add] at h2
          exact h2.symm
        have hsum : T.add (@tensorPure A (amitsurObj B M (n + 1)) B.toMod ((amitsurObj B M (n + 1)).neg y) b)
            (@tensorPure A (amitsurObj B M (n + 1)) B.toMod y b) = T.zero := by
          have hr := Quot.sound (AbCong.rel (@TensorRel.add_left A (amitsurObj B M (n + 1)) B.toMod ((amitsurObj B M (n + 1)).neg y) y b))
          rw [(amitsurObj B M (n + 1)).add_left_neg] at hr
          exact hr.symm.trans h0
        have h2 := congrArg (fun q => T.add q (T.neg (@tensorPure A (amitsurObj B M (n + 1)) B.toMod y b))) hsum
        rw [T.add_assoc, ab_add_right_neg, T.add_zero, T.zero_add] at h2
        exact h2
    }
    change abFinSum _ _ _ = rHom.toFun (abFinSum _ _ _)
    rw [abFinSum_map rHom]
    apply abFinSum_congr; intro i
    rw [applySign_map rHom]
    exact congrArg (applySign (amitsurObj B M (n + 2)).toAbGroup i.val)
      (congrArg (fun f : ModHom (amitsurObj B M (n + 1)) (amitsurObj B M (n + 2)) => f.toFun (@tensorPure A (amitsurObj B M n) B.toMod x b))
        (dif_pos i.isLt))
  change (amitsurObj B M (n + 2)).add
      (abFinSum (amitsurObj B M (n + 2)).toAbGroup (n + 1)
        (fun i => applySign (amitsurObj B M (n + 2)).toAbGroup i.castSucc.val
          ((amitsurCoface B M (n + 1) i.castSucc).toFun (@tensorPure A (amitsurObj B M n) B.toMod x b))))
      (applySign (amitsurObj B M (n + 2)).toAbGroup (Fin.last (n + 1)).val
        ((amitsurCoface B M (n + 1) (Fin.last (n + 1))).toFun (@tensorPure A (amitsurObj B M n) B.toMod x b))) = _
  rw [h1]
  congr 1
  exact congrArg (applySign (amitsurObj B M (n + 2)).toAbGroup (n + 1))
    (congrArg (fun f : ModHom (amitsurObj B M (n + 1)) (amitsurObj B M (n + 2)) => f.toFun (@tensorPure A (amitsurObj B M n) B.toMod x b))
      (dif_neg (Nat.lt_irrefl (n + 1))))

private lemma amitsurDiff_zero {A : CommRing} (B : Alg A) (M : Mod A) (m : M.Carrier) :
    (amitsurDiff B M 0).toFun m = @tensorPure A M B.toMod m B.one := by
  change (amitsurObj B M 1).add (amitsurObj B M 1).zero (@tensorPure A M B.toMod m B.one) = _
  exact (amitsurObj B M 1).zero_add _

private lemma amitsurDiff_comp_zero {A : CommRing} (B : Alg A) (M : Mod A) :
    ∀ (n : Nat) (x : (amitsurObj B M n).Carrier),
      (amitsurDiff B M (n + 1)).toFun ((amitsurDiff B M n).toFun x) = (amitsurObj B M (n + 2)).zero
  | 0, m => by
    have h0 : (amitsurDiff B M 0).toFun m = @tensorPure A M B.toMod m B.one := amitsurDiff_zero B M m
    have hs := amitsurDiff_succ_pure B M 0 m B.one
    exact (congrArg (amitsurDiff B M 1).toFun h0).trans
      (hs.trans
        ((congrArg (fun z => (amitsurObj B M 2).add (@tensorPure A (amitsurObj B M 1) B.toMod z B.one)
          (applySign (amitsurObj B M 2).toAbGroup 1 (@tensorPure A (amitsurObj B M 1) B.toMod (@tensorPure A M B.toMod m B.one) B.one))) h0).trans
          (ab_add_right_neg (amitsurObj B M 2).toAbGroup _)))
  | n + 1, x => by
    let lhs : AbHom (amitsurObj B M (n + 1)).toAbGroup (amitsurObj B M (n + 3)).toAbGroup := {
      toFun := fun y => (amitsurDiff B M (n + 2)).toFun ((amitsurDiff B M (n + 1)).toFun y)
      map_zero := by rw [(amitsurDiff B M (n + 1)).map_zero, (amitsurDiff B M (n + 2)).map_zero]
      map_add := fun y₁ y₂ => by rw [(amitsurDiff B M (n + 1)).map_add, (amitsurDiff B M (n + 2)).map_add]
      map_neg := fun y => by rw [(amitsurDiff B M (n + 1)).map_neg, (amitsurDiff B M (n + 2)).map_neg]
    }
    let zeroH : AbHom (amitsurObj B M (n + 1)).toAbGroup (amitsurObj B M (n + 3)).toAbGroup := {
      toFun := fun _ => (amitsurObj B M (n + 3)).zero
      map_zero := rfl
      map_add := fun _ _ => ((amitsurObj B M (n + 3)).zero_add _).symm
      map_neg := fun _ => (ab_neg_zero (amitsurObj B M (n + 3)).toAbGroup).symm
    }
    have hpure0 : ∀ (N : Mod A) (b : B.Carrier), @tensorPure A N B.toMod N.zero b = (ModTensor A N B.toMod).zero := by
      intro N b
      let T := TensorAb A N B.toMod
      have h1 : @tensorPure A N B.toMod N.zero b = T.add (@tensorPure A N B.toMod N.zero b) (@tensorPure A N B.toMod N.zero b) := by
        have hr := Quot.sound (AbCong.rel (@TensorRel.add_left A N B.toMod N.zero N.zero b))
        rw [N.zero_add] at hr; exact hr
      have h2 := congrArg (T.add (T.neg (@tensorPure A N B.toMod N.zero b))) h1
      rw [T.add_left_neg, ← T.add_assoc, T.add_left_neg, T.zero_add] at h2
      exact h2.symm
    exact (tensor_eq_of_pure lhs zeroH (fun u b => by
      have hs1 := amitsurDiff_succ_pure B M n u b
      have hs2 := amitsurDiff_succ_pure B M (n + 1) ((amitsurDiff B M n).toFun u) b
      have hs3 := amitsurDiff_succ_pure B M (n + 1) (@tensorPure A (amitsurObj B M n) B.toMod u b) B.one
      have hstep : (amitsurDiff B M (n + 2)).toFun ((amitsurDiff B M (n + 1)).toFun (@tensorPure A (amitsurObj B M n) B.toMod u b)) =
          (amitsurObj B M (n + 3)).add
            ((amitsurDiff B M (n + 2)).toFun (@tensorPure A (amitsurObj B M (n + 1)) B.toMod ((amitsurDiff B M n).toFun u) b))
            (applySign (amitsurObj B M (n + 3)).toAbGroup (n + 1)
              ((amitsurDiff B M (n + 2)).toFun (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (@tensorPure A (amitsurObj B M n) B.toMod u b) B.one))) :=
        (congrArg (amitsurDiff B M (n + 2)).toFun hs1).trans
          (((amitsurDiff B M (n + 2)).map_add _ _).trans
            (congrArg ((amitsurObj B M (n + 3)).add _) (applySign_map (amitsurDiff B M (n + 2)).toAbHom (n + 1) _)))
      let G := (amitsurObj B M (n + 3)).toAbGroup
      let t1 : G.Carrier := @tensorPure A (amitsurObj B M (n + 2)) B.toMod (@tensorPure A (amitsurObj B M (n + 1)) B.toMod ((amitsurDiff B M n).toFun u) b) B.one
      let t2 : G.Carrier := @tensorPure A (amitsurObj B M (n + 2)) B.toMod (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (@tensorPure A (amitsurObj B M n) B.toMod u b) B.one) B.one
      have hterm1 : (amitsurDiff B M (n + 2)).toFun (@tensorPure A (amitsurObj B M (n + 1)) B.toMod ((amitsurDiff B M n).toFun u) b) =
          applySign G (n + 2) t1 := by
        have h2a : (amitsurDiff B M (n + 2)).toFun (@tensorPure A (amitsurObj B M (n + 1)) B.toMod ((amitsurDiff B M n).toFun u) b) =
            G.add (@tensorPure A (amitsurObj B M (n + 2)) B.toMod ((amitsurDiff B M (n + 1)).toFun ((amitsurDiff B M n).toFun u)) b)
              (applySign G (n + 2) t1) := hs2
        have h2b : @tensorPure A (amitsurObj B M (n + 2)) B.toMod ((amitsurDiff B M (n + 1)).toFun ((amitsurDiff B M n).toFun u)) b = G.zero :=
          (congrArg (fun z => @tensorPure A (amitsurObj B M (n + 2)) B.toMod z b) (amitsurDiff_comp_zero B M n u)).trans
            (hpure0 (amitsurObj B M (n + 2)) b)
        exact h2a.trans ((congrArg (fun z => G.add z (applySign G (n + 2) t1)) h2b).trans (G.zero_add _))
      have hterm2 : (amitsurDiff B M (n + 2)).toFun (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (@tensorPure A (amitsurObj B M n) B.toMod u b) B.one) =
          G.add (G.add t1 (applySign G (n + 1) t2)) (applySign G (n + 2) t2) := by
        have h3a : (amitsurDiff B M (n + 2)).toFun (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (@tensorPure A (amitsurObj B M n) B.toMod u b) B.one) =
            G.add (@tensorPure A (amitsurObj B M (n + 2)) B.toMod ((amitsurDiff B M (n + 1)).toFun (@tensorPure A (amitsurObj B M n) B.toMod u b)) B.one)
              (applySign G (n + 2) t2) := hs3
        have h3b : @tensorPure A (amitsurObj B M (n + 2)) B.toMod ((amitsurDiff B M (n + 1)).toFun (@tensorPure A (amitsurObj B M n) B.toMod u b)) B.one =
            G.add t1 (applySign G (n + 1) t2) := by
          have hadd_pure : @tensorPure A (amitsurObj B M (n + 2)) B.toMod
              ((amitsurObj B M (n + 2)).add (@tensorPure A (amitsurObj B M (n + 1)) B.toMod ((amitsurDiff B M n).toFun u) b)
                (applySign (amitsurObj B M (n + 2)).toAbGroup (n + 1) (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (@tensorPure A (amitsurObj B M n) B.toMod u b) B.one))) B.one =
              G.add t1 (@tensorPure A (amitsurObj B M (n + 2)) B.toMod
                (applySign (amitsurObj B M (n + 2)).toAbGroup (n + 1) (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (@tensorPure A (amitsurObj B M n) B.toMod u b) B.one)) B.one) :=
            Quot.sound (AbCong.rel (@TensorRel.add_left A (amitsurObj B M (n + 2)) B.toMod _ _ B.one))
          have hsign_tensor : @tensorPure A (amitsurObj B M (n + 2)) B.toMod
              (applySign (amitsurObj B M (n + 2)).toAbGroup (n + 1) (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (@tensorPure A (amitsurObj B M n) B.toMod u b) B.one)) B.one =
              applySign G (n + 1) t2 :=
            applySign_map (insertOneRight B (amitsurObj B M (n + 2))).toAbHom (n + 1) _
          exact (congrArg (fun z => @tensorPure A (amitsurObj B M (n + 2)) B.toMod z B.one) hs1).trans
            (hadd_pure.trans (congrArg (G.add t1) hsign_tensor))
        exact h3a.trans (congrArg (fun z => G.add z (applySign G (n + 2) t2)) h3b)
      change (amitsurDiff B M (n + 2)).toFun ((amitsurDiff B M (n + 1)).toFun (@tensorPure A (amitsurObj B M n) B.toMod u b)) = G.zero
      have h12 : G.add (applySign G (n + 2) t1) (G.add (G.add (applySign G (n + 1) t1) t2) (applySign G (n + 1) (applySign G (n + 2) t2))) = G.zero := by
        have hsign2 : applySign G (n + 1) (applySign G (n + 2) t2) = G.neg t2 := by
          dsimp only [applySign]
          have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
          rcases hmod with h | h
          · have h1 : (n + 1) % 2 = 1 := by omega
            have h2 : (n + 2) % 2 = 0 := by omega
            simp [h1, h2]
          · have h1 : (n + 1) % 2 = 0 := by omega
            have h2 : (n + 2) % 2 = 1 := by omega
            simp [h1, h2]
        rw [hsign2, G.add_assoc (applySign G (n + 1) t1), ab_add_right_neg, G.add_zero, applySign_succ_add]
      have hstep' : (amitsurDiff B M (n + 2)).toFun ((amitsurDiff B M (n + 1)).toFun (@tensorPure A (amitsurObj B M n) B.toMod u b)) =
          G.add (applySign G (n + 2) t1) (G.add (G.add (applySign G (n + 1) t1) t2) (applySign G (n + 1) (applySign G (n + 2) t2))) := by
        refine hstep.trans ?_
        change G.add ((amitsurDiff B M (n + 2)).toFun (@tensorPure A (amitsurObj B M (n + 1)) B.toMod ((amitsurDiff B M n).toFun u) b))
          (applySign G (n + 1) ((amitsurDiff B M (n + 2)).toFun (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (@tensorPure A (amitsurObj B M n) B.toMod u b) B.one))) = _
        rw [hterm1, hterm2, applySign_add, applySign_add, applySign_idem]
      exact hstep'.trans h12)).down x

/-! ## Part 1: Split Amitsur Acyclicity -/

private lemma part1 (A : CommRing) (B : Alg A) (M : Mod A) (hsec : HasAlgSection B) :
    (∃ h : ∀ n : Nat, ModHom (amitsurObj B M (n + 1)) (amitsurObj B M n),
      (∀ m, (h 0).toFun ((amitsurDiff B M 0).toFun m) = m) ∧
      (∀ n x,
        (amitsurObj B M (n + 1)).add
          ((h (n + 1)).toFun ((amitsurDiff B M (n + 1)).toFun x))
          ((amitsurDiff B M n).toFun ((h n).toFun x)) = x)) ∧
    (∀ m₁ m₂, (amitsurDiff B M 0).toFun m₁ = (amitsurDiff B M 0).toFun m₂ → m₁ = m₂) ∧
    (∀ n : Nat, IsModExactAt (amitsurDiff B M n) (amitsurDiff B M (n + 1))) := by
  rcases hsec with ⟨s, hs1, hs_add, hs_act⟩
  let h : ∀ n : Nat, ModHom (amitsurObj B M (n + 1)) (amitsurObj B M n) := fun n =>
    let liftH := tensorLift (A := A) (M := amitsurObj B M n) (N := B.toMod) (H := (amitsurObj B M n).toAbGroup)
      (fun x b => applySign (amitsurObj B M n).toAbGroup n ((amitsurObj B M n).act (s b) x))
      (fun x₁ x₂ b => by rw [(amitsurObj B M n).act_add, applySign_add])
      (fun x b₁ b₂ => by rw [hs_add, (amitsurObj B M n).add_act, applySign_add])
      (fun a x b => by
        dsimp only [Alg.toMod]
        rw [hs_act, ← (amitsurObj B M n).mul_act, A.mul_comm (s b) a])
    {
      toAbHom := liftH
      map_act := fun a y => (tensor_eq_of_pure
        { toFun := fun z => liftH.toFun ((ModTensor A (amitsurObj B M n) B.toMod).act a z)
          map_zero := by
            change liftH.toFun ((ModTensor A (amitsurObj B M n) B.toMod).act a (ModTensor A (amitsurObj B M n) B.toMod).zero) = _
            rw [mod_act_zero]; exact liftH.map_zero
          map_add := fun z₁ z₂ =>
            (congrArg liftH.toFun ((ModTensor A (amitsurObj B M n) B.toMod).act_add a z₁ z₂)).trans (liftH.map_add _ _)
          map_neg := fun z =>
            (congrArg liftH.toFun (mod_act_neg (ModTensor A (amitsurObj B M n) B.toMod) a z)).trans (liftH.map_neg _) }
        { toFun := fun z => (amitsurObj B M n).act a (liftH.toFun z)
          map_zero := by rw [liftH.map_zero, mod_act_zero]
          map_add := fun z₁ z₂ => by rw [liftH.map_add, (amitsurObj B M n).act_add]
          map_neg := fun z => by rw [liftH.map_neg, mod_act_neg] }
        (fun x b => by
          change applySign (amitsurObj B M n).toAbGroup n ((amitsurObj B M n).act (s b) ((amitsurObj B M n).act a x)) =
            (amitsurObj B M n).act a (applySign (amitsurObj B M n).toAbGroup n ((amitsurObj B M n).act (s b) x))
          rw [applySign_act, ← (amitsurObj B M n).mul_act, ← (amitsurObj B M n).mul_act, A.mul_comm (s b) a])).down y
    }
  have hh0 : ∀ m, (h 0).toFun ((amitsurDiff B M 0).toFun m) = m := fun m => by
    have h0 : (amitsurDiff B M 0).toFun m = @tensorPure A M B.toMod m B.one := amitsurDiff_zero B M m
    refine (congrArg (h 0).toFun h0).trans ?_
    exact (congrArg (fun a => M.act a m) hs1).trans (M.one_act m)
  have hhtpy : ∀ n x,
      (amitsurObj B M (n + 1)).add
        ((h (n + 1)).toFun ((amitsurDiff B M (n + 1)).toFun x))
        ((amitsurDiff B M n).toFun ((h n).toFun x)) = x := fun n => by
    let lhs : AbHom (amitsurObj B M (n + 1)).toAbGroup (amitsurObj B M (n + 1)).toAbGroup := {
      toFun := fun x => (amitsurObj B M (n + 1)).add
        ((h (n + 1)).toFun ((amitsurDiff B M (n + 1)).toFun x))
        ((amitsurDiff B M n).toFun ((h n).toFun x))
      map_zero := by
        rw [(amitsurDiff B M (n + 1)).map_zero, (h (n + 1)).map_zero, (h n).map_zero,
            (amitsurDiff B M n).map_zero, (amitsurObj B M (n + 1)).zero_add]
      map_add := fun x₁ x₂ => by
        rw [(amitsurDiff B M (n + 1)).map_add, (h (n + 1)).map_add, (h n).map_add,
            (amitsurDiff B M n).map_add]
        exact ab_add_four (amitsurObj B M (n + 1)).toAbGroup _ _ _ _
      map_neg := fun x => by
        rw [(amitsurDiff B M (n + 1)).map_neg, (h (n + 1)).map_neg, (h n).map_neg,
            (amitsurDiff B M n).map_neg, ab_neg_add]
    }
    let idH : AbHom (amitsurObj B M (n + 1)).toAbGroup (amitsurObj B M (n + 1)).toAbGroup := {
      toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl
    }
    intro x
    exact (tensor_eq_of_pure lhs idH (fun u b => by
      have hs := amitsurDiff_succ_pure B M n u b
      have h1 : (h (n + 1)).toFun ((amitsurDiff B M (n + 1)).toFun (@tensorPure A (amitsurObj B M n) B.toMod u b)) =
          (amitsurObj B M (n + 1)).add
            ((h (n + 1)).toFun (@tensorPure A (amitsurObj B M (n + 1)) B.toMod ((amitsurDiff B M n).toFun u) b))
            (applySign (amitsurObj B M (n + 1)).toAbGroup (n + 1)
              ((h (n + 1)).toFun (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (@tensorPure A (amitsurObj B M n) B.toMod u b) B.one))) :=
        (congrArg (h (n + 1)).toFun hs).trans
          (((h (n + 1)).map_add _ _).trans
            (congrArg ((amitsurObj B M (n + 1)).add _) (applySign_map (h (n + 1)).toAbHom (n + 1) _)))
      let p : (amitsurObj B M (n + 1)).Carrier := @tensorPure A (amitsurObj B M n) B.toMod u b
      change (amitsurObj B M (n + 1)).add
        ((h (n + 1)).toFun ((amitsurDiff B M (n + 1)).toFun p))
        ((amitsurDiff B M n).toFun ((h n).toFun p)) = p
      rw [h1]
      change (amitsurObj B M (n + 1)).add
        ((amitsurObj B M (n + 1)).add
          (applySign (amitsurObj B M (n + 1)).toAbGroup (n + 1) ((amitsurObj B M (n + 1)).act (s b) ((amitsurDiff B M n).toFun u)))
          (applySign (amitsurObj B M (n + 1)).toAbGroup (n + 1)
            (applySign (amitsurObj B M (n + 1)).toAbGroup (n + 1) ((amitsurObj B M (n + 1)).act (s B.one) p))))
        ((amitsurDiff B M n).toFun (applySign (amitsurObj B M n).toAbGroup n ((amitsurObj B M n).act (s b) u))) = p
      rw [applySign_idem, hs1, (amitsurObj B M (n + 1)).one_act,
          applySign_map (amitsurDiff B M n).toAbHom, (amitsurDiff B M n).map_act,
          (amitsurObj B M (n + 1)).add_comm (applySign _ (n + 1) _),
          (amitsurObj B M (n + 1)).add_assoc, applySign_succ_add, (amitsurObj B M (n + 1)).add_zero])).down x
  have hinj : ∀ m₁ m₂, (amitsurDiff B M 0).toFun m₁ = (amitsurDiff B M 0).toFun m₂ → m₁ = m₂ :=
    fun m₁ m₂ heq => (hh0 m₁).symm.trans ((congrArg (h 0).toFun heq).trans (hh0 m₂))
  have hexact : ∀ n : Nat, IsModExactAt (amitsurDiff B M n) (amitsurDiff B M (n + 1)) := by
    intro n x
    constructor
    · intro hx
      refine ⟨(h n).toFun x, ?_⟩
      have h1 := hhtpy n x
      rw [hx, (h (n + 1)).map_zero, (amitsurObj B M (n + 1)).zero_add] at h1
      exact h1
    · rintro ⟨y, rfl⟩
      exact amitsurDiff_comp_zero B M n y
  exact ⟨⟨h, hh0, hhtpy⟩, hinj, hexact⟩

/-! ## Part 2: Faithfully Flat Descent -/

/-- Zero module over `A`. -/
private def zeroMod (A : CommRing) : Mod A where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl
  act := fun _ _ => PUnit.unit
  act_add := fun _ _ _ => rfl
  add_act := fun _ _ _ => rfl
  mul_act := fun _ _ _ => rfl
  one_act := fun _ => rfl

/-- Kernel submodule of a `ModHom`. -/
private def modKer {A : CommRing} {M N : Mod A} (f : ModHom M N) : Mod A where
  Carrier := { x : M.Carrier // f.toFun x = N.zero }
  zero := ⟨M.zero, f.map_zero⟩
  add := fun x y => ⟨M.add x.1 y.1, by rw [f.map_add, x.2, y.2, N.zero_add]⟩
  neg := fun x => ⟨M.neg x.1, by rw [f.map_neg, x.2, ab_neg_zero]⟩
  add_assoc := fun a b c => Subtype.ext (M.add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext (M.zero_add a.1)
  add_zero := fun a => Subtype.ext (M.add_zero a.1)
  add_left_neg := fun a => Subtype.ext (M.add_left_neg a.1)
  add_comm := fun a b => Subtype.ext (M.add_comm a.1 b.1)
  act := fun r x => ⟨M.act r x.1, by rw [f.map_act, x.2, mod_act_zero]⟩
  act_add := fun r x y => Subtype.ext (M.act_add r x.1 y.1)
  add_act := fun r s x => Subtype.ext (M.add_act r s x.1)
  mul_act := fun r s x => Subtype.ext (M.mul_act r s x.1)
  one_act := fun x => Subtype.ext (M.one_act x.1)

private def modKerIncl {A : CommRing} {M N : Mod A} (f : ModHom M N) : ModHom (modKer f) M where
  toFun := fun x => x.1
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_act := fun _ _ => rfl

private def modHomZero {A : CommRing} (M N : Mod A) : ModHom M N where
  toFun := fun _ => N.zero
  map_zero := rfl
  map_add := fun _ _ => (N.zero_add N.zero).symm
  map_neg := fun _ => (ab_neg_zero N.toAbGroup).symm
  map_act := fun r _ => (mod_act_zero N r).symm

/-- Exactness of `0 → ker f → M → N`: if `f ⊗ id_B` is injective and `B` is faithfully flat, then `f` is injective. -/
private lemma faithfullyFlat_reflects_inj {A : CommRing} {B : Alg A} (hff : IsFaithfullyFlat B)
    {M N : Mod A} (f : ModHom M N)
    (hinjB : ∀ x y, (modTensorMap f (ModHom.id B.toMod)).toFun x = (modTensorMap f (ModHom.id B.toMod)).toFun y → x = y) :
    ∀ x y, f.toFun x = f.toFun y → x = y := by
  have hex0 : IsModExactAt (modHomZero (zeroMod A) (modKer f)) (modKerIncl f) := by
    intro x; constructor
    · intro hx; exact ⟨PUnit.unit, Subtype.ext hx.symm⟩
    · rintro ⟨_, rfl⟩; rfl
  have hex1 : IsModExactAt (modKerIncl f) f := by
    intro x; constructor
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩; exact y.2
  have hex0B := hff.1 (modHomZero (zeroMod A) (modKer f)) (modKerIncl f) hex0
  have hex1B := hff.1 (modKerIncl f) f hex1
  have hkerB0 : IsZeroMod (ModTensor A (modKer f) B.toMod) := by
    intro z
    have hfz : (modTensorMap f (ModHom.id B.toMod)).toFun ((modTensorMap (modKerIncl f) (ModHom.id B.toMod)).toFun z) =
        (ModTensor A N B.toMod).zero := (hex1B _).mpr ⟨z, rfl⟩
    have hiz : (modTensorMap (modKerIncl f) (ModHom.id B.toMod)).toFun z = (ModTensor A M B.toMod).zero :=
      hinjB _ _ (hfz.trans (modTensorMap f (ModHom.id B.toMod)).map_zero.symm)
    obtain ⟨w, hw⟩ := (hex0B z).mp hiz
    have hw0 : w = (ModTensor A (zeroMod A) B.toMod).zero := by
      let idH : AbHom (ModTensor A (zeroMod A) B.toMod).toAbGroup (ModTensor A (zeroMod A) B.toMod).toAbGroup :=
        { toFun := fun t => t, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
      let zH : AbHom (ModTensor A (zeroMod A) B.toMod).toAbGroup (ModTensor A (zeroMod A) B.toMod).toAbGroup :=
        { toFun := fun _ => (ModTensor A (zeroMod A) B.toMod).zero, map_zero := rfl,
          map_add := fun _ _ => ((ModTensor A (zeroMod A) B.toMod).zero_add _).symm,
          map_neg := fun _ => (ab_neg_zero (ModTensor A (zeroMod A) B.toMod).toAbGroup).symm }
      exact (tensor_eq_of_pure idH zH (fun u b => by
        let T := TensorAb A (zeroMod A) B.toMod
        have h1 : @tensorPure A (zeroMod A) B.toMod u b =
            T.add (@tensorPure A (zeroMod A) B.toMod u b) (@tensorPure A (zeroMod A) B.toMod u b) :=
          Quot.sound (AbCong.rel (@TensorRel.add_left A (zeroMod A) B.toMod u u b))
        have h2 := congrArg (T.add (T.neg (@tensorPure A (zeroMod A) B.toMod u b))) h1
        rw [T.add_left_neg, ← T.add_assoc, T.add_left_neg, T.zero_add] at h2
        exact h2.symm)).down w
    rw [← hw, hw0, (modTensorMap (modHomZero (zeroMod A) (modKer f)) (ModHom.id B.toMod)).map_zero]
  have hker0 : IsZeroMod (modKer f) := hff.2 (modKer f) hkerB0
  intro x y hxy
  have hsub : f.toFun (M.add x (M.neg y)) = N.zero := by
    rw [f.map_add, f.map_neg, hxy, ab_add_right_neg]
  have h0 : (⟨M.add x (M.neg y), hsub⟩ : (modKer f).Carrier) = (modKer f).zero := hker0 _
  exact ab_eq_of_sub_zero M.toAbGroup (congrArg Subtype.val h0)

/-- Quotient module `M / im(f)` for `f : L → M`. -/
private def modCoker {A : CommRing} {L M : Mod A} (f : ModHom L M) : Mod A :=
  let r : M.Carrier → M.Carrier → Prop := fun x y => ∃ l : L.Carrier, M.add x (M.neg y) = f.toFun l
  let Q := AbQuot M.toAbGroup r
  let mk : M.Carrier → Q.Carrier := fun x => Quot.mk (AbCong (G := M.toAbGroup) r) x
  {
    toAbGroup := Q
    act := fun a => (abQuotLift (G := M.toAbGroup) (H := Q) (r := r)
      { toFun := fun x => mk (M.act a x)
        map_zero := by change mk (M.act a M.zero) = mk M.zero; rw [mod_act_zero]
        map_add := fun x y => by change mk (M.act a (M.add x y)) = mk (M.add (M.act a x) (M.act a y)); rw [M.act_add]
        map_neg := fun x => by change mk (M.act a (M.neg x)) = mk (M.neg (M.act a x)); rw [mod_act_neg] }
      (fun x y ⟨l, hl⟩ => Quot.sound (AbCong.rel ⟨L.act a l, by
        rw [f.map_act, ← hl, M.act_add, mod_act_neg]⟩))).toFun
    act_add := fun a x y => Quot.inductionOn x fun x' => Quot.inductionOn y fun y' => by
      change mk (M.act a (M.add x' y')) = mk (M.add (M.act a x') (M.act a y'))
      rw [M.act_add]
    add_act := fun a b x => Quot.inductionOn x fun x' => by
      change mk (M.act (A.add a b) x') = mk (M.add (M.act a x') (M.act b x'))
      rw [M.add_act]
    mul_act := fun a b x => Quot.inductionOn x fun x' => by
      change mk (M.act (A.mul a b) x') = mk (M.act a (M.act b x'))
      rw [M.mul_act]
    one_act := fun x => Quot.inductionOn x fun x' => by
      change mk (M.act A.one x') = mk x'
      rw [M.one_act]
  }

private def modCokerProj {A : CommRing} {L M : Mod A} (f : ModHom L M) : ModHom M (modCoker f) where
  toFun := fun x => Quot.mk _ x
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_act := fun _ _ => rfl

/-- If `g ∘ f = 0`, `B` is faithfully flat, and `(f ⊗ id_B, g ⊗ id_B)` is exact, then `(f, g)` is exact. -/
private lemma faithfullyFlat_reflects_exact {A : CommRing} {B : Alg A} (hff : IsFaithfullyFlat B)
    {L M N : Mod A} (f : ModHom L M) (g : ModHom M N)
    (hcomp : ∀ l, g.toFun (f.toFun l) = N.zero)
    (hexB : IsModExactAt (modTensorMap f (ModHom.id B.toMod)) (modTensorMap g (ModHom.id B.toMod))) :
    IsModExactAt f g := by
  -- Build `f' : L → modKer g` and `H = modCoker f'`, and show `H ⊗ B = 0`!
  let f' : ModHom L (modKer g) := {
    toFun := fun l => ⟨f.toFun l, hcomp l⟩
    map_zero := Subtype.ext f.map_zero
    map_add := fun l₁ l₂ => Subtype.ext (f.map_add l₁ l₂)
    map_neg := fun l => Subtype.ext (f.map_neg l)
    map_act := fun a l => Subtype.ext (f.map_act a l)
  }
  have hex_coker : IsModExactAt f' (modCokerProj f') := by
    let r : (modKer g).Carrier → (modKer g).Carrier → Prop :=
      fun x y => ∃ l : L.Carrier, (modKer g).add x ((modKer g).neg y) = f'.toFun l
    have hrel_eq : ∀ x y, AbCong (G := (modKer g).toAbGroup) r x y → r x y := by
      intro x y h
      induction h with
      | rel hxy => exact hxy
      | refl a => exact ⟨L.zero, by rw [f'.map_zero, ab_add_right_neg]⟩
      | symm _ ih =>
        rcases ih with ⟨l, hl⟩
        exact ⟨L.neg l, by
          rw [f'.map_neg, ← hl, ab_neg_add, ab_neg_neg, (modKer g).add_comm]⟩
      | trans _ _ ih1 ih2 =>
        rcases ih1 with ⟨l1, h1⟩; rcases ih2 with ⟨l2, h2⟩
        exact ⟨L.add l1 l2, by
          rw [f'.map_add, ← h1, ← h2, (modKer g).add_assoc, ← (modKer g).add_assoc ((modKer g).neg _),
              (modKer g).add_left_neg, (modKer g).zero_add]⟩
      | add_congr _ _ ih1 ih2 =>
        rcases ih1 with ⟨l1, h1⟩; rcases ih2 with ⟨l2, h2⟩
        exact ⟨L.add l1 l2, by
          rw [f'.map_add, ← h1, ← h2, ab_neg_add]
          exact ab_add_four (modKer g).toAbGroup _ _ _ _⟩
      | neg_congr _ ih =>
        rcases ih with ⟨l, hl⟩
        exact ⟨L.neg l, by rw [f'.map_neg, ← hl, ab_neg_add]⟩
    have hquot_exact : ∀ x y, Quot.mk (AbCong (G := (modKer g).toAbGroup) r) x = Quot.mk (AbCong (G := (modKer g).toAbGroup) r) y → r x y := fun x y h => by
      have heq : Equivalence (AbCong (G := (modKer g).toAbGroup) r) := ⟨AbCong.refl, AbCong.symm, AbCong.trans⟩
      let P : Quot (AbCong (G := (modKer g).toAbGroup) r) → Prop := Quot.lift (AbCong (G := (modKer g).toAbGroup) r x)
        (fun a b hab => propext ⟨fun hxa => heq.trans hxa hab, fun hxb => heq.trans hxb (heq.symm hab)⟩)
      exact hrel_eq x y ((congrArg P h).mp (AbCong.refl x))
    intro x; constructor
    · intro hx
      obtain ⟨l, hl⟩ := hquot_exact x (modKer g).zero hx
      rw [ab_neg_zero, (modKer g).add_zero] at hl
      exact ⟨l, hl.symm⟩
    · rintro ⟨l, rfl⟩
      exact Quot.sound (AbCong.rel ⟨l, by rw [ab_neg_zero, (modKer g).add_zero]⟩)
  have hex_coker0 : IsModExactAt (modCokerProj f') (modHomZero (modCoker f') (zeroMod A)) := by
    intro q; constructor
    · intro _; exact Quot.inductionOn q fun x => ⟨x, rfl⟩
    · intro _; rfl
  have hex_ker : IsModExactAt (modKerIncl g) g := by
    intro x; constructor
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩; exact y.2
  have hex_kerB := hff.1 (modKerIncl g) g hex_ker
  have hex_cokerB := hff.1 f' (modCokerProj f') hex_coker
  have hex_coker0B := hff.1 (modCokerProj f') (modHomZero (modCoker f') (zeroMod A)) hex_coker0
  have hH_zeroB : IsZeroMod (ModTensor A (modCoker f') B.toMod) := by
    intro z
    have h0 : (modTensorMap (modHomZero (modCoker f') (zeroMod A)) (ModHom.id B.toMod)).toFun z =
        (ModTensor A (zeroMod A) B.toMod).zero := by
      let idH : AbHom (ModTensor A (zeroMod A) B.toMod).toAbGroup (ModTensor A (zeroMod A) B.toMod).toAbGroup :=
        { toFun := fun t => t, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
      let zH : AbHom (ModTensor A (zeroMod A) B.toMod).toAbGroup (ModTensor A (zeroMod A) B.toMod).toAbGroup :=
        { toFun := fun _ => (ModTensor A (zeroMod A) B.toMod).zero, map_zero := rfl,
          map_add := fun _ _ => ((ModTensor A (zeroMod A) B.toMod).zero_add _).symm,
          map_neg := fun _ => (ab_neg_zero (ModTensor A (zeroMod A) B.toMod).toAbGroup).symm }
      exact (tensor_eq_of_pure idH zH (fun u b => by
        let T := TensorAb A (zeroMod A) B.toMod
        have h1 : @tensorPure A (zeroMod A) B.toMod u b =
            T.add (@tensorPure A (zeroMod A) B.toMod u b) (@tensorPure A (zeroMod A) B.toMod u b) :=
          Quot.sound (AbCong.rel (@TensorRel.add_left A (zeroMod A) B.toMod u u b))
        have h2 := congrArg (T.add (T.neg (@tensorPure A (zeroMod A) B.toMod u b))) h1
        rw [T.add_left_neg, ← T.add_assoc, T.add_left_neg, T.zero_add] at h2
        exact h2.symm)).down _
    obtain ⟨w, hw⟩ := (hex_coker0B z).mp h0
    -- `w ∈ (modKer g) ⊗ B`, so `g ⊗ id (incl ⊗ id w) = 0`, hence `incl ⊗ id w = f ⊗ id u = incl ⊗ id (f' ⊗ id u)`!
    -- Since `incl ⊗ id` is injective (flatness on `0 → ker g → M`), `w = f' ⊗ id u`, so `z = proj ⊗ id (f' ⊗ id u) = 0`!
    have hex_incl0 : IsModExactAt (modHomZero (zeroMod A) (modKer g)) (modKerIncl g) := by
      intro x; constructor
      · intro hx; exact ⟨PUnit.unit, Subtype.ext hx.symm⟩
      · rintro ⟨_, rfl⟩; rfl
    have hex_incl0B := hff.1 (modHomZero (zeroMod A) (modKer g)) (modKerIncl g) hex_incl0
    have hgw : (modTensorMap g (ModHom.id B.toMod)).toFun ((modTensorMap (modKerIncl g) (ModHom.id B.toMod)).toFun w) =
        (ModTensor A N B.toMod).zero := (hex_kerB _).mpr ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := (hexB _).mp hgw
    have hcomp_eq : (modTensorMap (modKerIncl g) (ModHom.id B.toMod)).toFun ((modTensorMap f' (ModHom.id B.toMod)).toFun u) =
        (modTensorMap f (ModHom.id B.toMod)).toFun u :=
      modTensor_eq_of_pure
        { toFun := fun t => (modTensorMap (modKerIncl g) (ModHom.id B.toMod)).toFun ((modTensorMap f' (ModHom.id B.toMod)).toFun t)
          map_zero := by rw [(modTensorMap f' (ModHom.id B.toMod)).map_zero, (modTensorMap (modKerIncl g) (ModHom.id B.toMod)).map_zero]
          map_add := fun t₁ t₂ => by rw [(modTensorMap f' (ModHom.id B.toMod)).map_add, (modTensorMap (modKerIncl g) (ModHom.id B.toMod)).map_add]
          map_neg := fun t => by rw [(modTensorMap f' (ModHom.id B.toMod)).map_neg, (modTensorMap (modKerIncl g) (ModHom.id B.toMod)).map_neg] }
        (modTensorMap f (ModHom.id B.toMod)).toAbHom
        (fun _ _ => rfl) u
    have hdiff0 : (modTensorMap (modKerIncl g) (ModHom.id B.toMod)).toFun
        ((ModTensor A (modKer g) B.toMod).add w ((ModTensor A (modKer g) B.toMod).neg ((modTensorMap f' (ModHom.id B.toMod)).toFun u))) =
        (ModTensor A M B.toMod).zero := by
      rw [(modTensorMap (modKerIncl g) (ModHom.id B.toMod)).map_add,
          (modTensorMap (modKerIncl g) (ModHom.id B.toMod)).map_neg, hcomp_eq, hu, ab_add_right_neg]
    obtain ⟨v, hv⟩ := (hex_incl0B _).mp hdiff0
    have hv0 : v = (ModTensor A (zeroMod A) B.toMod).zero := by
      let idH : AbHom (ModTensor A (zeroMod A) B.toMod).toAbGroup (ModTensor A (zeroMod A) B.toMod).toAbGroup :=
        { toFun := fun t => t, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
      let zH : AbHom (ModTensor A (zeroMod A) B.toMod).toAbGroup (ModTensor A (zeroMod A) B.toMod).toAbGroup :=
        { toFun := fun _ => (ModTensor A (zeroMod A) B.toMod).zero, map_zero := rfl,
          map_add := fun _ _ => ((ModTensor A (zeroMod A) B.toMod).zero_add _).symm,
          map_neg := fun _ => (ab_neg_zero (ModTensor A (zeroMod A) B.toMod).toAbGroup).symm }
      exact (tensor_eq_of_pure idH zH (fun a b => by
        let T := TensorAb A (zeroMod A) B.toMod
        have h1 : @tensorPure A (zeroMod A) B.toMod a b =
            T.add (@tensorPure A (zeroMod A) B.toMod a b) (@tensorPure A (zeroMod A) B.toMod a b) :=
          Quot.sound (AbCong.rel (@TensorRel.add_left A (zeroMod A) B.toMod a a b))
        have h2 := congrArg (T.add (T.neg (@tensorPure A (zeroMod A) B.toMod a b))) h1
        rw [T.add_left_neg, ← T.add_assoc, T.add_left_neg, T.zero_add] at h2
        exact h2.symm)).down v
    rw [hv0, (modTensorMap (modHomZero (zeroMod A) (modKer g)) (ModHom.id B.toMod)).map_zero] at hv
    have hw_eq : w = (modTensorMap f' (ModHom.id B.toMod)).toFun u :=
      ab_eq_of_sub_zero (ModTensor A (modKer g) B.toMod).toAbGroup hv.symm
    rw [← hw, hw_eq]
    exact (hex_cokerB _).mpr ⟨u, rfl⟩
  have hH_zero : IsZeroMod (modCoker f') := hff.2 (modCoker f') hH_zeroB
  intro x; constructor
  · intro hx
    have h0 : (modCokerProj f').toFun ⟨x, hx⟩ = (modCoker f').zero := hH_zero _
    obtain ⟨l, hl⟩ := (hex_coker ⟨x, hx⟩).mp h0
    exact ⟨l, congrArg Subtype.val hl⟩
  · rintro ⟨l, rfl⟩; exact hcomp l

private lemma tensorPure_add_left {A : CommRing} {M N : Mod A} (m₁ m₂ : M.Carrier) (n : N.Carrier) :
    @tensorPure A M N (M.add m₁ m₂) n = (ModTensor A M N).add (@tensorPure A M N m₁ n) (@tensorPure A M N m₂ n) :=
  Quot.sound (AbCong.rel (@TensorRel.add_left A M N m₁ m₂ n))

private lemma tensorPure_add_right {A : CommRing} {M N : Mod A} (m : M.Carrier) (n₁ n₂ : N.Carrier) :
    @tensorPure A M N m (N.add n₁ n₂) = (ModTensor A M N).add (@tensorPure A M N m n₁) (@tensorPure A M N m n₂) :=
  Quot.sound (AbCong.rel (@TensorRel.add_right A M N m n₁ n₂))

private lemma tensorPure_act_compat {A : CommRing} {M N : Mod A} (a : A.Carrier) (m : M.Carrier) (n : N.Carrier) :
    @tensorPure A M N (M.act a m) n = @tensorPure A M N m (N.act a n) :=
  Quot.sound (AbCong.rel (@TensorRel.act_mid A M N a m n))

private def tensorPureRightHom {A : CommRing} (M N : Mod A) (n : N.Carrier) :
    AbHom M.toAbGroup (ModTensor A M N).toAbGroup where
  toFun := fun m => @tensorPure A M N m n
  map_zero := by
    let T := TensorAb A M N
    have h1 : @tensorPure A M N M.zero n = T.add (@tensorPure A M N M.zero n) (@tensorPure A M N M.zero n) := by
      have hr := Quot.sound (AbCong.rel (@TensorRel.add_left A M N M.zero M.zero n))
      rw [M.zero_add] at hr; exact hr
    have h2 := congrArg (T.add (T.neg (@tensorPure A M N M.zero n))) h1
    rw [T.add_left_neg, ← T.add_assoc, T.add_left_neg, T.zero_add] at h2
    exact h2.symm
  map_add := fun m₁ m₂ => tensorPure_add_left m₁ m₂ n
  map_neg := fun m => by
    let T := TensorAb A M N
    have h0 : @tensorPure A M N M.zero n = T.zero := by
      have h1 : @tensorPure A M N M.zero n = T.add (@tensorPure A M N M.zero n) (@tensorPure A M N M.zero n) := by
        have hr := Quot.sound (AbCong.rel (@TensorRel.add_left A M N M.zero M.zero n))
        rw [M.zero_add] at hr; exact hr
      have h2 := congrArg (T.add (T.neg (@tensorPure A M N M.zero n))) h1
      rw [T.add_left_neg, ← T.add_assoc, T.add_left_neg, T.zero_add] at h2
      exact h2.symm
    have hsum : T.add (@tensorPure A M N (M.neg m) n) (@tensorPure A M N m n) = T.zero := by
      have hr := Quot.sound (AbCong.rel (@TensorRel.add_left A M N (M.neg m) m n))
      rw [M.add_left_neg] at hr
      exact hr.symm.trans h0
    have h2 := congrArg (fun q => T.add q (T.neg (@tensorPure A M N m n))) hsum
    rw [T.add_assoc, ab_add_right_neg, T.add_zero, T.zero_add] at h2
    exact h2

/-- Contracting homotopy on `(amitsurObj B M n) ⊗ B` using multiplication `B × B → B`. -/
private lemma amitsur_tensor_exact {A : CommRing} (B : Alg A) (M : Mod A) :
    (∀ x y, (modTensorMap (amitsurDiff B M 0) (ModHom.id B.toMod)).toFun x =
            (modTensorMap (amitsurDiff B M 0) (ModHom.id B.toMod)).toFun y → x = y) ∧
    (∀ n : Nat, IsModExactAt
      (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod))
      (modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod))) := by
  let inner : ∀ (n : Nat), B.Carrier → AbHom (amitsurObj B M (n + 1)).toAbGroup
      (ModTensor A (amitsurObj B M n) B.toMod).toAbGroup := fun n b₂ =>
    tensorLift (A := A) (M := amitsurObj B M n) (N := B.toMod)
      (H := (ModTensor A (amitsurObj B M n) B.toMod).toAbGroup)
      (fun x b₁ => applySign (ModTensor A (amitsurObj B M n) B.toMod).toAbGroup n
        (@tensorPure A (amitsurObj B M n) B.toMod x (B.mul b₁ b₂)))
      (fun x₁ x₂ b₁ => (congrArg (applySign (ModTensor A (amitsurObj B M n) B.toMod).toAbGroup n) (tensorPure_add_left (N := B.toMod) x₁ x₂ (B.mul b₁ b₂))).trans (applySign_add (ModTensor A (amitsurObj B M n) B.toMod).toAbGroup n _ _))
      (fun x b₁ b₁' => (congrArg (fun b => applySign (ModTensor A (amitsurObj B M n) B.toMod).toAbGroup n (@tensorPure A (amitsurObj B M n) B.toMod x b)) (B.right_distrib b₁ b₁' b₂)).trans
        ((congrArg (applySign (ModTensor A (amitsurObj B M n) B.toMod).toAbGroup n) (tensorPure_add_right (N := B.toMod) x (B.mul b₁ b₂) (B.mul b₁' b₂))).trans
          (applySign_add (ModTensor A (amitsurObj B M n) B.toMod).toAbGroup n _ _)))
      (fun a x b₁ => by dsimp only [Alg.toMod]; rw [B.mul_assoc, tensorPure_act_compat])
  let hB : ∀ n : Nat, AbHom (ModTensor A (amitsurObj B M (n + 1)) B.toMod).toAbGroup
      (ModTensor A (amitsurObj B M n) B.toMod).toAbGroup := fun n =>
    tensorLift (A := A) (M := amitsurObj B M (n + 1)) (N := B.toMod)
      (H := (ModTensor A (amitsurObj B M n) B.toMod).toAbGroup)
      (fun u b₂ => (inner n b₂).toFun u)
      (fun u₁ u₂ b₂ => (inner n b₂).map_add u₁ u₂)
      (fun u b₂ b₂' => amitsurObj_eq_of_pure
        (inner n (B.add b₂ b₂'))
        { toFun := fun v => (ModTensor A (amitsurObj B M n) B.toMod).add
            ((inner n b₂).toFun v) ((inner n b₂').toFun v)
          map_zero := by rw [(inner n b₂).map_zero, (inner n b₂').map_zero, (ModTensor A (amitsurObj B M n) B.toMod).zero_add]
          map_add := fun v₁ v₂ => by
            rw [(inner n b₂).map_add, (inner n b₂').map_add]
            exact ab_add_four (ModTensor A (amitsurObj B M n) B.toMod).toAbGroup _ _ _ _
          map_neg := fun v => by rw [(inner n b₂).map_neg, (inner n b₂').map_neg, ab_neg_add] }
        (fun x b₁ => by
          change applySign _ n (@tensorPure A (amitsurObj B M n) B.toMod x (B.mul b₁ (B.add b₂ b₂'))) =
            (ModTensor A (amitsurObj B M n) B.toMod).add
              (applySign _ n (@tensorPure A (amitsurObj B M n) B.toMod x (B.mul b₁ b₂)))
              (applySign _ n (@tensorPure A (amitsurObj B M n) B.toMod x (B.mul b₁ b₂')))
          exact (congrArg (fun b => applySign (ModTensor A (amitsurObj B M n) B.toMod).toAbGroup n (@tensorPure A (amitsurObj B M n) B.toMod x b)) (B.left_distrib b₁ b₂ b₂')).trans
            ((congrArg (applySign (ModTensor A (amitsurObj B M n) B.toMod).toAbGroup n) (tensorPure_add_right (N := B.toMod) x (B.mul b₁ b₂) (B.mul b₁ b₂'))).trans
              (applySign_add (ModTensor A (amitsurObj B M n) B.toMod).toAbGroup n _ _))) u)
      (fun a u b₂ => (tensor_eq_of_pure
        { toFun := fun v => (inner n b₂).toFun ((ModTensor A (amitsurObj B M n) B.toMod).act a v)
          map_zero := (congrArg (inner n b₂).toFun (mod_act_zero (ModTensor A (amitsurObj B M n) B.toMod) a)).trans (inner n b₂).map_zero
          map_add := fun v₁ v₂ =>
            (congrArg (inner n b₂).toFun ((ModTensor A (amitsurObj B M n) B.toMod).act_add a v₁ v₂)).trans ((inner n b₂).map_add _ _)
          map_neg := fun v =>
            (congrArg (inner n b₂).toFun (mod_act_neg (ModTensor A (amitsurObj B M n) B.toMod) a v)).trans ((inner n b₂).map_neg _) }
        (inner n (B.mul (B.algMap a) b₂))
        (fun x b₁ => by
          change applySign _ n (@tensorPure A (amitsurObj B M n) B.toMod ((amitsurObj B M n).act a x) (B.mul b₁ b₂)) =
            applySign _ n (@tensorPure A (amitsurObj B M n) B.toMod x (B.mul b₁ (B.mul (B.algMap a) b₂)))
          have hmul : B.mul b₁ (B.mul (B.algMap a) b₂) = B.mul (B.algMap a) (B.mul b₁ b₂) := by
            rw [← B.mul_assoc, B.mul_comm b₁ (B.algMap a), B.mul_assoc]
          rw [hmul, tensorPure_act_compat])).down u)
  have hhB0 : ∀ z, (hB 0).toFun ((modTensorMap (amitsurDiff B M 0) (ModHom.id B.toMod)).toFun z) = z := fun z =>
    modTensor_eq_of_pure
      { toFun := fun t => (hB 0).toFun ((modTensorMap (amitsurDiff B M 0) (ModHom.id B.toMod)).toFun t)
        map_zero := by rw [(modTensorMap (amitsurDiff B M 0) (ModHom.id B.toMod)).map_zero, (hB 0).map_zero]
        map_add := fun t₁ t₂ => by rw [(modTensorMap (amitsurDiff B M 0) (ModHom.id B.toMod)).map_add, (hB 0).map_add]
        map_neg := fun t => by rw [(modTensorMap (amitsurDiff B M 0) (ModHom.id B.toMod)).map_neg, (hB 0).map_neg] }
      { toFun := fun t => t, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
      (fun m b => by
        change (hB 0).toFun (@tensorPure A (amitsurObj B M 1) B.toMod ((amitsurDiff B M 0).toFun m) b) = @tensorPure A M B.toMod m b
        have h0 := amitsurDiff_zero B M m
        refine (congrArg (fun w => (hB 0).toFun (@tensorPure A (amitsurObj B M 1) B.toMod w b)) h0).trans ?_
        change applySign (ModTensor A M B.toMod).toAbGroup 0 (@tensorPure A M B.toMod m (B.mul B.one b)) =
          @tensorPure A M B.toMod m b
        rw [B.one_mul]; rfl) z
  have hhB : ∀ n z,
      (ModTensor A (amitsurObj B M (n + 1)) B.toMod).add
        ((hB (n + 1)).toFun ((modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod)).toFun z))
        ((modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toFun ((hB n).toFun z)) = z := fun n z =>
    modTensor_eq_of_pure
      { toFun := fun t => (ModTensor A (amitsurObj B M (n + 1)) B.toMod).add
          ((hB (n + 1)).toFun ((modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod)).toFun t))
          ((modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toFun ((hB n).toFun t))
        map_zero := by
          rw [(modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod)).map_zero, (hB (n + 1)).map_zero,
              (hB n).map_zero, (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).map_zero,
              (ModTensor A (amitsurObj B M (n + 1)) B.toMod).zero_add]
        map_add := fun t₁ t₂ => by
          rw [(modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod)).map_add, (hB (n + 1)).map_add,
              (hB n).map_add, (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).map_add]
          exact ab_add_four (ModTensor A (amitsurObj B M (n + 1)) B.toMod).toAbGroup _ _ _ _
        map_neg := fun t => by
          rw [(modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod)).map_neg, (hB (n + 1)).map_neg,
              (hB n).map_neg, (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).map_neg, ab_neg_add] }
      { toFun := fun t => t, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
      (fun u b₂ => amitsurObj_eq_of_pure
        { toFun := fun v => (ModTensor A (amitsurObj B M (n + 1)) B.toMod).add
            ((hB (n + 1)).toFun ((tensorPureRightHom (amitsurObj B M (n + 2)) B.toMod b₂).toFun ((amitsurDiff B M (n + 1)).toFun v)))
            ((modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toFun ((hB n).toFun ((tensorPureRightHom (amitsurObj B M (n + 1)) B.toMod b₂).toFun v)))
          map_zero := by
            rw [(amitsurDiff B M (n + 1)).map_zero,
                (tensorPureRightHom (amitsurObj B M (n + 2)) B.toMod b₂).map_zero,
                (tensorPureRightHom (amitsurObj B M (n + 1)) B.toMod b₂).map_zero,
                (hB (n + 1)).map_zero, (hB n).map_zero,
                (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).map_zero,
                (ModTensor A (amitsurObj B M (n + 1)) B.toMod).zero_add]
          map_add := fun v₁ v₂ => by
            rw [(amitsurDiff B M (n + 1)).map_add,
                (tensorPureRightHom (amitsurObj B M (n + 2)) B.toMod b₂).map_add,
                (tensorPureRightHom (amitsurObj B M (n + 1)) B.toMod b₂).map_add,
                (hB (n + 1)).map_add, (hB n).map_add,
                (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).map_add]
            exact ab_add_four (ModTensor A (amitsurObj B M (n + 1)) B.toMod).toAbGroup _ _ _ _
          map_neg := fun v => by
            rw [(amitsurDiff B M (n + 1)).map_neg,
                (tensorPureRightHom (amitsurObj B M (n + 2)) B.toMod b₂).map_neg,
                (tensorPureRightHom (amitsurObj B M (n + 1)) B.toMod b₂).map_neg,
                (hB (n + 1)).map_neg, (hB n).map_neg,
                (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).map_neg, ab_neg_add] }
        (tensorPureRightHom (amitsurObj B M (n + 1)) B.toMod b₂)
        (fun x b₁ => by
          have hs := amitsurDiff_succ_pure B M n x b₁
          have h1 : (hB (n + 1)).toFun ((tensorPureRightHom (amitsurObj B M (n + 2)) B.toMod b₂).toFun ((amitsurDiff B M (n + 1)).toFun (@tensorPure A (amitsurObj B M n) B.toMod x b₁))) =
              (ModTensor A (amitsurObj B M (n + 1)) B.toMod).add
                ((hB (n + 1)).toFun ((tensorPureRightHom (amitsurObj B M (n + 2)) B.toMod b₂).toFun (@tensorPure A (amitsurObj B M (n + 1)) B.toMod ((amitsurDiff B M n).toFun x) b₁)))
                ((hB (n + 1)).toFun ((tensorPureRightHom (amitsurObj B M (n + 2)) B.toMod b₂).toFun (applySign (amitsurObj B M (n + 2)).toAbGroup (n + 1) (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (@tensorPure A (amitsurObj B M n) B.toMod x b₁) B.one)))) :=
            (congrArg (fun w => (hB (n + 1)).toFun ((tensorPureRightHom (amitsurObj B M (n + 2)) B.toMod b₂).toFun w)) hs).trans
              ((congrArg (hB (n + 1)).toFun ((tensorPureRightHom (amitsurObj B M (n + 2)) B.toMod b₂).map_add _ _)).trans
                ((hB (n + 1)).map_add _ _))
          have hsign_right : ∀ (w : (amitsurObj B M (n + 2)).Carrier),
              (hB (n + 1)).toFun ((tensorPureRightHom (amitsurObj B M (n + 2)) B.toMod b₂).toFun (applySign (amitsurObj B M (n + 2)).toAbGroup (n + 1) w)) =
              applySign (ModTensor A (amitsurObj B M (n + 1)) B.toMod).toAbGroup (n + 1)
                ((hB (n + 1)).toFun ((tensorPureRightHom (amitsurObj B M (n + 2)) B.toMod b₂).toFun w)) := by
            intro w
            dsimp only [applySign]
            cases (n + 1) % 2 == 0 with
            | true => rfl
            | false =>
              exact (inner (n + 1) b₂).map_neg w
          let G := (ModTensor A (amitsurObj B M (n + 1)) B.toMod).toAbGroup
          let t1 : G.Carrier := @tensorPure A (amitsurObj B M (n + 1)) B.toMod ((amitsurDiff B M n).toFun x) (B.mul b₁ b₂)
          let t2 : G.Carrier := @tensorPure A (amitsurObj B M (n + 1)) B.toMod (@tensorPure A (amitsurObj B M n) B.toMod x b₁) b₂
          have h2 : (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toFun ((hB n).toFun ((tensorPureRightHom (amitsurObj B M (n + 1)) B.toMod b₂).toFun (@tensorPure A (amitsurObj B M n) B.toMod x b₁))) =
              applySign G n t1 :=
            applySign_map (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toAbHom n _
          have h1' : (hB (n + 1)).toFun ((tensorPureRightHom (amitsurObj B M (n + 2)) B.toMod b₂).toFun ((amitsurDiff B M (n + 1)).toFun (@tensorPure A (amitsurObj B M n) B.toMod x b₁))) =
              G.add (applySign G (n + 1) t1) t2 := by
            refine h1.trans ?_
            have hr := hsign_right (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (@tensorPure A (amitsurObj B M n) B.toMod x b₁) B.one)
            have hm1 : @tensorPure A (amitsurObj B M (n + 1)) B.toMod (@tensorPure A (amitsurObj B M n) B.toMod x b₁) (B.mul B.one b₂) = t2 :=
              congrArg (@tensorPure A (amitsurObj B M (n + 1)) B.toMod _) (B.one_mul b₂)
            have h2nd : (hB (n + 1)).toFun ((tensorPureRightHom (amitsurObj B M (n + 2)) B.toMod b₂).toFun
                (applySign (amitsurObj B M (n + 2)).toAbGroup (n + 1) (@tensorPure A (amitsurObj B M (n + 1)) B.toMod (@tensorPure A (amitsurObj B M n) B.toMod x b₁) B.one))) = t2 :=
              hr.trans ((applySign_idem G (n + 1) _).trans hm1)
            exact congrArg (G.add (applySign G (n + 1) t1)) h2nd
          have hfin : G.add (G.add (applySign G (n + 1) t1) t2) (applySign G n t1) = t2 := by
            rw [G.add_comm (applySign G (n + 1) t1) t2, G.add_assoc, applySign_succ_add, G.add_zero]
          exact ((congrArg (fun a => G.add a _) h1').trans (congrArg (G.add _) h2)).trans hfin) u) z
  refine ⟨fun x y h => (hhB0 x).symm.trans ((congrArg (hB 0).toFun h).trans (hhB0 y)), fun n z => ⟨?_, ?_⟩⟩
  · intro hz
    refine ⟨(hB n).toFun z, ?_⟩
    have h1 := hhB n z
    rw [hz, (hB (n + 1)).map_zero, (ModTensor A (amitsurObj B M (n + 1)) B.toMod).zero_add] at h1
    exact h1
  · rintro ⟨w, rfl⟩
    exact modTensor_eq_of_pure
      { toFun := fun t => (modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod)).toFun ((modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toFun t)
        map_zero := by rw [(modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).map_zero, (modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod)).map_zero]
        map_add := fun t₁ t₂ => by rw [(modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).map_add, (modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod)).map_add]
        map_neg := fun t => by rw [(modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).map_neg, (modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod)).map_neg] }
      { toFun := fun _ => (ModTensor A (amitsurObj B M (n + 2)) B.toMod).zero
        map_zero := rfl
        map_add := fun _ _ => ((ModTensor A (amitsurObj B M (n + 2)) B.toMod).zero_add _).symm
        map_neg := fun _ => (ab_neg_zero (ModTensor A (amitsurObj B M (n + 2)) B.toMod).toAbGroup).symm }
      (fun u b => by
        change @tensorPure A (amitsurObj B M (n + 2)) B.toMod ((amitsurDiff B M (n + 1)).toFun ((amitsurDiff B M n).toFun u)) b = _
        rw [amitsurDiff_comp_zero B M n u]
        exact (tensorPureRightHom (amitsurObj B M (n + 2)) B.toMod b).map_zero) w

private lemma part2 (A : CommRing) (B : Alg A) (hff : IsFaithfullyFlat B) :
    (∀ (M : Mod A),
      (∀ m₁ m₂, (amitsurDiff B M 0).toFun m₁ = (amitsurDiff B M 0).toFun m₂ → m₁ = m₂) ∧
      (∀ n : Nat, IsModExactAt (amitsurDiff B M n) (amitsurDiff B M (n + 1)))) ∧
    (∀ (M N : Mod A) (g : ModHom (ModTensor A M B.toMod) (ModTensor A N B.toMod)),
      IsBLinear g →
      (∀ m : M.Carrier,
        (amitsurCoface B N 1 ⟨0, by omega⟩).toFun (g.toFun (@tensorPure A M B.toMod m B.one)) =
        (amitsurCoface B N 1 ⟨1, by omega⟩).toFun (g.toFun (@tensorPure A M B.toMod m B.one))) →
      ∃ f : ModHom M N, modTensorMap f (ModHom.id B.toMod) = g ∧
        ∀ f' : ModHom M N, modTensorMap f' (ModHom.id B.toMod) = g → f' = f) := by
  have hamitsur : ∀ (M : Mod A),
      (∀ m₁ m₂, (amitsurDiff B M 0).toFun m₁ = (amitsurDiff B M 0).toFun m₂ → m₁ = m₂) ∧
      (∀ n : Nat, IsModExactAt (amitsurDiff B M n) (amitsurDiff B M (n + 1))) := fun M =>
    let ⟨hinjB, hexB⟩ := amitsur_tensor_exact B M
    ⟨faithfullyFlat_reflects_inj hff (amitsurDiff B M 0) hinjB,
     fun n => faithfullyFlat_reflects_exact hff (amitsurDiff B M n) (amitsurDiff B M (n + 1))
       (amitsurDiff_comp_zero B M n) (hexB n)⟩
  refine ⟨hamitsur, ?_⟩
  intro M N g hgB hdesc
  obtain ⟨hinjN, hexN⟩ := hamitsur N
  have hex0 : ∀ m : M.Carrier, ∃ n : N.Carrier,
      @tensorPure A N B.toMod n B.one = g.toFun (@tensorPure A M B.toMod m B.one) := fun m => by
    have hd1 : (amitsurDiff B N 1).toFun (g.toFun (@tensorPure A M B.toMod m B.one)) = (amitsurObj B N 2).zero := by
      dsimp only [amitsurDiff, abFinSum, applySign]
      change (amitsurObj B N 2).add
        ((amitsurObj B N 2).add (amitsurObj B N 2).zero ((amitsurCoface B N 1 ⟨0, by omega⟩).toFun (g.toFun (@tensorPure A M B.toMod m B.one))))
        ((amitsurObj B N 2).neg ((amitsurCoface B N 1 ⟨1, by omega⟩).toFun (g.toFun (@tensorPure A M B.toMod m B.one)))) = _
      rw [(amitsurObj B N 2).zero_add, hdesc m, ab_add_right_neg]
    obtain ⟨n, hn⟩ := (hexN 0 _).mp hd1
    exact ⟨n, (amitsurDiff_zero B N n).symm.trans hn⟩
  let fFun : M.Carrier → N.Carrier := fun m => Classical.choose (hex0 m)
  have hf_spec : ∀ m, @tensorPure A N B.toMod (fFun m) B.one = g.toFun (@tensorPure A M B.toMod m B.one) :=
    fun m => Classical.choose_spec (hex0 m)
  let f : ModHom M N := {
    toFun := fFun
    map_zero := hinjN _ _ (by
      rw [amitsurDiff_zero, amitsurDiff_zero, hf_spec M.zero]
      exact (congrArg g.toFun (insertOneRight B M).map_zero).trans (g.map_zero.trans (insertOneRight B N).map_zero.symm))
    map_add := fun m₁ m₂ => hinjN _ _ (by
      rw [amitsurDiff_zero, amitsurDiff_zero, hf_spec]
      exact (congrArg g.toFun ((insertOneRight B M).map_add m₁ m₂)).trans
        ((g.map_add _ _).trans
          (((congrArg (fun x => (ModTensor A N B.toMod).add x _) (hf_spec m₁).symm).trans
            (congrArg ((ModTensor A N B.toMod).add _) (hf_spec m₂).symm)).trans
            ((insertOneRight B N).map_add (fFun m₁) (fFun m₂)).symm)))
    map_neg := fun m => hinjN _ _ (by
      rw [amitsurDiff_zero, amitsurDiff_zero, hf_spec]
      exact (congrArg g.toFun ((insertOneRight B M).map_neg m)).trans
        ((g.map_neg _).trans
          ((congrArg (ModTensor A N B.toMod).neg (hf_spec m).symm).trans
            ((insertOneRight B N).map_neg (fFun m)).symm)))
    map_act := fun a m => hinjN _ _ (by
      rw [amitsurDiff_zero, amitsurDiff_zero, hf_spec]
      exact (congrArg g.toFun ((insertOneRight B M).map_act a m)).trans
        ((g.map_act a _).trans
          ((congrArg ((ModTensor A N B.toMod).act a) (hf_spec m).symm).trans
            ((insertOneRight B N).map_act a (fFun m)).symm)))
  }
  have hf_eq : modTensorMap f (ModHom.id B.toMod) = g := modHom_eq_of_pure _ _ fun m b => by
    change @tensorPure A N B.toMod (fFun m) b = g.toFun (@tensorPure A M B.toMod m b)
    have h1 := hgB b m B.one
    rw [← hf_spec m] at h1
    change g.toFun (@tensorPure A M B.toMod m (B.mul b B.one)) =
      @tensorPure A N B.toMod (fFun m) (B.mul b B.one) at h1
    rw [B.mul_one] at h1
    exact h1.symm
  refine ⟨f, hf_eq, fun f' hf' => modHom_ext fun m => hinjN _ _ ?_⟩
  rw [amitsurDiff_zero, amitsurDiff_zero]
  exact congrArg (fun φ : ModHom (ModTensor A M B.toMod) (ModTensor A N B.toMod) => φ.toFun (@tensorPure A M B.toMod m B.one)) (hf'.trans hf_eq.symm)

/-! ## Part 3a: Localization, Flatness, and Faithfulness of `ProdLocAlg` -/

private lemma ringPow_add (A : CommRing) (x : A.Carrier) (m n : Nat) :
    ringPow A x (m + n) = A.mul (ringPow A x m) (ringPow A x n) := by
  induction n with
  | zero => exact (A.mul_one _).symm
  | succ k ih =>
    change A.mul (ringPow A x (m + k)) x = A.mul (ringPow A x m) (A.mul (ringPow A x k) x)
    rw [ih, A.mul_assoc]

private lemma ringPow_mul (A : CommRing) (x y : A.Carrier) (n : Nat) :
    ringPow A (A.mul x y) n = A.mul (ringPow A x n) (ringPow A y n) := by
  induction n with
  | zero => exact (A.one_mul A.one).symm
  | succ k ih =>
    change A.mul (ringPow A (A.mul x y) k) (A.mul x y) =
      A.mul (A.mul (ringPow A x k) x) (A.mul (ringPow A y k) y)
    rw [ih, A.mul_assoc, ← A.mul_assoc (ringPow A y k) x, A.mul_comm (ringPow A y k) x,
        A.mul_assoc x, ← A.mul_assoc]

private lemma ringPow_one (A : CommRing) (n : Nat) : ringPow A A.one n = A.one := by
  induction n with
  | zero => rfl
  | succ k ih => change A.mul (ringPow A A.one k) A.one = A.one; rw [ih, A.mul_one]

private lemma locModRel_equiv (A : CommRing) (f : A.Carrier) (M : Mod A) :
    Equivalence (LocModRel A f M) := by
  refine ⟨fun p => ⟨0, by dsimp only [ringPow]; rw [ab_add_right_neg, mod_act_zero]⟩,
    fun ⟨t, ht⟩ => ⟨t, by
      have h := congrArg M.neg ht
      rw [ab_neg_zero, ← mod_act_neg, ab_neg_add, ab_neg_neg, M.add_comm] at h
      exact h⟩,
    fun {p q r} ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ => ⟨t₁ + t₂ + q.2, ?_⟩⟩
  -- Multiply h₁ by f^{t₂ + r.2} and h₂ by f^{t₁ + p.2} and add!
  have h1' : M.act (ringPow A f (t₁ + t₂ + r.2)) (M.add (M.act (ringPow A f q.2) p.1) (M.neg (M.act (ringPow A f p.2) q.1))) = M.zero := by
    have : t₁ + t₂ + r.2 = (t₂ + r.2) + t₁ := by omega
    rw [this, ringPow_add, M.mul_act, h₁, mod_act_zero]
  have h2' : M.act (ringPow A f (t₁ + t₂ + p.2)) (M.add (M.act (ringPow A f r.2) q.1) (M.neg (M.act (ringPow A f q.2) r.1))) = M.zero := by
    have : t₁ + t₂ + p.2 = (t₁ + p.2) + t₂ := by omega
    rw [this, ringPow_add, M.mul_act, h₂, mod_act_zero]
  have hsum : M.add
      (M.act (ringPow A f (t₁ + t₂ + r.2)) (M.add (M.act (ringPow A f q.2) p.1) (M.neg (M.act (ringPow A f p.2) q.1))))
      (M.act (ringPow A f (t₁ + t₂ + p.2)) (M.add (M.act (ringPow A f r.2) q.1) (M.neg (M.act (ringPow A f q.2) r.1)))) = M.zero := by
    rw [h1', h2', M.zero_add]
  have hcancel : M.act (ringPow A f (t₁ + t₂ + r.2)) (M.act (ringPow A f p.2) q.1) =
      M.act (ringPow A f (t₁ + t₂ + p.2)) (M.act (ringPow A f r.2) q.1) := by
    rw [← M.mul_act, ← M.mul_act, ← ringPow_add, ← ringPow_add]
    have : t₁ + t₂ + r.2 + p.2 = t₁ + t₂ + p.2 + r.2 := by omega
    rw [this]
  rw [M.act_add, M.act_add, mod_act_neg, mod_act_neg, hcancel] at hsum
  have hrearr : ∀ a b c : M.Carrier, M.add (M.add a (M.neg b)) (M.add b c) = M.add a c := fun a b c => by
    rw [M.add_assoc, ← M.add_assoc (M.neg b) b c, M.add_left_neg, M.zero_add]
  rw [hrearr] at hsum
  rw [M.act_add, mod_act_neg, ← M.mul_act, ← M.mul_act, ← ringPow_add, ← ringPow_add]
  rw [← M.mul_act, ← M.mul_act, ← ringPow_add, ← ringPow_add] at hsum
  have ha : t₁ + t₂ + q.2 + r.2 = t₁ + t₂ + r.2 + q.2 := by omega
  have hb : t₁ + t₂ + q.2 + p.2 = t₁ + t₂ + p.2 + q.2 := by omega
  rw [ha, hb]; exact hsum

private lemma locMod_exact {A : CommRing} {f : A.Carrier} {M : Mod A} (p q : M.Carrier × Nat)
    (h : Quot.mk (LocModRel A f M) p = Quot.mk (LocModRel A f M) q) : LocModRel A f M p q := by
  have heq := locModRel_equiv A f M
  let P : Quot (LocModRel A f M) → Prop := Quot.lift (LocModRel A f M p)
    (fun a b hab => propext ⟨fun hpa => heq.trans hpa hab, fun hpb => heq.trans hpb (heq.symm hab)⟩)
  exact (congrArg P h).mp (heq.refl p)

private lemma locMod_eq_zero_iff {A : CommRing} {f : A.Carrier} {M : Mod A} (m : M.Carrier) (k : Nat) :
    Quot.mk (LocModRel A f M) (m, k) = (LocMod A f M).zero ↔
      ∃ t : Nat, M.act (ringPow A f t) m = M.zero := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := locMod_exact (m, k) (M.zero, 0) h
    dsimp only [ringPow] at ht
    rw [M.one_act, mod_act_zero, ab_neg_zero, M.add_zero] at ht
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    apply Quot.sound; refine ⟨t, ?_⟩
    dsimp only [ringPow]
    rw [M.one_act, mod_act_zero, ab_neg_zero, M.add_zero]
    exact ht

private def locModMap (A : CommRing) (f : A.Carrier) {M N : Mod A} (φ : ModHom M N) :
    ModHom (LocMod A f M) (LocMod A f N) where
  toFun := Quot.lift (fun p => Quot.mk (LocModRel A f N) (φ.toFun p.1, p.2)) (fun p q ⟨t, ht⟩ => by
    apply Quot.sound; refine ⟨t, ?_⟩
    have h := congrArg φ.toFun ht
    rw [φ.map_act, φ.map_add, φ.map_neg, φ.map_act, φ.map_act, φ.map_zero] at h
    exact h)
  map_zero := congrArg (Quot.mk _) (Prod.ext φ.map_zero rfl)
  map_add := fun x y => Quot.inductionOn x fun p => Quot.inductionOn y fun q => by
    apply Quot.sound; refine ⟨0, ?_⟩
    change N.act A.one (N.add (N.act (ringPow A f (p.2 + q.2)) (φ.toFun (M.add (M.act (ringPow A f q.2) p.1) (M.act (ringPow A f p.2) q.1))))
      (N.neg (N.act (ringPow A f (p.2 + q.2)) (N.add (N.act (ringPow A f q.2) (φ.toFun p.1)) (N.act (ringPow A f p.2) (φ.toFun q.1)))))) = N.zero
    rw [φ.map_add, φ.map_act, φ.map_act, ab_add_right_neg, mod_act_zero]
  map_neg := fun x => Quot.inductionOn x fun p => congrArg (Quot.mk _) (Prod.ext (φ.map_neg p.1) rfl)
  map_act := fun a x => Quot.inductionOn x fun p => congrArg (Quot.mk _) (Prod.ext (φ.map_act a p.1) rfl)

private lemma locModMap_exact (A : CommRing) (f : A.Carrier) {L M N : Mod A}
    (g : ModHom L M) (h : ModHom M N) (hex : IsModExactAt g h) :
    IsModExactAt (locModMap A f g) (locModMap A f h) := by
  intro x
  induction x using Quot.ind with | _ p =>
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := (locMod_eq_zero_iff (h.toFun p.1) p.2).mp hx
    rw [← h.map_act] at ht
    obtain ⟨l, hl⟩ := (hex (M.act (ringPow A f t) p.1)).mp ht
    refine ⟨Quot.mk _ (l, p.2 + t), ?_⟩
    apply Quot.sound; refine ⟨0, ?_⟩
    change M.act A.one (M.add (M.act (ringPow A f p.2) (g.toFun l))
      (M.neg (M.act (ringPow A f (p.2 + t)) p.1))) = M.zero
    rw [hl, ← M.mul_act, ← ringPow_add, ab_add_right_neg, mod_act_zero]
  · rintro ⟨y, hy⟩
    induction y using Quot.ind with | _ q =>
    have h1 := congrArg (locModMap A f h).toFun hy
    rw [← h1]
    change Quot.mk (LocModRel A f N) (h.toFun (g.toFun q.1), q.2) = (LocMod A f N).zero
    rw [(hex (g.toFun q.1)).mpr ⟨q.1, rfl⟩]
    exact (locMod_eq_zero_iff N.zero q.2).mpr ⟨0, mod_act_zero N _⟩

private lemma mod_neg_act {A : CommRing} (M : Mod A) (a : A.Carrier) (x : M.Carrier) :
    M.act (A.neg a) x = M.neg (M.act a x) := by
  have h0 : M.add (M.act (A.neg a) x) (M.act a x) = M.zero := by
    rw [← M.add_act, A.add_left_neg, mod_zero_act]
  have h1 := congrArg (fun w => M.add w (M.neg (M.act a x))) h0
  rw [M.add_assoc, ab_add_right_neg, M.add_zero, M.zero_add] at h1
  exact h1

private def locAlgMk (A : CommRing) (f : A.Carrier) (a : A.Carrier) (k : Nat) : (LocAlg A f).toMod.Carrier :=
  Quot.mk (LocModRel A f (selfMod A)) (a, k)

/-- Isomorphism `M ⊗_A A_f ≅ M_f`. -/
private def locTensorToMod (A : CommRing) (f : A.Carrier) (M : Mod A) :
    ModHom (ModTensor A M (LocAlg A f).toMod) (LocMod A f M) :=
  let liftF : AbHom (ModTensor A M (LocAlg A f).toMod).toAbGroup (LocMod A f M).toAbGroup :=
    tensorLift (A := A) (M := M) (N := (LocAlg A f).toMod) (H := (LocMod A f M).toAbGroup)
    (fun m b => Quot.lift (fun p : A.Carrier × Nat => Quot.mk (LocModRel A f M) (M.act p.1 m, p.2))
      (fun p q ⟨t, ht⟩ => by
        apply Quot.sound; refine ⟨t, ?_⟩
        change A.mul (ringPow A f t) (A.add (A.mul (ringPow A f q.2) p.1) (A.neg (A.mul (ringPow A f p.2) q.1))) = A.zero at ht
        have h : M.act (A.mul (ringPow A f t) (A.add (A.mul (ringPow A f q.2) p.1) (A.neg (A.mul (ringPow A f p.2) q.1)))) m = M.zero := by
          rw [ht, mod_zero_act]
        rw [M.mul_act, M.add_act, mod_neg_act, M.mul_act, M.mul_act] at h
        exact h) b)
    (fun m₁ m₂ b => Quot.inductionOn b fun p => by
      apply Quot.sound; refine ⟨0, ?_⟩
      change M.act A.one (M.add (M.act (ringPow A f (p.2 + p.2)) (M.act p.1 (M.add m₁ m₂)))
        (M.neg (M.act (ringPow A f p.2) (M.add (M.act (ringPow A f p.2) (M.act p.1 m₁)) (M.act (ringPow A f p.2) (M.act p.1 m₂)))))) = M.zero
      rw [M.one_act, ringPow_add, M.mul_act, M.act_add, M.act_add, M.act_add, ab_add_right_neg])
    (fun m b₁ b₂ => Quot.inductionOn b₁ fun p => Quot.inductionOn b₂ fun q => by
      apply Quot.sound; refine ⟨0, ?_⟩
      change M.act A.one (M.add (M.act (ringPow A f (p.2 + q.2)) (M.act (A.add (A.mul (ringPow A f q.2) p.1) (A.mul (ringPow A f p.2) q.1)) m))
        (M.neg (M.act (ringPow A f (p.2 + q.2)) (M.add (M.act (ringPow A f q.2) (M.act p.1 m)) (M.act (ringPow A f p.2) (M.act q.1 m)))))) = M.zero
      rw [M.add_act, M.mul_act, M.mul_act, ab_add_right_neg, mod_act_zero])
    (fun a m b => Quot.inductionOn b fun p => by
      change Quot.mk (LocModRel A f M) (M.act p.1 (M.act a m), p.2) =
        Quot.mk (LocModRel A f M) (M.act (A.mul a p.1) m, 0 + p.2)
      rw [Nat.zero_add, ← M.mul_act, A.mul_comm p.1 a])
  { toAbHom := liftF
    map_act := fun a z => modTensor_eq_of_pure
      { toFun := fun t => liftF.toFun ((ModTensor A M (LocAlg A f).toMod).act a t)
        map_zero := (congrArg liftF.toFun (mod_act_zero (ModTensor A M (LocAlg A f).toMod) a)).trans liftF.map_zero
        map_add := fun t₁ t₂ => (congrArg liftF.toFun ((ModTensor A M (LocAlg A f).toMod).act_add a t₁ t₂)).trans (liftF.map_add _ _)
        map_neg := fun t => (congrArg liftF.toFun (mod_act_neg (ModTensor A M (LocAlg A f).toMod) a t)).trans (liftF.map_neg _) }
      { toFun := fun t => (LocMod A f M).act a (liftF.toFun t)
        map_zero := by rw [liftF.map_zero, mod_act_zero]
        map_add := fun t₁ t₂ => by rw [liftF.map_add, (LocMod A f M).act_add]
        map_neg := fun t => by rw [liftF.map_neg, mod_act_neg] }
      (fun m b => Quot.inductionOn b fun p => by
        change Quot.mk (LocModRel A f M) (M.act p.1 (M.act a m), p.2) =
          Quot.mk (LocModRel A f M) (M.act a (M.act p.1 m), p.2)
        rw [← M.mul_act, ← M.mul_act, A.mul_comm p.1 a]) z }

private def locModToTensor (A : CommRing) (f : A.Carrier) (M : Mod A) :
    ModHom (LocMod A f M) (ModTensor A M (LocAlg A f).toMod) where
  toFun := Quot.lift (fun p => @tensorPure A M (LocAlg A f).toMod p.1 (locAlgMk A f A.one p.2))
    (fun p q ⟨t, ht⟩ => by
      have hstep : ∀ (m : M.Carrier) (k r : Nat),
          @tensorPure A M (LocAlg A f).toMod m (locAlgMk A f A.one k) =
          @tensorPure A M (LocAlg A f).toMod (M.act (ringPow A f r) m) (locAlgMk A f A.one (k + r)) := fun m k r => by
        rw [tensorPure_act_compat]
        congr 1
        apply Quot.sound; refine ⟨0, ?_⟩
        change A.mul A.one (A.add (A.mul (ringPow A f (0 + (k + r))) A.one)
          (A.neg (A.mul (ringPow A f k) (A.mul (ringPow A f r) A.one)))) = A.zero
        rw [Nat.zero_add, A.mul_one, A.mul_one, ringPow_add, ab_add_right_neg, A.one_mul]
      rw [hstep p.1 p.2 (t + q.2), hstep q.1 q.2 (t + p.2)]
      have hexp : p.2 + (t + q.2) = q.2 + (t + p.2) := by omega
      rw [hexp]
      have heq : M.act (ringPow A f (t + q.2)) p.1 = M.act (ringPow A f (t + p.2)) q.1 := by
        rw [ringPow_add, ringPow_add, M.mul_act, M.mul_act]
        rw [M.act_add, mod_act_neg] at ht
        exact ab_eq_of_sub_zero M.toAbGroup ht
      rw [heq])
  map_zero := (tensorPureRightHom M (LocAlg A f).toMod _).map_zero
  map_add := fun x y => Quot.inductionOn x fun p => Quot.inductionOn y fun q => by
    have hstep : ∀ (m : M.Carrier) (k r : Nat),
        @tensorPure A M (LocAlg A f).toMod m (locAlgMk A f A.one k) =
        @tensorPure A M (LocAlg A f).toMod (M.act (ringPow A f r) m) (locAlgMk A f A.one (k + r)) := fun m k r => by
      rw [tensorPure_act_compat]; congr 1
      apply Quot.sound; refine ⟨0, ?_⟩
      change A.mul A.one (A.add (A.mul (ringPow A f (0 + (k + r))) A.one)
        (A.neg (A.mul (ringPow A f k) (A.mul (ringPow A f r) A.one)))) = A.zero
      rw [Nat.zero_add, A.mul_one, A.mul_one, ringPow_add, ab_add_right_neg, A.one_mul]
    change @tensorPure A M (LocAlg A f).toMod (M.add (M.act (ringPow A f q.2) p.1) (M.act (ringPow A f p.2) q.1))
      (locAlgMk A f A.one (p.2 + q.2)) =
      (ModTensor A M (LocAlg A f).toMod).add
        (@tensorPure A M (LocAlg A f).toMod p.1 (locAlgMk A f A.one p.2))
        (@tensorPure A M (LocAlg A f).toMod q.1 (locAlgMk A f A.one q.2))
    rw [tensorPure_add_left, hstep p.1 p.2 q.2, hstep q.1 q.2 p.2]
    have hexp : q.2 + p.2 = p.2 + q.2 := by omega
    rw [hexp]
  map_neg := fun x => Quot.inductionOn x fun p => (tensorPureRightHom M (LocAlg A f).toMod _).map_neg p.1
  map_act := fun a x => Quot.inductionOn x fun p => rfl

private lemma locTensor_left_inv (A : CommRing) (f : A.Carrier) (M : Mod A) (z : (ModTensor A M (LocAlg A f).toMod).Carrier) :
    (locModToTensor A f M).toFun ((locTensorToMod A f M).toFun z) = z :=
  modTensor_eq_of_pure
    { toFun := fun t => (locModToTensor A f M).toFun ((locTensorToMod A f M).toFun t)
      map_zero := by rw [(locTensorToMod A f M).map_zero, (locModToTensor A f M).map_zero]
      map_add := fun t₁ t₂ => by rw [(locTensorToMod A f M).map_add, (locModToTensor A f M).map_add]
      map_neg := fun t => by rw [(locTensorToMod A f M).map_neg, (locModToTensor A f M).map_neg] }
    { toFun := fun t => t, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
    (fun m b => Quot.inductionOn b fun p => by
      change @tensorPure A M (LocAlg A f).toMod (M.act p.1 m) (locAlgMk A f A.one p.2) =
        @tensorPure A M (LocAlg A f).toMod m (locAlgMk A f p.1 p.2)
      rw [tensorPure_act_compat]
      congr 1; apply Quot.sound; refine ⟨0, ?_⟩
      change A.mul A.one (A.add (A.mul (ringPow A f p.2) (A.mul p.1 A.one))
        (A.neg (A.mul (ringPow A f (0 + p.2)) p.1))) = A.zero
      rw [Nat.zero_add, A.mul_one, ab_add_right_neg, A.one_mul]) z

private lemma locTensor_right_inv (A : CommRing) (f : A.Carrier) (M : Mod A) (x : (LocMod A f M).Carrier) :
    (locTensorToMod A f M).toFun ((locModToTensor A f M).toFun x) = x :=
  Quot.inductionOn x fun p => congrArg (Quot.mk _) (Prod.ext (M.one_act p.1) rfl)

private lemma locTensor_nat (A : CommRing) (f : A.Carrier) {M N : Mod A} (φ : ModHom M N)
    (z : (ModTensor A M (LocAlg A f).toMod).Carrier) :
    (locTensorToMod A f N).toFun ((modTensorMap φ (ModHom.id (LocAlg A f).toMod)).toFun z) =
    (locModMap A f φ).toFun ((locTensorToMod A f M).toFun z) :=
  modTensor_eq_of_pure
    { toFun := fun t => (locTensorToMod A f N).toFun ((modTensorMap φ (ModHom.id (LocAlg A f).toMod)).toFun t)
      map_zero := by rw [(modTensorMap φ _).map_zero, (locTensorToMod A f N).map_zero]
      map_add := fun t₁ t₂ => by rw [(modTensorMap φ _).map_add, (locTensorToMod A f N).map_add]
      map_neg := fun t => by rw [(modTensorMap φ _).map_neg, (locTensorToMod A f N).map_neg] }
    { toFun := fun t => (locModMap A f φ).toFun ((locTensorToMod A f M).toFun t)
      map_zero := by rw [(locTensorToMod A f M).map_zero, (locModMap A f φ).map_zero]
      map_add := fun t₁ t₂ => by rw [(locTensorToMod A f M).map_add, (locModMap A f φ).map_add]
      map_neg := fun t => by rw [(locTensorToMod A f M).map_neg, (locModMap A f φ).map_neg] }
    (fun m b => Quot.inductionOn b fun p => by
      change Quot.mk (LocModRel A f N) (N.act p.1 (φ.toFun m), p.2) =
        Quot.mk (LocModRel A f N) (φ.toFun (M.act p.1 m), p.2)
      rw [φ.map_act]) z

private lemma locAlg_isFlat (A : CommRing) (f : A.Carrier) : IsFlat (LocAlg A f) := by
  intro L M N g h hex z
  have hexL := locModMap_exact A f g h hex ((locTensorToMod A f M).toFun z)
  constructor
  · intro hz
    have h1 : (locModMap A f h).toFun ((locTensorToMod A f M).toFun z) = (LocMod A f N).zero := by
      rw [← locTensor_nat A f h z, hz, (locTensorToMod A f N).map_zero]
    obtain ⟨w, hw⟩ := hexL.mp h1
    refine ⟨(locModToTensor A f L).toFun w, ?_⟩
    have h2 : (locTensorToMod A f M).toFun ((modTensorMap g (ModHom.id (LocAlg A f).toMod)).toFun ((locModToTensor A f L).toFun w)) =
        (locTensorToMod A f M).toFun z := by
      rw [locTensor_nat A f g, locTensor_right_inv, hw]
    exact (locTensor_left_inv A f M _).symm.trans ((congrArg (locModToTensor A f M).toFun h2).trans (locTensor_left_inv A f M z))
  · rintro ⟨w, rfl⟩
    have h1 : (locTensorToMod A f N).toFun ((modTensorMap h (ModHom.id (LocAlg A f).toMod)).toFun
        ((modTensorMap g (ModHom.id (LocAlg A f).toMod)).toFun w)) = (LocMod A f N).zero := by
      rw [locTensor_nat A f h, locTensor_nat A f g]
      exact (locModMap_exact A f g h hex _).mpr ⟨(locTensorToMod A f L).toFun w, rfl⟩
    exact (locTensor_left_inv A f N _).symm.trans ((congrArg (locModToTensor A f N).toFun h1).trans (locModToTensor A f N).map_zero)

/-! ## Part 3b: `ProdLocAlg` is Faithfully Flat for a Unit Covering -/

private abbrev prodMod (A : CommRing) {k : Nat} (N : Fin k → Mod A) : Mod A where
  Carrier := ∀ i : Fin k, (N i).Carrier
  zero := fun i => (N i).zero
  add := fun x y i => (N i).add (x i) (y i)
  neg := fun x i => (N i).neg (x i)
  add_assoc := fun x y z => funext fun i => (N i).add_assoc (x i) (y i) (z i)
  zero_add := fun x => funext fun i => (N i).zero_add (x i)
  add_zero := fun x => funext fun i => (N i).add_zero (x i)
  add_left_neg := fun x => funext fun i => (N i).add_left_neg (x i)
  add_comm := fun x y => funext fun i => (N i).add_comm (x i) (y i)
  act := fun a x i => (N i).act a (x i)
  act_add := fun a x y => funext fun i => (N i).act_add a (x i) (y i)
  add_act := fun a b x => funext fun i => (N i).add_act a b (x i)
  mul_act := fun a b x => funext fun i => (N i).mul_act a b (x i)
  one_act := fun x => funext fun i => (N i).one_act (x i)

private def prodLocProj (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (i : Fin k) :
    ModHom (ProdLocAlg A f).toMod (LocAlg A (f i)).toMod where
  toFun := fun b => b i
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_act := fun _ _ => rfl

private def prodLocInj (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (i : Fin k) :
    ModHom (LocAlg A (f i)).toMod (ProdLocAlg A f).toMod where
  toFun := fun x j => if h : j = i then h ▸ x else (LocAlg A (f j)).zero
  map_zero := funext fun j => by
    change (if h : j = i then h ▸ (LocAlg A (f i)).zero else (LocAlg A (f j)).zero) = (LocAlg A (f j)).zero
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  map_add := fun x y => funext fun j => by
    change (if h : j = i then h ▸ (LocAlg A (f i)).add x y else (LocAlg A (f j)).zero) =
      (LocAlg A (f j)).add (if h : j = i then h ▸ x else (LocAlg A (f j)).zero) (if h : j = i then h ▸ y else (LocAlg A (f j)).zero)
    by_cases h : j = i
    · subst h; simp
    · simp [h, (LocAlg A (f j)).zero_add]
  map_neg := fun x => funext fun j => by
    change (if h : j = i then h ▸ (LocAlg A (f i)).neg x else (LocAlg A (f j)).zero) =
      (LocAlg A (f j)).neg (if h : j = i then h ▸ x else (LocAlg A (f j)).zero)
    by_cases h : j = i
    · subst h; simp
    · simp [h, ab_neg_zero (LocAlg A (f j)).toAbGroup]
  map_act := fun a x => funext fun j => by
    change (if h : j = i then h ▸ (LocAlg A (f i)).toMod.act a x else (LocAlg A (f j)).zero) =
      (LocAlg A (f j)).toMod.act a (if h : j = i then h ▸ x else (LocAlg A (f j)).zero)
    by_cases h : j = i
    · subst h; simp
    · rw [dif_neg h, dif_neg h]; exact (mod_act_zero (LocAlg A (f j)).toMod a).symm

private lemma abFinSum_zero (G : AbGroup) (n : Nat) (g : Fin n → G.Carrier) (h : ∀ i, g i = G.zero) :
    abFinSum G n g = G.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change G.add (abFinSum G m (fun i => g i.castSucc)) (g (Fin.last m)) = G.zero
    rw [ih _ (fun i => h i.castSucc), h (Fin.last m), G.zero_add]

private lemma abFinSum_add (G : AbGroup) (n : Nat) (g₁ g₂ : Fin n → G.Carrier) :
    abFinSum G n (fun i => G.add (g₁ i) (g₂ i)) = G.add (abFinSum G n g₁) (abFinSum G n g₂) := by
  induction n with
  | zero => exact (G.zero_add G.zero).symm
  | succ m ih =>
    change G.add (abFinSum G m (fun i => G.add (g₁ i.castSucc) (g₂ i.castSucc))) (G.add (g₁ (Fin.last m)) (g₂ (Fin.last m))) =
      G.add (G.add (abFinSum G m (fun i => g₁ i.castSucc)) (g₁ (Fin.last m)))
            (G.add (abFinSum G m (fun i => g₂ i.castSucc)) (g₂ (Fin.last m)))
    rw [ih]; exact ab_add_four G _ _ _ _

private lemma abFinSum_neg (G : AbGroup) (n : Nat) (g : Fin n → G.Carrier) :
    abFinSum G n (fun i => G.neg (g i)) = G.neg (abFinSum G n g) := by
  induction n with
  | zero => exact (ab_neg_zero G).symm
  | succ m ih =>
    change G.add (abFinSum G m (fun i => G.neg (g i.castSucc))) (G.neg (g (Fin.last m))) =
      G.neg (G.add (abFinSum G m (fun i => g i.castSucc)) (g (Fin.last m)))
    rw [ih, ab_neg_add]

private lemma abFinSum_act {A : CommRing} (M : Mod A) (a : A.Carrier) (n : Nat) (g : Fin n → M.Carrier) :
    abFinSum M.toAbGroup n (fun i => M.act a (g i)) = M.act a (abFinSum M.toAbGroup n g) := by
  induction n with
  | zero => exact (mod_act_zero M a).symm
  | succ m ih =>
    change M.add (abFinSum M.toAbGroup m (fun i => M.act a (g i.castSucc))) (M.act a (g (Fin.last m))) =
      M.act a (M.add (abFinSum M.toAbGroup m (fun i => g i.castSucc)) (g (Fin.last m)))
    rw [ih, M.act_add]

private lemma abFinSum_single (G : AbGroup) {n : Nat} (j : Fin n) (g : Fin n → G.Carrier)
    (h : ∀ i, i ≠ j → g i = G.zero) : abFinSum G n g = g j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    change G.add (abFinSum G m (fun i => g i.castSucc)) (g (Fin.last m)) = g j
    by_cases hj : j = Fin.last m
    · subst hj
      rw [abFinSum_zero G m _ (fun i => h i.castSucc (fun heq => by
        have h1 := congrArg Fin.val heq
        change i.val = m at h1
        have := i.isLt; omega)), G.zero_add]
    · have hlt : j.val < m := by
        have := j.isLt
        have hne : j.val ≠ m := fun heq => hj (Fin.ext heq)
        omega
      let j' : Fin m := ⟨j.val, hlt⟩
      have hjeq : j'.castSucc = j := Fin.ext rfl
      rw [h (Fin.last m) (Ne.symm hj), G.add_zero]
      have hih := ih j' (fun i => g i.castSucc) (fun i hi => h i.castSucc (fun heq => hi (Fin.ext (by
        have := congrArg Fin.val heq; exact this))))
      rw [hjeq] at hih
      exact hih

private def prodTensorToProd (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ModHom (ModTensor A M (ProdLocAlg A f).toMod) (prodMod A (fun i => LocMod A (f i) M)) where
  toFun := fun z i => (locTensorToMod A (f i) M).toFun ((modTensorMap (ModHom.id M) (prodLocProj A f i)).toFun z)
  map_zero := funext fun i => by rw [(modTensorMap _ _).map_zero, (locTensorToMod _ _ _).map_zero]
  map_add := fun x y => funext fun i => by rw [(modTensorMap _ _).map_add, (locTensorToMod _ _ _).map_add]
  map_neg := fun x => funext fun i => by rw [(modTensorMap _ _).map_neg, (locTensorToMod _ _ _).map_neg]
  map_act := fun a x => funext fun i => by rw [(modTensorMap _ _).map_act, (locTensorToMod _ _ _).map_act]

private def prodToTensor (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ModHom (prodMod A (fun i => LocMod A (f i) M)) (ModTensor A M (ProdLocAlg A f).toMod) where
  toFun := fun x => abFinSum (ModTensor A M (ProdLocAlg A f).toMod).toAbGroup k
    (fun i => (modTensorMap (ModHom.id M) (prodLocInj A f i)).toFun ((locModToTensor A (f i) M).toFun (x i)))
  map_zero := abFinSum_zero _ k _ fun i => by rw [(locModToTensor _ _ _).map_zero, (modTensorMap _ _).map_zero]
  map_add := fun x y => by
    rw [← abFinSum_add]
    exact abFinSum_congr _ fun i => by rw [(locModToTensor _ _ _).map_add, (modTensorMap _ _).map_add]
  map_neg := fun x => by
    rw [← abFinSum_neg]
    exact abFinSum_congr _ fun i => by rw [(locModToTensor _ _ _).map_neg, (modTensorMap _ _).map_neg]
  map_act := fun a x => by
    rw [← abFinSum_act]
    exact abFinSum_congr _ fun i => by rw [(locModToTensor _ _ _).map_act, (modTensorMap _ _).map_act]

private lemma prodTensor_left_inv (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A)
    (z : (ModTensor A M (ProdLocAlg A f).toMod).Carrier) :
    (prodToTensor A f M).toFun ((prodTensorToProd A f M).toFun z) = z :=
  modTensor_eq_of_pure
    { toFun := fun t => (prodToTensor A f M).toFun ((prodTensorToProd A f M).toFun t)
      map_zero := by rw [(prodTensorToProd A f M).map_zero, (prodToTensor A f M).map_zero]
      map_add := fun t₁ t₂ => by rw [(prodTensorToProd A f M).map_add, (prodToTensor A f M).map_add]
      map_neg := fun t => by rw [(prodTensorToProd A f M).map_neg, (prodToTensor A f M).map_neg] }
    { toFun := fun t => t, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
    (fun m b => by
      change abFinSum (ModTensor A M (ProdLocAlg A f).toMod).toAbGroup k
        (fun i => (modTensorMap (ModHom.id M) (prodLocInj A f i)).toFun
          ((locModToTensor A (f i) M).toFun ((locTensorToMod A (f i) M).toFun (@tensorPure A M (LocAlg A (f i)).toMod m (b i))))) =
        @tensorPure A M (ProdLocAlg A f).toMod m b
      have hterm : ∀ i : Fin k,
          (modTensorMap (ModHom.id M) (prodLocInj A f i)).toFun
            ((locModToTensor A (f i) M).toFun ((locTensorToMod A (f i) M).toFun (@tensorPure A M (LocAlg A (f i)).toMod m (b i)))) =
          @tensorPure A M (ProdLocAlg A f).toMod m ((prodLocInj A f i).toFun (b i)) := fun i =>
        congrArg (modTensorMap (ModHom.id M) (prodLocInj A f i)).toFun (locTensor_left_inv A (f i) M _)
      rw [abFinSum_congr _ hterm]
      let lHom : AbHom (ProdLocAlg A f).toAbGroup (ModTensor A M (ProdLocAlg A f).toMod).toAbGroup := {
        toFun := fun c => @tensorPure A M (ProdLocAlg A f).toMod m c
        map_zero := by
          let T := TensorAb A M (ProdLocAlg A f).toMod
          have h1 : @tensorPure A M (ProdLocAlg A f).toMod m (ProdLocAlg A f).zero =
              T.add (@tensorPure A M (ProdLocAlg A f).toMod m (ProdLocAlg A f).zero)
                    (@tensorPure A M (ProdLocAlg A f).toMod m (ProdLocAlg A f).zero) := by
            have hr := Quot.sound (AbCong.rel (@TensorRel.add_right A M (ProdLocAlg A f).toMod m (ProdLocAlg A f).zero (ProdLocAlg A f).zero))
            rw [(ProdLocAlg A f).zero_add] at hr; exact hr
          have h2 := congrArg (T.add (T.neg (@tensorPure A M (ProdLocAlg A f).toMod m (ProdLocAlg A f).zero))) h1
          rw [T.add_left_neg, ← T.add_assoc, T.add_left_neg, T.zero_add] at h2; exact h2.symm
        map_add := fun c₁ c₂ => tensorPure_add_right (N := (ProdLocAlg A f).toMod) m c₁ c₂
        map_neg := fun c => by
          let T := TensorAb A M (ProdLocAlg A f).toMod
          have h0 : @tensorPure A M (ProdLocAlg A f).toMod m (ProdLocAlg A f).zero = T.zero := by
            have h1 : @tensorPure A M (ProdLocAlg A f).toMod m (ProdLocAlg A f).zero =
                T.add (@tensorPure A M (ProdLocAlg A f).toMod m (ProdLocAlg A f).zero)
                      (@tensorPure A M (ProdLocAlg A f).toMod m (ProdLocAlg A f).zero) := by
              have hr := Quot.sound (AbCong.rel (@TensorRel.add_right A M (ProdLocAlg A f).toMod m (ProdLocAlg A f).zero (ProdLocAlg A f).zero))
              rw [(ProdLocAlg A f).zero_add] at hr; exact hr
            have h2 := congrArg (T.add (T.neg (@tensorPure A M (ProdLocAlg A f).toMod m (ProdLocAlg A f).zero))) h1
            rw [T.add_left_neg, ← T.add_assoc, T.add_left_neg, T.zero_add] at h2; exact h2.symm
          have hsum : T.add (@tensorPure A M (ProdLocAlg A f).toMod m ((ProdLocAlg A f).neg c))
              (@tensorPure A M (ProdLocAlg A f).toMod m c) = T.zero := by
            have hr := Quot.sound (AbCong.rel (@TensorRel.add_right A M (ProdLocAlg A f).toMod m ((ProdLocAlg A f).neg c) c))
            rw [(ProdLocAlg A f).add_left_neg] at hr; exact hr.symm.trans h0
          have h2 := congrArg (fun q => T.add q (T.neg (@tensorPure A M (ProdLocAlg A f).toMod m c))) hsum
          rw [T.add_assoc, ab_add_right_neg, T.add_zero, T.zero_add] at h2; exact h2
      }
      change abFinSum _ k (fun i => lHom.toFun ((prodLocInj A f i).toFun (b i))) = lHom.toFun b
      refine (abFinSum_map lHom k (fun i => (prodLocInj A f i).toFun (b i))).symm.trans (congrArg lHom.toFun ?_)
      funext j
      have hcoord : ∀ (m' : Nat) (g : Fin m' → (ProdLocAlg A f).Carrier),
          abFinSum (ProdLocAlg A f).toAbGroup m' g j = abFinSum (LocAlg A (f j)).toAbGroup m' (fun i => g i j) := by
        intro m'; induction m' with
        | zero => intro _; rfl
        | succ r ih =>
          intro g
          change (LocAlg A (f j)).add (abFinSum (ProdLocAlg A f).toAbGroup r (fun i => g i.castSucc) j) (g (Fin.last r) j) =
            (LocAlg A (f j)).add (abFinSum (LocAlg A (f j)).toAbGroup r (fun i => g i.castSucc j)) (g (Fin.last r) j)
          rw [ih]
      rw [hcoord k]
      rw [abFinSum_single (LocAlg A (f j)).toAbGroup j _ (fun i hi => by
        change (if h : j = i then h ▸ b i else (LocAlg A (f j)).zero) = _
        rw [dif_neg (Ne.symm hi)])]
      change (if h : j = j then h ▸ b j else (LocAlg A (f j)).zero) = b j
      rw [dif_pos rfl]) z

private lemma prodTensor_right_inv (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A)
    (x : (prodMod A (fun i => LocMod A (f i) M)).Carrier) :
    (prodTensorToProd A f M).toFun ((prodToTensor A f M).toFun x) = x := by
  funext j
  change (locTensorToMod A (f j) M).toFun ((modTensorMap (ModHom.id M) (prodLocProj A f j)).toFun
    (abFinSum _ k (fun i => (modTensorMap (ModHom.id M) (prodLocInj A f i)).toFun ((locModToTensor A (f i) M).toFun (x i))))) = x j
  let evalJ : AbHom (ModTensor A M (ProdLocAlg A f).toMod).toAbGroup (LocMod A (f j) M).toAbGroup := {
    toFun := fun t => (locTensorToMod A (f j) M).toFun ((modTensorMap (ModHom.id M) (prodLocProj A f j)).toFun t)
    map_zero := by rw [(modTensorMap _ _).map_zero, (locTensorToMod _ _ _).map_zero]
    map_add := fun t₁ t₂ => by rw [(modTensorMap _ _).map_add, (locTensorToMod _ _ _).map_add]
    map_neg := fun t => by rw [(modTensorMap _ _).map_neg, (locTensorToMod _ _ _).map_neg]
  }
  change evalJ.toFun (abFinSum _ k _) = x j
  refine (abFinSum_map evalJ k _).trans ?_
  rw [abFinSum_single (LocMod A (f j) M).toAbGroup j _ (fun i hi => by
    have hcomp0 : ∀ t, evalJ.toFun ((modTensorMap (ModHom.id M) (prodLocInj A f i)).toFun t) = (LocMod A (f j) M).zero :=
      modTensor_eq_of_pure
        { toFun := fun t => evalJ.toFun ((modTensorMap (ModHom.id M) (prodLocInj A f i)).toFun t)
          map_zero := by rw [(modTensorMap _ _).map_zero, evalJ.map_zero]
          map_add := fun t₁ t₂ => by rw [(modTensorMap _ _).map_add, evalJ.map_add]
          map_neg := fun t => by rw [(modTensorMap _ _).map_neg, evalJ.map_neg] }
        { toFun := fun _ => (LocMod A (f j) M).zero, map_zero := rfl,
          map_add := fun _ _ => ((LocMod A (f j) M).zero_add _).symm,
          map_neg := fun _ => (ab_neg_zero (LocMod A (f j) M).toAbGroup).symm }
        (fun m b => by
          change (locTensorToMod A (f j) M).toFun (@tensorPure A M (LocAlg A (f j)).toMod m
            (if h : j = i then h ▸ b else (LocAlg A (f j)).zero)) = _
          rw [dif_neg (Ne.symm hi)]
          exact (locMod_eq_zero_iff (M.act A.zero m) 0).mpr ⟨0, by rw [mod_zero_act, mod_act_zero]⟩)
    exact hcomp0 _)]
  have hcomp_id : ∀ t, evalJ.toFun ((modTensorMap (ModHom.id M) (prodLocInj A f j)).toFun t) =
      (locTensorToMod A (f j) M).toFun t :=
    modTensor_eq_of_pure
      { toFun := fun t => evalJ.toFun ((modTensorMap (ModHom.id M) (prodLocInj A f j)).toFun t)
        map_zero := by rw [(modTensorMap _ _).map_zero, evalJ.map_zero]
        map_add := fun t₁ t₂ => by rw [(modTensorMap _ _).map_add, evalJ.map_add]
        map_neg := fun t => by rw [(modTensorMap _ _).map_neg, evalJ.map_neg] }
      (locTensorToMod A (f j) M).toAbHom
      (fun m b => by
        change (locTensorToMod A (f j) M).toFun (@tensorPure A M (LocAlg A (f j)).toMod m
          (if h : j = j then h ▸ b else (LocAlg A (f j)).zero)) = _
        rw [dif_pos rfl])
  rw [hcomp_id, locTensor_right_inv]

private lemma prodTensor_nat (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) {M N : Mod A} (φ : ModHom M N)
    (z : (ModTensor A M (ProdLocAlg A f).toMod).Carrier) (i : Fin k) :
    (prodTensorToProd A f N).toFun ((modTensorMap φ (ModHom.id (ProdLocAlg A f).toMod)).toFun z) i =
    (locModMap A (f i) φ).toFun ((prodTensorToProd A f M).toFun z i) :=
  modTensor_eq_of_pure
    { toFun := fun t => (prodTensorToProd A f N).toFun ((modTensorMap φ (ModHom.id (ProdLocAlg A f).toMod)).toFun t) i
      map_zero := by rw [(modTensorMap _ _).map_zero, (prodTensorToProd A f N).map_zero]
      map_add := fun t₁ t₂ => by rw [(modTensorMap _ _).map_add, (prodTensorToProd A f N).map_add]
      map_neg := fun t => by rw [(modTensorMap _ _).map_neg, (prodTensorToProd A f N).map_neg] }
    { toFun := fun t => (locModMap A (f i) φ).toFun ((prodTensorToProd A f M).toFun t i)
      map_zero := by rw [(prodTensorToProd A f M).map_zero, (locModMap A (f i) φ).map_zero]
      map_add := fun t₁ t₂ => by rw [(prodTensorToProd A f M).map_add, (locModMap A (f i) φ).map_add]
      map_neg := fun t => by rw [(prodTensorToProd A f M).map_neg, (locModMap A (f i) φ).map_neg] }
    (fun m b => by
      change (locTensorToMod A (f i) N).toFun (@tensorPure A N (LocAlg A (f i)).toMod (φ.toFun m) (b i)) =
        (locModMap A (f i) φ).toFun ((locTensorToMod A (f i) M).toFun (@tensorPure A M (LocAlg A (f i)).toMod m (b i)))
      exact locTensor_nat A (f i) φ (@tensorPure A M (LocAlg A (f i)).toMod m (b i))) z

private lemma ann_add_pow {A : CommRing} (M : Mod A) (x y : A.Carrier) :
    ∀ (d r s : Nat) (m : M.Carrier), r + s = d →
      M.act (ringPow A x r) m = M.zero →
      M.act (ringPow A y s) m = M.zero →
      M.act (ringPow A (A.add x y) d) m = M.zero := by
  intro d; induction d with
  | zero =>
    intro r s m hrs hr _
    have hr0 : r = 0 := by omega
    subst hr0; exact hr
  | succ d' ih =>
    intro r s m hrs hr hs
    cases r with
    | zero =>
      dsimp only [ringPow] at hr; rw [M.one_act] at hr; rw [hr, mod_act_zero]
    | succ r' =>
      cases s with
      | zero =>
        dsimp only [ringPow] at hs; rw [M.one_act] at hs; rw [hs, mod_act_zero]
      | succ s' =>
        change M.act (A.mul (ringPow A (A.add x y) d') (A.add x y)) m = M.zero
        rw [M.mul_act, M.add_act, M.act_add]
        have hx : M.act (ringPow A (A.add x y) d') (M.act x m) = M.zero :=
          ih r' (s' + 1) (M.act x m) (by omega)
            (by rw [← M.mul_act]; exact hr)
            (by rw [← M.mul_act, A.mul_comm, M.mul_act, hs, mod_act_zero])
        have hy : M.act (ringPow A (A.add x y) d') (M.act y m) = M.zero :=
          ih (r' + 1) s' (M.act y m) (by omega)
            (by rw [← M.mul_act, A.mul_comm, M.mul_act, hr, mod_act_zero])
            (by rw [← M.mul_act]; exact hs)
        rw [hx, hy, M.zero_add]

private lemma prodLocAlg_isFaithfullyFlat (A : CommRing) {k : Nat} (f : Fin k → A.Carrier)
    (hcov : IsUnitCovering f) : IsFaithfullyFlat (ProdLocAlg A f) := by
  refine ⟨?_, ?_⟩
  · -- Flatness
    intro L M N g h hex z
    constructor
    · intro hz
      have hcoord : ∀ i : Fin k, ∃ w : (LocMod A (f i) L).Carrier,
          (locModMap A (f i) g).toFun w = (prodTensorToProd A f M).toFun z i := fun i => by
        have hhi : (locModMap A (f i) h).toFun ((prodTensorToProd A f M).toFun z i) = (LocMod A (f i) N).zero := by
          rw [← prodTensor_nat A f h z i, hz, (prodTensorToProd A f N).map_zero]
        exact (locModMap_exact A (f i) g h hex _).mp hhi
      let w : (prodMod A (fun i => LocMod A (f i) L)).Carrier := fun i => Classical.choose (hcoord i)
      refine ⟨(prodToTensor A f L).toFun w, ?_⟩
      have heq : (prodTensorToProd A f M).toFun ((modTensorMap g (ModHom.id (ProdLocAlg A f).toMod)).toFun ((prodToTensor A f L).toFun w)) =
          (prodTensorToProd A f M).toFun z := by
        funext i
        rw [prodTensor_nat A f g, prodTensor_right_inv]
        exact Classical.choose_spec (hcoord i)
      exact (prodTensor_left_inv A f M _).symm.trans ((congrArg (prodToTensor A f M).toFun heq).trans (prodTensor_left_inv A f M z))
    · rintro ⟨w, rfl⟩
      have heq : (prodTensorToProd A f N).toFun ((modTensorMap h (ModHom.id (ProdLocAlg A f).toMod)).toFun
          ((modTensorMap g (ModHom.id (ProdLocAlg A f).toMod)).toFun w)) = (prodMod A (fun i => LocMod A (f i) N)).zero := by
        funext i
        rw [prodTensor_nat A f h, prodTensor_nat A f g]
        exact (locModMap_exact A (f i) g h hex _).mpr ⟨(prodTensorToProd A f L).toFun w i, rfl⟩
      exact (prodTensor_left_inv A f N _).symm.trans ((congrArg (prodToTensor A f N).toFun heq).trans (prodToTensor A f N).map_zero)
  · -- Faithfulness
    intro M hzero m
    have hann : ∀ i : Fin k, ∃ t : Nat, M.act (ringPow A (f i) t) m = M.zero := fun i => by
      have h0 : (prodTensorToProd A f M).toFun (@tensorPure A M (ProdLocAlg A f).toMod m (ProdLocAlg A f).one) i =
          (LocMod A (f i) M).zero := by
        have hz : @tensorPure A M (ProdLocAlg A f).toMod m (ProdLocAlg A f).one = (ModTensor A M (ProdLocAlg A f).toMod).zero := hzero _
        exact (congrArg (fun t => (prodTensorToProd A f M).toFun t i) hz).trans
          (congrArg (fun g : (prodMod A (fun j => LocMod A (f j) M)).Carrier => g i) (prodTensorToProd A f M).map_zero)
      have h1 : Quot.mk (LocModRel A (f i) M) (m, 0) = (LocMod A (f i) M).zero := by
        have h1' : Quot.mk (LocModRel A (f i) M) (M.act A.one m, 0) = (LocMod A (f i) M).zero := h0
        rw [M.one_act] at h1'; exact h1'
      exact (locMod_eq_zero_iff m 0).mp h1
    rcases hcov with ⟨a, ha⟩
    have hsum_ann : ∀ (n : Nat) (g : Fin n → A.Carrier),
        (∀ i, ∃ t : Nat, M.act (ringPow A (g i) t) m = M.zero) →
        ∃ T : Nat, M.act (ringPow A (abFinSum A.toAbGroup n g) T) m = M.zero := by
      intro n; induction n with
      | zero =>
        intro g _
        exact ⟨1, by change M.act (A.mul A.one A.zero) m = M.zero; rw [A.one_mul, mod_zero_act]⟩
      | succ r ih =>
        intro g hg
        obtain ⟨T1, hT1⟩ := ih (fun i => g i.castSucc) (fun i => hg i.castSucc)
        obtain ⟨T2, hT2⟩ := hg (Fin.last r)
        exact ⟨T1 + T2, ann_add_pow M _ _ (T1 + T2) T1 T2 m rfl hT1 hT2⟩
    obtain ⟨T, hT⟩ := hsum_ann k (fun i => A.mul (a i) (f i)) (fun i => by
      obtain ⟨t, ht⟩ := hann i
      exact ⟨t, by rw [ringPow_mul, M.mul_act, ht, mod_act_zero]⟩)
    rw [ha, ringPow_one, M.one_act] at hT
    exact hT

/-! ## Part 3c: Amitsur ≅ Čech Isomorphism and Vanishing of Čech Cohomology -/

/-- Isomorphism `(M_g)_h ≅ M_{gh}`. -/
private def locLocTo (A : CommRing) (g h : A.Carrier) (M : Mod A) :
    ModHom (LocMod A h (LocMod A g M)) (LocMod A (A.mul g h) M) where
  toFun := Quot.lift
    (fun p : (LocMod A g M).Carrier × Nat =>
      Quot.lift (fun q : M.Carrier × Nat =>
        Quot.mk (LocModRel A (A.mul g h) M) (M.act (A.mul (ringPow A h q.2) (ringPow A g p.2)) q.1, q.2 + p.2))
        (fun q₁ q₂ ⟨t, ht⟩ => by
          have : Std.Associative A.mul := ⟨A.mul_assoc⟩
          have : Std.Commutative A.mul := ⟨A.mul_comm⟩
          apply Quot.sound; refine ⟨t, ?_⟩
          have h1 : M.act (ringPow A (A.mul g h) (q₂.2 + p.2))
              (M.act (A.mul (ringPow A h q₁.2) (ringPow A g p.2)) q₁.1) =
              M.act (A.mul (A.mul (ringPow A g p.2) (ringPow A g p.2))
                (A.mul (ringPow A h q₁.2) (A.mul (ringPow A h q₂.2) (ringPow A h p.2))))
                (M.act (ringPow A g q₂.2) q₁.1) := by
            rw [ringPow_mul, ringPow_add A g q₂.2 p.2, ringPow_add A h q₂.2 p.2, ← M.mul_act, ← M.mul_act]
            congr 1; ac_rfl
          have h2 : M.act (ringPow A (A.mul g h) (q₁.2 + p.2))
              (M.act (A.mul (ringPow A h q₂.2) (ringPow A g p.2)) q₂.1) =
              M.act (A.mul (A.mul (ringPow A g p.2) (ringPow A g p.2))
                (A.mul (ringPow A h q₁.2) (A.mul (ringPow A h q₂.2) (ringPow A h p.2))))
                (M.act (ringPow A g q₁.2) q₂.1) := by
            rw [ringPow_mul, ringPow_add A g q₁.2 p.2, ringPow_add A h q₁.2 p.2, ← M.mul_act, ← M.mul_act]
            congr 1; ac_rfl
          rw [h1, h2, ← mod_act_neg, ← M.act_add, ringPow_mul, ← M.mul_act,
              A.mul_comm (A.mul (ringPow A g t) (ringPow A h t)),
              A.mul_assoc, A.mul_comm (ringPow A g t) (ringPow A h t),
              M.mul_act, M.mul_act, M.mul_act, M.mul_act, M.mul_act, M.mul_act, ht,
              mod_act_zero, mod_act_zero, mod_act_zero, mod_act_zero, mod_act_zero, mod_act_zero]) p.1)
    (fun p₁ p₂ ⟨t, ht⟩ => by
      have : Std.Associative A.mul := ⟨A.mul_assoc⟩
      have : Std.Commutative A.mul := ⟨A.mul_comm⟩
      rcases p₁ with ⟨x₁, k₁⟩; rcases p₂ with ⟨x₂, k₂⟩
      induction x₁ using Quot.ind with | _ q₁ =>
      induction x₂ using Quot.ind with | _ q₂ =>
      obtain ⟨s, hs⟩ := (locMod_eq_zero_iff _ _).mp ht
      apply Quot.sound; refine ⟨t + s, ?_⟩
      dsimp only [] at hs ⊢
      have hfactor : M.act (ringPow A (A.mul g h) (t + s))
          (M.add
            (M.act (ringPow A (A.mul g h) (q₂.2 + k₂)) (M.act (A.mul (ringPow A h q₁.2) (ringPow A g k₁)) q₁.1))
            (M.neg (M.act (ringPow A (A.mul g h) (q₁.2 + k₁)) (M.act (A.mul (ringPow A h q₂.2) (ringPow A g k₂)) q₂.1)))) =
          M.act (A.mul (A.mul (ringPow A g t) (ringPow A h s))
            (A.mul (A.mul (ringPow A g k₁) (ringPow A g k₂)) (A.mul (ringPow A h q₁.2) (ringPow A h q₂.2))))
            (M.act (ringPow A g s) (M.act (ringPow A h t)
              (M.add (M.act (ringPow A g q₂.2) (M.act (ringPow A h k₂) q₁.1))
                     (M.neg (M.act (ringPow A g q₁.2) (M.act (ringPow A h k₁) q₂.1)))))) := by
        rw [M.act_add, M.act_add, M.act_add, M.act_add, mod_act_neg, mod_act_neg, mod_act_neg, mod_act_neg,
            ringPow_mul, ringPow_mul, ringPow_mul,
            ringPow_add A g t s, ringPow_add A h t s,
            ringPow_add A g q₂.2 k₂, ringPow_add A h q₂.2 k₂,
            ringPow_add A g q₁.2 k₁, ringPow_add A h q₁.2 k₁]
        congr 1
        · rw [← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act]
          congr 1; ac_rfl
        · congr 1
          rw [← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act]
          congr 1; ac_rfl
      rw [hfactor]
      have hs' : M.act (ringPow A g s) (M.act (ringPow A h t)
          (M.add (M.act (ringPow A g q₂.2) (M.act (ringPow A h k₂) q₁.1))
                 (M.neg (M.act (ringPow A g q₁.2) (M.act (ringPow A h k₁) q₂.1))))) = M.zero := by
        have h1 : M.act (ringPow A g s) (M.act (ringPow A h t)
            (M.add (M.act (ringPow A g q₂.2) (M.act (ringPow A h k₂) q₁.1))
                   (M.neg (M.act (ringPow A g q₁.2) (M.act (ringPow A h k₁) q₂.1))))) =
            M.act (ringPow A g s) (M.act (ringPow A h t)
              (M.add (M.act (ringPow A g q₂.2) (M.act (ringPow A h k₂) q₁.1))
                     (M.act (ringPow A g q₁.2) (M.neg (M.act (ringPow A h k₁) q₂.1))))) := by
          rw [mod_act_neg]
        rw [h1]; exact hs
      rw [hs', mod_act_zero])
  map_zero := congrArg (Quot.mk _) (Prod.ext (mod_act_zero M _) rfl)
  map_add := fun x y => Quot.inductionOn x fun ⟨x₁, k₁⟩ => Quot.inductionOn y fun ⟨x₂, k₂⟩ =>
    Quot.inductionOn x₁ fun q₁ => Quot.inductionOn x₂ fun q₂ => by
      have : Std.Associative A.mul := ⟨A.mul_assoc⟩
      have : Std.Commutative A.mul := ⟨A.mul_comm⟩
      apply Quot.sound; refine ⟨0, ?_⟩
      change M.act A.one (M.add
        (M.act (ringPow A (A.mul g h) ((q₁.2 + k₁) + (q₂.2 + k₂)))
          (M.act (A.mul (ringPow A h (q₁.2 + q₂.2)) (ringPow A g (k₁ + k₂)))
            (M.add (M.act (ringPow A g q₂.2) (M.act (ringPow A h k₂) q₁.1))
                   (M.act (ringPow A g q₁.2) (M.act (ringPow A h k₁) q₂.1)))))
        (M.neg (M.act (ringPow A (A.mul g h) ((q₁.2 + q₂.2) + (k₁ + k₂)))
          (M.add (M.act (ringPow A (A.mul g h) (q₂.2 + k₂)) (M.act (A.mul (ringPow A h q₁.2) (ringPow A g k₁)) q₁.1))
                 (M.act (ringPow A (A.mul g h) (q₁.2 + k₁)) (M.act (A.mul (ringPow A h q₂.2) (ringPow A g k₂)) q₂.1)))))) = M.zero
      have hexp : (q₁.2 + k₁) + (q₂.2 + k₂) = (q₁.2 + q₂.2) + (k₁ + k₂) := by omega
      rw [hexp, M.one_act, M.act_add, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act,
          ← M.mul_act, ← M.mul_act]
      have h1 : A.mul (A.mul (A.mul (ringPow A h (q₁.2 + q₂.2)) (ringPow A g (k₁ + k₂))) (ringPow A g q₂.2)) (ringPow A h k₂) =
          A.mul (ringPow A (A.mul g h) (q₂.2 + k₂)) (A.mul (ringPow A h q₁.2) (ringPow A g k₁)) := by
        rw [ringPow_mul, ringPow_add, ringPow_add, ringPow_add, ringPow_add]; ac_rfl
      have h2 : A.mul (A.mul (A.mul (ringPow A h (q₁.2 + q₂.2)) (ringPow A g (k₁ + k₂))) (ringPow A g q₁.2)) (ringPow A h k₁) =
          A.mul (ringPow A (A.mul g h) (q₁.2 + k₁)) (A.mul (ringPow A h q₂.2) (ringPow A g k₂)) := by
        rw [ringPow_mul, ringPow_add, ringPow_add, ringPow_add, ringPow_add]; ac_rfl
      rw [h1, h2, ab_add_right_neg]
  map_neg := fun x => Quot.inductionOn x fun ⟨x₁, k₁⟩ => Quot.inductionOn x₁ fun q₁ =>
    congrArg (Quot.mk _) (Prod.ext (mod_act_neg M _ q₁.1) rfl)
  map_act := fun a x => Quot.inductionOn x fun ⟨x₁, k₁⟩ => Quot.inductionOn x₁ fun q₁ =>
    congrArg (Quot.mk _) (Prod.ext (by rw [← M.mul_act, ← M.mul_act, A.mul_comm a]) rfl)

private def locLocInv (A : CommRing) (g h : A.Carrier) (M : Mod A) :
    ModHom (LocMod A (A.mul g h) M) (LocMod A h (LocMod A g M)) where
  toFun := Quot.lift (fun p : M.Carrier × Nat => Quot.mk (LocModRel A h (LocMod A g M)) (Quot.mk (LocModRel A g M) (p.1, p.2), p.2))
    (fun p q ⟨t, ht⟩ => by
      have : Std.Associative A.mul := ⟨A.mul_assoc⟩
      have : Std.Commutative A.mul := ⟨A.mul_comm⟩
      apply Quot.sound; refine ⟨t, ?_⟩
      change Quot.mk (LocModRel A g M)
        (M.act (ringPow A h t) (M.add (M.act (ringPow A g q.2) (M.act (ringPow A h q.2) p.1))
          (M.act (ringPow A g p.2) (M.neg (M.act (ringPow A h p.2) q.1)))), p.2 + q.2) = (LocMod A g M).zero
      apply (locMod_eq_zero_iff _ _).mpr; refine ⟨t, ?_⟩
      rw [← M.mul_act, ← ringPow_mul]
      have h1 : M.add (M.act (ringPow A g q.2) (M.act (ringPow A h q.2) p.1))
          (M.act (ringPow A g p.2) (M.neg (M.act (ringPow A h p.2) q.1))) =
          M.add (M.act (ringPow A (A.mul g h) q.2) p.1) (M.neg (M.act (ringPow A (A.mul g h) p.2) q.1)) := by
        rw [mod_act_neg, ← M.mul_act, ← M.mul_act, ringPow_mul, ringPow_mul]
      rw [h1]; exact ht)
  map_zero := rfl
  map_add := fun x y => Quot.inductionOn x fun p => Quot.inductionOn y fun q => by
    have : Std.Associative A.mul := ⟨A.mul_assoc⟩
    have : Std.Commutative A.mul := ⟨A.mul_comm⟩
    apply Quot.sound; refine ⟨0, ?_⟩
    change (LocMod A g M).act A.one ((LocMod A g M).add
      ((LocMod A g M).act (ringPow A h (p.2 + q.2)) (Quot.mk (LocModRel A g M)
        (M.add (M.act (ringPow A (A.mul g h) q.2) p.1) (M.act (ringPow A (A.mul g h) p.2) q.1), p.2 + q.2)))
      ((LocMod A g M).neg ((LocMod A g M).act (ringPow A h (p.2 + q.2))
        (Quot.mk (LocModRel A g M)
          (M.add (M.act (ringPow A g q.2) (M.act (ringPow A h q.2) p.1))
                 (M.act (ringPow A g p.2) (M.act (ringPow A h p.2) q.1)), p.2 + q.2))))) = (LocMod A g M).zero
    have h1 : M.add (M.act (ringPow A (A.mul g h) q.2) p.1) (M.act (ringPow A (A.mul g h) p.2) q.1) =
        M.add (M.act (ringPow A g q.2) (M.act (ringPow A h q.2) p.1))
              (M.act (ringPow A g p.2) (M.act (ringPow A h p.2) q.1)) := by
      rw [← M.mul_act, ← M.mul_act, ringPow_mul, ringPow_mul]
    rw [h1, ab_add_right_neg, mod_act_zero]
  map_neg := fun x => Quot.inductionOn x fun _ => rfl
  map_act := fun a x => Quot.inductionOn x fun _ => rfl

private lemma locLoc_left_inv (A : CommRing) (g h : A.Carrier) (M : Mod A) (x : (LocMod A h (LocMod A g M)).Carrier) :
    (locLocInv A g h M).toFun ((locLocTo A g h M).toFun x) = x :=
  Quot.inductionOn x fun ⟨x₁, k₁⟩ => Quot.inductionOn x₁ fun q₁ => by
    have : Std.Associative A.mul := ⟨A.mul_assoc⟩
    have : Std.Commutative A.mul := ⟨A.mul_comm⟩
    apply Quot.sound; refine ⟨0, ?_⟩
    change (LocMod A g M).act A.one ((LocMod A g M).add
      ((LocMod A g M).act (ringPow A h k₁) (Quot.mk (LocModRel A g M) (M.act (A.mul (ringPow A h q₁.2) (ringPow A g k₁)) q₁.1, q₁.2 + k₁)))
      ((LocMod A g M).neg ((LocMod A g M).act (ringPow A h (q₁.2 + k₁)) (Quot.mk (LocModRel A g M) q₁)))) = (LocMod A g M).zero
    have heq : (LocMod A g M).act (ringPow A h k₁) (Quot.mk (LocModRel A g M) (M.act (A.mul (ringPow A h q₁.2) (ringPow A g k₁)) q₁.1, q₁.2 + k₁)) =
        (LocMod A g M).act (ringPow A h (q₁.2 + k₁)) (Quot.mk (LocModRel A g M) q₁) := by
      apply Quot.sound; refine ⟨0, ?_⟩
      change M.act A.one (M.add
        (M.act (ringPow A g q₁.2) (M.act (ringPow A h k₁) (M.act (A.mul (ringPow A h q₁.2) (ringPow A g k₁)) q₁.1)))
        (M.neg (M.act (ringPow A g (q₁.2 + k₁)) (M.act (ringPow A h (q₁.2 + k₁)) q₁.1)))) = M.zero
      rw [← M.mul_act, ← M.mul_act, ← M.mul_act, ringPow_add A g q₁.2 k₁, ringPow_add A h q₁.2 k₁]
      have hc : A.mul (A.mul (ringPow A g q₁.2) (ringPow A h k₁)) (A.mul (ringPow A h q₁.2) (ringPow A g k₁)) =
          A.mul (A.mul (ringPow A g q₁.2) (ringPow A g k₁)) (A.mul (ringPow A h q₁.2) (ringPow A h k₁)) := by ac_rfl
      rw [hc, ab_add_right_neg, mod_act_zero]
    rw [heq, ab_add_right_neg, mod_act_zero]

private lemma locLoc_right_inv (A : CommRing) (g h : A.Carrier) (M : Mod A) (x : (LocMod A (A.mul g h) M).Carrier) :
    (locLocTo A g h M).toFun ((locLocInv A g h M).toFun x) = x :=
  Quot.inductionOn x fun p => by
    have : Std.Associative A.mul := ⟨A.mul_assoc⟩
    have : Std.Commutative A.mul := ⟨A.mul_comm⟩
    apply Quot.sound; refine ⟨0, ?_⟩
    change M.act A.one (M.add
      (M.act (ringPow A (A.mul g h) p.2) (M.act (A.mul (ringPow A h p.2) (ringPow A g p.2)) p.1))
      (M.neg (M.act (ringPow A (A.mul g h) (p.2 + p.2)) p.1))) = M.zero
    rw [← M.mul_act, ringPow_add, ringPow_mul]
    have hc : A.mul (A.mul (ringPow A g p.2) (ringPow A h p.2)) (A.mul (ringPow A h p.2) (ringPow A g p.2)) =
        A.mul (A.mul (ringPow A g p.2) (ringPow A h p.2)) (A.mul (ringPow A g p.2) (ringPow A h p.2)) := by ac_rfl
    rw [hc, ab_add_right_neg, mod_act_zero]

private def finSnoc {n k : Nat} (τ : Fin n → Fin k) (i : Fin k) : Fin (n + 1) → Fin k :=
  fun j => if h : j.val < n then τ ⟨j.val, h⟩ else i

private lemma finSnoc_castSucc {n k : Nat} (τ : Fin n → Fin k) (i : Fin k) (j : Fin n) :
    finSnoc τ i j.castSucc = τ j := by
  dsimp only [finSnoc]
  have h : j.castSucc.val < n := j.isLt
  rw [dif_pos h]; rfl

private lemma finSnoc_last {n k : Nat} (τ : Fin n → Fin k) (i : Fin k) :
    finSnoc τ i (Fin.last n) = i := by
  dsimp only [finSnoc]
  have h : ¬ (Fin.last n).val < n := Nat.lt_irrefl n
  rw [dif_neg h]

private lemma finSnoc_eta {n k : Nat} (σ : Fin (n + 1) → Fin k) :
    finSnoc (fun j : Fin n => σ j.castSucc) (σ (Fin.last n)) = σ := by
  funext j
  dsimp only [finSnoc]
  by_cases h : j.val < n
  · rw [dif_pos h]; congr 1
  · rw [dif_neg h]
    have hj : j.val = n := by have := j.isLt; omega
    exact congrArg σ (Fin.ext hj.symm)

private def finFunEqDec : ∀ (n k : Nat), DecidableEq (Fin n → Fin k)
  | 0, _ => fun _ _ => isTrue (funext fun x => Fin.elim0 x)
  | n + 1, k => fun σ τ =>
    match inferInstanceAs (Decidable (σ (Fin.last n) = τ (Fin.last n))),
          finFunEqDec n k (fun j => σ j.castSucc) (fun j => τ j.castSucc) with
    | isTrue h1, isTrue h2 => isTrue (by
        rw [← finSnoc_eta σ, ← finSnoc_eta τ, h1, h2])
    | isFalse h1, _ => isFalse (fun h => h1 (congrFun h (Fin.last n)))
    | _, isFalse h2 => isFalse (fun h => h2 (funext fun j => congrFun h j.castSucc))

private def finFunSum (G : AbGroup) : ∀ (n k : Nat), ((Fin n → Fin k) → G.Carrier) → G.Carrier
  | 0, _, g => g Fin.elim0
  | n + 1, k, g => abFinSum G k (fun i => finFunSum G n k (fun τ => g (finSnoc τ i)))

private lemma finFunSum_zero (G : AbGroup) : ∀ (n k : Nat) (g : (Fin n → Fin k) → G.Carrier),
    (∀ σ, g σ = G.zero) → finFunSum G n k g = G.zero
  | 0, _, _, h => h Fin.elim0
  | n + 1, k, _, h => abFinSum_zero G k _ (fun i => finFunSum_zero G n k _ (fun τ => h (finSnoc τ i)))

private lemma finFunSum_add (G : AbGroup) : ∀ (n k : Nat) (g₁ g₂ : (Fin n → Fin k) → G.Carrier),
    finFunSum G n k (fun σ => G.add (g₁ σ) (g₂ σ)) = G.add (finFunSum G n k g₁) (finFunSum G n k g₂)
  | 0, _, _, _ => rfl
  | n + 1, k, g₁, g₂ => by
    change abFinSum G k (fun i => finFunSum G n k (fun τ => G.add (g₁ (finSnoc τ i)) (g₂ (finSnoc τ i)))) = _
    rw [abFinSum_congr G (fun i => finFunSum_add G n k (fun τ => g₁ (finSnoc τ i)) (fun τ => g₂ (finSnoc τ i)))]
    exact abFinSum_add G k _ _

private lemma finFunSum_neg (G : AbGroup) : ∀ (n k : Nat) (g : (Fin n → Fin k) → G.Carrier),
    finFunSum G n k (fun σ => G.neg (g σ)) = G.neg (finFunSum G n k g)
  | 0, _, _ => rfl
  | n + 1, k, g => by
    change abFinSum G k (fun i => finFunSum G n k (fun τ => G.neg (g (finSnoc τ i)))) = _
    rw [abFinSum_congr G (fun i => finFunSum_neg G n k (fun τ => g (finSnoc τ i)))]
    exact abFinSum_neg G k _

private lemma finFunSum_act {A : CommRing} (M : Mod A) (a : A.Carrier) : ∀ (n k : Nat) (g : (Fin n → Fin k) → M.Carrier),
    finFunSum M.toAbGroup n k (fun σ => M.act a (g σ)) = M.act a (finFunSum M.toAbGroup n k g)
  | 0, _, _ => rfl
  | n + 1, k, g => by
    change abFinSum M.toAbGroup k (fun i => finFunSum M.toAbGroup n k (fun τ => M.act a (g (finSnoc τ i)))) = _
    rw [abFinSum_congr M.toAbGroup (fun i => finFunSum_act M a n k (fun τ => g (finSnoc τ i)))]
    exact abFinSum_act M a k _

private lemma finFunSum_congr (G : AbGroup) : ∀ {n k : Nat} {g₁ g₂ : (Fin n → Fin k) → G.Carrier},
    (∀ σ, g₁ σ = g₂ σ) → finFunSum G n k g₁ = finFunSum G n k g₂
  | 0, _, _, _, h => h Fin.elim0
  | n + 1, k, _, _, h => abFinSum_congr G (fun i => finFunSum_congr G (fun τ => h (finSnoc τ i)))

private lemma finFunSum_map {G H : AbGroup} (φ : AbHom G H) : ∀ (n k : Nat) (g : (Fin n → Fin k) → G.Carrier),
    φ.toFun (finFunSum G n k g) = finFunSum H n k (fun σ => φ.toFun (g σ))
  | 0, _, _ => rfl
  | n + 1, k, g => by
    change φ.toFun (abFinSum G k _) = abFinSum H k _
    rw [abFinSum_map φ k]
    exact abFinSum_congr H (fun i => finFunSum_map φ n k (fun τ => g (finSnoc τ i)))

private lemma finFunSum_single (G : AbGroup) : ∀ {n k : Nat} (σ₀ : Fin n → Fin k) (g : (Fin n → Fin k) → G.Carrier),
    (∀ σ, σ ≠ σ₀ → g σ = G.zero) → finFunSum G n k g = g σ₀
  | 0, _, σ₀, g, _ => congrArg g (funext fun x => Fin.elim0 x)
  | n + 1, k, σ₀, g, h => by
    change abFinSum G k (fun i => finFunSum G n k (fun τ => g (finSnoc τ i))) = g σ₀
    rw [abFinSum_single G (σ₀ (Fin.last n)) _ (fun i hi =>
      finFunSum_zero G n k _ (fun τ => h (finSnoc τ i) (fun heq => hi (by
        have := congrFun heq (Fin.last n); rw [finSnoc_last] at this; exact this))))]
    rw [finFunSum_single G (fun j => σ₀ j.castSucc) (fun τ => g (finSnoc τ (σ₀ (Fin.last n)))) (fun τ hτ => h (finSnoc τ (σ₀ (Fin.last n))) (fun heq => hτ (funext fun j => by
      have := congrFun heq j.castSucc; rw [finSnoc_castSucc] at this; exact this)))]
    rw [finSnoc_eta]

private lemma tupleProd_finSnoc (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (n : Nat)
    (τ : Fin (n + 1) → Fin k) (i : Fin k) :
    tupleProd A f (n + 2) (finSnoc τ i) = A.mul (tupleProd A f (n + 1) τ) (f i) := by
  change A.mul (tupleProd A f (n + 1) (fun j => finSnoc τ i j.castSucc)) (f (finSnoc τ i (Fin.last (n + 1)))) = _
  have h1 : (fun j : Fin (n + 1) => finSnoc τ i j.castSucc) = τ := funext (finSnoc_castSucc τ i)
  rw [h1, finSnoc_last]

private def cechEval (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) (n : Nat)
    (τ : Fin (n + 1) → Fin k) : ModHom (cechObj A f M (n + 1)) (LocMod A (tupleProd A f (n + 1) τ) M) where
  toFun := fun x => x τ
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_act := fun _ _ => rfl

private def cechInj (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) (n : Nat)
    (τ : Fin (n + 1) → Fin k) : ModHom (LocMod A (tupleProd A f (n + 1) τ) M) (cechObj A f M (n + 1)) where
  toFun := fun x σ =>
    letI := finFunEqDec (n + 1) k
    if h : σ = τ then h ▸ x else (LocMod A (tupleProd A f (n + 1) σ) M).zero
  map_zero := funext fun σ => by
    let := finFunEqDec (n + 1) k
    change (if h : σ = τ then h ▸ (LocMod A (tupleProd A f (n + 1) τ) M).zero else (LocMod A (tupleProd A f (n + 1) σ) M).zero) = _
    by_cases h : σ = τ
    · subst h; simp
    · simp [h]
  map_add := fun x y => funext fun σ => by
    let := finFunEqDec (n + 1) k
    change (if h : σ = τ then h ▸ (LocMod A (tupleProd A f (n + 1) τ) M).add x y else (LocMod A (tupleProd A f (n + 1) σ) M).zero) =
      (LocMod A (tupleProd A f (n + 1) σ) M).add
        (if h : σ = τ then h ▸ x else (LocMod A (tupleProd A f (n + 1) σ) M).zero)
        (if h : σ = τ then h ▸ y else (LocMod A (tupleProd A f (n + 1) σ) M).zero)
    by_cases h : σ = τ
    · subst h; simp
    · simp [h, (LocMod A (tupleProd A f (n + 1) σ) M).zero_add]
  map_neg := fun x => funext fun σ => by
    let := finFunEqDec (n + 1) k
    change (if h : σ = τ then h ▸ (LocMod A (tupleProd A f (n + 1) τ) M).neg x else (LocMod A (tupleProd A f (n + 1) σ) M).zero) =
      (LocMod A (tupleProd A f (n + 1) σ) M).neg (if h : σ = τ then h ▸ x else (LocMod A (tupleProd A f (n + 1) σ) M).zero)
    by_cases h : σ = τ
    · subst h; simp
    · simp [h, ab_neg_zero (LocMod A (tupleProd A f (n + 1) σ) M).toAbGroup]
  map_act := fun a x => funext fun σ => by
    let := finFunEqDec (n + 1) k
    change (if h : σ = τ then h ▸ (LocMod A (tupleProd A f (n + 1) τ) M).act a x else (LocMod A (tupleProd A f (n + 1) σ) M).zero) =
      (LocMod A (tupleProd A f (n + 1) σ) M).act a (if h : σ = τ then h ▸ x else (LocMod A (tupleProd A f (n + 1) σ) M).zero)
    by_cases h : σ = τ
    · subst h; simp
    · rw [dif_neg h, dif_neg h]; exact (mod_act_zero (LocMod A (tupleProd A f (n + 1) σ) M) a).symm

private def cechStepTo (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ n : Nat, ModHom (ModTensor A (cechObj A f M n) (ProdLocAlg A f).toMod) (cechObj A f M (n + 1))
  | 0 => {
      toFun := fun z σ =>
        (locModCast M (A.one_mul (f (σ (Fin.last 0)))).symm).toFun
          ((prodTensorToProd A f M).toFun z (σ (Fin.last 0)))
      map_zero := funext fun σ => by rw [(prodTensorToProd A f M).map_zero]; exact (locModCast M _).map_zero
      map_add := fun x y => funext fun σ => by rw [(prodTensorToProd A f M).map_add]; exact (locModCast M _).map_add _ _
      map_neg := fun x => funext fun σ => by rw [(prodTensorToProd A f M).map_neg]; exact (locModCast M _).map_neg _
      map_act := fun a x => funext fun σ => by rw [(prodTensorToProd A f M).map_act]; exact (locModCast M _).map_act a _
    }
  | n + 1 => {
      toFun := fun z σ =>
        (locLocTo A (tupleProd A f (n + 1) (fun j => σ j.castSucc)) (f (σ (Fin.last (n + 1)))) M).toFun
          ((locModMap A (f (σ (Fin.last (n + 1)))) (cechEval A f M n (fun j => σ j.castSucc))).toFun
            ((prodTensorToProd A f (cechObj A f M (n + 1))).toFun z (σ (Fin.last (n + 1)))))
      map_zero := funext fun σ => by
        rw [(prodTensorToProd A f _).map_zero]
        exact (congrArg (locLocTo A _ _ M).toFun (locModMap A _ _).map_zero).trans (locLocTo A _ _ M).map_zero
      map_add := fun x y => funext fun σ => by
        rw [(prodTensorToProd A f _).map_add]
        exact (congrArg (locLocTo A _ _ M).toFun ((locModMap A _ _).map_add _ _)).trans ((locLocTo A _ _ M).map_add _ _)
      map_neg := fun x => funext fun σ => by
        rw [(prodTensorToProd A f _).map_neg]
        exact (congrArg (locLocTo A _ _ M).toFun ((locModMap A _ _).map_neg _)).trans ((locLocTo A _ _ M).map_neg _)
      map_act := fun a x => funext fun σ => by
        rw [(prodTensorToProd A f _).map_act]
        exact (congrArg (locLocTo A _ _ M).toFun ((locModMap A _ _).map_act a _)).trans ((locLocTo A _ _ M).map_act a _)
    }

private def cechStepInv (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ n : Nat, ModHom (cechObj A f M (n + 1)) (ModTensor A (cechObj A f M n) (ProdLocAlg A f).toMod)
  | 0 => {
      toFun := fun x => (prodToTensor A f M).toFun (fun i =>
        (locModCast M (A.one_mul (f i))).toFun (x (fun _ => i)))
      map_zero := by
        have h : (fun i : Fin k => (locModCast M (A.one_mul (f i))).toFun ((cechObj A f M 1).zero (fun _ => i))) =
            (prodMod A (fun i => LocMod A (f i) M)).zero :=
          funext fun i => (locModCast M (A.one_mul (f i))).map_zero
        rw [h, (prodToTensor A f M).map_zero]
      map_add := fun x y => by
        have h : (fun i : Fin k => (locModCast M (A.one_mul (f i))).toFun ((cechObj A f M 1).add x y (fun _ => i))) =
            (prodMod A (fun i => LocMod A (f i) M)).add
              (fun i => (locModCast M (A.one_mul (f i))).toFun (x (fun _ => i)))
              (fun i => (locModCast M (A.one_mul (f i))).toFun (y (fun _ => i))) :=
          funext fun i => (locModCast M (A.one_mul (f i))).map_add _ _
        rw [h, (prodToTensor A f M).map_add]
      map_neg := fun x => by
        have h : (fun i : Fin k => (locModCast M (A.one_mul (f i))).toFun ((cechObj A f M 1).neg x (fun _ => i))) =
            (prodMod A (fun i => LocMod A (f i) M)).neg
              (fun i => (locModCast M (A.one_mul (f i))).toFun (x (fun _ => i))) :=
          funext fun i => (locModCast M (A.one_mul (f i))).map_neg _
        rw [h, (prodToTensor A f M).map_neg]
      map_act := fun a x => by
        have h : (fun i : Fin k => (locModCast M (A.one_mul (f i))).toFun ((cechObj A f M 1).act a x (fun _ => i))) =
            (prodMod A (fun i => LocMod A (f i) M)).act a
              (fun i => (locModCast M (A.one_mul (f i))).toFun (x (fun _ => i))) :=
          funext fun i => (locModCast M (A.one_mul (f i))).map_act a _
        rw [h, (prodToTensor A f M).map_act]
    }
  | n + 1 => {
      toFun := fun y => (prodToTensor A f (cechObj A f M (n + 1))).toFun (fun i =>
        finFunSum (LocMod A (f i) (cechObj A f M (n + 1))).toAbGroup (n + 1) k (fun τ =>
          (locModMap A (f i) (cechInj A f M n τ)).toFun
            ((locLocInv A (tupleProd A f (n + 1) τ) (f i) M).toFun
              ((locModCast M (tupleProd_finSnoc A f n τ i)).toFun (y (finSnoc τ i))))))
      map_zero := by
        have h : (fun i : Fin k => finFunSum (LocMod A (f i) (cechObj A f M (n + 1))).toAbGroup (n + 1) k (fun τ =>
            (locModMap A (f i) (cechInj A f M n τ)).toFun
              ((locLocInv A (tupleProd A f (n + 1) τ) (f i) M).toFun
                ((locModCast M (tupleProd_finSnoc A f n τ i)).toFun ((cechObj A f M (n + 2)).zero (finSnoc τ i)))))) =
            (prodMod A (fun i => LocMod A (f i) (cechObj A f M (n + 1)))).zero :=
          funext fun i => finFunSum_zero _ (n + 1) k _ fun τ => by
            rw [(locModCast M (tupleProd_finSnoc A f n τ i)).map_zero, (locLocInv A _ _ M).map_zero, (locModMap A _ _).map_zero]
        exact (congrArg (prodToTensor A f (cechObj A f M (n + 1))).toFun h).trans (prodToTensor A f _).map_zero
      map_add := fun x y => by
        have h : (fun i : Fin k => finFunSum (LocMod A (f i) (cechObj A f M (n + 1))).toAbGroup (n + 1) k (fun τ =>
            (locModMap A (f i) (cechInj A f M n τ)).toFun
              ((locLocInv A (tupleProd A f (n + 1) τ) (f i) M).toFun
                ((locModCast M (tupleProd_finSnoc A f n τ i)).toFun ((cechObj A f M (n + 2)).add x y (finSnoc τ i)))))) =
            (prodMod A (fun i => LocMod A (f i) (cechObj A f M (n + 1)))).add
              (fun i => finFunSum _ (n + 1) k (fun τ => (locModMap A (f i) (cechInj A f M n τ)).toFun
                ((locLocInv A (tupleProd A f (n + 1) τ) (f i) M).toFun ((locModCast M (tupleProd_finSnoc A f n τ i)).toFun (x (finSnoc τ i))))))
              (fun i => finFunSum _ (n + 1) k (fun τ => (locModMap A (f i) (cechInj A f M n τ)).toFun
                ((locLocInv A (tupleProd A f (n + 1) τ) (f i) M).toFun ((locModCast M (tupleProd_finSnoc A f n τ i)).toFun (y (finSnoc τ i)))))) :=
          funext fun i => by
            dsimp only [prodMod]
            rw [← finFunSum_add]
            exact finFunSum_congr _ fun τ => by
              rw [(locModCast M (tupleProd_finSnoc A f n τ i)).map_add, (locLocInv A _ _ M).map_add, (locModMap A _ _).map_add]
        exact (congrArg (prodToTensor A f (cechObj A f M (n + 1))).toFun h).trans ((prodToTensor A f _).map_add _ _)
      map_neg := fun x => by
        have h : (fun i : Fin k => finFunSum (LocMod A (f i) (cechObj A f M (n + 1))).toAbGroup (n + 1) k (fun τ =>
            (locModMap A (f i) (cechInj A f M n τ)).toFun
              ((locLocInv A (tupleProd A f (n + 1) τ) (f i) M).toFun
                ((locModCast M (tupleProd_finSnoc A f n τ i)).toFun ((cechObj A f M (n + 2)).neg x (finSnoc τ i)))))) =
            (prodMod A (fun i => LocMod A (f i) (cechObj A f M (n + 1)))).neg
              (fun i => finFunSum _ (n + 1) k (fun τ => (locModMap A (f i) (cechInj A f M n τ)).toFun
                ((locLocInv A (tupleProd A f (n + 1) τ) (f i) M).toFun ((locModCast M (tupleProd_finSnoc A f n τ i)).toFun (x (finSnoc τ i)))))) :=
          funext fun i => by
            dsimp only [prodMod]
            rw [← finFunSum_neg]
            exact finFunSum_congr _ fun τ => by
              rw [(locModCast M (tupleProd_finSnoc A f n τ i)).map_neg, (locLocInv A _ _ M).map_neg, (locModMap A _ _).map_neg]
        exact (congrArg (prodToTensor A f (cechObj A f M (n + 1))).toFun h).trans ((prodToTensor A f _).map_neg _)
      map_act := fun a x => by
        have h : (fun i : Fin k => finFunSum (LocMod A (f i) (cechObj A f M (n + 1))).toAbGroup (n + 1) k (fun τ =>
            (locModMap A (f i) (cechInj A f M n τ)).toFun
              ((locLocInv A (tupleProd A f (n + 1) τ) (f i) M).toFun
                ((locModCast M (tupleProd_finSnoc A f n τ i)).toFun ((cechObj A f M (n + 2)).act a x (finSnoc τ i)))))) =
            (prodMod A (fun i => LocMod A (f i) (cechObj A f M (n + 1)))).act a
              (fun i => finFunSum _ (n + 1) k (fun τ => (locModMap A (f i) (cechInj A f M n τ)).toFun
                ((locLocInv A (tupleProd A f (n + 1) τ) (f i) M).toFun ((locModCast M (tupleProd_finSnoc A f n τ i)).toFun (x (finSnoc τ i)))))) :=
          funext fun i => by
            dsimp only [prodMod]
            rw [← finFunSum_act]
            exact finFunSum_congr _ fun τ => by
              rw [(locModCast M (tupleProd_finSnoc A f n τ i)).map_act, (locLocInv A _ _ M).map_act, (locModMap A _ _).map_act]
        exact (congrArg (prodToTensor A f (cechObj A f M (n + 1))).toFun h).trans ((prodToTensor A f _).map_act a _)
    }

private lemma locModCast_comp {A : CommRing} (M : Mod A) {f₁ f₂ f₃ : A.Carrier}
    (h₁ : f₁ = f₂) (h₂ : f₂ = f₃) (x : (LocMod A f₁ M).Carrier) :
    (locModCast M h₂).toFun ((locModCast M h₁).toFun x) = (locModCast M (h₁.trans h₂)).toFun x := by
  subst h₁; subst h₂; rfl

private lemma locModCast_refl {A : CommRing} (M : Mod A) {f₁ : A.Carrier}
    (x : (LocMod A f₁ M).Carrier) : (locModCast M rfl).toFun x = x := rfl

private lemma cechStep_left_inv (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ (n : Nat) (z : (ModTensor A (cechObj A f M n) (ProdLocAlg A f).toMod).Carrier),
      (cechStepInv A f M n).toFun ((cechStepTo A f M n).toFun z) = z
  | 0, z => by
    change (prodToTensor A f M).toFun (fun i =>
      (locModCast M (A.one_mul (f i))).toFun
        ((locModCast M (A.one_mul (f i)).symm).toFun ((prodTensorToProd A f M).toFun z i))) = z
    have h : (fun i : Fin k => (locModCast M (A.one_mul (f i))).toFun
        ((locModCast M (A.one_mul (f i)).symm).toFun ((prodTensorToProd A f M).toFun z i))) =
        (prodTensorToProd A f M).toFun z :=
      funext fun i => (locModCast_comp M _ _ _).trans (locModCast_refl M _)
    rw [h, prodTensor_left_inv]
  | n + 1, z => by
    have h : (fun i : Fin k =>
        finFunSum (LocMod A (f i) (cechObj A f M (n + 1))).toAbGroup (n + 1) k (fun τ =>
          (locModMap A (f i) (cechInj A f M n τ)).toFun
            ((locLocInv A (tupleProd A f (n + 1) τ) (f i) M).toFun
              ((locModCast M (tupleProd_finSnoc A f n τ i)).toFun ((cechStepTo A f M (n + 1)).toFun z (finSnoc τ i)))))) =
        (prodTensorToProd A f (cechObj A f M (n + 1))).toFun z := by
      funext i
      have hterm : ∀ τ : Fin (n + 1) → Fin k,
          (locModMap A (f i) (cechInj A f M n τ)).toFun
            ((locLocInv A (tupleProd A f (n + 1) τ) (f i) M).toFun
              ((locModCast M (tupleProd_finSnoc A f n τ i)).toFun ((cechStepTo A f M (n + 1)).toFun z (finSnoc τ i)))) =
          (locModMap A (f i) (cechInj A f M n τ)).toFun
            ((locModMap A (f i) (cechEval A f M n τ)).toFun
              ((prodTensorToProd A f (cechObj A f M (n + 1))).toFun z i)) := fun τ => by
        congr 1
        have haux : ∀ (τ' : Fin (n + 1) → Fin k) (i' : Fin k) (hτ : τ' = τ) (hi : i' = i)
            (heq : A.mul (tupleProd A f (n + 1) τ') (f i') = A.mul (tupleProd A f (n + 1) τ) (f i)),
            (locLocInv A (tupleProd A f (n + 1) τ) (f i) M).toFun
              ((locModCast M heq).toFun
                ((locLocTo A (tupleProd A f (n + 1) τ') (f i') M).toFun
                  ((locModMap A (f i') (cechEval A f M n τ')).toFun
                    ((prodTensorToProd A f (cechObj A f M (n + 1))).toFun z i')))) =
            (locModMap A (f i) (cechEval A f M n τ)).toFun
              ((prodTensorToProd A f (cechObj A f M (n + 1))).toFun z i) := by
          intro τ' i' hτ hi _
          subst hτ; subst hi
          exact locLoc_left_inv A (tupleProd A f (n + 1) τ') (f i') M _
        exact haux (fun j => finSnoc τ i j.castSucc) (finSnoc τ i (Fin.last (n + 1)))
          (funext (finSnoc_castSucc τ i)) (finSnoc_last τ i) (tupleProd_finSnoc A f n τ i)
      rw [finFunSum_congr _ hterm]
      generalize (prodTensorToProd A f (cechObj A f M (n + 1))).toFun z i = w
      induction w using Quot.ind with | _ p =>
      -- `finFunSum` of `(cechInj τ (p.1 τ), p.2)` equals `(p.1, p.2)`!
      let mkP : AbHom (cechObj A f M (n + 1)).toAbGroup (LocMod A (f i) (cechObj A f M (n + 1))).toAbGroup := {
        toFun := fun u => Quot.mk (LocModRel A (f i) (cechObj A f M (n + 1))) (u, p.2)
        map_zero := (locMod_eq_zero_iff _ _).mpr ⟨0, mod_act_zero _ _⟩
        map_add := fun u₁ u₂ => by
          apply Quot.sound; refine ⟨0, ?_⟩
          change (cechObj A f M (n + 1)).act A.one ((cechObj A f M (n + 1)).add
            ((cechObj A f M (n + 1)).act (ringPow A (f i) (p.2 + p.2)) ((cechObj A f M (n + 1)).add u₁ u₂))
            ((cechObj A f M (n + 1)).neg ((cechObj A f M (n + 1)).act (ringPow A (f i) p.2)
              ((cechObj A f M (n + 1)).add ((cechObj A f M (n + 1)).act (ringPow A (f i) p.2) u₁)
                ((cechObj A f M (n + 1)).act (ringPow A (f i) p.2) u₂))))) = _
          rw [(cechObj A f M (n + 1)).one_act, ringPow_add, (cechObj A f M (n + 1)).mul_act,
              (cechObj A f M (n + 1)).act_add, (cechObj A f M (n + 1)).act_add, ab_add_right_neg]
        map_neg := fun _ => rfl
      }
      change finFunSum _ (n + 1) k (fun τ => mkP.toFun ((cechInj A f M n τ).toFun (p.1 τ))) = mkP.toFun p.1
      rw [← finFunSum_map mkP]
      congr 1; funext σ
      have hcoord : ∀ (m : Nat) (g : (Fin m → Fin k) → (cechObj A f M (n + 1)).Carrier),
          finFunSum (cechObj A f M (n + 1)).toAbGroup m k g σ =
          finFunSum (LocMod A (tupleProd A f (n + 1) σ) M).toAbGroup m k (fun τ => g τ σ) := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ r ih =>
          intro g
          change abFinSum (cechObj A f M (n + 1)).toAbGroup k _ σ = abFinSum (LocMod A (tupleProd A f (n + 1) σ) M).toAbGroup k _
          have hco : ∀ (l : Nat) (h : Fin l → (cechObj A f M (n + 1)).Carrier),
              abFinSum (cechObj A f M (n + 1)).toAbGroup l h σ =
              abFinSum (LocMod A (tupleProd A f (n + 1) σ) M).toAbGroup l (fun j => h j σ) := by
            intro l; induction l with
            | zero => intro _; rfl
            | succ q ihq =>
              intro h
              change (LocMod A (tupleProd A f (n + 1) σ) M).add (abFinSum _ q (fun j => h j.castSucc) σ) (h (Fin.last q) σ) = _
              rw [ihq]; rfl
          rw [hco k]
          exact abFinSum_congr _ fun j => ih (fun τ => g (finSnoc τ j))
      rw [hcoord (n + 1)]
      rw [finFunSum_single (LocMod A (tupleProd A f (n + 1) σ) M).toAbGroup σ _ (fun τ hτ => by
        dsimp only [cechInj]; let := finFunEqDec (n + 1) k; rw [dif_neg (Ne.symm hτ)])]
      dsimp only [cechInj]; let := finFunEqDec (n + 1) k; rw [dif_pos rfl]
    exact (congrArg (prodToTensor A f (cechObj A f M (n + 1))).toFun h).trans (prodTensor_left_inv A f _ z)

private lemma cechStep_right_inv (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ (n : Nat) (x : (cechObj A f M (n + 1)).Carrier),
      (cechStepTo A f M n).toFun ((cechStepInv A f M n).toFun x) = x
  | 0, x => by
    funext σ
    have hσ : (fun _ : Fin 1 => σ (Fin.last 0)) = σ := funext fun j => congrArg σ (Fin.ext (by have := j.isLt; omega))
    have h1 : (prodTensorToProd A f M).toFun ((prodToTensor A f M).toFun
        (fun i => (locModCast M (A.one_mul (f i))).toFun (x (fun _ => i)))) (σ (Fin.last 0)) =
        (locModCast M (A.one_mul (f (σ (Fin.last 0))))).toFun (x (fun _ => σ (Fin.last 0))) :=
      congrFun (prodTensor_right_inv A f M _) (σ (Fin.last 0))
    have haux : ∀ (σ₁ σ₂ : Fin 1 → Fin k) (h : σ₁ = σ₂) (heq : tupleProd A f 1 σ₁ = tupleProd A f 1 σ₂),
        (locModCast M heq).toFun (x σ₁) = x σ₂ := by
      intro σ₁ σ₂ h _; subst h; rfl
    exact (congrArg (locModCast M (A.one_mul (f (σ (Fin.last 0)))).symm).toFun h1).trans
      ((locModCast_comp M (A.one_mul (f (σ (Fin.last 0)))) (A.one_mul (f (σ (Fin.last 0)))).symm _).trans
        (haux (fun _ => σ (Fin.last 0)) σ hσ _))
  | n + 1, x => by
    funext σ
    let evalMap := locModMap A (f (σ (Fin.last (n + 1)))) (cechEval A f M n (fun j => σ j.castSucc))
    have hpr : (prodTensorToProd A f (cechObj A f M (n + 1))).toFun ((cechStepInv A f M (n + 1)).toFun x) (σ (Fin.last (n + 1))) =
        finFunSum (LocMod A (f (σ (Fin.last (n + 1)))) (cechObj A f M (n + 1))).toAbGroup (n + 1) k (fun τ =>
          (locModMap A (f (σ (Fin.last (n + 1)))) (cechInj A f M n τ)).toFun
            ((locLocInv A (tupleProd A f (n + 1) τ) (f (σ (Fin.last (n + 1)))) M).toFun
              ((locModCast M (tupleProd_finSnoc A f n τ (σ (Fin.last (n + 1))))).toFun (x (finSnoc τ (σ (Fin.last (n + 1)))))))) :=
      congrFun (prodTensor_right_inv A f (cechObj A f M (n + 1)) _) (σ (Fin.last (n + 1)))
    refine (congrArg (fun w => (locLocTo A (tupleProd A f (n + 1) (fun j => σ j.castSucc)) (f (σ (Fin.last (n + 1)))) M).toFun (evalMap.toFun w)) hpr).trans ?_
    rw [finFunSum_map evalMap.toAbHom]
    rw [finFunSum_single _ (fun j => σ j.castSucc) _ (fun τ hτ => by
      have h0 : ∀ w : (LocMod A (f (σ (Fin.last (n + 1)))) (LocMod A (tupleProd A f (n + 1) τ) M)).Carrier,
          evalMap.toFun ((locModMap A (f (σ (Fin.last (n + 1)))) (cechInj A f M n τ)).toFun w) =
          (LocMod A (f (σ (Fin.last (n + 1)))) (LocMod A (tupleProd A f (n + 1) (fun j => σ j.castSucc)) M)).zero := fun w => by
        induction w using Quot.ind with | _ p =>
        apply (locMod_eq_zero_iff _ _).mpr; refine ⟨0, ?_⟩
        change (LocMod A (tupleProd A f (n + 1) (fun j => σ j.castSucc)) M).act A.one
          ((cechInj A f M n τ).toFun p.1 (fun j => σ j.castSucc)) = _
        dsimp only [cechInj]; let := finFunEqDec (n + 1) k
        rw [dif_neg (Ne.symm hτ), mod_act_zero]
      exact h0 _)]
    have hid : ∀ w : (LocMod A (f (σ (Fin.last (n + 1)))) (LocMod A (tupleProd A f (n + 1) (fun j => σ j.castSucc)) M)).Carrier,
        evalMap.toFun ((locModMap A (f (σ (Fin.last (n + 1)))) (cechInj A f M n (fun j => σ j.castSucc))).toFun w) = w := fun w => by
      induction w using Quot.ind with | _ p =>
      exact congrArg (Quot.mk (LocModRel A (f (σ (Fin.last (n + 1)))) (LocMod A (tupleProd A f (n + 1) (fun j => σ j.castSucc)) M)))
        (Prod.ext (by dsimp only [cechEval, cechInj]; let := finFunEqDec (n + 1) k; rw [dif_pos rfl]) rfl)
    rw [hid, locLoc_right_inv]
    have haux : ∀ (σ' : Fin (n + 2) → Fin k) (hσ : σ' = σ)
        (heq : tupleProd A f (n + 2) σ' = tupleProd A f (n + 2) σ),
        (locModCast M heq).toFun (x σ') = x σ := by
      intro σ' hσ _; subst hσ; rfl
    exact haux (finSnoc (fun j => σ j.castSucc) (σ (Fin.last (n + 1)))) (finSnoc_eta σ)
      (tupleProd_finSnoc A f n (fun j => σ j.castSucc) (σ (Fin.last (n + 1))))

private def modHomComp {A : CommRing} {L M N : Mod A} (g : ModHom M N) (f : ModHom L M) : ModHom L N where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_neg := fun x => by rw [f.map_neg, g.map_neg]
  map_act := fun a x => by rw [f.map_act, g.map_act]

private def amitsurToCech (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ n : Nat, ModHom (amitsurObj (ProdLocAlg A f) M n) (cechObj A f M n)
  | 0 => ModHom.id M
  | n + 1 => modHomComp (cechStepTo A f M n) (modTensorMap (amitsurToCech A f M n) (ModHom.id (ProdLocAlg A f).toMod))

private def cechToAmitsur (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ n : Nat, ModHom (cechObj A f M n) (amitsurObj (ProdLocAlg A f) M n)
  | 0 => ModHom.id M
  | n + 1 => modHomComp (modTensorMap (cechToAmitsur A f M n) (ModHom.id (ProdLocAlg A f).toMod)) (cechStepInv A f M n)

private lemma amitsurToCech_left_inv (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ (n : Nat) (x : (amitsurObj (ProdLocAlg A f) M n).Carrier),
      (cechToAmitsur A f M n).toFun ((amitsurToCech A f M n).toFun x) = x
  | 0, _ => rfl
  | n + 1, x => by
    change (modTensorMap (cechToAmitsur A f M n) (ModHom.id (ProdLocAlg A f).toMod)).toFun
      ((cechStepInv A f M n).toFun ((cechStepTo A f M n).toFun
        ((modTensorMap (amitsurToCech A f M n) (ModHom.id (ProdLocAlg A f).toMod)).toFun x))) = x
    rw [cechStep_left_inv]
    exact modTensor_eq_of_pure
      { toFun := fun t => (modTensorMap (cechToAmitsur A f M n) (ModHom.id (ProdLocAlg A f).toMod)).toFun
          ((modTensorMap (amitsurToCech A f M n) (ModHom.id (ProdLocAlg A f).toMod)).toFun t)
        map_zero := by rw [(modTensorMap _ _).map_zero, (modTensorMap _ _).map_zero]
        map_add := fun t₁ t₂ => by rw [(modTensorMap _ _).map_add, (modTensorMap _ _).map_add]
        map_neg := fun t => by rw [(modTensorMap _ _).map_neg, (modTensorMap _ _).map_neg] }
      { toFun := fun t => t, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
      (fun u b => by
        change @tensorPure A (amitsurObj (ProdLocAlg A f) M n) (ProdLocAlg A f).toMod
          ((cechToAmitsur A f M n).toFun ((amitsurToCech A f M n).toFun u)) b = _
        rw [amitsurToCech_left_inv A f M n u]) x

private lemma amitsurToCech_right_inv (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ (n : Nat) (x : (cechObj A f M n).Carrier),
      (amitsurToCech A f M n).toFun ((cechToAmitsur A f M n).toFun x) = x
  | 0, _ => rfl
  | n + 1, x => by
    change (cechStepTo A f M n).toFun ((modTensorMap (amitsurToCech A f M n) (ModHom.id (ProdLocAlg A f).toMod)).toFun
      ((modTensorMap (cechToAmitsur A f M n) (ModHom.id (ProdLocAlg A f).toMod)).toFun ((cechStepInv A f M n).toFun x))) = x
    have hid : ∀ t, (modTensorMap (amitsurToCech A f M n) (ModHom.id (ProdLocAlg A f).toMod)).toFun
        ((modTensorMap (cechToAmitsur A f M n) (ModHom.id (ProdLocAlg A f).toMod)).toFun t) = t :=
      modTensor_eq_of_pure
        { toFun := fun t => (modTensorMap (amitsurToCech A f M n) (ModHom.id (ProdLocAlg A f).toMod)).toFun
            ((modTensorMap (cechToAmitsur A f M n) (ModHom.id (ProdLocAlg A f).toMod)).toFun t)
          map_zero := by rw [(modTensorMap _ _).map_zero, (modTensorMap _ _).map_zero]
          map_add := fun t₁ t₂ => by rw [(modTensorMap _ _).map_add, (modTensorMap _ _).map_add]
          map_neg := fun t => by rw [(modTensorMap _ _).map_neg, (modTensorMap _ _).map_neg] }
        { toFun := fun t => t, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
        (fun u b => by
          change @tensorPure A (cechObj A f M n) (ProdLocAlg A f).toMod
            ((amitsurToCech A f M n).toFun ((cechToAmitsur A f M n).toFun u)) b = _
          rw [amitsurToCech_right_inv A f M n u])
    rw [hid, cechStep_right_inv]

private lemma locResHom_eq_locLocTo_one {A : CommRing} (M : Mod A) (g h : A.Carrier)
    (x : (LocMod A g M).Carrier) :
    (locLocTo A g h M).toFun (Quot.mk (LocModRel A h (LocMod A g M)) (x, 0)) =
    (locResHom M g h).toFun x :=
  Quot.inductionOn x fun q => by
    change Quot.mk (LocModRel A (A.mul g h) M) (M.act (A.mul (ringPow A h q.2) A.one) q.1, q.2 + 0) =
      Quot.mk (LocModRel A (A.mul g h) M) (M.act (ringPow A h q.2) q.1, q.2)
    rw [A.mul_one, Nat.add_zero]

private lemma locLocTo_locResHom {A : CommRing} (M : Mod A) (g h₁ h₂ : A.Carrier)
    (heq : A.mul (A.mul g h₁) h₂ = A.mul (A.mul g h₂) h₁)
    (x : (LocMod A g M).Carrier) (b : (LocAlg A h₂).Carrier) :
    (locLocTo A (A.mul g h₁) h₂ M).toFun
      ((locModMap A h₂ (locResHom M g h₁)).toFun ((locTensorToMod A h₂ (LocMod A g M)).toFun
        (@tensorPure A (LocMod A g M) (LocAlg A h₂).toMod x b))) =
    (locModCast M heq.symm).toFun
      ((locResHom M (A.mul g h₂) h₁).toFun
        ((locLocTo A g h₂ M).toFun ((locTensorToMod A h₂ (LocMod A g M)).toFun
          (@tensorPure A (LocMod A g M) (LocAlg A h₂).toMod x b)))) :=
  Quot.inductionOn x fun q => Quot.inductionOn b fun p => by
    have : Std.Associative A.mul := ⟨A.mul_assoc⟩
    have : Std.Commutative A.mul := ⟨A.mul_comm⟩
    have haux : ∀ (u : A.Carrier) (hu : A.mul (A.mul g h₂) h₁ = u) (m₁ m₂ : M.Carrier) (k : Nat),
        (m₁ = m₂) →
        Quot.mk (LocModRel A u M) (m₁, k) =
        (locModCast M hu).toFun (Quot.mk (LocModRel A (A.mul (A.mul g h₂) h₁) M) (m₂, k)) := by
      intro u hu m₁ m₂ k hm; subst hu; subst hm; rfl
    apply haux (A.mul (A.mul g h₁) h₂) heq.symm _ _ (q.2 + p.2)
    dsimp only []
    rw [← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act]
    congr 1
    rw [ringPow_mul, ringPow_add A h₁ q.2 p.2]
    congr 1
    rw [A.mul_assoc (ringPow A h₂ q.2), A.mul_comm (ringPow A h₂ q.2),
        A.mul_assoc, A.mul_assoc, A.mul_assoc,
        A.mul_comm (ringPow A g p.2), A.mul_assoc, A.mul_assoc,
        A.mul_comm (ringPow A h₁ p.2) (A.mul (ringPow A h₁ q.2) _),
        A.mul_assoc, A.mul_comm (ringPow A h₂ q.2), A.mul_assoc]
    congr 1
    rw [← A.mul_assoc, A.mul_comm _ (ringPow A h₁ p.2)]

private lemma amitsurToCech_coface (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ (n : Nat) (r : Fin (n + 1)) (x : (amitsurObj (ProdLocAlg A f) M n).Carrier),
      (amitsurToCech A f M (n + 1)).toFun ((amitsurCoface (ProdLocAlg A f) M n r).toFun x) =
      (cechCoface A f M n r).toFun ((amitsurToCech A f M n).toFun x)
  | 0, r, m => by
    funext σ
    have hm : M.act A.one m = m := M.one_act m
    have haux : ∀ (g : A.Carrier) (hg : f (σ (Fin.last 0)) = g),
        (locModCast M hg).toFun (Quot.mk (LocModRel A (f (σ (Fin.last 0))) M) (M.act A.one m, 0)) =
        Quot.mk (LocModRel A g M) (m, 0) := by
      intro g hg; subst hg; rw [hm]; rfl
    exact haux (tupleProd A f 1 σ) (A.one_mul (f (σ (Fin.last 0)))).symm
  | n + 1, r, x => amitsurObj_eq_of_pure
    { toFun := fun t => (amitsurToCech A f M (n + 2)).toFun ((amitsurCoface (ProdLocAlg A f) M (n + 1) r).toFun t)
      map_zero := by rw [(amitsurCoface _ _ _ _).map_zero, (amitsurToCech A f M (n + 2)).map_zero]
      map_add := fun t₁ t₂ => by rw [(amitsurCoface _ _ _ _).map_add, (amitsurToCech A f M (n + 2)).map_add]
      map_neg := fun t => by rw [(amitsurCoface _ _ _ _).map_neg, (amitsurToCech A f M (n + 2)).map_neg] }
    { toFun := fun t => (cechCoface A f M (n + 1) r).toFun ((amitsurToCech A f M (n + 1)).toFun t)
      map_zero := by rw [(amitsurToCech A f M (n + 1)).map_zero, (cechCoface A f M (n + 1) r).map_zero]
      map_add := fun t₁ t₂ => by rw [(amitsurToCech A f M (n + 1)).map_add, (cechCoface A f M (n + 1) r).map_add]
      map_neg := fun t => by rw [(amitsurToCech A f M (n + 1)).map_neg, (cechCoface A f M (n + 1) r).map_neg] }
    (fun u b => by
      funext σ
      by_cases hr : r.val < n + 1
      · -- `r < n + 1`: `amitsurCoface (n + 1) r (u ⊗ b) = (amitsurCoface n ⟨r, hr⟩ u) ⊗ b`
        have hco : (amitsurCoface (ProdLocAlg A f) M (n + 1) r).toFun (@tensorPure A (amitsurObj (ProdLocAlg A f) M n) (ProdLocAlg A f).toMod u b) =
            @tensorPure A (amitsurObj (ProdLocAlg A f) M (n + 1)) (ProdLocAlg A f).toMod
              ((amitsurCoface (ProdLocAlg A f) M n ⟨r.val, hr⟩).toFun u) b :=
          congrArg (fun φ : ModHom (amitsurObj (ProdLocAlg A f) M (n + 1)) (amitsurObj (ProdLocAlg A f) M (n + 2)) =>
            φ.toFun (@tensorPure A (amitsurObj (ProdLocAlg A f) M n) (ProdLocAlg A f).toMod u b)) (dif_pos hr)
        have hL : (amitsurToCech A f M (n + 2)).toFun ((amitsurCoface (ProdLocAlg A f) M (n + 1) r).toFun (@tensorPure A (amitsurObj (ProdLocAlg A f) M n) (ProdLocAlg A f).toMod u b)) σ =
            (locLocTo A (tupleProd A f (n + 1) (fun j => σ j.castSucc)) (f (σ (Fin.last (n + 1)))) M).toFun
              ((locModMap A (f (σ (Fin.last (n + 1)))) (cechEval A f M n (fun j => σ j.castSucc))).toFun
                ((locTensorToMod A (f (σ (Fin.last (n + 1)))) (cechObj A f M (n + 1))).toFun
                  (@tensorPure A (cechObj A f M (n + 1)) (LocAlg A (f (σ (Fin.last (n + 1))))).toMod
                    ((cechCoface A f M n ⟨r.val, hr⟩).toFun ((amitsurToCech A f M n).toFun u)) (b (σ (Fin.last (n + 1))))))) := by
          rw [hco]
          change (locLocTo A _ _ M).toFun ((locModMap A _ _).toFun ((locTensorToMod A _ _).toFun
            (@tensorPure A (cechObj A f M (n + 1)) (LocAlg A (f (σ (Fin.last (n + 1))))).toMod
              ((amitsurToCech A f M (n + 1)).toFun ((amitsurCoface (ProdLocAlg A f) M n ⟨r.val, hr⟩).toFun u)) (b (σ (Fin.last (n + 1))))))) = _
          rw [amitsurToCech_coface A f M n ⟨r.val, hr⟩ u]
        rw [hL]
        -- Now compare with RHS: both are `locLocTo` / `locResHom` / `locModCast` on `b (σ (Fin.last (n + 1)))`!
        have hlast : σ (omitIdx r (Fin.last n)) = σ (Fin.last (n + 1)) := by
          dsimp only [omitIdx]
          have hnot : ¬ (Fin.last n).val < r.val := by
            change ¬ n < r.val; omega
          rw [dif_neg hnot]; congr 1
        let y := (amitsurToCech A f M n).toFun u
        cases n with
        | zero =>
          rcases r with ⟨rv, hrv⟩
          have hrv0 : rv = 0 := by dsimp only [] at hr; omega
          subst hrv0
          have hlast_eq : σ (omitIdx ⟨0, hrv⟩ (Fin.last 0)) = σ (Fin.last 1) := hlast
          have hmain0 : ∀ (i' : Fin k) (hi' : i' = σ (Fin.last 1))
              (hprod_eq : A.mul (A.mul A.one (f i')) (f (σ ⟨0, hrv⟩)) = tupleProd A f 2 σ),
              (locLocTo A (tupleProd A f 1 (fun j => σ j.castSucc)) (f (σ (Fin.last 1))) M).toFun
                ((locModMap A (f (σ (Fin.last 1))) (cechEval A f M 0 (fun j => σ j.castSucc))).toFun
                  ((locTensorToMod A (f (σ (Fin.last 1))) (cechObj A f M 1)).toFun
                    (@tensorPure A (cechObj A f M 1) (LocAlg A (f (σ (Fin.last 1)))).toMod
                      ((cechCoface A f M 0 ⟨0, hr⟩).toFun y) (b (σ (Fin.last 1)))))) =
              (locModCast M hprod_eq).toFun
                ((locResHom M (A.mul A.one (f i')) (f (σ ⟨0, hrv⟩))).toFun
                  ((locModCast M (A.one_mul (f i')).symm).toFun
                    ((locTensorToMod A (f i') M).toFun (@tensorPure A M (LocAlg A (f i')).toMod y (b i'))))) := by
            intro i' hi' hprod_eq
            subst hi'
            generalize b (σ (Fin.last 1)) = bi
            induction bi using Quot.ind with | _ p =>
            have h1 : ∀ (g : A.Carrier) (hg : f (σ (Fin.last 1)) = g),
                (locModCast M hg).toFun (Quot.mk (LocModRel A (f (σ (Fin.last 1))) M) (M.act p.1 y, p.2)) =
                Quot.mk (LocModRel A g M) (M.act p.1 y, p.2) := by intro g hg; subst hg; rfl
            have hR_eq : (locResHom M (A.mul A.one (f (σ (Fin.last 1)))) (f (σ ⟨0, hrv⟩))).toFun
                ((locModCast M (A.one_mul (f (σ (Fin.last 1)))).symm).toFun (Quot.mk (LocModRel A (f (σ (Fin.last 1))) M) (M.act p.1 y, p.2))) =
                Quot.mk (LocModRel A (A.mul (A.mul A.one (f (σ (Fin.last 1)))) (f (σ ⟨0, hrv⟩))) M)
                  (M.act (ringPow A (f (σ ⟨0, hrv⟩)) p.2) (M.act p.1 y), p.2) := by
              rw [h1 (A.mul A.one (f (σ (Fin.last 1)))) (A.one_mul _).symm]; rfl
            have haux : ∀ (u : A.Carrier) (hu : A.mul (A.mul A.one (f (σ (Fin.last 1)))) (f (σ ⟨0, hrv⟩)) = u)
                (m₁ m₂ : M.Carrier) (d : Nat), m₁ = m₂ →
                Quot.mk (LocModRel A u M) (m₁, d) =
                (locModCast M hu).toFun (Quot.mk (LocModRel A (A.mul (A.mul A.one (f (σ (Fin.last 1)))) (f (σ ⟨0, hrv⟩))) M) (m₂, d)) := by
              intro u hu m₁ m₂ d hm; subst hu; subst hm; rfl
            change Quot.mk (LocModRel A (tupleProd A f 2 σ) M)
                (M.act (A.mul A.one (ringPow A (tupleProd A f 1 (fun j => σ j.castSucc)) p.2)) (M.act p.1 y), 0 + p.2) =
              (locModCast M hprod_eq).toFun
                ((locResHom M (A.mul A.one (f (σ (Fin.last 1)))) (f (σ ⟨0, hrv⟩))).toFun
                  ((locModCast M (A.one_mul (f (σ (Fin.last 1)))).symm).toFun (Quot.mk (LocModRel A (f (σ (Fin.last 1))) M) (M.act p.1 y, p.2))))
            rw [Nat.zero_add, hR_eq]
            apply haux (tupleProd A f 2 σ) hprod_eq _ _ p.2
            have hprod0 : tupleProd A f 1 (fun j => σ j.castSucc) = A.mul A.one (f (σ ⟨0, hrv⟩)) := rfl
            rw [A.one_mul, hprod0, A.one_mul]
          exact hmain0 (σ (omitIdx ⟨0, hrv⟩ (Fin.last 0))) hlast_eq (tupleProd_omit A f 1 ⟨0, hrv⟩ σ).down
        | succ m =>
          -- `n = m + 1`: both sides are `locLocTo_locResHom`!
          have homit_cast : (fun j : Fin (m + 1) => σ (omitIdx r j.castSucc)) =
              (fun j : Fin (m + 1) => (fun l : Fin (m + 2) => σ l.castSucc) (omitIdx ⟨r.val, hr⟩ j)) := by
            funext j; dsimp only [omitIdx]
            by_cases hj : j.castSucc.val < r.val
            · have hj' : j.val < r.val := hj
              rw [dif_pos hj, dif_pos hj']; rfl
            · have hj' : ¬ j.val < r.val := hj
              rw [dif_neg hj, dif_neg hj']; rfl
          let τ := fun j : Fin (m + 1) => (fun l : Fin (m + 2) => σ l.castSucc) (omitIdx ⟨r.val, hr⟩ j)
          let g := tupleProd A f (m + 1) τ
          let h₁ := f (σ r)
          let h₂ := f (σ (Fin.last (m + 2)))
          have h1 : A.mul (tupleProd A f (m + 1) τ) h₁ = tupleProd A f (m + 2) (fun j => σ j.castSucc) :=
            (tupleProd_omit A f (m + 1) ⟨r.val, hr⟩ (fun j => σ j.castSucc)).down
          have h2 : A.mul (tupleProd A f (m + 1) τ) h₂ = tupleProd A f (m + 2) (fun j => σ (omitIdx r j)) := by
            change A.mul (tupleProd A f (m + 1) τ) h₂ =
              A.mul (tupleProd A f (m + 1) (fun j => σ (omitIdx r j.castSucc))) (f (σ (omitIdx r (Fin.last (m + 1)))))
            rw [homit_cast, hlast]
          have hcast_comm : A.mul (A.mul g h₁) h₂ = A.mul (A.mul g h₂) h₁ := by
            rw [A.mul_assoc, A.mul_comm h₁ h₂, ← A.mul_assoc]
          have hmain := locLocTo_locResHom M g h₁ h₂ hcast_comm (y τ) (b (σ (Fin.last (m + 2))))
          -- Transport `h1`, `h2`, and `tupleProd_omit`!
          have htransport : ∀ (g₁ g₂ : A.Carrier) (hg₁ : A.mul g h₁ = g₁) (hg₂ : A.mul g h₂ = g₂)
              (hfin : A.mul g₂ h₁ = A.mul g₁ h₂) (bi : (LocAlg A h₂).Carrier),
              (locLocTo A g₁ h₂ M).toFun
                ((locModMap A h₂ (locModCast M hg₁)).toFun
                  ((locModMap A h₂ (locResHom M g h₁)).toFun
                    ((locTensorToMod A h₂ (LocMod A g M)).toFun (@tensorPure A (LocMod A g M) (LocAlg A h₂).toMod (y τ) bi)))) =
              (locModCast M hfin).toFun
                ((locResHom M g₂ h₁).toFun
                  ((locModCast M hg₂).toFun
                    ((locLocTo A g h₂ M).toFun
                      ((locTensorToMod A h₂ (LocMod A g M)).toFun (@tensorPure A (LocMod A g M) (LocAlg A h₂).toMod (y τ) bi))))) := by
            intro g₁ g₂ hg₁ hg₂ hfin bi
            subst hg₁; subst hg₂
            have hlocid : ∀ w : (LocMod A h₂ (LocMod A (A.mul g h₁) M)).Carrier,
                (locModMap A h₂ (locModCast M rfl)).toFun w = w := fun w => Quot.inductionOn w fun _ => rfl
            rw [hlocid]
            exact locLocTo_locResHom M g h₁ h₂ hcast_comm (y τ) bi
          have hstep := htransport (tupleProd A f (m + 2) (fun j => σ j.castSucc))
            (tupleProd A f (m + 2) (fun j => σ (omitIdx r j))) h1 h2 (tupleProd_omit A f (m + 2) r σ).down
            (b (σ (Fin.last (m + 2))))
          -- LHS matches `hstep` LHS; RHS matches `hstep` RHS by `homit_cast` and `hlast`!
          have hL_eq : (locLocTo A (tupleProd A f (m + 2) (fun j => σ j.castSucc)) h₂ M).toFun
              ((locModMap A h₂ (cechEval A f M (m + 1) (fun j => σ j.castSucc))).toFun
                ((locTensorToMod A h₂ (cechObj A f M (m + 2))).toFun
                  (@tensorPure A (cechObj A f M (m + 2)) (LocAlg A h₂).toMod
                    ((cechCoface A f M (m + 1) ⟨r.val, hr⟩).toFun y) (b (σ (Fin.last (m + 2))))))) =
              (locLocTo A (tupleProd A f (m + 2) (fun j => σ j.castSucc)) h₂ M).toFun
                ((locModMap A h₂ (locModCast M h1)).toFun
                  ((locModMap A h₂ (locResHom M g h₁)).toFun
                    ((locTensorToMod A h₂ (LocMod A g M)).toFun
                      (@tensorPure A (LocMod A g M) (LocAlg A h₂).toMod (y τ) (b (σ (Fin.last (m + 2)))))))) := by
            generalize b (σ (Fin.last (m + 2))) = bi
            induction bi using Quot.ind with | _ p =>
            exact congrArg (locLocTo A (tupleProd A f (m + 2) (fun j => σ j.castSucc)) h₂ M).toFun
              (congrArg (Quot.mk (LocModRel A h₂ (LocMod A (tupleProd A f (m + 2) (fun j => σ j.castSucc)) M)))
                (Prod.ext (by
                  change (LocMod A _ M).act p.1 ((locModCast M h1).toFun ((locResHom M g h₁).toFun (y τ))) =
                    (locModCast M h1).toFun ((locResHom M g h₁).toFun ((LocMod A g M).act p.1 (y τ)))
                  rw [(locResHom M g h₁).map_act, (locModCast M h1).map_act]) rfl))
          exact hL_eq.trans (hstep.trans (by
            have hR_aux : ∀ (τ' : Fin (m + 1) → Fin k) (i' : Fin k) (hτ' : τ' = τ) (hi' : i' = σ (Fin.last (m + 2)))
                (hg₂ : A.mul g h₂ = A.mul (tupleProd A f (m + 1) τ') (f i')),
                (locModCast M hg₂).toFun
                  ((locLocTo A g h₂ M).toFun
                    ((locTensorToMod A h₂ (LocMod A g M)).toFun
                      (@tensorPure A (LocMod A g M) (LocAlg A h₂).toMod (y τ) (b (σ (Fin.last (m + 2))))))) =
                (locLocTo A (tupleProd A f (m + 1) τ') (f i') M).toFun
                  ((locModMap A (f i') (cechEval A f M m τ')).toFun
                    ((locTensorToMod A (f i') (cechObj A f M (m + 1))).toFun
                      (@tensorPure A (cechObj A f M (m + 1)) (LocAlg A (f i')).toMod y (b i')))) := by
              intro τ' i' hτ' hi' _; subst hτ'; subst hi'
              generalize b (σ (Fin.last (m + 2))) = bi
              induction bi using Quot.ind with | _ p => rfl
            exact congrArg (locModCast M (tupleProd_omit A f (m + 2) r σ).down).toFun
              (congrArg (locResHom M (tupleProd A f (m + 2) (fun j => σ (omitIdx r j))) h₁).toFun
                (hR_aux (fun j => σ (omitIdx r j.castSucc)) (σ (omitIdx r (Fin.last (m + 1)))) homit_cast hlast h2))))
      · -- `r = Fin.last (n + 1)`: `amitsurCoface (n + 1) r (u ⊗ b) = (u ⊗ b) ⊗ 1`
        have hco : (amitsurCoface (ProdLocAlg A f) M (n + 1) r).toFun (@tensorPure A (amitsurObj (ProdLocAlg A f) M n) (ProdLocAlg A f).toMod u b) =
            @tensorPure A (amitsurObj (ProdLocAlg A f) M (n + 1)) (ProdLocAlg A f).toMod
              (@tensorPure A (amitsurObj (ProdLocAlg A f) M n) (ProdLocAlg A f).toMod u b) (ProdLocAlg A f).one :=
          congrArg (fun φ : ModHom (amitsurObj (ProdLocAlg A f) M (n + 1)) (amitsurObj (ProdLocAlg A f) M (n + 2)) =>
            φ.toFun (@tensorPure A (amitsurObj (ProdLocAlg A f) M n) (ProdLocAlg A f).toMod u b)) (dif_neg hr)
        refine (congrArg (fun w => (amitsurToCech A f M (n + 2)).toFun w σ) hco).trans ?_
        have hr_eq : r = Fin.last (n + 1) := Fin.ext (by have := r.isLt; change r.val = n + 1; omega)
        clear hco hr
        subst hr_eq
        have homit : (fun j : Fin (n + 1) => σ (omitIdx (Fin.last (n + 1)) j)) = (fun j => σ j.castSucc) :=
          funext fun j => by
            dsimp only [omitIdx]
            have hlt : j.val < (Fin.last (n + 1)).val := j.isLt
            rw [dif_pos hlt]; rfl
        have h1 : (locLocTo A (tupleProd A f (n + 1) (fun j => σ j.castSucc)) (f (σ (Fin.last (n + 1)))) M).toFun
            (Quot.mk (LocModRel A (f (σ (Fin.last (n + 1)))) (LocMod A (tupleProd A f (n + 1) (fun j => σ j.castSucc)) M))
              ((LocMod A (tupleProd A f (n + 1) (fun j => σ j.castSucc)) M).act A.one
                ((amitsurToCech A f M (n + 1)).toFun (@tensorPure A (amitsurObj (ProdLocAlg A f) M n) (ProdLocAlg A f).toMod u b) (fun j => σ j.castSucc)), 0)) =
            (locResHom M (tupleProd A f (n + 1) (fun j => σ j.castSucc)) (f (σ (Fin.last (n + 1))))).toFun
              ((amitsurToCech A f M (n + 1)).toFun (@tensorPure A (amitsurObj (ProdLocAlg A f) M n) (ProdLocAlg A f).toMod u b) (fun j => σ j.castSucc)) :=
          (congrArg (fun w => (locLocTo A _ _ M).toFun (Quot.mk _ (w, 0))) ((LocMod A _ M).one_act _)).trans
            (locResHom_eq_locLocTo_one M _ _ _)
        refine h1.trans ?_
        have haux : ∀ (τ' : Fin (n + 1) → Fin k) (hτ : τ' = fun j => σ j.castSucc)
            (heq : A.mul (tupleProd A f (n + 1) τ') (f (σ (Fin.last (n + 1)))) = tupleProd A f (n + 2) σ),
            (locResHom M (tupleProd A f (n + 1) (fun j => σ j.castSucc)) (f (σ (Fin.last (n + 1))))).toFun
              ((amitsurToCech A f M (n + 1)).toFun (@tensorPure A (amitsurObj (ProdLocAlg A f) M n) (ProdLocAlg A f).toMod u b)
                (fun j => σ j.castSucc)) =
            (locModCast M heq).toFun
              ((locResHom M (tupleProd A f (n + 1) τ') (f (σ (Fin.last (n + 1))))).toFun
                ((amitsurToCech A f M (n + 1)).toFun (@tensorPure A (amitsurObj (ProdLocAlg A f) M n) (ProdLocAlg A f).toMod u b) τ')) := by
          intro τ' hτ _; subst hτ; rfl
        exact haux (fun j => σ (omitIdx (Fin.last (n + 1)) j)) homit (tupleProd_omit A f (n + 1) (Fin.last (n + 1)) σ).down) x

private lemma amitsurToCech_diff (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A)
    (n : Nat) (x : (amitsurObj (ProdLocAlg A f) M n).Carrier) :
    (amitsurToCech A f M (n + 1)).toFun ((amitsurDiff (ProdLocAlg A f) M n).toFun x) =
    (cechDiff A f M n).toFun ((amitsurToCech A f M n).toFun x) := by
  dsimp only [amitsurDiff, cechDiff]
  rw [abFinSum_map (amitsurToCech A f M (n + 1)).toAbHom (n + 1)]
  exact abFinSum_congr _ fun r => by
    rw [applySign_map (amitsurToCech A f M (n + 1)).toAbHom, amitsurToCech_coface]

private lemma part3 (A : CommRing) (k : Nat) (f : Fin k → A.Carrier) (hcov : IsUnitCovering f) :
    IsFaithfullyFlat (ProdLocAlg A f) ∧
    (∀ (M : Mod A),
      (∃ Φ : ∀ n : Nat, ModHom (amitsurObj (ProdLocAlg A f) M n) (cechObj A f M n),
        (∀ n, IsModIso (Φ n)) ∧
        (∀ n x, (Φ (n + 1)).toFun ((amitsurDiff (ProdLocAlg A f) M n).toFun x) =
                (cechDiff A f M n).toFun ((Φ n).toFun x))) ∧
      (∀ m₁ m₂, (cechDiff A f M 0).toFun m₁ = (cechDiff A f M 0).toFun m₂ → m₁ = m₂) ∧
      (∀ n : Nat, IsModExactAt (cechDiff A f M n) (cechDiff A f M (n + 1)))) := by
  have hff := prodLocAlg_isFaithfullyFlat A f hcov
  refine ⟨hff, fun M => ?_⟩
  obtain ⟨hamitsur, _⟩ := part2 A (ProdLocAlg A f) hff
  obtain ⟨hinjA, hexA⟩ := hamitsur M
  refine ⟨⟨amitsurToCech A f M,
    fun n => ⟨cechToAmitsur A f M n, amitsurToCech_left_inv A f M n, amitsurToCech_right_inv A f M n⟩,
    amitsurToCech_diff A f M⟩, ?_, ?_⟩
  · intro m₁ m₂ h
    apply hinjA
    have h1 : (amitsurToCech A f M 1).toFun ((amitsurDiff (ProdLocAlg A f) M 0).toFun m₁) =
        (amitsurToCech A f M 1).toFun ((amitsurDiff (ProdLocAlg A f) M 0).toFun m₂) :=
      (amitsurToCech_diff A f M 0 m₁).trans (h.trans (amitsurToCech_diff A f M 0 m₂).symm)
    exact (amitsurToCech_left_inv A f M 1 _).symm.trans
      ((congrArg (cechToAmitsur A f M 1).toFun h1).trans (amitsurToCech_left_inv A f M 1 _))
  · intro n x; constructor
    · intro hx
      have h1 : (amitsurDiff (ProdLocAlg A f) M (n + 1)).toFun ((cechToAmitsur A f M (n + 1)).toFun x) =
          (amitsurObj (ProdLocAlg A f) M (n + 2)).zero := by
        have h2 : (amitsurToCech A f M (n + 2)).toFun ((amitsurDiff (ProdLocAlg A f) M (n + 1)).toFun ((cechToAmitsur A f M (n + 1)).toFun x)) =
            (cechObj A f M (n + 2)).zero := by
          rw [amitsurToCech_diff, amitsurToCech_right_inv, hx]
        exact (amitsurToCech_left_inv A f M (n + 2) _).symm.trans
          ((congrArg (cechToAmitsur A f M (n + 2)).toFun h2).trans (cechToAmitsur A f M (n + 2)).map_zero)
      obtain ⟨y, hy⟩ := (hexA n _).mp h1
      refine ⟨(amitsurToCech A f M n).toFun y, ?_⟩
      rw [← amitsurToCech_diff, hy, amitsurToCech_right_inv]
    · rintro ⟨y, rfl⟩
      rw [← amitsurToCech_right_inv A f M n y, ← amitsurToCech_diff, ← amitsurToCech_diff,
          amitsurDiff_comp_zero, (amitsurToCech A f M (n + 2)).map_zero]

/-! ## Part 4: Counterexample `ℤ → ℤ[1/2]` on `ℤ/2ℤ` -/

private lemma part4 :
    IsFlat (LocAlg IntRing (2 : Int)) ∧
    ¬ IsFaithfullyFlat (LocAlg IntRing (2 : Int)) ∧
    ¬ IsZeroMod ZMod2 ∧
    IsZeroMod (ModTensor IntRing ZMod2 (LocAlg IntRing (2 : Int)).toMod) ∧
    ¬ (∀ m₁ m₂ : ZMod2.Carrier,
      (amitsurDiff (LocAlg IntRing (2 : Int)) ZMod2 0).toFun m₁ =
      (amitsurDiff (LocAlg IntRing (2 : Int)) ZMod2 0).toFun m₂ → m₁ = m₂) := by
  have hflat : IsFlat (LocAlg IntRing (2 : Int)) := locAlg_isFlat IntRing (2 : Int)
  have hnz : ¬ IsZeroMod ZMod2 := fun h => Bool.noConfusion (h true)
  have hzeroT : IsZeroMod (ModTensor IntRing ZMod2 (LocAlg IntRing (2 : Int)).toMod) := by
    intro z
    have hloc0 : (locTensorToMod IntRing (2 : Int) ZMod2).toFun z = (LocMod IntRing (2 : Int) ZMod2).zero := by
      generalize (locTensorToMod IntRing (2 : Int) ZMod2).toFun z = x
      induction x using Quot.ind with | _ p =>
      exact (locMod_eq_zero_iff p.1 p.2).mpr ⟨1, rfl⟩
    exact (locTensor_left_inv IntRing (2 : Int) ZMod2 z).symm.trans
      ((congrArg (locModToTensor IntRing (2 : Int) ZMod2).toFun hloc0).trans
        (locModToTensor IntRing (2 : Int) ZMod2).map_zero)
  have hnff : ¬ IsFaithfullyFlat (LocAlg IntRing (2 : Int)) := fun hff => hnz (hff.2 ZMod2 hzeroT)
  have hninj : ¬ (∀ m₁ m₂ : ZMod2.Carrier,
      (amitsurDiff (LocAlg IntRing (2 : Int)) ZMod2 0).toFun m₁ =
      (amitsurDiff (LocAlg IntRing (2 : Int)) ZMod2 0).toFun m₂ → m₁ = m₂) := fun hinj =>
    Bool.noConfusion (hinj true false ((hzeroT _).trans (hzeroT _).symm))
  exact ⟨hflat, hnff, hnz, hzeroT, hninj⟩

end OMA.S_mo_419793

theorem OMA.solution : type_of% @OMA.S_mo_419793.main :=
  ⟨OMA.S_mo_419793.part1, OMA.S_mo_419793.part2, OMA.S_mo_419793.part3, OMA.S_mo_419793.part4⟩
