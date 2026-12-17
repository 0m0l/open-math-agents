import OMAStatements.S_mo_282393

open OMA.S_mo_282393

namespace OMA.P_mo_282393

section FieldHelpers

variable {K : Type} (F : DiscreteField K)

lemma F_add_right_neg (a : K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

lemma F_add_left_cancel {a b c : K} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

lemma F_mul_zero (a : K) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.add_zero, F.add_zero]
  exact F_add_left_cancel F h

lemma F_zero_mul (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F_mul_zero]

lemma F_neg_eq_of_add_eq_zero {a b : K} (h : F.add a b = F.zero) : b = F.neg a := by
  have h1 : F.add a b = F.add a (F.neg a) := by rw [h, F_add_right_neg]
  exact F_add_left_cancel F h1

lemma F_neg_zero : F.neg F.zero = F.zero :=
  (F_neg_eq_of_add_eq_zero F (F.add_zero F.zero)).symm

lemma F_neg_neg (a : K) : F.neg (F.neg a) = a :=
  (F_neg_eq_of_add_eq_zero F (F.add_left_neg a)).symm

lemma F_neg_add (a b : K) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply F_neg_eq_of_add_eq_zero F
  rw [F.add_assoc, ← F.add_assoc b, F.add_comm b (F.neg a), F.add_assoc (F.neg a),
      F_add_right_neg, F.add_zero, F_add_right_neg]

lemma F_mul_neg (a b : K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply F_neg_eq_of_add_eq_zero F
  rw [← F.left_distrib, F_add_right_neg, F_mul_zero]

lemma F_neg_mul (a b : K) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, F_mul_neg, F.mul_comm]

lemma F_sub_add_cancel (a b : K) : F.add (F.add a (F.neg b)) b = a := by
  rw [F.add_assoc, F.add_left_neg, F.add_zero]

lemma F_add_sub_cancel (a b : K) : F.add (F.add a b) (F.neg b) = a := by
  rw [F.add_assoc, F_add_right_neg, F.add_zero]

lemma F_add6_rearrange (a0 a1 a2 b0 b1 b2 : K) :
    F.add (F.add (F.add a0 b0) (F.add a1 b1)) (F.add a2 b2) =
    F.add (F.add (F.add a0 a1) a2) (F.add (F.add b0 b1) b2) := by
  rw [F.add_assoc a0 b0, ← F.add_assoc b0 a1 b1, F.add_comm b0 a1, F.add_assoc a1 b0 b1,
      ← F.add_assoc a0 a1, F.add_assoc (F.add a0 a1), ← F.add_assoc (F.add b0 b1) a2 b2,
      F.add_comm (F.add b0 b1) a2, F.add_assoc a2 (F.add b0 b1) b2, ← F.add_assoc (F.add a0 a1) a2]

lemma F_add5_rearrange (x00 x01 x02 x1s x2s : K) :
    F.add (F.add x00 (F.add x01 x1s)) (F.add x02 x2s) =
    F.add (F.add (F.add (F.add x00 x01) x02) x1s) x2s := by
  rw [← F.add_assoc x00 x01 x1s, F.add_assoc (F.add x00 x01) x1s,
      ← F.add_assoc x1s x02 x2s, F.add_comm x1s x02, F.add_assoc x02 x1s x2s,
      ← F.add_assoc (F.add x00 x01) x02, ← F.add_assoc (F.add (F.add x00 x01) x02) x1s x2s]

lemma finSum_zero : ∀ {n : Nat}, finSum F (fun _ : Fin n => F.zero) = F.zero
  | 0 => rfl
  | _ + 1 => by simp only [finSum, finSum_zero, F.add_zero]

lemma finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum F f = finSum F g := by
  have : f = g := funext h
  rw [this]

lemma finSum_add : ∀ {n : Nat} (f g : Fin n → K),
    finSum F (fun i => F.add (f i) (g i)) = F.add (finSum F f) (finSum F g)
  | 0, _, _ => (F.add_zero F.zero).symm
  | n + 1, f, g => by
    simp only [finSum, finSum_add]
    rw [F.add_assoc, ← F.add_assoc (finSum F (fun i : Fin n => g i.castSucc)),
        F.add_comm (finSum F (fun i : Fin n => g i.castSucc)) (f (Fin.last n)),
        F.add_assoc (f (Fin.last n)), ← F.add_assoc (finSum F (fun i : Fin n => f i.castSucc))]

lemma finSum_neg : ∀ {n : Nat} (f : Fin n → K),
    finSum F (fun i => F.neg (f i)) = F.neg (finSum F f)
  | 0, _ => (F_neg_zero F).symm
  | _ + 1, f => by simp only [finSum, finSum_neg, F_neg_add]

lemma finSum_mul_left : ∀ {n : Nat} (r : K) (f : Fin n → K),
    finSum F (fun i => F.mul r (f i)) = F.mul r (finSum F f)
  | 0, r, _ => (F_mul_zero F r).symm
  | _ + 1, r, f => by simp only [finSum, finSum_mul_left, F.left_distrib]

lemma finSum_mul_right {n : Nat} (f : Fin n → K) (r : K) :
    finSum F (fun i => F.mul (f i) r) = F.mul (finSum F f) r := by
  have h : (fun i => F.mul (f i) r) = (fun i => F.mul r (f i)) := funext fun _ => F.mul_comm _ _
  rw [h, finSum_mul_left, F.mul_comm]

lemma finSum_comm : ∀ {n k : Nat} (f : Fin n → Fin k → K),
    finSum F (fun i => finSum F (fun j => f i j)) =
    finSum F (fun j => finSum F (fun i => f i j))
  | 0, _, _ => (finSum_zero F).symm
  | n + 1, _, f => by simp only [finSum]; rw [finSum_comm (n := n), ← finSum_add]

lemma finSum_ite_eq : ∀ {n : Nat} (t : Fin n) (r : K),
    finSum F (fun i : Fin n => if i = t then r else F.zero) = r
  | 0, t, _ => Fin.elim0 t
  | n + 1, t, r => by
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ t
    · have hne : ∀ i : Fin n, ¬ (i.castSucc = Fin.last n) := fun i h =>
        Nat.ne_of_lt i.isLt (congrArg Fin.val h)
      simp only [hne, ↓reduceIte, finSum_zero, F.zero_add]
    · intro j
      have hne : ¬ (Fin.last n = j.castSucc) := fun h =>
        Nat.ne_of_lt j.isLt (congrArg Fin.val h).symm
      simp only [hne, ↓reduceIte, F.add_zero]
      have hfun : (fun i : Fin n => if i.castSucc = j.castSucc then r else F.zero) =
                  (fun i : Fin n => if i = j then r else F.zero) := by
        funext i
        rcases Decidable.em (i = j) with h | h
        · subst h; simp
        · have h' : i.castSucc ≠ j.castSucc := fun hc =>
            h (Fin.ext (congrArg (fun u : Fin (n + 1) => u.val) hc))
          simp [h, h']
      rw [hfun, finSum_ite_eq]

lemma finSum_eq_ite {n : Nat} (t : Fin n) (r : K) :
    finSum F (fun i : Fin n => if t = i then r else F.zero) = r := by
  have h : (fun i : Fin n => if t = i then r else F.zero) =
           (fun i : Fin n => if i = t then r else F.zero) := by
    funext i
    rcases Decidable.em (i = t) with hi | hi
    · subst hi; simp
    · have hi' : t ≠ i := fun hc => hi hc.symm
      simp [hi, hi']
  rw [h, finSum_ite_eq]

lemma finSum_ite_eq_fun {n : Nat} (t : Fin n) (f : Fin n → K) :
    finSum F (fun i : Fin n => if i = t then f i else F.zero) = f t := by
  have h : (fun i : Fin n => if i = t then f i else F.zero) =
           (fun i : Fin n => if i = t then f t else F.zero) := by
    funext i
    rcases Decidable.em (i = t) with hi | hi
    · subst hi; simp
    · simp [hi]
  rw [h, finSum_ite_eq]

lemma finSum_fin2 (f : Fin 2 → K) :
    finSum F f = F.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) := by
  simp only [finSum, F.zero_add]
  rfl

lemma finSum_fin3 (f : Fin 3 → K) :
    finSum F f = F.add (F.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩)) (f ⟨2, by decide⟩) := by
  simp only [finSum, F.zero_add]
  rfl

def stdBasis {d : Nat} (k : Fin d) : Fin d → K :=
  fun i => if i = k then F.one else F.zero

lemma DualElem_ext {d : Nat} {f g : DualElem F d} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

lemma DualElem_map_zero {d : Nat} (lam : DualElem F d) :
    lam.toFun (fun _ => F.zero) = F.zero := by
  have h : lam.toFun (fun _ => F.zero) =
           F.add (lam.toFun (fun _ => F.zero)) (lam.toFun (fun _ => F.zero)) := by
    have h0 : (fun _ : Fin d => F.zero) = (fun _ : Fin d => F.add F.zero F.zero) :=
      funext fun _ => (F.add_zero F.zero).symm
    exact (congrArg lam.toFun h0).trans (lam.map_add _ _)
  have h1 : F.add (lam.toFun (fun _ => F.zero)) (lam.toFun (fun _ => F.zero)) =
            F.add (lam.toFun (fun _ => F.zero)) F.zero := by
    rw [← h, F.add_zero]
  exact F_add_left_cancel F h1

lemma DualElem_map_neg {d : Nat} (lam : DualElem F d) (x : Fin d → K) :
    lam.toFun (fun i => F.neg (x i)) = F.neg (lam.toFun x) := by
  apply F_neg_eq_of_add_eq_zero F
  rw [← lam.map_add]
  have h : (fun i => F.add (x i) (F.neg (x i))) = (fun _ => F.zero) :=
    funext fun _ => F_add_right_neg F _
  rw [h, DualElem_map_zero]

lemma DualElem_map_finSum {d : Nat} (lam : DualElem F d) :
    ∀ {n : Nat} (f : Fin n → Fin d → K),
      lam.toFun (fun z => finSum F (fun i => f i z)) = finSum F (fun i => lam.toFun (f i))
  | 0, _ => DualElem_map_zero F lam
  | n + 1, f => by
    simp only [finSum]
    rw [lam.map_add, DualElem_map_finSum lam (fun i : Fin n => f i.castSucc)]

lemma vec_eq_finSum_stdBasis {d : Nat} (x : Fin d → K) :
    x = fun z => finSum F (fun i : Fin d => F.mul (x i) (stdBasis F i z)) := by
  funext z
  have h : (fun i : Fin d => F.mul (x i) (stdBasis F i z)) =
           (fun i : Fin d => if i = z then x z else F.zero) := by
    funext i
    dsimp only [stdBasis]
    rcases Decidable.em (i = z) with hi | hi
    · subst hi; simp [F.mul_one]
    · have hi' : z ≠ i := fun hc => hi hc.symm
      simp [hi, hi', F_mul_zero]
  rw [h, finSum_ite_eq]

lemma DualElem_eval_expand {d : Nat} (lam : DualElem F d) (x : Fin d → K) :
    lam.toFun x = finSum F (fun i : Fin d => F.mul (x i) (lam.toFun (stdBasis F i))) := by
  have hx := congrArg lam.toFun (vec_eq_finSum_stdBasis F x)
  rw [hx, DualElem_map_finSum]
  apply finSum_congr
  intro i
  exact lam.map_smul (x i) (stdBasis F i)

end FieldHelpers

section ModHelpers

variable {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d}

lemma mod_add_left_cancel (M : LeftMod A) {x y z : M.Carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

lemma mod_add_right_neg (M : LeftMod A) (x : M.Carrier) : M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

lemma mod_smulA_zero (M : LeftMod A) (a : Fin d → K) : M.smulA a M.zero = M.zero := by
  have h : M.add (M.smulA a M.zero) (M.smulA a M.zero) = M.add (M.smulA a M.zero) M.zero := by
    rw [← M.smulA_add, M.add_zero, M.add_zero]
  exact mod_add_left_cancel M h

lemma mod_zero_smulA (M : LeftMod A) (x : M.Carrier) : M.smulA (fun _ => F.zero) x = M.zero := by
  have h : M.add (M.smulA (fun _ => F.zero) x) (M.smulA (fun _ => F.zero) x) =
           M.add (M.smulA (fun _ => F.zero) x) M.zero := by
    rw [← M.add_smulA]
    have hz : (fun _ : Fin d => F.add F.zero F.zero) = (fun _ => F.zero) :=
      funext fun _ => F.add_zero F.zero
    rw [hz, M.add_zero]
  exact mod_add_left_cancel M h

lemma mod_smulK_zero (M : LeftMod A) (c : K) : M.smulK c M.zero = M.zero := by
  have h : M.add (M.smulK c M.zero) (M.smulK c M.zero) = M.add (M.smulK c M.zero) M.zero := by
    rw [← M.smulK_add, M.add_zero, M.add_zero]
  exact mod_add_left_cancel M h

lemma mod_zero_smulK (M : LeftMod A) (x : M.Carrier) : M.smulK F.zero x = M.zero := by
  have h : M.add (M.smulK F.zero x) (M.smulK F.zero x) = M.add (M.smulK F.zero x) M.zero := by
    rw [← M.add_smulK, F.add_zero, M.add_zero]
  exact mod_add_left_cancel M h

lemma alg_mul_zero (a : Fin d → K) : A.mul a (fun _ => F.zero) = (fun _ => F.zero) :=
  mod_smulA_zero (regMod A) a

lemma alg_zero_mul (a : Fin d → K) : A.mul (fun _ => F.zero) a = (fun _ => F.zero) :=
  mod_zero_smulA (regMod A) a

lemma AModHom_map_zero {M N : LeftMod A} (f : AModHom M N) : f.toFun M.zero = N.zero := by
  have h : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
    rw [← f.map_add, M.add_zero, N.add_zero]
  exact mod_add_left_cancel N h

def modFinSum (M : LeftMod A) : {n : Nat} → (Fin n → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | n + 1, f => M.add (modFinSum M (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

lemma modFinSum_zero (M : LeftMod A) : ∀ {n : Nat}, modFinSum M (fun _ : Fin n => M.zero) = M.zero
  | 0 => rfl
  | _ + 1 => by simp only [modFinSum, modFinSum_zero, M.add_zero]

lemma modFinSum_add (M : LeftMod A) : ∀ {n : Nat} (f g : Fin n → M.Carrier),
    modFinSum M (fun i => M.add (f i) (g i)) = M.add (modFinSum M f) (modFinSum M g)
  | 0, _, _ => (M.add_zero M.zero).symm
  | n + 1, f, g => by
    simp only [modFinSum, modFinSum_add]
    rw [M.add_assoc, ← M.add_assoc (modFinSum M (fun i : Fin n => g i.castSucc)),
        M.add_comm (modFinSum M (fun i : Fin n => g i.castSucc)) (f (Fin.last n)),
        M.add_assoc (f (Fin.last n)), ← M.add_assoc (modFinSum M (fun i : Fin n => f i.castSucc))]

lemma modFinSum_smulK (M : LeftMod A) : ∀ {n : Nat} (c : K) (f : Fin n → M.Carrier),
    modFinSum M (fun i => M.smulK c (f i)) = M.smulK c (modFinSum M f)
  | 0, c, _ => (mod_smulK_zero M c).symm
  | _ + 1, c, f => by simp only [modFinSum, modFinSum_smulK, M.smulK_add]

lemma modFinSum_smulA (M : LeftMod A) : ∀ {n : Nat} (a : Fin d → K) (f : Fin n → M.Carrier),
    modFinSum M (fun i => M.smulA a (f i)) = M.smulA a (modFinSum M f)
  | 0, a, _ => (mod_smulA_zero M a).symm
  | _ + 1, a, f => by simp only [modFinSum, modFinSum_smulA, M.smulA_add]

lemma AModHom_map_modFinSum {M N : LeftMod A} (h : AModHom M N) :
    ∀ {n : Nat} (f : Fin n → M.Carrier),
      h.toFun (modFinSum M f) = modFinSum N (fun i => h.toFun (f i))
  | 0, _ => AModHom_map_zero h
  | _ + 1, f => by simp only [modFinSum, h.map_add, AModHom_map_modFinSum]

lemma modFinSum_ite_eq (M : LeftMod A) : ∀ {n : Nat} (t : Fin n) (x : M.Carrier),
    modFinSum M (fun i : Fin n => if i = t then x else M.zero) = x
  | 0, t, _ => Fin.elim0 t
  | n + 1, t, x => by
    simp only [modFinSum]
    refine Fin.lastCases ?_ ?_ t
    · have hne : ∀ i : Fin n, ¬ (i.castSucc = Fin.last n) := fun i h =>
        Nat.ne_of_lt i.isLt (congrArg Fin.val h)
      simp only [hne, ↓reduceIte, modFinSum_zero, M.zero_add]
    · intro j
      have hne : ¬ (Fin.last n = j.castSucc) := fun h =>
        Nat.ne_of_lt j.isLt (congrArg Fin.val h).symm
      simp only [hne, ↓reduceIte, M.add_zero]
      have hfun : (fun i : Fin n => if i.castSucc = j.castSucc then x else M.zero) =
                  (fun i : Fin n => if i = j then x else M.zero) := by
        funext i
        rcases Decidable.em (i = j) with h | h
        · subst h; simp
        · have h' : i.castSucc ≠ j.castSucc := fun hc =>
            h (Fin.ext (congrArg (fun u : Fin (n + 1) => u.val) hc))
          simp [h, h']
      rw [hfun, modFinSum_ite_eq]

lemma modFinSum_finPow_apply (M : LeftMod A) (k : Nat) :
    ∀ {n : Nat} (f : Fin n → (finPowMod M k).Carrier) (j : Fin k),
      modFinSum (finPowMod M k) f j = modFinSum M (fun i => f i j)
  | 0, _, _ => rfl
  | _ + 1, f, j => by simp only [modFinSum, modFinSum_finPow_apply]

def homId (M : LeftMod A) : AModHom M M where
  toFun x := x
  map_add _ _ := rfl
  map_smulK _ _ := rfl
  map_smulA _ _ := rfl

def homComp {M N P : LeftMod A} (g : AModHom N P) (f : AModHom M N) : AModHom M P where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smulK c x := by rw [f.map_smulK, g.map_smulK]
  map_smulA a x := by rw [f.map_smulA, g.map_smulA]

def isoOfInverse {M N : LeftMod A} (f : AModHom M N) (g : N.Carrier → M.Carrier)
    (hl : ∀ x, g (f.toFun x) = x) (hr : ∀ y, f.toFun (g y) = y) : AModIso M N where
  toHom := f
  invHom :=
    { toFun := g
      map_add := fun x y => by
        rw [← hl (M.add (g x) (g y)), f.map_add, hr, hr]
      map_smulK := fun c x => by
        rw [← hl (M.smulK c (g x)), f.map_smulK, hr]
      map_smulA := fun a x => by
        rw [← hl (M.smulA a (g x)), f.map_smulA, hr] }
  left_inv := hl
  right_inv := hr

def projPow (M : LeftMod A) (n : Nat) (k : Fin n) : AModHom (finPowMod M n) M where
  toFun v := v k
  map_add _ _ := rfl
  map_smulK _ _ := rfl
  map_smulA _ _ := rfl

def inclPow (M : LeftMod A) (n : Nat) (k : Fin n) : AModHom M (finPowMod M n) where
  toFun x := fun j => if j = k then x else M.zero
  map_add x y := by funext j; rcases Decidable.em (j = k) with hj | hj <;> simp [hj, M.add_zero]
  map_smulK c x := by funext j; rcases Decidable.em (j = k) with hj | hj <;> simp [hj, mod_smulK_zero]
  map_smulA a x := by funext j; rcases Decidable.em (j = k) with hj | hj <;> simp [hj, mod_smulA_zero]

lemma finPow_eq_modFinSum (M : LeftMod A) (n : Nat) (v : (finPowMod M n).Carrier) :
    v = modFinSum (finPowMod M n) (fun k : Fin n => (inclPow M n k).toFun (v k)) := by
  funext j
  rw [modFinSum_finPow_apply]
  have h : (fun k : Fin n => (inclPow M n k).toFun (v k) j) =
           (fun k : Fin n => if k = j then v j else M.zero) := by
    funext k
    dsimp only [inclPow]
    rcases Decidable.em (k = j) with hk | hk
    · subst hk; simp
    · have hk' : j ≠ k := fun hc => hk hc.symm
      simp [hk, hk']
  rw [h, modFinSum_ite_eq]

lemma isDirectSummand_finPow {P Q : LeftMod A} (n : Nat) (h : IsDirectSummand P Q) :
    IsDirectSummand (finPowMod P n) (finPowMod Q n) := by
  rcases h with ⟨i, p, hp⟩
  refine ⟨⟨fun v k => i.toFun (v k), ?_, ?_, ?_⟩,
          ⟨fun w k => p.toFun (w k), ?_, ?_, ?_⟩, ?_⟩
  · intro x y; funext k; exact i.map_add _ _
  · intro c x; funext k; exact i.map_smulK _ _
  · intro a x; funext k; exact i.map_smulA _ _
  · intro x y; funext k; exact p.map_add _ _
  · intro c x; funext k; exact p.map_smulK _ _
  · intro a x; funext k; exact p.map_smulA _ _
  · intro v; funext k; exact hp (v k)

end ModHelpers

section Part1

theorem part1a_proj_lift
    {K : Type} (F : DiscreteField K) {d : Nat} (A : FinDimAlg F d) (P M N : LeftMod A)
    (hP : IsFinProjective P)
    (p : AModHom M N) (s : N.Carrier → M.Carrier)
    (hs : ∀ y, p.toFun (s y) = y)
    (g : AModHom P N) :
    ∃ (h : AModHom P M), ∀ x, p.toFun (h.toFun x) = g.toFun x := by
  rcases hP with ⟨n, ι, π, hπι⟩
  let e : Fin n → (finPowMod (regMod A) n).Carrier :=
    fun k => (inclPow (regMod A) n k).toFun A.one
  let H : AModHom (finPowMod (regMod A) n) M :=
    { toFun := fun v => modFinSum M (fun k : Fin n => M.smulA (v k) (s (g.toFun (π.toFun (e k)))))
      map_add := fun v w => by
        rw [← modFinSum_add]
        congr 1; funext k; exact M.add_smulA _ _ _
      map_smulK := fun c v => by
        rw [← modFinSum_smulK]
        congr 1; funext k; exact M.smulK_smulA _ _ _
      map_smulA := fun a v => by
        rw [← modFinSum_smulA]
        congr 1; funext k; exact M.mul_smulA _ _ _ }
  refine ⟨homComp H ι, ?_⟩
  intro x
  change p.toFun (H.toFun (ι.toFun x)) = g.toFun x
  have hH : ∀ v : (finPowMod (regMod A) n).Carrier,
      p.toFun (H.toFun v) = g.toFun (π.toFun v) := by
    intro v
    dsimp only [H]
    rw [AModHom_map_modFinSum]
    have hstep : (fun k : Fin n => p.toFun (M.smulA (v k) (s (g.toFun (π.toFun (e k)))))) =
                 (fun k : Fin n => g.toFun (π.toFun ((finPowMod (regMod A) n).smulA (v k) (e k)))) := by
      funext k
      rw [p.map_smulA, hs, ← g.map_smulA, ← π.map_smulA]
    rw [hstep, ← AModHom_map_modFinSum g, ← AModHom_map_modFinSum π]
    congr 2
    have hv : modFinSum (finPowMod (regMod A) n)
                (fun k : Fin n => (finPowMod (regMod A) n).smulA (v k) (e k)) = v := by
      have h1 : (fun k : Fin n => (finPowMod (regMod A) n).smulA (v k) (e k)) =
                (fun k : Fin n => (inclPow (regMod A) n k).toFun (v k)) := by
        funext k; funext j
        dsimp only [e, inclPow]
        rcases Decidable.em (j = k) with hj | hj
        · subst hj; simp [A.mul_one]
        · simp [hj, alg_mul_zero]
      rw [h1, ← finPow_eq_modFinSum (regMod A) n v]
    exact hv
  rw [hH, hπι]

theorem part1b_inj_extend
    {K : Type} (F : DiscreteField K) {d : Nat} (A : FinDimAlg F d) (I M N : LeftMod A)
    (hI : IsFinInjective I)
    (ι : AModHom M N) (r : N.Carrier → M.Carrier)
    (hr_add : ∀ x y, r (N.add x y) = M.add (r x) (r y))
    (hr_smul : ∀ c x, r (N.smulK c x) = M.smulK c (r x))
    (hr_inv : ∀ m, r (ι.toFun m) = m)
    (g : AModHom M I) :
    ∃ (h : AModHom N I), ∀ m, h.toFun (ι.toFun m) = g.toFun m := by
  rcases hI with ⟨n, j, π, hπj⟩
  let extComp : Fin n → AModHom N (dualMod A) := fun k =>
    let fk : AModHom M (dualMod A) := homComp (projPow (dualMod A) n k) (homComp j g)
    { toFun := fun y =>
        { toFun := fun a => (fk.toFun (r (N.smulA a y))).toFun A.one
          map_add := fun a b => by
            rw [N.add_smulA, hr_add, fk.map_add]
          map_smul := fun c a => by
            rw [N.smulK_smulA, hr_smul, fk.map_smulK] }
      map_add := fun y z => by
        apply DualElem_ext; intro a; dsimp only
        rw [N.smulA_add, hr_add, fk.map_add]
      map_smulK := fun c y => by
        apply DualElem_ext; intro a; dsimp only
        rw [N.smulA_smulK, hr_smul, fk.map_smulK]
      map_smulA := fun b y => by
        apply DualElem_ext; intro a; dsimp only
        rw [← N.mul_smulA] }
  let H : AModHom N (finPowMod (dualMod A) n) :=
    { toFun := fun y k => (extComp k).toFun y
      map_add := fun y z => funext fun k => (extComp k).map_add y z
      map_smulK := fun c y => funext fun k => (extComp k).map_smulK c y
      map_smulA := fun a y => funext fun k => (extComp k).map_smulA a y }
  refine ⟨homComp π H, ?_⟩
  intro m
  change π.toFun (H.toFun (ι.toFun m)) = g.toFun m
  have hH : H.toFun (ι.toFun m) = j.toFun (g.toFun m) := by
    funext k
    apply DualElem_ext
    intro a
    change (((j.toFun (g.toFun (r (N.smulA a (ι.toFun m))))) k).toFun A.one) =
           ((j.toFun (g.toFun m)) k).toFun a
    rw [← ι.map_smulA, hr_inv, g.map_smulA, j.map_smulA]
    change ((j.toFun (g.toFun m)) k).toFun (A.mul A.one a) = _
    rw [A.one_mul]
  rw [hH, hπj]

end Part1

section Part2

theorem part2a_frob_to_qf3
    {K : Type} (F : DiscreteField K) {d : Nat} (A : FinDimAlg F d)
    (hF : IsFrobenius A) : IsQF3 A := by
  rcases hF with ⟨iso⟩
  refine ⟨regMod A, homId (regMod A), ?_, ?_, ?_⟩
  · refine ⟨fun _ _ h => h, ?_⟩
    intro x hx
    exact ⟨A.one, x, A.one_mul x, by rw [(regMod A).one_smulA]; exact hx⟩
  · refine ⟨1, inclPow (regMod A) 1 ⟨0, by decide⟩, projPow (regMod A) 1 ⟨0, by decide⟩, ?_⟩
    intro x; simp [inclPow, projPow]
  · refine ⟨1, homComp (inclPow (dualMod A) 1 ⟨0, by decide⟩) iso.toHom,
            homComp iso.invHom (projPow (dualMod A) 1 ⟨0, by decide⟩), ?_⟩
    intro x
    change iso.invHom.toFun (if (⟨0, by decide⟩ : Fin 1) = ⟨0, by decide⟩ then iso.toHom.toFun x else (dualMod A).zero) = x
    simp [iso.left_inv]

theorem part2b_groupAlg_frob
    {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) :
    IsFrobenius (monoidAlg F G.toFinMonoid) := by
  let A := monoidAlg F G.toFinMonoid
  let φ : AModHom (regMod A) (dualMod A) :=
    { toFun := fun a =>
        { toFun := fun x => A.mul x a G.one
          map_add := fun x y => by rw [A.add_mul]
          map_smul := fun c x => by rw [A.smul_mul] }
      map_add := fun a b => by
        apply DualElem_ext; intro x; dsimp only; rw [A.mul_add]
      map_smulK := fun c a => by
        apply DualElem_ext; intro x; dsimp only; rw [A.mul_smul]
      map_smulA := fun b a => by
        apply DualElem_ext; intro x; dsimp only; rw [A.mul_assoc] }
  let ψ : (dualMod A).Carrier → (regMod A).Carrier :=
    fun lam g => lam.toFun (stdBasis F (G.inv g))
  have hmul_one : ∀ (x a : Fin m → K),
      A.mul x a G.one = finSum F (fun g : Fin m => F.mul (x g) (a (G.inv g))) := by
    intro x a
    dsimp only [A, monoidAlg]
    apply finSum_congr
    intro g
    have hinner : (fun y : Fin m => if G.mul g y = G.one then F.mul (x g) (a y) else F.zero) =
                  (fun y : Fin m => if y = G.inv g then F.mul (x g) (a (G.inv g)) else F.zero) := by
      funext y
      rcases Decidable.em (y = G.inv g) with hy | hy
      · subst hy; simp [G.mul_right_inv]
      · have hne : G.mul g y ≠ G.one := by
          intro hc
          apply hy
          have h1 := congrArg (G.mul (G.inv g)) hc
          rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at h1
          exact h1
        simp [hy, hne]
    rw [hinner, finSum_ite_eq]
  have hinv_inv : ∀ g : Fin m, G.inv (G.inv g) = g := by
    intro g
    have h1 := congrArg (fun u => G.mul u g) (G.mul_left_inv (G.inv g))
    rw [G.mul_assoc, G.mul_left_inv, G.mul_one, G.one_mul] at h1
    exact h1
  refine ⟨isoOfInverse φ ψ ?_ ?_⟩
  · intro a
    funext g
    change A.mul (stdBasis F (G.inv g)) a G.one = a g
    rw [hmul_one]
    have h : (fun h : Fin m => F.mul (stdBasis F (G.inv g) h) (a (G.inv h))) =
             (fun h : Fin m => if h = G.inv g then a g else F.zero) := by
      funext h
      dsimp only [stdBasis]
      rcases Decidable.em (h = G.inv g) with hh | hh
      · subst hh; simp [F.one_mul, hinv_inv]
      · simp [hh, F_zero_mul]
    rw [h, finSum_ite_eq]
  · intro lam
    apply DualElem_ext
    intro x
    change A.mul x (ψ lam) G.one = lam.toFun x
    rw [hmul_one, DualElem_eval_expand F lam x]
    apply finSum_congr
    intro g
    dsimp only [ψ]
    rw [hinv_inv]

end Part2

section Part3

theorem part3_qf3_obstruction
    {K : Type} (F : DiscreteField K) {d : Nat} (A : FinDimAlg F d)
    (hQ : IsQF3 A) :
    ∀ a : Fin d → K,
      (∀ (f : AModHom (dualMod A) (regMod A)) (lam : (dualMod A).Carrier),
        A.mul a (f.toFun lam) = (regMod A).zero) →
      a = (regMod A).zero := by
  rcases hQ with ⟨E, ι, ⟨hι_inj, _⟩, ⟨p, iP, πP, hπP⟩, ⟨q, iI, πI, hπI⟩⟩
  intro a ha
  have hkill : ∀ e : E.Carrier, E.smulA a e = E.zero := by
    intro e
    have hiP : iP.toFun (E.smulA a e) = (finPowMod (regMod A) p).zero := by
      funext j
      rw [iP.map_smulA]
      change A.mul a (iP.toFun e j) = (regMod A).zero
      have he : e = modFinSum E (fun k : Fin q => πI.toFun ((inclPow (dualMod A) q k).toFun (iI.toFun e k))) := by
        rw [← AModHom_map_modFinSum πI, ← finPow_eq_modFinSum (dualMod A) q (iI.toFun e), hπI]
      have hiPe : iP.toFun e = modFinSum (finPowMod (regMod A) p)
          (fun k : Fin q => iP.toFun (πI.toFun ((inclPow (dualMod A) q k).toFun (iI.toFun e k)))) := by
        rw [← AModHom_map_modFinSum iP, ← he]
      rw [hiPe]
      have hproj : (modFinSum (finPowMod (regMod A) p)
                      (fun k : Fin q => iP.toFun (πI.toFun ((inclPow (dualMod A) q k).toFun (iI.toFun e k))))) j =
                   modFinSum (regMod A)
                      (fun k : Fin q => (projPow (regMod A) p j).toFun
                        (iP.toFun (πI.toFun ((inclPow (dualMod A) q k).toFun (iI.toFun e k))))) := by
        rw [modFinSum_finPow_apply]; rfl
      rw [hproj]
      change (regMod A).smulA a _ = (regMod A).zero
      rw [← modFinSum_smulA]
      have hz : (fun k : Fin q =>
          (regMod A).smulA a ((projPow (regMod A) p j).toFun
            (iP.toFun (πI.toFun ((inclPow (dualMod A) q k).toFun (iI.toFun e k)))))) =
          (fun _ : Fin q => (regMod A).zero) := by
        funext k
        let fjk : AModHom (dualMod A) (regMod A) :=
          homComp (projPow (regMod A) p j) (homComp iP (homComp πI (inclPow (dualMod A) q k)))
        exact ha fjk (iI.toFun e k)
      rw [hz, modFinSum_zero]
    have h1 := congrArg πP.toFun hiP
    rw [hπP, AModHom_map_zero] at h1
    exact h1
  apply hι_inj
  have h1 : ι.toFun a = E.smulA a (ι.toFun A.one) := by
    rw [← ι.map_smulA]; change ι.toFun a = ι.toFun (A.mul a A.one); rw [A.mul_one]
  rw [h1, hkill, AModHom_map_zero]

end Part3

section Part4

variable {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m)

private def pairIdx (g : Fin m) (s : Fin 3) : Fin (m * 3) :=
  ⟨g.val * 3 + s.val, by
    have h1 : g.val + 1 ≤ m := g.isLt
    have h2 : s.val < 3 := s.isLt
    calc g.val * 3 + s.val < g.val * 3 + 3 := Nat.add_lt_add_left h2 _
      _ = (g.val + 1) * 3 := by rw [Nat.succ_mul]
      _ ≤ m * 3 := Nat.mul_le_mul_right 3 h1⟩

private lemma pairIdx_div (g : Fin m) (s : Fin 3) : (pairIdx g s).val / 3 = g.val := by
  dsimp only [pairIdx]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt s.isLt, Nat.zero_add]

private lemma pairIdx_mod (g : Fin m) (s : Fin 3) : (pairIdx g s).val % 3 = s.val := by
  dsimp only [pairIdx]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]

private lemma fin_mul3_eq_pairIdx (x : Fin (m * 3)) :
    x = pairIdx ⟨x.val / 3, by
      cases Nat.lt_or_ge (x.val / 3) m with
      | inl h => exact h
      | inr h =>
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right 3 h) (Nat.div_mul_le_self x.val 3)) x.isLt) (Nat.lt_irrefl _)⟩
      ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩ := by
  apply Fin.ext
  dsimp only [pairIdx]
  rw [Nat.mul_comm (x.val / 3) 3, Nat.div_add_mod]

private lemma pairIdx_mul (g1 g2 : Fin m) (s1 s2 : Fin 3) :
    (prodMonoid G.toFinMonoid (leftZeroMonoid 2)).mul (pairIdx g1 s1) (pairIdx g2 s2) =
    pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul s1 s2) := by
  apply Fin.ext
  dsimp only [prodMonoid, pairIdx]
  have h1 : (g1.val * 3 + s1.val) / 3 = g1.val := pairIdx_div g1 s1
  have h2 : (g1.val * 3 + s1.val) % 3 = s1.val := pairIdx_mod g1 s1
  have h3 : (g2.val * 3 + s2.val) / 3 = g2.val := pairIdx_div g2 s2
  have h4 : (g2.val * 3 + s2.val) % 3 = s2.val := pairIdx_mod g2 s2
  simp only [h1, h2, h3, h4, Fin.eta]

private lemma finSum_cast {n1 n2 : Nat} (h : n1 = n2) (f : Fin n1 → K) :
    finSum F f = finSum F (fun i : Fin n2 => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

private lemma finSum_mul3 (f : Fin (m * 3) → K) :
    finSum F f = finSum F (fun g : Fin m => finSum F (fun s : Fin 3 => f (pairIdx g s))) := by
  induction m with
  | zero =>
    simp only [Nat.zero_mul, finSum]
  | succ m ih =>
    have hstep : ∀ (n : Nat) (h : Fin (n + 3) → K),
        finSum F h = F.add (finSum F (fun i : Fin n => h ⟨i.val, Nat.lt_trans i.isLt (by omega)⟩))
          (F.add (F.add (h ⟨n, by omega⟩) (h ⟨n + 1, by omega⟩)) (h ⟨n + 2, by omega⟩)) := by
      intro n h
      simp only [finSum, F.add_assoc]
      rfl
    have hsplit : finSum F f =
        F.add (finSum F (fun i : Fin (m * 3) => f ⟨i.val, Nat.lt_trans i.isLt (by rw [Nat.succ_mul]; omega)⟩))
          (F.add (F.add (f ⟨m * 3, by rw [Nat.succ_mul]; omega⟩)
                        (f ⟨m * 3 + 1, by rw [Nat.succ_mul]; omega⟩))
                 (f ⟨m * 3 + 2, by rw [Nat.succ_mul]; omega⟩)) := by
      have hm : (m + 1) * 3 = m * 3 + 3 := Nat.succ_mul m 3
      rw [finSum_cast F hm f, hstep]
    rw [hsplit, ih]
    rw [show finSum F (fun g : Fin (m + 1) => finSum F (fun s : Fin 3 => f (pairIdx g s))) =
             F.add (finSum F (fun g : Fin m => finSum F (fun s : Fin 3 => f (pairIdx g.castSucc s))))
                   (finSum F (fun s : Fin 3 => f (pairIdx (Fin.last m) s))) from rfl]
    congr 1
    rw [finSum_fin3]
    rfl

private def compOf (a : Fin (m * 3) → K) (s : Fin 3) : Fin m → K :=
  fun g => a (pairIdx g s)

private def sumComp (a : Fin (m * 3) → K) : Fin m → K :=
  fun g => F.add (F.add (compOf a ⟨0, by decide⟩ g) (compOf a ⟨1, by decide⟩ g))
                 (compOf a ⟨2, by decide⟩ g)

private lemma mul_comp0 (a b : Fin (m * 3) → K) :
    compOf ((monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2))).mul a b) ⟨0, by decide⟩ =
    (monoidAlg F G.toFinMonoid).mul (compOf a ⟨0, by decide⟩) (compOf b ⟨0, by decide⟩) := by
  funext z
  dsimp only [compOf, monoidAlg]
  rw [finSum_mul3 F]
  apply finSum_congr; intro g1
  rw [finSum_fin3 F]
  have h1 : ∀ s1 : Fin 3,
      finSum F (fun y : Fin (m * 3) =>
        if (prodMonoid G.toFinMonoid (leftZeroMonoid 2)).mul (pairIdx g1 s1) y = pairIdx z ⟨0, by decide⟩
        then F.mul (a (pairIdx g1 s1)) (b y) else F.zero) =
      finSum F (fun g2 : Fin m =>
        finSum F (fun s2 : Fin 3 =>
          if pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul s1 s2) = pairIdx z ⟨0, by decide⟩
          then F.mul (a (pairIdx g1 s1)) (b (pairIdx g2 s2)) else F.zero)) := by
    intro s1
    rw [finSum_mul3 F]
    apply finSum_congr; intro g2; apply finSum_congr; intro s2
    rw [pairIdx_mul]
  rw [h1 ⟨0, by decide⟩, h1 ⟨1, by decide⟩, h1 ⟨2, by decide⟩]
  have hne1 : ∀ (g2 : Fin m) (s2 : Fin 3),
      pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul ⟨1, by decide⟩ s2) ≠ pairIdx z ⟨0, by decide⟩ := by
    intro g2 s2 hc
    have hm := congrArg (fun x : Fin (m * 3) => x.val % 3) hc
    rw [pairIdx_mod, pairIdx_mod] at hm
    simp [leftZeroMonoid] at hm
  have hne2 : ∀ (g2 : Fin m) (s2 : Fin 3),
      pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul ⟨2, by decide⟩ s2) ≠ pairIdx z ⟨0, by decide⟩ := by
    intro g2 s2 hc
    have hm := congrArg (fun x : Fin (m * 3) => x.val % 3) hc
    rw [pairIdx_mod, pairIdx_mod] at hm
    simp [leftZeroMonoid] at hm
  have hz1 : finSum F (fun g2 : Fin m => finSum F (fun s2 : Fin 3 =>
      if pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul ⟨1, by decide⟩ s2) = pairIdx z ⟨0, by decide⟩
      then F.mul (a (pairIdx g1 ⟨1, by decide⟩)) (b (pairIdx g2 s2)) else F.zero)) = F.zero := by
    have h0 : ∀ g2 : Fin m, finSum F (fun s2 : Fin 3 =>
      if pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul ⟨1, by decide⟩ s2) = pairIdx z ⟨0, by decide⟩
      then F.mul (a (pairIdx g1 ⟨1, by decide⟩)) (b (pairIdx g2 s2)) else F.zero) = F.zero := by
      intro g2; simp only [hne1, ↓reduceIte, finSum_zero]
    simp only [h0, finSum_zero]
  have hz2 : finSum F (fun g2 : Fin m => finSum F (fun s2 : Fin 3 =>
      if pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul ⟨2, by decide⟩ s2) = pairIdx z ⟨0, by decide⟩
      then F.mul (a (pairIdx g1 ⟨2, by decide⟩)) (b (pairIdx g2 s2)) else F.zero)) = F.zero := by
    have h0 : ∀ g2 : Fin m, finSum F (fun s2 : Fin 3 =>
      if pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul ⟨2, by decide⟩ s2) = pairIdx z ⟨0, by decide⟩
      then F.mul (a (pairIdx g1 ⟨2, by decide⟩)) (b (pairIdx g2 s2)) else F.zero) = F.zero := by
      intro g2; simp only [hne2, ↓reduceIte, finSum_zero]
    simp only [h0, finSum_zero]
  rw [hz1, hz2, F.add_zero, F.add_zero]
  apply finSum_congr; intro g2
  rw [finSum_fin3 F]
  have h01 : pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul ⟨0, by decide⟩ ⟨1, by decide⟩) ≠ pairIdx z ⟨0, by decide⟩ := by
    intro hc; have hm := congrArg (fun x : Fin (m * 3) => x.val % 3) hc
    rw [pairIdx_mod, pairIdx_mod] at hm; simp [leftZeroMonoid] at hm
  have h02 : pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul ⟨0, by decide⟩ ⟨2, by decide⟩) ≠ pairIdx z ⟨0, by decide⟩ := by
    intro hc; have hm := congrArg (fun x : Fin (m * 3) => x.val % 3) hc
    rw [pairIdx_mod, pairIdx_mod] at hm; simp [leftZeroMonoid] at hm
  simp only [h01, h02, ↓reduceIte, F.add_zero]
  have h00 : (pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul ⟨0, by decide⟩ ⟨0, by decide⟩) = pairIdx z ⟨0, by decide⟩) ↔
             (G.mul g1 g2 = z) := by
    constructor
    · intro hc
      have hd := congrArg (fun x : Fin (m * 3) => x.val / 3) hc
      rw [pairIdx_div, pairIdx_div] at hd
      exact Fin.ext hd
    · intro hc; rw [hc]; rfl
  rcases Decidable.em (G.mul g1 g2 = z) with hg | hg
  · rw [if_pos (h00.mpr hg), if_pos hg]
  · have hg' : pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul ⟨0, by decide⟩ ⟨0, by decide⟩) ≠ pairIdx z ⟨0, by decide⟩ :=
      fun hc => hg (h00.mp hc)
    rw [if_neg hg', if_neg hg]

private lemma mul_comp_pos (a b : Fin (m * 3) → K) (t : Fin 3) (ht : t.val ≠ 0) :
    compOf ((monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2))).mul a b) t =
    fun z => F.add
      ((monoidAlg F G.toFinMonoid).mul (compOf a ⟨0, by decide⟩) (compOf b t) z)
      ((monoidAlg F G.toFinMonoid).mul (compOf a t) (sumComp F b) z) := by
  funext z
  dsimp only [compOf, sumComp, monoidAlg]
  rw [finSum_mul3 F]
  rw [← finSum_add F]
  apply finSum_congr; intro g1
  have h1 : ∀ s1 : Fin 3,
      finSum F (fun y : Fin (m * 3) =>
        if (prodMonoid G.toFinMonoid (leftZeroMonoid 2)).mul (pairIdx g1 s1) y = pairIdx z t
        then F.mul (a (pairIdx g1 s1)) (b y) else F.zero) =
      finSum F (fun g2 : Fin m =>
        finSum F (fun s2 : Fin 3 =>
          if pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul s1 s2) = pairIdx z t
          then F.mul (a (pairIdx g1 s1)) (b (pairIdx g2 s2)) else F.zero)) := by
    intro s1
    rw [finSum_mul3 F]
    apply finSum_congr; intro g2; apply finSum_congr; intro s2
    rw [pairIdx_mul]
  have hpair_iff : ∀ (u : Fin m) (s : Fin 3),
      (pairIdx u s = pairIdx z t) ↔ (u = z ∧ s = t) := by
    intro u s
    constructor
    · intro hc
      have hd := congrArg (fun x : Fin (m * 3) => x.val / 3) hc
      have hm := congrArg (fun x : Fin (m * 3) => x.val % 3) hc
      rw [pairIdx_div, pairIdx_div] at hd
      rw [pairIdx_mod, pairIdx_mod] at hm
      exact ⟨Fin.ext hd, Fin.ext hm⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have h0_term :
      finSum F (fun g2 : Fin m =>
        finSum F (fun s2 : Fin 3 =>
          if pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul ⟨0, by decide⟩ s2) = pairIdx z t
          then F.mul (a (pairIdx g1 ⟨0, by decide⟩)) (b (pairIdx g2 s2)) else F.zero)) =
      finSum F (fun g2 : Fin m =>
        if G.mul g1 g2 = z then F.mul (a (pairIdx g1 ⟨0, by decide⟩)) (b (pairIdx g2 t)) else F.zero) := by
    apply finSum_congr; intro g2
    have hrw : (fun s2 : Fin 3 =>
        if pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul ⟨0, by decide⟩ s2) = pairIdx z t
        then F.mul (a (pairIdx g1 ⟨0, by decide⟩)) (b (pairIdx g2 s2)) else F.zero) =
      (fun s2 : Fin 3 =>
        if s2 = t then (if G.mul g1 g2 = z then F.mul (a (pairIdx g1 ⟨0, by decide⟩)) (b (pairIdx g2 t)) else F.zero) else F.zero) := by
      funext s2
      have hmul0 : (leftZeroMonoid 2).mul ⟨0, by decide⟩ s2 = s2 := rfl
      rw [hmul0]
      rcases Decidable.em (s2 = t) with hs | hs
      · subst hs
        rcases Decidable.em (G.mul g1 g2 = z) with hg | hg
        · simp [(hpair_iff _ _).mpr ⟨hg, rfl⟩, hg]
        · have hne : pairIdx (G.mul g1 g2) s2 ≠ pairIdx z s2 := fun hc => hg ((hpair_iff _ _).mp hc).1
          simp [hne, hg]
      · have hne : pairIdx (G.mul g1 g2) s2 ≠ pairIdx z t := fun hc => hs ((hpair_iff _ _).mp hc).2
        simp [hs, hne]
    rw [hrw, finSum_ite_eq]
  have ht_term :
      finSum F (fun g2 : Fin m =>
        finSum F (fun s2 : Fin 3 =>
          if pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul t s2) = pairIdx z t
          then F.mul (a (pairIdx g1 t)) (b (pairIdx g2 s2)) else F.zero)) =
      finSum F (fun g2 : Fin m =>
        if G.mul g1 g2 = z then F.mul (a (pairIdx g1 t))
          (F.add (F.add (b (pairIdx g2 ⟨0, by decide⟩)) (b (pairIdx g2 ⟨1, by decide⟩)))
                 (b (pairIdx g2 ⟨2, by decide⟩))) else F.zero) := by
    apply finSum_congr; intro g2
    have hmt : ∀ s2 : Fin 3, (leftZeroMonoid 2).mul t s2 = t := by
      intro s2; dsimp only [leftZeroMonoid]; simp [ht]
    simp_rw [hmt]
    rw [finSum_fin3 F]
    rcases Decidable.em (G.mul g1 g2 = z) with hg | hg
    · simp [(hpair_iff _ _).mpr ⟨hg, rfl⟩, hg, F.left_distrib]
    · have hne : pairIdx (G.mul g1 g2) t ≠ pairIdx z t := fun hc => hg ((hpair_iff _ _).mp hc).1
      simp [hne, hg, F.add_zero]
  have hother : ∀ s1 : Fin 3, s1.val ≠ 0 → s1 ≠ t →
      finSum F (fun g2 : Fin m =>
        finSum F (fun s2 : Fin 3 =>
          if pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul s1 s2) = pairIdx z t
          then F.mul (a (pairIdx g1 s1)) (b (pairIdx g2 s2)) else F.zero)) = F.zero := by
    intro s1 hs1 hne
    have hms : ∀ s2 : Fin 3, (leftZeroMonoid 2).mul s1 s2 = s1 := by
      intro s2; dsimp only [leftZeroMonoid]; simp [hs1]
    have h0 : ∀ g2 : Fin m, finSum F (fun s2 : Fin 3 =>
        if pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul s1 s2) = pairIdx z t
        then F.mul (a (pairIdx g1 s1)) (b (pairIdx g2 s2)) else F.zero) = F.zero := by
      intro g2
      have hne' : ∀ s2 : Fin 3, pairIdx (G.mul g1 g2) ((leftZeroMonoid 2).mul s1 s2) ≠ pairIdx z t := by
        intro s2 hc; rw [hms] at hc; exact hne ((hpair_iff _ _).mp hc).2
      simp only [hne', ↓reduceIte, finSum_zero]
    simp only [h0, finSum_zero]
  rw [finSum_fin3 F, h1 ⟨0, by decide⟩, h1 ⟨1, by decide⟩, h1 ⟨2, by decide⟩, h0_term]
  rcases t with ⟨tv, htv⟩
  match tv, htv, ht with
  | 1, _, _ =>
    rw [ht_term, hother ⟨2, by decide⟩ (by decide) (fun hc => by have := congrArg Fin.val hc; simp at this), F.add_zero]
  | 2, _, _ =>
    rw [hother ⟨1, by decide⟩ (by decide) (fun hc => by have := congrArg Fin.val hc; simp at this), F.add_zero, ht_term]

private lemma mul_sumComp (a b : Fin (m * 3) → K) :
    sumComp F ((monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2))).mul a b) =
    (monoidAlg F G.toFinMonoid).mul (sumComp F a) (sumComp F b) := by
  let R := monoidAlg F G.toFinMonoid
  funext z
  dsimp only [sumComp]
  rw [mul_comp0, mul_comp_pos F G a b ⟨1, by decide⟩ (by decide),
      mul_comp_pos F G a b ⟨2, by decide⟩ (by decide)]
  have hR1 : R.mul (sumComp F a) (sumComp F b) z =
             F.add (F.add (R.mul (compOf a ⟨0, by decide⟩) (sumComp F b) z)
                          (R.mul (compOf a ⟨1, by decide⟩) (sumComp F b) z))
                   (R.mul (compOf a ⟨2, by decide⟩) (sumComp F b) z) := by
    change R.mul (fun g => F.add (F.add (compOf a ⟨0, by decide⟩ g) (compOf a ⟨1, by decide⟩ g))
                                 (compOf a ⟨2, by decide⟩ g))
                 (sumComp F b) z = _
    rw [R.add_mul, R.add_mul]
  have hR2 : R.mul (compOf a ⟨0, by decide⟩) (sumComp F b) z =
             F.add (F.add (R.mul (compOf a ⟨0, by decide⟩) (compOf b ⟨0, by decide⟩) z)
                          (R.mul (compOf a ⟨0, by decide⟩) (compOf b ⟨1, by decide⟩) z))
                   (R.mul (compOf a ⟨0, by decide⟩) (compOf b ⟨2, by decide⟩) z) := by
    change R.mul (compOf a ⟨0, by decide⟩)
                 (fun g => F.add (F.add (compOf b ⟨0, by decide⟩ g) (compOf b ⟨1, by decide⟩ g))
                                 (compOf b ⟨2, by decide⟩ g)) z = _
    rw [R.mul_add, R.mul_add]
  change F.add (F.add (R.mul (compOf a ⟨0, by decide⟩) (compOf b ⟨0, by decide⟩) z)
                      (F.add (R.mul (compOf a ⟨0, by decide⟩) (compOf b ⟨1, by decide⟩) z)
                             (R.mul (compOf a ⟨1, by decide⟩) (sumComp F b) z)))
               (F.add (R.mul (compOf a ⟨0, by decide⟩) (compOf b ⟨2, by decide⟩) z)
                      (R.mul (compOf a ⟨2, by decide⟩) (sumComp F b) z)) =
         R.mul (sumComp F a) (sumComp F b) z
  rw [hR1, hR2]
  exact F_add5_rearrange F _ _ _ _ _

private def modP2 : LeftMod (monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2))) :=
  let R := monoidAlg F G.toFinMonoid
  let A := monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2))
  { Carrier := (Fin m → K) × (Fin m → K)
    zero := (fun _ => F.zero, fun _ => F.zero)
    add := fun x y => (fun g => F.add (x.1 g) (y.1 g), fun g => F.add (x.2 g) (y.2 g))
    neg := fun x => (fun g => F.neg (x.1 g), fun g => F.neg (x.2 g))
    smulK := fun c x => (fun g => F.mul c (x.1 g), fun g => F.mul c (x.2 g))
    smulA := fun a x =>
      (fun g => F.add (R.mul (compOf a ⟨0, by decide⟩) x.1 g)
                      (R.mul (compOf a ⟨2, by decide⟩) x.2 g),
       R.mul (sumComp F a) x.2)
    add_assoc := fun x y z => Prod.ext (funext fun _ => F.add_assoc _ _ _) (funext fun _ => F.add_assoc _ _ _)
    zero_add := fun x => Prod.ext (funext fun _ => F.zero_add _) (funext fun _ => F.zero_add _)
    add_zero := fun x => Prod.ext (funext fun _ => F.add_zero _) (funext fun _ => F.add_zero _)
    add_comm := fun x y => Prod.ext (funext fun _ => F.add_comm _ _ ) (funext fun _ => F.add_comm _ _)
    add_left_neg := fun x => Prod.ext (funext fun _ => F.add_left_neg _) (funext fun _ => F.add_left_neg _)
    smulK_add := fun c x y => Prod.ext (funext fun _ => F.left_distrib _ _ _) (funext fun _ => F.left_distrib _ _ _)
    add_smulK := fun c r x => Prod.ext (funext fun _ => F.right_distrib _ _ _) (funext fun _ => F.right_distrib _ _ _)
    mul_smulK := fun c r x => Prod.ext (funext fun _ => F.mul_assoc _ _ _) (funext fun _ => F.mul_assoc _ _ _)
    one_smulK := fun x => Prod.ext (funext fun _ => F.one_mul _) (funext fun _ => F.one_mul _)
    smulA_add := fun a x y => by
      apply Prod.ext
      · funext g; dsimp only
        rw [R.mul_add, R.mul_add]
        rw [F.add_assoc, ← F.add_assoc (R.mul (compOf a ⟨0, by decide⟩) y.1 g),
            F.add_comm (R.mul (compOf a ⟨0, by decide⟩) y.1 g), F.add_assoc, F.add_assoc]
      · exact R.mul_add _ _ _
    add_smulA := fun a b x => by
      apply Prod.ext
      · funext g; dsimp only
        have h1 : compOf (fun i => F.add (a i) (b i)) ⟨0, by decide⟩ =
                  fun i => F.add (compOf a ⟨0, by decide⟩ i) (compOf b ⟨0, by decide⟩ i) := rfl
        have h2 : compOf (fun i => F.add (a i) (b i)) ⟨2, by decide⟩ =
                  fun i => F.add (compOf a ⟨2, by decide⟩ i) (compOf b ⟨2, by decide⟩ i) := rfl
        rw [h1, h2, R.add_mul, R.add_mul]
        rw [F.add_assoc, ← F.add_assoc (R.mul (compOf b ⟨0, by decide⟩) x.1 g),
            F.add_comm (R.mul (compOf b ⟨0, by decide⟩) x.1 g), F.add_assoc, F.add_assoc]
      · have hs : sumComp F (fun i => F.add (a i) (b i)) =
                  fun g => F.add (sumComp F a g) (sumComp F b g) := by
          funext g; dsimp only [sumComp, compOf]
          exact F_add6_rearrange F _ _ _ _ _ _
        rw [hs, R.add_mul]
    mul_smulA := fun a b x => by
      apply Prod.ext
      · funext g; dsimp only
        rw [mul_comp0, mul_comp_pos F G a b ⟨2, by decide⟩ (by decide)]
        rw [R.mul_add, R.add_mul, R.mul_assoc, R.mul_assoc, R.mul_assoc, F.add_assoc]
      · rw [mul_sumComp, R.mul_assoc]
    one_smulA := fun x => by
      have hone : (prodMonoid G.toFinMonoid (leftZeroMonoid 2)).one = pairIdx G.one ⟨0, by decide⟩ := rfl
      have h10 : compOf A.one ⟨0, by decide⟩ = R.one := by
        funext g; dsimp only [compOf, A, R, monoidAlg]
        rw [hone]
        rcases Decidable.em (g = G.one) with hg | hg
        · subst hg; simp
        · have hne : pairIdx g ⟨0, by decide⟩ ≠ pairIdx G.one ⟨0, by decide⟩ := by
            intro hc; apply hg
            have hd := congrArg (fun u : Fin (m * 3) => u.val / 3) hc
            rw [pairIdx_div, pairIdx_div] at hd; exact Fin.ext hd
          rw [if_neg hne, if_neg hg]
      have h11 : compOf A.one ⟨1, by decide⟩ = fun _ => F.zero := by
        funext g; dsimp only [compOf, A, monoidAlg]
        rw [hone]
        have hne : pairIdx g ⟨1, by decide⟩ ≠ pairIdx G.one ⟨0, by decide⟩ := by
          intro hc
          have hm := congrArg (fun u : Fin (m * 3) => u.val % 3) hc
          rw [pairIdx_mod, pairIdx_mod] at hm; exact Nat.one_ne_zero hm
        rw [if_neg hne]
      have h12 : compOf A.one ⟨2, by decide⟩ = fun _ => F.zero := by
        funext g; dsimp only [compOf, A, monoidAlg]
        rw [hone]
        have hne : pairIdx g ⟨2, by decide⟩ ≠ pairIdx G.one ⟨0, by decide⟩ := by
          intro hc
          have hm := congrArg (fun u : Fin (m * 3) => u.val % 3) hc
          rw [pairIdx_mod, pairIdx_mod] at hm; exact Nat.succ_ne_zero 1 hm
        rw [if_neg hne]
      have hs1 : sumComp F A.one = R.one := by
        funext g; dsimp only [sumComp]; rw [h10, h11, h12, F.add_zero, F.add_zero]
      apply Prod.ext
      · funext g; dsimp only; rw [h10, h12, R.one_mul, alg_zero_mul, F.add_zero]
      · rw [hs1, R.one_mul]
    smulA_smulK := fun c a x => by
      apply Prod.ext
      · funext g; dsimp only; rw [R.mul_smul, R.mul_smul, F.left_distrib]
      · exact R.mul_smul _ _ _
    smulK_smulA := fun c a x => by
      apply Prod.ext
      · funext g; dsimp only [compOf]
        change F.add (R.mul (fun i => F.mul c (compOf a ⟨0, by decide⟩ i)) x.1 g)
                     (R.mul (fun i => F.mul c (compOf a ⟨2, by decide⟩ i)) x.2 g) = _
        rw [R.smul_mul, R.smul_mul, F.left_distrib]
      · have hs : sumComp F (fun i => F.mul c (a i)) = fun g => F.mul c (sumComp F a g) := by
          funext g; dsimp only [sumComp, compOf]; rw [F.left_distrib, F.left_distrib]
        rw [hs, R.smul_mul] }

private def mkAlgElem (a0 a1 a2 : Fin m → K) : Fin (m * 3) → K :=
  fun x =>
    let g : Fin m := ⟨x.val / 3, by
      cases Nat.lt_or_ge (x.val / 3) m with
      | inl h => exact h
      | inr h =>
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right 3 h) (Nat.div_mul_le_self x.val 3)) x.isLt) (Nat.lt_irrefl _)⟩
    if x.val % 3 = 0 then a0 g else if x.val % 3 = 1 then a1 g else a2 g

private lemma mkAlgElem_comp0 (a0 a1 a2 : Fin m → K) :
    compOf (mkAlgElem a0 a1 a2) ⟨0, by decide⟩ = a0 := by
  funext g; dsimp only [compOf, mkAlgElem]; simp [pairIdx_div, pairIdx_mod]

private lemma mkAlgElem_comp1 (a0 a1 a2 : Fin m → K) :
    compOf (mkAlgElem a0 a1 a2) ⟨1, by decide⟩ = a1 := by
  funext g; dsimp only [compOf, mkAlgElem]; simp [pairIdx_div, pairIdx_mod]

private lemma mkAlgElem_comp2 (a0 a1 a2 : Fin m → K) :
    compOf (mkAlgElem a0 a1 a2) ⟨2, by decide⟩ = a2 := by
  funext g; dsimp only [compOf, mkAlgElem]; simp [pairIdx_div, pairIdx_mod]

private lemma algElem_ext {a b : Fin (m * 3) → K}
    (h0 : compOf a ⟨0, by decide⟩ = compOf b ⟨0, by decide⟩)
    (h1 : compOf a ⟨1, by decide⟩ = compOf b ⟨1, by decide⟩)
    (h2 : compOf a ⟨2, by decide⟩ = compOf b ⟨2, by decide⟩) : a = b := by
  funext x
  rw [fin_mul3_eq_pairIdx x]
  generalize (⟨x.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = s
  rcases s with ⟨sv, hsv⟩
  match sv, hsv with
  | 0, _ => exact congrFun h0 _
  | 1, _ => exact congrFun h1 _
  | 2, _ => exact congrFun h2 _

private lemma algElem_ext_sum {a b : Fin (m * 3) → K}
    (h0 : compOf a ⟨0, by decide⟩ = compOf b ⟨0, by decide⟩)
    (h2 : compOf a ⟨2, by decide⟩ = compOf b ⟨2, by decide⟩)
    (hs : sumComp F a = sumComp F b) : a = b := by
  apply algElem_ext h0 _ h2
  funext g
  have hsg := congrFun hs g
  have h0g := congrFun h0 g
  have h2g := congrFun h2 g
  dsimp only [sumComp] at hsg
  rw [h0g, h2g] at hsg
  have h1 := congrArg (fun u => F.add u (F.neg (compOf b ⟨2, by decide⟩ g))) hsg
  rw [F_add_sub_cancel, F_add_sub_cancel] at h1
  exact F_add_left_cancel F h1

private lemma modP2_directSummand_reg :
    IsDirectSummand (modP2 F G) (regMod (monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2)))) := by
  let A := monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2))
  let iHom : AModHom (modP2 F G) (regMod A) :=
    { toFun := fun x => mkAlgElem (fun _ => F.zero) (fun g => F.add (x.2 g) (F.neg (x.1 g))) x.1
      map_add := fun x y => by
        apply algElem_ext
        · funext g; dsimp only [modP2, compOf, mkAlgElem]; simp [pairIdx_div, pairIdx_mod, F.add_zero]
        · funext g; dsimp only [modP2, compOf, mkAlgElem]
          simp only [pairIdx_div, pairIdx_mod, Fin.eta, ↓reduceIte, Nat.one_ne_zero]
          rw [F_neg_add, F.add_assoc (x.2 g), ← F.add_assoc (y.2 g), F.add_comm (y.2 g) (F.neg (x.1 g)),
              F.add_assoc (F.neg (x.1 g)), ← F.add_assoc (x.2 g)]
        · funext g; dsimp only [modP2, compOf, mkAlgElem]; simp [pairIdx_div, pairIdx_mod]
      map_smulK := fun c x => by
        apply algElem_ext
        · funext g; dsimp only [modP2, compOf, mkAlgElem]; simp [pairIdx_div, pairIdx_mod, F_mul_zero]
        · funext g; dsimp only [modP2, compOf, mkAlgElem]
          simp only [pairIdx_div, pairIdx_mod, Fin.eta, ↓reduceIte, Nat.one_ne_zero]
          rw [F.left_distrib, F_mul_neg]
        · funext g; dsimp only [modP2, compOf, mkAlgElem]; simp [pairIdx_div, pairIdx_mod]
      map_smulA := fun a x => by
        apply algElem_ext_sum F
        · rw [mkAlgElem_comp0, mul_comp0, mkAlgElem_comp0, alg_mul_zero]
        · rw [mkAlgElem_comp2, mul_comp_pos F G a _ ⟨2, by decide⟩ (by decide), mkAlgElem_comp2]
          have hs : sumComp F (mkAlgElem (fun _ => F.zero) (fun g => F.add (x.2 g) (F.neg (x.1 g))) x.1) = x.2 := by
            funext g; dsimp only [sumComp]; rw [mkAlgElem_comp0, mkAlgElem_comp1, mkAlgElem_comp2, F.zero_add, F_sub_add_cancel]
          rw [hs]; rfl
        · rw [mul_sumComp]
          have hs1 : sumComp F (mkAlgElem (fun _ => F.zero) (fun g => F.add (x.2 g) (F.neg (x.1 g))) x.1) = x.2 := by
            funext g; dsimp only [sumComp]; rw [mkAlgElem_comp0, mkAlgElem_comp1, mkAlgElem_comp2, F.zero_add, F_sub_add_cancel]
          have hs2 : sumComp F (mkAlgElem (fun _ => F.zero)
              (fun g => F.add (((modP2 F G).smulA a x).2 g) (F.neg (((modP2 F G).smulA a x).1 g)))
              ((modP2 F G).smulA a x).1) = ((modP2 F G).smulA a x).2 := by
            funext g; dsimp only [sumComp]; rw [mkAlgElem_comp0, mkAlgElem_comp1, mkAlgElem_comp2, F.zero_add, F_sub_add_cancel]
          rw [hs1, hs2]; rfl }
  let pHom : AModHom (regMod A) (modP2 F G) :=
    { toFun := fun b => (compOf b ⟨2, by decide⟩, sumComp F b)
      map_add := fun a b => by
        apply Prod.ext
        · rfl
        · funext g; dsimp only [sumComp, compOf]
          exact F_add6_rearrange F _ _ _ _ _ _
      map_smulK := fun c b => by
        apply Prod.ext
        · rfl
        · funext g; dsimp only [modP2, sumComp, compOf]; rw [F.left_distrib, F.left_distrib]
      map_smulA := fun a b => by
        apply Prod.ext
        · exact mul_comp_pos F G a b ⟨2, by decide⟩ (by decide)
        · exact mul_sumComp F G a b }
  refine ⟨iHom, pHom, ?_⟩
  intro x
  apply Prod.ext
  · dsimp only [pHom, iHom]; exact mkAlgElem_comp2 _ _ _
  · funext g; dsimp only [pHom, iHom, sumComp]
    rw [mkAlgElem_comp0, mkAlgElem_comp1, mkAlgElem_comp2, F.zero_add, F_sub_add_cancel]

private lemma modP2_directSummand_dual :
    IsDirectSummand (modP2 F G) (dualMod (monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2)))) := by
  let R := monoidAlg F G.toFinMonoid
  let A := monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2))
  let vh : Fin m → Fin (m * 3) → K := fun h =>
    mkAlgElem (stdBasis F h) (fun i => F.neg (stdBasis F h i)) (fun _ => F.zero)
  let wh : Fin m → Fin (m * 3) → K := fun h =>
    mkAlgElem (fun _ => F.zero) (fun i => F.neg (stdBasis F h i)) (stdBasis F h)
  have hR_mul_one : ∀ (x y : Fin m → K),
      R.mul x y G.one = finSum F (fun g : Fin m => F.mul (x g) (y (G.inv g))) := by
    intro x y
    dsimp only [R, monoidAlg]
    apply finSum_congr; intro g
    have hinner : (fun u : Fin m => if G.mul g u = G.one then F.mul (x g) (y u) else F.zero) =
                  (fun u : Fin m => if u = G.inv g then F.mul (x g) (y (G.inv g)) else F.zero) := by
      funext u
      rcases Decidable.em (u = G.inv g) with hu | hu
      · subst hu; simp [G.mul_right_inv]
      · have hne : G.mul g u ≠ G.one := by
          intro hc; apply hu
          have h1 := congrArg (G.mul (G.inv g)) hc
          rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at h1
          exact h1
        simp [hu, hne]
    rw [hinner, finSum_ite_eq]
  have hinv_inv : ∀ g : Fin m, G.inv (G.inv g) = g := by
    intro g
    have h1 := congrArg (fun u => G.mul u g) (G.mul_left_inv (G.inv g))
    rw [G.mul_assoc, G.mul_left_inv, G.mul_one, G.one_mul] at h1
    exact h1
  have hR_std : ∀ (h : Fin m) (y : Fin m → K),
      R.mul (stdBasis F h) y G.one = y (G.inv h) := by
    intro h y
    rw [hR_mul_one]
    have hf : (fun g : Fin m => F.mul (stdBasis F h g) (y (G.inv g))) =
              (fun g : Fin m => if g = h then y (G.inv h) else F.zero) := by
      funext g; dsimp only [stdBasis]
      rcases Decidable.em (g = h) with hg | hg
      · subst hg; simp [F.one_mul]
      · simp [hg, F_zero_mul]
    rw [hf, finSum_ite_eq]
  have hR_std_mul : ∀ (h : Fin m) (a : Fin m → K) (k : Fin m),
      R.mul (stdBasis F h) a k = a (G.mul (G.inv h) k) := by
    intro h a k
    dsimp only [R, monoidAlg]
    have h1 : (fun x : Fin m => finSum F (fun y : Fin m =>
        if G.mul x y = k then F.mul (stdBasis F h x) (a y) else F.zero)) =
      (fun x : Fin m => if x = h then a (G.mul (G.inv h) k) else F.zero) := by
      funext x
      rcases Decidable.em (x = h) with hx | hx
      · subst hx
        simp only [↓reduceIte]
        have h2 : (fun y : Fin m => if G.mul x y = k then F.mul (stdBasis F x x) (a y) else F.zero) =
                  (fun y : Fin m => if y = G.mul (G.inv x) k then a (G.mul (G.inv x) k) else F.zero) := by
          funext y
          dsimp only [stdBasis]; simp only [↓reduceIte, F.one_mul]
          rcases Decidable.em (y = G.mul (G.inv x) k) with hy | hy
          · subst hy; rw [← G.mul_assoc, G.mul_right_inv, G.one_mul]; simp
          · have hne : G.mul x y ≠ k := by
              intro hc; apply hy
              have h3 := congrArg (G.mul (G.inv x)) hc
              rw [← G.mul_assoc, G.mul_left_inv, G.one_mul] at h3; exact h3
            simp [hy, hne]
        rw [h2, finSum_ite_eq]
      · simp only [if_neg hx]
        have h2 : (fun y : Fin m => if G.mul x y = k then F.mul (stdBasis F h x) (a y) else F.zero) =
                  (fun _ => F.zero) := by
          funext y; dsimp only [stdBasis]; simp [hx, F_zero_mul]
        rw [h2, finSum_zero]
    rw [h1, finSum_ite_eq]
  have hexpand_zeroSum : ∀ (b : Fin (m * 3) → K), sumComp F b = (fun _ => F.zero) →
      b = fun z => F.add (finSum F (fun k : Fin m => F.mul (compOf b ⟨0, by decide⟩ k) (vh k z)))
                         (finSum F (fun k : Fin m => F.mul (compOf b ⟨2, by decide⟩ k) (wh k z))) := by
    intro b hsb
    apply algElem_ext_sum F
    · funext g; dsimp only [compOf]
      have hv : (fun k : Fin m => F.mul (compOf b ⟨0, by decide⟩ k) (vh k (pairIdx g ⟨0, by decide⟩))) =
                (fun k : Fin m => if k = g then compOf b ⟨0, by decide⟩ g else F.zero) := by
        funext k
        change F.mul (compOf b ⟨0, by decide⟩ k) (compOf (vh k) ⟨0, by decide⟩ g) = _
        rw [mkAlgElem_comp0]; dsimp only [stdBasis]
        rcases Decidable.em (k = g) with hk | hk
        · subst hk; simp [F.mul_one]
        · have hk' : g ≠ k := fun hc => hk hc.symm
          simp [hk, hk', F_mul_zero]
      have hw : (fun k : Fin m => F.mul (compOf b ⟨2, by decide⟩ k) (wh k (pairIdx g ⟨0, by decide⟩))) =
                (fun _ => F.zero) := by
        funext k
        change F.mul (compOf b ⟨2, by decide⟩ k) (compOf (wh k) ⟨0, by decide⟩ g) = F.zero
        rw [mkAlgElem_comp0, F_mul_zero]
      dsimp only [compOf] at hv hw
      rw [hv, hw, finSum_ite_eq, finSum_zero, F.add_zero]
    · funext g; dsimp only [compOf]
      have hv : (fun k : Fin m => F.mul (compOf b ⟨0, by decide⟩ k) (vh k (pairIdx g ⟨2, by decide⟩))) =
                (fun _ => F.zero) := by
        funext k
        change F.mul (compOf b ⟨0, by decide⟩ k) (compOf (vh k) ⟨2, by decide⟩ g) = F.zero
        rw [mkAlgElem_comp2, F_mul_zero]
      have hw : (fun k : Fin m => F.mul (compOf b ⟨2, by decide⟩ k) (wh k (pairIdx g ⟨2, by decide⟩))) =
                (fun k : Fin m => if k = g then compOf b ⟨2, by decide⟩ g else F.zero) := by
        funext k
        change F.mul (compOf b ⟨2, by decide⟩ k) (compOf (wh k) ⟨2, by decide⟩ g) = _
        rw [mkAlgElem_comp2]; dsimp only [stdBasis]
        rcases Decidable.em (k = g) with hk | hk
        · subst hk; simp [F.mul_one]
        · have hk' : g ≠ k := fun hc => hk hc.symm
          simp [hk, hk', F_mul_zero]
      dsimp only [compOf] at hv hw
      rw [hv, hw, finSum_zero, finSum_ite_eq, F.zero_add]
    · rw [hsb]
      funext g; dsimp only [sumComp, compOf]
      have hvh : ∀ k : Fin m, F.add (F.add (vh k (pairIdx g ⟨0, by decide⟩)) (vh k (pairIdx g ⟨1, by decide⟩)))
                                    (vh k (pairIdx g ⟨2, by decide⟩)) = F.zero := by
        intro k
        change F.add (F.add (compOf (vh k) ⟨0, by decide⟩ g) (compOf (vh k) ⟨1, by decide⟩ g))
                     (compOf (vh k) ⟨2, by decide⟩ g) = F.zero
        rw [mkAlgElem_comp0, mkAlgElem_comp1, mkAlgElem_comp2, F_add_right_neg, F.add_zero]
      have hwh : ∀ k : Fin m, F.add (F.add (wh k (pairIdx g ⟨0, by decide⟩)) (wh k (pairIdx g ⟨1, by decide⟩)))
                                    (wh k (pairIdx g ⟨2, by decide⟩)) = F.zero := by
        intro k
        change F.add (F.add (compOf (wh k) ⟨0, by decide⟩ g) (compOf (wh k) ⟨1, by decide⟩ g))
                     (compOf (wh k) ⟨2, by decide⟩ g) = F.zero
        rw [mkAlgElem_comp0, mkAlgElem_comp1, mkAlgElem_comp2, F.zero_add, F.add_left_neg]
      have hsum_v : F.add (F.add (finSum F (fun k => F.mul (compOf b ⟨0, by decide⟩ k) (vh k (pairIdx g ⟨0, by decide⟩))))
                                 (finSum F (fun k => F.mul (compOf b ⟨0, by decide⟩ k) (vh k (pairIdx g ⟨1, by decide⟩)))))
                          (finSum F (fun k => F.mul (compOf b ⟨0, by decide⟩ k) (vh k (pairIdx g ⟨2, by decide⟩)))) = F.zero := by
        rw [← finSum_add, ← finSum_add]
        have hz : (fun k => F.add (F.add (F.mul (compOf b ⟨0, by decide⟩ k) (vh k (pairIdx g ⟨0, by decide⟩)))
                                         (F.mul (compOf b ⟨0, by decide⟩ k) (vh k (pairIdx g ⟨1, by decide⟩))))
                                  (F.mul (compOf b ⟨0, by decide⟩ k) (vh k (pairIdx g ⟨2, by decide⟩)))) =
                  (fun _ => F.zero) := by
          funext k; rw [← F.left_distrib, ← F.left_distrib, hvh k, F_mul_zero]
        rw [hz, finSum_zero]
      have hsum_w : F.add (F.add (finSum F (fun k => F.mul (compOf b ⟨2, by decide⟩ k) (wh k (pairIdx g ⟨0, by decide⟩))))
                                 (finSum F (fun k => F.mul (compOf b ⟨2, by decide⟩ k) (wh k (pairIdx g ⟨1, by decide⟩)))))
                          (finSum F (fun k => F.mul (compOf b ⟨2, by decide⟩ k) (wh k (pairIdx g ⟨2, by decide⟩)))) = F.zero := by
        rw [← finSum_add, ← finSum_add]
        have hz : (fun k => F.add (F.add (F.mul (compOf b ⟨2, by decide⟩ k) (wh k (pairIdx g ⟨0, by decide⟩)))
                                         (F.mul (compOf b ⟨2, by decide⟩ k) (wh k (pairIdx g ⟨1, by decide⟩))))
                                  (F.mul (compOf b ⟨2, by decide⟩ k) (wh k (pairIdx g ⟨2, by decide⟩)))) =
                  (fun _ => F.zero) := by
          funext k; rw [← F.left_distrib, ← F.left_distrib, hwh k, F_mul_zero]
        rw [hz, finSum_zero]
      symm
      dsimp only [compOf] at hsum_v hsum_w
      rw [F_add6_rearrange F, hsum_v, hsum_w, F.add_zero]
  let iHom : AModHom (modP2 F G) (dualMod A) :=
    { toFun := fun p =>
        { toFun := fun x => F.add (R.mul (compOf x ⟨0, by decide⟩) p.1 G.one)
                                  (R.mul (compOf x ⟨2, by decide⟩) p.2 G.one)
          map_add := fun x y => by
            change F.add (R.mul (fun g => F.add (compOf x ⟨0, by decide⟩ g) (compOf y ⟨0, by decide⟩ g)) p.1 G.one)
                         (R.mul (fun g => F.add (compOf x ⟨2, by decide⟩ g) (compOf y ⟨2, by decide⟩ g)) p.2 G.one) = _
            rw [R.add_mul, R.add_mul]
            rw [F.add_assoc, ← F.add_assoc (R.mul (compOf y ⟨0, by decide⟩) p.1 G.one),
                F.add_comm (R.mul (compOf y ⟨0, by decide⟩) p.1 G.one), F.add_assoc, F.add_assoc]
          map_smul := fun c x => by
            change F.add (R.mul (fun g => F.mul c (compOf x ⟨0, by decide⟩ g)) p.1 G.one)
                         (R.mul (fun g => F.mul c (compOf x ⟨2, by decide⟩ g)) p.2 G.one) = _
            rw [R.smul_mul, R.smul_mul, F.left_distrib] }
      map_add := fun p q => by
        apply DualElem_ext; intro x; dsimp only [modP2]
        rw [R.mul_add, R.mul_add]
        rw [F.add_assoc, ← F.add_assoc (R.mul (compOf x ⟨0, by decide⟩) q.1 G.one),
            F.add_comm (R.mul (compOf x ⟨0, by decide⟩) q.1 G.one), F.add_assoc, F.add_assoc]
      map_smulK := fun c p => by
        apply DualElem_ext; intro x; dsimp only [modP2]
        rw [R.mul_smul, R.mul_smul, F.left_distrib]
      map_smulA := fun a p => by
        apply DualElem_ext; intro x; dsimp only [modP2]
        rw [mul_comp0, mul_comp_pos F G x a ⟨2, by decide⟩ (by decide)]
        rw [R.mul_add, R.add_mul, R.mul_assoc, R.mul_assoc, R.mul_assoc, F.add_assoc] }
  have hmul_sum_shift : ∀ (a : Fin m → K) (f : Fin m → K) (g : Fin m),
      finSum F (fun k : Fin m => F.mul (a (G.mul g k)) (f (G.inv k))) =
      R.mul a f g := by
    intro a f g
    dsimp only [R, monoidAlg]
    have h1 : ∀ u : Fin m,
        finSum F (fun y : Fin m => if G.mul u y = g then F.mul (a u) (f y) else F.zero) =
        F.mul (a u) (f (G.mul (G.inv u) g)) := by
      intro u
      have hrw : (fun y : Fin m => if G.mul u y = g then F.mul (a u) (f y) else F.zero) =
                 (fun y : Fin m => if y = G.mul (G.inv u) g then F.mul (a u) (f (G.mul (G.inv u) g)) else F.zero) := by
        funext y
        rcases Decidable.em (y = G.mul (G.inv u) g) with hy | hy
        · subst hy; rw [← G.mul_assoc, G.mul_right_inv, G.one_mul]; simp
        · have hne : G.mul u y ≠ g := by
            intro hc; apply hy
            have h2 := congrArg (G.mul (G.inv u)) hc
            rw [← G.mul_assoc, G.mul_left_inv, G.one_mul] at h2; exact h2
          simp [hy, hne]
      rw [hrw, finSum_ite_eq]
    simp_rw [h1]
    have hbij : finSum F (fun k : Fin m => F.mul (a (G.mul g k)) (f (G.inv k))) =
                finSum F (fun u : Fin m => finSum F (fun k : Fin m =>
                  if u = G.mul g k then F.mul (a u) (f (G.mul (G.inv u) g)) else F.zero)) := by
      rw [finSum_comm]
      apply finSum_congr; intro k
      have hrw : (fun u : Fin m => if u = G.mul g k then F.mul (a u) (f (G.mul (G.inv u) g)) else F.zero) =
                 (fun u : Fin m => if u = G.mul g k then F.mul (a (G.mul g k)) (f (G.inv k)) else F.zero) := by
        funext u
        rcases Decidable.em (u = G.mul g k) with hu | hu
        · subst hu
          have hinv_prod : G.mul (G.inv (G.mul g k)) g = G.inv k := by
            have h2 := congrArg (fun w => G.mul (G.inv (G.mul g k)) w) (G.mul_right_inv k)
            rw [G.mul_one] at h2
            have h3 : G.mul (G.inv (G.mul g k)) (G.mul (G.mul g k) (G.inv k)) = G.inv k := by
              rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]
            rw [G.mul_assoc] at h3
            have h4 : G.mul g (G.mul k (G.inv k)) = g := by rw [G.mul_right_inv, G.mul_one]
            rw [h4] at h3
            exact h3
          rw [hinv_prod]
        · simp [hu]
      rw [hrw, finSum_ite_eq]
    rw [hbij]
    apply finSum_congr; intro u
    have hrw : (fun k : Fin m => if u = G.mul g k then F.mul (a u) (f (G.mul (G.inv u) g)) else F.zero) =
               (fun k : Fin m => if k = G.mul (G.inv g) u then F.mul (a u) (f (G.mul (G.inv u) g)) else F.zero) := by
      funext k
      rcases Decidable.em (k = G.mul (G.inv g) u) with hk | hk
      · subst hk; rw [← G.mul_assoc, G.mul_right_inv, G.one_mul]; simp
      · have hne : u ≠ G.mul g k := by
          intro hc; apply hk
          have h2 := congrArg (G.mul (G.inv g)) hc
          rw [← G.mul_assoc, G.mul_left_inv, G.one_mul] at h2; exact h2.symm
        simp [hk, hne]
    rw [hrw, finSum_ite_eq]
  let pHom : AModHom (dualMod A) (modP2 F G) :=
    { toFun := fun lam => (fun g => lam.toFun (vh (G.inv g)), fun g => lam.toFun (wh (G.inv g)))
      map_add := fun _ _ => rfl
      map_smulK := fun _ _ => rfl
      map_smulA := fun a lam => by
        apply Prod.ext
        · funext g
          change lam.toFun (A.mul (vh (G.inv g)) a) = _
          have hs : sumComp F (A.mul (vh (G.inv g)) a) = fun _ => F.zero := by
            rw [mul_sumComp]
            have hsv : sumComp F (vh (G.inv g)) = fun _ => F.zero := by
              funext i; dsimp only [sumComp, vh]
              rw [mkAlgElem_comp0, mkAlgElem_comp1, mkAlgElem_comp2, F_add_right_neg, F.add_zero]
            rw [hsv, alg_zero_mul]
          rw [hexpand_zeroSum (A.mul (vh (G.inv g)) a) hs, lam.map_add,
              DualElem_map_finSum, DualElem_map_finSum]
          congr 1
          · rw [← hmul_sum_shift (compOf a ⟨0, by decide⟩) (fun u => lam.toFun (vh (G.inv u))) g]
            apply finSum_congr; intro k
            rw [lam.map_smul, mul_comp0, mkAlgElem_comp0, hR_std_mul, hinv_inv, hinv_inv]
          · rw [← hmul_sum_shift (compOf a ⟨2, by decide⟩) (fun u => lam.toFun (wh (G.inv u))) g]
            apply finSum_congr; intro k
            rw [lam.map_smul, mul_comp_pos F G _ a ⟨2, by decide⟩ (by decide),
                mkAlgElem_comp0, mkAlgElem_comp2, alg_zero_mul]
            dsimp only
            rw [F.add_zero, hR_std_mul, hinv_inv, hinv_inv]
        · funext g
          change lam.toFun (A.mul (wh (G.inv g)) a) = _
          have hs : sumComp F (A.mul (wh (G.inv g)) a) = fun _ => F.zero := by
            rw [mul_sumComp]
            have hsw : sumComp F (wh (G.inv g)) = fun _ => F.zero := by
              funext i; dsimp only [sumComp, wh]
              rw [mkAlgElem_comp0, mkAlgElem_comp1, mkAlgElem_comp2, F.zero_add, F.add_left_neg]
            rw [hsw, alg_zero_mul]
          rw [hexpand_zeroSum (A.mul (wh (G.inv g)) a) hs, lam.map_add,
              DualElem_map_finSum, DualElem_map_finSum]
          have h0 : finSum F (fun k : Fin m => lam.toFun (fun z => F.mul (compOf (A.mul (wh (G.inv g)) a) ⟨0, by decide⟩ k) (vh k z))) = F.zero := by
            have hz : (fun k : Fin m => lam.toFun (fun z => F.mul (compOf (A.mul (wh (G.inv g)) a) ⟨0, by decide⟩ k) (vh k z))) =
                      (fun _ => F.zero) := by
              funext k
              rw [mul_comp0, mkAlgElem_comp0, alg_zero_mul, lam.map_smul, F_zero_mul]
            rw [hz, finSum_zero]
          rw [h0, F.zero_add]
          dsimp only [modP2]
          rw [← hmul_sum_shift (sumComp F a) (fun u => lam.toFun (wh (G.inv u))) g]
          apply finSum_congr; intro k
          rw [lam.map_smul, mul_comp_pos F G _ a ⟨2, by decide⟩ (by decide),
              mkAlgElem_comp0, mkAlgElem_comp2, alg_zero_mul]
          dsimp only
          rw [F.zero_add, hR_std_mul, hinv_inv, hinv_inv] }
  refine ⟨iHom, pHom, ?_⟩
  intro p
  apply Prod.ext
  · funext g; dsimp only [pHom, iHom, vh]
    rw [mkAlgElem_comp0, mkAlgElem_comp2, alg_zero_mul, F.add_zero, hR_std, hinv_inv]
  · funext g; dsimp only [pHom, iHom, wh]
    rw [mkAlgElem_comp0, mkAlgElem_comp2, alg_zero_mul, F.zero_add, hR_std, hinv_inv]

theorem part4_group_L2_qf3 :
    IsQF3 (monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2))) := by
  let R := monoidAlg F G.toFinMonoid
  let A := monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2))
  let E := finPowMod (modP2 F G) 2
  let ι : AModHom (regMod A) E :=
    { toFun := fun a idx =>
        if idx.val = 0 then (compOf a ⟨0, by decide⟩, fun _ => F.zero)
        else (compOf a ⟨2, by decide⟩, sumComp F a)
      map_add := fun a b => by
        funext idx; dsimp only [E, finPowMod]
        rcases Decidable.em (idx.val = 0) with hidx | hidx
        · simp only [hidx, ↓reduceIte]
          apply Prod.ext
          · rfl
          · funext g; exact (F.add_zero F.zero).symm
        · simp only [hidx, ↓reduceIte]
          apply Prod.ext
          · rfl
          · funext g; dsimp only [sumComp, compOf]
            exact F_add6_rearrange F _ _ _ _ _ _
      map_smulK := fun c a => by
        funext idx; dsimp only [E, finPowMod]
        rcases Decidable.em (idx.val = 0) with hidx | hidx
        · simp only [hidx, ↓reduceIte]
          apply Prod.ext
          · rfl
          · funext g; exact (F_mul_zero F c).symm
        · simp only [hidx, ↓reduceIte]
          apply Prod.ext
          · rfl
          · funext g; dsimp only [modP2, sumComp, compOf]; rw [F.left_distrib, F.left_distrib]
      map_smulA := fun a b => by
        funext idx; dsimp only [E, finPowMod]
        rcases Decidable.em (idx.val = 0) with hidx | hidx
        · simp only [hidx, ↓reduceIte]
          apply Prod.ext
          · funext g; dsimp only [modP2]
            rw [mul_comp0, alg_mul_zero, F.add_zero]
          · dsimp only [modP2]; exact (alg_mul_zero _).symm
        · simp only [hidx, ↓reduceIte]
          apply Prod.ext
          · exact mul_comp_pos F G a b ⟨2, by decide⟩ (by decide)
          · exact mul_sumComp F G a b }
  refine ⟨E, ι, ?_, ⟨2, isDirectSummand_finPow 2 (modP2_directSummand_reg F G)⟩,
          ⟨2, isDirectSummand_finPow 2 (modP2_directSummand_dual F G)⟩⟩
  refine ⟨?_, ?_⟩
  · intro a b hab
    have h0 := congrFun hab ⟨0, by decide⟩
    have h1 := congrFun hab ⟨1, by decide⟩
    dsimp only [ι] at h0 h1
    simp only [↓reduceIte] at h0
    have h0' : compOf a ⟨0, by decide⟩ = compOf b ⟨0, by decide⟩ := congrArg Prod.fst h0
    have h2' : compOf a ⟨2, by decide⟩ = compOf b ⟨2, by decide⟩ := congrArg Prod.fst h1
    have hs' : sumComp F a = sumComp F b := congrArg Prod.snd h1
    exact algElem_ext_sum F h0' h2' hs'
  · intro x hx
    rcases Classical.em ((x ⟨0, by decide⟩).2 = fun _ => F.zero) with hz0 | hz0
    · let y0 := (x ⟨0, by decide⟩).1
      let y1 := (x ⟨1, by decide⟩).1
      let z1 := (x ⟨1, by decide⟩).2
      let m0 : Fin (m * 3) → K :=
        mkAlgElem y0 (fun g => F.add (z1 g) (F.neg (F.add (y0 g) (y1 g)))) y1
      refine ⟨A.one, m0, ?_, ?_⟩
      · rw [E.one_smulA]
        funext idx
        rcases idx with ⟨iv, hiv⟩
        match iv, hiv with
        | 0, _ =>
          dsimp only [ι, m0]
          simp only [↓reduceIte]
          rw [mkAlgElem_comp0]
          exact Prod.ext rfl hz0
        | 1, _ =>
          dsimp only [ι, m0]
          have h10 : (1 : Nat) ≠ 0 := by decide
          simp only [h10, ↓reduceIte]
          apply Prod.ext
          · dsimp only; exact (mkAlgElem_comp2 _ _ _).symm
          · funext g; dsimp only [sumComp]
            rw [mkAlgElem_comp0, mkAlgElem_comp1, mkAlgElem_comp2]
            rw [F.add_assoc (y0 g), F.add_assoc (z1 g), ← F.add_assoc (y0 g) (z1 g),
                F.add_comm (y0 g) (z1 g), F.add_assoc (z1 g),
                F.add_comm (F.neg (F.add (y0 g) (y1 g))) (y1 g), ← F.add_assoc (y0 g) (y1 g),
                F_add_right_neg, F.add_zero]
      · rw [E.one_smulA]; exact hx
    · let w1 : Fin (m * 3) → K :=
        mkAlgElem (fun _ => F.zero) (fun g => F.neg (R.one g)) R.one
      let z0 := (x ⟨0, by decide⟩).2
      let z1 := (x ⟨1, by decide⟩).2
      let m0 : Fin (m * 3) → K :=
        mkAlgElem z0 (fun g => F.neg (F.add (z0 g) (z1 g))) z1
      have hsw1 : sumComp F w1 = fun _ => F.zero := by
        funext g; dsimp only [sumComp, w1]
        rw [mkAlgElem_comp0, mkAlgElem_comp1, mkAlgElem_comp2, F.zero_add, F.add_left_neg]
      have hact : ∀ idx : Fin 2, E.smulA w1 x idx = ((x idx).2, fun _ => F.zero) := by
        intro idx
        apply Prod.ext
        · funext g; dsimp only [E, modP2, w1]
          rw [mkAlgElem_comp0, mkAlgElem_comp2, alg_zero_mul, R.one_mul, F.zero_add]
        · dsimp only [E, modP2]
          rw [hsw1, alg_zero_mul]
      refine ⟨w1, m0, ?_, ?_⟩
      · funext idx
        rw [hact idx]
        rcases idx with ⟨iv, hiv⟩
        match iv, hiv with
        | 0, _ =>
          dsimp only [ι, m0]
          simp only [↓reduceIte]
          rw [mkAlgElem_comp0]
        | 1, _ =>
          dsimp only [ι, m0]
          have h10 : (1 : Nat) ≠ 0 := by decide
          simp only [h10, ↓reduceIte]
          apply Prod.ext
          · dsimp only; exact (mkAlgElem_comp2 _ _ _).symm
          · funext g; dsimp only [sumComp]
            rw [mkAlgElem_comp0, mkAlgElem_comp1, mkAlgElem_comp2]
            rw [F.add_comm (z0 g), F.add_assoc, F.add_comm (z0 g) (z1 g), F.add_left_neg]
      · intro hzero
        apply hz0
        have h0 := congrFun hzero ⟨0, by decide⟩
        rw [hact ⟨0, by decide⟩] at h0
        exact congrArg Prod.fst h0

theorem part4_group_L2_not_frob :
    ¬ IsFrobenius (monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2))) := by
  let R := monoidAlg F G.toFinMonoid
  let A := monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2))
  rintro ⟨iso⟩
  let v : Fin (m * 3) → K := mkAlgElem R.one (fun g => F.neg (R.one g)) (fun _ => F.zero)
  let w : Fin (m * 3) → K := mkAlgElem (fun _ => F.zero) (fun g => F.neg (R.one g)) R.one
  let lam := iso.toHom.toFun A.one
  let shift : (Fin (m * 3) → K) → (Fin (m * 3) → K) :=
    fun x => mkAlgElem (compOf x ⟨2, by decide⟩) (fun g => F.neg (compOf x ⟨2, by decide⟩ g)) (fun _ => F.zero)
  let lam' : (dualMod A).Carrier :=
    { toFun := fun x => lam.toFun (shift x)
      map_add := fun x y => by
        have hs : shift (fun i => F.add (x i) (y i)) = fun i => F.add (shift x i) (shift y i) := by
          apply algElem_ext
          · funext g; dsimp only [compOf, shift, mkAlgElem]; simp [pairIdx_div, pairIdx_mod]
          · funext g; dsimp only [compOf, shift, mkAlgElem]; simp [pairIdx_div, pairIdx_mod, F_neg_add]
          · funext g; dsimp only [compOf, shift, mkAlgElem]; simp [pairIdx_div, pairIdx_mod, F.add_zero]
        rw [hs, lam.map_add]
      map_smul := fun c x => by
        have hs : shift (fun i => F.mul c (x i)) = fun i => F.mul c (shift x i) := by
          apply algElem_ext
          · funext g; dsimp only [compOf, shift, mkAlgElem]; simp [pairIdx_div, pairIdx_mod]
          · funext g; dsimp only [compOf, shift, mkAlgElem]; simp [pairIdx_div, pairIdx_mod, F_mul_neg]
          · funext g; dsimp only [compOf, shift, mkAlgElem]; simp [pairIdx_div, pairIdx_mod, F_mul_zero]
        rw [hs, lam.map_smul] }
  have heq : (dualMod A).smulA w lam' = (dualMod A).smulA v lam := by
    apply DualElem_ext; intro x; dsimp only [lam']
    congr 1
    apply algElem_ext_sum F
    · rw [mkAlgElem_comp0, mul_comp0, mul_comp_pos F G x w ⟨2, by decide⟩ (by decide)]
      have hsw : sumComp F w = fun _ => F.zero := by
        funext g; dsimp only [sumComp, w]
        rw [mkAlgElem_comp0, mkAlgElem_comp1, mkAlgElem_comp2, F.zero_add, F.add_left_neg]
      rw [hsw, alg_mul_zero]
      funext z; dsimp only [v, w]
      rw [F.add_zero, mkAlgElem_comp0, mkAlgElem_comp2]
    · rw [mkAlgElem_comp2, mul_comp_pos F G x v ⟨2, by decide⟩ (by decide)]
      have hsv : sumComp F v = fun _ => F.zero := by
        funext g; dsimp only [sumComp, v]
        rw [mkAlgElem_comp0, mkAlgElem_comp1, mkAlgElem_comp2, F_add_right_neg, F.add_zero]
      rw [hsv, alg_mul_zero]
      funext z; dsimp only [v]
      rw [mkAlgElem_comp2, alg_mul_zero, F.add_zero]
    · rw [mul_sumComp]
      have hsv : sumComp F v = fun _ => F.zero := by
        funext g; dsimp only [sumComp, v]
        rw [mkAlgElem_comp0, mkAlgElem_comp1, mkAlgElem_comp2, F_add_right_neg, F.add_zero]
      rw [hsv, alg_mul_zero]
      funext g; dsimp only [sumComp, shift]
      rw [mkAlgElem_comp0, mkAlgElem_comp1, mkAlgElem_comp2, F_add_right_neg, F.add_zero]
  have h1 : iso.toHom.toFun v = (dualMod A).smulA w lam' := by
    rw [heq]
    have hv1 : iso.toHom.toFun v = iso.toHom.toFun ((regMod A).smulA v A.one) := by
      congr 1; exact (A.mul_one v).symm
    rw [hv1]
    exact iso.toHom.map_smulA v A.one
  have h2 := congrArg iso.invHom.toFun h1
  rw [iso.left_inv, iso.invHom.map_smulA] at h2
  have h3 := congrFun (congrArg (fun u => compOf u ⟨0, by decide⟩) h2) G.one
  rw [mul_comp0] at h3
  dsimp only [v, w] at h3
  rw [mkAlgElem_comp0, mkAlgElem_comp0, alg_zero_mul] at h3
  dsimp only [R, monoidAlg] at h3
  simp only [↓reduceIte] at h3
  exact F.zero_ne_one h3.symm

end Part4

section Part5

private def trivialGroup : FinGroup 1 where
  one := ⟨0, by decide⟩
  mul _ _ := ⟨0, by decide⟩
  inv _ := ⟨0, by decide⟩
  mul_assoc _ _ _ := rfl
  one_mul x := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp x.isLt)).symm
  mul_one x := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp x.isLt)).symm
  mul_left_inv _ := rfl
  mul_right_inv _ := rfl

private lemma leftZero0_eq_trivial : leftZeroMonoid 0 = trivialGroup.toFinMonoid := by
  cases h : leftZeroMonoid 0
  have h1 : (leftZeroMonoid 0).one = trivialGroup.toFinMonoid.one := rfl
  have h2 : (leftZeroMonoid 0).mul = trivialGroup.toFinMonoid.mul := by
    funext x y
    apply Fin.ext
    have hx : x.val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp x.isLt)
    have hy : y.val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp y.isLt)
    dsimp only [leftZeroMonoid, trivialGroup]
    simp [hx, hy]
  have h3 : leftZeroMonoid 0 = trivialGroup.toFinMonoid := by
    cases a : leftZeroMonoid 0
    cases b : trivialGroup.toFinMonoid
    rw [a, b] at h1 h2
    simp only at h1 h2
    subst h1; subst h2; rfl
  rw [← h]; exact h3

private lemma prodTrivial_leftZero2 :
    prodMonoid trivialGroup.toFinMonoid (leftZeroMonoid 2) = leftZeroMonoid 2 := by
  have h1 : (prodMonoid trivialGroup.toFinMonoid (leftZeroMonoid 2)).one = (leftZeroMonoid 2).one := rfl
  have h2 : (prodMonoid trivialGroup.toFinMonoid (leftZeroMonoid 2)).mul = (leftZeroMonoid 2).mul := by
    funext x y
    apply Fin.ext
    dsimp only [prodMonoid, trivialGroup, leftZeroMonoid]
    have hx : x.val % 3 = x.val := Nat.mod_eq_of_lt x.isLt
    have hy : y.val % 3 = y.val := Nat.mod_eq_of_lt y.isLt
    simp only [Nat.zero_mul, Nat.zero_add, hx, hy]
  cases a : prodMonoid trivialGroup.toFinMonoid (leftZeroMonoid 2)
  cases b : leftZeroMonoid 2
  rw [a, b] at h1 h2
  simp only at h1 h2
  subst h1; subst h2; rfl

private lemma leftZero1_frob {K : Type} (F : DiscreteField K) :
    IsFrobenius (monoidAlg F (leftZeroMonoid 1)) := by
  let A := monoidAlg F (leftZeroMonoid 1)
  let i0 : Fin 2 := ⟨0, by decide⟩
  let i1 : Fin 2 := ⟨1, by decide⟩
  let φ : AModHom (regMod A) (dualMod A) :=
    { toFun := fun a =>
        { toFun := fun x => A.mul x a i1
          map_add := fun x y => by rw [A.add_mul]
          map_smul := fun c x => by rw [A.smul_mul] }
      map_add := fun a b => by
        apply DualElem_ext; intro x; dsimp only; rw [A.mul_add]
      map_smulK := fun c a => by
        apply DualElem_ext; intro x; dsimp only; rw [A.mul_smul]
      map_smulA := fun b a => by
        apply DualElem_ext; intro x; dsimp only; rw [A.mul_assoc] }
  let ψ : (dualMod A).Carrier → (regMod A).Carrier :=
    fun lam j =>
      if j.val = 0 then F.add (lam.toFun (stdBasis F i1)) (F.neg (lam.toFun (stdBasis F i0)))
      else lam.toFun (stdBasis F i0)
  have hmul1 : ∀ x a : Fin 2 → K,
      A.mul x a i1 = F.add (F.mul (x i0) (a i1)) (F.add (F.mul (x i1) (a i0)) (F.mul (x i1) (a i1))) := by
    intro x a
    dsimp only [A, monoidAlg]
    rw [finSum_fin2 F, finSum_fin2 F, finSum_fin2 F]
    simp only [leftZeroMonoid, i0, i1]
    have h01 : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
    have h10n : (1 : Nat) ≠ 0 := by decide
    simp only [↓reduceIte, h01, h10n, F.zero_add]
  refine ⟨isoOfInverse φ ψ ?_ ?_⟩
  · intro a
    funext j
    rcases j with ⟨jv, hjv⟩
    match jv, hjv with
    | 0, _ =>
      dsimp only [ψ, φ]
      rw [hmul1, hmul1]
      dsimp only [stdBasis, i0, i1]
      have h01 : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
      have h10 : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
      simp only [↓reduceIte, h01, h10, F.one_mul, F_zero_mul, F.zero_add, F.add_zero]
      exact F_add_sub_cancel F (a ⟨0, by decide⟩) (a ⟨1, by decide⟩)
    | 1, _ =>
      dsimp only [ψ, φ]
      have h10n : (1 : Nat) ≠ 0 := by decide
      simp only [h10n, ↓reduceIte]
      rw [hmul1]
      dsimp only [stdBasis, i0, i1]
      have h10 : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
      simp only [↓reduceIte, h10, F.one_mul, F_zero_mul, F.add_zero]
  · intro lam
    apply DualElem_ext
    intro x
    change A.mul x (ψ lam) i1 = lam.toFun x
    rw [hmul1, DualElem_eval_expand F lam x, finSum_fin2 F]
    dsimp only [ψ, i0, i1]
    simp only [↓reduceIte]
    have h10 : (1 : Nat) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    rw [F.left_distrib, F_mul_neg, F_sub_add_cancel]

private lemma leftZero_mul_basis {K : Type} (F : DiscreteField K) (n : Nat)
    (i : Fin (n + 1)) (hi : i.val ≠ 0) (b : Fin (n + 1) → K) :
    (monoidAlg F (leftZeroMonoid n)).mul (stdBasis F i) b =
    fun z => F.mul (finSum F b) (stdBasis F i z) := by
  funext z
  dsimp only [monoidAlg]
  have h1 : (fun x : Fin (n + 1) =>
      finSum F (fun y : Fin (n + 1) =>
        if (leftZeroMonoid n).mul x y = z then F.mul (stdBasis F i x) (b y) else F.zero)) =
    (fun x : Fin (n + 1) =>
      if x = i then (if z = i then finSum F b else F.zero) else F.zero) := by
    funext x
    rcases Decidable.em (x = i) with hx | hx
    · subst hx
      simp only [↓reduceIte]
      have h2 : (fun y : Fin (n + 1) =>
          if (leftZeroMonoid n).mul x y = z then F.mul (stdBasis F x x) (b y) else F.zero) =
        (fun y : Fin (n + 1) => if z = x then b y else F.zero) := by
        funext y
        dsimp only [leftZeroMonoid, stdBasis]
        simp only [hi, ↓reduceIte, F.one_mul]
        rcases Decidable.em (z = x) with hz | hz
        · subst hz; simp
        · have hz' : x ≠ z := fun hc => hz hc.symm
          simp [hz, hz']
      rw [h2]
      rcases Decidable.em (z = x) with hz | hz
      · simp [hz]
      · simp [hz, finSum_zero]
    · simp only [if_neg hx]
      have h2 : (fun y : Fin (n + 1) =>
          if (leftZeroMonoid n).mul x y = z then F.mul (stdBasis F i x) (b y) else F.zero) =
        (fun _ => F.zero) := by
        funext y; dsimp only [stdBasis]; simp [hx, F_zero_mul]
      rw [h2, finSum_zero]
  rw [h1, finSum_ite_eq]
  dsimp only [stdBasis]
  rcases Decidable.em (z = i) with hz | hz
  · simp [hz, F.mul_one]
  · simp [hz, F_mul_zero]

private lemma leftZero_mul_right_pos {K : Type} (F : DiscreteField K) (n : Nat)
    (i : Fin (n + 1)) (hi : i.val ≠ 0) (x : Fin (n + 1) → K) :
    (monoidAlg F (leftZeroMonoid n)).mul x (stdBasis F i) =
    fun z => F.add (x z) (F.mul (x ⟨0, Nat.zero_lt_succ n⟩)
      (F.add (stdBasis F i z) (F.neg (stdBasis F ⟨0, Nat.zero_lt_succ n⟩ z)))) := by
  funext z
  dsimp only [monoidAlg]
  have h1 : ∀ u : Fin (n + 1),
      finSum F (fun y : Fin (n + 1) =>
        if (leftZeroMonoid n).mul u y = z then F.mul (x u) (stdBasis F i y) else F.zero) =
      if (leftZeroMonoid n).mul u i = z then x u else F.zero := by
    intro u
    have h2 : (fun y : Fin (n + 1) =>
        if (leftZeroMonoid n).mul u y = z then F.mul (x u) (stdBasis F i y) else F.zero) =
      (fun y : Fin (n + 1) => if y = i then (if (leftZeroMonoid n).mul u i = z then x u else F.zero) else F.zero) := by
      funext y
      dsimp only [stdBasis]
      rcases Decidable.em (y = i) with hy | hy
      · subst hy; simp [F.mul_one]
      · simp [hy, F_mul_zero]
    rw [h2, finSum_ite_eq]
  simp_rw [h1]
  rcases Decidable.em (z = ⟨0, Nat.zero_lt_succ n⟩) with hz0 | hz0
  · subst hz0
    have hne : ∀ u : Fin (n + 1), (leftZeroMonoid n).mul u i ≠ ⟨0, Nat.zero_lt_succ n⟩ := by
      intro u
      dsimp only [leftZeroMonoid]
      split
      · intro hc; exact hi (congrArg Fin.val hc)
      · rename_i hu; intro hc; exact hu (congrArg Fin.val hc)
    simp only [hne, ↓reduceIte, finSum_zero]
    dsimp only [stdBasis]
    have hi0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ i := fun hc => hi (congrArg Fin.val hc).symm
    simp only [hi0, ↓reduceIte, F.zero_add, F_mul_neg, F.mul_one, F_add_right_neg]
  · rcases Decidable.em (z = i) with hzi | hzi
    · subst hzi
      have h2 : (fun u : Fin (n + 1) => if (leftZeroMonoid n).mul u z = z then x u else F.zero) =
                (fun u : Fin (n + 1) => F.add (if u = ⟨0, Nat.zero_lt_succ n⟩ then x u else F.zero)
                                              (if u = z then x u else F.zero)) := by
        funext u
        dsimp only [leftZeroMonoid]
        rcases Decidable.em (u = ⟨0, Nat.zero_lt_succ n⟩) with hu0 | hu0
        · subst hu0
          have h0z : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ z := fun hc => hz0 hc.symm
          simp only [h0z, ↓reduceIte, F.add_zero]
        · have hu0' : u.val ≠ 0 := fun hc => hu0 (Fin.ext hc)
          simp only [hu0, hu0', ↓reduceIte, F.zero_add]
      rw [h2, finSum_add, finSum_ite_eq_fun, finSum_ite_eq_fun]
      dsimp only [stdBasis]
      simp only [hz0, ↓reduceIte, F_neg_zero, F.add_zero, F.mul_one, F.add_comm]
    · have h2 : (fun u : Fin (n + 1) => if (leftZeroMonoid n).mul u i = z then x u else F.zero) =
                (fun u : Fin (n + 1) => if u = z then x z else F.zero) := by
        funext u
        dsimp only [leftZeroMonoid]
        rcases Decidable.em (u.val = 0) with hu0 | hu0
        · have huz : u ≠ z := fun hc => hz0 (hc ▸ Fin.ext hu0)
          have hiz : i ≠ z := fun hc => hzi hc.symm
          simp [hu0, huz, hiz]
        · rcases Decidable.em (u = z) with huz | huz
          · subst huz; simp [hu0]
          · simp [hu0, huz]
      rw [h2, finSum_ite_eq]
      dsimp only [stdBasis]
      simp only [hzi, hz0, ↓reduceIte, F_neg_zero, F.add_zero, F_mul_zero]

private lemma leftZero_hom_eq_zero {K : Type} (F : DiscreteField K) (n : Nat) (hn : 3 ≤ n) :
    ∀ (f : AModHom (dualMod (monoidAlg F (leftZeroMonoid n)))
                   (regMod (monoidAlg F (leftZeroMonoid n))))
      (lam : (dualMod (monoidAlg F (leftZeroMonoid n))).Carrier),
      f.toFun lam = (regMod (monoidAlg F (leftZeroMonoid n))).zero := by
  let A := monoidAlg F (leftZeroMonoid n)
  let e0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let e1 : Fin (n + 1) := ⟨1, by omega⟩
  let e2 : Fin (n + 1) := ⟨2, by omega⟩
  let e3 : Fin (n + 1) := ⟨3, by omega⟩
  let delta : Fin (n + 1) → (dualMod A).Carrier := fun k =>
    { toFun := fun x => x k
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  let diff : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K := fun i j z =>
    F.add (stdBasis F i z) (F.neg (stdBasis F j z))
  have hdiff_act_A : ∀ (i j : Fin (n + 1)), i.val ≠ 0 → j.val ≠ 0 → ∀ b : Fin (n + 1) → K,
      A.mul (diff i j) b = fun z => F.mul (finSum F b) (diff i j z) := by
    intro i j hi hj b
    have h1 : diff i j = fun z => F.add (stdBasis F i z) (F.mul (F.neg F.one) (stdBasis F j z)) := by
      funext z; dsimp only [diff]; rw [F_neg_mul, F.one_mul]
    have h2 : A.mul (diff i j) b = A.mul (fun z => F.add (stdBasis F i z) (F.mul (F.neg F.one) (stdBasis F j z))) b := by
      rw [h1]
    rw [h2, A.add_mul, A.smul_mul, leftZero_mul_basis F n i hi b, leftZero_mul_basis F n j hj b]
    funext z; dsimp only [diff]
    rw [F_neg_mul, F.one_mul, F.left_distrib, F_mul_neg]
  have hdiff_act_D : ∀ (i j : Fin (n + 1)), i.val ≠ 0 → j.val ≠ 0 → ∀ lam : (dualMod A).Carrier,
      (dualMod A).smulA (diff i j) lam =
      (dualMod A).smulK (lam.toFun (diff i j)) (delta e0) := by
    intro i j hi hj lam
    apply DualElem_ext; intro x; dsimp only [delta]
    have hmul : A.mul x (diff i j) = fun z => F.mul (x e0) (diff i j z) := by
      have h1 : diff i j = fun z => F.add (stdBasis F i z) (F.mul (F.neg F.one) (stdBasis F j z)) := by
        funext z; dsimp only [diff]; rw [F_neg_mul, F.one_mul]
      have h2 : A.mul x (diff i j) = A.mul x (fun z => F.add (stdBasis F i z) (F.mul (F.neg F.one) (stdBasis F j z))) := by
        rw [h1]
      rw [h2, A.mul_add, A.mul_smul, leftZero_mul_right_pos F n i hi x, leftZero_mul_right_pos F n j hj x]
      funext z; dsimp only [diff, e0]
      let a1 := F.mul (x ⟨0, Nat.zero_lt_succ n⟩) (F.add (stdBasis F i z) (F.neg (stdBasis F ⟨0, Nat.zero_lt_succ n⟩ z)))
      let a2 := F.mul (x ⟨0, Nat.zero_lt_succ n⟩) (F.add (stdBasis F j z) (F.neg (stdBasis F ⟨0, Nat.zero_lt_succ n⟩ z)))
      rw [F_neg_mul, F.one_mul, F_neg_add]
      have hcancel : ∀ u v w : K, F.add (F.add u v) (F.add (F.neg u) (F.neg w)) = F.add v (F.neg w) := by
        intro u v w
        rw [F.add_assoc u, ← F.add_assoc v (F.neg u), F.add_comm v (F.neg u),
            ← F.add_assoc u, ← F.add_assoc u (F.neg u) v, F_add_right_neg, F.zero_add]
      rw [hcancel]
      rw [← F_mul_neg, ← F.left_distrib, F_neg_add, F_neg_neg,
          F.add_assoc (stdBasis F i z), ← F.add_assoc (F.neg (stdBasis F ⟨0, Nat.zero_lt_succ n⟩ z)),
          F.add_comm (F.neg (stdBasis F ⟨0, Nat.zero_lt_succ n⟩ z)) (F.neg (stdBasis F j z)),
          F.add_assoc (F.neg (stdBasis F j z)), F.add_left_neg, F.add_zero]
    rw [hmul, lam.map_smul, F.mul_comm]
  have he1 : e1.val ≠ 0 := Nat.succ_ne_zero 0
  have he2 : e2.val ≠ 0 := Nat.succ_ne_zero 1
  have he3 : e3.val ≠ 0 := Nat.succ_ne_zero 2
  intro f lam
  have hf_d0_12 : f.toFun (delta e0) = fun z => F.mul (finSum F (f.toFun (delta e1))) (diff e1 e2 z) := by
    have hd : (dualMod A).smulA (diff e1 e2) (delta e1) = delta e0 := by
      rw [hdiff_act_D e1 e2 he1 he2]
      have hv : (delta e1).toFun (diff e1 e2) = F.one := by
        dsimp only [delta, diff, stdBasis, e1, e2]
        have h12 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ ⟨2, by omega⟩ := by intro hc; simp at hc
        simp [h12, F_neg_zero, F.add_zero]
      rw [hv, (dualMod A).one_smulK]
    rw [← hd, f.map_smulA]
    exact hdiff_act_A e1 e2 he1 he2 _
  have hf_d0_23 : f.toFun (delta e0) = fun z => F.mul (finSum F (f.toFun (delta e2))) (diff e2 e3 z) := by
    have hd : (dualMod A).smulA (diff e2 e3) (delta e2) = delta e0 := by
      rw [hdiff_act_D e2 e3 he2 he3]
      have hv : (delta e2).toFun (diff e2 e3) = F.one := by
        dsimp only [delta, diff, stdBasis, e2, e3]
        have h23 : (⟨2, by omega⟩ : Fin (n + 1)) ≠ ⟨3, by omega⟩ := by intro hc; simp at hc
        simp [h23, F_neg_zero, F.add_zero]
      rw [hv, (dualMod A).one_smulK]
    rw [← hd, f.map_smulA]
    exact hdiff_act_A e2 e3 he2 he3 _
  have hc1 : finSum F (f.toFun (delta e1)) = F.zero := by
    have h1 := congrFun (hf_d0_12.symm.trans hf_d0_23) e1
    dsimp only [diff, stdBasis, e1, e2, e3] at h1
    have h12 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ ⟨2, by omega⟩ := by intro hc; simp at hc
    have h13 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ ⟨3, by omega⟩ := by intro hc; simp at hc
    simp only [↓reduceIte, h12, h13, F_neg_zero, F.add_zero, F.mul_one, F_mul_zero] at h1
    exact h1
  have hf_d0 : f.toFun (delta e0) = (regMod A).zero := by
    rw [hf_d0_12, hc1]
    funext z; exact F_zero_mul F _
  have hsum_lam : finSum F (f.toFun lam) = F.zero := by
    have h1 : A.mul (diff e1 e2) (f.toFun lam) = (regMod A).zero := by
      change (regMod A).smulA (diff e1 e2) (f.toFun lam) = (regMod A).zero
      rw [← f.map_smulA, hdiff_act_D e1 e2 he1 he2, f.map_smulK, hf_d0, mod_smulK_zero]
    rw [hdiff_act_A e1 e2 he1 he2] at h1
    have h2 := congrFun h1 e1
    dsimp only [diff, stdBasis, e1, e2, regMod] at h2
    have h12 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ ⟨2, by omega⟩ := by intro hc; simp at hc
    simp only [↓reduceIte, h12, F_neg_zero, F.add_zero, F.mul_one] at h2
    exact h2
  have hfe1 : f.toFun ((dualMod A).smulA (stdBasis F e1) lam) = (regMod A).zero := by
    rw [f.map_smulA]
    change A.mul (stdBasis F e1) (f.toFun lam) = (regMod A).zero
    rw [leftZero_mul_basis F n e1 he1, hsum_lam]
    funext z; exact F_zero_mul F _
  have hdecomp : (dualMod A).smulA (stdBasis F e1) lam =
      (dualMod A).add lam ((dualMod A).smulK (lam.toFun (diff e1 e0)) (delta e0)) := by
    apply DualElem_ext; intro x; dsimp only [delta]
    rw [leftZero_mul_right_pos F n e1 he1 x, lam.map_add, lam.map_smul, F.mul_comm]
  have hfinal := congrArg f.toFun hdecomp
  rw [hfe1, f.map_add, f.map_smulK, hf_d0, mod_smulK_zero, (regMod A).add_zero] at hfinal
  exact hfinal.symm

theorem part5_trichotomy {K : Type} (F : DiscreteField K) (n : Nat) :
    (n ≤ 1 →
      IsFrobenius (monoidAlg F (leftZeroMonoid n)) ∧
      IsQF3 (monoidAlg F (leftZeroMonoid n))) ∧
    (n = 2 →
      IsQF3 (monoidAlg F (leftZeroMonoid n)) ∧
      ¬ IsFrobenius (monoidAlg F (leftZeroMonoid n))) ∧
    (3 ≤ n →
      (∀ (f : AModHom (dualMod (monoidAlg F (leftZeroMonoid n)))
                      (regMod (monoidAlg F (leftZeroMonoid n))))
         (lam : (dualMod (monoidAlg F (leftZeroMonoid n))).Carrier),
        f.toFun lam = (regMod (monoidAlg F (leftZeroMonoid n))).zero) ∧
      ¬ IsQF3 (monoidAlg F (leftZeroMonoid n)) ∧
      ¬ IsFrobenius (monoidAlg F (leftZeroMonoid n))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    match n, hn with
    | 0, _ =>
      have hf : IsFrobenius (monoidAlg F (leftZeroMonoid 0)) := by
        rw [leftZero0_eq_trivial]
        exact part2b_groupAlg_frob F trivialGroup
      exact ⟨hf, part2a_frob_to_qf3 F _ hf⟩
    | 1, _ =>
      have hf := leftZero1_frob F
      exact ⟨hf, part2a_frob_to_qf3 F _ hf⟩
  · intro hn
    subst hn
    rw [← prodTrivial_leftZero2]
    exact ⟨part4_group_L2_qf3 F trivialGroup, part4_group_L2_not_frob F trivialGroup⟩
  · intro hn
    have hhom := leftZero_hom_eq_zero F n hn
    have hnotqf3 : ¬ IsQF3 (monoidAlg F (leftZeroMonoid n)) := by
      intro hq
      have h1 := part3_qf3_obstruction F (monoidAlg F (leftZeroMonoid n)) hq
        (monoidAlg F (leftZeroMonoid n)).one (fun f lam => by
          rw [hhom f lam, alg_mul_zero])
      have h0 := congrFun h1 (leftZeroMonoid n).one
      dsimp only [monoidAlg, regMod] at h0
      simp only [↓reduceIte] at h0
      exact F.zero_ne_one h0.symm
    have hnotfrob : ¬ IsFrobenius (monoidAlg F (leftZeroMonoid n)) :=
      fun hf => hnotqf3 (part2a_frob_to_qf3 F _ hf)
    exact ⟨hhom, hnotqf3, hnotfrob⟩

end Part5

end OMA.P_mo_282393

theorem OMA.solution : type_of% @OMA.S_mo_282393.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K F d A P M N hP p s hs g
    exact OMA.P_mo_282393.part1a_proj_lift F A P M N hP p s hs g
  · intro K F d A I M N hI ι r hr1 hr2 hr3 g
    exact OMA.P_mo_282393.part1b_inj_extend F A I M N hI ι r hr1 hr2 hr3 g
  · intro K F d A hF
    exact OMA.P_mo_282393.part2a_frob_to_qf3 F A hF
  · intro K F m G
    have hf := OMA.P_mo_282393.part2b_groupAlg_frob F G
    exact ⟨hf, OMA.P_mo_282393.part2a_frob_to_qf3 F _ hf⟩
  · intro K F d A hQ a ha
    exact OMA.P_mo_282393.part3_qf3_obstruction F A hQ a ha
  · intro K F m G
    exact ⟨OMA.P_mo_282393.part4_group_L2_qf3 F G, OMA.P_mo_282393.part4_group_L2_not_frob F G⟩
  · intro K F n
    exact OMA.P_mo_282393.part5_trichotomy F n
  · refine ⟨(OMA.P_mo_282393.part5_trichotomy fieldF2 1).1 (by decide) |>.1,
            (OMA.P_mo_282393.part5_trichotomy fieldF2 1).1 (by decide) |>.2,
            (OMA.P_mo_282393.part5_trichotomy fieldF2 2).2.1 rfl |>.1,
            (OMA.P_mo_282393.part5_trichotomy fieldF2 2).2.1 rfl |>.2,
            OMA.P_mo_282393.part4_group_L2_qf3 fieldF2 groupC2,
            OMA.P_mo_282393.part4_group_L2_not_frob fieldF2 groupC2,
            (OMA.P_mo_282393.part5_trichotomy fieldF2 3).2.2 (by decide) |>.2.1,
            (OMA.P_mo_282393.part5_trichotomy fieldF2 3).2.2 (by decide) |>.2.2⟩
