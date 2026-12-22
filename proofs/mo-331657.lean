import OMAStatements.S_mo_331657

open OMA.S_mo_331657

namespace OMA.S_mo_331657.Proof

/-! ### Section 1: FieldData & Vector Space Algebra -/

private theorem f_add_zero (F : FieldData) (a : F.Carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_add_right_neg (F : FieldData) (a : F.Carrier) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem f_add_left_comm (F : FieldData) (a b c : F.Carrier) :
    F.add a (F.add b c) = F.add b (F.add a c) := by
  rw [← F.add_assoc, F.add_comm a b, F.add_assoc]

private theorem f_add_four (F : FieldData) (a b c d : F.Carrier) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc, ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d, ← F.add_assoc]

private theorem f_add_cancel_left (F : FieldData) {a b c : F.Carrier}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private theorem f_mul_zero (F : FieldData) (a : F.Carrier) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, f_add_zero]
  exact f_add_cancel_left F h

private theorem f_zero_mul (F : FieldData) (a : F.Carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private theorem f_mul_one (F : FieldData) (a : F.Carrier) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem f_right_distrib (F : FieldData) (a b c : F.Carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem f_neg_eq (F : FieldData) {a b : F.Carrier} (h : F.add a b = F.zero) :
    b = F.neg a := by
  have h1 : F.add a b = F.add a (F.neg a) := by rw [h, f_add_right_neg]
  exact f_add_cancel_left F h1

private theorem f_mul_neg (F : FieldData) (a b : F.Carrier) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply f_neg_eq F
  rw [← F.left_distrib, f_add_right_neg, f_mul_zero]

private theorem f_neg_mul (F : FieldData) (a b : F.Carrier) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private theorem f_neg_zero (F : FieldData) : F.neg F.zero = F.zero :=
  (f_neg_eq F (F.zero_add F.zero)).symm

private theorem f_neg_add (F : FieldData) (a b : F.Carrier) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply f_neg_eq F
  rw [F.add_assoc, f_add_left_comm F b (F.neg a) (F.neg b), f_add_right_neg,
      f_add_zero, f_add_right_neg]

private theorem f_neg_neg (F : FieldData) (a : F.Carrier) : F.neg (F.neg a) = a := by
  symm; apply f_neg_eq F; exact F.add_left_neg a

private theorem f_sub_eq_zero (F : FieldData) {a b : F.Carrier}
    (h : F.add a (F.neg b) = F.zero) : a = b := by
  have h1 := congrArg (fun x => F.add x b) h
  rw [F.add_assoc, F.add_left_neg, f_add_zero, F.zero_add] at h1
  exact h1

private theorem f_neg_one_ne_zero (F : FieldData) : F.neg F.one ≠ F.zero := by
  intro h
  have h1 := congrArg F.neg h
  rw [f_neg_neg, f_neg_zero] at h1
  exact F.zero_ne_one h1.symm

private theorem f_mul_ne_zero (F : FieldData) {a b : F.Carrier}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro h
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha, F.one_mul, f_mul_zero] at h1
  exact hb h1

private theorem vec_add_zero (F : FieldData) {n m : Nat} (u : Vec F n m) :
    vecAdd F u (vecZero F) = u := by
  funext w; exact f_add_zero F (u w)

private theorem vec_zero_add (F : FieldData) {n m : Nat} (u : Vec F n m) :
    vecAdd F (vecZero F) u = u := by
  funext w; exact F.zero_add (u w)

private theorem vec_scale_zero (F : FieldData) {n m : Nat} (c : F.Carrier) :
    vecScale F c (vecZero F : Vec F n m) = vecZero F := by
  funext x; exact f_mul_zero F c

private theorem vec_zero_scale (F : FieldData) {n m : Nat} (u : Vec F n m) :
    vecScale F F.zero u = vecZero F := by
  funext x; exact f_zero_mul F (u x)

private theorem vec_one_scale (F : FieldData) {n m : Nat} (u : Vec F n m) :
    vecScale F F.one u = u := by
  funext x; exact F.one_mul (u x)

private theorem vec_scale_add (F : FieldData) {n m : Nat} (c : F.Carrier) (u v : Vec F n m) :
    vecScale F c (vecAdd F u v) = vecAdd F (vecScale F c u) (vecScale F c v) := by
  funext x; exact F.left_distrib c (u x) (v x)

private theorem vec_scale_scale (F : FieldData) {n m : Nat} (a b : F.Carrier) (u : Vec F n m) :
    vecScale F a (vecScale F b u) = vecScale F (F.mul a b) u := by
  funext x; exact (F.mul_assoc a b (u x)).symm

private theorem vec_neg_eq_scale (F : FieldData) {n m : Nat} (u : Vec F n m) :
    vecNeg F u = vecScale F (F.neg F.one) u := by
  funext x; simp only [vecNeg, vecScale]; rw [f_neg_mul, F.one_mul]

private theorem vec_sub_self (F : FieldData) {n m : Nat} (u : Vec F n m) :
    vecSub F u u = vecZero F := by
  funext x; exact f_add_right_neg F (u x)

private theorem vec_sub_eq_zero (F : FieldData) {n m : Nat} {u v : Vec F n m}
    (h : vecSub F u v = vecZero F) : u = v := by
  funext x; exact f_sub_eq_zero F (congrFun h x)

/-! ### Section 2: `wordEqAux`, `vecBasis`, `sumFin`, `sumWords`, and `extendLin` -/

private theorem wordEqAux_iff {n m : Nat} (w₁ w₂ : Word n m) :
    ∀ (k : Nat) (hk : k ≤ m),
      wordEqAux w₁ w₂ k hk = true ↔ ∀ t : Fin m, t.val < k → w₁ t = w₂ t
  | 0, _ => by
    constructor
    · intro _ t ht; omega
    · intro _; rfl
  | k + 1, hk => by
    simp only [wordEqAux, Bool.and_eq_true, beq_iff_eq]
    rw [wordEqAux_iff w₁ w₂ k (by omega)]
    constructor
    · rintro ⟨hlast, hprev⟩ t ht
      by_cases htk : t.val < k
      · exact hprev t htk
      · have hteq : t = ⟨k, by omega⟩ := Fin.ext (by show t.val = k; omega)
        rw [hteq]; exact hlast
    · intro h
      exact ⟨h ⟨k, by omega⟩ (Nat.lt_succ_self k), fun t ht => h t (by omega)⟩

private theorem wordEqAux_full_iff {n m : Nat} (w₁ w₂ : Word n m) :
    wordEqAux w₁ w₂ m (Nat.le_refl m) = true ↔ w₁ = w₂ := by
  rw [wordEqAux_iff]
  constructor
  · intro h; funext t; exact h t t.isLt
  · intro h t _; rw [h]

private theorem vecBasis_self (F : FieldData) {n m : Nat} (w : Word n m) :
    vecBasis F w w = F.one := by
  simp only [vecBasis]
  rw [if_pos ((wordEqAux_full_iff w w).mpr rfl)]

private theorem vecBasis_ne (F : FieldData) {n m : Nat} {w w' : Word n m} (hne : w' ≠ w) :
    vecBasis F w w' = F.zero := by
  simp only [vecBasis]
  rw [if_neg (fun h => hne ((wordEqAux_full_iff w' w).mp h))]

private theorem sumFin_vec_eval (F : FieldData) {n m : Nat} :
    ∀ (k : Nat) (f : Fin k → Vec F n m) (w : Word n m),
      sumFin (vecZero F) (vecAdd F) k f w = sumFin F.zero F.add k (fun i => f i w)
  | 0, _, _ => rfl
  | k + 1, f, w => by
    simp only [sumFin, vecAdd]
    rw [sumFin_vec_eval F k (fun i => f i.castSucc) w]

private theorem sumFin_vec_zero (F : FieldData) {n m : Nat} :
    ∀ (k : Nat), sumFin (vecZero F) (vecAdd F) k (fun _ : Fin k => (vecZero F : Vec F n m)) = vecZero F
  | 0 => rfl
  | k + 1 => by
    simp only [sumFin]
    rw [sumFin_vec_zero F k, vec_add_zero]

private theorem sumFin_vec_congr (F : FieldData) {n m : Nat} :
    ∀ (k : Nat) (f g : Fin k → Vec F n m),
      (∀ i, f i = g i) →
      sumFin (vecZero F) (vecAdd F) k f = sumFin (vecZero F) (vecAdd F) k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    simp only [sumFin]
    rw [sumFin_vec_congr F k (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc),
        h (Fin.last k)]

private theorem sumFin_vec_add (F : FieldData) {n m : Nat} :
    ∀ (k : Nat) (f g : Fin k → Vec F n m),
      sumFin (vecZero F) (vecAdd F) k (fun i => vecAdd F (f i) (g i)) =
        vecAdd F (sumFin (vecZero F) (vecAdd F) k f) (sumFin (vecZero F) (vecAdd F) k g)
  | 0, _, _ => by simp only [sumFin, vec_add_zero]
  | k + 1, f, g => by
    simp only [sumFin]
    rw [sumFin_vec_add F k (fun i => f i.castSucc) (fun i => g i.castSucc)]
    funext w; exact f_add_four F _ _ _ _

private theorem sumFin_vec_scale (F : FieldData) {n m : Nat} (c : F.Carrier) :
    ∀ (k : Nat) (f : Fin k → Vec F n m),
      sumFin (vecZero F) (vecAdd F) k (fun i => vecScale F c (f i)) =
        vecScale F c (sumFin (vecZero F) (vecAdd F) k f)
  | 0, _ => by simp only [sumFin, vec_scale_zero]
  | k + 1, f => by
    simp only [sumFin]
    rw [sumFin_vec_scale F c k (fun i => f i.castSucc), vec_scale_add]

private theorem sumFin_vec_comm (F : FieldData) {n m : Nat} :
    ∀ (k₁ k₂ : Nat) (f : Fin k₁ → Fin k₂ → Vec F n m),
      sumFin (vecZero F) (vecAdd F) k₁ (fun i => sumFin (vecZero F) (vecAdd F) k₂ (fun j => f i j)) =
        sumFin (vecZero F) (vecAdd F) k₂ (fun j => sumFin (vecZero F) (vecAdd F) k₁ (fun i => f i j))
  | 0, k₂, _ => by simp only [sumFin]; exact (sumFin_vec_zero F k₂).symm
  | k₁ + 1, k₂, f => by
    simp only [sumFin]
    rw [sumFin_vec_comm F k₁ k₂ (fun i j => f i.castSucc j), ← sumFin_vec_add]

private theorem sumFin_vec_single (F : FieldData) {n m : Nat} :
    ∀ (k : Nat) (f : Fin k → Vec F n m) (i₀ : Fin k),
      (∀ i : Fin k, i ≠ i₀ → f i = vecZero F) →
      sumFin (vecZero F) (vecAdd F) k f = f i₀
  | 0, _, i₀, _ => Fin.elim0 i₀
  | k + 1, f, i₀, h => by
    simp only [sumFin]
    by_cases hlast : i₀ = Fin.last k
    · subst hlast
      have hpre : sumFin (vecZero F) (vecAdd F) k (fun i => f i.castSucc) = vecZero F := by
        rw [sumFin_vec_congr F k (fun i => f i.castSucc) (fun _ => vecZero F)
          (fun i => h i.castSucc (fun heq => by
            have := congrArg Fin.val heq; simp only [Fin.val_castSucc, Fin.val_last] at this; omega))]
        exact sumFin_vec_zero F k
      rw [hpre, vec_zero_add]
    · have hlt : i₀.val < k := by
        have := i₀.isLt
        have hne : i₀.val ≠ k := fun hv => hlast (Fin.ext hv)
        omega
      let j₀ : Fin k := ⟨i₀.val, hlt⟩
      have hj₀ : j₀.castSucc = i₀ := Fin.ext rfl
      have htail : f (Fin.last k) = vecZero F := h (Fin.last k) (fun heq => hlast heq.symm)
      rw [htail, vec_add_zero]
      rw [sumFin_vec_single F k (fun i => f i.castSucc) j₀
        (fun i hne => h i.castSucc (fun heq => hne (Fin.ext (by
          have := congrArg Fin.val heq; simpa [j₀] using this))))]
      rw [hj₀]

private theorem sumFin_vec_eq_zero_of_all_zero (F : FieldData) {n m : Nat} (k : Nat)
    (f : Fin k → Vec F n m) (h : ∀ i, f i = vecZero F) :
    sumFin (vecZero F) (vecAdd F) k f = vecZero F := by
  rw [sumFin_vec_congr F k f (fun _ => vecZero F) h]
  exact sumFin_vec_zero F k

private theorem sumPairsVec_single (F : FieldData) {n m : Nat}
    (f : Fin n → Fin n → Vec F n m) (a₀ b₀ : Fin n)
    (h : ∀ a b, (a ≠ a₀ ∨ b ≠ b₀) → f a b = vecZero F) :
    sumPairsVec F f = f a₀ b₀ := by
  unfold sumPairsVec
  rw [sumFin_vec_single F n _ a₀ (fun a ha =>
    sumFin_vec_eq_zero_of_all_zero F n _ (fun b => h a b (Or.inl ha)))]
  exact sumFin_vec_single F n _ b₀ (fun b hb => h a₀ b (Or.inr hb))

private theorem sumPairsVec_zero (F : FieldData) {n m : Nat}
    (f : Fin n → Fin n → Vec F n m) (h : ∀ a b, f a b = vecZero F) :
    sumPairsVec F f = vecZero F := by
  unfold sumPairsVec
  exact sumFin_vec_eq_zero_of_all_zero F n _ (fun a =>
    sumFin_vec_eq_zero_of_all_zero F n _ (fun b => h a b))

private theorem sumPairsVec_comm4 (F : FieldData) {n m : Nat}
    (f : Fin n → Fin n → Fin n → Fin n → Vec F n m) :
    sumPairsVec F (fun a b => sumPairsVec F (fun c d => f a b c d)) =
      sumPairsVec F (fun c d => sumPairsVec F (fun a b => f a b c d)) := by
  unfold sumPairsVec
  -- Step 1: swap a with c
  have h1 : ∀ a, sumFin (vecZero F) (vecAdd F) n (fun b =>
      sumFin (vecZero F) (vecAdd F) n (fun c =>
        sumFin (vecZero F) (vecAdd F) n (fun d => f a b c d))) =
      sumFin (vecZero F) (vecAdd F) n (fun c =>
        sumFin (vecZero F) (vecAdd F) n (fun d =>
          sumFin (vecZero F) (vecAdd F) n (fun b => f a b c d))) := by
    intro a
    rw [sumFin_vec_comm F n n]
    apply sumFin_vec_congr F n _ _
    intro c
    exact sumFin_vec_comm F n n (fun b d => f a b c d)
  rw [sumFin_vec_congr F n _ _ h1]
  rw [sumFin_vec_comm F n n]
  apply sumFin_vec_congr F n _ _
  intro c
  exact sumFin_vec_comm F n n (fun a d => sumFin (vecZero F) (vecAdd F) n (fun b => f a b c d))

private def wordCons {n m : Nat} (a : Fin n) (tail : Word n m) : Word n (m + 1) :=
  fun t =>
    match t with
    | ⟨0, _⟩ => a
    | ⟨k + 1, hk⟩ => tail ⟨k, by omega⟩

private def wordTail {n m : Nat} (w : Word n (m + 1)) : Word n m :=
  fun t => w ⟨t.val + 1, by omega⟩

private theorem wordCons_head_tail {n m : Nat} (w : Word n (m + 1)) :
    wordCons (w ⟨0, Nat.zero_lt_succ m⟩) (wordTail w) = w := by
  funext t
  match t with
  | ⟨0, _⟩ => rfl
  | ⟨k + 1, _⟩ => rfl

private def sumWords (F : FieldData) (n : Nat) {m' : Nat} :
    (m : Nat) → (Word n m → Vec F n m') → Vec F n m'
  | 0, f => f (fun i => Fin.elim0 i)
  | m + 1, f => sumFin (vecZero F) (vecAdd F) n (fun a => sumWords F n m (fun t => f (wordCons a t)))

private theorem sumWords_zero (F : FieldData) (n : Nat) {m' : Nat} :
    ∀ (m : Nat), sumWords F n (m' := m') m (fun _ => vecZero F) = vecZero F
  | 0 => rfl
  | m + 1 => by
    simp only [sumWords]
    rw [sumFin_vec_congr F n _ (fun _ => vecZero F) (fun _ => sumWords_zero F n m)]
    exact sumFin_vec_zero F n

private theorem sumWords_congr (F : FieldData) (n : Nat) {m' : Nat} :
    ∀ (m : Nat) (f g : Word n m → Vec F n m'),
      (∀ w, f w = g w) → sumWords F n m f = sumWords F n m g
  | 0, _, _, h => h _
  | m + 1, f, g, h => by
    simp only [sumWords]
    exact sumFin_vec_congr F n _ _ (fun a => sumWords_congr F n m _ _ (fun t => h (wordCons a t)))

private theorem sumWords_add (F : FieldData) (n : Nat) {m' : Nat} :
    ∀ (m : Nat) (f g : Word n m → Vec F n m'),
      sumWords F n m (fun w => vecAdd F (f w) (g w)) =
        vecAdd F (sumWords F n m f) (sumWords F n m g)
  | 0, _, _ => rfl
  | m + 1, f, g => by
    simp only [sumWords]
    rw [sumFin_vec_congr F n _ _ (fun a => sumWords_add F n m (fun t => f (wordCons a t)) (fun t => g (wordCons a t)))]
    exact sumFin_vec_add F n _ _

private theorem sumWords_scale (F : FieldData) (n : Nat) {m' : Nat} (c : F.Carrier) :
    ∀ (m : Nat) (f : Word n m → Vec F n m'),
      sumWords F n m (fun w => vecScale F c (f w)) = vecScale F c (sumWords F n m f)
  | 0, _ => rfl
  | m + 1, f => by
    simp only [sumWords]
    rw [sumFin_vec_congr F n _ _ (fun a => sumWords_scale F n c m (fun t => f (wordCons a t)))]
    exact sumFin_vec_scale F c n _

private theorem sumWords_single (F : FieldData) (n : Nat) {m' : Nat} :
    ∀ (m : Nat) (f : Word n m → Vec F n m') (w₀ : Word n m),
      (∀ w, w ≠ w₀ → f w = vecZero F) →
      sumWords F n m f = f w₀
  | 0, f, w₀, _ => by
    have heq : (fun i : Fin 0 => Fin.elim0 i) = w₀ := by funext i; exact Fin.elim0 i
    rw [sumWords, heq]
  | m + 1, f, w₀, h => by
    simp only [sumWords]
    let a₀ := w₀ ⟨0, Nat.zero_lt_succ m⟩
    let t₀ := wordTail w₀
    rw [sumFin_vec_single F n _ a₀ (fun a ha => by
      rw [sumWords_congr F n m _ (fun _ => vecZero F) (fun t => h (wordCons a t) (fun heq => by
        have := congrFun heq ⟨0, Nat.zero_lt_succ m⟩
        exact ha this))]
      exact sumWords_zero F n m)]
    rw [sumWords_single F n m (fun t => f (wordCons a₀ t)) t₀ (fun t ht => h (wordCons a₀ t) (fun heq => by
      apply ht; funext i
      have := congrFun heq ⟨i.val + 1, by omega⟩
      exact this))]
    rw [wordCons_head_tail w₀]

private def extendLin (F : FieldData) {n m m' : Nat}
    (L : Word n m → Vec F n m') (v : Vec F n m) : Vec F n m' :=
  sumWords F n m (fun w => vecScale F (v w) (L w))

private theorem extendLin_zero (F : FieldData) {n m m' : Nat} (L : Word n m → Vec F n m') :
    extendLin F L (vecZero F) = vecZero F := by
  unfold extendLin
  rw [sumWords_congr F n m _ (fun _ => vecZero F) (fun w => by dsimp only [vecZero]; exact vec_zero_scale F (L w))]
  exact sumWords_zero F n m

private theorem extendLin_basis (F : FieldData) {n m m' : Nat}
    (L : Word n m → Vec F n m') (w₀ : Word n m) :
    extendLin F L (vecBasis F w₀) = L w₀ := by
  unfold extendLin
  rw [sumWords_single F n m _ w₀ (fun w hne => by
    rw [vecBasis_ne F hne, vec_zero_scale])]
  rw [vecBasis_self, vec_one_scale]

private theorem extendLin_add (F : FieldData) {n m m' : Nat}
    (L : Word n m → Vec F n m') (u v : Vec F n m) :
    extendLin F L (vecAdd F u v) = vecAdd F (extendLin F L u) (extendLin F L v) := by
  unfold extendLin
  rw [sumWords_congr F n m _ (fun w => vecAdd F (vecScale F (u w) (L w)) (vecScale F (v w) (L w)))
    (fun w => by funext x; exact f_right_distrib F (u w) (v w) (L w x))]
  exact sumWords_add F n m _ _

private theorem extendLin_scale (F : FieldData) {n m m' : Nat}
    (L : Word n m → Vec F n m') (c : F.Carrier) (u : Vec F n m) :
    extendLin F L (vecScale F c u) = vecScale F c (extendLin F L u) := by
  unfold extendLin
  rw [sumWords_congr F n m _ (fun w => vecScale F c (vecScale F (u w) (L w)))
    (fun w => by dsimp only [vecScale]; exact (vec_scale_scale F c (u w) (L w)).symm)]
  exact sumWords_scale F n c m _

private theorem extendLin_sub (F : FieldData) {n m m' : Nat}
    (L : Word n m → Vec F n m') (u v : Vec F n m) :
    extendLin F L (vecSub F u v) = vecSub F (extendLin F L u) (extendLin F L v) := by
  unfold vecSub
  rw [extendLin_add, vec_neg_eq_scale F v, extendLin_scale, ← vec_neg_eq_scale]

private theorem extendLin_sumFin (F : FieldData) {n m m' : Nat}
    (L : Word n m → Vec F n m') :
    ∀ (k : Nat) (f : Fin k → Vec F n m),
      extendLin F L (sumFin (vecZero F) (vecAdd F) k f) =
        sumFin (vecZero F) (vecAdd F) k (fun i => extendLin F L (f i))
  | 0, _ => extendLin_zero F L
  | k + 1, f => by
    simp only [sumFin]
    rw [extendLin_add, extendLin_sumFin F L k (fun i => f i.castSucc)]

private theorem extendLin_sumPairsVec (F : FieldData) {n m m' : Nat}
    (L : Word n m → Vec F n m') (f : Fin n → Fin n → Vec F n m) :
    extendLin F L (sumPairsVec F f) = sumPairsVec F (fun a b => extendLin F L (f a b)) := by
  unfold sumPairsVec
  rw [extendLin_sumFin]
  exact sumFin_vec_congr F n _ _ (fun a => extendLin_sumFin F L n (fun b => f a b))

private theorem extendLin_rewriteAt (F : FieldData) {n m m' : Nat}
    (R : QuadRewrite F n) (L : Word n m → Vec F n m')
    (w : Word n m) (p : Nat) (hp : p + 1 < m) :
    extendLin F L (rewriteAt R w p hp) =
      sumPairsVec F (fun a b =>
        vecScale F (R.coeff (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) a b) (L (replacePair w p hp a b))) := by
  unfold rewriteAt
  rw [extendLin_sumPairsVec]
  unfold sumPairsVec
  apply sumFin_vec_congr F n _ _
  intro a; dsimp only
  apply sumFin_vec_congr F n _ _
  intro b
  rw [extendLin_scale, extendLin_basis]

private theorem extendLin_id_on_normal (F : FieldData) {n m : Nat}
    (R : QuadRewrite F n) (L : Word n m → Vec F n m)
    (hL : ∀ w, IsNormal R w → L w = vecBasis F w)
    (u : Vec F n m) (hu : InNormalSpan R u) :
    extendLin F L u = u := by
  have h1 : extendLin F L u = extendLin F (vecBasis F) u := by
    unfold extendLin
    apply sumWords_congr F n m
    intro w
    by_cases hnorm : IsNormal R w
    · rw [hL w hnorm]
    · rw [hu w hnorm, vec_zero_scale, vec_zero_scale]
  rw [h1]
  funext w₀
  unfold extendLin
  have hsingle : sumWords F n m (fun w => vecScale F (u w) (vecBasis F w)) w₀ =
      (vecScale F (u w₀) (vecBasis F w₀)) w₀ := by
    have hval : ∀ (k : Nat) (f : Word n k → Vec F n m),
        (∀ w, f w w₀ = F.zero) → sumWords F n k f w₀ = F.zero := by
      intro k
      induction k with
      | zero => intro f hf; exact hf _
      | succ k ih =>
        intro f hf
        simp only [sumWords]
        rw [sumFin_vec_eval]
        have hall : ∀ a : Fin n, sumWords F n k (fun t => f (wordCons a t)) w₀ = F.zero :=
          fun a => ih (fun t => f (wordCons a t)) (fun t => hf (wordCons a t))
        clear ih hf
        have hzero : ∀ (r : Nat) (g : Fin r → F.Carrier), (∀ i, g i = F.zero) → sumFin F.zero F.add r g = F.zero := by
          intro r
          induction r with
          | zero => intro _ _; rfl
          | succ r ihr => intro g hg; simp only [sumFin]; rw [ihr (fun i => g i.castSucc) (fun i => hg i.castSucc), hg (Fin.last r), F.zero_add]
        exact hzero n _ hall
    -- Easier: decompose sumWords directly by evaluating at w₀ via vecBasis_ne!
    have heq : sumWords F n m (fun w => vecScale F (u w) (vecBasis F w)) w₀ =
        sumWords F n m (fun w => if wordEqAux w w₀ m (Nat.le_refl m) then vecScale F (u w) (vecBasis F w) else vecZero F) w₀ := by
      have hdiff : sumWords F n m (fun w => vecScale F (u w) (vecBasis F w)) =
          vecAdd F
            (sumWords F n m (fun w => if wordEqAux w w₀ m (Nat.le_refl m) then vecScale F (u w) (vecBasis F w) else vecZero F))
            (sumWords F n m (fun w => if wordEqAux w w₀ m (Nat.le_refl m) then vecZero F else vecScale F (u w) (vecBasis F w))) := by
        rw [← sumWords_add]
        apply sumWords_congr F n m
        intro w
        cases hw : wordEqAux w w₀ m (Nat.le_refl m) with
        | true => simp only [↓reduceIte, vec_add_zero]
        | false => simp only [Bool.false_eq_true, ↓reduceIte, vec_zero_add]
      rw [hdiff]
      simp only [vecAdd]
      have hsecond : sumWords F n m
          (fun w => if wordEqAux w w₀ m (Nat.le_refl m) then vecZero F else vecScale F (u w) (vecBasis F w)) w₀ = F.zero :=
        hval m _ (fun w => by
          cases hw : wordEqAux w w₀ m (Nat.le_refl m) with
          | true => simp only [↓reduceIte]; rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, vecScale]
            have hne : w₀ ≠ w := fun heq => by
              have ht := (wordEqAux_full_iff w w₀).mpr heq.symm
              rw [hw] at ht; cases ht
            rw [vecBasis_ne F hne, f_mul_zero])
      rw [hsecond, f_add_zero]
    rw [heq]
    rw [sumWords_single F n m _ w₀ (fun w hne => by
      rw [if_neg (fun h => hne ((wordEqAux_full_iff w w₀).mp h))])]
    rw [if_pos ((wordEqAux_full_iff w₀ w₀).mpr rfl)]
  rw [hsingle]
  simp only [vecScale]
  rw [vecBasis_self, f_mul_one]

/-! ### Section 3: Base-`n` `wordRank` & Lex Strict Decrease -/

private def wordRankAux {n m : Nat} (w : Word n m) : (k : Nat) → k ≤ m → Nat
  | 0, _ => 0
  | k + 1, hk => wordRankAux w k (by omega) * n + (w ⟨k, by omega⟩).val

private def wordRank {n m : Nat} (w : Word n m) : Nat :=
  wordRankAux w m (Nat.le_refl m)

private theorem wordRankAux_congr {n m : Nat} (w₁ w₂ : Word n m) :
    ∀ (k : Nat) (hk : k ≤ m),
      (∀ t : Fin m, t.val < k → w₁ t = w₂ t) →
      wordRankAux w₁ k hk = wordRankAux w₂ k hk
  | 0, _, _ => rfl
  | k + 1, hk, h => by
    simp only [wordRankAux]
    rw [wordRankAux_congr w₁ w₂ k (by omega) (fun t ht => h t (by omega)),
        h ⟨k, by omega⟩ (Nat.lt_succ_self k)]

private theorem wordRankAux_inj {n m : Nat} (w₁ w₂ : Word n m) :
    ∀ (k : Nat) (hk : k ≤ m),
      wordRankAux w₁ k hk = wordRankAux w₂ k hk →
      ∀ t : Fin m, t.val < k → w₁ t = w₂ t
  | 0, _, _, t, ht => by omega
  | k + 1, hk, heq, t, ht => by
    simp only [wordRankAux] at heq
    have h1 := (w₁ ⟨k, by omega⟩).isLt
    have h2 := (w₂ ⟨k, by omega⟩).isLt
    have hdiv : wordRankAux w₁ k (by omega) = wordRankAux w₂ k (by omega) := by
      have hq1 : (wordRankAux w₁ k (by omega) * n + (w₁ ⟨k, by omega⟩).val) / n = wordRankAux w₁ k (by omega) := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, Nat.add_zero]
      have hq2 : (wordRankAux w₂ k (by omega) * n + (w₂ ⟨k, by omega⟩).val) / n = wordRankAux w₂ k (by omega) := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, Nat.add_zero]
      rw [← hq1, ← hq2, heq]
    have hrem : (w₁ ⟨k, by omega⟩).val = (w₂ ⟨k, by omega⟩).val := by
      rw [hdiv] at heq; omega
    by_cases htk : t.val < k
    · exact wordRankAux_inj w₁ w₂ k (by omega) hdiv t htk
    · have hteq : t = ⟨k, by omega⟩ := Fin.ext (by show t.val = k; omega)
      rw [hteq]; exact Fin.ext hrem

private theorem wordRank_inj {n m : Nat} {w₁ w₂ : Word n m}
    (h : wordRank w₁ = wordRank w₂) : w₁ = w₂ := by
  funext t
  exact wordRankAux_inj w₁ w₂ m (Nat.le_refl m) h t t.isLt

private theorem wordRankAux_lt_lift {n m : Nat} (w₁ w₂ : Word n m)
    (k₀ : Nat) (hk₀ : k₀ ≤ m) (hlt : wordRankAux w₁ k₀ hk₀ < wordRankAux w₂ k₀ hk₀) :
    ∀ (k : Nat) (hk : k ≤ m), k₀ ≤ k → wordRankAux w₁ k hk < wordRankAux w₂ k hk := by
  intro k hk hle
  induction k with
  | zero =>
    have hk0 : k₀ = 0 := by omega
    subst hk0; exact hlt
  | succ k ih =>
    by_cases heq : k₀ = k + 1
    · subst heq; exact hlt
    · have hprev := ih (by omega) (by omega)
      simp only [wordRankAux]
      have hlt1 := (w₁ ⟨k, by omega⟩).isLt
      have hlt2 := (w₂ ⟨k, by omega⟩).isLt
      have hstep : (wordRankAux w₁ k (by omega) + 1) * n ≤ wordRankAux w₂ k (by omega) * n :=
        Nat.mul_le_mul_right n hprev
      rw [Nat.add_mul, Nat.one_mul] at hstep
      omega

private theorem wordRank_replacePair_lt {n m : Nat} (w : Word n m) (p : Nat) (hp : p + 1 < m)
    (a b : Fin n)
    (hlt : a.val < (w ⟨p, by omega⟩).val ∨ (a.val = (w ⟨p, by omega⟩).val ∧ b.val < (w ⟨p + 1, hp⟩).val)) :
    wordRank (replacePair w p hp a b) < wordRank w := by
  let w' := replacePair w p hp a b
  have hpre : wordRankAux w' p (by omega) = wordRankAux w p (by omega) :=
    wordRankAux_congr w' w p (by omega) (fun t ht => by
      simp only [w', replacePair]
      rw [if_neg (by omega), if_neg (by omega)])
  have hp1 : wordRankAux w' (p + 2) (by omega) < wordRankAux w (p + 2) (by omega) := by
    simp only [wordRankAux]
    have hwp : w' ⟨p, by omega⟩ = a := by
      dsimp only [w', replacePair]; rw [if_pos rfl]
    have hwp1 : w' ⟨p + 1, hp⟩ = b := by
      dsimp only [w', replacePair]; rw [if_neg (by omega), if_pos rfl]
    rw [hpre, hwp, hwp1]
    rcases hlt with ha | ⟨ha, hb⟩
    · have hbn := b.isLt
      have hmul : (wordRankAux w p (by omega) * n + a.val + 1) * n ≤
          (wordRankAux w p (by omega) * n + (w ⟨p, by omega⟩).val) * n :=
        Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · rw [ha]; omega
  exact wordRankAux_lt_lift w' w (p + 2) (by omega) hp1 m (Nat.le_refl m) (by omega)

private theorem rewriteAt_eval_ge_zero {F : FieldData} {n m : Nat}
    (R : QuadRewrite F n) (w : Word n m) (p : Nat) (hp : p + 1 < m)
    (hforb : R.allowed (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) = false)
    (w' : Word n m) (hge : wordRank w ≤ wordRank w') :
    rewriteAt R w p hp w' = F.zero := by
  unfold rewriteAt
  have hzero : ∀ a b : Fin n,
      vecScale F (R.coeff (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) a b) (vecBasis F (replacePair w p hp a b)) w' = F.zero := by
    intro a b
    simp only [vecScale]
    by_cases hc : R.coeff (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) a b = F.zero
    · rw [hc, f_zero_mul]
    · have hlt := R.support_lt _ _ a b hforb hc
      have hrlt := wordRank_replacePair_lt w p hp a b hlt
      have hne : w' ≠ replacePair w p hp a b := fun heq => by rw [heq] at hge; omega
      rw [vecBasis_ne F hne, f_mul_zero]
  unfold sumPairsVec
  rw [sumFin_vec_eval]
  have hinner : ∀ a : Fin n,
      sumFin (vecZero F) (vecAdd F) n
        (fun b => vecScale F (R.coeff (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) a b)
          (vecBasis F (replacePair w p hp a b))) w' = F.zero := by
    intro a
    rw [sumFin_vec_eval]
    have hz : ∀ (r : Nat) (g : Fin r → F.Carrier), (∀ i, g i = F.zero) → sumFin F.zero F.add r g = F.zero := by
      intro r; induction r with
      | zero => intro _ _; rfl
      | succ r ihr => intro g hg; simp only [sumFin]; rw [ihr (fun i => g i.castSucc) (fun i => hg i.castSucc), hg (Fin.last r), F.zero_add]
    exact hz n _ (fun b => hzero a b)
  have hz : ∀ (r : Nat) (g : Fin r → F.Carrier), (∀ i, g i = F.zero) → sumFin F.zero F.add r g = F.zero := by
    intro r; induction r with
    | zero => intro _ _; rfl
    | succ r ihr => intro g hg; simp only [sumFin]; rw [ihr (fun i => g i.castSucc) (fun i => hg i.castSucc), hg (Fin.last r), F.zero_add]
  exact hz n _ hinner

/-! ### Section 4: Existence of Reduction to Normal Form & `HasPBWBasis → ConfluentDeg3` -/

private structure BadPos {F : FieldData} {n m : Nat} (R : QuadRewrite F n) (w : Word n m) where
  pos : Nat
  hp : pos + 1 < m
  forb : R.allowed (w ⟨pos, by omega⟩) (w ⟨pos + 1, hp⟩) = false

private def findBadPosAux {F : FieldData} {n m : Nat} (R : QuadRewrite F n) (w : Word n m) :
    (k : Nat) → Option (BadPos R w)
  | 0 => none
  | k + 1 =>
    match findBadPosAux R w k with
    | some r => some r
    | none =>
      if h : k + 1 < m then
        if hb : R.allowed (w ⟨k, by omega⟩) (w ⟨k + 1, h⟩) = false then
          some ⟨k, h, hb⟩
        else none
      else none

private def findFirstBad {F : FieldData} {n m : Nat} (R : QuadRewrite F n) (w : Word n m) :
    Option (BadPos R w) :=
  findBadPosAux R w m

private theorem findBadPosAux_none {F : FieldData} {n m : Nat} (R : QuadRewrite F n) (w : Word n m) :
    ∀ (k : Nat), findBadPosAux R w k = none →
      ∀ (p : Nat) (hp : p + 1 < m), p < k → R.allowed (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) = true
  | 0, _, _, _, hpk => by omega
  | k + 1, hnone, p, hp, hpk => by
    simp only [findBadPosAux] at hnone
    cases hrec : findBadPosAux R w k with
    | some r => rw [hrec] at hnone; cases hnone
    | none =>
      rw [hrec] at hnone
      by_cases hlt : p < k
      · exact findBadPosAux_none R w k hrec p hp hlt
      · have hpeq : p = k := by omega
        subst hpeq
        rw [dif_pos hp] at hnone
        cases ha : R.allowed (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) with
        | true => rfl
        | false => rw [dif_pos ha] at hnone; cases hnone

private theorem findBadPosAux_some_min {F : FieldData} {n m : Nat} (R : QuadRewrite F n) (w : Word n m) :
    ∀ (k : Nat) (r : BadPos R w),
      findBadPosAux R w k = some r →
      ∀ (q : Nat) (hq : q + 1 < m), R.allowed (w ⟨q, by omega⟩) (w ⟨q + 1, hq⟩) = false →
        r.pos ≤ q
  | 0, _, h, _, _, _ => by simp [findBadPosAux] at h
  | k + 1, r, hsome, q, hq, hforb => by
    simp only [findBadPosAux] at hsome
    cases hrec : findBadPosAux R w k with
    | some r' =>
      rw [hrec] at hsome
      injection hsome with hrr
      subst hrr
      exact findBadPosAux_some_min R w k r' hrec q hq hforb
    | none =>
      rw [hrec] at hsome
      by_cases hkm : k + 1 < m
      · rw [dif_pos hkm] at hsome
        by_cases hkb : R.allowed (w ⟨k, by omega⟩) (w ⟨k + 1, hkm⟩) = false
        · rw [dif_pos hkb] at hsome
          injection hsome with hrr
          subst hrr
          by_cases hqk : q < k
          · have ht := findBadPosAux_none R w k hrec q hq hqk
            rw [ht] at hforb; cases hforb
          · dsimp only; omega
        · rw [dif_neg hkb] at hsome; cases hsome
      · rw [dif_neg hkm] at hsome; cases hsome

private theorem findFirstBad_none_iff {F : FieldData} {n m : Nat} (R : QuadRewrite F n) (w : Word n m) :
    findFirstBad R w = none ↔ IsNormal R w := by
  constructor
  · intro h p hp
    exact findBadPosAux_none R w m h p hp (by omega)
  · intro hnorm
    cases hf : findFirstBad R w with
    | none => rfl
    | some r =>
      have ht := hnorm r.pos r.hp
      have hfb := r.forb
      rw [ht] at hfb; cases hfb

private def maxWordProp {n : Nat} : (m : Nat) → (Word n m → Nat) → Nat
  | 0, f => f (fun i => Fin.elim0 i)
  | m + 1, f => sumFin 0 max n (fun a => maxWordProp m (fun t => f (wordCons a t)))

private theorem sumFin_max_ge :
    ∀ (k : Nat) (f : Fin k → Nat) (i : Fin k), f i ≤ sumFin 0 max k f
  | 0, _, i => Fin.elim0 i
  | k + 1, f, i => by
    simp only [sumFin]
    by_cases hlast : i = Fin.last k
    · subst hlast; exact Nat.le_max_right _ _
    · have hlt : i.val < k := by have := i.isLt; have : i.val ≠ k := fun hv => hlast (Fin.ext hv); omega
      have hprev := sumFin_max_ge k (fun j => f j.castSucc) ⟨i.val, hlt⟩
      have heq : (⟨i.val, hlt⟩ : Fin k).castSucc = i := Fin.ext rfl
      rw [heq] at hprev
      exact Nat.le_trans hprev (Nat.le_max_left _ _)

private theorem sumFin_max_le :
    ∀ (k : Nat) (f : Fin k → Nat) (B : Nat), (∀ i, f i ≤ B) → sumFin 0 max k f ≤ B
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, f, B, h => by
    simp only [sumFin]
    exact Nat.max_le.mpr ⟨sumFin_max_le k (fun j => f j.castSucc) B (fun j => h j.castSucc), h (Fin.last k)⟩

private theorem sumFin_max_attained :
    ∀ (k : Nat) (f : Fin k → Nat),
      0 < sumFin 0 max k f → ∃ i : Fin k, f i = sumFin 0 max k f
  | 0, _, h => by simp [sumFin] at h
  | k + 1, f, h => by
    simp only [sumFin] at h ⊢
    by_cases hle : sumFin 0 max k (fun j => f j.castSucc) ≤ f (Fin.last k)
    · refine ⟨Fin.last k, ?_⟩
      rw [Nat.max_eq_right hle]
    · have hgt : f (Fin.last k) < sumFin 0 max k (fun j => f j.castSucc) := by omega
      have hpos : 0 < sumFin 0 max k (fun j => f j.castSucc) := by omega
      obtain ⟨j, hj⟩ := sumFin_max_attained k (fun j => f j.castSucc) hpos
      refine ⟨j.castSucc, ?_⟩
      rw [Nat.max_eq_left (by omega), hj]

private theorem maxWordProp_ge {n : Nat} :
    ∀ (m : Nat) (f : Word n m → Nat) (w : Word n m), f w ≤ maxWordProp m f
  | 0, f, w => by
    have heq : (fun i : Fin 0 => Fin.elim0 i) = w := by funext i; exact Fin.elim0 i
    rw [maxWordProp, heq]; exact Nat.le_refl _
  | m + 1, f, w => by
    simp only [maxWordProp]
    have h1 := maxWordProp_ge m (fun t => f (wordCons (w ⟨0, Nat.zero_lt_succ m⟩) t)) (wordTail w)
    rw [wordCons_head_tail w] at h1
    exact Nat.le_trans h1 (sumFin_max_ge n (fun a => maxWordProp m (fun t => f (wordCons a t))) (w ⟨0, Nat.zero_lt_succ m⟩))

private theorem maxWordProp_le {n : Nat} :
    ∀ (m : Nat) (f : Word n m → Nat) (B : Nat), (∀ w, f w ≤ B) → maxWordProp m f ≤ B
  | 0, _, _, h => h _
  | m + 1, f, B, h => by
    simp only [maxWordProp]
    exact sumFin_max_le n _ B (fun a => maxWordProp_le m _ B (fun t => h (wordCons a t)))

private theorem maxWordProp_attained {n : Nat} :
    ∀ (m : Nat) (f : Word n m → Nat), 0 < maxWordProp m f → ∃ w : Word n m, f w = maxWordProp m f
  | 0, f, _ => ⟨fun i => Fin.elim0 i, rfl⟩
  | m + 1, f, h => by
    simp only [maxWordProp] at h ⊢
    obtain ⟨a, ha⟩ := sumFin_max_attained n _ h
    have hpos : 0 < maxWordProp m (fun t => f (wordCons a t)) := by rw [ha]; exact h
    obtain ⟨t, ht⟩ := maxWordProp_attained m _ hpos
    exact ⟨wordCons a t, ht.trans ha⟩

private theorem exists_reducesTo_normal {F : FieldData} {n m : Nat} (R : QuadRewrite F n) :
    ∀ v : Vec F n m, ∃ u : Vec F n m, InNormalSpan R u ∧ ReducesTo R v u := by
  let badScore (v : Vec F n m) (w : Word n m) : Nat :=
    @ite _ (v w ≠ F.zero ∧ ¬ IsNormal R w) (Classical.propDecidable _) (wordRank w + 1) 0
  have hscore_pos : ∀ v w, badScore v w = wordRank w + 1 ↔ (v w ≠ F.zero ∧ ¬ IsNormal R w) := by
    intro v w
    dsimp only [badScore]
    by_cases h : v w ≠ F.zero ∧ ¬ IsNormal R w
    · rw [if_pos h]; exact iff_of_true rfl h
    · rw [if_neg h]
      constructor
      · intro h1; omega
      · intro h1; exact absurd h1 h
  have hscore_zero : ∀ v w, ¬ (v w ≠ F.zero ∧ ¬ IsNormal R w) → badScore v w = 0 := by
    intro v w h
    dsimp only [badScore]
    rw [if_neg h]
  have hmain : ∀ (K : Nat) (v : Vec F n m), maxWordProp m (badScore v) ≤ K →
      ∃ u : Vec F n m, InNormalSpan R u ∧ ReducesTo R v u := by
    intro K
    induction K with
    | zero =>
      intro v hv
      refine ⟨v, fun w hnn => ?_, ReducesTo.refl v⟩
      apply Classical.byContradiction
      intro hne
      have hge := maxWordProp_ge m (badScore v) w
      rw [(hscore_pos v w).mpr ⟨hne, hnn⟩] at hge
      omega
    | succ K ih =>
      intro v hv
      by_cases hleK : maxWordProp m (badScore v) ≤ K
      · exact ih v hleK
      · have heqM : maxWordProp m (badScore v) = K + 1 := by omega
        obtain ⟨w, hw⟩ := maxWordProp_attained m (badScore v) (by omega)
        rw [heqM] at hw
        have hbad : v w ≠ F.zero ∧ ¬ IsNormal R w := by
          apply Classical.byContradiction
          intro hnb
          rw [hscore_zero v w hnb] at hw
          omega
        have hrw : wordRank w = K := by
          have := (hscore_pos v w).mpr hbad
          omega
        cases hf : findFirstBad R w with
        | none => exact False.elim (hbad.2 ((findFirstBad_none_iff R w).mp hf))
        | some r =>
          rcases r with ⟨p, hp, hforb⟩
          let v' := vecSub F v (vecScale F (v w) (relVec R w p hp))
          have hstep : OneStepRed R v v' := ⟨w, p, hp, hbad.1, hforb, rfl⟩
          have hv'_le : maxWordProp m (badScore v') ≤ K := by
            apply maxWordProp_le
            intro w'
            by_cases hlt : wordRank w' < K
            · dsimp only [badScore]
              split <;> omega
            · have hge : wordRank w ≤ wordRank w' := by omega
              have hrew0 : rewriteAt R w p hp w' = F.zero :=
                rewriteAt_eval_ge_zero R w p hp hforb w' hge
              by_cases heqw : w' = w
              · subst heqw
                have hv'w : v' w' = F.zero := by
                  simp only [v', vecSub, vecAdd, vecNeg, vecScale, relVec, hrew0,
                    vecBasis_self, f_neg_zero, f_add_zero, f_mul_one, f_add_right_neg]
                rw [hscore_zero v' w' (fun h => h.1 hv'w)]
                exact Nat.zero_le K
              · have hgt : K < wordRank w' := by
                  have hne_r : wordRank w' ≠ wordRank w := fun hr => heqw (wordRank_inj hr)
                  omega
                have hv'eq : v' w' = v w' := by
                  simp only [v', vecSub, vecAdd, vecNeg, vecScale, relVec, hrew0,
                    vecBasis_ne F heqw, f_neg_zero, f_add_zero, f_mul_zero, f_neg_zero, f_add_zero]
                have hnb : ¬ (v' w' ≠ F.zero ∧ ¬ IsNormal R w') := by
                  rintro ⟨hne', hnn'⟩
                  rw [hv'eq] at hne'
                  have hge' := maxWordProp_ge m (badScore v) w'
                  rw [(hscore_pos v w').mpr ⟨hne', hnn'⟩] at hge'
                  omega
                rw [hscore_zero v' w' hnb]
                exact Nat.zero_le K
          obtain ⟨u, hu_norm, hred⟩ := ih v' hv'_le
          exact ⟨u, hu_norm, ReducesTo.step hstep hred⟩
  intro v
  exact hmain (maxWordProp m (badScore v)) v (Nat.le_refl _)

private theorem inQuadIdeal_sub_of_oneStepRed {F : FieldData} {n m : Nat} (R : QuadRewrite F n)
    {v v' : Vec F n m} (h : OneStepRed R v v') :
    InQuadIdeal R (vecSub F v v') := by
  rcases h with ⟨w, p, hp, _, hforb, rfl⟩
  have heq : vecSub F v (vecSub F v (vecScale F (v w) (relVec R w p hp))) =
      vecScale F (v w) (relVec R w p hp) := by
    funext x
    simp only [vecSub, vecAdd, vecNeg, vecScale]
    rw [f_neg_add, f_neg_neg, ← F.add_assoc, f_add_right_neg, F.zero_add]
  rw [heq]
  exact InQuadIdeal.scale (v w) (InQuadIdeal.gen w p hp hforb)

private theorem inQuadIdeal_sub_of_reducesTo {F : FieldData} {n m : Nat} (R : QuadRewrite F n)
    {v u : Vec F n m} (h : ReducesTo R v u) :
    InQuadIdeal R (vecSub F v u) := by
  induction h with
  | refl v =>
    rw [vec_sub_self]
    exact InQuadIdeal.zero
  | @step u₁ v₁ w₁ hstep _ ih =>
    have h1 := inQuadIdeal_sub_of_oneStepRed R hstep
    have heq : vecSub F u₁ w₁ = vecAdd F (vecSub F u₁ v₁) (vecSub F v₁ w₁) := by
      funext x
      simp only [vecSub, vecAdd, vecNeg]
      rw [F.add_assoc, ← F.add_assoc (F.neg (v₁ x)) (v₁ x), F.add_left_neg, F.zero_add]
    rw [heq]
    exact InQuadIdeal.add h1 ih

private theorem word3_0 {n : Nat} (i j k : Fin n) (h : 0 < 3) : word3 i j k ⟨0, h⟩ = i := rfl
private theorem word3_1 {n : Nat} (i j k : Fin n) (h : 1 < 3) : word3 i j k ⟨1, h⟩ = j := rfl
private theorem word3_2 {n : Nat} (i j k : Fin n) (h : 2 < 3) : word3 i j k ⟨2, h⟩ = k := rfl

private theorem part1_mpr {F : FieldData} {n : Nat} (R : QuadRewrite F n)
    (hpbw : HasPBWBasis R) : ConfluentDeg3 R := by
  intro i j k hij hjk
  obtain ⟨u₁, hu₁_norm, hu₁_red⟩ := exists_reducesTo_normal R (rewriteAt R (word3 i j k) 0 (by omega))
  obtain ⟨u₂, hu₂_norm, hu₂_red⟩ := exists_reducesTo_normal R (rewriteAt R (word3 i j k) 1 (by omega))
  have h1 : InQuadIdeal R (vecSub F (vecBasis F (word3 i j k)) u₁) := by
    have ha : InQuadIdeal R (relVec R (word3 i j k) 0 (by omega)) :=
      InQuadIdeal.gen (word3 i j k) 0 (by omega) (by rw [word3_0, word3_1]; exact hij)
    have hb := inQuadIdeal_sub_of_reducesTo R hu₁_red
    have heq : vecSub F (vecBasis F (word3 i j k)) u₁ =
        vecAdd F (relVec R (word3 i j k) 0 (by omega)) (vecSub F (rewriteAt R (word3 i j k) 0 (by omega)) u₁) := by
      funext x; simp only [vecSub, vecAdd, vecNeg, relVec]
      rw [F.add_assoc, ← F.add_assoc (F.neg _) _, F.add_left_neg, F.zero_add]
    rw [heq]; exact InQuadIdeal.add ha hb
  have h2 : InQuadIdeal R (vecSub F (vecBasis F (word3 i j k)) u₂) := by
    have ha : InQuadIdeal R (relVec R (word3 i j k) 1 (by omega)) :=
      InQuadIdeal.gen (word3 i j k) 1 (by omega) (by rw [word3_1, word3_2]; exact hjk)
    have hb := inQuadIdeal_sub_of_reducesTo R hu₂_red
    have heq : vecSub F (vecBasis F (word3 i j k)) u₂ =
        vecAdd F (relVec R (word3 i j k) 1 (by omega)) (vecSub F (rewriteAt R (word3 i j k) 1 (by omega)) u₂) := by
      funext x; simp only [vecSub, vecAdd, vecNeg, relVec]
      rw [F.add_assoc, ← F.add_assoc (F.neg _) _, F.add_left_neg, F.zero_add]
    rw [heq]; exact InQuadIdeal.add ha hb
  have hdiff_ideal : InQuadIdeal R (vecSub F u₁ u₂) := by
    have heq : vecSub F u₁ u₂ =
        vecAdd F (vecScale F (F.neg F.one) (vecSub F (vecBasis F (word3 i j k)) u₁))
          (vecSub F (vecBasis F (word3 i j k)) u₂) := by
      funext x; simp only [vecSub, vecAdd, vecNeg, vecScale]
      rw [f_neg_mul, F.one_mul, f_neg_add, f_neg_neg, F.add_comm (F.neg _) (u₁ x),
          F.add_assoc, ← F.add_assoc (F.neg _) _, F.add_left_neg, F.zero_add]
    rw [heq]
    exact InQuadIdeal.add (InQuadIdeal.scale (F.neg F.one) h1) h2
  have hdiff_norm : InNormalSpan R (vecSub F u₁ u₂) := by
    intro w hnn
    simp only [vecSub, vecAdd, vecNeg]
    rw [hu₁_norm w hnn, hu₂_norm w hnn, f_neg_zero, F.zero_add]
  have hzero := (hpbw 3).2 (vecSub F u₁ u₂) hdiff_norm hdiff_ideal
  have heq : u₁ = u₂ := vec_sub_eq_zero F hzero
  subst heq
  exact ⟨u₁, hu₁_norm, hu₁_red, hu₂_red⟩

/-! ### Section 5: Bergman's Diamond Lemma (`ConfluentDeg3 → HasPBWBasis`) -/

private noncomputable def nf {F : FieldData} {n m : Nat} (R : QuadRewrite F n) (w : Word n m) : Vec F n m :=
  letI := Classical.propDecidable
  match findFirstBad R w with
  | none => vecBasis F w
  | some ⟨p, hp, hforb⟩ =>
    sumPairsVec F (fun a b =>
      if hc : R.coeff (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) a b = F.zero then
        vecZero F
      else
        vecScale F (R.coeff (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) a b)
          (nf R (replacePair w p hp a b)))
termination_by wordRank w
decreasing_by exact wordRank_replacePair_lt w p hp a b (R.support_lt _ _ a b hforb hc)

private theorem nf_normal {F : FieldData} {n m : Nat} (R : QuadRewrite F n)
    (w : Word n m) (hnorm : IsNormal R w) :
    nf R w = vecBasis F w := by
  rw [nf, (findFirstBad_none_iff R w).mpr hnorm]

private theorem nf_firstBad {F : FieldData} {n m : Nat} (R : QuadRewrite F n)
    (w : Word n m) (p : Nat) (hp : p + 1 < m)
    (hforb : R.allowed (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) = false)
    (hfirst : findFirstBad R w = some ⟨p, hp, hforb⟩) :
    nf R w = extendLin F (nf R) (rewriteAt R w p hp) := by
  rw [extendLin_rewriteAt]
  rw [nf, hfirst]
  dsimp only
  unfold sumPairsVec
  apply sumFin_vec_congr F n _ _
  intro a; dsimp only
  apply sumFin_vec_congr F n _ _
  intro b
  by_cases hc : R.coeff (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) a b = F.zero
  · rw [dif_pos hc, hc, vec_zero_scale]
  · rw [dif_neg hc]

private theorem replacePair_comm {n m : Nat} (w : Word n m)
    (p q : Nat) (hp : p + 1 < m) (hq : q + 1 < m) (hdisj : p + 2 ≤ q) (a b c d : Fin n) :
    replacePair (replacePair w p hp a b) q hq c d =
      replacePair (replacePair w q hq c d) p hp a b := by
  funext t
  simp only [replacePair]
  by_cases h1 : t.val = p
  · rw [if_neg (by omega), if_neg (by omega), if_pos h1, if_pos h1]
  · by_cases h2 : t.val = p + 1
    · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_pos h2, if_neg h1, if_pos h2]
    · by_cases h3 : t.val = q
      · rw [if_pos h3, if_neg h1, if_neg h2, if_pos h3]
      · by_cases h4 : t.val = q + 1
        · rw [if_neg h3, if_pos h4, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
        · rw [if_neg h3, if_neg h4, if_neg h1, if_neg h2, if_neg h1, if_neg h2, if_neg h3, if_neg h4]

private def embed3 {n m : Nat} (w : Word n m) (p : Nat) (_hp2 : p + 2 < m) (t : Word n 3) : Word n m :=
  fun k =>
    if k.val = p then t ⟨0, by omega⟩
    else if k.val = p + 1 then t ⟨1, by omega⟩
    else if k.val = p + 2 then t ⟨2, by omega⟩
    else w k

private theorem embed3_replacePair0 {n m : Nat} (w : Word n m) (p : Nat) (hp2 : p + 2 < m)
    (t : Word n 3) (a b : Fin n) :
    embed3 w p hp2 (replacePair t 0 (by omega) a b) =
      replacePair (embed3 w p hp2 t) p (by omega) a b := by
  funext k
  dsimp only [embed3, replacePair]
  by_cases h0 : k.val = p
  · rw [if_pos h0, if_pos rfl, if_pos h0]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : k.val = p + 1
    · rw [if_pos h1, if_neg (by omega), if_pos rfl, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : k.val = p + 2
      · rw [if_pos h2, if_neg (by omega), if_neg (by omega), if_neg h0, if_neg h1, if_pos h2]
      · rw [if_neg h2, if_neg h0, if_neg h1, if_neg h2]

private theorem embed3_replacePair1 {n m : Nat} (w : Word n m) (p : Nat) (hp2 : p + 2 < m)
    (t : Word n 3) (a b : Fin n) :
    embed3 w p hp2 (replacePair t 1 (by omega) a b) =
      replacePair (embed3 w p hp2 t) (p + 1) (by omega) a b := by
  funext k
  dsimp only [embed3, replacePair]
  by_cases h0 : k.val = p
  · rw [if_pos h0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h0]
  · rw [if_neg h0]
    by_cases h1 : k.val = p + 1
    · rw [if_pos h1, if_pos rfl, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : k.val = p + 2
      · rw [if_pos h2, if_neg (by omega), if_pos rfl, if_pos h2]
      · rw [if_neg h2, if_neg h2, if_neg h0, if_neg h1, if_neg h2]

private theorem embed3_word3_self {n m : Nat} (w : Word n m) (p : Nat) (hp2 : p + 2 < m) :
    embed3 w p hp2 (word3 (w ⟨p, by omega⟩) (w ⟨p + 1, by omega⟩) (w ⟨p + 2, hp2⟩)) = w := by
  funext k
  simp only [embed3, word3]
  by_cases h0 : k.val = p
  · rw [if_pos h0]; exact congrArg w (Fin.ext h0.symm)
  · rw [if_neg h0]
    by_cases h1 : k.val = p + 1
    · rw [if_pos h1]; exact congrArg w (Fin.ext h1.symm)
    · rw [if_neg h1]
      by_cases h2 : k.val = p + 2
      · rw [if_pos h2]; exact congrArg w (Fin.ext h2.symm)
      · rw [if_neg h2]

private theorem wordRank_embed3_lt {n m : Nat} (w : Word n m) (p : Nat) (hp2 : p + 2 < m)
    (t₁ t₂ : Word n 3) (hlt : wordRank t₁ < wordRank t₂) :
    wordRank (embed3 w p hp2 t₁) < wordRank (embed3 w p hp2 t₂) := by
  let w₁ := embed3 w p hp2 t₁
  let w₂ := embed3 w p hp2 t₂
  have hpre : wordRankAux w₁ p (by omega) = wordRankAux w₂ p (by omega) :=
    wordRankAux_congr w₁ w₂ p (by omega) (fun k hk => by
      simp only [w₁, w₂, embed3]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega)])
  have hp3 : wordRankAux w₁ (p + 3) (by omega) < wordRankAux w₂ (p + 3) (by omega) := by
    simp only [wordRankAux]
    have h10 : w₁ ⟨p, by omega⟩ = t₁ ⟨0, by omega⟩ := by dsimp only [w₁, embed3]; rw [if_pos rfl]
    have h11 : w₁ ⟨p + 1, by omega⟩ = t₁ ⟨1, by omega⟩ := by
      dsimp only [w₁, embed3]; rw [if_neg (by omega), if_pos rfl]
    have h12 : w₁ ⟨p + 2, hp2⟩ = t₁ ⟨2, by omega⟩ := by
      dsimp only [w₁, embed3]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    have h20 : w₂ ⟨p, by omega⟩ = t₂ ⟨0, by omega⟩ := by dsimp only [w₂, embed3]; rw [if_pos rfl]
    have h21 : w₂ ⟨p + 1, by omega⟩ = t₂ ⟨1, by omega⟩ := by
      dsimp only [w₂, embed3]; rw [if_neg (by omega), if_pos rfl]
    have h22 : w₂ ⟨p + 2, hp2⟩ = t₂ ⟨2, by omega⟩ := by
      dsimp only [w₂, embed3]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    rw [hpre, h10, h11, h12, h20, h21, h22]
    simp only [wordRank, wordRankAux, Nat.zero_mul, Nat.zero_add] at hlt
    have hEq : ∀ (R a b c : Nat), ((R * n + a) * n + b) * n + c =
        R * (n * n * n) + ((a * n + b) * n + c) := by
      intro R a b c
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [hEq, hEq]
    omega
  exact wordRankAux_lt_lift w₁ w₂ (p + 3) (by omega) hp3 m (Nat.le_refl m) (by omega)

private theorem nf_invariant {F : FieldData} {n m : Nat} (R : QuadRewrite F n)
    (hconf : ConfluentDeg3 R) :
    ∀ (K : Nat) (w : Word n m), wordRank w ≤ K →
      ∀ (q : Nat) (hq : q + 1 < m),
        R.allowed (w ⟨q, by omega⟩) (w ⟨q + 1, hq⟩) = false →
        nf R w = extendLin F (nf R) (rewriteAt R w q hq) := by
  intro K
  induction K using Nat.strongRecOn with
  | ind K ih =>
    intro w hle q hq hforb_q
    cases hf : findFirstBad R w with
    | none =>
      have hnorm := (findFirstBad_none_iff R w).mp hf
      have ht := hnorm q hq
      rw [ht] at hforb_q; cases hforb_q
    | some r =>
      rcases r with ⟨p, hp, hforb_p⟩
      have hp_le_q : p ≤ q := findBadPosAux_some_min R w m ⟨p, hp, hforb_p⟩ hf q hq hforb_q
      rw [nf_firstBad R w p hp hforb_p hf]
      by_cases hpq : q = p
      · subst hpq; rfl
      · by_cases hdisj : p + 2 ≤ q
        · -- Disjoint positions p and q
          rw [extendLin_rewriteAt, extendLin_rewriteAt]
          have h1 : sumPairsVec F (fun a b =>
              vecScale F (R.coeff (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) a b)
                (nf R (replacePair w p hp a b))) =
              sumPairsVec F (fun a b =>
                sumPairsVec F (fun c d =>
                  vecScale F (F.mul (R.coeff (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) a b)
                                    (R.coeff (w ⟨q, by omega⟩) (w ⟨q + 1, hq⟩) c d))
                    (nf R (replacePair (replacePair w p hp a b) q hq c d)))) := by
            unfold sumPairsVec
            apply sumFin_vec_congr F n _ _
            intro a; dsimp only
            apply sumFin_vec_congr F n _ _
            intro b
            by_cases hc : R.coeff (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) a b = F.zero
            · rw [hc, vec_zero_scale]
              symm
              exact sumFin_vec_eq_zero_of_all_zero F n _ (fun c =>
                sumFin_vec_eq_zero_of_all_zero F n _ (fun d => by rw [f_zero_mul, vec_zero_scale]))
            · have hlt := wordRank_replacePair_lt w p hp a b (R.support_lt _ _ a b hforb_p hc)
              have hq1 : replacePair w p hp a b ⟨q, by omega⟩ = w ⟨q, by omega⟩ := by
                simp only [replacePair]; rw [if_neg (by omega), if_neg (by omega)]
              have hq2 : replacePair w p hp a b ⟨q + 1, hq⟩ = w ⟨q + 1, hq⟩ := by
                simp only [replacePair]; rw [if_neg (by omega), if_neg (by omega)]
              have hforb_q' : R.allowed (replacePair w p hp a b ⟨q, by omega⟩)
                  (replacePair w p hp a b ⟨q + 1, hq⟩) = false := by
                rw [hq1, hq2]; exact hforb_q
              rw [ih (wordRank (replacePair w p hp a b)) (by omega) _ (Nat.le_refl _) q hq hforb_q']
              rw [extendLin_rewriteAt, hq1, hq2]
              unfold sumPairsVec
              rw [← sumFin_vec_scale]
              apply sumFin_vec_congr F n _ _
              intro c; dsimp only
              rw [← sumFin_vec_scale]
              apply sumFin_vec_congr F n _ _
              intro d
              rw [vec_scale_scale]
          have h2 : sumPairsVec F (fun c d =>
              vecScale F (R.coeff (w ⟨q, by omega⟩) (w ⟨q + 1, hq⟩) c d)
                (nf R (replacePair w q hq c d))) =
              sumPairsVec F (fun c d =>
                sumPairsVec F (fun a b =>
                  vecScale F (F.mul (R.coeff (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) a b)
                                    (R.coeff (w ⟨q, by omega⟩) (w ⟨q + 1, hq⟩) c d))
                    (nf R (replacePair (replacePair w p hp a b) q hq c d)))) := by
            unfold sumPairsVec
            apply sumFin_vec_congr F n _ _
            intro c; dsimp only
            apply sumFin_vec_congr F n _ _
            intro d
            by_cases hc : R.coeff (w ⟨q, by omega⟩) (w ⟨q + 1, hq⟩) c d = F.zero
            · rw [hc, vec_zero_scale]
              symm
              exact sumFin_vec_eq_zero_of_all_zero F n _ (fun a =>
                sumFin_vec_eq_zero_of_all_zero F n _ (fun b => by rw [f_mul_zero, vec_zero_scale]))
            · have hlt := wordRank_replacePair_lt w q hq c d (R.support_lt _ _ c d hforb_q hc)
              have hp1 : replacePair w q hq c d ⟨p, by omega⟩ = w ⟨p, by omega⟩ := by
                simp only [replacePair]; rw [if_neg (by omega), if_neg (by omega)]
              have hp2 : replacePair w q hq c d ⟨p + 1, hp⟩ = w ⟨p + 1, hp⟩ := by
                simp only [replacePair]; rw [if_neg (by omega), if_neg (by omega)]
              have hforb_p' : R.allowed (replacePair w q hq c d ⟨p, by omega⟩)
                  (replacePair w q hq c d ⟨p + 1, hp⟩) = false := by
                rw [hp1, hp2]; exact hforb_p
              rw [ih (wordRank (replacePair w q hq c d)) (by omega) _ (Nat.le_refl _) p hp hforb_p']
              rw [extendLin_rewriteAt, hp1, hp2]
              unfold sumPairsVec
              rw [← sumFin_vec_scale]
              apply sumFin_vec_congr F n _ _
              intro a; dsimp only
              rw [← sumFin_vec_scale]
              apply sumFin_vec_congr F n _ _
              intro b
              rw [vec_scale_scale, F.mul_comm, replacePair_comm w p q hp hq hdisj a b c d]
          rw [h1, h2, sumPairsVec_comm4]
        · -- Overlap case: q = p + 1
          have hqp1 : q = p + 1 := by omega
          subst hqp1
          have hp2 : p + 2 < m := hq
          let i := w ⟨p, by omega⟩
          let j := w ⟨p + 1, hp⟩
          let k := w ⟨p + 2, hp2⟩
          obtain ⟨u, _, hred0, hred1⟩ := hconf i j k hforb_p hforb_q
          let embL : Word n 3 → Vec F n m := fun t => nf R (embed3 w p hp2 t)
          have hstep_inv : ∀ (v₁ v₂ : Vec F n 3),
              (∀ t : Word n 3, wordRank (word3 i j k) ≤ wordRank t → v₁ t = F.zero) →
              OneStepRed R v₁ v₂ →
              (∀ t : Word n 3, wordRank (word3 i j k) ≤ wordRank t → v₂ t = F.zero) ∧
              extendLin F embL v₁ = extendLin F embL v₂ := by
            intro v₁ v₂ hsupp ⟨t, rpos, hrpos, htne, hrforb, hv2⟩
            have htrank : wordRank t < wordRank (word3 i j k) := by
              apply Classical.byContradiction
              intro hge
              exact htne (hsupp t (by omega))
            have hsupp2 : ∀ t' : Word n 3, wordRank (word3 i j k) ≤ wordRank t' → v₂ t' = F.zero := by
              intro t' ht'ge
              rw [hv2]
              simp only [vecSub, vecAdd, vecNeg, vecScale, relVec]
              have h1 : v₁ t' = F.zero := hsupp t' ht'ge
              have hne : t' ≠ t := fun heq => by rw [heq] at ht'ge; omega
              have hrew0 := rewriteAt_eval_ge_zero R t rpos hrpos hrforb t' (by omega)
              rw [h1, vecBasis_ne F hne, hrew0, f_neg_zero, f_add_zero, f_mul_zero, f_neg_zero, f_add_zero]
            refine ⟨hsupp2, ?_⟩
            rw [hv2, extendLin_sub, extendLin_scale]
            have hrel0 : extendLin F embL (relVec R t rpos hrpos) = vecZero F := by
              unfold relVec
              rw [extendLin_sub, extendLin_basis]
              have hrlt_m : wordRank (embed3 w p hp2 t) < wordRank w := by
                have := wordRank_embed3_lt w p hp2 t (word3 i j k) htrank
                rw [embed3_word3_self w p hp2] at this
                exact this
              have hr_cases : rpos = 0 ∨ rpos = 1 := by omega
              rcases hr_cases with rfl | rfl
              · have he0 : embed3 w p hp2 t ⟨p, by omega⟩ = t ⟨0, by omega⟩ := by dsimp only [embed3]; rw [if_pos rfl]
                have he1 : embed3 w p hp2 t ⟨p + 1, hp⟩ = t ⟨1, by omega⟩ := by
                  dsimp only [embed3]; rw [if_neg (by omega), if_pos rfl]
                have hforb_e : R.allowed (embed3 w p hp2 t ⟨p, by omega⟩)
                    (embed3 w p hp2 t ⟨p + 1, hp⟩) = false := by rw [he0, he1]; exact hrforb
                have hinv := ih (wordRank (embed3 w p hp2 t)) (by omega) _ (Nat.le_refl _) p hp hforb_e
                have hrw : extendLin F embL (rewriteAt R t 0 hrpos) =
                    extendLin F (nf R) (rewriteAt R (embed3 w p hp2 t) p hp) := by
                  rw [extendLin_rewriteAt, extendLin_rewriteAt, he0, he1]
                  unfold sumPairsVec
                  apply sumFin_vec_congr F n _ _
                  intro a
                  apply sumFin_vec_congr F n _ _
                  intro b
                  simp only [embL, embed3_replacePair0]
                rw [hrw, ← hinv, vec_sub_self]
              · have he1 : embed3 w p hp2 t ⟨p + 1, hp⟩ = t ⟨1, by omega⟩ := by
                  dsimp only [embed3]; rw [if_neg (by omega), if_pos rfl]
                have he2 : embed3 w p hp2 t ⟨p + 2, hp2⟩ = t ⟨2, by omega⟩ := by
                  dsimp only [embed3]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
                have hforb_e : R.allowed (embed3 w p hp2 t ⟨p + 1, hp⟩)
                    (embed3 w p hp2 t ⟨p + 2, hp2⟩) = false := by rw [he1, he2]; exact hrforb
                have hinv := ih (wordRank (embed3 w p hp2 t)) (by omega) _ (Nat.le_refl _) (p + 1) hp2 hforb_e
                have hrw : extendLin F embL (rewriteAt R t 1 hrpos) =
                    extendLin F (nf R) (rewriteAt R (embed3 w p hp2 t) (p + 1) hp2) := by
                  rw [extendLin_rewriteAt, extendLin_rewriteAt, he1, he2]
                  unfold sumPairsVec
                  apply sumFin_vec_congr F n _ _
                  intro a
                  apply sumFin_vec_congr F n _ _
                  intro b
                  simp only [embL, embed3_replacePair1]
                rw [hrw, ← hinv, vec_sub_self]
            rw [hrel0, vec_scale_zero]
            funext x; simp only [vecSub, vecAdd, vecNeg, vecZero, f_neg_zero, f_add_zero]
          have hred_inv : ∀ (v₁ v₂ : Vec F n 3),
              ReducesTo R v₁ v₂ →
              (∀ t : Word n 3, wordRank (word3 i j k) ≤ wordRank t → v₁ t = F.zero) →
              extendLin F embL v₁ = extendLin F embL v₂ := by
            intro v₁ v₂ hred
            induction hred with
            | refl _ => intro _; rfl
            | step hst _ ihr =>
              intro hsupp
              obtain ⟨hsupp2, heq⟩ := hstep_inv _ _ hsupp hst
              exact heq.trans (ihr hsupp2)
          have hsupp0 : ∀ t, wordRank (word3 i j k) ≤ wordRank t →
              rewriteAt R (word3 i j k) 0 (by omega) t = F.zero :=
            fun t ht => rewriteAt_eval_ge_zero R (word3 i j k) 0 (by omega)
              (by rw [word3_0, word3_1]; exact hforb_p) t ht
          have hsupp1 : ∀ t, wordRank (word3 i j k) ≤ wordRank t →
              rewriteAt R (word3 i j k) 1 (by omega) t = F.zero :=
            fun t ht => rewriteAt_eval_ge_zero R (word3 i j k) 1 (by omega)
              (by rw [word3_1, word3_2]; exact hforb_q) t ht
          have heq0 := hred_inv _ _ hred0 hsupp0
          have heq1 := hred_inv _ _ hred1 hsupp1
          have hmatch0 : extendLin F embL (rewriteAt R (word3 i j k) 0 (by omega)) =
              extendLin F (nf R) (rewriteAt R w p hp) := by
            rw [extendLin_rewriteAt, extendLin_rewriteAt]
            unfold sumPairsVec
            apply sumFin_vec_congr F n _ _
            intro a; dsimp only
            apply sumFin_vec_congr F n _ _
            intro b
            rw [word3_0, word3_1]
            dsimp only [embL]
            rw [embed3_replacePair0, embed3_word3_self]
          have hmatch1 : extendLin F embL (rewriteAt R (word3 i j k) 1 (by omega)) =
              extendLin F (nf R) (rewriteAt R w (p + 1) hp2) := by
            rw [extendLin_rewriteAt, extendLin_rewriteAt]
            unfold sumPairsVec
            apply sumFin_vec_congr F n _ _
            intro a; dsimp only
            apply sumFin_vec_congr F n _ _
            intro b
            rw [word3_1, word3_2]
            dsimp only [embL]
            rw [embed3_replacePair1, embed3_word3_self]
          rw [← hmatch0, ← hmatch1, heq0, heq1]

private theorem part1_mp {F : FieldData} {n : Nat} (R : QuadRewrite F n)
    (hconf : ConfluentDeg3 R) : HasPBWBasis R := by
  intro m
  refine ⟨fun v => ?_, fun u hu_norm hu_ideal => ?_⟩
  · obtain ⟨u, hu_norm, hred⟩ := exists_reducesTo_normal R v
    exact ⟨u, hu_norm, inQuadIdeal_sub_of_reducesTo R hred⟩
  · have hvanish : ∀ v : Vec F n m, InQuadIdeal R v → extendLin F (nf R) v = vecZero F := by
      intro v hv
      induction hv with
      | zero => exact extendLin_zero F (nf R)
      | gen w q hq hforb =>
        unfold relVec
        rw [extendLin_sub, extendLin_basis, ← nf_invariant R hconf (wordRank w) w (Nat.le_refl _) q hq hforb,
            vec_sub_self]
      | add _ _ ih1 ih2 =>
        rw [extendLin_add, ih1, ih2, vec_add_zero]
      | scale c _ ih =>
        rw [extendLin_scale, ih, vec_scale_zero]
    have h1 := extendLin_id_on_normal F R (nf R) (nf_normal R) u hu_norm
    rw [← h1]
    exact hvanish u hu_ideal

private theorem part1_pbw_diamond (F : FieldData) (n : Nat) (R : QuadRewrite F n) :
    ConfluentDeg3 R ↔ HasPBWBasis R :=
  ⟨part1_mp R, part1_mpr R⟩

/-! ### Section 6: Part 2 — Graded-Commutative PBW Theorem -/

private theorem gradedSign_ne_zero (F : FieldData) (p1 p2 : Bool) :
    gradedSign F p1 p2 ≠ F.zero := by
  unfold gradedSign
  cases p1 <;> cases p2
  · exact F.zero_ne_one.symm
  · exact F.zero_ne_one.symm
  · exact F.zero_ne_one.symm
  · exact f_neg_one_ne_zero F

private theorem rewriteAt_gc_swap (F : FieldData) {n m : Nat}
    (parity : Fin n → Bool) (extraForb : Fin n → Fin n → Bool)
    (w : Word n m) (p : Nat) (hp : p + 1 < m)
    (hgt : (w ⟨p + 1, hp⟩).val < (w ⟨p, by omega⟩).val)
    (hex : extraForb (w ⟨p + 1, hp⟩) (w ⟨p, by omega⟩) = false) :
    rewriteAt (gradedCommMonomialRewrite F parity extraForb) w p hp =
      vecScale F (gradedSign F (parity (w ⟨p, by omega⟩)) (parity (w ⟨p + 1, hp⟩)))
        (vecBasis F (replacePair w p hp (w ⟨p + 1, hp⟩) (w ⟨p, by omega⟩))) := by
  unfold rewriteAt
  rw [sumPairsVec_single F _ (w ⟨p + 1, hp⟩) (w ⟨p, by omega⟩) (fun a b hne => by
    simp only [gradedCommMonomialRewrite, hgt, ↓reduceIte]
    have hnot : ¬ (a = w ⟨p + 1, hp⟩ ∧ b = w ⟨p, by omega⟩ ∧ extraForb (w ⟨p + 1, hp⟩) (w ⟨p, by omega⟩) = false) := by
      rintro ⟨rfl, rfl, _⟩; rcases hne with h1 | h2
      · exact h1 rfl
      · exact h2 rfl
    rw [if_neg hnot, vec_zero_scale])]
  simp only [gradedCommMonomialRewrite, hgt, hex, and_self, ↓reduceIte]

private theorem rewriteAt_gc_zero (F : FieldData) {n m : Nat}
    (parity : Fin n → Bool) (extraForb : Fin n → Fin n → Bool)
    (w : Word n m) (p : Nat) (hp : p + 1 < m)
    (hcond : ¬ ((w ⟨p + 1, hp⟩).val < (w ⟨p, by omega⟩).val ∧
                extraForb (w ⟨p + 1, hp⟩) (w ⟨p, by omega⟩) = false)) :
    rewriteAt (gradedCommMonomialRewrite F parity extraForb) w p hp = vecZero F := by
  unfold rewriteAt
  apply sumPairsVec_zero
  intro a b
  simp only [gradedCommMonomialRewrite]
  by_cases hgt : (w ⟨p + 1, hp⟩).val < (w ⟨p, by omega⟩).val
  · rw [if_pos hgt]
    have hex : extraForb (w ⟨p + 1, hp⟩) (w ⟨p, by omega⟩) ≠ false := fun h => hcond ⟨hgt, h⟩
    rw [if_neg (fun h => hex h.2.2), vec_zero_scale]
  · rw [if_neg hgt, vec_zero_scale]

private theorem oneStepRed_scale_basis {F : FieldData} {n m : Nat} (R : QuadRewrite F n)
    (c : F.Carrier) (hc : c ≠ F.zero) (w : Word n m) (p : Nat) (hp : p + 1 < m)
    (hforb : R.allowed (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) = false) :
    OneStepRed R (vecScale F c (vecBasis F w)) (vecScale F c (rewriteAt R w p hp)) := by
  refine ⟨w, p, hp, ?_, hforb, ?_⟩
  · simp only [vecScale]; rw [vecBasis_self, f_mul_one]; exact hc
  · funext x
    simp only [vecSub, vecAdd, vecNeg, vecScale, relVec]
    rw [vecBasis_self, f_mul_one, F.left_distrib, f_mul_neg, f_neg_add, f_neg_neg,
        ← F.add_assoc, f_add_right_neg, F.zero_add]

private theorem reducesTo_zero_of_step {F : FieldData} {n m : Nat} (R : QuadRewrite F n)
    (c : F.Carrier) (hc : c ≠ F.zero) (w : Word n m) (p : Nat) (hp : p + 1 < m)
    (hforb : R.allowed (w ⟨p, by omega⟩) (w ⟨p + 1, hp⟩) = false)
    (hrew : rewriteAt R w p hp = vecZero F) :
    ReducesTo R (vecScale F c (vecBasis F w)) (vecZero F) := by
  have h1 := oneStepRed_scale_basis R c hc w p hp hforb
  rw [hrew, vec_scale_zero] at h1
  exact ReducesTo.step h1 (ReducesTo.refl _)

private theorem inNormalSpan_zero {F : FieldData} {n m : Nat} (R : QuadRewrite F n) :
    InNormalSpan R (vecZero F : Vec F n m) := fun _ _ => rfl

private theorem inNormalSpan_scale_basis {F : FieldData} {n m : Nat} (R : QuadRewrite F n)
    (c : F.Carrier) (w : Word n m) (hnorm : IsNormal R w) :
    InNormalSpan R (vecScale F c (vecBasis F w)) := by
  intro w' hnn
  have hne : w' ≠ w := fun h => hnn (h ▸ hnorm)
  simp only [vecScale]; rw [vecBasis_ne F hne, f_mul_zero]

private theorem word3_replace0 {n : Nat} (i j k a b : Fin n) :
    replacePair (word3 i j k) 0 (by omega) a b = word3 a b k := by
  funext t
  match t with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨_ + 3, h⟩ => omega

private theorem word3_replace1 {n : Nat} (i j k a b : Fin n) :
    replacePair (word3 i j k) 1 (by omega) a b = word3 i a b := by
  funext t
  match t with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨_ + 3, h⟩ => omega

private theorem gc_rew0_swap (F : FieldData) {n : Nat}
    (parity : Fin n → Bool) (extraForb : Fin n → Fin n → Bool)
    (i j k : Fin n) (hji : j.val < i.val) (hex : extraForb j i = false) :
    rewriteAt (gradedCommMonomialRewrite F parity extraForb) (word3 i j k) 0 (by omega) =
      vecScale F (gradedSign F (parity i) (parity j)) (vecBasis F (word3 j i k)) := by
  have h := rewriteAt_gc_swap F parity extraForb (word3 i j k) 0 (by omega)
    (by rw [word3_0, word3_1]; exact hji) (by rw [word3_0, word3_1]; exact hex)
  rw [word3_0, word3_1, word3_replace0] at h
  exact h

private theorem gc_rew1_swap (F : FieldData) {n : Nat}
    (parity : Fin n → Bool) (extraForb : Fin n → Fin n → Bool)
    (i j k : Fin n) (hkj : k.val < j.val) (hex : extraForb k j = false) :
    rewriteAt (gradedCommMonomialRewrite F parity extraForb) (word3 i j k) 1 (by omega) =
      vecScale F (gradedSign F (parity j) (parity k)) (vecBasis F (word3 i k j)) := by
  have h := rewriteAt_gc_swap F parity extraForb (word3 i j k) 1 (by omega)
    (by rw [word3_1, word3_2]; exact hkj) (by rw [word3_1, word3_2]; exact hex)
  rw [word3_1, word3_2, word3_replace1] at h
  exact h

private theorem gc_rew0_zero (F : FieldData) {n : Nat}
    (parity : Fin n → Bool) (extraForb : Fin n → Fin n → Bool)
    (i j k : Fin n) (hcond : ¬ (j.val < i.val ∧ extraForb j i = false)) :
    rewriteAt (gradedCommMonomialRewrite F parity extraForb) (word3 i j k) 0 (by omega) = vecZero F :=
  rewriteAt_gc_zero F parity extraForb (word3 i j k) 0 (by omega) (by rw [word3_0, word3_1]; exact hcond)

private theorem gc_rew1_zero (F : FieldData) {n : Nat}
    (parity : Fin n → Bool) (extraForb : Fin n → Fin n → Bool)
    (i j k : Fin n) (hcond : ¬ (k.val < j.val ∧ extraForb k j = false)) :
    rewriteAt (gradedCommMonomialRewrite F parity extraForb) (word3 i j k) 1 (by omega) = vecZero F :=
  rewriteAt_gc_zero F parity extraForb (word3 i j k) 1 (by omega) (by rw [word3_1, word3_2]; exact hcond)

private theorem gc_step0_swap (F : FieldData) {n : Nat}
    (parity : Fin n → Bool) (extraForb : Fin n → Fin n → Bool)
    (c : F.Carrier) (hc : c ≠ F.zero) (i j k : Fin n)
    (hji : j.val < i.val) (hex : extraForb j i = false) :
    OneStepRed (gradedCommMonomialRewrite F parity extraForb)
      (vecScale F c (vecBasis F (word3 i j k)))
      (vecScale F (F.mul c (gradedSign F (parity i) (parity j))) (vecBasis F (word3 j i k))) := by
  have hforb : (gradedCommMonomialRewrite F parity extraForb).allowed i j = false := by
    simp only [gradedCommMonomialRewrite]; rw [if_neg (by omega), if_neg (by omega)]
  have hst := oneStepRed_scale_basis (gradedCommMonomialRewrite F parity extraForb) c hc (word3 i j k) 0 (by omega)
    (by rw [word3_0, word3_1]; exact hforb)
  rw [gc_rew0_swap F parity extraForb i j k hji hex, vec_scale_scale] at hst
  exact hst

private theorem gc_step1_swap (F : FieldData) {n : Nat}
    (parity : Fin n → Bool) (extraForb : Fin n → Fin n → Bool)
    (c : F.Carrier) (hc : c ≠ F.zero) (i j k : Fin n)
    (hkj : k.val < j.val) (hex : extraForb k j = false) :
    OneStepRed (gradedCommMonomialRewrite F parity extraForb)
      (vecScale F c (vecBasis F (word3 i j k)))
      (vecScale F (F.mul c (gradedSign F (parity j) (parity k))) (vecBasis F (word3 i k j))) := by
  have hforb : (gradedCommMonomialRewrite F parity extraForb).allowed j k = false := by
    simp only [gradedCommMonomialRewrite]; rw [if_neg (by omega), if_neg (by omega)]
  have hst := oneStepRed_scale_basis (gradedCommMonomialRewrite F parity extraForb) c hc (word3 i j k) 1 (by omega)
    (by rw [word3_1, word3_2]; exact hforb)
  rw [gc_rew1_swap F parity extraForb i j k hkj hex, vec_scale_scale] at hst
  exact hst

private theorem gc_red0_zero (F : FieldData) {n : Nat}
    (parity : Fin n → Bool) (extraForb : Fin n → Fin n → Bool)
    (c : F.Carrier) (hc : c ≠ F.zero) (i j k : Fin n)
    (hforb : (gradedCommMonomialRewrite F parity extraForb).allowed i j = false)
    (hcond : ¬ (j.val < i.val ∧ extraForb j i = false)) :
    ReducesTo (gradedCommMonomialRewrite F parity extraForb)
      (vecScale F c (vecBasis F (word3 i j k))) (vecZero F) :=
  reducesTo_zero_of_step (gradedCommMonomialRewrite F parity extraForb) c hc (word3 i j k) 0 (by omega)
    (by rw [word3_0, word3_1]; exact hforb) (gc_rew0_zero F parity extraForb i j k hcond)

private theorem gc_red1_zero (F : FieldData) {n : Nat}
    (parity : Fin n → Bool) (extraForb : Fin n → Fin n → Bool)
    (c : F.Carrier) (hc : c ≠ F.zero) (i j k : Fin n)
    (hforb : (gradedCommMonomialRewrite F parity extraForb).allowed j k = false)
    (hcond : ¬ (k.val < j.val ∧ extraForb k j = false)) :
    ReducesTo (gradedCommMonomialRewrite F parity extraForb)
      (vecScale F c (vecBasis F (word3 i j k))) (vecZero F) :=
  reducesTo_zero_of_step (gradedCommMonomialRewrite F parity extraForb) c hc (word3 i j k) 1 (by omega)
    (by rw [word3_1, word3_2]; exact hforb) (gc_rew1_zero F parity extraForb i j k hcond)

private theorem gc_confluentDeg3 (F : FieldData) (n : Nat)
    (parity : Fin n → Bool) (extraForb : Fin n → Fin n → Bool)
    (hclosed : IsIntervalClosed extraForb) :
    ConfluentDeg3 (gradedCommMonomialRewrite F parity extraForb) := by
  let R := gradedCommMonomialRewrite F parity extraForb
  let s (a b : Fin n) := gradedSign F (parity a) (parity b)
  have hs_ne : ∀ a b, s a b ≠ F.zero := fun a b => gradedSign_ne_zero F (parity a) (parity b)
  have hforb_gt : ∀ a b : Fin n, b.val < a.val → R.allowed a b = false := by
    intro a b hba
    simp only [R, gradedCommMonomialRewrite]
    rw [if_neg (by omega), if_neg (by omega)]
  have hforb_ex : ∀ a b : Fin n, a.val < b.val → extraForb a b = true → R.allowed a b = false := by
    intro a b hab hex
    simp only [R, gradedCommMonomialRewrite, hab, hex, ↓reduceIte, Bool.not_true]
  intro i j k hij hjk
  by_cases hji : j.val < i.val
  · by_cases hkj : k.val < j.val
    · -- Case 1: i > j > k
      have hki : k.val < i.val := by omega
      by_cases hex_ji : extraForb j i = false
      · have hL0 := gc_rew0_swap F parity extraForb i j k hji hex_ji
        by_cases hex_ki : extraForb k i = false
        · by_cases hex_kj : extraForb k j = false
          · have hR0 := gc_rew1_swap F parity extraForb i j k hkj hex_kj
            have hL1 := gc_step1_swap F parity extraForb (s i j) (hs_ne i j) j i k hki hex_ki
            have hL2 := gc_step0_swap F parity extraForb (F.mul (s i j) (s i k))
              (f_mul_ne_zero F (hs_ne i j) (hs_ne i k)) j k i hkj hex_kj
            have hR1 := gc_step0_swap F parity extraForb (s j k) (hs_ne j k) i k j hki hex_ki
            have hR2 := gc_step1_swap F parity extraForb (F.mul (s j k) (s i k))
              (f_mul_ne_zero F (hs_ne j k) (hs_ne i k)) k i j hji hex_ji
            have hsign_eq : F.mul (F.mul (s j k) (s i k)) (s i j) =
                F.mul (F.mul (s i j) (s i k)) (s j k) := by
              rw [F.mul_comm (s j k) (s i k), F.mul_assoc, F.mul_comm (s j k) (s i j),
                  ← F.mul_assoc, F.mul_comm (s i k) (s i j)]
            rw [hsign_eq] at hR2
            have hnorm : IsNormal R (word3 k j i) := by
              intro p hp
              have hcases : p = 0 ∨ p = 1 := by omega
              rcases hcases with rfl | rfl
              · rw [word3_0, word3_1]
                simp only [R, gradedCommMonomialRewrite, hkj, hex_kj, ↓reduceIte, Bool.not_false]
              · rw [word3_1, word3_2]
                simp only [R, gradedCommMonomialRewrite, hji, hex_ji, ↓reduceIte, Bool.not_false]
            exact ⟨_, inNormalSpan_scale_basis R _ _ hnorm,
              hL0 ▸ ReducesTo.step hL1 (ReducesTo.step hL2 (ReducesTo.refl _)),
              hR0 ▸ ReducesTo.step hR1 (ReducesTo.step hR2 (ReducesTo.refl _))⟩
          · have hR0 := gc_rew1_zero F parity extraForb i j k (fun h => hex_kj h.2)
            have hL1 := gc_step1_swap F parity extraForb (s i j) (hs_ne i j) j i k hki hex_ki
            have hL2 := gc_red0_zero F parity extraForb (F.mul (s i j) (s i k))
              (f_mul_ne_zero F (hs_ne i j) (hs_ne i k)) j k i (hforb_gt j k hkj) (fun h => hex_kj h.2)
            exact ⟨vecZero F, inNormalSpan_zero R,
              hL0 ▸ ReducesTo.step hL1 hL2, hR0 ▸ ReducesTo.refl _⟩
        · have hL1 := gc_red1_zero F parity extraForb (s i j) (hs_ne i j) j i k
            (hforb_gt i k hki) (fun h => hex_ki h.2)
          by_cases hex_kj : extraForb k j = false
          · have hR0 := gc_rew1_swap F parity extraForb i j k hkj hex_kj
            have hR1 := gc_red0_zero F parity extraForb (s j k) (hs_ne j k) i k j
              (hforb_gt i k hki) (fun h => hex_ki h.2)
            exact ⟨vecZero F, inNormalSpan_zero R, hL0 ▸ hL1, hR0 ▸ hR1⟩
          · have hR0 := gc_rew1_zero F parity extraForb i j k (fun h => hex_kj h.2)
            exact ⟨vecZero F, inNormalSpan_zero R, hL0 ▸ hL1, hR0 ▸ ReducesTo.refl _⟩
      · have hL0 := gc_rew0_zero F parity extraForb i j k (fun h => hex_ji h.2)
        by_cases hex_kj : extraForb k j = false
        · have hR0 := gc_rew1_swap F parity extraForb i j k hkj hex_kj
          by_cases hex_ki : extraForb k i = false
          · have hR1 := gc_step0_swap F parity extraForb (s j k) (hs_ne j k) i k j hki hex_ki
            have hR2 := gc_red1_zero F parity extraForb (F.mul (s j k) (s i k))
              (f_mul_ne_zero F (hs_ne j k) (hs_ne i k)) k i j (hforb_gt i j hji) (fun h => hex_ji h.2)
            exact ⟨vecZero F, inNormalSpan_zero R, hL0 ▸ ReducesTo.refl _, hR0 ▸ ReducesTo.step hR1 hR2⟩
          · have hR1 := gc_red0_zero F parity extraForb (s j k) (hs_ne j k) i k j
              (hforb_gt i k hki) (fun h => hex_ki h.2)
            exact ⟨vecZero F, inNormalSpan_zero R, hL0 ▸ ReducesTo.refl _, hR0 ▸ hR1⟩
        · have hR0 := gc_rew1_zero F parity extraForb i j k (fun h => hex_kj h.2)
          exact ⟨vecZero F, inNormalSpan_zero R, hL0 ▸ ReducesTo.refl _, hR0 ▸ ReducesTo.refl _⟩
    · -- Case 2: i > j and j ≤ k (right is immediately 0)
      have hR0 := gc_rew1_zero F parity extraForb i j k (fun h => hkj h.1)
      by_cases hex_ji : extraForb j i = false
      · have hL0 := gc_rew0_swap F parity extraForb i j k hji hex_ji
        by_cases hki : k.val < i.val
        · by_cases hex_ki : extraForb k i = false
          · have hL1 := gc_step1_swap F parity extraForb (s i j) (hs_ne i j) j i k hki hex_ki
            have hL2 := gc_red0_zero F parity extraForb (F.mul (s i j) (s i k))
              (f_mul_ne_zero F (hs_ne i j) (hs_ne i k)) j k i hjk (fun h => hkj h.1)
            exact ⟨vecZero F, inNormalSpan_zero R, hL0 ▸ ReducesTo.step hL1 hL2, hR0 ▸ ReducesTo.refl _⟩
          · have hL1 := gc_red1_zero F parity extraForb (s i j) (hs_ne i j) j i k
              (hforb_gt i k hki) (fun h => hex_ki h.2)
            exact ⟨vecZero F, inNormalSpan_zero R, hL0 ▸ hL1, hR0 ▸ ReducesTo.refl _⟩
        · by_cases hik_eq : i.val = k.val
          · have hik : i = k := Fin.ext hik_eq
            subst hik
            simp only [gradedCommMonomialRewrite, hji, hex_ji, ↓reduceIte, Bool.not_false] at hjk
            cases hjk
          · have hik : i.val < k.val := by omega
            have hj_lt_k : j.val < k.val := by omega
            have hex_jk : extraForb j k = true := by
              simp only [gradedCommMonomialRewrite, hj_lt_k, ↓reduceIte] at hjk
              cases h : extraForb j k with
              | true => rfl
              | false => rw [h] at hjk; cases hjk
            have hex_ik : extraForb i k = true := by
              rcases hclosed j i k hji hik hex_jk with h1 | h2
              · rw [hex_ji] at h1; cases h1
              · exact h2
            have hL1 := gc_red1_zero F parity extraForb (s i j) (hs_ne i j) j i k
              (hforb_ex i k hik hex_ik) (fun h => by omega)
            exact ⟨vecZero F, inNormalSpan_zero R, hL0 ▸ hL1, hR0 ▸ ReducesTo.refl _⟩
      · have hL0 := gc_rew0_zero F parity extraForb i j k (fun h => hex_ji h.2)
        exact ⟨vecZero F, inNormalSpan_zero R, hL0 ▸ ReducesTo.refl _, hR0 ▸ ReducesTo.refl _⟩
  · -- Case 3: i ≤ j (left is immediately 0)
    have hL0 := gc_rew0_zero F parity extraForb i j k (fun h => hji h.1)
    by_cases hkj : k.val < j.val
    · by_cases hex_kj : extraForb k j = false
      · have hR0 := gc_rew1_swap F parity extraForb i j k hkj hex_kj
        by_cases hki : k.val < i.val
        · by_cases hex_ki : extraForb k i = false
          · have hR1 := gc_step0_swap F parity extraForb (s j k) (hs_ne j k) i k j hki hex_ki
            have hR2 := gc_red1_zero F parity extraForb (F.mul (s j k) (s i k))
              (f_mul_ne_zero F (hs_ne j k) (hs_ne i k)) k i j hij (fun h => hji h.1)
            exact ⟨vecZero F, inNormalSpan_zero R, hL0 ▸ ReducesTo.refl _, hR0 ▸ ReducesTo.step hR1 hR2⟩
          · have hR1 := gc_red0_zero F parity extraForb (s j k) (hs_ne j k) i k j
              (hforb_gt i k hki) (fun h => hex_ki h.2)
            exact ⟨vecZero F, inNormalSpan_zero R, hL0 ▸ ReducesTo.refl _, hR0 ▸ hR1⟩
        · by_cases hik_eq : i.val = k.val
          · have hik : i = k := Fin.ext hik_eq
            subst hik
            simp only [gradedCommMonomialRewrite, hkj, hex_kj, ↓reduceIte, Bool.not_false] at hij
            cases hij
          · have hik : i.val < k.val := by omega
            have hij_lt : i.val < j.val := by omega
            have hex_ij : extraForb i j = true := by
              simp only [gradedCommMonomialRewrite, hij_lt, ↓reduceIte] at hij
              cases h : extraForb i j with
              | true => rfl
              | false => rw [h] at hij; cases hij
            have hex_ik : extraForb i k = true := by
              rcases hclosed i k j hik hkj hex_ij with h1 | h2
              · exact h1
              · rw [hex_kj] at h2; cases h2
            have hR1 := gc_red0_zero F parity extraForb (s j k) (hs_ne j k) i k j
              (hforb_ex i k hik hex_ik) (fun h => by omega)
            exact ⟨vecZero F, inNormalSpan_zero R, hL0 ▸ ReducesTo.refl _, hR0 ▸ hR1⟩
      · have hR0 := gc_rew1_zero F parity extraForb i j k (fun h => hex_kj h.2)
        exact ⟨vecZero F, inNormalSpan_zero R, hL0 ▸ ReducesTo.refl _, hR0 ▸ ReducesTo.refl _⟩
    · have hR0 := gc_rew1_zero F parity extraForb i j k (fun h => hkj h.1)
      exact ⟨vecZero F, inNormalSpan_zero R, hL0 ▸ ReducesTo.refl _, hR0 ▸ ReducesTo.refl _⟩

private theorem part2_graded_comm_pbw (F : FieldData) (n : Nat)
    (parity : Fin n → Bool) (extraForb : Fin n → Fin n → Bool)
    (hclosed : IsIntervalClosed extraForb) :
    ConfluentDeg3 (gradedCommMonomialRewrite F parity extraForb) ∧
    HasPBWBasis (gradedCommMonomialRewrite F parity extraForb) := by
  have hc := gc_confluentDeg3 F n parity extraForb hclosed
  exact ⟨hc, part1_mp _ hc⟩

/-! ### Section 7: Part 3 — Graded-Commutative Odd-Square Obstruction -/

private theorem part3_odd_square_obstruction (F : FieldData) :
    ¬ HasPBWBasis (nonPBWGradedRewrite F) := by
  intro hpbw
  let R := nonPBWGradedRewrite F
  let f0 : Fin 3 := ⟨0, by omega⟩
  let f1 : Fin 3 := ⟨1, by omega⟩
  let f2 : Fin 3 := ⟨2, by omega⟩
  let w112 := word3 f1 f1 f2
  let w102 := word3 f1 f0 f2
  let w012 := word3 f0 f1 f2
  let w002 := word3 f0 f0 f2
  -- 1. relVec R w112 0 = δ(w112)
  have hrel1 : relVec R w112 0 (by omega) = vecBasis F w112 := by
    have hrew : rewriteAt R w112 0 (by omega) = vecZero F := by
      unfold rewriteAt
      apply sumPairsVec_zero
      intro a b
      simp only [R, nonPBWGradedRewrite, w112, word3, f1]
      rw [if_neg (by omega), if_neg (by intro h; omega), vec_zero_scale]
    unfold relVec; rw [hrew]
    funext x; simp only [vecSub, vecAdd, vecNeg, vecZero, f_neg_zero, f_add_zero]
  -- 2. relVec R w112 1 = δ(w112) - δ(w102)
  have hrel2 : relVec R w112 1 (by omega) = vecSub F (vecBasis F w112) (vecBasis F w102) := by
    have hrew : rewriteAt R w112 1 (by omega) = vecBasis F w102 := by
      unfold rewriteAt
      rw [sumPairsVec_single F _ f0 f2 (fun a b hne => by
        dsimp only [w112]
        rw [word3_1, word3_2]
        dsimp only [R, nonPBWGradedRewrite, f1, f2]
        rw [if_neg (by omega)]
        have hnot : ¬ (1 = 1 ∧ 2 = 2 ∧ a.val = 0 ∧ b.val = 2) := by
          rintro ⟨_, _, ha, hb⟩
          have ha' : a = f0 := Fin.ext ha
          have hb' : b = f2 := Fin.ext hb
          rcases hne with h1 | h2
          · exact h1 ha'
          · exact h2 hb'
        rw [if_neg hnot, vec_zero_scale])]
      dsimp only [w112]
      rw [word3_1, word3_2, word3_replace1]
      dsimp only [R, nonPBWGradedRewrite, f0, f1, f2]
      rw [if_neg (by omega), if_pos ⟨rfl, rfl, rfl, rfl⟩, vec_one_scale]
    unfold relVec; rw [hrew]
  -- 3. relVec R w102 0 = δ(w102) - δ(w012)
  have hrel3 : relVec R w102 0 (by omega) = vecSub F (vecBasis F w102) (vecBasis F w012) := by
    have hrew : rewriteAt R w102 0 (by omega) = vecBasis F w012 := by
      unfold rewriteAt
      rw [sumPairsVec_single F _ f0 f1 (fun a b hne => by
        dsimp only [w102]
        rw [word3_0, word3_1]
        dsimp only [R, nonPBWGradedRewrite]
        rw [if_pos (by dsimp only [f0, f1]; omega)]
        have hnot1 : ¬ (a = f0 ∧ b = f1) := by
          rintro ⟨rfl, rfl⟩; rcases hne with h1 | h2
          · exact h1 rfl
          · exact h2 rfl
        rw [if_neg hnot1, if_neg (by dsimp only [f0, f1]; intro h; omega), vec_zero_scale])]
      dsimp only [w102]
      rw [word3_0, word3_1, word3_replace0]
      dsimp only [R, nonPBWGradedRewrite]
      rw [if_pos (by dsimp only [f0, f1]; omega), if_pos ⟨rfl, rfl⟩,
          if_neg (by dsimp only [f0, f1]; intro h; omega), vec_one_scale]
    unfold relVec; rw [hrew]
  -- 4. relVec R w012 1 = δ(w012) - δ(w002)
  have hrel4 : relVec R w012 1 (by omega) = vecSub F (vecBasis F w012) (vecBasis F w002) := by
    have hrew : rewriteAt R w012 1 (by omega) = vecBasis F w002 := by
      unfold rewriteAt
      rw [sumPairsVec_single F _ f0 f2 (fun a b hne => by
        dsimp only [w012]
        rw [word3_1, word3_2]
        dsimp only [R, nonPBWGradedRewrite, f1, f2]
        rw [if_neg (by omega)]
        have hnot : ¬ (1 = 1 ∧ 2 = 2 ∧ a.val = 0 ∧ b.val = 2) := by
          rintro ⟨_, _, ha, hb⟩
          have ha' : a = f0 := Fin.ext ha
          have hb' : b = f2 := Fin.ext hb
          rcases hne with h1 | h2
          · exact h1 ha'
          · exact h2 hb'
        rw [if_neg hnot, vec_zero_scale])]
      dsimp only [w012]
      rw [word3_1, word3_2, word3_replace1]
      dsimp only [R, nonPBWGradedRewrite, f0, f1, f2]
      rw [if_neg (by omega), if_pos ⟨rfl, rfl, rfl, rfl⟩, vec_one_scale]
    unfold relVec; rw [hrew]
  have hi1 : InQuadIdeal R (vecBasis F w112) := by
    rw [← hrel1]
    exact InQuadIdeal.gen w112 0 (by omega) (by dsimp only [R, nonPBWGradedRewrite, w112, word3, f1]; decide)
  have hi2 : InQuadIdeal R (vecSub F (vecBasis F w112) (vecBasis F w102)) := by
    rw [← hrel2]
    exact InQuadIdeal.gen w112 1 (by omega) (by dsimp only [R, nonPBWGradedRewrite, w112, word3, f1, f2]; decide)
  have hi3 : InQuadIdeal R (vecSub F (vecBasis F w102) (vecBasis F w012)) := by
    rw [← hrel3]
    exact InQuadIdeal.gen w102 0 (by omega) (by dsimp only [R, nonPBWGradedRewrite, w102, word3, f0, f1]; decide)
  have hi4 : InQuadIdeal R (vecSub F (vecBasis F w012) (vecBasis F w002)) := by
    rw [← hrel4]
    exact InQuadIdeal.gen w012 1 (by omega) (by dsimp only [R, nonPBWGradedRewrite, w012, word3, f1, f2]; decide)
  -- Chain: δ(w102) ∈ I, δ(w012) ∈ I, δ(w002) ∈ I
  have hstep : ∀ u v : Vec F 3 3, InQuadIdeal R u → InQuadIdeal R (vecSub F u v) → InQuadIdeal R v := by
    intro u v hu huv
    have heq : v = vecAdd F u (vecScale F (F.neg F.one) (vecSub F u v)) := by
      funext x; simp only [vecSub, vecAdd, vecNeg, vecScale]
      rw [f_neg_mul, F.one_mul, f_neg_add, f_neg_neg, ← F.add_assoc, f_add_right_neg, F.zero_add]
    rw [heq]
    exact InQuadIdeal.add hu (InQuadIdeal.scale (F.neg F.one) huv)
  have hw102_in : InQuadIdeal R (vecBasis F w102) := hstep _ _ hi1 hi2
  have hw012_in : InQuadIdeal R (vecBasis F w012) := hstep _ _ hw102_in hi3
  have hw002_in : InQuadIdeal R (vecBasis F w002) := hstep _ _ hw012_in hi4
  have hnorm : IsNormal R w002 := by
    intro p hp
    have hcases : p = 0 ∨ p = 1 := by omega
    rcases hcases with rfl | rfl
    · dsimp only [R, nonPBWGradedRewrite, w002, word3, f0]; decide
    · dsimp only [R, nonPBWGradedRewrite, w002, word3, f0, f2]; decide
  have hzero := (hpbw 3).2 (vecBasis F w002) (inNormalSpan_scale_basis R F.one w002 hnorm |> fun h => by
    rw [vec_one_scale] at h; exact h) hw002_in
  have h10 := congrFun hzero w002
  rw [vecBasis_self] at h10
  exact F.zero_ne_one h10.symm

end OMA.S_mo_331657.Proof

theorem OMA.solution : type_of% @OMA.S_mo_331657.main :=
  ⟨OMA.S_mo_331657.Proof.part1_pbw_diamond,
   OMA.S_mo_331657.Proof.part2_graded_comm_pbw,
   OMA.S_mo_331657.Proof.part3_odd_square_obstruction⟩
