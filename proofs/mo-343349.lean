import OMAStatements.S_mo_343349

namespace OMA.S_mo_343349

/-! ### Section 1: Field, Group, Finite Sum, Vector, and Tensor Algebra Lemmas -/

section FieldLemmas

variable (K : FieldData)

lemma field_add_zero (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

lemma field_add_right_neg (a : K.Carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

lemma field_add_left_cancel {a b c : K.Carrier} (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

lemma field_mul_one (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

lemma field_right_distrib (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

lemma field_mul_zero (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, field_add_zero]
  exact field_add_left_cancel K h

lemma field_zero_mul (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, field_mul_zero]

lemma field_mul_neg (a b : K.Carrier) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply field_add_left_cancel K (a := K.mul a b)
  rw [← K.left_distrib, field_add_right_neg, field_mul_zero, field_add_right_neg]

lemma field_eq_zero_of_mul_eq_zero {a b : K.Carrier} (h : K.mul a b = K.zero) :
    a = K.zero ∨ b = K.zero := by
  let _ : DecidableEq K.Carrier := K.decEq
  by_cases ha : a = K.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (K.mul (K.inv a)) h
    rw [← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv_cancel a ha, K.one_mul, field_mul_zero] at h1
    exact h1

lemma field_idempotent_eq_zero_or_one {c : K.Carrier} (h : K.mul c c = c) :
    c = K.zero ∨ c = K.one := by
  have h0 : K.mul c (K.add c (K.neg K.one)) = K.zero := by
    rw [K.left_distrib, field_mul_neg, field_mul_one, h, field_add_right_neg]
  rcases field_eq_zero_of_mul_eq_zero K h0 with hc | hc1
  · exact Or.inl hc
  · right
    have h1 := congrArg (fun x => K.add x K.one) hc1
    rw [K.add_assoc, K.add_left_neg, field_add_zero, K.zero_add] at h1
    exact h1

end FieldLemmas

section GroupLemmas

variable (G : FinGroup)

lemma group_inv_inv (a : Fin G.size) : G.inv (G.inv a) = a := by
  calc G.inv (G.inv a)
      = G.mul (G.inv (G.inv a)) G.one := (G.mul_one _).symm
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) := by rw [G.mul_left_inv]
    _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) a := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one a := by rw [G.mul_left_inv]
    _ = a := G.one_mul a

lemma group_mul_left_cancel {a b c : Fin G.size} (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at h1
  exact h1

lemma group_mul_right_cancel {a b c : Fin G.size} (h : G.mul b a = G.mul c a) : b = c := by
  have h1 := congrArg (fun x => G.mul x (G.inv a)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_right_inv, G.mul_one, G.mul_one] at h1
  exact h1

lemma group_inv_one : G.inv G.one = G.one := by
  calc G.inv G.one = G.mul (G.inv G.one) G.one := (G.mul_one _).symm
    _ = G.one := G.mul_left_inv G.one

lemma group_inv_mul (a b : Fin G.size) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply group_mul_left_cancel G (a := G.mul a b)
  rw [G.mul_right_inv, G.mul_assoc, ← G.mul_assoc b (G.inv b), G.mul_right_inv, G.one_mul, G.mul_right_inv]

end GroupLemmas

section FinSumLemmas

variable (K : FieldData)

lemma finSum_zero (n : Nat) : finSum K (fun _ : Fin n => K.zero) = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih => exact (K.zero_add _).trans ih

lemma finSum_congr {n : Nat} {f g : Fin n → K.Carrier} (h : ∀ i, f i = g i) :
    finSum K f = finSum K g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, h ⟨0, Nat.zero_lt_succ _⟩]
    rw [ih fun i => h i.succ]

lemma finSum_add {n : Nat} (f g : Fin n → K.Carrier) :
    finSum K (fun i => K.add (f i) (g i)) = K.add (finSum K f) (finSum K g) := by
  induction n with
  | zero => exact (K.zero_add K.zero).symm
  | succ n ih =>
    simp only [finSum, ih]
    rw [K.add_assoc, ← K.add_assoc (g ⟨0, _⟩), K.add_comm (g ⟨0, _⟩), K.add_assoc, ← K.add_assoc]

lemma finSum_smul_left {n : Nat} (c : K.Carrier) (f : Fin n → K.Carrier) :
    finSum K (fun i => K.mul c (f i)) = K.mul c (finSum K f) := by
  induction n with
  | zero => exact (field_mul_zero K c).symm
  | succ n ih =>
    simp only [finSum, ih, K.left_distrib]

lemma finSum_smul_right {n : Nat} (f : Fin n → K.Carrier) (c : K.Carrier) :
    finSum K (fun i => K.mul (f i) c) = K.mul (finSum K f) c := by
  induction n with
  | zero => exact (field_zero_mul K c).symm
  | succ n ih =>
    simp only [finSum, ih, field_right_distrib]

lemma finSum_swap {m n : Nat} (f : Fin m → Fin n → K.Carrier) :
    finSum K (fun i => finSum K (fun j => f i j)) =
    finSum K (fun j => finSum K (fun i => f i j)) := by
  induction m with
  | zero => exact (finSum_zero K n).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

lemma finSum_ite_eq {n : Nat} (a : Fin n) (f : Fin n → K.Carrier) :
    finSum K (fun i => if i = a then f i else K.zero) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    cases a using Fin.cases with
    | zero =>
      have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
      simp only [finSum, h0, ↓reduceIte]
      have htail : finSum K (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then f i.succ else K.zero) = K.zero := by
        rw [finSum_congr K (g := fun _ => K.zero)]
        · exact finSum_zero K n
        · intro i; simp [Fin.succ_ne_zero]
      rw [htail, field_add_zero]
    | succ a0 =>
      simp only [finSum]
      have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ a0.succ := (Fin.succ_ne_zero a0).symm
      rw [if_neg h0, K.zero_add]
      have htail : finSum K (fun i : Fin n => if i.succ = a0.succ then f i.succ else K.zero) =
          finSum K (fun i : Fin n => if i = a0 then f i.succ else K.zero) := by
        apply finSum_congr
        intro i
        by_cases h : i = a0
        · subst h; simp
        · have hs : i.succ ≠ a0.succ := fun heq => h (Fin.succ_inj.mp heq)
          simp [h, hs]
      rw [htail, ih a0]

lemma finSum_ite_eq_symm {n : Nat} (a : Fin n) (f : Fin n → K.Carrier) :
    finSum K (fun i => if a = i then f i else K.zero) = f a := by
  rw [finSum_congr K (g := fun i => if i = a then f i else K.zero)]
  · exact finSum_ite_eq K a f
  · intro i
    by_cases h : i = a
    · subst h; simp
    · have h' : a ≠ i := Ne.symm h
      simp [h, h']

lemma finSum_bij {n : Nat} (e e' : Fin n → Fin n)
    (he1 : ∀ i, e' (e i) = i) (he2 : ∀ j, e (e' j) = j) (f : Fin n → K.Carrier) :
    finSum K (fun i => f (e i)) = finSum K f := by
  have hstep : ∀ i : Fin n, f (e i) = finSum K (fun j => if j = e i then f j else K.zero) :=
    fun i => (finSum_ite_eq K (e i) f).symm
  rw [finSum_congr K hstep, finSum_swap]
  apply finSum_congr
  intro j
  have hcond : ∀ i : Fin n, (if j = e i then f j else K.zero) = (if i = e' j then f j else K.zero) := by
    intro i
    by_cases h : i = e' j
    · subst h; rw [he2]; simp
    · have hne : j ≠ e i := fun heq => h (by rw [heq, he1])
      simp [h, hne]
  rw [finSum_congr K hcond, finSum_ite_eq K (e' j) (fun _ => f j)]

end FinSumLemmas

/-! ### Constructive finite search & pigeonhole (zero `Classical.choice`) -/

def finFind : ∀ {n : Nat} (P : Fin n → Prop) [DecidablePred P], (∃ i, P i) → { i : Fin n // P i }
  | 0, _, _, h => False.elim (let ⟨i, _⟩ := h; Fin.elim0 i)
  | m + 1, P, hdec, h =>
    match hdec ⟨0, Nat.zero_lt_succ m⟩ with
    | isTrue h0 => ⟨⟨0, Nat.zero_lt_succ m⟩, h0⟩
    | isFalse h0 =>
      let h' : ∃ j : Fin m, P j.succ := by
        obtain ⟨i, hi⟩ := h
        cases i using Fin.cases with
        | zero => exact False.elim (h0 hi)
        | succ j => exact ⟨j, hi⟩
      let res := @finFind m (fun j : Fin m => P j.succ) (fun j => hdec j.succ) h'
      ⟨res.1.succ, res.2⟩

lemma fin_card_le_of_inj : ∀ {m n : Nat} (f : Fin m → Fin n),
    (∀ a b, f a = f b → a = b) → m ≤ n := by
  intro m
  induction m with
  | zero => intro n _ _; exact Nat.zero_le n
  | succ m ih =>
    intro n f hinj
    cases n with
    | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ m⟩)
    | succ n =>
      let f0 := f ⟨0, Nat.zero_lt_succ m⟩
      let g : Fin m → Fin n := fun i =>
        let y := f i.succ
        if hlt : y.val < f0.val then
          ⟨y.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ f0.isLt)⟩
        else
          ⟨y.val - 1, by
            have hne : y.val ≠ f0.val := fun heq => by
              have := hinj i.succ ⟨0, Nat.zero_lt_succ m⟩ (Fin.ext heq)
              exact Fin.succ_ne_zero i this
            have hgt : f0.val < y.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
            omega⟩
      have hginj : ∀ a b, g a = g b → a = b := by
        intro a b hab
        have hval := congrArg Fin.val hab
        simp only [g] at hval
        by_cases ha : (f a.succ).val < f0.val <;> by_cases hb : (f b.succ).val < f0.val
        · simp only [ha, hb, ↓reduceDIte] at hval
          exact Fin.succ_inj.mp (hinj a.succ b.succ (Fin.ext hval))
        · simp only [ha, hb, ↓reduceDIte] at hval
          have hne : (f b.succ).val ≠ f0.val := fun heq =>
            Fin.succ_ne_zero b (hinj b.succ ⟨0, Nat.zero_lt_succ m⟩ (Fin.ext heq))
          have hgt : f0.val < (f b.succ).val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hb) (Ne.symm hne)
          omega
        · simp only [ha, hb, ↓reduceDIte] at hval
          have hne : (f a.succ).val ≠ f0.val := fun heq =>
            Fin.succ_ne_zero a (hinj a.succ ⟨0, Nat.zero_lt_succ m⟩ (Fin.ext heq))
          have hgt : f0.val < (f a.succ).val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt ha) (Ne.symm hne)
          omega
        · simp only [ha, hb, ↓reduceDIte] at hval
          have hnea : (f a.succ).val ≠ f0.val := fun heq =>
            Fin.succ_ne_zero a (hinj a.succ ⟨0, Nat.zero_lt_succ m⟩ (Fin.ext heq))
          have hneb : (f b.succ).val ≠ f0.val := fun heq =>
            Fin.succ_ne_zero b (hinj b.succ ⟨0, Nat.zero_lt_succ m⟩ (Fin.ext heq))
          have hgta : f0.val < (f a.succ).val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt ha) (Ne.symm hnea)
          have hgtb : f0.val < (f b.succ).val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hb) (Ne.symm hneb)
          have heq : (f a.succ).val = (f b.succ).val := by omega
          exact Fin.succ_inj.mp (hinj a.succ b.succ (Fin.ext heq))
      exact Nat.succ_le_succ (ih g hginj)

def finExistsDec : ∀ {m : Nat} (P : Fin m → Prop) [DecidablePred P], Decidable (∃ i : Fin m, P i)
  | 0, _, _ => isFalse fun ⟨i, _⟩ => Fin.elim0 i
  | k + 1, P, hdec =>
    match hdec ⟨0, Nat.zero_lt_succ k⟩ with
    | isTrue h0 => isTrue ⟨⟨0, Nat.zero_lt_succ k⟩, h0⟩
    | isFalse h0 =>
      match @finExistsDec k (fun i : Fin k => P i.succ) (fun i => hdec i.succ) with
      | isTrue htl => isTrue (let ⟨i, hi⟩ := htl; ⟨i.succ, hi⟩)
      | isFalse htl => isFalse fun ⟨i, hi⟩ => by
          cases i using Fin.cases with
          | zero => exact h0 hi
          | succ j => exact htl ⟨j, hi⟩

lemma fin_surj_of_inj {n : Nat} (f : Fin n → Fin n) (hinj : ∀ a b, f a = f b → a = b) :
    ∀ j : Fin n, ∃ i : Fin n, f i = j := by
  intro j
  cases finExistsDec (fun i => f i = j) with
  | isTrue h => exact h
  | isFalse hne =>
    exfalso
    cases n with
    | zero => exact Fin.elim0 j
    | succ r =>
      let g : Fin (r + 1) → Fin r := fun i =>
        let y := f i
        if hlt : y.val < j.val then
          ⟨y.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.isLt)⟩
        else
          ⟨y.val - 1, by
            have hne' : y.val ≠ j.val := fun heq => hne ⟨i, Fin.ext heq⟩
            have hgt : j.val < y.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne')
            omega⟩
      have hginj : ∀ u v, g u = g v → u = v := by
        intro u v huv
        have hval := congrArg Fin.val huv
        simp only [g] at hval
        have hneu : (f u).val ≠ j.val := fun heq => hne ⟨u, Fin.ext heq⟩
        have hnev : (f v).val ≠ j.val := fun heq => hne ⟨v, Fin.ext heq⟩
        have hy : (f u).val = (f v).val := by
          by_cases hu : (f u).val < j.val <;> by_cases hv : (f v).val < j.val
          · simp only [hu, hv, ↓reduceDIte] at hval; exact hval
          · simp only [hu, hv, ↓reduceDIte] at hval
            have hgt : j.val < (f v).val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hv) (Ne.symm hnev)
            omega
          · simp only [hu, hv, ↓reduceDIte] at hval
            have hgt : j.val < (f u).val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hu) (Ne.symm hneu)
            omega
          · simp only [hu, hv, ↓reduceDIte] at hval
            have hgtu : j.val < (f u).val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hu) (Ne.symm hneu)
            have hgtv : j.val < (f v).val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hv) (Ne.symm hnev)
            omega
        exact hinj u v (Fin.ext hy)
      have hle := fin_card_le_of_inj g hginj
      omega

/-! ### Vector, Tensor, and Hopf Linearity Helpers -/

section HopfLinearity

variable {K : FieldData} {d : Nat}

def vecDecEq (K : FieldData) (d : Nat) : DecidableEq (Vec K d) := by
  let _ : DecidableEq K.Carrier := K.decEq
  intro x y
  have h : ∀ n (u v : Fin n → K.Carrier), Decidable (∀ i, u i = v i) := by
    intro n
    induction n with
    | zero => intro _ _; exact isTrue (fun i => Fin.elim0 i)
    | succ n ih =>
      intro u v
      cases K.decEq (u ⟨0, Nat.zero_lt_succ n⟩) (v ⟨0, Nat.zero_lt_succ n⟩) with
      | isFalse h0 => exact isFalse fun hall => h0 (hall _)
      | isTrue h0 =>
        cases ih (fun i => u i.succ) (fun i => v i.succ) with
        | isFalse htl => exact isFalse fun hall => htl fun i => hall i.succ
        | isTrue htl =>
          exact isTrue fun i => by
            cases i using Fin.cases with
            | zero => exact h0
            | succ j => exact htl j
  cases h d x y with
  | isTrue hxy => exact isTrue (funext hxy)
  | isFalse hxy => exact isFalse fun heq => hxy fun i => congrFun heq i

lemma vec_eq_finSum_basis (x : Vec K d) :
    x = vecFinSum K d (fun a => vecSmul K d (x a) (vecBasis K d a)) := by
  funext i
  simp only [vecFinSum, vecSmul, vecBasis]
  have h : ∀ a : Fin d, K.mul (x a) (if i = a then K.one else K.zero) =
      if a = i then x a else K.zero := by
    intro a
    by_cases ha : a = i
    · subst ha; simp [field_mul_one]
    · have hne : i ≠ a := Ne.symm ha
      simp [ha, hne, field_mul_zero]
  rw [finSum_congr K h]
  exact (finSum_ite_eq K i x).symm

lemma vecFinSum_zero (n : Nat) :
    vecFinSum K d (fun _ : Fin n => vecZero K d) = vecZero K d := by
  funext i; exact finSum_zero K n

lemma vecFinSum_ite_eq {n : Nat} (a : Fin n) (f : Fin n → Vec K d) :
    vecFinSum K d (fun i => if i = a then f i else vecZero K d) = f a := by
  funext j
  simp only [vecFinSum]
  have h : ∀ i : Fin n, (if i = a then f i else vecZero K d) j = if i = a then f i j else K.zero := by
    intro i; split <;> rfl
  rw [finSum_congr K h, finSum_ite_eq]

lemma vecFinSum_swap {m n : Nat} (f : Fin m → Fin n → Vec K d) :
    vecFinSum K d (fun i => vecFinSum K d (fun j => f i j)) =
    vecFinSum K d (fun j => vecFinSum K d (fun i => f i j)) := by
  funext k; exact finSum_swap K (fun i j => f i j k)

lemma tensorFinSum_ite_eq {n : Nat} (a : Fin n) (f : Fin n → Tensor2 K d) :
    tensorFinSum K d (fun i => if i = a then f i else tensorZero K d) = f a := by
  funext x y
  simp only [tensorFinSum]
  have h : ∀ i : Fin n, (if i = a then f i else tensorZero K d) x y = if i = a then f i x y else K.zero := by
    intro i; split <;> rfl
  rw [finSum_congr K h, finSum_ite_eq]

lemma hopf_mul_zero_left (H : SplitSemisimpleHopf K d) (y : Vec K d) :
    H.mul (vecZero K d) y = vecZero K d := by
  have h : vecZero K d = vecSmul K d K.zero (vecZero K d) := by
    funext i; simp [vecZero, vecSmul, field_zero_mul]
  rw [h, H.mul_smul_left]
  funext i; simp [vecZero, vecSmul, field_zero_mul]

lemma hopf_mul_zero_right (H : SplitSemisimpleHopf K d) (x : Vec K d) :
    H.mul x (vecZero K d) = vecZero K d := by
  have h : vecZero K d = vecSmul K d K.zero (vecZero K d) := by
    funext i; simp [vecZero, vecSmul, field_zero_mul]
  rw [h, H.mul_smul_right]
  funext i; simp [vecZero, vecSmul, field_zero_mul]

lemma hopf_mul_finSum_left (H : SplitSemisimpleHopf K d) {n : Nat}
    (f : Fin n → Vec K d) (y : Vec K d) :
    H.mul (vecFinSum K d f) y = vecFinSum K d (fun i => H.mul (f i) y) := by
  induction n with
  | zero => exact hopf_mul_zero_left H y
  | succ n ih =>
    have h1 : vecFinSum K d f = vecAdd K d (f ⟨0, Nat.zero_lt_succ n⟩) (vecFinSum K d (fun i => f i.succ)) := rfl
    rw [h1, H.mul_add_left, ih]
    rfl

lemma hopf_mul_finSum_right (H : SplitSemisimpleHopf K d) {n : Nat}
    (x : Vec K d) (f : Fin n → Vec K d) :
    H.mul x (vecFinSum K d f) = vecFinSum K d (fun i => H.mul x (f i)) := by
  induction n with
  | zero => exact hopf_mul_zero_right H x
  | succ n ih =>
    have h1 : vecFinSum K d f = vecAdd K d (f ⟨0, Nat.zero_lt_succ n⟩) (vecFinSum K d (fun i => f i.succ)) := rfl
    rw [h1, H.mul_add_right, ih]
    rfl

lemma hopf_delta_zero (H : SplitSemisimpleHopf K d) :
    H.delta (vecZero K d) = tensorZero K d := by
  have h : vecZero K d = vecSmul K d K.zero (vecZero K d) := by
    funext i; simp [vecZero, vecSmul, field_zero_mul]
  rw [h, H.delta_smul]
  funext i j; simp [tensorZero, tensorSmul, field_zero_mul]

lemma hopf_delta_finSum (H : SplitSemisimpleHopf K d) {n : Nat} (f : Fin n → Vec K d) :
    H.delta (vecFinSum K d f) = tensorFinSum K d (fun i => H.delta (f i)) := by
  induction n with
  | zero => exact hopf_delta_zero H
  | succ n ih =>
    have h1 : vecFinSum K d f = vecAdd K d (f ⟨0, Nat.zero_lt_succ n⟩) (vecFinSum K d (fun i => f i.succ)) := rfl
    rw [h1, H.delta_add, ih]
    rfl

lemma hopf_counit_zero (H : SplitSemisimpleHopf K d) :
    H.counit (vecZero K d) = K.zero := by
  have h : vecZero K d = vecSmul K d K.zero (vecZero K d) := by
    funext i; simp [vecZero, vecSmul, field_zero_mul]
  rw [h, H.counit_smul, field_zero_mul]

lemma hopf_counit_finSum (H : SplitSemisimpleHopf K d) {n : Nat} (f : Fin n → Vec K d) :
    H.counit (vecFinSum K d f) = finSum K (fun i => H.counit (f i)) := by
  induction n with
  | zero => exact hopf_counit_zero H
  | succ n ih =>
    have h1 : vecFinSum K d f = vecAdd K d (f ⟨0, Nat.zero_lt_succ n⟩) (vecFinSum K d (fun i => f i.succ)) := rfl
    rw [h1, H.counit_add, ih]
    rfl

lemma hopf_antipode_zero (H : SplitSemisimpleHopf K d) :
    H.antipode (vecZero K d) = vecZero K d := by
  have h : vecZero K d = vecSmul K d K.zero (vecZero K d) := by
    funext i; simp [vecZero, vecSmul, field_zero_mul]
  rw [h, H.antipode_smul]
  funext i; simp [vecZero, vecSmul, field_zero_mul]

lemma hopf_antipode_finSum (H : SplitSemisimpleHopf K d) {n : Nat} (f : Fin n → Vec K d) :
    H.antipode (vecFinSum K d f) = vecFinSum K d (fun i => H.antipode (f i)) := by
  induction n with
  | zero => exact hopf_antipode_zero H
  | succ n ih =>
    have h1 : vecFinSum K d f = vecAdd K d (f ⟨0, Nat.zero_lt_succ n⟩) (vecFinSum K d (fun i => f i.succ)) := rfl
    rw [h1, H.antipode_add, ih]
    rfl

lemma pureTensor_zero_left (y : Vec K d) :
    pureTensor K d (vecZero K d) y = tensorZero K d := by
  funext i j; exact field_zero_mul K (y j)

lemma pureTensor_zero_right (x : Vec K d) :
    pureTensor K d x (vecZero K d) = tensorZero K d := by
  funext i j; exact field_mul_zero K (x i)

lemma pureTensor_finSum_left {n : Nat} (f : Fin n → Vec K d) (y : Vec K d) :
    pureTensor K d (vecFinSum K d f) y = tensorFinSum K d (fun i => pureTensor K d (f i) y) := by
  funext a b
  exact (finSum_smul_right K (fun i => f i a) (y b)).symm

lemma pureTensor_finSum_right {n : Nat} (x : Vec K d) (f : Fin n → Vec K d) :
    pureTensor K d x (vecFinSum K d f) = tensorFinSum K d (fun i => pureTensor K d x (f i)) := by
  funext a b
  exact (finSum_smul_left K (x a) (fun i => f i b)).symm

lemma hopf_mul_expand (H : SplitSemisimpleHopf K d) (x y : Vec K d) (i : Fin d) :
    H.mul x y i =
      finSum K (fun a => finSum K (fun c =>
        K.mul (K.mul (x a) (y c)) (H.mul (vecBasis K d a) (vecBasis K d c) i))) := by
  have hx := vec_eq_finSum_basis x
  have hy := vec_eq_finSum_basis y
  have hxy : H.mul x y = H.mul (vecFinSum K d fun a => vecSmul K d (x a) (vecBasis K d a))
      (vecFinSum K d fun c => vecSmul K d (y c) (vecBasis K d c)) := by
    rw [← hx, ← hy]
  rw [hxy, hopf_mul_finSum_left]
  simp only [vecFinSum]
  apply finSum_congr
  intro a
  rw [H.mul_smul_left, hopf_mul_finSum_right]
  simp only [vecSmul, vecFinSum]
  rw [← finSum_smul_left]
  apply finSum_congr
  intro c
  rw [H.mul_smul_right]
  simp only [vecSmul, K.mul_assoc]

lemma tensorMul_pureTensor (H : SplitSemisimpleHopf K d) (x1 y1 x2 y2 : Vec K d) :
    tensorMul K d H.mul (pureTensor K d x1 y1) (pureTensor K d x2 y2) =
      pureTensor K d (H.mul x1 x2) (H.mul y1 y2) := by
  funext i j
  simp only [tensorMul, pureTensor, hopf_mul_expand H x1 x2 i, hopf_mul_expand H y1 y2 j]
  rw [← finSum_smul_right]
  apply finSum_congr
  intro a
  rw [← finSum_smul_right]
  rw [finSum_swap]
  apply finSum_congr
  intro c
  rw [← finSum_smul_left]
  apply finSum_congr
  intro b
  rw [← finSum_smul_left]
  apply finSum_congr
  intro e
  simp only [K.mul_assoc]
  congr 1
  rw [K.mul_comm (y1 b), K.mul_assoc, K.mul_comm (y2 e), K.mul_assoc]
  congr 1
  rw [K.mul_comm (H.mul (vecBasis K d a) (vecBasis K d c) i), K.mul_assoc]
  rw [K.mul_comm (H.mul (vecBasis K d b) (vecBasis K d e) j), K.mul_assoc]
  congr 1
  rw [K.mul_comm (y2 e) (y1 b), K.mul_assoc]

lemma tensorMul_zero_left (H : SplitSemisimpleHopf K d) (T : Tensor2 K d) :
    tensorMul K d H.mul (tensorZero K d) T = tensorZero K d := by
  funext i j
  simp only [tensorMul, tensorZero]
  have h : ∀ a b c e : Fin d,
      K.mul (K.mul K.zero (T c e))
        (K.mul (H.mul (vecBasis K d a) (vecBasis K d c) i)
               (H.mul (vecBasis K d b) (vecBasis K d e) j)) = K.zero := by
    intro _ _ _ _; rw [field_zero_mul, field_zero_mul]
  simp only [h, finSum_zero]

lemma tensorMul_zero_right (H : SplitSemisimpleHopf K d) (T : Tensor2 K d) :
    tensorMul K d H.mul T (tensorZero K d) = tensorZero K d := by
  funext i j
  simp only [tensorMul, tensorZero]
  have h : ∀ a b c e : Fin d,
      K.mul (K.mul (T a b) K.zero)
        (K.mul (H.mul (vecBasis K d a) (vecBasis K d c) i)
               (H.mul (vecBasis K d b) (vecBasis K d e) j)) = K.zero := by
    intro _ _ _ _; rw [field_mul_zero, field_zero_mul]
  simp only [h, finSum_zero]

lemma tensorMul_add_left (H : SplitSemisimpleHopf K d) (T1 T2 T3 : Tensor2 K d) :
    tensorMul K d H.mul (tensorAdd K d T1 T2) T3 =
      tensorAdd K d (tensorMul K d H.mul T1 T3) (tensorMul K d H.mul T2 T3) := by
  funext i j
  simp only [tensorMul, tensorAdd]
  have h : ∀ a b c e : Fin d,
      K.mul (K.mul (K.add (T1 a b) (T2 a b)) (T3 c e))
        (K.mul (H.mul (vecBasis K d a) (vecBasis K d c) i)
               (H.mul (vecBasis K d b) (vecBasis K d e) j)) =
      K.add
        (K.mul (K.mul (T1 a b) (T3 c e))
          (K.mul (H.mul (vecBasis K d a) (vecBasis K d c) i)
                 (H.mul (vecBasis K d b) (vecBasis K d e) j)))
        (K.mul (K.mul (T2 a b) (T3 c e))
          (K.mul (H.mul (vecBasis K d a) (vecBasis K d c) i)
                 (H.mul (vecBasis K d b) (vecBasis K d e) j))) := by
    intro a b c e; rw [field_right_distrib, field_right_distrib]
  simp only [h, finSum_add]

lemma tensorMul_add_right (H : SplitSemisimpleHopf K d) (T1 T2 T3 : Tensor2 K d) :
    tensorMul K d H.mul T1 (tensorAdd K d T2 T3) =
      tensorAdd K d (tensorMul K d H.mul T1 T2) (tensorMul K d H.mul T1 T3) := by
  funext i j
  simp only [tensorMul, tensorAdd]
  have h : ∀ a b c e : Fin d,
      K.mul (K.mul (T1 a b) (K.add (T2 c e) (T3 c e)))
        (K.mul (H.mul (vecBasis K d a) (vecBasis K d c) i)
               (H.mul (vecBasis K d b) (vecBasis K d e) j)) =
      K.add
        (K.mul (K.mul (T1 a b) (T2 c e))
          (K.mul (H.mul (vecBasis K d a) (vecBasis K d c) i)
                 (H.mul (vecBasis K d b) (vecBasis K d e) j)))
        (K.mul (K.mul (T1 a b) (T3 c e))
          (K.mul (H.mul (vecBasis K d a) (vecBasis K d c) i)
                 (H.mul (vecBasis K d b) (vecBasis K d e) j))) := by
    intro a b c e; rw [K.left_distrib, field_right_distrib]
  simp only [h, finSum_add]

lemma tensorMul_smul_left (H : SplitSemisimpleHopf K d) (c : K.Carrier) (T1 T2 : Tensor2 K d) :
    tensorMul K d H.mul (tensorSmul K d c T1) T2 = tensorSmul K d c (tensorMul K d H.mul T1 T2) := by
  funext i j
  simp only [tensorMul, tensorSmul]
  have h : ∀ a b x y : Fin d,
      K.mul (K.mul (K.mul c (T1 a b)) (T2 x y))
        (K.mul (H.mul (vecBasis K d a) (vecBasis K d x) i)
               (H.mul (vecBasis K d b) (vecBasis K d y) j)) =
      K.mul c (K.mul (K.mul (T1 a b) (T2 x y))
        (K.mul (H.mul (vecBasis K d a) (vecBasis K d x) i)
               (H.mul (vecBasis K d b) (vecBasis K d y) j))) := by
    intro a b x y; simp only [K.mul_assoc]
  simp only [h, finSum_smul_left]

lemma tensorMul_smul_right (H : SplitSemisimpleHopf K d) (c : K.Carrier) (T1 T2 : Tensor2 K d) :
    tensorMul K d H.mul T1 (tensorSmul K d c T2) = tensorSmul K d c (tensorMul K d H.mul T1 T2) := by
  funext i j
  simp only [tensorMul, tensorSmul]
  have h : ∀ a b x y : Fin d,
      K.mul (K.mul (T1 a b) (K.mul c (T2 x y)))
        (K.mul (H.mul (vecBasis K d a) (vecBasis K d x) i)
               (H.mul (vecBasis K d b) (vecBasis K d y) j)) =
      K.mul c (K.mul (K.mul (T1 a b) (T2 x y))
        (K.mul (H.mul (vecBasis K d a) (vecBasis K d x) i)
               (H.mul (vecBasis K d b) (vecBasis K d y) j))) := by
    intro a b x y
    calc K.mul (K.mul (T1 a b) (K.mul c (T2 x y)))
          (K.mul (H.mul (vecBasis K d a) (vecBasis K d x) i)
                 (H.mul (vecBasis K d b) (vecBasis K d y) j))
        = K.mul (K.mul (K.mul (T1 a b) c) (T2 x y))
            (K.mul (H.mul (vecBasis K d a) (vecBasis K d x) i)
                   (H.mul (vecBasis K d b) (vecBasis K d y) j)) := by
            rw [← K.mul_assoc (T1 a b) c (T2 x y)]
      _ = K.mul (K.mul (K.mul c (T1 a b)) (T2 x y))
            (K.mul (H.mul (vecBasis K d a) (vecBasis K d x) i)
                   (H.mul (vecBasis K d b) (vecBasis K d y) j)) := by
            rw [K.mul_comm (T1 a b) c]
      _ = K.mul c (K.mul (K.mul (T1 a b) (T2 x y))
            (K.mul (H.mul (vecBasis K d a) (vecBasis K d x) i)
                   (H.mul (vecBasis K d b) (vecBasis K d y) j))) := by
            rw [K.mul_assoc c (T1 a b) (T2 x y), K.mul_assoc]
  simp only [h, finSum_smul_left]

lemma tensorMul_finSum_left (H : SplitSemisimpleHopf K d) {n : Nat}
    (f : Fin n → Tensor2 K d) (T : Tensor2 K d) :
    tensorMul K d H.mul (tensorFinSum K d f) T =
      tensorFinSum K d (fun i => tensorMul K d H.mul (f i) T) := by
  induction n with
  | zero => exact tensorMul_zero_left H T
  | succ n ih =>
    have h1 : tensorFinSum K d f = tensorAdd K d (f ⟨0, Nat.zero_lt_succ n⟩) (tensorFinSum K d (fun i => f i.succ)) := rfl
    rw [h1, tensorMul_add_left, ih]
    rfl

lemma tensorMul_finSum_right (H : SplitSemisimpleHopf K d) {n : Nat}
    (T : Tensor2 K d) (f : Fin n → Tensor2 K d) :
    tensorMul K d H.mul T (tensorFinSum K d f) =
      tensorFinSum K d (fun i => tensorMul K d H.mul T (f i)) := by
  induction n with
  | zero => exact tensorMul_zero_right H T
  | succ n ih =>
    have h1 : tensorFinSum K d f = tensorAdd K d (f ⟨0, Nat.zero_lt_succ n⟩) (tensorFinSum K d (fun i => f i.succ)) := rfl
    rw [h1, tensorMul_add_right, ih]
    rfl

lemma tensor_eq_finSum_pure (T : Tensor2 K d) :
    T = tensorFinSum K d (fun a => tensorFinSum K d (fun b =>
      tensorSmul K d (T a b) (pureTensor K d (vecBasis K d a) (vecBasis K d b)))) := by
  funext i j
  simp only [tensorFinSum, tensorSmul, pureTensor, vecBasis]
  have h1 : ∀ a : Fin d,
      finSum K (fun b => K.mul (T a b) (K.mul (if i = a then K.one else K.zero) (if j = b then K.one else K.zero))) =
      if a = i then T a j else K.zero := by
    intro a
    by_cases ha : a = i
    · subst ha
      have h2 : ∀ b : Fin d, K.mul (T a b) (K.mul (if a = a then K.one else K.zero) (if j = b then K.one else K.zero)) =
          if b = j then T a b else K.zero := by
        intro b
        by_cases hb : b = j
        · subst hb; simp [K.one_mul, field_mul_one]
        · have hne : j ≠ b := Ne.symm hb
          simp [hb, hne, field_mul_zero]
      rw [finSum_congr K h2, finSum_ite_eq, if_pos rfl]
    · have hne : i ≠ a := Ne.symm ha
      have h2 : ∀ b : Fin d, K.mul (T a b) (K.mul (if i = a then K.one else K.zero) (if j = b then K.one else K.zero)) = K.zero := by
        intro b; simp [hne, field_zero_mul, field_mul_zero]
      rw [finSum_congr K h2, finSum_zero, if_neg ha]
  rw [finSum_congr K h1, finSum_ite_eq]

lemma tensorMul_one_right (H : SplitSemisimpleHopf K d) (T : Tensor2 K d) :
    tensorMul K d H.mul T (pureTensor K d H.one H.one) = T := by
  calc tensorMul K d H.mul T (pureTensor K d H.one H.one)
      = tensorMul K d H.mul (tensorFinSum K d fun a => tensorFinSum K d fun b =>
          tensorSmul K d (T a b) (pureTensor K d (vecBasis K d a) (vecBasis K d b)))
          (pureTensor K d H.one H.one) :=
        congrArg (fun X => tensorMul K d H.mul X (pureTensor K d H.one H.one)) (tensor_eq_finSum_pure T)
    _ = tensorFinSum K d fun a => tensorFinSum K d fun b =>
          tensorSmul K d (T a b) (pureTensor K d (vecBasis K d a) (vecBasis K d b)) := by
        rw [tensorMul_finSum_left]; congr 1; funext a
        rw [tensorMul_finSum_left]; congr 1; funext b
        rw [tensorMul_smul_left, tensorMul_pureTensor, H.mul_one, H.mul_one]
    _ = T := (tensor_eq_finSum_pure T).symm

lemma tensorMul_assoc_pure12 (H : SplitSemisimpleHopf K d) (a1 b1 a2 b2 : Fin d) (T3 : Tensor2 K d) :
    tensorMul K d H.mul
      (tensorMul K d H.mul (pureTensor K d (vecBasis K d a1) (vecBasis K d b1))
        (pureTensor K d (vecBasis K d a2) (vecBasis K d b2))) T3 =
    tensorMul K d H.mul (pureTensor K d (vecBasis K d a1) (vecBasis K d b1))
      (tensorMul K d H.mul (pureTensor K d (vecBasis K d a2) (vecBasis K d b2)) T3) := by
  have h3 := tensor_eq_finSum_pure T3
  calc tensorMul K d H.mul
        (tensorMul K d H.mul (pureTensor K d (vecBasis K d a1) (vecBasis K d b1))
          (pureTensor K d (vecBasis K d a2) (vecBasis K d b2))) T3
      = tensorMul K d H.mul
          (tensorMul K d H.mul (pureTensor K d (vecBasis K d a1) (vecBasis K d b1))
            (pureTensor K d (vecBasis K d a2) (vecBasis K d b2)))
          (tensorFinSum K d fun a3 => tensorFinSum K d fun b3 =>
            tensorSmul K d (T3 a3 b3) (pureTensor K d (vecBasis K d a3) (vecBasis K d b3))) :=
        congrArg (tensorMul K d H.mul _) h3
    _ = tensorFinSum K d fun a3 => tensorFinSum K d fun b3 =>
          tensorSmul K d (T3 a3 b3)
            (tensorMul K d H.mul (pureTensor K d (vecBasis K d a1) (vecBasis K d b1))
              (tensorMul K d H.mul (pureTensor K d (vecBasis K d a2) (vecBasis K d b2))
                (pureTensor K d (vecBasis K d a3) (vecBasis K d b3)))) := by
        rw [tensorMul_finSum_right]; congr 1; funext a3
        rw [tensorMul_finSum_right]; congr 1; funext b3
        rw [tensorMul_smul_right]
        congr 1
        rw [tensorMul_pureTensor, tensorMul_pureTensor, tensorMul_pureTensor, tensorMul_pureTensor,
            H.mul_assoc, H.mul_assoc]
    _ = tensorMul K d H.mul (pureTensor K d (vecBasis K d a1) (vecBasis K d b1))
          (tensorMul K d H.mul (pureTensor K d (vecBasis K d a2) (vecBasis K d b2))
            (tensorFinSum K d fun a3 => tensorFinSum K d fun b3 =>
              tensorSmul K d (T3 a3 b3) (pureTensor K d (vecBasis K d a3) (vecBasis K d b3)))) := by
        rw [tensorMul_finSum_right, tensorMul_finSum_right]; congr 1; funext a3
        rw [tensorMul_finSum_right, tensorMul_finSum_right]; congr 1; funext b3
        rw [tensorMul_smul_right, tensorMul_smul_right]
    _ = tensorMul K d H.mul (pureTensor K d (vecBasis K d a1) (vecBasis K d b1))
          (tensorMul K d H.mul (pureTensor K d (vecBasis K d a2) (vecBasis K d b2)) T3) :=
        congrArg (fun X => tensorMul K d H.mul _ (tensorMul K d H.mul _ X)) h3.symm

lemma tensorMul_assoc_pure1 (H : SplitSemisimpleHopf K d) (a1 b1 : Fin d) (T2 T3 : Tensor2 K d) :
    tensorMul K d H.mul (tensorMul K d H.mul (pureTensor K d (vecBasis K d a1) (vecBasis K d b1)) T2) T3 =
      tensorMul K d H.mul (pureTensor K d (vecBasis K d a1) (vecBasis K d b1)) (tensorMul K d H.mul T2 T3) := by
  have h2 := tensor_eq_finSum_pure T2
  calc tensorMul K d H.mul (tensorMul K d H.mul (pureTensor K d (vecBasis K d a1) (vecBasis K d b1)) T2) T3
      = tensorMul K d H.mul (tensorMul K d H.mul (pureTensor K d (vecBasis K d a1) (vecBasis K d b1))
          (tensorFinSum K d fun a2 => tensorFinSum K d fun b2 =>
            tensorSmul K d (T2 a2 b2) (pureTensor K d (vecBasis K d a2) (vecBasis K d b2)))) T3 :=
        congrArg (fun X => tensorMul K d H.mul (tensorMul K d H.mul _ X) T3) h2
    _ = tensorFinSum K d fun a2 => tensorFinSum K d fun b2 =>
          tensorSmul K d (T2 a2 b2)
            (tensorMul K d H.mul (pureTensor K d (vecBasis K d a1) (vecBasis K d b1))
              (tensorMul K d H.mul (pureTensor K d (vecBasis K d a2) (vecBasis K d b2)) T3)) := by
        rw [tensorMul_finSum_right, tensorMul_finSum_left]; congr 1; funext a2
        rw [tensorMul_finSum_right, tensorMul_finSum_left]; congr 1; funext b2
        rw [tensorMul_smul_right, tensorMul_smul_left]
        congr 1; exact tensorMul_assoc_pure12 H a1 b1 a2 b2 T3
    _ = tensorMul K d H.mul (pureTensor K d (vecBasis K d a1) (vecBasis K d b1))
          (tensorMul K d H.mul
            (tensorFinSum K d fun a2 => tensorFinSum K d fun b2 =>
              tensorSmul K d (T2 a2 b2) (pureTensor K d (vecBasis K d a2) (vecBasis K d b2))) T3) := by
        rw [tensorMul_finSum_left, tensorMul_finSum_right]; congr 1; funext a2
        rw [tensorMul_finSum_left, tensorMul_finSum_right]; congr 1; funext b2
        rw [tensorMul_smul_left, tensorMul_smul_right]
    _ = tensorMul K d H.mul (pureTensor K d (vecBasis K d a1) (vecBasis K d b1)) (tensorMul K d H.mul T2 T3) :=
        congrArg (fun X => tensorMul K d H.mul _ (tensorMul K d H.mul X T3)) h2.symm

lemma tensorMul_assoc (H : SplitSemisimpleHopf K d) (T1 T2 T3 : Tensor2 K d) :
    tensorMul K d H.mul (tensorMul K d H.mul T1 T2) T3 =
      tensorMul K d H.mul T1 (tensorMul K d H.mul T2 T3) := by
  have h1 := tensor_eq_finSum_pure T1
  calc tensorMul K d H.mul (tensorMul K d H.mul T1 T2) T3
      = tensorMul K d H.mul (tensorMul K d H.mul
          (tensorFinSum K d fun a1 => tensorFinSum K d fun b1 =>
            tensorSmul K d (T1 a1 b1) (pureTensor K d (vecBasis K d a1) (vecBasis K d b1))) T2) T3 :=
        congrArg (fun X => tensorMul K d H.mul (tensorMul K d H.mul X T2) T3) h1
    _ = tensorFinSum K d fun a1 => tensorFinSum K d fun b1 =>
          tensorSmul K d (T1 a1 b1)
            (tensorMul K d H.mul (pureTensor K d (vecBasis K d a1) (vecBasis K d b1)) (tensorMul K d H.mul T2 T3)) := by
        rw [tensorMul_finSum_left, tensorMul_finSum_left]; congr 1; funext a1
        rw [tensorMul_finSum_left, tensorMul_finSum_left]; congr 1; funext b1
        rw [tensorMul_smul_left, tensorMul_smul_left]
        congr 1; exact tensorMul_assoc_pure1 H a1 b1 T2 T3
    _ = tensorMul K d H.mul
          (tensorFinSum K d fun a1 => tensorFinSum K d fun b1 =>
            tensorSmul K d (T1 a1 b1) (pureTensor K d (vecBasis K d a1) (vecBasis K d b1)))
          (tensorMul K d H.mul T2 T3) := by
        rw [tensorMul_finSum_left]; congr 1; funext a1
        rw [tensorMul_finSum_left]; congr 1; funext b1
        rw [tensorMul_smul_left]
    _ = tensorMul K d H.mul T1 (tensorMul K d H.mul T2 T3) :=
        congrArg (fun X => tensorMul K d H.mul X (tensorMul K d H.mul T2 T3)) h1.symm

lemma tensor_eq_of_mul_idem (H : SplitSemisimpleHopf K d) {T1 T2 : Tensor2 K d}
    (h : ∀ i j : Fin H.rank,
      tensorMul K d H.mul T1 (pureTensor K d (H.idem i) (H.idem j)) =
      tensorMul K d H.mul T2 (pureTensor K d (H.idem i) (H.idem j))) :
    T1 = T2 := by
  have hsum : pureTensor K d H.one H.one =
      tensorFinSum K d (fun i : Fin H.rank => tensorFinSum K d (fun j : Fin H.rank =>
        pureTensor K d (H.idem i) (H.idem j))) := by
    rw [← H.idem_sum, pureTensor_finSum_left]
    congr 1; funext i
    exact pureTensor_finSum_right (H.idem i) H.idem
  calc T1 = tensorMul K d H.mul T1 (pureTensor K d H.one H.one) := (tensorMul_one_right H T1).symm
    _ = tensorFinSum K d (fun i => tensorFinSum K d (fun j =>
          tensorMul K d H.mul T1 (pureTensor K d (H.idem i) (H.idem j)))) := by
        rw [hsum, tensorMul_finSum_right]
        congr 1; funext i; exact tensorMul_finSum_right H T1 _
    _ = tensorFinSum K d (fun i => tensorFinSum K d (fun j =>
          tensorMul K d H.mul T2 (pureTensor K d (H.idem i) (H.idem j)))) := by
        congr 1; funext i; congr 1; funext j; exact h i j
    _ = tensorMul K d H.mul T2 (pureTensor K d H.one H.one) := by
        rw [hsum, tensorMul_finSum_right]
        congr 1; funext i; exact (tensorMul_finSum_right H T2 _).symm
    _ = T2 := tensorMul_one_right H T2

end HopfLinearity

/-! ### Section 2: Canonical Bijection `RepGrading H A ≃ CentralHopfHom H A` -/

section GradingCenterCorrespondence

variable {K : FieldData} {d : Nat} (H : SplitSemisimpleHopf K d) (A : FinGroup)

def gradingToImg (g : RepGrading H A) (a : Fin A.size) : Vec K d :=
  vecFinSum K d (fun i : Fin H.rank => if g.deg i = a then H.idem i else vecZero K d)

lemma gradingToImg_mul_idem (g : RepGrading H A) (a : Fin A.size) (i : Fin H.rank) :
    H.mul (gradingToImg H A g a) (H.idem i) =
      if g.deg i = a then H.idem i else vecZero K d := by
  simp only [gradingToImg, hopf_mul_finSum_left]
  have h : ∀ j : Fin H.rank,
      H.mul (if g.deg j = a then H.idem j else vecZero K d) (H.idem i) =
      if j = i then (if g.deg i = a then H.idem i else vecZero K d) else vecZero K d := by
    intro j
    by_cases hj : j = i
    · subst hj
      by_cases hga : g.deg j = a
      · simp [hga, H.idem_orth]
      · simp [hga, hopf_mul_zero_left]
    · by_cases hga : g.deg j = a
      · simp [hga, hj, H.idem_orth]
      · simp [hga, hj, hopf_mul_zero_left]
  have heq : vecFinSum K d (fun j => H.mul (if g.deg j = a then H.idem j else vecZero K d) (H.idem i)) =
      vecFinSum K d (fun j => if j = i then (if g.deg i = a then H.idem i else vecZero K d) else vecZero K d) := by
    congr 1; funext j; exact h j
  rw [heq, vecFinSum_ite_eq]

def toCentralHopf (g : RepGrading H A) : CentralHopfHom H A where
  img := gradingToImg H A g
  img_central a x := by
    simp only [gradingToImg, hopf_mul_finSum_left, hopf_mul_finSum_right]
    congr 1; funext i
    split
    · exact H.idem_central i x
    · rw [hopf_mul_zero_left, hopf_mul_zero_right]
  img_orth a b := by
    change H.mul (gradingToImg H A g a) (vecFinSum K d fun i => if g.deg i = b then H.idem i else vecZero K d) = _
    rw [hopf_mul_finSum_right]
    have h : ∀ i : Fin H.rank,
        H.mul (gradingToImg H A g a) (if g.deg i = b then H.idem i else vecZero K d) =
        if a = b then (if g.deg i = a then H.idem i else vecZero K d) else vecZero K d := by
      intro i
      by_cases hab : a = b
      · subst hab
        by_cases hgi : g.deg i = a
        · rw [if_pos hgi, if_pos rfl, gradingToImg_mul_idem, if_pos hgi]
        · rw [if_neg hgi, if_pos rfl, hopf_mul_zero_right]
      · rw [if_neg hab]
        by_cases hgi : g.deg i = b
        · rw [if_pos hgi, gradingToImg_mul_idem]
          have hne : g.deg i ≠ a := fun heq => hab (heq.symm.trans hgi)
          rw [if_neg hne]
        · rw [if_neg hgi, hopf_mul_zero_right]
    have heq : vecFinSum K d (fun i => H.mul (gradingToImg H A g a) (if g.deg i = b then H.idem i else vecZero K d)) =
        vecFinSum K d (fun i => if a = b then (if g.deg i = a then H.idem i else vecZero K d) else vecZero K d) := by
      congr 1; funext i; exact h i
    rw [heq]
    by_cases hab : a = b
    · subst hab
      have hte : (fun i => if a = a then (if g.deg i = a then H.idem i else vecZero K d) else vecZero K d) =
          (fun i => if g.deg i = a then H.idem i else vecZero K d) := by
        funext i; rw [if_pos rfl]
      rw [hte, if_pos rfl]; rfl
    · have hte : (fun i => if a = b then (if g.deg i = a then H.idem i else vecZero K d) else vecZero K d) =
          (fun _ => vecZero K d) := by
        funext i; rw [if_neg hab]
      rw [hte, vecFinSum_zero, if_neg hab]
  img_sum := by
    change vecFinSum K d (fun a => vecFinSum K d (fun i => if g.deg i = a then H.idem i else vecZero K d)) = H.one
    rw [vecFinSum_swap]
    have h : ∀ i : Fin H.rank,
        vecFinSum K d (fun a : Fin A.size => if g.deg i = a then H.idem i else vecZero K d) = H.idem i := by
      intro i
      have h1 : (fun a : Fin A.size => if g.deg i = a then H.idem i else vecZero K d) =
          (fun a : Fin A.size => if a = g.deg i then H.idem i else vecZero K d) := by
        funext a; by_cases h : a = g.deg i <;> simp [h, eq_comm]
      rw [h1, vecFinSum_ite_eq]
    have heq : vecFinSum K d (fun i => vecFinSum K d (fun a => if g.deg i = a then H.idem i else vecZero K d)) =
        vecFinSum K d H.idem := by
      congr 1; funext i; exact h i
    rw [heq, H.idem_sum]
  img_delta a := by
    apply tensor_eq_of_mul_idem H
    intro i j
    -- Compute RHS · (p_i ⊗ p_j)
    have hRHS :
        tensorMul K d H.mul
          (tensorFinSum K d fun b => tensorFinSum K d fun c =>
            if A.mul b c = a then pureTensor K d (gradingToImg H A g b) (gradingToImg H A g c) else tensorZero K d)
          (pureTensor K d (H.idem i) (H.idem j)) =
        if A.mul (g.deg i) (g.deg j) = a then pureTensor K d (H.idem i) (H.idem j) else tensorZero K d := by
      rw [tensorMul_finSum_left]
      have hb : ∀ b : Fin A.size,
          tensorMul K d H.mul
            (tensorFinSum K d fun c =>
              if A.mul b c = a then pureTensor K d (gradingToImg H A g b) (gradingToImg H A g c) else tensorZero K d)
            (pureTensor K d (H.idem i) (H.idem j)) =
          if b = g.deg i then
            (if A.mul (g.deg i) (g.deg j) = a then pureTensor K d (H.idem i) (H.idem j) else tensorZero K d)
          else tensorZero K d := by
        intro b
        rw [tensorMul_finSum_left]
        have hc : ∀ c : Fin A.size,
            tensorMul K d H.mul
              (if A.mul b c = a then pureTensor K d (gradingToImg H A g b) (gradingToImg H A g c) else tensorZero K d)
              (pureTensor K d (H.idem i) (H.idem j)) =
            if c = g.deg j then
              (if b = g.deg i then
                (if A.mul (g.deg i) (g.deg j) = a then pureTensor K d (H.idem i) (H.idem j) else tensorZero K d)
               else tensorZero K d)
            else tensorZero K d := by
          intro c
          by_cases hbc : A.mul b c = a
          · rw [if_pos hbc, tensorMul_pureTensor, gradingToImg_mul_idem, gradingToImg_mul_idem]
            by_cases hbi : b = g.deg i
            · subst hbi
              by_cases hcj : c = g.deg j
              · subst hcj; simp [hbc]
              · have hne : g.deg j ≠ c := Ne.symm hcj
                simp [hcj, hne, pureTensor_zero_right]
            · have hne : g.deg i ≠ b := Ne.symm hbi
              simp [hbi, hne, pureTensor_zero_left]
          · rw [if_neg hbc, tensorMul_zero_left]
            by_cases hcj : c = g.deg j
            · subst hcj
              by_cases hbi : b = g.deg i
              · subst hbi; simp [hbc]
              · simp [hbi]
            · simp [hcj]
        have hceq : tensorFinSum K d (fun c =>
            tensorMul K d H.mul
              (if A.mul b c = a then pureTensor K d (gradingToImg H A g b) (gradingToImg H A g c) else tensorZero K d)
              (pureTensor K d (H.idem i) (H.idem j))) =
            tensorFinSum K d (fun c =>
              if c = g.deg j then
                (if b = g.deg i then
                  (if A.mul (g.deg i) (g.deg j) = a then pureTensor K d (H.idem i) (H.idem j) else tensorZero K d)
                 else tensorZero K d)
              else tensorZero K d) := by
          congr 1; funext c; exact hc c
        rw [hceq, tensorFinSum_ite_eq]
      have hbeq : tensorFinSum K d (fun b =>
          tensorMul K d H.mul
            (tensorFinSum K d fun c =>
              if A.mul b c = a then pureTensor K d (gradingToImg H A g b) (gradingToImg H A g c) else tensorZero K d)
            (pureTensor K d (H.idem i) (H.idem j))) =
          tensorFinSum K d (fun b =>
            if b = g.deg i then
              (if A.mul (g.deg i) (g.deg j) = a then pureTensor K d (H.idem i) (H.idem j) else tensorZero K d)
            else tensorZero K d) := by
        congr 1; funext b; exact hb b
      rw [hbeq, tensorFinSum_ite_eq]
    rw [hRHS]
    -- Compute LHS · (p_i ⊗ p_j)
    simp only [gradingToImg, hopf_delta_finSum, tensorMul_finSum_left]
    have hzero_of_ne : ∀ k : Fin H.rank, g.deg k ≠ A.mul (g.deg i) (g.deg j) →
        tensorMul K d H.mul (H.delta (H.idem k)) (pureTensor K d (H.idem i) (H.idem j)) = tensorZero K d := by
      intro k hne
      have hdec : Decidable (tensorMul K d H.mul (H.delta (H.idem k)) (pureTensor K d (H.idem i) (H.idem j)) = tensorZero K d) := by
        have h1 : ∀ u v : Tensor2 K d, Decidable (u = v) := fun u v => by
          have h2 : Decidable (∀ x, u x = v x) := by
            have h3 : ∀ n (p q : Fin n → Vec K d), Decidable (∀ x, p x = q x) := by
              intro n; induction n with
              | zero => intro _ _; exact isTrue fun x => Fin.elim0 x
              | succ n ih =>
                intro p q
                cases vecDecEq K d (p ⟨0, Nat.zero_lt_succ n⟩) (q ⟨0, Nat.zero_lt_succ n⟩) with
                | isFalse h0 => exact isFalse fun hall => h0 (hall _)
                | isTrue h0 =>
                  cases ih (fun x => p x.succ) (fun x => q x.succ) with
                  | isFalse htl => exact isFalse fun hall => htl fun x => hall x.succ
                  | isTrue htl => exact isTrue fun x => by cases x using Fin.cases with | zero => exact h0 | succ y => exact htl y
            exact h3 d u v
          cases h2 with
          | isTrue heq => exact isTrue (funext heq)
          | isFalse hne' => exact isFalse fun heq => hne' fun x => congrFun heq x
        exact h1 _ _
      cases hdec with
      | isTrue h0 => exact h0
      | isFalse hnz => exact False.elim (hne (g.deg_mul i j k hnz))
    by_cases hij : A.mul (g.deg i) (g.deg j) = a
    · rw [if_pos hij]
      have hterm : ∀ k : Fin H.rank,
          tensorMul K d H.mul (H.delta (if g.deg k = a then H.idem k else vecZero K d))
            (pureTensor K d (H.idem i) (H.idem j)) =
          tensorMul K d H.mul (H.delta (H.idem k)) (pureTensor K d (H.idem i) (H.idem j)) := by
        intro k
        by_cases hk : g.deg k = a
        · rw [if_pos hk]
        · rw [if_neg hk, hopf_delta_zero, tensorMul_zero_left]
          exact (hzero_of_ne k (fun heq => hk (heq.trans hij))).symm
      have heq : tensorFinSum K d (fun k =>
          tensorMul K d H.mul (H.delta (if g.deg k = a then H.idem k else vecZero K d))
            (pureTensor K d (H.idem i) (H.idem j))) =
          tensorFinSum K d (fun k =>
            tensorMul K d H.mul (H.delta (H.idem k)) (pureTensor K d (H.idem i) (H.idem j))) := by
        congr 1; funext k; exact hterm k
      rw [heq, ← tensorMul_finSum_left, ← hopf_delta_finSum, H.idem_sum, H.delta_one,
          tensorMul_pureTensor, H.one_mul, H.one_mul]
    · rw [if_neg hij]
      have hterm : ∀ k : Fin H.rank,
          tensorMul K d H.mul (H.delta (if g.deg k = a then H.idem k else vecZero K d))
            (pureTensor K d (H.idem i) (H.idem j)) = tensorZero K d := by
        intro k
        by_cases hk : g.deg k = a
        · rw [if_pos hk]
          exact hzero_of_ne k (fun heq => hij (heq.symm.trans hk))
        · rw [if_neg hk, hopf_delta_zero, tensorMul_zero_left]
      have heq : tensorFinSum K d (fun k =>
          tensorMul K d H.mul (H.delta (if g.deg k = a then H.idem k else vecZero K d))
            (pureTensor K d (H.idem i) (H.idem j))) =
          tensorFinSum K d (fun _ : Fin H.rank => tensorZero K d) := by
        congr 1; funext k; exact hterm k
      rw [heq]
      funext x y; exact finSum_zero K H.rank
  img_counit a := by
    simp only [gradingToImg, hopf_counit_finSum]
    have h : ∀ i : Fin H.rank,
        H.counit (if g.deg i = a then H.idem i else vecZero K d) =
        if i = H.triv then (if a = A.one then K.one else K.zero) else K.zero := by
      intro i
      by_cases hi : i = H.triv
      · subst hi
        by_cases ha : a = A.one
        · subst ha; rw [if_pos g.deg_triv, H.counit_idem, if_pos rfl, if_pos rfl, if_pos rfl]
        · have hne : g.deg H.triv ≠ a := fun heq => ha (heq.symm.trans g.deg_triv)
          rw [if_neg hne, hopf_counit_zero, if_pos rfl, if_neg ha]
      · by_cases hga : g.deg i = a
        · rw [if_pos hga, H.counit_idem, if_neg hi, if_neg hi]
        · rw [if_neg hga, hopf_counit_zero, if_neg hi]
    rw [finSum_congr K h, finSum_ite_eq]
  img_antipode a := by
    simp only [gradingToImg, hopf_antipode_finSum]
    have hdual_inj : ∀ i j : Fin H.rank, H.dual i = H.dual j → i = j := by
      intro i j hij
      by_cases h : i = j
      · exact h
      · have h0 : H.mul (H.idem i) (H.idem j) = vecZero K d := by rw [H.idem_orth, if_neg h]
        have h1 := congrArg H.antipode h0
        rw [H.antipode_mul, hopf_antipode_zero, H.antipode_idem, H.antipode_idem, hij,
            H.idem_orth, if_pos rfl] at h1
        exact False.elim (H.idem_ne_zero (H.dual j) h1)
    have hdual_surj : ∀ j : Fin H.rank, ∃ i : Fin H.rank, H.dual i = j :=
      fin_surj_of_inj H.dual hdual_inj
    let dualInv : Fin H.rank → Fin H.rank := fun j => (finFind (fun i => H.dual i = j) (hdual_surj j)).1
    have hdual_right : ∀ j, H.dual (dualInv j) = j := fun j => (finFind (fun i => H.dual i = j) (hdual_surj j)).2
    have hdual_left : ∀ i, dualInv (H.dual i) = i := fun i => hdual_inj _ _ (hdual_right (H.dual i))
    funext x
    simp only [vecFinSum]
    have h1 : ∀ i : Fin H.rank,
        H.antipode (if g.deg i = a then H.idem i else vecZero K d) x =
        (if g.deg (H.dual i) = A.inv a then H.idem (H.dual i) else vecZero K d) x := by
      intro i
      by_cases hga : g.deg i = a
      · rw [if_pos hga, H.antipode_idem, if_pos (by rw [g.deg_dual, hga])]
      · have hne : g.deg (H.dual i) ≠ A.inv a := by
          rw [g.deg_dual]
          intro heq
          apply hga
          have h2 := congrArg A.inv heq
          rw [group_inv_inv, group_inv_inv] at h2
          exact h2
        rw [if_neg hga, hopf_antipode_zero, if_neg hne]
    rw [finSum_congr K h1]
    exact finSum_bij K H.dual dualInv hdual_left hdual_right
      (fun j => (if g.deg j = A.inv a then H.idem j else vecZero K d) x)

lemma centralHopf_mul_idem_dichotomy (φ : CentralHopfHom H A) (a : Fin A.size) (i : Fin H.rank) :
    H.mul (φ.img a) (H.idem i) = vecZero K d ∨ H.mul (φ.img a) (H.idem i) = H.idem i := by
  obtain ⟨c, hc⟩ := H.center_span (φ.img a) (φ.img_central a)
  have hmul : H.mul (φ.img a) (H.idem i) = vecSmul K d (c i) (H.idem i) := by
    rw [hc, hopf_mul_finSum_left]
    have h : ∀ j : Fin H.rank,
        H.mul (vecSmul K d (c j) (H.idem j)) (H.idem i) =
        if j = i then vecSmul K d (c i) (H.idem i) else vecZero K d := by
      intro j
      rw [H.mul_smul_left, H.idem_orth]
      by_cases hj : j = i
      · subst hj; simp
      · simp only [hj, ↓reduceIte]
        funext x; simp [vecSmul, vecZero, field_mul_zero]
    have heq : vecFinSum K d (fun j => H.mul (vecSmul K d (c j) (H.idem j)) (H.idem i)) =
        vecFinSum K d (fun j => if j = i then vecSmul K d (c i) (H.idem i) else vecZero K d) := by
      congr 1; funext j; exact h j
    rw [heq, vecFinSum_ite_eq]
  have hidem : H.mul (H.mul (φ.img a) (H.idem i)) (H.idem i) = H.mul (φ.img a) (H.idem i) := by
    rw [H.mul_assoc, H.idem_orth, if_pos rfl]
  have hsq : vecSmul K d (K.mul (c i) (c i)) (H.idem i) = vecSmul K d (c i) (H.idem i) := by
    calc vecSmul K d (K.mul (c i) (c i)) (H.idem i)
        = vecSmul K d (c i) (vecSmul K d (c i) (H.idem i)) := by
            funext x; simp [vecSmul, K.mul_assoc]
      _ = vecSmul K d (c i) (H.mul (φ.img a) (H.idem i)) :=
            congrArg (vecSmul K d (c i)) hmul.symm
      _ = H.mul (φ.img a) (vecSmul K d (c i) (H.idem i)) :=
            (H.mul_smul_right (c i) (φ.img a) (H.idem i)).symm
      _ = H.mul (φ.img a) (H.mul (φ.img a) (H.idem i)) :=
            congrArg (H.mul (φ.img a)) hmul.symm
      _ = H.mul (H.mul (φ.img a) (φ.img a)) (H.idem i) := (H.mul_assoc _ _ _).symm
      _ = H.mul (φ.img a) (H.idem i) := by rw [φ.img_orth, if_pos rfl]
      _ = vecSmul K d (c i) (H.idem i) := hmul
  have hci : K.mul (c i) (c i) = c i := by
    let _ : DecidableEq K.Carrier := K.decEq
    by_cases hdiff : K.mul (c i) (c i) = c i
    · exact hdiff
    · exfalso
      apply H.idem_ne_zero i
      funext x
      have hx := congrFun hsq x
      simp only [vecSmul] at hx
      have h0 : K.mul (K.add (K.mul (c i) (c i)) (K.neg (c i))) (H.idem i x) = K.zero := by
        rw [field_right_distrib, K.mul_comm (K.neg (c i)) (H.idem i x), field_mul_neg,
            K.mul_comm (H.idem i x) (c i), hx, field_add_right_neg]
      rcases field_eq_zero_of_mul_eq_zero K h0 with hbad | hzero
      · exfalso; apply hdiff
        have h1 := congrArg (fun t => K.add t (c i)) hbad
        rw [K.add_assoc, K.add_left_neg, field_add_zero, K.zero_add] at h1
        exact h1
      · exact hzero
  rcases field_idempotent_eq_zero_or_one K hci with hc0 | hc1
  · left; rw [hmul, hc0]; funext x; simp [vecSmul, vecZero, field_zero_mul]
  · right; rw [hmul, hc1]; funext x; simp [vecSmul, K.one_mul]

lemma centralHopf_exists_unique_deg (φ : CentralHopfHom H A) (i : Fin H.rank) :
    ∃ a : Fin A.size, H.mul (φ.img a) (H.idem i) = H.idem i ∧
      ∀ b : Fin A.size, H.mul (φ.img b) (H.idem i) = H.idem i → b = a := by
  let _ : DecidableEq (Vec K d) := vecDecEq K d
  have hdec : Decidable (∃ a : Fin A.size, H.mul (φ.img a) (H.idem i) = H.idem i) :=
    finExistsDec (fun a => H.mul (φ.img a) (H.idem i) = H.idem i)
  have hex : ∃ a : Fin A.size, H.mul (φ.img a) (H.idem i) = H.idem i := by
    cases hdec with
    | isTrue h => exact h
    | isFalse hnone =>
      exfalso
      apply H.idem_ne_zero i
      calc H.idem i = H.mul H.one (H.idem i) := (H.one_mul _).symm
        _ = H.mul (vecFinSum K d φ.img) (H.idem i) := by rw [φ.img_sum]
        _ = vecFinSum K d (fun a => H.mul (φ.img a) (H.idem i)) := hopf_mul_finSum_left H _ _
        _ = vecFinSum K d (fun _ : Fin A.size => vecZero K d) := by
            congr 1; funext a
            rcases centralHopf_mul_idem_dichotomy H A φ a i with h0 | h1
            · exact h0
            · exact False.elim (hnone ⟨a, h1⟩)
        _ = vecZero K d := vecFinSum_zero A.size
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ha, fun b hb => ?_⟩
  by_cases hba : b = a
  · exact hba
  · exfalso
    apply H.idem_ne_zero i
    calc H.idem i = H.mul (φ.img b) (H.idem i) := hb.symm
      _ = H.mul (φ.img b) (H.mul (φ.img a) (H.idem i)) := by rw [ha]
      _ = H.mul (H.mul (φ.img b) (φ.img a)) (H.idem i) := (H.mul_assoc _ _ _).symm
      _ = H.mul (vecZero K d) (H.idem i) := by rw [φ.img_orth, if_neg hba]
      _ = vecZero K d := hopf_mul_zero_left H _

def centralHopfDeg (φ : CentralHopfHom H A) (i : Fin H.rank) : Fin A.size :=
  let _ : DecidableEq (Vec K d) := vecDecEq K d
  (finFind (fun a => H.mul (φ.img a) (H.idem i) = H.idem i)
    (let ⟨a, ha, _⟩ := centralHopf_exists_unique_deg H A φ i; ⟨a, ha⟩)).1

lemma centralHopfDeg_spec (φ : CentralHopfHom H A) (i : Fin H.rank) :
    H.mul (φ.img (centralHopfDeg H A φ i)) (H.idem i) = H.idem i := by
  let _ : DecidableEq (Vec K d) := vecDecEq K d
  exact (finFind (fun a => H.mul (φ.img a) (H.idem i) = H.idem i)
    (let ⟨a, ha, _⟩ := centralHopf_exists_unique_deg H A φ i; ⟨a, ha⟩)).2

lemma centralHopfDeg_unique (φ : CentralHopfHom H A) (i : Fin H.rank) (b : Fin A.size)
    (hb : H.mul (φ.img b) (H.idem i) = H.idem i) :
    b = centralHopfDeg H A φ i := by
  obtain ⟨a, _, huniq⟩ := centralHopf_exists_unique_deg H A φ i
  exact (huniq b hb).trans (huniq (centralHopfDeg H A φ i) (centralHopfDeg_spec H A φ i)).symm

lemma centralHopf_mul_idem_eq (φ : CentralHopfHom H A) (a : Fin A.size) (i : Fin H.rank) :
    H.mul (φ.img a) (H.idem i) = if centralHopfDeg H A φ i = a then H.idem i else vecZero K d := by
  by_cases h : centralHopfDeg H A φ i = a
  · rw [if_pos h, ← h, centralHopfDeg_spec]
  · rw [if_neg h]
    rcases centralHopf_mul_idem_dichotomy H A φ a i with h0 | h1
    · exact h0
    · exact False.elim (h (centralHopfDeg_unique H A φ i a h1).symm)

def fromCentralHopf (φ : CentralHopfHom H A) : RepGrading H A where
  deg := centralHopfDeg H A φ
  deg_mul i j k hfus := by
    by_cases h : centralHopfDeg H A φ k = A.mul (centralHopfDeg H A φ i) (centralHopfDeg H A φ j)
    · exact h
    · exfalso
      apply hfus
      have hk : H.mul (H.idem k) (φ.img (centralHopfDeg H A φ k)) = H.idem k := by
        rw [← φ.img_central, centralHopfDeg_spec]
      have hdk : H.delta (H.idem k) =
          tensorMul K d H.mul (H.delta (H.idem k)) (H.delta (φ.img (centralHopfDeg H A φ k))) := by
        calc H.delta (H.idem k)
            = H.delta (H.mul (H.idem k) (φ.img (centralHopfDeg H A φ k))) := congrArg H.delta hk.symm
          _ = tensorMul K d H.mul (H.delta (H.idem k)) (H.delta (φ.img (centralHopfDeg H A φ k))) :=
              H.delta_mul _ _
      rw [hdk, tensorMul_assoc]
      have hzero : tensorMul K d H.mul (H.delta (φ.img (centralHopfDeg H A φ k)))
          (pureTensor K d (H.idem i) (H.idem j)) = tensorZero K d := by
        rw [φ.img_delta, tensorMul_finSum_left]
        have hb : ∀ b : Fin A.size,
            tensorMul K d H.mul
              (tensorFinSum K d fun c =>
                if A.mul b c = centralHopfDeg H A φ k then pureTensor K d (φ.img b) (φ.img c) else tensorZero K d)
              (pureTensor K d (H.idem i) (H.idem j)) = tensorZero K d := by
          intro b
          rw [tensorMul_finSum_left]
          have hc : ∀ c : Fin A.size,
              tensorMul K d H.mul
                (if A.mul b c = centralHopfDeg H A φ k then pureTensor K d (φ.img b) (φ.img c) else tensorZero K d)
                (pureTensor K d (H.idem i) (H.idem j)) = tensorZero K d := by
            intro c
            by_cases hbc : A.mul b c = centralHopfDeg H A φ k
            · rw [if_pos hbc, tensorMul_pureTensor, centralHopf_mul_idem_eq, centralHopf_mul_idem_eq]
              by_cases hbi : centralHopfDeg H A φ i = b
              · by_cases hcj : centralHopfDeg H A φ j = c
                · exact False.elim (h (by rw [← hbc, hbi, hcj]))
                · rw [if_pos hbi, if_neg hcj, pureTensor_zero_right]
              · rw [if_neg hbi, pureTensor_zero_left]
            · rw [if_neg hbc, tensorMul_zero_left]
          have hceq : tensorFinSum K d (fun c =>
              tensorMul K d H.mul
                (if A.mul b c = centralHopfDeg H A φ k then pureTensor K d (φ.img b) (φ.img c) else tensorZero K d)
                (pureTensor K d (H.idem i) (H.idem j))) =
              tensorFinSum K d (fun _ : Fin A.size => tensorZero K d) := by
            congr 1; funext c; exact hc c
          rw [hceq]
          funext x y; exact finSum_zero K A.size
        have hbeq : tensorFinSum K d (fun b =>
            tensorMul K d H.mul
              (tensorFinSum K d fun c =>
                if A.mul b c = centralHopfDeg H A φ k then pureTensor K d (φ.img b) (φ.img c) else tensorZero K d)
              (pureTensor K d (H.idem i) (H.idem j))) =
            tensorFinSum K d (fun _ : Fin A.size => tensorZero K d) := by
          congr 1; funext b; exact hb b
        rw [hbeq]
        funext x y; exact finSum_zero K A.size
      rw [hzero, tensorMul_zero_right]
  deg_triv := by
    have h1 := congrArg H.counit (centralHopfDeg_spec H A φ H.triv)
    rw [H.counit_mul, H.counit_idem, if_pos rfl, field_mul_one, φ.img_counit] at h1
    by_cases h : centralHopfDeg H A φ H.triv = A.one
    · exact h
    · rw [if_neg h] at h1
      exact False.elim (K.zero_ne_one h1)
  deg_dual i := by
    have h1 := congrArg H.antipode (centralHopfDeg_spec H A φ i)
    rw [H.antipode_mul, H.antipode_idem, φ.img_antipode, ← φ.img_central] at h1
    exact (centralHopfDeg_unique H A φ (H.dual i) (A.inv (centralHopfDeg H A φ i)) h1).symm

lemma repGrading_ext {g1 g2 : RepGrading H A} (h : ∀ i, g1.deg i = g2.deg i) : g1 = g2 := by
  cases g1; cases g2
  congr; funext i; exact h i

lemma centralHopfHom_ext {φ1 φ2 : CentralHopfHom H A} (h : ∀ a, φ1.img a = φ2.img a) : φ1 = φ2 := by
  cases φ1; cases φ2
  congr; funext a; exact h a

def gradingEquivCentralHopf : RepGrading H A ≃ CentralHopfHom H A where
  toFun := toCentralHopf H A
  invFun := fromCentralHopf H A
  left_inv g := by
    apply repGrading_ext
    intro i
    apply (centralHopfDeg_unique H A (toCentralHopf H A g) i (g.deg i) ?_).symm
    change H.mul (gradingToImg H A g (g.deg i)) (H.idem i) = H.idem i
    rw [gradingToImg_mul_idem, if_pos rfl]
  right_inv φ := by
    apply centralHopfHom_ext
    intro a
    calc gradingToImg H A (fromCentralHopf H A φ) a
        = vecFinSum K d (fun i => H.mul (φ.img a) (H.idem i)) := by
            change vecFinSum K d (fun i => if centralHopfDeg H A φ i = a then H.idem i else vecZero K d) = _
            congr 1; funext i
            exact (centralHopf_mul_idem_eq H A φ a i).symm
      _ = H.mul (φ.img a) (vecFinSum K d H.idem) := (hopf_mul_finSum_right H _ _).symm
      _ = H.mul (φ.img a) H.one := by rw [H.idem_sum]
      _ = φ.img a := H.mul_one _

lemma faithful_iff_injective (g : RepGrading H A) :
    g.IsFaithful ↔ (gradingEquivCentralHopf H A g).IsInjective := by
  constructor
  · intro hfaith f hf a
    obtain ⟨i, hi⟩ := hfaith a
    have hmul := congrArg (fun x => H.mul x (H.idem i)) hf
    rw [hopf_mul_zero_left, hopf_mul_finSum_left] at hmul
    have hterm : ∀ b : Fin A.size,
        H.mul (vecSmul K d (f b) (gradingToImg H A g b)) (H.idem i) =
        if b = a then vecSmul K d (f a) (H.idem i) else vecZero K d := by
      intro b
      rw [H.mul_smul_left, gradingToImg_mul_idem, hi]
      by_cases hb : b = a
      · subst hb; simp
      · have hne : a ≠ b := Ne.symm hb
        rw [if_neg hne, if_neg hb]
        funext x; simp [vecSmul, vecZero, field_mul_zero]
    have heq : vecFinSum K d (fun b => H.mul (vecSmul K d (f b) (gradingToImg H A g b)) (H.idem i)) =
        vecFinSum K d (fun b => if b = a then vecSmul K d (f a) (H.idem i) else vecZero K d) := by
      congr 1; funext b; exact hterm b
    change vecFinSum K d (fun b => H.mul (vecSmul K d (f b) (gradingToImg H A g b)) (H.idem i)) = vecZero K d at hmul
    rw [heq, vecFinSum_ite_eq] at hmul
    let _ : DecidableEq K.Carrier := K.decEq
    by_cases hfa : f a = K.zero
    · exact hfa
    · exfalso
      apply H.idem_ne_zero i
      funext x
      have hx := congrFun hmul x
      simp only [vecSmul, vecZero] at hx
      rcases field_eq_zero_of_mul_eq_zero K hx with h0 | h1
      · exact False.elim (hfa h0)
      · exact h1
  · intro hinj a
    have hdec : Decidable (∃ i : Fin H.rank, g.deg i = a) :=
      finExistsDec (fun i => g.deg i = a)
    cases hdec with
    | isTrue h => exact h
    | isFalse hnone =>
      exfalso
      have hzero : gradingToImg H A g a = vecZero K d := by
        simp only [gradingToImg]
        have h : ∀ i : Fin H.rank, (if g.deg i = a then H.idem i else vecZero K d) = vecZero K d := by
          intro i; rw [if_neg fun hi => hnone ⟨i, hi⟩]
        have heq : vecFinSum K d (fun i => if g.deg i = a then H.idem i else vecZero K d) =
            vecFinSum K d (fun _ : Fin H.rank => vecZero K d) := by
          congr 1; funext i; exact h i
        rw [heq, vecFinSum_zero]
      let f : Fin A.size → K.Carrier := fun b => if b = a then K.one else K.zero
      have hsum : vecFinSum K d (fun b => vecSmul K d (f b) ((gradingEquivCentralHopf H A g).img b)) = vecZero K d := by
        have h : ∀ b : Fin A.size,
            vecSmul K d (f b) (gradingToImg H A g b) = vecZero K d := by
          intro b
          by_cases hb : b = a
          · subst hb; rw [hzero]; funext x; simp [vecSmul, vecZero, field_mul_zero]
          · simp only [f, hb, ↓reduceIte]; funext x; simp [vecSmul, vecZero, field_zero_mul]
        have heq : vecFinSum K d (fun b => vecSmul K d (f b) (gradingToImg H A g b)) =
            vecFinSum K d (fun _ : Fin A.size => vecZero K d) := by
          congr 1; funext b; exact h b
        change vecFinSum K d (fun b => vecSmul K d (f b) (gradingToImg H A g b)) = vecZero K d
        rw [heq, vecFinSum_zero]
      have hf := hinj f hsum a
      simp only [f, ↓reduceIte] at hf
      exact K.zero_ne_one hf.symm

lemma faithful_rank_ge (g : RepGrading H A) (hfaith : g.IsFaithful) : A.size ≤ H.rank := by
  let sec : Fin A.size → Fin H.rank := fun a => (finFind (fun i => g.deg i = a) (hfaith a)).1
  have hsec : ∀ a, g.deg (sec a) = a := fun a => (finFind (fun i => g.deg i = a) (hfaith a)).2
  apply fin_card_le_of_inj sec
  intro a b hab
  rw [← hsec a, ← hsec b, hab]

end GradingCenterCorrespondence

/-! ### Section 3: Positive Witness `Fun(G, K)` (instantiated at `Fun(S_3, F_5)`) -/

section FunHopfConstruction

variable (K : FieldData) (G : FinGroup)

def funMul (x y : Vec K G.size) : Vec K G.size := fun g => K.mul (x g) (y g)
def funOne : Vec K G.size := fun _ => K.one
def funDelta (x : Vec K G.size) : Tensor2 K G.size := fun a b => x (G.mul a b)
def funCounit (x : Vec K G.size) : K.Carrier := x G.one
def funAntipode (x : Vec K G.size) : Vec K G.size := fun g => x (G.inv g)

lemma funTensorMul_eq (T1 T2 : Tensor2 K G.size) :
    tensorMul K G.size (funMul K G) T1 T2 = fun i j => K.mul (T1 i j) (T2 i j) := by
  funext i j
  simp only [tensorMul, funMul, vecBasis]
  have h1 : ∀ a : Fin G.size,
      (finSum K fun b => finSum K fun c => finSum K fun e =>
        K.mul (K.mul (T1 a b) (T2 c e))
          (K.mul (K.mul (if i = a then K.one else K.zero) (if i = c then K.one else K.zero))
                 (K.mul (if j = b then K.one else K.zero) (if j = e then K.one else K.zero)))) =
      if a = i then K.mul (T1 i j) (T2 i j) else K.zero := by
    intro a
    by_cases ha : a = i
    · subst ha
      have h2 : ∀ b : Fin G.size,
          (finSum K fun c => finSum K fun e =>
            K.mul (K.mul (T1 a b) (T2 c e))
              (K.mul (K.mul (if a = a then K.one else K.zero) (if a = c then K.one else K.zero))
                     (K.mul (if j = b then K.one else K.zero) (if j = e then K.one else K.zero)))) =
          if b = j then K.mul (T1 a j) (T2 a j) else K.zero := by
        intro b
        by_cases hb : b = j
        · subst hb
          have h3 : ∀ c : Fin G.size,
              (finSum K fun e =>
                K.mul (K.mul (T1 a b) (T2 c e))
                  (K.mul (K.mul (if a = a then K.one else K.zero) (if a = c then K.one else K.zero))
                         (K.mul (if b = b then K.one else K.zero) (if b = e then K.one else K.zero)))) =
              if c = a then K.mul (T1 a b) (T2 a b) else K.zero := by
            intro c
            by_cases hc : c = a
            · subst hc
              have h4 : ∀ e : Fin G.size,
                  K.mul (K.mul (T1 c b) (T2 c e))
                    (K.mul (K.mul (if c = c then K.one else K.zero) (if c = c then K.one else K.zero))
                           (K.mul (if b = b then K.one else K.zero) (if b = e then K.one else K.zero))) =
                  if e = b then K.mul (T1 c b) (T2 c b) else K.zero := by
                intro e
                by_cases he : e = b
                · subst he; simp [K.one_mul, field_mul_one]
                · have hne : b ≠ e := Ne.symm he
                  simp [he, hne, field_mul_zero]
              rw [finSum_congr K h4, finSum_ite_eq, if_pos rfl]
            · have hne : a ≠ c := Ne.symm hc
              have h4 : ∀ e : Fin G.size,
                  K.mul (K.mul (T1 a b) (T2 c e))
                    (K.mul (K.mul (if a = a then K.one else K.zero) (if a = c then K.one else K.zero))
                           (K.mul (if b = b then K.one else K.zero) (if b = e then K.one else K.zero))) = K.zero := by
                intro e; simp [hne, field_mul_zero, field_zero_mul]
              rw [finSum_congr K h4, finSum_zero, if_neg hc]
          rw [finSum_congr K h3, finSum_ite_eq, if_pos rfl]
        · have hne : j ≠ b := Ne.symm hb
          have h3 : ∀ c : Fin G.size,
              (finSum K fun e =>
                K.mul (K.mul (T1 a b) (T2 c e))
                  (K.mul (K.mul (if a = a then K.one else K.zero) (if a = c then K.one else K.zero))
                         (K.mul (if j = b then K.one else K.zero) (if j = e then K.one else K.zero)))) = K.zero := by
            intro c
            have h4 : ∀ e : Fin G.size,
                K.mul (K.mul (T1 a b) (T2 c e))
                  (K.mul (K.mul (if a = a then K.one else K.zero) (if a = c then K.one else K.zero))
                         (K.mul (if j = b then K.one else K.zero) (if j = e then K.one else K.zero))) = K.zero := by
              intro e; simp [hne, field_zero_mul, field_mul_zero]
            rw [finSum_congr K h4, finSum_zero]
          rw [finSum_congr K h3, finSum_zero, if_neg hb]
      rw [finSum_congr K h2, finSum_ite_eq, if_pos rfl]
    · have hne : i ≠ a := Ne.symm ha
      have h2 : ∀ b : Fin G.size,
          (finSum K fun c => finSum K fun e =>
            K.mul (K.mul (T1 a b) (T2 c e))
              (K.mul (K.mul (if i = a then K.one else K.zero) (if i = c then K.one else K.zero))
                     (K.mul (if j = b then K.one else K.zero) (if j = e then K.one else K.zero)))) = K.zero := by
        intro b
        have h3 : ∀ c : Fin G.size,
            (finSum K fun e =>
              K.mul (K.mul (T1 a b) (T2 c e))
                (K.mul (K.mul (if i = a then K.one else K.zero) (if i = c then K.one else K.zero))
                       (K.mul (if j = b then K.one else K.zero) (if j = e then K.one else K.zero)))) = K.zero := by
          intro c
          have h4 : ∀ e : Fin G.size,
              K.mul (K.mul (T1 a b) (T2 c e))
                (K.mul (K.mul (if i = a then K.one else K.zero) (if i = c then K.one else K.zero))
                       (K.mul (if j = b then K.one else K.zero) (if j = e then K.one else K.zero))) = K.zero := by
            intro e; simp [hne, field_zero_mul, field_mul_zero]
          rw [finSum_congr K h4, finSum_zero]
        rw [finSum_congr K h3, finSum_zero]
      rw [finSum_congr K h2, finSum_zero, if_neg ha]
  rw [finSum_congr K h1, finSum_ite_eq]

def FunHopf : SplitSemisimpleHopf K G.size where
  mul := funMul K G
  one := funOne K G
  delta := funDelta K G
  counit := funCounit K G
  antipode := funAntipode K G
  mul_assoc x y z := by funext g; exact K.mul_assoc (x g) (y g) (z g)
  one_mul x := by funext g; exact K.one_mul (x g)
  mul_one x := by funext g; exact field_mul_one K (x g)
  mul_add_left x y z := by funext g; exact field_right_distrib K (x g) (y g) (z g)
  mul_add_right x y z := by funext g; exact K.left_distrib (x g) (y g) (z g)
  mul_smul_left c x y := by funext g; exact K.mul_assoc c (x g) (y g)
  mul_smul_right c x y := by
    funext g; simp only [funMul, vecSmul]
    rw [← K.mul_assoc, K.mul_comm (x g) c, K.mul_assoc]
  delta_add x y := by funext a b; rfl
  delta_smul c x := by funext a b; rfl
  delta_one := by funext a b; exact (K.one_mul K.one).symm
  delta_mul x y := by rw [funTensorMul_eq]; funext a b; rfl
  delta_coassoc x i j k := by
    simp only [funDelta, vecBasis]
    have hL : ∀ a : Fin G.size, K.mul (x (G.mul a k)) (if G.mul i j = a then K.one else K.zero) =
        if a = G.mul i j then x (G.mul a k) else K.zero := by
      intro a; by_cases h : a = G.mul i j
      · subst h; simp [field_mul_one]
      · have hne : G.mul i j ≠ a := Ne.symm h; simp [h, hne, field_mul_zero]
    have hR : ∀ b : Fin G.size, K.mul (x (G.mul i b)) (if G.mul j k = b then K.one else K.zero) =
        if b = G.mul j k then x (G.mul i b) else K.zero := by
      intro b; by_cases h : b = G.mul j k
      · subst h; simp [field_mul_one]
      · have hne : G.mul j k ≠ b := Ne.symm h; simp [h, hne, field_mul_zero]
    rw [finSum_congr K hL, finSum_ite_eq, finSum_congr K hR, finSum_ite_eq, G.mul_assoc]
  counit_add x y := rfl
  counit_smul c x := rfl
  counit_one := rfl
  counit_mul x y := rfl
  counit_left x i := by
    simp only [funCounit, vecBasis, funDelta]
    have h : ∀ a : Fin G.size, K.mul (if G.one = a then K.one else K.zero) (x (G.mul a i)) =
        if a = G.one then x (G.mul a i) else K.zero := by
      intro a; by_cases ha : a = G.one
      · subst ha; simp [K.one_mul]
      · have hne : G.one ≠ a := Ne.symm ha; simp [ha, hne, field_zero_mul]
    rw [finSum_congr K h, finSum_ite_eq, G.one_mul]
  counit_right x i := by
    simp only [funCounit, vecBasis, funDelta]
    have h : ∀ b : Fin G.size, K.mul (x (G.mul i b)) (if G.one = b then K.one else K.zero) =
        if b = G.one then x (G.mul i b) else K.zero := by
      intro b; by_cases hb : b = G.one
      · subst hb; simp [field_mul_one]
      · have hne : G.one ≠ b := Ne.symm hb; simp [hb, hne, field_mul_zero]
    rw [finSum_congr K h, finSum_ite_eq, G.mul_one]
  antipode_add x y := by funext g; rfl
  antipode_smul c x := by funext g; rfl
  antipode_one := by funext g; rfl
  antipode_mul x y := by funext g; exact K.mul_comm (x (G.inv g)) (y (G.inv g))
  antipode_left x := by
    funext g
    simp only [vecFinSum, vecSmul, funMul, funAntipode, vecBasis, funDelta, funCounit, funOne]
    have h1 : ∀ a : Fin G.size,
        (finSum K fun b => K.mul (x (G.mul a b))
          (K.mul (if G.inv g = a then K.one else K.zero) (if g = b then K.one else K.zero))) =
        if a = G.inv g then x G.one else K.zero := by
      intro a
      by_cases ha : a = G.inv g
      · subst ha
        have h2 : ∀ b : Fin G.size,
            K.mul (x (G.mul (G.inv g) b))
              (K.mul (if G.inv g = G.inv g then K.one else K.zero) (if g = b then K.one else K.zero)) =
            if b = g then x G.one else K.zero := by
          intro b
          by_cases hb : b = g
          · subst hb; simp [G.mul_left_inv, K.one_mul, field_mul_one]
          · have hne : g ≠ b := Ne.symm hb; simp [hb, hne, field_mul_zero]
        rw [finSum_congr K h2, finSum_ite_eq, if_pos rfl]
      · have hne : G.inv g ≠ a := Ne.symm ha
        have h2 : ∀ b : Fin G.size,
            K.mul (x (G.mul a b))
              (K.mul (if G.inv g = a then K.one else K.zero) (if g = b then K.one else K.zero)) = K.zero := by
          intro b; simp [hne, field_zero_mul, field_mul_zero]
        rw [finSum_congr K h2, finSum_zero, if_neg ha]
    rw [finSum_congr K h1, finSum_ite_eq, field_mul_one]
  antipode_right x := by
    funext g
    simp only [vecFinSum, vecSmul, funMul, funAntipode, vecBasis, funDelta, funCounit, funOne]
    have h1 : ∀ a : Fin G.size,
        (finSum K fun b => K.mul (x (G.mul a b))
          (K.mul (if g = a then K.one else K.zero) (if G.inv g = b then K.one else K.zero))) =
        if a = g then x G.one else K.zero := by
      intro a
      by_cases ha : a = g
      · subst ha
        have h2 : ∀ b : Fin G.size,
            K.mul (x (G.mul a b))
              (K.mul (if a = a then K.one else K.zero) (if G.inv a = b then K.one else K.zero)) =
            if b = G.inv a then x G.one else K.zero := by
          intro b
          by_cases hb : b = G.inv a
          · subst hb; simp [G.mul_right_inv, K.one_mul, field_mul_one]
          · have hne : G.inv a ≠ b := Ne.symm hb; simp [hb, hne, field_mul_zero]
        rw [finSum_congr K h2, finSum_ite_eq, if_pos rfl]
      · have hne : g ≠ a := Ne.symm ha
        have h2 : ∀ b : Fin G.size,
            K.mul (x (G.mul a b))
              (K.mul (if g = a then K.one else K.zero) (if G.inv g = b then K.one else K.zero)) = K.zero := by
          intro b; simp [hne, field_zero_mul, field_mul_zero]
        rw [finSum_congr K h2, finSum_zero, if_neg ha]
    rw [finSum_congr K h1, finSum_ite_eq, field_mul_one]
  rank := G.size
  idem := vecBasis K G.size
  idem_central i x := by funext g; exact K.mul_comm _ _
  idem_ne_zero i h := by
    have h1 := congrFun h i
    simp only [vecBasis, vecZero, ↓reduceIte] at h1
    exact K.zero_ne_one h1.symm
  idem_orth i j := by
    funext g
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      simp only [funMul, vecBasis]
      by_cases hgi : g = i
      · subst hgi; rw [if_pos rfl, K.one_mul]
      · rw [if_neg hgi, field_zero_mul]
    · rw [if_neg hij]
      simp only [funMul, vecBasis, vecZero]
      by_cases hgi : g = i
      · subst hgi; rw [if_pos rfl, if_neg hij, field_mul_zero]
      · rw [if_neg hgi, field_zero_mul]
  idem_sum := by
    funext g
    simp only [vecFinSum, vecBasis, funOne]
    have h : ∀ i : Fin G.size, (if g = i then K.one else K.zero) = if i = g then K.one else K.zero := by
      intro i; by_cases h : i = g
      · subst h; rw [if_pos rfl]
      · have h' : g ≠ i := Ne.symm h; rw [if_neg h', if_neg h]
    rw [finSum_congr K h, finSum_ite_eq]
  center_span z _ := ⟨z, vec_eq_finSum_basis z⟩
  triv := G.one
  counit_idem i := by
    simp only [funCounit, vecBasis]
    by_cases h : i = G.one
    · subst h; rw [if_pos rfl]
    · have h' : G.one ≠ i := Ne.symm h; rw [if_neg h', if_neg h]
  dual := G.inv
  antipode_idem i := by
    funext g
    simp only [funAntipode, vecBasis]
    by_cases h : g = G.inv i
    · subst h; rw [group_inv_inv, if_pos rfl, if_pos rfl]
    · have hne : G.inv g ≠ i := fun heq => h (by rw [← heq, group_inv_inv])
      rw [if_neg hne, if_neg h]

lemma funHopf_isFunHopf : IsFunHopf K G (FunHopf K G) :=
  ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

def funHopfFaithfulGrading : RepGrading (FunHopf K G) G where
  deg := id
  deg_mul i j k hfus := by
    cases decEq k (G.mul i j) with
    | isTrue h => exact h
    | isFalse h =>
      exfalso
      apply hfus
      change tensorMul K G.size (funMul K G) (funDelta K G (vecBasis K G.size k))
        (pureTensor K G.size (vecBasis K G.size i) (vecBasis K G.size j)) = tensorZero K G.size
      rw [funTensorMul_eq]
      funext a b
      simp only [funDelta, pureTensor, vecBasis, tensorZero]
      cases decEq a i with
      | isTrue hai =>
        subst hai
        cases decEq b j with
        | isTrue hbj =>
          subst hbj
          have hne : G.mul a b ≠ k := Ne.symm h
          rw [if_neg hne, field_zero_mul]
        | isFalse hbj => rw [if_neg hbj, field_mul_zero, field_mul_zero]
      | isFalse hai => rw [if_neg hai, field_zero_mul, field_mul_zero]
  deg_triv := rfl
  deg_dual _ := rfl

lemma funHopf_has_faithful : ∃ g : RepGrading (FunHopf K G) G, g.IsFaithful :=
  ⟨funHopfFaithfulGrading K G, fun a => ⟨a, rfl⟩⟩

end FunHopfConstruction

/-! ### Section 4: Negative Witness `F_5[S_3]` (only trivial gradings, no faithful `Z/2Z`-grading) -/

section GroupHopfConstruction

variable (K : FieldData) (G : FinGroup)

def grpMul (x y : Vec K G.size) : Vec K G.size :=
  fun k => finSum K (fun a => K.mul (x a) (y (G.mul (G.inv a) k)))

def grpOne : Vec K G.size :=
  fun g => if g = G.one then K.one else K.zero

def grpDelta (x : Vec K G.size) : Tensor2 K G.size :=
  fun a b => if a = b then x a else K.zero

def grpCounit (x : Vec K G.size) : K.Carrier := finSum K x

def grpAntipode (x : Vec K G.size) : Vec K G.size := fun g => x (G.inv g)

lemma grpMul_basis (a b : Fin G.size) :
    grpMul K G (vecBasis K G.size a) (vecBasis K G.size b) = vecBasis K G.size (G.mul a b) := by
  funext k
  simp only [grpMul, vecBasis]
  have h : ∀ u : Fin G.size,
      K.mul (if u = a then K.one else K.zero) (if G.mul (G.inv u) k = b then K.one else K.zero) =
      if u = a then (if k = G.mul a b then K.one else K.zero) else K.zero := by
    intro u
    by_cases hu : u = a
    · subst hu
      rw [if_pos rfl, if_pos rfl, K.one_mul]
      by_cases hk : k = G.mul u b
      · subst hk; rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, if_pos rfl, if_pos rfl]
      · have hne : G.mul (G.inv u) k ≠ b := fun heq => hk (by rw [← heq, ← G.mul_assoc, G.mul_right_inv, G.one_mul])
        rw [if_neg hne, if_neg hk]
    · rw [if_neg hu, if_neg hu, field_zero_mul]
  rw [finSum_congr K h, finSum_ite_eq]

lemma grpMul_assoc (x y z : Vec K G.size) :
    grpMul K G (grpMul K G x y) z = grpMul K G x (grpMul K G y z) := by
  funext k
  simp only [grpMul]
  have hL : ∀ u : Fin G.size,
      K.mul (finSum K fun a => K.mul (x a) (y (G.mul (G.inv a) u))) (z (G.mul (G.inv u) k)) =
      finSum K (fun a => K.mul (K.mul (x a) (y (G.mul (G.inv a) u))) (z (G.mul (G.inv u) k))) :=
    fun u => (finSum_smul_right K _ _).symm
  rw [finSum_congr K hL, finSum_swap]
  apply finSum_congr
  intro a
  rw [← finSum_smul_left]
  have hR : ∀ b : Fin G.size,
      K.mul (x a) (K.mul (y b) (z (G.mul (G.inv b) (G.mul (G.inv a) k)))) =
      K.mul (K.mul (x a) (y (G.mul (G.inv a) (G.mul a b)))) (z (G.mul (G.inv (G.mul a b)) k)) := by
    intro b
    rw [K.mul_assoc, ← G.mul_assoc (G.inv a) a b, G.mul_left_inv, G.one_mul,
        group_inv_mul, G.mul_assoc]
  rw [finSum_congr K hR]
  exact (finSum_bij K (fun b => G.mul a b) (fun u => G.mul (G.inv a) u)
    (fun b => by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul])
    (fun u => by rw [← G.mul_assoc, G.mul_right_inv, G.one_mul])
    (fun u => K.mul (K.mul (x a) (y (G.mul (G.inv a) u))) (z (G.mul (G.inv u) k)))).symm

lemma grpOne_mul (x : Vec K G.size) : grpMul K G (grpOne K G) x = x := by
  funext k
  simp only [grpMul, grpOne]
  have h : ∀ a : Fin G.size,
      K.mul (if a = G.one then K.one else K.zero) (x (G.mul (G.inv a) k)) =
      if a = G.one then x k else K.zero := by
    intro a; by_cases ha : a = G.one
    · subst ha; rw [if_pos rfl, if_pos rfl, K.one_mul, group_inv_one, G.one_mul]
    · rw [if_neg ha, if_neg ha, field_zero_mul]
  rw [finSum_congr K h, finSum_ite_eq]

lemma grpMul_one (x : Vec K G.size) : grpMul K G x (grpOne K G) = x := by
  funext k
  simp only [grpMul, grpOne]
  have h : ∀ a : Fin G.size,
      K.mul (x a) (if G.mul (G.inv a) k = G.one then K.one else K.zero) =
      if a = k then x a else K.zero := by
    intro a; by_cases ha : a = k
    · subst ha; rw [G.mul_left_inv, if_pos rfl, if_pos rfl, field_mul_one]
    · have hne : G.mul (G.inv a) k ≠ G.one := fun heq => ha (by
        calc a = G.mul a G.one := (G.mul_one a).symm
          _ = G.mul a (G.mul (G.inv a) k) := by rw [heq]
          _ = k := by rw [← G.mul_assoc, G.mul_right_inv, G.one_mul])
      rw [if_neg hne, if_neg ha, field_mul_zero]
  rw [finSum_congr K h]
  exact finSum_ite_eq K k x

lemma grpTensorMul_eq (T1 T2 : Tensor2 K G.size) :
    tensorMul K G.size (grpMul K G) T1 T2 =
      fun i j => finSum K fun a => finSum K fun b =>
        K.mul (T1 a b) (T2 (G.mul (G.inv a) i) (G.mul (G.inv b) j)) := by
  funext i j
  simp only [tensorMul, grpMul_basis, vecBasis]
  apply finSum_congr; intro a
  apply finSum_congr; intro b
  have h1 : ∀ c : Fin G.size,
      (finSum K fun e =>
        K.mul (K.mul (T1 a b) (T2 c e))
          (K.mul (if i = G.mul a c then K.one else K.zero) (if j = G.mul b e then K.one else K.zero))) =
      if c = G.mul (G.inv a) i then K.mul (T1 a b) (T2 (G.mul (G.inv a) i) (G.mul (G.inv b) j)) else K.zero := by
    intro c
    by_cases hc : c = G.mul (G.inv a) i
    · subst hc
      rw [← G.mul_assoc, G.mul_right_inv, G.one_mul, if_pos rfl, if_pos rfl]
      have h2 : ∀ e : Fin G.size,
          K.mul (K.mul (T1 a b) (T2 (G.mul (G.inv a) i) e))
            (K.mul K.one (if j = G.mul b e then K.one else K.zero)) =
          if e = G.mul (G.inv b) j then K.mul (T1 a b) (T2 (G.mul (G.inv a) i) e) else K.zero := by
        intro e
        by_cases he : e = G.mul (G.inv b) j
        · subst he
          rw [← G.mul_assoc, G.mul_right_inv, G.one_mul, if_pos rfl, if_pos rfl, K.one_mul, field_mul_one]
        · have hne : j ≠ G.mul b e := fun heq => he (by rw [heq, ← G.mul_assoc, G.mul_left_inv, G.one_mul])
          rw [if_neg hne, if_neg he, field_mul_zero, field_mul_zero]
      rw [finSum_congr K h2, finSum_ite_eq]
    · have hne : i ≠ G.mul a c := fun heq => hc (by rw [heq, ← G.mul_assoc, G.mul_left_inv, G.one_mul])
      have h2 : ∀ e : Fin G.size,
          K.mul (K.mul (T1 a b) (T2 c e))
            (K.mul (if i = G.mul a c then K.one else K.zero) (if j = G.mul b e then K.one else K.zero)) = K.zero := by
        intro e; rw [if_neg hne, field_zero_mul, field_mul_zero]
      rw [finSum_congr K h2, finSum_zero, if_neg hc]
  rw [finSum_congr K h1, finSum_ite_eq]

lemma grpDelta_mul (x y : Vec K G.size) :
    grpDelta K G (grpMul K G x y) = tensorMul K G.size (grpMul K G) (grpDelta K G x) (grpDelta K G y) := by
  rw [grpTensorMul_eq]
  funext i j
  simp only [grpDelta, grpMul]
  have h1 : ∀ a : Fin G.size,
      (finSum K fun b =>
        K.mul (if a = b then x a else K.zero)
          (if G.mul (G.inv a) i = G.mul (G.inv b) j then y (G.mul (G.inv a) i) else K.zero)) =
      if i = j then K.mul (x a) (y (G.mul (G.inv a) i)) else K.zero := by
    intro a
    have h2 : ∀ b : Fin G.size,
        K.mul (if a = b then x a else K.zero)
          (if G.mul (G.inv a) i = G.mul (G.inv b) j then y (G.mul (G.inv a) i) else K.zero) =
        if b = a then (if i = j then K.mul (x a) (y (G.mul (G.inv a) i)) else K.zero) else K.zero := by
      intro b
      by_cases hb : b = a
      · subst hb
        rw [if_pos rfl, if_pos rfl]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl]
        · have hne : G.mul (G.inv b) i ≠ G.mul (G.inv b) j := fun heq => hij (group_mul_left_cancel G heq)
          rw [if_neg hne, if_neg hij, field_mul_zero]
      · have hne : a ≠ b := Ne.symm hb
        rw [if_neg hne, if_neg hb, field_zero_mul]
    rw [finSum_congr K h2, finSum_ite_eq]
  rw [finSum_congr K h1]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
  · simp only [hij, ↓reduceIte, finSum_zero]

lemma grpCounit_mul (x y : Vec K G.size) :
    grpCounit K G (grpMul K G x y) = K.mul (grpCounit K G x) (grpCounit K G y) := by
  change finSum K (fun k => finSum K (fun a => K.mul (x a) (y (G.mul (G.inv a) k)))) =
      K.mul (finSum K x) (finSum K y)
  rw [finSum_swap K, ← finSum_smul_right K x (finSum K y)]
  apply finSum_congr
  intro a
  rw [finSum_smul_left]
  congr 1
  exact finSum_bij K (fun k => G.mul (G.inv a) k) (fun u => G.mul a u)
    (fun k => by rw [← G.mul_assoc, G.mul_right_inv, G.one_mul])
    (fun u => by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]) y

lemma grpAntipode_mul (x y : Vec K G.size) :
    grpAntipode K G (grpMul K G x y) = grpMul K G (grpAntipode K G y) (grpAntipode K G x) := by
  funext g
  simp only [grpAntipode, grpMul]
  have h : ∀ a : Fin G.size,
      K.mul (x a) (y (G.mul (G.inv a) (G.inv g))) =
      K.mul (y (G.inv (G.mul g a))) (x (G.inv (G.mul (G.inv (G.mul g a)) g))) := by
    intro a
    have hinv : G.inv (G.mul (G.inv (G.mul g a)) g) = a := by
      calc G.inv (G.mul (G.inv (G.mul g a)) g)
          = G.mul (G.inv g) (G.inv (G.inv (G.mul g a))) := group_inv_mul G _ _
        _ = G.mul (G.inv g) (G.mul g a) := by rw [group_inv_inv]
        _ = G.mul (G.mul (G.inv g) g) a := (G.mul_assoc _ _ _).symm
        _ = a := by rw [G.mul_left_inv, G.one_mul]
    rw [hinv, group_inv_mul, K.mul_comm]
  rw [finSum_congr K h]
  exact finSum_bij K (fun a => G.mul g a) (fun b => G.mul (G.inv g) b)
    (fun a => by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul])
    (fun b => by rw [← G.mul_assoc, G.mul_right_inv, G.one_mul])
    (fun b => K.mul (y (G.inv b)) (x (G.inv (G.mul (G.inv b) g))))

/-! ### Concrete Wedderburn idempotents for `F_5[S_3]` -/

def s3Idem : Fin 3 → Vec F5Field S3Group.size
  | ⟨0, _⟩ => fun _ => ⟨1, by decide⟩
  | ⟨1, _⟩ => fun g => if g.val < 3 then ⟨1, by decide⟩ else ⟨4, by decide⟩
  | ⟨2, _⟩ => fun g => match g.val with
      | 0 => ⟨4, by decide⟩
      | 1 => ⟨3, by decide⟩
      | 2 => ⟨3, by decide⟩
      | _ => ⟨0, by decide⟩

lemma s3Idem_central_basis : ∀ (i : Fin 3) (a : Fin S3Group.size) (k : Fin S3Group.size),
    grpMul F5Field S3Group (s3Idem i) (vecBasis F5Field S3Group.size a) k =
    grpMul F5Field S3Group (vecBasis F5Field S3Group.size a) (s3Idem i) k := by
  intro i a k
  apply Fin.ext
  revert k; revert a; revert i; decide

lemma s3Idem_central (i : Fin 3) (x : Vec F5Field S3Group.size) :
    grpMul F5Field S3Group (s3Idem i) x = grpMul F5Field S3Group x (s3Idem i) := by
  have hx := vec_eq_finSum_basis x
  have hmul_add_L : ∀ u v w : Vec F5Field S3Group.size,
      grpMul F5Field S3Group (vecAdd F5Field S3Group.size u v) w =
      vecAdd F5Field S3Group.size (grpMul F5Field S3Group u w) (grpMul F5Field S3Group v w) := by
    intro u v w; funext k; simp only [grpMul, vecAdd]
    have h : ∀ a, F5Field.mul (F5Field.add (u a) (v a)) (w (S3Group.mul (S3Group.inv a) k)) =
        F5Field.add (F5Field.mul (u a) (w (S3Group.mul (S3Group.inv a) k)))
                    (F5Field.mul (v a) (w (S3Group.mul (S3Group.inv a) k))) :=
      fun a => field_right_distrib F5Field _ _ _
    rw [finSum_congr F5Field h, finSum_add]
  have hmul_add_R : ∀ u v w : Vec F5Field S3Group.size,
      grpMul F5Field S3Group u (vecAdd F5Field S3Group.size v w) =
      vecAdd F5Field S3Group.size (grpMul F5Field S3Group u v) (grpMul F5Field S3Group u w) := by
    intro u v w; funext k; simp only [grpMul, vecAdd]
    have h : ∀ a, F5Field.mul (u a) (F5Field.add (v (S3Group.mul (S3Group.inv a) k)) (w (S3Group.mul (S3Group.inv a) k))) =
        F5Field.add (F5Field.mul (u a) (v (S3Group.mul (S3Group.inv a) k)))
                    (F5Field.mul (u a) (w (S3Group.mul (S3Group.inv a) k))) :=
      fun a => F5Field.left_distrib _ _ _
    rw [finSum_congr F5Field h, finSum_add]
  have hmul_smul_L : ∀ c u v, grpMul F5Field S3Group (vecSmul F5Field S3Group.size c u) v = vecSmul F5Field S3Group.size c (grpMul F5Field S3Group u v) := by
    intro c u v; funext k; simp only [grpMul, vecSmul]
    have h : ∀ a, F5Field.mul (F5Field.mul c (u a)) (v (S3Group.mul (S3Group.inv a) k)) =
        F5Field.mul c (F5Field.mul (u a) (v (S3Group.mul (S3Group.inv a) k))) := fun a => F5Field.mul_assoc _ _ _
    rw [finSum_congr F5Field h, finSum_smul_left]
  have hmul_smul_R : ∀ c u v, grpMul F5Field S3Group u (vecSmul F5Field S3Group.size c v) = vecSmul F5Field S3Group.size c (grpMul F5Field S3Group u v) := by
    intro c u v; funext k; simp only [grpMul, vecSmul]
    have h : ∀ a, F5Field.mul (u a) (F5Field.mul c (v (S3Group.mul (S3Group.inv a) k))) =
        F5Field.mul c (F5Field.mul (u a) (v (S3Group.mul (S3Group.inv a) k))) := by
      intro a; rw [← F5Field.mul_assoc, F5Field.mul_comm (u a) c, F5Field.mul_assoc]
    rw [finSum_congr F5Field h, finSum_smul_left]
  have hfin_L : ∀ {n} (f : Fin n → Vec F5Field S3Group.size) y,
      grpMul F5Field S3Group (vecFinSum F5Field S3Group.size f) y = vecFinSum F5Field S3Group.size (fun a => grpMul F5Field S3Group (f a) y) := by
    intro n; induction n with
    | zero => intro _ y; funext k; simp only [grpMul, vecFinSum, finSum, field_zero_mul, finSum_zero]
    | succ n ih =>
      intro f y
      have h1 : vecFinSum F5Field S3Group.size f =
          vecAdd F5Field S3Group.size (f ⟨0, Nat.zero_lt_succ n⟩)
            (vecFinSum F5Field S3Group.size (fun j => f j.succ)) := rfl
      rw [h1, hmul_add_L, ih]; rfl
  have hfin_R : ∀ {n} x (f : Fin n → Vec F5Field S3Group.size),
      grpMul F5Field S3Group x (vecFinSum F5Field S3Group.size f) = vecFinSum F5Field S3Group.size (fun a => grpMul F5Field S3Group x (f a)) := by
    intro n; induction n with
    | zero => intro x _; funext k; simp only [grpMul, vecFinSum, finSum, field_mul_zero, finSum_zero]
    | succ n ih =>
      intro x f
      have h1 : vecFinSum F5Field S3Group.size f =
          vecAdd F5Field S3Group.size (f ⟨0, Nat.zero_lt_succ n⟩)
            (vecFinSum F5Field S3Group.size (fun j => f j.succ)) := rfl
      rw [h1, hmul_add_R, ih]; rfl
  calc grpMul F5Field S3Group (s3Idem i) x
      = grpMul F5Field S3Group (s3Idem i)
          (vecFinSum F5Field S3Group.size fun a => vecSmul F5Field S3Group.size (x a) (vecBasis F5Field S3Group.size a)) :=
        congrArg (grpMul F5Field S3Group (s3Idem i)) hx
    _ = vecFinSum F5Field S3Group.size fun a => grpMul F5Field S3Group (s3Idem i) (vecSmul F5Field S3Group.size (x a) (vecBasis F5Field S3Group.size a)) :=
        hfin_R _ _
    _ = vecFinSum F5Field S3Group.size fun a => grpMul F5Field S3Group (vecSmul F5Field S3Group.size (x a) (vecBasis F5Field S3Group.size a)) (s3Idem i) := by
        congr 1; funext a
        rw [hmul_smul_R, hmul_smul_L]
        congr 1; funext k; exact s3Idem_central_basis i a k
    _ = grpMul F5Field S3Group
          (vecFinSum F5Field S3Group.size fun a => vecSmul F5Field S3Group.size (x a) (vecBasis F5Field S3Group.size a)) (s3Idem i) :=
        (hfin_L _ _).symm
    _ = grpMul F5Field S3Group x (s3Idem i) :=
        congrArg (fun y => grpMul F5Field S3Group y (s3Idem i)) hx.symm

lemma s3_center_class_eq (z : Vec F5Field S3Group.size)
    (hz : ∀ x, grpMul F5Field S3Group z x = grpMul F5Field S3Group x z) :
    z ⟨1, by decide⟩ = z ⟨2, by decide⟩ ∧
    z ⟨3, by decide⟩ = z ⟨4, by decide⟩ ∧
    z ⟨4, by decide⟩ = z ⟨5, by decide⟩ := by
  have hcomm : ∀ a k : Fin S3Group.size,
      z (S3Group.mul k (S3Group.inv a)) = z (S3Group.mul (S3Group.inv a) k) := by
    intro a k
    have h1 := congrFun (hz (vecBasis F5Field S3Group.size a)) k
    simp only [grpMul, vecBasis] at h1
    have hL : ∀ u : Fin S3Group.size,
        F5Field.mul (z u) (if S3Group.mul (S3Group.inv u) k = a then F5Field.one else F5Field.zero) =
        if u = S3Group.mul k (S3Group.inv a) then z u else F5Field.zero := by
      intro u
      by_cases hu : u = S3Group.mul k (S3Group.inv a)
      · subst hu
        rw [group_inv_mul, group_inv_inv, S3Group.mul_assoc, S3Group.mul_left_inv, S3Group.mul_one,
            if_pos rfl, if_pos rfl, field_mul_one]
      · have hne : S3Group.mul (S3Group.inv u) k ≠ a := fun heq => hu (by
          calc u = S3Group.mul u (S3Group.mul a (S3Group.inv a)) := by rw [S3Group.mul_right_inv, S3Group.mul_one]
            _ = S3Group.mul (S3Group.mul u a) (S3Group.inv a) := (S3Group.mul_assoc u a (S3Group.inv a)).symm
            _ = S3Group.mul (S3Group.mul u (S3Group.mul (S3Group.inv u) k)) (S3Group.inv a) := by rw [← heq]
            _ = S3Group.mul (S3Group.mul (S3Group.mul u (S3Group.inv u)) k) (S3Group.inv a) :=
                congrArg (fun t => S3Group.mul t (S3Group.inv a)) (S3Group.mul_assoc u (S3Group.inv u) k).symm
            _ = S3Group.mul k (S3Group.inv a) := by rw [S3Group.mul_right_inv, S3Group.one_mul])
        rw [if_neg hne, if_neg hu, field_mul_zero]
    have hR : ∀ u : Fin S3Group.size,
        F5Field.mul (if u = a then F5Field.one else F5Field.zero) (z (S3Group.mul (S3Group.inv u) k)) =
        if u = a then z (S3Group.mul (S3Group.inv u) k) else F5Field.zero := by
      intro u; by_cases hu : u = a
      · subst hu; rw [if_pos rfl, if_pos rfl, F5Field.one_mul]
      · rw [if_neg hu, if_neg hu, field_zero_mul]
    rw [finSum_congr F5Field hL, finSum_ite_eq F5Field (S3Group.mul k (S3Group.inv a)) z, finSum_congr F5Field hR, finSum_ite_eq] at h1
    exact h1
  refine ⟨?_, ?_, ?_⟩
  · exact hcomm ⟨3, by decide⟩ ⟨4, by decide⟩
  · exact hcomm ⟨1, by decide⟩ ⟨5, by decide⟩
  · exact hcomm ⟨1, by decide⟩ ⟨3, by decide⟩

lemma s3_center_span_aux : ∀ (z0 z1 z3 : Fin 5) (k : Fin S3Group.size),
    let z : Vec F5Field S3Group.size := fun g => match g.val with
      | 0 => z0 | 1 => z1 | 2 => z1 | _ => z3
    let c0 := F5Field.add z0 (F5Field.add (F5Field.mul ⟨2, by decide⟩ z1) (F5Field.mul ⟨3, by decide⟩ z3))
    let c1 := F5Field.add z0 (F5Field.add (F5Field.mul ⟨2, by decide⟩ z1) (F5Field.mul ⟨2, by decide⟩ z3))
    let c2 := F5Field.add z0 (F5Field.neg z1)
    let c : Fin 3 → Fin 5 := fun i => match i.val with | 0 => c0 | 1 => c1 | _ => c2
    z k = vecFinSum F5Field S3Group.size (fun i => vecSmul F5Field S3Group.size (c i) (s3Idem i)) k := by
  intro z0 z1 z3 k
  apply Fin.ext
  revert k; revert z3; revert z1; revert z0; decide

def GroupS3Hopf : SplitSemisimpleHopf F5Field S3Group.size where
  mul := grpMul F5Field S3Group
  one := grpOne F5Field S3Group
  delta := grpDelta F5Field S3Group
  counit := grpCounit F5Field S3Group
  antipode := grpAntipode F5Field S3Group
  mul_assoc := grpMul_assoc F5Field S3Group
  one_mul := grpOne_mul F5Field S3Group
  mul_one := grpMul_one F5Field S3Group
  mul_add_left x y z := by
    funext k; simp only [grpMul, vecAdd]
    have h : ∀ a, F5Field.mul (F5Field.add (x a) (y a)) (z (S3Group.mul (S3Group.inv a) k)) =
        F5Field.add (F5Field.mul (x a) (z (S3Group.mul (S3Group.inv a) k)))
                    (F5Field.mul (y a) (z (S3Group.mul (S3Group.inv a) k))) :=
      fun a => field_right_distrib F5Field _ _ _
    rw [finSum_congr F5Field h, finSum_add]
  mul_add_right x y z := by
    funext k; simp only [grpMul, vecAdd]
    have h : ∀ a, F5Field.mul (x a) (F5Field.add (y (S3Group.mul (S3Group.inv a) k)) (z (S3Group.mul (S3Group.inv a) k))) =
        F5Field.add (F5Field.mul (x a) (y (S3Group.mul (S3Group.inv a) k)))
                    (F5Field.mul (x a) (z (S3Group.mul (S3Group.inv a) k))) :=
      fun a => F5Field.left_distrib _ _ _
    rw [finSum_congr F5Field h, finSum_add]
  mul_smul_left c x y := by
    funext k; simp only [grpMul, vecSmul]
    have h : ∀ a, F5Field.mul (F5Field.mul c (x a)) (y (S3Group.mul (S3Group.inv a) k)) =
        F5Field.mul c (F5Field.mul (x a) (y (S3Group.mul (S3Group.inv a) k))) := fun a => F5Field.mul_assoc _ _ _
    rw [finSum_congr F5Field h, finSum_smul_left]
  mul_smul_right c x y := by
    funext k; simp only [grpMul, vecSmul]
    have h : ∀ a, F5Field.mul (x a) (F5Field.mul c (y (S3Group.mul (S3Group.inv a) k))) =
        F5Field.mul c (F5Field.mul (x a) (y (S3Group.mul (S3Group.inv a) k))) := by
      intro a; rw [← F5Field.mul_assoc, F5Field.mul_comm (x a) c, F5Field.mul_assoc]
    rw [finSum_congr F5Field h, finSum_smul_left]
  delta_add x y := by
    funext a b; simp only [grpDelta, vecAdd, tensorAdd]
    by_cases h : a = b
    · rw [if_pos h, if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, if_neg h, F5Field.zero_add]
  delta_smul c x := by
    funext a b; simp only [grpDelta, vecSmul, tensorSmul]
    by_cases h : a = b
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, field_mul_zero]
  delta_one := by
    funext a b; simp only [grpDelta, grpOne, pureTensor]
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = S3Group.one
      · subst ha; simp [F5Field.one_mul]
      · simp [ha, field_zero_mul]
    · rw [if_neg hab]
      by_cases ha : a = S3Group.one
      · subst ha; rw [if_pos rfl, if_neg (Ne.symm hab), field_mul_zero]
      · rw [if_neg ha, field_zero_mul]
  delta_mul := grpDelta_mul F5Field S3Group
  delta_coassoc x i j k := by
    simp only [grpDelta, vecBasis]
    have hL : ∀ a : Fin S3Group.size, F5Field.mul (if a = k then x a else F5Field.zero)
        (if i = j then (if i = a then F5Field.one else F5Field.zero) else F5Field.zero) =
        if a = k then (if i = j ∧ j = k then x k else F5Field.zero) else F5Field.zero := by
      intro a; by_cases hak : a = k
      · subst hak
        by_cases hij : i = j
        · subst hij
          by_cases hia : i = a
          · subst hia; rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, if_pos ⟨rfl, rfl⟩, field_mul_one]
          · rw [if_pos rfl, if_pos rfl, if_neg hia, if_pos rfl, if_neg (fun h => hia h.2), field_mul_zero]
        · rw [if_pos rfl, if_neg hij, if_pos rfl, if_neg (fun h => hij h.1), field_mul_zero]
      · rw [if_neg hak, if_neg hak, field_zero_mul]
    have hR : ∀ b : Fin S3Group.size, F5Field.mul (if i = b then x i else F5Field.zero)
        (if j = k then (if j = b then F5Field.one else F5Field.zero) else F5Field.zero) =
        if b = i then (if i = j ∧ j = k then x k else F5Field.zero) else F5Field.zero := by
      intro b; by_cases hbi : b = i
      · subst hbi
        by_cases hjk : j = k
        · subst hjk
          by_cases hjb : j = b
          · subst hjb; rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, if_pos ⟨rfl, rfl⟩, field_mul_one]
          · rw [if_pos rfl, if_pos rfl, if_neg hjb, if_pos rfl, if_neg (fun h => hjb h.1.symm), field_mul_zero]
        · rw [if_pos rfl, if_neg hjk, if_pos rfl, if_neg (fun h => hjk h.2), field_mul_zero]
      · have hne : i ≠ b := Ne.symm hbi; rw [if_neg hne, if_neg hbi, field_zero_mul]
    rw [finSum_congr F5Field hL, finSum_ite_eq, finSum_congr F5Field hR, finSum_ite_eq]
  counit_add x y := finSum_add F5Field x y
  counit_smul c x := finSum_smul_left F5Field c x
  counit_one := by
    simp only [grpCounit]
    exact finSum_ite_eq F5Field S3Group.one (fun _ => F5Field.one)
  counit_mul := grpCounit_mul F5Field S3Group
  counit_left x i := by
    change finSum F5Field (fun a => F5Field.mul (finSum F5Field (fun k => if k = a then F5Field.one else F5Field.zero))
        (if a = i then x a else F5Field.zero)) = x i
    have h : ∀ a : Fin S3Group.size, F5Field.mul (finSum F5Field (fun k => if k = a then F5Field.one else F5Field.zero))
        (if a = i then x a else F5Field.zero) = if a = i then x a else F5Field.zero := by
      intro a
      rw [finSum_ite_eq F5Field a (fun _ => F5Field.one), F5Field.one_mul]
    rw [finSum_congr F5Field h]
    exact finSum_ite_eq F5Field i x
  counit_right x i := by
    change finSum F5Field (fun b => F5Field.mul (if i = b then x i else F5Field.zero)
        (finSum F5Field (fun k => if k = b then F5Field.one else F5Field.zero))) = x i
    have h : ∀ b : Fin S3Group.size, F5Field.mul (if i = b then x i else F5Field.zero)
        (finSum F5Field (fun k => if k = b then F5Field.one else F5Field.zero)) =
        if b = i then x i else F5Field.zero := by
      intro b
      rw [finSum_ite_eq F5Field b (fun _ => F5Field.one), field_mul_one]
      by_cases hbi : b = i
      · subst hbi; rw [if_pos rfl]
      · have hne : i ≠ b := Ne.symm hbi; rw [if_neg hne, if_neg hbi]
    rw [finSum_congr F5Field h, finSum_ite_eq]
  antipode_add x y := by funext g; rfl
  antipode_smul c x := by funext g; rfl
  antipode_one := by
    funext g; simp only [grpAntipode, grpOne]
    by_cases h : g = S3Group.one
    · subst h; rw [group_inv_one S3Group, if_pos rfl]
    · have hne : S3Group.inv g ≠ S3Group.one := fun heq => h (by rw [← group_inv_inv S3Group g, heq, group_inv_one])
      rw [if_neg hne, if_neg h]
  antipode_mul := grpAntipode_mul F5Field S3Group
  antipode_left x := by
    funext k
    simp only [vecFinSum, vecSmul, grpDelta, grpCounit, grpOne]
    have h1 : ∀ a : Fin S3Group.size,
        (finSum F5Field fun b => F5Field.mul (if a = b then x a else F5Field.zero)
          (grpMul F5Field S3Group (grpAntipode F5Field S3Group (vecBasis F5Field S3Group.size a)) (vecBasis F5Field S3Group.size b) k)) =
        F5Field.mul (x a) (if k = S3Group.one then F5Field.one else F5Field.zero) := by
      intro a
      have hant : grpAntipode F5Field S3Group (vecBasis F5Field S3Group.size a) = vecBasis F5Field S3Group.size (S3Group.inv a) := by
        funext g; simp only [grpAntipode, vecBasis]
        by_cases h : g = S3Group.inv a
        · subst h; rw [group_inv_inv S3Group, if_pos rfl, if_pos rfl]
        · have hne : S3Group.inv g ≠ a := fun heq => h (by rw [← heq, group_inv_inv S3Group])
          rw [if_neg hne, if_neg h]
      rw [hant]
      have h2 : ∀ b : Fin S3Group.size,
          F5Field.mul (if a = b then x a else F5Field.zero)
            (grpMul F5Field S3Group (vecBasis F5Field S3Group.size (S3Group.inv a)) (vecBasis F5Field S3Group.size b) k) =
          if b = a then F5Field.mul (x a) (if k = S3Group.one then F5Field.one else F5Field.zero) else F5Field.zero := by
        intro b
        by_cases hb : b = a
        · subst hb
          rw [if_pos rfl, if_pos rfl, grpMul_basis F5Field S3Group, S3Group.mul_left_inv]; rfl
        · have hne : a ≠ b := Ne.symm hb
          rw [if_neg hne, if_neg hb, field_zero_mul]
      rw [finSum_congr F5Field h2, finSum_ite_eq]
    rw [finSum_congr F5Field h1]
    exact finSum_smul_right F5Field x _
  antipode_right x := by
    funext k
    simp only [vecFinSum, vecSmul, grpDelta, grpCounit, grpOne]
    have h1 : ∀ a : Fin S3Group.size,
        (finSum F5Field fun b => F5Field.mul (if a = b then x a else F5Field.zero)
          (grpMul F5Field S3Group (vecBasis F5Field S3Group.size a) (grpAntipode F5Field S3Group (vecBasis F5Field S3Group.size b)) k)) =
        F5Field.mul (x a) (if k = S3Group.one then F5Field.one else F5Field.zero) := by
      intro a
      have h2 : ∀ b : Fin S3Group.size,
          F5Field.mul (if a = b then x a else F5Field.zero)
            (grpMul F5Field S3Group (vecBasis F5Field S3Group.size a) (grpAntipode F5Field S3Group (vecBasis F5Field S3Group.size b)) k) =
          if b = a then F5Field.mul (x a) (if k = S3Group.one then F5Field.one else F5Field.zero) else F5Field.zero := by
        intro b
        by_cases hb : b = a
        · subst hb
          have hant : grpAntipode F5Field S3Group (vecBasis F5Field S3Group.size b) = vecBasis F5Field S3Group.size (S3Group.inv b) := by
            funext g; simp only [grpAntipode, vecBasis]
            by_cases h : g = S3Group.inv b
            · subst h; rw [group_inv_inv S3Group, if_pos rfl, if_pos rfl]
            · have hne : S3Group.inv g ≠ b := fun heq => h (by rw [← heq, group_inv_inv S3Group])
              rw [if_neg hne, if_neg h]
          rw [if_pos rfl, if_pos rfl, hant, grpMul_basis F5Field S3Group, S3Group.mul_right_inv]; rfl
        · have hne : a ≠ b := Ne.symm hb
          rw [if_neg hne, if_neg hb, field_zero_mul]
      rw [finSum_congr F5Field h2, finSum_ite_eq]
    rw [finSum_congr F5Field h1]
    exact finSum_smul_right F5Field x _
  rank := 3
  idem := s3Idem
  idem_central := s3Idem_central
  idem_ne_zero i h := by
    have h0 := congrArg Fin.val (congrFun h ⟨0, by decide⟩)
    clear h
    revert h0; revert i; decide
  idem_orth i j := by
    funext k; apply Fin.ext; revert k; revert j; revert i; decide
  idem_sum := by
    funext k; apply Fin.ext; revert k; decide
  center_span z hz := by
    obtain ⟨h12, h34, h45⟩ := s3_center_class_eq z hz
    let z0 := z ⟨0, by decide⟩
    let z1 := z ⟨1, by decide⟩
    let z3 := z ⟨3, by decide⟩
    let c0 := F5Field.add z0 (F5Field.add (F5Field.mul ⟨2, by decide⟩ z1) (F5Field.mul ⟨3, by decide⟩ z3))
    let c1 := F5Field.add z0 (F5Field.add (F5Field.mul ⟨2, by decide⟩ z1) (F5Field.mul ⟨2, by decide⟩ z3))
    let c2 := F5Field.add z0 (F5Field.neg z1)
    refine ⟨fun i => match i.val with | 0 => c0 | 1 => c1 | _ => c2, ?_⟩
    funext k
    have haux := s3_center_span_aux z0 z1 z3 k
    have hzk : z k = (match k.val with | 0 => z0 | 1 => z1 | 2 => z1 | _ => z3) := by
      rcases k with ⟨val, hlt⟩
      match val, hlt with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => exact h12.symm
      | 3, _ => rfl
      | 4, _ => exact h34.symm
      | 5, _ => exact (h34.trans h45).symm
    rw [hzk]
    exact haux
  triv := ⟨0, by decide⟩
  counit_idem i := by
    apply Fin.ext; revert i; decide
  dual := id
  antipode_idem i := by
    funext k; apply Fin.ext; revert k; revert i; decide

lemma groupS3Hopf_isGroupHopf : IsGroupHopf F5Field S3Group GroupS3Hopf :=
  ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

lemma groupS3_fusion_22 (k : Fin 3) :
    FusionRel GroupS3Hopf ⟨2, by decide⟩ ⟨2, by decide⟩ k := by
  intro hzero
  have h00 := congrFun (congrFun hzero ⟨0, by decide⟩) ⟨0, by decide⟩
  change tensorMul F5Field S3Group.size (grpMul F5Field S3Group) (grpDelta F5Field S3Group (s3Idem k))
    (pureTensor F5Field S3Group.size (s3Idem ⟨2, by decide⟩) (s3Idem ⟨2, by decide⟩)) ⟨0, by decide⟩ ⟨0, by decide⟩ = F5Field.zero at h00
  rw [grpTensorMul_eq] at h00
  have hval := congrArg Fin.val h00
  clear hzero h00
  revert hval; revert k; decide

lemma groupS3_only_trivial_gradings (A : FinGroup) (g : RepGrading GroupS3Hopf A)
    (i : Fin GroupS3Hopf.rank) : g.deg i = A.one := by
  have h2 := g.deg_mul ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩ (groupS3_fusion_22 ⟨2, by decide⟩)
  have hd2 : g.deg ⟨2, by decide⟩ = A.one := by
    apply group_mul_left_cancel A (a := g.deg ⟨2, by decide⟩)
    rw [A.mul_one, ← h2]
  have hd0 : g.deg ⟨0, by decide⟩ = A.one := by
    rw [g.deg_mul ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ (groupS3_fusion_22 ⟨0, by decide⟩), hd2, A.one_mul]
  have hd1 : g.deg ⟨1, by decide⟩ = A.one := by
    rw [g.deg_mul ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ (groupS3_fusion_22 ⟨1, by decide⟩), hd2, A.one_mul]
  rcases i with ⟨val, hlt⟩
  match val, hlt with
  | 0, _ => exact hd0
  | 1, _ => exact hd1
  | 2, _ => exact hd2

lemma groupS3_no_faithful_Z2 : ¬ ∃ g : RepGrading GroupS3Hopf Z2Group, g.IsFaithful := by
  rintro ⟨g, hfaith⟩
  obtain ⟨i, hi⟩ := hfaith ⟨1, by decide⟩
  have htriv := groupS3_only_trivial_gradings Z2Group g i
  rw [htriv] at hi
  exact absurd hi (by decide)

end GroupHopfConstruction

end OMA.S_mo_343349

theorem OMA.solution : type_of% @OMA.S_mo_343349.main :=
  ⟨fun _ _ H A =>
    ⟨OMA.S_mo_343349.gradingEquivCentralHopf H A,
     OMA.S_mo_343349.faithful_iff_injective H A,
     OMA.S_mo_343349.faithful_rank_ge H A⟩,
   ⟨OMA.S_mo_343349.FunHopf OMA.S_mo_343349.F5Field OMA.S_mo_343349.S3Group,
    OMA.S_mo_343349.funHopf_isFunHopf OMA.S_mo_343349.F5Field OMA.S_mo_343349.S3Group,
    OMA.S_mo_343349.funHopf_has_faithful OMA.S_mo_343349.F5Field OMA.S_mo_343349.S3Group⟩,
   ⟨OMA.S_mo_343349.GroupS3Hopf,
    OMA.S_mo_343349.groupS3Hopf_isGroupHopf,
    OMA.S_mo_343349.groupS3_only_trivial_gradings,
    OMA.S_mo_343349.groupS3_no_faithful_Z2⟩⟩

