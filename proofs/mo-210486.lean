import OMAStatements.S_mo_210486

open OMA.S_mo_210486

private theorem int_natCast_pos {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := by omega

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    rw [Int.negSucc_eq, Int.neg_mul_neg]
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

private theorem fin2_cases {P : Fin 2 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (i : Fin 2) : P i := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1

private theorem finSum_two (f : Fin 2 → Int) :
    finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  simp only [finSum, Int.zero_add]
  rfl

/-!
# Complete First-Principles Proof of `mo-210486`
-/

/-! ## Section 1: Basic `finSum` and Integer Matrix Algebra -/

private theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum, ih, Int.add_zero]

private theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih]
    omega

private theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    rw [ih, Int.mul_add]

private theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    rw [ih, Int.add_mul]

private theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero n
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

private theorem finSum_le_finSum {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last m)
    omega

private theorem finSum_lt_finSum {n : Nat} (hn : 0 < n) {f g : Fin n → Int}
    (h : ∀ i, f i < g i) : finSum f < finSum g := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [finSum]
    have h1 : finSum (fun i : Fin m => f i.castSucc) ≤ finSum (fun i : Fin m => g i.castSucc) :=
      finSum_le_finSum (fun i => Int.le_of_lt (h i.castSucc))
    have h2 := h (Fin.last m)
    omega

private theorem finSum_const (n : Nat) (c : Int) :
    finSum (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih]
    have h : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]

private theorem finSum_ite_eq {n : Nat} (i : Fin n) (f : Fin n → Int) :
    finSum (fun j => if i = j then f j else 0) = f i := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
    simp only [finSum]
    by_cases hlast : i = Fin.last m
    · subst hlast
      have h0 : finSum (fun j : Fin m => if Fin.last m = j.castSucc then f j.castSucc else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero m
        · intro j
          have hne : Fin.last m ≠ j.castSucc := by
            intro heq
            have hv := congrArg Fin.val heq
            simp only [Fin.val_last, Fin.val_castSucc] at hv
            omega
          simp [hne]
      rw [h0, Int.zero_add]
      simp
    · have hi_lt : i.val < m := by
        have hlt := i.isLt
        have hne : i.val ≠ m := by
          intro hv
          apply hlast
          exact Fin.ext hv
        omega
      let i' : Fin m := ⟨i.val, hi_lt⟩
      have hi_eq : i = i'.castSucc := Fin.ext rfl
      have h1 : finSum (fun j : Fin m => if i = j.castSucc then f j.castSucc else 0) = f i'.castSucc := by
        rw [finSum_congr (g := fun j : Fin m => if i' = j then f j.castSucc else 0)]
        · exact ih i' (fun j => f j.castSucc)
        · intro j
          have hiff : (i = j.castSucc) ↔ (i' = j) := by
            constructor
            · intro heq; exact Fin.ext (by simpa [i', Fin.val_castSucc] using congrArg Fin.val heq)
            · intro heq; exact Fin.ext (by simpa [i', Fin.val_castSucc] using congrArg Fin.val heq)
          by_cases h : i' = j
          · simp [h, hiff.mpr h]
          · have h' : i ≠ j.castSucc := fun heq => h (hiff.mp heq)
            simp [h, h']
      rw [h1, if_neg hlast, Int.add_zero, ← hi_eq]

private theorem finSum_ite_eq_symm {n : Nat} (i : Fin n) (f : Fin n → Int) :
    finSum (fun j => if j = i then f j else 0) = f i := by
  rw [finSum_congr (g := fun j => if i = j then f j else 0)]
  · exact finSum_ite_eq i f
  · intro j
    by_cases h : i = j
    · simp [h]
    · have h' : j ≠ i := fun heq => h heq.symm
      simp [h, h']

private theorem finSum_cast {a b : Nat} (h : a = b) (f : Fin b → Int) :
    finSum f = finSum (fun i : Fin a => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h
  rfl

private theorem finSum_add_split {a b : Nat} (f : Fin (a + b) → Int) :
    finSum f =
      finSum (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
      finSum (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    simp only [finSum, Int.add_zero]
    exact finSum_congr (fun _ => rfl)
  | succ k ih =>
    simp only [finSum]
    have hstep := ih (fun x : Fin (a + k) => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
    have hcast : finSum (fun i : Fin (a + k) => f i.castSucc) =
                 finSum (fun x : Fin (a + k) => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) :=
      finSum_congr (fun _ => rfl)
    calc
      finSum (fun i : Fin (a + k) => f i.castSucc) + f (Fin.last (a + k))
        = (finSum (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (k + 1))⟩) +
           finSum (fun j : Fin k => f ⟨a + j.val, Nat.lt_succ_of_lt (Nat.add_lt_add_left j.isLt a)⟩)) +
          f (Fin.last (a + k)) := by rw [hcast, hstep]
      _ = finSum (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (k + 1))⟩) +
          (finSum (fun j : Fin k => f ⟨a + j.val, Nat.lt_succ_of_lt (Nat.add_lt_add_left j.isLt a)⟩) +
           f (Fin.last (a + k))) := Int.add_assoc _ _ _

private theorem finSum_prod_eq {m n : Nat} (f : Fin (m * n) → Int) :
    finSum f =
    finSum (fun i : Fin m =>
      finSum (fun j : Fin n =>
        f ⟨i.val * n + j.val, by
          have h1 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n i.isLt
          have h2 : i.val * n + j.val < (i.val + 1) * n := by
            rw [Nat.add_mul, Nat.one_mul]
            exact Nat.add_lt_add_left j.isLt (i.val * n)
          exact Nat.lt_of_lt_of_le h2 h1⟩)) := by
  induction m with
  | zero =>
    rw [finSum_cast (Nat.zero_mul n).symm]
    rfl
  | succ k ih =>
    rw [finSum_cast (Nat.succ_mul k n).symm, finSum_add_split]
    simp only [finSum]
    rw [ih (fun x : Fin (k * n) => f ⟨x.val, (Nat.succ_mul k n).symm ▸ Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right (k * n) n)⟩)]
    rfl

private theorem matMul_assoc {n : Nat} (A B C : Fin n → Fin n → Int) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  calc
    finSum (fun k => finSum (fun r => A i r * B r k) * C k j)
      = finSum (fun k => finSum (fun r => (A i r * B r k) * C k j)) := by
          exact finSum_congr (fun k => (finSum_mul_right _ _).symm)
    _ = finSum (fun r => finSum (fun k => (A i r * B r k) * C k j)) := finSum_swap _
    _ = finSum (fun r => finSum (fun k => A i r * (B r k * C k j))) := by
          exact finSum_congr (fun r => finSum_congr (fun k => Int.mul_assoc _ _ _))
    _ = finSum (fun r => A i r * finSum (fun k => B r k * C k j)) := by
          exact finSum_congr (fun r => finSum_mul_left _ _)

private theorem matMul_scaleId_right {n : Nat} (A : Fin n → Fin n → Int) (c : Int) :
    matMul A (scaleId n c) = fun i j => c * A i j := by
  funext i j
  unfold matMul scaleId
  rw [finSum_congr (g := fun k => if k = j then A i k * c else 0)]
  · rw [finSum_ite_eq_symm j (fun k => A i k * c), Int.mul_comm]
  · intro k
    by_cases h : k = j
    · simp [h]
    · simp [h]

private theorem matMul_scaleId_left {n : Nat} (c : Int) (A : Fin n → Fin n → Int) :
    matMul (scaleId n c) A = fun i j => c * A i j := by
  funext i j
  unfold matMul scaleId
  rw [finSum_congr (g := fun k => if i = k then c * A k j else 0)]
  · exact finSum_ite_eq i (fun k => c * A k j)
  · intro k
    by_cases h : i = k
    · simp [h]
    · simp [h]

private theorem hsNormSq_matMul_orth_right {n : Nat} (A : Fin n → Fin n → Int)
    (U : QMat n) (hU : IsOrthQMat U) :
    finSum (fun i => finSum (fun j => matMul A U.mat i j * matMul A U.mat i j)) =
    ((U.den : Int) * (U.den : Int)) * finSum (fun i => finSum (fun k => A i k * A i k)) := by
  rw [← finSum_mul_left]
  refine finSum_congr (fun i => ?_)
  rw [← finSum_mul_left]
  have hrow : finSum (fun j => matMul A U.mat i j * matMul A U.mat i j) =
              finSum (fun k => finSum (fun l => (A i k * A i l) * matMul U.mat (matTrans U.mat) k l)) := by
    calc
      finSum (fun j => finSum (fun k => A i k * U.mat k j) * finSum (fun l => A i l * U.mat l j))
        = finSum (fun j => finSum (fun k => (A i k * U.mat k j) * finSum (fun l => A i l * U.mat l j))) := by
            exact finSum_congr (fun j => (finSum_mul_right _ _).symm)
      _ = finSum (fun j => finSum (fun k => finSum (fun l => (A i k * U.mat k j) * (A i l * U.mat l j)))) := by
            exact finSum_congr (fun j => finSum_congr (fun k => (finSum_mul_left _ _).symm))
      _ = finSum (fun k => finSum (fun j => finSum (fun l => (A i k * U.mat k j) * (A i l * U.mat l j)))) :=
            finSum_swap _
      _ = finSum (fun k => finSum (fun l => finSum (fun j => (A i k * U.mat k j) * (A i l * U.mat l j)))) := by
            exact finSum_congr (fun k => finSum_swap _)
      _ = finSum (fun k => finSum (fun l => finSum (fun j => (A i k * A i l) * (U.mat k j * U.mat l j)))) := by
            refine finSum_congr (fun k => finSum_congr (fun l => finSum_congr (fun j => ?_)))
            rw [Int.mul_assoc, Int.mul_left_comm (U.mat k j), ← Int.mul_assoc]
      _ = finSum (fun k => finSum (fun l => (A i k * A i l) * finSum (fun j => U.mat k j * U.mat l j))) := by
            exact finSum_congr (fun k => finSum_congr (fun l => finSum_mul_left _ _))
      _ = finSum (fun k => finSum (fun l => (A i k * A i l) * matMul U.mat (matTrans U.mat) k l)) := rfl
  rw [hrow, hU.1]
  refine finSum_congr (fun k => ?_)
  unfold scaleId
  rw [finSum_congr (g := fun l => if k = l then (A i k * A i l) * ((U.den : Int) * (U.den : Int)) else 0)]
  · rw [finSum_ite_eq k (fun l => (A i k * A i l) * ((U.den : Int) * (U.den : Int))), Int.mul_comm]
  · intro l
    by_cases h : k = l
    · simp [h]
    · simp [h]

/-! ## Section 2: Hom-Representation and Hilbert-Schmidt Isolation (Part 1) -/

private def fstIdx {n : Nat} (hn : 0 < n) (p : Fin (n * n)) : Fin n :=
  ⟨p.val / n, (Nat.div_lt_iff_lt_mul hn).mpr p.isLt⟩

private def sndIdx {n : Nat} (hn : 0 < n) (p : Fin (n * n)) : Fin n :=
  ⟨p.val % n, Nat.mod_lt p.val hn⟩

private def pairIdx {n : Nat} (i j : Fin n) : Fin (n * n) :=
  ⟨i.val * n + j.val, by
    have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.isLt
    have h2 : i.val * n + j.val < (i.val + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left j.isLt (i.val * n)
    exact Nat.lt_of_lt_of_le h2 h1⟩

private theorem fstIdx_pairIdx {n : Nat} (hn : 0 < n) (i j : Fin n) :
    fstIdx hn (pairIdx i j) = i := by
  apply Fin.ext
  change (i.val * n + j.val) / n = i.val
  rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

private theorem sndIdx_pairIdx {n : Nat} (hn : 0 < n) (i j : Fin n) :
    sndIdx hn (pairIdx i j) = j := by
  apply Fin.ext
  change (i.val * n + j.val) % n = j.val
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

private theorem pairIdx_eq_iff {n : Nat} (hn : 0 < n) (p q : Fin (n * n)) :
    (p = q) ↔ (fstIdx hn p = fstIdx hn q ∧ sndIdx hn p = sndIdx hn q) := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    apply Fin.ext
    have hp := (Nat.div_add_mod p.val n).symm
    have hq := (Nat.div_add_mod q.val n).symm
    have hv1 : p.val / n = q.val / n := congrArg Fin.val h1
    have hv2 : p.val % n = q.val % n := congrArg Fin.val h2
    rw [hp, hq, hv1, hv2]

private theorem finSum_sq_eq {n : Nat} (f : Fin (n * n) → Int) :
    finSum f = finSum (fun i : Fin n => finSum (fun j : Fin n => f (pairIdx i j))) :=
  finSum_prod_eq f

private def homQMat {n : Nat} (hn : 0 < n) (U V : QMat n) : QMat (n * n) where
  den := U.den * V.den
  den_pos := Nat.mul_pos U.den_pos V.den_pos
  mat := fun p q => V.mat (fstIdx hn p) (fstIdx hn q) * U.mat (sndIdx hn p) (sndIdx hn q)

private theorem homQMat_orth {n : Nat} (hn : 0 < n) (U V : QMat n)
    (hU : IsOrthQMat U) (hV : IsOrthQMat V) :
    IsOrthQMat (homQMat hn U V) := by
  constructor
  · funext p q
    unfold matMul matTrans homQMat
    simp only
    rw [finSum_sq_eq]
    have hfac :
        finSum (fun a : Fin n => finSum (fun b : Fin n =>
          (V.mat (fstIdx hn p) (fstIdx hn (pairIdx a b)) * U.mat (sndIdx hn p) (sndIdx hn (pairIdx a b))) *
          (V.mat (fstIdx hn q) (fstIdx hn (pairIdx a b)) * U.mat (sndIdx hn q) (sndIdx hn (pairIdx a b))))) =
        matMul V.mat (matTrans V.mat) (fstIdx hn p) (fstIdx hn q) *
        matMul U.mat (matTrans U.mat) (sndIdx hn p) (sndIdx hn q) := by
      unfold matMul matTrans
      rw [← finSum_mul_right]
      refine finSum_congr (fun a => ?_)
      rw [← finSum_mul_left]
      refine finSum_congr (fun b => ?_)
      rw [fstIdx_pairIdx hn a b, sndIdx_pairIdx hn a b]
      rw [Int.mul_assoc, Int.mul_left_comm (U.mat (sndIdx hn p) b), ← Int.mul_assoc]
    rw [hfac, hV.1, hU.1]
    unfold scaleId
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, Int.natCast_mul]
      rw [Int.mul_comm ((V.den : Int) * (V.den : Int)),
          Int.mul_assoc (U.den : Int), Int.mul_left_comm (U.den : Int) (V.den : Int),
          ← Int.mul_assoc (U.den : Int)]
    · simp only [hpq, ↓reduceIte]
      by_cases h1 : fstIdx hn p = fstIdx hn q
      · have h2 : sndIdx hn p ≠ sndIdx hn q := fun h2 => hpq ((pairIdx_eq_iff hn p q).mpr ⟨h1, h2⟩)
        simp [h1, h2]
      · simp [h1]
  · funext p q
    unfold matMul matTrans homQMat
    simp only
    rw [finSum_sq_eq]
    have hfac :
        finSum (fun a : Fin n => finSum (fun b : Fin n =>
          (V.mat (fstIdx hn (pairIdx a b)) (fstIdx hn p) * U.mat (sndIdx hn (pairIdx a b)) (sndIdx hn p)) *
          (V.mat (fstIdx hn (pairIdx a b)) (fstIdx hn q) * U.mat (sndIdx hn (pairIdx a b)) (sndIdx hn q)))) =
        matMul (matTrans V.mat) V.mat (fstIdx hn p) (fstIdx hn q) *
        matMul (matTrans U.mat) U.mat (sndIdx hn p) (sndIdx hn q) := by
      unfold matMul matTrans
      rw [← finSum_mul_right]
      refine finSum_congr (fun a => ?_)
      rw [← finSum_mul_left]
      refine finSum_congr (fun b => ?_)
      rw [fstIdx_pairIdx hn a b, sndIdx_pairIdx hn a b]
      rw [Int.mul_assoc, Int.mul_left_comm (U.mat b (sndIdx hn p)), ← Int.mul_assoc]
    rw [hfac, hV.2, hU.2]
    unfold scaleId
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, Int.natCast_mul]
      rw [Int.mul_comm ((V.den : Int) * (V.den : Int)),
          Int.mul_assoc (U.den : Int), Int.mul_left_comm (U.den : Int) (V.den : Int),
          ← Int.mul_assoc (U.den : Int)]
    · simp only [hpq, ↓reduceIte]
      by_cases h1 : fstIdx hn p = fstIdx hn q
      · have h2 : sndIdx hn p ≠ sndIdx hn q := fun h2 => hpq ((pairIdx_eq_iff hn p q).mpr ⟨h1, h2⟩)
        simp [h1, h2]
      · simp [h1]

private def homRep {Γ : DiscGroup} {n : Nat} (hn : 0 < n) (π₁ π₂ : OrthRep Γ n) :
    OrthRep Γ (n * n) where
  act g := homQMat hn (π₁.act g) (π₂.act g)
  orth g := homQMat_orth hn (π₁.act g) (π₂.act g) (π₁.orth g) (π₂.orth g)
  map_one := by
    intro p q
    unfold homQMat qMatId scaleId
    simp only [Int.natCast_one, Int.one_mul, Int.natCast_mul]
    have h1 := π₁.map_one (sndIdx hn p) (sndIdx hn q)
    have h2 := π₂.map_one (fstIdx hn p) (fstIdx hn q)
    unfold qMatId scaleId at h1 h2
    simp only [Int.natCast_one, Int.one_mul] at h1 h2
    rw [h1, h2]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, Int.mul_one]
      exact Int.mul_comm _ _
    · simp only [hpq, ↓reduceIte, Int.mul_zero]
      by_cases hf : fstIdx hn p = fstIdx hn q
      · have hs : sndIdx hn p ≠ sndIdx hn q := fun hs => hpq ((pairIdx_eq_iff hn p q).mpr ⟨hf, hs⟩)
        simp [hf, hs]
      · simp [hf]
  map_mul := by
    intro g h p q
    unfold qMatMul homQMat matMul
    simp only [Int.natCast_mul]
    rw [finSum_sq_eq]
    have hfac :
        finSum (fun a : Fin n => finSum (fun b : Fin n =>
          ((π₂.act g).mat (fstIdx hn p) (fstIdx hn (pairIdx a b)) *
           (π₁.act g).mat (sndIdx hn p) (sndIdx hn (pairIdx a b))) *
          ((π₂.act h).mat (fstIdx hn (pairIdx a b)) (fstIdx hn q) *
           (π₁.act h).mat (sndIdx hn (pairIdx a b)) (sndIdx hn q)))) =
        matMul (π₂.act g).mat (π₂.act h).mat (fstIdx hn p) (fstIdx hn q) *
        matMul (π₁.act g).mat (π₁.act h).mat (sndIdx hn p) (sndIdx hn q) := by
      unfold matMul
      rw [← finSum_mul_right]
      refine finSum_congr (fun a => ?_)
      rw [← finSum_mul_left]
      refine finSum_congr (fun b => ?_)
      rw [fstIdx_pairIdx hn a b, sndIdx_pairIdx hn a b]
      rw [Int.mul_assoc, Int.mul_left_comm ((π₁.act g).mat (sndIdx hn p) b), ← Int.mul_assoc]
    rw [hfac]
    have hm1 := π₁.map_mul g h (sndIdx hn p) (sndIdx hn q)
    have hm2 := π₂.map_mul g h (fstIdx hn p) (fstIdx hn q)
    unfold qMatMul at hm1 hm2
    simp only [Int.natCast_mul] at hm1 hm2
    calc
      ((π₁.act (Γ.mul g h)).den : Int) * ((π₂.act (Γ.mul g h)).den : Int) *
        (matMul (π₂.act g).mat (π₂.act h).mat (fstIdx hn p) (fstIdx hn q) *
         matMul (π₁.act g).mat (π₁.act h).mat (sndIdx hn p) (sndIdx hn q))
        = (((π₂.act (Γ.mul g h)).den : Int) *
            matMul (π₂.act g).mat (π₂.act h).mat (fstIdx hn p) (fstIdx hn q)) *
          (((π₁.act (Γ.mul g h)).den : Int) *
            matMul (π₁.act g).mat (π₁.act h).mat (sndIdx hn p) (sndIdx hn q)) := by
            rw [Int.mul_comm ((π₁.act (Γ.mul g h)).den : Int) ((π₂.act (Γ.mul g h)).den : Int)]
            rw [Int.mul_assoc, Int.mul_left_comm ((π₁.act (Γ.mul g h)).den : Int), ← Int.mul_assoc]
      _ = (((π₂.act g).den : Int) * ((π₂.act h).den : Int) *
            (π₂.act (Γ.mul g h)).mat (fstIdx hn p) (fstIdx hn q)) *
          (((π₁.act g).den : Int) * ((π₁.act h).den : Int) *
            (π₁.act (Γ.mul g h)).mat (sndIdx hn p) (sndIdx hn q)) := by
            rw [hm1, hm2]
      _ = ((π₁.act g).den : Int) * ((π₂.act g).den : Int) *
          (((π₁.act h).den : Int) * ((π₂.act h).den : Int)) *
          ((π₂.act (Γ.mul g h)).mat (fstIdx hn p) (fstIdx hn q) *
           (π₁.act (Γ.mul g h)).mat (sndIdx hn p) (sndIdx hn q)) := by
            have hcomm :
                (((π₂.act g).den : Int) * ((π₂.act h).den : Int)) *
                (((π₁.act g).den : Int) * ((π₁.act h).den : Int)) =
                ((π₁.act g).den : Int) * ((π₂.act g).den : Int) *
                (((π₁.act h).den : Int) * ((π₂.act h).den : Int)) := by
              rw [Int.mul_assoc, Int.mul_left_comm ((π₂.act h).den : Int), ← Int.mul_assoc,
                  Int.mul_comm ((π₂.act g).den : Int) ((π₁.act g).den : Int),
                  Int.mul_assoc, Int.mul_comm ((π₂.act h).den : Int) ((π₁.act h).den : Int),
                  ← Int.mul_assoc]
            rw [Int.mul_assoc, Int.mul_left_comm ((π₂.act (Γ.mul g h)).mat _ _), ← Int.mul_assoc, hcomm]

private theorem homMatVec_eq {n : Nat} (hn : 0 < n) (U V : QMat n)
    (v : Fin (n * n) → Int) (i j : Fin n) :
    matVec (homQMat hn U V).mat v (pairIdx i j) =
    matMul V.mat (matMul (fun a b => v (pairIdx a b)) (matTrans U.mat)) i j := by
  unfold matVec homQMat matMul matTrans
  simp only
  rw [finSum_sq_eq]
  refine finSum_congr (fun a => ?_)
  rw [← finSum_mul_left]
  refine finSum_congr (fun b => ?_)
  rw [fstIdx_pairIdx hn i j, sndIdx_pairIdx hn i j, fstIdx_pairIdx hn a b, sndIdx_pairIdx hn a b]
  rw [Int.mul_assoc, Int.mul_comm (U.mat j b) (v (pairIdx a b))]

private theorem homRep_hasNoInvariant {Γ : DiscGroup} {n : Nat} (hn : 0 < n)
    (π₁ π₂ : OrthRep Γ n) (hno : HasNoIntertwiner π₁ π₂) :
    HasNoInvariant (homRep hn π₁ π₂) := by
  intro v hinv
  let T : Fin n → Fin n → Int := fun a b => v (pairIdx a b)
  have hT : ∀ g i j,
      ((π₂.act g).den : Int) * matMul T (π₁.act g).mat i j =
      ((π₁.act g).den : Int) * matMul (π₂.act g).mat T i j := by
    intro g i j
    have hstep : ∀ a b,
        matMul (π₂.act g).mat (matMul T (matTrans (π₁.act g).mat)) a b =
        ((π₁.act g).den : Int) * ((π₂.act g).den : Int) * T a b := by
      intro a b
      have h1 := congrFun (hinv g) (pairIdx a b)
      dsimp only [homRep] at h1
      rw [homMatVec_eq hn (π₁.act g) (π₂.act g) v a b] at h1
      simpa [homRep, homQMat, Int.natCast_mul] using h1
    have hmul := congrFun (congrFun (congrArg (fun M => matMul M (π₁.act g).mat) (funext (fun a => funext (hstep a)))) i) j
    have hlhs :
        matMul (matMul (π₂.act g).mat (matMul T (matTrans (π₁.act g).mat))) (π₁.act g).mat i j =
        (((π₁.act g).den : Int) * ((π₁.act g).den : Int)) * matMul (π₂.act g).mat T i j := by
      rw [matMul_assoc, matMul_assoc, (π₁.orth g).2, matMul_scaleId_right]
      unfold matMul
      rw [← finSum_mul_left]
      exact finSum_congr (fun k => (Int.mul_left_comm _ _ _).symm)
    have hrhs :
        matMul (fun a b => ((π₁.act g).den : Int) * ((π₂.act g).den : Int) * T a b) (π₁.act g).mat i j =
        ((π₁.act g).den : Int) * ((π₂.act g).den : Int) * matMul T (π₁.act g).mat i j := by
      unfold matMul
      rw [← finSum_mul_left]
      exact finSum_congr (fun k => Int.mul_assoc _ _ _)
    rw [hlhs, hrhs] at hmul
    have hd1 : (0 : Int) < ((π₁.act g).den : Int) := int_natCast_pos (π₁.act g).den_pos
    have hmul' :
        ((π₁.act g).den : Int) * (((π₂.act g).den : Int) * matMul T (π₁.act g).mat i j) =
        ((π₁.act g).den : Int) * (((π₁.act g).den : Int) * matMul (π₂.act g).mat T i j) := by
      rw [← Int.mul_assoc, ← hmul, Int.mul_assoc]
    exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hd1) hmul'
  have hT0 := hno T hT
  intro p
  have hp : p = pairIdx (fstIdx hn p) (sndIdx hn p) := by
    apply (pairIdx_eq_iff hn _ _).mpr
    exact ⟨(fstIdx_pairIdx hn _ _).symm, (sndIdx_pairIdx hn _ _).symm⟩
  rw [hp]
  exact hT0 (fstIdx hn p) (sndIdx hn p)

private theorem hrv_isolation {Γ : DiscGroup} {S : List Γ.G} {κ_num κ_den n : Nat}
    (π₁ π₂ : OrthRep Γ n) (hn : 0 < n)
    (hT : HasPropertyT Γ S κ_num κ_den) (hno : HasNoIntertwiner π₁ π₂) :
    ∃ s ∈ S,
      ((κ_den : Int) * (κ_den : Int)) * hsDistSq (π₁.act s) (π₂.act s) ≥
      ((κ_num : Int) * (κ_num : Int)) *
        ((((π₁.act s).den : Int) * ((π₂.act s).den : Int)) *
         (((π₁.act s).den : Int) * ((π₂.act s).den : Int))) * (n : Int) := by
  let vId : Fin (n * n) → Int := fun p => if fstIdx hn p = sndIdx hn p then 1 else 0
  have hvId_nz : ∃ p : Fin (n * n), vId p ≠ 0 := by
    refine ⟨pairIdx ⟨0, hn⟩ ⟨0, hn⟩, ?_⟩
    simp [vId, fstIdx_pairIdx, sndIdx_pairIdx]
  have hvId_norm : vecNormSq vId = (n : Int) := by
    unfold vecNormSq vecDot
    rw [finSum_prod_eq]
    have hinner : ∀ i : Fin n,
        finSum (fun j : Fin n => vId (pairIdx i j) * vId (pairIdx i j)) = 1 := by
      intro i
      rw [finSum_congr (g := fun j : Fin n => if i = j then (1 : Int) else 0)]
      · exact finSum_ite_eq i (fun _ => 1)
      · intro j
        simp only [vId, fstIdx_pairIdx, sndIdx_pairIdx]
        by_cases h : i = j <;> simp [h]
    change finSum (fun i : Fin n => finSum (fun j : Fin n => vId (pairIdx i j) * vId (pairIdx i j))) = (n : Int)
    rw [finSum_congr hinner, finSum_const, Int.mul_one]
  obtain ⟨_, _, hprop⟩ := hT
  obtain ⟨s, hsS, hineq⟩ := hprop (n * n) (homRep hn π₁ π₂) (homRep_hasNoInvariant hn π₁ π₂ hno) vId hvId_nz
  refine ⟨s, hsS, ?_⟩
  rw [hvId_norm] at hineq
  have hnorm_eq :
      vecNormSq (fun p => matVec ((homRep hn π₁ π₂).act s).mat vId p -
        (((homRep hn π₁ π₂).act s).den : Int) * vId p) =
      hsDistSq (π₁.act s) (π₂.act s) := by
    let U := π₁.act s
    let V := π₂.act s
    let D : Fin n → Fin n → Int :=
      fun i j => matMul V.mat (matTrans U.mat) i j - ((U.den : Int) * (V.den : Int)) * scaleId n 1 i j
    have hvec_eq :
        vecNormSq (fun p => matVec ((homRep hn π₁ π₂).act s).mat vId p -
          (((homRep hn π₁ π₂).act s).den : Int) * vId p) =
        finSum (fun i => finSum (fun j => D i j * D i j)) := by
      unfold vecNormSq vecDot
      rw [finSum_prod_eq]
      refine finSum_congr (fun i => finSum_congr (fun j => ?_))
      have hmv : matVec ((homRep hn π₁ π₂).act s).mat vId (pairIdx i j) =
                 matMul V.mat (matTrans U.mat) i j := by
        change matVec (homQMat hn U V).mat vId (pairIdx i j) = matMul V.mat (matTrans U.mat) i j
        rw [homMatVec_eq hn U V vId i j]
        have hId : (fun a b => vId (pairIdx a b)) = scaleId n 1 := by
          funext a b
          simp [vId, scaleId, fstIdx_pairIdx, sndIdx_pairIdx]
        rw [hId, matMul_scaleId_left]
        unfold matMul
        exact finSum_congr (fun k => by simp only [Int.one_mul])
      have hvid : vId (pairIdx i j) = scaleId n 1 i j := by
        simp [vId, scaleId, fstIdx_pairIdx, sndIdx_pairIdx]
      have hden : (((homRep hn π₁ π₂).act s).den : Int) = (U.den : Int) * (V.den : Int) := by
        simp [homRep, homQMat, U, V, Int.natCast_mul]
      change (matVec ((homRep hn π₁ π₂).act s).mat vId (pairIdx i j) -
              (((homRep hn π₁ π₂).act s).den : Int) * vId (pairIdx i j)) *
             (matVec ((homRep hn π₁ π₂).act s).mat vId (pairIdx i j) -
              (((homRep hn π₁ π₂).act s).den : Int) * vId (pairIdx i j)) = D i j * D i j
      rw [hmv, hvid, hden]
    rw [hvec_eq]
    have hDU : matMul D U.mat =
        fun i j => (U.den : Int) * ((U.den : Int) * V.mat i j - (V.den : Int) * U.mat i j) := by
      funext i j
      unfold matMul D
      have hsub :
          finSum (fun k => (matMul V.mat (matTrans U.mat) i k -
              (U.den : Int) * (V.den : Int) * scaleId n 1 i k) * U.mat k j) =
          matMul (matMul V.mat (matTrans U.mat)) U.mat i j -
          (U.den : Int) * (V.den : Int) * matMul (scaleId n 1) U.mat i j := by
        have h1 : ∀ k,
            (matMul V.mat (matTrans U.mat) i k -
              (U.den : Int) * (V.den : Int) * scaleId n 1 i k) * U.mat k j =
            matMul V.mat (matTrans U.mat) i k * U.mat k j +
            (-((U.den : Int) * (V.den : Int)) * (scaleId n 1 i k * U.mat k j)) := by
          intro k
          rw [Int.sub_mul, Int.sub_eq_add_neg, Int.neg_mul, Int.mul_assoc]
        rw [finSum_congr h1, finSum_add, finSum_mul_left, Int.neg_mul, ← Int.sub_eq_add_neg]
        rfl
      rw [hsub, matMul_assoc, (π₁.orth s).2, matMul_scaleId_right, matMul_scaleId_left]
      simp only [Int.one_mul]
      rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_assoc (U.den : Int) (V.den : Int)]
    have hsq := hsNormSq_matMul_orth_right D U (π₁.orth s)
    rw [hDU] at hsq
    have hhs :
        finSum (fun i => finSum (fun j =>
          ((U.den : Int) * ((U.den : Int) * V.mat i j - (V.den : Int) * U.mat i j)) *
          ((U.den : Int) * ((U.den : Int) * V.mat i j - (V.den : Int) * U.mat i j)))) =
        ((U.den : Int) * (U.den : Int)) * hsDistSq U V := by
      unfold hsDistSq
      rw [← finSum_mul_left]
      refine finSum_congr (fun i => ?_)
      rw [← finSum_mul_left]
      refine finSum_congr (fun j => ?_)
      have hneg : ((U.den : Int) * V.mat i j - (V.den : Int) * U.mat i j) *
                  ((U.den : Int) * V.mat i j - (V.den : Int) * U.mat i j) =
                  ((V.den : Int) * U.mat i j - (U.den : Int) * V.mat i j) *
                  ((V.den : Int) * U.mat i j - (U.den : Int) * V.mat i j) := by
        have hswap : (U.den : Int) * V.mat i j - (V.den : Int) * U.mat i j =
                     -((V.den : Int) * U.mat i j - (U.den : Int) * V.mat i j) := by omega
        rw [hswap, Int.neg_mul_neg]
      rw [← hneg]
      rw [Int.mul_assoc, Int.mul_left_comm ((U.den : Int) * V.mat i j - (V.den : Int) * U.mat i j), ← Int.mul_assoc]
    rw [hhs] at hsq
    have hd1 : (0 : Int) < (U.den : Int) * (U.den : Int) :=
      Int.mul_pos (int_natCast_pos U.den_pos) (int_natCast_pos U.den_pos)
    exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hd1) hsq.symm
  rw [hnorm_eq] at hineq
  simpa [homRep, homQMat, Int.natCast_mul] using hineq

/-! ## Section 3: Discrete Cauchy-Schwarz, Bit-Encoding, and `c^{n^2}` Bound (Part 2) -/

private def finSumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => finSumNat (fun i => f i.castSucc) + f (Fin.last _)

private theorem finSumNat_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSumNat f ≤ finSumNat g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [finSumNat]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last m))

private theorem finSumNat_add {n : Nat} (f g : Fin n → Nat) :
    finSumNat (fun i => f i + g i) = finSumNat f + finSumNat g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSumNat]
    rw [ih]
    omega

private theorem finSumNat_const (n c : Nat) :
    finSumNat (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [finSumNat]
  | succ m ih =>
    simp only [finSumNat, ih, Nat.add_mul, Nat.one_mul]

private theorem finSumNat_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSumNat (fun i => c * f i) = c * finSumNat f := by
  induction n with
  | zero => simp [finSumNat]
  | succ m ih =>
    simp only [finSumNat, ih, Nat.mul_add]

private theorem finSumNat_cast {n : Nat} (f : Fin n → Nat) :
    (finSumNat f : Int) = finSum (fun i => (f i : Int)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSumNat, finSum, Int.natCast_add, ih]

private theorem cauchy_schwarz_nat {n : Nat} (f : Fin n → Nat) :
    finSumNat f * finSumNat f ≤ n * finSumNat (fun i => f i * f i) := by
  induction n with
  | zero => simp [finSumNat]
  | succ m ih =>
    simp only [finSumNat]
    let S := finSumNat (fun i : Fin m => f i.castSucc)
    let Q := finSumNat (fun i : Fin m => f i.castSucc * f i.castSucc)
    let a := f (Fin.last m)
    have hih : S * S ≤ m * Q := ih (fun i => f i.castSucc)
    cases m with
    | zero =>
      have hS0 : S = 0 := rfl
      have hQ0 : Q = 0 := rfl
      change (S + a) * (S + a) ≤ (0 + 1) * (Q + a * a)
      rw [hS0, hQ0]
      simp
    | succ k =>
      have hm_pos : 0 < k + 1 := Nat.succ_pos k
      have hsq : 0 ≤ (((k + 1 : Nat) : Int) * (a : Int) - (S : Int)) *
                     (((k + 1 : Nat) : Int) * (a : Int) - (S : Int)) :=
        int_mul_self_nonneg _
      have h2aS : 2 * (k + 1) * a * S ≤ (k + 1) * (k + 1) * (a * a) + S * S := by
        have hI : (2 * ((k + 1 : Nat) : Int) * (a : Int) * (S : Int)) ≤
                  ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) * ((a : Int) * (a : Int)) +
                  (S : Int) * (S : Int) := by
          have hexp :
              (((k + 1 : Nat) : Int) * (a : Int) - (S : Int)) *
              (((k + 1 : Nat) : Int) * (a : Int) - (S : Int)) =
              ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) * ((a : Int) * (a : Int)) +
              (S : Int) * (S : Int) - 2 * ((k + 1 : Nat) : Int) * (a : Int) * (S : Int) := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
            have h1 : ((k + 1 : Nat) : Int) * (a : Int) * (((k + 1 : Nat) : Int) * (a : Int)) =
                      ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) * ((a : Int) * (a : Int)) := by
              rw [Int.mul_assoc, Int.mul_left_comm (a : Int), ← Int.mul_assoc]
            have h2 : (S : Int) * (((k + 1 : Nat) : Int) * (a : Int)) =
                      ((k + 1 : Nat) : Int) * (a : Int) * (S : Int) := Int.mul_comm _ _
            have h3 : 2 * ((k + 1 : Nat) : Int) * (a : Int) * (S : Int) =
                      2 * (((k + 1 : Nat) : Int) * (a : Int) * (S : Int)) := by
              rw [Int.mul_assoc 2, Int.mul_assoc 2]
            rw [h1, h2, h3]
            omega
          omega
        exact Int.ofNat_le.mp (by simpa [Int.natCast_mul, Int.natCast_add] using hI)
      have hmul_ineq : (k + 1) * ((S + a) * (S + a)) ≤ (k + 1) * ((k + 1 + 1) * (Q + a * a)) := by
        have hlhs : (k + 1) * ((S + a) * (S + a)) =
                    (k + 1) * (S * S) + 2 * (k + 1) * a * S + (k + 1) * (a * a) := by
          have h1 : (S + a) * (S + a) = S * S + 2 * a * S + a * a := by
            have h2a : 2 * a * S = a * S + a * S := by rw [Nat.two_mul, Nat.add_mul]
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm S a, h2a]
            omega
          rw [h1, Nat.mul_add, Nat.mul_add]
          have h2 : (k + 1) * (2 * a * S) = 2 * (k + 1) * a * S := by
            rw [← Nat.mul_assoc (k + 1), ← Nat.mul_assoc (k + 1), Nat.mul_comm (k + 1) 2]
          rw [h2]
        have hrhs : (k + 1) * ((k + 1 + 1) * (Q + a * a)) =
                    (k + 1) * ((k + 1) * Q) + (k + 1) * Q +
                    (k + 1) * (k + 1) * (a * a) + (k + 1) * (a * a) := by
          rw [Nat.mul_add (k + 1 + 1), Nat.mul_add (k + 1), Nat.add_mul (k + 1) 1 Q,
              Nat.one_mul, Nat.mul_add (k + 1), Nat.add_mul (k + 1) 1 (a * a),
              Nat.one_mul, Nat.mul_add (k + 1), ← Nat.mul_assoc (k + 1) (k + 1) (a * a)]
          omega
        rw [hlhs, hrhs]
        have hstep1 : (k + 1) * (S * S) ≤ (k + 1) * ((k + 1) * Q) := Nat.mul_le_mul_left _ hih
        have hstep2 : 2 * (k + 1) * a * S ≤ (k + 1) * (k + 1) * (a * a) + (k + 1) * Q :=
          Nat.le_trans h2aS (Nat.add_le_add_left hih _)
        omega
      exact Nat.le_of_mul_le_mul_left hmul_ineq hm_pos

private def roundEntry {n : Nat} (L : Nat) (U : QMat n) (i j : Fin n) : Int :=
  ((L : Int) * U.mat i j) / (U.den : Int)

private theorem roundEntry_rem_bounds {n : Nat} (L : Nat) (U : QMat n) (i j : Fin n) :
    0 ≤ (L : Int) * U.mat i j - (U.den : Int) * roundEntry L U i j ∧
    (L : Int) * U.mat i j - (U.den : Int) * roundEntry L U i j < (U.den : Int) := by
  unfold roundEntry
  have hd : (0 : Int) < (U.den : Int) := int_natCast_pos U.den_pos
  have heq : (L : Int) * U.mat i j - (U.den : Int) * (((L : Int) * U.mat i j) / (U.den : Int)) =
             ((L : Int) * U.mat i j) % (U.den : Int) := by
    have hdiv := Int.mul_ediv_add_emod ((L : Int) * U.mat i j) (U.den : Int)
    omega
  rw [heq]
  exact ⟨Int.emod_nonneg _ (Int.ne_of_gt hd), Int.emod_lt_of_pos _ hd⟩

private theorem roundEntry_abs_le {n : Nat} (L : Nat) (U : QMat n) (i j : Fin n) :
    U.den * (roundEntry L U i j).natAbs ≤ L * (U.mat i j).natAbs + U.den := by
  have ⟨hr0, hru⟩ := roundEntry_rem_bounds L U i j
  have hI : ((U.den : Int) * ((roundEntry L U i j).natAbs : Int)) ≤
            (L : Int) * ((U.mat i j).natAbs : Int) + (U.den : Int) := by
    have h1 : (U.den : Int) * roundEntry L U i j ≤ (L : Int) * U.mat i j := by omega
    have h2 : (L : Int) * U.mat i j - (U.den : Int) < (U.den : Int) * roundEntry L U i j := by omega
    have hUa : -((U.mat i j).natAbs : Int) ≤ U.mat i j ∧ U.mat i j ≤ ((U.mat i j).natAbs : Int) := by
      cases U.mat i j with
      | ofNat k => simp
      | negSucc k => simp [Int.negSucc_eq]; omega
    have hL0 : (0 : Int) ≤ (L : Int) := Int.natCast_nonneg L
    have hLU1 : (L : Int) * U.mat i j ≤ (L : Int) * ((U.mat i j).natAbs : Int) :=
      Int.mul_le_mul_of_nonneg_left hUa.2 hL0
    have hLU2 : -((L : Int) * ((U.mat i j).natAbs : Int)) ≤ (L : Int) * U.mat i j := by
      rw [← Int.mul_neg]
      exact Int.mul_le_mul_of_nonneg_left hUa.1 hL0
    cases hrz : roundEntry L U i j with
    | ofNat k =>
      rw [hrz] at h1
      simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at h1 ⊢
      omega
    | negSucc k =>
      rw [hrz] at h2
      simp only [Int.natAbs_negSucc, Nat.succ_eq_add_one]
      have hneg : (U.den : Int) * Int.negSucc k = -((U.den : Int) * ((k + 1 : Nat) : Int)) := by
        rw [Int.negSucc_eq, Int.mul_neg]
        simp [Int.natCast_add]
      rw [hneg] at h2
      omega
  exact Int.ofNat_le.mp (by simpa [Int.natCast_mul, Int.natCast_add] using hI)

private theorem orth_l1_round_bound {n : Nat} (hn : 0 < n) (q : Nat) (U : QMat n)
    (hU : IsOrthQMat U) :
    finSumNat (fun p : Fin (n * n) =>
      (roundEntry ((Nat.sqrt n + 1) * q) U (fstIdx hn p) (sndIdx hn p)).natAbs) ≤
    (2 * q + 1) * (n * n) := by
  let L := (Nat.sqrt n + 1) * q
  have hsum_step :
      U.den * finSumNat (fun p : Fin (n * n) => (roundEntry L U (fstIdx hn p) (sndIdx hn p)).natAbs) ≤
      L * finSumNat (fun p : Fin (n * n) => (U.mat (fstIdx hn p) (sndIdx hn p)).natAbs) +
      (n * n) * U.den := by
    rw [← finSumNat_mul_left, ← finSumNat_mul_left, ← finSumNat_const (n * n) U.den, ← finSumNat_add]
    exact finSumNat_le (fun p => roundEntry_abs_le L U (fstIdx hn p) (sndIdx hn p))
  have hsq_sum :
      finSumNat (fun p : Fin (n * n) =>
        (U.mat (fstIdx hn p) (sndIdx hn p)).natAbs *
        (U.mat (fstIdx hn p) (sndIdx hn p)).natAbs) = n * (U.den * U.den) := by
    apply Int.ofNat.inj
    simp only [Int.ofNat_eq_natCast]
    rw [finSumNat_cast]
    have hcast :
        finSum (fun p : Fin (n * n) =>
          (((U.mat (fstIdx hn p) (sndIdx hn p)).natAbs *
            (U.mat (fstIdx hn p) (sndIdx hn p)).natAbs : Nat) : Int)) =
        finSum (fun p : Fin (n * n) =>
          U.mat (fstIdx hn p) (sndIdx hn p) * U.mat (fstIdx hn p) (sndIdx hn p)) := by
      refine finSum_congr (fun p => ?_)
      rw [Int.natCast_mul]
      exact Int.natAbs_mul_self
    rw [hcast, finSum_prod_eq]
    have hdiag : ∀ i : Fin n,
        finSum (fun j : Fin n =>
          U.mat (fstIdx hn (pairIdx i j)) (sndIdx hn (pairIdx i j)) *
          U.mat (fstIdx hn (pairIdx i j)) (sndIdx hn (pairIdx i j))) =
        (U.den : Int) * (U.den : Int) := by
      intro i
      have h1 := congrFun (congrFun hU.1 i) i
      unfold matMul matTrans scaleId at h1
      simp only [↓reduceIte] at h1
      rw [← h1]
      exact finSum_congr (fun j => by rw [fstIdx_pairIdx hn i j, sndIdx_pairIdx hn i j])
    change finSum (fun i : Fin n => finSum (fun j : Fin n =>
        U.mat (fstIdx hn (pairIdx i j)) (sndIdx hn (pairIdx i j)) *
        U.mat (fstIdx hn (pairIdx i j)) (sndIdx hn (pairIdx i j)))) = _
    rw [finSum_congr hdiag, finSum_const]
    simp [Int.natCast_mul]
  have hcs := cauchy_schwarz_nat (fun p : Fin (n * n) => (U.mat (fstIdx hn p) (sndIdx hn p)).natAbs)
  rw [hsq_sum] at hcs
  have hsqrt_ge : 1 ≤ Nat.sqrt n := by
    cases hsq : Nat.sqrt n with
    | zero =>
      have hlt := Nat.lt_succ_sqrt n
      rw [hsq] at hlt
      omega
    | succ _ => omega
  have hsqrt_sq : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ 4 * n := by
    have h1 : Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n := by omega
    have h2 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ (2 * Nat.sqrt n) * (2 * Nat.sqrt n) :=
      Nat.mul_le_mul h1 h1
    have h3 : (2 * Nat.sqrt n) * (2 * Nat.sqrt n) = 4 * (Nat.sqrt n * Nat.sqrt n) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm (Nat.sqrt n) 2, ← Nat.mul_assoc]
    have h4 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    omega
  have hL_sq : L * L ≤ 4 * n * (q * q) := by
    have h1 : L * L = ((Nat.sqrt n + 1) * (Nat.sqrt n + 1)) * (q * q) := by
      simp only [L]
      rw [Nat.mul_assoc, Nat.mul_left_comm q, ← Nat.mul_assoc]
    rw [h1]
    exact Nat.mul_le_mul_right (q * q) hsqrt_sq
  let S1 := finSumNat (fun p : Fin (n * n) => (U.mat (fstIdx hn p) (sndIdx hn p)).natAbs)
  have hLS1_sq : (L * S1) * (L * S1) ≤ (2 * q * (n * n) * U.den) * (2 * q * (n * n) * U.den) := by
    have hlhs : (L * S1) * (L * S1) = (L * L) * (S1 * S1) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm S1, ← Nat.mul_assoc]
    rw [hlhs]
    have hstep1 : (L * L) * (S1 * S1) ≤ (4 * n * (q * q)) * (n * n * (n * (U.den * U.den))) :=
      Nat.mul_le_mul hL_sq hcs
    have hrhs_eq :
        (4 * n * (q * q)) * (n * n * (n * (U.den * U.den))) =
        (2 * q * (n * n) * U.den) * (2 * q * (n * n) * U.den) := by
      have hA : (2 * q * (n * n) * U.den) * (2 * q * (n * n) * U.den) =
                (4 * (q * q)) * ((n * n) * (n * n)) * (U.den * U.den) := by
        calc
          (2 * q * (n * n) * U.den) * (2 * q * (n * n) * U.den)
            = ((2 * q * (n * n)) * (2 * q * (n * n))) * (U.den * U.den) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm U.den, ← Nat.mul_assoc]
          _ = (((2 * q) * (2 * q)) * ((n * n) * (n * n))) * (U.den * U.den) := by
                congr 1
                rw [Nat.mul_assoc, Nat.mul_left_comm (n * n), ← Nat.mul_assoc]
          _ = (4 * (q * q)) * ((n * n) * (n * n)) * (U.den * U.den) := by
                congr 2
                rw [Nat.mul_assoc, Nat.mul_left_comm q 2, ← Nat.mul_assoc]
      have hB : (4 * n * (q * q)) * (n * n * (n * (U.den * U.den))) =
                (4 * (q * q)) * ((n * n) * (n * n)) * (U.den * U.den) := by
        calc
          (4 * n * (q * q)) * (n * n * (n * (U.den * U.den)))
            = ((4 * (q * q)) * n) * ((n * n * n) * (U.den * U.den)) := by
                congr 1
                · rw [Nat.mul_right_comm 4 n (q * q)]
                · rw [← Nat.mul_assoc (n * n)]
          _ = (4 * (q * q)) * (n * (n * n * n)) * (U.den * U.den) := by
                rw [Nat.mul_assoc, ← Nat.mul_assoc n, ← Nat.mul_assoc (4 * (q * q))]
          _ = (4 * (q * q)) * ((n * n) * (n * n)) * (U.den * U.den) := by
                congr 2
                rw [← Nat.mul_assoc n (n * n) n, ← Nat.mul_assoc n n n, Nat.mul_assoc (n * n) n n]
      rw [hA, hB]
    omega
  have hLS1 : L * S1 ≤ 2 * q * (n * n) * U.den := by
    by_cases hle : L * S1 ≤ 2 * q * (n * n) * U.den
    · exact hle
    · have hlt : 2 * q * (n * n) * U.den < L * S1 := Nat.lt_of_not_le hle
      have hsq_lt : (2 * q * (n * n) * U.den) * (2 * q * (n * n) * U.den) < (L * S1) * (L * S1) :=
        Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
  have hcomb : U.den * finSumNat (fun p : Fin (n * n) => (roundEntry L U (fstIdx hn p) (sndIdx hn p)).natAbs) ≤
               U.den * ((2 * q + 1) * (n * n)) := by
    have hr : 2 * q * (n * n) * U.den + (n * n) * U.den = U.den * ((2 * q + 1) * (n * n)) := by
      rw [Nat.add_mul (2 * q) 1 (n * n), Nat.one_mul, Nat.mul_add, Nat.mul_comm U.den, Nat.mul_comm U.den]
    dsimp only [S1] at hLS1
    omega
  exact Nat.le_of_mul_le_mul_left hcomb U.den_pos

private theorem roundEntry_eq_implies_hsDistSq_lt {n : Nat} (hn : 0 < n) (L : Nat)
    (U V : QMat n) (heq : ∀ i j, roundEntry L U i j = roundEntry L V i j) :
    ((L : Int) * (L : Int)) * hsDistSq U V <
    ((n * n : Nat) : Int) * (((U.den : Int) * (V.den : Int)) * ((U.den : Int) * (V.den : Int))) := by
  unfold hsDistSq
  rw [← finSum_mul_left]
  have hinner : ∀ i : Fin n,
      ((L : Int) * (L : Int)) *
        finSum (fun j => ((V.den : Int) * U.mat i j - (U.den : Int) * V.mat i j) *
                         ((V.den : Int) * U.mat i j - (U.den : Int) * V.mat i j)) <
      (n : Int) * (((U.den : Int) * (V.den : Int)) * ((U.den : Int) * (V.den : Int))) := by
    intro i
    rw [← finSum_mul_left, ← finSum_const n (((U.den : Int) * (V.den : Int)) * ((U.den : Int) * (V.den : Int)))]
    refine finSum_lt_finSum hn (fun j => ?_)
    have ⟨hU0, hUu⟩ := roundEntry_rem_bounds L U i j
    have ⟨hV0, hVu⟩ := roundEntry_rem_bounds L V i j
    have hz := heq i j
    let rU := (L : Int) * U.mat i j - (U.den : Int) * roundEntry L U i j
    let rV := (L : Int) * V.mat i j - (V.den : Int) * roundEntry L V i j
    have hdiff : (L : Int) * ((V.den : Int) * U.mat i j - (U.den : Int) * V.mat i j) =
                 (V.den : Int) * rU - (U.den : Int) * rV := by
      simp only [rU, rV]
      rw [hz, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      rw [Int.mul_left_comm (L : Int) (V.den : Int), Int.mul_left_comm (L : Int) (U.den : Int)]
      rw [← Int.mul_assoc (V.den : Int) (U.den : Int), ← Int.mul_assoc (U.den : Int) (V.den : Int),
          Int.mul_comm (V.den : Int) (U.den : Int)]
      omega
    have hdU : (0 : Int) < (U.den : Int) := int_natCast_pos U.den_pos
    have hdV : (0 : Int) < (V.den : Int) := int_natCast_pos V.den_pos
    have hVrU_pos : 0 ≤ (V.den : Int) * rU := Int.mul_nonneg (Int.le_of_lt hdV) hU0
    have hUrV_pos : 0 ≤ (U.den : Int) * rV := Int.mul_nonneg (Int.le_of_lt hdU) hV0
    have hVrU_lt : (V.den : Int) * rU < (U.den : Int) * (V.den : Int) := by
      rw [Int.mul_comm (U.den : Int) (V.den : Int)]
      exact Int.mul_lt_mul_of_pos_left hUu hdV
    have hUrV_lt : (U.den : Int) * rV < (U.den : Int) * (V.den : Int) :=
      Int.mul_lt_mul_of_pos_left hVu hdU
    let X := (V.den : Int) * rU - (U.den : Int) * rV
    let B := (U.den : Int) * (V.den : Int)
    have hX_lt : X < B := by omega
    have hX_gt : -B < X := by omega
    have hXsq : X * X < B * B := by
      have h1 : 0 < B - X := by omega
      have h2 : 0 < B + X := by omega
      have h3 : 0 < (B - X) * (B + X) := Int.mul_pos h1 h2
      have h4 : (B - X) * (B + X) = B * B - X * X := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm X B]
        omega
      omega
    have hsq_eq :
        ((L : Int) * (L : Int)) *
          (((V.den : Int) * U.mat i j - (U.den : Int) * V.mat i j) *
           ((V.den : Int) * U.mat i j - (U.den : Int) * V.mat i j)) = X * X := by
      dsimp only [X]
      rw [← hdiff]
      rw [Int.mul_assoc, Int.mul_left_comm (L : Int) ((V.den : Int) * U.mat i j - (U.den : Int) * V.mat i j),
          ← Int.mul_assoc]
    rw [hsq_eq]
    exact hXsq
  calc
    finSum (fun i => ((L : Int) * (L : Int)) *
        finSum (fun j => ((V.den : Int) * U.mat i j - (U.den : Int) * V.mat i j) *
                         ((V.den : Int) * U.mat i j - (U.den : Int) * V.mat i j)))
      < finSum (fun _ : Fin n =>
          (n : Int) * (((U.den : Int) * (V.den : Int)) * ((U.den : Int) * (V.den : Int)))) :=
        finSum_lt_finSum hn hinner
    _ = ((n * n : Nat) : Int) * (((U.den : Int) * (V.den : Int)) * ((U.den : Int) * (V.den : Int))) := by
        rw [finSum_const, Int.natCast_mul, ← Int.mul_assoc]

/-! ### Prefix-Free Bit Encoding of `L¹`-Bounded Integer Vectors -/

private def encInt (z : Int) : List Bool :=
  (if 0 ≤ z then false else true) :: (List.replicate z.natAbs true ++ [false])

private theorem encInt_len (z : Int) : (encInt z).length = z.natAbs + 2 := by
  simp [encInt, List.length_append, List.length_replicate]

private theorem replicate_true_false_inj : ∀ (a b : Nat) (r1 r2 : List Bool),
    List.replicate a true ++ false :: r1 = List.replicate b true ++ false :: r2 →
    a = b ∧ r1 = r2
  | 0, 0, r1, r2, h => by
    simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at h
    exact ⟨rfl, h.2⟩
  | 0, b + 1, r1, r2, h => by
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append, List.cons.injEq] at h
    exact absurd h.1 (by decide)
  | a + 1, 0, r1, r2, h => by
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append, List.cons.injEq] at h
    exact absurd h.1 (by decide)
  | a + 1, b + 1, r1, r2, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
    have ⟨hab, hr⟩ := replicate_true_false_inj a b r1 r2 h.2
    exact ⟨congrArg Nat.succ hab, hr⟩

private theorem encInt_prefix_free (a b : Int) (r1 r2 : List Bool)
    (h : encInt a ++ r1 = encInt b ++ r2) : a = b ∧ r1 = r2 := by
  unfold encInt at h
  simp only [List.cons_append, List.append_assoc, List.cons.injEq] at h
  have ⟨hsgn, hrest⟩ := h
  have ⟨habs, hr⟩ := replicate_true_false_inj a.natAbs b.natAbs r1 r2 hrest
  refine ⟨?_, hr⟩
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp [ha, hb] at hsgn
    omega
  · simp [ha, hb] at hsgn
  · simp [ha, hb] at hsgn
  · simp [ha, hb] at hsgn
    omega

private def encVec : {N : Nat} → (Fin N → Int) → List Bool
  | 0, _ => []
  | _ + 1, v => encVec (fun i => v i.castSucc) ++ encInt (v (Fin.last _))

private theorem encVec_len {N : Nat} (v : Fin N → Int) :
    (encVec v).length = finSumNat (fun i => (v i).natAbs) + 2 * N := by
  induction N with
  | zero => rfl
  | succ m ih =>
    simp only [encVec, finSumNat, List.length_append, ih, encInt_len]
    omega

private theorem encVec_prefix_free {N : Nat} (v w : Fin N → Int) (r1 r2 : List Bool)
    (h : encVec v ++ r1 = encVec w ++ r2) : v = w ∧ r1 = r2 := by
  induction N generalizing r1 r2 with
  | zero =>
    refine ⟨funext (fun i => i.elim0), ?_⟩
    simpa [encVec] using h
  | succ m ih =>
    simp only [encVec, List.append_assoc] at h
    have ⟨hinit, htail⟩ := ih (fun i => v i.castSucc) (fun i => w i.castSucc) _ _ h
    have ⟨hlast, hr⟩ := encInt_prefix_free (v (Fin.last m)) (w (Fin.last m)) r1 r2 htail
    refine ⟨funext (fun i => ?_), hr⟩
    by_cases hl : i = Fin.last m
    · subst hl; exact hlast
    · have hi : i.val < m := by
        have hlt := i.isLt
        have hne : i.val ≠ m := fun hv => hl (Fin.ext hv)
        omega
      have hcast : i = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext rfl
      rw [hcast]
      exact congrFun hinit ⟨i.val, hi⟩

private def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

private theorem bitsToNat_lt : ∀ (bs : List Bool), bitsToNat bs < 2 ^ bs.length
  | [] => by decide
  | b :: bs => by
    simp only [bitsToNat, List.length_cons, Nat.pow_succ]
    have ih := bitsToNat_lt bs
    cases b <;> simp <;> omega

private theorem bitsToNat_inj : ∀ (bs cs : List Bool),
    bs.length = cs.length → bitsToNat bs = bitsToNat cs → bs = cs
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | b :: bs, c :: cs, hlen, hval => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [bitsToNat] at hval
    have hbc : b = c := by cases b <;> cases c <;> (try rfl) <;> simp at hval <;> omega
    subst hbc
    have htail : bitsToNat bs = bitsToNat cs := by cases b <;> simp at hval <;> omega
    rw [bitsToNat_inj bs cs hlen htail]

private def encL1Vec {N B : Nat} (v : Fin N → Int)
    (hv : finSumNat (fun i => (v i).natAbs) ≤ B) : Fin (2 ^ (2 * N + B)) :=
  let pad := (2 * N + B) - (encVec v).length
  let bs := encVec v ++ List.replicate pad false
  ⟨bitsToNat bs, by
    have hlen : bs.length = 2 * N + B := by
      simp only [bs, pad, List.length_append, List.length_replicate, encVec_len]
      omega
    rw [← hlen]
    exact bitsToNat_lt bs⟩

private theorem encL1Vec_inj {N B : Nat} (v w : Fin N → Int)
    (hv : finSumNat (fun i => (v i).natAbs) ≤ B)
    (hw : finSumNat (fun i => (w i).natAbs) ≤ B)
    (h : encL1Vec v hv = encL1Vec w hw) : v = w := by
  have hval : bitsToNat (encVec v ++ List.replicate ((2 * N + B) - (encVec v).length) false) =
              bitsToNat (encVec w ++ List.replicate ((2 * N + B) - (encVec w).length) false) :=
    congrArg Fin.val h
  have hlen1 : (encVec v ++ List.replicate ((2 * N + B) - (encVec v).length) false).length = 2 * N + B := by
    simp only [List.length_append, List.length_replicate, encVec_len]; omega
  have hlen2 : (encVec w ++ List.replicate ((2 * N + B) - (encVec w).length) false).length = 2 * N + B := by
    simp only [List.length_append, List.length_replicate, encVec_len]; omega
  have hlist := bitsToNat_inj _ _ (hlen1.trans hlen2.symm) hval
  exact (encVec_prefix_free v w _ _ hlist).1

private def packDigits (R : Nat) : List (Fin R) → Nat
  | [] => 0
  | d :: ds => d.val + R * packDigits R ds

private theorem packDigits_lt (R : Nat) : ∀ (ds : List (Fin R)),
    packDigits R ds < R ^ ds.length
  | [] => by simp [packDigits]
  | d :: ds => by
    simp only [packDigits, List.length_cons, Nat.pow_succ]
    have ih := packDigits_lt R ds
    have h1 : d.val + R * packDigits R ds < R + R * packDigits R ds := Nat.add_lt_add_right d.isLt _
    have h2 : R + R * packDigits R ds = R * (packDigits R ds + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have h3 : R * (packDigits R ds + 1) ≤ R * R ^ ds.length := Nat.mul_le_mul_left R ih
    rw [Nat.mul_comm (R ^ ds.length) R]
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3

private theorem packDigits_inj (R : Nat) : ∀ (ds es : List (Fin R)),
    ds.length = es.length → packDigits R ds = packDigits R es → ds = es
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | d :: ds, e :: es, hlen, hval => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [packDigits] at hval
    have hmod : (d.val + R * packDigits R ds) % R = (e.val + R * packDigits R es) % R :=
      congrArg (· % R) hval
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt d.isLt, Nat.mod_eq_of_lt e.isLt] at hmod
    have hde : d = e := Fin.ext hmod
    subst hde
    have hRpos : 0 < R := Nat.lt_of_le_of_lt (Nat.zero_le d.val) d.isLt
    have htail : packDigits R ds = packDigits R es := by
      have h1 : R * packDigits R ds = R * packDigits R es := by omega
      exact Nat.eq_of_mul_eq_mul_left hRpos h1
    rw [packDigits_inj R ds es hlen htail]

private theorem fin_card_le_of_injective : ∀ {M R : Nat} (f : Fin M → Fin R),
    (∀ a b, f a = f b → a = b) → M ≤ R
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, 0, f, _ => (f ⟨0, Nat.succ_pos m⟩).elim0
  | m + 1, r + 1, f, hf => by
    let lastVal := f (Fin.last m)
    let g : Fin m → Fin r := fun i =>
      if hlt : (f i.castSucc).val < lastVal.val then
        ⟨(f i.castSucc).val, by
          have hl : lastVal.val ≤ r := Nat.le_of_lt_succ lastVal.isLt
          exact Nat.lt_of_lt_of_le hlt hl⟩
      else
        ⟨(f i.castSucc).val - 1, by
          have hne : f i.castSucc ≠ lastVal := by
            intro heq
            have hidx := hf i.castSucc (Fin.last m) heq
            have hv := congrArg Fin.val hidx
            simp only [Fin.val_castSucc, Fin.val_last] at hv
            omega
          have hgt : lastVal.val < (f i.castSucc).val := by
            have hneV : (f i.castSucc).val ≠ lastVal.val := fun hv => hne (Fin.ext hv)
            omega
          have hfi : (f i.castSucc).val ≤ r := Nat.le_of_lt_succ (f i.castSucc).isLt
          omega⟩
    have hg : ∀ a b : Fin m, g a = g b → a = b := by
      intro a b hab
      have hval := congrArg Fin.val hab
      dsimp only [g] at hval
      by_cases ha : (f a.castSucc).val < lastVal.val <;>
      by_cases hb : (f b.castSucc).val < lastVal.val
      · simp only [ha, hb, ↓reduceDIte] at hval
        have hcast := hf a.castSucc b.castSucc (Fin.ext hval)
        exact Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val hcast)
      · simp only [ha, hb, ↓reduceDIte] at hval
        have hne : f b.castSucc ≠ lastVal := by
          intro heq
          have hv := congrArg Fin.val (hf b.castSucc (Fin.last m) heq)
          simp only [Fin.val_castSucc, Fin.val_last] at hv
          omega
        have hgt : lastVal.val < (f b.castSucc).val := by
          have hneV : (f b.castSucc).val ≠ lastVal.val := fun hv => hne (Fin.ext hv)
          omega
        omega
      · simp only [ha, hb, ↓reduceDIte] at hval
        have hne : f a.castSucc ≠ lastVal := by
          intro heq
          have hv := congrArg Fin.val (hf a.castSucc (Fin.last m) heq)
          simp only [Fin.val_castSucc, Fin.val_last] at hv
          omega
        have hgt : lastVal.val < (f a.castSucc).val := by
          have hneV : (f a.castSucc).val ≠ lastVal.val := fun hv => hne (Fin.ext hv)
          omega
        omega
      · simp only [ha, hb, ↓reduceDIte] at hval
        have hnea : f a.castSucc ≠ lastVal := by
          intro heq
          have hv := congrArg Fin.val (hf a.castSucc (Fin.last m) heq)
          simp only [Fin.val_castSucc, Fin.val_last] at hv
          omega
        have hneb : f b.castSucc ≠ lastVal := by
          intro heq
          have hv := congrArg Fin.val (hf b.castSucc (Fin.last m) heq)
          simp only [Fin.val_castSucc, Fin.val_last] at hv
          omega
        have hgta : lastVal.val < (f a.castSucc).val := by
          have hneV : (f a.castSucc).val ≠ lastVal.val := fun hv => hnea (Fin.ext hv)
          omega
        have hgtb : lastVal.val < (f b.castSucc).val := by
          have hneV : (f b.castSucc).val ≠ lastVal.val := fun hv => hneb (Fin.ext hv)
          omega
        have hfeq : (f a.castSucc).val = (f b.castSucc).val := by omega
        have hcast := hf a.castSucc b.castSucc (Fin.ext hfeq)
        exact Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val hcast)
    exact Nat.succ_le_succ (fin_card_le_of_injective g hg)

private theorem hrv_counting_bound {Γ : DiscGroup} {S : List Γ.G} {κ_num κ_den : Nat}
    (hT : HasPropertyT Γ S κ_num κ_den) :
    ∃ c : Nat, ∀ (n M : Nat) (reps : Fin M → OrthRep Γ n),
      0 < n →
      (∀ a b : Fin M, a ≠ b → HasNoIntertwiner (reps a) (reps b)) →
      M ≤ c ^ (n * n) := by
  have ⟨hkn_pos, hkd_pos, _⟩ := hT
  let q := κ_den / κ_num + 1
  let K := 2 * q + 1
  refine ⟨2 ^ ((K + 2) * S.length), ?_⟩
  intro n M reps hn hpair
  let L := (Nat.sqrt n + 1) * q
  let R := 2 ^ (2 * (n * n) + K * (n * n))
  have hpow_eq : R ^ S.length = (2 ^ ((K + 2) * S.length)) ^ (n * n) := by
    simp only [R]
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    congr 1
    have h1 : 2 * (n * n) + K * (n * n) = (K + 2) * (n * n) := by
      rw [Nat.add_comm (2 * (n * n)), ← Nat.add_mul]
    rw [h1, Nat.mul_assoc, Nat.mul_comm (n * n) S.length, ← Nat.mul_assoc]
  let encRep : Fin M → Fin (R ^ S.length) := fun a =>
    let digits : List (Fin R) := S.map (fun s =>
      encL1Vec (fun p : Fin (n * n) => roundEntry L (reps a |>.act s) (fstIdx hn p) (sndIdx hn p))
        (orth_l1_round_bound hn q (reps a |>.act s) ((reps a).orth s)))
    ⟨packDigits R digits, by
      have hlen : digits.length = S.length := List.length_map _
      rw [← hlen]
      exact packDigits_lt R digits⟩
  have henc_inj : ∀ a b : Fin M, encRep a = encRep b → a = b := by
    intro a b heq
    by_cases hab : a = b
    · exact hab
    · exfalso
      have hval := congrArg Fin.val heq
      dsimp only [encRep] at hval
      have hlist := packDigits_inj R _ _ (by simp [List.length_map]) hval
      obtain ⟨s, hsS, hsep⟩ := hrv_isolation (reps a) (reps b) hn hT (hpair a b hab)
      have hs_eq :
          encL1Vec (fun p : Fin (n * n) => roundEntry L ((reps a).act s) (fstIdx hn p) (sndIdx hn p))
            (orth_l1_round_bound hn q ((reps a).act s) ((reps a).orth s)) =
          encL1Vec (fun p : Fin (n * n) => roundEntry L ((reps b).act s) (fstIdx hn p) (sndIdx hn p))
            (orth_l1_round_bound hn q ((reps b).act s) ((reps b).orth s)) := by
        have hmem_map : ∀ {α β : Type} (f1 f2 : α → β) (l : List α),
            l.map f1 = l.map f2 → ∀ x ∈ l, f1 x = f2 x := by
          intro α β f1 f2 l hmap x hx
          induction l with
          | nil => cases hx
          | cons y ys ih =>
            simp only [List.map_cons, List.cons.injEq] at hmap
            cases hx with
            | head => exact hmap.1
            | tail _ hmem => exact ih hmap.2 hmem
        exact hmem_map _ _ S hlist s hsS
      have hvec_eq := encL1Vec_inj _ _ _ _ hs_eq
      have hround_eq : ∀ i j : Fin n,
          roundEntry L ((reps a).act s) i j = roundEntry L ((reps b).act s) i j := by
        intro i j
        have h := congrFun hvec_eq (pairIdx i j)
        simpa [fstIdx_pairIdx, sndIdx_pairIdx] using h
      have hlt := roundEntry_eq_implies_hsDistSq_lt hn L ((reps a).act s) ((reps b).act s) hround_eq
      have hkd2_pos : (0 : Int) < (κ_den : Int) * (κ_den : Int) :=
        Int.mul_pos (int_natCast_pos hkd_pos) (int_natCast_pos hkd_pos)
      have hL2_pos : (0 : Int) < (L : Int) * (L : Int) := by
        have hq_pos : 0 < q := Nat.succ_pos _
        have hL_pos : 0 < L := Nat.mul_pos (Nat.succ_pos _) hq_pos
        exact Int.mul_pos (int_natCast_pos hL_pos) (int_natCast_pos hL_pos)
      have h1 : ((L : Int) * (L : Int)) *
          (((κ_num : Int) * (κ_num : Int)) *
            (((((reps a).act s).den : Int) * (((reps b).act s).den : Int)) *
             ((((reps a).act s).den : Int) * (((reps b).act s).den : Int))) * (n : Int)) ≤
          ((L : Int) * (L : Int)) *
            (((κ_den : Int) * (κ_den : Int)) * hsDistSq ((reps a).act s) ((reps b).act s)) :=
        Int.mul_le_mul_of_nonneg_left hsep (Int.le_of_lt hL2_pos)
      have h2 : ((κ_den : Int) * (κ_den : Int)) *
          (((L : Int) * (L : Int)) * hsDistSq ((reps a).act s) ((reps b).act s)) <
          ((κ_den : Int) * (κ_den : Int)) *
            (((n * n : Nat) : Int) *
              (((((reps a).act s).den : Int) * (((reps b).act s).den : Int)) *
               ((((reps a).act s).den : Int) * (((reps b).act s).den : Int)))) :=
        Int.mul_lt_mul_of_pos_left hlt hkd2_pos
      have hcomm :
          ((L : Int) * (L : Int)) *
            (((κ_den : Int) * (κ_den : Int)) * hsDistSq ((reps a).act s) ((reps b).act s)) =
          ((κ_den : Int) * (κ_den : Int)) *
            (((L : Int) * (L : Int)) * hsDistSq ((reps a).act s) ((reps b).act s)) := by
        rw [Int.mul_left_comm]
      have hstrict :
          ((L : Int) * (L : Int)) *
          (((κ_num : Int) * (κ_num : Int)) *
            (((((reps a).act s).den : Int) * (((reps b).act s).den : Int)) *
             ((((reps a).act s).den : Int) * (((reps b).act s).den : Int))) * (n : Int)) <
          ((κ_den : Int) * (κ_den : Int)) *
            (((n * n : Nat) : Int) *
              (((((reps a).act s).den : Int) * (((reps b).act s).den : Int)) *
               ((((reps a).act s).den : Int) * (((reps b).act s).den : Int)))) :=
        Int.lt_of_le_of_lt (hcomm ▸ h1) h2
      have hsqrt_gt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      have hq_gt : κ_den < q * κ_num := by
        have hdm := Nat.div_add_mod κ_den κ_num
        have hmod := Nat.mod_lt κ_den hkn_pos
        simp only [q, Nat.add_mul, Nat.one_mul]
        rw [Nat.mul_comm (κ_den / κ_num) κ_num]
        omega
      have hLkn_gt : n * (κ_den * κ_den) < (L * L) * (κ_num * κ_num) := by
        have hq2 : κ_den * κ_den < (q * κ_num) * (q * κ_num) :=
          Nat.mul_lt_mul_of_lt_of_lt hq_gt hq_gt
        have hmul_gt : n * (κ_den * κ_den) < ((Nat.sqrt n + 1) * (Nat.sqrt n + 1)) * ((q * κ_num) * (q * κ_num)) :=
          Nat.mul_lt_mul_of_lt_of_lt hsqrt_gt hq2
        have hrearr :
            ((Nat.sqrt n + 1) * (Nat.sqrt n + 1)) * ((q * κ_num) * (q * κ_num)) =
            (L * L) * (κ_num * κ_num) := by
          simp only [L]
          calc
            ((Nat.sqrt n + 1) * (Nat.sqrt n + 1)) * ((q * κ_num) * (q * κ_num))
              = ((Nat.sqrt n + 1) * (Nat.sqrt n + 1)) * ((q * q) * (κ_num * κ_num)) := by
                  congr 1; rw [Nat.mul_assoc, Nat.mul_left_comm κ_num, ← Nat.mul_assoc]
            _ = (((Nat.sqrt n + 1) * (Nat.sqrt n + 1)) * (q * q)) * (κ_num * κ_num) := by
                  rw [← Nat.mul_assoc]
            _ = (((Nat.sqrt n + 1) * q) * ((Nat.sqrt n + 1) * q)) * (κ_num * κ_num) := by
                  congr 1; rw [Nat.mul_assoc, Nat.mul_left_comm (Nat.sqrt n + 1) q, ← Nat.mul_assoc]
        omega
      let W : Int := ((((reps a).act s).den : Int) * (((reps b).act s).den : Int)) *
                     ((((reps a).act s).den : Int) * (((reps b).act s).den : Int)) * (n : Int)
      have hW_pos : 0 < W := by
        have hda : (0 : Int) < (((reps a).act s).den : Int) := int_natCast_pos ((reps a).act s).den_pos
        have hdb : (0 : Int) < (((reps b).act s).den : Int) := int_natCast_pos ((reps b).act s).den_pos
        have hdn : (0 : Int) < (n : Int) := int_natCast_pos hn
        exact Int.mul_pos (Int.mul_pos (Int.mul_pos hda hdb) (Int.mul_pos hda hdb)) hdn
      have hcontra : ((κ_den : Int) * (κ_den : Int)) * (n : Int) * W <
                     ((L : Int) * (L : Int)) * ((κ_num : Int) * (κ_num : Int)) * W := by
        have hI : ((n * (κ_den * κ_den) : Nat) : Int) < (((L * L) * (κ_num * κ_num) : Nat) : Int) :=
          Int.ofNat_lt.mpr hLkn_gt
        have hI' : ((κ_den : Int) * (κ_den : Int)) * (n : Int) <
                   ((L : Int) * (L : Int)) * ((κ_num : Int) * (κ_num : Int)) := by
          simpa [Int.natCast_mul, Int.mul_comm] using hI
        exact Int.mul_lt_mul_of_pos_right hI' hW_pos
      have hL_eq :
          ((L : Int) * (L : Int)) *
          (((κ_num : Int) * (κ_num : Int)) *
            (((((reps a).act s).den : Int) * (((reps b).act s).den : Int)) *
             ((((reps a).act s).den : Int) * (((reps b).act s).den : Int))) * (n : Int)) =
          ((L : Int) * (L : Int)) * ((κ_num : Int) * (κ_num : Int)) * W := by
        simp only [W, Int.mul_assoc]
      have hR_eq :
          ((κ_den : Int) * (κ_den : Int)) *
            (((n * n : Nat) : Int) *
              (((((reps a).act s).den : Int) * (((reps b).act s).den : Int)) *
               ((((reps a).act s).den : Int) * (((reps b).act s).den : Int)))) =
          ((κ_den : Int) * (κ_den : Int)) * (n : Int) * W := by
        let D : Int := ((((reps a).act s).den : Int) * (((reps b).act s).den : Int)) *
                       ((((reps a).act s).den : Int) * (((reps b).act s).den : Int))
        change ((κ_den : Int) * (κ_den : Int)) * (((n * n : Nat) : Int) * D) =
               ((κ_den : Int) * (κ_den : Int)) * (n : Int) * (D * (n : Int))
        rw [Int.natCast_mul, Int.mul_assoc (n : Int) (n : Int) D, Int.mul_comm (n : Int) D,
            ← Int.mul_assoc ((κ_den : Int) * (κ_den : Int)) (n : Int)]
      rw [hL_eq, hR_eq] at hstrict
      omega
  have hle := fin_card_le_of_injective encRep henc_inj
  rw [hpow_eq] at hle
  exact hle

/-! ## Section 4: Quotient Inheritance and Failure of Property (T) for `ℤ` (Parts 3-5) -/

private theorem quotient_propertyT {A B : DiscGroup} (φ : GroupHom A B)
    (S : List A.G) (κ_num κ_den : Nat)
    (hsurj : ∀ y : B.G, ∃ x : A.G, φ.toFun x = y)
    (hT : HasPropertyT A S κ_num κ_den) :
    HasPropertyT B (S.map φ.toFun) κ_num κ_den := by
  obtain ⟨hkn, hkd, hprop⟩ := hT
  refine ⟨hkn, hkd, ?_⟩
  intro n π hno v hv
  let π' : OrthRep A n :=
    { act := fun a => π.act (φ.toFun a)
      orth := fun a => π.orth (φ.toFun a)
      map_one := by rw [φ.map_one]; exact π.map_one
      map_mul := fun x y => by rw [φ.map_mul]; exact π.map_mul (φ.toFun x) (φ.toFun y) }
  have hno' : HasNoInvariant π' := by
    intro w hw
    apply hno w
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    rw [← hx]
    exact hw x
  obtain ⟨s, hsS, hineq⟩ := hprop n π' hno' v hv
  exact ⟨φ.toFun s, List.mem_map_of_mem hsS, hineq⟩

private def rotStep (m : Nat) : QMat 2 where
  den := m * m + 1
  den_pos := Nat.succ_pos _
  mat := fun i j =>
    match i.val, j.val with
    | 0, 0 => (m : Int) * (m : Int) - 1
    | 0, 1 => -(2 * (m : Int))
    | 1, 0 => 2 * (m : Int)
    | _, _ => (m : Int) * (m : Int) - 1

private def rotStepInv (m : Nat) : QMat 2 where
  den := m * m + 1
  den_pos := Nat.succ_pos _
  mat := fun i j =>
    match i.val, j.val with
    | 0, 0 => (m : Int) * (m : Int) - 1
    | 0, 1 => 2 * (m : Int)
    | 1, 0 => -(2 * (m : Int))
    | _, _ => (m : Int) * (m : Int) - 1

private theorem qMatMul_orth {n : Nat} (A B : QMat n) (hA : IsOrthQMat A) (hB : IsOrthQMat B) :
    IsOrthQMat (qMatMul A B) := by
  have htrans : matTrans (matMul A.mat B.mat) = matMul (matTrans B.mat) (matTrans A.mat) := by
    funext i j
    unfold matTrans matMul
    exact finSum_congr (fun k => Int.mul_comm _ _)
  constructor
  · change matMul (matMul A.mat B.mat) (matTrans (matMul A.mat B.mat)) =
           scaleId n (((A.den * B.den : Nat) : Int) * ((A.den * B.den : Nat) : Int))
    rw [htrans, matMul_assoc, ← matMul_assoc B.mat, hB.1, matMul_scaleId_left]
    have hpull : matMul A.mat (fun i j => ((B.den : Int) * (B.den : Int)) * matTrans A.mat i j) =
                 fun i j => ((B.den : Int) * (B.den : Int)) * matMul A.mat (matTrans A.mat) i j := by
      funext i j
      unfold matMul
      rw [← finSum_mul_left]
      exact finSum_congr (fun k => (Int.mul_left_comm _ _ _).symm)
    rw [hpull, hA.1]
    funext i j
    unfold scaleId
    by_cases h : i = j
    · simp only [h, ↓reduceIte, Int.natCast_mul]
      rw [Int.mul_comm ((B.den : Int) * (B.den : Int)),
          Int.mul_assoc (A.den : Int), Int.mul_left_comm (A.den : Int) (B.den : Int),
          ← Int.mul_assoc (A.den : Int)]
    · simp [h]
  · change matMul (matTrans (matMul A.mat B.mat)) (matMul A.mat B.mat) =
           scaleId n (((A.den * B.den : Nat) : Int) * ((A.den * B.den : Nat) : Int))
    rw [htrans, matMul_assoc, ← matMul_assoc (matTrans A.mat), hA.2, matMul_scaleId_left]
    have hpull : matMul (matTrans B.mat) (fun i j => ((A.den : Int) * (A.den : Int)) * B.mat i j) =
                 fun i j => ((A.den : Int) * (A.den : Int)) * matMul (matTrans B.mat) B.mat i j := by
      funext i j
      unfold matMul
      rw [← finSum_mul_left]
      exact finSum_congr (fun k => (Int.mul_left_comm _ _ _).symm)
    rw [hpull, hB.2]
    funext i j
    unfold scaleId
    by_cases h : i = j
    · simp only [h, ↓reduceIte, Int.natCast_mul]
      rw [Int.mul_assoc (A.den : Int), Int.mul_left_comm (A.den : Int) (B.den : Int),
          ← Int.mul_assoc (A.den : Int)]
    · simp [h]

private theorem rotStep_orth (m : Nat) : IsOrthQMat (rotStep m) := by
  have hid : ((m : Int) * (m : Int) - 1) * ((m : Int) * (m : Int) - 1) +
             (2 * (m : Int)) * (2 * (m : Int)) =
             (((m * m + 1 : Nat) : Int) * ((m * m + 1 : Nat) : Int)) := by
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add]
    have h1 : 2 * (m : Int) * (2 * (m : Int)) = 4 * ((m : Int) * (m : Int)) := by
      rw [Int.mul_assoc 2 (m : Int), Int.mul_left_comm (m : Int) 2 (m : Int), ← Int.mul_assoc 2 2]; rfl
    rw [h1]
    omega
  constructor
  · funext i j
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    match iv, hiv, jv, hjv with
    | 0, _, 0, _ =>
      unfold matMul matTrans; rw [finSum_two]; simp only [rotStep, scaleId, ↓reduceIte, Int.neg_mul_neg]; exact hid
    | 0, _, 1, _ =>
      unfold matMul matTrans; rw [finSum_two]; simp only [rotStep, scaleId, Int.neg_mul]
      have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
      simp only [hne, ↓reduceIte]; rw [Int.mul_comm]; omega
    | 1, _, 0, _ =>
      unfold matMul matTrans; rw [finSum_two]; simp only [rotStep, scaleId, Int.mul_neg]
      have hne : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
      simp only [hne, ↓reduceIte]; rw [Int.mul_comm]; omega
    | 1, _, 1, _ =>
      unfold matMul matTrans; rw [finSum_two]; simp only [rotStep, scaleId, ↓reduceIte]
      rw [Int.add_comm]; exact hid
  · funext i j
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    match iv, hiv, jv, hjv with
    | 0, _, 0, _ =>
      unfold matMul matTrans; rw [finSum_two]; simp only [rotStep, scaleId, ↓reduceIte]; exact hid
    | 0, _, 1, _ =>
      unfold matMul matTrans; rw [finSum_two]; simp only [rotStep, scaleId, Int.mul_neg]
      have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
      simp only [hne, ↓reduceIte]; rw [Int.mul_comm]; omega
    | 1, _, 0, _ =>
      unfold matMul matTrans; rw [finSum_two]; simp only [rotStep, scaleId, Int.neg_mul]
      have hne : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
      simp only [hne, ↓reduceIte]; rw [Int.mul_comm]; omega
    | 1, _, 1, _ =>
      unfold matMul matTrans; rw [finSum_two]; simp only [rotStep, scaleId, ↓reduceIte, Int.neg_mul_neg]
      rw [Int.add_comm]; exact hid

private theorem rotStepInv_mat_eq (m : Nat) :
    (rotStepInv m).mat = matTrans (rotStep m).mat := by
  funext i j
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  match iv, hiv, jv, hjv with
  | 0, _, 0, _ => rfl
  | 0, _, 1, _ => rfl
  | 1, _, 0, _ => rfl
  | 1, _, 1, _ => rfl

private theorem rotStepInv_orth (m : Nat) : IsOrthQMat (rotStepInv m) := by
  have h0 := rotStep_orth m
  unfold IsOrthQMat at h0 ⊢
  rw [rotStepInv_mat_eq m]
  have htr : matTrans (matTrans (rotStep m).mat) = (rotStep m).mat := rfl
  rw [htr]
  exact ⟨h0.2, h0.1⟩

private theorem qMatEq_refl {n : Nat} (A : QMat n) : qMatEq A A := fun _ _ => rfl

private theorem qMatEq_symm {n : Nat} {A B : QMat n} (h : qMatEq A B) : qMatEq B A :=
  fun i j => (h i j).symm

private theorem qMatEq_trans {n : Nat} {A B C : QMat n} (h1 : qMatEq A B) (h2 : qMatEq B C) :
    qMatEq A C := by
  intro i j
  have hb : (0 : Int) < (B.den : Int) := int_natCast_pos B.den_pos
  have hmul : (B.den : Int) * ((C.den : Int) * A.mat i j) =
              (B.den : Int) * ((A.den : Int) * C.mat i j) := by
    calc
      (B.den : Int) * ((C.den : Int) * A.mat i j)
        = (C.den : Int) * ((B.den : Int) * A.mat i j) := Int.mul_left_comm _ _ _
      _ = (C.den : Int) * ((A.den : Int) * B.mat i j) := by rw [h1 i j]
      _ = (A.den : Int) * ((C.den : Int) * B.mat i j) := Int.mul_left_comm _ _ _
      _ = (A.den : Int) * ((B.den : Int) * C.mat i j) := by rw [h2 i j]
      _ = (B.den : Int) * ((A.den : Int) * C.mat i j) := Int.mul_left_comm _ _ _
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hb) hmul

private theorem qMatMul_congr_left {n : Nat} {A1 A2 : QMat n} (B : QMat n)
    (h : qMatEq A1 A2) : qMatEq (qMatMul A1 B) (qMatMul A2 B) := by
  intro i j
  unfold qMatMul matMul
  simp only [Int.natCast_mul]
  rw [← finSum_mul_left, ← finSum_mul_left]
  refine finSum_congr (fun k => ?_)
  calc
    (A2.den : Int) * (B.den : Int) * (A1.mat i k * B.mat k j)
      = (B.den : Int) * (((A2.den : Int) * A1.mat i k) * B.mat k j) := by
          rw [Int.mul_comm (A2.den : Int) (B.den : Int), Int.mul_assoc, ← Int.mul_assoc (A2.den : Int)]
    _ = (B.den : Int) * (((A1.den : Int) * A2.mat i k) * B.mat k j) := by rw [h i k]
    _ = (A1.den : Int) * (B.den : Int) * (A2.mat i k * B.mat k j) := by
          rw [Int.mul_assoc, Int.mul_left_comm (B.den : Int) (A1.den : Int), ← Int.mul_assoc]

private theorem qMatMul_congr_right {n : Nat} (A : QMat n) {B1 B2 : QMat n}
    (h : qMatEq B1 B2) : qMatEq (qMatMul A B1) (qMatMul A B2) := by
  intro i j
  unfold qMatMul matMul
  simp only [Int.natCast_mul]
  rw [← finSum_mul_left, ← finSum_mul_left]
  refine finSum_congr (fun k => ?_)
  calc
    (A.den : Int) * (B2.den : Int) * (A.mat i k * B1.mat k j)
      = (A.den : Int) * (A.mat i k * ((B2.den : Int) * B1.mat k j)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (B2.den : Int) (A.mat i k)]
    _ = (A.den : Int) * (A.mat i k * ((B1.den : Int) * B2.mat k j)) := by rw [h k j]
    _ = (A.den : Int) * (B1.den : Int) * (A.mat i k * B2.mat k j) := by
          rw [← Int.mul_left_comm (B1.den : Int) (A.mat i k), ← Int.mul_assoc]

private theorem qMatMul_assoc {n : Nat} (A B C : QMat n) :
    qMatEq (qMatMul (qMatMul A B) C) (qMatMul A (qMatMul B C)) := by
  intro i j
  unfold qMatMul
  simp only [Int.natCast_mul, matMul_assoc, Int.mul_assoc]

private theorem qMatMul_id_left {n : Nat} (A : QMat n) : qMatEq (qMatMul (qMatId n) A) A := by
  intro i j
  unfold qMatMul qMatId
  simp only [Nat.one_mul, matMul_scaleId_left, Int.one_mul]

private theorem qMatMul_id_right {n : Nat} (A : QMat n) : qMatEq (qMatMul A (qMatId n)) A := by
  intro i j
  unfold qMatMul qMatId
  simp only [Nat.mul_one, matMul_scaleId_right, Int.one_mul]

private theorem rotStep_mul_inv (m : Nat) :
    qMatEq (qMatMul (rotStep m) (rotStepInv m)) (qMatId 2) := by
  have htr : (rotStepInv m).mat = matTrans (rotStep m).mat := rotStepInv_mat_eq m
  intro i j
  unfold qMatMul qMatId
  simp only [Int.natCast_one, Int.one_mul, Int.natCast_mul]
  rw [htr, (rotStep_orth m).1]
  unfold scaleId
  by_cases h : i = j <;> simp [h, rotStep, rotStepInv]

private theorem rotStepInv_mul_step (m : Nat) :
    qMatEq (qMatMul (rotStepInv m) (rotStep m)) (qMatId 2) := by
  have htr : (rotStepInv m).mat = matTrans (rotStep m).mat := rotStepInv_mat_eq m
  intro i j
  unfold qMatMul qMatId
  simp only [Int.natCast_one, Int.one_mul, Int.natCast_mul]
  rw [htr, (rotStep_orth m).2]
  unfold scaleId
  by_cases h : i = j <;> simp [h, rotStep, rotStepInv]

private def qMatPow {n : Nat} (A : QMat n) : Nat → QMat n
  | 0 => qMatId n
  | k + 1 => qMatMul (qMatPow A k) A

private theorem qMatPow_orth {n : Nat} (A : QMat n) (hA : IsOrthQMat A) :
    ∀ k, IsOrthQMat (qMatPow A k)
  | 0 => by
    have htr : matTrans (scaleId n 1) = scaleId n 1 := by
      funext i j; unfold matTrans scaleId
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := fun heq => h heq.symm
        simp [h, h']
    have hmul : matMul (scaleId n 1) (scaleId n 1) = scaleId n 1 := by
      rw [matMul_scaleId_left]
      funext i j; simp [Int.one_mul]
    constructor
    · change matMul (scaleId n 1) (matTrans (scaleId n 1)) = scaleId n ((1 : Int) * (1 : Int))
      rw [htr, hmul, Int.one_mul]
    · change matMul (matTrans (scaleId n 1)) (scaleId n 1) = scaleId n ((1 : Int) * (1 : Int))
      rw [htr, hmul, Int.one_mul]
  | k + 1 => qMatMul_orth _ _ (qMatPow_orth A hA k) hA

private theorem qMatPow_add {n : Nat} (A : QMat n) (a b : Nat) :
    qMatEq (qMatMul (qMatPow A a) (qMatPow A b)) (qMatPow A (a + b)) := by
  induction b with
  | zero => exact qMatMul_id_right (qMatPow A a)
  | succ k ih =>
    have h1 := qMatEq_symm (qMatMul_assoc (qMatPow A a) (qMatPow A k) A)
    have h2 := qMatMul_congr_left A ih
    exact qMatEq_trans h1 h2

private theorem qMatPow_comm_step {n : Nat} (A : QMat n) (a : Nat) :
    qMatEq (qMatMul A (qMatPow A a)) (qMatPow A (a + 1)) := by
  induction a with
  | zero =>
    exact qMatEq_trans (qMatMul_id_right A) (qMatEq_symm (qMatMul_id_left A))
  | succ k ih =>
    exact qMatEq_trans (qMatEq_symm (qMatMul_assoc A (qMatPow A k) A)) (qMatMul_congr_left A ih)

private def rotPow (m : Nat) : Int → QMat 2
  | Int.ofNat k => qMatPow (rotStep m) k
  | Int.negSucc k => qMatPow (rotStepInv m) (k + 1)

private theorem qMatPow_cancel_right {n : Nat} (A B : QMat n)
    (hAB : qMatEq (qMatMul A B) (qMatId n)) (a b : Nat) :
    qMatEq (qMatMul (qMatPow A a) (qMatPow B b))
      (if b ≤ a then qMatPow A (a - b) else qMatPow B (b - a)) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self]
      exact qMatMul_id_left (qMatId n)
    | succ k =>
      have hlt : ¬ (k + 1 ≤ 0) := by omega
      simp only [hlt, ↓reduceIte, Nat.sub_zero]
      exact qMatMul_id_left (qMatPow B (k + 1))
  | succ a' iha =>
    cases b with
    | zero =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      exact qMatMul_id_right (qMatPow A (a' + 1))
    | succ b' =>
      have hcomm : qMatEq (qMatPow B (b' + 1)) (qMatMul B (qMatPow B b')) :=
        qMatEq_symm (qMatPow_comm_step B b')
      have h1 := qMatMul_congr_right (qMatPow A (a' + 1)) hcomm
      have h2 := qMatMul_assoc (qMatPow A a') A (qMatMul B (qMatPow B b'))
      have h3 := qMatMul_congr_right (qMatPow A a') (qMatEq_symm (qMatMul_assoc A B (qMatPow B b')))
      have h4 := qMatMul_congr_right (qMatPow A a')
        (qMatEq_trans (qMatMul_congr_left (qMatPow B b') hAB) (qMatMul_id_left (qMatPow B b')))
      have hstep := qMatEq_trans h1 (qMatEq_trans h2 (qMatEq_trans h3 h4))
      have hfin := qMatEq_trans hstep (iha b')
      by_cases hle : b' ≤ a'
      · have hle' : b' + 1 ≤ a' + 1 := by omega
        have hsub : a' + 1 - (b' + 1) = a' - b' := by omega
        simp only [hle, hle', hsub, ↓reduceIte] at hfin ⊢
        exact hfin
      · have hle' : ¬ (b' + 1 ≤ a' + 1) := by omega
        have hsub : b' + 1 - (a' + 1) = b' - a' := by omega
        simp only [hle, hle', hsub, ↓reduceIte] at hfin ⊢
        exact hfin

private def rotRep (m : Nat) : OrthRep intGroup 2 where
  act := rotPow m
  orth := fun g => by
    cases g with
    | ofNat k => exact qMatPow_orth (rotStep m) (rotStep_orth m) k
    | negSucc k => exact qMatPow_orth (rotStepInv m) (rotStepInv_orth m) (k + 1)
  map_one := qMatEq_refl (qMatId 2)
  map_mul := fun g h => by
    cases g with
    | ofNat a =>
      cases h with
      | ofNat b =>
        change qMatEq (qMatMul (qMatPow (rotStep m) a) (qMatPow (rotStep m) b))
                      (qMatPow (rotStep m) (a + b))
        exact qMatPow_add (rotStep m) a b
      | negSucc b =>
        have hc := qMatPow_cancel_right (rotStep m) (rotStepInv m) (rotStep_mul_inv m) a (b + 1)
        by_cases hle : b + 1 ≤ a
        · simp only [hle, ↓reduceIte] at hc
          have hadd : (Int.ofNat a + Int.negSucc b) = Int.ofNat (a - (b + 1)) := by
            simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
          change qMatEq (qMatMul (qMatPow (rotStep m) a) (qMatPow (rotStepInv m) (b + 1)))
                        (rotPow m (Int.ofNat a + Int.negSucc b))
          rw [hadd]
          exact hc
        · simp only [hle, ↓reduceIte] at hc
          have hadd : (Int.ofNat a + Int.negSucc b) = Int.negSucc (b - a) := by
            simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
          change qMatEq (qMatMul (qMatPow (rotStep m) a) (qMatPow (rotStepInv m) (b + 1)))
                        (rotPow m (Int.ofNat a + Int.negSucc b))
          rw [hadd]
          have hsub : b + 1 - a = b - a + 1 := by omega
          rw [hsub] at hc
          exact hc
    | negSucc a =>
      cases h with
      | ofNat b =>
        have hc := qMatPow_cancel_right (rotStepInv m) (rotStep m) (rotStepInv_mul_step m) (a + 1) b
        by_cases hle : b ≤ a + 1
        · simp only [hle, ↓reduceIte] at hc
          cases hdiff : a + 1 - b with
          | zero =>
            have hadd : (Int.negSucc a + Int.ofNat b) = Int.ofNat 0 := by
              simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
            change qMatEq (qMatMul (qMatPow (rotStepInv m) (a + 1)) (qMatPow (rotStep m) b))
                          (rotPow m (Int.negSucc a + Int.ofNat b))
            rw [hdiff] at hc; rw [hadd]
            exact hc
          | succ d =>
            have hadd : (Int.negSucc a + Int.ofNat b) = Int.negSucc d := by
              simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
            change qMatEq (qMatMul (qMatPow (rotStepInv m) (a + 1)) (qMatPow (rotStep m) b))
                          (rotPow m (Int.negSucc a + Int.ofNat b))
            rw [hdiff] at hc; rw [hadd]
            exact hc
        · simp only [hle, ↓reduceIte] at hc
          have hadd : (Int.negSucc a + Int.ofNat b) = Int.ofNat (b - (a + 1)) := by
            simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
          change qMatEq (qMatMul (qMatPow (rotStepInv m) (a + 1)) (qMatPow (rotStep m) b))
                        (rotPow m (Int.negSucc a + Int.ofNat b))
          rw [hadd]
          exact hc
      | negSucc b =>
        have hadd : (Int.negSucc a + Int.negSucc b) = Int.negSucc (a + b + 1) := by
          simp only [Int.negSucc_eq]; omega
        change qMatEq (qMatMul (qMatPow (rotStepInv m) (a + 1)) (qMatPow (rotStepInv m) (b + 1)))
                      (rotPow m (Int.negSucc a + Int.negSucc b))
        rw [hadd]
        change qMatEq (qMatMul (qMatPow (rotStepInv m) (a + 1)) (qMatPow (rotStepInv m) (b + 1)))
                      (qMatPow (rotStepInv m) (a + b + 1 + 1))
        have hsum : (a + 1) + (b + 1) = a + b + 1 + 1 := by omega
        rw [← hsum]
        exact qMatPow_add (rotStepInv m) (a + 1) (b + 1)

private theorem rotRep_hasNoInvariant (m : Nat) : HasNoInvariant (rotRep m) := by
  intro v hinv
  have h1 := hinv (1 : Int)
  have hmat1 : matVec ((rotRep m).act (1 : Int)).mat v = matVec (rotStep m).mat v := by
    funext i
    change matVec (matMul (scaleId 2 1) (rotStep m).mat) v i = matVec (rotStep m).mat v i
    rw [matMul_scaleId_left]
    unfold matVec
    exact finSum_congr (fun j => by simp only [Int.one_mul])
  have hden1 : (((rotRep m).act (1 : Int)).den : Int) = (m : Int) * (m : Int) + 1 := by
    simp [rotRep, rotPow, qMatPow, qMatMul, qMatId, rotStep, Int.natCast_add, Int.natCast_mul]
  rw [hmat1, hden1] at h1
  have h0 := congrFun h1 ⟨0, by decide⟩
  have h2 := congrFun h1 ⟨1, by decide⟩
  unfold matVec at h0 h2
  rw [finSum_two] at h0 h2
  dsimp only [rotStep] at h0 h2
  simp only [Int.neg_mul] at h0 h2
  have eq1 : (m : Int) * v ⟨1, by decide⟩ + v ⟨0, by decide⟩ = 0 := by
    rw [Int.sub_mul, Int.add_mul, Int.one_mul] at h0
    rw [Int.mul_assoc 2 (m : Int)] at h0
    omega
  have eq2 : (m : Int) * v ⟨0, by decide⟩ - v ⟨1, by decide⟩ = 0 := by
    rw [Int.sub_mul, Int.add_mul, Int.one_mul] at h2
    rw [Int.mul_assoc 2 (m : Int)] at h2
    omega
  have hv1 : v ⟨1, by decide⟩ = (m : Int) * v ⟨0, by decide⟩ := by omega
  rw [hv1] at eq1
  have hfac : ((m : Int) * (m : Int) + 1) * v ⟨0, by decide⟩ = 0 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_assoc]
    exact eq1
  have hm2 : (0 : Int) < (m : Int) * (m : Int) + 1 := by
    have hnn : 0 ≤ (m : Int) * (m : Int) := int_mul_self_nonneg _
    omega
  have hv0 : v ⟨0, by decide⟩ = 0 := by
    cases Int.mul_eq_zero.mp hfac with
    | inl h => omega
    | inr h => exact h
  exact fin2_cases (P := fun i => v i = 0) hv0 (by rw [hv1, hv0, Int.mul_zero])

private theorem vecNormSq_matVec_orth {n : Nat} (U : QMat n) (hU : IsOrthQMat U)
    (v : Fin n → Int) :
    vecNormSq (matVec U.mat v) = ((U.den : Int) * (U.den : Int)) * vecNormSq v := by
  unfold vecNormSq vecDot matVec
  rw [← finSum_mul_left]
  calc
    finSum (fun i => finSum (fun k => U.mat i k * v k) * finSum (fun l => U.mat i l * v l))
      = finSum (fun i => finSum (fun k => (U.mat i k * v k) * finSum (fun l => U.mat i l * v l))) :=
          finSum_congr (fun i => (finSum_mul_right _ _).symm)
    _ = finSum (fun i => finSum (fun k => finSum (fun l => (U.mat i k * v k) * (U.mat i l * v l)))) :=
          finSum_congr (fun i => finSum_congr (fun k => (finSum_mul_left _ _).symm))
    _ = finSum (fun k => finSum (fun i => finSum (fun l => (U.mat i k * v k) * (U.mat i l * v l)))) :=
          finSum_swap _
    _ = finSum (fun k => finSum (fun l => finSum (fun i => (U.mat i k * v k) * (U.mat i l * v l)))) :=
          finSum_congr (fun k => finSum_swap _)
    _ = finSum (fun k => finSum (fun l => (v k * v l) * matMul (matTrans U.mat) U.mat k l)) := by
          refine finSum_congr (fun k => finSum_congr (fun l => ?_))
          unfold matMul matTrans
          rw [← finSum_mul_left]
          refine finSum_congr (fun i => ?_)
          rw [Int.mul_assoc, Int.mul_left_comm (v k), ← Int.mul_assoc,
              Int.mul_comm (U.mat i k * U.mat i l) (v k * v l)]
    _ = finSum (fun k => ((U.den : Int) * (U.den : Int)) * (v k * v k)) := by
          rw [hU.2]
          refine finSum_congr (fun k => ?_)
          unfold scaleId
          rw [finSum_congr (g := fun l => if k = l then (v k * v l) * ((U.den : Int) * (U.den : Int)) else 0)]
          · rw [finSum_ite_eq k (fun l => (v k * v l) * ((U.den : Int) * (U.den : Int))), Int.mul_comm]
          · intro l; by_cases h : k = l <;> simp [h]

private theorem vecNormSq_add_bound {n : Nat} (k : Nat) (hk : 0 < k) (u w : Fin n → Int) :
    (k : Int) * vecNormSq (fun i => u i + w i) ≤
    (k : Int) * ((k : Int) + 1) * vecNormSq u + ((k : Int) + 1) * vecNormSq w := by
  have hcs : 0 ≤ vecNormSq (fun i => (k : Int) * u i - w i) := by
    unfold vecNormSq vecDot
    rw [← finSum_zero n]
    exact finSum_le_finSum (fun i => int_mul_self_nonneg _)
  have hexp1 : vecNormSq (fun i => (k : Int) * u i - w i) =
               (k : Int) * (k : Int) * vecNormSq u - 2 * (k : Int) * vecDot u w + vecNormSq w := by
    unfold vecNormSq vecDot
    rw [← finSum_mul_left, ← finSum_mul_left]
    have hsub : ∀ i : Fin n,
        ((k : Int) * u i - w i) * ((k : Int) * u i - w i) =
        ((k : Int) * (k : Int) * (u i * u i) + (-(2 * (k : Int) * (u i * w i)))) + w i * w i := by
      intro i
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h1 : (k : Int) * u i * ((k : Int) * u i) = (k : Int) * (k : Int) * (u i * u i) := by
        rw [Int.mul_assoc, Int.mul_left_comm (u i), ← Int.mul_assoc]
      have h2 : w i * ((k : Int) * u i) = (k : Int) * (u i * w i) := by
        rw [Int.mul_comm, Int.mul_assoc]
      have h3 : (k : Int) * u i * w i = (k : Int) * (u i * w i) := Int.mul_assoc _ _ _
      have h4 : 2 * (k : Int) * (u i * w i) = 2 * ((k : Int) * (u i * w i)) := Int.mul_assoc 2 _ _
      rw [h1, h2, h3, h4]
      omega
    rw [finSum_congr hsub, finSum_add, finSum_add]
    have hneg : finSum (fun i => -(2 * (k : Int) * (u i * w i))) =
                -(finSum (fun i => 2 * (k : Int) * (u i * w i))) := by
      have h0 : finSum (fun i => 2 * (k : Int) * (u i * w i)) +
                finSum (fun i => -(2 * (k : Int) * (u i * w i))) = 0 := by
        rw [← finSum_add, finSum_congr (g := fun _ => 0) (fun i => by omega), finSum_zero]
      omega
    rw [hneg]
    omega
  have hexp2 : vecNormSq (fun i => u i + w i) = vecNormSq u + 2 * vecDot u w + vecNormSq w := by
    unfold vecNormSq vecDot
    rw [← finSum_mul_left, ← finSum_add, ← finSum_add]
    refine finSum_congr (fun i => ?_)
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (w i) (u i)]
    omega
  rw [hexp1] at hcs
  rw [hexp2, Int.mul_add, Int.mul_add, ← Int.mul_assoc (k : Int) 2, Int.mul_comm (k : Int) 2]
  rw [Int.mul_add (k : Int) (k : Int) 1, Int.mul_one, Int.add_mul, Int.add_mul, Int.one_mul]
  have _ := hk
  omega

private theorem qMatPow_disp_bound {n : Nat} (A : QMat n) (hA : IsOrthQMat A) (C : Int)
    (hstep : ∀ w : Fin n → Int,
      vecNormSq (fun i => matVec A.mat w i - (A.den : Int) * w i) ≤ C * vecNormSq w)
    (v : Fin n → Int) :
    ∀ k : Nat,
      (A.den : Int) * (A.den : Int) *
        vecNormSq (fun i => matVec (qMatPow A k).mat v i - ((qMatPow A k).den : Int) * v i) ≤
      (k : Int) * (k : Int) * C * (((qMatPow A k).den : Int) * ((qMatPow A k).den : Int)) * vecNormSq v := by
  intro k
  induction k with
  | zero =>
    unfold qMatPow qMatId
    have h0 : (fun i => matVec (scaleId n 1) v i - ((1 : Nat) : Int) * v i) = fun _ => 0 := by
      funext i
      unfold matVec scaleId
      rw [finSum_congr (g := fun j => if i = j then v j else 0) (fun j => by by_cases h : i = j <;> simp [h]),
          finSum_ite_eq i v]
      omega
    rw [h0]
    simp [vecNormSq, vecDot, finSum_zero]
  | succ r ih =>
    cases r with
    | zero =>
      have h1 : matVec (qMatPow A 1).mat v = matVec A.mat v := by
        funext i
        change matVec (matMul (scaleId n 1) A.mat) v i = matVec A.mat v i
        rw [matMul_scaleId_left]
        unfold matVec
        exact finSum_congr (fun j => by simp only [Int.one_mul])
      have hden1 : ((qMatPow A 1).den : Int) = (A.den : Int) := by
        simp [qMatPow, qMatMul, qMatId]
      rw [h1, hden1]
      have hs := hstep v
      have hd2 : (0 : Int) ≤ (A.den : Int) * (A.den : Int) := int_mul_self_nonneg _
      have hmul := Int.mul_le_mul_of_nonneg_left hs hd2
      have hrearr :
          ((1 : Nat) : Int) * ((1 : Nat) : Int) * C * ((A.den : Int) * (A.den : Int)) * vecNormSq v =
          (A.den : Int) * (A.den : Int) * (C * vecNormSq v) := by
        simp only [Int.natCast_one, Int.one_mul]
        rw [Int.mul_comm C ((A.den : Int) * (A.den : Int)), Int.mul_assoc]
      rw [hrearr]
      exact hmul
    | succ r' =>
      let m := r' + 1
      have hm_pos : 0 < m := Nat.succ_pos r'
      let P := qMatPow A m
      have hP_orth : IsOrthQMat P := qMatPow_orth A hA m
      let u : Fin n → Int := fun i => matVec A.mat (matVec P.mat v) i - (A.den : Int) * matVec P.mat v i
      let w : Fin n → Int := fun i => (A.den : Int) * (matVec P.mat v i - (P.den : Int) * v i)
      have hsplit : (fun i => matVec (qMatPow A (m + 1)).mat v i - ((qMatPow A (m + 1)).den : Int) * v i) =
                    fun i => u i + w i := by
        funext i
        have hmv : matVec (qMatPow A (m + 1)).mat v i = matVec A.mat (matVec P.mat v) i := by
          have hcomm := qMatPow_comm_step A m
          have hden_eq : (qMatPow A (m + 1)).den = (qMatMul A P).den := by
            simp [qMatPow, qMatMul, P, Nat.mul_comm]
          have hmat_eq : (qMatPow A (m + 1)).mat = (qMatMul A P).mat := by
            funext a b
            have he := hcomm a b
            rw [← hden_eq] at he
            have hdpos : (0 : Int) < ((qMatPow A (m + 1)).den : Int) :=
              int_natCast_pos (qMatPow A (m + 1)).den_pos
            exact (Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hdpos) he).symm
          rw [hmat_eq]
          unfold qMatMul matVec matMul
          calc
            finSum (fun j => finSum (fun k => A.mat i k * P.mat k j) * v j)
              = finSum (fun j => finSum (fun k => (A.mat i k * P.mat k j) * v j)) :=
                  finSum_congr (fun j => (finSum_mul_right _ _).symm)
            _ = finSum (fun k => finSum (fun j => (A.mat i k * P.mat k j) * v j)) := finSum_swap _
            _ = finSum (fun k => finSum (fun j => A.mat i k * (P.mat k j * v j))) :=
                  finSum_congr (fun k => finSum_congr (fun j => Int.mul_assoc _ _ _))
            _ = finSum (fun k => A.mat i k * finSum (fun j => P.mat k j * v j)) :=
                  finSum_congr (fun k => finSum_mul_left _ _)
        rw [hmv]
        simp only [u, w, qMatPow, qMatMul, Int.natCast_mul]
        rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (A.den : Int) (P.den : Int)]
        change matVec A.mat (matVec P.mat v) i - (P.den : Int) * (A.den : Int) * v i =
               matVec A.mat (matVec P.mat v) i - (A.den : Int) * matVec P.mat v i +
               ((A.den : Int) * matVec P.mat v i - (P.den : Int) * (A.den : Int) * v i)
        omega
      rw [hsplit]
      have htri := vecNormSq_add_bound m hm_pos u w
      have hu_bound : vecNormSq u ≤ C * ((P.den : Int) * (P.den : Int)) * vecNormSq v := by
        have h1 := hstep (matVec P.mat v)
        rw [vecNormSq_matVec_orth P hP_orth v, ← Int.mul_assoc] at h1
        exact h1
      have hw_norm : vecNormSq w = ((A.den : Int) * (A.den : Int)) *
          vecNormSq (fun i => matVec P.mat v i - (P.den : Int) * v i) := by
        unfold vecNormSq vecDot w
        rw [← finSum_mul_left]
        refine finSum_congr (fun i => ?_)
        rw [Int.mul_assoc, Int.mul_left_comm (matVec P.mat v i - (P.den : Int) * v i), ← Int.mul_assoc]
      have hw_bound : vecNormSq w ≤ (m : Int) * (m : Int) * C * ((P.den : Int) * (P.den : Int)) * vecNormSq v := by
        rw [hw_norm]
        exact ih
      have hcomb : (m : Int) * vecNormSq (fun i => u i + w i) ≤
          (m : Int) * (((m : Int) + 1) * ((m : Int) + 1)) * C * ((P.den : Int) * (P.den : Int)) * vecNormSq v := by
        have hm0 : (0 : Int) ≤ (m : Int) * ((m : Int) + 1) :=
          Int.mul_nonneg (Int.natCast_nonneg m) (by have : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m; omega)
        have hm1 : (0 : Int) ≤ (m : Int) + 1 := by
          have : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
          omega
        have h1 := Int.mul_le_mul_of_nonneg_left hu_bound hm0
        have h2 := Int.mul_le_mul_of_nonneg_left hw_bound hm1
        have hsum :
            (m : Int) * ((m : Int) + 1) * (C * ((P.den : Int) * (P.den : Int)) * vecNormSq v) +
            ((m : Int) + 1) * ((m : Int) * (m : Int) * C * ((P.den : Int) * (P.den : Int)) * vecNormSq v) =
            (m : Int) * (((m : Int) + 1) * ((m : Int) + 1)) * C * ((P.den : Int) * (P.den : Int)) * vecNormSq v := by
          let T := C * ((P.den : Int) * (P.den : Int)) * vecNormSq v
          have hT2 : (m : Int) * (m : Int) * C * ((P.den : Int) * (P.den : Int)) * vecNormSq v =
                     (m : Int) * (m : Int) * T := by simp only [T, Int.mul_assoc]
          have hT3 : (m : Int) * (((m : Int) + 1) * ((m : Int) + 1)) * C * ((P.den : Int) * (P.den : Int)) * vecNormSq v =
                     (m : Int) * (((m : Int) + 1) * ((m : Int) + 1)) * T := by simp only [T, Int.mul_assoc]
          rw [hT2, hT3, ← Int.mul_assoc ((m : Int) + 1), ← Int.add_mul]
          congr 1
          rw [Int.mul_add (m : Int) (m : Int) 1, Int.mul_one,
              Int.add_mul (m : Int) 1 ((m : Int) * (m : Int)), Int.one_mul,
              Int.add_mul (m : Int) 1 ((m : Int) + 1), Int.one_mul,
              Int.mul_add (m : Int) (m : Int) 1, Int.mul_one,
              Int.mul_add (m : Int), Int.mul_add (m : Int),
              Int.mul_add (m : Int), Int.mul_one]
          omega
        omega
      have hm_posI : (0 : Int) < (m : Int) := int_natCast_pos hm_pos
      have hcancel : vecNormSq (fun i => u i + w i) ≤
          ((m : Int) + 1) * ((m : Int) + 1) * C * ((P.den : Int) * (P.den : Int)) * vecNormSq v := by
        have hre : (m : Int) * (((m : Int) + 1) * ((m : Int) + 1)) * C * ((P.den : Int) * (P.den : Int)) * vecNormSq v =
                   (m : Int) * (((m : Int) + 1) * ((m : Int) + 1) * C * ((P.den : Int) * (P.den : Int)) * vecNormSq v) := by
          simp only [Int.mul_assoc]
        rw [hre] at hcomb
        exact Int.le_of_mul_le_mul_left hcomb hm_posI
      have hd2 : (0 : Int) ≤ (A.den : Int) * (A.den : Int) := int_mul_self_nonneg _
      have hfinal := Int.mul_le_mul_of_nonneg_left hcancel hd2
      have hden_step :
          ((qMatPow A (m + 1)).den : Int) * ((qMatPow A (m + 1)).den : Int) =
          ((A.den : Int) * (A.den : Int)) * ((P.den : Int) * (P.den : Int)) := by
        simp only [qMatPow, qMatMul, P, Int.natCast_mul]
        rw [Int.mul_assoc, Int.mul_left_comm (A.den : Int) (P.den : Int), ← Int.mul_assoc,
            Int.mul_comm ((P.den : Int) * (P.den : Int))]
      have hcast_m : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [hcast_m, hden_step]
      have hrearr :
          ((m : Int) + 1) * ((m : Int) + 1) * C *
            (((A.den : Int) * (A.den : Int)) * ((P.den : Int) * (P.den : Int))) * vecNormSq v =
          (A.den : Int) * (A.den : Int) *
            (((m : Int) + 1) * ((m : Int) + 1) * C * ((P.den : Int) * (P.den : Int)) * vecNormSq v) := by
        let X := ((m : Int) + 1) * ((m : Int) + 1) * C
        let D1 := (A.den : Int) * (A.den : Int)
        let D2 := (P.den : Int) * (P.den : Int)
        change X * (D1 * D2) * vecNormSq v = D1 * (X * D2 * vecNormSq v)
        rw [Int.mul_left_comm X D1 D2, Int.mul_assoc D1 (X * D2)]
      rw [hrearr]
      exact hfinal

private theorem sq_rot_id (m x y : Int) :
    (2 * x + 2 * m * y) * (2 * x + 2 * m * y) +
    (2 * m * x - 2 * y) * (2 * m * x - 2 * y) =
    4 * (m * m + 1) * (x * x + y * y) := by
  have ha : (2 * m * y) * (2 * m * y) = 4 * (m * m) * (y * y) := by
    have h1 : (2 * m) * (2 * m) = 4 * (m * m) := by
      rw [Int.mul_assoc 2 m, Int.mul_left_comm m 2 m, ← Int.mul_assoc 2 2]; rfl
    calc
      (2 * m * y) * (2 * m * y) = ((2 * m) * (2 * m)) * (y * y) := by
        rw [Int.mul_assoc (2 * m) y, Int.mul_left_comm y (2 * m) y, ← Int.mul_assoc (2 * m)]
      _ = 4 * (m * m) * (y * y) := by rw [h1]
  have hb : (2 * m * x) * (2 * m * x) = 4 * (m * m) * (x * x) := by
    have h1 : (2 * m) * (2 * m) = 4 * (m * m) := by
      rw [Int.mul_assoc 2 m, Int.mul_left_comm m 2 m, ← Int.mul_assoc 2 2]; rfl
    calc
      (2 * m * x) * (2 * m * x) = ((2 * m) * (2 * m)) * (x * x) := by
        rw [Int.mul_assoc (2 * m) x, Int.mul_left_comm x (2 * m) x, ← Int.mul_assoc (2 * m)]
      _ = 4 * (m * m) * (x * x) := by rw [h1]
  have hc : (2 * x) * (2 * m * y) = 4 * m * (x * y) := by
    calc
      (2 * x) * (2 * m * y) = (2 * (2 * m)) * (x * y) := by
        rw [Int.mul_assoc 2 x, Int.mul_left_comm x (2 * m) y, ← Int.mul_assoc 2]
      _ = 4 * m * (x * y) := by
        rw [← Int.mul_assoc 2 2 m]; rfl
  have hd : (2 * m * y) * (2 * x) = 4 * m * (x * y) := by rw [Int.mul_comm, hc]
  have he : (2 * m * x) * (2 * y) = 4 * m * (x * y) := by
    calc
      (2 * m * x) * (2 * y) = ((2 * m) * 2) * (x * y) := by
        rw [Int.mul_assoc (2 * m) x, Int.mul_left_comm x 2 y, ← Int.mul_assoc (2 * m)]
      _ = 4 * m * (x * y) := by
        rw [Int.mul_comm (2 * m) 2, ← Int.mul_assoc 2 2 m]; rfl
  have hf : (2 * y) * (2 * m * x) = 4 * m * (x * y) := by rw [Int.mul_comm, he]
  have hx : (2 * x) * (2 * x) = 4 * (x * x) := by
    rw [Int.mul_assoc 2 x, Int.mul_left_comm x 2 x, ← Int.mul_assoc 2 2]; rfl
  have hy : (2 * y) * (2 * y) = 4 * (y * y) := by
    rw [Int.mul_assoc 2 y, Int.mul_left_comm y 2 y, ← Int.mul_assoc 2 2]; rfl
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
      ha, hb, hc, hd, he, hf, hx, hy, Int.mul_add 4, Int.mul_one, Int.add_mul,
      Int.mul_add, Int.mul_add]
  omega

private theorem rotStep_disp (m : Nat) (w : Fin 2 → Int) :
    vecNormSq (fun i => matVec (rotStep m).mat w i - ((rotStep m).den : Int) * w i) ≤
    4 * ((m : Int) * (m : Int) + 1) * vecNormSq w := by
  unfold vecNormSq vecDot matVec
  simp only [finSum_two]
  dsimp only [rotStep]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.neg_mul]
  let x := w ⟨0, by decide⟩
  let y := w ⟨1, by decide⟩
  have h0 : ((m : Int) * (m : Int) - 1) * x + -(2 * (m : Int) * y) - ((m : Int) * (m : Int) + 1) * x =
            -(2 * x + 2 * (m : Int) * y) := by
    rw [Int.sub_mul, Int.add_mul, Int.one_mul]; omega
  have h1 : 2 * (m : Int) * x + ((m : Int) * (m : Int) - 1) * y - ((m : Int) * (m : Int) + 1) * y =
            2 * (m : Int) * x - 2 * y := by
    rw [Int.sub_mul, Int.add_mul, Int.one_mul]; omega
  rw [h0, h1, Int.neg_mul_neg, sq_rot_id (m : Int) x y]
  exact Int.le_refl _

private theorem rotStepInv_disp (m : Nat) (w : Fin 2 → Int) :
    vecNormSq (fun i => matVec (rotStepInv m).mat w i - ((rotStepInv m).den : Int) * w i) ≤
    4 * ((m : Int) * (m : Int) + 1) * vecNormSq w := by
  unfold vecNormSq vecDot matVec
  simp only [finSum_two]
  dsimp only [rotStepInv]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.neg_mul]
  let x := w ⟨0, by decide⟩
  let y := w ⟨1, by decide⟩
  have h0 : ((m : Int) * (m : Int) - 1) * x + 2 * (m : Int) * y - ((m : Int) * (m : Int) + 1) * x =
            2 * (-x) + 2 * (m : Int) * y := by
    rw [Int.sub_mul, Int.add_mul, Int.one_mul, Int.mul_neg]; omega
  have h1 : -(2 * (m : Int) * x) + ((m : Int) * (m : Int) - 1) * y - ((m : Int) * (m : Int) + 1) * y =
            2 * (m : Int) * (-x) - 2 * y := by
    rw [Int.sub_mul, Int.add_mul, Int.one_mul, Int.mul_neg]; omega
  rw [h0, h1, sq_rot_id (m : Int) (-x) y, Int.neg_mul_neg]
  exact Int.le_refl _

private def maxAbsList : List Int → Nat
  | [] => 1
  | x :: xs => max x.natAbs (maxAbsList xs)

private theorem natAbs_le_maxAbsList : ∀ (l : List Int) (x : Int), x ∈ l → x.natAbs ≤ maxAbsList l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ hm => exact Nat.le_trans (natAbs_le_maxAbsList ys x hm) (Nat.le_max_right _ _)

private theorem intGroup_not_propertyT (S : List intGroup.G) (κ_num κ_den : Nat) :
    ¬ HasPropertyT intGroup S κ_num κ_den := by
  intro hT
  obtain ⟨hkn_pos, _, hprop⟩ := hT
  let M := maxAbsList S
  let m := 2 * M * κ_den + 1
  let v : Fin 2 → Int := fun i => if i.val = 0 then 1 else 0
  have hv_nz : ∃ i : Fin 2, v i ≠ 0 := ⟨⟨0, by decide⟩, by decide⟩
  have hv_norm : vecNormSq v = 1 := by decide
  obtain ⟨s, hsS, hineq⟩ := hprop 2 (rotRep m) (rotRep_hasNoInvariant m) v hv_nz
  rw [hv_norm, Int.mul_one] at hineq
  have hbound :
      ((m : Int) * (m : Int) + 1) *
        vecNormSq (fun i => matVec ((rotRep m).act s).mat v i - (((rotRep m).act s).den : Int) * v i) ≤
      4 * ((s.natAbs : Int) * (s.natAbs : Int)) *
        ((((rotRep m).act s).den : Int) * (((rotRep m).act s).den : Int)) := by
    have hm1_pos : (0 : Int) < (m : Int) * (m : Int) + 1 := by
      have hnn : 0 ≤ (m : Int) * (m : Int) := int_mul_self_nonneg _
      omega
    cases s with
    | ofNat k =>
      have hb := qMatPow_disp_bound (rotStep m) (rotStep_orth m) (4 * ((m : Int) * (m : Int) + 1))
        (rotStep_disp m) v k
      rw [hv_norm, Int.mul_one] at hb
      have hden_eq : ((rotStep m).den : Int) = (m : Int) * (m : Int) + 1 := by
        simp [rotStep, Int.natCast_add, Int.natCast_mul]
      rw [hden_eq] at hb
      have hb' : ((m : Int) * (m : Int) + 1) * (((m : Int) * (m : Int) + 1) *
          vecNormSq (fun i => matVec ((rotRep m).act (Int.ofNat k)).mat v i -
            (((rotRep m).act (Int.ofNat k)).den : Int) * v i)) ≤
        ((m : Int) * (m : Int) + 1) * (4 * ((k : Int) * (k : Int)) *
          ((((rotRep m).act (Int.ofNat k)).den : Int) * (((rotRep m).act (Int.ofNat k)).den : Int))) := by
        have hl : ((m : Int) * (m : Int) + 1) * ((m : Int) * (m : Int) + 1) *
            vecNormSq (fun i => matVec (qMatPow (rotStep m) k).mat v i - ((qMatPow (rotStep m) k).den : Int) * v i) =
          ((m : Int) * (m : Int) + 1) * (((m : Int) * (m : Int) + 1) *
            vecNormSq (fun i => matVec ((rotRep m).act (Int.ofNat k)).mat v i -
              (((rotRep m).act (Int.ofNat k)).den : Int) * v i)) := by
          simp only [rotRep, rotPow, Int.mul_assoc]
        have hr : (k : Int) * (k : Int) * (4 * ((m : Int) * (m : Int) + 1)) *
            (((qMatPow (rotStep m) k).den : Int) * ((qMatPow (rotStep m) k).den : Int)) =
          ((m : Int) * (m : Int) + 1) * (4 * ((k : Int) * (k : Int)) *
            ((((rotRep m).act (Int.ofNat k)).den : Int) * (((rotRep m).act (Int.ofNat k)).den : Int))) := by
          simp only [rotRep, rotPow]
          rw [Int.mul_comm 4 ((m : Int) * (m : Int) + 1), ← Int.mul_assoc ((k : Int) * (k : Int)),
              Int.mul_comm ((k : Int) * (k : Int)) ((m : Int) * (m : Int) + 1),
              Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm ((k : Int) * (k : Int)) 4, ← Int.mul_assoc 4]
        rw [← hl, ← hr]
        exact hb
      exact Int.le_of_mul_le_mul_left hb' hm1_pos
    | negSucc k =>
      have hb := qMatPow_disp_bound (rotStepInv m) (rotStepInv_orth m) (4 * ((m : Int) * (m : Int) + 1))
        (rotStepInv_disp m) v (k + 1)
      rw [hv_norm, Int.mul_one] at hb
      have hden_eq : ((rotStepInv m).den : Int) = (m : Int) * (m : Int) + 1 := by
        simp [rotStepInv, Int.natCast_add, Int.natCast_mul]
      rw [hden_eq] at hb
      have hb' : ((m : Int) * (m : Int) + 1) * (((m : Int) * (m : Int) + 1) *
          vecNormSq (fun i => matVec ((rotRep m).act (Int.negSucc k)).mat v i -
            (((rotRep m).act (Int.negSucc k)).den : Int) * v i)) ≤
        ((m : Int) * (m : Int) + 1) * (4 * (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) *
          ((((rotRep m).act (Int.negSucc k)).den : Int) * (((rotRep m).act (Int.negSucc k)).den : Int))) := by
        have hl : ((m : Int) * (m : Int) + 1) * ((m : Int) * (m : Int) + 1) *
            vecNormSq (fun i => matVec (qMatPow (rotStepInv m) (k + 1)).mat v i -
              ((qMatPow (rotStepInv m) (k + 1)).den : Int) * v i) =
          ((m : Int) * (m : Int) + 1) * (((m : Int) * (m : Int) + 1) *
            vecNormSq (fun i => matVec ((rotRep m).act (Int.negSucc k)).mat v i -
              (((rotRep m).act (Int.negSucc k)).den : Int) * v i)) := by
          simp only [rotRep, rotPow, Int.mul_assoc]
        have hr : ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) * (4 * ((m : Int) * (m : Int) + 1)) *
            (((qMatPow (rotStepInv m) (k + 1)).den : Int) * ((qMatPow (rotStepInv m) (k + 1)).den : Int)) =
          ((m : Int) * (m : Int) + 1) * (4 * (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) *
            ((((rotRep m).act (Int.negSucc k)).den : Int) * (((rotRep m).act (Int.negSucc k)).den : Int))) := by
          simp only [rotRep, rotPow]
          rw [Int.mul_comm 4 ((m : Int) * (m : Int) + 1), ← Int.mul_assoc (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)),
              Int.mul_comm (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) ((m : Int) * (m : Int) + 1),
              Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) 4,
              ← Int.mul_assoc 4]
        rw [← hl, ← hr]
        exact hb
      exact Int.le_of_mul_le_mul_left hb' hm1_pos
  have hs_le : s.natAbs ≤ M := natAbs_le_maxAbsList S s hsS
  have h4s_lt : 4 * (s.natAbs * s.natAbs) * (κ_den * κ_den) < (m * m + 1) * (κ_num * κ_num) := by
    let a : Nat := s.natAbs
    have h1 : 2 * a * κ_den < m := by
      have hle : 2 * a * κ_den ≤ 2 * M * κ_den :=
        Nat.mul_le_mul_right κ_den (Nat.mul_le_mul_left 2 hs_le)
      omega
    have h2 : (2 * a * κ_den) * (2 * a * κ_den) < m * m :=
      Nat.mul_lt_mul_of_lt_of_lt h1 h1
    have h3 : (2 * a * κ_den) * (2 * a * κ_den) =
              4 * (a * a) * (κ_den * κ_den) := by
      calc
        (2 * a * κ_den) * (2 * a * κ_den)
          = ((2 * a) * (2 * a)) * (κ_den * κ_den) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm κ_den, ← Nat.mul_assoc]
        _ = 4 * (a * a) * (κ_den * κ_den) := by
              congr 1
              rw [Nat.mul_assoc, Nat.mul_left_comm a 2, ← Nat.mul_assoc]
    have hkn2 : 1 ≤ κ_num * κ_num := Nat.mul_pos hkn_pos hkn_pos
    have h4 : m * m + 1 ≤ (m * m + 1) * (κ_num * κ_num) := by
      calc
        m * m + 1 = (m * m + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (m * m + 1) * (κ_num * κ_num) := Nat.mul_le_mul_left _ hkn2
    have hgoal : 4 * (a * a) * (κ_den * κ_den) < (m * m + 1) * (κ_num * κ_num) := by omega
    exact hgoal
  have hm1_nn : (0 : Int) ≤ (m : Int) * (m : Int) + 1 := by
    have hnn : 0 ≤ (m : Int) * (m : Int) := int_mul_self_nonneg _
    omega
  have hkd2_nn : (0 : Int) ≤ (κ_den : Int) * (κ_den : Int) := int_mul_self_nonneg _
  have hc1 := Int.mul_le_mul_of_nonneg_left hineq hm1_nn
  have hc2 := Int.mul_le_mul_of_nonneg_left hbound hkd2_nn
  have hcomm :
      ((m : Int) * (m : Int) + 1) *
        (((κ_den : Int) * (κ_den : Int)) *
          vecNormSq (fun i => matVec ((rotRep m).act s).mat v i - (((rotRep m).act s).den : Int) * v i)) =
      ((κ_den : Int) * (κ_den : Int)) *
        (((m : Int) * (m : Int) + 1) *
          vecNormSq (fun i => matVec ((rotRep m).act s).mat v i - (((rotRep m).act s).den : Int) * v i)) :=
    Int.mul_left_comm _ _ _
  have hcomb :
      ((m : Int) * (m : Int) + 1) * ((κ_num : Int) * (κ_num : Int)) *
        ((((rotRep m).act s).den : Int) * (((rotRep m).act s).den : Int)) ≤
      ((κ_den : Int) * (κ_den : Int)) * (4 * ((s.natAbs : Int) * (s.natAbs : Int))) *
        ((((rotRep m).act s).den : Int) * (((rotRep m).act s).den : Int)) := by
    have h0 := Int.le_trans hc1 (hcomm ▸ hc2)
    rw [← Int.mul_assoc ((m : Int) * (m : Int) + 1),
        ← Int.mul_assoc ((κ_den : Int) * (κ_den : Int))] at h0
    exact h0
  have hD_pos : (0 : Int) < (((rotRep m).act s).den : Int) := by
    have hdp := ((rotRep m).act s).den_pos
    omega
  have hD2_pos : (0 : Int) < (((rotRep m).act s).den : Int) * (((rotRep m).act s).den : Int) :=
    Int.mul_pos hD_pos hD_pos
  have hcontra :
      ((κ_den : Int) * (κ_den : Int)) * (4 * ((s.natAbs : Int) * (s.natAbs : Int))) *
        ((((rotRep m).act s).den : Int) * (((rotRep m).act s).den : Int)) <
      ((m : Int) * (m : Int) + 1) * ((κ_num : Int) * (κ_num : Int)) *
        ((((rotRep m).act s).den : Int) * (((rotRep m).act s).den : Int)) := by
    have hI : ((4 * (s.natAbs * s.natAbs) * (κ_den * κ_den) : Nat) : Int) <
              (((m * m + 1) * (κ_num * κ_num) : Nat) : Int) := Int.ofNat_lt.mpr h4s_lt
    have hI' : ((κ_den : Int) * (κ_den : Int)) * (4 * ((s.natAbs : Int) * (s.natAbs : Int))) <
               ((m : Int) * (m : Int) + 1) * ((κ_num : Int) * (κ_num : Int)) := by
      simpa [Int.natCast_mul, Int.natCast_add, Int.mul_comm] using hI
    exact Int.mul_lt_mul_of_pos_right hI' hD2_pos
  omega

theorem OMA.solution : type_of% @OMA.S_mo_210486.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Γ S κ_num κ_den n π₁ π₂ hn hT hno
    exact hrv_isolation π₁ π₂ hn hT hno
  · intro Γ S κ_num κ_den hT
    exact hrv_counting_bound hT
  · intro A B φ S κ_num κ_den hsurj hT
    exact quotient_propertyT φ S κ_num κ_den hsurj hT
  · intro S κ_num κ_den
    exact intGroup_not_propertyT S κ_num κ_den
  · intro Γ S κ_num κ_den hT ⟨φ, hsurj⟩
    exact intGroup_not_propertyT (S.map φ.toFun) κ_num κ_den (quotient_propertyT φ S κ_num κ_den hsurj hT)
