import OMAStatements.S_mo_370699
import Mathlib.Logic.Basic

open OMA.S_mo_370699

/-!
# Proof of MO 370699: Classifying Spaces of Amalgamated Monoids

Constructive first-principles proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`).
-/

/-! ## Section 1: Constructive Algebra of `FreeAb` -/

private theorem freeAb_ext {α : Type} {dec : DecidableEq α} {u v : FreeAb α dec}
    (h : ∀ a, freeAbCoeff u a = freeAbCoeff v a) : u = v := by
  induction u using Quot.ind with
  | _ l₁ =>
      induction v using Quot.ind with
      | _ l₂ => exact Quot.sound h

private theorem freeAbCoeff_zero {α : Type} {dec : DecidableEq α} (a : α) :
    freeAbCoeff (freeAbZero (dec := dec)) a = 0 := rfl

private theorem freeAbCoeff_of {α : Type} {dec : DecidableEq α} (x a : α) :
    freeAbCoeff (freeAbOf (dec := dec) x) a = if x = a then 1 else 0 := by
  show (match dec x a with | isTrue _ => (1 : Int) | isFalse _ => 0) + 0 = if x = a then 1 else 0
  cases dec x a with
  | isTrue h => simp [h]
  | isFalse h => simp [h]

private theorem listCoeff_append_p {α : Type} (dec : DecidableEq α) (l₁ l₂ : List (Int × α)) (a : α) :
    listCoeff dec (l₁ ++ l₂) a = listCoeff dec l₁ a + listCoeff dec l₂ a := by
  induction l₁ with
  | nil => simp [listCoeff]
  | cons p ps ih =>
      rcases p with ⟨c, x⟩
      simp only [List.cons_append, listCoeff, ih, Int.add_assoc]

private theorem listCoeff_smul_p {α : Type} (dec : DecidableEq α) (k : Int) (l : List (Int × α)) (a : α) :
    listCoeff dec (l.map (fun p => (k * p.1, p.2))) a = k * listCoeff dec l a := by
  induction l with
  | nil => simp [listCoeff]
  | cons p ps ih =>
      rcases p with ⟨c, x⟩
      simp only [List.map_cons, listCoeff, ih, Int.mul_add]
      cases dec x a <;> simp

private theorem freeAbCoeff_add {α : Type} {dec : DecidableEq α} (u v : FreeAb α dec) (a : α) :
    freeAbCoeff (freeAbAdd u v) a = freeAbCoeff u a + freeAbCoeff v a := by
  induction u using Quot.ind with
  | _ l₁ =>
      induction v using Quot.ind with
      | _ l₂ => exact listCoeff_append_p dec l₁ l₂ a

private theorem freeAbCoeff_smul {α : Type} {dec : DecidableEq α} (k : Int) (u : FreeAb α dec) (a : α) :
    freeAbCoeff (freeAbSmul k u) a = k * freeAbCoeff u a := by
  induction u using Quot.ind with
  | _ l => exact listCoeff_smul_p dec k l a

private theorem freeAbCoeff_neg {α : Type} {dec : DecidableEq α} (u : FreeAb α dec) (a : α) :
    freeAbCoeff (freeAbNeg u) a = -freeAbCoeff u a := by
  rw [freeAbNeg, freeAbCoeff_smul]
  omega

private theorem freeAbCoeff_sub {α : Type} {dec : DecidableEq α} (u v : FreeAb α dec) (a : α) :
    freeAbCoeff (freeAbSub u v) a = freeAbCoeff u a - freeAbCoeff v a := by
  rw [freeAbSub, freeAbCoeff_add, freeAbCoeff_neg]
  omega

private theorem freeAbAdd_zero {α : Type} {dec : DecidableEq α} (u : FreeAb α dec) :
    freeAbAdd u freeAbZero = u :=
  freeAb_ext (fun a => by rw [freeAbCoeff_add, freeAbCoeff_zero]; omega)

private theorem freeAbZero_add {α : Type} {dec : DecidableEq α} (u : FreeAb α dec) :
    freeAbAdd freeAbZero u = u :=
  freeAb_ext (fun a => by rw [freeAbCoeff_add, freeAbCoeff_zero]; omega)

private theorem freeAbAdd_comm {α : Type} {dec : DecidableEq α} (u v : FreeAb α dec) :
    freeAbAdd u v = freeAbAdd v u :=
  freeAb_ext (fun a => by rw [freeAbCoeff_add, freeAbCoeff_add]; omega)

private theorem freeAbAdd_assoc {α : Type} {dec : DecidableEq α} (u v w : FreeAb α dec) :
    freeAbAdd (freeAbAdd u v) w = freeAbAdd u (freeAbAdd v w) :=
  freeAb_ext (fun a => by simp only [freeAbCoeff_add]; omega)

private theorem freeAbSmul_zero {α : Type} {dec : DecidableEq α} (k : Int) :
    freeAbSmul k (freeAbZero (dec := dec)) = freeAbZero :=
  freeAb_ext (fun a => by rw [freeAbCoeff_smul, freeAbCoeff_zero]; simp)

private theorem freeAbZero_smul {α : Type} {dec : DecidableEq α} (u : FreeAb α dec) :
    freeAbSmul 0 u = freeAbZero :=
  freeAb_ext (fun a => by rw [freeAbCoeff_smul, freeAbCoeff_zero]; simp)

private theorem freeAbOne_smul {α : Type} {dec : DecidableEq α} (u : FreeAb α dec) :
    freeAbSmul 1 u = u :=
  freeAb_ext (fun a => by rw [freeAbCoeff_smul]; simp)

private theorem freeAbSmul_add {α : Type} {dec : DecidableEq α} (k : Int) (u v : FreeAb α dec) :
    freeAbSmul k (freeAbAdd u v) = freeAbAdd (freeAbSmul k u) (freeAbSmul k v) :=
  freeAb_ext (fun a => by rw [freeAbCoeff_smul, freeAbCoeff_add, freeAbCoeff_add, freeAbCoeff_smul, freeAbCoeff_smul, Int.mul_add])

private theorem freeAbAdd_smul {α : Type} {dec : DecidableEq α} (k₁ k₂ : Int) (u : FreeAb α dec) :
    freeAbSmul (k₁ + k₂) u = freeAbAdd (freeAbSmul k₁ u) (freeAbSmul k₂ u) :=
  freeAb_ext (fun a => by rw [freeAbCoeff_smul, freeAbCoeff_add, freeAbCoeff_smul, freeAbCoeff_smul, Int.add_mul])

private theorem freeAbSmul_smul {α : Type} {dec : DecidableEq α} (k₁ k₂ : Int) (u : FreeAb α dec) :
    freeAbSmul k₁ (freeAbSmul k₂ u) = freeAbSmul (k₁ * k₂) u :=
  freeAb_ext (fun a => by rw [freeAbCoeff_smul, freeAbCoeff_smul, freeAbCoeff_smul, Int.mul_assoc])

private theorem freeAbSub_eq_zero {α : Type} {dec : DecidableEq α} {u v : FreeAb α dec}
    (h : freeAbSub u v = freeAbZero) : u = v :=
  freeAb_ext (fun a => by
    have ha := congrArg (fun z => freeAbCoeff z a) h
    rw [freeAbCoeff_sub, freeAbCoeff_zero] at ha
    omega)

private theorem freeAbSub_self {α : Type} {dec : DecidableEq α} (u : FreeAb α dec) :
    freeAbSub u u = freeAbZero :=
  freeAb_ext (fun a => by rw [freeAbCoeff_sub, freeAbCoeff_zero]; omega)

private theorem freeAbSub_zero {α : Type} {dec : DecidableEq α} (u : FreeAb α dec) :
    freeAbSub u freeAbZero = u :=
  freeAb_ext (fun a => by rw [freeAbCoeff_sub, freeAbCoeff_zero]; omega)

private theorem freeAbNeg_zero {α : Type} {dec : DecidableEq α} :
    freeAbNeg (freeAbZero (dec := dec)) = freeAbZero :=
  freeAbSmul_zero (-1)

private theorem freeAbNeg_add {α : Type} {dec : DecidableEq α} (u v : FreeAb α dec) :
    freeAbNeg (freeAbAdd u v) = freeAbAdd (freeAbNeg u) (freeAbNeg v) :=
  freeAbSmul_add (-1) u v

private theorem freeAbNeg_neg {α : Type} {dec : DecidableEq α} (u : FreeAb α dec) :
    freeAbNeg (freeAbNeg u) = u := by
  rw [freeAbNeg, freeAbNeg, freeAbSmul_smul]
  exact freeAbOne_smul u

private theorem freeAbNeg_smul {α : Type} {dec : DecidableEq α} (k : Int) (u : FreeAb α dec) :
    freeAbNeg (freeAbSmul k u) = freeAbSmul k (freeAbNeg u) := by
  rw [freeAbNeg, freeAbNeg, freeAbSmul_smul, freeAbSmul_smul, Int.mul_comm]

/-! ### Constructive Universal Linear Extension `freeAbExtend` -/

private def listEval {α β : Type} {decβ : DecidableEq β} (F : α → FreeAb β decβ) :
    List (Int × α) → FreeAb β decβ
  | [] => freeAbZero
  | (c, x) :: xs => freeAbAdd (freeAbSmul c (F x)) (listEval F xs)

private theorem listEval_append {α β : Type} {decβ : DecidableEq β} (F : α → FreeAb β decβ)
    (l₁ l₂ : List (Int × α)) :
    listEval F (l₁ ++ l₂) = freeAbAdd (listEval F l₁) (listEval F l₂) := by
  induction l₁ with
  | nil => simp [listEval, freeAbZero_add]
  | cons p ps ih =>
      rcases p with ⟨c, x⟩
      simp only [List.cons_append, listEval, ih, freeAbAdd_assoc]

private theorem listEval_smul {α β : Type} {decβ : DecidableEq β} (F : α → FreeAb β decβ)
    (k : Int) (l : List (Int × α)) :
    listEval F (l.map (fun p => (k * p.1, p.2))) = freeAbSmul k (listEval F l) := by
  induction l with
  | nil => simp [listEval, freeAbSmul_zero]
  | cons p ps ih =>
      rcases p with ⟨c, x⟩
      simp only [List.map_cons, listEval, ih, freeAbSmul_add, freeAbSmul_smul]

private def listFilterNe {α : Type} (dec : DecidableEq α) (x : α) :
    List (Int × α) → List (Int × α)
  | [] => []
  | (c, y) :: ys =>
      match dec y x with
      | isTrue _ => listFilterNe dec x ys
      | isFalse _ => (c, y) :: listFilterNe dec x ys

private theorem listFilterNe_length_le {α : Type} (dec : DecidableEq α) (x : α)
    (l : List (Int × α)) : (listFilterNe dec x l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
      rcases p with ⟨c, y⟩
      simp only [listFilterNe]
      cases dec y x with
      | isTrue _ => exact Nat.le_trans ih (Nat.le_succ _)
      | isFalse _ => exact Nat.succ_le_succ ih

private theorem listCoeff_filterNe {α : Type} (dec : DecidableEq α) (x a : α)
    (l : List (Int × α)) :
    listCoeff dec (listFilterNe dec x l) a =
      match dec x a with
      | isTrue _ => 0
      | isFalse _ => listCoeff dec l a := by
  induction l with
  | nil =>
      simp only [listFilterNe, listCoeff]
      cases dec x a <;> rfl
  | cons p ps ih =>
      rcases p with ⟨c, y⟩
      simp only [listFilterNe]
      cases h1 : dec y x with
      | isTrue hyx =>
          rw [ih]
          subst hyx
          cases h2 : dec y a with
          | isTrue _ => rfl
          | isFalse _ => simp [listCoeff, h2]
      | isFalse hyx =>
          simp only [listCoeff, ih]
          cases h2 : dec x a with
          | isTrue hxa =>
              subst hxa
              cases h3 : dec y x with
              | isTrue h => exact absurd h hyx
              | isFalse _ => simp
          | isFalse hxa =>
              cases dec y a <;> simp

private theorem listEval_split {α β : Type} (decα : DecidableEq α) {decβ : DecidableEq β}
    (F : α → FreeAb β decβ) (x : α) (l : List (Int × α)) :
    listEval F l = freeAbAdd (freeAbSmul (listCoeff decα l x) (F x)) (listEval F (listFilterNe decα x l)) := by
  induction l with
  | nil =>
      simp only [listEval, listCoeff, listFilterNe, freeAbZero_smul, freeAbZero_add]
  | cons p ps ih =>
      rcases p with ⟨c, y⟩
      simp only [listEval, listCoeff, listFilterNe]
      cases h : decα y x with
      | isTrue hyx =>
          subst hyx
          rw [ih, freeAbAdd_smul, freeAbAdd_assoc]
      | isFalse hyx =>
          simp only [listEval, Int.zero_add]
          rw [ih, ← freeAbAdd_assoc, freeAbAdd_comm (freeAbSmul c (F y)), freeAbAdd_assoc]

private theorem listEval_zero_of_coeff_zero {α β : Type} (decα : DecidableEq α) {decβ : DecidableEq β}
    (F : α → FreeAb β decβ) :
    ∀ (n : Nat) (l : List (Int × α)), l.length ≤ n →
      (∀ a, listCoeff decα l a = 0) → listEval F l = freeAbZero
  | 0, [], _, _ => rfl
  | 0, _ :: _, hlen, _ => absurd hlen (Nat.not_succ_le_zero _)
  | n + 1, [], _, _ => rfl
  | n + 1, (c, x) :: xs, hlen, hzero => by
      have hsplit := listEval_split decα F x ((c, x) :: xs)
      rw [hzero x, freeAbZero_smul, freeAbZero_add] at hsplit
      rw [hsplit]
      have hfilt_eq : listFilterNe decα x ((c, x) :: xs) = listFilterNe decα x xs := by
        simp only [listFilterNe]
        cases decα x x with
        | isTrue _ => rfl
        | isFalse h => exact absurd rfl h
      rw [hfilt_eq]
      apply listEval_zero_of_coeff_zero decα F n (listFilterNe decα x xs)
      · exact Nat.le_trans (listFilterNe_length_le decα x xs) (Nat.le_of_succ_le_succ hlen)
      · intro a
        have h1 := listCoeff_filterNe decα x a ((c, x) :: xs)
        rw [hfilt_eq] at h1
        rw [h1]
        cases decα x a with
        | isTrue _ => rfl
        | isFalse _ => exact hzero a

private theorem listEval_respect {α β : Type} (decα : DecidableEq α) {decβ : DecidableEq β}
    (F : α → FreeAb β decβ) {l₁ l₂ : List (Int × α)}
    (h : ∀ a, listCoeff decα l₁ a = listCoeff decα l₂ a) :
    listEval F l₁ = listEval F l₂ := by
  let ldiff := l₁ ++ l₂.map (fun p => (-1 * p.1, p.2))
  have hzero : ∀ a, listCoeff decα ldiff a = 0 := by
    intro a
    show listCoeff decα (l₁ ++ l₂.map (fun p => (-1 * p.1, p.2))) a = 0
    rw [listCoeff_append_p, listCoeff_smul_p, h a]
    omega
  have hev := listEval_zero_of_coeff_zero decα F ldiff.length ldiff (Nat.le_refl _) hzero
  have hsub : listEval F ldiff = freeAbSub (listEval F l₁) (listEval F l₂) := by
    show listEval F (l₁ ++ l₂.map (fun p => (-1 * p.1, p.2))) = _
    rw [listEval_append, listEval_smul]
    rfl
  rw [hsub] at hev
  exact freeAbSub_eq_zero hev

private def freeAbExtend {α β : Type} {decα : DecidableEq α} {decβ : DecidableEq β}
    (F : α → FreeAb β decβ) (u : FreeAb α decα) : FreeAb β decβ :=
  Quot.lift (listEval F) (fun _ _ h => listEval_respect decα F h) u

private theorem freeAbExtend_of {α β : Type} {decα : DecidableEq α} {decβ : DecidableEq β}
    (F : α → FreeAb β decβ) (a : α) :
    freeAbExtend (decα := decα) F (freeAbOf a) = F a := by
  show freeAbAdd (freeAbSmul 1 (F a)) freeAbZero = F a
  rw [freeAbOne_smul, freeAbAdd_zero]

private theorem freeAbExtend_zero {α β : Type} {decα : DecidableEq α} {decβ : DecidableEq β}
    (F : α → FreeAb β decβ) :
    freeAbExtend (decα := decα) F freeAbZero = freeAbZero := rfl

private theorem freeAbExtend_add {α β : Type} {decα : DecidableEq α} {decβ : DecidableEq β}
    (F : α → FreeAb β decβ) (u v : FreeAb α decα) :
    freeAbExtend F (freeAbAdd u v) = freeAbAdd (freeAbExtend F u) (freeAbExtend F v) := by
  induction u using Quot.ind with
  | _ l₁ =>
      induction v using Quot.ind with
      | _ l₂ => exact listEval_append F l₁ l₂

private theorem freeAbExtend_smul {α β : Type} {decα : DecidableEq α} {decβ : DecidableEq β}
    (F : α → FreeAb β decβ) (k : Int) (u : FreeAb α decα) :
    freeAbExtend F (freeAbSmul k u) = freeAbSmul k (freeAbExtend F u) := by
  induction u using Quot.ind with
  | _ l => exact listEval_smul F k l

private theorem freeAb_ind {α : Type} {dec : DecidableEq α} (P : FreeAb α dec → Prop)
    (hzero : P freeAbZero)
    (hstep : ∀ (c : Int) (x : α) (u : FreeAb α dec), P u → P (freeAbAdd (freeAbSmul c (freeAbOf x)) u))
    (u : FreeAb α dec) : P u := by
  induction u using Quot.ind with
  | _ l =>
      induction l with
      | nil => exact hzero
      | cons p ps ih =>
          rcases p with ⟨c, x⟩
          let rest : FreeAb α dec := Quot.mk _ ps
          have hdecomp : (Quot.mk _ ((c, x) :: ps) : FreeAb α dec) =
              freeAbAdd (freeAbSmul c (freeAbOf x)) rest := by
            apply Quot.sound
            intro a
            rw [listCoeff_append_p, listCoeff_smul_p]
            simp only [listCoeff]
            cases dec x a <;> simp
          rw [hdecomp]
          exact hstep c x rest ih

private theorem freeAbLinear_eq {α β : Type} {decα : DecidableEq α} {decβ : DecidableEq β}
    (g₁ g₂ : FreeAb α decα → FreeAb β decβ)
    (hadd₁ : ∀ u v, g₁ (freeAbAdd u v) = freeAbAdd (g₁ u) (g₁ v))
    (hsmul₁ : ∀ k u, g₁ (freeAbSmul k u) = freeAbSmul k (g₁ u))
    (hadd₂ : ∀ u v, g₂ (freeAbAdd u v) = freeAbAdd (g₂ u) (g₂ v))
    (hsmul₂ : ∀ k u, g₂ (freeAbSmul k u) = freeAbSmul k (g₂ u))
    (hof : ∀ a, g₁ (freeAbOf a) = g₂ (freeAbOf a)) :
    ∀ u, g₁ u = g₂ u := by
  intro u
  refine freeAb_ind (fun v => g₁ v = g₂ v) ?_ ?_ u
  · have h1 : g₁ freeAbZero = freeAbZero := by
      have := hsmul₁ 0 freeAbZero; rw [freeAbZero_smul, freeAbZero_smul] at this; exact this
    have h2 : g₂ freeAbZero = freeAbZero := by
      have := hsmul₂ 0 freeAbZero; rw [freeAbZero_smul, freeAbZero_smul] at this; exact this
    exact h1.trans h2.symm
  · intro c x rest ih
    rw [hadd₁, hadd₂, hsmul₁, hsmul₂, hof x, ih]

private theorem freeAbSub_add_cancel {α : Type} {dec : DecidableEq α} (a b : FreeAb α dec) :
    freeAbAdd (freeAbSub a b) b = a := by
  apply freeAb_ext; intro x; simp only [freeAbCoeff_add, freeAbCoeff_sub]; omega

private theorem freeAbSub_add_sub {α : Type} {dec : DecidableEq α} (a b c : FreeAb α dec) :
    freeAbAdd (freeAbSub a b) (freeAbSub b c) = freeAbSub a c := by
  apply freeAb_ext; intro x; simp only [freeAbCoeff_add, freeAbCoeff_sub]; omega

private theorem freeAbAdd_four_comm {α : Type} {dec : DecidableEq α} (a b c d : FreeAb α dec) :
    freeAbAdd (freeAbAdd a b) (freeAbAdd c d) = freeAbAdd (freeAbAdd a c) (freeAbAdd b d) := by
  apply freeAb_ext; intro x; simp only [freeAbCoeff_add]; omega

private theorem freeAbLinear_zero {α β : Type} {decα : DecidableEq α} {decβ : DecidableEq β}
    (g : FreeAb α decα → FreeAb β decβ)
    (hsmul : ∀ k u, g (freeAbSmul k u) = freeAbSmul k (g u)) :
    g freeAbZero = freeAbZero := by
  have := hsmul 0 freeAbZero
  rw [freeAbZero_smul, freeAbZero_smul] at this
  exact this

private theorem freeAbLinear_neg {α β : Type} {decα : DecidableEq α} {decβ : DecidableEq β}
    (g : FreeAb α decα → FreeAb β decβ)
    (hsmul : ∀ k u, g (freeAbSmul k u) = freeAbSmul k (g u)) (u : FreeAb α decα) :
    g (freeAbNeg u) = freeAbNeg (g u) :=
  hsmul (-1) u

private theorem freeAbLinear_sub {α β : Type} {decα : DecidableEq α} {decβ : DecidableEq β}
    (g : FreeAb α decα → FreeAb β decβ)
    (hadd : ∀ u v, g (freeAbAdd u v) = freeAbAdd (g u) (g v))
    (hsmul : ∀ k u, g (freeAbSmul k u) = freeAbSmul k (g u)) (u v : FreeAb α decα) :
    g (freeAbSub u v) = freeAbSub (g u) (g v) := by
  rw [freeAbSub, freeAbSub, hadd, freeAbLinear_neg g hsmul]

private theorem sumFinFreeAb_map {α β : Type} {decα : DecidableEq α} {decβ : DecidableEq β}
    (g : FreeAb α decα → FreeAb β decβ)
    (hadd : ∀ u v, g (freeAbAdd u v) = freeAbAdd (g u) (g v))
    (hsmul : ∀ k u, g (freeAbSmul k u) = freeAbSmul k (g u)) :
    ∀ (n : Nat) (f : Fin n → FreeAb α decα),
      g (sumFinFreeAb n f) = sumFinFreeAb n (fun i => g (f i))
  | 0, _ => freeAbLinear_zero g hsmul
  | n + 1, f => by
      simp only [sumFinFreeAb]
      rw [hadd, sumFinFreeAb_map g hadd hsmul n (fun i => f i.castSucc)]

private theorem sumFinFreeAb_congr {α : Type} {dec : DecidableEq α} :
    ∀ (n : Nat) (f g : Fin n → FreeAb α dec),
      (∀ i, f i = g i) → sumFinFreeAb n f = sumFinFreeAb n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [sumFinFreeAb]
      rw [sumFinFreeAb_congr n _ _ (fun i => h i.castSucc), h (Fin.last n)]

private theorem sumFinFreeAb_zero {α : Type} {dec : DecidableEq α} :
    ∀ (n : Nat), sumFinFreeAb n (fun _ => freeAbZero (dec := dec)) = freeAbZero
  | 0 => rfl
  | n + 1 => by
      simp only [sumFinFreeAb]
      rw [sumFinFreeAb_zero n, freeAbAdd_zero]

private theorem sumFinFreeAb_add {α : Type} {dec : DecidableEq α} :
    ∀ (n : Nat) (f g : Fin n → FreeAb α dec),
      sumFinFreeAb n (fun i => freeAbAdd (f i) (g i)) =
      freeAbAdd (sumFinFreeAb n f) (sumFinFreeAb n g)
  | 0, _, _ => (freeAbAdd_zero _).symm
  | n + 1, f, g => by
      simp only [sumFinFreeAb]
      rw [sumFinFreeAb_add n]
      apply freeAb_ext; intro a
      simp only [freeAbCoeff_add]; omega

private theorem sumFinFreeAb_smul {α : Type} {dec : DecidableEq α} (k : Int) :
    ∀ (n : Nat) (f : Fin n → FreeAb α dec),
      sumFinFreeAb n (fun i => freeAbSmul k (f i)) = freeAbSmul k (sumFinFreeAb n f)
  | 0, _ => (freeAbSmul_zero k).symm
  | n + 1, f => by
      simp only [sumFinFreeAb]
      rw [sumFinFreeAb_smul k n, freeAbSmul_add]

private theorem sumFinFreeAb_succ_zero {α : Type} {dec : DecidableEq α} :
    ∀ (n : Nat) (f : Fin (n + 1) → FreeAb α dec),
      sumFinFreeAb (n + 1) f = freeAbAdd (f ⟨0, Nat.zero_lt_succ n⟩) (sumFinFreeAb n (fun i => f i.succ))
  | 0, f => by
      simp only [sumFinFreeAb, freeAbZero_add, freeAbAdd_zero]
      rfl
  | n + 1, f => by
      show freeAbAdd (sumFinFreeAb (n + 1) (fun i => f i.castSucc)) (f (Fin.last (n + 1))) = _
      rw [sumFinFreeAb_succ_zero n (fun i => f i.castSucc), freeAbAdd_assoc]
      rfl

/-! ## Section 2: Part 1 — James Construction Adjunction -/

private theorem monHom_ext {M N : MonData} {f g : MonHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [MonHom.mk.injEq]
  exact funext h

private theorem part1_james_adjunction :
    ∀ (X : PtSet) (M : MonData),
      (∀ (f : PtMap X (monToPt M)) (x : X.carrier),
        (jamesLift f).toFun ((jamesEta X).toFun x) = f.toFun x) ∧
      (∀ (φ : MonHom (james X) M),
        jamesLift ⟨fun x => φ.toFun ((jamesEta X).toFun x),
          by change φ.toFun ((jamesEta X).toFun X.pt) = M.one; rw [(jamesEta X).map_pt]; exact φ.map_one⟩ = φ) := by
  intro X M
  refine ⟨?_, ?_⟩
  · intro f x
    change jamesLiftList f (match X.decEq x X.pt with | isTrue _ => [] | isFalse h => [⟨x, h⟩]) = f.toFun x
    cases X.decEq x X.pt with
    | isTrue hx =>
        subst hx
        exact f.map_pt.symm
    | isFalse hne =>
        show M.mul (f.toFun x) M.one = f.toFun x
        exact M.mul_one _
  · intro φ
    apply monHom_ext
    intro l
    induction l with
    | nil => exact φ.map_one.symm
    | cons x xs ih =>
        have hcons : (x :: xs : List (NonPt X)) = (james X).mul [x] xs := rfl
        have heta : (jamesEta X).toFun x.1 = [x] := by
          unfold jamesEta; dsimp only
          cases X.decEq x.1 X.pt with
          | isTrue h => exact absurd h x.2
          | isFalse _ => rfl
        have ih' : jamesLiftList ⟨fun y => φ.toFun ((jamesEta X).toFun y),
            by change φ.toFun ((jamesEta X).toFun X.pt) = M.one; rw [(jamesEta X).map_pt]; exact φ.map_one⟩ xs = φ.toFun xs := ih
        show M.mul (φ.toFun ((jamesEta X).toFun x.1)) (jamesLiftList _ xs) = φ.toFun (x :: xs)
        rw [heta, ih']
        exact (φ.map_mul [x] xs).symm

/-! ## Section 3: Part 2 — Amalgamated Monoid Pushout -/

private theorem cofibCompl_ne_pt {A X : PtSet} (c : PtCofib A X) (y : cofibCompl c) :
    y.1 ≠ X.pt := by
  intro heq
  have hpt : c.matchA X.pt = some A.pt := (c.matchA_some X.pt A.pt).mpr c.map.map_pt
  have hy : c.matchA y.1 = none := y.2
  rw [heq, hpt] at hy
  cases hy

private def amalgEvalTail {A X : PtSet} (c : PtCofib A X) {M N : MonData}
    (f₁ : MonHom (james X) N) (f₂ : MonHom M N) :
    List (cofibCompl c × M.carrier) → N.carrier
  | [] => N.one
  | (y, m) :: rest =>
      N.mul (N.mul (f₁.toFun [⟨y.1, cofibCompl_ne_pt c y⟩]) (f₂.toFun m))
        (amalgEvalTail c f₁ f₂ rest)

private theorem amalgEvalTail_append {A X : PtSet} (c : PtCofib A X) {M N : MonData}
    (f₁ : MonHom (james X) N) (f₂ : MonHom M N)
    (l₁ l₂ : List (cofibCompl c × M.carrier)) :
    amalgEvalTail c f₁ f₂ (l₁ ++ l₂) =
      N.mul (amalgEvalTail c f₁ f₂ l₁) (amalgEvalTail c f₁ f₂ l₂) := by
  induction l₁ with
  | nil => exact (N.one_mul _).symm
  | cons p ps ih =>
      rcases p with ⟨y, m⟩
      simp only [List.cons_append, amalgEvalTail, ih]
      exact (N.mul_assoc _ _ _).symm

private theorem amalgEvalTail_appendLast {A X : PtSet} (c : PtCofib A X) {M N : MonData}
    (f₁ : MonHom (james X) N) (f₂ : MonHom M N) (n : M.carrier) :
    ∀ (l : List (cofibCompl c × M.carrier)), l ≠ [] →
      amalgEvalTail c f₁ f₂ (appendLast (M := M) l n) =
        N.mul (amalgEvalTail c f₁ f₂ l) (f₂.toFun n)
  | [], h => absurd rfl h
  | [(y, m)], _ => by
      simp only [appendLast, amalgEvalTail, f₂.map_mul, N.mul_one, N.mul_assoc]
  | p :: q :: rest, _ => by
      rcases p with ⟨y, m⟩
      simp only [appendLast, amalgEvalTail]
      rw [amalgEvalTail_appendLast c f₁ f₂ n (q :: rest) (List.cons_ne_nil _ _)]
      exact (N.mul_assoc _ _ _).symm

private theorem part2_amalg_pushout :
    ∀ (A X : PtSet) (c : PtCofib A X) (M : MonData) (f : PtMap A (monToPt M)),
      IsMonPushout (jamesMap c.map) (jamesLift f)
        (amalgInX c M f) (amalgInM M (cofibCompl c) (cofibComplDecEq c)) := by
  intro A X c M f
  let Y := cofibCompl c
  let decY := cofibComplDecEq c
  let M' := amalgMon M Y decY
  refine ⟨?_, ?_⟩
  · -- Commutativity of pushout square
    have huniq := (part1_james_adjunction A M').2
    rw [← huniq (monHomComp (amalgInX c M f) (jamesMap c.map)),
        ← huniq (monHomComp (amalgInM M Y decY) (jamesLift f))]
    apply congrArg jamesLift
    congr 1
    funext a
    show (amalgInX c M f).toFun ((jamesMap c.map).toFun ((jamesEta A).toFun a)) =
         (amalgInM M Y decY).toFun ((jamesLift f).toFun ((jamesEta A).toFun a))
    unfold jamesMap
    rw [(part1_james_adjunction A (james X)).1, (part1_james_adjunction A M).1]
    change (amalgInX c M f).toFun ((jamesEta X).toFun (c.map.toFun a)) = (f.toFun a, [])
    unfold amalgInX
    rw [(part1_james_adjunction X M').1]
    have hm : c.matchA (c.map.toFun a) = some a := (c.matchA_some _ _).mpr rfl
    dsimp only
    split
    · rename_i a' ha'; rw [hm] at ha'; cases ha'; rfl
    · rename_i hnone; rw [hm] at hnone; cases hnone
  · -- Universal property
    intro N f₁ f₂ hcomm
    let Φ : MonHom M' N := {
      toFun := fun w => N.mul (f₂.toFun w.1) (amalgEvalTail c f₁ f₂ w.2)
      map_one := by
        show N.mul (f₂.toFun M.one) N.one = N.one
        rw [f₂.map_one, N.mul_one]
      map_mul := fun ⟨m₀, l₁⟩ ⟨n₀, l₂⟩ => by
        cases l₁ with
        | nil =>
            show N.mul (f₂.toFun (M.mul m₀ n₀)) (amalgEvalTail c f₁ f₂ l₂) =
              N.mul (N.mul (f₂.toFun m₀) N.one) (N.mul (f₂.toFun n₀) (amalgEvalTail c f₁ f₂ l₂))
            rw [f₂.map_mul, N.mul_one, N.mul_assoc]
        | cons p ps =>
            show N.mul (f₂.toFun m₀) (amalgEvalTail c f₁ f₂ (appendLast (M := M) (p :: ps) n₀ ++ l₂)) =
              N.mul (N.mul (f₂.toFun m₀) (amalgEvalTail c f₁ f₂ (p :: ps)))
                (N.mul (f₂.toFun n₀) (amalgEvalTail c f₁ f₂ l₂))
            rw [amalgEvalTail_append, amalgEvalTail_appendLast c f₁ f₂ n₀ (p :: ps) (List.cons_ne_nil _ _)]
            rw [N.mul_assoc, N.mul_assoc]
    }
    have hΦ1 : monHomComp Φ (amalgInX c M f) = f₁ := by
      rw [← (part1_james_adjunction X N).2 (monHomComp Φ (amalgInX c M f)),
          ← (part1_james_adjunction X N).2 f₁]
      apply congrArg jamesLift
      congr 1
      funext x
      have hstep : (amalgInX c M f).toFun ((jamesEta X).toFun x) =
          match h : c.matchA x with
          | some a => (f.toFun a, [])
          | none => (M.one, [(⟨x, h⟩, M.one)]) :=
        (part1_james_adjunction X M').1 _ x
      show Φ.toFun ((amalgInX c M f).toFun ((jamesEta X).toFun x)) = f₁.toFun ((jamesEta X).toFun x)
      rw [hstep]
      split
      · rename_i a hx
        have hax : c.map.toFun a = x := (c.matchA_some x a).mp hx
        show N.mul (f₂.toFun (f.toFun a)) N.one = f₁.toFun ((jamesEta X).toFun x)
        rw [N.mul_one, ← hax]
        have hc := congrArg (fun (h : MonHom (james A) N) => h.toFun ((jamesEta A).toFun a)) hcomm
        change f₁.toFun ((jamesMap c.map).toFun ((jamesEta A).toFun a)) =
               f₂.toFun ((jamesLift f).toFun ((jamesEta A).toFun a)) at hc
        unfold jamesMap at hc
        rw [(part1_james_adjunction A (james X)).1, (part1_james_adjunction A M).1] at hc
        exact hc.symm
      · rename_i hx
        have hne : x ≠ X.pt := cofibCompl_ne_pt c ⟨x, hx⟩
        have heta : (jamesEta X).toFun x = [⟨x, hne⟩] := by
          unfold jamesEta; dsimp only
          cases X.decEq x X.pt with
          | isTrue h => exact absurd h hne
          | isFalse _ => rfl
        rw [heta]
        show N.mul (f₂.toFun M.one) (N.mul (N.mul (f₁.toFun [⟨x, hne⟩]) (f₂.toFun M.one)) N.one) =
             f₁.toFun [⟨x, hne⟩]
        rw [f₂.map_one, N.one_mul, N.mul_one, N.mul_one]
    have hΦ2 : monHomComp Φ (amalgInM M Y decY) = f₂ := by
      apply monHom_ext
      intro m
      show N.mul (f₂.toFun m) N.one = f₂.toFun m
      exact N.mul_one _
    refine ⟨Φ, ⟨hΦ1, hΦ2⟩, ?_⟩
    intro Ψ ⟨hΨ1, hΨ2⟩
    apply monHom_ext
    intro ⟨m₀, l⟩
    have hΨm : ∀ m, Ψ.toFun (m, []) = f₂.toFun m := fun m =>
      congrArg (fun (h : MonHom M N) => h.toFun m) hΨ2
    have hΨy : ∀ (y : Y), Ψ.toFun (M.one, [(y, M.one)]) = f₁.toFun [⟨y.1, cofibCompl_ne_pt c y⟩] := by
      intro y
      have h1 := congrArg (fun (h : MonHom (james X) N) => h.toFun [⟨y.1, cofibCompl_ne_pt c y⟩]) hΨ1
      have hne := cofibCompl_ne_pt c y
      have heta : (jamesEta X).toFun y.1 = [⟨y.1, hne⟩] := by
        unfold jamesEta; dsimp only
        cases X.decEq y.1 X.pt with
        | isTrue h => exact absurd h hne
        | isFalse _ => rfl
      rw [← heta] at h1
      have hstep : (amalgInX c M f).toFun ((jamesEta X).toFun y.1) =
          match h : c.matchA y.1 with
          | some a => (f.toFun a, [])
          | none => (M.one, [(⟨y.1, h⟩, M.one)]) :=
        (part1_james_adjunction X M').1 _ y.1
      change Ψ.toFun ((amalgInX c M f).toFun ((jamesEta X).toFun y.1)) = f₁.toFun ((jamesEta X).toFun y.1) at h1
      rw [hstep] at h1
      have hy : c.matchA y.1 = none := y.2
      revert h1
      split
      · rename_i a ha; rw [hy] at ha; cases ha
      · intro h1; rw [heta] at h1; exact h1
    have htail : ∀ (tl : List (Y × M.carrier)), Ψ.toFun (M.one, tl) = amalgEvalTail c f₁ f₂ tl := by
      intro tl
      induction tl with
      | nil => exact Ψ.map_one
      | cons p ps ih =>
          rcases p with ⟨y, m⟩
          have hfact : (M.one, (y, m) :: ps) =
              M'.mul (M'.mul (M.one, [(y, M.one)]) (m, [])) (M.one, ps) := by
            show (M.one, (y, m) :: ps) =
              amalgMul (M := M) (amalgMul (M := M) (M.one, [(y, M.one)]) (m, [])) (M.one, ps)
            simp [amalgMul, appendLast, M.one_mul, M.mul_one]
          have h1 : Ψ.toFun (M'.mul (M'.mul (M.one, [(y, M.one)]) (m, [])) (M.one, ps)) =
              N.mul (N.mul (Ψ.toFun (M.one, [(y, M.one)])) (Ψ.toFun (m, []))) (Ψ.toFun (M.one, ps)) :=
            (Ψ.map_mul _ _).trans (congrArg (fun z => N.mul z _) (Ψ.map_mul _ _))
          rw [hfact, h1, hΨy, hΨm, ih]
          rfl
    have hfull : (m₀, l) = M'.mul (m₀, []) (M.one, l) := by
      show (m₀, l) = amalgMul (M := M) (m₀, []) (M.one, l)
      simp [amalgMul, M.mul_one]
    calc Ψ.toFun (m₀, l)
        = Ψ.toFun (M'.mul (m₀, []) (M.one, l)) := congrArg Ψ.toFun hfull
      _ = N.mul (Ψ.toFun (m₀, [])) (Ψ.toFun (M.one, l)) := Ψ.map_mul _ _
      _ = N.mul (f₂.toFun m₀) (amalgEvalTail c f₁ f₂ l) := by rw [hΨm, htail]

/-! ## Section 4: Part 3 — Seifert-van Kampen Pushout for Group Completions -/

private theorem part3_svk_grp_pushout :
    ∀ (A X : PtSet) (c : PtCofib A X) (M : MonData) (f : PtMap A (monToPt M))
       (GA GX GM GM' : GrpData)
       (ηA : MonHom (james A) GA.toMon) (ηX : MonHom (james X) GX.toMon)
       (ηM : MonHom M GM.toMon) (ηM' : MonHom (amalgMon M (cofibCompl c) (cofibComplDecEq c)) GM'.toMon),
      IsGrpCompletion (james A) GA ηA →
      IsGrpCompletion (james X) GX ηX →
      IsGrpCompletion M GM ηM →
      IsGrpCompletion (amalgMon M (cofibCompl c) (cofibComplDecEq c)) GM' ηM' →
      ∃ (i₁ : GrpHom GA GX) (i₂ : GrpHom GA GM) (j₁ : GrpHom GX GM') (j₂ : GrpHom GM GM'),
        monHomComp i₁.toMonHom ηA = monHomComp ηX (jamesMap c.map) ∧
        monHomComp i₂.toMonHom ηA = monHomComp ηM (jamesLift f) ∧
        monHomComp j₁.toMonHom ηX = monHomComp ηM' (amalgInX c M f) ∧
        monHomComp j₂.toMonHom ηM = monHomComp ηM' (amalgInM M (cofibCompl c) (cofibComplDecEq c)) ∧
        IsGrpPushout i₁ i₂ j₁ j₂ := by
  intro A X c M f GA GX GM GM' ηA ηX ηM ηM' hGA hGX hGM hGM'
  obtain ⟨i₁, hi₁, _⟩ := hGA GX (monHomComp ηX (jamesMap c.map))
  obtain ⟨i₂, hi₂, _⟩ := hGA GM (monHomComp ηM (jamesLift f))
  obtain ⟨j₁, hj₁, _⟩ := hGX GM' (monHomComp ηM' (amalgInX c M f))
  obtain ⟨j₂, hj₂, _⟩ := hGM GM' (monHomComp ηM' (amalgInM M (cofibCompl c) (cofibComplDecEq c)))
  have hpo := part2_amalg_pushout A X c M f
  have hcomp_assoc : ∀ {M₁ M₂ M₃ M₄ : MonData} (h : MonHom M₃ M₄) (g : MonHom M₂ M₃) (k : MonHom M₁ M₂),
      monHomComp (monHomComp h g) k = monHomComp h (monHomComp g k) :=
    fun _ _ _ => monHom_ext (fun _ => rfl)
  refine ⟨i₁, i₂, j₁, j₂, hi₁, hi₂, hj₁, hj₂, ?_, ?_⟩
  · -- grpHomComp j₁ i₁ = grpHomComp j₂ i₂
    have h1 : monHomComp (grpHomComp j₁ i₁).toMonHom ηA =
        monHomComp (grpHomComp j₂ i₂).toMonHom ηA := by
      show monHomComp (monHomComp j₁.toMonHom i₁.toMonHom) ηA =
           monHomComp (monHomComp j₂.toMonHom i₂.toMonHom) ηA
      calc monHomComp (monHomComp j₁.toMonHom i₁.toMonHom) ηA
          = monHomComp j₁.toMonHom (monHomComp i₁.toMonHom ηA) := hcomp_assoc _ _ _
        _ = monHomComp j₁.toMonHom (monHomComp ηX (jamesMap c.map)) := by rw [hi₁]
        _ = monHomComp (monHomComp j₁.toMonHom ηX) (jamesMap c.map) := (hcomp_assoc _ _ _).symm
        _ = monHomComp (monHomComp ηM' (amalgInX c M f)) (jamesMap c.map) := by rw [hj₁]
        _ = monHomComp ηM' (monHomComp (amalgInX c M f) (jamesMap c.map)) := hcomp_assoc _ _ _
        _ = monHomComp ηM' (monHomComp (amalgInM M (cofibCompl c) (cofibComplDecEq c)) (jamesLift f)) := by rw [hpo.1]
        _ = monHomComp (monHomComp ηM' (amalgInM M (cofibCompl c) (cofibComplDecEq c))) (jamesLift f) := (hcomp_assoc _ _ _).symm
        _ = monHomComp (monHomComp j₂.toMonHom ηM) (jamesLift f) := by rw [← hj₂]
        _ = monHomComp j₂.toMonHom (monHomComp ηM (jamesLift f)) := hcomp_assoc _ _ _
        _ = monHomComp j₂.toMonHom (monHomComp i₂.toMonHom ηA) := by rw [← hi₂]
        _ = monHomComp (monHomComp j₂.toMonHom i₂.toMonHom) ηA := (hcomp_assoc _ _ _).symm
    obtain ⟨_, _, huniqA⟩ := hGA GM' (monHomComp (grpHomComp j₂ i₂).toMonHom ηA)
    exact (huniqA (grpHomComp j₁ i₁) h1).trans (huniqA (grpHomComp j₂ i₂) rfl).symm
  · -- Universal property in GrpData
    intro H f₁ f₂ hcomm
    have hmon_comm : monHomComp (monHomComp f₁.toMonHom ηX) (jamesMap c.map) =
        monHomComp (monHomComp f₂.toMonHom ηM) (jamesLift f) := by
      calc monHomComp (monHomComp f₁.toMonHom ηX) (jamesMap c.map)
          = monHomComp f₁.toMonHom (monHomComp ηX (jamesMap c.map)) := hcomp_assoc _ _ _
        _ = monHomComp f₁.toMonHom (monHomComp i₁.toMonHom ηA) := by rw [← hi₁]
        _ = monHomComp (grpHomComp f₁ i₁).toMonHom ηA := (hcomp_assoc _ _ _).symm
        _ = monHomComp (grpHomComp f₂ i₂).toMonHom ηA := by rw [hcomm]
        _ = monHomComp f₂.toMonHom (monHomComp i₂.toMonHom ηA) := hcomp_assoc _ _ _
        _ = monHomComp f₂.toMonHom (monHomComp ηM (jamesLift f)) := by rw [hi₂]
        _ = monHomComp (monHomComp f₂.toMonHom ηM) (jamesLift f) := (hcomp_assoc _ _ _).symm
    obtain ⟨φ, ⟨hφ1, hφ2⟩, hφ_uniq⟩ := hpo.2 H.toMon (monHomComp f₁.toMonHom ηX) (monHomComp f₂.toMonHom ηM) hmon_comm
    obtain ⟨Φ, hΦ, hΦ_uniq⟩ := hGM' H φ
    have hΦ1 : grpHomComp Φ j₁ = f₁ := by
      have h1 : monHomComp (grpHomComp Φ j₁).toMonHom ηX = monHomComp f₁.toMonHom ηX := by
        show monHomComp (monHomComp Φ.toMonHom j₁.toMonHom) ηX = _
        rw [hcomp_assoc, hj₁, ← hcomp_assoc, hΦ, hφ1]
      obtain ⟨_, _, huniqX⟩ := hGX H (monHomComp f₁.toMonHom ηX)
      exact (huniqX (grpHomComp Φ j₁) h1).trans (huniqX f₁ rfl).symm
    have hΦ2 : grpHomComp Φ j₂ = f₂ := by
      have h2 : monHomComp (grpHomComp Φ j₂).toMonHom ηM = monHomComp f₂.toMonHom ηM := by
        show monHomComp (monHomComp Φ.toMonHom j₂.toMonHom) ηM = _
        rw [hcomp_assoc, hj₂, ← hcomp_assoc, hΦ, hφ2]
      obtain ⟨_, _, huniqM⟩ := hGM H (monHomComp f₂.toMonHom ηM)
      exact (huniqM (grpHomComp Φ j₂) h2).trans (huniqM f₂ rfl).symm
    refine ⟨Φ, ⟨hΦ1, hΦ2⟩, ?_⟩
    intro Ψ ⟨hΨ1, hΨ2⟩
    apply hΦ_uniq Ψ
    apply hφ_uniq (monHomComp Ψ.toMonHom ηM')
    refine ⟨?_, ?_⟩
    · rw [hcomp_assoc, ← hj₁, ← hcomp_assoc]
      exact congrArg (fun (g : GrpHom GX H) => monHomComp g.toMonHom ηX) hΨ1
    · rw [hcomp_assoc, ← hj₂, ← hcomp_assoc]
      exact congrArg (fun (g : GrpHom GM H) => monHomComp g.toMonHom ηM) hΨ2

/-! ## Section 5: Normalized Bar Complex `barCx` and Functoriality `barMap` -/

private def UBarTuple (M : MonData) (n : Nat) : Type :=
  Fin n → M.carrier

private def uBarTupleDecEq (M : MonData) (n : Nat) : DecidableEq (UBarTuple M n) :=
  fun s t =>
    letI : DecidableEq M.carrier := M.decEq
    let rec go : ∀ k : Nat, k ≤ n → Decidable (∀ i : Fin n, i.val < k → s i = t i)
      | 0, _ => isTrue (fun _ hi => absurd hi (Nat.not_lt_zero _))
      | k + 1, hk =>
          match go k (Nat.le_of_succ_le hk) with
          | isFalse hne => isFalse (fun hall => hne (fun i hi => hall i (Nat.lt_succ_of_lt hi)))
          | isTrue hprev =>
              match M.decEq (s ⟨k, hk⟩) (t ⟨k, hk⟩) with
              | isTrue heq =>
                  isTrue (fun i hi =>
                    if hlt : i.val < k then hprev i hlt
                    else by
                      have hi' : i.val = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.not_lt.mp hlt)
                      have hk' : i = ⟨k, hk⟩ := Fin.ext hi'
                      subst hk'; exact heq)
              | isFalse hne => isFalse (fun hall => hne (hall ⟨k, hk⟩ (Nat.lt_succ_self k)))
    match go n (Nat.le_refl n) with
    | isTrue hall => isTrue (funext (fun i => hall i i.isLt))
    | isFalse hne => isFalse (fun heq => hne (fun i _ => congrFun heq i))

private def uBarFace (M : MonData) {n : Nat} (i : Fin (n + 2)) (t : UBarTuple M (n + 1)) :
    UBarTuple M n :=
  fun j =>
    if i.val = 0 then t j.succ
    else if i.val = n + 1 then t j.castSucc
    else if j.val + 1 < i.val then t j.castSucc
    else if j.val + 1 = i.val then M.mul (t j.castSucc) (t j.succ)
    else t j.succ

private theorem uBarFace_zero (M : MonData) {n : Nat} (i : Fin (n + 2)) (hi : i.val = 0)
    (t : UBarTuple M (n + 1)) (k : Fin n) : uBarFace M i t k = t k.succ := by
  unfold uBarFace; simp only [hi, ↓reduceIte]

private theorem uBarFace_last (M : MonData) {n : Nat} (i : Fin (n + 2)) (hi : i.val = n + 1)
    (t : UBarTuple M (n + 1)) (k : Fin n) : uBarFace M i t k = t k.castSucc := by
  unfold uBarFace
  have h0 : ¬(i.val = 0) := by omega
  rw [if_neg h0, if_pos hi]

private theorem uBarFace_lt (M : MonData) {n : Nat} (i : Fin (n + 2)) (k : Fin n)
    (h : k.val + 1 < i.val) (t : UBarTuple M (n + 1)) : uBarFace M i t k = t k.castSucc := by
  unfold uBarFace
  have h0 : ¬(i.val = 0) := by omega
  rw [if_neg h0]
  by_cases hlast : i.val = n + 1
  · rw [if_pos hlast]
  · rw [if_neg hlast, if_pos h]

private theorem uBarFace_eq (M : MonData) {n : Nat} (i : Fin (n + 2)) (k : Fin n)
    (h : k.val + 1 = i.val) (t : UBarTuple M (n + 1)) :
    uBarFace M i t k = M.mul (t k.castSucc) (t k.succ) := by
  unfold uBarFace
  have h0 : ¬(i.val = 0) := by omega
  have hlast : ¬(i.val = n + 1) := by omega
  have hlt : ¬(k.val + 1 < i.val) := by omega
  rw [if_neg h0, if_neg hlast, if_neg hlt, if_pos h]

private theorem uBarFace_gt (M : MonData) {n : Nat} (i : Fin (n + 2)) (k : Fin n)
    (h : i.val < k.val + 1) (t : UBarTuple M (n + 1)) : uBarFace M i t k = t k.succ := by
  unfold uBarFace
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]
  · have hlast : i.val ≠ n + 1 := by omega
    have hlt : ¬(k.val + 1 < i.val) := by omega
    have heq : ¬(k.val + 1 = i.val) := by omega
    simp only [h0, hlast, hlt, heq, ↓reduceIte]

private theorem uBarFace_comm (M : MonData) {n : Nat}
    (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val) (t : UBarTuple M (n + 2)) :
    uBarFace M i (uBarFace M j t) =
      uBarFace M ⟨j.val - 1, by omega⟩ (uBarFace M i.castSucc t) := by
  funext k
  by_cases hki : k.val + 1 < i.val
  · rw [uBarFace_lt M i k hki,
        uBarFace_lt M j k.castSucc (by simp; omega),
        uBarFace_lt M ⟨j.val - 1, by omega⟩ k (by simp; omega),
        uBarFace_lt M i.castSucc k.castSucc (by simp; omega)]
  · by_cases hkei : k.val + 1 = i.val
    · rw [uBarFace_eq M i k hkei]
      by_cases hji : j.val = i.val + 1
      · rw [uBarFace_lt M j k.castSucc (by simp; omega),
            uBarFace_eq M j k.succ (by simp; omega),
            uBarFace_eq M ⟨j.val - 1, by omega⟩ k (by simp; omega),
            uBarFace_eq M i.castSucc k.castSucc (by simp; omega),
            uBarFace_gt M i.castSucc k.succ (by simp; omega)]
        exact (M.mul_assoc _ _ _).symm
      · rw [uBarFace_lt M j k.castSucc (by simp; omega),
            uBarFace_lt M j k.succ (by simp; omega),
            uBarFace_lt M ⟨j.val - 1, by omega⟩ k (by simp; omega),
            uBarFace_eq M i.castSucc k.castSucc (by simp; omega)]
        exact congrArg (M.mul _) (congrArg t (Fin.ext rfl))
    · have hik : i.val < k.val + 1 := by omega
      rw [uBarFace_gt M i k hik]
      by_cases hkj : k.val + 1 < j.val - 1
      · rw [uBarFace_lt M j k.succ (by simp; omega),
            uBarFace_lt M ⟨j.val - 1, by omega⟩ k (by simp; omega),
            uBarFace_gt M i.castSucc k.castSucc (by simp; omega)]
        exact congrArg t (Fin.ext rfl)
      · by_cases hkej : k.val + 1 = j.val - 1
        · rw [uBarFace_eq M j k.succ (by simp; omega),
              uBarFace_eq M ⟨j.val - 1, by omega⟩ k (by simp; omega),
              uBarFace_gt M i.castSucc k.castSucc (by simp; omega),
              uBarFace_gt M i.castSucc k.succ (by simp; omega)]
          exact congrArg (fun z => M.mul z _) (congrArg t (Fin.ext rfl))
        · have hjk : j.val - 1 < k.val + 1 := by omega
          rw [uBarFace_gt M j k.succ (by simp; omega),
              uBarFace_gt M ⟨j.val - 1, by omega⟩ k (by simp; omega),
              uBarFace_gt M i.castSucc k.succ (by simp; omega)]
private theorem altSign_add (a b : Nat) : altSign (a + b) = altSign a * altSign b := by
  unfold altSign
  have : (a + b) % 2 = (a % 2 + b % 2) % 2 := Nat.add_mod a b 2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [this, ha, hb]

private theorem altSign_succ (k : Nat) : altSign (k + 1) = -(altSign k) := by
  rw [altSign_add]
  simp [altSign]

private def uBarDiffBasis (M : MonData) (n : Nat) (t : UBarTuple M (n + 1)) :
    FreeAb (UBarTuple M n) (uBarTupleDecEq M n) :=
  sumFinFreeAb (n + 2) (fun i =>
    freeAbSmul (altSign i.val) (freeAbOf (dec := uBarTupleDecEq M n) (uBarFace M i t)))

private theorem uBarDiff_sq_basis (M : MonData) (n : Nat) (t : UBarTuple M (n + 2)) :
    freeAbExtend (uBarDiffBasis M n) (uBarDiffBasis M (n + 1) t) = freeAbZero := by
  change freeAbExtend (uBarDiffBasis M n) (sumFinFreeAb (n + 3) (fun i => freeAbSmul (altSign i.val) (freeAbOf (dec := uBarTupleDecEq M (n + 1)) (uBarFace M i t)))) = freeAbZero
  rw [sumFinFreeAb_map _ (freeAbExtend_add _) (freeAbExtend_smul _)]
  have hstep : ∀ (j : Fin (n + 3)),
      freeAbExtend (decα := uBarTupleDecEq M (n + 1)) (uBarDiffBasis M n) (freeAbSmul (altSign j.val) (freeAbOf (uBarFace M j t))) =
      sumFinFreeAb (n + 2) (fun i =>
        freeAbSmul (altSign (i.val + j.val)) (freeAbOf (dec := uBarTupleDecEq M n) (uBarFace M i (uBarFace M j t)))) := by
    intro j
    rw [freeAbExtend_smul, freeAbExtend_of, uBarDiffBasis, ← sumFinFreeAb_smul]
    apply sumFinFreeAb_congr
    intro i
    rw [freeAbSmul_smul, Int.mul_comm, ← altSign_add]
  rw [sumFinFreeAb_congr _ _ _ hstep]
  -- Split double sum into i < j and i ≥ j, which cancel term-by-term!
  let F : Fin (n + 3) → Fin (n + 2) → FreeAb (UBarTuple M n) (uBarTupleDecEq M n) :=
    fun j i => freeAbSmul (altSign (i.val + j.val)) (freeAbOf (dec := uBarTupleDecEq M n) (uBarFace M i (uBarFace M j t)))
  have hsplit : ∀ (j : Fin (n + 3)),
      sumFinFreeAb (n + 2) (F j) =
      freeAbAdd
        (sumFinFreeAb (n + 2) (fun i => if i.val < j.val then F j i else freeAbZero))
        (sumFinFreeAb (n + 2) (fun i => if i.val < j.val then freeAbZero else F j i)) := by
    intro j
    rw [← sumFinFreeAb_add]
    apply sumFinFreeAb_congr
    intro i
    by_cases h : i.val < j.val
    · simp only [h, ↓reduceIte, freeAbAdd_zero]
    · simp only [h, ↓reduceIte, freeAbZero_add]
  rw [sumFinFreeAb_congr _ _ _ hsplit, sumFinFreeAb_add]
  -- Swap sum order on the first double sum
  have hswap : ∀ {α : Type} {dec : DecidableEq α} (a b : Nat) (g : Fin a → Fin b → FreeAb α dec),
      sumFinFreeAb a (fun j => sumFinFreeAb b (fun i => g j i)) =
      sumFinFreeAb b (fun i => sumFinFreeAb a (fun j => g j i)) := by
    intro α dec a b g
    induction a with
    | zero => exact (sumFinFreeAb_zero b).symm
    | succ a ih =>
        simp only [sumFinFreeAb]
        rw [ih, ← sumFinFreeAb_add]
  rw [hswap (n + 3) (n + 2)]
  -- Match (i, j) with i < j against (j-1, i) with j-1 ≥ i!
  have hcancel : ∀ (i : Fin (n + 2)),
      sumFinFreeAb (n + 3) (fun j => if i.val < j.val then F j i else freeAbZero) =
      freeAbNeg (sumFinFreeAb (n + 2) (fun k => if k.val < i.val then freeAbZero else F i.castSucc k)) := by
    intro i
    rw [sumFinFreeAb_succ_zero (n + 2)]
    have h0 : ¬(i.val < (⟨0, Nat.zero_lt_succ (n + 2)⟩ : Fin (n + 3)).val) := by simp
    simp only [h0, ↓reduceIte, freeAbZero_add, freeAbNeg, ← sumFinFreeAb_smul]
    apply sumFinFreeAb_congr
    intro k
    by_cases hki : k.val < i.val
    · have h1 : ¬(i.val < k.succ.val) := by simp; omega
      simp only [hki, h1, ↓reduceIte, freeAbSmul_zero]
    · have h1 : i.val < k.succ.val := by simp; omega
      simp only [hki, h1, ↓reduceIte]
      dsimp only [F]
      have hcomm := uBarFace_comm M i k.succ h1 t
      have hk_eq : (⟨k.succ.val - 1, by omega⟩ : Fin (n + 2)) = k := Fin.ext (by simp)
      rw [hk_eq] at hcomm
      rw [hcomm, freeAbSmul_smul]
      have hsign : altSign (i.val + k.succ.val) = -1 * altSign (k.val + i.castSucc.val) := by
        have : i.val + k.succ.val = (k.val + i.castSucc.val) + 1 := by simp; omega
        rw [this, altSign_succ]
        omega
      rw [hsign]
  rw [sumFinFreeAb_congr _ _ _ hcancel]
  -- Now we have ∑_i (-G i) + ∑_j G j!
  -- Wait: the second sum is over j : Fin (n+3) of ∑_k (if k < j then 0 else F j k).
  -- For j = Fin.last (n+2), k < j is ALWAYS true, so that term is 0!
  have hlast : sumFinFreeAb (n + 3) (fun j => sumFinFreeAb (n + 2) (fun k => if k.val < j.val then freeAbZero else F j k)) =
      sumFinFreeAb (n + 2) (fun i => sumFinFreeAb (n + 2) (fun k => if k.val < i.val then freeAbZero else F i.castSucc k)) := by
    change freeAbAdd
      (sumFinFreeAb (n + 2) (fun i => sumFinFreeAb (n + 2) (fun k => if k.val < i.castSucc.val then freeAbZero else F i.castSucc k)))
      (sumFinFreeAb (n + 2) (fun k => if k.val < (Fin.last (n + 2)).val then freeAbZero else F (Fin.last (n + 2)) k)) = _
    have hfin : sumFinFreeAb (n + 2) (fun k => if k.val < (Fin.last (n + 2)).val then freeAbZero else F (Fin.last (n + 2)) k) = freeAbZero := by
      rw [sumFinFreeAb_congr (n + 2) _ (fun _ => freeAbZero) (fun k => by
        have : k.val < (Fin.last (n + 2)).val := by simp
        simp)]
      exact sumFinFreeAb_zero (n + 2)
    rw [hfin, freeAbAdd_zero]
    rfl
  rw [hlast]
  have hneg_sum : sumFinFreeAb (n + 2) (fun i => freeAbNeg (sumFinFreeAb (n + 2) (fun k => if k.val < i.val then freeAbZero else F i.castSucc k))) =
      freeAbNeg (sumFinFreeAb (n + 2) (fun i => sumFinFreeAb (n + 2) (fun k => if k.val < i.val then freeAbZero else F i.castSucc k))) := by
    exact sumFinFreeAb_smul (-1) (n + 2) _
  rw [hneg_sum, freeAbAdd_comm]
  exact freeAbSub_self _

/-! ### Projection from Unnormalized to Normalized Bar Complex -/

private def checkNonDeg (M : MonData) {n : Nat} (t : UBarTuple M n) :
    Decidable (∀ i : Fin n, t i ≠ M.one) :=
  let rec go : ∀ k : Nat, k ≤ n → Decidable (∀ i : Fin n, i.val < k → t i ≠ M.one)
    | 0, _ => isTrue (fun _ hi => absurd hi (Nat.not_lt_zero _))
    | k + 1, hk =>
        match go k (Nat.le_of_succ_le hk) with
        | isFalse hno => isFalse (fun hall => hno (fun i hi => hall i (Nat.lt_succ_of_lt hi)))
        | isTrue hprev =>
            match M.decEq (t ⟨k, hk⟩) M.one with
            | isTrue heq => isFalse (fun hall => hall ⟨k, hk⟩ (Nat.lt_succ_self k) heq)
            | isFalse hne =>
                isTrue (fun i hi =>
                  if hlt : i.val < k then hprev i hlt
                  else by
                    have hi' : i.val = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.not_lt.mp hlt)
                    have hk' : i = ⟨k, hk⟩ := Fin.ext hi'
                    subst hk'; exact hne)
  match go n (Nat.le_refl n) with
  | isTrue hall => isTrue (fun i => hall i i.isLt)
  | isFalse hno => isFalse (fun hall => hno (fun i _ => hall i))

private def projNormBasis (M : MonData) (n : Nat) (t : UBarTuple M n) :
    FreeAb (BarTuple M n) (barTupleDecEq M n) :=
  match checkNonDeg M t with
  | isTrue hall => freeAbOf (dec := barTupleDecEq M n) (fun i => ⟨t i, hall i⟩)
  | isFalse _ => freeAbZero

private def inclNorm {M : MonData} {n : Nat} (t : BarTuple M n) : UBarTuple M n :=
  fun i => (t i).1

private theorem projNormBasis_inclNorm (M : MonData) (n : Nat) (t : BarTuple M n) :
    projNormBasis M n (inclNorm t) = freeAbOf (dec := barTupleDecEq M n) t := by
  unfold projNormBasis
  cases checkNonDeg M (inclNorm t) with
  | isTrue hall =>
      rfl
  | isFalse hno =>
      exact absurd (fun i => (t i).2) hno

private theorem projNorm_uBarDiff_inclNorm (M : MonData) (n : Nat) (t : BarTuple M (n + 1)) :
    freeAbExtend (projNormBasis M n) (uBarDiffBasis M n (inclNorm t)) = barDiffBasis M n t := by
  unfold uBarDiffBasis
  rw [sumFinFreeAb_map _ (freeAbExtend_add _) (freeAbExtend_smul _)]
  rw [sumFinFreeAb_succ_zero (n + 1)]
  show freeAbAdd _ (freeAbAdd (sumFinFreeAb n _) _) = _
  rw [← freeAbAdd_assoc]
  unfold barDiffBasis
  congr 1
  · congr 1
    · rw [freeAbExtend_smul, freeAbExtend_of]
      have h0 : uBarFace M ⟨0, Nat.zero_lt_succ (n + 1)⟩ (inclNorm t) = inclNorm (barFaceDrop0 t) := by
        funext j; exact uBarFace_zero M _ rfl (inclNorm t) j
      rw [h0, projNormBasis_inclNorm]
      simp [altSign, freeAbOne_smul]
    · apply sumFinFreeAb_congr
      intro i
      dsimp only
      rw [freeAbExtend_smul, freeAbExtend_of]
      have hi_eq : i.castSucc.succ.val = i.val + 1 := by simp
      have hface : projNormBasis M n (uBarFace M i.castSucc.succ (inclNorm t)) =
          match barFaceMul i t with
          | none => freeAbZero
          | some t' => freeAbOf (dec := barTupleDecEq M n) t' := by
        unfold barFaceMul; dsimp only
        cases hmul : M.decEq (M.mul (t i.castSucc).1 (t i.succ).1) M.one with
        | isTrue heq =>
            dsimp only
            unfold projNormBasis
            cases checkNonDeg M (uBarFace M i.castSucc.succ (inclNorm t)) with
            | isFalse _ => rfl
            | isTrue hall =>
                exfalso
                have hi := hall i
                rw [uBarFace_eq M i.castSucc.succ i hi_eq.symm (inclNorm t)] at hi
                exact hi heq
        | isFalse hne =>
            dsimp only
            unfold projNormBasis
            cases checkNonDeg M (uBarFace M i.castSucc.succ (inclNorm t)) with
            | isFalse hno =>
                exfalso; apply hno; intro j
                by_cases hlt : j.val < i.val
                · rw [uBarFace_lt M i.castSucc.succ j (by simp; omega)]; exact (t j.castSucc).2
                · by_cases heq : j.val = i.val
                  · rw [uBarFace_eq M i.castSucc.succ j (by simp; omega)]
                    have hji : j = i := Fin.ext heq; subst hji; exact hne
                  · rw [uBarFace_gt M i.castSucc.succ j (by simp; omega)]; exact (t j.succ).2
            | isTrue hall =>
                dsimp only
                congr 1; funext j; apply Subtype.ext
                by_cases hlt : j.val < i.val
                · simp only [hlt, ↓reduceIte]; exact uBarFace_lt M i.castSucc.succ j (by simp; omega) (inclNorm t)
                · by_cases heq : j.val = i.val
                  · simp only [heq, ↓reduceIte]
                    rw [uBarFace_eq M i.castSucc.succ j (by simp; omega)]
                    have hji : j = i := Fin.ext heq; subst hji; simp only [Nat.lt_irrefl, ↓reduceIte]; rfl
                  · simp only [hlt, heq, ↓reduceIte]; exact uBarFace_gt M i.castSucc.succ j (by simp; omega) (inclNorm t)
      rw [hface]
      cases barFaceMul i t with
      | none => exact freeAbSmul_zero _
      | some t' => rfl
  · dsimp only
    rw [freeAbExtend_smul, freeAbExtend_of]
    have hlast : uBarFace M (Fin.last n).succ (inclNorm t) = inclNorm (barFaceDropLast t) := by
      funext j; exact uBarFace_last M (Fin.last n).succ (by simp) (inclNorm t) j
    rw [hlast, projNormBasis_inclNorm]
    rfl
private theorem sumFinFreeAb_two {α : Type} {dec : DecidableEq α} :
    ∀ (m : Nat) (f : Fin m → FreeAb α dec) (a b : Fin m), a ≠ b →
      (∀ i, i ≠ a → i ≠ b → f i = freeAbZero) →
      sumFinFreeAb m f = freeAbAdd (f a) (f b) := by
  have hsingle : ∀ (r : Nat) (g : Fin r → FreeAb α dec) (c : Fin r),
      (∀ i, i ≠ c → g i = freeAbZero) → sumFinFreeAb r g = g c := by
    intro r g c hc
    induction r with
    | zero => exact Fin.elim0 c
    | succ r ih =>
        simp only [sumFinFreeAb]
        by_cases hcl : c = Fin.last r
        · subst hcl
          have hz : sumFinFreeAb r (fun i => g i.castSucc) = freeAbZero := by
            rw [sumFinFreeAb_congr r _ (fun _ => freeAbZero) (fun i =>
              hc i.castSucc (fun h => by have := congrArg Fin.val h; simp at this; omega))]
            exact sumFinFreeAb_zero r
          rw [hz, freeAbZero_add]
        · have hcl' : c.val < r := by have : c.val ≠ r := fun h => hcl (Fin.ext h); omega
          rw [hc (Fin.last r) (Ne.symm hcl), freeAbAdd_zero]
          have hsub := ih (fun i => g i.castSucc) ⟨c.val, hcl'⟩ (fun i hi =>
            hc i.castSucc (fun h => hi (Fin.ext (by have := congrArg Fin.val h; simp at this; exact this))))
          have heq : (⟨c.val, hcl'⟩ : Fin r).castSucc = c := Fin.ext rfl
          rw [heq] at hsub
          exact hsub
  intro m f a b hab hzero
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
      simp only [sumFinFreeAb]
      by_cases hal : a = Fin.last m
      · subst hal
        have hbl : b.val < m := by have : b.val ≠ m := fun h => hab (Fin.ext h.symm); omega
        rw [hsingle m (fun i => f i.castSucc) ⟨b.val, hbl⟩ (fun i hi =>
          hzero i.castSucc
            (fun h => by have := congrArg Fin.val h; simp at this; omega)
            (fun h => hi (Fin.ext (by have := congrArg Fin.val h; simp at this; exact this))))]
        have heq : (⟨b.val, hbl⟩ : Fin m).castSucc = b := Fin.ext rfl
        rw [heq, freeAbAdd_comm]
      · by_cases hbl : b = Fin.last m
        · subst hbl
          have hal' : a.val < m := by have : a.val ≠ m := fun h => hal (Fin.ext h); omega
          rw [hsingle m (fun i => f i.castSucc) ⟨a.val, hal'⟩ (fun i hi =>
            hzero i.castSucc
              (fun h => hi (Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)))
              (fun h => by have := congrArg Fin.val h; simp at this; omega))]
          have heq : (⟨a.val, hal'⟩ : Fin m).castSucc = a := Fin.ext rfl
          rw [heq]
        · have hal' : a.val < m := by have : a.val ≠ m := fun h => hal (Fin.ext h); omega
          have hbl' : b.val < m := by have : b.val ≠ m := fun h => hbl (Fin.ext h); omega
          rw [hzero (Fin.last m) (Ne.symm hal) (Ne.symm hbl), freeAbAdd_zero]
          have hsub := ih (fun i => f i.castSucc) ⟨a.val, hal'⟩ ⟨b.val, hbl'⟩
            (fun h => hab (Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)))
            (fun i hi1 hi2 => hzero i.castSucc
              (fun h => hi1 (Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)))
              (fun h => hi2 (Fin.ext (by have := congrArg Fin.val h; simp at this; exact this))))
          have hae : (⟨a.val, hal'⟩ : Fin m).castSucc = a := Fin.ext rfl
          have hbe : (⟨b.val, hbl'⟩ : Fin m).castSucc = b := Fin.ext rfl
          rw [hae, hbe] at hsub
          exact hsub

private theorem uBarFace_deg_pair (M : MonData) (n : Nat) (t : UBarTuple M (n + 1))
    (k : Fin (n + 1)) (hk : t k = M.one) :
    uBarFace M k.castSucc t = uBarFace M k.succ t := by
  funext j
  by_cases hjk : j.val + 1 < k.val
  · rw [uBarFace_lt M k.castSucc j (by simp; omega),
        uBarFace_lt M k.succ j (by simp; omega)]
  · by_cases hjeq : j.val + 1 = k.val
    · rw [uBarFace_eq M k.castSucc j (by simp; omega),
          uBarFace_lt M k.succ j (by simp; omega)]
      have hjk' : j.succ = k := Fin.ext (by simp; omega)
      rw [hjk', hk, M.mul_one]
    · by_cases hjk2 : j.val = k.val
      · rw [uBarFace_gt M k.castSucc j (by simp; omega),
            uBarFace_eq M k.succ j (by simp; omega)]
        have hjk' : j.castSucc = k := Fin.ext (by simp; omega)
        rw [hjk', hk, M.one_mul]
      · rw [uBarFace_gt M k.castSucc j (by simp; omega),
            uBarFace_gt M k.succ j (by simp; omega)]

private theorem projNorm_uBarDiff_deg (M : MonData) (n : Nat) (t : UBarTuple M (n + 1))
    (k : Fin (n + 1)) (hk : t k = M.one) :
    freeAbExtend (projNormBasis M n) (uBarDiffBasis M n t) = freeAbZero := by
  unfold uBarDiffBasis
  rw [sumFinFreeAb_map _ (freeAbExtend_add _) (freeAbExtend_smul _)]
  have hpair := uBarFace_deg_pair M n t k hk
  have hother : ∀ (i : Fin (n + 2)), i ≠ k.castSucc → i ≠ k.succ →
      projNormBasis M n (uBarFace M i t) = freeAbZero := by
    intro i hi1 hi2
    unfold projNormBasis
    cases checkNonDeg M (uBarFace M i t) with
    | isFalse _ => rfl
    | isTrue hall =>
        exfalso
        have hne1 : i.val ≠ k.val := fun h => hi1 (Fin.ext h)
        have hne2 : i.val ≠ k.val + 1 := fun h => hi2 (Fin.ext h)
        by_cases hlt : i.val < k.val
        · let j : Fin n := ⟨k.val - 1, by omega⟩
          have hj := hall j
          rw [uBarFace_gt M i j (by simp [j]; omega)] at hj
          have hjk : j.succ = k := Fin.ext (by simp [j]; omega)
          rw [hjk, hk] at hj; exact hj rfl
        · let j : Fin n := ⟨k.val, by omega⟩
          have hj := hall j
          rw [uBarFace_lt M i j (by simp [j]; omega)] at hj
          have hjk : j.castSucc = k := Fin.ext (by simp [j])
          rw [hjk, hk] at hj; exact hj rfl
  have hne_kk : k.castSucc ≠ k.succ := fun h => by have := congrArg Fin.val h; simp at this
  rw [sumFinFreeAb_two (n + 2) _ k.castSucc k.succ hne_kk (fun i hi1 hi2 => by
    rw [freeAbExtend_smul, freeAbExtend_of, hother i hi1 hi2, freeAbSmul_zero])]
  rw [freeAbExtend_smul, freeAbExtend_of, freeAbExtend_smul, freeAbExtend_of, hpair]
  have hs : altSign k.succ.val = -(altSign k.castSucc.val) := by
    simp only [Fin.val_succ, Fin.val_castSucc]; exact altSign_succ k.val
  rw [hs]
  apply freeAb_ext; intro s
  rw [freeAbCoeff_add, freeAbCoeff_smul, freeAbCoeff_smul, freeAbCoeff_zero]
  have : -(altSign k.castSucc.val) * freeAbCoeff (projNormBasis M n (uBarFace M k.succ t)) s =
         -(altSign k.castSucc.val * freeAbCoeff (projNormBasis M n (uBarFace M k.succ t)) s) :=
    Int.neg_mul _ _
  omega
private theorem projNorm_uBarDiff_comm (M : MonData) (n : Nat) (u : FreeAb (UBarTuple M (n + 1)) (uBarTupleDecEq M (n + 1))) :
    freeAbExtend (projNormBasis M n) (freeAbExtend (uBarDiffBasis M n) u) =
    freeAbExtend (barDiffBasis M n) (freeAbExtend (projNormBasis M (n + 1)) u) := by
  revert u
  refine freeAbLinear_eq _ _
    ?_
    ?_
    ?_
    ?_
    ?_
  · intro a b; rw [freeAbExtend_add, freeAbExtend_add]
  · intro k a; rw [freeAbExtend_smul, freeAbExtend_smul]
  · intro a b; rw [freeAbExtend_add, freeAbExtend_add]
  · intro k a; rw [freeAbExtend_smul, freeAbExtend_smul]
  intro t
  rw [freeAbExtend_of, freeAbExtend_of]
  cases hnd : checkNonDeg M t with
  | isTrue hall =>
      have hp : projNormBasis M (n + 1) t = freeAbOf (dec := barTupleDecEq M (n + 1)) (fun i => ⟨t i, hall i⟩) := by
        unfold projNormBasis; rw [hnd]
      rw [hp]
      erw [freeAbExtend_of]
      exact projNorm_uBarDiff_inclNorm M n (fun i => ⟨t i, hall i⟩)
  | isFalse hno =>
      have hp : projNormBasis M (n + 1) t = freeAbZero := by
        unfold projNormBasis; rw [hnd]
      rw [hp, freeAbExtend_zero]
      -- Find k with t k = M.one constructively!
      have hfind : ∀ (m : Nat), m ≤ n + 1 →
          (∀ i : Fin (n + 1), i.val < m → t i ≠ M.one) ∨ (∃ k : Fin (n + 1), t k = M.one) := by
        intro m
        induction m with
        | zero => intro _; exact Or.inl (fun _ hi => absurd hi (Nat.not_lt_zero _))
        | succ m ih =>
            intro hm
            rcases ih (Nat.le_of_succ_le hm) with hall | hex
            · cases M.decEq (t ⟨m, hm⟩) M.one with
              | isTrue heq => exact Or.inr ⟨⟨m, hm⟩, heq⟩
              | isFalse hne =>
                  left; intro i hi
                  if hlt : i.val < m then exact hall i hlt
                  else
                    have hi' : i = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
                    subst hi'; exact hne
            · exact Or.inr hex
      rcases hfind (n + 1) (Nat.le_refl _) with hall | ⟨k, hk⟩
      · exact absurd (fun i => hall i i.isLt) hno
      · exact projNorm_uBarDiff_deg M n t k hk

private def barCx (M : MonData) : FreeChainCx where
  basis := BarTuple M
  decBasis := barTupleDecEq M
  d := fun n => freeAbExtend (barDiffBasis M n)
  d_add := fun n => freeAbExtend_add (barDiffBasis M n)
  d_smul := fun n => freeAbExtend_smul (barDiffBasis M n)
  d_sq := fun n u => by
    refine freeAbLinear_eq
      (fun v => freeAbExtend (barDiffBasis M n) (freeAbExtend (barDiffBasis M (n + 1)) v))
      (fun _ => freeAbZero)
      (fun a b => by rw [freeAbExtend_add, freeAbExtend_add])
      (fun k a => by rw [freeAbExtend_smul, freeAbExtend_smul])
      (fun _ _ => (freeAbAdd_zero _).symm)
      (fun k _ => (freeAbSmul_zero k).symm)
      ?_ u
    intro t
    rw [freeAbExtend_of, ← projNorm_uBarDiff_inclNorm M (n + 1) t, ← projNorm_uBarDiff_comm M n,
        uBarDiff_sq_basis M n (inclNorm t), freeAbExtend_zero]

private theorem barCx_isBar (M : MonData) : IsBarComplex M (barCx M) :=
  ⟨fun _ => rfl, fun n t => by
    show freeAbCoeff (freeAbExtend (decα := barTupleDecEq M (n + 1)) (barDiffBasis M n) (freeAbOf t)) = fun s => freeAbCoeff (barDiffBasis M n t) s
    rw [freeAbExtend_of]⟩

private def barMapBasis {M N : MonData} (φ : MonHom M N) (n : Nat) (t : BarTuple M n) :
    FreeAb (BarTuple N n) (barTupleDecEq N n) :=
  match barMapTuple φ t with
  | none => freeAbZero
  | some t' => freeAbOf (dec := barTupleDecEq N n) t'

private theorem barMapBasis_eq_proj {M N : MonData} (φ : MonHom M N) (n : Nat) (t : BarTuple M n) :
    barMapBasis φ n t = projNormBasis N n (fun i => φ.toFun (t i).1) := by
  unfold barMapBasis projNormBasis barMapTuple
  cases hnd : checkNonDeg N (fun i => φ.toFun (t i).1) with
  | isTrue hall =>
      cases hck : barMapTuple.check φ t n (Nat.le_refl n) with
      | isFalse hno => exact absurd (fun i _ => hall i) hno
      | isTrue hall' => rfl
  | isFalse hno =>
      cases hck : barMapTuple.check φ t n (Nat.le_refl n) with
      | isFalse _ => rfl
      | isTrue hall' => exact absurd (fun i => hall' i i.isLt) hno

private def barMap {M N : MonData} (φ : MonHom M N) : ChainMap (barCx M) (barCx N) where
  f := fun n => freeAbExtend (barMapBasis φ n)
  f_add := fun n => freeAbExtend_add (barMapBasis φ n)
  f_smul := fun n => freeAbExtend_smul (barMapBasis φ n)
  comm := fun n u => by
    revert u
    refine freeAbLinear_eq _ _
      ?_
      ?_
      ?_
      ?_
      ?_
    · intro a b; dsimp only [barCx] at *; erw [freeAbExtend_add, freeAbExtend_add]; rfl
    · intro k a; dsimp only [barCx] at *; erw [freeAbExtend_smul, freeAbExtend_smul]; rfl
    · intro a b; dsimp only [barCx] at *; erw [freeAbExtend_add, freeAbExtend_add]
    · intro k a; dsimp only [barCx] at *; erw [freeAbExtend_smul, freeAbExtend_smul]
    intro t
    dsimp only [barCx] at *
    erw [freeAbExtend_of, freeAbExtend_of, barMapBasis_eq_proj]
    have hpush : freeAbExtend (decα := uBarTupleDecEq N (n + 1)) (projNormBasis N (n + 1))
          (freeAbOf (dec := uBarTupleDecEq N (n + 1)) (fun i => φ.toFun (t i).1)) =
        projNormBasis N (n + 1) (fun i => φ.toFun (t i).1) := freeAbExtend_of _ _
    rw [← hpush, ← projNorm_uBarDiff_comm N n]; erw [freeAbExtend_of]
    rw [← projNorm_uBarDiff_inclNorm M n t]
    -- Show `barMap ∘ projNorm = projNorm ∘ uBarMap` on `uBarDiffBasis`!
    have hnat : ∀ (v : FreeAb (UBarTuple M n) (uBarTupleDecEq M n)),
        freeAbExtend (barMapBasis φ n) (freeAbExtend (projNormBasis M n) v) =
        freeAbExtend (projNormBasis N n) (freeAbExtend (fun s => freeAbOf (dec := uBarTupleDecEq N n) (fun i => φ.toFun (s i))) v) := by
      intro v
      revert v
      refine freeAbLinear_eq _ _
        ?_
        ?_
        ?_
        ?_
        ?_
      · intro a b; rw [freeAbExtend_add, freeAbExtend_add]
      · intro k a; rw [freeAbExtend_smul, freeAbExtend_smul]
      · intro a b; rw [freeAbExtend_add, freeAbExtend_add]
      · intro k a; rw [freeAbExtend_smul, freeAbExtend_smul]
      intro s
      erw [freeAbExtend_of, freeAbExtend_of]
      unfold projNormBasis
      cases checkNonDeg M s with
      | isTrue hall =>
          erw [freeAbExtend_of, barMapBasis_eq_proj]
          rfl
      | isFalse hno =>
          rw [freeAbExtend_zero]
          cases checkNonDeg N (fun i => φ.toFun (s i)) with
          | isFalse _ => rfl
          | isTrue hallN =>
              exfalso; apply hno; intro i hsi
              exact hallN i (by rw [hsi, φ.map_one])
    erw [hnat]
    congr 1
    unfold uBarDiffBasis
    rw [sumFinFreeAb_map _ (freeAbExtend_add _) (freeAbExtend_smul _)]
    apply sumFinFreeAb_congr
    intro i
    rw [freeAbExtend_smul, freeAbExtend_of]
    congr 2
    funext j
    unfold uBarFace
    by_cases h0 : i.val = 0
    · simp [h0, inclNorm]
    · by_cases hlast : i.val = n + 1
      · simp [hlast, inclNorm]
      · simp only [h0, hlast, inclNorm]
        by_cases hlt : j.val + 1 < i.val
        · simp [hlt]
        · by_cases heq : j.val + 1 = i.val
          · simp [heq, φ.map_mul]
          · simp [hlt, heq]

private theorem barMap_isBarMap {M N : MonData} (φ : MonHom M N) :
    IsBarMap φ (barCx M) (barCx N) (barMap φ) :=
  ⟨fun _ => rfl, fun _ => rfl, fun n t => by
    show freeAbCoeff (freeAbExtend (decα := barTupleDecEq M n) (barMapBasis φ n) (freeAbOf t)) = _
    rw [freeAbExtend_of]
    unfold barMapBasis
    cases barMapTuple φ t with
    | none => rfl
    | some t' => rfl⟩

/-! ## Section 6: Equivariant Free Left `ℤ[M]`-Resolutions & Comparison Theorem -/

private def prodDecEq {α β : Type} (decα : DecidableEq α) (decβ : DecidableEq β) :
    DecidableEq (α × β) :=
  letI : DecidableEq α := decα
  letI : DecidableEq β := decβ
  inferInstance

private def sumDecEq {α β : Type} (decα : DecidableEq α) (decβ : DecidableEq β) :
    DecidableEq (Sum α β) :=
  letI : DecidableEq α := decα
  letI : DecidableEq β := decβ
  inferInstance

/-- Left action of `w ∈ M` on `FreeAb (M.carrier × G)`. -/
private def actL {M : MonData} {G : Type} {decG : DecidableEq G} (w : M.carrier) :
    FreeAb (M.carrier × G) (prodDecEq M.decEq decG) →
    FreeAb (M.carrier × G) (prodDecEq M.decEq decG) :=
  freeAbExtend (fun p => freeAbOf (dec := prodDecEq M.decEq decG) (M.mul w p.1, p.2))

private theorem actL_of {M : MonData} {G : Type} {decG : DecidableEq G} (w m : M.carrier) (g : G) :
    actL (M := M) (decG := decG) w (freeAbOf (m, g)) = freeAbOf (M.mul w m, g) :=
  freeAbExtend_of _ _

private theorem actL_zero {M : MonData} {G : Type} {decG : DecidableEq G} (w : M.carrier) :
    actL (M := M) (decG := decG) w freeAbZero = freeAbZero := rfl

private theorem actL_add {M : MonData} {G : Type} {decG : DecidableEq G} (w : M.carrier) (u v) :
    actL (M := M) (decG := decG) w (freeAbAdd u v) = freeAbAdd (actL w u) (actL w v) :=
  freeAbExtend_add _ u v

private theorem actL_smul {M : MonData} {G : Type} {decG : DecidableEq G} (w : M.carrier) (k : Int) (u) :
    actL (M := M) (decG := decG) w (freeAbSmul k u) = freeAbSmul k (actL w u) :=
  freeAbExtend_smul _ k u

private theorem actL_sub {M : MonData} {G : Type} {decG : DecidableEq G} (w : M.carrier) (u v) :
    actL (M := M) (decG := decG) w (freeAbSub u v) = freeAbSub (actL w u) (actL w v) :=
  freeAbLinear_sub (actL w) (actL_add w) (actL_smul w) u v

private theorem actL_one {M : MonData} {G : Type} {decG : DecidableEq G} (u) :
    actL (M := M) (decG := decG) M.one u = u := by
  refine freeAbLinear_eq (actL M.one) (fun x => x) (actL_add M.one) (actL_smul M.one)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_ u
  intro ⟨m, g⟩
  rw [actL_of, M.one_mul]

private theorem actL_mul {M : MonData} {G : Type} {decG : DecidableEq G} (w₁ w₂ : M.carrier) (u) :
    actL (M := M) (decG := decG) (M.mul w₁ w₂) u = actL w₁ (actL w₂ u) := by
  refine freeAbLinear_eq (actL (M.mul w₁ w₂)) (fun x => actL w₁ (actL w₂ x))
    (actL_add _) (actL_smul _)
    (fun a b => by rw [actL_add, actL_add]) (fun k a => by rw [actL_smul, actL_smul]) ?_ u
  intro ⟨m, g⟩
  rw [actL_of, actL_of, actL_of, M.mul_assoc]

/-- Coinvariant projection `FreeAb (M × G) → FreeAb G`, `(w, g) ↦ g`. -/
private def coinv {M : MonData} {G : Type} {decG : DecidableEq G} :
    FreeAb (M.carrier × G) (prodDecEq M.decEq decG) → FreeAb G decG :=
  freeAbExtend (fun p => freeAbOf (dec := decG) p.2)

private theorem coinv_of {M : MonData} {G : Type} {decG : DecidableEq G} (w : M.carrier) (g : G) :
    coinv (M := M) (decG := decG) (freeAbOf (w, g)) = freeAbOf g :=
  freeAbExtend_of _ _

private theorem coinv_add {M : MonData} {G : Type} {decG : DecidableEq G} (u v) :
    coinv (M := M) (decG := decG) (freeAbAdd u v) = freeAbAdd (coinv u) (coinv v) :=
  freeAbExtend_add _ u v

private theorem coinv_smul {M : MonData} {G : Type} {decG : DecidableEq G} (k : Int) (u) :
    coinv (M := M) (decG := decG) (freeAbSmul k u) = freeAbSmul k (coinv u) :=
  freeAbExtend_smul _ k u

private theorem coinv_sub {M : MonData} {G : Type} {decG : DecidableEq G} (u v) :
    coinv (M := M) (decG := decG) (freeAbSub u v) = freeAbSub (coinv u) (coinv v) :=
  freeAbLinear_sub coinv coinv_add coinv_smul u v

private theorem coinv_actL {M : MonData} {G : Type} {decG : DecidableEq G} (w : M.carrier) (u) :
    coinv (M := M) (decG := decG) (actL w u) = coinv u := by
  refine freeAbLinear_eq (fun x => coinv (actL w x)) coinv
    (fun a b => by rw [actL_add, coinv_add]) (fun k a => by rw [actL_smul, coinv_smul])
    coinv_add coinv_smul ?_ u
  intro ⟨m, g⟩
  rw [actL_of, coinv_of, coinv_of]

/-- An augmented free left `ℤ[M]`-resolution of `ℤ` with an explicit `ℤ`-linear contracting homotopy. -/
private structure FreeMonRes (M : MonData) where
  gen : Nat → Type
  decGen : ∀ n, DecidableEq (gen n)
  d : ∀ n, FreeAb (M.carrier × gen (n + 1)) (prodDecEq M.decEq (decGen (n + 1))) →
           FreeAb (M.carrier × gen n) (prodDecEq M.decEq (decGen n))
  d_add : ∀ n u v, d n (freeAbAdd u v) = freeAbAdd (d n u) (d n v)
  d_smul : ∀ n k u, d n (freeAbSmul k u) = freeAbSmul k (d n u)
  d_actL : ∀ n w u, d n (actL w u) = actL w (d n u)
  d_sq : ∀ n u, d n (d (n + 1) u) = freeAbZero
  eps : FreeAb (M.carrier × gen 0) (prodDecEq M.decEq (decGen 0)) → Int
  eps_add : ∀ u v, eps (freeAbAdd u v) = eps u + eps v
  eps_smul : ∀ k u, eps (freeAbSmul k u) = k * eps u
  eps_actL : ∀ w u, eps (actL w u) = eps u
  eps_d : ∀ u, eps (d 0 u) = 0
  sNeg : FreeAb (M.carrier × gen 0) (prodDecEq M.decEq (decGen 0))
  eps_sNeg : eps sNeg = 1
  s : ∀ n, FreeAb (M.carrier × gen n) (prodDecEq M.decEq (decGen n)) →
           FreeAb (M.carrier × gen (n + 1)) (prodDecEq M.decEq (decGen (n + 1)))
  s_add : ∀ n u v, s n (freeAbAdd u v) = freeAbAdd (s n u) (s n v)
  s_smul : ∀ n k u, s n (freeAbSmul k u) = freeAbSmul k (s n u)
  s_zero : ∀ u, d 0 (s 0 u) = freeAbSub u (freeAbSmul (eps u) sNeg)
  s_succ : ∀ n u, freeAbAdd (d (n + 1) (s (n + 1) u)) (s n (d n u)) = u

/-- Coinvariant chain complex `ℤ ⊗_{ℤ[M]} R_*` of a free left `ℤ[M]`-resolution `R`. -/
private def coinvCx {M : MonData} (R : FreeMonRes M) : FreeChainCx where
  basis := R.gen
  decBasis := R.decGen
  d := fun n => freeAbExtend (fun g => coinv (R.d n (freeAbOf (M.one, g))))
  d_add := fun n => freeAbExtend_add _
  d_smul := fun n => freeAbExtend_smul _
  d_sq := fun n u => by
    have hcomm : ∀ (m : Nat) (v), coinv (R.d m v) =
        freeAbExtend (fun g => coinv (R.d m (freeAbOf (M.one, g)))) (coinv v) := by
      intro m v
      refine freeAbLinear_eq (fun x => coinv (R.d m x)) (fun x => freeAbExtend _ (coinv x))
        (fun a b => by rw [R.d_add, coinv_add]) (fun k a => by rw [R.d_smul, coinv_smul])
        (fun a b => by rw [coinv_add, freeAbExtend_add]) (fun k a => by rw [coinv_smul, freeAbExtend_smul])
        ?_ v
      intro ⟨w, g⟩
      have hw : freeAbOf (dec := prodDecEq M.decEq (R.decGen (m + 1))) (w, g) = actL w (freeAbOf (M.one, g)) := by
        rw [actL_of, M.mul_one]
      rw [hw, R.d_actL, coinv_actL, coinv_actL, coinv_of, freeAbExtend_of]
    refine freeAbLinear_eq
      (fun x => freeAbExtend (fun g => coinv (R.d n (freeAbOf (M.one, g))))
                  (freeAbExtend (fun g => coinv (R.d (n + 1) (freeAbOf (M.one, g)))) x))
      (fun _ => freeAbZero)
      (fun a b => by rw [freeAbExtend_add, freeAbExtend_add])
      (fun k a => by rw [freeAbExtend_smul, freeAbExtend_smul])
      (fun _ _ => (freeAbAdd_zero _).symm)
      (fun k _ => (freeAbSmul_zero k).symm)
      ?_ u
    intro g
    rw [freeAbExtend_of, ← hcomm n, R.d_sq]
    rfl

/-- `M`-equivariant chain map between two `FreeMonRes M`. -/
private structure ResMap {M : MonData} (R₁ R₂ : FreeMonRes M) where
  f : ∀ n, FreeAb (M.carrier × R₁.gen n) (prodDecEq M.decEq (R₁.decGen n)) →
           FreeAb (M.carrier × R₂.gen n) (prodDecEq M.decEq (R₂.decGen n))
  f_add : ∀ n u v, f n (freeAbAdd u v) = freeAbAdd (f n u) (f n v)
  f_smul : ∀ n k u, f n (freeAbSmul k u) = freeAbSmul k (f n u)
  f_actL : ∀ n w u, f n (actL w u) = actL w (f n u)
  comm : ∀ n u, R₂.d n (f (n + 1) u) = f n (R₁.d n u)
  eps_eq : ∀ u, R₂.eps (f 0 u) = R₁.eps u

/-- Extend a function on generators `(1, g)` `M`-equivariantly and `ℤ`-linearly. -/
private def equivarExtend {M : MonData} {G₁ G₂ : Type}
    {dec₁ : DecidableEq G₁} {dec₂ : DecidableEq G₂}
    (F : G₁ → FreeAb (M.carrier × G₂) (prodDecEq M.decEq dec₂)) :
    FreeAb (M.carrier × G₁) (prodDecEq M.decEq dec₁) →
    FreeAb (M.carrier × G₂) (prodDecEq M.decEq dec₂) :=
  freeAbExtend (fun p => actL p.1 (F p.2))

private theorem equivarExtend_of {M : MonData} {G₁ G₂ : Type}
    {dec₁ : DecidableEq G₁} {dec₂ : DecidableEq G₂}
    (F : G₁ → FreeAb (M.carrier × G₂) (prodDecEq M.decEq dec₂)) (w : M.carrier) (g : G₁) :
    equivarExtend (dec₁ := dec₁) F (freeAbOf (w, g)) = actL w (F g) :=
  freeAbExtend_of _ _

private theorem equivarExtend_one {M : MonData} {G₁ G₂ : Type}
    {dec₁ : DecidableEq G₁} {dec₂ : DecidableEq G₂}
    (F : G₁ → FreeAb (M.carrier × G₂) (prodDecEq M.decEq dec₂)) (g : G₁) :
    equivarExtend (dec₁ := dec₁) F (freeAbOf (M.one, g)) = F g := by
  rw [equivarExtend_of, actL_one]

private theorem equivarExtend_add {M : MonData} {G₁ G₂ : Type}
    {dec₁ : DecidableEq G₁} {dec₂ : DecidableEq G₂}
    (F : G₁ → FreeAb (M.carrier × G₂) (prodDecEq M.decEq dec₂)) (u v) :
    equivarExtend (dec₁ := dec₁) F (freeAbAdd u v) =
      freeAbAdd (equivarExtend F u) (equivarExtend F v) :=
  freeAbExtend_add _ u v

private theorem equivarExtend_smul {M : MonData} {G₁ G₂ : Type}
    {dec₁ : DecidableEq G₁} {dec₂ : DecidableEq G₂}
    (F : G₁ → FreeAb (M.carrier × G₂) (prodDecEq M.decEq dec₂)) (k : Int) (u) :
    equivarExtend (dec₁ := dec₁) F (freeAbSmul k u) = freeAbSmul k (equivarExtend F u) :=
  freeAbExtend_smul _ k u

private theorem equivarExtend_actL {M : MonData} {G₁ G₂ : Type}
    {dec₁ : DecidableEq G₁} {dec₂ : DecidableEq G₂}
    (F : G₁ → FreeAb (M.carrier × G₂) (prodDecEq M.decEq dec₂)) (w : M.carrier) (u) :
    equivarExtend (dec₁ := dec₁) F (actL w u) = actL w (equivarExtend F u) := by
  refine freeAbLinear_eq (fun x => equivarExtend F (actL w x)) (fun x => actL w (equivarExtend F x))
    (fun a b => by rw [actL_add, equivarExtend_add]) (fun k a => by rw [actL_smul, equivarExtend_smul])
    (fun a b => by rw [equivarExtend_add, actL_add]) (fun k a => by rw [equivarExtend_smul, actL_smul])
    ?_ u
  intro ⟨m, g⟩
  rw [actL_of, equivarExtend_of, equivarExtend_of, actL_mul]

/-- Comparison Theorem (Existence): canonical `M`-equivariant chain map `R₁ → R₂`. -/
private def liftResMapFun {M : MonData} (R₁ R₂ : FreeMonRes M) :
    ∀ n, FreeAb (M.carrier × R₁.gen n) (prodDecEq M.decEq (R₁.decGen n)) →
         FreeAb (M.carrier × R₂.gen n) (prodDecEq M.decEq (R₂.decGen n))
  | 0 => equivarExtend (fun g => freeAbSmul (R₁.eps (freeAbOf (M.one, g))) R₂.sNeg)
  | n + 1 => equivarExtend (fun g => R₂.s n (liftResMapFun R₁ R₂ n (R₁.d n (freeAbOf (M.one, g)))))

private def liftResMap {M : MonData} (R₁ R₂ : FreeMonRes M) : ResMap R₁ R₂ :=
  have hadd : ∀ n u v, liftResMapFun R₁ R₂ n (freeAbAdd u v) =
      freeAbAdd (liftResMapFun R₁ R₂ n u) (liftResMapFun R₁ R₂ n v) := by
    intro n; cases n <;> exact equivarExtend_add _
  have hsmul : ∀ n k u, liftResMapFun R₁ R₂ n (freeAbSmul k u) =
      freeAbSmul k (liftResMapFun R₁ R₂ n u) := by
    intro n; cases n <;> exact equivarExtend_smul _
  have hactL : ∀ n w u, liftResMapFun R₁ R₂ n (actL w u) = actL w (liftResMapFun R₁ R₂ n u) := by
    intro n; cases n <;> exact equivarExtend_actL _
  have heps : ∀ u, R₂.eps (liftResMapFun R₁ R₂ 0 u) = R₁.eps u := by
    intro u
    refine freeAb_ind (fun v => R₂.eps (liftResMapFun R₁ R₂ 0 v) = R₁.eps v) ?_ ?_ u
    · have h0 : liftResMapFun R₁ R₂ 0 freeAbZero = freeAbZero :=
        freeAbLinear_zero (liftResMapFun R₁ R₂ 0) (hsmul 0)
      rw [h0]
      have h1 : R₂.eps freeAbZero = 0 := by have := R₂.eps_smul 0 freeAbZero; simp at this; exact this
      have h2 : R₁.eps freeAbZero = 0 := by have := R₁.eps_smul 0 freeAbZero; simp at this; exact this
      exact h1.trans h2.symm
    · intro c ⟨w, g⟩ rest ih
      rw [hadd 0, hsmul 0, R₂.eps_add, R₂.eps_smul, R₁.eps_add, R₁.eps_smul, ih]
      congr 1
      show c * R₂.eps (equivarExtend _ (freeAbOf (w, g))) = c * R₁.eps (freeAbOf (w, g))
      rw [equivarExtend_of, R₂.eps_actL, R₂.eps_smul, R₂.eps_sNeg, Int.mul_one]
      have hw : freeAbOf (dec := prodDecEq M.decEq (R₁.decGen 0)) (w, g) = actL w (freeAbOf (M.one, g)) := by
        rw [actL_of, M.mul_one]
      rw [hw, R₁.eps_actL]
  have hcomm : ∀ n u, R₂.d n (liftResMapFun R₁ R₂ (n + 1) u) = liftResMapFun R₁ R₂ n (R₁.d n u) := by
    intro n
    induction n with
    | zero =>
        intro u
        revert u
        refine freeAbLinear_eq _ _
          ?_ ?_
          ?_ ?_ ?_
        · intro a b; rw [hadd 1, R₂.d_add]
        · intro k a; rw [hsmul 1, R₂.d_smul]
        · intro a b; rw [R₁.d_add, hadd 0]
        · intro k a; rw [R₁.d_smul, hsmul 0]
        intro ⟨w, g⟩
        show R₂.d 0 (equivarExtend _ (freeAbOf (w, g))) = liftResMapFun R₁ R₂ 0 (R₁.d 0 (freeAbOf (w, g)))
        rw [equivarExtend_of, R₂.d_actL, R₂.s_zero, heps, R₁.eps_d, freeAbZero_smul, freeAbSub_zero]
        have hw : freeAbOf (dec := prodDecEq M.decEq (R₁.decGen 1)) (w, g) = actL w (freeAbOf (M.one, g)) := by
          rw [actL_of, M.mul_one]
        rw [hw, R₁.d_actL, hactL 0]
    | succ n ih =>
        intro u
        revert u
        refine freeAbLinear_eq _ _
          ?_ ?_
          ?_ ?_ ?_
        · intro a b; rw [hadd (n + 2), R₂.d_add]
        · intro k a; rw [hsmul (n + 2), R₂.d_smul]
        · intro a b; rw [R₁.d_add, hadd (n + 1)]
        · intro k a; rw [R₁.d_smul, hsmul (n + 1)]
        intro ⟨w, g⟩
        show R₂.d (n + 1) (equivarExtend _ (freeAbOf (w, g))) = liftResMapFun R₁ R₂ (n + 1) (R₁.d (n + 1) (freeAbOf (w, g)))
        rw [equivarExtend_of, R₂.d_actL]
        have hs := R₂.s_succ n (liftResMapFun R₁ R₂ (n + 1) (R₁.d (n + 1) (freeAbOf (M.one, g))))
        rw [ih, R₁.d_sq, freeAbLinear_zero (liftResMapFun R₁ R₂ n) (hsmul n), freeAbLinear_zero (R₂.s n) (R₂.s_smul n), freeAbAdd_zero] at hs
        rw [hs]
        have hw : freeAbOf (dec := prodDecEq M.decEq (R₁.decGen (n + 2))) (w, g) = actL w (freeAbOf (M.one, g)) := by
          rw [actL_of, M.mul_one]
        rw [hw, R₁.d_actL, hactL (n + 1)]
  { f := liftResMapFun R₁ R₂, f_add := hadd, f_smul := hsmul, f_actL := hactL, comm := hcomm, eps_eq := heps }

/-- Coinvariant chain map induced by an `M`-equivariant `ResMap`. -/
private def coinvMap {M : MonData} {R₁ R₂ : FreeMonRes M} (F : ResMap R₁ R₂) :
    ChainMap (coinvCx R₁) (coinvCx R₂) where
  f := fun n => freeAbExtend (fun g => coinv (F.f n (freeAbOf (M.one, g))))
  f_add := fun n => freeAbExtend_add _
  f_smul := fun n => freeAbExtend_smul _
  comm := fun n u => by
    have hpush : ∀ (m : Nat) (v), coinv (F.f m v) =
        freeAbExtend (fun g => coinv (F.f m (freeAbOf (M.one, g)))) (coinv v) := by
      intro m v
      refine freeAbLinear_eq (fun x => coinv (F.f m x)) (fun x => freeAbExtend _ (coinv x))
        (fun a b => by rw [F.f_add, coinv_add]) (fun k a => by rw [F.f_smul, coinv_smul])
        (fun a b => by rw [coinv_add, freeAbExtend_add]) (fun k a => by rw [coinv_smul, freeAbExtend_smul]) ?_ v
      intro ⟨w, g⟩
      have hw : freeAbOf (dec := prodDecEq M.decEq (R₁.decGen m)) (w, g) = actL w (freeAbOf (M.one, g)) := by
        rw [actL_of, M.mul_one]
      rw [hw, F.f_actL, coinv_actL, coinv_actL, coinv_of, freeAbExtend_of]
    have hdpush : ∀ (v), coinv (R₂.d n v) =
        freeAbExtend (fun g => coinv (R₂.d n (freeAbOf (M.one, g)))) (coinv v) := by
      intro v
      refine freeAbLinear_eq (fun x => coinv (R₂.d n x)) (fun x => freeAbExtend _ (coinv x))
        (fun a b => by rw [R₂.d_add, coinv_add]) (fun k a => by rw [R₂.d_smul, coinv_smul])
        (fun a b => by rw [coinv_add, freeAbExtend_add]) (fun k a => by rw [coinv_smul, freeAbExtend_smul]) ?_ v
      intro ⟨w, g⟩
      have hw : freeAbOf (dec := prodDecEq M.decEq (R₂.decGen (n + 1))) (w, g) = actL w (freeAbOf (M.one, g)) := by
        rw [actL_of, M.mul_one]
      rw [hw, R₂.d_actL, coinv_actL, coinv_actL, coinv_of, freeAbExtend_of]
    revert u
    refine freeAbLinear_eq _ _
      ?_ ?_
      ?_ ?_ ?_
    · intro a b; rw [freeAbExtend_add, (coinvCx R₂).d_add]
    · intro k a; rw [freeAbExtend_smul, (coinvCx R₂).d_smul]
    · intro a b; rw [(coinvCx R₁).d_add, freeAbExtend_add]
    · intro k a; rw [(coinvCx R₁).d_smul, freeAbExtend_smul]
    intro g
    dsimp only [coinvCx] at *
    erw [freeAbExtend_of, freeAbExtend_of, ← hdpush, ← hpush]
    exact congrArg coinv (F.comm n _)

/-- Comparison Theorem (Uniqueness up to Equivariant Chain Homotopy) & Coinvariant Homotopy. -/
private def liftResHomFun {M : MonData} {R₁ R₂ : FreeMonRes M} (F G : ResMap R₁ R₂) :
    ∀ n, FreeAb (M.carrier × R₁.gen n) (prodDecEq M.decEq (R₁.decGen n)) →
         FreeAb (M.carrier × R₂.gen (n + 1)) (prodDecEq M.decEq (R₂.decGen (n + 1)))
  | 0 => equivarExtend (fun g => R₂.s 0 (freeAbSub (F.f 0 (freeAbOf (M.one, g))) (G.f 0 (freeAbOf (M.one, g)))))
  | n + 1 => equivarExtend (fun g =>
      R₂.s (n + 1) (freeAbSub
        (freeAbSub (F.f (n + 1) (freeAbOf (M.one, g))) (G.f (n + 1) (freeAbOf (M.one, g))))
        (liftResHomFun F G n (R₁.d n (freeAbOf (M.one, g))))))

private def coinvHom {M : MonData} {R₁ R₂ : FreeMonRes M} (F G : ResMap R₁ R₂) :
    ChainHomotopy (coinvMap F) (coinvMap G) :=
  have hadd : ∀ n u v, liftResHomFun F G n (freeAbAdd u v) =
      freeAbAdd (liftResHomFun F G n u) (liftResHomFun F G n v) := by
    intro n; cases n <;> exact equivarExtend_add _
  have hsmul : ∀ n k u, liftResHomFun F G n (freeAbSmul k u) =
      freeAbSmul k (liftResHomFun F G n u) := by
    intro n; cases n <;> exact equivarExtend_smul _
  have hactL : ∀ n w u, liftResHomFun F G n (actL w u) = actL w (liftResHomFun F G n u) := by
    intro n; cases n <;> exact equivarExtend_actL _
  have hhom0 : ∀ u, R₂.d 0 (liftResHomFun F G 0 u) = freeAbSub (F.f 0 u) (G.f 0 u) := by
    intro u
    revert u
    refine freeAbLinear_eq _ _
      ?_ ?_
      ?_
      ?_
      ?_
    · intro a b; rw [hadd 0, R₂.d_add]
    · intro k a; rw [hsmul 0, R₂.d_smul]
    · intro a b; rw [F.f_add, G.f_add]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_add]; omega
    · intro k a; rw [F.f_smul, G.f_smul]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_smul]; exact (Int.mul_sub _ _ _).symm
    intro ⟨w, g⟩
    show R₂.d 0 (equivarExtend _ (freeAbOf (w, g))) = freeAbSub (F.f 0 (freeAbOf (w, g))) (G.f 0 (freeAbOf (w, g)))
    rw [equivarExtend_of, R₂.d_actL, R₂.s_zero]
    have heps0 : R₂.eps (freeAbSub (F.f 0 (freeAbOf (M.one, g))) (G.f 0 (freeAbOf (M.one, g)))) = 0 := by
      rw [freeAbSub, freeAbNeg, R₂.eps_add, R₂.eps_smul, F.eps_eq, G.eps_eq]; omega
    rw [heps0, freeAbZero_smul, freeAbSub_zero, actL_sub]
    have hw : freeAbOf (dec := prodDecEq M.decEq (R₁.decGen 0)) (w, g) = actL w (freeAbOf (M.one, g)) := by
      rw [actL_of, M.mul_one]
    rw [hw, F.f_actL, G.f_actL]
  have hhomS : ∀ n u,
      freeAbAdd (R₂.d (n + 1) (liftResHomFun F G (n + 1) u)) (liftResHomFun F G n (R₁.d n u)) =
      freeAbSub (F.f (n + 1) u) (G.f (n + 1) u) := by
    intro n
    induction n with
    | zero =>
        intro u
        revert u
        refine freeAbLinear_eq _ _
          ?_
          ?_
          ?_
          ?_
          ?_
        · intro a b; rw [hadd (0 + 1), R₂.d_add (0 + 1), R₁.d_add 0, hadd 0]; apply freeAb_ext; intro x; simp only [freeAbCoeff_add]; omega
        · intro k a; rw [hsmul 1, R₂.d_smul, R₁.d_smul, hsmul 0, freeAbSmul_add]
        · intro a b; rw [F.f_add, G.f_add]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_add]; omega
        · intro k a; rw [F.f_smul, G.f_smul]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_smul]; exact (Int.mul_sub _ _ _).symm
        intro ⟨w, g⟩
        have hw : freeAbOf (dec := prodDecEq M.decEq (R₁.decGen 1)) (w, g) = actL w (freeAbOf (M.one, g)) := by
          rw [actL_of, M.mul_one]
        rw [hw, F.f_actL, G.f_actL, R₁.d_actL, hactL 0, hactL 1, R₂.d_actL, ← actL_add, ← actL_sub]
        congr 1
        show freeAbAdd (R₂.d 1 (equivarExtend _ (freeAbOf (M.one, g)))) (liftResHomFun F G 0 (R₁.d 0 (freeAbOf (M.one, g)))) = _
        rw [equivarExtend_one]
        let z := freeAbSub (freeAbSub (F.f 1 (freeAbOf (M.one, g))) (G.f 1 (freeAbOf (M.one, g))))
                   (liftResHomFun F G 0 (R₁.d 0 (freeAbOf (M.one, g))))
        have hdz : R₂.d 0 z = freeAbZero := by
          dsimp only [z]
          rw [freeAbLinear_sub (R₂.d 0) (R₂.d_add 0) (R₂.d_smul 0),
              freeAbLinear_sub (R₂.d 0) (R₂.d_add 0) (R₂.d_smul 0),
              F.comm, G.comm, hhom0, freeAbSub_self]
        have hs := R₂.s_succ 0 z
        rw [hdz, freeAbLinear_zero (R₂.s 0) (R₂.s_smul 0), freeAbAdd_zero] at hs
        rw [hs]
        exact freeAbSub_add_cancel _ _
    | succ n ih =>
        intro u
        revert u
        refine freeAbLinear_eq _ _
          ?_
          ?_
          ?_
          ?_
          ?_
        · intro a b; rw [hadd (n + 1 + 1), R₂.d_add (n + 1 + 1), R₁.d_add (n + 1), hadd (n + 1)]; exact freeAbAdd_four_comm _ _ _ _
        · intro k a; rw [hsmul (n + 2), R₂.d_smul, R₁.d_smul, hsmul (n + 1), freeAbSmul_add]
        · intro a b; rw [F.f_add, G.f_add]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_add]; omega
        · intro k a; rw [F.f_smul, G.f_smul]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_smul]; exact (Int.mul_sub _ _ _).symm
        intro ⟨w, g⟩
        have hw : freeAbOf (dec := prodDecEq M.decEq (R₁.decGen (n + 2))) (w, g) = actL w (freeAbOf (M.one, g)) := by
          rw [actL_of, M.mul_one]
        rw [hw, F.f_actL, G.f_actL, R₁.d_actL, hactL (n + 1), hactL (n + 2), R₂.d_actL, ← actL_add, ← actL_sub]
        congr 1
        show freeAbAdd (R₂.d (n + 2) (equivarExtend _ (freeAbOf (M.one, g)))) (liftResHomFun F G (n + 1) (R₁.d (n + 1) (freeAbOf (M.one, g)))) = _
        rw [equivarExtend_one]
        let z := freeAbSub (freeAbSub (F.f (n + 2) (freeAbOf (M.one, g))) (G.f (n + 2) (freeAbOf (M.one, g))))
                   (liftResHomFun F G (n + 1) (R₁.d (n + 1) (freeAbOf (M.one, g))))
        have hdz : R₂.d (n + 1) z = freeAbZero := by
          dsimp only [z]
          rw [freeAbLinear_sub (R₂.d (n + 1)) (R₂.d_add (n + 1)) (R₂.d_smul (n + 1)),
              freeAbLinear_sub (R₂.d (n + 1)) (R₂.d_add (n + 1)) (R₂.d_smul (n + 1)),
              F.comm, G.comm]
          have hprev := ih (R₁.d (n + 1) (freeAbOf (M.one, g)))
          rw [R₁.d_sq, freeAbLinear_zero (liftResHomFun F G n) (hsmul n), freeAbAdd_zero] at hprev
          rw [hprev, freeAbSub_self]
        have hs := R₂.s_succ (n + 1) z
        rw [hdz, freeAbLinear_zero (R₂.s (n + 1)) (R₂.s_smul (n + 1)), freeAbAdd_zero] at hs
        rw [hs]
        exact freeAbSub_add_cancel _ _
  have hpush_h : ∀ (m : Nat) (v), coinv (liftResHomFun F G m v) =
      freeAbExtend (fun g => coinv (liftResHomFun F G m (freeAbOf (M.one, g)))) (coinv v) := by
    intro m v
    refine freeAbLinear_eq (fun x => coinv (liftResHomFun F G m x)) (fun x => freeAbExtend _ (coinv x))
      (fun a b => by rw [hadd m, coinv_add]) (fun k a => by rw [hsmul m, coinv_smul])
      (fun a b => by rw [coinv_add, freeAbExtend_add]) (fun k a => by rw [coinv_smul, freeAbExtend_smul]) ?_ v
    intro ⟨w, g⟩
    have hw : freeAbOf (dec := prodDecEq M.decEq (R₁.decGen m)) (w, g) = actL w (freeAbOf (M.one, g)) := by
      rw [actL_of, M.mul_one]
    rw [hw, hactL m, coinv_actL, coinv_actL, coinv_of, freeAbExtend_of]
  have hdpush : ∀ (m : Nat) (v), coinv (R₂.d m v) =
      freeAbExtend (fun g => coinv (R₂.d m (freeAbOf (M.one, g)))) (coinv v) := by
    intro m v
    refine freeAbLinear_eq (fun x => coinv (R₂.d m x)) (fun x => freeAbExtend _ (coinv x))
      (fun a b => by rw [R₂.d_add, coinv_add]) (fun k a => by rw [R₂.d_smul, coinv_smul])
      (fun a b => by rw [coinv_add, freeAbExtend_add]) (fun k a => by rw [coinv_smul, freeAbExtend_smul]) ?_ v
    intro ⟨w, g⟩
    have hw : freeAbOf (dec := prodDecEq M.decEq (R₂.decGen (m + 1))) (w, g) = actL w (freeAbOf (M.one, g)) := by
      rw [actL_of, M.mul_one]
    rw [hw, R₂.d_actL, coinv_actL, coinv_actL, coinv_of, freeAbExtend_of]
  { h := fun n => freeAbExtend (fun g => coinv (liftResHomFun F G n (freeAbOf (M.one, g))))
    h_add := fun n => freeAbExtend_add _
    h_smul := fun n => freeAbExtend_smul _
    hom_zero := fun u => by
      revert u
      refine freeAbLinear_eq _ _
        ?_ ?_
        ?_
        ?_
        ?_
      · intro a b; rw [freeAbExtend_add, (coinvCx R₂).d_add]
      · intro k a; rw [freeAbExtend_smul, (coinvCx R₂).d_smul]
      · intro a b; rw [(coinvMap F).f_add, (coinvMap G).f_add]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_add]; omega
      · intro k a; rw [(coinvMap F).f_smul, (coinvMap G).f_smul]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_smul]; exact (Int.mul_sub _ _ _).symm
      intro g
      dsimp only [coinvCx, coinvMap] at *
      erw [freeAbExtend_of, freeAbExtend_of, freeAbExtend_of, ← hdpush 0, hhom0, coinv_sub]
      rfl
    hom_succ := fun n u => by
      revert u
      refine freeAbLinear_eq _ _
        ?_
        ?_
        ?_
        ?_
        ?_
      · intro a b; rw [freeAbExtend_add, (coinvCx R₂).d_add, (coinvCx R₁).d_add, freeAbExtend_add]; apply freeAb_ext; intro x; simp only [freeAbCoeff_add]; omega
      · intro k a; rw [freeAbExtend_smul, (coinvCx R₂).d_smul, (coinvCx R₁).d_smul, freeAbExtend_smul, freeAbSmul_add]
      · intro a b; rw [(coinvMap F).f_add, (coinvMap G).f_add]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_add]; omega
      · intro k a; rw [(coinvMap F).f_smul, (coinvMap G).f_smul]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_smul]; exact (Int.mul_sub _ _ _).symm
      intro g
      dsimp only [coinvCx, coinvMap] at *
      erw [freeAbExtend_of, freeAbExtend_of, freeAbExtend_of, freeAbExtend_of, ← hdpush (n + 1), ← hpush_h n, ← coinv_add, hhomS n, coinv_sub] }

private def resMapId {M : MonData} (R : FreeMonRes M) : ResMap R R where
  f := fun _ u => u
  f_add := fun _ _ _ => rfl
  f_smul := fun _ _ _ => rfl
  f_actL := fun _ _ _ => rfl
  comm := fun _ _ => rfl
  eps_eq := fun _ => rfl

private def resMapComp {M : MonData} {R₁ R₂ R₃ : FreeMonRes M}
    (G : ResMap R₂ R₃) (F : ResMap R₁ R₂) : ResMap R₁ R₃ where
  f := fun n u => G.f n (F.f n u)
  f_add := fun n u v => by rw [F.f_add, G.f_add]
  f_smul := fun n k u => by rw [F.f_smul, G.f_smul]
  f_actL := fun n w u => by rw [F.f_actL, G.f_actL]
  comm := fun n u => by rw [G.comm, F.comm]
  eps_eq := fun u => by rw [G.eps_eq, F.eps_eq]

private theorem coinvMap_id {M : MonData} (R : FreeMonRes M) :
    coinvMap (resMapId R) = chainMapId (coinvCx R) := by
  cases h : coinvMap (resMapId R) with
  | mk f _ _ _ =>
      have hf : f = (chainMapId (coinvCx R)).f := by
        funext n u
        have h0 := congrArg ChainMap.f h
        have h1 : f n u = freeAbExtend (fun g => coinv (freeAbOf (dec := prodDecEq M.decEq (R.decGen n)) (M.one, g))) u :=
          congrFun (congrFun h0.symm n) u
        rw [h1]
        clear h1
        revert u
        refine freeAbLinear_eq _ (fun x => x) (freeAbExtend_add _) (freeAbExtend_smul _)
          (fun _ _ => rfl) (fun _ _ => rfl) ?_
        intro g; dsimp only [coinvCx] at *; erw [freeAbExtend_of]; exact coinv_of _ _
      cases h1 : chainMapId (coinvCx R)
      simp only [ChainMap.mk.injEq]
      rw [hf, h1]

private theorem coinvMap_comp {M : MonData} {R₁ R₂ R₃ : FreeMonRes M}
    (G : ResMap R₂ R₃) (F : ResMap R₁ R₂) :
    coinvMap (resMapComp G F) = chainMapComp (coinvMap G) (coinvMap F) := by
  have hf : (coinvMap (resMapComp G F)).f = (chainMapComp (coinvMap G) (coinvMap F)).f := by
    funext n u
    have hpush : ∀ v, coinv (G.f n v) =
        freeAbExtend (fun g => coinv (G.f n (freeAbOf (M.one, g)))) (coinv v) := by
      intro v
      refine freeAbLinear_eq (fun x => coinv (G.f n x)) (fun x => freeAbExtend _ (coinv x))
        (fun a b => by rw [G.f_add, coinv_add]) (fun k a => by rw [G.f_smul, coinv_smul])
        (fun a b => by rw [coinv_add, freeAbExtend_add]) (fun k a => by rw [coinv_smul, freeAbExtend_smul]) ?_ v
      intro ⟨w, g⟩
      have hw : freeAbOf (dec := prodDecEq M.decEq (R₂.decGen n)) (w, g) = actL w (freeAbOf (M.one, g)) := by
        rw [actL_of, M.mul_one]
      rw [hw, G.f_actL, coinv_actL, coinv_actL, coinv_of, freeAbExtend_of]
    dsimp only [coinvMap, chainMapComp]
    revert u
    refine freeAbLinear_eq _ _
      (freeAbExtend_add _) (freeAbExtend_smul _)
      ?_ ?_ ?_
    · intro a b; rw [freeAbExtend_add, freeAbExtend_add]
    · intro k a; rw [freeAbExtend_smul, freeAbExtend_smul]
    intro g
    dsimp only [coinvCx] at *
    erw [freeAbExtend_of, freeAbExtend_of, ← hpush]
    rfl
  cases h1 : coinvMap (resMapComp G F)
  cases h2 : chainMapComp (coinvMap G) (coinvMap F)
  simp only [ChainMap.mk.injEq]
  rw [h1, h2] at hf
  exact hf

/-- Main Comparison Theorem: any two augmented free left `ℤ[M]`-resolutions have chain homotopy equivalent coinvariants. -/
private theorem freeMonRes_coinv_equiv {M : MonData} (R₁ R₂ : FreeMonRes M) :
    ChainHomotopyEquiv (coinvCx R₁) (coinvCx R₂) := by
  let Φ := liftResMap R₁ R₂
  let Ψ := liftResMap R₂ R₁
  refine ⟨coinvMap Φ, coinvMap Ψ, ?_, ?_⟩
  · have h := coinvHom (resMapComp Ψ Φ) (resMapId R₁)
    rw [coinvMap_comp, coinvMap_id] at h
    exact ⟨h⟩
  · have h := coinvHom (resMapComp Φ Ψ) (resMapId R₂)
    rw [coinvMap_comp, coinvMap_id] at h
    exact ⟨h⟩

/-! ## Section 7: Bar Resolution, Amalgamated Resolution, Suspension Resolution & Part 4 -/

private def freeAbAug {α : Type} {dec : DecidableEq α} (u : FreeAb α dec) : Int :=
  freeAbCoeff (freeAbExtend (decβ := inferInstanceAs (DecidableEq Unit)) (fun _ => freeAbOf ()) u) ()

private theorem freeAbAug_of {α : Type} {dec : DecidableEq α} (a : α) :
    freeAbAug (dec := dec) (freeAbOf a) = 1 := by
  unfold freeAbAug
  rw [freeAbExtend_of, freeAbCoeff_of]
  rfl

private theorem freeAbAug_add {α : Type} {dec : DecidableEq α} (u v : FreeAb α dec) :
    freeAbAug (freeAbAdd u v) = freeAbAug u + freeAbAug v := by
  unfold freeAbAug
  rw [freeAbExtend_add, freeAbCoeff_add]

private theorem freeAbAug_smul {α : Type} {dec : DecidableEq α} (k : Int) (u : FreeAb α dec) :
    freeAbAug (freeAbSmul k u) = k * freeAbAug u := by
  unfold freeAbAug
  rw [freeAbExtend_smul, freeAbCoeff_smul]

private theorem freeAbAug_actL {M : MonData} {G : Type} {decG : DecidableEq G} (w : M.carrier) (u) :
    freeAbAug (actL (M := M) (decG := decG) w u) = freeAbAug u := by
  unfold freeAbAug
  congr 1
  refine freeAbLinear_eq
    (fun x => freeAbExtend (decβ := inferInstanceAs (DecidableEq Unit)) (fun _ => freeAbOf ()) (actL w x))
    (freeAbExtend (decβ := inferInstanceAs (DecidableEq Unit)) (fun _ => freeAbOf ()))
    (fun a b => by rw [actL_add, freeAbExtend_add]) (fun k a => by rw [actL_smul, freeAbExtend_smul])
    (freeAbExtend_add _) (freeAbExtend_smul _) ?_ u
  intro ⟨m, g⟩
  rw [actL_of, freeAbExtend_of, freeAbExtend_of]

private def barCons {M : MonData} {n : Nat} (x : { m : M.carrier // m ≠ M.one }) (t : BarTuple M n) :
    BarTuple M (n + 1) :=
  fun i => if h : i.val = 0 then x else t ⟨i.val - 1, by omega⟩

private theorem barFaceDrop0_barCons {M : MonData} {n : Nat}
    (x : { m : M.carrier // m ≠ M.one }) (t : BarTuple M n) :
    barFaceDrop0 (barCons x t) = t := by
  funext i
  simp [barFaceDrop0, barCons]

private theorem barCons_drop0 {M : MonData} {n : Nat} (t : BarTuple M (n + 1)) :
    barCons (t ⟨0, Nat.zero_lt_succ n⟩) (barFaceDrop0 t) = t := by
  funext i
  unfold barCons barFaceDrop0
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceDIte]
    congr 1; exact Fin.ext h0.symm
  · simp only [h0, ↓reduceDIte]
    congr 1; apply Fin.ext; simp; omega

private theorem barFaceDropLast_barCons {M : MonData} {n : Nat}
    (x : { m : M.carrier // m ≠ M.one }) (t : BarTuple M (n + 1)) :
    barFaceDropLast (barCons x t) = barCons x (barFaceDropLast t) := by
  funext i
  unfold barFaceDropLast barCons
  by_cases h0 : i.val = 0
  · have h0' : i.castSucc.val = 0 := by simp [h0]
    simp only [h0, h0', ↓reduceDIte]
  · have h0' : ¬(i.castSucc.val = 0) := by simp [h0]
    simp only [h0, h0', ↓reduceDIte]
    rfl

private theorem barFaceMul_barCons_zero {M : MonData} {n : Nat}
    (x : { m : M.carrier // m ≠ M.one }) (t : BarTuple M (n + 1)) :
    barFaceMul ⟨0, Nat.zero_lt_succ n⟩ (barCons x t) =
      match M.decEq (M.mul x.1 (t ⟨0, Nat.zero_lt_succ n⟩).1) M.one with
      | isTrue _ => none
      | isFalse hne => some (barCons ⟨M.mul x.1 (t ⟨0, Nat.zero_lt_succ n⟩).1, hne⟩ (barFaceDrop0 t)) := by
  unfold barFaceMul; dsimp only
  have h0 : (barCons x t (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).castSucc).1 = x.1 := by simp [barCons]
  have h1 : (barCons x t (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).succ).1 = (t ⟨0, Nat.zero_lt_succ n⟩).1 := by simp [barCons]
  rw [h0, h1]
  cases M.decEq (M.mul x.1 (t ⟨0, Nat.zero_lt_succ n⟩).1) M.one with
  | isTrue _ => rfl
  | isFalse hne =>
      dsimp only
      congr 1; funext j
      unfold barCons barFaceDrop0
      by_cases hj : j.val = 0
      · simp only [hj, Nat.not_lt_zero, ↓reduceIte, ↓reduceDIte]
      · simp only [hj, Nat.not_lt_zero, ↓reduceIte, ↓reduceDIte]
        have hjs : ¬(j.succ.val = 0) := by simp
        simp only [hjs, ↓reduceDIte]
        congr 1; apply Fin.ext; simp; omega

private theorem barFaceMul_barCons_succ {M : MonData} {n : Nat} (i : Fin n)
    (x : { m : M.carrier // m ≠ M.one }) (t : BarTuple M (n + 1)) :
    barFaceMul i.succ (barCons x t) =
      match barFaceMul i t with
      | none => none
      | some t' => some (barCons x t') := by
  unfold barFaceMul; dsimp only
  have h1 : (barCons x t i.succ.castSucc).1 = (t i.castSucc).1 := by
    simp [barCons]; rfl
  have h2 : (barCons x t i.succ.succ).1 = (t i.succ).1 := by
    simp [barCons]; rfl
  rw [h1, h2]
  cases M.decEq (M.mul (t i.castSucc).1 (t i.succ).1) M.one with
  | isTrue _ => rfl
  | isFalse hne =>
      dsimp only
      congr 1; funext j
      unfold barCons
      by_cases hj0 : j.val = 0
      · have hlt : j.val < i.succ.val := by simp [hj0]
        have hjc0 : j.castSucc.val = 0 := by simp [hj0]
        simp only [hj0, hjc0, ↓reduceDIte]; rfl
      · simp only [hj0, ↓reduceDIte]
        by_cases hlt : j.val - 1 < i.val
        · have hlt' : j.val < i.succ.val := by simp; omega
          have hjc0 : ¬(j.castSucc.val = 0) := by simp [hj0]
          simp only [hlt, hlt', hjc0, ↓reduceIte, ↓reduceDIte]; rfl
        · by_cases heq : j.val - 1 = i.val
          · have heq' : j.val = i.succ.val := by simp; omega
            have hji : j = i.succ := Fin.ext heq'
            subst hji
            have heq1 : i.succ.val - 1 = i.val := by simp
            simp only [heq1, Nat.lt_irrefl, ↓reduceIte]
          · have hlt' : ¬(j.val < i.succ.val) := by simp; omega
            have heq' : ¬(j.val = i.succ.val) := by simp; omega
            have hjs0 : ¬(j.succ.val = 0) := by simp
            simp only [hlt, heq, hlt', heq', hjs0, ↓reduceIte, ↓reduceDIte]
            congr 1; apply Fin.ext; simp; omega

/-! ### Equivariant Bar Resolution `barRes M` -/

private def uBarResFace (M : MonData) {n : Nat} (i : Fin (n + 2))
    (p : M.carrier × UBarTuple M (n + 1)) : M.carrier × UBarTuple M n :=
  if i.val = 0 then (M.mul p.1 (p.2 ⟨0, Nat.zero_lt_succ n⟩), uBarFace M i p.2)
  else (p.1, uBarFace M i p.2)

private theorem uBarResFace_comm (M : MonData) {n : Nat}
    (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val)
    (p : M.carrier × UBarTuple M (n + 2)) :
    uBarResFace M i (uBarResFace M j p) =
      uBarResFace M ⟨j.val - 1, by omega⟩ (uBarResFace M i.castSucc p) := by
  apply Prod.ext
  · unfold uBarResFace
    have hj0 : ¬(j.val = 0) := by omega
    by_cases hi0 : i.val = 0
    · have hi0' : i.castSucc.val = 0 := by simp [hi0]
      simp only [hi0, hi0', hj0, ↓reduceIte]
      by_cases hj1 : j.val = 1
      · have hj1' : j.val - 1 = 0 := by omega
        simp only [hj1', ↓reduceIte]
        have h1 : uBarFace M j p.2 ⟨0, Nat.zero_lt_succ n⟩ = M.mul (p.2 ⟨0, Nat.zero_lt_succ (n + 1)⟩) (p.2 ⟨1, by omega⟩) := by
          rw [uBarFace_eq M j ⟨0, Nat.zero_lt_succ n⟩ (by simp; omega)]; rfl
        have h2 : uBarFace M i.castSucc p.2 ⟨0, Nat.zero_lt_succ n⟩ = p.2 ⟨1, by omega⟩ := by
          rw [uBarFace_zero M i.castSucc hi0']; rfl
        rw [h1, h2, M.mul_assoc]
      · have hj1' : ¬(j.val - 1 = 0) := by omega
        simp only [hj1', ↓reduceIte]
        congr 1
        rw [uBarFace_lt M j ⟨0, Nat.zero_lt_succ n⟩ (by simp; omega)]; rfl
    · have hi0' : ¬(i.castSucc.val = 0) := by simp [hi0]
      have hj1' : ¬(j.val - 1 = 0) := by omega
      simp only [hi0, hi0', hj0, hj1', ↓reduceIte]
  · have h2 : ∀ (m : Nat) (k : Fin (m + 2)) (q : M.carrier × UBarTuple M (m + 1)),
        (uBarResFace M k q).2 = uBarFace M k q.2 := by
      intro m k q; unfold uBarResFace; split <;> rfl
    rw [h2, h2, h2, h2]
    exact uBarFace_comm M i j hij p.2

private def uBarResDiffBasis (M : MonData) (n : Nat) (p : M.carrier × UBarTuple M (n + 1)) :
    FreeAb (M.carrier × UBarTuple M n) (prodDecEq M.decEq (uBarTupleDecEq M n)) :=
  sumFinFreeAb (n + 2) (fun i =>
    freeAbSmul (altSign i.val) (freeAbOf (dec := prodDecEq M.decEq (uBarTupleDecEq M n)) (uBarResFace M i p)))

private theorem uBarResDiff_sq_basis (M : MonData) (n : Nat) (p : M.carrier × UBarTuple M (n + 2)) :
    freeAbExtend (uBarResDiffBasis M n) (uBarResDiffBasis M (n + 1) p) = freeAbZero := by
  change freeAbExtend (uBarResDiffBasis M n) (sumFinFreeAb (n + 3) (fun i => freeAbSmul (altSign i.val) (freeAbOf (dec := prodDecEq M.decEq (uBarTupleDecEq M (n + 1))) (uBarResFace M i p)))) = freeAbZero
  rw [sumFinFreeAb_map _ (freeAbExtend_add _) (freeAbExtend_smul _)]
  have hstep : ∀ (j : Fin (n + 3)),
      freeAbExtend (decα := prodDecEq M.decEq (uBarTupleDecEq M (n + 1))) (uBarResDiffBasis M n) (freeAbSmul (altSign j.val) (freeAbOf (uBarResFace M j p))) =
      sumFinFreeAb (n + 2) (fun i =>
        freeAbSmul (altSign (i.val + j.val)) (freeAbOf (dec := prodDecEq M.decEq (uBarTupleDecEq M n)) (uBarResFace M i (uBarResFace M j p)))) := by
    intro j
    rw [freeAbExtend_smul, freeAbExtend_of, uBarResDiffBasis, ← sumFinFreeAb_smul]
    apply sumFinFreeAb_congr; intro i
    rw [freeAbSmul_smul, Int.mul_comm, ← altSign_add]
  rw [sumFinFreeAb_congr _ _ _ hstep]
  let F : Fin (n + 3) → Fin (n + 2) → FreeAb (M.carrier × UBarTuple M n) (prodDecEq M.decEq (uBarTupleDecEq M n)) :=
    fun j i => freeAbSmul (altSign (i.val + j.val)) (freeAbOf (dec := prodDecEq M.decEq (uBarTupleDecEq M n)) (uBarResFace M i (uBarResFace M j p)))
  have hsplit : ∀ (j : Fin (n + 3)),
      sumFinFreeAb (n + 2) (F j) =
      freeAbAdd
        (sumFinFreeAb (n + 2) (fun i => if i.val < j.val then F j i else freeAbZero))
        (sumFinFreeAb (n + 2) (fun i => if i.val < j.val then freeAbZero else F j i)) := by
    intro j; rw [← sumFinFreeAb_add]; apply sumFinFreeAb_congr; intro i
    by_cases h : i.val < j.val <;> simp [h, freeAbAdd_zero, freeAbZero_add]
  rw [sumFinFreeAb_congr _ _ _ hsplit, sumFinFreeAb_add]
  have hswap : ∀ {α : Type} {dec : DecidableEq α} (a b : Nat) (g : Fin a → Fin b → FreeAb α dec),
      sumFinFreeAb a (fun j => sumFinFreeAb b (fun i => g j i)) =
      sumFinFreeAb b (fun i => sumFinFreeAb a (fun j => g j i)) := by
    intro α dec a b g
    induction a with
    | zero => exact (sumFinFreeAb_zero b).symm
    | succ a ih => simp only [sumFinFreeAb]; rw [ih, ← sumFinFreeAb_add]
  rw [hswap (n + 3) (n + 2)]
  have hcancel : ∀ (i : Fin (n + 2)),
      sumFinFreeAb (n + 3) (fun j => if i.val < j.val then F j i else freeAbZero) =
      freeAbNeg (sumFinFreeAb (n + 2) (fun k => if k.val < i.val then freeAbZero else F i.castSucc k)) := by
    intro i
    rw [sumFinFreeAb_succ_zero (n + 2)]
    have h0 : ¬(i.val < (⟨0, Nat.zero_lt_succ (n + 2)⟩ : Fin (n + 3)).val) := by simp
    simp only [h0, ↓reduceIte, freeAbZero_add, freeAbNeg, ← sumFinFreeAb_smul]
    apply sumFinFreeAb_congr; intro k
    by_cases hki : k.val < i.val
    · have h1 : ¬(i.val < k.succ.val) := by simp; omega
      simp only [hki, h1, ↓reduceIte, freeAbSmul_zero]
    · have h1 : i.val < k.succ.val := by simp; omega
      simp only [hki, h1, ↓reduceIte]
      dsimp only [F]
      have hcomm := uBarResFace_comm M i k.succ h1 p
      have hk_eq : (⟨k.succ.val - 1, by omega⟩ : Fin (n + 2)) = k := Fin.ext (by simp)
      rw [hk_eq] at hcomm
      rw [hcomm, freeAbSmul_smul]
      have hsign : altSign (i.val + k.succ.val) = -1 * altSign (k.val + i.castSucc.val) := by
        have : i.val + k.succ.val = (k.val + i.castSucc.val) + 1 := by simp; omega
        rw [this, altSign_succ]; omega
      rw [hsign]
  rw [sumFinFreeAb_congr _ _ _ hcancel]
  have hlast : sumFinFreeAb (n + 3) (fun j => sumFinFreeAb (n + 2) (fun k => if k.val < j.val then freeAbZero else F j k)) =
      sumFinFreeAb (n + 2) (fun i => sumFinFreeAb (n + 2) (fun k => if k.val < i.val then freeAbZero else F i.castSucc k)) := by
    change freeAbAdd
      (sumFinFreeAb (n + 2) (fun i => sumFinFreeAb (n + 2) (fun k => if k.val < i.castSucc.val then freeAbZero else F i.castSucc k)))
      (sumFinFreeAb (n + 2) (fun k => if k.val < (Fin.last (n + 2)).val then freeAbZero else F (Fin.last (n + 2)) k)) = _
    have hfin : sumFinFreeAb (n + 2) (fun k => if k.val < (Fin.last (n + 2)).val then freeAbZero else F (Fin.last (n + 2)) k) = freeAbZero := by
      rw [sumFinFreeAb_congr (n + 2) _ (fun _ => freeAbZero) (fun k => by
        have : k.val < (Fin.last (n + 2)).val := by simp
        simp)]
      exact sumFinFreeAb_zero (n + 2)
    rw [hfin, freeAbAdd_zero]; rfl
  rw [hlast]
  have hneg_sum : sumFinFreeAb (n + 2) (fun i => freeAbNeg (sumFinFreeAb (n + 2) (fun k => if k.val < i.val then freeAbZero else F i.castSucc k))) =
      freeAbNeg (sumFinFreeAb (n + 2) (fun i => sumFinFreeAb (n + 2) (fun k => if k.val < i.val then freeAbZero else F i.castSucc k))) :=
    sumFinFreeAb_smul (-1) (n + 2) _
  rw [hneg_sum, freeAbAdd_comm]
  exact freeAbSub_self _

private def projNormResBasis (M : MonData) (n : Nat) (p : M.carrier × UBarTuple M n) :
    FreeAb (M.carrier × BarTuple M n) (prodDecEq M.decEq (barTupleDecEq M n)) :=
  match checkNonDeg M p.2 with
  | isTrue hall => freeAbOf (dec := prodDecEq M.decEq (barTupleDecEq M n)) (p.1, fun i => ⟨p.2 i, hall i⟩)
  | isFalse _ => freeAbZero

private def barResDiffBasis (M : MonData) (n : Nat) (p : M.carrier × BarTuple M (n + 1)) :
    FreeAb (M.carrier × BarTuple M n) (prodDecEq M.decEq (barTupleDecEq M n)) :=
  let d0 := freeAbOf (dec := prodDecEq M.decEq (barTupleDecEq M n))
    (M.mul p.1 (p.2 ⟨0, Nat.zero_lt_succ n⟩).1, barFaceDrop0 p.2)
  let dmid := sumFinFreeAb n (fun i : Fin n =>
    match barFaceMul i p.2 with
    | none => freeAbZero
    | some t' => freeAbSmul (altSign (i.val + 1))
        (freeAbOf (dec := prodDecEq M.decEq (barTupleDecEq M n)) (p.1, t')))
  let dlast := freeAbSmul (altSign (n + 1))
    (freeAbOf (dec := prodDecEq M.decEq (barTupleDecEq M n)) (p.1, barFaceDropLast p.2))
  freeAbAdd (freeAbAdd d0 dmid) dlast

private theorem projNormRes_incl (M : MonData) (n : Nat) (w : M.carrier) (t : BarTuple M n) :
    projNormResBasis M n (w, inclNorm t) = freeAbOf (dec := prodDecEq M.decEq (barTupleDecEq M n)) (w, t) := by
  unfold projNormResBasis
  cases checkNonDeg M (inclNorm t) with
  | isTrue hall => rfl
  | isFalse hno => exact absurd (fun i => (t i).2) hno

private theorem projNormRes_uBarResDiff_incl (M : MonData) (n : Nat) (w : M.carrier) (t : BarTuple M (n + 1)) :
    freeAbExtend (projNormResBasis M n) (uBarResDiffBasis M n (w, inclNorm t)) = barResDiffBasis M n (w, t) := by
  unfold uBarResDiffBasis
  rw [sumFinFreeAb_map _ (freeAbExtend_add _) (freeAbExtend_smul _)]
  rw [sumFinFreeAb_succ_zero (n + 1)]
  show freeAbAdd _ (freeAbAdd (sumFinFreeAb n _) _) = _
  rw [← freeAbAdd_assoc]
  unfold barResDiffBasis
  congr 1
  · congr 1
    · rw [freeAbExtend_smul, freeAbExtend_of]
      have h0 : uBarResFace M ⟨0, Nat.zero_lt_succ (n + 1)⟩ (w, inclNorm t) =
          (M.mul w (t ⟨0, Nat.zero_lt_succ n⟩).1, inclNorm (barFaceDrop0 t)) := by
        apply Prod.ext
        · simp [uBarResFace, inclNorm]
        · funext j; simp only [uBarResFace, ↓reduceIte]; exact uBarFace_zero M _ rfl (inclNorm t) j
      rw [h0, projNormRes_incl]
      simp [altSign, freeAbOne_smul]
    · apply sumFinFreeAb_congr; intro i
      dsimp only
      rw [freeAbExtend_smul, freeAbExtend_of]
      have hne0 : ¬(i.castSucc.succ.val = 0) := by simp
      have hi_eq : i.castSucc.succ.val = i.val + 1 := by simp
      have hface : projNormResBasis M n (uBarResFace M i.castSucc.succ (w, inclNorm t)) =
          match barFaceMul i t with
          | none => freeAbZero
          | some t' => freeAbOf (dec := prodDecEq M.decEq (barTupleDecEq M n)) (w, t') := by
        simp only [uBarResFace, hne0, ↓reduceIte]
        unfold barFaceMul; dsimp only
        cases hmul : M.decEq (M.mul (t i.castSucc).1 (t i.succ).1) M.one with
        | isTrue heq =>
            dsimp only; unfold projNormResBasis
            cases checkNonDeg M (uBarFace M i.castSucc.succ (inclNorm t)) with
            | isFalse _ => rfl
            | isTrue hall =>
                exfalso; have hi := hall i
                rw [uBarFace_eq M i.castSucc.succ i hi_eq.symm (inclNorm t)] at hi
                exact hi heq
        | isFalse hne =>
            dsimp only; unfold projNormResBasis
            cases checkNonDeg M (uBarFace M i.castSucc.succ (inclNorm t)) with
            | isFalse hno =>
                exfalso; apply hno; intro j
                by_cases hlt : j.val < i.val
                · rw [uBarFace_lt M i.castSucc.succ j (by simp; omega)]; exact (t j.castSucc).2
                · by_cases heq : j.val = i.val
                  · rw [uBarFace_eq M i.castSucc.succ j (by simp; omega)]
                    have hji : j = i := Fin.ext heq; subst hji; exact hne
                  · rw [uBarFace_gt M i.castSucc.succ j (by simp; omega)]; exact (t j.succ).2
            | isTrue hall =>
                dsimp only; congr 1; apply Prod.ext; rfl
                funext j; apply Subtype.ext
                by_cases hlt : j.val < i.val
                · simp only [hlt, ↓reduceIte]; exact uBarFace_lt M i.castSucc.succ j (by simp; omega) (inclNorm t)
                · by_cases heq : j.val = i.val
                  · simp only [heq, ↓reduceIte]
                    rw [uBarFace_eq M i.castSucc.succ j (by simp; omega)]
                    have hji : j = i := Fin.ext heq; subst hji; simp only [Nat.lt_irrefl, ↓reduceIte]; rfl
                  · simp only [hlt, heq, ↓reduceIte]; exact uBarFace_gt M i.castSucc.succ j (by simp; omega) (inclNorm t)
      rw [hface]
      cases barFaceMul i t with
      | none => exact freeAbSmul_zero _
      | some t' => rfl
  · dsimp only
    rw [freeAbExtend_smul, freeAbExtend_of]
    have hlast : uBarResFace M (Fin.last n).succ (w, inclNorm t) = (w, inclNorm (barFaceDropLast t)) := by
      have h1 : ¬((Fin.last n).succ.val = 0) := by simp
      apply Prod.ext
      · simp [uBarResFace]
      · funext j; simp only [uBarResFace, h1, ↓reduceIte]
        exact uBarFace_last M (Fin.last n).succ (by simp) (inclNorm t) j
    rw [hlast, projNormRes_incl]
    rfl

private theorem projNormRes_uBarResDiff_deg (M : MonData) (n : Nat) (w : M.carrier) (t : UBarTuple M (n + 1))
    (k : Fin (n + 1)) (hk : t k = M.one) :
    freeAbExtend (projNormResBasis M n) (uBarResDiffBasis M n (w, t)) = freeAbZero := by
  unfold uBarResDiffBasis
  rw [sumFinFreeAb_map _ (freeAbExtend_add _) (freeAbExtend_smul _)]
  have hpair : uBarResFace M k.castSucc (w, t) = uBarResFace M k.succ (w, t) := by
    apply Prod.ext
    · unfold uBarResFace
      have hk1 : ¬(k.succ.val = 0) := by simp
      by_cases hk0 : k.val = 0
      · have hk0' : k.castSucc.val = 0 := by simp [hk0]
        simp only [hk0', hk1, ↓reduceIte]
        have hk' : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = k := Fin.ext hk0.symm
        rw [hk', hk, M.mul_one]
      · have hk0' : ¬(k.castSucc.val = 0) := by simp [hk0]
        simp only [hk0', hk1, ↓reduceIte]
    · have hface_eq : uBarFace M k.castSucc t = uBarFace M k.succ t := uBarFace_deg_pair M n t k hk
      unfold uBarResFace
      have hk1 : ¬(k.succ.val = 0) := by simp
      by_cases hk0 : k.castSucc.val = 0 <;> simp only [hk0, hk1, ↓reduceIte, hface_eq]
  have hother : ∀ (i : Fin (n + 2)), i ≠ k.castSucc → i ≠ k.succ →
      projNormResBasis M n (uBarResFace M i (w, t)) = freeAbZero := by
    intro i hi1 hi2
    unfold projNormResBasis
    have hsnd : (uBarResFace M i (w, t)).2 = uBarFace M i t := by
      unfold uBarResFace; by_cases h : i.val = 0 <;> simp [h]
    cases hnd : checkNonDeg M (uBarResFace M i (w, t)).2 with
    | isFalse _ => rfl
    | isTrue hall =>
        rw [hsnd] at hall
        exfalso
        have hne1 : i.val ≠ k.val := fun h => hi1 (Fin.ext h)
        have hne2 : i.val ≠ k.val + 1 := fun h => hi2 (Fin.ext h)
        by_cases hlt : i.val < k.val
        · let j : Fin n := ⟨k.val - 1, by omega⟩
          have hj := hall j; unfold uBarFace at hj
          by_cases hi0 : i.val = 0
          · simp only [hi0] at hj
            have hjk : j.succ = k := Fin.ext (by simp [j]; omega)
            rw [hjk, hk] at hj; exact hj rfl
          · have hilast : ¬(i.val = n + 1) := by omega
            have hj1 : ¬(j.val + 1 < i.val) := by simp [j]; omega
            have hj2 : ¬(j.val + 1 = i.val) := by simp [j]; omega
            simp only [hi0, hilast, hj1, hj2, ↓reduceIte] at hj
            have hjk : j.succ = k := Fin.ext (by simp [j]; omega)
            rw [hjk, hk] at hj; exact hj rfl
        · have hgt : k.val + 1 < i.val := by omega
          let j : Fin n := ⟨k.val, by omega⟩
          have hj := hall j; unfold uBarFace at hj
          have hi0 : ¬(i.val = 0) := by omega
          simp only [hi0] at hj
          by_cases hilast : i.val = n + 1
          · simp only [hilast] at hj
            have hjk : j.castSucc = k := Fin.ext (by simp [j])
            rw [hjk, hk] at hj; exact hj rfl
          · have hj1 : j.val + 1 < i.val := by simp [j]; omega
            simp only [hilast, hj1, ↓reduceIte] at hj
            have hjk : j.castSucc = k := Fin.ext (by simp [j])
            rw [hjk, hk] at hj; exact hj rfl
  -- Collapse sum to the two canceling terms k.castSucc and k.succ
  have hne_kk : k.castSucc ≠ k.succ := fun h => by have := congrArg Fin.val h; simp at this
  rw [sumFinFreeAb_two (n + 2) _ k.castSucc k.succ hne_kk (fun i hi1 hi2 => by
    rw [freeAbExtend_smul, freeAbExtend_of, hother i hi1 hi2, freeAbSmul_zero])]
  rw [freeAbExtend_smul, freeAbExtend_of, freeAbExtend_smul, freeAbExtend_of, hpair]
  have hs : altSign k.succ.val = -(altSign k.castSucc.val) := by
    simp only [Fin.val_succ, Fin.val_castSucc]; exact altSign_succ k.val
  rw [hs]
  apply freeAb_ext; intro s
  rw [freeAbCoeff_add, freeAbCoeff_smul, freeAbCoeff_smul, freeAbCoeff_zero]
  have : -(altSign k.castSucc.val) * freeAbCoeff (projNormResBasis M n (uBarResFace M k.succ (w, t))) s =
         -(altSign k.castSucc.val * freeAbCoeff (projNormResBasis M n (uBarResFace M k.succ (w, t))) s) :=
    Int.neg_mul _ _
  omega

private theorem projNormRes_comm (M : MonData) (n : Nat)
    (u : FreeAb (M.carrier × UBarTuple M (n + 1)) (prodDecEq M.decEq (uBarTupleDecEq M (n + 1)))) :
    freeAbExtend (projNormResBasis M n) (freeAbExtend (uBarResDiffBasis M n) u) =
    freeAbExtend (barResDiffBasis M n) (freeAbExtend (projNormResBasis M (n + 1)) u) := by
  revert u
  refine freeAbLinear_eq _ _
    ?_ ?_
    ?_ ?_
    ?_
  · intro a b; rw [freeAbExtend_add, freeAbExtend_add]
  · intro k a; rw [freeAbExtend_smul, freeAbExtend_smul]
  · intro a b; rw [freeAbExtend_add, freeAbExtend_add]
  · intro k a; rw [freeAbExtend_smul, freeAbExtend_smul]
  intro ⟨w, t⟩
  rw [freeAbExtend_of, freeAbExtend_of]
  cases hnd : checkNonDeg M t with
  | isTrue hall =>
      have hp : projNormResBasis M (n + 1) (w, t) =
          freeAbOf (dec := prodDecEq M.decEq (barTupleDecEq M (n + 1))) (w, fun i => ⟨t i, hall i⟩) := by
        unfold projNormResBasis; dsimp only; rw [hnd]
      rw [hp]; erw [freeAbExtend_of]
      exact projNormRes_uBarResDiff_incl M n w (fun i => ⟨t i, hall i⟩)
  | isFalse hno =>
      have hp : projNormResBasis M (n + 1) (w, t) = freeAbZero := by
        unfold projNormResBasis; dsimp only; rw [hnd]
      rw [hp, freeAbExtend_zero]
      have hfind : ∀ (m : Nat), m ≤ n + 1 →
          (∀ i : Fin (n + 1), i.val < m → t i ≠ M.one) ∨ (∃ k : Fin (n + 1), t k = M.one) := by
        intro m
        induction m with
        | zero => intro _; exact Or.inl (fun _ hi => absurd hi (Nat.not_lt_zero _))
        | succ m ih =>
            intro hm
            rcases ih (Nat.le_of_succ_le hm) with hall | hex
            · cases M.decEq (t ⟨m, hm⟩) M.one with
              | isTrue heq => exact Or.inr ⟨⟨m, hm⟩, heq⟩
              | isFalse hne =>
                  left; intro i hi
                  if hlt : i.val < m then exact hall i hlt
                  else
                    have hi' : i = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
                    subst hi'; exact hne
            · exact Or.inr hex
      rcases hfind (n + 1) (Nat.le_refl _) with hall | ⟨k, hk⟩
      · exact absurd (fun i => hall i i.isLt) hno
      · exact projNormRes_uBarResDiff_deg M n w t k hk

private theorem barResDiff_sq (M : MonData) (n : Nat)
    (u : FreeAb (M.carrier × BarTuple M (n + 2)) (prodDecEq M.decEq (barTupleDecEq M (n + 2)))) :
    freeAbExtend (barResDiffBasis M n) (freeAbExtend (barResDiffBasis M (n + 1)) u) = freeAbZero := by
  revert u
  refine freeAbLinear_eq _ (fun _ => freeAbZero)
    ?_ ?_
    (fun _ _ => (freeAbAdd_zero _).symm) (fun k _ => (freeAbSmul_zero k).symm) ?_
  · intro a b; rw [freeAbExtend_add, freeAbExtend_add]
  · intro k a; rw [freeAbExtend_smul, freeAbExtend_smul]
  intro ⟨w, t⟩
  rw [freeAbExtend_of, ← projNormRes_uBarResDiff_incl M (n + 1) w t, ← projNormRes_comm M n,
      uBarResDiff_sq_basis M n (w, inclNorm t), freeAbExtend_zero]

private def barResSBasis (M : MonData) (n : Nat) (p : M.carrier × BarTuple M n) :
    FreeAb (M.carrier × BarTuple M (n + 1)) (prodDecEq M.decEq (barTupleDecEq M (n + 1))) :=
  match M.decEq p.1 M.one with
  | isTrue _ => freeAbZero
  | isFalse hne => freeAbOf (dec := prodDecEq M.decEq (barTupleDecEq M (n + 1))) (M.one, barCons ⟨p.1, hne⟩ p.2)

private def barRes (M : MonData) : FreeMonRes M where
  gen := BarTuple M
  decGen := barTupleDecEq M
  d := fun n => freeAbExtend (barResDiffBasis M n)
  d_add := fun n => freeAbExtend_add _
  d_smul := fun n => freeAbExtend_smul _
  d_actL := fun n w u => by
    refine freeAbLinear_eq (fun x => freeAbExtend (barResDiffBasis M n) (actL w x))
      (fun x => actL w (freeAbExtend (barResDiffBasis M n) x))
      (fun a b => by rw [actL_add, freeAbExtend_add]) (fun k a => by rw [actL_smul, freeAbExtend_smul])
      (fun a b => by rw [freeAbExtend_add, actL_add]) (fun k a => by rw [freeAbExtend_smul, actL_smul]) ?_ u
    intro ⟨m, t⟩
    rw [actL_of, freeAbExtend_of, freeAbExtend_of]
    unfold barResDiffBasis; dsimp only
    rw [actL_add, actL_add, actL_of, M.mul_assoc, actL_smul, actL_of,
        sumFinFreeAb_map (actL w) (actL_add w) (actL_smul w)]
    congr 1; congr 1
    apply sumFinFreeAb_congr; intro i
    cases barFaceMul i t with
    | none => exact (actL_zero w).symm
    | some t' => rw [actL_smul, actL_of]
  d_sq := barResDiff_sq M
  eps := freeAbAug
  eps_add := freeAbAug_add
  eps_smul := freeAbAug_smul
  eps_actL := freeAbAug_actL
  eps_d := fun u => by
    have h0 : ∀ (p : M.carrier × BarTuple M 1), freeAbAug (barResDiffBasis M 0 p) = 0 := by
      intro ⟨w, t⟩
      unfold barResDiffBasis
      simp only [sumFinFreeAb, altSign, freeAbAdd_zero]
      rw [freeAbAug_add, freeAbAug_of, freeAbAug_smul, freeAbAug_of]
      omega
    refine freeAb_ind (fun v => freeAbAug (freeAbExtend (barResDiffBasis M 0) v) = 0) ?_ ?_ u
    · rw [freeAbExtend_zero]; rfl
    · intro c x rest ih
      rw [freeAbExtend_add, freeAbExtend_smul, freeAbExtend_of,
          freeAbAug_add, freeAbAug_smul, h0 x, ih]
      omega
  sNeg := freeAbOf (dec := prodDecEq M.decEq (barTupleDecEq M 0)) (M.one, Fin.elim0)
  eps_sNeg := freeAbAug_of _
  s := fun n => freeAbExtend (barResSBasis M n)
  s_add := fun n => freeAbExtend_add _
  s_smul := fun n => freeAbExtend_smul _
  s_zero := fun u => by
    revert u
    refine freeAbLinear_eq _ _
      ?_ ?_
      ?_
      ?_
      ?_
    · intro a b; rw [freeAbExtend_add, freeAbExtend_add]
    · intro k a; rw [freeAbExtend_smul, freeAbExtend_smul]
    · intro a b; rw [freeAbAug_add, freeAbAdd_smul]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_add]; omega
    · intro k a; rw [freeAbAug_smul, ← freeAbSmul_smul]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_smul]; exact (Int.mul_sub _ _ _).symm
    intro ⟨w, t⟩
    rw [freeAbExtend_of, freeAbAug_of, freeAbOne_smul]
    have ht : t = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst ht
    unfold barResSBasis
    cases M.decEq w M.one with
    | isTrue hw =>
        subst hw
        rw [freeAbExtend_zero, freeAbSub_self]
    | isFalse hne =>
        rw [freeAbExtend_of]
        unfold barResDiffBasis
        simp only [sumFinFreeAb, altSign, freeAbAdd_zero]
        have h1 : M.mul M.one (barCons ⟨w, hne⟩ Fin.elim0 ⟨0, Nat.zero_lt_succ 0⟩).1 = w := by
          simp [barCons, M.one_mul]
        have h2 : barFaceDrop0 (barCons ⟨w, hne⟩ Fin.elim0) = Fin.elim0 := funext (fun i => Fin.elim0 i)
        have h3 : barFaceDropLast (barCons ⟨w, hne⟩ Fin.elim0) = Fin.elim0 := funext (fun i => Fin.elim0 i)
        rw [h1, h2, h3]
        rfl
  s_succ := fun n u => by
    revert u
    refine freeAbLinear_eq _ (fun x => x)
      ?_
      ?_
      (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · intro a b; rw [freeAbExtend_add, freeAbExtend_add, freeAbExtend_add, freeAbExtend_add]; apply freeAb_ext; intro x; simp only [freeAbCoeff_add]; omega
    · intro k a; rw [freeAbExtend_smul, freeAbExtend_smul, freeAbExtend_smul, freeAbExtend_smul, freeAbSmul_add]
    intro ⟨w, t⟩
    rw [freeAbExtend_of, freeAbExtend_of]
    unfold barResSBasis
    cases hw : M.decEq w M.one with
    | isTrue heq =>
        subst heq
        rw [freeAbExtend_zero, freeAbZero_add]
        unfold barResDiffBasis; dsimp only
        rw [freeAbExtend_add, freeAbExtend_add, freeAbExtend_of, freeAbExtend_smul, freeAbExtend_of,
            sumFinFreeAb_map _ (freeAbExtend_add _) (freeAbExtend_smul _)]
        have h0 : barResSBasis M n (M.mul M.one (t ⟨0, Nat.zero_lt_succ n⟩).1, barFaceDrop0 t) =
            freeAbOf (dec := prodDecEq M.decEq (barTupleDecEq M (n + 1))) (M.one, t) := by
          unfold barResSBasis
          rw [M.one_mul]
          cases M.decEq (t ⟨0, Nat.zero_lt_succ n⟩).1 M.one with
          | isTrue h => exact absurd h (t ⟨0, Nat.zero_lt_succ n⟩).2
          | isFalse hne => dsimp only; congr 1; apply Prod.ext; rfl; exact barCons_drop0 t
        have hmid : sumFinFreeAb n (fun i : Fin n =>
            freeAbExtend (decα := prodDecEq M.decEq (barTupleDecEq M n)) (barResSBasis M n) (match barFaceMul i t with
              | none => freeAbZero
              | some t' => freeAbSmul (altSign (i.val + 1)) (freeAbOf (dec := prodDecEq M.decEq (barTupleDecEq M n)) (M.one, t')))) = freeAbZero := by
          rw [sumFinFreeAb_congr n _ (fun _ => freeAbZero) (fun i => by
            cases barFaceMul i t with
            | none => rfl
            | some t' =>
                rw [freeAbExtend_smul, freeAbExtend_of]
                unfold barResSBasis
                cases M.decEq M.one M.one with
                | isTrue _ => exact freeAbSmul_zero _
                | isFalse h => exact absurd rfl h)]
          exact sumFinFreeAb_zero n
        have hlast : barResSBasis M n (M.one, barFaceDropLast t) = freeAbZero := by
          unfold barResSBasis
          cases M.decEq M.one M.one with
          | isTrue _ => rfl
          | isFalse h => exact absurd rfl h
        unfold barResSBasis at h0 hlast; erw [h0, hmid, hlast]; rw [freeAbAdd_zero, freeAbSmul_zero, freeAbAdd_zero]
    | isFalse hne =>
        rw [freeAbExtend_of]
        unfold barResDiffBasis
        rw [sumFinFreeAb_succ_zero n]
        have hdrop0 : (M.mul M.one (barCons ⟨w, hne⟩ t ⟨0, Nat.zero_lt_succ (n + 1)⟩).1,
            barFaceDrop0 (barCons ⟨w, hne⟩ t)) = (w, t) := by
          apply Prod.ext
          · simp [barCons, M.one_mul]
          · exact barFaceDrop0_barCons ⟨w, hne⟩ t
        rw [hdrop0, barFaceMul_barCons_zero, barFaceDropLast_barCons]
        -- Expand s n (d n (w, t))
        rw [freeAbExtend_add, freeAbExtend_add, freeAbExtend_of, freeAbExtend_smul, freeAbExtend_of,
            sumFinFreeAb_map _ (freeAbExtend_add _) (freeAbExtend_smul _)]
        -- Combine all cancellations directly on the goal!
        have hcancel3 : ∀ (u a1 a2 b1 b2 c1 c2 : FreeAb (M.carrier × BarTuple M (n + 1)) (prodDecEq M.decEq (barTupleDecEq M (n + 1)))),
            freeAbAdd a1 a2 = freeAbZero → freeAbAdd b1 b2 = freeAbZero → freeAbAdd c1 c2 = freeAbZero →
            freeAbAdd (freeAbAdd (freeAbAdd u (freeAbAdd a1 b1)) c1) (freeAbAdd (freeAbAdd a2 b2) c2) = u := by
          intro u a1 a2 b1 b2 c1 c2 h1 h2 h3
          apply freeAb_ext; intro x
          have k1 := congrArg (fun z => freeAbCoeff z x) h1
          have k2 := congrArg (fun z => freeAbCoeff z x) h2
          have k3 := congrArg (fun z => freeAbCoeff z x) h3
          simp only [freeAbCoeff_add, freeAbCoeff_zero] at k1 k2 k3 ⊢; omega
        refine hcancel3 _ _ _ _ _ _ _ ?_ ?_ ?_
        · cases M.decEq (M.mul w (t ⟨0, Nat.zero_lt_succ n⟩).1) M.one with
          | isTrue _ => exact freeAbAdd_zero _
          | isFalse _ =>
              dsimp only
              apply freeAb_ext; intro x
              have ha1 : altSign (0 + 1) = -1 := rfl
              rw [ha1]; simp only [freeAbCoeff_add, freeAbCoeff_smul, freeAbCoeff_zero]; omega
        · rw [← sumFinFreeAb_add]
          rw [sumFinFreeAb_congr n _ (fun _ => freeAbZero) (fun i => by
            rw [barFaceMul_barCons_succ]
            cases barFaceMul i t with
            | none => exact freeAbAdd_zero _
            | some t' =>
                rw [freeAbExtend_smul, freeAbExtend_of]
                simp only [hw]
                have hs : altSign (i.succ.val + 1) = -(altSign (i.val + 1)) := by
                  simp only [Fin.val_succ]; exact altSign_succ (i.val + 1)
                rw [hs]
                apply freeAb_ext; intro x
                rw [freeAbCoeff_add, freeAbCoeff_smul, freeAbCoeff_smul, freeAbCoeff_zero]
                have : -(altSign (i.val + 1)) * freeAbCoeff (freeAbOf (dec := prodDecEq M.decEq (barTupleDecEq M (n + 1))) (M.one, barCons ⟨w, hne⟩ t')) x =
                       -(altSign (i.val + 1) * freeAbCoeff (freeAbOf (dec := prodDecEq M.decEq (barTupleDecEq M (n + 1))) (M.one, barCons ⟨w, hne⟩ t')) x) :=
                  Int.neg_mul _ _
                omega)]
          exact sumFinFreeAb_zero n
        · simp only [hw]
          have hs : altSign (n + 2) = -(altSign (n + 1)) := altSign_succ (n + 1)
          rw [hs]
          apply freeAb_ext; intro x
          rw [freeAbCoeff_add, freeAbCoeff_smul, freeAbCoeff_smul, freeAbCoeff_zero]
          have : -(altSign (n + 1)) * freeAbCoeff (freeAbOf (dec := prodDecEq M.decEq (barTupleDecEq M (n + 1))) (M.one, barCons ⟨w, hne⟩ (barFaceDropLast t))) x =
                 -(altSign (n + 1) * freeAbCoeff (freeAbOf (dec := prodDecEq M.decEq (barTupleDecEq M (n + 1))) (M.one, barCons ⟨w, hne⟩ (barFaceDropLast t))) x) :=
            Int.neg_mul _ _
          omega

private theorem coinvCx_barRes_eq (M : MonData) : coinvCx (barRes M) = barCx M := by
  have hd : (coinvCx (barRes M)).d = (barCx M).d := by
    funext n u
    dsimp only [coinvCx, barRes, barCx] at *
    revert u
    refine freeAbLinear_eq _ _ (freeAbExtend_add _) (freeAbExtend_smul _)
      (freeAbExtend_add _) (freeAbExtend_smul _) ?_
    intro t
    erw [freeAbExtend_of, freeAbExtend_of, freeAbExtend_of]
    unfold barResDiffBasis barDiffBasis; dsimp only
    rw [coinv_add, coinv_add, coinv_of, coinv_smul, coinv_of,
        sumFinFreeAb_map coinv coinv_add coinv_smul]
    congr 1; congr 1
    apply sumFinFreeAb_congr; intro i
    cases barFaceMul i t with
    | none => rfl
    | some t' => rw [coinv_smul, coinv_of]
  unfold coinvCx barRes barCx
  congr 1

/-! ### Amalgamated Resolution `amalgRes M Y` & Split Complex `splitCx M Y` -/

private def splitBasisDecEq (M : MonData) (Y : Type) (decY : DecidableEq Y) :
    ∀ n, DecidableEq (SplitBasis M Y n)
  | 0 => barTupleDecEq M 0
  | 1 => sumDecEq (barTupleDecEq M 1) decY
  | n + 2 => barTupleDecEq M (n + 2)

/-- Right-factorization `w = base(w) * (lastM(w), [])` in `amalgMon M Y`. -/
private def stripLast {M : MonData} {Y : Type} :
    List (Y × M.carrier) → List (Y × M.carrier) × M.carrier
  | [] => ([], M.one)
  | [(y, m)] => ([(y, M.one)], m)
  | p :: q :: rest =>
      let r := stripLast (q :: rest)
      (p :: r.1, r.2)

private def splitLast {M : MonData} {Y : Type} (w : M.carrier × List (Y × M.carrier)) :
    (M.carrier × List (Y × M.carrier)) × M.carrier :=
  match w.2 with
  | [] => ((M.one, []), w.1)
  | p :: ps =>
      let r := stripLast (p :: ps)
      ((w.1, r.1), r.2)

private theorem stripLast_ne_nil {M : MonData} {Y : Type} :
    ∀ (l : List (Y × M.carrier)), l ≠ [] → (stripLast (M := M) l).1 ≠ []
  | [], h => absurd rfl h
  | [_], _ => List.cons_ne_nil _ _
  | _ :: _ :: _, _ => List.cons_ne_nil _ _

private theorem appendLast_stripLast {M : MonData} {Y : Type} :
    ∀ (l : List (Y × M.carrier)), l ≠ [] →
      appendLast (M := M) (stripLast (M := M) l).1 (stripLast (M := M) l).2 = l
  | [], h => absurd rfl h
  | [(y, m)], _ => by simp [stripLast, appendLast, M.one_mul]
  | p :: q :: rest, _ => by
      simp only [stripLast]
      have hne := stripLast_ne_nil (M := M) (q :: rest) (List.cons_ne_nil _ _)
      cases hr : (stripLast (M := M) (q :: rest)).1 with
      | nil => exact absurd hr hne
      | cons r rs =>
          simp only [appendLast, ← hr]
          rw [appendLast_stripLast (q :: rest) (List.cons_ne_nil _ _)]

private theorem stripLast_appendLast {M : MonData} {Y : Type} (m : M.carrier) :
    ∀ (l : List (Y × M.carrier)), l ≠ [] →
      stripLast (M := M) (appendLast (M := M) l m) =
        ((stripLast (M := M) l).1, M.mul (stripLast (M := M) l).2 m)
  | [], h => absurd rfl h
  | [(y, n)], _ => by simp [appendLast, stripLast]
  | p :: q :: rest, _ => by
      simp only [appendLast]
      cases hne : appendLast (M := M) (q :: rest) m with
      | nil => cases rest <;> simp [appendLast] at hne
      | cons r rs =>
          simp only [stripLast, ← hne]
          rw [stripLast_appendLast m (q :: rest) (List.cons_ne_nil _ _)]

private theorem splitLast_mul_back {M : MonData} {Y : Type} (decY : DecidableEq Y)
    (w : (amalgMon M Y decY).carrier) :
    (amalgMon M Y decY).mul (splitLast w).1 ((splitLast w).2, []) = w := by
  rcases w with ⟨m₀, l⟩
  cases l with
  | nil => simp [splitLast, amalgMon, amalgMul, M.one_mul]
  | cons p ps =>
      simp only [splitLast, amalgMon, amalgMul]
      have hne := stripLast_ne_nil (M := M) (p :: ps) (List.cons_ne_nil _ _)
      cases hr : (stripLast (M := M) (p :: ps)).1 with
      | nil => exact absurd hr hne
      | cons r rs =>
          simp only [List.append_nil, ← hr, appendLast_stripLast (p :: ps) (List.cons_ne_nil _ _)]

private theorem splitLast_mul_M {M : MonData} {Y : Type} (decY : DecidableEq Y)
    (w : (amalgMon M Y decY).carrier) (m : M.carrier) :
    splitLast ((amalgMon M Y decY).mul w (m, [])) =
      ((splitLast w).1, M.mul (splitLast w).2 m) := by
  rcases w with ⟨m₀, l⟩
  cases l with
  | nil => simp [splitLast, amalgMon, amalgMul]
  | cons p ps =>
      simp only [splitLast, amalgMon, amalgMul, List.append_nil]
      cases hne : appendLast (M := M) (p :: ps) m with
      | nil => cases ps <;> simp [appendLast] at hne
      | cons r rs =>
          simp only [← hne, stripLast_appendLast m (p :: ps) (List.cons_ne_nil _ _)]

private theorem stripLast_append_single {M : MonData} {Y : Type} (y : Y) :
    ∀ (l : List (Y × M.carrier)),
      stripLast (M := M) (l ++ [(y, M.one)]) = (l ++ [(y, M.one)], M.one)
  | [] => rfl
  | [p] => rfl
  | p :: q :: rest => by
      show (p :: (stripLast (M := M) ((q :: rest) ++ [(y, M.one)])).1,
            (stripLast (M := M) ((q :: rest) ++ [(y, M.one)])).2) = _
      rw [stripLast_append_single y (q :: rest)]; rfl

/-- Push forward a `FreeAb (M × B)` element into `FreeAb (M' × B')` along `(m, b) ↦ (w * (m, []), ι b)`. -/
private def pushM {M : MonData} {Y : Type} (decY : DecidableEq Y) {B B' : Type}
    {decB : DecidableEq B} {decB' : DecidableEq B'}
    (w : (amalgMon M Y decY).carrier) (ι : B → B') :
    FreeAb (M.carrier × B) (prodDecEq M.decEq decB) →
    FreeAb ((amalgMon M Y decY).carrier × B') (prodDecEq (amalgMon M Y decY).decEq decB') :=
  freeAbExtend (fun p => freeAbOf (dec := prodDecEq (amalgMon M Y decY).decEq decB')
    ((amalgMon M Y decY).mul w (p.1, []), ι p.2))

private theorem pushM_actL {M : MonData} {Y : Type} (decY : DecidableEq Y) {B B' : Type}
    {decB : DecidableEq B} {decB' : DecidableEq B'}
    (w₁ w₂ : (amalgMon M Y decY).carrier) (ι : B → B')
    (u : FreeAb (M.carrier × B) (prodDecEq M.decEq decB)) :
    actL (M := amalgMon M Y decY) w₁ (pushM (decB := decB) (decB' := decB') decY w₂ ι u) =
      pushM (decB := decB) (decB' := decB') decY ((amalgMon M Y decY).mul w₁ w₂) ι u := by
  refine freeAbLinear_eq
    (fun x => actL (M := amalgMon M Y decY) (decG := decB') w₁ (pushM (decB := decB) (decB' := decB') decY w₂ ι x))
    (pushM (decB := decB) (decB' := decB') decY ((amalgMon M Y decY).mul w₁ w₂) ι)
    (fun a b => by unfold pushM; rw [freeAbExtend_add, actL_add])
    (fun k a => by unfold pushM; rw [freeAbExtend_smul, actL_smul])
    (freeAbExtend_add _) (freeAbExtend_smul _) ?_ u
  intro ⟨m, b⟩
  unfold pushM
  rw [freeAbExtend_of, freeAbExtend_of, actL_of]
  congr 1; apply Prod.ext
  · exact ((amalgMon M Y decY).mul_assoc w₁ w₂ (m, [])).symm
  · rfl

private def amalgResDiffBasis (M : MonData) (Y : Type) (decY : DecidableEq Y) :
    ∀ n, (amalgMon M Y decY).carrier × SplitBasis M Y (n + 1) →
         FreeAb ((amalgMon M Y decY).carrier × SplitBasis M Y n)
           (prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY n))
  | 0, (w, Sum.inl t) =>
      freeAbSub
        (freeAbOf ((amalgMon M Y decY).mul w ((t ⟨0, Nat.zero_lt_succ 0⟩).1, []), Fin.elim0))
        (freeAbOf (w, Fin.elim0))
  | 0, (w, Sum.inr y) =>
      freeAbSub
        (freeAbOf ((amalgMon M Y decY).mul w (M.one, [(y, M.one)]), Fin.elim0))
        (freeAbOf (w, Fin.elim0))
  | 1, (w, t) => pushM decY w Sum.inl (barResDiffBasis M 1 (M.one, t))
  | n + 2, (w, t) => pushM decY w id (barResDiffBasis M (n + 2) (M.one, t))

private def amalgS0Tail (M : MonData) (Y : Type) (decY : DecidableEq Y) :
    (amalgMon M Y decY).carrier → List (Y × M.carrier) →
    FreeAb ((amalgMon M Y decY).carrier × SplitBasis M Y 1)
      (prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY 1))
  | _, [] => freeAbZero
  | w, (y, m) :: rest =>
      let stepY := freeAbOf (dec := prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY 1))
        (w, Sum.inr y)
      let wy := (amalgMon M Y decY).mul w (M.one, [(y, M.one)])
      let stepM := match M.decEq m M.one with
        | isTrue _ => freeAbZero
        | isFalse hne => freeAbOf (dec := prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY 1))
            (wy, Sum.inl (fun _ => ⟨m, hne⟩))
      freeAbAdd (freeAbAdd stepY stepM) (amalgS0Tail M Y decY ((amalgMon M Y decY).mul wy (m, [])) rest)

private def amalgS0 (M : MonData) (Y : Type) (decY : DecidableEq Y)
    (w : (amalgMon M Y decY).carrier) :
    FreeAb ((amalgMon M Y decY).carrier × SplitBasis M Y 1)
      (prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY 1)) :=
  let step0 := match M.decEq w.1 M.one with
    | isTrue _ => freeAbZero
    | isFalse hne => freeAbOf (dec := prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY 1))
        ((M.one, []), Sum.inl (fun _ => ⟨w.1, hne⟩))
  freeAbAdd step0 (amalgS0Tail M Y decY (w.1, []) w.2)

private theorem amalgS0Tail_d0 (M : MonData) (Y : Type) (decY : DecidableEq Y) :
    ∀ (w : (amalgMon M Y decY).carrier) (l : List (Y × M.carrier)),
      freeAbExtend (amalgResDiffBasis M Y decY 0) (amalgS0Tail M Y decY w l) =
        freeAbSub (freeAbOf ((amalgMon M Y decY).mul w (M.one, l), Fin.elim0)) (freeAbOf (w, Fin.elim0))
  | w, [] => by
      simp only [amalgS0Tail, freeAbExtend_zero]
      have h1 : (amalgMon M Y decY).mul w (M.one, []) = w := (amalgMon M Y decY).mul_one w
      rw [h1]; exact (freeAbSub_self _).symm
  | w, (y, m) :: rest => by
      simp only [amalgS0Tail, freeAbExtend_add]
      rw [amalgS0Tail_d0 M Y decY _ rest]
      have hdY : freeAbExtend (decα := prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY 1)) (amalgResDiffBasis M Y decY 0)
            (freeAbOf (dec := prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY 1)) (w, Sum.inr y)) =
          freeAbSub (freeAbOf ((amalgMon M Y decY).mul w (M.one, [(y, M.one)]), Fin.elim0)) (freeAbOf (w, Fin.elim0)) :=
        freeAbExtend_of _ _
      let wy := (amalgMon M Y decY).mul w (M.one, [(y, M.one)])
      have hdM : freeAbExtend (decα := prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY 1)) (amalgResDiffBasis M Y decY 0)
          (match M.decEq m M.one with
           | isTrue _ => freeAbZero
           | isFalse hne => freeAbOf (dec := prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY 1)) (wy, Sum.inl (fun _ => ⟨m, hne⟩))) =
          freeAbSub (freeAbOf ((amalgMon M Y decY).mul wy (m, []), Fin.elim0)) (freeAbOf (wy, Fin.elim0)) := by
        cases M.decEq m M.one with
        | isTrue hm =>
            subst hm; rw [freeAbExtend_zero]
            have h1 : (amalgMon M Y decY).mul wy (M.one, []) = wy := (amalgMon M Y decY).mul_one wy
            rw [h1]; exact (freeAbSub_self _).symm
        | isFalse hne => exact freeAbExtend_of _ _
      have hmul : (amalgMon M Y decY).mul ((amalgMon M Y decY).mul wy (m, [])) (M.one, rest) =
          (amalgMon M Y decY).mul w (M.one, (y, m) :: rest) := by
        have hstep1 : (amalgMon M Y decY).mul ((amalgMon M Y decY).mul wy (m, [])) (M.one, rest) =
            (amalgMon M Y decY).mul wy ((amalgMon M Y decY).mul (m, []) (M.one, rest)) :=
          (amalgMon M Y decY).mul_assoc wy (m, []) (M.one, rest)
        have hstep2 : (amalgMon M Y decY).mul wy ((amalgMon M Y decY).mul (m, []) (M.one, rest)) =
            (amalgMon M Y decY).mul w ((amalgMon M Y decY).mul (M.one, [(y, M.one)]) ((amalgMon M Y decY).mul (m, []) (M.one, rest))) :=
          (amalgMon M Y decY).mul_assoc w (M.one, [(y, M.one)]) _
        rw [hstep1, hstep2]
        congr 1
        change (M.one, (y, M.mul M.one (M.mul m M.one)) :: rest) = (M.one, (y, m) :: rest)
        rw [M.one_mul, M.mul_one]
      rw [hdY, hdM, hmul]
      dsimp only [wy]
      apply freeAb_ext; intro x
      erw [freeAbCoeff_add, freeAbCoeff_add, freeAbCoeff_sub, freeAbCoeff_sub, freeAbCoeff_sub, freeAbCoeff_sub]; omega

private theorem amalgS0Tail_append (M : MonData) (Y : Type) (decY : DecidableEq Y) :
    ∀ (w : (amalgMon M Y decY).carrier) (l₁ l₂ : List (Y × M.carrier)),
      amalgS0Tail M Y decY w (l₁ ++ l₂) =
        freeAbAdd (amalgS0Tail M Y decY w l₁)
          (amalgS0Tail M Y decY ((amalgMon M Y decY).mul w (M.one, l₁)) l₂)
  | w, [], l₂ => by
      simp only [List.nil_append, amalgS0Tail, freeAbZero_add]
      have h1 : (amalgMon M Y decY).mul w (M.one, []) = w := (amalgMon M Y decY).mul_one w
      rw [h1]
  | w, (y, m) :: rest, l₂ => by
      simp only [List.cons_append, amalgS0Tail]
      rw [amalgS0Tail_append M Y decY _ rest l₂, ← freeAbAdd_assoc]
      have hmul : (amalgMon M Y decY).mul ((amalgMon M Y decY).mul ((amalgMon M Y decY).mul w (M.one, [(y, M.one)])) (m, [])) (M.one, rest) =
          (amalgMon M Y decY).mul w (M.one, (y, m) :: rest) := by
        have hstep1 := (amalgMon M Y decY).mul_assoc ((amalgMon M Y decY).mul w (M.one, [(y, M.one)])) (m, []) (M.one, rest)
        have hstep2 := (amalgMon M Y decY).mul_assoc w (M.one, [(y, M.one)]) ((amalgMon M Y decY).mul (m, []) (M.one, rest))
        rw [hstep1, hstep2]
        congr 1
        change (M.one, (y, M.mul M.one (M.mul m M.one)) :: rest) = (M.one, (y, m) :: rest)
        rw [M.one_mul, M.mul_one]
      rw [hmul]

private theorem amalgS0_mul_y (M : MonData) (Y : Type) (decY : DecidableEq Y)
    (w : (amalgMon M Y decY).carrier) (y : Y) :
    amalgS0 M Y decY ((amalgMon M Y decY).mul w (M.one, [(y, M.one)])) =
      freeAbAdd (amalgS0 M Y decY w) (freeAbOf (w, Sum.inr y)) := by
  rcases w with ⟨m₀, l⟩
  have heq : (amalgMon M Y decY).mul (m₀, l) (M.one, [(y, M.one)]) = (m₀, l ++ [(y, M.one)]) := by
    cases l with
    | nil => simp [amalgMon, amalgMul, M.mul_one]
    | cons p ps =>
        have hOne : ∀ (xs : List (Y × M.carrier)), appendLast (M := M) xs M.one = xs := by
          intro xs; induction xs with
          | nil => rfl
          | cons a as ih =>
              cases as with
              | nil => rcases a with ⟨y', m'⟩; simp [appendLast, M.mul_one]
              | cons b bs => simp only [appendLast]; rw [ih]
        simp [amalgMon, amalgMul, hOne]
  rw [heq]
  unfold amalgS0; dsimp only
  rw [amalgS0Tail_append M Y decY (m₀, []) l [(y, M.one)], ← freeAbAdd_assoc]
  have htail : amalgS0Tail M Y decY ((amalgMon M Y decY).mul (m₀, []) (M.one, l)) [(y, M.one)] =
      freeAbOf ((m₀, l), Sum.inr y) := by
    unfold amalgS0Tail; dsimp only; unfold amalgS0Tail; rw [freeAbAdd_zero]
    have h1 : (amalgMon M Y decY).mul (m₀, []) (M.one, l) = (m₀, l) := by
      simp [amalgMon, amalgMul, M.mul_one]
    rw [h1]
    cases M.decEq M.one M.one with
    | isTrue _ => exact freeAbAdd_zero _
    | isFalse h => exact absurd rfl h
  erw [htail]; cases M.decEq m₀ M.one <;> rfl

private theorem amalgS0_splitLast (M : MonData) (Y : Type) (decY : DecidableEq Y)
    (w : (amalgMon M Y decY).carrier) :
    amalgS0 M Y decY w =
      freeAbAdd (amalgS0 M Y decY (splitLast w).1)
        (match M.decEq (splitLast w).2 M.one with
         | isTrue _ => freeAbZero
         | isFalse hne => freeAbOf ((splitLast w).1, Sum.inl (fun _ => ⟨(splitLast w).2, hne⟩))) := by
  rcases w with ⟨m₀, l⟩
  cases l with
  | nil =>
      simp only [splitLast, amalgS0, amalgS0Tail, freeAbAdd_zero]
      cases M.decEq M.one M.one with
      | isTrue _ => rw [freeAbZero_add]; cases M.decEq m₀ M.one <;> rfl
      | isFalse h => exact absurd rfl h
  | cons p ps =>
      -- Write (p :: ps) = pref ++ [(y, m)] by induction on l!
      have hdecomp : ∀ (xs : List (Y × M.carrier)), xs ≠ [] →
          ∃ (pref : List (Y × M.carrier)) (y : Y) (m : M.carrier),
            xs = pref ++ [(y, m)] ∧ stripLast (M := M) xs = (pref ++ [(y, M.one)], m) := by
        intro xs
        induction xs with
        | nil => intro h; exact absurd rfl h
        | cons a as ih =>
            intro _
            cases as with
            | nil => rcases a with ⟨y, m⟩; exact ⟨[], y, m, rfl, rfl⟩
            | cons b bs =>
                obtain ⟨pref, y, m, h1, h2⟩ := ih (List.cons_ne_nil _ _)
                refine ⟨a :: pref, y, m, by simp [h1], ?_⟩
                show (a :: (stripLast (M := M) (b :: bs)).1, (stripLast (M := M) (b :: bs)).2) = _
                rw [h2]; rfl
      obtain ⟨pref, y, m, hl, hst⟩ := hdecomp (p :: ps) (List.cons_ne_nil _ _)
      have hstep : amalgS0Tail M Y decY (m₀, []) (p :: ps) = amalgS0Tail M Y decY (m₀, []) (pref ++ [(y, m)]) :=
        congrArg (amalgS0Tail M Y decY (m₀, [])) hl
      simp only [splitLast, hst, amalgS0]
      rw [hstep, amalgS0Tail_append M Y decY (m₀, []) pref [(y, m)], amalgS0Tail_append M Y decY (m₀, []) pref [(y, M.one)]]
      simp only [amalgS0Tail, freeAbAdd_zero]
      cases M.decEq M.one M.one with
      | isTrue _ =>
          rw [freeAbAdd_zero, freeAbAdd_assoc, freeAbAdd_assoc]
          have h1 : (amalgMon M Y decY).mul ((amalgMon M Y decY).mul (m₀, []) (M.one, pref)) (M.one, [(y, M.one)]) =
              (m₀, pref ++ [(y, M.one)]) := by
            have ha : (amalgMon M Y decY).mul (m₀, []) (M.one, pref) = (m₀, pref) := by
              simp [amalgMon, amalgMul, M.mul_one]
            rw [ha]
            cases pref with
            | nil => simp [amalgMon, amalgMul, M.mul_one]
            | cons a as =>
                have hOne : ∀ (xs : List (Y × M.carrier)), appendLast (M := M) xs M.one = xs := by
                  intro xs; induction xs with
                  | nil => rfl
                  | cons q qs ih =>
                      cases qs with
                      | nil => rcases q with ⟨y', m'⟩; simp [appendLast, M.mul_one]
                      | cons r rs => simp only [appendLast]; rw [ih]
                simp [amalgMon, amalgMul, hOne]
          have hst2 : (stripLast (M := M) (p :: ps)).2 = m := congrArg Prod.snd hst
          erw [h1]
          apply congrArg₂ freeAbAdd (by cases M.decEq m₀ M.one <;> rfl)
          apply congrArg (freeAbAdd _)
          apply congrArg (freeAbAdd _)
          cases M.decEq m M.one with
          | isTrue h =>
              cases M.decEq (stripLast (M := M) (p :: ps)).2 M.one with
              | isTrue _ => rfl
              | isFalse h2 => exact absurd (hst2.trans h) h2
          | isFalse h =>
              cases M.decEq (stripLast (M := M) (p :: ps)).2 M.one with
              | isTrue h2 => exact absurd (hst2.symm.trans h2) h
              | isFalse h2 => rfl
      | isFalse h => exact absurd rfl h

private def amalgResSBasis (M : MonData) (Y : Type) (decY : DecidableEq Y) :
    ∀ n, (amalgMon M Y decY).carrier × SplitBasis M Y n →
         FreeAb ((amalgMon M Y decY).carrier × SplitBasis M Y (n + 1))
           (prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY (n + 1)))
  | 0, (w, _) => amalgS0 M Y decY w
  | 1, (_, Sum.inr _) => freeAbZero
  | 1, (w, Sum.inl t) =>
      let r := splitLast w
      match M.decEq r.2 M.one with
      | isTrue _ => freeAbZero
      | isFalse hne => freeAbOf (dec := prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY 2))
          (r.1, barCons ⟨r.2, hne⟩ t)
  | n + 2, (w, t) =>
      let r := splitLast w
      match M.decEq r.2 M.one with
      | isTrue _ => freeAbZero
      | isFalse hne => freeAbOf (dec := prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY (n + 3)))
          (r.1, barCons ⟨r.2, hne⟩ t)

private def splitIncl (M : MonData) (Y : Type) : ∀ n, BarTuple M (n + 1) → SplitBasis M Y (n + 1)
  | 0 => Sum.inl
  | _ + 1 => id

private theorem pushM_barResDiff_comm {M : MonData} {Y : Type} (decY : DecidableEq Y)
    (w : (amalgMon M Y decY).carrier) (n : Nat)
    (u : FreeAb (M.carrier × BarTuple M (n + 2)) (prodDecEq M.decEq (barTupleDecEq M (n + 2)))) :
    freeAbExtend (decα := prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY (n + 2)))
      (amalgResDiffBasis M Y decY (n + 1))
      (pushM (decB := barTupleDecEq M (n + 2)) (decB' := splitBasisDecEq M Y decY (n + 2)) decY w id u) =
      pushM (decB := barTupleDecEq M (n + 1)) (decB' := splitBasisDecEq M Y decY (n + 1)) decY w (splitIncl M Y n)
        (freeAbExtend (barResDiffBasis M (n + 1)) u) := by
  revert u
  refine freeAbLinear_eq _ _
    ?_ ?_
    ?_ ?_
    ?_
  · intro a b; unfold pushM; rw [freeAbExtend_add, freeAbExtend_add]
  · intro k a; unfold pushM; rw [freeAbExtend_smul, freeAbExtend_smul]
  · intro a b; unfold pushM; rw [freeAbExtend_add, freeAbExtend_add]
  · intro k a; unfold pushM; rw [freeAbExtend_smul, freeAbExtend_smul]
  intro ⟨m, t⟩
  show freeAbExtend (amalgResDiffBasis M Y decY (n + 1)) (freeAbExtend _ (freeAbOf (m, t))) =
       pushM decY w _ (freeAbExtend (barResDiffBasis M (n + 1)) (freeAbOf (m, t)))
  rw [freeAbExtend_of, freeAbExtend_of, freeAbExtend_of]
  have hact : barResDiffBasis M (n + 1) (m, t) = actL m (barResDiffBasis M (n + 1) (M.one, t)) := by
    have h1 := (barRes M).d_actL (n + 1) m (freeAbOf (M.one, t))
    dsimp only [barRes] at h1
    erw [actL_of, M.mul_one, freeAbExtend_of, freeAbExtend_of] at h1
    exact h1
  rw [hact]
  have hpush_act : ∀ {B B' : Type} {decB : DecidableEq B} {decB' : DecidableEq B'} (ι : B → B')
      (v : FreeAb (M.carrier × B) (prodDecEq M.decEq decB)),
      pushM (decB := decB) (decB' := decB') decY w ι (actL m v) =
        pushM (decB := decB) (decB' := decB') decY ((amalgMon M Y decY).mul w (m, [])) ι v := by
    intro B B' decB decB' ι v
    refine freeAbLinear_eq
      (fun x => pushM (decB := decB) (decB' := decB') decY w ι (actL m x))
      (pushM (decB := decB) (decB' := decB') decY ((amalgMon M Y decY).mul w (m, [])) ι)
      (fun a b => by unfold pushM; rw [actL_add, freeAbExtend_add])
      (fun k a => by unfold pushM; rw [actL_smul, freeAbExtend_smul])
      (freeAbExtend_add _) (freeAbExtend_smul _) ?_ v
    intro ⟨m', b⟩
    unfold pushM
    rw [actL_of, freeAbExtend_of, freeAbExtend_of]
    congr 1; apply Prod.ext
    · exact ((amalgMon M Y decY).mul_assoc w (m, []) (m', [])).symm
    · rfl
  cases n with
  | zero =>
      exact (hpush_act Sum.inl (barResDiffBasis M 1 (M.one, t))).symm
  | succ n =>
      exact (hpush_act id (barResDiffBasis M (n + 2) (M.one, t))).symm

private def amalgRes (M : MonData) (Y : Type) (decY : DecidableEq Y) :
    FreeMonRes (amalgMon M Y decY) where
  gen := SplitBasis M Y
  decGen := splitBasisDecEq M Y decY
  d := fun n => freeAbExtend (amalgResDiffBasis M Y decY n)
  d_add := fun n => freeAbExtend_add _
  d_smul := fun n => freeAbExtend_smul _
  d_actL := fun n w u => by
    refine freeAbLinear_eq (fun x => freeAbExtend (amalgResDiffBasis M Y decY n) (actL w x))
      (fun x => actL w (freeAbExtend (amalgResDiffBasis M Y decY n) x))
      (fun a b => by rw [actL_add, freeAbExtend_add]) (fun k a => by rw [actL_smul, freeAbExtend_smul])
      (fun a b => by rw [freeAbExtend_add, actL_add]) (fun k a => by rw [freeAbExtend_smul, actL_smul]) ?_ u
    intro ⟨m, b⟩
    rw [actL_of, freeAbExtend_of, freeAbExtend_of]
    cases n with
    | zero =>
        cases b with
        | inl t =>
            simp only [amalgResDiffBasis, actL_sub]
            apply congrArg (fun z => freeAbSub z _)
            apply congrArg freeAbOf
            apply Prod.ext
            · exact (amalgMon M Y decY).mul_assoc w m _
            · rfl
        | inr y =>
            simp only [amalgResDiffBasis, actL_sub]
            apply congrArg (fun z => freeAbSub z _)
            apply congrArg freeAbOf
            apply Prod.ext
            · exact (amalgMon M Y decY).mul_assoc w m _
            · rfl
    | succ n =>
        cases n with
        | zero =>
            simp only [amalgResDiffBasis]
            exact (pushM_actL decY w m Sum.inl _).symm
        | succ n =>
            simp only [amalgResDiffBasis]
            exact (pushM_actL decY w m id _).symm
  d_sq := fun n u => by
    revert u
    refine freeAbLinear_eq _ (fun _ => freeAbZero)
      ?_ ?_
      (fun _ _ => (freeAbAdd_zero _).symm) (fun k _ => (freeAbSmul_zero k).symm) ?_
    · intro a b; rw [freeAbExtend_add, freeAbExtend_add]
    · intro k a; rw [freeAbExtend_smul, freeAbExtend_smul]
    intro ⟨w, b⟩
    rw [freeAbExtend_of]
    cases n with
    | zero =>
        -- d_0 (d_1 (w, t)) = 0
        simp only [amalgResDiffBasis, pushM, barResDiffBasis, sumFinFreeAb]
        simp only [freeAbZero_add, freeAbExtend_add, freeAbExtend_smul, freeAbExtend_of, M.one_mul]
        have hd0 : ∀ (m : M.carrier) (t : BarTuple M 1),
            amalgResDiffBasis M Y decY 0 ((amalgMon M Y decY).mul w (m, []), Sum.inl t) =
            freeAbSub (freeAbOf (dec := prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY 0)) ((amalgMon M Y decY).mul w (M.mul m (t ⟨0, by omega⟩).1, []), (Fin.elim0 : SplitBasis M Y 0)))
                      (freeAbOf (dec := prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY 0)) ((amalgMon M Y decY).mul w (m, []), (Fin.elim0 : SplitBasis M Y 0))) := by
          intro m t
          dsimp only [amalgResDiffBasis]
          erw [(amalgMon M Y decY).mul_assoc]; rfl
        rw [hd0, hd0]
        have h1 : (barFaceDrop0 b ⟨0, by omega⟩).1 = (b ⟨1, by omega⟩).1 := rfl
        have h2 : (barFaceDropLast b ⟨0, by omega⟩).1 = (b ⟨0, by omega⟩).1 := rfl
        have hmul1 : M.mul M.one (barFaceDropLast b ⟨0, by omega⟩).1 = (b ⟨0, by omega⟩).1 := by
          rw [h2, M.one_mul]
        rw [h1, hmul1]
        have halt2 : altSign (0 + 1 + 1) = 1 := rfl
        rw [halt2, freeAbOne_smul]
        cases hbfm : barFaceMul (Fin.last 0) b with
        | none =>
            have heq : M.mul (b ⟨0, by omega⟩).1 (b ⟨1, by omega⟩).1 = M.one := by
              unfold barFaceMul at hbfm; dsimp only at hbfm
              cases hdec : M.decEq (M.mul (b (Fin.last 0).castSucc).1 (b (Fin.last 0).succ).1) M.one with
              | isTrue h => exact h
              | isFalse h => rw [hdec] at hbfm; cases hbfm
            rw [freeAbExtend_zero, freeAbExtend_zero, heq]
            apply freeAb_ext; intro x
            simp only [freeAbCoeff_add, freeAbCoeff_sub, freeAbCoeff_zero]
            omega
        | some t' =>
            have ht'0 : (t' ⟨0, by omega⟩).1 = M.mul (b ⟨0, by omega⟩).1 (b ⟨1, by omega⟩).1 := by
              unfold barFaceMul at hbfm; dsimp only at hbfm
              cases hdec : M.decEq (M.mul (b (Fin.last 0).castSucc).1 (b (Fin.last 0).succ).1) M.one with
              | isTrue h => rw [hdec] at hbfm; cases hbfm
              | isFalse h =>
                  rw [hdec] at hbfm; injection hbfm with hfun
                  have := congrArg (fun g => (g ⟨0, by omega⟩).1) hfun
                  simpa using this.symm
            have h4 : altSign (↑(Fin.last 0) + 1) = -1 := rfl
            rw [h4, freeAbExtend_smul, freeAbExtend_of, freeAbExtend_smul, freeAbExtend_of, hd0, ht'0, M.one_mul]
            apply freeAb_ext; intro x
            simp only [freeAbCoeff_add, freeAbCoeff_sub, freeAbCoeff_smul, freeAbCoeff_zero]
            omega
    | succ n =>
        -- d_{n+1} (d_{n+2} (w, b)) = 0 via barResDiff_sq M!
        have hstep : amalgResDiffBasis M Y decY (n + 2) (w, b) = pushM decY w id (barResDiffBasis M (n + 2) (M.one, b)) := rfl
        rw [hstep]; erw [pushM_barResDiff_comm decY w n]
        have hsq := barResDiff_sq M (n + 1) (freeAbOf (M.one, b))
        rw [freeAbExtend_of] at hsq
        unfold pushM; rw [hsq, freeAbExtend_zero]
  eps := freeAbAug
  eps_add := freeAbAug_add
  eps_smul := freeAbAug_smul
  eps_actL := freeAbAug_actL
  eps_d := fun u => by
    have h0 : ∀ p, freeAbAug (amalgResDiffBasis M Y decY 0 p) = 0 := by
      intro ⟨w, b⟩
      cases b with
      | inl t =>
          simp only [amalgResDiffBasis, freeAbSub, freeAbNeg]
          rw [freeAbAug_add, freeAbAug_of, freeAbAug_smul, freeAbAug_of]; omega
      | inr y =>
          simp only [amalgResDiffBasis, freeAbSub, freeAbNeg]
          rw [freeAbAug_add, freeAbAug_of, freeAbAug_smul, freeAbAug_of]; omega
    refine freeAb_ind (fun v => freeAbAug (freeAbExtend (amalgResDiffBasis M Y decY 0) v) = 0) ?_ ?_ u
    · rw [freeAbExtend_zero]; rfl
    · intro c x rest ih
      rw [freeAbExtend_add, freeAbExtend_smul, freeAbExtend_of,
          freeAbAug_add, freeAbAug_smul, h0 x, ih]; omega
  sNeg := freeAbOf (dec := prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY 0)) ((M.one, []), Fin.elim0)
  eps_sNeg := freeAbAug_of _
  s := fun n => freeAbExtend (amalgResSBasis M Y decY n)
  s_add := fun n => freeAbExtend_add _
  s_smul := fun n => freeAbExtend_smul _
  s_zero := fun u => by
    revert u
    refine freeAbLinear_eq _ _
      ?_ ?_
      ?_
      ?_
      ?_
    · intro a b; rw [freeAbExtend_add, freeAbExtend_add]
    · intro k a; rw [freeAbExtend_smul, freeAbExtend_smul]
    · intro a b; rw [freeAbAug_add, freeAbAdd_smul]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_add]; omega
    · intro k a; rw [freeAbAug_smul, ← freeAbSmul_smul]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_smul]; exact (Int.mul_sub _ _ _).symm
    intro ⟨w, t⟩
    have ht : t = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst ht
    rw [freeAbExtend_of, freeAbAug_of, freeAbOne_smul]
    simp only [amalgResSBasis, amalgS0, freeAbExtend_add]
    rw [amalgS0Tail_d0 M Y decY (w.1, []) w.2]
    have hmul : (amalgMon M Y decY).mul (w.1, []) (M.one, w.2) = w := by
      rcases w with ⟨m₀, l⟩; simp [amalgMon, amalgMul, M.mul_one]
    rw [hmul]
    have hd0 : freeAbExtend (decα := prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY 1)) (amalgResDiffBasis M Y decY 0)
        (match M.decEq w.1 M.one with
         | isTrue _ => freeAbZero
         | isFalse hne => freeAbOf (dec := prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY 1)) ((M.one, []), Sum.inl (fun _ => ⟨w.1, hne⟩))) =
        freeAbSub (freeAbOf ((w.1, []), Fin.elim0)) (freeAbOf ((M.one, []), Fin.elim0)) := by
      cases M.decEq w.1 M.one with
      | isTrue hw1 =>
          rw [freeAbExtend_zero, hw1]; exact (freeAbSub_self _).symm
      | isFalse hne =>
          rw [freeAbExtend_of]
          simp only [amalgResDiffBasis]
          have h1 : (amalgMon M Y decY).mul (M.one, []) (w.1, []) = (w.1, []) := by
            simp [amalgMon, amalgMul, M.one_mul]
          erw [h1]; rfl
    rw [hd0]
    erw [freeAbAdd_comm, freeAbSub_add_sub]; rfl
  s_succ := fun n u => by
    revert u
    refine freeAbLinear_eq _ (fun x => x)
      ?_
      ?_
      (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · intro a b; rw [freeAbExtend_add, freeAbExtend_add, freeAbExtend_add, freeAbExtend_add]; apply freeAb_ext; intro x; simp only [freeAbCoeff_add]; omega
    · intro k a; rw [freeAbExtend_smul, freeAbExtend_smul, freeAbExtend_smul, freeAbExtend_smul, freeAbSmul_add]
    intro ⟨w, b⟩
    rw [freeAbExtend_of, freeAbExtend_of]
    cases n with
    | zero =>
        cases b with
        | inr y =>
            simp only [amalgResSBasis, freeAbExtend_zero, freeAbZero_add, amalgResDiffBasis]
            rw [freeAbLinear_sub (freeAbExtend (amalgResSBasis M Y decY 0)) (freeAbExtend_add _) (freeAbExtend_smul _),
                freeAbExtend_of, freeAbExtend_of]
            simp only [amalgResSBasis]
            rw [amalgS0_mul_y M Y decY w y]
            apply freeAb_ext; intro x
            simp only [freeAbCoeff_sub, freeAbCoeff_add]; omega
        | inl t =>
            let m := (t ⟨0, Nat.zero_lt_succ 0⟩).1
            have hmt : t = fun _ => ⟨m, (t ⟨0, Nat.zero_lt_succ 0⟩).2⟩ := by
              funext i; have : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega); subst this; rfl
            simp only [amalgResDiffBasis]
            rw [freeAbLinear_sub (freeAbExtend (amalgResSBasis M Y decY 0)) (freeAbExtend_add _) (freeAbExtend_smul _),
                freeAbExtend_of, freeAbExtend_of]
            simp only [amalgResSBasis]
            let r := splitLast w
            have hsub1 : amalgS0 M Y decY ((amalgMon M Y decY).mul w (m, [])) =
                freeAbAdd (amalgS0 M Y decY r.1)
                  (match M.decEq (M.mul r.2 m) M.one with
                   | isTrue _ => freeAbZero
                   | isFalse hne => freeAbOf (r.1, Sum.inl (fun _ => ⟨M.mul r.2 m, hne⟩))) := by
              have hbase := amalgS0_splitLast M Y decY ((amalgMon M Y decY).mul w (m, []))
              have hq := splitLast_mul_M decY w m
              have hq1 : (splitLast ((amalgMon M Y decY).mul w (m, []))).1 = r.1 := by rw [hq]
              have hq2 : (splitLast ((amalgMon M Y decY).mul w (m, []))).2 = M.mul r.2 m := by rw [hq]
              rw [hbase, hq1]
              congr 1
              cases M.decEq (splitLast ((amalgMon M Y decY).mul w (m, []))).2 M.one with
              | isTrue h1 =>
                  cases M.decEq (M.mul r.2 m) M.one with
                  | isTrue _ => rfl
                  | isFalse h2 => exact absurd (hq2.symm.trans h1) h2
              | isFalse h1 =>
                  cases M.decEq (M.mul r.2 m) M.one with
                  | isTrue h2 => exact absurd (hq2.trans h2) h1
                  | isFalse h2 =>
                      dsimp only; congr 1; exact Prod.ext rfl (congrArg Sum.inl (funext fun i => Subtype.ext hq2))
            rw [hsub1, amalgS0_splitLast M Y decY w]
            cases hr : M.decEq r.2 M.one with
            | isTrue hr1 =>
                have hback : r.1 = w := by
                  have hb := splitLast_mul_back decY w
                  dsimp only [r] at hr1 ⊢
                  have hone : (M.one, ([] : List (Y × M.carrier))) = (amalgMon M Y decY).one := rfl
                  erw [hr1, hone, (amalgMon M Y decY).mul_one] at hb
                  exact hb
                simp only [freeAbExtend_zero, freeAbZero_add, freeAbAdd_zero]
                have hmul1 : M.mul r.2 m = m := by rw [hr1, M.one_mul]
                have hdec : (match M.decEq (M.mul r.2 m) M.one with
                    | isTrue _ => freeAbZero
                    | isFalse hne => freeAbOf (dec := prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY 1))
                        (r.1, Sum.inl (fun _ => ⟨M.mul r.2 m, hne⟩))) =
                    freeAbOf (r.1, Sum.inl t) := by
                  cases M.decEq (M.mul r.2 m) M.one with
                  | isTrue h => exact absurd (hmul1.symm.trans h) (t ⟨0, Nat.zero_lt_succ 0⟩).2
                  | isFalse hne =>
                      dsimp only; congr 1; exact Prod.ext rfl (congrArg Sum.inl (by rw [hmt]; funext i; exact Subtype.ext hmul1))
                erw [hdec, hback]
                have hcancel : freeAbSub
                    (freeAbAdd (amalgS0 M Y decY w)
                      (freeAbOf (dec := prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY 1)) (w, Sum.inl t)))
                    (amalgS0 M Y decY w) =
                    freeAbOf (dec := prodDecEq (amalgMon M Y decY).decEq (splitBasisDecEq M Y decY 1)) (w, Sum.inl t) := by
                  apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_add]; omega
                exact hcancel
            | isFalse hne =>
                rw [freeAbExtend_of]
                simp only [amalgResDiffBasis, pushM, barResDiffBasis, sumFinFreeAb]
                rw [freeAbZero_add, freeAbExtend_add, freeAbExtend_add, freeAbExtend_of,
                    freeAbExtend_smul, freeAbExtend_of, M.one_mul]
                have hd0_1 : (amalgMon M Y decY).mul r.1 ((barCons ⟨r.2, hne⟩ t ⟨0, by omega⟩).1, []) = w := by
                  have h0 : (barCons ⟨r.2, hne⟩ t ⟨0, by omega⟩).1 = r.2 := by simp [barCons]
                  rw [h0]; exact splitLast_mul_back decY w
                have hd0_2 : barFaceDrop0 (barCons ⟨r.2, hne⟩ t) = t := barFaceDrop0_barCons ⟨r.2, hne⟩ t
                have hdl : barFaceDropLast (barCons ⟨r.2, hne⟩ t) = fun _ => ⟨r.2, hne⟩ := by
                  funext i; have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega); subst hi
                  simp [barFaceDropLast, barCons]
                have hmul_one : (amalgMon M Y decY).mul r.1 (M.one, []) = r.1 := (amalgMon M Y decY).mul_one r.1
                rw [hd0_1, hd0_2, hdl, hmul_one]
                have _ := hr
                dsimp only [r] at hmul_one ⊢
                have ha1 : altSign (↑(Fin.last 0) + 1) = -1 := rfl
                have ha2 : altSign (1 + 1) = 1 := rfl
                rw [ha1, ha2, freeAbOne_smul]
                unfold barFaceMul; dsimp only
                have h1 : (barCons ⟨(splitLast w).2, hne⟩ t (Fin.last 0).castSucc).1 = (splitLast w).2 := by simp [barCons]
                have h2 : (barCons ⟨(splitLast w).2, hne⟩ t (Fin.last 0).succ).1 = m := by simp [barCons, m]
                rw [h1, h2]
                cases M.decEq (M.mul (splitLast w).2 m) M.one with
                | isTrue _ =>
                    dsimp only
                    rw [freeAbExtend_zero]
                    apply freeAb_ext; intro x
                    simp only [freeAbCoeff_add, freeAbCoeff_sub, freeAbCoeff_zero]; omega
                | isFalse hne' =>
                    dsimp only
                    rw [freeAbExtend_smul, freeAbExtend_of, hmul_one]
                    have ht' : (fun j : Fin 1 =>
                      if j.val < (Fin.last 0).val then barCons ⟨(splitLast w).2, hne⟩ t j.castSucc
                      else if j.val = (Fin.last 0).val then ⟨M.mul (splitLast w).2 m, hne'⟩
                      else barCons ⟨(splitLast w).2, hne⟩ t j.succ) = fun _ => ⟨M.mul (splitLast w).2 m, hne'⟩ := by
                      funext j; simp
                    rw [ht']
                    apply freeAb_ext; intro x
                    simp only [freeAbCoeff_add, freeAbCoeff_sub, freeAbCoeff_smul]; omega
    | succ n =>
        -- Degree n + 2 ≥ 2: reduce directly to barRes M's s_succ via pushM!
        let r := splitLast w
        have hback : (amalgMon M Y decY).mul r.1 (r.2, []) = w := splitLast_mul_back decY w
        have hsd : freeAbExtend (amalgResSBasis M Y decY (n + 1)) (amalgResDiffBasis M Y decY (n + 1) (w, b)) =
            pushM decY r.1 id (freeAbExtend (barResSBasis M (n + 1)) (barResDiffBasis M (n + 1) (r.2, b))) := by
          have hd_eq : amalgResDiffBasis M Y decY (n + 1) (w, b) =
              pushM (decB := barTupleDecEq M (n + 1)) (decB' := splitBasisDecEq M Y decY (n + 1)) decY r.1 (splitIncl M Y n) (barResDiffBasis M (n + 1) (r.2, b)) := by
            have hact : barResDiffBasis M (n + 1) (r.2, b) = actL r.2 (barResDiffBasis M (n + 1) (M.one, b)) := by
              have h1 := (barRes M).d_actL (n + 1) r.2 (freeAbOf (M.one, b))
              dsimp only [barRes] at h1
              erw [actL_of, M.mul_one, freeAbExtend_of, freeAbExtend_of] at h1; exact h1
            rw [hact]
            have hpush_act : ∀ {B B' : Type} {decB : DecidableEq B} {decB' : DecidableEq B'} (ι : B → B')
                (v : FreeAb (M.carrier × B) (prodDecEq M.decEq decB)),
                pushM (decB := decB) (decB' := decB') decY r.1 ι (actL (decG := decB) r.2 v) =
                pushM (decB := decB) (decB' := decB') decY w ι v := by
              intro B B' decB decB' ι v
              refine freeAbLinear_eq (fun x => pushM decY r.1 ι (actL r.2 x)) (pushM decY w ι)
                (fun a b => by unfold pushM; rw [actL_add, freeAbExtend_add])
                (fun k a => by unfold pushM; rw [actL_smul, freeAbExtend_smul])
                (freeAbExtend_add _) (freeAbExtend_smul _) ?_ v
              intro ⟨m', g⟩
              show freeAbExtend _ (actL r.2 (freeAbOf (m', g))) = freeAbExtend _ (freeAbOf (m', g))
              rw [actL_of, freeAbExtend_of, freeAbExtend_of]
              dsimp only
              have hmul_m : (M.mul r.2 m', ([] : List (Y × M.carrier))) =
                  (amalgMon M Y decY).mul (r.2, []) (m', []) := rfl
              have hassoc : (amalgMon M Y decY).mul ((amalgMon M Y decY).mul r.1 (r.2, [])) (m', []) =
                  (amalgMon M Y decY).mul r.1 ((amalgMon M Y decY).mul (r.2, []) (m', [])) :=
                (amalgMon M Y decY).mul_assoc r.1 (r.2, []) (m', [])
              rw [hmul_m, ← hassoc, hback]
            cases n with
            | zero =>
                exact (hpush_act (decB := barTupleDecEq M 1) (decB' := splitBasisDecEq M Y decY 1)
                  Sum.inl (barResDiffBasis M 1 (M.one, b))).symm
            | succ n =>
                exact (hpush_act (decB := barTupleDecEq M (n + 2)) (decB' := splitBasisDecEq M Y decY (n + 2))
                  id (barResDiffBasis M (n + 2) (M.one, b))).symm
          rw [hd_eq]
          -- Prove s_{n+1} ∘ pushM r.1 ι = pushM r.1 id ∘ barResSBasis M (n+1)
          -- Note: splitLast (r.1 * (m, [])) = (r.1, m) because r.1 ends in M.one!
          have hsplit_r1 : ∀ (m : M.carrier), splitLast ((amalgMon M Y decY).mul r.1 (m, [])) = (r.1, m) := by
            intro m
            have h1 := splitLast_mul_M decY r.1 m
            have hr1_split : splitLast r.1 = (r.1, M.one) := by
              dsimp only [r]
              rcases w with ⟨m₀, l⟩
              cases l with
              | nil => rfl
              | cons p ps =>
                  simp only [splitLast]
                  have hdecomp : ∀ (xs : List (Y × M.carrier)), xs ≠ [] →
                      ∃ (pref : List (Y × M.carrier)) (y : Y) (m' : M.carrier),
                        stripLast (M := M) xs = (pref ++ [(y, M.one)], m') := by
                    intro xs; induction xs with
                    | nil => intro h; exact absurd rfl h
                    | cons a as ih =>
                        intro _; cases as with
                        | nil => rcases a with ⟨y, m'⟩; exact ⟨[], y, m', rfl⟩
                        | cons b bs =>
                            obtain ⟨pref, y, m', h2⟩ := ih (List.cons_ne_nil _ _)
                            refine ⟨a :: pref, y, m', ?_⟩
                            show (a :: (stripLast (M := M) (b :: bs)).1, (stripLast (M := M) (b :: bs)).2) = _
                            rw [h2]; rfl
                  obtain ⟨pref, y, m', hst⟩ := hdecomp (p :: ps) (List.cons_ne_nil _ _)
                  rw [hst]
                  cases hpref : pref ++ [(y, M.one)] with
                  | nil => cases pref <;> simp at hpref
                  | cons q qs =>
                      simp only [← hpref, stripLast_append_single]
            rw [hr1_split, M.one_mul] at h1
            exact h1
          have hs_comm : ∀ (v : FreeAb (M.carrier × BarTuple M (n + 1)) (prodDecEq M.decEq (barTupleDecEq M (n + 1)))),
              freeAbExtend (amalgResSBasis M Y decY (n + 1)) (pushM (decB := barTupleDecEq M (n + 1)) (decB' := splitBasisDecEq M Y decY (n + 1)) decY r.1 (splitIncl M Y n) v) =
              pushM (decB := barTupleDecEq M (n + 2)) (decB' := splitBasisDecEq M Y decY (n + 2)) decY r.1 id (freeAbExtend (barResSBasis M (n + 1)) v) := by
            intro v
            revert v
            refine freeAbLinear_eq _ _
              ?_ ?_
              ?_ ?_
              ?_
            · intro a b; unfold pushM; rw [freeAbExtend_add, freeAbExtend_add]
            · intro k a; unfold pushM; rw [freeAbExtend_smul, freeAbExtend_smul]
            · intro a b; unfold pushM; rw [freeAbExtend_add, freeAbExtend_add]
            · intro k a; unfold pushM; rw [freeAbExtend_smul, freeAbExtend_smul]
            intro ⟨m, t⟩
            unfold pushM
            rw [freeAbExtend_of, freeAbExtend_of, freeAbExtend_of]
            cases n with
            | zero =>
                simp only [splitIncl, amalgResSBasis, barResSBasis]
                generalize hq : splitLast ((amalgMon M Y decY).mul r.1 (m, [])) = q
                have hq' : q = (r.1, m) := hq.symm.trans (hsplit_r1 m)
                subst hq'
                cases M.decEq m M.one with
                | isTrue _ => exact (freeAbExtend_zero _).symm
                | isFalse hne =>
                    rw [freeAbExtend_of]
                    have hmul1 : (amalgMon M Y decY).mul r.1 (M.one, []) = r.1 := (amalgMon M Y decY).mul_one r.1
                    rw [hmul1]; rfl
            | succ n =>
                simp only [splitIncl, amalgResSBasis, barResSBasis]
                generalize hq : splitLast ((amalgMon M Y decY).mul r.1 (m, [])) = q
                have hq' : q = (r.1, m) := hq.symm.trans (hsplit_r1 m)
                subst hq'
                cases M.decEq m M.one with
                | isTrue _ => exact (freeAbExtend_zero _).symm
                | isFalse hne =>
                    rw [freeAbExtend_of]
                    have hmul1 : (amalgMon M Y decY).mul r.1 (M.one, []) = r.1 := (amalgMon M Y decY).mul_one r.1
                    rw [hmul1]; rfl
          exact hs_comm (barResDiffBasis M (n + 1) (r.2, b))
        have hds : freeAbExtend (amalgResDiffBasis M Y decY (n + 2)) (amalgResSBasis M Y decY (n + 2) (w, b)) =
            pushM decY r.1 id (freeAbExtend (barResDiffBasis M (n + 2)) (barResSBasis M (n + 2) (r.2, b))) := by
          simp only [amalgResSBasis, barResSBasis]
          cases hr2 : M.decEq r.2 M.one with
          | isTrue _ => unfold pushM; erw [freeAbExtend_zero]
          | isFalse hne =>
              erw [freeAbExtend_of, freeAbExtend_of]
              rfl
        rw [hsd, hds]
        unfold pushM
        erw [← freeAbExtend_add]
        have hbar' : freeAbAdd
            (freeAbExtend (barResDiffBasis M (n + 2)) (barResSBasis M (n + 2) (r.2, b)))
            (freeAbExtend (barResSBasis M (n + 1)) (barResDiffBasis M (n + 1) (r.2, b))) =
            freeAbOf (dec := prodDecEq M.decEq (barTupleDecEq M (n + 2))) (r.2, b) := by
          have hbar := (barRes M).s_succ (n + 1) (freeAbOf (dec := prodDecEq M.decEq (barTupleDecEq M (n + 2))) (r.2, b))
          dsimp only [barRes] at hbar
          erw [freeAbExtend_of, freeAbExtend_of] at hbar
          exact hbar
        rw [hbar']; erw [freeAbExtend_of]; dsimp only [id]; rw [hback]; rfl

private def splitCx (M : MonData) (Y : Type) (decY : DecidableEq Y) : FreeChainCx :=
  coinvCx (amalgRes M Y decY)

private theorem splitCx_isSplit (M : MonData) (Y : Type) (decY : DecidableEq Y) :
    IsSplitComplex M Y (splitCx M Y decY) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro t
    dsimp only [splitCx, coinvCx, amalgRes] at *
    erw [freeAbExtend_of, freeAbExtend_of]
    simp only [amalgResDiffBasis]
    unfold barDiffBasis
    simp only [sumFinFreeAb, altSign, freeAbAdd_zero]
    have h1 : barFaceDrop0 t = Fin.elim0 := funext (fun i => Fin.elim0 i)
    have h2 : barFaceDropLast t = Fin.elim0 := funext (fun i => Fin.elim0 i)
    rw [h1, h2]; rfl
  · intro y
    dsimp only [splitCx, coinvCx, amalgRes] at *
    erw [freeAbExtend_of, freeAbExtend_of]
    simp only [amalgResDiffBasis]
    erw [coinv_sub, coinv_of, freeAbSub_self]; rfl
  · intro t
    dsimp only [splitCx, coinvCx, amalgRes] at *
    erw [freeAbExtend_of, freeAbExtend_of]
    simp only [amalgResDiffBasis]
    have hcp : ∀ (v : FreeAb (M.carrier × BarTuple M 1) (prodDecEq M.decEq (barTupleDecEq M 1))),
        coinv (pushM decY (M.one, []) Sum.inl v) =
        freeAbExtend (fun t' => freeAbOf (dec := splitBasisDecEq M Y decY 1) (Sum.inl t')) (coinv v) := by
      intro v
      revert v
      refine freeAbLinear_eq _ _
        ?_ ?_
        ?_ ?_ ?_
      · intro a b; unfold pushM; erw [freeAbExtend_add, coinv_add]
      · intro k a; unfold pushM; erw [freeAbExtend_smul, coinv_smul]
      · intro a b; erw [coinv_add, freeAbExtend_add]; rfl
      · intro k a; erw [coinv_smul, freeAbExtend_smul]; rfl
      intro ⟨m, s⟩
      show coinv (freeAbExtend _ (freeAbOf (m, s))) = freeAbExtend _ (coinv (freeAbOf (m, s)))
      erw [freeAbExtend_of, coinv_of, coinv_of, freeAbExtend_of]; rfl
    erw [hcp]
    have hbar : coinv (barResDiffBasis M 1 (M.one, t)) = barDiffBasis M 1 t := by
      unfold barResDiffBasis barDiffBasis
      rw [coinv_add, coinv_add, coinv_of, coinv_smul, coinv_of,
          sumFinFreeAb_map coinv coinv_add coinv_smul]
      congr 1; congr 1; apply sumFinFreeAb_congr; intro i
      cases barFaceMul i t with | none => rfl | some t' => rw [coinv_smul, coinv_of]
    rw [hbar]
    funext s
    have hcoeff_inl : ∀ (v : FreeAb (BarTuple M 1) (barTupleDecEq M 1)),
        freeAbCoeff (freeAbExtend (fun t' => freeAbOf (dec := splitBasisDecEq M Y decY 1) (Sum.inl t')) v) s =
        match s with | Sum.inl t' => freeAbCoeff v t' | Sum.inr _ => 0 := by
      intro v
      refine freeAb_ind (fun u => freeAbCoeff (freeAbExtend (fun t' => freeAbOf (dec := splitBasisDecEq M Y decY 1) (Sum.inl t')) u) s =
          match s with | Sum.inl t' => freeAbCoeff u t' | Sum.inr _ => 0) ?_ ?_ v
      · cases s <;> rfl
      · intro c x rest ih
        erw [freeAbExtend_add, freeAbExtend_smul, freeAbExtend_of,
            freeAbCoeff_add, freeAbCoeff_smul, freeAbCoeff_of, ih]
        cases s with
        | inl t' =>
            dsimp only at ih ⊢
            by_cases h : x = t'
            · subst h; erw [freeAbCoeff_add, freeAbCoeff_smul, freeAbCoeff_of, if_pos rfl, if_pos rfl]
            · erw [freeAbCoeff_add, freeAbCoeff_smul, freeAbCoeff_of, if_neg (fun heq => h (Sum.inl.inj heq)), if_neg h]
        | inr y => simp
    exact hcoeff_inl (barDiffBasis M 1 t)
  · intro n t
    dsimp only [splitCx, coinvCx, amalgRes] at *
    erw [freeAbExtend_of, freeAbExtend_of]
    simp only [amalgResDiffBasis]
    have hcp : ∀ (v : FreeAb (M.carrier × BarTuple M (n + 2)) (prodDecEq M.decEq (barTupleDecEq M (n + 2)))),
        coinv (pushM decY (M.one, []) id v) = coinv v := by
      intro v
      revert v
      refine freeAbLinear_eq _ coinv
        ?_ ?_
        coinv_add coinv_smul ?_
      · intro a b; unfold pushM; erw [freeAbExtend_add, coinv_add]
      · intro k a; unfold pushM; erw [freeAbExtend_smul, coinv_smul]
      intro ⟨m, s⟩
      show coinv (freeAbExtend _ (freeAbOf (m, s))) = coinv (freeAbOf (m, s))
      erw [freeAbExtend_of, coinv_of]
    erw [hcp]
    have hbar : coinv (barResDiffBasis M (n + 2) (M.one, t)) = barDiffBasis M (n + 2) t := by
      unfold barResDiffBasis barDiffBasis
      rw [coinv_add, coinv_add, coinv_of, coinv_smul, coinv_of,
          sumFinFreeAb_map coinv coinv_add coinv_smul]
      congr 1; congr 1; apply sumFinFreeAb_congr; intro i
      cases barFaceMul i t with | none => rfl | some t' => rw [coinv_smul, coinv_of]
    rw [hbar]; rfl

/-- Core splitting equivalence: `B_*(M') ≃ Split(M, Y)`! -/
private theorem barCx_amalg_equiv_split (M : MonData) (Y : Type) (decY : DecidableEq Y) :
    ChainHomotopyEquiv (barCx (amalgMon M Y decY)) (splitCx M Y decY) := by
  rw [← coinvCx_barRes_eq (amalgMon M Y decY)]
  exact freeMonRes_coinv_equiv (barRes (amalgMon M Y decY)) (amalgRes M Y decY)

/-! ### Suspension Resolution `suspRes X` & Part 4 (`B_*(J(X)) ≃ C_*(Σ X)`) -/

private def suspResDiffBasis (X : PtSet) :
    ∀ n, (james X).carrier × SuspBasis X (n + 1) →
         FreeAb ((james X).carrier × SuspBasis X n)
           (prodDecEq (james X).decEq (suspBasisDecEq X n))
  | 0, (w, x) => freeAbSub (freeAbOf ((james X).mul w [x], ())) (freeAbOf (w, ()))
  | _ + 1, (_, e) => Empty.elim e

private def suspResS0 (X : PtSet) :
    List (NonPt X) → FreeAb ((james X).carrier × SuspBasis X 1)
      (prodDecEq (james X).decEq (suspBasisDecEq X 1))
  | [] => freeAbZero
  | x :: xs => freeAbAdd (freeAbOf ([], x)) (actL (M := james X) [x] (suspResS0 X xs))

private theorem suspResS0_d0 (X : PtSet) :
    ∀ (w : List (NonPt X)),
      freeAbExtend (suspResDiffBasis X 0) (suspResS0 X w) =
        freeAbSub (freeAbOf (w, ())) (freeAbOf ([], ()))
  | [] => (freeAbSub_self _).symm
  | x :: xs => by
      simp only [suspResS0, freeAbExtend_add, freeAbExtend_of, suspResDiffBasis]
      have hd_act : ∀ (u : FreeAb ((james X).carrier × SuspBasis X 1) (prodDecEq (james X).decEq (suspBasisDecEq X 1))),
          freeAbExtend (suspResDiffBasis X 0) (actL (M := james X) [x] u) =
          actL (M := james X) [x] (freeAbExtend (suspResDiffBasis X 0) u) := by
        intro u
        revert u
        refine freeAbLinear_eq _ _
          ?_ ?_
          ?_ ?_ ?_
        · intro a b; erw [actL_add, freeAbExtend_add]
        · intro k a; erw [actL_smul, freeAbExtend_smul]
        · intro a b; erw [freeAbExtend_add, actL_add]
        · intro k a; erw [freeAbExtend_smul, actL_smul]
        intro ⟨w', y⟩
        erw [actL_of, freeAbExtend_of, freeAbExtend_of]
        simp only [suspResDiffBasis]
        erw [actL_sub, actL_of, actL_of]
        rfl
      rw [hd_act, suspResS0_d0 X xs]
      erw [actL_sub, actL_of, actL_of]
      have h1 : (james X).mul [x] xs = x :: xs := rfl
      have h2 : (james X).mul [x] [] = [x] := rfl
      have h3 : (james X).mul [] [x] = [x] := rfl
      rw [h1, h2, h3]
      erw [freeAbAdd_comm, freeAbSub_add_sub]; rfl

private theorem suspResS0_append_single (X : PtSet) (x : NonPt X) :
    ∀ (w : List (NonPt X)),
      suspResS0 X (w ++ [x]) = freeAbAdd (suspResS0 X w) (freeAbOf (w, x))
  | [] => by
      simp only [List.nil_append, suspResS0]
      erw [actL_zero, freeAbAdd_zero]
  | y :: ys => by
      simp only [List.cons_append, suspResS0]
      rw [suspResS0_append_single X x ys]
      erw [actL_add, actL_of, freeAbAdd_assoc]
      rfl

private def suspResSBasis (X : PtSet) :
    ∀ n, (james X).carrier × SuspBasis X n →
         FreeAb ((james X).carrier × SuspBasis X (n + 1))
           (prodDecEq (james X).decEq (suspBasisDecEq X (n + 1)))
  | 0, (w, ()) => suspResS0 X w
  | _ + 1, _ => freeAbZero

private def suspRes (X : PtSet) : FreeMonRes (james X) where
  gen := SuspBasis X
  decGen := suspBasisDecEq X
  d := fun n => freeAbExtend (suspResDiffBasis X n)
  d_add := fun n => freeAbExtend_add _
  d_smul := fun n => freeAbExtend_smul _
  d_actL := fun n w u => by
    revert u
    refine freeAbLinear_eq _ _
      ?_ ?_
      ?_ ?_ ?_
    · intro a b; rw [actL_add, freeAbExtend_add]
    · intro k a; rw [actL_smul, freeAbExtend_smul]
    · intro a b; rw [freeAbExtend_add, actL_add]
    · intro k a; rw [freeAbExtend_smul, actL_smul]
    intro ⟨m, b⟩
    rw [actL_of, freeAbExtend_of, freeAbExtend_of]
    cases n with
    | zero =>
        simp only [suspResDiffBasis, actL_sub]
        exact congrArg (fun z => freeAbSub (freeAbOf (z, ())) _) ((james X).mul_assoc w m [b])
    | succ _ => exact Empty.elim b
  d_sq := fun n u => by
    revert u
    refine freeAbLinear_eq _ (fun _ => freeAbZero)
      ?_ ?_
      (fun _ _ => (freeAbAdd_zero _).symm) (fun k _ => (freeAbSmul_zero k).symm) ?_
    · intro a b; rw [freeAbExtend_add, freeAbExtend_add]
    · intro k a; rw [freeAbExtend_smul, freeAbExtend_smul]
    intro ⟨_, b⟩; exact Empty.elim b
  eps := freeAbAug
  eps_add := freeAbAug_add
  eps_smul := freeAbAug_smul
  eps_actL := freeAbAug_actL
  eps_d := fun u => by
    have h0 : ∀ p, freeAbAug (suspResDiffBasis X 0 p) = 0 := by
      intro ⟨w, x⟩
      simp only [suspResDiffBasis, freeAbSub, freeAbNeg]
      rw [freeAbAug_add, freeAbAug_of, freeAbAug_smul, freeAbAug_of]; omega
    refine freeAb_ind (fun v => freeAbAug (freeAbExtend (suspResDiffBasis X 0) v) = 0) rfl ?_ u
    intro c x rest ih
    rw [freeAbExtend_add, freeAbExtend_smul, freeAbExtend_of,
        freeAbAug_add, freeAbAug_smul, h0 x, ih]; omega
  sNeg := freeAbOf (dec := prodDecEq (james X).decEq (suspBasisDecEq X 0)) ([], ())
  eps_sNeg := freeAbAug_of _
  s := fun n => freeAbExtend (suspResSBasis X n)
  s_add := fun n => freeAbExtend_add _
  s_smul := fun n => freeAbExtend_smul _
  s_zero := fun u => by
    revert u
    refine freeAbLinear_eq _ _
      ?_ ?_
      ?_
      ?_
      ?_
    · intro a b; rw [freeAbExtend_add, freeAbExtend_add]
    · intro k a; rw [freeAbExtend_smul, freeAbExtend_smul]
    · intro a b; rw [freeAbAug_add, freeAbAdd_smul]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_add]; omega
    · intro k a; rw [freeAbAug_smul, ← freeAbSmul_smul]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_smul]; exact (Int.mul_sub _ _ _).symm
    intro ⟨w, u0⟩
    cases u0
    rw [freeAbExtend_of, freeAbAug_of, freeAbOne_smul]
    exact suspResS0_d0 X w
  s_succ := fun n u => by
    revert u
    refine freeAbLinear_eq _ (fun x => x)
      ?_
      ?_
      (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · intro a b; rw [freeAbExtend_add, freeAbExtend_add, freeAbExtend_add, freeAbExtend_add]; apply freeAb_ext; intro x; simp only [freeAbCoeff_add]; omega
    · intro k a; rw [freeAbExtend_smul, freeAbExtend_smul, freeAbExtend_smul, freeAbExtend_smul, freeAbSmul_add]
    intro ⟨w, b⟩
    cases n with
    | zero =>
        rw [freeAbExtend_of, freeAbExtend_of]
        simp only [suspResSBasis, freeAbExtend_zero, freeAbZero_add, suspResDiffBasis]
        rw [freeAbLinear_sub (freeAbExtend (suspResSBasis X 0)) (freeAbExtend_add _) (freeAbExtend_smul _),
            freeAbExtend_of, freeAbExtend_of]
        have hmul : (james X).mul w [b] = List.append w [b] := rfl
        rw [hmul]
        simp only [suspResSBasis]
        erw [suspResS0_append_single]
        apply freeAb_ext; intro x
        simp only [freeAbCoeff_sub, freeAbCoeff_add]; omega
    | succ _ => exact Empty.elim b

private theorem coinvCx_suspRes_eq (X : PtSet) : coinvCx (suspRes X) = suspCx X := by
  have hd : (coinvCx (suspRes X)).d = (suspCx X).d := by
    funext n u
    dsimp only [coinvCx, suspRes, suspCx] at *
    revert u
    refine freeAbLinear_eq _ (fun _ => freeAbZero) (freeAbExtend_add _) (freeAbExtend_smul _)
      (fun _ _ => (freeAbAdd_zero _).symm) (fun k _ => (freeAbSmul_zero k).symm) ?_
    intro b
    erw [freeAbExtend_of]
    cases n with
    | zero =>
        show coinv (freeAbExtend (suspResDiffBasis X 0) (freeAbOf ([], b))) = freeAbZero
        rw [freeAbExtend_of]; simp only [suspResDiffBasis]
        erw [coinv_sub, coinv_of, freeAbSub_self]
    | succ _ => exact Empty.elim b
  unfold coinvCx suspRes suspCx
  congr 1

private theorem part4_james_susp_equiv :
    ∀ (X : PtSet),
      ∃ (BJX : FreeChainCx),
        IsBarComplex (james X) BJX ∧
        ChainHomotopyEquiv BJX (suspCx X) := by
  intro X
  refine ⟨barCx (james X), barCx_isBar (james X), ?_⟩
  rw [← coinvCx_barRes_eq (james X), ← coinvCx_suspRes_eq X]
  exact freeMonRes_coinv_equiv (barRes (james X)) (suspRes X)

/-! ## Section 8: Mapping Cone, Homotopy Invariance, Cone-Split Equivalence & Part 5 -/

/-! ### Chain Homotopy Equivalence Symmetry and Transitivity -/

private def chainHomotopyZero {C D : FreeChainCx} (F : ChainMap C D) : ChainHomotopy F F where
  h := fun _ _ => freeAbZero
  h_add := fun _ _ _ => (freeAbAdd_zero _).symm
  h_smul := fun _ k _ => (freeAbSmul_zero k).symm
  hom_zero := fun u => by
    rw [freeAbLinear_zero (D.d 0) (D.d_smul 0), freeAbSub_self]
  hom_succ := fun n u => by
    rw [freeAbLinear_zero (D.d (n + 1)) (D.d_smul (n + 1)), freeAbAdd_zero, freeAbSub_self]

private def chainHomotopyTrans {C D : FreeChainCx} {F G K : ChainMap C D}
    (h₁ : ChainHomotopy F G) (h₂ : ChainHomotopy G K) : ChainHomotopy F K where
  h := fun n u => freeAbAdd (h₁.h n u) (h₂.h n u)
  h_add := fun n u v => by
    rw [h₁.h_add, h₂.h_add]
    apply freeAb_ext; intro x; simp only [freeAbCoeff_add]; omega
  h_smul := fun n k u => by
    rw [h₁.h_smul, h₂.h_smul, freeAbSmul_add]
  hom_zero := fun u => by
    rw [D.d_add, h₁.hom_zero, h₂.hom_zero]
    apply freeAb_ext; intro x; simp only [freeAbCoeff_add, freeAbCoeff_sub]; omega
  hom_succ := fun n u => by
    rw [D.d_add]
    have h1 := h₁.hom_succ n u
    have h2 := h₂.hom_succ n u
    apply freeAb_ext; intro x
    have c1 := congrArg (fun z => freeAbCoeff z x) h1
    have c2 := congrArg (fun z => freeAbCoeff z x) h2
    simp only [freeAbCoeff_add, freeAbCoeff_sub] at c1 c2 ⊢
    omega

private def chainHomotopyWhiskerLeft {C D E : FreeChainCx} (L : ChainMap D E)
    {F G : ChainMap C D} (H : ChainHomotopy F G) :
    ChainHomotopy (chainMapComp L F) (chainMapComp L G) where
  h := fun n u => L.f (n + 1) (H.h n u)
  h_add := fun n u v => by rw [H.h_add, L.f_add]
  h_smul := fun n k u => by rw [H.h_smul, L.f_smul]
  hom_zero := fun u => by
    rw [L.comm, H.hom_zero, freeAbLinear_sub (L.f 0) (L.f_add 0) (L.f_smul 0)]; rfl
  hom_succ := fun n u => by
    rw [L.comm, ← L.f_add, H.hom_succ, freeAbLinear_sub (L.f (n + 1)) (L.f_add (n + 1)) (L.f_smul (n + 1))]; rfl

private def chainHomotopyWhiskerRight {C D E : FreeChainCx}
    {F G : ChainMap D E} (H : ChainHomotopy F G) (R : ChainMap C D) :
    ChainHomotopy (chainMapComp F R) (chainMapComp G R) where
  h := fun n u => H.h n (R.f n u)
  h_add := fun n u v => by rw [R.f_add, H.h_add]
  h_smul := fun n k u => by rw [R.f_smul, H.h_smul]
  hom_zero := fun u => H.hom_zero (R.f 0 u)
  hom_succ := fun n u => by rw [← R.comm]; exact H.hom_succ n (R.f (n + 1) u)

private theorem chainMapComp_id_left {A B : FreeChainCx} (f : ChainMap A B) :
    chainMapComp (chainMapId B) f = f := by cases f; rfl

private theorem chainHomotopyEquiv_symm {C D : FreeChainCx} (h : ChainHomotopyEquiv C D) :
    ChainHomotopyEquiv D C := by
  obtain ⟨F, G, hGF, hFG⟩ := h
  exact ⟨G, F, hFG, hGF⟩

private theorem chainHomotopyEquiv_trans {C D E : FreeChainCx}
    (h₁ : ChainHomotopyEquiv C D) (h₂ : ChainHomotopyEquiv D E) :
    ChainHomotopyEquiv C E := by
  obtain ⟨F₁, G₁, ⟨hGF₁⟩, ⟨hFG₁⟩⟩ := h₁
  obtain ⟨F₂, G₂, ⟨hGF₂⟩, ⟨hFG₂⟩⟩ := h₂
  refine ⟨chainMapComp F₂ F₁, chainMapComp G₁ G₂, ⟨?_⟩, ⟨?_⟩⟩
  · have hA : ChainHomotopy (chainMapComp (chainMapComp G₁ G₂) (chainMapComp F₂ F₁))
                            (chainMapComp G₁ F₁) := by
      have h1 := chainHomotopyWhiskerLeft G₁ (chainHomotopyWhiskerRight hGF₂ F₁)
      rw [chainMapComp_id_left] at h1
      exact h1
    exact chainHomotopyTrans hA hGF₁
  · have hB : ChainHomotopy (chainMapComp (chainMapComp F₂ F₁) (chainMapComp G₁ G₂))
                            (chainMapComp F₂ G₂) := by
      have h1 := chainHomotopyWhiskerLeft F₂ (chainHomotopyWhiskerRight hFG₁ G₂)
      rw [chainMapComp_id_left] at h1
      exact h1
    exact chainHomotopyTrans hB hFG₂

/-! ### Mapping Cone Complex `coneCx fC fD` -/

private def coneBasisDecEq (A C D : FreeChainCx) : ∀ n, DecidableEq (ConeBasis A C D n)
  | 0 => sumDecEq (C.decBasis 0) (D.decBasis 0)
  | n + 1 => sumDecEq (A.decBasis n) (sumDecEq (C.decBasis (n + 1)) (D.decBasis (n + 1)))

private def coneInA {A C D : FreeChainCx} (n : Nat) :
    FreeAb (A.basis n) (A.decBasis n) → FreeAb (ConeBasis A C D (n + 1)) (coneBasisDecEq A C D (n + 1)) :=
  freeAbExtend (fun a => freeAbOf (dec := coneBasisDecEq A C D (n + 1)) (Sum.inl a))

private def coneInC {A C D : FreeChainCx} :
    ∀ n, FreeAb (C.basis n) (C.decBasis n) → FreeAb (ConeBasis A C D n) (coneBasisDecEq A C D n)
  | 0 => freeAbExtend (fun c => freeAbOf (dec := coneBasisDecEq A C D 0) (Sum.inl c))
  | n + 1 => freeAbExtend (fun c => freeAbOf (dec := coneBasisDecEq A C D (n + 1)) (Sum.inr (Sum.inl c)))

private def coneInD {A C D : FreeChainCx} :
    ∀ n, FreeAb (D.basis n) (D.decBasis n) → FreeAb (ConeBasis A C D n) (coneBasisDecEq A C D n)
  | 0 => freeAbExtend (fun d => freeAbOf (dec := coneBasisDecEq A C D 0) (Sum.inr d))
  | n + 1 => freeAbExtend (fun d => freeAbOf (dec := coneBasisDecEq A C D (n + 1)) (Sum.inr (Sum.inr d)))

private theorem coneInA_add {A C D : FreeChainCx} (n : Nat) (u v) :
    coneInA (A := A) (C := C) (D := D) n (freeAbAdd u v) = freeAbAdd (coneInA n u) (coneInA n v) :=
  freeAbExtend_add _ u v

private theorem coneInA_smul {A C D : FreeChainCx} (n : Nat) (k : Int) (u) :
    coneInA (A := A) (C := C) (D := D) n (freeAbSmul k u) = freeAbSmul k (coneInA n u) :=
  freeAbExtend_smul _ k u

private theorem coneInC_add {A C D : FreeChainCx} (n : Nat) (u v) :
    coneInC (A := A) (C := C) (D := D) n (freeAbAdd u v) = freeAbAdd (coneInC n u) (coneInC n v) := by
  cases n <;> exact freeAbExtend_add _ u v

private theorem coneInC_smul {A C D : FreeChainCx} (n : Nat) (k : Int) (u) :
    coneInC (A := A) (C := C) (D := D) n (freeAbSmul k u) = freeAbSmul k (coneInC n u) := by
  cases n <;> exact freeAbExtend_smul _ k u

private theorem coneInD_add {A C D : FreeChainCx} (n : Nat) (u v) :
    coneInD (A := A) (C := C) (D := D) n (freeAbAdd u v) = freeAbAdd (coneInD n u) (coneInD n v) := by
  cases n <;> exact freeAbExtend_add _ u v

private theorem coneInD_smul {A C D : FreeChainCx} (n : Nat) (k : Int) (u) :
    coneInD (A := A) (C := C) (D := D) n (freeAbSmul k u) = freeAbSmul k (coneInD n u) := by
  cases n <;> exact freeAbExtend_smul _ k u

private def coneDiffBasis {A C D : FreeChainCx} (fC : ChainMap A C) (fD : ChainMap A D) :
    ∀ n, ConeBasis A C D (n + 1) → FreeAb (ConeBasis A C D n) (coneBasisDecEq A C D n)
  | 0, Sum.inl a =>
      freeAbSub (coneInC (A := A) (C := C) (D := D) 0 (fC.f 0 (freeAbOf a)))
                (coneInD (A := A) (C := C) (D := D) 0 (fD.f 0 (freeAbOf a)))
  | 0, Sum.inr (Sum.inl c) => coneInC (A := A) (C := C) (D := D) 0 (C.d 0 (freeAbOf c))
  | 0, Sum.inr (Sum.inr d) => coneInD (A := A) (C := C) (D := D) 0 (D.d 0 (freeAbOf d))
  | n + 1, Sum.inl a =>
      freeAbAdd
        (freeAbNeg (coneInA (A := A) (C := C) (D := D) n (A.d n (freeAbOf a))))
        (freeAbSub (coneInC (A := A) (C := C) (D := D) (n + 1) (fC.f (n + 1) (freeAbOf a)))
                   (coneInD (A := A) (C := C) (D := D) (n + 1) (fD.f (n + 1) (freeAbOf a))))
  | n + 1, Sum.inr (Sum.inl c) => coneInC (A := A) (C := C) (D := D) (n + 1) (C.d (n + 1) (freeAbOf c))
  | n + 1, Sum.inr (Sum.inr d) => coneInD (A := A) (C := C) (D := D) (n + 1) (D.d (n + 1) (freeAbOf d))

private theorem coneDiff_inA_zero {A C D : FreeChainCx} (fC : ChainMap A C) (fD : ChainMap A D) (u) :
    freeAbExtend (coneDiffBasis fC fD 0) (coneInA 0 u) =
      freeAbSub (coneInC 0 (fC.f 0 u)) (coneInD 0 (fD.f 0 u)) := by
  revert u
  refine freeAbLinear_eq _ _
    ?_ ?_
    ?_
    ?_
    ?_
  · intro a b; rw [coneInA_add, freeAbExtend_add]
  · intro k a; rw [coneInA_smul, freeAbExtend_smul]
  · intro a b; rw [fC.f_add, fD.f_add, coneInC_add, coneInD_add]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_add]; omega
  · intro k a; rw [fC.f_smul, fD.f_smul, coneInC_smul, coneInD_smul]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_smul]; exact (Int.mul_sub _ _ _).symm
  intro a; unfold coneInA
  erw [freeAbExtend_of]; rfl

private theorem coneDiff_inA_succ {A C D : FreeChainCx} (fC : ChainMap A C) (fD : ChainMap A D) (n : Nat) (u) :
    freeAbExtend (coneDiffBasis fC fD (n + 1)) (coneInA (n + 1) u) =
      freeAbAdd (freeAbNeg (coneInA n (A.d n u)))
        (freeAbSub (coneInC (n + 1) (fC.f (n + 1) u)) (coneInD (n + 1) (fD.f (n + 1) u))) := by
  revert u
  refine freeAbLinear_eq _ _
    ?_ ?_
    ?_
    ?_
    ?_
  · intro a b; rw [coneInA_add, freeAbExtend_add]
  · intro k a; rw [coneInA_smul, freeAbExtend_smul]
  · intro a b; rw [A.d_add, fC.f_add, fD.f_add, coneInA_add, coneInC_add, coneInD_add]; apply freeAb_ext; intro x; simp only [freeAbCoeff_add, freeAbCoeff_sub, freeAbCoeff_neg]; omega
  · intro k a; rw [A.d_smul, fC.f_smul, fD.f_smul, coneInA_smul, coneInC_smul, coneInD_smul, freeAbNeg_smul]; apply freeAb_ext; intro x; simp only [freeAbCoeff_add, freeAbCoeff_sub, freeAbCoeff_neg, freeAbCoeff_smul]; rw [Int.mul_add, Int.mul_sub, Int.mul_neg]
  intro a; unfold coneInA
  erw [freeAbExtend_of]; rfl

private theorem coneDiff_inC {A C D : FreeChainCx} (fC : ChainMap A C) (fD : ChainMap A D) (n : Nat) (u) :
    freeAbExtend (coneDiffBasis fC fD n) (coneInC (n + 1) u) = coneInC n (C.d n u) := by
  revert u
  refine freeAbLinear_eq _ _
    ?_ ?_
    ?_ ?_ ?_
  · intro a b; rw [coneInC_add, freeAbExtend_add]
  · intro k a; rw [coneInC_smul, freeAbExtend_smul]
  · intro a b; rw [C.d_add, coneInC_add]
  · intro k a; rw [C.d_smul, coneInC_smul]
  intro c; unfold coneInC
  erw [freeAbExtend_of]; cases n <;> rfl

private theorem coneDiff_inD {A C D : FreeChainCx} (fC : ChainMap A C) (fD : ChainMap A D) (n : Nat) (u) :
    freeAbExtend (coneDiffBasis fC fD n) (coneInD (n + 1) u) = coneInD n (D.d n u) := by
  revert u
  refine freeAbLinear_eq _ _
    ?_ ?_
    ?_ ?_ ?_
  · intro a b; rw [coneInD_add, freeAbExtend_add]
  · intro k a; rw [coneInD_smul, freeAbExtend_smul]
  · intro a b; rw [D.d_add, coneInD_add]
  · intro k a; rw [D.d_smul, coneInD_smul]
  intro d; unfold coneInD
  erw [freeAbExtend_of]; cases n <;> rfl

private def coneCx {A C D : FreeChainCx} (fC : ChainMap A C) (fD : ChainMap A D) : FreeChainCx where
  basis := ConeBasis A C D
  decBasis := coneBasisDecEq A C D
  d := fun n => freeAbExtend (coneDiffBasis fC fD n)
  d_add := fun n => freeAbExtend_add _
  d_smul := fun n => freeAbExtend_smul _
  d_sq := fun n u => by
    revert u
    refine freeAbLinear_eq _ (fun _ => freeAbZero)
      ?_ ?_
      (fun _ _ => (freeAbAdd_zero _).symm) (fun k _ => (freeAbSmul_zero k).symm) ?_
    · intro a b; rw [freeAbExtend_add, freeAbExtend_add]
    · intro k a; rw [freeAbExtend_smul, freeAbExtend_smul]
    intro x
    rw [freeAbExtend_of]
    cases x with
    | inl a =>
        simp only [coneDiffBasis]
        rw [freeAbExtend_add, freeAbLinear_neg _ (freeAbExtend_smul _),
            freeAbLinear_sub _ (freeAbExtend_add _) (freeAbExtend_smul _),
            coneDiff_inC, coneDiff_inD, fC.comm, fD.comm]
        cases n with
        | zero =>
            rw [coneDiff_inA_zero]
            apply freeAb_ext; intro y; simp only [freeAbCoeff_add, freeAbCoeff_sub, freeAbCoeff_neg, freeAbCoeff_zero]; omega
        | succ n =>
            rw [coneDiff_inA_succ, A.d_sq, freeAbLinear_zero (coneInA n) (coneInA_smul n), freeAbNeg_zero, freeAbZero_add]
            apply freeAb_ext; intro y; simp only [freeAbCoeff_add, freeAbCoeff_sub, freeAbCoeff_neg, freeAbCoeff_zero]; omega
    | inr x =>
        cases x with
        | inl c =>
            simp only [coneDiffBasis]
            rw [coneDiff_inC, C.d_sq, freeAbLinear_zero (coneInC n) (coneInC_smul n)]
        | inr d =>
            simp only [coneDiffBasis]
            rw [coneDiff_inD, D.d_sq, freeAbLinear_zero (coneInD n) (coneInD_smul n)]

private theorem freeAbCoeff_extend_inj {α β : Type} {decα : DecidableEq α} {decβ : DecidableEq β}
    (ι : α → β) (hinj : Function.Injective ι) (u : FreeAb α decα) (b : β) :
    (∀ a, ι a = b → freeAbCoeff (freeAbExtend (fun x => freeAbOf (dec := decβ) (ι x)) u) b = freeAbCoeff u a) ∧
    ((∀ a, ι a ≠ b) → freeAbCoeff (freeAbExtend (fun x => freeAbOf (dec := decβ) (ι x)) u) b = 0) := by
  refine freeAb_ind (fun v =>
    (∀ a, ι a = b → freeAbCoeff (freeAbExtend (fun x => freeAbOf (dec := decβ) (ι x)) v) b = freeAbCoeff v a) ∧
    ((∀ a, ι a ≠ b) → freeAbCoeff (freeAbExtend (fun x => freeAbOf (dec := decβ) (ι x)) v) b = 0))
    ⟨fun _ _ => rfl, fun _ => rfl⟩ ?_ u
  intro c x rest ih
  rw [freeAbExtend_add, freeAbExtend_smul, freeAbExtend_of,
      freeAbCoeff_add, freeAbCoeff_smul, freeAbCoeff_of]
  refine ⟨fun a hab => ?_, fun hne => ?_⟩
  · rw [ih.1 a hab, freeAbCoeff_add, freeAbCoeff_smul, freeAbCoeff_of]
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · have hne' : ι x ≠ b := fun h => hxa (hinj (h.trans hab.symm))
      simp [hxa, hne']
  · rw [ih.2 hne]
    simp [hne x]

private theorem coneCx_isHoPushout {A C D : FreeChainCx} (fC : ChainMap A C) (fD : ChainMap A D) :
    IsHoPushoutCx fC fD (coneCx fC fD) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; funext s
    show freeAbCoeff (freeAbExtend (decα := coneBasisDecEq A C D 1) (coneDiffBasis fC fD 0) (freeAbOf (dec := coneBasisDecEq A C D 1) (Sum.inl a))) s = _
    erw [freeAbExtend_of]; simp only [coneDiffBasis]
    cases s with
    | inl c =>
        have h1 := (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D 0) (Sum.inl : C.basis 0 → ConeBasis A C D 0) (fun _ _ h => Sum.inl.inj h) (fC.f 0 (freeAbOf a)) (Sum.inl c)).1 c rfl
        have h2 := (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D 0) (Sum.inr : D.basis 0 → ConeBasis A C D 0) (fun _ _ h => Sum.inr.inj h) (fD.f 0 (freeAbOf a)) (Sum.inl c)).2 (fun _ h => by cases h)
        dsimp only [coneInC, coneInD, cast]; erw [freeAbCoeff_sub, h1, h2]; exact Int.sub_zero _
    | inr d =>
        have h1 := (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D 0) (Sum.inl : C.basis 0 → ConeBasis A C D 0) (fun _ _ h => Sum.inl.inj h) (fC.f 0 (freeAbOf a)) (Sum.inr d)).2 (fun _ h => by cases h)
        have h2 := (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D 0) (Sum.inr : D.basis 0 → ConeBasis A C D 0) (fun _ _ h => Sum.inr.inj h) (fD.f 0 (freeAbOf a)) (Sum.inr d)).1 d rfl
        dsimp only [coneInC, coneInD, cast]; erw [freeAbCoeff_sub, h1, h2]; exact Int.zero_sub _
  · intro n a; funext s
    show freeAbCoeff (freeAbExtend (decα := coneBasisDecEq A C D (n + 2)) (coneDiffBasis fC fD (n + 1)) (freeAbOf (dec := coneBasisDecEq A C D (n + 2)) (Sum.inl a))) s = _
    erw [freeAbExtend_of]; simp only [coneDiffBasis]
    cases s with
    | inl a' =>
        have hA := (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D (n + 1)) (Sum.inl : A.basis n → ConeBasis A C D (n + 1)) (fun _ _ h => Sum.inl.inj h) (A.d n (freeAbOf a)) (Sum.inl a')).1 a' rfl
        have hC := (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D (n + 1)) (fun c => Sum.inr (Sum.inl c) : C.basis (n + 1) → ConeBasis A C D (n + 1)) (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)) (fC.f (n + 1) (freeAbOf a)) (Sum.inl a')).2 (fun _ h => by cases h)
        have hD := (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D (n + 1)) (fun d => Sum.inr (Sum.inr d) : D.basis (n + 1) → ConeBasis A C D (n + 1)) (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)) (fD.f (n + 1) (freeAbOf a)) (Sum.inl a')).2 (fun _ h => by cases h)
        dsimp only [coneInA, coneInC, coneInD, cast]; erw [freeAbCoeff_add, freeAbCoeff_neg, freeAbCoeff_sub, hA, hC, hD]; simp only [Int.sub_zero, Int.add_zero]
    | inr cd =>
        cases cd with
        | inl c =>
            have hA := (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D (n + 1)) (Sum.inl : A.basis n → ConeBasis A C D (n + 1)) (fun _ _ h => Sum.inl.inj h) (A.d n (freeAbOf a)) (Sum.inr (Sum.inl c))).2 (fun _ h => by cases h)
            have hC := (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D (n + 1)) (fun c => Sum.inr (Sum.inl c) : C.basis (n + 1) → ConeBasis A C D (n + 1)) (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)) (fC.f (n + 1) (freeAbOf a)) (Sum.inr (Sum.inl c))).1 c rfl
            have hD := (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D (n + 1)) (fun d => Sum.inr (Sum.inr d) : D.basis (n + 1) → ConeBasis A C D (n + 1)) (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)) (fD.f (n + 1) (freeAbOf a)) (Sum.inr (Sum.inl c))).2 (fun _ h => by cases h)
            dsimp only [coneInA, coneInC, coneInD, cast]; erw [freeAbCoeff_add, freeAbCoeff_neg, freeAbCoeff_sub, hA, hC, hD]; simp only [Int.sub_zero, Int.neg_zero, Int.zero_add]
        | inr d =>
            have hA := (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D (n + 1)) (Sum.inl : A.basis n → ConeBasis A C D (n + 1)) (fun _ _ h => Sum.inl.inj h) (A.d n (freeAbOf a)) (Sum.inr (Sum.inr d))).2 (fun _ h => by cases h)
            have hC := (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D (n + 1)) (fun c => Sum.inr (Sum.inl c) : C.basis (n + 1) → ConeBasis A C D (n + 1)) (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)) (fC.f (n + 1) (freeAbOf a)) (Sum.inr (Sum.inr d))).2 (fun _ h => by cases h)
            have hD := (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D (n + 1)) (fun d => Sum.inr (Sum.inr d) : D.basis (n + 1) → ConeBasis A C D (n + 1)) (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)) (fD.f (n + 1) (freeAbOf a)) (Sum.inr (Sum.inr d))).1 d rfl
            dsimp only [coneInA, coneInC, coneInD, cast]; erw [freeAbCoeff_add, freeAbCoeff_neg, freeAbCoeff_sub, hA, hC, hD]; simp only [Int.zero_sub, Int.neg_zero, Int.zero_add]
  · intro c; funext s
    dsimp only [coneCx]; erw [freeAbExtend_of]; simp only [coneDiffBasis, coneInC, cast]
    cases s with
    | inl c' => exact (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D 0) (Sum.inl : C.basis 0 → ConeBasis A C D 0) (fun _ _ h => Sum.inl.inj h) (C.d 0 (freeAbOf c)) (Sum.inl c')).1 c' rfl
    | inr d' => exact (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D 0) (Sum.inl : C.basis 0 → ConeBasis A C D 0) (fun _ _ h => Sum.inl.inj h) (C.d 0 (freeAbOf c)) (Sum.inr d')).2 (fun _ h => by cases h)
  · intro d; funext s
    dsimp only [coneCx]; erw [freeAbExtend_of]; simp only [coneDiffBasis, coneInD, cast]
    cases s with
    | inl c' => exact (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D 0) (Sum.inr : D.basis 0 → ConeBasis A C D 0) (fun _ _ h => Sum.inr.inj h) (D.d 0 (freeAbOf d)) (Sum.inl c')).2 (fun _ h => by cases h)
    | inr d' => exact (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D 0) (Sum.inr : D.basis 0 → ConeBasis A C D 0) (fun _ _ h => Sum.inr.inj h) (D.d 0 (freeAbOf d)) (Sum.inr d')).1 d' rfl
  · intro n c; funext s
    dsimp only [coneCx]; erw [freeAbExtend_of]; simp only [coneDiffBasis, coneInC, cast]
    cases s with
    | inl a' => exact (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D (n + 1)) (fun x => Sum.inr (Sum.inl x) : C.basis (n + 1) → ConeBasis A C D (n + 1)) (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)) (C.d (n + 1) (freeAbOf c)) (Sum.inl a')).2 (fun _ h => by cases h)
    | inr cd =>
        cases cd with
        | inl c' => exact (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D (n + 1)) (fun x => Sum.inr (Sum.inl x) : C.basis (n + 1) → ConeBasis A C D (n + 1)) (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)) (C.d (n + 1) (freeAbOf c)) (Sum.inr (Sum.inl c'))).1 c' rfl
        | inr d' => exact (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D (n + 1)) (fun x => Sum.inr (Sum.inl x) : C.basis (n + 1) → ConeBasis A C D (n + 1)) (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)) (C.d (n + 1) (freeAbOf c)) (Sum.inr (Sum.inr d'))).2 (fun _ h => by cases h)
  · intro n d; funext s
    dsimp only [coneCx]; erw [freeAbExtend_of]; simp only [coneDiffBasis, coneInD, cast]
    cases s with
    | inl a' => exact (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D (n + 1)) (fun x => Sum.inr (Sum.inr x) : D.basis (n + 1) → ConeBasis A C D (n + 1)) (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)) (D.d (n + 1) (freeAbOf d)) (Sum.inl a')).2 (fun _ h => by cases h)
    | inr cd =>
        cases cd with
        | inl c' => exact (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D (n + 1)) (fun x => Sum.inr (Sum.inr x) : D.basis (n + 1) → ConeBasis A C D (n + 1)) (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)) (D.d (n + 1) (freeAbOf d)) (Sum.inr (Sum.inl c'))).2 (fun _ h => by cases h)
        | inr d' => exact (freeAbCoeff_extend_inj (decβ := coneBasisDecEq A C D (n + 1)) (fun x => Sum.inr (Sum.inr x) : D.basis (n + 1) → ConeBasis A C D (n + 1)) (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)) (D.d (n + 1) (freeAbOf d)) (Sum.inr (Sum.inr d'))).1 d' rfl

/-! ### Naturality of `suspRes ≃ barRes (james)` along a Cofibration `c : PtCofib A X` -/

private theorem cofib_nonPt {A X : PtSet} (c : PtCofib A X) (a : NonPt A) :
    c.map.toFun a.1 ≠ X.pt := by
  intro h
  have hpt : c.map.toFun a.1 = c.map.toFun A.pt := h.trans c.map.map_pt.symm
  exact a.2 (c.inj hpt)

private def cofibNonPtMap {A X : PtSet} (c : PtCofib A X) (a : NonPt A) : NonPt X :=
  ⟨c.map.toFun a.1, cofib_nonPt c a⟩

private theorem jamesMap_cofib_eq_map {A X : PtSet} (c : PtCofib A X) (w : List (NonPt A)) :
    (jamesMap c.map).toFun w = w.map (cofibNonPtMap c) := by
  induction w with
  | nil => rfl
  | cons a as ih =>
      show List.append ((jamesEta X).toFun (c.map.toFun a.1)) ((jamesMap c.map).toFun as) =
           cofibNonPtMap c a :: as.map (cofibNonPtMap c)
      rw [ih]
      have hne := cofib_nonPt c a
      have heta : (jamesEta X).toFun (c.map.toFun a.1) = [cofibNonPtMap c a] := by
        unfold jamesEta; dsimp only
        cases X.decEq (c.map.toFun a.1) X.pt with
        | isTrue h => exact absurd h hne
        | isFalse _ => rfl
      rw [heta]; rfl

private theorem jamesMap_cofib_ne_nil {A X : PtSet} (c : PtCofib A X)
    (w : (james A).carrier) (hw : w ≠ (james A).one) :
    (jamesMap c.map).toFun w ≠ (james X).one := by
  have hmap : (jamesMap c.map).toFun w = List.map (cofibNonPtMap c) w := jamesMap_cofib_eq_map c w
  rw [hmap]
  cases w with
  | nil => exact absurd rfl hw
  | cons _ _ => exact List.cons_ne_nil _ _

private def suspMapBasis {A X : PtSet} (c : PtCofib A X) : ∀ n, SuspBasis A n → SuspBasis X n
  | 0, () => ()
  | 1, a => cofibNonPtMap c a
  | _ + 2, e => Empty.elim e

private def suspMap {A X : PtSet} (c : PtCofib A X) : ChainMap (suspCx A) (suspCx X) where
  f := fun n => freeAbExtend (fun b => freeAbOf (dec := suspBasisDecEq X n) (suspMapBasis c n b))
  f_add := fun n => freeAbExtend_add _
  f_smul := fun n => freeAbExtend_smul _
  comm := fun n u => by
    show freeAbZero = freeAbExtend _ freeAbZero
    rfl

private def jBarTupleMap {A X : PtSet} (c : PtCofib A X) {n : Nat} (t : BarTuple (james A) n) :
    BarTuple (james X) n :=
  fun i => ⟨(jamesMap c.map).toFun (t i).1, jamesMap_cofib_ne_nil c (t i).1 (t i).2⟩

private theorem barMapBasis_cofib {A X : PtSet} (c : PtCofib A X) (n : Nat) (t : BarTuple (james A) n) :
    barMapBasis (jamesMap c.map) n t = freeAbOf (dec := barTupleDecEq (james X) n) (jBarTupleMap c t) := by
  rw [barMapBasis_eq_proj]
  unfold projNormBasis
  cases checkNonDeg (james X) (fun i => (jamesMap c.map).toFun (t i).1) with
  | isTrue hall => congr 1
  | isFalse hno => exact absurd (fun i => jamesMap_cofib_ne_nil c (t i).1 (t i).2) hno

private def pushBarRes {A X : PtSet} (c : PtCofib A X) (n : Nat) :
    FreeAb ((james A).carrier × BarTuple (james A) n) (prodDecEq (james A).decEq (barTupleDecEq (james A) n)) →
    FreeAb ((james X).carrier × BarTuple (james X) n) (prodDecEq (james X).decEq (barTupleDecEq (james X) n)) :=
  freeAbExtend (fun p => freeAbOf ((jamesMap c.map).toFun p.1, jBarTupleMap c p.2))

private def pushSuspRes {A X : PtSet} (c : PtCofib A X) (n : Nat) :
    FreeAb ((james A).carrier × SuspBasis A n) (prodDecEq (james A).decEq (suspBasisDecEq A n)) →
    FreeAb ((james X).carrier × SuspBasis X n) (prodDecEq (james X).decEq (suspBasisDecEq X n)) :=
  freeAbExtend (fun p => freeAbOf ((jamesMap c.map).toFun p.1, suspMapBasis c n p.2))

private theorem pushBarRes_actL {A X : PtSet} (c : PtCofib A X) (n : Nat) (w : (james A).carrier) (u) :
    pushBarRes c n (actL w u) = actL ((jamesMap c.map).toFun w) (pushBarRes c n u) := by
  refine freeAbLinear_eq (fun x => pushBarRes c n (actL w x)) (fun x => actL ((jamesMap c.map).toFun w) (pushBarRes c n x))
    (fun a b => by unfold pushBarRes; rw [actL_add, freeAbExtend_add]) (fun k a => by unfold pushBarRes; rw [actL_smul, freeAbExtend_smul])
    (fun a b => by unfold pushBarRes; rw [freeAbExtend_add, actL_add]) (fun k a => by unfold pushBarRes; rw [freeAbExtend_smul, actL_smul]) ?_ u
  intro ⟨m, t⟩
  show freeAbExtend _ (actL w (freeAbOf (m, t))) = actL _ (freeAbExtend _ (freeAbOf (m, t)))
  rw [actL_of, freeAbExtend_of, freeAbExtend_of, actL_of, (jamesMap c.map).map_mul]

private theorem pushSuspRes_actL {A X : PtSet} (c : PtCofib A X) (n : Nat) (w : (james A).carrier) (u) :
    pushSuspRes c n (actL w u) = actL ((jamesMap c.map).toFun w) (pushSuspRes c n u) := by
  refine freeAbLinear_eq (fun x => pushSuspRes c n (actL w x)) (fun x => actL ((jamesMap c.map).toFun w) (pushSuspRes c n x))
    (fun a b => by unfold pushSuspRes; rw [actL_add, freeAbExtend_add]) (fun k a => by unfold pushSuspRes; rw [actL_smul, freeAbExtend_smul])
    (fun a b => by unfold pushSuspRes; rw [freeAbExtend_add, actL_add]) (fun k a => by unfold pushSuspRes; rw [freeAbExtend_smul, actL_smul]) ?_ u
  intro ⟨m, b⟩
  show freeAbExtend _ (actL w (freeAbOf (m, b))) = actL _ (freeAbExtend _ (freeAbOf (m, b)))
  rw [actL_of, freeAbExtend_of, freeAbExtend_of, actL_of, (jamesMap c.map).map_mul]

private theorem pushBarRes_d {A X : PtSet} (c : PtCofib A X) (n : Nat) (u) :
    pushBarRes c n ((barRes (james A)).d n u) = (barRes (james X)).d n (pushBarRes c (n + 1) u) := by
  revert u
  refine freeAbLinear_eq _ _
    ?_ ?_
    ?_ ?_ ?_
  · intro a b; dsimp only [pushBarRes, pushSuspRes, barRes, suspRes]; erw [freeAbExtend_add, freeAbExtend_add]
  · intro k a; dsimp only [pushBarRes, pushSuspRes, barRes, suspRes]; erw [freeAbExtend_smul, freeAbExtend_smul]
  · intro a b; dsimp only [pushBarRes, pushSuspRes, barRes, suspRes]; erw [freeAbExtend_add, freeAbExtend_add]
  · intro k a; dsimp only [pushBarRes, pushSuspRes, barRes, suspRes]; erw [freeAbExtend_smul, freeAbExtend_smul]
  intro ⟨w, t⟩
  dsimp only [barRes, pushBarRes]
  erw [freeAbExtend_of, freeAbExtend_of]
  unfold barResDiffBasis
  rw [freeAbExtend_add, freeAbExtend_add, freeAbExtend_of, freeAbExtend_smul, freeAbExtend_of,
      sumFinFreeAb_map _ (freeAbExtend_add _) (freeAbExtend_smul _)]
  congr 1
  · congr 1
    · congr 1; apply Prod.ext
      · exact (jamesMap c.map).map_mul w (t ⟨0, Nat.zero_lt_succ n⟩).1
      · funext i; exact Subtype.ext rfl
    · apply sumFinFreeAb_congr; intro i
      unfold barFaceMul
      have hmul : (jamesMap c.map).toFun ((james A).mul (t i.castSucc).1 (t i.succ).1) =
          (james X).mul ((jBarTupleMap c t) i.castSucc).1 ((jBarTupleMap c t) i.succ).1 :=
        (jamesMap c.map).map_mul _ _
      rw [← hmul]
      cases h1 : (james A).decEq ((james A).mul (t i.castSucc).1 (t i.succ).1) (james A).one with
      | isTrue heq =>
          have h2 : (jamesMap c.map).toFun ((james A).mul (t i.castSucc).1 (t i.succ).1) = (james X).one := by
            rw [heq]; exact (jamesMap c.map).map_one
          cases h2' : (james X).decEq ((jamesMap c.map).toFun ((james A).mul (t i.castSucc).1 (t i.succ).1)) (james X).one with
          | isTrue _ => simp only [h1, h2']; exact freeAbExtend_zero _
          | isFalse hne => exact absurd h2 hne
      | isFalse hne =>
          have h2 := jamesMap_cofib_ne_nil c _ hne
          cases h2' : (james X).decEq ((jamesMap c.map).toFun ((james A).mul (t i.castSucc).1 (t i.succ).1)) (james X).one with
          | isTrue heq => exact absurd heq h2
          | isFalse hne' =>
              simp only [h1, h2']
              erw [freeAbExtend_smul, freeAbExtend_of]
              congr 1; congr 1; apply Prod.ext; rfl
              funext j; apply Subtype.ext
              by_cases hlt : j.val < i.val
              · simp [hlt, jBarTupleMap]
              · by_cases heq : j.val = i.val
                · simp [heq, jBarTupleMap]
                · simp [hlt, heq, jBarTupleMap]

private theorem pushBarRes_s {A X : PtSet} (c : PtCofib A X) (n : Nat) (u) :
    pushBarRes c (n + 1) ((barRes (james A)).s n u) = (barRes (james X)).s n (pushBarRes c n u) := by
  revert u
  refine freeAbLinear_eq _ _
    ?_ ?_
    ?_ ?_ ?_
  · intro a b; dsimp only [pushBarRes, pushSuspRes, barRes, suspRes]; erw [freeAbExtend_add, freeAbExtend_add]
  · intro k a; dsimp only [pushBarRes, pushSuspRes, barRes, suspRes]; erw [freeAbExtend_smul, freeAbExtend_smul]
  · intro a b; dsimp only [pushBarRes, pushSuspRes, barRes, suspRes]; erw [freeAbExtend_add, freeAbExtend_add]
  · intro k a; dsimp only [pushBarRes, pushSuspRes, barRes, suspRes]; erw [freeAbExtend_smul, freeAbExtend_smul]
  intro ⟨w, t⟩
  dsimp only [barRes, pushBarRes]
  erw [freeAbExtend_of, freeAbExtend_of]
  unfold barResSBasis
  cases hw : (james A).decEq w (james A).one with
  | isTrue heq =>
      subst heq
      have h1 : (jamesMap c.map).toFun (james A).one = (james X).one := rfl
      rw [h1]
      cases (james X).decEq (james X).one (james X).one with
      | isTrue _ => rfl
      | isFalse h => exact absurd rfl h
  | isFalse hne =>
      have hne' := jamesMap_cofib_ne_nil c w hne
      cases (james X).decEq ((jamesMap c.map).toFun w) (james X).one with
      | isTrue heq => exact absurd heq hne'
      | isFalse _ =>
          erw [freeAbExtend_of]
          congr 1; apply Prod.ext; rfl
          funext i; apply Subtype.ext
          unfold jBarTupleMap barCons
          by_cases h0 : i.val = 0 <;> simp [h0]

private theorem pushSuspRes_d {A X : PtSet} (c : PtCofib A X) (n : Nat) (u) :
    pushSuspRes c n ((suspRes A).d n u) = (suspRes X).d n (pushSuspRes c (n + 1) u) := by
  revert u
  refine freeAbLinear_eq _ _
    ?_ ?_
    ?_ ?_ ?_
  · intro a b; dsimp only [pushBarRes, pushSuspRes, barRes, suspRes]; erw [freeAbExtend_add, freeAbExtend_add]
  · intro k a; dsimp only [pushBarRes, pushSuspRes, barRes, suspRes]; erw [freeAbExtend_smul, freeAbExtend_smul]
  · intro a b; dsimp only [pushBarRes, pushSuspRes, barRes, suspRes]; erw [freeAbExtend_add, freeAbExtend_add]
  · intro k a; dsimp only [pushBarRes, pushSuspRes, barRes, suspRes]; erw [freeAbExtend_smul, freeAbExtend_smul]
  intro ⟨w, b⟩
  dsimp only [suspRes, pushSuspRes]
  erw [freeAbExtend_of, freeAbExtend_of]
  cases n with
  | zero =>
      simp only [suspResDiffBasis, suspMapBasis]
      rw [freeAbLinear_sub _ (freeAbExtend_add _) (freeAbExtend_smul _),
          freeAbExtend_of, freeAbExtend_of]
      have happ : (jamesMap c.map).toFun ((james A).mul w [b]) = (james X).mul ((jamesMap c.map).toFun w) [cofibNonPtMap c b] := by
        erw [(jamesMap c.map).map_mul]; congr 1; exact jamesMap_cofib_eq_map c [b]
      rw [happ]
  | succ _ => exact Empty.elim b

private theorem pushSuspRes_s {A X : PtSet} (c : PtCofib A X) (n : Nat) (u) :
    pushSuspRes c (n + 1) ((suspRes A).s n u) = (suspRes X).s n (pushSuspRes c n u) := by
  revert u
  refine freeAbLinear_eq _ _
    ?_ ?_
    ?_ ?_ ?_
  · intro a b; dsimp only [pushBarRes, pushSuspRes, barRes, suspRes]; erw [freeAbExtend_add, freeAbExtend_add]
  · intro k a; dsimp only [pushBarRes, pushSuspRes, barRes, suspRes]; erw [freeAbExtend_smul, freeAbExtend_smul]
  · intro a b; dsimp only [pushBarRes, pushSuspRes, barRes, suspRes]; erw [freeAbExtend_add, freeAbExtend_add]
  · intro k a; dsimp only [pushBarRes, pushSuspRes, barRes, suspRes]; erw [freeAbExtend_smul, freeAbExtend_smul]
  intro ⟨w, b⟩
  dsimp only [suspRes]
  have hp : pushSuspRes c n (freeAbOf (w, b)) = freeAbOf ((jamesMap c.map).toFun w, suspMapBasis c n b) := freeAbExtend_of _ _
  erw [freeAbExtend_of, hp, freeAbExtend_of]
  cases n with
  | zero =>
      cases b
      simp only [suspResSBasis, suspMapBasis]
      induction w with
      | nil => unfold pushSuspRes; erw [freeAbExtend_zero]; rfl
      | cons a as ih =>
          simp only [suspResS0]
          have hadd : pushSuspRes c 1 (freeAbAdd (freeAbOf ([], a)) (actL (M := james A) [a] (suspResS0 A as))) =
              freeAbAdd (pushSuspRes c 1 (freeAbOf ([], a))) (pushSuspRes c 1 (actL (M := james A) [a] (suspResS0 A as))) := freeAbExtend_add _ _ _
          erw [hadd, pushSuspRes_actL, ih]
          have h1 : (jamesMap c.map).toFun (a :: as) = cofibNonPtMap c a :: (jamesMap c.map).toFun as := by
            rw [jamesMap_cofib_eq_map, jamesMap_cofib_eq_map]; rfl
          have h2 : (jamesMap c.map).toFun [a] = [cofibNonPtMap c a] := by
            rw [jamesMap_cofib_eq_map]; rfl
          rw [h1, h2]
          simp only [suspResS0]
          congr 1
          exact freeAbExtend_of _ _
  | succ _ => rfl

private theorem push_lift_suspToBar {A X : PtSet} (c : PtCofib A X) (n : Nat) (u) :
    pushBarRes c n ((liftResMap (suspRes A) (barRes (james A))).f n u) =
      (liftResMap (suspRes X) (barRes (james X))).f n (pushSuspRes c n u) := by
  induction n with
  | zero =>
      revert u
      refine freeAbLinear_eq _ _
        ?_ ?_
        ?_ ?_ ?_
      · intro a b; dsimp only [pushBarRes, pushSuspRes, liftResMap, liftResMapFun]; erw [equivarExtend_add, freeAbExtend_add]
      · intro k a; dsimp only [pushBarRes, pushSuspRes, liftResMap, liftResMapFun]; erw [equivarExtend_smul, freeAbExtend_smul]
      · intro a b; dsimp only [pushBarRes, pushSuspRes, liftResMap, liftResMapFun]; erw [freeAbExtend_add, equivarExtend_add]; rfl
      · intro k a; dsimp only [pushBarRes, pushSuspRes, liftResMap, liftResMapFun]; erw [freeAbExtend_smul, equivarExtend_smul]; rfl
      intro ⟨w, u0⟩
      cases u0
      dsimp only [liftResMap, liftResMapFun, pushSuspRes]
      erw [equivarExtend_of, freeAbExtend_of, equivarExtend_of,
          pushBarRes_actL, freeAbOne_smul]
      congr 1
      unfold pushBarRes; erw [freeAbExtend_of]; congr 1; apply Prod.ext; rfl; funext i; exact Fin.elim0 i
  | succ n ih =>
      revert u
      refine freeAbLinear_eq _ _
        ?_ ?_
        ?_ ?_ ?_
      · intro a b; dsimp only [pushBarRes, pushSuspRes, liftResMap, liftResMapFun]; erw [equivarExtend_add, freeAbExtend_add]
      · intro k a; dsimp only [pushBarRes, pushSuspRes, liftResMap, liftResMapFun]; erw [equivarExtend_smul, freeAbExtend_smul]
      · intro a b; dsimp only [pushBarRes, pushSuspRes, liftResMap, liftResMapFun]; erw [freeAbExtend_add, equivarExtend_add]; rfl
      · intro k a; dsimp only [pushBarRes, pushSuspRes, liftResMap, liftResMapFun]; erw [freeAbExtend_smul, equivarExtend_smul]; rfl
      intro ⟨w, b⟩
      dsimp only [liftResMap, liftResMapFun, pushSuspRes]
      erw [equivarExtend_of, freeAbExtend_of, equivarExtend_of,
          pushBarRes_actL, pushBarRes_s, ih, pushSuspRes_d]
      congr 2

private theorem push_lift_barToSusp {A X : PtSet} (c : PtCofib A X) (n : Nat) (u) :
    pushSuspRes c n ((liftResMap (barRes (james A)) (suspRes A)).f n u) =
      (liftResMap (barRes (james X)) (suspRes X)).f n (pushBarRes c n u) := by
  induction n with
  | zero =>
      revert u
      refine freeAbLinear_eq _ _
        ?_ ?_
        ?_ ?_ ?_
      · intro a b; dsimp only [pushBarRes, pushSuspRes, liftResMap, liftResMapFun]; erw [equivarExtend_add, freeAbExtend_add]
      · intro k a; dsimp only [pushBarRes, pushSuspRes, liftResMap, liftResMapFun]; erw [equivarExtend_smul, freeAbExtend_smul]
      · intro a b; dsimp only [pushBarRes, pushSuspRes, liftResMap, liftResMapFun]; erw [freeAbExtend_add, equivarExtend_add]; rfl
      · intro k a; dsimp only [pushBarRes, pushSuspRes, liftResMap, liftResMapFun]; erw [freeAbExtend_smul, equivarExtend_smul]; rfl
      intro ⟨w, t⟩
      dsimp only [liftResMap, liftResMapFun, pushBarRes]
      erw [equivarExtend_of, freeAbExtend_of, equivarExtend_of,
          pushSuspRes_actL, freeAbOne_smul]
      congr 1
  | succ n ih =>
      revert u
      refine freeAbLinear_eq _ _
        ?_ ?_
        ?_ ?_ ?_
      · intro a b; dsimp only [pushBarRes, pushSuspRes, liftResMap, liftResMapFun]; erw [equivarExtend_add, freeAbExtend_add]
      · intro k a; dsimp only [pushBarRes, pushSuspRes, liftResMap, liftResMapFun]; erw [equivarExtend_smul, freeAbExtend_smul]
      · intro a b; dsimp only [pushBarRes, pushSuspRes, liftResMap, liftResMapFun]; erw [freeAbExtend_add, equivarExtend_add]; rfl
      · intro k a; dsimp only [pushBarRes, pushSuspRes, liftResMap, liftResMapFun]; erw [freeAbExtend_smul, equivarExtend_smul]; rfl
      intro ⟨w, t⟩
      dsimp only [liftResMap, liftResMapFun, pushBarRes]
      erw [equivarExtend_of, freeAbExtend_of, equivarExtend_of,
          pushSuspRes_actL, pushSuspRes_s, ih, pushBarRes_d]
      congr 2

private theorem push_liftHom {A X : PtSet} (c : PtCofib A X) (n : Nat) (u) :
    let FA := resMapComp (liftResMap (suspRes A) (barRes (james A))) (liftResMap (barRes (james A)) (suspRes A))
    let FX := resMapComp (liftResMap (suspRes X) (barRes (james X))) (liftResMap (barRes (james X)) (suspRes X))
    pushBarRes c (n + 1) (liftResHomFun FA (resMapId (barRes (james A))) n u) =
      liftResHomFun FX (resMapId (barRes (james X))) n (pushBarRes c n u) := by
  intro FA FX
  have hpushF : ∀ m v, pushBarRes c m (FA.f m v) = FX.f m (pushBarRes c m v) := by
    intro m v
    show pushBarRes c m ((liftResMap (suspRes A) (barRes (james A))).f m ((liftResMap (barRes (james A)) (suspRes A)).f m v)) = _
    rw [push_lift_suspToBar, push_lift_barToSusp]; rfl
  induction n with
  | zero =>
      revert u
      refine freeAbLinear_eq _ _
        ?_ ?_
        ?_ ?_ ?_
      · intro a b; dsimp only [pushBarRes, liftResHomFun]; erw [equivarExtend_add, freeAbExtend_add]
      · intro k a; dsimp only [pushBarRes, liftResHomFun]; erw [equivarExtend_smul, freeAbExtend_smul]
      · intro a b; dsimp only [pushBarRes, liftResHomFun]; erw [freeAbExtend_add, equivarExtend_add]; rfl
      · intro k a; dsimp only [pushBarRes, liftResHomFun]; erw [freeAbExtend_smul, equivarExtend_smul]; rfl
      intro ⟨w, t⟩
      dsimp only [liftResHomFun]
      erw [equivarExtend_of]
      have hp0 : pushBarRes c 0 (freeAbOf (w, t)) = freeAbOf ((jamesMap c.map).toFun w, jBarTupleMap c t) := freeAbExtend_of _ _
      erw [hp0, equivarExtend_of, pushBarRes_actL, pushBarRes_s,
          freeAbLinear_sub (pushBarRes c 0) (freeAbExtend_add _) (freeAbExtend_smul _), hpushF 0]
      have h1 : pushBarRes c 0 (freeAbOf ([], t)) = freeAbOf ([], jBarTupleMap c t) := freeAbExtend_of _ _
      erw [h1]; rfl
  | succ n ih =>
      revert u
      refine freeAbLinear_eq _ _
        ?_ ?_
        ?_ ?_ ?_
      · intro a b; dsimp only [pushBarRes, liftResHomFun]; erw [equivarExtend_add, freeAbExtend_add]
      · intro k a; dsimp only [pushBarRes, liftResHomFun]; erw [equivarExtend_smul, freeAbExtend_smul]
      · intro a b; dsimp only [pushBarRes, liftResHomFun]; erw [freeAbExtend_add, equivarExtend_add]; rfl
      · intro k a; dsimp only [pushBarRes, liftResHomFun]; erw [freeAbExtend_smul, equivarExtend_smul]; rfl
      intro ⟨w, t⟩
      dsimp only [liftResHomFun]
      erw [equivarExtend_of]
      have hp1 : pushBarRes c (n + 1) (freeAbOf (w, t)) = freeAbOf ((jamesMap c.map).toFun w, jBarTupleMap c t) := freeAbExtend_of _ _
      erw [hp1, equivarExtend_of, pushBarRes_actL, pushBarRes_s,
          freeAbLinear_sub (pushBarRes c (n + 1)) (freeAbExtend_add _) (freeAbExtend_smul _),
          freeAbLinear_sub (pushBarRes c (n + 1)) (freeAbExtend_add _) (freeAbExtend_smul _),
          hpushF (n + 1), ih, pushBarRes_d]
      have h1 : pushBarRes c (n + 1) (freeAbOf ([], t)) = freeAbOf ([], jBarTupleMap c t) := freeAbExtend_of _ _
      erw [h1]; rfl

/-! ### Explicit Strict Retraction `(i_X, p_X, h_X)` between `suspCx X` and `barCx (james X)` -/

private theorem coinvCx_suspRes_d (X : PtSet) (n : Nat) (u : FreeAb (SuspBasis X (n + 1)) (suspBasisDecEq X (n + 1))) :
    (coinvCx (suspRes X)).d n u = (suspCx X).d n u := by
  dsimp only [coinvCx, suspRes, suspCx] at *
  revert u
  refine freeAbLinear_eq _ (fun _ => freeAbZero) (freeAbExtend_add _) (freeAbExtend_smul _)
    (fun _ _ => (freeAbAdd_zero _).symm) (fun k _ => (freeAbSmul_zero k).symm) ?_
  intro b
  rw [freeAbExtend_of]
  cases n with
  | zero =>
      show coinv (freeAbExtend (suspResDiffBasis X 0) (freeAbOf ([], b))) = freeAbZero
      rw [freeAbExtend_of]; simp only [suspResDiffBasis]
      erw [coinv_sub, coinv_of, freeAbSub_self]
  | succ _ => exact Empty.elim b

private theorem coinvCx_barRes_d (M : MonData) (n : Nat) (u : FreeAb (BarTuple M (n + 1)) (barTupleDecEq M (n + 1))) :
    (coinvCx (barRes M)).d n u = (barCx M).d n u := by
  dsimp only [coinvCx, barRes, barCx] at *
  revert u
  refine freeAbLinear_eq _ _ (freeAbExtend_add _) (freeAbExtend_smul _)
    (freeAbExtend_add _) (freeAbExtend_smul _) ?_
  intro t
  rw [freeAbExtend_of, freeAbExtend_of, freeAbExtend_of]
  unfold barResDiffBasis barDiffBasis; dsimp only
  rw [coinv_add, coinv_add, coinv_of, coinv_smul, coinv_of,
      sumFinFreeAb_map coinv coinv_add coinv_smul]
  congr 1; congr 1
  apply sumFinFreeAb_congr; intro i
  cases barFaceMul i t with
  | none => rfl
  | some t' => rw [coinv_smul, coinv_of]

private def iSusp (X : PtSet) : ChainMap (suspCx X) (barCx (james X)) where
  f := (coinvMap (liftResMap (suspRes X) (barRes (james X)))).f
  f_add := (coinvMap (liftResMap (suspRes X) (barRes (james X)))).f_add
  f_smul := (coinvMap (liftResMap (suspRes X) (barRes (james X)))).f_smul
  comm := fun n u => by
    have hc := (coinvMap (liftResMap (suspRes X) (barRes (james X)))).comm n u
    erw [coinvCx_barRes_d, coinvCx_suspRes_d] at hc
    exact hc

private def pSusp (X : PtSet) : ChainMap (barCx (james X)) (suspCx X) where
  f := (coinvMap (liftResMap (barRes (james X)) (suspRes X))).f
  f_add := (coinvMap (liftResMap (barRes (james X)) (suspRes X))).f_add
  f_smul := (coinvMap (liftResMap (barRes (james X)) (suspRes X))).f_smul
  comm := fun n u => by
    have hc := (coinvMap (liftResMap (barRes (james X)) (suspRes X))).comm n u
    erw [coinvCx_suspRes_d, coinvCx_barRes_d] at hc
    exact hc

private theorem iSusp_f_eq (X : PtSet) (n : Nat) (b : SuspBasis X n) :
    (iSusp X).f n (freeAbOf b) =
      coinv ((liftResMap (suspRes X) (barRes (james X))).f n (freeAbOf ([], b))) := by
  dsimp only [iSusp, coinvMap]
  exact freeAbExtend_of _ b

private theorem pSusp_f_eq (X : PtSet) (n : Nat) (t : BarTuple (james X) n) :
    (pSusp X).f n (freeAbOf t) =
      coinv ((liftResMap (barRes (james X)) (suspRes X)).f n (freeAbOf ([], t))) := by
  dsimp only [pSusp, coinvMap]
  exact freeAbExtend_of _ t

private def hSusp (X : PtSet) : ChainHomotopy (chainMapComp (iSusp X) (pSusp X)) (chainMapId (barCx (james X))) :=
  let FA := resMapComp (liftResMap (suspRes X) (barRes (james X))) (liftResMap (barRes (james X)) (suspRes X))
  let h0 := coinvHom FA (resMapId (barRes (james X)))
  { h := h0.h
    h_add := h0.h_add
    h_smul := h0.h_smul
    hom_zero := fun u => by
      have hz := h0.hom_zero u
      erw [coinvCx_barRes_d] at hz
      have hc : (coinvMap FA).f 0 u = (chainMapComp (iSusp X) (pSusp X)).f 0 u := by
        rw [coinvMap_comp]; rfl
      have hi : (coinvMap (resMapId (barRes (james X)))).f 0 u = u := by
        rw [coinvMap_id]; rfl
      rw [hc, hi] at hz
      exact hz
    hom_succ := fun n u => by
      have hs := h0.hom_succ n u
      erw [coinvCx_barRes_d, coinvCx_barRes_d] at hs
      have hc : (coinvMap FA).f (n + 1) u = (chainMapComp (iSusp X) (pSusp X)).f (n + 1) u := by
        rw [coinvMap_comp]; rfl
      have hi : (coinvMap (resMapId (barRes (james X)))).f (n + 1) u = u := by
        rw [coinvMap_id]; rfl
      rw [hc, hi] at hs
      exact hs
  }

private theorem pSusp_iSusp_id (X : PtSet) (n : Nat) (u : FreeAb (SuspBasis X n) (suspBasisDecEq X n)) :
    (pSusp X).f n ((iSusp X).f n u) = u := by
  refine freeAbLinear_eq (fun x => (pSusp X).f n ((iSusp X).f n x)) (fun x => x)
    (fun a b => by rw [(iSusp X).f_add, (pSusp X).f_add]) (fun k a => by rw [(iSusp X).f_smul, (pSusp X).f_smul])
    (fun _ _ => rfl) (fun _ _ => rfl) ?_ u
  intro b
  erw [iSusp_f_eq]
  cases n with
  | zero =>
      cases b
      dsimp only [liftResMap, liftResMapFun, suspRes, barRes]
      erw [equivarExtend_one, freeAbAug_of, freeAbOne_smul, coinv_of, pSusp_f_eq]
      dsimp only [liftResMap, liftResMapFun, suspRes, barRes]
      erw [equivarExtend_one, freeAbAug_of, freeAbOne_smul, coinv_of]; rfl
  | succ n =>
      cases n with
      | zero =>
          dsimp only [liftResMap, liftResMapFun]
          erw [equivarExtend_one]
          have hd0 : (suspRes X).d 0 (freeAbOf ([], b)) = freeAbSub (freeAbOf ([b], ())) (freeAbOf ([], ())) := by
            dsimp only [suspRes]; exact freeAbExtend_of _ _
          erw [hd0]
          have hf0 : (liftResMap (suspRes X) (barRes (james X))).f 0 (freeAbSub (freeAbOf ([b], ())) (freeAbOf ([], ()))) =
              freeAbSub (freeAbOf ([b], Fin.elim0)) (freeAbOf ([], Fin.elim0)) := by
            dsimp only [liftResMap, liftResMapFun, suspRes, barRes]
            erw [freeAbLinear_sub _ (equivarExtend_add _) (equivarExtend_smul _),
                equivarExtend_of, freeAbAug_of, freeAbOne_smul, actL_of]; rfl
          dsimp only [liftResMap, liftResMapFun] at hf0
          erw [hf0]
          have hs0 : (barRes (james X)).s 0 (freeAbSub (freeAbOf ([b], Fin.elim0)) (freeAbOf ([], Fin.elim0))) =
              freeAbOf ([], barCons ⟨[b], List.cons_ne_nil _ _⟩ Fin.elim0) := by
            dsimp only [barRes]
            erw [freeAbLinear_sub _ (freeAbExtend_add _) (freeAbExtend_smul _),
                freeAbExtend_of]
            unfold barResSBasis
            have hne : [b] ≠ ([] : List (NonPt X)) := List.cons_ne_nil _ _
            cases (james X).decEq [b] [] with
            | isTrue h => exact absurd h hne
            | isFalse _ =>
                cases (james X).decEq [] [] with
                | isTrue _ => exact freeAbSub_zero _
                | isFalse h => exact absurd rfl h
          erw [hs0, coinv_of, pSusp_f_eq]
          dsimp only [liftResMap, liftResMapFun]
          erw [equivarExtend_one]
          let tb : BarTuple (james X) 1 := barCons ⟨[b], List.cons_ne_nil _ _⟩ Fin.elim0
          have hdb : (barRes (james X)).d 0 (freeAbOf ([], tb)) =
              freeAbSub (freeAbOf ([b], Fin.elim0)) (freeAbOf ([], Fin.elim0)) := by
            dsimp only [barRes]; erw [freeAbExtend_of]; unfold barResDiffBasis
            simp only [sumFinFreeAb, altSign, freeAbAdd_zero]
            have h1 : (james X).mul [] (tb ⟨0, by omega⟩).1 = [b] := rfl
            have h2 : barFaceDrop0 tb = Fin.elim0 := funext (fun i => Fin.elim0 i)
            have h3 : barFaceDropLast tb = Fin.elim0 := funext (fun i => Fin.elim0 i)
            rw [h1, h2, h3]; rfl
          erw [hdb]
          have hfp : (liftResMap (barRes (james X)) (suspRes X)).f 0 (freeAbSub (freeAbOf ([b], Fin.elim0)) (freeAbOf ([], Fin.elim0))) =
              freeAbSub (freeAbOf ([b], ())) (freeAbOf ([], ())) := by
            dsimp only [liftResMap, liftResMapFun, barRes, suspRes]
            erw [freeAbLinear_sub _ (equivarExtend_add _) (equivarExtend_smul _),
                equivarExtend_of, freeAbAug_of, freeAbOne_smul, actL_of]; rfl
          dsimp only [liftResMap, liftResMapFun] at hfp
          erw [hfp]
          have hsp : (suspRes X).s 0 (freeAbSub (freeAbOf ([b], ())) (freeAbOf ([], ()))) = freeAbOf ([], b) := by
            dsimp only [suspRes]
            erw [freeAbLinear_sub _ (freeAbExtend_add _) (freeAbExtend_smul _),
                freeAbExtend_of, freeAbExtend_of]
            simp only [suspResSBasis, suspResS0, freeAbSub_zero]
            erw [actL_zero, freeAbAdd_zero]; rfl
          erw [hsp, coinv_of]; rfl
      | succ _ => exact Empty.elim b

private theorem iSusp_deg0 (X : PtSet) :
    (iSusp X).f 0 (freeAbOf ()) = freeAbOf (dec := barTupleDecEq (james X) 0) Fin.elim0 := by
  erw [iSusp_f_eq]
  dsimp only [liftResMap, liftResMapFun, suspRes, barRes]
  erw [equivarExtend_one, freeAbAug_of, freeAbOne_smul, coinv_of]; rfl

private theorem iSusp_deg1 (X : PtSet) (x : NonPt X) :
    (iSusp X).f 1 (freeAbOf x) =
      freeAbOf (dec := barTupleDecEq (james X) 1) (barCons ⟨[x], List.cons_ne_nil _ _⟩ Fin.elim0) := by
  erw [iSusp_f_eq]
  dsimp only [liftResMap, liftResMapFun]
  erw [equivarExtend_one]
  have hd0 : (suspRes X).d 0 (freeAbOf ([], x)) = freeAbSub (freeAbOf ([x], ())) (freeAbOf ([], ())) := by
    dsimp only [suspRes]; exact freeAbExtend_of _ _
  erw [hd0]
  have hf0 : (liftResMap (suspRes X) (barRes (james X))).f 0 (freeAbSub (freeAbOf ([x], ())) (freeAbOf ([], ()))) =
      freeAbSub (freeAbOf ([x], Fin.elim0)) (freeAbOf ([], Fin.elim0)) := by
    dsimp only [liftResMap, liftResMapFun, suspRes, barRes]
    erw [freeAbLinear_sub _ (equivarExtend_add _) (equivarExtend_smul _),
        equivarExtend_of, freeAbAug_of, freeAbOne_smul, actL_of]; rfl
  dsimp only [liftResMap, liftResMapFun] at hf0
  dsimp only [barRes]
  erw [hf0, freeAbLinear_sub _ (freeAbExtend_add _) (freeAbExtend_smul _),
      freeAbExtend_of, freeAbExtend_of]
  unfold barResSBasis; dsimp only
  cases (james X).decEq [x] (james X).one with
  | isTrue h => exact absurd h (List.cons_ne_nil _ _)
  | isFalse _ =>
      cases (james X).decEq [] (james X).one with
      | isTrue _ => erw [freeAbSub_zero, coinv_of]; rfl
      | isFalse h => exact absurd rfl h

private theorem hSusp_iSusp_zero (X : PtSet) (n : Nat) (u : FreeAb (SuspBasis X n) (suspBasisDecEq X n)) :
    (hSusp X).h n ((iSusp X).f n u) = freeAbZero := by
  refine freeAbLinear_eq (fun x => (hSusp X).h n ((iSusp X).f n x)) (fun _ => freeAbZero)
    (fun a b => by rw [(iSusp X).f_add, (hSusp X).h_add]) (fun k a => by rw [(iSusp X).f_smul, (hSusp X).h_smul])
    (fun _ _ => (freeAbAdd_zero _).symm) (fun k _ => (freeAbSmul_zero k).symm) ?_ u
  intro b
  have hSusp_eval : ∀ (m : Nat) (t : BarTuple (james X) m),
      (hSusp X).h m (freeAbOf t) =
      coinv (liftResHomFun
        (resMapComp (liftResMap (suspRes X) (barRes (james X))) (liftResMap (barRes (james X)) (suspRes X)))
        (resMapId (barRes (james X))) m (freeAbOf ([], t))) := fun m t => by dsimp only [hSusp, coinvHom]; exact freeAbExtend_of _ t
  cases n with
  | zero =>
      cases b
      erw [iSusp_deg0, hSusp_eval 0]
      dsimp only [liftResHomFun]
      erw [equivarExtend_one]
      have h1 : (resMapComp (liftResMap (suspRes X) (barRes (james X))) (liftResMap (barRes (james X)) (suspRes X))).f 0 (freeAbOf ([], Fin.elim0)) =
          freeAbOf ([], Fin.elim0) := by
        dsimp only [resMapComp, liftResMap, liftResMapFun, barRes, suspRes]
        erw [equivarExtend_one, freeAbAug_of, freeAbOne_smul]; rfl
      erw [h1, freeAbSub_self]
      rfl
  | succ n =>
      cases n with
      | zero =>
          erw [iSusp_deg1, hSusp_eval 1]
          let t1 : BarTuple (james X) 1 := barCons ⟨[b], List.cons_ne_nil _ _⟩ Fin.elim0
          dsimp only [liftResHomFun]
          erw [equivarExtend_one]
          have h1 : (resMapComp (liftResMap (suspRes X) (barRes (james X))) (liftResMap (barRes (james X)) (suspRes X))).f 1 (freeAbOf ([], t1)) =
              freeAbOf ([], t1) := by
            dsimp only [resMapComp, liftResMap, liftResMapFun]
            erw [equivarExtend_one]
            have hd0 : (suspRes X).d 0 (freeAbOf ([], b)) = freeAbSub (freeAbOf ([b], ())) (freeAbOf ([], ())) := by
              dsimp only [suspRes]; exact freeAbExtend_of _ _
            erw [hd0]
            have hf0 : (liftResMap (suspRes X) (barRes (james X))).f 0 (freeAbSub (freeAbOf ([b], ())) (freeAbOf ([], ()))) =
                freeAbSub (freeAbOf ([b], Fin.elim0)) (freeAbOf ([], Fin.elim0)) := by
              dsimp only [liftResMap, liftResMapFun, suspRes, barRes]
              erw [freeAbLinear_sub _ (equivarExtend_add _) (equivarExtend_smul _),
                  equivarExtend_of, freeAbAug_of, freeAbOne_smul, actL_of]; rfl
            dsimp only [liftResMap, liftResMapFun] at hf0
            dsimp only [barRes]
            erw [hf0, freeAbLinear_sub _ (freeAbExtend_add _) (freeAbExtend_smul _),
                freeAbExtend_of]
            unfold barResSBasis
            cases (james X).decEq [b] [] with
            | isTrue h => exact absurd h (List.cons_ne_nil _ _)
            | isFalse _ =>
                cases (james X).decEq [] [] with
                | isTrue _ => exact freeAbSub_zero _
                | isFalse h => exact absurd rfl h
          have hh0_zero : ∀ w, liftResHomFun
              (resMapComp (liftResMap (suspRes X) (barRes (james X))) (liftResMap (barRes (james X)) (suspRes X)))
              (resMapId (barRes (james X))) 0 (freeAbOf (w, Fin.elim0)) = freeAbZero := by
            intro w
            dsimp only [liftResHomFun]
            erw [equivarExtend_of]
            have h0' : (resMapComp (liftResMap (suspRes X) (barRes (james X))) (liftResMap (barRes (james X)) (suspRes X))).f 0 (freeAbOf ([], Fin.elim0)) =
                freeAbOf ([], Fin.elim0) := by
              dsimp only [resMapComp, liftResMap, liftResMapFun, barRes, suspRes]
              erw [equivarExtend_one, freeAbAug_of, freeAbOne_smul]; rfl
            erw [h0', freeAbSub_self]
            rfl
          have hdb : (barRes (james X)).d 0 (freeAbOf ([], t1)) = freeAbSub (freeAbOf ([b], Fin.elim0)) (freeAbOf ([], Fin.elim0)) := by
            dsimp only [barRes]; erw [freeAbExtend_of]; unfold barResDiffBasis
            simp only [sumFinFreeAb, altSign, freeAbAdd_zero]
            have h1' : (james X).mul [] (t1 ⟨0, by omega⟩).1 = [b] := rfl
            have h2' : barFaceDrop0 t1 = Fin.elim0 := funext (fun i => Fin.elim0 i)
            have h3' : barFaceDropLast t1 = Fin.elim0 := funext (fun i => Fin.elim0 i)
            rw [h1', h2', h3']; rfl
          dsimp only [liftResHomFun] at hh0_zero
          erw [h1, freeAbSub_self, hdb,
              freeAbLinear_sub _ (equivarExtend_add _) (equivarExtend_smul _),
              hh0_zero, freeAbSub_self]
          rfl
      | succ _ => exact Empty.elim b

private theorem natural_iSusp {A X : PtSet} (c : PtCofib A X) (n : Nat) (u) :
    (barMap (jamesMap c.map)).f n ((iSusp A).f n u) = (iSusp X).f n ((suspMap c).f n u) := by
  revert u
  refine freeAbLinear_eq _ _
    ?_ ?_
    ?_ ?_ ?_
  · intro a b; rw [(iSusp A).f_add, (barMap _).f_add]
  · intro k a; rw [(iSusp A).f_smul, (barMap _).f_smul]
  · intro a b; rw [(suspMap c).f_add, (iSusp X).f_add]
  · intro k a; rw [(suspMap c).f_smul, (iSusp X).f_smul]
  intro b
  dsimp only [suspMap]
  erw [iSusp_f_eq, freeAbExtend_of, iSusp_f_eq]
  have hcb : ∀ v, (barMap (jamesMap c.map)).f n (coinv v) = coinv (pushBarRes c n v) := by
    intro v
    revert v
    refine freeAbLinear_eq _ _
      ?_ ?_
      ?_ ?_ ?_
    · intro a b; rw [coinv_add, (barMap _).f_add]
    · intro k a; rw [coinv_smul, (barMap _).f_smul]
    · intro a b; unfold pushBarRes; erw [freeAbExtend_add, coinv_add]; rfl
    · intro k a; unfold pushBarRes; erw [freeAbExtend_smul, coinv_smul]; rfl
    intro ⟨w, t⟩
    dsimp only [barMap, pushBarRes]
    erw [coinv_of, freeAbExtend_of, freeAbExtend_of, coinv_of, barMapBasis_cofib]
  erw [hcb, push_lift_suspToBar]
  have h1 : pushSuspRes c n (freeAbOf ([], b)) = freeAbOf ([], suspMapBasis c n b) := freeAbExtend_of _ _
  erw [h1]; rfl

private theorem natural_pSusp {A X : PtSet} (c : PtCofib A X) (n : Nat) (u) :
    (suspMap c).f n ((pSusp A).f n u) = (pSusp X).f n ((barMap (jamesMap c.map)).f n u) := by
  revert u
  refine freeAbLinear_eq _ _
    ?_ ?_
    ?_ ?_ ?_
  · intro a b; rw [(pSusp A).f_add, (suspMap c).f_add]
  · intro k a; rw [(pSusp A).f_smul, (suspMap c).f_smul]
  · intro a b; rw [(barMap _).f_add, (pSusp X).f_add]
  · intro k a; rw [(barMap _).f_smul, (pSusp X).f_smul]
  intro t
  dsimp only [barMap]
  erw [pSusp_f_eq, freeAbExtend_of, barMapBasis_cofib, pSusp_f_eq]
  have hcs : ∀ v, (suspMap c).f n (coinv v) = coinv (pushSuspRes c n v) := by
    intro v
    revert v
    refine freeAbLinear_eq _ _
      ?_ ?_
      ?_ ?_ ?_
    · intro a b; rw [coinv_add, (suspMap c).f_add]
    · intro k a; rw [coinv_smul, (suspMap c).f_smul]
    · intro a b; unfold pushSuspRes; erw [freeAbExtend_add, coinv_add]; rfl
    · intro k a; unfold pushSuspRes; erw [freeAbExtend_smul, coinv_smul]; rfl
    intro ⟨w, b⟩
    dsimp only [suspMap, pushSuspRes]
    erw [coinv_of, freeAbExtend_of, freeAbExtend_of, coinv_of]
  erw [hcs, push_lift_barToSusp]
  have h1 : pushBarRes c n (freeAbOf ([], t)) = freeAbOf ([], jBarTupleMap c t) := freeAbExtend_of _ _
  erw [h1]; rfl

private theorem natural_hSusp {A X : PtSet} (c : PtCofib A X) (n : Nat) (u) :
    (barMap (jamesMap c.map)).f (n + 1) ((hSusp A).h n u) =
      (hSusp X).h n ((barMap (jamesMap c.map)).f n u) := by
  revert u
  refine freeAbLinear_eq _ _
    ?_ ?_
    ?_ ?_ ?_
  · intro a b; rw [(hSusp A).h_add, (barMap _).f_add]
  · intro k a; rw [(hSusp A).h_smul, (barMap _).f_smul]
  · intro a b; rw [(barMap _).f_add, (hSusp X).h_add]
  · intro k a; rw [(barMap _).f_smul, (hSusp X).h_smul]
  intro t
  have hSusp_eval : ∀ (Z : PtSet) (m : Nat) (s : BarTuple (james Z) m),
      (hSusp Z).h m (freeAbOf s) =
      coinv (liftResHomFun
        (resMapComp (liftResMap (suspRes Z) (barRes (james Z))) (liftResMap (barRes (james Z)) (suspRes Z)))
        (resMapId (barRes (james Z))) m (freeAbOf ([], s))) := fun Z m s => by dsimp only [hSusp, coinvHom]; exact freeAbExtend_of _ s
  have hbm : (barMap (jamesMap c.map)).f n (freeAbOf t) = freeAbOf (jBarTupleMap c t) := by
    dsimp only [barMap]; erw [freeAbExtend_of, barMapBasis_cofib]; rfl
  erw [hSusp_eval A n t, hbm, hSusp_eval X n]
  have hcb : ∀ v, (barMap (jamesMap c.map)).f (n + 1) (coinv v) = coinv (pushBarRes c (n + 1) v) := by
    intro v
    revert v
    refine freeAbLinear_eq _ _
      ?_ ?_
      ?_ ?_ ?_
    · intro a b; rw [coinv_add, (barMap _).f_add]
    · intro k a; rw [coinv_smul, (barMap _).f_smul]
    · intro a b; unfold pushBarRes; erw [freeAbExtend_add, coinv_add]; rfl
    · intro k a; unfold pushBarRes; erw [freeAbExtend_smul, coinv_smul]; rfl
    intro ⟨w, s⟩
    dsimp only [barMap, pushBarRes]
    erw [coinv_of, freeAbExtend_of, freeAbExtend_of, coinv_of, barMapBasis_cofib]
  erw [hcb, push_liftHom]
  have h1 : pushBarRes c n (freeAbOf ([], t)) = freeAbOf ([], jBarTupleMap c t) := freeAbExtend_of _ _
  erw [h1]; rfl

/-! ### Homotopy Invariance of Mapping Cone: `coneCx (suspMap c) f_susp ≃ coneCx (barMap J(i)) (barMap f̃)` -/

private theorem cone_homotopy_invariance {A X : PtSet} (c : PtCofib A X)
    (M : MonData) (f : PtMap A (monToPt M)) :
    let fX := barMap (jamesMap c.map)
    let fM := barMap (jamesLift f)
    let fSusp := chainMapComp fM (iSusp A)
    ChainHomotopyEquiv (coneCx fX fM) (coneCx (suspMap c) fSusp) := by
  intro fX fM fSusp
  let P1 := coneCx fX fM
  let P2 := coneCx (suspMap c) fSusp
  -- Map I : P2 → P1
  let Ifun : ∀ n, ConeBasis (suspCx A) (suspCx X) (barCx M) n → FreeAb (P1.basis n) (P1.decBasis n)
    | 0, Sum.inl x => coneInC (A := barCx (james A)) 0 ((iSusp X).f 0 (freeAbOf x))
    | 0, Sum.inr m => coneInD (A := barCx (james A)) 0 (freeAbOf m)
    | n + 1, Sum.inl a => coneInA n ((iSusp A).f n (freeAbOf a))
    | n + 1, Sum.inr (Sum.inl x) => coneInC (n + 1) ((iSusp X).f (n + 1) (freeAbOf x))
    | n + 1, Sum.inr (Sum.inr m) => coneInD (n + 1) (freeAbOf m)
  have hI_inA : ∀ n u, freeAbExtend (Ifun (n + 1)) (coneInA n u) = coneInA n ((iSusp A).f n u) := by
    intro n u
    revert u
    refine freeAbLinear_eq _ _
      ?_ ?_
      ?_ ?_ ?_
    · intro a b; erw [coneInA_add, freeAbExtend_add]
    · intro k a; erw [coneInA_smul, freeAbExtend_smul]
    · intro a b; erw [(iSusp A).f_add, coneInA_add]; rfl
    · intro k a; erw [(iSusp A).f_smul, coneInA_smul]; rfl
    intro a; unfold coneInA
    erw [freeAbExtend_of]; rfl
  have hI_inC : ∀ n u, freeAbExtend (Ifun n) (coneInC n u) = coneInC n ((iSusp X).f n u) := by
    intro n u
    revert u
    refine freeAbLinear_eq _ _
      ?_ ?_
      ?_ ?_ ?_
    · intro a b; erw [coneInC_add, freeAbExtend_add]
    · intro k a; erw [coneInC_smul, freeAbExtend_smul]
    · intro a b; erw [(iSusp X).f_add, coneInC_add]; rfl
    · intro k a; erw [(iSusp X).f_smul, coneInC_smul]; rfl
    intro x; cases n <;> (unfold coneInC; erw [freeAbExtend_of]; rfl)
  have hI_inD : ∀ n u, freeAbExtend (Ifun n) (coneInD n u) = coneInD n u := by
    intro n u
    revert u
    refine freeAbLinear_eq _ _
      ?_ ?_
      (coneInD_add n) (coneInD_smul n) ?_
    · intro a b; rw [coneInD_add, freeAbExtend_add]
    · intro k a; rw [coneInD_smul, freeAbExtend_smul]
    intro m; cases n <;> (unfold coneInD; erw [freeAbExtend_of]; rfl)
  let I : ChainMap P2 P1 := {
    f := fun n => freeAbExtend (Ifun n)
    f_add := fun n => freeAbExtend_add _
    f_smul := fun n => freeAbExtend_smul _
    comm := fun n u => by
      revert u
      refine freeAbLinear_eq _ _
        ?_ ?_
        ?_ ?_ ?_
      · intro a b; erw [freeAbExtend_add, P1.d_add]
      · intro k a; erw [freeAbExtend_smul, P1.d_smul]
      · intro a b; erw [P2.d_add, freeAbExtend_add]
      · intro k a; erw [P2.d_smul, freeAbExtend_smul]
      intro b
      dsimp only [P1, P2, coneCx]
      erw [freeAbExtend_of, freeAbExtend_of]
      cases b with
      | inl a =>
          cases n with
          | zero =>
              simp only [Ifun, coneDiffBasis]
              erw [coneDiff_inA_zero, freeAbLinear_sub _ (freeAbExtend_add _) (freeAbExtend_smul _),
                  hI_inC, hI_inD, natural_iSusp c 0]; rfl
          | succ n =>
              simp only [Ifun, coneDiffBasis]
              erw [coneDiff_inA_succ, freeAbExtend_add, freeAbLinear_neg _ (freeAbExtend_smul _),
                  freeAbLinear_sub _ (freeAbExtend_add _) (freeAbExtend_smul _),
                  hI_inA, hI_inC, hI_inD, (iSusp A).comm, natural_iSusp c (n + 1)]; rfl
      | inr cd =>
          cases cd with
          | inl x =>
              cases n <;> (simp only [Ifun, coneDiffBasis]; erw [coneDiff_inC, hI_inC, (iSusp X).comm])
          | inr m =>
              cases n with
              | zero => simp only [Ifun, coneDiffBasis]; erw [coneDiff_inD]
              | succ n => simp only [Ifun, coneDiffBasis]; erw [coneDiff_inD, hI_inD]
  }
  -- Map P : P1 → P2 (with correction term fM (n+1) (hSusp A .h n a) on the A component!)
  let Pfun : ∀ n, ConeBasis (barCx (james A)) (barCx (james X)) (barCx M) n → FreeAb (P2.basis n) (P2.decBasis n)
    | 0, Sum.inl x => coneInC (A := suspCx A) 0 ((pSusp X).f 0 (freeAbOf x))
    | 0, Sum.inr m => coneInD (A := suspCx A) 0 (freeAbOf m)
    | n + 1, Sum.inl a =>
        freeAbAdd (coneInA n ((pSusp A).f n (freeAbOf a)))
                  (coneInD (n + 1) (fM.f (n + 1) ((hSusp A).h n (freeAbOf a))))
    | n + 1, Sum.inr (Sum.inl x) => coneInC (n + 1) ((pSusp X).f (n + 1) (freeAbOf x))
    | n + 1, Sum.inr (Sum.inr m) => coneInD (n + 1) (freeAbOf m)
  have hP_inA : ∀ n u, freeAbExtend (Pfun (n + 1)) (coneInA n u) =
      freeAbAdd (coneInA n ((pSusp A).f n u)) (coneInD (n + 1) (fM.f (n + 1) ((hSusp A).h n u))) := by
    intro n u
    revert u
    refine freeAbLinear_eq _ _
      ?_ ?_
      ?_
      ?_ ?_
    · intro a b; rw [coneInA_add, freeAbExtend_add]
    · intro k a; rw [coneInA_smul, freeAbExtend_smul]
    · intro a b; erw [(pSusp A).f_add, (hSusp A).h_add, fM.f_add, coneInA_add, coneInD_add]; apply freeAb_ext; intro x; repeat erw [freeAbCoeff_add]
      omega
    · intro k a; erw [(pSusp A).f_smul, (hSusp A).h_smul, fM.f_smul, coneInA_smul, coneInD_smul, ← freeAbSmul_add]; rfl
    intro a; unfold coneInA; erw [freeAbExtend_of]; rfl
  have hP_inC : ∀ n u, freeAbExtend (Pfun n) (coneInC n u) = coneInC n ((pSusp X).f n u) := by
    intro n u
    revert u
    refine freeAbLinear_eq _ _
      ?_ ?_
      ?_ ?_ ?_
    · intro a b; rw [coneInC_add, freeAbExtend_add]
    · intro k a; rw [coneInC_smul, freeAbExtend_smul]
    · intro a b; erw [(pSusp X).f_add, coneInC_add]; rfl
    · intro k a; erw [(pSusp X).f_smul, coneInC_smul]; rfl
    intro x; cases n <;> (unfold coneInC; erw [freeAbExtend_of]; rfl)
  have hP_inD : ∀ n u, freeAbExtend (Pfun n) (coneInD n u) = coneInD n u := by
    intro n u
    revert u
    refine freeAbLinear_eq _ _
      ?_ ?_
      (coneInD_add n) (coneInD_smul n) ?_
    · intro a b; rw [coneInD_add, freeAbExtend_add]
    · intro k a; rw [coneInD_smul, freeAbExtend_smul]
    intro m; cases n <;> (unfold coneInD; erw [freeAbExtend_of]; rfl)
  let P : ChainMap P1 P2 := {
    f := fun n => freeAbExtend (Pfun n)
    f_add := fun n => freeAbExtend_add _
    f_smul := fun n => freeAbExtend_smul _
    comm := fun n u => by
      revert u
      refine freeAbLinear_eq _ _
        ?_ ?_
        ?_ ?_ ?_
      · intro a b; erw [freeAbExtend_add, P2.d_add]
      · intro k a; erw [freeAbExtend_smul, P2.d_smul]
      · intro a b; erw [P1.d_add, freeAbExtend_add]
      · intro k a; erw [P1.d_smul, freeAbExtend_smul]
      intro b
      dsimp only [P1, P2, coneCx]
      erw [freeAbExtend_of, freeAbExtend_of]
      cases b with
      | inl a =>
          cases n with
          | zero =>
              simp only [Pfun, coneDiffBasis]
              have hnat0 : (suspMap c).f 0 ((pSusp A).f 0 (freeAbOf a)) = (pSusp X).f 0 (fX.f 0 (freeAbOf a)) :=
                natural_pSusp c 0 _
              erw [freeAbExtend_add, coneDiff_inA_zero, coneDiff_inD,
                  freeAbLinear_sub _ (freeAbExtend_add _) (freeAbExtend_smul _),
                  hP_inC, hP_inD, fM.comm, (hSusp A).hom_zero,
                  freeAbLinear_sub _ (fM.f_add 0) (fM.f_smul 0),
                  freeAbLinear_sub _ (coneInD_add 0) (coneInD_smul 0)]
              rw [hnat0]
              apply freeAb_ext; intro x
              dsimp only [fSusp, chainMapComp, chainMapId]
              repeat erw [freeAbCoeff_add]
              repeat erw [freeAbCoeff_neg]
              omega
          | succ n =>
              simp only [Pfun, coneDiffBasis]
              erw [freeAbExtend_add, coneDiff_inA_succ, coneDiff_inD,
                  freeAbExtend_add, freeAbLinear_neg _ (freeAbExtend_smul _),
                  freeAbLinear_sub _ (freeAbExtend_add _) (freeAbExtend_smul _),
                  hP_inA, hP_inC, hP_inD, (pSusp A).comm, natural_pSusp c (n + 1),
                  fM.comm]
              have hhom := (hSusp A).hom_succ n (freeAbOf a)
              have hhomM := congrArg (fun z => coneInD (A := suspCx A) (C := suspCx X) (n + 1) (fM.f (n + 1) z)) hhom
              rw [fM.f_add, coneInD_add,
                  freeAbLinear_sub _ (fM.f_add (n + 1)) (fM.f_smul (n + 1)),
                  freeAbLinear_sub _ (coneInD_add (n + 1)) (coneInD_smul (n + 1))] at hhomM
              apply freeAb_ext; intro x
              have cx := congrArg (fun z => freeAbCoeff z x) hhomM
              dsimp only [fSusp, fX, chainMapComp, chainMapId] at cx ⊢
              repeat (first | erw [freeAbCoeff_add] | erw [freeAbCoeff_sub] | erw [freeAbCoeff_neg])
              repeat (first | erw [freeAbCoeff_add] at cx | erw [freeAbCoeff_sub] at cx | erw [freeAbCoeff_neg] at cx)
              omega
      | inr cd =>
          cases cd with
          | inl x =>
              cases n <;> (simp only [Pfun, coneDiffBasis]; erw [coneDiff_inC, hP_inC, (pSusp X).comm])
          | inr m =>
              cases n with
              | zero => simp only [Pfun, coneDiffBasis]; erw [coneDiff_inD]
              | succ n => simp only [Pfun, coneDiffBasis]; erw [coneDiff_inD, hP_inD]
  }
  -- Prove P ∘ I = id (strictly!)
  have hPI : chainMapComp P I = chainMapId P2 := by
    have hf : (chainMapComp P I).f = (chainMapId P2).f := by
      funext n u
      revert u
      refine freeAbLinear_eq _ (fun x => x)
        ?_ ?_
        (fun _ _ => rfl) (fun _ _ => rfl) ?_
      · intro a b; dsimp only [chainMapComp]; rw [I.f_add, P.f_add]
      · intro k a; dsimp only [chainMapComp]; rw [I.f_smul, P.f_smul]
      intro b
      dsimp only [chainMapComp, chainMapId, P, I]
      erw [freeAbExtend_of]
      cases n with
      | zero =>
          cases b with
          | inl x => simp only [Ifun]; erw [hP_inC, pSusp_iSusp_id]; rfl
          | inr m => simp only [Ifun]; erw [hP_inD]; rfl
      | succ n =>
          cases b with
          | inl a =>
              simp only [Ifun]
              erw [hP_inA, pSusp_iSusp_id, hSusp_iSusp_zero,
                  freeAbLinear_zero (fM.f (n + 1)) (fM.f_smul (n + 1)),
                  freeAbLinear_zero (coneInD (n + 1)) (coneInD_smul (n + 1)),
                  freeAbAdd_zero]; rfl
          | inr cd =>
              cases cd with
              | inl x => simp only [Ifun]; erw [hP_inC, pSusp_iSusp_id]; rfl
              | inr m => simp only [Ifun]; erw [hP_inD]; rfl
    cases h1 : chainMapComp P I
    cases h2 : chainMapId P2
    simp only [ChainMap.mk.injEq]; rw [h1, h2] at hf; exact hf
  -- Homotopy H : I ∘ P ≃ id on P1: H(a, c, d) = (-hSusp A a, hSusp X c, 0)!
  let Hfun : ∀ n, P1.basis n → FreeAb (P1.basis (n + 1)) (P1.decBasis (n + 1))
    | 0, Sum.inl x => coneInC 1 ((hSusp X).h 0 (freeAbOf x))
    | 0, Sum.inr _ => freeAbZero
    | n + 1, Sum.inl a => freeAbNeg (coneInA (n + 1) ((hSusp A).h n (freeAbOf a)))
    | n + 1, Sum.inr (Sum.inl x) => coneInC (n + 2) ((hSusp X).h (n + 1) (freeAbOf x))
    | n + 1, Sum.inr (Sum.inr _) => freeAbZero
  have hH_inA : ∀ n u, freeAbExtend (Hfun (n + 1)) (coneInA n u) = freeAbNeg (coneInA (n + 1) ((hSusp A).h n u)) := by
    intro n u
    revert u
    refine freeAbLinear_eq _ _
      ?_ ?_
      ?_
      ?_ ?_
    · intro a b; erw [coneInA_add, freeAbExtend_add]
    · intro k a; erw [coneInA_smul, freeAbExtend_smul]
    · intro a b; erw [(hSusp A).h_add, coneInA_add, freeAbNeg_add]; rfl
    · intro k a; erw [(hSusp A).h_smul, coneInA_smul, freeAbNeg_smul]; rfl
    intro a; unfold coneInA; erw [freeAbExtend_of]; rfl
  have hH_inC : ∀ n u, freeAbExtend (Hfun n) (coneInC n u) = coneInC (n + 1) ((hSusp X).h n u) := by
    intro n u
    revert u
    refine freeAbLinear_eq _ _
      ?_ ?_
      ?_ ?_ ?_
    · intro a b; erw [coneInC_add, freeAbExtend_add]
    · intro k a; erw [coneInC_smul, freeAbExtend_smul]
    · intro a b; erw [(hSusp X).h_add, coneInC_add]; rfl
    · intro k a; erw [(hSusp X).h_smul, coneInC_smul]; rfl
    intro x; cases n <;> (unfold coneInC; erw [freeAbExtend_of]; rfl)
  have hH_inD : ∀ n u, freeAbExtend (Hfun n) (coneInD n u) = freeAbZero := by
    intro n u
    revert u
    refine freeAbLinear_eq _ (fun _ => freeAbZero)
      ?_ ?_
      (fun _ _ => (freeAbAdd_zero _).symm) (fun k _ => (freeAbSmul_zero k).symm) ?_
    · intro a b; erw [coneInD_add, freeAbExtend_add]
    · intro k a; erw [coneInD_smul, freeAbExtend_smul]
    intro m; cases n <;> (unfold coneInD; erw [freeAbExtend_of])
  let H : ChainHomotopy (chainMapComp I P) (chainMapId P1) := {
    h := fun n => freeAbExtend (Hfun n)
    h_add := fun n => freeAbExtend_add _
    h_smul := fun n => freeAbExtend_smul _
    hom_zero := fun u => by
      revert u
      refine freeAbLinear_eq _ _
        ?_ ?_
        ?_
        ?_ ?_
      · intro a b; rw [freeAbExtend_add, P1.d_add]
      · intro k a; rw [freeAbExtend_smul, P1.d_smul]
      · intro a b; dsimp only [chainMapComp, chainMapId]; rw [P.f_add, I.f_add]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_add]; omega
      · intro k a; dsimp only [chainMapComp, chainMapId]; rw [P.f_smul, I.f_smul]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_smul]; exact (Int.mul_sub _ _ _).symm
      intro b
      dsimp only [P1, coneCx, chainMapComp, chainMapId, I, P]
      erw [freeAbExtend_of, freeAbExtend_of]
      cases b with
      | inl x =>
          simp only [Hfun, Pfun]
          erw [coneDiff_inC, hI_inC, (hSusp X).hom_zero,
              freeAbLinear_sub _ (coneInC_add 0) (coneInC_smul 0)]; rfl
      | inr m =>
          simp only [Hfun, Pfun]
          erw [freeAbExtend_zero, hI_inD]; exact (freeAbSub_self _).symm
    hom_succ := fun n u => by
      revert u
      refine freeAbLinear_eq _ _
        ?_
        ?_
        ?_
        ?_ ?_
      · intro a b; rw [freeAbExtend_add, P1.d_add, P1.d_add, freeAbExtend_add]; apply freeAb_ext; intro x; simp only [freeAbCoeff_add]; omega
      · intro k a; rw [freeAbExtend_smul, P1.d_smul, P1.d_smul, freeAbExtend_smul, freeAbSmul_add]
      · intro a b; dsimp only [chainMapComp, chainMapId]; rw [P.f_add, I.f_add]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_add]; omega
      · intro k a; dsimp only [chainMapComp, chainMapId]; rw [P.f_smul, I.f_smul]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_smul]; exact (Int.mul_sub _ _ _).symm
      intro b
      dsimp only [P1, coneCx, chainMapComp, chainMapId, I, P]
      erw [freeAbExtend_of, freeAbExtend_of, freeAbExtend_of]
      cases b with
      | inl a =>
          simp only [Hfun, Pfun]
          erw [freeAbLinear_neg _ (freeAbExtend_smul _), coneDiff_inA_succ,
              freeAbExtend_add, hI_inA, hI_inD]
          cases n with
          | zero =>
              simp only [coneDiffBasis]
              erw [freeAbLinear_sub _ (freeAbExtend_add _) (freeAbExtend_smul _),
                  hH_inD 0, hH_inC 0, freeAbSub_zero]
              dsimp only [fX]
              erw [(hSusp A).hom_zero,
                  freeAbLinear_sub _ (coneInA_add 0) (coneInA_smul 0)]
              apply freeAb_ext; intro x
              dsimp only [chainMapComp, chainMapId]
              repeat (first | erw [freeAbCoeff_add] | erw [freeAbCoeff_sub] | erw [freeAbCoeff_neg])
          | succ n =>
              simp only [coneDiffBasis]
              erw [freeAbExtend_add, freeAbLinear_neg _ (freeAbExtend_smul _),
                  freeAbLinear_sub _ (freeAbExtend_add _) (freeAbExtend_smul _),
                  hH_inA, hH_inC, hH_inD, freeAbSub_zero, freeAbNeg_neg, ← natural_hSusp c (n + 1)]
              have hhom := congrArg (coneInA (C := barCx (james X)) (D := barCx M) (n + 1)) ((hSusp A).hom_succ n (freeAbOf a))
              rw [coneInA_add, freeAbLinear_sub _ (coneInA_add (n + 1)) (coneInA_smul (n + 1))] at hhom
              have ha : coneInA (C := barCx (james X)) (D := barCx M) (n + 1) (freeAbOf a) =
                  freeAbOf (dec := P1.decBasis (n + 2)) (Sum.inl a) := by
                unfold coneInA; exact freeAbExtend_of _ a
              dsimp only [fX, chainMapComp, chainMapId] at hhom ⊢
              erw [ha] at hhom
              have halg : ∀ (E G B A_ C D : FreeAb (P1.basis (n + 2)) (P1.decBasis (n + 2))),
                  freeAbAdd E G = freeAbSub B A_ →
                  freeAbAdd (freeAbNeg (freeAbAdd (freeAbNeg E) (freeAbSub C D))) (freeAbAdd G C) =
                  freeAbSub (freeAbAdd B D) A_ := by
                intro E G B A_ C D hEG
                apply freeAb_ext; intro x
                have hx := congrArg (fun z => freeAbCoeff z x) hEG
                simp only [freeAbCoeff_add, freeAbCoeff_sub, freeAbCoeff_neg] at hx ⊢; omega
              exact halg _ _ _ _ _ _ hhom
      | inr cd =>
          cases cd with
          | inl x =>
              cases n with
              | zero =>
                  simp only [Hfun, Pfun, coneDiffBasis]
                  erw [coneDiff_inC, hH_inC, hI_inC, ← coneInC_add, (hSusp X).hom_succ 0,
                      freeAbLinear_sub _ (coneInC_add 1) (coneInC_smul 1)]; rfl
              | succ n =>
                  simp only [Hfun, Pfun, coneDiffBasis]
                  erw [coneDiff_inC, hH_inC, hI_inC, ← coneInC_add, (hSusp X).hom_succ (n + 1),
                      freeAbLinear_sub _ (coneInC_add (n + 2)) (coneInC_smul (n + 2))]; rfl
          | inr m =>
              cases n <;>
                (simp only [Hfun, Pfun, coneDiffBasis];
                 erw [freeAbExtend_zero, freeAbZero_add];
                 try erw [hH_inD];
                 erw [hI_inD];
                 exact (freeAbSub_self _).symm)
  }
  refine ⟨P, I, ⟨H⟩, ?_⟩
  rw [hPI]
  exact ⟨chainHomotopyZero (chainMapId P2)⟩

/-! ### Cone-to-Split Equivalence: `coneCx (suspMap c) f_susp ≃ splitCx M (cofibCompl c)` -/

private theorem splitCx_d0_inl (M : MonData) (Y : Type) (decY : DecidableEq Y) (t : BarTuple M 1) :
    (splitCx M Y decY).d 0 (freeAbOf (Sum.inl t)) = freeAbZero := by
  dsimp only [splitCx, coinvCx, amalgRes]
  erw [freeAbExtend_of, freeAbExtend_of]
  simp only [amalgResDiffBasis]
  erw [coinv_sub, coinv_of, freeAbSub_self]; rfl

private theorem splitCx_d0_inr (M : MonData) (Y : Type) (decY : DecidableEq Y) (y : Y) :
    (splitCx M Y decY).d 0 (freeAbOf (Sum.inr y)) = freeAbZero := by
  dsimp only [splitCx, coinvCx, amalgRes]
  erw [freeAbExtend_of, freeAbExtend_of]
  simp only [amalgResDiffBasis]
  erw [coinv_sub, coinv_of, freeAbSub_self]; rfl

private theorem splitCx_d1_eq (M : MonData) (Y : Type) (decY : DecidableEq Y) (u : FreeAb (BarTuple M 2) (barTupleDecEq M 2)) :
    (splitCx M Y decY).d 1 u =
      freeAbExtend (fun t => freeAbOf (dec := splitBasisDecEq M Y decY 1) (Sum.inl t)) ((barCx M).d 1 u) := by
  revert u
  refine freeAbLinear_eq _ _
    ((splitCx M Y decY).d_add 1) ((splitCx M Y decY).d_smul 1)
    ?_ ?_ ?_
  · intro a b; erw [(barCx M).d_add, freeAbExtend_add]; rfl
  · intro k a; erw [(barCx M).d_smul, freeAbExtend_smul]; rfl
  intro t
  dsimp only [splitCx, coinvCx, amalgRes, barCx]
  erw [freeAbExtend_of, freeAbExtend_of, freeAbExtend_of]
  simp only [amalgResDiffBasis]
  have hcp : ∀ (v : FreeAb (M.carrier × BarTuple M 1) (prodDecEq M.decEq (barTupleDecEq M 1))),
      coinv (pushM decY (M.one, []) Sum.inl v) =
      freeAbExtend (fun t' => freeAbOf (dec := splitBasisDecEq M Y decY 1) (Sum.inl t')) (coinv v) := by
    intro v
    revert v
    refine freeAbLinear_eq _ _
      ?_ ?_
      ?_ ?_ ?_
    · intro a b; unfold pushM; erw [freeAbExtend_add, coinv_add]
    · intro k a; unfold pushM; erw [freeAbExtend_smul, coinv_smul]
    · intro a b; erw [coinv_add, freeAbExtend_add]; rfl
    · intro k a; erw [coinv_smul, freeAbExtend_smul]; rfl
    intro ⟨m, s⟩
    show coinv (freeAbExtend _ (freeAbOf (m, s))) = freeAbExtend _ (coinv (freeAbOf (m, s)))
    erw [freeAbExtend_of, coinv_of, coinv_of, freeAbExtend_of]; rfl
  erw [hcp]
  congr 1
  unfold barResDiffBasis barDiffBasis
  rw [coinv_add, coinv_add, coinv_of, coinv_smul, coinv_of,
      sumFinFreeAb_map coinv coinv_add coinv_smul]
  congr 1; congr 1; apply sumFinFreeAb_congr; intro i
  cases barFaceMul i t with | none => rfl | some t' => rw [coinv_smul, coinv_of]

private theorem splitCx_d_ge2_eq (M : MonData) (Y : Type) (decY : DecidableEq Y) (n : Nat)
    (u : FreeAb (BarTuple M (n + 3)) (barTupleDecEq M (n + 3))) :
    (splitCx M Y decY).d (n + 2) u = (barCx M).d (n + 2) u := by
  revert u
  refine freeAbLinear_eq _ _
    ((splitCx M Y decY).d_add (n + 2)) ((splitCx M Y decY).d_smul (n + 2))
    ((barCx M).d_add (n + 2)) ((barCx M).d_smul (n + 2)) ?_
  intro t
  dsimp only [splitCx, coinvCx, amalgRes, barCx]
  erw [freeAbExtend_of, freeAbExtend_of, freeAbExtend_of]
  simp only [amalgResDiffBasis]
  have hcp : ∀ (v : FreeAb (M.carrier × BarTuple M (n + 2)) (prodDecEq M.decEq (barTupleDecEq M (n + 2)))),
      coinv (pushM decY (M.one, []) id v) = coinv v := by
    intro v
    revert v
    refine freeAbLinear_eq _ coinv
      ?_ ?_
      coinv_add coinv_smul ?_
    · intro a b; unfold pushM; erw [freeAbExtend_add, coinv_add]
    · intro k a; unfold pushM; erw [freeAbExtend_smul, coinv_smul]
    intro ⟨m, s⟩
    show coinv (freeAbExtend _ (freeAbOf (m, s))) = coinv (freeAbOf (m, s))
    erw [freeAbExtend_of, coinv_of]
  erw [hcp]
  unfold barResDiffBasis barDiffBasis
  rw [coinv_add, coinv_add, coinv_of, coinv_smul, coinv_of,
      sumFinFreeAb_map coinv coinv_add coinv_smul]
  congr 1; congr 1; apply sumFinFreeAb_congr; intro i
  cases barFaceMul i t with | none => rfl | some t' => rw [coinv_smul, coinv_of]

private theorem cone_susp_equiv_split {A X : PtSet} (c : PtCofib A X)
    (M : MonData) (f : PtMap A (monToPt M)) :
    let Y := cofibCompl c
    let decY := cofibComplDecEq c
    let fSusp := chainMapComp (barMap (jamesLift f)) (iSusp A)
    ChainHomotopyEquiv (coneCx (suspMap c) fSusp) (splitCx M Y decY) := by
  intro Y decY fSusp
  let P := coneCx (suspMap c) fSusp
  let S := splitCx M Y decY
  let inl1 : FreeAb (BarTuple M 1) (barTupleDecEq M 1) → FreeAb (SplitBasis M Y 1) (splitBasisDecEq M Y decY 1) :=
    freeAbExtend (fun t => freeAbOf (dec := splitBasisDecEq M Y decY 1) (Sum.inl t))
  -- Φ : P → S
  let Φfun : ∀ n, P.basis n → FreeAb (S.basis n) (S.decBasis n)
    | 0, Sum.inl () => freeAbOf Fin.elim0
    | 0, Sum.inr t => freeAbOf t
    | 1, Sum.inl () => freeAbZero
    | 1, Sum.inr (Sum.inl x) =>
        match h : c.matchA x.1 with
        | some a =>
            have ha_ne : a ≠ A.pt := fun ha => x.2 ((c.matchA_some x.1 a).mp h ▸ ha ▸ c.map.map_pt)
            inl1 (fSusp.f 1 (freeAbOf ⟨a, ha_ne⟩))
        | none => freeAbOf (Sum.inr ⟨x.1, h⟩)
    | 1, Sum.inr (Sum.inr t) => freeAbOf (Sum.inl t)
    | 2, Sum.inl _ => freeAbZero
    | 2, Sum.inr (Sum.inl e) => Empty.elim e
    | 2, Sum.inr (Sum.inr t) => freeAbOf t
    | n + 3, Sum.inl e => Empty.elim e
    | n + 3, Sum.inr (Sum.inl e) => Empty.elim e
    | n + 3, Sum.inr (Sum.inr t) => freeAbOf t
  have hΦ_inD0 : ∀ u, freeAbExtend (Φfun 0) (coneInD (A := suspCx A) 0 u) = u := by
    intro u
    revert u
    refine freeAbLinear_eq _ (fun x => x)
      ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · intro a b; erw [coneInD_add, freeAbExtend_add]; rfl
    · intro k a; erw [coneInD_smul, freeAbExtend_smul]; rfl
    intro t; unfold coneInD
    erw [freeAbExtend_of]; rfl
  have hΦ_inD1 : ∀ u, freeAbExtend (Φfun 1) (coneInD 1 u) = inl1 u := by
    intro u
    revert u
    refine freeAbLinear_eq _ _
      ?_ ?_
      (freeAbExtend_add _) (freeAbExtend_smul _) ?_
    · intro a b; erw [coneInD_add, freeAbExtend_add]
    · intro k a; erw [coneInD_smul, freeAbExtend_smul]
    intro t; unfold coneInD inl1
    erw [freeAbExtend_of]
  have hΦ_inD2 : ∀ n u, freeAbExtend (Φfun (n + 2)) (coneInD (n + 2) u) = u := by
    intro n u
    revert u
    refine freeAbLinear_eq _ (fun x => x)
      ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · intro a b; erw [coneInD_add, freeAbExtend_add]; rfl
    · intro k a; erw [coneInD_smul, freeAbExtend_smul]; rfl
    intro t; cases n <;> (unfold coneInD; erw [freeAbExtend_of]; rfl)
  have hS_d0_zero : ∀ u, S.d 0 u = freeAbZero := by
    intro u
    refine freeAbLinear_eq (S.d 0) (fun _ => freeAbZero) (S.d_add 0) (S.d_smul 0)
      (fun _ _ => (freeAbAdd_zero _).symm) (fun k _ => (freeAbSmul_zero k).symm) ?_ u
    intro b; cases b with | inl t => exact splitCx_d0_inl M Y decY t | inr y => exact splitCx_d0_inr M Y decY y
  let Φ : ChainMap P S := {
    f := fun n => freeAbExtend (Φfun n)
    f_add := fun n => freeAbExtend_add _
    f_smul := fun n => freeAbExtend_smul _
    comm := fun n u => by
      revert u
      refine freeAbLinear_eq _ _
        ?_ ?_
        ?_ ?_ ?_
      · intro a b; erw [freeAbExtend_add, S.d_add]
      · intro k a; erw [freeAbExtend_smul, S.d_smul]
      · intro a b; erw [P.d_add, freeAbExtend_add]
      · intro k a; erw [P.d_smul, freeAbExtend_smul]
      intro b
      dsimp only [P, S, coneCx]
      erw [freeAbExtend_of, freeAbExtend_of]
      cases n with
      | zero =>
          rw [hS_d0_zero]
          cases b with
          | inl u0 =>
              cases u0
              simp only [coneDiffBasis]
              erw [freeAbLinear_sub _ (freeAbExtend_add _) (freeAbExtend_smul _), hΦ_inD0]
              have hC : freeAbExtend (Φfun 0) (coneInC (A := suspCx A) 0 ((suspMap c).f 0 (freeAbOf ()))) = freeAbOf Fin.elim0 := by
                dsimp only [suspMap, suspMapBasis, coneInC]
                erw [freeAbExtend_of]; rfl
              have hD : fSusp.f 0 (freeAbOf ()) = freeAbOf Fin.elim0 := by
                dsimp only [fSusp, chainMapComp, barMap]
                erw [iSusp_deg0, freeAbExtend_of]
                change barMapBasis (jamesLift f) 0 (Fin.elim0 : BarTuple (james A) 0) = freeAbOf Fin.elim0
                erw [barMapBasis_eq_proj]; dsimp only [projNormBasis]
                split
                · congr 1; funext i; exact Fin.elim0 i
                · rename_i h _; exact absurd (fun i => Fin.elim0 i) h
              erw [hC, hD, freeAbSub_self]
          | inr cd =>
              cases cd with
              | inl x => simp only [coneDiffBasis]; rfl
              | inr t =>
                  simp only [coneDiffBasis]
                  erw [hΦ_inD0]
                  dsimp only [barCx]
                  erw [freeAbExtend_of]; unfold barDiffBasis
                  simp only [sumFinFreeAb, altSign, freeAbAdd_zero]
                  have h1 : barFaceDrop0 t = Fin.elim0 := funext (fun i => Fin.elim0 i)
                  have h2 : barFaceDropLast t = Fin.elim0 := funext (fun i => Fin.elim0 i)
                  rw [h1, h2]; exact (freeAbSub_self _).symm
      | succ n =>
          cases n with
          | zero =>
              cases b with
              | inl a =>
                  simp only [Φfun, coneDiffBasis]
                  erw [freeAbLinear_zero (S.d 1) (S.d_smul 1), freeAbExtend_add,
                      freeAbLinear_neg _ (freeAbExtend_smul _),
                      freeAbLinear_sub _ (freeAbExtend_add _) (freeAbExtend_smul _), hΦ_inD1]
                  have hA0 : (suspCx A).d 0 (freeAbOf a) = freeAbZero := rfl
                  erw [hA0, freeAbLinear_zero (coneInA 0) (coneInA_smul 0), freeAbExtend_zero,
                      freeAbNeg_zero, freeAbZero_add]
                  have hC : freeAbExtend (Φfun 1) (coneInC 1 ((suspMap c).f 1 (freeAbOf a))) =
                      inl1 (fSusp.f 1 (freeAbOf a)) := by
                    dsimp only [suspMap, suspMapBasis, coneInC]
                    erw [freeAbExtend_of]
                    simp only [Φfun]
                    have hm : c.matchA (cofibNonPtMap c a).1 = some a.1 := (c.matchA_some _ _).mpr rfl
                    split
                    · rename_i a' ha'
                      rw [hm] at ha'; cases ha'; rfl
                    · rename_i hnone
                      rw [hm] at hnone; cases hnone
                  erw [hC, freeAbSub_self]
              | inr cd =>
                  cases cd with
                  | inl e => exact Empty.elim e
                  | inr t =>
                      simp only [Φfun, coneDiffBasis]
                      erw [hΦ_inD1, splitCx_d1_eq]; rfl
          | succ n =>
              cases b with
              | inl e => exact Empty.elim e
              | inr cd =>
                  cases cd with
                  | inl e => exact Empty.elim e
                  | inr t =>
                      simp only [Φfun, coneDiffBasis]
                      erw [hΦ_inD2, splitCx_d_ge2_eq]; rfl
  }
  -- Ψ : S → P
  let Ψfun : ∀ n, S.basis n → FreeAb (P.basis n) (P.decBasis n)
    | 0, t => freeAbOf (Sum.inr t)
    | 1, Sum.inl t => freeAbOf (Sum.inr (Sum.inr t))
    | 1, Sum.inr y => freeAbOf (Sum.inr (Sum.inl ⟨y.1, cofibCompl_ne_pt c y⟩))
    | n + 2, t => freeAbOf (Sum.inr (Sum.inr t))
  have hΨ_inl1 : ∀ u, freeAbExtend (Ψfun 1) (inl1 u) = coneInD 1 u := by
    intro u
    revert u
    refine freeAbLinear_eq _ _
      ?_ ?_
      (coneInD_add (A := suspCx A) (C := suspCx X) (D := barCx M) 1)
      (coneInD_smul (A := suspCx A) (C := suspCx X) (D := barCx M) 1) ?_
    · intro a b; unfold inl1; erw [freeAbExtend_add, freeAbExtend_add]
    · intro k a; unfold inl1; erw [freeAbExtend_smul, freeAbExtend_smul]
    intro t; unfold inl1 coneInD; erw [freeAbExtend_of]; rfl
  let Ψ : ChainMap S P := {
    f := fun n => freeAbExtend (Ψfun n)
    f_add := fun n => freeAbExtend_add _
    f_smul := fun n => freeAbExtend_smul _
    comm := fun n u => by
      revert u
      refine freeAbLinear_eq _ _
        ?_ ?_
        ?_ ?_ ?_
      · intro a b; rw [freeAbExtend_add, P.d_add]
      · intro k a; rw [freeAbExtend_smul, P.d_smul]
      · intro a b; rw [S.d_add, freeAbExtend_add]
      · intro k a; rw [S.d_smul, freeAbExtend_smul]
      intro b
      dsimp only [P, S, coneCx]
      erw [freeAbExtend_of]
      cases n with
      | zero =>
          erw [hS_d0_zero, freeAbExtend_zero]
          cases b with
          | inl t =>
              simp only [Ψfun]; erw [freeAbExtend_of]; simp only [coneDiffBasis]
              have hd0 : (barCx M).d 0 (freeAbOf t) = freeAbZero := by
                dsimp only [barCx]
                erw [freeAbExtend_of]; unfold barDiffBasis
                simp only [sumFinFreeAb, altSign, freeAbAdd_zero]
                have h1 : barFaceDrop0 t = Fin.elim0 := funext (fun i => Fin.elim0 i)
                have h2 : barFaceDropLast t = Fin.elim0 := funext (fun i => Fin.elim0 i)
                rw [h1, h2]; exact freeAbSub_self _
              rw [hd0]; rfl
          | inr y => simp only [Ψfun]; erw [freeAbExtend_of]; rfl
      | succ n =>
          cases n with
          | zero =>
              simp only [Ψfun]
              erw [freeAbExtend_of, splitCx_d1_eq, hΨ_inl1]; rfl
          | succ n =>
              simp only [Ψfun]
              erw [freeAbExtend_of, splitCx_d_ge2_eq]
              simp only [coneDiffBasis]
              have hΨ_d2 : ∀ v, freeAbExtend (Ψfun (n + 2)) v = coneInD (n + 2) v := by
                intro v
                revert v
                refine freeAbLinear_eq _ _ (freeAbExtend_add _) (freeAbExtend_smul _)
                  (coneInD_add (n + 2)) (coneInD_smul (n + 2)) ?_
                intro t; unfold coneInD; erw [freeAbExtend_of]; rfl
              erw [hΨ_d2]; rfl
  }
  -- Φ ∘ Ψ = id (strictly!)
  have hΦΨ : chainMapComp Φ Ψ = chainMapId S := by
    have hf : (chainMapComp Φ Ψ).f = (chainMapId S).f := by
      funext n u
      revert u
      refine freeAbLinear_eq _ (fun x => x)
        ?_ ?_
        (fun _ _ => rfl) (fun _ _ => rfl) ?_
      · intro a b; dsimp only [chainMapComp]; rw [Ψ.f_add, Φ.f_add]
      · intro k a; dsimp only [chainMapComp]; rw [Ψ.f_smul, Φ.f_smul]
      intro b
      dsimp only [chainMapComp, chainMapId, Φ, Ψ]
      erw [freeAbExtend_of]
      cases n with
      | zero => simp only [Ψfun]; erw [freeAbExtend_of]
      | succ n =>
          cases n with
          | zero =>
              cases b with
              | inl t => simp only [Ψfun]; erw [freeAbExtend_of]
              | inr y =>
                  simp only [Ψfun]; erw [freeAbExtend_of]; simp only [Φfun]
                  have hy : c.matchA y.1 = none := y.2
                  split
                  · rename_i a ha; rw [hy] at ha; cases ha
                  · rfl
          | succ n =>
              cases n <;> (simp only [Ψfun]; erw [freeAbExtend_of])
    cases h1 : chainMapComp Φ Ψ
    cases h2 : chainMapId S
    simp only [ChainMap.mk.injEq]; rw [h1, h2] at hf; exact hf
  -- Homotopy H : Ψ ∘ Φ ≃ id on P
  let Hfun : ∀ n, P.basis n → FreeAb (P.basis (n + 1)) (P.decBasis (n + 1))
    | 0, Sum.inl () => freeAbNeg (freeAbOf (Sum.inl ()))
    | 0, Sum.inr _ => freeAbZero
    | 1, Sum.inl () => freeAbZero
    | 1, Sum.inr (Sum.inl x) =>
        match h : c.matchA x.1 with
        | some a =>
            have ha_ne : a ≠ A.pt := fun ha => x.2 ((c.matchA_some x.1 a).mp h ▸ ha ▸ c.map.map_pt)
            freeAbNeg (freeAbOf (Sum.inl ⟨a, ha_ne⟩))
        | none => freeAbZero
    | 1, Sum.inr (Sum.inr _) => freeAbZero
    | _ + 2, _ => freeAbZero
  have hH_zero : ∀ u, P.d 0 (freeAbExtend (Hfun 0) u) = freeAbSub ((chainMapComp Ψ Φ).f 0 u) ((chainMapId P).f 0 u) := by
      intro u
      revert u
      refine freeAbLinear_eq _ _
        ?_ ?_
        ?_
        ?_ ?_
      · intro a b; rw [freeAbExtend_add, P.d_add]
      · intro k a; rw [freeAbExtend_smul, P.d_smul]
      · intro a b; dsimp only [chainMapComp, chainMapId]; rw [Φ.f_add, Ψ.f_add]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_add]; omega
      · intro k a; dsimp only [chainMapComp, chainMapId]; rw [Φ.f_smul, Ψ.f_smul]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_smul]; exact (Int.mul_sub _ _ _).symm
      intro b
      dsimp only [P, coneCx, chainMapComp, chainMapId, Ψ, Φ]
      erw [freeAbExtend_of, freeAbExtend_of]
      cases b with
      | inl u0 =>
          cases u0
          simp only [Hfun, Φfun]
          erw [freeAbLinear_neg _ (freeAbExtend_smul _), freeAbExtend_of]
          simp only [coneDiffBasis, Ψfun]
          have hC : coneInC (A := suspCx A) 0 ((suspMap c).f 0 (freeAbOf ())) =
              freeAbOf (dec := P.decBasis 0) (Sum.inl ()) := by
            dsimp only [suspMap]
            erw [freeAbExtend_of]; simp only [suspMapBasis, coneInC]; exact freeAbExtend_of _ _
          have hD : coneInD (A := suspCx A) (C := suspCx X) 0 (fSusp.f 0 (freeAbOf ())) =
              freeAbOf (dec := P.decBasis 0) (Sum.inr Fin.elim0) := by
            have h1 : fSusp.f 0 (freeAbOf ()) = freeAbOf Fin.elim0 := by
              dsimp only [fSusp, chainMapComp, barMap]
              erw [iSusp_deg0, freeAbExtend_of]
              change barMapBasis (jamesLift f) 0 (Fin.elim0 : BarTuple (james A) 0) = freeAbOf Fin.elim0
              erw [barMapBasis_eq_proj]; dsimp only [projNormBasis]
              split
              · congr 1; funext i; exact Fin.elim0 i
              · rename_i h _; exact absurd (fun i => Fin.elim0 i) h
            rw [h1]; unfold coneInD; exact freeAbExtend_of _ _
          erw [hC, hD, freeAbExtend_of]
          apply freeAb_ext; intro x
          erw [freeAbCoeff_neg, freeAbCoeff_sub, freeAbCoeff_sub]
          have hbd : freeAbCoeff (freeAbOf (dec := P.decBasis 0) (Sum.inl ())) x =
              freeAbCoeff (freeAbOf (dec := coneBasisDecEq (suspCx A) (suspCx X) (barCx M) 0) (Sum.inl ())) x := rfl
          have hae : freeAbCoeff (freeAbOf (dec := P.decBasis 0) (Sum.inr Fin.elim0)) x =
              freeAbCoeff (freeAbOf (dec := coneBasisDecEq (suspCx A) (suspCx X) (barCx M) 0) (Sum.inr Fin.elim0)) x := rfl
          erw [hbd, hae]; omega
      | inr t =>
          simp only [Hfun, Φfun]
          erw [freeAbExtend_zero, freeAbExtend_of]
          exact (freeAbSub_self _).symm
  have hH_succ : ∀ n u, freeAbAdd (P.d (n + 1) (freeAbExtend (Hfun (n + 1)) u)) (freeAbExtend (Hfun n) (P.d n u)) =
      freeAbSub ((chainMapComp Ψ Φ).f (n + 1) u) ((chainMapId P).f (n + 1) u) := by
      intro n u
      revert u
      refine freeAbLinear_eq _ _
        ?_
        ?_
        ?_
        ?_ ?_
      · intro a b; rw [freeAbExtend_add, P.d_add, P.d_add, freeAbExtend_add]; apply freeAb_ext; intro x; simp only [freeAbCoeff_add]; omega
      · intro k a; rw [freeAbExtend_smul, P.d_smul, P.d_smul, freeAbExtend_smul, freeAbSmul_add]
      · intro a b; dsimp only [chainMapComp, chainMapId]; rw [Φ.f_add, Ψ.f_add]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_add]; omega
      · intro k a; dsimp only [chainMapComp, chainMapId]; rw [Φ.f_smul, Ψ.f_smul]; apply freeAb_ext; intro x; simp only [freeAbCoeff_sub, freeAbCoeff_smul]; exact (Int.mul_sub _ _ _).symm
      intro b
      dsimp only [P, coneCx, chainMapComp, chainMapId, Ψ, Φ]
      erw [freeAbExtend_of, freeAbExtend_of, freeAbExtend_of]
      cases n with
      | zero =>
          cases b with
          | inl u0 =>
              cases u0
              simp only [Hfun, Φfun, coneDiffBasis]
              erw [freeAbExtend_zero, freeAbZero_add,
                  freeAbLinear_sub _ (freeAbExtend_add _) (freeAbExtend_smul _)]
              have hC : coneInC (A := suspCx A) 0 ((suspMap c).f 0 (freeAbOf ())) =
                  freeAbOf (dec := P.decBasis 0) (Sum.inl ()) := by
                dsimp only [suspMap]
                erw [freeAbExtend_of]; simp only [suspMapBasis, coneInC]; exact freeAbExtend_of _ _
              have hD : freeAbExtend (Hfun 0) (coneInD (A := suspCx A) (C := suspCx X) 0 (fSusp.f 0 (freeAbOf ()))) = freeAbZero := by
                have h1 : ∀ v, freeAbExtend (Hfun 0) (coneInD (A := suspCx A) (C := suspCx X) 0 v) = freeAbZero := by
                  intro v
                  revert v
                  refine freeAbLinear_eq _ (fun _ => freeAbZero)
                    ?_ ?_
                    (fun _ _ => (freeAbAdd_zero _).symm) (fun k _ => (freeAbSmul_zero k).symm) ?_
                  · intro a b; erw [coneInD_add, freeAbExtend_add]
                  · intro k a; erw [coneInD_smul, freeAbExtend_smul]
                  intro t; unfold coneInD; erw [freeAbExtend_of]
                exact h1 _
              erw [hC, hD, freeAbSub_zero, freeAbExtend_of]
          | inr cd =>
              cases cd with
              | inl x =>
                  simp only [Hfun, Φfun, coneDiffBasis]
                  have hd0 : (suspCx X).d 0 (freeAbOf x) = freeAbZero := rfl
                  erw [hd0, freeAbLinear_zero (coneInC 0) (coneInC_smul 0), freeAbExtend_zero, freeAbAdd_zero]
                  split
                  · rename_i a ha
                    have ha_ne : a ≠ A.pt := fun h => x.2 ((c.matchA_some x.1 a).mp ha ▸ h ▸ c.map.map_pt)
                    erw [freeAbLinear_neg _ (freeAbExtend_smul _), freeAbExtend_of, hΨ_inl1]
                    simp only [coneDiffBasis]
                    have hdA : (suspCx A).d 0 (freeAbOf ⟨a, ha_ne⟩) = freeAbZero := rfl
                    have hC : coneInC 1 ((suspMap c).f 1 (freeAbOf ⟨a, ha_ne⟩)) =
                        freeAbOf (dec := P.decBasis 1) (Sum.inr (Sum.inl x)) := by
                      dsimp only [suspMap]
                      erw [freeAbExtend_of]; simp only [suspMapBasis, coneInC]; erw [freeAbExtend_of]
                      congr 3; apply Subtype.ext; exact (c.matchA_some x.1 a).mp ha
                    erw [hdA, freeAbLinear_zero (coneInA 0) (coneInA_smul 0), freeAbNeg_zero, freeAbZero_add, hC]
                    apply freeAb_ext; intro z
                    erw [freeAbCoeff_neg, freeAbCoeff_sub, freeAbCoeff_sub]
                    have hbg : freeAbCoeff (coneInD (A := suspCx A) (C := suspCx X) (D := barCx M) 1 (fSusp.f 1 (freeAbOf ⟨a, ha_ne⟩))) z =
                        freeAbCoeff (coneInD (A := suspCx A) (C := suspCx X) (D := barCx M) (0 + 1) (fSusp.f (0 + 1) (freeAbOf ⟨a, ha_ne⟩))) z := rfl
                    have hbd : freeAbCoeff (freeAbOf (dec := P.decBasis 1) (Sum.inr (Sum.inl x))) z =
                        freeAbCoeff (freeAbOf (dec := coneBasisDecEq (suspCx A) (suspCx X) (barCx M) (0 + 1)) (Sum.inr (Sum.inl x))) z := rfl
                    erw [hbg, hbd]; omega
                  · rename_i hnone
                    erw [freeAbExtend_zero, freeAbExtend_of]
                    exact (freeAbSub_self _).symm
              | inr t =>
                  simp only [Hfun, Φfun, coneDiffBasis]
                  erw [freeAbExtend_zero, freeAbZero_add, freeAbExtend_of]
                  dsimp only [Ψfun]; exact (freeAbSub_self _).symm
      | succ n =>
          cases n with
          | zero =>
              cases b with
              | inl a =>
                  simp only [Hfun, Φfun, coneDiffBasis]
                  erw [freeAbExtend_zero, freeAbZero_add,
                      freeAbExtend_add, freeAbLinear_neg _ (freeAbExtend_smul _),
                      freeAbLinear_sub _ (freeAbExtend_add _) (freeAbExtend_smul _)]
                  have hdA : (suspCx A).d 0 (freeAbOf a) = freeAbZero := rfl
                  have hD : ∀ v, freeAbExtend (Hfun 1) (coneInD 1 v) = freeAbZero := by
                    intro v
                    revert v
                    refine freeAbLinear_eq _ (fun _ => freeAbZero)
                      ?_ ?_
                      (fun _ _ => (freeAbAdd_zero _).symm) (fun k _ => (freeAbSmul_zero k).symm) ?_
                    · intro x y; erw [coneInD_add, freeAbExtend_add]
                    · intro k x; erw [coneInD_smul, freeAbExtend_smul]
                    intro s; unfold coneInD; erw [freeAbExtend_of]
                  have hC : freeAbExtend (Hfun 1) (coneInC 1 ((suspMap c).f 1 (freeAbOf a))) =
                      freeAbNeg (freeAbOf (Sum.inl a)) := by
                    dsimp only [suspMap]
                    erw [freeAbExtend_of]; simp only [suspMapBasis]
                    simp only [Hfun]
                    have hm : c.matchA (cofibNonPtMap c a).1 = some a.1 := (c.matchA_some _ _).mpr rfl
                    split
                    · rename_i a' ha'; rw [hm] at ha'; cases ha'; rfl
                    · rename_i hnone; rw [hm] at hnone; cases hnone
                  erw [hdA, freeAbLinear_zero (coneInA 0) (coneInA_smul 0), freeAbExtend_zero,
                      freeAbNeg_zero, freeAbZero_add, hC, hD, freeAbSub_zero]
              | inr cd =>
                  cases cd with
                  | inl e => exact Empty.elim e
                  | inr t =>
                      simp only [Hfun, Φfun, coneDiffBasis]
                      erw [freeAbExtend_zero, freeAbZero_add, freeAbExtend_of]
                      have hD : ∀ v, freeAbExtend (Hfun 1) (coneInD 1 v) = freeAbZero := by
                        intro v
                        revert v
                        refine freeAbLinear_eq _ (fun _ => freeAbZero)
                          ?_ ?_
                          (fun _ _ => (freeAbAdd_zero _).symm) (fun k _ => (freeAbSmul_zero k).symm) ?_
                        · intro x y; erw [coneInD_add, freeAbExtend_add]
                        · intro k x; erw [coneInD_smul, freeAbExtend_smul]
                        intro s; unfold coneInD; erw [freeAbExtend_of]
                      erw [hD]; exact (freeAbSub_self _).symm
          | succ n =>
              cases b with
              | inl e => exact Empty.elim e
              | inr cd =>
                  cases cd with
                  | inl e => exact Empty.elim e
                  | inr t =>
                      simp only [Hfun, Φfun, coneDiffBasis]
                      erw [freeAbExtend_zero, freeAbZero_add, freeAbExtend_of]
                      have hH0 : ∀ (v : FreeAb (P.basis (n + 2)) (P.decBasis (n + 2))),
                          freeAbExtend (decα := P.decBasis (n + 2)) (decβ := P.decBasis (n + 3))
                            (fun (_ : P.basis (n + 2)) => (freeAbZero : FreeAb (P.basis (n + 3)) (P.decBasis (n + 3)))) v =
                          freeAbZero := by
                        intro v
                        revert v
                        refine freeAbLinear_eq _ (fun _ => freeAbZero) (freeAbExtend_add _) (freeAbExtend_smul _)
                          (fun _ _ => (freeAbAdd_zero _).symm) (fun k _ => (freeAbSmul_zero k).symm) ?_
                        intro s; exact freeAbExtend_of _ s
                      erw [hH0]; simp only [Ψfun]; exact (freeAbSub_self _).symm
  let H : ChainHomotopy (chainMapComp Ψ Φ) (chainMapId P) :=
    ⟨fun n => freeAbExtend (Hfun n), fun n => freeAbExtend_add _, fun n => freeAbExtend_smul _, hH_zero, hH_succ⟩
  refine ⟨Φ, Ψ, ⟨H⟩, ?_⟩
  rw [hΦΨ]
  exact ⟨chainHomotopyZero (chainMapId S)⟩

/-! ### Part 5 & Final Main Theorem (`OMA.solution`) -/

private theorem part5_classifying_space_hocolim :
    ∀ (A X : PtSet) (c : PtCofib A X) (M : MonData) (f : PtMap A (monToPt M)),
      let M' := amalgMon M (cofibCompl c) (cofibComplDecEq c)
      ∃ (BJA BJX BM BM' SplitC HoP : FreeChainCx)
        (fX : ChainMap BJA BJX) (fM : ChainMap BJA BM),
        IsBarComplex (james A) BJA ∧
        IsBarComplex (james X) BJX ∧
        IsBarComplex M BM ∧
        IsBarComplex M' BM' ∧
        IsBarMap (jamesMap c.map) BJA BJX fX ∧
        IsBarMap (jamesLift f) BJA BM fM ∧
        IsSplitComplex M (cofibCompl c) SplitC ∧
        IsHoPushoutCx fX fM HoP ∧
        ChainHomotopyEquiv BM' SplitC ∧
        ChainHomotopyEquiv BM' HoP := by
  intro A X c M f M'
  let Y := cofibCompl c
  let decY := cofibComplDecEq c
  let fX := barMap (jamesMap c.map)
  let fM := barMap (jamesLift f)
  let SplitC := splitCx M Y decY
  let HoP := coneCx fX fM
  have hSplit : ChainHomotopyEquiv (barCx M') SplitC :=
    barCx_amalg_equiv_split M Y decY
  have hConeSusp : ChainHomotopyEquiv HoP (coneCx (suspMap c) (chainMapComp fM (iSusp A))) :=
    cone_homotopy_invariance c M f
  have hSuspSplit : ChainHomotopyEquiv (coneCx (suspMap c) (chainMapComp fM (iSusp A))) SplitC :=
    cone_susp_equiv_split c M f
  have hHoP : ChainHomotopyEquiv (barCx M') HoP :=
    chainHomotopyEquiv_trans hSplit
      (chainHomotopyEquiv_symm (chainHomotopyEquiv_trans hConeSusp hSuspSplit))
  exact ⟨barCx (james A), barCx (james X), barCx M, barCx M', SplitC, HoP, fX, fM,
    barCx_isBar (james A), barCx_isBar (james X), barCx_isBar M, barCx_isBar M',
    barMap_isBarMap (jamesMap c.map), barMap_isBarMap (jamesLift f),
    splitCx_isSplit M Y decY, coneCx_isHoPushout fX fM, hSplit, hHoP⟩

theorem OMA.solution : type_of% @OMA.S_mo_370699.main :=
  ⟨part1_james_adjunction, part2_amalg_pushout, part3_svk_grp_pushout,
   part4_james_susp_equiv, part5_classifying_space_hocolim⟩
